/-
  Main.lean — `lean-evm` Native Lean 4 → Base Denim EVM Optimizing Compiler CLI

  Usage:
    lake exe lean-evm build <Module> <EntrypointDecl> -o <out.hex|out.bin> [options]
    lake exe lean-evm certify <Module> <EntrypointDecl>
    lake exe lean-evm vectors-ops <out.txt> [--eip8024]
    lake exe lean-evm vectors-contract <Module> <AbiDecl> <runtime.hex> <out.txt> [options]
-/
import Lean
import LeanEVM

open Lean
open LeanEVM.Compiler
open LeanEVM.EVM

private def usage : String :=
  "lean-evm: Native Lean 4 → Base Denim (Amsterdam) EVM Optimizing Compiler\n\n" ++
  "Usage:\n" ++
  "  lean-evm build <ModuleName> <EntrypointDecl> -o <output.hex|.bin> [options]\n" ++
  "  lean-evm certify <ModuleName> <EntrypointDecl>\n" ++
  "  lean-evm abi <ModuleName> <AbiDecl> -o <output.abi.json>\n" ++
  "  lean-evm vectors-ops <out.txt> [--eip8024]\n" ++
  "      Run the EVM model on opcode-level programs and write the expected results,\n" ++
  "      for differential replay against revm (test/foundry/test/Conformance.t.sol)\n" ++
  "  lean-evm vectors-contract <ModuleName> <AbiDecl> <runtime.hex> <out.txt>\n" ++
  "      [--calls <n>] [--seed <n>] [--preset <slot> <value>]\n" ++
  "      Run the EVM model on a random call sequence against compiled runtime bytecode\n\n" ++
  "Options:\n" ++
  "  -o <path>            Output deployment initcode (.hex writes 0x-prefixed hex, else raw bytes)\n" ++
  "  --runtime <path>         Also write deployed runtime bytecode (.hex or raw bytes)\n" ++
  "  --init-owner-slot <n>    Atomically store CREATE deployer (CALLER) to slot <n> in initcode\n" ++
  "  --certify                Gate emission on all 5 validators (skips uncertified peepholes)\n" ++
  "  --dump-ir            Print raw and optimized EvmIR to stdout\n" ++
  "  --dump-asm           Print generated Base Denim EVM assembly to stdout\n" ++
  "  -h, --help           Show this help message\n\n" ++
  "Example:\n" ++
  "  lake exe lean-evm build Examples.Counter Examples.Counter.entrypoint -o build/Counter.hex --certify\n"

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

private def writeArtifact (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  if path.toString.endsWith ".hex" then
    IO.FS.writeFile path ("0x" ++ toHex bytes)
  else
    IO.FS.writeBinFile path bytes

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse `0x…` or bare hex into bytes. -/
private def parseHex (s : String) : Option ByteArray := do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let cs := match cs with
    | '0' :: 'x' :: rest => rest
    | _ => cs
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | hi :: lo :: rest, acc => do
      let h ← hexDigit? hi
      let l ← hexDigit? lo
      go rest (acc.push (h * 16 + l).toUInt8)
    | [_], _ => none
  go cs ByteArray.empty

private def writeLines (path : System.FilePath) (lines : List String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path (String.intercalate "\n" lines ++ "\n")

private def loadEnv (modStr : String) : IO (Option Environment) := do
  initSearchPath (← findSysroot)
  let lakeLib : System.FilePath := ".lake/build/lib/lean"
  let sp ← searchPathRef.get
  searchPathRef.set (lakeLib :: sp)
  let modName := parseName modStr
  try
    let env ← importModules #[{ module := modName }] {}
    return some env
  catch e =>
    IO.eprintln s!"error: failed to import Lean module '{modStr}': {e}"
    IO.eprintln "hint: run `lake build` first so the module .olean is up to date"
    return none

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-h"] | ["--help"] =>
    IO.println usage
    return 0
  | "abi" :: modStr :: declStr :: "-o" :: outStr :: [] =>
    let some env ← loadEnv modStr | return 1
    let declName := parseName declStr
    let abiVal ← try
      IO.ofExcept (unsafe env.evalConst LeanEVM.ABI.ContractABI {} declName)
    catch e =>
      IO.eprintln s!"abi error ({declStr}): {e}"
      return 1
    let outPath : System.FilePath := ⟨outStr⟩
    if let some parent := outPath.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile outPath (abiVal.toJson ++ "\n")
    IO.println s!"lean-evm wrote Ethereum ABI JSON for '{abiVal.name}' -> {outPath}"
    return 0
  | "vectors-ops" :: outStr :: rest =>
    let vectors :=
      if rest.contains "--eip8024" then Conformance.eip8024Vectors
      else Conformance.opVectors 0x9E3779B97F4A7C15 40
    match vectors with
    | .error err =>
      IO.eprintln s!"vectors-ops error: {err}"
      return 1
    | .ok lines =>
      writeLines ⟨outStr⟩ lines
      IO.println s!"lean-evm wrote {lines.count "C"} model vectors -> {outStr}"
      return 0
  | "vectors-contract" :: modStr :: declStr :: rtStr :: outStr :: rest =>
    let mut calls := 300
    let mut seed : Nat := 1
    let mut presets : List (LeanEVM.UInt256 × LeanEVM.UInt256) := []
    let mut cur := rest
    while !cur.isEmpty do
      match cur with
      | "--calls" :: n :: tail =>
        match n.toNat? with
        | some v => calls := v; cur := tail
        | none => IO.eprintln s!"error: invalid --calls '{n}'"; return 1
      | "--seed" :: n :: tail =>
        match n.toNat? with
        | some v => seed := v; cur := tail
        | none => IO.eprintln s!"error: invalid --seed '{n}'"; return 1
      | "--preset" :: slot :: value :: tail =>
        match slot.toNat?, (parseHex value) with
        | some sl, some bytes =>
          presets := presets ++ [(LeanEVM.UInt256.ofNat sl, LeanEVM.UInt256.ofBytesBE bytes)]
          cur := tail
        | _, _ => IO.eprintln s!"error: invalid --preset '{slot}' '{value}'"; return 1
      | [] => break
      | flag :: _ =>
        IO.eprintln s!"error: unknown argument '{flag}'"
        return 1
    let some env ← loadEnv modStr | return 1
    let abiVal ← try
      IO.ofExcept (unsafe env.evalConst LeanEVM.ABI.ContractABI {} (parseName declStr))
    catch e =>
      IO.eprintln s!"abi error ({declStr}): {e}"
      return 1
    let some code := parseHex (← IO.FS.readFile ⟨rtStr⟩)
      | do IO.eprintln s!"error: '{rtStr}' is not hex"; return 1
    match Conformance.contractVectors code abiVal presets (UInt64.ofNat (seed * 2654435761 + 1)) calls with
    | .error err =>
      IO.eprintln s!"vectors-contract error: {err}"
      return 1
    | .ok lines =>
      writeLines ⟨outStr⟩ lines
      IO.println s!"lean-evm wrote {lines.count "C"} model calls on '{abiVal.name}' -> {outStr}"
      return 0
  | "certify" :: modStr :: declStr :: [] =>
    let some env ← loadEnv modStr | return 1
    let declName := parseName declStr
    match compileEntrypointCertified env declName {} with
    | .error err =>
      IO.eprintln s!"certify error ({declStr}): {err}"
      return 1
    | .ok res =>
      IO.println res.formatCertStats
      return 0
  | "build" :: modStr :: declStr :: rest =>
    let mut outPath? : Option System.FilePath := none
    let mut rtPath? : Option System.FilePath := none
    let mut initOwnerSlot? : Option Nat := none
    let mut dumpIR := false
    let mut dumpAsm := false
    let mut certify := false
    let mut cur := rest
    while !cur.isEmpty do
      match cur with
      | "-o" :: p :: tail =>
        outPath? := some ⟨p⟩
        cur := tail
      | "--runtime" :: p :: tail =>
        rtPath? := some ⟨p⟩
        cur := tail
      | "--init-owner-slot" :: slotStr :: tail =>
        match slotStr.toNat? with
        | some s => initOwnerSlot? := some s; cur := tail
        | none => IO.eprintln s!"error: invalid --init-owner-slot '{slotStr}'"; return 1
      | "--certify" :: tail =>
        certify := true
        cur := tail
      | "--dump-ir" :: tail =>
        dumpIR := true
        cur := tail
      | "--dump-asm" :: tail =>
        dumpAsm := true
        cur := tail
      | [] => break
      | flag :: _ =>
        IO.eprintln s!"error: unknown argument '{flag}'"
        return 1

    let some outPath := outPath?
      | do IO.eprintln "error: missing required -o <output.hex|.bin> argument"; return 1

    let some env ← loadEnv modStr | return 1
    let declName := parseName declStr
    let opts : CompileOptions := { dumpIR, dumpAsm, initOwnerSlot? }

    if certify then
      match compileEntrypointCertified env declName opts with
      | .error err =>
        IO.eprintln s!"compile error ({declStr}): {err}"
        return 1
      | .ok res =>
        writeArtifact outPath res.initBytes
        if let some rtp := rtPath? then
          writeArtifact rtp res.runtimeBytes
        if dumpIR then
          IO.println "=== RAW EvmIR ==="
          IO.println res.rawIrDump
          IO.println "\n=== OPTIMIZED EvmIR ==="
          IO.println res.optIrDump
          IO.println ""
        if dumpAsm then
          IO.println "=== BASE DENIM EVM ASSEMBLY (CERTIFIED PRE-PEEPHOLE) ==="
          IO.println res.asmDump
          IO.println ""
        IO.println res.formatCertStats
        IO.println s!"  initcode out : {outPath}"
        if let some rtp := rtPath? then
          IO.println s!"  runtime out  : {rtp}"
        return 0
    else
      match compileEntrypoint env declName opts with
      | .error err =>
        IO.eprintln s!"compile error ({declStr}): {err}"
        return 1
      | .ok res =>
        writeArtifact outPath res.initBytes
        if let some rtp := rtPath? then
          writeArtifact rtp res.runtimeBytes
        if dumpIR then
          IO.println "=== RAW EvmIR ==="
          IO.println res.rawIrDump
          IO.println "\n=== OPTIMIZED EvmIR ==="
          IO.println res.optIrDump
          IO.println ""
        if dumpAsm then
          IO.println "=== BASE DENIM EVM ASSEMBLY ==="
          IO.println res.asmDump
          IO.println ""
        IO.println res.formatStats
        IO.println s!"  initcode out : {outPath}"
        if let some rtp := rtPath? then
          IO.println s!"  runtime out  : {rtp}"
        return 0
  | _ =>
    IO.eprintln "error: invalid arguments\n"
    IO.eprintln usage
    return 1

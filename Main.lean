/-
  Main.lean — `lean-evm` Native Lean 4 → Base Denim EVM Optimizing Compiler CLI

  Usage:
    lake exe lean-evm build <Module> <EntrypointDecl> -o <out.hex|out.bin> [options]
    lake exe lean-evm certify <Module> <EntrypointDecl>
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
  "  lean-evm abi <ModuleName> <AbiDecl> -o <output.abi.json>\n\n" ++
  "Options:\n" ++
  "  -o <path>            Output deployment initcode (.hex writes 0x-prefixed hex, else raw bytes)\n" ++
  "  --runtime <path>         Also write deployed runtime bytecode (.hex or raw bytes)\n" ++
  "  --init-owner-slot <n>    Atomically store CREATE deployer (CALLER) to slot <n> in initcode\n" ++
  "  --certify                Emit kernel-certified pre-peephole bytecode (skips uncertified peepholes)\n" ++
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

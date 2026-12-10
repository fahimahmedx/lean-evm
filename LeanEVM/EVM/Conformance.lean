/-
  LeanEVM.EVM.Conformance — Differential test vectors for the EVM model.

  Every theorem in this repository about bytecode is a theorem about `EVM.run`. Whether
  `EVM.run` agrees with a real EVM is a separate question that no proof here answers.
  This module answers it empirically: it *executes the model* on generated programs and
  call sequences and writes down what the model says happens. `test/foundry` then replays
  the same bytes on revm and requires identical success flags, return data and logs.

  Two kinds of vectors:
  - `opVectors`: small programs exercising opcodes on edge-case and random operands, plus
    control flow, `JUMPDEST` analysis, memory, storage and logs. Not covered: `ADDRESS`,
    `ORIGIN`, `GASPRICE`, `TIMESTAMP`, `NUMBER`, `SELFBALANCE`, `BASEFEE` (the vector
    format does not carry a block or transaction environment), and transient storage
    across calls.
  - `contractVectors`: random call sequences against a compiled contract, with storage
    threaded from call to call, so later calls observe what earlier ones wrote.

  The vectors are produced by running the model, not by hand, so a divergence in either
  direction shows up as a failing replay.
-/
import LeanEVM.EVM.Exec
import LeanEVM.ABI

namespace LeanEVM.EVM.Conformance

open LeanEVM

-- ============================================================================
-- Deterministic pseudo-random inputs
-- ============================================================================

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)

def Rng.nat (r : Rng) (bound : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (x.toNat % bound, r)

def Rng.wide (r : Rng) : Nat × Rng :=
  let (a, r) := r.next
  let (b, r) := r.next
  let (c, r) := r.next
  let (d, r) := r.next
  ((a.toNat <<< 192) ||| (b.toNat <<< 128) ||| (c.toNat <<< 64) ||| d.toNat, r)

/-- A 256-bit word biased towards the values arithmetic bugs hide behind. -/
def Rng.word (r : Rng) : UInt256 × Rng :=
  let (k, r) := r.nat 10
  match k with
  | 0 => (0, r)
  | 1 => (1, r)
  | 2 => (UInt256.ofNat (2 ^ 256 - 1), r)
  | 3 => (UInt256.ofNat (2 ^ 255), r)
  | 4 => (UInt256.ofNat (2 ^ 255 - 1), r)
  | 5 => let (n, r) := r.nat 300; (UInt256.ofNat n, r)
  | 6 => let (n, r) := r.nat 300; (UInt256.ofNat (2 ^ 256 - 1 - n), r)
  | 7 => let (w, r) := r.wide; let (sh, r) := r.nat 256; (UInt256.ofNat (w >>> sh), r)
  | _ => let (w, r) := r.wide; (UInt256.ofNat w, r)

-- ============================================================================
-- Running the model
-- ============================================================================

/-- What a message call did, as an external caller observes it. -/
structure CallOut where
  ok : Bool
  data : ByteArray
  logs : List EvmLog
  storage : UInt256 → UInt256
  transient : UInt256 → UInt256

/-- Execute `code` on the model. `none` means the model did not halt within `fuel` steps,
    which a vector generator must treat as its own error, never as an expected result. -/
def modelCall (code : ByteArray) (storage transient : UInt256 → UInt256)
    (caller value : UInt256) (calldata : ByteArray) (fuel : Nat := 50000) : Option CallOut :=
  let m0 : EvmMachine :=
    { storage := storage, transient := transient,
      env := { caller := caller, callvalue := value, calldata := calldata, chainId := 31337 } }
  let s := run code { m := m0, pc := 0 } fuel
  match s.m.halted with
  | some (.returned d) =>
    some { ok := true, data := d, logs := s.m.logs, storage := s.m.storage,
           transient := s.m.transient }
  -- A revert or exceptional halt discards the frame's state changes and logs.
  | some (.reverted d) =>
    some { ok := false, data := d, logs := [], storage := storage, transient := transient }
  | some .exceptional =>
    some { ok := false, data := ByteArray.empty, logs := [], storage := storage,
           transient := transient }
  | none => none

-- ============================================================================
-- Vector file format (line oriented; see `test/foundry/test/Conformance.t.sol`)
--
--   D                      deploy: <code> <k> then k × (<slot> <value>)
--   C                      call:   <caller> <value> <calldata> <status ++ returndata> <logs>
--
-- Every field is one `0x…` hex line. Logs are encoded as, per log:
--   1 byte topic count, the topics (32 bytes each), 4-byte big-endian data length, data.
-- ============================================================================

def hex (b : ByteArray) : String := "0x" ++ toHex b

def encodeLogs (logs : List EvmLog) : ByteArray :=
  logs.foldl (fun acc l =>
    let acc := acc.push l.topics.length.toUInt8
    let acc := l.topics.foldl (fun a t => a ++ t.toBytes32) acc
    let n := l.data.size
    let acc := acc.push (n >>> 24).toUInt8
    let acc := acc.push (n >>> 16).toUInt8
    let acc := acc.push (n >>> 8).toUInt8
    let acc := acc.push n.toUInt8
    acc ++ l.data) ByteArray.empty

def deployLines (code : ByteArray) (presets : List (UInt256 × UInt256)) : List String :=
  ["D", hex code, hex (UInt256.ofNat presets.length).toBytes32] ++
    presets.flatMap fun (s, v) => [hex s.toBytes32, hex v.toBytes32]

def callLines (caller value : UInt256) (calldata : ByteArray) (out : CallOut) : List String :=
  ["C", hex caller.toBytes32, hex value.toBytes32, hex calldata,
   hex ((ByteArray.empty.push (if out.ok then 1 else 0)) ++ out.data), hex (encodeLogs out.logs)]

def presetStorage (presets : List (UInt256 × UInt256)) : UInt256 → UInt256 :=
  fun k => ((presets.find? (·.1 == k)).map (·.2)).getD 0

def defaultCaller : UInt256 := 0xA11CE

/-- One fresh deployment of `code`, one call. -/
def singleCall (code : ByteArray) (calldata : ByteArray := ByteArray.empty)
    (value : UInt256 := 0) : Except String (List String) :=
  match modelCall code (fun _ => 0) (fun _ => 0) defaultCaller value calldata with
  | some out => .ok (deployLines code [] ++ callLines defaultCaller value calldata out)
  | none => .error s!"model did not halt on {hex code}"

-- ============================================================================
-- Opcode-level programs
-- ============================================================================

def asm (insns : List Insn) : ByteArray := encodeInsns insns.toArray

def push32 (w : UInt256) : Insn := .push 32 w

/-- Return the word on top of the stack. -/
def retTop : List Insn := [.push0, .mstore, .push 1 32, .push0, .ret]

/-- Apply `op` to `args` (first argument on top of the stack) and return the result. -/
def opProgram (op : Insn) (args : List UInt256) : ByteArray :=
  asm (args.reverse.map push32 ++ [op] ++ retTop)

def arithOps : List (Insn × Nat) :=
  [(.add, 2), (.mul, 2), (.sub, 2), (.div, 2), (.sdiv, 2), (.mod, 2), (.smod, 2), (.exp, 2),
   (.signextend, 2), (.lt, 2), (.gt, 2), (.slt, 2), (.sgt, 2), (.eq, 2), (.land, 2), (.lor, 2),
   (.lxor, 2), (.byte, 2), (.shl, 2), (.shr, 2), (.sar, 2),
   (.iszero, 1), (.lnot, 1), (.clz, 1), (.addmod, 3), (.mulmod, 3)]

/-- Operations whose first operand is a byte index, bit width or shift amount. Random words
    almost never land in the range where these do something other than saturate. -/
def indexedOps : List Insn := [.byte, .signextend, .shl, .shr, .sar]

def smallIndices : List Nat :=
  [0, 1, 2, 3, 7, 8, 15, 16, 30, 31, 32, 33, 64, 127, 128, 224, 255, 256, 257]

def smallExponents : List Nat := [0, 1, 2, 3, 10, 32, 255, 256]

/-- Code cut off in the middle of a `PUSH` immediate. -/
def truncatedPushPrograms : List ByteArray :=
  [ByteArray.mk #[0x60], ByteArray.mk #[0x5f, 0x61, 0x01], ByteArray.mk #[0x7f, 0x01, 0x02]]

def genWords (r : Rng) : Nat → List UInt256 × Rng
  | 0 => ([], r)
  | n + 1 =>
    let (w, r) := r.word
    let (ws, r) := genWords r n
    (w :: ws, r)

/-- Dump the top `k` stack items to memory and return them all. -/
def dumpStack (k : Nat) : List Insn :=
  (List.range k).map (fun i => [Insn.pushWord (UInt256.ofNat (32 * i)), Insn.mstore]) |>.flatten
    |>.append [Insn.pushWord (UInt256.ofNat (32 * k)), .push0, .ret]

/-- Push `k` distinct small values (`1` deepest … `k` on top). -/
def pushDistinct (k : Nat) : List Insn :=
  (List.range k).map fun i => Insn.push 1 (UInt256.ofNat (i + 1))

/-- Hand-written programs for control flow, memory, storage, environment and logs. -/
def fixedPrograms : List (ByteArray × ByteArray × UInt256) :=
  let cd : ByteArray := (UInt256.ofNat 0x1122334455).toBytes32 ++ ByteArray.mk #[0xaa, 0xbb, 0xcc]
  let p (insns : List Insn) : ByteArray × ByteArray × UInt256 := (asm insns, ByteArray.empty, 0)
  [ -- running off the end, STOP, INVALID, stack underflow
    p [.push0],
    p [.stop],
    p [.invalid],
    p [.add],
    p [.pop],
    -- JUMP to a JUMPDEST (pc 3), then return 7
    p ([.push 1 3, .jump, .jumpdest, .push 1 7] ++ retTop),
    -- JUMP to a non-JUMPDEST
    p ([.push 1 4, .jump, .jumpdest, .push 1 7] ++ retTop),
    -- JUMP into PUSH data that happens to be 0x5b
    p ([.push 1 4, .jump, .push 1 0x5b, .push 1 7] ++ retTop),
    -- JUMPI taken / not taken
    p ([.push 1 1, .push 1 7, .jumpi, .push 1 9, .jumpdest, .push 1 5] ++ retTop),
    p ([.push0, .push 1 7, .jumpi, .push 1 9, .jumpdest, .push 1 5] ++ retTop),
    -- JUMPI taken to an invalid destination, and not taken with an invalid destination
    p ([.push 1 1, .push 1 2, .jumpi, .push 1 9] ++ retTop),
    p ([.push0, .push 1 2, .jumpi, .push 1 9] ++ retTop),
    -- PC
    p ([.push0, .pop, .pc] ++ retTop),
    -- stack overflow: JUMPDEST PUSH0 PUSH0 JUMP loops until the 1025th push
    p [.jumpdest, .push0, .push0, .jump],
    -- memory: MSTORE / MLOAD at an unaligned offset, MSTORE8, MCOPY (overlapping)
    p ([push32 (UInt256.ofNat (2 ^ 256 - 3)), .push 1 7, .mstore, .push 1 9, .mload] ++ retTop),
    p ([.push 2 0x1ff, .push 1 3, .mstore8, .push0, .mload] ++ retTop),
    p ([push32 (UInt256.ofNat 0x0102030405060708090a), .push0, .mstore,
        .push 1 32, .push 1 20, .push 1 25, .mcopy, .push 1 64, .push0, .ret]),
    -- storage and transient storage round trips
    p ([.push 1 42, .push 1 5, .sstore, .push 1 5, .sload] ++ retTop),
    p ([.push 1 5, .sload] ++ retTop),
    p ([.push 1 43, .push 1 6, .tstore, .push 1 6, .tload] ++ retTop),
    -- REVERT with data; RETURN of more than one word
    p [.push 1 0xab, .push0, .mstore, .push 1 32, .push0, .revert],
    p [.push 1 0xab, .push0, .mstore, .push 1 0xcd, .push 1 32, .mstore, .push 1 64, .push0, .ret],
    p [.push0, .push0, .revert],
    -- logs: LOG0 … LOG4 with one data word
    p [.push 1 0x11, .push0, .mstore, .push 1 32, .push0, .log0],
    p [.push 1 0x11, .push0, .mstore, .push 1 0xa1, .push 1 32, .push0, .log1],
    p [.push 1 0x11, .push0, .mstore, .push 1 0xa2, .push 1 0xa1, .push 1 32, .push0, .log2],
    p [.push 1 0x11, .push0, .mstore, .push 1 0xa3, .push 1 0xa2, .push 1 0xa1, .push 1 32,
       .push0, .log3],
    p [.push 1 0x11, .push0, .mstore, .push 1 0xa4, .push 1 0xa3, .push 1 0xa2, .push 1 0xa1,
       .push 1 5, .push 1 27, .log4],
    -- a log followed by a revert must not be observable
    p [.push0, .push0, .log0, .push0, .push0, .revert],
    -- environment
    p ([.caller] ++ retTop),
    p ([.chainid] ++ retTop),
    (asm ([.callvalue] ++ retTop), ByteArray.empty, 5),
    (asm ([.calldatasize] ++ retTop), cd, 0),
    (asm ([.push0, .calldataload] ++ retTop), cd, 0),
    (asm ([.push 1 30, .calldataload] ++ retTop), cd, 0),
    (asm ([.push 1 200, .calldataload] ++ retTop), cd, 0),
    (asm ([push32 (UInt256.ofNat (2 ^ 256 - 1)), .calldataload] ++ retTop), cd, 0) ]

/-- Keccak-256 over `len` bytes of memory holding two words then zeros. -/
def keccakProgram (a b : UInt256) (len : Nat) : ByteArray :=
  asm ([push32 a, .push0, .mstore, push32 b, .push 1 32, .mstore,
        Insn.pushWord (UInt256.ofNat len), .push0, .keccak256] ++ retTop)

/-- `DUPn` / `SWAPn` and their EIP-8024 extensions over a stack of distinct values. -/
def stackPrograms : List ByteArray :=
  let dups := (List.range 16).map fun i => asm (pushDistinct 16 ++ [.dup (i + 1)] ++ dumpStack 17)
  let swaps := (List.range 16).map fun i => asm (pushDistinct 17 ++ [.swap (i + 1)] ++ dumpStack 17)
  dups ++ swaps

/-- EIP-8024 `DUPN` / `SWAPN` / `EXCHANGE` (Amsterdam only). -/
def eip8024Programs : List ByteArray :=
  let dupns := [17, 18, 31, 100, 107, 108, 200, 235].map fun n =>
    asm (pushDistinct 240 ++ [.dupn n] ++ dumpStack 241)
  let swapns := [17, 18, 31, 100, 107, 108, 200, 235].map fun n =>
    asm (pushDistinct 240 ++ [.swapn n] ++ dumpStack 240)
  let exchanges := [(1, 2), (2, 3), (1, 19), (14, 16), (14, 15), (1, 29), (5, 25), (13, 17)].map
    fun (n, m) => asm (pushDistinct 40 ++ [.exchange n m] ++ dumpStack 40)
  -- an immediate in the forbidden range must halt exceptionally
  let bad := [ByteArray.mk #[0xe6, 0x5b], ByteArray.mk #[0xe7, 0x60, 0x00], ByteArray.mk #[0xe8, 0x52]]
  dupns ++ swapns ++ exchanges ++ bad

def collect (xs : List (Except String (List String))) : Except String (List String) :=
  xs.foldlM (fun acc x => do let ls ← x; pure (acc ++ ls)) []

/-- All opcode-level vectors valid on every supported fork. -/
def opVectors (seed : UInt64) (perOp : Nat) : Except String (List String) := do
  let mut out : List String := []
  let mut r : Rng := ⟨seed⟩
  for (op, arity) in arithOps do
    for _ in [:perOp] do
      let (args, r') := genWords r arity
      r := r'
      out := out ++ (← singleCall (opProgram op args))
  for op in indexedOps do
    for i in smallIndices do
      let (w, r') := r.word
      r := r'
      out := out ++ (← singleCall (opProgram op [UInt256.ofNat i, w]))
  for e in smallExponents do
    let (w, r') := r.word
    r := r'
    out := out ++ (← singleCall (opProgram .exp [w, UInt256.ofNat e]))
  for code in truncatedPushPrograms do
    out := out ++ (← singleCall code)
  for len in [0, 1, 31, 32, 33, 55, 56, 64, 135, 136, 137, 200, 272, 300] do
    for _ in [:4] do
      let (ws, r') := genWords r 2
      r := r'
      out := out ++ (← singleCall (keccakProgram (ws.getD 0 0) (ws.getD 1 0) len))
  for (code, cd, value) in fixedPrograms do
    out := out ++ (← singleCall code cd value)
  for code in stackPrograms do
    out := out ++ (← singleCall code)
  return out

/-- Vectors that need the Amsterdam opcode set. -/
def eip8024Vectors : Except String (List String) :=
  collect (eip8024Programs.map (singleCall ·))

-- ============================================================================
-- Contract-level call sequences
-- ============================================================================

def callerPool : List UInt256 := [0xA11CE, 0xB0B, 0xCAFE]

def addressPool : List UInt256 := [0xA11CE, 0xB0B, 0xCAFE, 0]

def amountPool : List UInt256 :=
  [0, 1, 2, 3, 7, 10, 100, 1000, 1000000, UInt256.ofNat (10 ^ 18), UInt256.ofNat (2 ^ 128),
   UInt256.ofNat (2 ^ 255), UInt256.ofNat (2 ^ 256 - 1)]

def pick {α : Type} [Inhabited α] (r : Rng) (xs : List α) : α × Rng :=
  let (i, r) := r.nat xs.length
  (xs.getD i default, r)

def genArg (r : Rng) (ty : String) : UInt256 × Rng :=
  if ty == "address" then pick r addressPool
  else if ty == "bool" then let (b, r) := r.nat 2; (UInt256.ofNat b, r)
  else
    -- mostly small amounts, so that sequences make progress instead of always reverting
    let (k, r) := r.nat 4
    if k == 0 then pick r amountPool else let (n, r) := r.nat 500; (UInt256.ofNat n, r)

def genArgs (r : Rng) : List String → List UInt256 × Rng
  | [] => ([], r)
  | ty :: rest =>
    let (a, r) := genArg r ty
    let (as, r) := genArgs r rest
    (a :: as, r)

def methodSelector (m : ABI.MethodSpec) : UInt256 :=
  Keccak256.selector (m.name ++ "(" ++ ",".intercalate (m.inputs.map (·.ty)) ++ ")")

/-- A random call: usually a well-formed call to a random method, sometimes malformed. -/
def genCall (r : Rng) (abi : ABI.ContractABI) : (UInt256 × UInt256 × ByteArray) × Rng :=
  let (caller, r) := pick r callerPool
  let (v, r) := r.nat 16
  let value : UInt256 := if v == 0 then 1 else 0
  let (kind, r) := r.nat 20
  let (mi, r) := r.nat abi.methods.length
  match abi.methods[mi]? with
  | none => ((caller, value, ByteArray.empty), r)
  | some m =>
    let (args, r) := genArgs r (m.inputs.map (·.ty))
    let full := ABI.encodeCall (methodSelector m) args
    if kind == 0 then
      -- unknown selector
      ((caller, value, ABI.encodeCall 0xdeadbeef args), r)
    else if kind == 1 then
      -- truncated calldata
      let (cut, r) := r.nat (full.size + 1)
      ((caller, value, full.extract 0 cut), r)
    else ((caller, value, full), r)

/-- `n` random calls against one deployment of `code`, threading storage through. -/
def contractVectors (code : ByteArray) (abi : ABI.ContractABI)
    (presets : List (UInt256 × UInt256)) (seed : UInt64) (n : Nat) :
    Except String (List String) := do
  let mut out := deployLines code presets
  let mut r : Rng := ⟨seed⟩
  let mut storage := presetStorage presets
  let mut transient : UInt256 → UInt256 := fun _ => 0
  for _ in [:n] do
    let ((caller, value, cd), r') := genCall r abi
    r := r'
    match modelCall code storage transient caller value cd with
    | none => throw s!"model did not halt on calldata {hex cd}"
    | some res =>
      out := out ++ callLines caller value cd res
      storage := res.storage
      transient := res.transient
  return out

end LeanEVM.EVM.Conformance

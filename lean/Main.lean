import Fmrs

open Fmrs

private def decodeCell (code : Nat) : Cell :=
  if code == 0 then .empty
  else if code == 1 then .stone
  else if h1 : code ≥ 2 ∧ code < 16 then
    .piece .black (Kind.ofFin ⟨code - 2, by omega⟩)
  else if h2 : code ≥ 16 ∧ code < 30 then
    .piece .white (Kind.ofFin ⟨code - 16, by omega⟩)
  else .empty

private def parsePositionLine (line : String) : PositionAux :=
  let nums := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty) |>.map String.toNat!
  let cellArr : Array Cell := (List.range 81).foldl (fun acc i =>
    let code := nums.getD i 0
    acc.push (decodeCell code)) #[]
  let handArr : Array Bool := (List.range 7).foldl (fun acc i =>
    let v := nums.getD (81 + i) 0
    acc.push (v != 0)) #[]
  let board : Square → Cell := fun sq => cellArr.getD sq.val .empty
  let blackHand : Kind → Bool := fun k =>
    if k.isHandKind then handArr.getD k.toIdx false else false
  ⟨{ board := board, blackHand := blackHand }⟩

private def parseEvasionLine (line : String) : PositionAux × Bool :=
  let nums := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty) |>.map String.toNat!
  let cellArr : Array Cell := (List.range 81).foldl (fun acc i =>
    let code := nums.getD i 0
    acc.push (decodeCell code)) #[]
  let bHandArr : Array Bool := (List.range 7).foldl (fun acc i =>
    let v := nums.getD (81 + i) 0
    acc.push (v != 0)) #[]
  let wHandArr : Array Bool := (List.range 7).foldl (fun acc i =>
    let v := nums.getD (88 + i) 0
    acc.push (v != 0)) #[]
  let turnCode := nums.getD 95 1
  let retCode := nums.getD 96 0
  let board : Square → Cell := fun sq => cellArr.getD sq.val .empty
  let blackHand : Kind → Bool := fun k =>
    if k.isHandKind then bHandArr.getD k.toIdx false else false
  let whiteHand : Kind → Bool := fun k =>
    if k.isHandKind then wHandArr.getD k.toIdx false else false
  let turn : Color := if turnCode == 0 then .black else .white
  let shouldReturnCheck : Bool := retCode != 0
  (⟨{ board := board, blackHand := blackHand, turn := turn, whiteHand := whiteHand }⟩, shouldReturnCheck)

private def formatHintedMove : HintedMovement → String
  | .drop sq k => s!"D:{sq.val}:{k.toIdx}"
  | .move src sk dst pr ck =>
      let prNum : Nat := if pr then 1 else 0
      let capStr := match ck with
        | some k => toString k.toIdx
        | none => "-1"
      s!"M:{src.val}:{sk.toIdx}:{dst.val}:{prNum}:{capStr}"

private def formatAttacker (att : Attacker) : String :=
  let dcStr := match att.double_check with
    | none => "-1:-1"
    | some (p2, k2) => s!"{p2.val}:{k2.toIdx}"
  s!"A:{att.pos.val}:{att.kind.toIdx}:{dcStr}"

private partial def processLines (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (idx : Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    return ()
  let pos := parsePositionLine trimmed
  let moves := Generated.gen_black_checks pos
  -- Double-check against executable ground-truth `Spec.allLegalChecks` on initial sample
  if idx < 50 then
    let specMoves := Spec.allLegalChecks pos.spec
    let coreMoves := moves.map HintedMovement.core
    if coreMoves.length != specMoves.length ||
       !(coreMoves.all (fun m => specMoves.contains m)) ||
       !(specMoves.all (fun m => coreMoves.contains m)) then
      throw (IO.userError s!"Internal Spec vs Generated mismatch at line {idx}")
  let formatted := " ".intercalate (moves.map formatHintedMove)
  stdout.putStrLn formatted
  processLines stdin stdout (idx + 1)

private partial def processEvasionLines (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (idx : Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    return ()
  let (pos, shouldReturnCheck) := parseEvasionLine trimmed
  match Generated.find_attacker pos pos.turn false with
  | none =>
      stdout.putStrLn "NO_ATTACKER"
  | some att =>
      let moves := Generated.gen_evasions pos att shouldReturnCheck
      if idx < 80 then
        let specMoves := Spec.allLegalEvasions pos.spec shouldReturnCheck
        let coreMoves := moves.map HintedMovement.core
        if coreMoves.length != specMoves.length ||
           !(coreMoves.all (fun m => specMoves.contains m)) ||
           !(specMoves.all (fun m => coreMoves.contains m)) then
          throw (IO.userError s!"Internal Spec.allLegalEvasions vs Generated.gen_evasions mismatch at line {idx}")
      let tokens := formatAttacker att :: moves.map formatHintedMove
      stdout.putStrLn (" ".intercalate tokens)
  processEvasionLines stdin stdout (idx + 1)

def main (args : List String) : IO Unit := do
  match args with
  | ["--batch-verify"] =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      processLines stdin stdout 0
      stdout.flush
  | ["--batch-verify-evasion"] =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      processEvasionLines stdin stdout 0
      stdout.flush
  | _ =>
      IO.println "Fmrs Lean 4 formal verification suite (--batch-verify | --batch-verify-evasion)"

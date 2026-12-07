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

private def parseMKeyFromAt (nums : List Nat) (offset : Nat) : MKey := {
  pawn   := nums.getD (offset + 0) 0
  lance  := nums.getD (offset + 1) 0
  knight := nums.getD (offset + 2) 0
  silver := nums.getD (offset + 3) 0
  gold   := nums.getD (offset + 4) 0
  bishop := nums.getD (offset + 5) 0
  rook   := nums.getD (offset + 6) 0
}

private def formatMKey (m : MKey) : String :=
  s!"{m.pawn},{m.lance},{m.knight},{m.silver},{m.gold},{m.bishop},{m.rook}"

private def parseFutsuuLine (line : String) : FutsuuSpec.FutsuuPos × MKey × MKey :=
  let nums := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty) |>.map String.toNat!
  let cellArr : Array Cell := (List.range 81).foldl (fun acc i =>
    let code := nums.getD i 0
    acc.push (decodeCell code)) #[]
  let bh := parseMKeyFromAt nums 81
  let wh := parseMKeyFromAt nums 88
  let turnCode := nums.getD 95 0
  let attMin := parseMKeyFromAt nums 96
  let defMax := parseMKeyFromAt nums 103
  let board : Square → Cell := fun sq => cellArr.getD sq.val .empty
  let turn : Color := if turnCode == 0 then .black else .white
  ({ board := board, blackHand := bh, whiteHand := wh, turn := turn }, attMin, defMax)

private partial def processFutsuuLines (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (idx : Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    return ()
  let (fpos, attMin, defMax) := parseFutsuuLine trimmed
  let pos := fpos.toPosAux
  let pt := Generated.proof_tbase_mkey_kernel attMin defMax fpos.blackHand fpos.whiteHand
  if fpos.turn.isBlack then
    let checks := Proofs.gen_futsuu_checks_list pos
    if idx < 80 then
      let specChecks := Spec.allCandidateMovements.filter (FutsuuSpec.isLegalFutsuuCheckB fpos)
      let coreMoves := checks.map HintedMovement.core
      if coreMoves.length != specChecks.length ||
         !(coreMoves.all (fun m => specChecks.contains m)) ||
         !(specChecks.all (fun m => coreMoves.contains m)) then
        throw (IO.userError s!"Internal FutsuuSpec vs gen_futsuu_checks_list mismatch at line {idx}")
    let dropFlags := Kind.handKinds.map (fun k =>
      if Generated.can_drop_check_kind pos k then "1" else "0")
    let dl := Generated.disproof_koma_leaf_pos pos fpos.blackHand fpos.whiteHand
    let hdr := [
      s!"C:{",".intercalate dropFlags}",
      s!"DL:{formatMKey dl}",
      s!"PT:{formatMKey pt}"
    ]
    let tokens := hdr ++ checks.map formatHintedMove
    stdout.putStrLn (" ".intercalate tokens)
  else
    match Generated.find_attacker pos .white false with
    | none =>
        stdout.putStrLn s!"NO_ATTACKER PT:{formatMKey pt}"
    | some att =>
        let isCm := Generated.is_checkmate_pos pos att
        let pl := Generated.proof_koma_leaf att.has_double_check att.kind fpos.blackHand fpos.whiteHand
        let cmBit := if isCm then "1" else "0"
        stdout.putStrLn s!"CM:{cmBit} PL:{formatMKey pl} PT:{formatMKey pt}"
  processFutsuuLines stdin stdout (idx + 1)

private def formatCoreMove : Movement → String
  | .drop sq k => s!"D:{sq.val}:{k.toIdx}"
  | .move src dst pr => s!"M:{src.val}:{dst.val}:{if pr then 1 else 0}"

private def parseCoreMove (tok : String) : Option Movement :=
  match tok.splitOn ":" with
  | ["D", sqS, kS] =>
      let sqN := sqS.toNat!
      let kN := kS.toNat!
      if hSq : sqN < 81 then
        if hK : kN < 14 then
          some (.drop ⟨sqN, hSq⟩ (Kind.ofFin ⟨kN, hK⟩))
        else none
      else none
  | ["M", srcS, dstS, prS] =>
      let srcN := srcS.toNat!
      let dstN := dstS.toNat!
      let prN := prS.toNat!
      if h1 : srcN < 81 then
        if h2 : dstN < 81 then
          some (.move ⟨srcN, h1⟩ ⟨dstN, h2⟩ (prN != 0))
        else none
      else none
  | _ => none

private partial def processFutsuuPvLines (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (idx : Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    return ()
  let toks := (trimmed.splitOn " ").filter (fun s => !s.isEmpty)
  let posNums := (toks.take 96).map String.toNat!
  let moveToks := toks.drop 96
  let cellArr : Array Cell := (List.range 81).foldl (fun acc i =>
    let code := posNums.getD i 0
    acc.push (decodeCell code)) #[]
  let bh := parseMKeyFromAt posNums 81
  let wh := parseMKeyFromAt posNums 88
  let turnCode := posNums.getD 95 0
  let root : FutsuuSpec.FutsuuPos := {
    board := fun sq => cellArr.getD sq.val .empty
    blackHand := bh
    whiteHand := wh
    turn := if turnCode == 0 then .black else .white
  }
  let pvOpts := moveToks.map parseCoreMove
  if pvOpts.any Option.isNone then
    throw (IO.userError s!"Invalid PV move token at line {idx}")
  let pv := pvOpts.filterMap id
  let spliced := Proofs.splicePvCycles root pv
  match FutsuuSpec.pvStatesFrom root spliced with
  | none =>
      stdout.putStrLn "ERR:ILLEGAL_PV"
  | some states =>
      match states.getLast? with
      | none => stdout.putStrLn "ERR:EMPTY_STATES"
      | some lastPos =>
          let isMate := FutsuuSpec.isCheckmateWhitePosB lastPos
          let noDup := Proofs.kernelStatesNoDup states
          let moveStrs := spliced.map formatCoreMove
          let status := if isMate && noDup && root.turn == .black then "OK" else "ERR:INV"
          let outToks := [
            status,
            s!"len={spliced.length}",
            s!"mate={if isMate then 1 else 0}",
            s!"nodup={if noDup then 1 else 0}"
          ] ++ moveStrs
          stdout.putStrLn (" ".intercalate outToks)
  processFutsuuPvLines stdin stdout (idx + 1)

private def parseMKeyCsv (s : String) : Option MKey :=
  let parts := s.splitOn ","
  if parts.length == 7 then
    let ns := parts.map String.toNat!
    some (parseMKeyFromAt ns 0)
  else none

private def parseRelaxHands (tok : String) : Option (Option (MKey × MKey)) :=
  if tok == "-" then
    some none
  else
    match tok.splitOn ":" with
    | ["R", bhStr, whStr] =>
        match parseMKeyCsv bhStr, parseMKeyCsv whStr with
        | some bh, some wh => some (some (bh, wh))
        | _, _ => none
    | _ => none

private def parseCertEdge (tok : String) : Option (Movement × Proofs.CertEdgeTarget) :=
  match tok.splitOn "@" with
  | [evStr, targStr] =>
      match parseCoreMove evStr with
      | none => none
      | some evMv =>
          if targStr.startsWith "N:" then
            let idxStr := (targStr.drop 2).toString
            some (evMv, .node idxStr.toNat!)
          else if targStr.startsWith "D:" then
            let idxStr := (targStr.drop 2).toString
            some (evMv, .dom idxStr.toNat!)
          else if targStr.startsWith "C:" then
            let mvStr := (targStr.drop 2).toString
            match parseCoreMove mvStr with
            | some cmMv => some (evMv, .mate1 cmMv)
            | none => none
          else none
  | _ => none

private partial def parseCertEdgesLoop
    (toks : Array String) (cursor : Nat) (rem : Nat)
    (acc : List (Movement × Proofs.CertEdgeTarget)) :
    Option (List (Movement × Proofs.CertEdgeTarget) × Nat) :=
  if rem == 0 then
    some (acc.reverse, cursor)
  else
    match toks[cursor]? with
    | none => none
    | some eTok =>
        match parseCertEdge eTok with
        | none => none
        | some edge => parseCertEdgesLoop toks (cursor + 1) (rem - 1) (edge :: acc)

private partial def parseCertNodesLoop
    (toks : Array String) (cursor : Nat) (rem : Nat)
    (acc : List Proofs.CertOrSpec) :
    Option (List Proofs.CertOrSpec × Nat) :=
  if rem == 0 then
    some (acc.reverse, cursor)
  else
    if cursor + 6 > toks.size then none
    else
      let parentIdx := (toks.getD cursor "0").toNat!
      let parentEvOpt := parseCoreMove (toks.getD (cursor + 1) "")
      let relaxOpt := parseRelaxHands (toks.getD (cursor + 2) "")
      let checkMvOpt := parseCoreMove (toks.getD (cursor + 3) "")
      let orHeight := (toks.getD (cursor + 4) "0").toNat!
      let numEdges := (toks.getD (cursor + 5) "0").toNat!
      match parentEvOpt, relaxOpt, checkMvOpt with
      | some parentEv, some relaxHands, some checkMv =>
          match parseCertEdgesLoop toks (cursor + 6) numEdges [] with
          | none => none
          | some (edges, nextCursor) =>
              let spec : Proofs.CertOrSpec := {
                parentIdx := parentIdx
                parentEv := parentEv
                relaxHands := relaxHands
                checkMove := checkMv
                orHeight := orHeight
                edges := edges
              }
              parseCertNodesLoop toks nextCursor (rem - 1) (spec :: acc)
      | _, _, _ => none

private partial def processFutsuuCertLines (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (idx : Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    return ()
  let tokList := (trimmed.splitOn " ").filter (fun s => !s.isEmpty)
  let toks := tokList.toArray
  if toks.size < 98 then
    stdout.putStrLn s!"ERR:SHORT_LINE line={idx}"
    processFutsuuCertLines stdin stdout (idx + 1)
    return ()
  let posNums := (tokList.take 96).map String.toNat!
  let cellArr : Array Cell := (List.range 81).foldl (fun acc i =>
    let code := posNums.getD i 0
    acc.push (decodeCell code)) #[]
  let bh := parseMKeyFromAt posNums 81
  let wh := parseMKeyFromAt posNums 88
  let turnCode := posNums.getD 95 0
  let root : FutsuuSpec.FutsuuPos := {
    board := fun sq => cellArr.getD sq.val .empty
    blackHand := bh
    whiteHand := wh
    turn := if turnCode == 0 then .black else .white
  }
  let pvHdr := toks.getD 96 ""
  if !pvHdr.startsWith "PV:" then
    stdout.putStrLn s!"ERR:BAD_PV_HDR line={idx}"
    processFutsuuCertLines stdin stdout (idx + 1)
    return ()
  let pvLen := (pvHdr.drop 3).toString.toNat!
  if 97 + pvLen >= toks.size then
    stdout.putStrLn s!"ERR:TRUNCATED_PV line={idx}"
    processFutsuuCertLines stdin stdout (idx + 1)
    return ()
  let pvOpts := (List.range pvLen).map (fun k => parseCoreMove (toks.getD (97 + k) ""))
  if pvOpts.any Option.isNone then
    stdout.putStrLn s!"ERR:BAD_PV_MOVE line={idx}"
    processFutsuuCertLines stdin stdout (idx + 1)
    return ()
  let pv := pvOpts.filterMap id
  let nodesHdrIdx := 97 + pvLen
  let nodesHdr := toks.getD nodesHdrIdx ""
  if !nodesHdr.startsWith "NODES:" then
    stdout.putStrLn s!"ERR:BAD_NODES_HDR line={idx}"
    processFutsuuCertLines stdin stdout (idx + 1)
    return ()
  let numNodes := (nodesHdr.drop 6).toString.toNat!
  match parseCertNodesLoop toks (nodesHdrIdx + 1) numNodes [] with
  | none =>
      stdout.putStrLn s!"ERR:BAD_CERT_PARSE line={idx}"
  | some (cert, endCursor) =>
      if endCursor != toks.size then
        stdout.putStrLn s!"ERR:TRAILING_TOKENS line={idx}"
      else if Proofs.verifySigmaLongestCertB root cert pv then
        stdout.putStrLn s!"OK len={pv.length} nodes={cert.length}"
      else
        stdout.putStrLn s!"ERR:CERT_INVALID line={idx}"
  stdout.flush
  processFutsuuCertLines stdin stdout (idx + 1)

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
  | ["--batch-verify-futsuu"] =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      processFutsuuLines stdin stdout 0
      stdout.flush
  | ["--verify-futsuu-pv"] =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      processFutsuuPvLines stdin stdout 0
      stdout.flush
  | ["--verify-futsuu-cert"] =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      processFutsuuCertLines stdin stdout 0
      stdout.flush
  | _ =>
      IO.println "Fmrs Lean 4 formal verification suite (--batch-verify | --batch-verify-evasion | --batch-verify-futsuu | --verify-futsuu-pv | --verify-futsuu-cert)"

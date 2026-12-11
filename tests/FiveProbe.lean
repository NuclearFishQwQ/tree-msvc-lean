import DiameterFive

/- Read one postfix encoding per line. A dot is B.tip, a plus is B.join.
   This small test harness is outside the metered solver. -/
open MSVC MSVC.Five

def parseTree (s : String) : Option B := do
  let stack ← s.toList.foldlM (fun (st : List B) c => do
    match c, st with
    | '.', _ => some (B.tip :: st)
    | '+', r :: l :: rest => some (B.join l r :: rest)
    | _, _ => none) []
  match stack with
  | [t] => some t
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some t := parseTree line.trim | throw (IO.userError "bad tree")
    let m := run t
    let some w := m.out | throw (IO.userError "no solution")
    IO.println s!"{t.size} {span t} {w.val} {m.ticks}"

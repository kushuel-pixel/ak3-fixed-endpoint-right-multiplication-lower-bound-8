import Data

open AK3.Final

/-- Stream the projected phase-labelled catalogue for comparison to the
    submitted enumeration. Check the complete cover of each band as well. -/
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  if args == ["--labels"] then
    for i in [:338] do
      let c := color inputs i
      out.putStrLn s!"{c.kind} {c.exponent} {inputs.heights.get i}"
    return
  unless args.isEmpty do
    throw <| IO.userError "usage: CompareBands.lean [--labels]"
  for i in [:338] do
    for b in bandRow inputs i do
      let width := b.cuts.length / 2
      let interval := fun t : Turn =>
        (List.range width).map fun j => advance t.src (j+1)
      let actual := b.cuts.map (fun x => advance x 1)
      unless actual.mergeSort == (interval b.a ++ interval b.b).mergeSort do
        throw <| IO.userError "Band interval coverage disagrees with its ends"
      out.putStrLn s!"{b.a.src} {b.a.dst} {b.a.phase} {b.b.src} {b.b.dst} {b.b.phase} {width}"

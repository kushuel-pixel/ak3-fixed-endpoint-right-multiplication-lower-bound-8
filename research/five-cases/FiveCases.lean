import KernelChecks
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace AK3.Final

/-- No phase-labelled band diagram exists for any of the five residual cases
    of ACC-P000040, on the six representative boundary tapes. -/
theorem five_cases_excluded (c : Case)
    (hc : c ∈ [c12e13,c22e13,c22e14,c23e16,c23e17]) : ¬ Nonempty (Diagram inputs c) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h|h|h|h|h <;> subst c
  · exact exclude c12e13_checked
  · exact exclude c22e13_checked
  · exact exclude c22e14_checked
  · exact exclude c23e16_checked
  · exact exclude c23e17_checked

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``five_cases_excluded
  unless axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected dependency of five_cases_excluded: {axioms}"

/-- Doubled cut weight required by coverage and its upper bound from the disks. -/
private def totals (c : Case) (P : Prices) :=
  (c.p, c.q, c.edges, total (weight P) (cutsOf c),
   2*P.bandCap*c.edges + squareBound P*c.squares + fee P)

#eval [totals c12e13 c12e13Prices, totals c22e13 c22e13Prices,
       totals c22e14 c22e14Prices, totals c23e16 c23e16Prices, totals c23e17 c23e17Prices]
#print axioms exclude
#print axioms five_cases_excluded
end AK3.Final

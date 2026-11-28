import Certificate
import Data

namespace AK3.Final

private theorem ofAll {n : Nat} {f : Nat → Bool} (h : allN n f) :
    ∀ i < n, f i := fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

private def check (c : Case) (P : Prices) : Bool :=
  allN 338 (bandCheck inputs P) && allN inputs.palette.size (triangleCheck inputs P) &&
  allN 338 (squareCheck inputs P) && allN 54 (fun i => (cutsOf c).count i ≤ 1) && strictGap P c

private theorem ofCheck {c : Case} {P : Prices} (ok : check c P) :
    ¬ Nonempty (Diagram inputs c) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨b,t⟩,s⟩,m⟩,g⟩ := ok
  exact exclude (P := P) ⟨ofAll b,ofAll t,ofAll s,fun i hi => of_decide_eq_true (ofAll m i hi),g⟩

private theorem computed :
    [check c12e13 c12e13Prices, check c22e13 c22e13Prices, check c22e14 c22e14Prices,
     check c23e16 c23e16Prices, check c23e17 c23e17Prices] = List.replicate 5 true := by
  native_decide

/-- No phase-labelled band diagram exists for any of the five residual cases
    of ACC-P000040, on the six representative boundary tapes. -/
theorem five_cases_excluded (c : Case)
    (hc : c ∈ [c12e13,c22e13,c22e14,c23e16,c23e17]) : ¬ Nonempty (Diagram inputs c) := by
  have all := computed
  change [_ ,_ ,_ ,_ ,_] = [true,true,true,true,true] at all
  simp only [List.cons.injEq,and_true] at all
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h|h|h|h|h <;> subst c
  · exact ofCheck all.1
  · exact ofCheck all.2.1
  · exact ofCheck all.2.2.1
  · exact ofCheck all.2.2.2.1
  · exact ofCheck all.2.2.2.2

/-- Doubled cut weight required by coverage and its upper bound from the disks. -/
private def totals (c : Case) (P : Prices) :=
  (c.p, c.q, c.edges, total (weight P) (cutsOf c),
   2*P.bandCap*c.edges + squareBound P*c.squares + fee P)

#eval [totals c12e13 c12e13Prices, totals c22e13 c22e13Prices,
       totals c22e14 c22e14Prices, totals c23e16 c23e16Prices, totals c23e17 c23e17Prices]
#print axioms exclude
#print axioms five_cases_excluded
end AK3.Final

import AK3AlternatingSharedTriple
import MoveForcingSynthesis

namespace AK3.SSeven.Endpoint

open AK3.SSeven
open AK3.SSeven.Endpoint.AlternatingCenter
open AK3.SSeven.Endpoint.SubSynthesis
open AK3.SSeven.Endpoint.Weighted.ZeroCycle
open Verify.AtomicSemantics

set_option autoImplicit false

private theorem schedules_agree (ms : List Move) :
    rowSchedule ms = multiplicationSchedule ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      cases m <;> first
        | exact ih
        | exact congrArg (List.cons true) ih
        | exact congrArg (List.cons false) ih

/-- Compose the earlier endpoint alternative with an obstruction in a
receiving group. The integer search supplies the obstruction in the manuscript. -/
theorem eight_of_forward_obstruction {G : Type*} [Group G]
    (φ : Common →* G)
    (obstruction : ¬ ThreeConjugates (φ fC) (φ targetRow))
    (ms : List Move)
    (alternative : rowSchedule ms ∈ alternating ∨ 8 ≤ aCount ms + bCount ms)
    (run : wordRun ms (fWord, rWord) = inputPair) :
    8 ≤ aCount ms + bCount ms := by
  rcases alternative with schedule | bound
  · rw [schedules_agree] at schedule
    have alt : IsAlternatingSix ms := by
      simpa only [alternating, List.mem_cons, List.not_mem_nil, or_false, IsAlternatingSix]
        using schedule
    have run' : wordRun ms AK3.Class31Route.S = inputPair := by
      rw [exact_seed.1]
      exact run
    exact False.elim (no_alternating_six_of_triple_obstruction φ
      (Or.inl obstruction) ms alt run')
  · exact bound

#print axioms eight_of_forward_obstruction

end AK3.SSeven.Endpoint

import MoveForcingClose
import EndpointConclusion
import Lean.Util.CollectAxioms
namespace AK3.SSeven.Endpoint.SubSynthesis
open Verify.AtomicSemantics AK3.SSeven
theorem fixed_endpoint_alternating_or_eight (ms : List Move)
    (run : wordRun ms (fWord,rWord) = inputPair) :
    ((aCount ms = 3 ∧ bCount ms = 3 ∧ aCount ms + bCount ms = 6 ∧
      rowSchedule ms ∈ alternating) ∨ 8 ≤ aCount ms + bCount ms) :=
  fixed_endpoint_alternating_or_eight_of_nonconjugate fixed_not_signed ms run
open Lean in
run_cmd do
  let a ← Lean.collectAxioms ``fixed_endpoint_alternating_or_eight
  unless a.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "Unexpected axioms {a}"
#print axioms fixed_endpoint_alternating_or_eight
end AK3.SSeven.Endpoint.SubSynthesis
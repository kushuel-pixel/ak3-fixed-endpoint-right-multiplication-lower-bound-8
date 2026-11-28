import AlternatingCenter
import Mathlib.Tactic.Group

namespace AK3.SSeven.Endpoint.Weighted.ZeroCycle

open AK3.SSeven.Endpoint.AlternatingCenter
open Verify.AtomicSemantics

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def ThreeConjugates {G : Type*} [Group G] (basis goal : G) : Prop :=
  ∃ d h k : G, (d * basis * d⁻¹) * (h * basis * h⁻¹) *
    (k * basis⁻¹ * k⁻¹) = goal

theorem ThreeConjugates.map {G H : Type*} [Group G] [Group H]
    (φ : G →* H) {basis goal : G} (S : ThreeConjugates basis goal) :
    ThreeConjugates (φ basis) (φ goal) := by
  obtain ⟨d, h, k, E⟩ := S
  exact ⟨φ d, φ h, φ k, by simpa only [map_mul, map_inv] using congrArg φ E⟩

private theorem height_mul' (u v : Common) : heightC (u * v) = heightC u + heightC v :=
  congrArg Multiplicative.toAdd (commonY.map_mul u v)

private theorem height_inv' (u : Common) : heightC u⁻¹ = -heightC u :=
  congrArg Multiplicative.toAdd (commonY.map_inv u)

private theorem height_conj' {u v : Common} (H : IsConj u v) : heightC u = heightC v :=
  congrArg Multiplicative.toAdd (isConj_iff_eq.mp (commonY.map_isConj H))

private theorem conjugacy_inverse {u v : Common} (H : IsConj u v) : IsConj u⁻¹ v⁻¹ := by
  obtain ⟨c, C⟩ := isConj_iff.mp H
  refine isConj_iff.mpr ⟨c, ?_⟩
  rw [← C]
  group

private theorem signed_inv' {g u : Common} (H : Signed g u) : Signed g u⁻¹ := by
  rcases H with H | H
  · exact Or.inr (conjugacy_inverse H)
  · exact Or.inl (by simpa only [inv_inv] using conjugacy_inverse H)

private theorem signed_triple_to_goal {g a v p q r : Common}
    (G : heightC g = -1) (A : heightC a = -1)
    (V : IsConj v a) (P : Signed g p) (Q : Signed g q) (R : Signed g r)
    (E : p * q * r = v) : ThreeConjugates g a := by
  obtain ⟨c, C⟩ := isConj_iff.mp V
  have sum : heightC p + heightC q + heightC r = -1 := by
    rw [← height_mul', ← height_mul', E, height_conj' V, A]
  rcases P with P | P <;> rcases Q with Q | Q <;> rcases R with R | R
  all_goals
    have hp := height_conj' P
    have hq := height_conj' Q
    have hr := height_conj' R
    simp only [height_inv', G] at hp hq hr
    try omega
  all_goals
    obtain ⟨x, X⟩ := isConj_iff.mp P.symm
    obtain ⟨y, Y⟩ := isConj_iff.mp Q.symm
    obtain ⟨z, Z⟩ := isConj_iff.mp R.symm
  · refine ⟨c * x, c * y, c * z, ?_⟩
    calc
      _ = c * ((x*g*x⁻¹) * (y*g*y⁻¹) * (z*g⁻¹*z⁻¹)) * c⁻¹ := by group
      _ = _ := by rw [X, Y, Z, E, C]
  · refine ⟨c * x, c * q * z, c * y, ?_⟩
    calc
      _ = c * ((x*g*x⁻¹) * q * (z*g*z⁻¹) * q⁻¹ * (y*g⁻¹*y⁻¹)) * c⁻¹ := by group
      _ = c * (p * q * r) * c⁻¹ := by rw [X, Z, Y]; group
      _ = _ := by rw [E, C]
  · refine ⟨c * p * y, c * p * z, c * x, ?_⟩
    calc
      _ = c * (p * (y*g*y⁻¹) * p⁻¹ * p * (z*g*z⁻¹) * p⁻¹ * (x*g⁻¹*x⁻¹)) * c⁻¹ := by group
      _ = c * (p * q * r) * c⁻¹ := by rw [X, Y, Z]; group
      _ = _ := by rw [E, C]

private theorem signed_target_triple {g a v p q r : Common}
    (G : heightC g = -1) (A : heightC a = -1)
    (V : Signed a v) (P : Signed g p) (Q : Signed g q) (R : Signed g r)
    (E : p * q * r = v) : ThreeConjugates g a := by
  rcases V with V | V
  · exact signed_triple_to_goal G A V P Q R E
  · have V' : IsConj v⁻¹ a := by simpa only [inv_inv] using conjugacy_inverse V
    exact signed_triple_to_goal G A V' (signed_inv' R) (signed_inv' Q) (signed_inv' P)
      (by rw [← E, mul_inv_rev, mul_inv_rev, mul_assoc])

theorem central_transition_forces_both_triples {p w t : Common}
    (H : CentralTransition p w t) :
    ThreeConjugates fC targetRow ∧ ThreeConjugates targetRow fC := by
  obtain ⟨F, A, FW, AW, E⟩ := H
  have reduced (v : Common) (e : t = p * v) (V : TwoFactors fC v)
      (W : TwoFactors targetRow v) :
      ThreeConjugates fC targetRow ∧ ThreeConjugates targetRow fC := by
    obtain ⟨u, s, U, S, J⟩ := V
    obtain ⟨k, l, K, L, M⟩ := W
    constructor
    · exact signed_target_triple ey_f ey_a A F U S (by rw [mul_assoc, ← J, ← e])
    · exact signed_target_triple ey_a ey_f F A (signed_inv' L) (signed_inv' K)
        (by rw [e, M]; group)
  rcases E with E | E
  · exact reduced w E FW AW
  · exact reduced w⁻¹ E (two_inv_iff.mpr FW) (two_inv_iff.mpr AW)

/-- A single one of the two constant-boundary obstructions in any receiving
group rules out both alternating-six schedules, with all central heights. -/
theorem no_alternating_six_of_triple_obstruction {G : Type*} [Group G]
    (φ : Common →* G)
    (obstruction : ¬ ThreeConjugates (φ fC) (φ targetRow) ∨
      ¬ ThreeConjugates (φ targetRow) (φ fC))
    (ms : List Move) (P : IsAlternatingSix ms) :
    wordRun ms AK3.Class31Route.S ≠ inputPair := by
  intro H
  rw [exact_seed.1] at H
  have run : groupRun ms fixedStart = fixedEnd :=
    (eval_wordRun ms (fWord, rWord)).symm.trans (congrArg evalState H)
  obtain ⟨p, w, t, E⟩ := alternating_shared_center ms run P
  obtain ⟨U, V⟩ := central_transition_forces_both_triples E
  rcases obstruction with N | N
  · exact N (U.map φ)
  · exact N (V.map φ)

open Lean in
run_cmd do
  for n in [``central_transition_forces_both_triples, ``no_alternating_six_of_triple_obstruction] do
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms: {axioms}"

#print axioms no_alternating_six_of_triple_obstruction

end AK3.SSeven.Endpoint.Weighted.ZeroCycle

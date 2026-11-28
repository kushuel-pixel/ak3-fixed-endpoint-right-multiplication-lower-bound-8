import AK3AlternatingHeightKernel

namespace AK3.SSeven.Endpoint.Weighted.ZeroCycle

open AK3.SSeven.Endpoint.AlternatingCenter
open AK3.SSeven.Endpoint.Weighted.ReturnCheck
open Verify.AtomicSemantics
open scoped commutatorElement

set_option autoImplicit false
set_option maxRecDepth 16000

private theorem fixed_conjugate_label {c g : Common} (C : base c 0 = 0) (G : base g 0 = 0) :
    label (c * g * c⁻¹) 0 = label c 0 * label g 0 * (label c 0)⁻¹ := by
  have I := label_inverse c 0
  rw [C] at I
  rw [label_mul, label_mul, base_mul, C, G, I]

private theorem commutator_of_fixed_triple {G : Type*} [Group G] (v c d e : G)
    (H : (c*v*c⁻¹) * (d*v*d⁻¹) * (e*v⁻¹*e⁻¹) = 1) :
    ∃ p q : G, v = ⁅p,q⁆ := by
  let p := e⁻¹ * c
  let q := e⁻¹ * d
  have E : v = (p*v*p⁻¹) * (q*v*q⁻¹) := by
    calc
      v = e⁻¹ * (1 : G) * e * v := by group
      _ = _ := by rw [← H]; dsimp only [p, q]; group
  have P : p*v*p⁻¹ = v*(q*v*q⁻¹)⁻¹ := by
    calc
      _ = ((p*v*p⁻¹) * (q*v*q⁻¹)) * (q*v*q⁻¹)⁻¹ := by group
      _ = _ := by rw [← E]
  refine ⟨p⁻¹*v*p, p⁻¹*q*p, ?_⟩
  rw [commutatorElement_def]
  calc
    v = p⁻¹ * (p*v*p⁻¹) * p := by group
    _ = p⁻¹ * (v*(q*v*q⁻¹)⁻¹) * p := by rw [P]
    _ = _ := by group

/-- The reverse zero-translation orbit would make the fixed label a commutator. -/
theorem reverse_zero_triple_forces_commutator (T : AffineTripleAt alignedA fC 0 0) :
    ∃ p q : Qf, label alignedA 0 = ⁅p,q⁆ := by
  obtain ⟨c,d,e,C,D,E,H⟩ := T
  have C0 : base c 0 = 0 := by simpa using C 0
  have D0 : base d 0 = 0 := by simpa using D 0
  have E0 : base e 0 = 0 := by simpa using E 0
  have A0 : base alignedA 0 = 0 := by rw [aligned_base, mul_zero]
  have Ainv0 : base alignedA⁻¹ 0 = 0 := by rw [inverse_double alignedA aligned_base, mul_zero]
  have F0 : label fC 0 = 1 := congrArg Prod.snd (f_fiber 1)
  have cb : base (c*alignedA*c⁻¹) 0 = 0 := by
    have I := congrArg (base c⁻¹) C0
    rw [← base_mul, mul_inv_cancel, base_one] at I
    rw [base_mul, base_mul, C0, A0, ← I]
  have db : base (d*alignedA*d⁻¹) 0 = 0 := by
    have I := congrArg (base d⁻¹) D0
    rw [← base_mul, mul_inv_cancel, base_one] at I
    rw [base_mul, base_mul, D0, A0, ← I]
  have L := congrArg (fun w : Common => label w 0) H
  change label ((c*alignedA*c⁻¹) * (d*alignedA*d⁻¹) * (e*alignedA⁻¹*e⁻¹)) 0 = label fC 0 at L
  rw [label_mul, label_mul, cb, base_mul (c*alignedA*c⁻¹) (d*alignedA*d⁻¹), cb, db, F0,
    fixed_conjugate_label C0 A0, fixed_conjugate_label D0 A0,
    fixed_conjugate_label E0 Ainv0, label_inv_at, Ainv0] at L
  exact commutator_of_fixed_triple _ _ _ _ L

private theorem run_gives_reverse_triple (ms : List Move) (P : IsAlternatingSix ms)
    (H : wordRun ms AK3.Class31Route.S = inputPair) : ThreeConjugates alignedA fC := by
  rw [exact_seed.1] at H
  have run : groupRun ms fixedStart = fixedEnd :=
    (eval_wordRun ms (fWord, rWord)).symm.trans (congrArg evalState H)
  obtain ⟨p,w,t,T⟩ := alternating_shared_center ms run P
  obtain ⟨c,d,e,F⟩ := (central_transition_forces_both_triples T).2
  let x := commonMap Verify.x
  have J : targetRow = x*alignedA*x⁻¹ := original_a_aligned
  refine ⟨c*x,d*x,e*x,?_⟩
  calc
    _ = (c*(x*alignedA*x⁻¹)*c⁻¹) * (d*(x*alignedA*x⁻¹)*d⁻¹) *
        (e*(x*alignedA*x⁻¹)⁻¹*e⁻¹) := by group
    _ = _ := by rw [← J]; exact F

/-- Whole-run necessity of the two normalized equations, with independent witnesses. -/
theorem alternating_six_requires_paired_equations {G : Type*} [Group G]
    (φ : Common →* G) (Y : yQ ≠ 1)
    (N : ¬ ∃ p q : Qf, label alignedA 0 = ⁅p,q⁆)
    (ms : List Move) (P : IsAlternatingSix ms) (H : wordRun ms AK3.Class31Route.S = inputPair) :
    ReceivedAffineEquation φ zeroHeightSheetKernel fC alignedA ∧
      ReceivedAffineEquation φ zeroHeightSheetKernel alignedA fC := by
  constructor
  · exact (received_equation_iff_zero_height_kernel φ).mp
      (source_triple_gives_received_equation φ (alternating_six_requires_single_affine_triple Y ms P H))
  · rcases affine_triple_two_orbits aligned_base f_base (run_gives_reverse_triple ms P H) with Z | T
    · exact False.elim (N (reverse_zero_triple_forces_commutator Z))
    · exact (received_affine_equation_iff_zero_height_kernel φ aligned_base aligned_height).mp
        (affine_triple_gives_received_equation φ T)

/-- Failure of either direction suffices, in any receiving group. -/
theorem no_alternating_six_of_paired_equations {G : Type*} [Group G]
    (φ : Common →* G) (Y : yQ ≠ 1)
    (N : ¬ ∃ p q : Qf, label alignedA 0 = ⁅p,q⁆)
    (O : ¬ ReceivedAffineEquation φ zeroHeightSheetKernel fC alignedA ∨
      ¬ ReceivedAffineEquation φ zeroHeightSheetKernel alignedA fC)
    (ms : List Move) (P : IsAlternatingSix ms) : wordRun ms AK3.Class31Route.S ≠ inputPair := by
  intro H
  obtain ⟨F, A⟩ := alternating_six_requires_paired_equations φ Y N ms P H
  exact O.elim (fun notF => notF F) (fun notA => notA A)

open Lean in
run_cmd do
  for n in [``reverse_zero_triple_forces_commutator, ``alternating_six_requires_paired_equations,
      ``no_alternating_six_of_paired_equations] do
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms: {axioms}"

#print axioms reverse_zero_triple_forces_commutator
#print axioms alternating_six_requires_paired_equations
#print axioms no_alternating_six_of_paired_equations

end AK3.SSeven.Endpoint.Weighted.ZeroCycle

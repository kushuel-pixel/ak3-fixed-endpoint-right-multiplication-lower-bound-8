import Model

namespace AK3.Final

def testBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => test n && testBelow test n

def allN (n : Nat) (test : Nat → Bool) := testBelow test n

theorem getAll {n i : Nat} {f : Nat → Bool} (h : allN n f) (hi : i < n) : f i :=
  by
    induction n with
    | zero => omega
    | succ n ih =>
      change (f n && testBelow f n) = true at h
      simp only [Bool.and_eq_true] at h
      by_cases heq : i = n
      · simpa [heq] using h.1
      · exact ih h.2 (by omega)

def triangleCheck (I : Inputs) (P : Prices) (a : Nat) : Bool :=
  allN I.paletteSize fun b =>
    (I.palette a).kind != (I.palette b).kind || allN I.paletteSize fun c =>
    (I.palette b).kind != (I.palette c).kind || allN 3 fun s => allN 3 fun t =>
    let u := (6 - (s+t)) % 3
    !identity3 (I.palette a) (I.palette b) (I.palette c) s t u ||
    decide (rawAngle P a b s + rawAngle P b c t + rawAngle P c a u ≤ 0)

def outgoing (P : Prices) (i : Nat) : List Turn :=
  (P.cheap i).map fun (k,_) => ⟨i,k/3,k%3⟩

def fee (P : Prices) : Int := if P.markNine then P.threshold+1 else 0
def nines (ts : List Turn) : Nat := (ts.map Turn.src).count 9
def squareBound (P : Prices) : Int := 8*P.angleCap - (P.threshold+1 : Nat)

def enough (P : Prices) (a b c d : Turn) : Bool :=
  decide ((P.threshold+1 : Nat) ≤
    cost P a + cost P b + cost P c + cost P d +
    (if P.markNine && [a.src,b.src,c.src,d.src].contains 9 then P.threshold+1 else 0))

def squareCheck (I : Inputs) (P : Prices) (i : Nat) : Bool :=
  (outgoing P i).all fun a => (outgoing P a.dst).all fun b =>
  (outgoing P b.dst).all fun c => (outgoing P c.dst).all fun d =>
    !closed4 I a b c d || enough P a b c d

def bandCheck (I : Inputs) (P : Prices) (i : Nat) : Bool :=
  allN 338 fun j => (bandsAt I i j).all (bandOK I P)

def strictGap (P : Prices) (c : Case) : Bool :=
  decide (2*P.bandCap*c.edges + squareBound P*c.squares + fee P <
    total (weight P) (cutsOf c))

structure Checked (I : Inputs) (P : Prices) (c : Case) : Prop where
  bands : ∀ i < 338, bandCheck I P i
  triangles : ∀ i < I.paletteSize, triangleCheck I P i
  squares : ∀ i < 338, squareCheck I P i
  markedCuts : ∀ i < 54, (cutsOf c).count i ≤ 1
  gap : strictGap P c

private theorem lookup_mem {l : List (Nat × Nat)} {k n : Nat} (h : lookup (n+1) k l ≤ n) :
    ∃ v, (k,v) ∈ l := by
  induction l with
  | nil => simp [lookup] at h; omega
  | cons p ps ih =>
    rcases p with ⟨j,v⟩
    by_cases hj : k = j
    · exact ⟨v, by simp [hj]⟩
    · obtain ⟨w,hw⟩ := ih (by simpa [lookup,hj] using h)
      exact ⟨w,List.mem_cons_of_mem _ hw⟩

private theorem inOutgoing {P : Prices} {t : Turn} (hs : t.phase < 3)
    (h : cost P t ≤ P.threshold) : t ∈ outgoing P t.src := by
  obtain ⟨v,hv⟩ := lookup_mem h
  apply List.mem_map.mpr
  refine ⟨(_,v),hv,?_⟩
  cases t with
  | mk i j s => simp_all <;> congr 1 <;> omega

private theorem tri_le {I : Inputs} {P : Prices} {c : Case} (C : Checked I P c)
    (r : Triangle) (h : r.Valid I) : total (value I P) r.turns ≤ 0 := by
  rcases h with ⟨hi,hj,hk,hs,ht,hu,hid⟩
  simp only [color] at hid
  have laws := hid
  simp only [identity3,Bool.and_eq_true,beq_iff_eq] at laws
  obtain ⟨⟨⟨ab,bc⟩,phase⟩,_⟩ := laws
  have hu' : (6 - (r.s + r.t)) % 3 = r.u := by omega
  have h1 := getAll (C.triangles _ hi) hj
  simp [ab] at h1
  have h2 := getAll h1 hk
  simp [bc] at h2
  have h3 := getAll (n := 3) (i := r.s) h2 hs
  have check := getAll (n := 3) (i := r.t) h3 ht
  simp only [hu', hid, Bool.not_true, Bool.false_or, decide_eq_true_eq] at check
  simp only [Triangle.turns,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  exact Int.le_trans (Int.add_le_add (Int.min_le_left ..)
    (Int.add_le_add (Int.min_le_left ..) (Int.min_le_left ..))) (by dsimp only; omega)

private theorem square_enough {I : Inputs} {P : Prices} {cfg : Case} (C : Checked I P cfg)
    (r : Square) (h : r.Valid I)
    (unique : ((r.turns.map Turn.src).filter (· < 54)).Nodup) : enough P r.a r.b r.c r.d := by
  obtain ⟨hi,hp,hrim⟩ := h
  have hcl : closed4 I r.a r.b r.c r.d := by simp [closed4,hrim]; exact unique
  by_cases ha : cost P r.a ≤ P.threshold
  <;> by_cases hb : cost P r.b ≤ P.threshold
  <;> by_cases hc : cost P r.c ≤ P.threshold
  <;> by_cases hd : cost P r.d ≤ P.threshold
  all_goals try (apply decide_eq_true; omega)
  have links := hrim
  simp only [rim4,Bool.and_eq_true,beq_iff_eq] at links
  obtain ⟨⟨⟨⟨ab,bc⟩,cd⟩,_⟩,_⟩ := links
  have mem (t : Turn) (hm : t ∈ r.turns) (hw : cost P t ≤ P.threshold) :=
    inOutgoing (hp _ hm) hw
  have aa := mem r.a (by simp [Square.turns]) ha
  have bb := mem r.b (by simp [Square.turns]) hb
  have cc := mem r.c (by simp [Square.turns]) hc
  have dd := mem r.d (by simp [Square.turns]) hd
  rw [← ab] at bb
  rw [← bc] at cc
  rw [← cd] at dd
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (C.squares _ hi) r.a aa) r.b bb) r.c cc) r.d dd
  simpa only [hcl,Bool.not_true,Bool.false_or] using chk

private theorem fee_nonneg (P : Prices) : 0 ≤ fee P := by
  unfold fee; split <;> omega

private theorem sq_le {I : Inputs} {P : Prices} {c : Case} (C : Checked I P c)
    (r : Square) (h : r.Valid I)
    (unique : ((r.turns.map Turn.src).filter (· < 54)).Nodup) :
    total (value I P) r.turns ≤ squareBound P + fee P * nines r.turns := by
  have hc := square_enough C r h unique
  simp only [enough,decide_eq_true_eq] at hc
  have hv (t : Turn) : value I P t ≤ 2 * P.angleCap - (cost P t : Int) := Int.min_le_right ..
  have sumle := Int.add_le_add (hv r.a) (Int.add_le_add (hv r.b) (Int.add_le_add (hv r.c) (hv r.d)))
  simp only [Square.turns,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  unfold squareBound
  let xs := [r.a.src,r.b.src,r.c.src,r.d.src]
  change _ ≤ _ + fee P * (xs.count 9 : Int)
  by_cases yes : P.markNine && xs.contains 9
  · have hm : P.markNine = true ∧ xs.contains 9 = true := by simpa using yes
    have pos : 0 < xs.count 9 := List.count_pos_iff.mpr (List.contains_iff_mem.mp hm.2)
    have more : fee P * 1 ≤ fee P * (xs.count 9 : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (fee_nonneg P)
    change (P.markNine && [r.a.src,r.b.src,r.c.src,r.d.src].contains 9) = true at yes
    rw [ite_eq_left yes] at hc
    simp [fee,hm.1] at more ⊢
    omega
  · change ¬ (P.markNine && [r.a.src,r.b.src,r.c.src,r.d.src].contains 9) = true at yes
    rw [ite_eq_right yes] at hc
    have : 0 ≤ fee P * (xs.count 9 : Int) := Int.mul_nonneg (fee_nonneg P) (by omega)
    omega

private theorem total_append (f : α → Int) (a b : List α) :
    total f (a++b) = total f a + total f b := by simp [total]

private theorem total_perm (f : α → Int) {a b : List α} (h : a.Perm b) :
    total f a = total f b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ x y => exact x.trans y

private theorem markedCorners {I : Inputs} {P : Prices} {c : Case} (C : Checked I P c)
    (D : Diagram I c) (i : Nat) (hi : i < 54) :
    ((D.squares.flatMap Square.turns).map Turn.src).count i ≤ 1 := by
  have bound (bs : List Band) :
      ((bs.flatMap fun b => [b.a,b.b]).map Turn.src).count i ≤ (bs.flatMap Band.cuts).count i := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.map_append,List.count_append]
      have extra := (List.sublist_append_left [b.a.src,b.b.src] b.interior).count_le i
      change [b.a.src,b.b.src].count i + _ ≤ (b.a.src :: b.b.src :: b.interior).count i + _
      change [b.a.src,b.b.src].count i ≤ (b.a.src :: b.b.src :: b.interior).count i at extra
      omega
  have inc := (D.incident.map Turn.src).count_eq (a := i)
  have cov := D.covered.count_eq (a := i)
  simp only [List.map_append,List.count_append] at inc
  have := C.markedCuts _ hi
  have := bound D.bands
  omega

private theorem uniqueSquare {I : Inputs} {P : Prices} {c : Case} (C : Checked I P c)
    (D : Diagram I c) (r : Square) (hr : r ∈ D.squares) :
    ((r.turns.map Turn.src).filter (· < 54)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro i
  by_cases hi : i < 54
  · rw [List.count_filter (p := fun j : Nat => decide (j < 54)) (a := i) (by simpa)]
    obtain ⟨pre,post,heq⟩ := List.append_of_mem hr
    have h := markedCorners C D i hi
    rw [heq] at h
    simp only [List.flatMap_append,List.flatMap_cons,List.map_append,List.count_append] at h
    omega
  · rw [List.count_eq_zero.mpr (by simp [hi])]
    decide

theorem exclude {I : Inputs} {P : Prices} {c : Case} (C : Checked I P c) : ¬ Nonempty (Diagram I c) := by
  rintro ⟨D⟩
  have hb (bs : List Band) (hh : ∀ b ∈ bs, bandOK I P b) :
      total (weight P) (bs.flatMap Band.cuts) ≤
      2*P.bandCap*bs.length + total (value I P) (bs.flatMap fun b => [b.a,b.b]) := by
    induction bs with
    | nil => simp [total]
    | cons b bs ih =>
      have h := hh b (by simp)
      simp only [bandOK,decide_eq_true_eq] at h
      have t := ih (fun x hx => hh x (by simp [hx]))
      simp only [List.flatMap_cons,total_append,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
      simp [total] at *; omega
  have ht (rs : List Triangle) (hh : ∀ r ∈ rs, r.Valid I) :
      total (value I P) (rs.flatMap Triangle.turns) ≤ 0 := by
    induction rs with
    | nil => simp [total]
    | cons r rs ih =>
      rw [List.flatMap_cons,total_append]
      have := tri_le C r (hh _ (by simp))
      have := ih (fun x hx => hh x (by simp [hx])); omega
  have hs (rs : List Square) (hh : ∀ r ∈ rs, r ∈ D.squares) :
      total (value I P) (rs.flatMap Square.turns) ≤
      squareBound P * rs.length + fee P * nines (rs.flatMap Square.turns) := by
    induction rs with
    | nil => simp [total,nines]
    | cons r rs ih =>
      have mem := hh r (by simp)
      have h := sq_le C r (D.squareValid r mem) (uniqueSquare C D r mem)
      have t := ih (fun x hx => hh x (by simp [hx]))
      simp only [List.flatMap_cons,total_append,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
      simp only [nines,List.map_append,List.count_append,Int.natCast_add,Int.mul_add] at *
      omega
  have bands := hb D.bands (by
    intro b h
    obtain ⟨i,hi,hm⟩ := D.admissible b h
    obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hm
    exact List.all_eq_true.mp (getAll (C.bands i hi) (List.mem_range.mp hj)) b hb)
  rw [total_perm _ D.covered,total_perm _ D.incident,total_append,D.bandCount] at bands
  have sqs := hs D.squares (fun _ h => h)
  rw [D.squareCount] at sqs
  have tris := ht D.triangles D.triangleValid
  have atMost : fee P * (nines (D.squares.flatMap Square.turns) : Int) ≤ fee P * 1 :=
    Int.mul_le_mul_of_nonneg_left (by have := markedCorners C D 9 (by decide); unfold nines; omega) (fee_nonneg P)
  have gap := C.gap
  simp only [strictGap,decide_eq_true_eq] at gap
  omega

end AK3.Final

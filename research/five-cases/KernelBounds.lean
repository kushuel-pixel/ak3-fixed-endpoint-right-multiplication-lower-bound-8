import Certificate
import Data

namespace AK3.Final

/-- A half-open interval of successful checks. Separate proofs for adjacent
    intervals let the kernel release its reduction cache between them. -/
def Span (f : Nat → Bool) (start len : Nat) : Prop :=
  ∀ i, start ≤ i → i < start + len → f i = true

theorem spanOfCheck {f : Nat → Bool} {start len : Nat}
    (h : allN len (fun j => f (start+j))) : Span f start len := by
  intro i lo hi
  have eq : start + (i-start) = i := by omega
  simpa [eq] using getAll (i := i-start) h (by omega)

theorem spanSingle {f : Nat → Bool} {i : Nat} (h : f i) : Span f i 1 := by
  intro j lo hi
  simpa [show j = i by omega] using h

theorem spanJoin {f : Nat → Bool} {start n m : Nat}
    (a : Span f start n) (b : Span f (start+n) m) : Span f start (n+m) := by
  intro i lo hi
  by_cases split : i < start+n
  · exact a i lo split
  · exact b i (by omega) (by omega)

theorem allOfPoint {f : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = true) : allN n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

def prices := [c12e13Prices, c22e13Prices, c22e14Prices, c23e16Prices, c23e17Prices]

def jointBand (i j : Nat) : Bool :=
  (bandsAt inputs i j).all fun b => prices.all fun P => bandOK inputs P b

def jointRow (i : Nat) := allN 338 (jointBand i)

theorem rowOfSpan {i : Nat} (h : Span (jointBand i) 0 338) : jointRow i :=
  allOfPoint (fun j hj => h j (by omega) (by omega))

theorem bandsOfJoint (h : Span jointRow 0 338) {P : Prices} (hp : P ∈ prices) :
    ∀ i < 338, bandCheck inputs P i := by
  intro i hi
  apply allOfPoint
  intro j hj
  have hh := getAll (n := 338) (f := jointBand i) (h i (by omega) (by omega)) hj
  apply List.all_eq_true.mpr
  intro b hb
  exact List.all_eq_true.mp (List.all_eq_true.mp hh b hb) P hp

end AK3.Final

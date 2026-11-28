import Std

/- The six boundary representatives have lengths 4,4,4,42,142,142.
   Distinct ordinary boundaries of the same sign project to the same tape. -/
namespace AK3.Final

structure Color where
  kind : Nat -- 0 for C15, 1 for Aff21
  exponent : Nat
  deriving Inhabited, Repr

structure Inputs where
  palette : Array Color
  colors : Array Nat
  heights : Array Nat

structure Case where
  p : Nat
  q : Nat
  edges : Nat
  squares : Nat
  deriving DecidableEq, Repr

structure Prices where
  weights : Array Int
  angles : Array (Array Int)
  -- Per source cut, pairs of (3 * destination + phase, square cost).
  cheap : Array (List (Nat × Nat))
  bandCap : Int
  angleCap : Int
  threshold : Nat
  markNine : Bool

def face (i : Nat) : Nat :=
  if i < 4 then 0 else if i < 8 then 1 else if i < 12 then 2
  else if i < 54 then 3 else if i < 196 then 4 else 5

def lo (f : Nat) : Nat := (#[0,4,8,12,54,196] : Array Nat)[f]!
def size (f : Nat) : Nat := (#[4,4,4,42,142,142] : Array Nat)[f]!
def advance (i k : Nat) : Nat :=
  let f := face i
  lo f + (i - lo f + k) % size f
def prev (i : Nat) : Nat := advance i (size (face i) - 1)
def color (I : Inputs) (i : Nat) := I.palette[I.colors[i]!]!
def rot (s : Nat) : Nat := (#[1,4,2] : Array Nat)[s % 3]!
def factor (kind s : Nat) := if kind == 0 then 1 else rot s
def modulus (kind : Nat) := if kind == 0 then 5 else 7

/-- Transport a phase across one bigon, right syllable times phase times left syllable. -/
def transport (I : Inputs) (i j s : Nat) : Option Nat :=
  let a := color I i
  let b := color I j
  let t := I.heights[j]!
  if a.kind == b.kind && (b.exponent + factor a.kind (t+s) * a.exponent) % modulus a.kind == 0
  then some ((t+s+I.heights[i]!)%3) else none

def circuit (I : Inputs) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, s => some s
  | k+1, i, j, s => (transport I i (prev j) s).bind (circuit I k (advance i 1) (prev j))

def canceled (I : Inputs) (i j s : Nat) : Bool :=
  let f := face i
  let g := face j
  ((f < 2 && g == 2) || (f == 4 && g == 5)) &&
    circuit I (size f) i j s == some s

structure Turn where
  src : Nat
  dst : Nat
  phase : Nat
  deriving Inhabited, DecidableEq, Repr

structure Band where
  a : Turn
  b : Turn
  interior : List Nat
  deriving Inhabited, Repr

/-- Cuts are indexed by the preceding syllable. The two exposed ends therefore
    appear literally in the cover, even after folding the ordinary copies. -/
def Band.cuts (b : Band) := b.a.src :: b.b.src :: b.interior

/-- Both ends are read from the same phase transport. The cut list records both
    sides, including the intermediate bigons. -/
def extend (I : Inputs) (first : Turn) : Nat → Nat → Nat → Nat → List Nat → List Band
  | 0, _, _, _, _ => []
  | k+1, i, j, s, covered =>
    if canceled I i j s then [] else
    let second := Turn.mk (prev j) i ((I.heights[prev j]! + s) % 3)
    let tail := match transport I i (prev j) s with
      | none => []
      | some t => extend I first k (advance i 1) (prev j) t (prev j :: i :: covered)
    ⟨first,second,covered⟩ :: tail

def bandsAt (I : Inputs) (i j : Nat) : List Band :=
  let f := face i
  let g := face j
  if g < f || (color I i).kind == (color I j).kind then [] else
  -- On ordinary tapes, allow distinct copies even for equal projected faces.
  let width := if f == g && f < 4 then ((j + size f - i) % size f + 1)/2
               else min (size f) (size g)
  [0,1,2].flatMap fun s =>
    extend I ⟨prev i,j,(I.heights[prev i]! + 3 - s)%3⟩ width i j s []

def bandRow (I : Inputs) (i : Nat) := (List.range 338).flatMap (bandsAt I i)

def cutsOf (c : Case) : List Nat :=
  (List.range 338).flatMap fun i =>
    List.replicate (if i < 54 then 1 else if i < 196 then c.p else c.q) i

def total {α} (w : α → Int) (xs : List α) : Int := (xs.map w).sum

def rawAngle (I : Inputs) (P : Prices) (a b s : Nat) : Int :=
  let x := I.palette[a]!
  let y := I.palette[b]!
  if (x.exponent + factor x.kind s * y.exponent) % modulus x.kind == 0
  then P.angleCap else P.angles[a]![3*b+s]!

def lookup (fallback key : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (k,v) :: rest => if key == k then v else lookup fallback key rest

def cost (P : Prices) (t : Turn) : Nat :=
  lookup (P.threshold + 1) (3*t.dst+t.phase) P.cheap[t.src]!

def value (I : Inputs) (P : Prices) (t : Turn) : Int :=
  min (2 * rawAngle I P I.colors[t.src]! I.colors[t.dst]! t.phase)
      (2 * P.angleCap - (cost P t : Int))

def weight (P : Prices) (i : Nat) : Int := 2 * P.weights[advance i 1]!
def bandOK (I : Inputs) (P : Prices) (b : Band) : Bool :=
  total (weight P) b.cuts ≤ 2 * P.bandCap + value I P b.a + value I P b.b

/-- Identity in the vertex group, with each corner followed by its arc phase. -/
def identity3 (x y z : Color) (s t u : Nat) : Bool :=
  x.kind == y.kind && y.kind == z.kind && (s+t+u)%3 == 0 &&
  (x.exponent + factor x.kind s * y.exponent +
    factor x.kind (s+t) * z.exponent) % modulus x.kind == 0

def identity4 (I : Inputs) (a b c d : Turn) : Bool :=
  let x := color I a.src
  let y := color I b.src
  let z := color I c.src
  let w := color I d.src
  x.kind == y.kind && y.kind == z.kind && z.kind == w.kind &&
  (a.phase+b.phase+c.phase+d.phase)%3 == 0 &&
  (x.exponent + factor x.kind a.phase * y.exponent +
   factor x.kind (a.phase+b.phase) * z.exponent +
   factor x.kind (a.phase+b.phase+c.phase) * w.exponent) % modulus x.kind == 0

def rim4 (I : Inputs) (a b c d : Turn) : Bool :=
  a.dst == b.src && b.dst == c.src && c.dst == d.src && d.dst == a.src &&
  identity4 I a b c d

def closed4 (I : Inputs) (a b c d : Turn) : Bool :=
  rim4 I a b c d && decide (([a.src,b.src,c.src,d.src].filter (· < 54)).Nodup)

structure Triangle where
  i : Nat
  j : Nat
  k : Nat
  s : Nat
  t : Nat
  u : Nat
  deriving Repr

def Triangle.turns (r : Triangle) : List Turn :=
  [⟨r.i,r.j,r.s⟩, ⟨r.j,r.k,r.t⟩, ⟨r.k,r.i,r.u⟩]

def Triangle.Valid (r : Triangle) (I : Inputs) : Prop :=
  I.colors[r.i]! < I.palette.size ∧ I.colors[r.j]! < I.palette.size ∧
  I.colors[r.k]! < I.palette.size ∧ r.s < 3 ∧ r.t < 3 ∧ r.u < 3 ∧
  identity3 (color I r.i) (color I r.j) (color I r.k) r.s r.t r.u

structure Square where
  a : Turn
  b : Turn
  c : Turn
  d : Turn
  deriving Repr

def Square.turns (r : Square) := [r.a,r.b,r.c,r.d]
def Square.Valid (r : Square) (I : Inputs) : Prop :=
  r.a.src < 338 ∧ (∀ x ∈ r.turns, x.phase < 3) ∧ rim4 I r.a r.b r.c r.d

/-- Necessary combinatorics of a compressed diagram. Multiplicities are retained
    when equal-sign ordinary boundaries project onto one representative tape. -/
structure Diagram (I : Inputs) (c : Case) where
  bands : List Band
  triangles : List Triangle
  squares : List Square
  admissible : ∀ b ∈ bands, ∃ i < 338, b ∈ bandRow I i
  covered : (bands.flatMap Band.cuts).Perm (cutsOf c)
  incident : (bands.flatMap fun b => [b.a,b.b]).Perm
    (triangles.flatMap Triangle.turns ++ squares.flatMap Square.turns)
  triangleValid : ∀ r ∈ triangles, r.Valid I
  squareValid : ∀ r ∈ squares, r.Valid I
  bandCount : bands.length = c.edges
  squareCount : squares.length = c.squares

end AK3.Final

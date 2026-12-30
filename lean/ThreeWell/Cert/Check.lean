import ThreeWell.Cert.TM
import ThreeWell.Cert.Generic

/-! The checker for one interval. -/

namespace ThreeWell.Cert

/-- Data for one interval `|t - t0| ≤ rho` (all numbers scaled by `2⁵⁶`, matrices `Y`, `Yd` by `2³⁰`). -/
structure Box where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  t : TM
  v : Vec5 TM
  free : List (Fin 5 × Fin 4)
  r : Nat
  Y : List (List Int)
  s : List TM
  rd : Nat
  Yd : List (List Int)
  m1 : Fin 4
  a : Fin 4
  b : Fin 4
  m : Fin 4
  n : Fin 4
  a' : Fin 4
  b' : Fin 4
  m' : Fin 4
  n' : Fin 4
  p : List Int
  q : List Int

/-- `∑ row_c f(c)` -/
def lsum : List Int → (Nat → TM) → Nat → TM
  | [], _, _ => 0
  | n :: ns, f, c => (f c).smul n + lsum ns f (c + 1)

/-- `∑_{c < n} f c` -/
def tsum (f : Nat → TM) : Nat → TM
  | 0 => 0
  | n + 1 => f n + tsum f n

abbrev Q30 : Int := 1073741824
def D30 : TM := (1 : TM).smul Q30

/-- `∑_b |(row · A)_b - δ_ab|` -/
def rowdev (row : List Int) (A : Nat → Nat → TM) (a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => (lsum row (fun c => A c b) 0 - (bif Nat.beq a b then D30 else 0)).bd + rowdev row A a b

/-- the hypotheses of the contraction lemma, with `q = 7/8` -/
def krawOK (n : Nat) (Y : List (List Int)) (A : Nat → Nat → TM) (E : Nat → TM) (r : Nat) : Nat → Bool
  | 0 => true
  | a + 1 =>
    let row := Y.getD a []
    Nat.beq row.length n && (Nat.ble (rowdev row A a n * 8) (7 * (1073741824 * 72057594037927936)) &&
      (Nat.ble ((lsum row E 0).bd * 8) (r * 1073741824) && krawOK n Y A E r a))

def V4.widen (x : V4 TM) (r : Nat) : V4 TM := ⟨x.a.widen r, x.b.widen r, x.c.widen r, x.d.widen r⟩
def Vec5.widen (x : Vec5 TM) (r : Nat) : Vec5 TM :=
  ⟨x.y.widen r, x.u.widen r, x.w.widen r, x.u'.widen r, x.w'.widen r⟩

def nz (x : TM) : Bool := x.pos || (0 - x).pos

def distinct4 (a b m n : Fin 4) : Bool := a != b && a != m && a != n && b != m && b != n && m != n

variable (B : Box)

/-- enclosure of the five vectors -/
def Box.V : Vec5 TM := B.v.widen (11 * B.r)
def Box.J (c b : Nat) : TM :=
  let ma := B.free.getD b (0, 0)
  Jcol (Fv B.i B.j B.k B.t B.V) (Cv B.i B.j B.k B.t B.V) B.t (wel B.i B.j B.k ma.1.val) (B.V.get ma.1.val) ma.2.val c
def Box.E0 : Nat → TM :=
  Evec (Fv B.i B.j B.k B.t B.v) (Cv B.i B.j B.k B.t B.v) (Wv B.v) B.t

def Box.M (c b : Nat) : TM :=
  grow B.t (pairK B.i B.j B.k c) (pairX B.V B.a B.b B.a' B.b' c) (pairY B.V c) b
def Box.s0 (b : Nat) : TM := B.s.getD b 0
def Box.res (c : Nat) : TM :=
  tsum (fun b => B.M c b * B.s0 b) 18 - ip (pairX B.V B.a B.b B.a' B.b' c) (pairY B.V c)
def Box.S (b : Nat) : TM := (B.s0 b).widen B.rd
def Box.H (k : Nat) : S4 TM := Hm B.S B.t k
def Box.P (a : Nat) : TM := (1 : TM).smul (B.p.getD a 0)
def Box.Q (a : Nat) : TM := (1 : TM).smul (B.q.getD a 0)
def Box.sepc (k : Nat) (x z : V4 TM) : TM := sep B.P B.Q B.t B.i k B.V.y x z

def Box.ok1 : Bool := krawOK 11 B.Y B.J B.E0 B.r 11
def Box.ok2 : Bool := krawOK 18 B.Yd B.M B.res B.rd 18
def Box.ok3 : Bool :=
  decide (B.i ≠ B.j ∧ B.i ≠ B.k ∧ B.j ≠ B.k) && distinct4 B.a B.b B.m B.n && distinct4 B.a' B.b' B.m' B.n' &&
  nz (B.V.y.get B.m1) && nz (minor B.V.u B.V.w B.m B.n) && nz (minor B.V.u' B.V.w' B.m' B.n')
def Box.ok4 : Bool :=
  let a := (B.m1 + 1 : Fin 4); let b := (B.m1 + 2 : Fin 4); let d := (B.m1 + 3 : Fin 4)
  ((B.H B.i).get a a).pos && (min2 (B.H B.i) a b).pos && (min3 (B.H B.i) a b d).pos &&
  ((B.H B.j).get B.a B.a).pos && (min2 (B.H B.j) B.a B.b).pos &&
  ((B.H B.k).get B.a' B.a').pos && (min2 (B.H B.k) B.a' B.b').pos
def Box.ok5 : Bool :=
  (B.sepc B.j B.V.u B.V.u).pos &&
  (B.sepc B.j B.V.u B.V.u * B.sepc B.j B.V.w B.V.w - B.sepc B.j B.V.u B.V.w * B.sepc B.j B.V.u B.V.w).pos &&
  (B.sepc B.k B.V.u' B.V.u').pos &&
  (B.sepc B.k B.V.u' B.V.u' * B.sepc B.k B.V.w' B.V.w' -
    B.sepc B.k B.V.u' B.V.w' * B.sepc B.k B.V.u' B.V.w').pos
def Box.ok6 : Bool :=
  let F := colsq (Fv B.i B.j B.k B.t B.V) B.i
  nz (F - 1) && nz (F - B.t * B.t)

def Box.ok : Bool := B.ok1 && (B.ok2 && (B.ok3 && (B.ok4 && (B.ok5 && B.ok6))))

end ThreeWell.Cert

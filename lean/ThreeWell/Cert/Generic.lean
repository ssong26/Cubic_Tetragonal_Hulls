import Mathlib

/-! The polynomial functions used by the checker, for an arbitrary number type `R`. They are evaluated both
with real numbers and with Taylor models. -/

namespace ThreeWell.Cert

structure V4 (R : Type) where
  a : R
  b : R
  c : R
  d : R

structure M33 (R : Type) where
  p00 : R
  p01 : R
  p02 : R
  p10 : R
  p11 : R
  p12 : R
  p20 : R
  p21 : R
  p22 : R

/-- symmetric `4 × 4` matrices -/
structure S4 (R : Type) where
  h00 : R
  h01 : R
  h02 : R
  h03 : R
  h11 : R
  h12 : R
  h13 : R
  h22 : R
  h23 : R
  h33 : R

/-- the five vectors `y_i, u_j, w_j, u_k, w_k` -/
structure Vec5 (R : Type) where
  y : V4 R
  u : V4 R
  w : V4 R
  u' : V4 R
  w' : V4 R

variable {R : Type}

def V4.get (x : V4 R) : Nat → R
  | 0 => x.a | 1 => x.b | 2 => x.c | _ => x.d

def Vec5.get (x : Vec5 R) : Nat → V4 R
  | 0 => x.y | 1 => x.u | 2 => x.w | 3 => x.u' | _ => x.w'

def M33.get (x : M33 R) : Nat → R
  | 0 => x.p00 | 1 => x.p01 | 2 => x.p02 | 3 => x.p10 | 4 => x.p11 | 5 => x.p12 | 6 => x.p20 | 7 => x.p21
  | _ => x.p22

def S4.get (h : S4 R) : Nat → Nat → R
  | 0, 0 => h.h00 | 0, 1 => h.h01 | 0, 2 => h.h02 | 0, _ => h.h03
  | 1, 0 => h.h01 | 1, 1 => h.h11 | 1, 2 => h.h12 | 1, _ => h.h13
  | 2, 0 => h.h02 | 2, 1 => h.h12 | 2, 2 => h.h22 | 2, _ => h.h23
  | _, 0 => h.h03 | _, 1 => h.h13 | _, 2 => h.h23 | _, _ => h.h33

variable [Add R] [Sub R] [Mul R]

/-- the symmetric bilinear form with `pol y y = P(y)` -/
def pol (x y : V4 R) : M33 R :=
  ⟨x.a * y.a + x.b * y.b - x.c * y.c - x.d * y.d,
   (x.b * y.c + x.c * y.b) - (x.a * y.d + x.d * y.a),
   (x.b * y.d + x.d * y.b) + (x.a * y.c + x.c * y.a),
   (x.b * y.c + x.c * y.b) + (x.a * y.d + x.d * y.a),
   x.a * y.a - x.b * y.b + x.c * y.c - x.d * y.d,
   (x.c * y.d + x.d * y.c) - (x.a * y.b + x.b * y.a),
   (x.b * y.d + x.d * y.b) - (x.a * y.c + x.c * y.a),
   (x.c * y.d + x.d * y.c) + (x.a * y.b + x.b * y.a),
   x.a * y.a - x.b * y.b - x.c * y.c + x.d * y.d⟩

def ip (x y : V4 R) : R := x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d

/-- `P U_k` -/
def sc (k : Nat) (t : R) (P : M33 R) : M33 R :=
  match k with
  | 0 => ⟨P.p00 * t, P.p01, P.p02, P.p10 * t, P.p11, P.p12, P.p20 * t, P.p21, P.p22⟩
  | 1 => ⟨P.p00, P.p01 * t, P.p02, P.p10, P.p11 * t, P.p12, P.p20, P.p21 * t, P.p22⟩
  | _ => ⟨P.p00, P.p01, P.p02 * t, P.p10, P.p11, P.p12 * t, P.p20, P.p21, P.p22 * t⟩

/-- `P cof U_k` -/
def scC (k : Nat) (t : R) (P : M33 R) : M33 R :=
  match k with
  | 0 => ⟨P.p00, P.p01 * t, P.p02 * t, P.p10, P.p11 * t, P.p12 * t, P.p20, P.p21 * t, P.p22 * t⟩
  | 1 => ⟨P.p00 * t, P.p01, P.p02 * t, P.p10 * t, P.p11, P.p12 * t, P.p20 * t, P.p21, P.p22 * t⟩
  | _ => ⟨P.p00 * t, P.p01 * t, P.p02, P.p10 * t, P.p11 * t, P.p12, P.p20 * t, P.p21 * t, P.p22⟩

def madd (A B : M33 R) : M33 R := ⟨A.p00 + B.p00, A.p01 + B.p01, A.p02 + B.p02, A.p10 + B.p10, A.p11 + B.p11, A.p12 + B.p12, A.p20 + B.p20, A.p21 + B.p21, A.p22 + B.p22⟩
def msub (A B : M33 R) : M33 R := ⟨A.p00 - B.p00, A.p01 - B.p01, A.p02 - B.p02, A.p10 - B.p10, A.p11 - B.p11, A.p12 - B.p12, A.p20 - B.p20, A.p21 - B.p21, A.p22 - B.p22⟩

def cofM (A : M33 R) : M33 R :=
  ⟨A.p11 * A.p22 - A.p12 * A.p21, A.p12 * A.p20 - A.p10 * A.p22, A.p10 * A.p21 - A.p11 * A.p20, A.p21 * A.p02 - A.p22 * A.p01, A.p22 * A.p00 - A.p20 * A.p02, A.p20 * A.p01 - A.p21 * A.p00, A.p01 * A.p12 - A.p02 * A.p11, A.p02 * A.p10 - A.p00 * A.p12, A.p00 * A.p11 - A.p01 * A.p10⟩

/-- the mixed term: `cof (A + B) = cof A + cofB A B + cof B` -/
def cofB (A B : M33 R) : M33 R :=
  ⟨(A.p11 * B.p22 - A.p12 * B.p21) + (B.p11 * A.p22 - B.p12 * A.p21), (A.p12 * B.p20 - A.p10 * B.p22) + (B.p12 * A.p20 - B.p10 * A.p22), (A.p10 * B.p21 - A.p11 * B.p20) + (B.p10 * A.p21 - B.p11 * A.p20), (A.p21 * B.p02 - A.p22 * B.p01) + (B.p21 * A.p02 - B.p22 * A.p01), (A.p22 * B.p00 - A.p20 * B.p02) + (B.p22 * A.p00 - B.p20 * A.p02), (A.p20 * B.p01 - A.p21 * B.p00) + (B.p20 * A.p01 - B.p21 * A.p00), (A.p01 * B.p12 - A.p02 * B.p11) + (B.p01 * A.p12 - B.p02 * A.p11), (A.p02 * B.p10 - A.p00 * B.p12) + (B.p02 * A.p10 - B.p00 * A.p12), (A.p00 * B.p11 - A.p01 * B.p10) + (B.p00 * A.p11 - B.p01 * A.p10)⟩

/-- sum of the five matrices -/
def sum5 (f : Nat → M33 R) : M33 R := madd (f 0) (madd (f 1) (madd (f 2) (madd (f 3) (f 4))))

/-- the wells of the five vectors -/
def wel (i j k : Nat) : Nat → Nat
  | 0 => i | 1 => j | 2 => j | 3 => k | _ => k

def Fv (i j k : Nat) (t : R) (v : Vec5 R) : M33 R :=
  sum5 fun m => sc (wel i j k m) t (pol (v.get m) (v.get m))
def Cv (i j k : Nat) (t : R) (v : Vec5 R) : M33 R :=
  sum5 fun m => scC (wel i j k m) t (pol (v.get m) (v.get m))
def Wv (v : Vec5 R) : R :=
  ip (v.get 0) (v.get 0) + (ip (v.get 1) (v.get 1) + (ip (v.get 2) (v.get 2) + (ip (v.get 3) (v.get 3) +
    ip (v.get 4) (v.get 4))))

def vec11 (G : M33 R) (x y : R) : Nat → R
  | 0 => G.p00 | 1 => G.p01 | 2 => G.p02 | 3 => G.p10 | 4 => G.p11 | 5 => G.p12 | 6 => G.p20 | 7 => G.p21
  | 8 => G.p22 | 9 => x | _ => y

/-- first columns -/
def col0 (A B : M33 R) : R := A.p00 * B.p00 + A.p10 * B.p10 + A.p20 * B.p20

/-- the system (3.1), with `F e₁ · C e₁ = t` in place of `det F = t` -/
def Evec [One R] (F C : M33 R) (w t : R) : Nat → R :=
  vec11 (msub (cofM F) C) (col0 F C - t) (w - 1)

variable [Zero R] [One R]

def unit (a : Nat) : V4 R :=
  match a with
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | _ => ⟨0, 0, 0, 1⟩

/-- a column of the matrix of slopes -/
def Jcol (F C : M33 R) (t : R) (k : Nat) (y : V4 R) (a : Nat) : Nat → R :=
  let P := pol (unit a) y
  let P2 := madd P P
  let D := sc k t P2
  let Q := scC k t P2
  vec11 (msub (cofB D F) Q) (col0 D C + col0 F Q) (y.get a + y.get a)

/-- a row of the system for `(α, β)` -/
def grow (t : R) (k : Nat) (x y : V4 R) : Nat → R :=
  let P := pol x y
  let A := sc k t P
  let B := scC k t P
  fun b => match b with
  | 0 => A.p00 | 1 => A.p01 | 2 => A.p02 | 3 => A.p10 | 4 => A.p11 | 5 => A.p12 | 6 => A.p20 | 7 => A.p21
  | 8 => A.p22 | 9 => B.p00 | 10 => B.p01 | 11 => B.p02 | 12 => B.p10 | 13 => B.p11 | 14 => B.p12
  | 15 => B.p20 | 16 => B.p21 | _ => B.p22

/-- first argument, second argument, well: the 18 pairs of Lemma 3.2 -/
def pairX (v : Vec5 R) (a b a' b' : Nat) : Nat → V4 R
  | 0 => unit 0 | 1 => unit 1 | 2 => unit 2 | 3 => unit 3
  | 4 => v.u | 5 => v.u | 6 => v.w | 7 => unit a | 8 => unit b | 9 => unit a | 10 => unit b
  | 11 => v.u' | 12 => v.u' | 13 => v.w' | 14 => unit a' | 15 => unit b' | 16 => unit a' | _ => unit b'

def pairY (v : Vec5 R) : Nat → V4 R
  | 0 => v.y | 1 => v.y | 2 => v.y | 3 => v.y
  | 4 => v.u | 5 => v.w | 6 => v.w | 7 => v.u | 8 => v.u | 9 => v.w | 10 => v.w
  | 11 => v.u' | 12 => v.w' | 13 => v.w' | 14 => v.u' | 15 => v.u' | 16 => v.w' | _ => v.w'

def pairK (i j k : Nat) : Nat → Nat
  | 0 => i | 1 => i | 2 => i | 3 => i
  | 4 => j | 5 => j | 6 => j | 7 => j | 8 => j | 9 => j | 10 => j | _ => k

/-- `α` and `β` from the list of 18 numbers -/
def alph (s : Nat → R) : M33 R := ⟨s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8⟩
def bet (s : Nat → R) : M33 R := ⟨s 9, s 10, s 11, s 12, s 13, s 14, s 15, s 16, s 17⟩

/-- the matrix of `-G_k`, with `c = 1` -/
def Hm (s : Nat → R) (t : R) (k : Nat) : S4 R :=
  let E := madd (sc k t (alph s)) (scC k t (bet s))
  ⟨1 - (E.p00 + E.p11 + E.p22), E.p12 - E.p21, E.p20 - E.p02, E.p01 - E.p10,
   1 - (E.p00 - E.p11 - E.p22), 0 - (E.p01 + E.p10), 0 - (E.p02 + E.p20),
   1 - (E.p11 - E.p00 - E.p22), 0 - (E.p12 + E.p21), 1 - (E.p22 - E.p00 - E.p11)⟩

/-- principal minors -/
def min2 (h : S4 R) (a b : Nat) : R := h.get a a * h.get b b - h.get a b * h.get a b
def min3 (h : S4 R) (a b d : Nat) : R :=
  (h.get a b * h.get b d - h.get b b * h.get a d) * h.get a d +
    ((h.get a b * h.get a d - h.get a a * h.get b d) * h.get b d + min2 h a b * h.get d d)

/-- `p · M q` -/
def con (p q : Nat → R) (M : M33 R) : R :=
  p 0 * (M.p00 * q 0 + M.p01 * q 1 + M.p02 * q 2) + (p 1 * (M.p10 * q 0 + M.p11 * q 1 + M.p12 * q 2) +
    p 2 * (M.p20 * q 0 + M.p21 * q 1 + M.p22 * q 2))

def outer (p q : Nat → R) : M33 R :=
  ⟨p 0 * q 0, p 0 * q 1, p 0 * q 2, p 1 * q 0, p 1 * q 1, p 1 * q 2, p 2 * q 0, p 2 * q 1, p 2 * q 2⟩

def frob (A B : M33 R) : R :=
  A.p00 * B.p00 + A.p01 * B.p01 + A.p02 * B.p02 + A.p10 * B.p10 + A.p11 * B.p11 + A.p12 * B.p12 + A.p20 * B.p20 + A.p21 * B.p21 + A.p22 * B.p22

/-- the quadratic form `|y_i|² |y|² p · cof (R(y_i) U_i - R(y) U_k) q`, polarised -/
def sep (p q : Nat → R) (t : R) (i k : Nat) (yi x z : V4 R) : R :=
  let PA := pol yi yi
  let P := pol x z
  con p q (scC i t PA) * ip x z + ip yi yi * con p q (scC k t P) - frob (cofB (sc i t PA) (outer p q)) (sc k t P)

/-- squared length of a column -/
def colsq (F : M33 R) : Nat → R
  | 0 => F.p00 * F.p00 + F.p10 * F.p10 + F.p20 * F.p20
  | 1 => F.p01 * F.p01 + F.p11 * F.p11 + F.p21 * F.p21
  | _ => F.p02 * F.p02 + F.p12 * F.p12 + F.p22 * F.p22

def minor (u w : V4 R) (m n : Nat) : R := u.get m * w.get n - u.get n * w.get m

end ThreeWell.Cert

import ThreeWell.Cert.Generic
import ThreeWell.Cert.Check

/-! Functions of the checker in the scaled variables `t = 1 + e`, `y = (y₀, e a)`; checker for one interval of `e`.

The function `f` of (C2) is sought in the form `f_l = 4 ℓ_l² + e g_l`, where `ℓ_l = n · a - c_l y₀` vanishes on
`L_l`. So the degeneration at `e = 0` is explicit and `e = 0` may lie in the interval. -/

namespace ThreeWell.Cert

variable {R : Type} [Add R] [Sub R] [Mul R]

def ms (e : R) (A : M33 R) : M33 R :=
  ⟨e * A.p00, e * A.p01, e * A.p02, e * A.p10, e * A.p11, e * A.p12, e * A.p20, e * A.p21, e * A.p22⟩
def trs (A : M33 R) : M33 R := ⟨A.p00, A.p10, A.p20, A.p01, A.p11, A.p21, A.p02, A.p12, A.p22⟩
def ll (l : Nat) (A : M33 R) : R := match l with | 0 => A.p00 | 1 => A.p11 | _ => A.p22
/-- `a · b` -/
def eav (x y : V4 R) : R := x.b * y.b + (x.c * y.c + x.d * y.d)
def eW (e : R) (x y : V4 R) : R := x.a * y.a + e * (e * eav x y)
/-- `4 a ⊗ a`, polarised -/
def eA (x y : V4 R) : M33 R :=
  let u := x.b * y.c + x.c * y.b
  let v := x.b * y.d + x.d * y.b
  let w := x.c * y.d + x.d * y.c
  let a := x.b * y.b + x.b * y.b
  let b := x.c * y.c + x.c * y.c
  let c := x.d * y.d + x.d * y.d
  ⟨a + a, u + u, v + v, u + u, b + b, w + w, v + v, w + w, c + c⟩

variable [Zero R] [One R]

/-- keep column `l` only -/
def pick (l : Nat) (A : M33 R) : M33 R :=
  match l with
  | 0 => ⟨A.p00, 0, 0, A.p10, 0, 0, A.p20, 0, 0⟩
  | 1 => ⟨0, A.p01, 0, 0, A.p11, 0, 0, A.p21, 0⟩
  | _ => ⟨0, 0, A.p02, 0, 0, A.p12, 0, 0, A.p22⟩
def dgn (x : R) : M33 R := ⟨x, 0, 0, 0, x, 0, 0, 0, x⟩

/-- `B = B₀ + e B₁`, polarised -/
def eB0 (x y : V4 R) : M33 R :=
  let p := x.a * y.b + x.b * y.a
  let q := x.a * y.c + x.c * y.a
  let r := x.a * y.d + x.d * y.a
  ⟨0, 0 - r, q, r, 0, 0 - p, 0 - q, p, 0⟩
def eB1 (x y : V4 R) : M33 R :=
  let u := x.b * y.c + x.c * y.b
  let v := x.b * y.d + x.d * y.b
  let w := x.c * y.d + x.d * y.c
  let a := x.c * y.c + x.d * y.d
  let b := x.b * y.b + x.d * y.d
  let c := x.b * y.b + x.c * y.c
  ⟨0 - (a + a), u, v, u, 0 - (b + b), w, v, w, 0 - (c + c)⟩
def eB (e : R) (x y : V4 R) : M33 R := madd (eB0 x y) (ms e (eB1 x y))
def eX (e : R) (l : Nat) (x y : V4 R) : M33 R :=
  let B := eB e x y
  madd B (pick l (madd (dgn (eW e x y)) (ms e B)))
def eC (e : R) (l : Nat) (x y : V4 R) : M33 R :=
  let B := eB e x y
  let Q := pick l B
  msub (madd (eA x y) B) (madd (msub Q (trs Q)) (dgn (ll l B)))

/-- the 19 functions (4.4) -/
def erow (e : R) (l : Nat) (x y : V4 R) : Nat → R :=
  let B := eB e x y
  let Q := pick l B
  let A := eA x y
  let X := eX e l x y
  let C := eC e l x y
  fun m => match m with
  | 0 => eW e x y
  | 1 => X.p00 | 2 => X.p11 | 3 => X.p01 | 4 => X.p02 | 5 => X.p12
  | 6 => A.p01 + (Q.p01 + Q.p10) | 7 => A.p02 + (Q.p02 + Q.p20) | 8 => A.p12 + (Q.p12 + Q.p21)
  | 9 => ll l B - (A.p00 + (A.p11 + A.p22))
  | 10 => C.p00 | 11 => C.p01 | 12 => C.p02 | 13 => C.p10 | 14 => C.p11 | 15 => C.p12 | 16 => C.p20 | 17 => C.p21
  | _ => x.get (l + 1) * y.get (l + 1)

def dX (e : R) (l : Nat) (x y : V4 R) : M33 R :=
  madd (eB1 x y) (pick l (madd (dgn (e * eav x y)) (eB e x y)))
def dC (l : Nat) (x y : V4 R) : M33 R :=
  let D := eB1 x y
  let Q := pick l D
  msub D (madd (msub Q (trs Q)) (dgn (ll l D)))

/-- `(erow e - erow 0) / e` -/
def drow (e : R) (l : Nat) (x y : V4 R) : Nat → R :=
  let D := eB1 x y
  let w := e * eav x y
  let Q := pick l D
  let X := dX e l x y
  let C := dC l x y
  fun m => match m with
  | 0 => w
  | 1 => X.p00 | 2 => X.p11 | 3 => X.p01 | 4 => X.p02 | 5 => X.p12
  | 6 => Q.p01 + Q.p10 | 7 => Q.p02 + Q.p20 | 8 => Q.p12 + Q.p21
  | 9 => ll l D
  | 10 => C.p00 | 11 => C.p01 | 12 => C.p02 | 13 => C.p10 | 14 => C.p11 | 15 => C.p12 | 16 => C.p20 | 17 => C.p21
  | _ => 0

/-- coefficients of `4 (n · a - c_l y₀)²`; `z = (n, c)` -/
def kv (z : Nat → R) : Nat → R :=
  let d := fun x : R => x + x
  fun m => match m with
  | 0 => d (d (z 5 * z 5))
  | 1 => d (d (z 3 * z 3 - z 5 * z 5))
  | 2 => d (d (z 4 * z 4 - z 5 * z 5))
  | 3 => d (z 2 * (z 3 + z 4))
  | 4 => 0 - d (z 1 * (z 3 + z 5))
  | 5 => d (z 0 * (z 4 + z 5))
  | 6 => 0 - d (z 2 * (z 3 - z 4))
  | 7 => d (z 1 * (z 3 - z 5))
  | 8 => 0 - d (z 0 * (z 4 - z 5))
  | 9 => 0 - z 2 * z 2
  | 10 => z 0 * z 0 - z 2 * z 2
  | 11 => z 0 * z 1 - d (z 2 * (z 4 - z 5))
  | 12 => z 0 * z 2 - d (z 1 * (z 4 - z 5))
  | 13 => z 0 * z 1 + d (z 2 * (z 3 - z 5))
  | 14 => z 1 * z 1 - z 2 * z 2
  | 15 => z 1 * z 2 + d (z 0 * (z 3 - z 5))
  | 16 => z 0 * z 2 - d (z 1 * (z 3 - z 4))
  | 17 => z 1 * z 2 - d (z 0 * (z 3 - z 4))
  | _ => 0

/-- `ℓ_l(y) = n · a - c_l y₀` -/
def ell (z : Nat → R) (l : Nat) (y : V4 R) : R :=
  (z 0 * y.b + (z 1 * y.c + z 2 * y.d)) - z (3 + l) * y.a
/-- its row -/
def lrow (l : Nat) (y : V4 R) : Nat → R
  | 0 => y.b | 1 => y.c | 2 => y.d
  | 3 => (match l with | 0 => 0 - y.a | _ => 0)
  | 4 => (match l with | 1 => 0 - y.a | _ => 0)
  | _ => (match l with | 0 => 0 | 1 => 0 | _ => 0 - y.a)

def eF (i j k : Nat) (e : R) (v : Vec5 R) : M33 R := sum5 fun m => eX e (wel i j k m) (v.get m) (v.get m)
def eCv (i j k : Nat) (e : R) (v : Vec5 R) : M33 R := sum5 fun m => eC e (wel i j k m) (v.get m) (v.get m)
def eWv (e : R) (v : Vec5 R) : R :=
  eW e (v.get 0) (v.get 0) + (eW e (v.get 1) (v.get 1) + (eW e (v.get 2) (v.get 2) + (eW e (v.get 3) (v.get 3) +
    eW e (v.get 4) (v.get 4))))
/-- `a_l²`, polarised -/
def esq (l : Nat) (x y : V4 R) : R := x.get (l + 1) * y.get (l + 1)
def eT (i j k : Nat) (v : Vec5 R) : R :=
  let f := fun m => esq (wel i j k m) (v.get m) (v.get m)
  f 0 + (f 1 + (f 2 + (f 3 + f 4)))
def four (x : R) : R := (x + x) + (x + x)
/-- the system (4.3) -/
def eE (F C : M33 R) (w T : R) : Nat → R := vec11 (msub (cofM F) C) (col0 F C - four T) (w - 1)
def eJ (F C : M33 R) (e : R) (l : Nat) (y : V4 R) (a : Nat) : Nat → R :=
  let X := eX e l (unit a) y
  let D := madd X X
  let X' := eC e l (unit a) y
  let Q := madd X' X'
  let s := esq l (unit a) y
  let w := eW e (unit a) y
  vec11 (msub (cofB D F) Q) (col0 D C + col0 F Q - four (s + s)) (w + w)

/-- the scaled form of `sep` -/
def esep (p q : Nat → R) (e : R) (i k : Nat) (yi x z : V4 R) : R :=
  con p q (eC e i yi yi) * eW e x z + eW e yi yi * con p q (eC e k x z) -
    frob (cofB (eX e i yi yi) (outer p q)) (eX e k x z)

/-- insert `x` at place `n` -/
def insv (n : Nat) (x : R) (s : Nat → R) (b : Nat) : R :=
  bif Nat.blt b n then s b else bif Nat.beq b n then x else s (b - 1)
def sk (n b : Nat) : Nat := bif Nat.blt b n then b else b + 1

/-- With `f_l = 4 ℓ_l² + e g_l`: `f(p,p) f(a,b) - f(p,a) f(p,b) = e · schur` -/
def schur (e lp la lb gpp gpa gpb gab : R) : R :=
  four lp * (lp * gab - la * gpb - lb * gpa) + four la * lb * gpp + e * (gpp * gab - gpa * gpb)

/-! ### The checker -/

structure EBox where
  neg : Bool
  i : Fin 3
  j : Fin 3
  k : Fin 3
  t : TM
  v : Vec5 TM
  free : List (Fin 5 × Fin 4)
  r : Nat
  Y : List (List Int)
  nf : Fin 6
  z : List TM
  rn : Nat
  Yn : List (List Int)
  kz : Fin 19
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

namespace EBox
variable (B : EBox)
def V : Vec5 TM := B.v.widen (11 * B.r)
def J (c b : Nat) : TM :=
  let ma := B.free.getD b (0, 0)
  eJ (eF B.i B.j B.k B.t B.V) (eCv B.i B.j B.k B.t B.V) B.t (wel B.i B.j B.k ma.1.val) (B.V.get ma.1.val) ma.2.val c
def E0 : Nat → TM := eE (eF B.i B.j B.k B.t B.v) (eCv B.i B.j B.k B.t B.v) (eWv B.t B.v) (eT B.i B.j B.k B.v)
/-- the system for `(n, c)` -/
def A (c b : Nat) : TM := lrow (wel B.i B.j B.k c) (B.V.get c) b
def z0 (b : Nat) : TM := B.z.getD b 0
def resn (c : Nat) : TM := tsum (fun b => B.A c (sk B.nf b) * B.z0 b) 5 + B.A c B.nf
def Z : Nat → TM := insv B.nf 1 fun b => (B.z0 b).widen B.rn
/-- the system for the 18 coefficients -/
def M (c b : Nat) : TM := erow B.t (pairK B.i B.j B.k c) (pairX B.V B.a B.b B.a' B.b' c) (pairY B.V c) b
def dr (c b : Nat) : TM := drow B.t (pairK B.i B.j B.k c) (pairX B.V B.a B.b B.a' B.b' c) (pairY B.V c) b
def s0 (b : Nat) : TM := B.s.getD b 0
def res (c : Nat) : TM :=
  tsum (fun b => B.M c (sk B.kz b) * B.s0 b) 18 + tsum (fun b => B.dr c b * kv B.Z b) 19
def S : Nat → TM := insv B.kz 0 fun b => (B.s0 b).widen B.rd
/-- `g_l` on two unit vectors -/
def g (l a b : Nat) : TM :=
  tsum (fun m => erow B.t l (unit a) (unit b) m * B.S m) 19 + tsum (fun m => drow B.t l (unit a) (unit b) m * kv B.Z m) 19
def el (l a : Nat) : TM := ell B.Z l (unit a)
def fpp (l p : Nat) : TM := four (B.el l p) * B.el l p + B.t * B.g l p p
def sch (l p a b : Nat) : TM :=
  schur B.t (B.el l p) (B.el l a) (B.el l b) (B.g l p p) (B.g l p a) (B.g l p b) (B.g l a b)
def sgn (x : TM) : TM := bif B.neg then 0 - x else x
def P (a : Nat) : TM := (1 : TM).smul (B.p.getD a 0)
def Q (a : Nat) : TM := (1 : TM).smul (B.q.getD a 0)
def sepc (k : Nat) (x z : V4 TM) : TM := esep B.P B.Q B.t B.i k B.V.y x z

def ok1 : Bool := krawOK 11 B.Y B.J B.E0 B.r 11
def okn : Bool := krawOK 5 B.Yn (fun c b => B.A c (sk B.nf b)) B.resn B.rn 5
def ok2 : Bool := krawOK 18 B.Yd (fun c b => B.M c (sk B.kz b)) B.res B.rd 18
def ok3 : Bool :=
  decide (B.i ≠ B.j ∧ B.i ≠ B.k ∧ B.j ≠ B.k) && distinct4 B.a B.b B.m B.n && distinct4 B.a' B.b' B.m' B.n' &&
  nz (B.V.y.get B.m1) && nz (minor B.V.u B.V.w B.m B.n) && nz (minor B.V.u' B.V.w' B.m' B.n')
def ok4 : Bool :=
  let a := (B.m1 + 1 : Fin 4); let b := (B.m1 + 2 : Fin 4); let d := (B.m1 + 3 : Fin 4)
  (B.fpp B.i a).pos && (B.sgn (B.sch B.i a b b)).pos &&
  (B.sch B.i a b b * B.sch B.i a d d - B.sch B.i a b d * B.sch B.i a b d).pos &&
  (B.fpp B.j B.a).pos && (B.sgn (B.sch B.j B.a B.b B.b)).pos &&
  (B.fpp B.k B.a').pos && (B.sgn (B.sch B.k B.a' B.b' B.b')).pos
def ok5 : Bool :=
  (B.sepc B.j B.V.u B.V.u).pos &&
  (B.sepc B.j B.V.u B.V.u * B.sepc B.j B.V.w B.V.w - B.sepc B.j B.V.u B.V.w * B.sepc B.j B.V.u B.V.w).pos &&
  (B.sepc B.k B.V.u' B.V.u').pos &&
  (B.sepc B.k B.V.u' B.V.u' * B.sepc B.k B.V.w' B.V.w' -
    B.sepc B.k B.V.u' B.V.w' * B.sepc B.k B.V.u' B.V.w').pos
/-- `2 M'_ii + e |M' e_i|²` -/
def nn : TM := let F := eF B.i B.j B.k B.t B.V; (ll B.i F + ll B.i F) + B.t * colsq F B.i
def ok6 : Bool := nz B.nn && nz ((1 + 1 + B.t) - B.nn)
def ok : Bool := B.ok1 && (B.okn && (B.ok2 && (B.ok3 && (B.ok4 && (B.ok5 && B.ok6)))))
end EBox

end ThreeWell.Cert

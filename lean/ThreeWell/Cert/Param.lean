import ThreeWell.Cert.Generic

/-! The polynomial functions respect every relation that is compatible with the operations. -/

namespace ThreeWell.Cert.Par

variable {S Tp : Type} [Add S] [Sub S] [Mul S] [Zero S] [One S] [Add Tp] [Sub Tp] [Mul Tp] [Zero Tp] [One Tp] {ρ : S → Tp → Prop}

/-- a relation that is compatible with the operations -/
structure Rl {S Tp : Type} [Add S] [Sub S] [Mul S] [Zero S] [One S] [Add Tp] [Sub Tp] [Mul Tp] [Zero Tp] [One Tp]
    (ρ : S → Tp → Prop) : Prop where
  add : ∀ {x y X Y}, ρ x X → ρ y Y → ρ (x + y) (X + Y)
  sub : ∀ {x y X Y}, ρ x X → ρ y Y → ρ (x - y) (X - Y)
  mul : ∀ {x y X Y}, ρ x X → ρ y Y → ρ (x * y) (X * Y)
  zero : ρ 0 0
  one : ρ 1 1

structure RV (ρ : S → Tp → Prop) (x : V4 S) (X : V4 Tp) : Prop where
  a : ρ x.a X.a
  b : ρ x.b X.b
  c : ρ x.c X.c
  d : ρ x.d X.d

structure RM (ρ : S → Tp → Prop) (x : M33 S) (X : M33 Tp) : Prop where
  p00 : ρ x.p00 X.p00
  p01 : ρ x.p01 X.p01
  p02 : ρ x.p02 X.p02
  p10 : ρ x.p10 X.p10
  p11 : ρ x.p11 X.p11
  p12 : ρ x.p12 X.p12
  p20 : ρ x.p20 X.p20
  p21 : ρ x.p21 X.p21
  p22 : ρ x.p22 X.p22

structure R5 (ρ : S → Tp → Prop) (x : Vec5 S) (X : Vec5 Tp) : Prop where
  y : RV ρ x.y X.y
  u : RV ρ x.u X.u
  w : RV ρ x.w X.w
  u' : RV ρ x.u' X.u'
  w' : RV ρ x.w' X.w'

/-- closes goals `ρ (polynomial) (polynomial)` -/
macro "pmem" h:ident : tactic => `(tactic|
  repeat with_reducible first
    | assumption
    | exact Rl.zero $h
    | exact Rl.one $h
    | apply Rl.add $h
    | apply Rl.sub $h
    | apply Rl.mul $h)

variable (H : Rl ρ)

theorem RV.get {x : V4 S} {X : V4 Tp} (h : RV ρ x X) (n : Nat) : ρ (x.get n) (X.get n) := by
  rcases n with _ | _ | _ | n
  exacts [h.a, h.b, h.c, h.d]

theorem R5.get {x : Vec5 S} {X : Vec5 Tp} (h : R5 ρ x X) (n : Nat) : RV ρ (x.get n) (X.get n) := by
  rcases n with _ | _ | _ | _ | n
  exacts [h.y, h.u, h.w, h.u', h.w']

include H

theorem pol_mem {x y : V4 S} {X Y : V4 Tp} (hx : RV ρ x X) (hy : RV ρ y Y) :
    RM ρ (pol x y) (pol X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  constructor <;> simp only [pol] <;> pmem H

theorem ip_mem {x y : V4 S} {X Y : V4 Tp} (hx : RV ρ x X) (hy : RV ρ y Y) : ρ (ip x y) (ip X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  simp only [ip]; pmem H

theorem sc_mem (k : Nat) {t : S} {T : Tp} (ht : ρ t T) {x : M33 S} {X : M33 Tp} (h : RM ρ x X) :
    RM ρ (sc k t x) (sc k T X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases k with _ | _ | k <;> constructor <;> simp only [sc] <;> pmem H

theorem scC_mem (k : Nat) {t : S} {T : Tp} (ht : ρ t T) {x : M33 S} {X : M33 Tp} (h : RM ρ x X) :
    RM ρ (scC k t x) (scC k T X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases k with _ | _ | k <;> constructor <;> simp only [scC] <;> pmem H

theorem madd_mem {x y : M33 S} {X Y : M33 Tp} (hx : RM ρ x X) (hy : RM ρ y Y) :
    RM ρ (madd x y) (madd X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  constructor <;> simp only [madd] <;> apply H.add <;> assumption

theorem msub_mem {x y : M33 S} {X Y : M33 Tp} (hx : RM ρ x X) (hy : RM ρ y Y) :
    RM ρ (msub x y) (msub X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  constructor <;> simp only [msub] <;> apply H.sub <;> assumption

theorem cofM_mem {x : M33 S} {X : M33 Tp} (hx : RM ρ x X) : RM ρ (cofM x) (cofM X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  constructor <;> simp only [cofM] <;> pmem H

theorem cofB_mem {x y : M33 S} {X Y : M33 Tp} (hx : RM ρ x X) (hy : RM ρ y Y) :
    RM ρ (cofB x y) (cofB X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  constructor <;> simp only [cofB] <;> pmem H

theorem Fv_mem (i j k : Nat) {t : S} {T : Tp} (ht : ρ t T) {v : Vec5 S} {V : Vec5 Tp} (h : R5 ρ v V) :
    RM ρ (Fv i j k t v) (Fv i j k T V) := by
  have := fun m => sc_mem H (wel i j k m) ht (pol_mem H (h.get m) (h.get m))
  exact madd_mem H (this 0) (madd_mem H (this 1) (madd_mem H (this 2) (madd_mem H (this 3) (this 4))))

theorem Cv_mem (i j k : Nat) {t : S} {T : Tp} (ht : ρ t T) {v : Vec5 S} {V : Vec5 Tp} (h : R5 ρ v V) :
    RM ρ (Cv i j k t v) (Cv i j k T V) := by
  have := fun m => scC_mem H (wel i j k m) ht (pol_mem H (h.get m) (h.get m))
  exact madd_mem H (this 0) (madd_mem H (this 1) (madd_mem H (this 2) (madd_mem H (this 3) (this 4))))

theorem Wv_mem {v : Vec5 S} {V : Vec5 Tp} (h : R5 ρ v V) : ρ (Wv v) (Wv V) := by
  have := fun m => ip_mem H (h.get m) (h.get m)
  exact H.add (this 0) (H.add (this 1) (H.add (this 2) (H.add (this 3) (this 4))))

theorem vec11_mem {G : M33 S} {G' : M33 Tp} {x y : S} {X Y : Tp} (h : RM ρ G G') (hx : ρ x X)
    (hy : ρ y Y) (c : Nat) : ρ (vec11 G x y c) (vec11 G' X Y c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> assumption

theorem col0_mem {x y : M33 S} {X Y : M33 Tp} (hx : RM ρ x X) (hy : RM ρ y Y) :
    ρ (col0 x y) (col0 X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  simp only [col0]; pmem H

theorem Evec_mem {F C : M33 S} {F' C' : M33 Tp} {w t : S} {W T : Tp} (hF : RM ρ F F') (hC : RM ρ C C')
    (hw : ρ w W) (ht : ρ t T) (c : Nat) : ρ (Evec F C w t c) (Evec F' C' W T c) :=
  vec11_mem H (msub_mem H (cofM_mem H hF) hC) (H.sub (col0_mem H hF hC) ht) (H.sub hw H.one) c

theorem unit_mem (a : Nat) : RV ρ (unit a) (unit a) := by
  rcases a with _ | _ | _ | a
  exacts [⟨H.one, H.zero, H.zero, H.zero⟩, ⟨H.zero, H.one, H.zero, H.zero⟩,
    ⟨H.zero, H.zero, H.one, H.zero⟩, ⟨H.zero, H.zero, H.zero, H.one⟩]

theorem Jcol_mem {F C : M33 S} {F' C' : M33 Tp} {t : S} {T : Tp} (hF : RM ρ F F') (hC : RM ρ C C')
    (ht : ρ t T) (k : Nat) {y : V4 S} {Y : V4 Tp} (hy : RV ρ y Y) (a c : Nat) :
    ρ (Jcol F C t k y a c) (Jcol F' C' T k Y a c) := by
  have hP := pol_mem H (unit_mem H a) hy
  have hP2 := madd_mem H hP hP
  have hD := sc_mem H k ht hP2
  have hQ := scC_mem H k ht hP2
  exact vec11_mem H (msub_mem H (cofB_mem H hD hF) hQ) (H.add (col0_mem H hD hC) (col0_mem H hF hQ))
    (H.add (hy.get a) (hy.get a)) c

theorem grow_mem {t : S} {T : Tp} (ht : ρ t T) (k : Nat) {x y : V4 S} {X Y : V4 Tp} (hx : RV ρ x X)
    (hy : RV ρ y Y) (b : Nat) : ρ (grow t k x y b) (grow T k X Y b) := by
  have hP := pol_mem H hx hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sc_mem H k ht hP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := scC_mem H k ht hP
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> assumption

theorem pairX_mem {v : Vec5 S} {V : Vec5 Tp} (h : R5 ρ v V) (a b a' b' c : Nat) :
    RV ρ (pairX v a b a' b' c) (pairX V a b a' b' c) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c
  exacts [unit_mem H 0, unit_mem H 1, unit_mem H 2, unit_mem H 3, h.u, h.u, h.w, unit_mem H a, unit_mem H b, unit_mem H a,
    unit_mem H b, h.u', h.u', h.w', unit_mem H a', unit_mem H b', unit_mem H a', unit_mem H b']

theorem pairY_mem {v : Vec5 S} {V : Vec5 Tp} (h : R5 ρ v V) (c : Nat) :
    RV ρ (pairY v c) (pairY V c) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c
  exacts [h.y, h.y, h.y, h.y, h.u, h.w, h.w, h.u, h.u, h.w, h.w, h.u', h.w', h.w', h.u', h.u', h.w', h.w']

theorem con_mem {p q : Nat → S} {P Q : Nat → Tp} (hp : ∀ n, ρ (p n) (P n)) (hq : ∀ n, ρ (q n) (Q n))
    {x : M33 S} {X : M33 Tp} (h : RM ρ x X) : ρ (con p q x) (con P Q X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have q0 := hq 0; have q1 := hq 1; have q2 := hq 2
  simp only [con]; pmem H

theorem outer_mem {p q : Nat → S} {P Q : Nat → Tp} (hp : ∀ n, ρ (p n) (P n)) (hq : ∀ n, ρ (q n) (Q n)) :
    RM ρ (outer p q) (outer P Q) := by
  constructor <;> exact H.mul (hp _) (hq _)

theorem frob_mem {x y : M33 S} {X Y : M33 Tp} (hx : RM ρ x X) (hy : RM ρ y Y) :
    ρ (frob x y) (frob X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  simp only [frob]; pmem H

theorem sep_mem {p q : Nat → S} {P Q : Nat → Tp} (hp : ∀ n, ρ (p n) (P n)) (hq : ∀ n, ρ (q n) (Q n))
    {t : S} {T : Tp} (ht : ρ t T) (i k : Nat) {y x z : V4 S} {Y X Z : V4 Tp} (hy : RV ρ y Y)
    (hx : RV ρ x X) (hz : RV ρ z Z) : ρ (sep p q t i k y x z) (sep P Q T i k Y X Z) := by
  have hA := pol_mem H hy hy
  have hP := pol_mem H hx hz
  exact H.sub (H.add (H.mul (con_mem H hp hq (scC_mem H i ht hA)) (ip_mem H hx hz))
    (H.mul (ip_mem H hy hy) (con_mem H hp hq (scC_mem H k ht hP))))
    (frob_mem H (cofB_mem H (sc_mem H i ht hA) (outer_mem H hp hq)) (sc_mem H k ht hP))

theorem colsq_mem {x : M33 S} {X : M33 Tp} (hx : RM ρ x X) (k : Nat) : ρ (colsq x k) (colsq X k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  rcases k with _ | _ | k <;> simp only [colsq] <;> pmem H

theorem minor_mem {u w : V4 S} {U W : V4 Tp} (hu : RV ρ u U) (hw : RV ρ w W) (m n : Nat) :
    ρ (minor u w m n) (minor U W m n) :=
  H.sub (H.mul (hu.get _) (hw.get _)) (H.mul (hu.get _) (hw.get _))

end ThreeWell.Cert.Par

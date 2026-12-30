import ThreeWell.Cert.Check

/-! Enclosures pass through the polynomial functions of the checker. -/

namespace ThreeWell.Cert

variable {θ : ℝ}

structure MV (θ : ℝ) (x : V4 ℝ) (X : V4 TM) : Prop where
  a : Mem θ x.a X.a
  b : Mem θ x.b X.b
  c : Mem θ x.c X.c
  d : Mem θ x.d X.d

structure MM (θ : ℝ) (x : M33 ℝ) (X : M33 TM) : Prop where
  p00 : Mem θ x.p00 X.p00
  p01 : Mem θ x.p01 X.p01
  p02 : Mem θ x.p02 X.p02
  p10 : Mem θ x.p10 X.p10
  p11 : Mem θ x.p11 X.p11
  p12 : Mem θ x.p12 X.p12
  p20 : Mem θ x.p20 X.p20
  p21 : Mem θ x.p21 X.p21
  p22 : Mem θ x.p22 X.p22

structure MS (θ : ℝ) (x : S4 ℝ) (X : S4 TM) : Prop where
  h00 : Mem θ x.h00 X.h00
  h01 : Mem θ x.h01 X.h01
  h02 : Mem θ x.h02 X.h02
  h03 : Mem θ x.h03 X.h03
  h11 : Mem θ x.h11 X.h11
  h12 : Mem θ x.h12 X.h12
  h13 : Mem θ x.h13 X.h13
  h22 : Mem θ x.h22 X.h22
  h23 : Mem θ x.h23 X.h23
  h33 : Mem θ x.h33 X.h33

structure M5 (θ : ℝ) (x : Vec5 ℝ) (X : Vec5 TM) : Prop where
  y : MV θ x.y X.y
  u : MV θ x.u X.u
  w : MV θ x.w X.w
  u' : MV θ x.u' X.u'
  w' : MV θ x.w' X.w'

/-- closes goals `Mem θ (polynomial) (polynomial)` -/
macro "tmem" h:ident : tactic => `(tactic|
  repeat with_reducible first
    | assumption
    | exact mem_zero
    | exact mem_one
    | apply mem_add
    | apply mem_sub
    | apply mem_mul $h)

variable (hθ : |θ| ≤ 1)

theorem MV.get {x : V4 ℝ} {X : V4 TM} (h : MV θ x X) (n : Nat) : Mem θ (x.get n) (X.get n) := by
  rcases n with _ | _ | _ | n
  exacts [h.a, h.b, h.c, h.d]

theorem M5.get {x : Vec5 ℝ} {X : Vec5 TM} (h : M5 θ x X) (n : Nat) : MV θ (x.get n) (X.get n) := by
  rcases n with _ | _ | _ | _ | n
  exacts [h.y, h.u, h.w, h.u', h.w']

theorem MS.get {x : S4 ℝ} {X : S4 TM} (h : MS θ x X) (m n : Nat) : Mem θ (x.get m n) (X.get m n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases m with _ | _ | _ | m <;> rcases n with _ | _ | _ | n <;> assumption

include hθ

theorem pol_mem {x y : V4 ℝ} {X Y : V4 TM} (hx : MV θ x X) (hy : MV θ y Y) :
    MM θ (pol x y) (pol X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  constructor <;> simp only [pol] <;> tmem hθ

theorem ip_mem {x y : V4 ℝ} {X Y : V4 TM} (hx : MV θ x X) (hy : MV θ y Y) : Mem θ (ip x y) (ip X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  simp only [ip]; tmem hθ

theorem sc_mem (k : Nat) {t : ℝ} {T : TM} (ht : Mem θ t T) {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) :
    MM θ (sc k t x) (sc k T X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases k with _ | _ | k <;> constructor <;> simp only [sc] <;> tmem hθ

theorem scC_mem (k : Nat) {t : ℝ} {T : TM} (ht : Mem θ t T) {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) :
    MM θ (scC k t x) (scC k T X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases k with _ | _ | k <;> constructor <;> simp only [scC] <;> tmem hθ

omit hθ in
theorem madd_mem {x y : M33 ℝ} {X Y : M33 TM} (hx : MM θ x X) (hy : MM θ y Y) :
    MM θ (madd x y) (madd X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  constructor <;> simp only [madd] <;> apply mem_add <;> assumption

omit hθ in
theorem msub_mem {x y : M33 ℝ} {X Y : M33 TM} (hx : MM θ x X) (hy : MM θ y Y) :
    MM θ (msub x y) (msub X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  constructor <;> simp only [msub] <;> apply mem_sub <;> assumption

theorem cofM_mem {x : M33 ℝ} {X : M33 TM} (hx : MM θ x X) : MM θ (cofM x) (cofM X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  constructor <;> simp only [cofM] <;> tmem hθ

theorem cofB_mem {x y : M33 ℝ} {X Y : M33 TM} (hx : MM θ x X) (hy : MM θ y Y) :
    MM θ (cofB x y) (cofB X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  constructor <;> simp only [cofB] <;> tmem hθ

theorem Fv_mem (i j k : Nat) {t : ℝ} {T : TM} (ht : Mem θ t T) {v : Vec5 ℝ} {V : Vec5 TM} (h : M5 θ v V) :
    MM θ (Fv i j k t v) (Fv i j k T V) := by
  have := fun m => sc_mem hθ (wel i j k m) ht (pol_mem hθ (h.get m) (h.get m))
  exact madd_mem (this 0) (madd_mem (this 1) (madd_mem (this 2) (madd_mem (this 3) (this 4))))

theorem Cv_mem (i j k : Nat) {t : ℝ} {T : TM} (ht : Mem θ t T) {v : Vec5 ℝ} {V : Vec5 TM} (h : M5 θ v V) :
    MM θ (Cv i j k t v) (Cv i j k T V) := by
  have := fun m => scC_mem hθ (wel i j k m) ht (pol_mem hθ (h.get m) (h.get m))
  exact madd_mem (this 0) (madd_mem (this 1) (madd_mem (this 2) (madd_mem (this 3) (this 4))))

theorem Wv_mem {v : Vec5 ℝ} {V : Vec5 TM} (h : M5 θ v V) : Mem θ (Wv v) (Wv V) := by
  have := fun m => ip_mem hθ (h.get m) (h.get m)
  exact mem_add (this 0) (mem_add (this 1) (mem_add (this 2) (mem_add (this 3) (this 4))))

omit hθ in
theorem vec11_mem {G : M33 ℝ} {G' : M33 TM} {x y : ℝ} {X Y : TM} (h : MM θ G G') (hx : Mem θ x X)
    (hy : Mem θ y Y) (c : Nat) : Mem θ (vec11 G x y c) (vec11 G' X Y c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> assumption

theorem col0_mem {x y : M33 ℝ} {X Y : M33 TM} (hx : MM θ x X) (hy : MM θ y Y) :
    Mem θ (col0 x y) (col0 X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  simp only [col0]; tmem hθ

theorem Evec_mem {F C : M33 ℝ} {F' C' : M33 TM} {w t : ℝ} {W T : TM} (hF : MM θ F F') (hC : MM θ C C')
    (hw : Mem θ w W) (ht : Mem θ t T) (c : Nat) : Mem θ (Evec F C w t c) (Evec F' C' W T c) :=
  vec11_mem (msub_mem (cofM_mem hθ hF) hC) (mem_sub (col0_mem hθ hF hC) ht) (mem_sub hw mem_one) c

omit hθ in
theorem unit_mem (a : Nat) : MV θ (unit a) (unit a) := by
  rcases a with _ | _ | _ | a
  exacts [⟨mem_one, mem_zero, mem_zero, mem_zero⟩, ⟨mem_zero, mem_one, mem_zero, mem_zero⟩,
    ⟨mem_zero, mem_zero, mem_one, mem_zero⟩, ⟨mem_zero, mem_zero, mem_zero, mem_one⟩]

theorem Jcol_mem {F C : M33 ℝ} {F' C' : M33 TM} {t : ℝ} {T : TM} (hF : MM θ F F') (hC : MM θ C C')
    (ht : Mem θ t T) (k : Nat) {y : V4 ℝ} {Y : V4 TM} (hy : MV θ y Y) (a c : Nat) :
    Mem θ (Jcol F C t k y a c) (Jcol F' C' T k Y a c) := by
  have hP := pol_mem hθ (unit_mem a) hy
  have hP2 := madd_mem hP hP
  have hD := sc_mem hθ k ht hP2
  have hQ := scC_mem hθ k ht hP2
  exact vec11_mem (msub_mem (cofB_mem hθ hD hF) hQ) (mem_add (col0_mem hθ hD hC) (col0_mem hθ hF hQ))
    (mem_add (hy.get a) (hy.get a)) c

theorem grow_mem {t : ℝ} {T : TM} (ht : Mem θ t T) (k : Nat) {x y : V4 ℝ} {X Y : V4 TM} (hx : MV θ x X)
    (hy : MV θ y Y) (b : Nat) : Mem θ (grow t k x y b) (grow T k X Y b) := by
  have hP := pol_mem hθ hx hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sc_mem hθ k ht hP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := scC_mem hθ k ht hP
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> assumption

omit hθ in
theorem pairX_mem {v : Vec5 ℝ} {V : Vec5 TM} (h : M5 θ v V) (a b a' b' c : Nat) :
    MV θ (pairX v a b a' b' c) (pairX V a b a' b' c) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c
  exacts [unit_mem 0, unit_mem 1, unit_mem 2, unit_mem 3, h.u, h.u, h.w, unit_mem a, unit_mem b, unit_mem a,
    unit_mem b, h.u', h.u', h.w', unit_mem a', unit_mem b', unit_mem a', unit_mem b']

omit hθ in
theorem pairY_mem {v : Vec5 ℝ} {V : Vec5 TM} (h : M5 θ v V) (c : Nat) :
    MV θ (pairY v c) (pairY V c) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c
  exacts [h.y, h.y, h.y, h.y, h.u, h.w, h.w, h.u, h.u, h.w, h.w, h.u', h.w', h.w', h.u', h.u', h.w', h.w']

theorem Hm_mem {s : Nat → ℝ} {S : Nat → TM} (hs : ∀ n, Mem θ (s n) (S n)) {t : ℝ} {T : TM} (ht : Mem θ t T)
    (k : Nat) : MS θ (Hm s t k) (Hm S T k) := by
  have h1 : MM θ (alph s) (alph S) := ⟨hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _⟩
  have h2 : MM θ (bet s) (bet S) := ⟨hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := madd_mem (sc_mem hθ k ht h1) (scC_mem hθ k ht h2)
  constructor <;> simp only [Hm] <;> tmem hθ

theorem min2_mem {h : S4 ℝ} {H : S4 TM} (hh : MS θ h H) (a b : Nat) : Mem θ (min2 h a b) (min2 H a b) := by
  have := hh.get
  exact mem_sub (mem_mul hθ (this _ _) (this _ _)) (mem_mul hθ (this _ _) (this _ _))

theorem min3_mem {h : S4 ℝ} {H : S4 TM} (hh : MS θ h H) (a b d : Nat) :
    Mem θ (min3 h a b d) (min3 H a b d) := by
  have g := hh.get
  have m := fun a b c d => mem_mul hθ (g a b) (g c d)
  exact mem_add (mem_mul hθ (mem_sub (m _ _ _ _) (m _ _ _ _)) (g _ _))
    (mem_add (mem_mul hθ (mem_sub (m _ _ _ _) (m _ _ _ _)) (g _ _)) (mem_mul hθ (min2_mem hθ hh a b) (g _ _)))

theorem con_mem {p q : Nat → ℝ} {P Q : Nat → TM} (hp : ∀ n, Mem θ (p n) (P n)) (hq : ∀ n, Mem θ (q n) (Q n))
    {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) : Mem θ (con p q x) (con P Q X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have q0 := hq 0; have q1 := hq 1; have q2 := hq 2
  simp only [con]; tmem hθ

theorem outer_mem {p q : Nat → ℝ} {P Q : Nat → TM} (hp : ∀ n, Mem θ (p n) (P n)) (hq : ∀ n, Mem θ (q n) (Q n)) :
    MM θ (outer p q) (outer P Q) := by
  constructor <;> exact mem_mul hθ (hp _) (hq _)

theorem frob_mem {x y : M33 ℝ} {X Y : M33 TM} (hx : MM θ x X) (hy : MM θ y Y) :
    Mem θ (frob x y) (frob X Y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
  simp only [frob]; tmem hθ

theorem sep_mem {p q : Nat → ℝ} {P Q : Nat → TM} (hp : ∀ n, Mem θ (p n) (P n)) (hq : ∀ n, Mem θ (q n) (Q n))
    {t : ℝ} {T : TM} (ht : Mem θ t T) (i k : Nat) {y x z : V4 ℝ} {Y X Z : V4 TM} (hy : MV θ y Y)
    (hx : MV θ x X) (hz : MV θ z Z) : Mem θ (sep p q t i k y x z) (sep P Q T i k Y X Z) := by
  have hA := pol_mem hθ hy hy
  have hP := pol_mem hθ hx hz
  exact mem_sub (mem_add (mem_mul hθ (con_mem hθ hp hq (scC_mem hθ i ht hA)) (ip_mem hθ hx hz))
    (mem_mul hθ (ip_mem hθ hy hy) (con_mem hθ hp hq (scC_mem hθ k ht hP))))
    (frob_mem hθ (cofB_mem hθ (sc_mem hθ i ht hA) (outer_mem hθ hp hq)) (sc_mem hθ k ht hP))

theorem colsq_mem {x : M33 ℝ} {X : M33 TM} (hx : MM θ x X) (k : Nat) : Mem θ (colsq x k) (colsq X k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  rcases k with _ | _ | k <;> simp only [colsq] <;> tmem hθ

theorem minor_mem {u w : V4 ℝ} {U W : V4 TM} (hu : MV θ u U) (hw : MV θ w W) (m n : Nat) :
    Mem θ (minor u w m n) (minor U W m n) :=
  mem_sub (mem_mul hθ (hu.get _) (hw.get _)) (mem_mul hθ (hu.get _) (hw.get _))

theorem ne_of_nz {x : ℝ} {X : TM} (hx : Mem θ x X) (h : nz X = true) : x ≠ 0 := by
  rw [nz, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (pos_of_pos hθ hx h).ne'
  · have := pos_of_pos hθ (mem_sub mem_zero hx) h
    intro h0; rw [h0] at this; simp at this

end ThreeWell.Cert

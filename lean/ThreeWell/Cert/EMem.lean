import ThreeWell.Cert.EGen
import ThreeWell.Cert.Mem
import ThreeWell.Cert.Linear

/-! Enclosures for the functions in `EGen.lean`. -/

namespace ThreeWell.Cert

variable {θ : ℝ} (hθ : |θ| ≤ 1)

theorem trs_mem {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) : MM θ (trs x) (trs X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; constructor <;> assumption
theorem ll_mem (l : Nat) {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) : Mem θ (ll l x) (ll l X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; rcases l with _ | _ | l <;> assumption
theorem pick_mem (l : Nat) {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) : MM θ (pick l x) (pick l X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases l with _ | _ | l <;> constructor <;> first | assumption | exact mem_zero
theorem dgn_mem {x : ℝ} {X : TM} (h : Mem θ x X) : MM θ (dgn x) (dgn X) := by
  constructor <;> first | assumption | exact mem_zero
theorem four_mem {x : ℝ} {X : TM} (h : Mem θ x X) : Mem θ (four x) (four X) :=
  mem_add (mem_add h h) (mem_add h h)
theorem insv_mem (n : Nat) {x : ℝ} {X : TM} (h : Mem θ x X) {s : Nat → ℝ} {S : Nat → TM}
    (hs : ∀ b, Mem θ (s b) (S b)) (b : Nat) : Mem θ (insv n x s b) (insv n X S b) := by
  unfold insv; cases Nat.blt b n
  · cases Nat.beq b n
    · exact hs _
    · exact h
  · exact hs _

include hθ

theorem ms_mem {e : ℝ} {E : TM} (he : Mem θ e E) {x : M33 ℝ} {X : M33 TM} (h : MM θ x X) :
    MM θ (ms e x) (ms E X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  constructor <;> exact mem_mul hθ he (by assumption)

section
variable {x y : V4 ℝ} {X Y : V4 TM} (hx : MV θ x X) (hy : MV θ y Y)
include hx hy

theorem eav_mem : Mem θ (eav x y) (eav X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  simp only [eav]; tmem hθ
theorem eW_mem {e : ℝ} {E : TM} (he : Mem θ e E) : Mem θ (eW e x y) (eW E X Y) :=
  mem_add (mem_mul hθ hx.a hy.a) (mem_mul hθ he (mem_mul hθ he (eav_mem hθ hx hy)))
theorem eA_mem : MM θ (eA x y) (eA X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  constructor <;> simp only [eA] <;> tmem hθ
theorem eB0_mem : MM θ (eB0 x y) (eB0 X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  constructor <;> simp only [eB0] <;> tmem hθ
theorem eB1_mem : MM θ (eB1 x y) (eB1 X Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  constructor <;> simp only [eB1] <;> tmem hθ
theorem eB_mem {e : ℝ} {E : TM} (he : Mem θ e E) : MM θ (eB e x y) (eB E X Y) :=
  madd_mem (eB0_mem hθ hx hy) (ms_mem hθ he (eB1_mem hθ hx hy))
theorem eX_mem {e : ℝ} {E : TM} (he : Mem θ e E) (l : Nat) : MM θ (eX e l x y) (eX E l X Y) := by
  have hB := eB_mem hθ hx hy he
  exact madd_mem hB (pick_mem l (madd_mem (dgn_mem (eW_mem hθ hx hy he)) (ms_mem hθ he hB)))
theorem eC_mem {e : ℝ} {E : TM} (he : Mem θ e E) (l : Nat) : MM θ (eC e l x y) (eC E l X Y) := by
  have hB := eB_mem hθ hx hy he
  have hQ := pick_mem l hB
  exact msub_mem (madd_mem (eA_mem hθ hx hy) hB) (madd_mem (msub_mem hQ (trs_mem hQ)) (dgn_mem (ll_mem l hB)))
theorem esq_mem (l : Nat) : Mem θ (esq l x y) (esq l X Y) := mem_mul hθ (hx.get _) (hy.get _)

set_option maxHeartbeats 2000000 in
theorem erow_mem {e : ℝ} {E : TM} (he : Mem θ e E) (l m : Nat) : Mem θ (erow e l x y m) (erow E l X Y m) := by
  have hB := eB_mem hθ hx hy he
  have hQ := pick_mem l hB
  have hA := eA_mem hθ hx hy
  have hW := eW_mem hθ hx hy he
  have hX := eX_mem hθ hx hy he l
  have hC := eC_mem hθ hx hy he l
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  exacts [hW, hX.p00, hX.p11, hX.p01, hX.p02, hX.p12, mem_add hA.p01 (mem_add hQ.p01 hQ.p10),
    mem_add hA.p02 (mem_add hQ.p02 hQ.p20), mem_add hA.p12 (mem_add hQ.p12 hQ.p21),
    mem_sub (ll_mem l hB) (mem_add hA.p00 (mem_add hA.p11 hA.p22)),
    hC.p00, hC.p01, hC.p02, hC.p10, hC.p11, hC.p12, hC.p20, hC.p21, esq_mem hθ hx hy l]

theorem dX_mem {e : ℝ} {E : TM} (he : Mem θ e E) (l : Nat) : MM θ (dX e l x y) (dX E l X Y) :=
  madd_mem (eB1_mem hθ hx hy) (pick_mem l (madd_mem (dgn_mem (mem_mul hθ he (eav_mem hθ hx hy))) (eB_mem hθ hx hy he)))
theorem dC_mem (l : Nat) : MM θ (dC l x y) (dC l X Y) := by
  have hD := eB1_mem hθ hx hy
  have hQ := pick_mem l hD
  exact msub_mem hD (madd_mem (msub_mem hQ (trs_mem hQ)) (dgn_mem (ll_mem l hD)))

set_option maxHeartbeats 2000000 in
theorem drow_mem {e : ℝ} {E : TM} (he : Mem θ e E) (l m : Nat) : Mem θ (drow e l x y m) (drow E l X Y m) := by
  have hD := eB1_mem hθ hx hy
  have hQ := pick_mem l hD
  have hW := mem_mul hθ he (eav_mem hθ hx hy)
  have hX := dX_mem hθ hx hy he l
  have hC := dC_mem hθ hx hy l
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact hW
  · exact hX.p00
  · exact hX.p11
  · exact hX.p01
  · exact hX.p02
  · exact hX.p12
  · exact mem_add hQ.p01 hQ.p10
  · exact mem_add hQ.p02 hQ.p20
  · exact mem_add hQ.p12 hQ.p21
  · exact ll_mem l hD
  · exact hC.p00
  · exact hC.p01
  · exact hC.p02
  · exact hC.p10
  · exact hC.p11
  · exact hC.p12
  · exact hC.p20
  · exact hC.p21
  · exact mem_zero
end

theorem kv_mem {z : Nat → ℝ} {Z : Nat → TM} (h : ∀ n, Mem θ (z n) (Z n)) (m : Nat) : Mem θ (kv z m) (kv Z m) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [kv] <;> tmem hθ

theorem ell_mem {z : Nat → ℝ} {Z : Nat → TM} (h : ∀ n, Mem θ (z n) (Z n)) (l : Nat) {y : V4 ℝ} {Y : V4 TM}
    (hy : MV θ y Y) : Mem θ (ell z l y) (ell Z l Y) :=
  mem_sub (mem_add (mem_mul hθ (h _) hy.b) (mem_add (mem_mul hθ (h _) hy.c) (mem_mul hθ (h _) hy.d)))
    (mem_mul hθ (h _) hy.a)

omit hθ in
theorem lrow_mem (l : Nat) {y : V4 ℝ} {Y : V4 TM} (hy : MV θ y Y) (b : Nat) : Mem θ (lrow l y b) (lrow l Y b) := by
  have h0 := mem_sub (mem_zero (θ := θ)) hy.a
  rcases b with _ | _ | _ | _ | _ | b
  · exact hy.b
  · exact hy.c
  · exact hy.d
  · rcases l with _ | _ | l
    exacts [h0, mem_zero, mem_zero]
  · rcases l with _ | _ | l
    exacts [mem_zero, h0, mem_zero]
  · rcases l with _ | _ | l
    exacts [mem_zero, mem_zero, h0]

section
variable {e : ℝ} {E : TM} (he : Mem θ e E) {v : Vec5 ℝ} {V : Vec5 TM} (h : M5 θ v V)
include he h
theorem eF_mem (i j k : Nat) : MM θ (eF i j k e v) (eF i j k E V) := by
  have := fun m => eX_mem hθ (h.get m) (h.get m) he (wel i j k m)
  exact madd_mem (this 0) (madd_mem (this 1) (madd_mem (this 2) (madd_mem (this 3) (this 4))))
theorem eCv_mem (i j k : Nat) : MM θ (eCv i j k e v) (eCv i j k E V) := by
  have := fun m => eC_mem hθ (h.get m) (h.get m) he (wel i j k m)
  exact madd_mem (this 0) (madd_mem (this 1) (madd_mem (this 2) (madd_mem (this 3) (this 4))))
theorem eWv_mem : Mem θ (eWv e v) (eWv E V) := by
  have := fun m => eW_mem hθ (h.get m) (h.get m) he
  exact mem_add (this 0) (mem_add (this 1) (mem_add (this 2) (mem_add (this 3) (this 4))))
omit he in
theorem eT_mem (i j k : Nat) : Mem θ (eT i j k v) (eT i j k V) := by
  have := fun m => esq_mem hθ (h.get m) (h.get m) (wel i j k m)
  exact mem_add (this 0) (mem_add (this 1) (mem_add (this 2) (mem_add (this 3) (this 4))))
end

theorem eE_mem {F C : M33 ℝ} {F' C' : M33 TM} {w t : ℝ} {W T : TM} (hF : MM θ F F') (hC : MM θ C C')
    (hw : Mem θ w W) (ht : Mem θ t T) (c : Nat) : Mem θ (eE F C w t c) (eE F' C' W T c) :=
  vec11_mem (msub_mem (cofM_mem hθ hF) hC) (mem_sub (col0_mem hθ hF hC) (four_mem ht)) (mem_sub hw mem_one) c

theorem eJ_mem {F C : M33 ℝ} {F' C' : M33 TM} {e : ℝ} {E : TM} (hF : MM θ F F') (hC : MM θ C C')
    (he : Mem θ e E) (l : Nat) {y : V4 ℝ} {Y : V4 TM} (hy : MV θ y Y) (a c : Nat) :
    Mem θ (eJ F C e l y a c) (eJ F' C' E l Y a c) := by
  have u := unit_mem (θ := θ) a
  have hX := eX_mem hθ u hy he l
  have hD := madd_mem hX hX
  have hX' := eC_mem hθ u hy he l
  have hQ := madd_mem hX' hX'
  have hs := esq_mem hθ u hy l
  have hw := eW_mem hθ u hy he
  exact vec11_mem (msub_mem (cofB_mem hθ hD hF) hQ)
    (mem_sub (mem_add (col0_mem hθ hD hC) (col0_mem hθ hF hQ)) (four_mem (mem_add hs hs))) (mem_add hw hw) c

theorem esep_mem {p q : Nat → ℝ} {P Q : Nat → TM} (hp : ∀ n, Mem θ (p n) (P n)) (hq : ∀ n, Mem θ (q n) (Q n))
    {t : ℝ} {T : TM} (ht : Mem θ t T) (i k : Nat) {y x z : V4 ℝ} {Y X Z : V4 TM} (hy : MV θ y Y)
    (hx : MV θ x X) (hz : MV θ z Z) : Mem θ (esep p q t i k y x z) (esep P Q T i k Y X Z) :=
  mem_sub (mem_add (mem_mul hθ (con_mem hθ hp hq (eC_mem hθ hy hy ht i)) (eW_mem hθ hx hz ht))
    (mem_mul hθ (eW_mem hθ hy hy ht) (con_mem hθ hp hq (eC_mem hθ hx hz ht k))))
    (frob_mem hθ (cofB_mem hθ (eX_mem hθ hy hy ht i) (outer_mem hθ hp hq)) (eX_mem hθ hx hz ht k))

theorem schur_mem {e a b c d f g h : ℝ} {E A B C D F G H : TM} (he : Mem θ e E) (ha : Mem θ a A) (hb : Mem θ b B)
    (hc : Mem θ c C) (hd : Mem θ d D) (hf : Mem θ f F) (hg : Mem θ g G) (hh : Mem θ h H) :
    Mem θ (schur e a b c d f g h) (schur E A B C D F G H) := by
  simp only [schur, four]; tmem hθ

end ThreeWell.Cert

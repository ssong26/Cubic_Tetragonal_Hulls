import ThreeWell.Cert.EPos
import ThreeWell.Cert.EPrimal

/-! Soundness of the checker in the scaled variables. -/

open Matrix

namespace ThreeWell.Cert

variable {θ : ℝ}

theorem toM_eF (i j k : Fin 3) (e : ℝ) (v : Vec5 ℝ) :
    toM (eF i j k e v) = ∑ s, Xh e (welF i j k s) (yF v s) := by
  simp only [eF, sum5, toM_madd, Fin.sum_univ_five, wel, Vec5.get, toM_eX, add_assoc]; rfl
theorem toM_eCv (i j k : Fin 3) (e : ℝ) (v : Vec5 ℝ) :
    toM (eCv i j k e v) = ∑ s, Ch e (welF i j k s) (yF v s) := by
  simp only [eCv, sum5, toM_madd, Fin.sum_univ_five, wel, Vec5.get, toM_eC, add_assoc]; rfl
theorem eWv_eq (e : ℝ) (v : Vec5 ℝ) : eWv e v = ∑ s, Wf e (yF v s) := by
  simp only [eWv, Fin.sum_univ_five, Vec5.get, eW_eq, add_assoc]; rfl
theorem eT_eq (i j k : Fin 3) (v : Vec5 ℝ) : eT i j k v = ∑ s, av (yF v s) (welF i j k s) ^ 2 := by
  simp only [eT, Fin.sum_univ_five, Vec5.get, wel, esq_eq, add_assoc]; rfl

/-- the solution gives (C1) -/
theorem ec1 (i j k : Fin 3) {e : ℝ} (he : e ≠ 0) (v : Vec5 ℝ)
    (h : ∀ c < 11, eE (eF i j k e v) (eCv i j k e v) (eWv e v) (eT i j k v) c = 0) :
    C1 (1 + e) (1 + e • toM (eF i j k e v)) (welF i j k) (fun s => scale e (yF v s)) := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num); have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num); have h10 := h 10 (by norm_num)
  simp only [eE, vec11, msub] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hc : cofM (eF i j k e v) = eCv i j k e v := by
    generalize cofM (eF i j k e v) = X at *
    generalize eCv i j k e v = Z at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := X
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := Z
    simp only [M33.mk.injEq]
    simp only [sub_eq_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine (lemma41 he _ _ _).2 ⟨toM (eF i j k e v), rfl, toM_eF i j k e v, ?_, ?_, ?_⟩
  · rw [← toM_cofM, hc, toM_eCv]
  · rw [← eT_eq]
    rw [← hc] at h9
    have : (toM (eF i j k e v)).det = col0 (eF i j k e v) (cofM (eF i j k e v)) := by
      rw [det_fin_three]; simp [toM, col0, cofM]; ring
    rw [this]; simp only [four] at h9; linarith
  · rw [← eWv_eq]; linarith

theorem sq_pos_of {e a : ℝ} (he : e ≠ 0) (h : 0 < a) : 0 < e ^ 2 * a := mul_pos (by positivity) h

set_option maxHeartbeats 4000000 in
theorem esound (hθ : |θ| ≤ 1) (B : EBox) {t : ℝ} (ht : Mem θ t B.t) (ht0 : t ≠ 0)
    (hsg : (B.neg = true → t < 0) ∧ (B.neg = false → 0 < t)) (hok : B.ok = true) :
    ∃ M : M3, Nonempty (Data (1 + t) M) := by
  simp only [EBox.ok, Bool.and_eq_true] at hok
  obtain ⟨h1, hn, h2, h3, h4, h5, h6⟩ := hok
  obtain ⟨v, hv, hE⟩ := eprimal hθ B ht h1
  obtain ⟨z, hz, hl⟩ := eline hθ B hv hn
  obtain ⟨s, hs, hG⟩ := edual hθ B ht hv hz h2
  simp only [EBox.ok3, EBox.ok4, EBox.ok5, EBox.ok6, Bool.and_eq_true, decide_eq_true_eq] at h3 h4 h5 h6
  obtain ⟨⟨⟨⟨⟨⟨hij, hik, hjk⟩, d⟩, d'⟩, y0⟩, mn⟩, mn'⟩ := h3
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h4
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := h5
  obtain ⟨n1, n2⟩ := h6
  have C := ec1 B.i B.j B.k ht0 v hE
  have hF := eF_mem hθ ht hv B.i B.j B.k
  have hP : ∀ a, Mem θ (((B.p.getD a 0 : Int) : ℝ) * 1) (B.P a) := fun a => mem_smul _ mem_one
  have hQ : ∀ a, Mem θ (((B.q.getD a 0 : Int) : ℝ) * 1) (B.Q a) := fun a => mem_smul _ mem_one
  have pos := fun {x : ℝ} {X : TM} (h : Mem θ x X) (h' : X.pos = true) => pos_of_pos hθ h h'
  have y0' : toQ v.y B.m1 ≠ 0 := by rw [toQ_get]; exact ne_of_nz hθ (hv.y.get _) y0
  have hy : toQ v.y ≠ 0 := fun h => y0' (by rw [h]; rfl)
  have mu : toQ v.u B.m * toQ v.w B.n - toQ v.u B.n * toQ v.w B.m ≠ 0 := by
    simp only [toQ_get]; exact ne_of_nz hθ (minor_mem hθ hv.u hv.w _ _) mn
  have mu' : toQ v.u' B.m' * toQ v.w' B.n' - toQ v.u' B.n' * toQ v.w' B.m' ≠ 0 := by
    simp only [toQ_get]; exact ne_of_nz hθ (minor_mem hθ hv.u' hv.w' _ _) mn'
  -- the linear forms vanish
  have l0 : ell z B.i v.y = 0 := by rw [← lrow_eq]; exact hl 0 (by norm_num)
  have l1 : ell z B.j v.u = 0 := by rw [← lrow_eq]; exact hl 1 (by norm_num)
  have l2 : ell z B.j v.w = 0 := by rw [← lrow_eq]; exact hl 2 (by norm_num)
  have l3 : ell z B.k v.u' = 0 := by rw [← lrow_eq]; exact hl 3 (by norm_num)
  have l4 : ell z B.k v.w' = 0 := by rw [← lrow_eq]; exact hl 4 (by norm_num)
  -- the equations for the forms
  have G : ∀ c < 18, ∀ (l : Fin 3) (x y : V4 ℝ), pairK B.i B.j B.k c = l →
      pairX v B.a B.b B.a' B.b' c = x → pairY v c = y → ell z l y = 0 →
      bil (HF t s z l) (toQ x) (toQ y) = 0 := by
    intro c hc l x y hk hx hy hl
    have := hG c hc
    rw [hk, hx, hy] at this
    rw [HF_bil, fb, hl, gb, this]; ring
  -- enclosures of the entries
  have u := fun a : Nat => unit_mem (θ := θ) a
  have gm : ∀ l a b : Nat, Mem θ (gb t s z l (unit a) (unit b)) (B.g l a b) := fun l a b =>
    mem_add (tsum_mem _ _ (fun m => mem_mul hθ (erow_mem hθ (u a) (u b) ht l m) (hs m)) 19)
      (tsum_mem _ _ (fun m => mem_mul hθ (drow_mem hθ (u a) (u b) ht l m) (kv_mem hθ hz m)) 19)
  have em : ∀ l a : Nat, Mem θ (ell z l (unit a)) (B.el l a) := fun l a => ell_mem hθ hz l (u a)
  have fpos : ∀ (l : Nat) (a : Fin 4), (B.fpp l a).pos = true → 0 < (SF t s z l).get a a := by
    intro l a h
    have := pos (mem_add (mem_mul hθ (four_mem (em l a)) (em l a)) (mem_mul hθ ht (gm l a a))) h
    rw [SF_get, fb]
    simp only [four] at this
    linarith
  let sch : ℕ → ℕ → ℕ → ℕ → ℝ := fun l p a b => schur t (ell z l (unit p)) (ell z l (unit a)) (ell z l (unit b))
    (gb t s z l (unit p) (unit p)) (gb t s z l (unit p) (unit a)) (gb t s z l (unit p) (unit b))
    (gb t s z l (unit a) (unit b))
  have sm : ∀ l p a b, Mem θ (sch l p a b) (B.sch l p a b) := fun l p a b =>
    schur_mem hθ ht (em _ _) (em _ _) (em _ _) (gm _ _ _) (gm _ _ _) (gm _ _ _) (gm _ _ _)
  have mix : ∀ (l : Nat) (p a b : Fin 4), (SF t s z l).get p p * (SF t s z l).get a b -
      (SF t s z l).get p a * (SF t s z l).get p b = t * sch l p a b := by
    intro l p a b
    rw [SF_get, SF_get, SF_get, SF_get]
    exact schur_eq _ _ _ _ _ _ _ _
  have sg : ∀ {x : ℝ} {X : TM}, Mem θ x X → (B.sgn X).pos = true → 0 < t * x := by
    intro x X hx h
    unfold EBox.sgn at h
    cases hb : B.neg
    · rw [hb] at h; exact mul_pos (hsg.2 hb) (pos hx h)
    · rw [hb] at h
      have := pos (mem_sub mem_zero hx) h
      exact mul_pos_of_neg_of_neg (hsg.1 hb) (by linarith)
  have m2 : ∀ (l : Nat) (p a : Fin 4), (B.sgn (B.sch l p a a)).pos = true → 0 < min2 (SF t s z l) p a := by
    intro l p a h
    rw [min2, mix]; exact sg (sm _ _ _ _) h
  have hH : ∀ (l : Nat) (a b : Fin 4), (SF t s z l).get a b = -HF t s z l a b := by
    intro l a b; rw [SF_get, HF, neg_neg]
  let L' : Fin 3 → Submodule ℝ Q4 := fun l => if l = B.i then Submodule.span ℝ {toQ v.y} else
    if l = B.j then Submodule.span ℝ {toQ v.u, toQ v.w} else Submodule.span ℝ {toQ v.u', toQ v.w'}
  have Li : L' B.i = Submodule.span ℝ {toQ v.y} := by simp [L']
  have Lj : L' B.j = Submodule.span ℝ {toQ v.u, toQ v.w} := by simp [L', hij.symm]
  have Lk : L' B.k = Submodule.span ℝ {toQ v.u', toQ v.w'} := by simp [L', hik.symm, hjk.symm]
  have ker : ∀ (l : Fin 3) z', bil (HF t s z l) z' z' ≤ 0 ∧ (bil (HF t s z l) z' z' = 0 ↔ z' ∈ L' l) := by
    intro l z'
    have sy := HF_symm t s z l
    have : l = B.i ∨ l = B.j ∨ l = B.k := tri _ _ _ _ hij hik hjk
    rcases this with rfl | rfl | rfl
    · rw [Li]
      have p1 := fpos B.i _ g1
      have p3 : 0 < min3 (SF t s z B.i) (B.m1 + 1 : Fin 4) (B.m1 + 2 : Fin 4) (B.m1 + 3 : Fin 4) := by
        have e := min3_eq (SF t s z B.i) (B.m1 + 1 : Fin 4) (B.m1 + 2 : Fin 4) (B.m1 + 3 : Fin 4)
        rw [mix, mix, mix] at e
        have q := sq_pos_of ht0 (pos (mem_sub (mem_mul hθ (sm _ _ _ _) (sm _ _ _ _))
          (mem_mul hθ (sm _ _ _ _) (sm _ _ _ _))) g3)
        refine pos_of_mul_pos_right (a := (SF t s z B.i).get (B.m1 + 1 : Fin 4) (B.m1 + 1 : Fin 4)) ?_ p1.le
        rw [e]; linarith
      refine line_kernel sy (hH B.i) B.m1 p1 (m2 _ _ _ g2) p3 y0' (fun a => ?_) z'
      rw [← toQ_unit]
      fin_cases a
      exacts [G 0 (by norm_num) B.i _ _ rfl rfl rfl l0, G 1 (by norm_num) B.i _ _ rfl rfl rfl l0,
        G 2 (by norm_num) B.i _ _ rfl rfl rfl l0, G 3 (by norm_num) B.i _ _ rfl rfl rfl l0]
    · rw [Lj]
      refine plane_kernel sy (hH B.j) d (fpos _ _ g4) (m2 _ _ _ g5) mu
        (G 4 (by norm_num) B.j _ _ rfl rfl rfl l1) (G 5 (by norm_num) B.j _ _ rfl rfl rfl l2)
        (G 6 (by norm_num) B.j _ _ rfl rfl rfl l2) ?_ ?_ ?_ ?_ z' <;>
        rw [← toQ_unit]
      exacts [G 7 (by norm_num) B.j _ _ rfl rfl rfl l1, G 8 (by norm_num) B.j _ _ rfl rfl rfl l1,
        G 9 (by norm_num) B.j _ _ rfl rfl rfl l2, G 10 (by norm_num) B.j _ _ rfl rfl rfl l2]
    · rw [Lk]
      refine plane_kernel sy (hH B.k) d' (fpos _ _ g6) (m2 _ _ _ g7) mu'
        (G 11 (by norm_num) B.k _ _ rfl rfl rfl l3) (G 12 (by norm_num) B.k _ _ rfl rfl rfl l4)
        (G 13 (by norm_num) B.k _ _ rfl rfl rfl l4) ?_ ?_ ?_ ?_ z' <;>
        rw [← toQ_unit]
      exacts [G 14 (by norm_num) B.k _ _ rfl rfl rfl l3, G 15 (by norm_num) B.k _ _ rfl rfl rfl l3,
        G 16 (by norm_num) B.k _ _ rfl rfl rfl l4, G 17 (by norm_num) B.k _ _ rfl rfl rfl l4]
  -- back to the original variables
  obtain ⟨α, β, c, hab⟩ := polyaff_of_mem ht0 (F := ∑ m : Fin 19, (kv z m + t * s m) • basis t m)
    (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (basis_mem t m))
  have hab' : ∀ (l : Fin 3) (x : V4 ℝ), ThreeWell.G α β c (1 + t) l (scale t (toQ x)) = bil (HF t s z l) (toQ x) (toQ x) := by
    intro l x
    rw [hab, HF_bil, fb_eq]
    simp [Finset.sum_apply]
  have hab2 : ∀ (l : Fin 3) (y : Q4), ∃ x : V4 ℝ, y = scale t (toQ x) := by
    intro l y
    refine ⟨⟨y 0, t⁻¹ * y 1, t⁻¹ * y 2, t⁻¹ * y 3⟩, ?_⟩
    ext a; fin_cases a <;> simp [scale, toQ, ht0]
  let L : Fin 3 → Submodule ℝ Q4 := fun l => (L' l).map (scaleL ht0).toLinearMap
  have hmem : ∀ l x, scale t x ∈ L l ↔ x ∈ L' l := by
    intro l x
    constructor
    · rintro ⟨x', hx', e⟩
      rwa [← (scaleL ht0).injective e]
    · intro h; exact ⟨x, h, rfl⟩
  have nn := mem_add (mem_add (ll_mem B.i hF) (ll_mem B.i hF)) (mem_mul hθ ht (colsq_mem hθ hF B.i))
  have n1' := ne_of_nz hθ nn n1
  have n2' := ne_of_nz hθ (mem_sub (mem_add (mem_add mem_one mem_one) ht) nn) n2
  have col : ∑ a, (1 + t • toM (eF B.i B.j B.k t v)) a B.i ^ 2 = 1 + t * ((ll B.i (eF B.i B.j B.k t v) +
      ll B.i (eF B.i B.j B.k t v)) + t * colsq (eF B.i B.j B.k t v) B.i) := by
    generalize eF B.i B.j B.k t v = F
    generalize B.i = i
    fin_cases i <;> simp [ll, colsq, toM, Fin.sum_univ_three, Matrix.one_apply] <;> ring
  refine ⟨1 + t • toM (eF B.i B.j B.k t v), ⟨{
    i := B.i, j := B.j, k := B.k, hij := hij, hik := hik, hjk := hjk, L := L
    yi := scale t (toQ v.y), hyi := scale_ne ht0 hy
    hLi := by change (L' B.i).map _ = _; rw [Li, Submodule.map_span, Set.image_singleton]; rfl
    hLj := by
      change Module.finrank ℝ ((L' B.j).map _) = 2
      rw [LinearEquiv.finrank_map_eq, Lj]; exact finrank_pair mu
    hLk := by
      change Module.finrank ℝ ((L' B.k).map _) = 2
      rw [LinearEquiv.finrank_map_eq, Lk]; exact finrank_pair mu'
    N := 5, w := welF B.i B.j B.k, y := fun s => scale t (yF v s)
    hyL := ?_
    mass := C.mass, hM := C.hM, hcof := C.hcof, hdet := C.hdet
    α := α, β := β, c := c
    hG := fun l y => by obtain ⟨x, rfl⟩ := hab2 l y; rw [hab']; exact (ker l _).1
    hker := fun l y => by obtain ⟨x, rfl⟩ := hab2 l y; rw [hab', hmem]; exact (ker l _).2
    p := ![((B.p.getD 0 0 : Int) : ℝ) * 1, ((B.p.getD 1 0 : Int) : ℝ) * 1, ((B.p.getD 2 0 : Int) : ℝ) * 1]
    q := ![((B.q.getD 0 0 : Int) : ℝ) * 1, ((B.q.getD 1 0 : Int) : ℝ) * 1, ((B.q.getD 2 0 : Int) : ℝ) * 1]
    hsep := ?_
    hone := ?_
    ht := ?_ }⟩⟩
  · intro n
    rw [hmem]
    fin_cases n
    · change toQ v.y ∈ L' B.i; rw [Li]; exact Submodule.mem_span_singleton_self _
    · change toQ v.u ∈ L' B.j; rw [Lj]; exact Submodule.subset_span (by simp)
    · change toQ v.w ∈ L' B.j; rw [Lj]; exact Submodule.subset_span (by simp)
    · change toQ v.u' ∈ L' B.k; rw [Lk]; exact Submodule.subset_span (by simp)
    · change toQ v.w' ∈ L' B.k; rw [Lk]; exact Submodule.subset_span (by simp)
  · have sepm := fun (k : Fin 3) {x z : V4 ℝ} {X Z : V4 TM} (hx : MV θ x X) (hz : MV θ z Z) =>
      esep_mem hθ hP hQ ht B.i k hv.y hx hz
    have sepj := pos (sepm B.j hv.u hv.u) s1
    have sepj' := pos (mem_sub (mem_mul hθ (sepm B.j hv.u hv.u) (sepm B.j hv.w hv.w))
          (mem_mul hθ (sepm B.j hv.u hv.w) (sepm B.j hv.u hv.w))) s2
    have sepk := pos (sepm B.k hv.u' hv.u') s3
    have sepk' := pos (mem_sub (mem_mul hθ (sepm B.k hv.u' hv.u') (sepm B.k hv.w' hv.w'))
          (mem_mul hθ (sepm B.k hv.u' hv.w') (sepm B.k hv.u' hv.w'))) s4
    rintro l hl y hx hx0
    obtain ⟨x', rfl⟩ := hab2 l y
    rw [hmem] at hx
    have hx0' : toQ x' ≠ 0 := by
      intro h; apply hx0; rw [h]; ext a; fin_cases a <;> simp [scale]
    rcases hl with rfl | rfl
    · rw [Lj] at hx
      exact esep_pos ht0 hy sepj sepj' hx hx0'
    · rw [Lk] at hx
      exact esep_pos ht0 hy sepk sepk' hx hx0'
  · rw [col]
    intro h
    exact mul_ne_zero ht0 n1' (by linarith)
  · rw [col]
    intro h
    refine mul_ne_zero ht0 n2' ?_
    linear_combination -h

/-- A checked box gives `K^pc ≠ K^qc` for all `t = 1 + e` with `e ≠ 0` of the right sign in its interval. -/
theorem ebox_theorem (AF : ZeroOneLaw) (B : EBox) (hok : B.ok = true) (hc : B.t.c2 = 0 ∧ B.t.c3 = 0 ∧ B.t.c4 = 0)
    (hρ : 0 < B.t.c1) {e : ℝ} (h0 : 0 < 1 + e) (hsg : (B.neg = true → e < 0) ∧ (B.neg = false → 0 < e))
    (ht : |e * KI - B.t.c0| ≤ B.t.c1) : ∃ M, M ∈ pcHull (K (1 + e)) \ qcHull (K (1 + e)) := by
  have hρ' : (0:ℝ) < B.t.c1 := by exact_mod_cast hρ
  have he : e ≠ 0 := by
    cases hb : B.neg
    · exact (hsg.2 hb).ne'
    · exact (hsg.1 hb).ne
  have hθ : |(e * KI - B.t.c0) / B.t.c1| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ', div_le_one hρ']; exact ht
  obtain ⟨M, ⟨d⟩⟩ := esound hθ B (t := e) (by
    rw [Mem, ev, hc.1, hc.2.1, hc.2.2]
    have : e * KI - (B.t.c0 + B.t.c1 * ((e * KI - B.t.c0) / B.t.c1) +
        ((0 : Int) : ℝ) * ((e * KI - B.t.c0) / B.t.c1) ^ 2 + ((0 : Int) : ℝ) * ((e * KI - B.t.c0) / B.t.c1) ^ 3 +
        ((0 : Int) : ℝ) * ((e * KI - B.t.c0) / B.t.c1) ^ 4) = 0 := by
      field_simp; push_cast; ring
    rw [this, abs_zero]; exact Nat.cast_nonneg _) he hsg hok
  exact ⟨M, criterion h0 AF d⟩

end ThreeWell.Cert

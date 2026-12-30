import ThreeWell.Cert.Primal
import ThreeWell.Cert.Meaning
import ThreeWell.Dual

/-! Soundness of the checker: if `B.ok = true`, the data of the criterion exist for every `t` in the interval. -/

open Matrix

namespace ThreeWell.Cert

variable {θ : ℝ}

/-! ### Definite forms -/

theorem quad2 {A B C x y : ℝ} (h1 : 0 < A) (h2 : 0 < A * C - B * B) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 * A + 2 * x * y * B + y ^ 2 * C := by
  have e : A * (x ^ 2 * A + 2 * x * y * B + y ^ 2 * C) = (A * x + B * y) ^ 2 + (A * C - B * B) * y ^ 2 := by
    ring
  refine pos_of_mul_pos_right (a := A) ?_ h1.le
  rw [e]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by rcases h with h | h; exacts [h, absurd hy h]
    subst hy
    have : 0 < (A * x + B * 0) ^ 2 := by
      have : A * x + B * 0 ≠ 0 := by simpa using mul_ne_zero h1.ne' hx
      positivity
    simpa using this
  · have : 0 < (A * C - B * B) * y ^ 2 := by positivity
    positivity

theorem quad3 {a b c d e f x y z : ℝ} (h1 : 0 < a) (h2 : 0 < a * d - b * b)
    (h3 : 0 < (b * e - d * c) * c + ((b * c - a * e) * e + (a * d - b * b) * f))
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  set m := a * d - b * b with hm
  set D := (b * e - d * c) * c + ((b * c - a * e) * e + m * f) with hD
  have id : a * m * (a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z) =
      m * (a * x + b * y + c * z) ^ 2 + (m * y + (a * e - b * c) * z) ^ 2 + a * D * z ^ 2 := by
    rw [hD, hm]; ring
  refine pos_of_mul_pos_right (a := a * m) ?_ (mul_pos h1 h2).le
  rw [id]
  by_cases hz : z = 0
  · subst hz
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by simpa using h
      have : 0 < m * (a * x) ^ 2 := by have := mul_ne_zero h1.ne' hx; positivity
      simpa using this
    · have : 0 < (m * y) ^ 2 := by have := mul_ne_zero h2.ne' hy; positivity
      have h0 : 0 ≤ m * (a * x + b * y) ^ 2 := by positivity
      simp only [mul_zero, add_zero]
      nlinarith
  · have : 0 < a * D * z ^ 2 := by positivity
    have h0 : 0 ≤ m * (a * x + b * y + c * z) ^ 2 := by positivity
    nlinarith [sq_nonneg (m * y + (a * e - b * c) * z)]

theorem all4' : ∀ m a : Fin 4, a = m ∨ a = m + 1 ∨ a = m + 2 ∨ a = m + 3 := by decide

/-- three principal minors of `-H` on the coordinates other than `m` -/
theorem neg_line {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : H.IsSymm) {h : S4 ℝ}
    (hh : ∀ a b : Fin 4, h.get a b = -H a b) (m : Fin 4)
    (h1 : 0 < h.get (m + 1 : Fin 4) (m + 1 : Fin 4)) (h2 : 0 < min2 h (m + 1 : Fin 4) (m + 2 : Fin 4))
    (h3 : 0 < min3 h (m + 1 : Fin 4) (m + 2 : Fin 4) (m + 3 : Fin 4)) {v : Q4} (hv : v m = 0) (hv0 : v ≠ 0) :
    bil H v v < 0 := by
  have sy : ∀ a b, H a b = H b a := fun a b => by rw [← hs.apply]
  simp only [min2, min3, hh] at h1 h2 h3
  have hne : v (m + 1) ≠ 0 ∨ v (m + 2) ≠ 0 ∨ v (m + 3) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv0
    ext a
    rcases all4' m a with rfl | rfl | rfl | rfl
    exacts [hv, hc.1, hc.2.1, hc.2.2]
  have q := quad3 h1 h2 h3 hne
  have e : bil H v v = -(-H (m + 1) (m + 1) * v (m + 1) ^ 2 + -H (m + 2) (m + 2) * v (m + 2) ^ 2 +
      -H (m + 3) (m + 3) * v (m + 3) ^ 2 + 2 * -H (m + 1) (m + 2) * v (m + 1) * v (m + 2) +
      2 * -H (m + 1) (m + 3) * v (m + 1) * v (m + 3) + 2 * -H (m + 2) (m + 3) * v (m + 2) * v (m + 3)) := by
    simp only [bil, dotProduct, mulVec, Fin.sum_univ_four]
    fin_cases m <;> simp at hv ⊢ <;>
      simp only [hv, sy 1 0, sy 2 0, sy 3 0, sy 2 1, sy 3 1, sy 3 2] <;> ring
  rw [e]; linarith

theorem sum4 {a b m n : Fin 4} (h : distinct4 a b m n = true) (f : Fin 4 → ℝ) :
    ∑ i, f i = f a + f b + f m + f n := by
  have hu : (Finset.univ : Finset (Fin 4)) = {a, b, m, n} := by revert a b m n; decide
  have hd : a ∉ ({b, m, n} : Finset (Fin 4)) ∧ b ∉ ({m, n} : Finset (Fin 4)) ∧ m ∉ ({n} : Finset (Fin 4)) := by
    clear hu; revert a b m n; decide
  rw [hu, Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2, Finset.sum_singleton]
  ring

theorem all4 {a b m n : Fin 4} (h : distinct4 a b m n = true) (c : Fin 4) :
    c = a ∨ c = b ∨ c = m ∨ c = n := by revert a b m n c; decide

theorem neg_plane {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : H.IsSymm) {h : S4 ℝ}
    (hh : ∀ a b : Fin 4, h.get a b = -H a b) {a b m n : Fin 4} (hd : distinct4 a b m n = true)
    (h1 : 0 < h.get a a) (h2 : 0 < min2 h a b) {v : Q4} (hm : v m = 0) (hn : v n = 0) (hv0 : v ≠ 0) :
    bil H v v < 0 := by
  have sy : ∀ a b, H a b = H b a := fun a b => by rw [← hs.apply]
  simp only [min2, hh] at h1 h2
  have hne : v a ≠ 0 ∨ v b ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv0
    ext c
    rcases all4 hd c with rfl | rfl | rfl | rfl
    exacts [hc.1, hc.2, hm, hn]
  have q := quad2 h1 h2 hne
  have e : bil H v v = -(v a ^ 2 * -H a a + 2 * v a * v b * -H a b + v b ^ 2 * -H b b) := by
    simp only [bil, dotProduct, mulVec, sum4 hd, hm, hn, sy b a]; ring
  rw [e]; linarith

/-! ### The final statement -/

theorem line_kernel {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : H.IsSymm) {h : S4 ℝ}
    (hh : ∀ a b : Fin 4, h.get a b = -H a b) (m : Fin 4)
    (h1 : 0 < h.get (m + 1 : Fin 4) (m + 1 : Fin 4)) (h2 : 0 < min2 h (m + 1 : Fin 4) (m + 2 : Fin 4))
    (h3 : 0 < min3 h (m + 1 : Fin 4) (m + 2 : Fin 4) (m + 3 : Fin 4)) {y : Q4} (hy : y m ≠ 0)
    (eq : ∀ a : Fin 4, bil H (Pi.single a 1) y = 0) (z : Q4) :
    bil H z z ≤ 0 ∧ (bil H z z = 0 ↔ z ∈ Submodule.span ℝ {y}) := by
  refine kernel_exact hs _ (LinearMap.ker (LinearMap.proj m : Q4 →ₗ[ℝ] ℝ)) (fun x => ?_) ?_ ?_ z
  · refine ⟨(x m / y m) • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y),
      x - (x m / y m) • y, ?_, by abel⟩
    simp [hy]
  · refine (four_equations (b := fun a => Pi.single a 1) (fun x => ⟨x, ?_⟩)).2 fun a => ?_
    · ext c; simp [Finset.sum_apply, Pi.single_apply]
    · rw [bil_symm hs]; exact eq a
  · intro v hv hv0
    exact neg_line hs hh m h1 h2 h3 (by simpa using hv) hv0

theorem plane_kernel {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : H.IsSymm) {h : S4 ℝ}
    (hh : ∀ a b : Fin 4, h.get a b = -H a b) {a b m n : Fin 4} (hd : distinct4 a b m n = true)
    (h1 : 0 < h.get a a) (h2 : 0 < min2 h a b) {u w : Q4} (hm : u m * w n - u n * w m ≠ 0)
    (e1 : bil H u u = 0) (e2 : bil H u w = 0) (e3 : bil H w w = 0)
    (e4 : bil H (Pi.single a 1) u = 0) (e5 : bil H (Pi.single b 1) u = 0)
    (e6 : bil H (Pi.single a 1) w = 0) (e7 : bil H (Pi.single b 1) w = 0) (z : Q4) :
    bil H z z ≤ 0 ∧ (bil H z z = 0 ↔ z ∈ Submodule.span ℝ {u, w}) := by
  have dec : ∀ x : Q4, ∃ c1 c2 : ℝ, (x - (c1 • u + c2 • w)) m = 0 ∧ (x - (c1 • u + c2 • w)) n = 0 := by
    intro x
    refine ⟨(x m * w n - x n * w m) / (u m * w n - u n * w m),
      (u m * x n - u n * x m) / (u m * w n - u n * w m), ?_, ?_⟩ <;>
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hm]
      ring
  refine kernel_exact hs _ (LinearMap.ker (LinearMap.proj m : Q4 →ₗ[ℝ] ℝ) ⊓
    LinearMap.ker (LinearMap.proj n : Q4 →ₗ[ℝ] ℝ)) (fun x => ?_) ?_ ?_ z
  · obtain ⟨c1, c2, k1, k2⟩ := dec x
    refine ⟨c1 • u + c2 • w, Submodule.mem_span_pair.2 ⟨c1, c2, rfl⟩, x - (c1 • u + c2 • w), ?_, by abel⟩
    exact ⟨by simpa using k1, by simpa using k2⟩
  · refine (seven_equations hs (b := Pi.single a 1) (b' := Pi.single b 1) (fun x => ?_)).2
      ⟨e1, e2, e3, e4, e5, e6, e7⟩
    obtain ⟨c1, c2, k1, k2⟩ := dec x
    refine ⟨c1, c2, (x - (c1 • u + c2 • w)) a, (x - (c1 • u + c2 • w)) b, ?_⟩
    have e : x - (c1 • u + c2 • w) = (x - (c1 • u + c2 • w)) a • (Pi.single a 1 : Q4) +
        (x - (c1 • u + c2 • w)) b • (Pi.single b 1 : Q4) := by
      generalize x - (c1 • u + c2 • w) = r at *
      have hne : a ≠ b ∧ a ≠ m ∧ a ≠ n ∧ b ≠ m ∧ b ≠ n := by
        clear * - hd; revert a b m n; decide
      ext c
      rcases all4 hd c with rfl | rfl | rfl | rfl
      · simp [hne.1.symm, hne.1]
      · simp [hne.1.symm, hne.1]
      · simp [hne.2.1.symm, hne.2.2.2.1.symm, k1, hne.2.1, hne.2.2.2.1]
      · simp [hne.2.2.1.symm, hne.2.2.2.2.symm, k2, hne.2.2.1, hne.2.2.2.2]
    rw [add_assoc, ← e]; abel
  · rintro v ⟨hv1, hv2⟩ hv0
    exact neg_plane hs hh hd h1 h2 (by simpa using hv1) (by simpa using hv2) hv0

theorem finrank_pair {u w : Q4} {m n : Fin 4} (hm : u m * w n - u n * w m ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {u, w}) = 2 := by
  have hi : LinearIndependent ℝ ![u, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 : s * u m + t * w m = 0 := by simpa using congrFun hst m
    have e2 : s * u n + t * w n = 0 := by simpa using congrFun hst n
    constructor
    · have : s * (u m * w n - u n * w m) = 0 := by linear_combination w n * e1 - w m * e2
      exact (mul_eq_zero.1 this).resolve_right hm
    · have : t * (u m * w n - u n * w m) = 0 := by linear_combination u m * e2 - u n * e1
      exact (mul_eq_zero.1 this).resolve_right hm
  have := finrank_span_eq_card hi
  rw [Fintype.card_fin] at this
  rwa [show Set.range ![u, w] = {u, w} by simp [Matrix.range_cons, Set.pair_comm]] at this

theorem sep_pos {p q : Nat → ℝ} {t : ℝ} {i k : Fin 3} {y u w : V4 ℝ} (hy : toQ y ≠ 0)
    (h1 : 0 < sep p q t i k y u u)
    (h2 : 0 < sep p q t i k y u u * sep p q t i k y w w - sep p q t i k y u w * sep p q t i k y u w)
    {x : Q4} (hx : x ∈ Submodule.span ℝ {toQ u, toQ w}) (hx0 : x ≠ 0) :
    0 < (![p 0, p 1, p 2]) ⬝ᵥ (cof (Rq (toQ y) * U t i - Rq x * U t k) *ᵥ ![q 0, q 1, q 2]) := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [← toQ_comb] at hx0 ⊢
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx0
    rw [toQ_comb, hc.1, hc.2]; simp
  have := quad2 h1 h2 hne
  rw [← sep_comb, sep_eq p q t i k y _ hy hx0] at this
  exact pos_of_mul_pos_right this (mul_nonneg (nsq_nonneg _) (nsq_nonneg _))

theorem sound (hθ : |θ| ≤ 1) (B : Box) {t : ℝ} (ht : Mem θ t B.t) (hok : B.ok = true) :
    ∃ M : M3, Nonempty (Data t M) := by
  simp only [Box.ok, Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
  obtain ⟨v, hv, hE⟩ := primal hθ B ht h1
  obtain ⟨s, hs, hG⟩ := dual hθ B ht hv h2
  simp only [Box.ok3, Box.ok4, Box.ok5, Box.ok6, Bool.and_eq_true, decide_eq_true_eq] at h3 h4 h5 h6
  obtain ⟨⟨⟨⟨⟨⟨hij, hik, hjk⟩, d⟩, d'⟩, y0⟩, mn⟩, mn'⟩ := h3
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h4
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := h5
  obtain ⟨n1, n2⟩ := h6
  have C := c1_of B.i B.j B.k t v hE
  have hH := fun k => Hm_mem hθ hs ht k
  have hF := Fv_mem hθ B.i B.j B.k ht hv
  have hP : ∀ a, Mem θ (((B.p.getD a 0 : Int) : ℝ) * 1) (B.P a) := fun a => mem_smul _ mem_one
  have hQ : ∀ a, Mem θ (((B.q.getD a 0 : Int) : ℝ) * 1) (B.Q a) := fun a => mem_smul _ mem_one
  have pos := fun {x : ℝ} {X : TM} (h : Mem θ x X) (h' : X.pos = true) => pos_of_pos hθ h h'
  have y0' : toQ v.y B.m1 ≠ 0 := by rw [toQ_get]; exact ne_of_nz hθ (hv.y.get _) y0
  have hy : toQ v.y ≠ 0 := fun h => y0' (by rw [h]; rfl)
  have mu : toQ v.u B.m * toQ v.w B.n - toQ v.u B.n * toQ v.w B.m ≠ 0 := by
    simp only [toQ_get]; exact ne_of_nz hθ (minor_mem hθ hv.u hv.w _ _) mn
  have mu' : toQ v.u' B.m' * toQ v.w' B.n' - toQ v.u' B.n' * toQ v.w' B.m' ≠ 0 := by
    simp only [toQ_get]; exact ne_of_nz hθ (minor_mem hθ hv.u' hv.w' _ _) mn'
  -- the equations for the forms
  have G : ∀ c < 18, ∀ (k : Fin 3), pairK B.i B.j B.k c = k →
      bil (HG (toM (alph s)) (toM (bet s)) 1 t k) (toQ (pairX v B.a B.b B.a' B.b' c)) (toQ (pairY v c)) = 0 := by
    intro c hc k hk
    rw [← grow_eq, ← hk, hG c hc, sub_self]
  have sepm := fun (k : Fin 3) {x z : V4 ℝ} {X Z : V4 TM} (hx : MV θ x X) (hz : MV θ z Z) =>
    sep_mem hθ hP hQ ht B.i k hv.y hx hz
  let L : Fin 3 → Submodule ℝ Q4 := fun l => if l = B.i then Submodule.span ℝ {toQ v.y} else
    if l = B.j then Submodule.span ℝ {toQ v.u, toQ v.w} else Submodule.span ℝ {toQ v.u', toQ v.w'}
  have Li : L B.i = Submodule.span ℝ {toQ v.y} := by simp [L]
  have Lj : L B.j = Submodule.span ℝ {toQ v.u, toQ v.w} := by simp [L, hij.symm]
  have Lk : L B.k = Submodule.span ℝ {toQ v.u', toQ v.w'} := by simp [L, hik.symm, hjk.symm]
  have ker : ∀ l z, bil (HG (toM (alph s)) (toM (bet s)) 1 t l) z z ≤ 0 ∧
      (bil (HG (toM (alph s)) (toM (bet s)) 1 t l) z z = 0 ↔ z ∈ L l) := by
    intro l z
    have sy := HE_symm (toM (alph s) * U t l + toM (bet s) * cof (U t l)) 1
    have : l = B.i ∨ l = B.j ∨ l = B.k := by
      have a1 := hij; have a2 := hik; have a3 := hjk
      generalize B.i = i at *; generalize B.j = j at *; generalize B.k = k at *
      clear * - a1 a2 a3; revert i j k l; decide
    rcases this with rfl | rfl | rfl
    · rw [Li]
      refine line_kernel sy (Hm_eq s t B.i) B.m1 (pos ((hH _).get _ _) g1) (pos (min2_mem hθ (hH _) _ _) g2)
        (pos (min3_mem hθ (hH _) _ _ _) g3) y0' (fun a => ?_) z
      rw [← toQ_unit]
      fin_cases a
      exacts [G 0 (by norm_num) B.i rfl, G 1 (by norm_num) B.i rfl, G 2 (by norm_num) B.i rfl,
        G 3 (by norm_num) B.i rfl]
    · rw [Lj]
      refine plane_kernel sy (Hm_eq s t B.j) d (pos ((hH _).get _ _) g4) (pos (min2_mem hθ (hH _) _ _) g5) mu
        (G 4 (by norm_num) B.j rfl) (G 5 (by norm_num) B.j rfl) (G 6 (by norm_num) B.j rfl) ?_ ?_ ?_ ?_ z <;>
        rw [← toQ_unit]
      exacts [G 7 (by norm_num) B.j rfl, G 8 (by norm_num) B.j rfl, G 9 (by norm_num) B.j rfl,
        G 10 (by norm_num) B.j rfl]
    · rw [Lk]
      refine plane_kernel sy (Hm_eq s t B.k) d' (pos ((hH _).get _ _) g6) (pos (min2_mem hθ (hH _) _ _) g7) mu'
        (G 11 (by norm_num) B.k rfl) (G 12 (by norm_num) B.k rfl) (G 13 (by norm_num) B.k rfl) ?_ ?_ ?_ ?_ z <;>
        rw [← toQ_unit]
      exacts [G 14 (by norm_num) B.k rfl, G 15 (by norm_num) B.k rfl, G 16 (by norm_num) B.k rfl,
        G 17 (by norm_num) B.k rfl]
  have nn := colsq_mem hθ hF B.i
  refine ⟨toM (Fv B.i B.j B.k t v), ⟨{
    i := B.i, j := B.j, k := B.k, hij := hij, hik := hik, hjk := hjk, L := L
    yi := toQ v.y, hyi := hy, hLi := Li
    hLj := by rw [Lj]; exact finrank_pair mu
    hLk := by rw [Lk]; exact finrank_pair mu'
    N := 5, w := welF B.i B.j B.k, y := yF v
    hyL := ?_
    mass := C.mass, hM := C.hM, hcof := C.hcof, hdet := C.hdet
    α := toM (alph s), β := toM (bet s), c := 1
    hG := fun l y => by rw [G_eq_bil]; exact (ker l y).1
    hker := fun l y => by rw [G_eq_bil]; exact (ker l y).2
    p := ![((B.p.getD 0 0 : Int) : ℝ) * 1, ((B.p.getD 1 0 : Int) : ℝ) * 1, ((B.p.getD 2 0 : Int) : ℝ) * 1]
    q := ![((B.q.getD 0 0 : Int) : ℝ) * 1, ((B.q.getD 1 0 : Int) : ℝ) * 1, ((B.q.getD 2 0 : Int) : ℝ) * 1]
    hsep := ?_
    hone := ?_
    ht := ?_ }⟩⟩
  · intro n
    fin_cases n
    · change toQ v.y ∈ L B.i; rw [Li]; exact Submodule.mem_span_singleton_self _
    · change toQ v.u ∈ L B.j; rw [Lj]; exact Submodule.subset_span (by simp)
    · change toQ v.w ∈ L B.j; rw [Lj]; exact Submodule.subset_span (by simp)
    · change toQ v.u' ∈ L B.k; rw [Lk]; exact Submodule.subset_span (by simp)
    · change toQ v.w' ∈ L B.k; rw [Lk]; exact Submodule.subset_span (by simp)
  · rintro l (rfl | rfl) x hx hx0
    · rw [Lj] at hx
      exact sep_pos (p := fun a => ((B.p.getD a 0 : Int) : ℝ) * 1) (q := fun a => ((B.q.getD a 0 : Int) : ℝ) * 1)
        hy (pos (sepm B.j hv.u hv.u) s1) (pos (mem_sub (mem_mul hθ (sepm B.j hv.u hv.u) (sepm B.j hv.w hv.w))
          (mem_mul hθ (sepm B.j hv.u hv.w) (sepm B.j hv.u hv.w))) s2) hx hx0
    · rw [Lk] at hx
      exact sep_pos (p := fun a => ((B.p.getD a 0 : Int) : ℝ) * 1) (q := fun a => ((B.q.getD a 0 : Int) : ℝ) * 1)
        hy (pos (sepm B.k hv.u' hv.u') s3) (pos (mem_sub (mem_mul hθ (sepm B.k hv.u' hv.u') (sepm B.k hv.w' hv.w'))
          (mem_mul hθ (sepm B.k hv.u' hv.w') (sepm B.k hv.u' hv.w'))) s4) hx hx0
  · rw [← colsq_eq]
    exact sub_ne_zero.1 (ne_of_nz hθ (mem_sub nn mem_one) n1)
  · rw [← colsq_eq, sq]
    exact sub_ne_zero.1 (ne_of_nz hθ (mem_sub nn (mem_mul hθ ht ht)) n2)

/-- A checked box gives `K^pc ≠ K^qc` for all `t` in its interval. -/
theorem box_theorem (AF : ZeroOneLaw) (B : Box) (hok : B.ok = true) (hc : B.t.c2 = 0 ∧ B.t.c3 = 0 ∧ B.t.c4 = 0)
    (hρ : 0 < B.t.c1) {t : ℝ} (ht0 : 0 < t) (ht : |t * KI - B.t.c0| ≤ B.t.c1) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  have hρ' : (0:ℝ) < B.t.c1 := by exact_mod_cast hρ
  have hθ : |(t * KI - B.t.c0) / B.t.c1| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ', div_le_one hρ']; exact ht
  obtain ⟨M, ⟨d⟩⟩ := sound hθ B (t := t) (by
    rw [Mem, ev, hc.1, hc.2.1, hc.2.2]
    have : t * KI - (B.t.c0 + B.t.c1 * ((t * KI - B.t.c0) / B.t.c1) +
        ((0 : Int) : ℝ) * ((t * KI - B.t.c0) / B.t.c1) ^ 2 + ((0 : Int) : ℝ) * ((t * KI - B.t.c0) / B.t.c1) ^ 3 +
        ((0 : Int) : ℝ) * ((t * KI - B.t.c0) / B.t.c1) ^ 4) = 0 := by
      field_simp; push_cast; ring
    rw [this, abs_zero]; exact Nat.cast_nonneg _) hok
  exact ⟨M, criterion ht0 AF d⟩

end ThreeWell.Cert

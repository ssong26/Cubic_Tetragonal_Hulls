import ThreeWell.Theorem11

/-! **Corollary 1.2**: `K^qc ≠ K^pc` and `K^qc ≠ K*`, where `K*` is the set in Conjecture 3.1 of Muehlemann's thesis. -/

open MeasureTheory Matrix

namespace ThreeWell

/-- squared Euclidean length -/
def len2 (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The rotations of the cube: rotations with integer entries. -/
def P24 : Set M3 := {P | P ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ ∀ i j, ∃ n : ℤ, P i j = n}

/-- The four functions `|A(e₁+e₂+e₃)|²`, `|cof A (e₁+e₂+e₃)|²`, `|A e₁|² + |cof A e₁|²`,
`|A(e₁+e₂)|² + |cof A (e₁-e₂)|²`. -/
def good : Fin 4 → M3 → ℝ := ![
  fun A => len2 (A *ᵥ ![1, 1, 1]),
  fun A => len2 (cof A *ᵥ ![1, 1, 1]),
  fun A => len2 (A *ᵥ ![1, 0, 0]) + len2 (cof A *ᵥ ![1, 0, 0]),
  fun A => len2 (A *ᵥ ![1, 1, 0]) + len2 (cof A *ᵥ ![1, -1, 0])]

/-- The set `K*`, with `U₁ = diag(η₃, η₁, η₁)`. -/
def Kstar (η₁ η₃ : ℝ) : Set M3 :=
  {A | (∀ g, ∀ P ∈ P24, good g (A * P) ≤ good g (diagonal ![η₃, η₁, η₁])) ∧ A.det = (diagonal ![η₃, η₁, η₁]).det}

/-- the common form of the four functions -/
def quad (v w : Fin 3 → ℝ) (A : M3) : ℝ := len2 (A *ᵥ v) + len2 (cof A *ᵥ w)

theorem good_eq (g : Fin 4) : ∃ v w, ∀ A, good g A = quad v w A := by
  fin_cases g
  · exact ⟨![1, 1, 1], 0, fun A => by simp [good, quad, len2]⟩
  · exact ⟨0, ![1, 1, 1], fun A => by simp [good, quad, len2]⟩
  · exact ⟨![1, 0, 0], ![1, 0, 0], fun A => rfl⟩
  · exact ⟨![1, 1, 0], ![1, -1, 0], fun A => rfl⟩

theorem quad_mul (v w : Fin 3 → ℝ) (A P : M3) : quad v w (A * P) = quad (P *ᵥ v) (cof P *ᵥ w) A := by
  simp only [quad, cof_mul, mulVec_mulVec]

theorem compact_wells (η₁ η₃ : ℝ) : IsCompact (wells η₁ η₃) := by
  have : wells η₁ η₃ = ⋃ k : Fin 3, (fun R : M3 => R * (η₁ • (1 : M3) + (η₃ - η₁) • Matrix.single k k (1:ℝ))) ''
      {R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} := by
    ext X
    simp only [wells, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨R, hR, k, rfl⟩; exact ⟨k, R, hR, rfl⟩
    · rintro ⟨k, R, hR, rfl⟩; exact ⟨R, hR, k, rfl⟩
  rw [this]
  exact isCompact_iUnion fun k => compact_SO.image (continuous_id.matrix_mul continuous_const)

/-- the four functions are polyconvex: a bound on a compact set holds on its polyconvex hull -/
theorem quad_le_of_pcHull {S : Set M3} (hS : IsCompact S) {v w : Fin 3 → ℝ} {c : ℝ} (h : ∀ X ∈ S, quad v w X ≤ c)
    {F : M3} (hF : F ∈ pcHull S) : quad v w F ≤ c := by
  obtain ⟨μ, hp, h0, h1, h2, -⟩ := hF
  have ae : ∀ᵐ X ∂μ, X ∈ S := (measure_eq_zero_iff_ae_notMem.1 h0).mono fun X hX => by simpa using hX
  have int : ∀ f : M3 → ℝ, Continuous f → Integrable f μ := fun f hf => by
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae.mono fun X hX => hC X hX)
  have cc := continuous_cof
  have e1 : ∀ i j, ∫ X, X i j ∂μ = F i j := fun i j => by rw [← h1]; rfl
  -- the affine function that touches at `F`
  let L : M3 → ℝ := fun X => ∑ i, ∑ j, 2 * (F *ᵥ v) i * v j * X i j + ∑ i, ∑ j, 2 * (cof F *ᵥ w) i * w j * cof X i j
  have hL : ∫ X, L X ∂μ = 2 * quad v w F := by
    have I1 : ∀ i j, Integrable (fun X : M3 => 2 * (F *ᵥ v) i * v j * X i j) μ := fun i j => int _ (by fun_prop)
    have I2 : ∀ i j, Integrable (fun X : M3 => 2 * (cof F *ᵥ w) i * w j * cof X i j) μ := fun i j =>
      int _ (continuous_const.mul (cc i j))
    have S1 : ∀ i, Integrable (fun X : M3 => ∑ j, 2 * (F *ᵥ v) i * v j * X i j) μ := fun i =>
      integrable_finsetSum _ fun j _ => I1 i j
    have S2 : ∀ i, Integrable (fun X : M3 => ∑ j, 2 * (cof F *ᵥ w) i * w j * cof X i j) μ := fun i =>
      integrable_finsetSum _ fun j _ => I2 i j
    have T1 := integrable_finsetSum Finset.univ fun i _ => S1 i
    have T2 := integrable_finsetSum Finset.univ fun i _ => S2 i
    have e : ∫ X, L X ∂μ = ∫ X, (∑ i, ∑ j, 2 * (F *ᵥ v) i * v j * X i j) ∂μ +
        ∫ X, (∑ i, ∑ j, 2 * (cof F *ᵥ w) i * w j * cof X i j) ∂μ := integral_add T1 T2
    rw [e, integral_finsetSum _ fun i _ => S1 i, integral_finsetSum _ fun i _ => S2 i]
    simp_rw [integral_finsetSum _ fun j _ => I1 _ j, integral_finsetSum _ fun j _ => I2 _ j, integral_const_mul, e1, h2]
    simp only [quad, len2, mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hle : ∀ᵐ X ∂μ, L X ≤ c + quad v w F := ae.mono fun X hX => by
    have a := h X hX
    have b : quad v w X + quad v w F - L X = len2 (X *ᵥ v - F *ᵥ v) + len2 (cof X *ᵥ w - cof F *ᵥ w) := by
      simp only [L, quad, len2, mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
    have n : ∀ x, 0 ≤ len2 x := fun x => by unfold len2; positivity
    linarith [n (X *ᵥ v - F *ᵥ v), n (cof X *ᵥ w - cof F *ᵥ w)]
  have cL : Continuous L := by
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul (cc i j))
  have := integral_mono_ae (int L cL) (integrable_const _) hle
  rw [hL] at this
  simp at this
  linarith

/-- if the wells lie in `K*`, so does their polyconvex hull -/
theorem pcHull_subset_Kstar {η₁ η₃ : ℝ} (h1 : η₁ ≠ 0) (h : wells η₁ η₃ ⊆ Kstar η₁ η₃) :
    pcHull (wells η₁ η₃) ⊆ Kstar η₁ η₃ := by
  intro F hF
  refine ⟨fun g P hP => ?_, ?_⟩
  · obtain ⟨v, w, e⟩ := good_eq g
    rw [e (F * P), quad_mul]
    refine quad_le_of_pcHull (compact_wells _ _) (fun X hX => ?_) hF
    rw [← quad_mul, ← e]; exact (h hX).1 g P hP
  · obtain ⟨μ, hp, h0, -, -, hdet⟩ := hF
    rw [← hdet, integral_congr_ae (g := fun _ => η₁ ^ 2 * η₃)
      ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun X hX => det_wells h1 (by simpa using hX))]
    simp [det_diagonal, Fin.prod_univ_three]; ring

theorem subset_qcHull {S : Set M3} (hS : MeasurableSet S) : S ⊆ qcHull S := by
  intro X hX
  have m : mean (Measure.dirac X) = X := by ext i j; simp [mean]
  refine ⟨Measure.dirac X, ⟨inferInstance, ⟨{X}, isCompact_singleton, by simp⟩, fun h hh => ?_⟩, ?_, m⟩
  · rw [m, integral_dirac]
  · rw [Measure.dirac_apply' _ hS.compl]; simp [hX]

/-- **Corollary 1.2.** The conjecture `K^qc = K^pc = K^lc = K*` fails for all `η₁ ≠ η₃`. -/
theorem corollary_two (AF : ZeroOneLaw) {η₁ η₃ : ℝ} (h1 : 0 < η₁) (h3 : 0 < η₃) (hne : η₁ ≠ η₃) :
    qcHull (wells η₁ η₃) ≠ pcHull (wells η₁ η₃) ∧ qcHull (wells η₁ η₃) ≠ Kstar η₁ η₃ := by
  have hs := main_theorem AF h1 h3 hne
  refine ⟨hs.ne, fun he => ?_⟩
  have hK : wells η₁ η₃ ⊆ Kstar η₁ η₃ := he ▸ subset_qcHull (measurable_wells _ _)
  exact (hs.trans_subset (pcHull_subset_Kstar h1.ne' hK)).ne he

/-- For `η₁ = 1` the wells do lie in `K*` (so the definition of `K*` is not too small). -/
theorem wells_subset_Kstar (t : ℝ) : wells 1 t ⊆ Kstar 1 t := by
  rw [← K_eq_wells]
  rintro _ ⟨R, hR, l, rfl⟩
  have rot : ∀ x, len2 (R *ᵥ x) = len2 x := fun x => by
    have a := (mem_SO hR).1
    have b : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, a, one_mulVec]
    simp only [dotProduct, Fin.sum_univ_three] at b
    simp only [len2]; linarith
  have lenU : ∀ x : Fin 3 → ℝ, len2 (U t l *ᵥ x) = len2 x + (t ^ 2 - 1) * x l ^ 2 := fun x => by
    fin_cases l <;> simp [len2, U, mulVec_diagonal] <;> ring
  have lenC : ∀ x : Fin 3 → ℝ, len2 (cof (U t l) *ᵥ x) = t ^ 2 * len2 x + (1 - t ^ 2) * x l ^ 2 := fun x => by
    rw [cof_U]; fin_cases l <;> simp [len2, mulVec_diagonal] <;> ring
  refine ⟨fun g P hP => ?_, ?_⟩
  · obtain ⟨hP, hZ⟩ := hP
    obtain ⟨c, r, -⟩ := mem_SO hP
    have rotP : ∀ x, len2 (P *ᵥ x) = len2 x := fun x => by
      have b : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ x := by
        rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, c, one_mulVec]
      simp only [dotProduct, Fin.sum_univ_three] at b
      simp only [len2]; linarith
    have val : ∀ v w, quad v w (R * U t l * P) =
        len2 v + t ^ 2 * len2 w + (t ^ 2 - 1) * ((P *ᵥ v) l ^ 2 - (P *ᵥ w) l ^ 2) := fun v w => by
      rw [quad_mul, cof_rot hP, quad, cof_well hR, ← mulVec_mulVec, ← mulVec_mulVec, rot, rot, lenU, lenC, rotP, rotP]
      ring
    -- the row `l` of `P` is a unit vector with integer entries
    have s : P l 0 * P l 0 + P l 1 * P l 1 + P l 2 * P l 2 = 1 := by
      have := congrFun (congrFun r l) l
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
    obtain ⟨z1, z2, z3⟩ : P l 0 * P l 1 = 0 ∧ P l 0 * P l 2 = 0 ∧ P l 1 * P l 2 = 0 := by
      obtain ⟨a, ha⟩ := hZ l 0; obtain ⟨b, hb⟩ := hZ l 1; obtain ⟨d, hd⟩ := hZ l 2
      rw [ha, hb, hd] at s ⊢
      have s : a * a + b * b + d * d = 1 := by exact_mod_cast s
      have k : ∀ x y : ℤ, x * x + y * y ≤ 1 → x * y = 0 := fun x y hh => by
        by_contra hxy
        have hx : x ≠ 0 := fun z => hxy (by simp [z])
        have hy : y ≠ 0 := fun z => hxy (by simp [z])
        have := mul_self_pos.2 hx; have := mul_self_pos.2 hy; omega
      exact ⟨by exact_mod_cast k a b (by nlinarith [mul_self_nonneg d]),
        by exact_mod_cast k a d (by nlinarith [mul_self_nonneg b]), by exact_mod_cast k b d (by nlinarith [mul_self_nonneg a])⟩
    have one : (P l 0 + P l 1 + P l 2) ^ 2 = 1 := by linear_combination s + 2 * z1 + 2 * z2 + 2 * z3
    have dif : (P l 0 + P l 1) ^ 2 - (P l 0 - P l 1) ^ 2 = 0 := by linear_combination 4 * z1
    have G : ∀ v w, quad v w (diagonal ![t, 1, 1]) = len2 v + t ^ 2 * len2 w + (t ^ 2 - 1) * (v 0 ^ 2 - w 0 ^ 2) := fun v w => by
      have : (diagonal ![t, 1, 1] : M3) = U t 0 := by
        rw [U]; congr 1; ext a; fin_cases a <;> simp
      rw [this, quad, cof_U]; simp [len2, U, mulVec_diagonal]; ring
    apply le_of_eq
    fin_cases g
    · have e : ∀ A, good 0 A = quad ![1, 1, 1] 0 A := fun A => by simp [good, quad, len2]
      change good 0 _ = good 0 _
      rw [e, e, val, G]
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; simp; linear_combination (t ^ 2 - 1) * one
    · have e : ∀ A, good 1 A = quad 0 ![1, 1, 1] A := fun A => by simp [good, quad, len2]
      change good 1 _ = good 1 _
      rw [e, e, val, G]
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; simp; linear_combination (1 - t ^ 2) * one
    · change quad ![1, 0, 0] ![1, 0, 0] _ = quad ![1, 0, 0] ![1, 0, 0] _
      rw [val, G]; ring
    · change quad ![1, 1, 0] ![1, -1, 0] _ = quad ![1, 1, 0] ![1, -1, 0] _
      rw [val, G]
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; simp; right; linear_combination dif
  · rw [det_mul, (mem_SO hR).2.2, U_det]; simp [det_diagonal, Fin.prod_univ_three]

end ThreeWell

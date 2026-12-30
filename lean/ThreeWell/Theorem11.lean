import ThreeWell.Hulls
import ThreeWell.Cert.Middle
import ThreeWell.Cert.MiddleS
import ThreeWell.Cert.MiddleH
import ThreeWell.Cert.Near
import ThreeWell.Cert.NearZero
import ThreeWell.Cert.NearInf

/-! **Theorem 1.1**, conditional on the zero–one law of Astala and Faraco only. -/

open MeasureTheory Matrix

namespace ThreeWell

/-- all parameters `t = η₃/η₁ ≠ 1` -/
theorem exists_point (AF : ZeroOneLaw) {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  rcases le_or_gt t 0.0019 with a | a
  · exact Cert.nearZero AF ht a
  rcases le_or_gt t 0.0506 with b | b
  · exact Cert.middleS AF a b
  rcases le_or_gt t 0.8525 with c | c
  · exact Cert.middleA AF (by linarith) c
  rcases lt_or_gt_of_ne h1 with d | d
  · have := Cert.nearN AF (e := t - 1) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this
  rcases le_or_gt t 1.1805 with e | e
  · have := Cert.nearP AF (e := t - 1) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this
  rcases le_or_gt t 10.96 with f | f
  · exact Cert.middleC AF (by linarith) f
  rcases le_or_gt t 100.5 with g | g
  · exact Cert.middleH AF (by linarith) g
  exact Cert.nearInf AF (by linarith)

/-- The set `K = ⋃ SO(3) U_k`, `U_k = η₁ I + (η₃ - η₁) e_k ⊗ e_k`. -/
def wells (η₁ η₃ : ℝ) : Set M3 :=
  {X | ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ k : Fin 3, X = R * (η₁ • (1 : M3) + (η₃ - η₁) • Matrix.single k k (1:ℝ))}

theorem wells_eq {η₁ : ℝ} (h : η₁ ≠ 0) (η₃ : ℝ) (k : Fin 3) :
    η₁ • (1 : M3) + (η₃ - η₁) • Matrix.single k k (1:ℝ) = η₁ • U (η₃ / η₁) k := by
  ext a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [U, Matrix.single] <;> field_simp

theorem compact_SO : IsCompact {R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} := by
  have : {R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} = Pq '' {y : Q4 | y ∈ (⊤ : Submodule ℝ Q4) ∧ nsq y = 1} := by
    ext R
    constructor
    · intro hR
      obtain ⟨y, hy, rfl⟩ := exists_quaternion hR
      have p := nsq_pos hy
      have sp := Real.sqrt_pos.2 p
      have n1 : nsq ((Real.sqrt (nsq y))⁻¹ • y) = 1 := by
        have : nsq ((Real.sqrt (nsq y))⁻¹ • y) = ((Real.sqrt (nsq y))⁻¹) ^ 2 * nsq y := by simp [nsq]; ring
        rw [this, inv_pow, Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']
      refine ⟨_, ⟨trivial, n1⟩, ?_⟩
      rw [Pq_eq (smul_ne_zero (inv_ne_zero sp.ne') hy), n1, one_smul, Rq_smul (inv_ne_zero sp.ne')]
    · rintro ⟨y, ⟨-, h⟩, rfl⟩
      have hy : y ≠ 0 := by rintro rfl; simp [nsq] at h
      rw [Pq_eq hy, h, one_smul]; exact Rq_mem hy
  rw [this]
  exact (compact_unit ⊤).image continuous_Pq

theorem measurable_wells (η₁ η₃ : ℝ) : MeasurableSet (wells η₁ η₃) := by
  have : wells η₁ η₃ = ⋃ k : Fin 3, (fun R : M3 => R * (η₁ • (1 : M3) + (η₃ - η₁) • Matrix.single k k (1:ℝ))) ''
      {R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} := by
    ext X
    simp only [wells, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨R, hR, k, rfl⟩; exact ⟨k, R, hR, rfl⟩
    · rintro ⟨k, R, hR, rfl⟩; exact ⟨R, hR, k, rfl⟩
  rw [this]
  exact MeasurableSet.iUnion fun k => (compact_SO.image (continuous_id.matrix_mul continuous_const)).measurableSet

theorem K_eq_wells (t : ℝ) : K t = wells 1 t := by
  have e : ∀ k : Fin 3, (1:ℝ) • (1 : M3) + (t - 1) • Matrix.single k k (1:ℝ) = U t k := fun k => by
    rw [wells_eq one_ne_zero, div_one, one_smul]
  ext X
  simp only [K, wells, Set.mem_ofPred_eq, e]

/-- **Theorem 1.1.** For `η₁, η₃ > 0`, `η₁ ≠ η₃` the quasiconvex hull of the three wells is strictly smaller than the
polyconvex hull. The only hypothesis is the zero–one law of Astala and Faraco. -/
theorem main_theorem (AF : ZeroOneLaw) {η₁ η₃ : ℝ} (h1 : 0 < η₁) (h3 : 0 < η₃) (hne : η₁ ≠ η₃) :
    qcHull (wells η₁ η₃) ⊂ pcHull (wells η₁ η₃) := by
  obtain ⟨M, hp, hq⟩ := exists_point AF (div_pos h3 h1) (fun h => hne ((div_eq_one_iff_eq h1.ne').1 h).symm)
  refine ⟨qcHull_subset_pcHull _, fun hsub => hq ?_⟩
  have fwd : ∀ X ∈ K (η₃ / η₁), η₁ • X ∈ wells η₁ η₃ := by
    rintro _ ⟨R, hR, k, rfl⟩
    exact ⟨R, hR, k, by rw [wells_eq h1.ne', Matrix.mul_smul]⟩
  have back : ∀ X ∈ wells η₁ η₃, η₁⁻¹ • X ∈ K (η₃ / η₁) := by
    rintro _ ⟨R, hR, k, rfl⟩
    exact ⟨R, hR, k, by rw [wells_eq h1.ne', Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]⟩
  have hF := hsub (pcHull_smul fwd (measurable_wells _ _) hp)
  have := qcHull_smul back (by rw [K_eq_wells]; exact measurable_wells _ _) hF
  rwa [smul_smul, inv_mul_cancel₀ h1.ne', one_smul] at this

theorem det_wells {η₁ η₃ : ℝ} (h1 : η₁ ≠ 0) {X : M3} (hX : X ∈ wells η₁ η₃) : X.det = η₁ ^ 2 * η₃ := by
  obtain ⟨R, hR, k, rfl⟩ := hX
  rw [wells_eq h1, det_mul, (mem_SO hR).2.2, det_smul, U_det, Fintype.card_fin]
  field_simp

/-- **Corollary 1.3.** The same with the austenite well `SO(3)`, if `η₁² η₃ ≠ 1`. -/
theorem corollary_four (AF : ZeroOneLaw) {η₁ η₃ : ℝ} (h1 : 0 < η₁) (h3 : 0 < η₃) (hne : η₁ ≠ η₃)
    (hd : η₁ ^ 2 * η₃ ≠ 1) :
    qcHull ({R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} ∪ wells η₁ η₃) ⊂
      pcHull ({R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} ∪ wells η₁ η₃) := by
  set S := {R : M3 | R ∈ specialOrthogonalGroup (Fin 3) ℝ} with hS
  refine ⟨qcHull_subset_pcHull _, fun hsub => ?_⟩
  obtain ⟨-, hns⟩ := main_theorem AF h1 h3 hne
  apply hns
  intro F hF
  have hF4 : F ∈ pcHull (S ∪ wells η₁ η₃) := by
    obtain ⟨μ, hp, h0, r⟩ := hF
    exact ⟨μ, hp, measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) h0, r⟩
  have detF : F.det = η₁ ^ 2 * η₃ := by
    obtain ⟨μ, hp, h0, -, -, hdet⟩ := hF
    rw [← hdet, integral_congr_ae (g := fun _ => η₁ ^ 2 * η₃)
      ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun X hX => det_wells h1.ne' (by simpa using hX))]
    simp
  obtain ⟨ν, hν, h0, hm⟩ := hsub hF4
  have := hν.prob
  refine ⟨ν, hν, ?_, hm⟩
  have mS : MeasurableSet S := compact_SO.measurableSet
  -- the determinant is `1` on `SO(3)` and `η₁² η₃` on the other wells
  have ae : ∀ᵐ X ∂ν, X.det = S.indicator (fun _ => 1 - η₁ ^ 2 * η₃) X + η₁ ^ 2 * η₃ := by
    refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun X hX => ?_
    have hX : X ∈ S ∪ wells η₁ η₃ := Set.notMem_compl_iff.1 hX
    by_cases hXS : X ∈ S
    · rw [Set.indicator_of_mem hXS, (mem_SO hXS).2.2]; ring
    · rw [Set.indicator_of_notMem hXS, zero_add]; exact det_wells h1.ne' (hX.resolve_left hXS)
  have hi := hν.integral_det
  rw [hm, detF, integral_congr_ae ae, integral_add ((integrable_const _).indicator mS) (integrable_const _),
    integral_indicator_const _ mS] at hi
  have z : ν.real S * (1 - η₁ ^ 2 * η₃) = 0 := by simpa using hi
  have z' : ν S = 0 := by
    have := (mul_eq_zero.1 z).resolve_right (sub_ne_zero.2 (Ne.symm hd))
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using this
  refine measure_mono_null (fun X hX => ?_) (measure_union_null h0 z')
  by_cases hXS : X ∈ S
  · exact Or.inr hXS
  · exact Or.inl fun h => h.elim hXS hX

end ThreeWell

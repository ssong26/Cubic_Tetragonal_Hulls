import ThreeWell.Criterion

/-! Proof of Proposition 2.1. -/

open MeasureTheory Matrix

namespace ThreeWell

variable {t : ℝ} {M : M3}

theorem continuous_polyaff (α β : M3) (c : ℝ) : Continuous (polyaff α β c) := by
  unfold polyaff
  have := continuous_cof
  fun_prop

theorem G_sum (α β : M3) (c t : ℝ) {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) :
    ∑ s, G α β c t (w s) (y s) =
      ∑ a, ∑ b, α a b * (∑ s, Pq (y s) * U t (w s)) a b +
      ∑ a, ∑ b, β a b * (∑ s, Pq (y s) * cof (U t (w s))) a b - c * ∑ s, nsq (y s) := by
  simp only [G, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.sum_apply,
    Fin.sum_univ_three]

theorem Data.f_zero (d : Data t M) : polyaff d.α d.β d.c M = 0 := by
  have h := G_sum d.α d.β d.c t d.w d.y
  rw [Finset.sum_eq_zero (fun s _ => (d.hker _ _).2 (d.hyL s)), ← d.hM, ← d.hcof, d.mass] at h
  rw [polyaff]; linarith

/-- `f ≤ 0` on `K`, with equality only at `R(y) U_l`, `y ∈ L_l`. -/
theorem Data.f_nonpos (d : Data t M) {X : M3} (hX : X ∈ K t) : polyaff d.α d.β d.c X ≤ 0 := by
  obtain ⟨R, hR, l, rfl⟩ := hX
  obtain ⟨y, hy, rfl⟩ := exists_quaternion hR
  have := d.hG l y
  rw [G_eq _ _ _ _ _ hy] at this
  exact nonpos_of_mul_nonpos_right this (nsq_pos hy)

/-- The circle `R(L_l) U_l` (a point for `l = i`). -/
def circ (t : ℝ) (L : Submodule ℝ Q4) (l : Fin 3) : Set M3 :=
  {X | ∃ y ∈ L, y ≠ 0 ∧ X = Rq y * U t l}

theorem Data.support (d : Data t M) {X : M3} (hX : X ∈ K t) (h0 : polyaff d.α d.β d.c X = 0) :
    ∃ l, X ∈ circ t (d.L l) l := by
  obtain ⟨R, hR, l, rfl⟩ := hX
  obtain ⟨y, hy, rfl⟩ := exists_quaternion hR
  exact ⟨l, y, (d.hker l y).1 (by rw [G_eq _ _ _ _ _ hy, h0, mul_zero]), hy, rfl⟩

theorem Rq_smul {r : ℝ} (hr : r ≠ 0) (y : Q4) : Rq (r • y) = Rq y := by
  have h1 : nsq (r • y) = r ^ 2 * nsq y := by simp [nsq]; ring
  have h2 : Pq (r • y) = r ^ 2 • Pq y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pq] <;> ring
  rw [Rq, h1, h2, smul_smul, Rq]
  congr 1
  rw [mul_inv, mul_comm (r^2)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr), mul_one]

theorem continuous_nsq : Continuous nsq := by unfold nsq; fun_prop

theorem continuous_Pq : Continuous Pq := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Pq] <;> fun_prop

/-- unit vectors of a subspace form a compact set -/
theorem compact_unit (L : Submodule ℝ Q4) : IsCompact {y : Q4 | y ∈ L ∧ nsq y = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (L.isClosed_of_finiteDimensional).inter (isClosed_eq continuous_nsq continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0:Q4)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h : nsq y = 1 := hy.2
    unfold nsq at h
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    have h0 := sq_nonneg (y 0); have h1 := sq_nonneg (y 1)
    have h2 := sq_nonneg (y 2); have h3 := sq_nonneg (y 3)
    fin_cases i <;> simp <;> nlinarith

theorem circ_eq_image (t : ℝ) (L : Submodule ℝ Q4) (l : Fin 3) :
    circ t L l = (fun y => Pq y * U t l) '' {y : Q4 | y ∈ L ∧ nsq y = 1} := by
  ext X; constructor
  · rintro ⟨y, hy, h0, rfl⟩
    have hp := nsq_pos h0
    set r := (Real.sqrt (nsq y))⁻¹ with hr
    have hr0 : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hp).ne'
    have hn : nsq (r • y) = 1 := by
      have : nsq (r • y) = r ^ 2 * nsq y := by simp [nsq]; ring
      rw [this, hr, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    refine ⟨r • y, ⟨L.smul_mem _ hy, hn⟩, ?_⟩
    have := Rq_smul hr0 y
    rw [Rq, hn, inv_one, one_smul] at this
    simp only [this]
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨y, hy, ?_, ?_⟩
    · rintro rfl; simp [nsq] at hn
    · simp only [Rq, hn, inv_one, one_smul]

theorem compact_circ (t : ℝ) (L : Submodule ℝ Q4) (l : Fin 3) : IsCompact (circ t L l) := by
  rw [circ_eq_image]
  exact (compact_unit L).image (continuous_Pq.matrix_mul continuous_const)

theorem Data.circ_i (d : Data t M) {X : M3} (hX : X ∈ circ t (d.L d.i) d.i) :
    X = Rq d.yi * U t d.i := by
  obtain ⟨y, hy, h0, hX⟩ := hX
  rw [d.hLi, Submodule.mem_span_singleton] at hy
  obtain ⟨r, hr⟩ := hy
  have hr0 : r ≠ 0 := fun h => h0 (by rw [← hr, h, zero_smul])
  rw [hX, ← hr, Rq_smul hr0]

/-! ### Membership in the polyconvex hull -/

theorem Data.mem_pcHull (d : Data t M) : M ∈ pcHull (K t) := by
  let μ : Measure M3 := ∑ s, ENNReal.ofReal (nsq (d.y s)) • Measure.dirac (Rq (d.y s) * U t (d.w s))
  have hint : ∀ g : M3 → ℝ, Continuous g → ∫ X, g X ∂μ =
      ∑ s, nsq (d.y s) * g (Rq (d.y s) * U t (d.w s)) := by
    intro g hg
    rw [integral_finsetSum_measure fun s _ =>
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (nsq_nonneg _), smul_eq_mul]
  have hP : ∀ y : Q4, nsq y • Rq y = Pq y := fun y => by
    by_cases h : y = 0
    · subst h; ext i j; fin_cases i <;> fin_cases j <;> simp [Pq, nsq]
    · exact (Pq_eq h).symm
  refine ⟨μ, ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [μ, Measure.finsetSum_apply, _root_.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => nsq_nonneg _, d.mass, ENNReal.ofReal_one]
  · simp only [μ, Measure.finsetSum_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : d.y s = 0
    · simp [h, nsq]
    · have hm : Rq (d.y s) * U t (d.w s) ∈ K t := ⟨_, Rq_mem h, _, rfl⟩
      rw [Measure.dirac_apply]
      simp [Set.indicator, hm]
  · ext a b
    rw [mean, of_apply, hint (fun X => X a b) (by fun_prop)]
    conv_rhs => rw [d.hM]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hP, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  · intro a b
    rw [hint (fun X => cof X a b) (continuous_cof a b), d.hcof, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : d.y s = 0
    · rw [← hP, h]; simp [nsq]
    · rw [cof_well (Rq_mem h), ← hP, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  · rw [hint (fun X => X.det) (by fun_prop), d.hdet]
    have : ∀ s, nsq (d.y s) * (Rq (d.y s) * U t (d.w s)).det = nsq (d.y s) * t := by
      intro s
      by_cases h : d.y s = 0
      · simp [h, nsq]
      · rw [det_mul, U_det, (mem_specialOrthogonalGroup_iff.1 (Rq_mem h)).2, one_mul]
    rw [Finset.sum_congr rfl fun s _ => this s, ← Finset.sum_mul, d.mass, one_mul]

end ThreeWell

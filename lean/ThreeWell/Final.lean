import ThreeWell.Main

/-! The point `M` is not in the quasiconvex hull, given the zero–one law. -/

open MeasureTheory Matrix

namespace ThreeWell

variable {t : ℝ} {M : M3}

theorem HomGYM.integral_polyaff {ν : Measure M3} (hν : HomGYM ν) (α β : M3) (c : ℝ) :
    ∫ X, polyaff α β c X ∂ν = polyaff α β c (mean ν) := by
  have := hν.prob
  have i1 : ∀ a b, Integrable (fun X : M3 => α a b * X a b) ν := fun a b =>
    hν.integrable (by fun_prop)
  have i2 : ∀ a b, Integrable (fun X : M3 => β a b * cof X a b) ν := fun a b =>
    hν.integrable (continuous_const.mul (continuous_cof a b))
  have s1 : ∀ a, Integrable (fun X : M3 => ∑ b, α a b * X a b) ν := fun a =>
    integrable_finsetSum _ fun b _ => i1 a b
  have s2 : ∀ a, Integrable (fun X : M3 => ∑ b, β a b * cof X a b) ν := fun a =>
    integrable_finsetSum _ fun b _ => i2 a b
  have t1 : Integrable (fun X : M3 => ∑ a, ∑ b, α a b * X a b) ν := integrable_finsetSum _ fun a _ => s1 a
  have t2 : Integrable (fun X : M3 => ∑ a, ∑ b, β a b * cof X a b) ν :=
    integrable_finsetSum _ fun a _ => s2 a
  have t12 : Integrable (fun X : M3 => ∑ a, ∑ b, α a b * X a b + ∑ a, ∑ b, β a b * cof X a b) ν :=
    t1.add t2
  unfold polyaff
  rw [integral_sub t12 (integrable_const c), integral_add t1 t2,
    integral_finsetSum _ fun a _ => s1 a, integral_finsetSum _ fun a _ => s2 a]
  simp_rw [integral_finsetSum _ fun b _ => i1 _ b, integral_finsetSum _ fun b _ => i2 _ b,
    integral_const_mul, hν.integral_cof]
  simp [mean]

/-- columns of matrices on a well -/
theorem well_col {R : M3} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    ∑ a, (R * diagonal v) a i ^ 2 = v i ^ 2 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hR
  have h1 : Rᵀ * R = 1 := hR.1
  have h := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [mul_diagonal, mul_pow, ← Finset.sum_mul]
  have : ∑ a, R a i ^ 2 = 1 := by
    rw [← h]; exact Finset.sum_congr rfl fun a _ => by rw [transpose_apply, sq]
  rw [this, one_mul]

/-- `|∫ X e_i|² ≤ s²` when `|X e_i|² = s²` almost everywhere (entries given by `g`). -/
theorem col_bound {ν : Measure M3} [IsProbabilityMeasure ν] (g : M3 → Fin 3 → ℝ) (m : Fin 3 → ℝ)
    (hi : ∀ a, Integrable (fun X => g X a) ν) (hm : ∀ a, ∫ X, g X a ∂ν = m a) (s : ℝ)
    (h : ∀ᵐ X ∂ν, ∑ a, g X a ^ 2 = s ^ 2) : ∑ a, m a ^ 2 ≤ s ^ 2 := by
  have h1 : ∫ X, ∑ a, m a * g X a ∂ν = ∑ a, m a ^ 2 := by
    rw [integral_finsetSum _ fun a _ => (hi a).const_mul _]
    exact Finset.sum_congr rfl fun a _ => by rw [integral_const_mul, hm, sq]
  have h2 : ∫ X, ∑ a, m a * g X a ∂ν ≤ ∫ _X, (∑ a, m a ^ 2 + s ^ 2) / 2 ∂ν := by
    refine integral_mono_ae (integrable_finsetSum _ fun a _ => (hi a).const_mul _)
      (integrable_const _) (h.mono fun X hX => ?_)
    simp only
    rw [← hX]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (m 0 - g X 0), sq_nonneg (m 1 - g X 1), sq_nonneg (m 2 - g X 2)]
  rw [h1, integral_const] at h2
  simp at h2
  linarith

theorem col_dot (A : M3) (i : Fin 3) : ∑ a, A a i * cof A a i = A.det := by
  rw [det_fin_three]
  fin_cases i <;> simp [Fin.sum_univ_three, cof_apply] <;> ring

theorem Data.exists_ne (d : Data t M) {l : Fin 3} (hl : l = d.j ∨ l = d.k) :
    ∃ y ∈ d.L l, y ≠ 0 := by
  have h2 : Module.finrank ℝ (d.L l) = 2 := by
    rcases hl with rfl | rfl
    · exact d.hLj
    · exact d.hLk
  have : d.L l ≠ ⊥ := fun h => by rw [h, finrank_bot] at h2; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot this

set_option maxHeartbeats 1000000 in
/-- **Proposition 2.1**, second half. -/
theorem Data.not_mem_qcHull (d : Data t M) (ht0 : 0 < t) (AF : ZeroOneLaw) : M ∉ qcHull (K t) := by
  rintro ⟨ν, hν, hK, hmean⟩
  have hprob := hν.prob
  set A : M3 := Rq d.yi * U t d.i with hA
  have hent : ∀ a b, ∫ X, X a b ∂ν = M a b := fun a b => congrFun (congrFun hmean a) b
  have hcent : ∀ a b, ∫ X, cof X a b ∂ν = cof M a b := by
    intro a b; have h := hν.integral_cof a b; rwa [hmean] at h
  -- support
  have hKae : ∀ᵐ X ∂ν, X ∈ K t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hK] with X hX using not_not.1 hX
  have hf0 : ∀ᵐ X ∂ν, polyaff d.α d.β d.c X = 0 := by
    have hint : Integrable (fun X => -polyaff d.α d.β d.c X) ν :=
      hν.integrable (continuous_polyaff _ _ _).neg
    have hz : ∫ X, -polyaff d.α d.β d.c X ∂ν = 0 := by
      rw [integral_neg, hν.integral_polyaff, hmean, d.f_zero, neg_zero]
    have := (integral_eq_zero_iff_of_nonneg_ae (hKae.mono fun X hX => by
      simpa using d.f_nonpos hX) hint).1 hz
    exact this.mono fun X hX => by simpa using hX
  have hS : ∀ᵐ X ∂ν, X = A ∨ X ∈ circ t (d.L d.j) d.j ∨ X ∈ circ t (d.L d.k) d.k := by
    filter_upwards [hKae, hf0] with X h1 h2
    obtain ⟨l, hl⟩ := d.support h1 h2
    have : l = d.i ∨ l = d.j ∨ l = d.k := by
      have a := d.hij; have b := d.hik; have c := d.hjk; omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (d.circ_i hl)
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hl)
  -- projection
  obtain ⟨y0, hy0, hy0'⟩ := d.exists_ne (Or.inl rfl)
  have hpos0 := d.hsep _ (Or.inl rfl) y0 hy0 hy0'
  have hp : d.p ≠ 0 := by rintro h; rw [h] at hpos0; simp at hpos0
  have hq : d.q ≠ 0 := by rintro h; rw [h] at hpos0; simp at hpos0
  obtain ⟨P, Q, W, hW, hdet, hPQ⟩ := exists_projection hp hq
  set T : M3 → M2 := fun X => P * (X - A) * Q with hT
  have cT : Continuous T := by fun_prop
  have hTA : T A = 0 := by simp [hT]
  have hTdet : ∀ X, X ∈ circ t (d.L d.j) d.j ∨ X ∈ circ t (d.L d.k) d.k → 0 < (T X).det := by
    have aux : ∀ l, l = d.j ∨ l = d.k → ∀ X ∈ circ t (d.L l) l, 0 < (T X).det := by
      rintro l hl X ⟨y, hy, h0, rfl⟩
      have h := d.hsep l hl y hy h0
      have e : cof (Rq y * U t l - A) = cof (A - Rq y * U t l) := by
        rw [← neg_sub, ← neg_one_smul ℝ, cof_smul]; simp
      rw [hT, hPQ, e]; exact h
    rintro X (h | h)
    · exact aux _ (Or.inl rfl) X h
    · exact aux _ (Or.inr rfl) X h
  have hC : IsCompact (circ t (d.L d.j) d.j ∪ circ t (d.L d.k) d.k) :=
    (compact_circ _ _ _).union (compact_circ _ _ _)
  have cont1 : ContinuousOn (fun X => (∑ a, ∑ b, T X a b ^ 2) / (T X).det)
      (circ t (d.L d.j) d.j ∪ circ t (d.L d.k) d.k) := by
    have c2 : Continuous fun B : M2 => ∑ a, ∑ b, B a b ^ 2 := by fun_prop
    have c3 : Continuous fun B : M2 => B.det := by fun_prop
    exact (c2.comp cT).continuousOn.div (c3.comp cT).continuousOn fun X hX => (hTdet X hX).ne'
  obtain ⟨κ, hκ⟩ := hC.exists_bound_of_continuousOn cont1
  have hbound : ∀ᵐ B ∂(ν.map T), ∑ a, ∑ b, B a b ^ 2 ≤ κ * B.det := by
    rw [ae_map_iff cT.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hS] with X hX
    rcases hX with rfl | hX
    · rw [hTA]; simp
    · have h1 := hTdet X hX
      have h2 := (le_abs_self _).trans (hκ X hX)
      exact (div_le_iff₀ h1).1 h2
  have hdet0 : ∀ᵐ B ∂(ν.map T), 0 ≤ B.det := by
    rw [ae_map_iff cT.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hS] with X hX
    rcases hX with rfl | hX
    · rw [hTA]; simp
    · exact (hTdet X hX).le
  have hbound' : ∀ᵐ B ∂(ν.map T), ∑ a, ∑ b, B a b ^ 2 ≤ max κ 1 * B.det := by
    filter_upwards [hbound, hdet0] with B h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)
  have h01 := AF _ (hν.project P Q A W hW hdet) (max κ 1) (le_max_right _ _) hbound'
  have hpre : (ν.map T) {0} = ν {A} := by
    rw [Measure.map_apply cT.measurable (measurableSet_singleton _)]
    refine measure_congr (hS.mono fun X hX => ?_)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hX with hX | hX
      · exact hX
      · have h1 := hTdet X hX
        rw [show T X = 0 from h] at h1; simp at h1
    · have h' : X = A := h
      show T X = 0
      rw [h', hTA]
  rw [hpre] at h01
  rcases h01 with h0 | h1
  · -- mass zero at `A`
    have hS' : ∀ᵐ X ∂ν, X ∈ circ t (d.L d.j) d.j ∨ X ∈ circ t (d.L d.k) d.k := by
      filter_upwards [hS, measure_eq_zero_iff_ae_notMem.1 h0] with X h1 h2
      exact h1.resolve_left h2
    have hcols : ∀ᵐ X ∂ν, ∑ a, X a d.i ^ 2 = 1 ^ 2 ∧ ∑ a, cof X a d.i ^ 2 = t ^ 2 := by
      filter_upwards [hS'] with X hX
      have : ∃ l, l ≠ d.i ∧ X ∈ circ t (d.L l) l := by
        rcases hX with h | h
        · exact ⟨_, d.hij.symm, h⟩
        · exact ⟨_, d.hik.symm, h⟩
      obtain ⟨l, hl, y, -, h0, rfl⟩ := this
      rw [cof_well (Rq_mem h0), cof_U, U, well_col (Rq_mem h0), well_col (Rq_mem h0)]
      simp [hl.symm]
    have b1 := col_bound (ν := ν) (fun X a => X a d.i) (fun a => M a d.i)
      (fun a => hν.integrable (by fun_prop)) (fun a => hent a d.i) 1
      (hcols.mono fun X h => h.1)
    have b2 := col_bound (ν := ν) (fun X a => cof X a d.i) (fun a => cof M a d.i)
      (fun a => hν.integrable (continuous_cof a d.i))
      (fun a => hcent a d.i) t (hcols.mono fun X h => h.2)
    have b3 := col_dot M d.i
    rw [d.hdet] at b3
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => M a d.i) (fun a => cof M a d.i)
    rw [b3] at cs
    have hn : 0 ≤ ∑ a, M a d.i ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    apply d.hone
    have ht2 : 0 < t ^ 2 := by positivity
    have : t ^ 2 ≤ (∑ a, M a d.i ^ 2) * t ^ 2 := cs.trans (mul_le_mul_of_nonneg_left b2 hn)
    have : 1 ≤ ∑ a, M a d.i ^ 2 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    linarith
  · -- full mass at `A`
    have hae : ∀ᵐ X ∂ν, X = A := by
      have := (prob_compl_eq_zero_iff (μ := ν) (measurableSet_singleton A)).2 h1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with X hX
      simpa using hX
    have hMA : M = A := by
      rw [← hmean]
      ext a b
      rw [mean, of_apply, integral_congr_ae (hae.mono fun X hX => by
        change X a b = (fun _ => A a b) X; rw [hX])]
      simp
    apply d.ht
    have e : ∀ i, ∑ a, M a i ^ 2 = ∑ a, A a i ^ 2 := fun i => by rw [hMA]
    rw [e, hA, U, well_col (Rq_mem d.hyi)]
    simp

/-- **Proposition 2.1.** -/
theorem criterion (ht0 : 0 < t) (AF : ZeroOneLaw) (d : Data t M) :
    M ∈ pcHull (K t) \ qcHull (K t) :=
  ⟨d.mem_pcHull, d.not_mem_qcHull ht0 AF⟩

end ThreeWell

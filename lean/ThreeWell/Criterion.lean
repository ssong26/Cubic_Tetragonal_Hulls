import ThreeWell.Project
import ThreeWell.Quat

/-! Proposition 2.1 of the paper. -/

open MeasureTheory Matrix

namespace ThreeWell

/-- `f(X) = α : X + β : cof X - c`. -/
def polyaff (α β : M3) (c : ℝ) (X : M3) : ℝ :=
  ∑ a, ∑ b, α a b * X a b + ∑ a, ∑ b, β a b * cof X a b - c

/-- Formula (2.3): `G_k(y) = P(y) : (α U_k + β cof U_k) - c |y|²`. -/
def G (α β : M3) (c t : ℝ) (k : Fin 3) (y : Q4) : ℝ :=
  ∑ a, ∑ b, α a b * (Pq y * U t k) a b + ∑ a, ∑ b, β a b * (Pq y * cof (U t k)) a b - c * nsq y

theorem cof_smul (r : ℝ) (A : M3) : cof (r • A) = r ^ 2 • cof A := by
  ext i j; simp [cof_apply]; ring

theorem cof_well {R : M3} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (B : M3) :
    cof (R * B) = R * cof B := by rw [cof_mul, cof_rot hR]

theorem G_eq (α β : M3) (c t : ℝ) (k : Fin 3) {y : Q4} (hy : y ≠ 0) :
    G α β c t k y = nsq y * polyaff α β c (Rq y * U t k) := by
  rw [polyaff, cof_well (Rq_mem hy), G, Pq_eq hy]
  simp only [Fin.sum_univ_three, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem U_det (t : ℝ) (k : Fin 3) : (U t k).det = t := by
  rw [U, det_diagonal]; fin_cases k <;> simp

/-- cofactor of `U_k`. -/
theorem cof_U (t : ℝ) (k : Fin 3) : cof (U t k) = diagonal fun l => if l = k then 1 else t := by
  ext i j; rw [cof_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [U, diagonal]

set_option genInjectivity false in
set_option genSizeOf false in
/-- The data and hypotheses (C1)–(C4). A positive semidefinite `Z_l` with range in `L_l` is written as
a finite sum of `y yᵀ` with `y ∈ L_l`; `w s` is the well of the `s`-th term. -/
structure Data (t : ℝ) (M : M3) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  L : Fin 3 → Submodule ℝ Q4
  yi : Q4
  hyi : yi ≠ 0
  hLi : L i = Submodule.span ℝ {yi}
  hLj : Module.finrank ℝ (L j) = 2
  hLk : Module.finrank ℝ (L k) = 2
  -- (C1)
  N : ℕ
  w : Fin N → Fin 3
  y : Fin N → Q4
  hyL : ∀ s, y s ∈ L (w s)
  mass : ∑ s, nsq (y s) = 1
  hM : M = ∑ s, Pq (y s) * U t (w s)
  hcof : cof M = ∑ s, Pq (y s) * cof (U t (w s))
  hdet : M.det = t
  -- (C2)
  α : M3
  β : M3
  c : ℝ
  hG : ∀ l y, G α β c t l y ≤ 0
  hker : ∀ l y, G α β c t l y = 0 ↔ y ∈ L l
  -- (C3)
  p : Fin 3 → ℝ
  q : Fin 3 → ℝ
  hsep : ∀ l, l = j ∨ l = k → ∀ y ∈ L l, y ≠ 0 →
    0 < p ⬝ᵥ (cof (Rq yi * U t i - Rq y * U t l) *ᵥ q)
  -- (C4), squared
  hone : ∑ a, M a i ^ 2 ≠ 1
  ht : ∑ a, M a i ^ 2 ≠ t ^ 2

/-! ### Algebra for the projection -/

theorem exists_cross {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∃ r s : Fin 3 → ℝ, ∀ i, p i = r (i+1) * s (i+2) - r (i+2) * s (i+1) := by
  by_cases h2 : p 2 ≠ 0
  · refine ⟨![1, 0, -(p 0 / p 2)], ![0, p 2, -p 1], fun i => ?_⟩
    fin_cases i <;> simp <;> field_simp
  by_cases h1 : p 1 ≠ 0
  · push Not at h2
    refine ⟨![-1, p 0 / p 1, 0], ![0, 0, p 1], fun i => ?_⟩
    fin_cases i <;> simp [h2] <;> field_simp
  · push Not at h2 h1
    refine ⟨![0, 1, 0], ![0, 0, p 0], fun i => ?_⟩
    fin_cases i <;> simp [h2, h1]

theorem exists_projection {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ (P : Matrix (Fin 2) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 2) ℝ) (W : M3), ExtendsCols W Q ∧
      W.det ≠ 0 ∧ ∀ B : M3, (P * B * Q).det = p ⬝ᵥ (cof B *ᵥ q) := by
  obtain ⟨r, s, hrs⟩ := exists_cross hp
  obtain ⟨u, v, huv⟩ := exists_cross hq
  refine ⟨of ![r, s], of fun i => ![u i, v i], of fun i => ![u i, v i, q i], fun i => by simp, ?_, ?_⟩
  · have hpos : 0 < q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      by_contra h
      apply hq
      have h0 := sq_nonneg (q 0); have h1 := sq_nonneg (q 1); have h2 := sq_nonneg (q 2)
      ext i; fin_cases i <;> simp <;> nlinarith
    have : (of fun i => ![u i, v i, q i] : M3).det = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      have h0 := huv 0; have h1 := huv 1; have h2 := huv 2
      simp at h0 h1 h2
      rw [det_fin_three]; simp
      linear_combination (-q 0) * h0 + (-q 1) * h1 + (-q 2) * h2
    rw [this]; exact hpos.ne'
  · intro B
    have h0 := huv 0; have h1 := huv 1; have h2 := huv 2
    have k0 := hrs 0; have k1 := hrs 1; have k2 := hrs 2
    simp at h0 h1 h2 k0 k1 k2
    rw [det_fin_two]
    simp only [triple_apply, Fin.sum_univ_three, dotProduct, mulVec, cof_apply, h0, h1, h2, k0, k1, k2]
    simp
    ring

end ThreeWell

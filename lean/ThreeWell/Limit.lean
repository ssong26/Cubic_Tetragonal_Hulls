import ThreeWell.Quat

/-! Lemma 5.2. -/

open Matrix

namespace ThreeWell

theorem dot_mulVec_rot {A : M3} (p v : Fin 3 → ℝ) : p ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ p) ⬝ᵥ v := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- Lemma 5.2 when the first rotation is the identity -/
theorem lemma52_aux {S : M3} (hS : S ∈ specialOrthogonalGroup (Fin 3) ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hk : ∀ a, S a k = σ * (1 : M3) a i) (p q : Fin 3 → ℝ) (hq : q j = 0) :
    p ⬝ᵥ (cof (U 0 i - S * U 0 k) *ᵥ q) = p i * (q i + σ * q k) * (1 + σ * S k i) := by
  have hc := cof_rot hS
  have c : ∀ a b, cof S a b = S a b := fun a b => by rw [hc]
  have c00 := c 0 0; have c01 := c 0 1; have c02 := c 0 2
  have c10 := c 1 0; have c11 := c 1 1; have c12 := c 1 2
  have c20 := c 2 0; have c21 := c 2 1; have c22 := c 2 2
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2
  simp only [cof_apply] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.one_apply] at hij hik hjk hq k0 k1 k2 ⊢ <;>
    simp [k0, k1, k2] at c00 c01 c02 c10 c11 c12 c20 c21 c22 <;>
    simp [dotProduct, mulVec, Fin.sum_univ_three, cof_apply, U, hq, k0, k1, k2, mul_diagonal] <;>
    clear hk hc c hS <;>
    grind


theorem mem_SO {A : M3} (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Aᵀ * A = 1 ∧ A * Aᵀ = 1 ∧ A.det = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hA
  exact ⟨hA.1, mul_eq_one_comm.1 hA.1, hA.2⟩

theorem SO_mk {A : M3} (h1 : Aᵀ * A = 1) (h2 : A.det = 1) :
    A ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']; exact ⟨h1, h2⟩

theorem transpose_mul_mem {A B : M3} (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hB : B ∈ specialOrthogonalGroup (Fin 3) ℝ) : Aᵀ * B ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨a1, a2, a3⟩ := mem_SO hA
  obtain ⟨b1, b2, b3⟩ := mem_SO hB
  refine SO_mk ?_ (by rw [det_mul, det_transpose, a3, b3, one_mul])
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A, a2, Matrix.one_mul, b1]

/-- **Lemma 5.2.** `A₀ = R(y_i)` has columns `a_l`, so `x = a_i`; `R` is a rotation with `R e_k = σ x`,
`y_l = R e_l`; at `t = 0`, with `q_j = 0`:
`p · cof(A - R U_k) q = (p · x)(q_i + σ q_k)(1 + σ y_i · a_k)`. -/
theorem lemma52 {A₀ R : M3} (hA : A₀ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hk : ∀ a, R a k = σ * A₀ a i) (p q : Fin 3 → ℝ) (hq : q j = 0) :
    p ⬝ᵥ (cof (A₀ * U 0 i - R * U 0 k) *ᵥ q) =
      (∑ a, p a * A₀ a i) * (q i + σ * q k) * (1 + σ * ∑ a, R a i * A₀ a k) := by
  obtain ⟨a1, a2, a3⟩ := mem_SO hA
  have e : A₀ * U 0 i - R * U 0 k = A₀ * (U 0 i - A₀ᵀ * R * U 0 k) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.one_mul]
  have hk' : ∀ a, (A₀ᵀ * R) a k = σ * (1 : M3) a i := by
    intro a
    rw [← a1, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hk]; ring
  rw [e, cof_mul, cof_rot hA, ← mulVec_mulVec, dot_mulVec_rot,
    lemma52_aux (transpose_mul_mem hA hR) hij hik hjk hσ hk' _ q hq]
  congr 2
  · congr 1
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · rw [Matrix.mul_apply]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [transpose_apply]; ring)

end ThreeWell

import ThreeWell.Structure

/-! Formula (5.3) for an average of rotations with a common pair `R n = n'`. -/

open Matrix

namespace ThreeWell

theorem Pq_zero : Pq 0 = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [Pq]

theorem nsq_zero : nsq 0 = 0 := by simp [nsq]

theorem pair_form {u v : Q4} {n n' : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hu : u ≠ 0 → Rq u *ᵥ n = n') (hv : v ≠ 0 → Rq v *ᵥ n = n') :
    ∃ g, 0 ≤ g ∧ (LinearIndependent ℝ ![u, v] → 0 < g) ∧ ∃ h, ∀ b c,
      ((Pq u)ᵀ * Pq v) b c + ((Pq u)ᵀ * Pq v) c b = g * (n b * n c) + h * (1 : M3) b c := by
  by_cases h0 : u = 0
  · exact ⟨0, le_rfl, fun hi => absurd h0 (by simpa using hi.ne_zero 0), 0, by simp [h0, Pq_zero]⟩
  by_cases h1 : v = 0
  · exact ⟨0, le_rfl, fun hi => absurd h1 (by simpa using hi.ne_zero 1), 0, by simp [h1, Pq_zero]⟩
  have pu := nsq_pos h0
  have pv := nsq_pos h1
  obtain ⟨o1, o2, -⟩ := mem_SO (Rq_mem h0)
  have e : (Pq u)ᵀ * Pq v = (nsq u * nsq v) • ((Rq u)ᵀ * Rq v) := by
    rw [Pq_eq h0, Pq_eq h1, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  by_cases hS : (Rq u)ᵀ * Rq v = 1
  · have : Rq u = Rq v := by
      calc Rq u = Rq u * ((Rq u)ᵀ * Rq v) := by rw [hS, Matrix.mul_one]
        _ = Rq v := by rw [← Matrix.mul_assoc, o2, Matrix.one_mul]
    refine ⟨0, le_rfl, fun hi => absurd hi (dependent_of_Rq_eq h0 h1 this), 2 * (nsq u * nsq v), ?_⟩
    intro b c
    rw [e, hS]
    have : (1 : M3) c b = (1 : M3) b c := by
      rw [← Matrix.transpose_apply (1 : M3), Matrix.transpose_one]
    simp only [Matrix.smul_apply, smul_eq_mul, this]; ring
  · have hSn : ((Rq u)ᵀ * Rq v) *ᵥ n = n := by
      rw [← mulVec_mulVec, hv h1, ← hu h0, mulVec_mulVec, o1, one_mulVec]
    obtain ⟨g, hg, h, hh⟩ := axis_form (transpose_mul_mem (Rq_mem h0) (Rq_mem h1)) hS hn hSn
    refine ⟨nsq u * nsq v * g, by positivity, fun _ => by positivity, nsq u * nsq v * h, ?_⟩
    intro b c
    rw [e]
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination (nsq u * nsq v) * hh b c

theorem circle_form {N : ℕ} (v : Fin N → Q4) {n n' : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hv : ∀ s, v s ≠ 0 → Rq (v s) *ᵥ n = n')
    (hi : ∃ s r, LinearIndependent ℝ ![v s, v r]) :
    ∃ m > (0:ℝ), ∃ g > (0:ℝ), ∃ h : ℝ, (∑ s, Pq (v s)) *ᵥ n = m • n' ∧
      (∀ b c, ((∑ s, Pq (v s))ᵀ * ∑ s, Pq (v s)) b c = g * (n b * n c) + h * (1 : M3) b c) := by
  obtain ⟨s0, r0, h0⟩ := hi
  choose g hg0 hg1 h hh using fun s r => pair_form (u := v s) (v := v r) hn (hv s) (hv r)
  refine ⟨∑ s, nsq (v s), ?_, (∑ s, ∑ r, g s r) / 2, ?_, (∑ s, ∑ r, h s r) / 2, ?_, ?_⟩
  · exact Finset.sum_pos' (fun s _ => nsq_nonneg _)
      ⟨s0, Finset.mem_univ _, nsq_pos (by simpa using h0.ne_zero 0)⟩
  · refine half_pos (Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun r _ => hg0 s r)
      ⟨s0, Finset.mem_univ _, Finset.sum_pos' (fun r _ => hg0 s0 r) ⟨r0, Finset.mem_univ _, hg1 _ _ h0⟩⟩)
  · rw [Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : v s = 0
    · simp [hs, Pq_zero, nsq_zero]
    · rw [Pq_eq hs, smul_mulVec, hv s hs]
  · intro b c
    have key : ∀ b c, ((∑ s, Pq (v s))ᵀ * ∑ s, Pq (v s)) b c = ∑ s, ∑ r, ((Pq (v s))ᵀ * Pq (v r)) b c := by
      intro b c
      rw [Matrix.transpose_sum, Finset.sum_mul_sum]
      simp only [Matrix.sum_apply]
    have sym : ((∑ s, Pq (v s))ᵀ * ∑ s, Pq (v s)) c b = ((∑ s, Pq (v s))ᵀ * ∑ s, Pq (v s)) b c := by
      simp only [Matrix.mul_apply, transpose_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have tot : ((∑ s, Pq (v s))ᵀ * ∑ s, Pq (v s)) b c + ((∑ s, Pq (v s))ᵀ * ∑ s, Pq (v s)) c b
        = (∑ s, ∑ r, g s r) * (n b * n c) + (∑ s, ∑ r, h s r) * (1 : M3) b c := by
      rw [key, key]
      simp only [← Finset.sum_add_distrib, Finset.sum_mul, hh]
    rw [sym] at tot
    linarith

/-- the average restricted to one well -/
def wellP {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) (l : Fin 3) : M3 :=
  ∑ s, Pq (if w s = l then y s else 0)

theorem sum_wells {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) (D : Fin 3 → Fin 3 → ℝ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : Fin 3) :
    (∑ s, Pq (y s) * diagonal (D (w s))) a b =
      wellP w y i a b * D i b + wellP w y j a b * D j b + wellP w y k a b * D k b := by
  simp only [wellP, Matrix.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib, mul_diagonal]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : w s = i ∨ w s = j ∨ w s = k := by
    generalize w s = l
    revert i j k l; decide
  rcases this with h | h | h
  · simp [h, hij, hik, Pq_zero]
  · simp [h, hij.symm, hjk, Pq_zero]
  · simp [h, hik.symm, hjk.symm, Pq_zero]

end ThreeWell

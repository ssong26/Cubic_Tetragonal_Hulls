import ThreeWell.Limit

/-! Lemma 5.1. -/

open Matrix

namespace ThreeWell

theorem ext_quat {u v : Q4} (h : Pq u = Pq v) (hn : nsq u = nsq v) (a b : Fin 4) :
    u a * u b = v a * v b := by
  have e := fun a b => congrFun (congrFun h a) b
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp [Pq] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  unfold nsq at hn
  fin_cases a <;> fin_cases b <;> simp <;> linarith

/-- `R(u) = R(v)` only if `u` and `v` are parallel. -/
theorem dependent_of_Rq_eq {u v : Q4} (hu : u ≠ 0) (hv : v ≠ 0) (h : Rq u = Rq v) :
    ¬ LinearIndependent ℝ ![u, v] := by
  have hup := nsq_pos hu
  have hvp := nsq_pos hv
  set r := Real.sqrt (nsq v / nsq u) with hr
  have hr2 : r ^ 2 = nsq v / nsq u := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have n1 : nsq (r • u) = nsq v := by
    have : nsq (r • u) = r ^ 2 * nsq u := by simp [nsq]; ring
    rw [this, hr2]; field_simp
  have p1 : Pq (r • u) = Pq v := by
    have : Pq (r • u) = r ^ 2 • Pq u := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pq] <;> ring
    rw [this, hr2, Pq_eq hu, Pq_eq hv, h, smul_smul]; congr 1; field_simp
  have key := ext_quat p1 n1
  -- `(v·u') v = |v|² u'`
  set z := r • u with hz
  set d := z 0 * v 0 + z 1 * v 1 + z 2 * v 2 + z 3 * v 3 with hd
  have par : ∀ a, d * z a = nsq v * v a := by
    intro a
    have k0 := key 0 a; have k1 := key 1 a; have k2 := key 2 a; have k3 := key 3 a
    simp only [hd, nsq]
    linear_combination (v 0) * k0 + (v 1) * k1 + (v 2) * k2 + (v 3) * k3
  rw [linearIndependent_fin2]
  rintro ⟨-, h2⟩
  simp at h2
  by_cases hd0 : d = 0
  · apply hv
    ext a
    have := par a
    rw [hd0, zero_mul] at this
    simpa [hvp.ne'] using this.symm
  · refine h2 (nsq v / (d * r)) ?_
    ext a
    have := par a
    simp only [hz, Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    linarith

/-- For a rotation `S ≠ 1` with unit axis `n`: `S + Sᵀ = 2(1-c) n ⊗ n + 2c I`, here with
`g = 4(1-c)/2 > 0`. -/
theorem axis_form {S : M3} (hS : S ∈ specialOrthogonalGroup (Fin 3) ℝ) (hS1 : S ≠ 1)
    {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hSn : S *ᵥ n = n) :
    ∃ g > 0, ∃ h, ∀ b c, S b c + S c b = g * (n b * n c) + h * (1 : M3) b c := by
  obtain ⟨z, hz, rfl⟩ := exists_quaternion hS
  have hzp := nsq_pos hz
  have hP : Pq z *ᵥ n = nsq z • n := by rw [Pq_eq hz, smul_mulVec, hSn]
  have e0 := congrFun hP 0; have e1 := congrFun hP 1; have e2 := congrFun hP 2
  simp [Pq, nsq, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  -- `w = a × n`
  set w0 := z 2 * n 2 - z 3 * n 1 with hw0
  set w1 := z 3 * n 0 - z 1 * n 2 with hw1
  set w2 := z 1 * n 1 - z 2 * n 0 with hw2
  have f0 : z 2 * w2 - z 3 * w1 + z 0 * w0 = 0 := by simp only [hw0, hw1, hw2]; linarith
  have f1 : z 3 * w0 - z 1 * w2 + z 0 * w1 = 0 := by simp only [hw0, hw1, hw2]; linarith
  have f2 : z 1 * w1 - z 2 * w0 + z 0 * w2 = 0 := by simp only [hw0, hw1, hw2]; linarith
  have aw : z 1 * w0 + z 2 * w1 + z 3 * w2 = 0 := by simp only [hw0, hw1, hw2]; ring
  -- `|z|² |w|² = 0`
  have hw : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) = 0 := by
    linear_combination (z 2 * w2 - z 3 * w1 + z 0 * w0) * f0 + (z 3 * w0 - z 1 * w2 + z 0 * w1) * f1 +
      (z 1 * w1 - z 2 * w0 + z 0 * w2) * f2 + (z 1 * w0 + z 2 * w1 + z 3 * w2) * aw
  have hw' : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 0 := by
    rcases mul_eq_zero.1 hw with h | h
    · exact absurd h (by have := hzp.ne'; unfold nsq at this; exact this)
    · exact h
  have w0z : w0 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
  have w1z : w1 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
  have w2z : w2 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
  set s := z 1 * n 0 + z 2 * n 1 + z 3 * n 2 with hs
  have a1 : z 1 = s * n 0 := by simp only [hs]; linear_combination (-z 1) * hn - n 2 * w1z + n 1 * w2z
  have a2 : z 2 = s * n 1 := by simp only [hs]; linear_combination (-z 2) * hn + n 2 * w0z - n 0 * w2z
  have a3 : z 3 = s * n 2 := by simp only [hs]; linear_combination (-z 3) * hn - n 1 * w0z + n 0 * w1z
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at a1 a2 a3
    apply hS1
    simp only [zero_mul] at a1 a2 a3
    have z0 : z 0 ≠ 0 := by
      intro h0; apply hz; ext a; fin_cases a <;> simp [h0, a1, a2, a3]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Rq, nsq, Pq, a1, a2, a3, z0]
  refine ⟨4 * s ^ 2 / nsq z, by positivity, 2 * (z 0 ^ 2 - s ^ 2) / nsq z, fun b c => ?_⟩
  have hne := hzp.ne'
  simp only [Rq, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_add, inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  fin_cases b <;> fin_cases c <;> simp [Pq, a1, a2, a3] <;>
    first
    | ring1
    | linear_combination (2 * s ^ 2) * hn
    | linear_combination (-2 * s ^ 2) * hn

end ThreeWell

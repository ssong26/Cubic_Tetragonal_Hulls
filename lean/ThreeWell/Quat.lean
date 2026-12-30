import ThreeWell.Defs

/-! Quaternions: `Pq y = |y|² R(y)`, and every rotation is `R(y)` for some `y ≠ 0`. -/

open Matrix

namespace ThreeWell

abbrev Q4 := Fin 4 → ℝ

/-- `|y|²`. -/
def nsq (y : Q4) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2

/-- Formula (2.2): `P(y) = (y₀² - |a|²) I + 2 a ⊗ a + 2 y₀ [a]_×`, `y = (y₀, a)`. -/
def Pq (y : Q4) : M3 :=
  !![y 0^2 + y 1^2 - y 2^2 - y 3^2, 2*(y 1*y 2 - y 0*y 3), 2*(y 1*y 3 + y 0*y 2);
     2*(y 1*y 2 + y 0*y 3), y 0^2 - y 1^2 + y 2^2 - y 3^2, 2*(y 2*y 3 - y 0*y 1);
     2*(y 1*y 3 - y 0*y 2), 2*(y 2*y 3 + y 0*y 1), y 0^2 - y 1^2 - y 2^2 + y 3^2]

/-- The rotation `R(y)`, `y ≠ 0`. -/
noncomputable def Rq (y : Q4) : M3 := (nsq y)⁻¹ • Pq y

theorem nsq_nonneg (y : Q4) : 0 ≤ nsq y := by unfold nsq; positivity

theorem nsq_pos {y : Q4} (hy : y ≠ 0) : 0 < nsq y := by
  refine lt_of_le_of_ne (nsq_nonneg y) fun h => hy ?_
  unfold nsq at h
  have h0 := sq_nonneg (y 0); have h1 := sq_nonneg (y 1)
  have h2 := sq_nonneg (y 2); have h3 := sq_nonneg (y 3)
  ext i; fin_cases i <;> simp <;> nlinarith

theorem Pq_eq {y : Q4} (hy : y ≠ 0) : Pq y = nsq y • Rq y := by
  rw [Rq, smul_smul, mul_inv_cancel₀ (nsq_pos hy).ne', one_smul]

theorem Pq_transpose_mul (y : Q4) : (Pq y)ᵀ * Pq y = (nsq y ^ 2) • (1 : M3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pq, nsq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem Pq_det (y : Q4) : (Pq y).det = nsq y ^ 3 := by
  rw [det_fin_three]; simp [Pq, nsq]; ring

theorem Rq_mem {y : Q4} (hy : y ≠ 0) : Rq y ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := (nsq_pos hy).ne'
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · change (Rq y)ᵀ * Rq y = 1
    rw [Rq, transpose_smul, smul_mul_smul_comm, Pq_transpose_mul, smul_smul]
    rw [show (nsq y)⁻¹ * (nsq y)⁻¹ * nsq y ^ 2 = 1 by field_simp, one_smul]
  · rw [Rq, det_smul, Pq_det]; simp; field_simp

theorem cof_mul (A B : M3) : cof (A * B) = cof A * cof B := by
  rw [cof, adjugate_mul_distrib, transpose_mul]; rfl

theorem cof_rot {R : M3} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : cof R = R := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hR
  have h1 : Rᵀ * R = 1 := hR.1
  have h2 : R.adjugate = Rᵀ := by
    calc R.adjugate = Rᵀ * R * R.adjugate := by rw [h1, Matrix.one_mul]
      _ = Rᵀ := by rw [Matrix.mul_assoc, mul_adjugate, hR.2, one_smul, Matrix.mul_one]
  rw [cof, h2, transpose_transpose]

set_option maxHeartbeats 1000000 in
theorem exists_quaternion {R : M3} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ y : Q4, y ≠ 0 ∧ Rq y = R := by
  have hc := cof_rot hR
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hR
  have h1 : Rᵀ * R = 1 := hR.1
  have h2 : R * Rᵀ = 1 := mul_eq_one_comm.1 h1
  have o00 := congrFun (congrFun h1 0) 0
  have p00 := congrFun (congrFun h2 0) 0
  have o01 := congrFun (congrFun h1 0) 1
  have p01 := congrFun (congrFun h2 0) 1
  have o02 := congrFun (congrFun h1 0) 2
  have p02 := congrFun (congrFun h2 0) 2
  have o11 := congrFun (congrFun h1 1) 1
  have p11 := congrFun (congrFun h2 1) 1
  have o12 := congrFun (congrFun h1 1) 2
  have p12 := congrFun (congrFun h2 1) 2
  have o22 := congrFun (congrFun h1 2) 2
  have p22 := congrFun (congrFun h2 2) 2
  have c00 := congrFun (congrFun hc 0) 0
  have c01 := congrFun (congrFun hc 0) 1
  have c02 := congrFun (congrFun hc 0) 2
  have c10 := congrFun (congrFun hc 1) 0
  have c11 := congrFun (congrFun hc 1) 1
  have c12 := congrFun (congrFun hc 1) 2
  have c20 := congrFun (congrFun hc 2) 0
  have c21 := congrFun (congrFun hc 2) 1
  have c22 := congrFun (congrFun hc 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at o00 o01 o02 o11 o12 o22 p00 p01 p02 p11 p12 p22
  simp [cof_apply] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  have key : ∀ (y : Q4) (d : ℝ), d ≠ 0 → nsq y = 4 * d → Pq y = (4 * d) • R →
      ∃ y : Q4, y ≠ 0 ∧ Rq y = R := by
    intro y d hd hn hP
    refine ⟨y, fun h0 => hd ?_, ?_⟩
    · rw [h0] at hn; simp [nsq] at hn; exact hn
    · rw [Rq, hn, hP, smul_smul, inv_mul_cancel₀ (by simpa using hd), one_smul]
  by_cases d0 : 1 + R 0 0 + R 1 1 + R 2 2 ≠ 0
  · refine key ![1 + R 0 0 + R 1 1 + R 2 2, R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1] _ d0 ?_ ?_
    · simp [nsq]; linear_combination (1) * o00 + (1) * o11 + (1) * o22 + (2) * c00 + (2) * c11 + (2) * c22
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Pq]
      · linear_combination (-1) * o00 + (-2) * p00 + (1) * o11 + (1) * o22 + (2) * c00 + (-2) * c11 + (-2) * c22
      · linear_combination (-2) * o01 + (-2) * p01 + (2) * c01 + (2) * c10
      · linear_combination (-2) * o02 + (-2) * p02 + (2) * c02 + (2) * c20
      · linear_combination (-2) * o01 + (-2) * p01 + (2) * c01 + (2) * c10
      · linear_combination (1) * o00 + (-1) * o11 + (-2) * p11 + (1) * o22 + (-2) * c00 + (2) * c11 + (-2) * c22
      · linear_combination (-2) * o12 + (-2) * p12 + (2) * c12 + (2) * c21
      · linear_combination (-2) * o02 + (-2) * p02 + (2) * c02 + (2) * c20
      · linear_combination (-2) * o12 + (-2) * p12 + (2) * c12 + (2) * c21
      · linear_combination (-1) * o00 + (2) * p00 + (-1) * o11 + (2) * p11 + (-3) * o22 + (-2) * c00 + (-2) * c11 + (2) * c22
  by_cases d1 : 1 + R 0 0 - R 1 1 - R 2 2 ≠ 0
  · refine key ![R 2 1 - R 1 2, 1 + R 0 0 - R 1 1 - R 2 2, R 0 1 + R 1 0, R 0 2 + R 2 0] _ d1 ?_ ?_
    · simp [nsq]; linear_combination (1) * o00 + (1) * o11 + (1) * o22 + (2) * c00 + (-2) * c11 + (-2) * c22
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Pq]
      · linear_combination (-1) * o00 + (-2) * p00 + (1) * o11 + (1) * o22 + (2) * c00 + (2) * c11 + (2) * c22
      · linear_combination (-2) * o01 + (2) * p01 + (2) * c01 + (-2) * c10
      · linear_combination (-2) * o02 + (2) * p02 + (2) * c02 + (-2) * c20
      · linear_combination (2) * o01 + (-2) * p01 + (-2) * c01 + (2) * c10
      · linear_combination (-1) * o00 + (1) * o11 + (2) * p11 + (-1) * o22 + (2) * c00 + (2) * c11 + (-2) * c22
      · linear_combination (2) * o12 + (2) * p12 + (2) * c12 + (2) * c21
      · linear_combination (2) * o02 + (-2) * p02 + (-2) * c02 + (2) * c20
      · linear_combination (2) * o12 + (2) * p12 + (2) * c12 + (2) * c21
      · linear_combination (1) * o00 + (-2) * p00 + (1) * o11 + (-2) * p11 + (3) * o22 + (2) * c00 + (-2) * c11 + (2) * c22
  by_cases d2 : 1 - R 0 0 + R 1 1 - R 2 2 ≠ 0
  · refine key ![R 0 2 - R 2 0, R 0 1 + R 1 0, 1 - R 0 0 + R 1 1 - R 2 2, R 1 2 + R 2 1] _ d2 ?_ ?_
    · simp [nsq]; linear_combination (1) * o00 + (1) * o11 + (1) * o22 + (-2) * c00 + (2) * c11 + (-2) * c22
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Pq]
      · linear_combination (1) * o00 + (2) * p00 + (-1) * o11 + (-1) * o22 + (2) * c00 + (2) * c11 + (-2) * c22
      · linear_combination (2) * o01 + (-2) * p01 + (2) * c01 + (-2) * c10
      · linear_combination (2) * o02 + (2) * p02 + (2) * c02 + (2) * c20
      · linear_combination (-2) * o01 + (2) * p01 + (-2) * c01 + (2) * c10
      · linear_combination (1) * o00 + (-1) * o11 + (-2) * p11 + (1) * o22 + (2) * c00 + (2) * c11 + (2) * c22
      · linear_combination (-2) * o12 + (2) * p12 + (2) * c12 + (-2) * c21
      · linear_combination (2) * o02 + (2) * p02 + (2) * c02 + (2) * c20
      · linear_combination (2) * o12 + (-2) * p12 + (-2) * c12 + (2) * c21
      · linear_combination (1) * o00 + (-2) * p00 + (1) * o11 + (-2) * p11 + (3) * o22 + (-2) * c00 + (2) * c11 + (2) * c22
  have d3 : 1 - R 0 0 - R 1 1 + R 2 2 ≠ 0 := by
    intro h
    push Not at d0 d1 d2
    linarith
  · refine key ![R 1 0 - R 0 1, R 0 2 + R 2 0, R 1 2 + R 2 1, 1 - R 0 0 - R 1 1 + R 2 2] _ d3 ?_ ?_
    · simp [nsq]; linear_combination (1) * o00 + (1) * o11 + (1) * o22 + (-2) * c00 + (-2) * c11 + (2) * c22
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Pq]
      · linear_combination (1) * o00 + (2) * p00 + (-1) * o11 + (-1) * o22 + (2) * c00 + (-2) * c11 + (2) * c22
      · linear_combination (2) * o01 + (2) * p01 + (2) * c01 + (2) * c10
      · linear_combination (2) * o02 + (-2) * p02 + (2) * c02 + (-2) * c20
      · linear_combination (2) * o01 + (2) * p01 + (2) * c01 + (2) * c10
      · linear_combination (-1) * o00 + (1) * o11 + (2) * p11 + (-1) * o22 + (-2) * c00 + (2) * c11 + (2) * c22
      · linear_combination (2) * o12 + (-2) * p12 + (2) * c12 + (-2) * c21
      · linear_combination (-2) * o02 + (2) * p02 + (-2) * c02 + (2) * c20
      · linear_combination (-2) * o12 + (2) * p12 + (-2) * c12 + (2) * c21
      · linear_combination (-1) * o00 + (2) * p00 + (-1) * o11 + (2) * p11 + (-3) * o22 + (2) * c00 + (2) * c11 + (2) * c22

end ThreeWell

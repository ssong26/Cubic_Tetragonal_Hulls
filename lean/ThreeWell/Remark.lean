import ThreeWell.Final

/-! Remark 2.2 (given (C1), (C4) is equivalent to `0 < m < 1`) and Lemma 3.2. -/

open Matrix

namespace ThreeWell

/-- Condition (C1), with every `Z_l` written as a finite sum of `y yᵀ`. -/
structure C1 (t : ℝ) (M : M3) {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) : Prop where
  mass : ∑ s, nsq (y s) = 1
  hM : M = ∑ s, Pq (y s) * U t (w s)
  hcof : cof M = ∑ s, Pq (y s) * cof (U t (w s))
  hdet : M.det = t

theorem Data.c1 {t : ℝ} {M : M3} (d : Data t M) : C1 t M d.w d.y := ⟨d.mass, d.hM, d.hcof, d.hdet⟩

/-- `m = tr Z_i`, the mass of the well `i`. -/
def wellMass {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) (i : Fin 3) : ℝ :=
  ∑ s, if w s = i then nsq (y s) else 0

/-- columns of `P(y)`: `|P(y) diag(v) e_i| = |y|² |v_i|` -/
theorem Pq_col (y : Q4) (v : Fin 3 → ℝ) (i : Fin 3) :
    ∑ a, (Pq y * diagonal v) a i ^ 2 = (nsq y * v i) ^ 2 := by
  simp only [mul_diagonal, Fin.sum_univ_three]
  fin_cases i <;> simp [Pq, nsq] <;> ring

/-- triangle inequality for the columns of a weighted sum -/
theorem col_le {N : ℕ} (y : Fin N → Q4) (v : Fin N → Fin 3 → ℝ) (hv : ∀ s i, 0 ≤ v s i) (i : Fin 3) :
    Real.sqrt (∑ a, (∑ s, Pq (y s) * diagonal (v s)) a i ^ 2) ≤ ∑ s, nsq (y s) * v s i := by
  set m : Fin 3 → ℝ := fun a => (∑ s, Pq (y s) * diagonal (v s)) a i with hm
  set r := Real.sqrt (∑ a, m a ^ 2) with hr
  have hS : 0 ≤ ∑ a, m a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hr2 : r ^ 2 = ∑ a, m a ^ 2 := Real.sq_sqrt hS
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsum : ∑ a, m a ^ 2 = ∑ s, ∑ a, m a * (Pq (y s) * diagonal (v s)) a i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, sq]
    congr 1
    simp only [hm, Matrix.sum_apply]
  have hle : ∀ s, ∑ a, m a * (Pq (y s) * diagonal (v s)) a i ≤ r * (nsq (y s) * v s i) := by
    intro s
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ m (fun a => (Pq (y s) * diagonal (v s)) a i)
    rw [Pq_col, ← hr2, ← mul_pow] at cs
    exact abs_le_of_sq_le_sq' cs (mul_nonneg hr0 (mul_nonneg (nsq_nonneg _) (hv s i))) |>.2
  have h : r ^ 2 ≤ r * ∑ s, nsq (y s) * v s i := by
    rw [hr2, hsum, Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => hle s
  by_cases h0 : r = 0
  · rw [h0]; exact Finset.sum_nonneg fun s _ => mul_nonneg (nsq_nonneg _) (hv s i)
  · have : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    nlinarith

theorem wellMass_sum {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) (i : Fin 3)
    (hmass : ∑ s, nsq (y s) = 1) (a b : ℝ) :
    ∑ s, nsq (y s) * (if i = w s then a else b) = wellMass w y i * a + (1 - wellMass w y i) * b := by
  have : ∀ s, nsq (y s) * (if i = w s then a else b) =
      (if w s = i then nsq (y s) else 0) * a + (nsq (y s) - if w s = i then nsq (y s) else 0) * b := by
    intro s
    by_cases h : w s = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_sub_distrib, hmass, wellMass]

theorem wellMass_mem {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) (i : Fin 3)
    (hmass : ∑ s, nsq (y s) = 1) : 0 ≤ wellMass w y i ∧ wellMass w y i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [nsq_nonneg _, le_rfl]
  · rw [← hmass]
    exact Finset.sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, nsq_nonneg _]

/-- the two bounds of Remark 2.2 -/
theorem remark_bounds {t : ℝ} (ht : 0 < t) {M : M3} {N : ℕ} {w : Fin N → Fin 3} {y : Fin N → Q4}
    (h : C1 t M w y) (i : Fin 3) :
    Real.sqrt (∑ a, M a i ^ 2) ≤ wellMass w y i * t + (1 - wellMass w y i) ∧
    t ≤ Real.sqrt (∑ a, M a i ^ 2) * (wellMass w y i + (1 - wellMass w y i) * t) := by
  have b1 := col_le y (fun s l => if l = w s then t else 1)
    (fun s l => by split_ifs; exacts [ht.le, zero_le_one]) i
  have b2 := col_le y (fun s l => if l = w s then 1 else t)
    (fun s l => by split_ifs; exacts [zero_le_one, ht.le]) i
  have e1 : ∑ s, Pq (y s) * diagonal (fun l => if l = w s then t else 1) = M := h.hM.symm
  have e2 : ∑ s, Pq (y s) * diagonal (fun l => if l = w s then 1 else t) = cof M := by
    rw [h.hcof]; exact Finset.sum_congr rfl fun s _ => by rw [cof_U]
  rw [e1, wellMass_sum w y i h.mass, mul_one] at b1
  rw [e2, wellMass_sum w y i h.mass, mul_one] at b2
  refine ⟨b1, ?_⟩
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => M a i) (fun a => cof M a i)
  have b3 := col_dot M i
  rw [h.hdet] at b3
  rw [b3] at cs
  have h1 : t ≤ Real.sqrt (∑ a, M a i ^ 2) * Real.sqrt (∑ a, cof M a i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le cs
  exact h1.trans (mul_le_mul_of_nonneg_left b2 (Real.sqrt_nonneg _))

/-- **Remark 2.2.** -/
theorem remark_C4 {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) {M : M3} {N : ℕ} {w : Fin N → Fin 3}
    {y : Fin N → Q4} (h : C1 t M w y) (i : Fin 3) :
    (∑ a, M a i ^ 2 ≠ 1 ∧ ∑ a, M a i ^ 2 ≠ t ^ 2) ↔ (0 < wellMass w y i ∧ wellMass w y i < 1) := by
  obtain ⟨b1, b2⟩ := remark_bounds ht h i
  obtain ⟨m0, m1⟩ := wellMass_mem w y i h.mass
  set m := wellMass w y i
  set r := Real.sqrt (∑ a, M a i ^ 2) with hr
  have hr2 : r ^ 2 = ∑ a, M a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rw [← hr2]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · refine lt_of_le_of_ne m0 fun h0 => h1 ?_
      rw [← h0] at b1 b2
      have : r = 1 := le_antisymm (by linarith) (by nlinarith)
      rw [this]; norm_num
    · refine lt_of_le_of_ne m1 fun h0 => h2 ?_
      rw [h0] at b1 b2
      have : r = t := le_antisymm (by linarith) (by linarith)
      rw [this]
  · rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have a1 : r < 1 := by nlinarith
      have a2 : m + (1 - m) * t < 1 := by nlinarith
      have a3 : t < r := by
        by_contra hc
        push Not at hc
        have : 0 ≤ m + (1 - m) * t := by nlinarith
        nlinarith
      constructor <;> intro hc <;> nlinarith
    · have a1 : r < t := by nlinarith
      have a2 : m + (1 - m) * t < t := by nlinarith
      have a3 : 1 < r := by
        by_contra hc
        push Not at hc
        have : 0 ≤ m + (1 - m) * t := by nlinarith
        nlinarith
      constructor <;> intro hc <;> nlinarith

/-! ### Lemma 3.2 -/

/-- the bilinear form of a matrix -/
def bil (H : Matrix (Fin 4) (Fin 4) ℝ) (x y : Q4) : ℝ := x ⬝ᵥ (H *ᵥ y)

theorem bil_symm {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : H.IsSymm) (x y : Q4) : bil H x y = bil H y x := by
  rw [bil, bil, dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]

/-- The seven equations for a plane `L = span{u,w}` with complement `span{b,b'}`. -/
theorem seven_equations {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : H.IsSymm) {u w b b' : Q4}
    (hspan : ∀ y : Q4, ∃ c1 c2 c3 c4 : ℝ, y = c1 • u + c2 • w + c3 • b + c4 • b') :
    (∀ z ∈ Submodule.span ℝ {u, w}, ∀ y, bil H z y = 0) ↔
      (bil H u u = 0 ∧ bil H u w = 0 ∧ bil H w w = 0 ∧ bil H b u = 0 ∧ bil H b' u = 0 ∧
        bil H b w = 0 ∧ bil H b' w = 0) := by
  have hu : u ∈ Submodule.span ℝ {u, w} := Submodule.subset_span (by simp)
  have hw : w ∈ Submodule.span ℝ {u, w} := Submodule.subset_span (by simp)
  constructor
  · intro h
    refine ⟨h u hu u, h u hu w, h w hw w, ?_, ?_, ?_, ?_⟩ <;> rw [bil_symm hH]
    exacts [h u hu b, h u hu b', h w hw b, h w hw b']
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ z hz y
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hz
    obtain ⟨c1, c2, c3, c4, rfl⟩ := hspan y
    rw [bil_symm hH] at h4 h5 h6 h7
    have h2' : bil H w u = 0 := by rw [bil_symm hH]; exact h2
    simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at *
    simp [h1, h2, h3, h4, h5, h6, h7, h2']

/-- **Lemma 3.2**, last statement: if `L` is in the kernel and the form is negative definite on a
complement `V`, then it is negative semidefinite with zero set exactly `L`. -/
theorem kernel_exact {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : H.IsSymm) (L V : Submodule ℝ Q4)
    (hLV : ∀ y : Q4, ∃ z ∈ L, ∃ v ∈ V, y = z + v) (hL : ∀ z ∈ L, ∀ y, bil H z y = 0)
    (hV : ∀ v ∈ V, v ≠ 0 → bil H v v < 0) (y : Q4) :
    bil H y y ≤ 0 ∧ (bil H y y = 0 ↔ y ∈ L) := by
  obtain ⟨z, hz, v, hv, rfl⟩ := hLV y
  have e : bil H (z + v) (z + v) = bil H v v := by
    have a1 := hL z hz (z + v)
    have a2 : bil H v z = 0 := by rw [bil_symm hH]; exact hL z hz v
    simp only [bil, mulVec_add, dotProduct_add, add_dotProduct] at *
    linarith
  rw [e]
  by_cases h0 : v = 0
  · subst h0; simp [bil, hz]
  · have h1 := hV v hv h0
    refine ⟨h1.le, fun h => absurd h h1.ne, fun h => ?_⟩
    have hvL : v ∈ L := by simpa using L.sub_mem h hz
    exact hL v hvL v

end ThreeWell

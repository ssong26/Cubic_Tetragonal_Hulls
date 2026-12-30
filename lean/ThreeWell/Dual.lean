import ThreeWell.Remark

/-! Lemma 3.2 for the forms `G_l`. The auxiliary statements are in `Remark.lean`. -/

open Matrix

namespace ThreeWell

/-- the four equations for a line `L = span{u}`, tested with vectors that span `ℝ⁴` -/
theorem four_equations {H : Matrix (Fin 4) (Fin 4) ℝ} {u : Q4} {b : Fin 4 → Q4}
    (hb : ∀ y : Q4, ∃ c : Fin 4 → ℝ, y = ∑ a, c a • b a) :
    (∀ z ∈ Submodule.span ℝ {u}, ∀ y, bil H z y = 0) ↔ ∀ a, bil H u (b a) = 0 := by
  constructor
  · intro h a; exact h u (Submodule.mem_span_singleton_self u) _
  · intro h z hz y
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨c, rfl⟩ := hb y
    simp only [bil] at *
    rw [smul_dotProduct, Matrix.mulVec_sum, dotProduct_sum]
    simp [mulVec_smul, dotProduct_smul, h]

/-- the symmetric matrix of the quadratic form `y ↦ P(y) : E - c |y|²` -/
def HE (E : M3) (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![E 0 0 + E 1 1 + E 2 2 - c, E 2 1 - E 1 2, E 0 2 - E 2 0, E 1 0 - E 0 1;
     E 2 1 - E 1 2, E 0 0 - E 1 1 - E 2 2 - c, E 0 1 + E 1 0, E 0 2 + E 2 0;
     E 0 2 - E 2 0, E 0 1 + E 1 0, E 1 1 - E 0 0 - E 2 2 - c, E 1 2 + E 2 1;
     E 1 0 - E 0 1, E 0 2 + E 2 0, E 1 2 + E 2 1, E 2 2 - E 0 0 - E 1 1 - c]

theorem HE_symm (E : M3) (c : ℝ) : (HE E c).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- the symmetric matrix of `G_l` -/
def HG (α β : M3) (c t : ℝ) (l : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  HE (α * U t l + β * cof (U t l)) c

theorem G_eq_bil (α β : M3) (c t : ℝ) (l : Fin 3) (y : Q4) :
    G α β c t l y = bil (HG α β c t l) y y := by
  rw [G, HG, cof_U, U]
  simp only [HE, bil, dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.add_apply,
    mul_diagonal, Pq, nsq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **Lemma 3.2.** If the linear equations hold and `-G_l` is positive definite on a complement `V_l` of `L_l`,
then (C2) holds, in the form used in `Data`. -/
theorem lemma32 {α β : M3} {c t : ℝ} (L V : Fin 3 → Submodule ℝ Q4) (hLV : ∀ l, IsCompl (L l) (V l))
    (heq : ∀ l, ∀ z ∈ L l, ∀ y, bil (HG α β c t l) z y = 0)
    (hdef : ∀ l, ∀ v ∈ V l, v ≠ 0 → 0 < -G α β c t l v) :
    (∀ l y, G α β c t l y ≤ 0) ∧ ∀ l y, G α β c t l y = 0 ↔ y ∈ L l := by
  have key : ∀ l y, G α β c t l y ≤ 0 ∧ (G α β c t l y = 0 ↔ y ∈ L l) := by
    intro l y
    rw [G_eq_bil]
    refine kernel_exact (HE_symm _ _) (L l) (V l) (fun y => ?_) (heq l) (fun v hv h0 => ?_) y
    · have : y ∈ L l ⊔ V l := by rw [(hLV l).sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.1 this
      exact ⟨a, ha, b, hb, h.symm⟩
    · have := hdef l v hv h0
      rw [G_eq_bil] at this
      exact neg_pos.1 this
  exact ⟨fun l y => (key l y).1, fun l y => (key l y).2⟩

end ThreeWell

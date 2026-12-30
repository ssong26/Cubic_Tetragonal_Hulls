import ThreeWell.Remark

/-! Lemmas 4.1 and 4.2. The argument `y : Q4` now stands for the scaled variables `(y₀, a)`;
the quaternion is `scale ε y = (y₀, ε a)`. -/

open Matrix

namespace ThreeWell

/-- `(y₀, a) ↦ (y₀, ε a)` -/
def scale (ε : ℝ) (y : Q4) : Q4 := ![y 0, ε * y 1, ε * y 2, ε * y 3]

/-- the vector `a` -/
def av (y : Q4) : Fin 3 → ℝ := ![y 1, y 2, y 3]

/-- `W = |y|² = y₀² + ε²|a|²` -/
def Wf (ε : ℝ) (y : Q4) : ℝ := y 0 ^ 2 + ε ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)

/-- `B = 2 y₀ [a]_× + 2 ε (a ⊗ a - |a|² I)` -/
def Bf (ε : ℝ) (y : Q4) : M3 :=
  (2 * y 0) • !![0, -y 3, y 2; y 3, 0, -y 1; -y 2, y 1, 0] +
    (2 * ε) • (vecMulVec (av y) (av y) - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) • (1 : M3))

/-- `E_l = e_l ⊗ e_l` -/
def El (l : Fin 3) : M3 := diagonal fun a => if a = l then 1 else 0

/-- `X̂_l = B + (W I + ε B) E_l` -/
def Xh (ε : ℝ) (l : Fin 3) (y : Q4) : M3 := Bf ε y + (Wf ε y • (1 : M3) + ε • Bf ε y) * El l

/-- `Ĉ_l = 4 a ⊗ a + B - (B E_l - (B E_l)ᵀ) - B_ll I` -/
def Ch (ε : ℝ) (l : Fin 3) (y : Q4) : M3 :=
  (4 : ℝ) • vecMulVec (av y) (av y) + Bf ε y - (Bf ε y * El l - (Bf ε y * El l)ᵀ) - Bf ε y l l • (1 : M3)

theorem Bf_entries (ε : ℝ) (y : Q4) : Bf ε y =
    !![-2 * ε * (y 2 ^ 2 + y 3 ^ 2), -2 * y 0 * y 3 + 2 * ε * y 1 * y 2, 2 * y 0 * y 2 + 2 * ε * y 1 * y 3;
       2 * y 0 * y 3 + 2 * ε * y 1 * y 2, -2 * ε * (y 1 ^ 2 + y 3 ^ 2), -2 * y 0 * y 1 + 2 * ε * y 2 * y 3;
       -2 * y 0 * y 2 + 2 * ε * y 1 * y 3, 2 * y 0 * y 1 + 2 * ε * y 2 * y 3, -2 * ε * (y 1 ^ 2 + y 2 ^ 2)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Bf, av, vecMulVec_apply, Matrix.one_apply] <;> ring

theorem BE_apply (ε : ℝ) (l : Fin 3) (y : Q4) (a b : Fin 3) :
    (Bf ε y * El l) a b = if b = l then Bf ε y a b else 0 := by
  rw [El, mul_diagonal]; split_ifs <;> simp

theorem Xh_apply (ε : ℝ) (l : Fin 3) (y : Q4) (a b : Fin 3) :
    Xh ε l y a b = Bf ε y a b + if b = l then (if a = b then Wf ε y else 0) + ε * Bf ε y a b else 0 := by
  rw [Xh, Matrix.add_apply, El, mul_diagonal]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem Ch_apply (ε : ℝ) (l : Fin 3) (y : Q4) (a b : Fin 3) :
    Ch ε l y a b = 4 * (av y a * av y b) + Bf ε y a b -
      ((if b = l then Bf ε y a b else 0) - if a = l then Bf ε y b a else 0) -
      if a = b then Bf ε y l l else 0 := by
  rw [Ch, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply, BE_apply, BE_apply,
    Matrix.add_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecMulVec_apply]
  split_ifs <;> simp

theorem nsq_scale (ε : ℝ) (y : Q4) : nsq (scale ε y) = Wf ε y := by
  simp [nsq, scale, Wf]; ring

theorem Pq_scale (ε : ℝ) (y : Q4) : Pq (scale ε y) = Wf ε y • (1 : M3) + ε • Bf ε y := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Pq, scale, Wf, Bf_entries] <;> ring

theorem U_eq (ε : ℝ) (l : Fin 3) : U (1 + ε) l = 1 + ε • El l := by
  ext a b
  fin_cases l <;> fin_cases a <;> fin_cases b <;> simp [U, El]

/-- (4.1), first line: `P(y) U_l = W I + ε X̂_l`. -/
theorem scaled_X (ε : ℝ) (l : Fin 3) (y : Q4) :
    Pq (scale ε y) * U (1 + ε) l = Wf ε y • (1 : M3) + ε • Xh ε l y := by
  rw [U_eq, Pq_scale, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Xh, smul_add, add_assoc]

/-- (4.1), second line, in polynomial form: `cof X̂_l = W Ĉ_l`. -/
theorem scaled_C (ε : ℝ) (l : Fin 3) (y : Q4) : cof (Xh ε l y) = Wf ε y • Ch ε l y := by
  ext a b
  rw [cof_apply]
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp [Xh_apply, Ch_apply, Wf, Bf_entries, av] <;> ring

/-- `P(y) cof U_l = W I + ε ((tr X̂_l) I - X̂_lᵀ) + ε² Ĉ_l` -/
theorem scaled_cofU (ε : ℝ) (l : Fin 3) (y : Q4) :
    Pq (scale ε y) * cof (U (1 + ε) l) =
      Wf ε y • (1 : M3) + ε • ((Xh ε l y).trace • (1 : M3) - (Xh ε l y)ᵀ) + ε ^ 2 • Ch ε l y := by
  rw [cof_U, Pq_scale]
  ext a b
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp [Xh_apply, Ch_apply, Wf, Bf_entries, av, mul_diagonal, Matrix.trace_fin_three] <;> ring

/-- (4.2), multiplied by `ε` -/
theorem scaled_trace (ε : ℝ) (l : Fin 3) (y : Q4) :
    (Xh ε l y).trace - Wf ε y + ε * (Ch ε l y).trace = -4 * ε ^ 2 * av y l ^ 2 := by
  fin_cases l <;>
    simp [Xh_apply, Ch_apply, Wf, Bf_entries, av, mul_diagonal, Matrix.trace_fin_three] <;> ring

theorem cof_one_add (ε : ℝ) (X : M3) :
    cof (1 + ε • X) = 1 + ε • (X.trace • (1 : M3) - Xᵀ) + ε ^ 2 • cof X := by
  ext a b
  simp only [cof_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    transpose_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply] <;> ring

theorem det_one_add (ε : ℝ) (X : M3) :
    (1 + ε • X).det = 1 + ε * X.trace + ε ^ 2 * (cof X).trace + ε ^ 3 * X.det := by
  rw [det_fin_three, det_fin_three]
  simp [Matrix.trace, Fin.sum_univ_three, cof_apply, Matrix.one_apply]
  ring

/-- **Lemma 4.1.** With `M' = ∑ X̂` and `M = I + ε M'`, the system (3.1) (which is `C1`) is equivalent to
(4.3). -/
theorem lemma41 {ε : ℝ} (hε : ε ≠ 0) {N : ℕ} (w : Fin N → Fin 3) (y : Fin N → Q4) (M : M3) :
    C1 (1 + ε) M w (fun s => scale ε (y s)) ↔
      ∃ M' : M3, M = 1 + ε • M' ∧ M' = ∑ s, Xh ε (w s) (y s) ∧ cof M' = ∑ s, Ch ε (w s) (y s) ∧
        M'.det = 4 * ∑ s, av (y s) (w s) ^ 2 ∧ ∑ s, Wf ε (y s) = 1 := by
  set X := ∑ s, Xh ε (w s) (y s) with hX
  set C := ∑ s, Ch ε (w s) (y s) with hC
  -- the determinant step
  have key : ∑ s, Wf ε (y s) = 1 → cof X = C →
      ((1 + ε • X).det = 1 + ε ↔ X.det = 4 * ∑ s, av (y s) (w s) ^ 2) := by
    intro hm hc
    have tr : X.trace - 1 + ε * C.trace = -4 * ε ^ 2 * ∑ s, av (y s) (w s) ^ 2 := by
      rw [hX, hC, Matrix.trace_sum, Matrix.trace_sum, ← hm, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => scaled_trace ε _ _
    have e : (1 + ε • X).det = 1 + ε + ε ^ 3 * (X.det - 4 * ∑ s, av (y s) (w s) ^ 2) := by
      rw [det_one_add, hc]; linear_combination ε * tr
    rw [e]
    constructor
    · intro h
      have : ε ^ 3 * (X.det - 4 * ∑ s, av (y s) (w s) ^ 2) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hε)
      linarith
    · intro h; rw [h]; ring
  have mass : ∑ s, nsq (scale ε (y s)) = ∑ s, Wf ε (y s) :=
    Finset.sum_congr rfl fun s _ => nsq_scale ε _
  have sX : ∑ s, Wf ε (y s) = 1 → ∑ s, Pq (scale ε (y s)) * U (1 + ε) (w s) = 1 + ε • X := by
    intro hm
    simp only [scaled_X, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hm, one_smul, ← Finset.smul_sum]
  have sC : ∑ s, Wf ε (y s) = 1 → ∑ s, Pq (scale ε (y s)) * cof (U (1 + ε) (w s)) =
      1 + ε • (X.trace • (1 : M3) - Xᵀ) + ε ^ 2 • C := by
    intro hm
    simp only [scaled_cofU, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hm, one_smul, ← Finset.smul_sum, ← Finset.smul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hX, Matrix.trace_sum, Matrix.transpose_sum]
  constructor
  · intro h
    have hm : ∑ s, Wf ε (y s) = 1 := by rw [← mass]; exact h.mass
    have hM : M = 1 + ε • X := by rw [h.hM, sX hm]
    have hc : cof X = C := by
      have := h.hcof
      rw [sC hm, hM, cof_one_add] at this
      exact smul_right_injective _ (pow_ne_zero 2 hε) (add_left_cancel this)
    refine ⟨X, hM, rfl, hc, (key hm hc).1 ?_, hm⟩
    rw [← hM]; exact h.hdet
  · rintro ⟨M', hM, rfl, hc, hd, hm⟩
    exact ⟨by rw [mass, hm], by rw [sX hm, hM], by rw [sC hm, hM, cof_one_add, hc],
      by rw [hM]; exact (key hm hc).2 hd⟩

/-! ### Lemma 4.2 -/

/-- triples of functions of `(y₀, a)`, one for each well -/
abbrev Triple := Fin 3 → Q4 → ℝ

/-- `(1/ε)(X̂_ab + X̂_ba)` as a polynomial, for `a ≠ b` -/
def Sf (ε : ℝ) (a b : Fin 3) : Triple := fun l y =>
  4 * av y a * av y b + (Bf ε y * El l) a b + (Bf ε y * El l) b a

/-- `(1/ε)(tr X̂ - W)` as a polynomial -/
def Tf (ε : ℝ) : Triple := fun l y => -4 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) + Bf ε y l l

theorem Sf_apply (ε : ℝ) (a b l : Fin 3) (y : Q4) : Sf ε a b l y = 4 * av y a * av y b +
    (if b = l then Bf ε y a b else 0) + if a = l then Bf ε y b a else 0 := by
  rw [Sf, BE_apply, BE_apply]

theorem tri : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide

theorem Sf_eq (ε : ℝ) {a b : Fin 3} (hab : a ≠ b) (l : Fin 3) (y : Q4) :
    ε * Sf ε a b l y = Xh ε l y a b + Xh ε l y b a := by
  fin_cases a <;> fin_cases b <;> simp at hab <;>
    simp [Sf_apply, Xh_apply, Bf_entries, av] <;> split_ifs <;> ring

theorem Tf_eq (ε : ℝ) (l : Fin 3) (y : Q4) : ε * Tf ε l y = (Xh ε l y).trace - Wf ε y := by
  fin_cases l <;> simp [Tf, Xh_apply, Bf_entries, Wf, Matrix.trace_fin_three] <;> ring

/-- the `19` triples (4.4) -/
def basis (ε : ℝ) : Fin 19 → Triple := ![
  fun _ y => Wf ε y, fun l y => Xh ε l y 0 0, fun l y => Xh ε l y 1 1,
  fun l y => Xh ε l y 0 1, fun l y => Xh ε l y 0 2, fun l y => Xh ε l y 1 2,
  Sf ε 0 1, Sf ε 0 2, Sf ε 1 2, Tf ε,
  fun l y => Ch ε l y 0 0, fun l y => Ch ε l y 0 1, fun l y => Ch ε l y 0 2,
  fun l y => Ch ε l y 1 0, fun l y => Ch ε l y 1 1, fun l y => Ch ε l y 1 2,
  fun l y => Ch ε l y 2 0, fun l y => Ch ε l y 2 1, fun l y => av y l ^ 2]

/-- the space spanned by (4.4) -/
def Fspace (ε : ℝ) : Submodule ℝ Triple := Submodule.span ℝ (Set.range (basis ε))

theorem basis_mem (ε : ℝ) (m : Fin 19) : basis ε m ∈ Fspace ε := Submodule.subset_span ⟨m, rfl⟩

/-- For `ε ≠ 0` the triples (4.4) span the same space as `W`, `X̂_ab`, `Ĉ_ab`. -/
theorem Fspace_eq {ε : ℝ} (hε : ε ≠ 0) :
    Fspace ε = Submodule.span ℝ ({fun _ y => Wf ε y} ∪
      (Set.range fun ab : Fin 3 × Fin 3 => (fun l y => Xh ε l y ab.1 ab.2 : Triple)) ∪
      (Set.range fun ab : Fin 3 × Fin 3 => (fun l y => Ch ε l y ab.1 ab.2 : Triple))) := by
  apply le_antisymm
  · rw [Fspace, Submodule.span_le]
    set V := Submodule.span ℝ ({fun _ y => Wf ε y} ∪
      (Set.range fun ab : Fin 3 × Fin 3 => (fun l y => Xh ε l y ab.1 ab.2 : Triple)) ∪
      (Set.range fun ab : Fin 3 × Fin 3 => (fun l y => Ch ε l y ab.1 ab.2 : Triple))) with hV
    have hW : (fun _ y => Wf ε y : Triple) ∈ V := Submodule.subset_span (Or.inl (Or.inl rfl))
    have hX : ∀ a b, (fun l y => Xh ε l y a b : Triple) ∈ V := fun a b =>
      Submodule.subset_span (Or.inl (Or.inr ⟨(a, b), rfl⟩))
    have hC : ∀ a b, (fun l y => Ch ε l y a b : Triple) ∈ V := fun a b =>
      Submodule.subset_span (Or.inr ⟨(a, b), rfl⟩)
    have hS : ∀ a b, a ≠ b → Sf ε a b ∈ V := by
      intro a b hab
      have : Sf ε a b = ε⁻¹ • ((fun l y => Xh ε l y a b : Triple) + fun l y => Xh ε l y b a) := by
        ext l y
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Sf_eq ε hab]; field_simp
      rw [this]; exact V.smul_mem _ (V.add_mem (hX _ _) (hX _ _))
    have hT : Tf ε ∈ V := by
      have : Tf ε = ε⁻¹ • ((fun l y => Xh ε l y 0 0 : Triple) + (fun l y => Xh ε l y 1 1) +
          (fun l y => Xh ε l y 2 2) - fun _ y => Wf ε y) := by
        ext l y
        have := Tf_eq ε l y
        rw [Matrix.trace, Fin.sum_univ_three] at this
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        simp only [Matrix.diag] at this
        rw [← this]; field_simp
      rw [this]
      exact V.smul_mem _ (V.sub_mem (V.add_mem (V.add_mem (hX _ _) (hX _ _)) (hX _ _)) hW)
    have hA : (fun l y => av y l ^ 2 : Triple) ∈ V := by
      have : (fun l y => av y l ^ 2 : Triple) = (-(4 * ε)⁻¹) • (Tf ε + (fun l y => Ch ε l y 0 0) +
          (fun l y => Ch ε l y 1 1) + fun l y => Ch ε l y 2 2) := by
        ext l y
        have h1 := Tf_eq ε l y
        have h2 := scaled_trace ε l y
        rw [Matrix.trace_fin_three (Ch ε l y), ← h1] at h2
        have h3 : ε * (Tf ε l y + Ch ε l y 0 0 + Ch ε l y 1 1 + Ch ε l y 2 2) =
          ε * (-4 * ε * av y l ^ 2) := by linarith
        have h4 := mul_left_cancel₀ hε h3
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [h4]; field_simp
      rw [this]
      exact V.smul_mem _ (V.add_mem (V.add_mem (V.add_mem hT (hC _ _)) (hC _ _)) (hC _ _))
    rintro _ ⟨m, rfl⟩
    fin_cases m
    exacts [hW, hX 0 0, hX 1 1, hX 0 1, hX 0 2, hX 1 2, hS 0 1 (by decide), hS 0 2 (by decide),
      hS 1 2 (by decide), hT, hC 0 0, hC 0 1, hC 0 2, hC 1 0, hC 1 1, hC 1 2, hC 2 0, hC 2 1, hA]
  · rw [Submodule.span_le]
    set F := Fspace ε with hF
    have b := basis_mem ε
    have tr : ∀ a b, a ≠ b → (fun l y => Xh ε l y a b : Triple) ∈ F → Sf ε a b ∈ F →
        (fun l y => Xh ε l y b a : Triple) ∈ F := by
      intro a b hab h1 h2
      have : (fun l y => Xh ε l y b a : Triple) = ε • Sf ε a b - fun l y => Xh ε l y a b := by
        ext l y
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Sf_eq ε hab]; ring
      rw [this]; exact F.sub_mem (F.smul_mem _ h2) h1
    rintro _ ((rfl | ⟨⟨a, c⟩, rfl⟩) | ⟨⟨a, c⟩, rfl⟩)
    · exact b 0
    · fin_cases a <;> fin_cases c
      · exact b 1
      · exact b 3
      · exact b 4
      · exact tr 0 1 (by decide) (b 3) (b 6)
      · exact b 2
      · exact b 5
      · exact tr 0 2 (by decide) (b 4) (b 7)
      · exact tr 1 2 (by decide) (b 5) (b 8)
      · have : (fun l y => Xh ε l y 2 2 : Triple) =
            ε • basis ε 9 + basis ε 0 - basis ε 1 - basis ε 2 := by
          ext l y
          have := Tf_eq ε l y
          rw [Matrix.trace_fin_three] at this
          change _ = ε * Tf ε l y + Wf ε y - Xh ε l y 0 0 - Xh ε l y 1 1
          linarith
        change (fun l y => Xh ε l y 2 2 : Triple) ∈ F
        rw [this]
        exact F.sub_mem (F.sub_mem (F.add_mem (F.smul_mem _ (b 9)) (b 0)) (b 1)) (b 2)
    · fin_cases a <;> fin_cases c
      · exact b 10
      · exact b 11
      · exact b 12
      · exact b 13
      · exact b 14
      · exact b 15
      · exact b 16
      · exact b 17
      · have : (fun l y => Ch ε l y 2 2 : Triple) =
            (-4 * ε) • basis ε 18 - basis ε 9 - basis ε 10 - basis ε 14 := by
          ext l y
          have h1 := Tf_eq ε l y
          have h2 := scaled_trace ε l y
          rw [Matrix.trace_fin_three (Ch ε l y), ← h1] at h2
          have h3 : ε * (Tf ε l y + Ch ε l y 0 0 + Ch ε l y 1 1 + Ch ε l y 2 2) =
            ε * (-4 * ε * av y l ^ 2) := by linarith
          have h4 := mul_left_cancel₀ hε h3
          change _ = (-4 * ε) * av y l ^ 2 - Tf ε l y - Ch ε l y 0 0 - Ch ε l y 1 1
          linarith
        change (fun l y => Ch ε l y 2 2 : Triple) ∈ F
        rw [this]
        exact F.sub_mem (F.sub_mem (F.sub_mem (F.smul_mem _ (b 18)) (b 9)) (b 10)) (b 14)

/-- At `ε = 0` every triple `(n · a - c_l y₀)²` belongs to the space spanned by (4.4). -/
theorem square_mem (n c : Fin 3 → ℝ) :
    (fun l y => (n ⬝ᵥ av y - c l * y 0) ^ 2 : Triple) ∈ Fspace 0 := by
  let k : Fin 19 → ℝ := ![c 2 ^ 2, c 0 ^ 2 - c 2 ^ 2, c 1 ^ 2 - c 2 ^ 2,
    n 2 * (c 0 + c 1) / 2, -n 1 * (c 0 + c 2) / 2, n 0 * (c 1 + c 2) / 2,
    -n 2 * (c 0 - c 1) / 2, n 1 * (c 0 - c 2) / 2, -n 0 * (c 1 - c 2) / 2, -n 2 ^ 2 / 4,
    (n 0 ^ 2 - n 2 ^ 2) / 4, -(2 * c 1 * n 2 - 2 * c 2 * n 2 - n 0 * n 1) / 4,
    -(2 * c 1 * n 1 - 2 * c 2 * n 1 - n 0 * n 2) / 4, (2 * c 0 * n 2 - 2 * c 2 * n 2 + n 0 * n 1) / 4,
    (n 1 ^ 2 - n 2 ^ 2) / 4, (2 * c 0 * n 0 - 2 * c 2 * n 0 + n 1 * n 2) / 4,
    -(2 * c 0 * n 1 - 2 * c 1 * n 1 - n 0 * n 2) / 4, -(2 * c 0 * n 0 - 2 * c 1 * n 0 - n 1 * n 2) / 4, 0]
  have : (fun l y => (n ⬝ᵥ av y - c l * y 0) ^ 2 : Triple) = ∑ m, k m • basis 0 m := by
    ext l y
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases l <;>
      simp [k, basis, Sf_apply, Tf, Xh_apply, Ch_apply, Wf, Bf_entries, av, dotProduct,
        Fin.sum_univ_three, Fin.succ] <;> ring
  rw [this]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (basis_mem 0 m)

/-- The equations of Lemma 3.2 for a triple of quadratic forms: `L_l` lies in the kernel of the bilinear
form of `F_l`. For a quadratic form this says that `F_l` is invariant under translations in `L_l`. -/
def KernelEqs (L : Fin 3 → Submodule ℝ Q4) (F : Triple) : Prop :=
  ∀ l, ∀ z ∈ L l, ∀ y, F l (z + y) = F l y

/-- **Lemma 4.2.** Here `L_l = span {z_l, (0, d_l)}` for `l = j, k`, with `z_{l,0} ≠ 0`. If at `ε = 0` the
equations of Lemma 3.2 determine the triple `F` in the space (4.4) up to a factor, then `F_l` is a multiple of
the square of a linear form, and it vanishes on `L_l`. -/
theorem lemma42 {L : Fin 3 → Submodule ℝ Q4} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {yi zj zk : Q4} {dj dk : Fin 3 → ℝ} (hi : yi 0 ≠ 0) (hj : zj 0 ≠ 0) (hk : zk 0 ≠ 0)
    (hLi : L i = Submodule.span ℝ {yi})
    (hLj : L j = Submodule.span ℝ {zj, ![0, dj 0, dj 1, dj 2]})
    (hLk : L k = Submodule.span ℝ {zk, ![0, dk 0, dk 1, dk 2]})
    (hd : LinearIndependent ℝ ![dj, dk]) {F : Triple}
    (huniq : ∀ F' ∈ Fspace 0, KernelEqs L F' → ∃ r : ℝ, F' = r • F) :
    ∃ (r : ℝ) (n c : Fin 3 → ℝ), r ≠ 0 ∧ n ≠ 0 ∧ ∀ l,
      (∀ y, F l y = r * (n ⬝ᵥ av y - c l * y 0) ^ 2) ∧ ∀ z ∈ L l, F l z = 0 := by
  set n : Fin 3 → ℝ := crossProduct dj dk with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact (crossProduct_ne_zero_iff_linearIndependent).2 hd
  have nj : n 0 * dj 0 + n 1 * dj 1 + n 2 * dj 2 = 0 := by rw [hn, cross_apply]; simp; ring
  have nk : n 0 * dk 0 + n 1 * dk 1 + n 2 * dk 2 = 0 := by rw [hn, cross_apply]; simp; ring
  let z : Fin 3 → Q4 := fun l => if l = i then yi else if l = j then zj else zk
  let c : Fin 3 → ℝ := fun l => (n ⬝ᵥ av (z l)) / z l 0
  have hz : ∀ l, z l 0 ≠ 0 := by intro l; simp only [z]; split_ifs <;> assumption
  have hc : ∀ l, n ⬝ᵥ av (z l) - c l * z l 0 = 0 := by
    intro l; simp only [c]; rw [div_mul_cancel₀ _ (hz l), sub_self]
  -- the linear form vanishes on `L_l`
  have lin : ∀ (l) (a b : ℝ) (u v : Q4), n ⬝ᵥ av (a • u + b • v) - c l * (a • u + b • v) 0 =
      a * (n ⬝ᵥ av u - c l * u 0) + b * (n ⬝ᵥ av v - c l * v 0) := by
    intro l a b u v
    simp [dotProduct, av, Fin.sum_univ_three]; ring
  have van : ∀ l, ∀ x ∈ L l, n ⬝ᵥ av x - c l * x 0 = 0 := by
    intro l x hx
    have : l = i ∨ l = j ∨ l = k := tri i j k l hij hik hjk
    rcases this with rfl | rfl | rfl
    · rw [hLi, Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      have h1 := hc l
      have h2 := lin l a 0 yi 0
      simp only [z, if_true] at h1
      rw [h1] at h2; simpa using h2
    · rw [hLj, Submodule.mem_span_pair] at hx
      obtain ⟨a, b, rfl⟩ := hx
      have h1 := hc l
      simp only [z, if_neg hij.symm, if_true] at h1
      rw [lin, h1]
      simp [dotProduct, av, Fin.sum_univ_three, nj]
    · rw [hLk, Submodule.mem_span_pair] at hx
      obtain ⟨a, b, rfl⟩ := hx
      have h1 := hc l
      simp only [z, if_neg hik.symm, if_neg hjk.symm] at h1
      rw [lin, h1]
      simp [dotProduct, av, Fin.sum_univ_three, nk]
  obtain ⟨r, hr⟩ := huniq _ (square_mem n c) (by
    intro l x hx y
    have := lin l 1 1 x y
    rw [van l x hx, one_smul, one_smul] at this
    change (n ⬝ᵥ av (x + y) - c l * (x + y) 0) ^ 2 = (n ⬝ᵥ av y - c l * y 0) ^ 2
    rw [this]; ring)
  have hr' : ∀ l y, (n ⬝ᵥ av y - c l * y 0) ^ 2 = r * F l y := fun l y => congrFun (congrFun hr l) y
  have r0 : r ≠ 0 := by
    intro h0
    apply hn0
    have e := hr' 0 ![0, n 0, n 1, n 2]
    rw [h0, zero_mul] at e
    have e := pow_eq_zero_iff two_ne_zero |>.1 e
    simp [dotProduct, av, Fin.sum_univ_three] at e
    ext a
    fin_cases a <;> simp <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  refine ⟨r⁻¹, n, c, inv_ne_zero r0, hn0, fun l => ⟨fun y => ?_, fun x hx => ?_⟩⟩
  · rw [hr']; field_simp
  · have := hr' l x
    rw [van l x hx] at this
    have : r * F l x = 0 := by rw [← this]; ring
    exact (mul_eq_zero.1 this).resolve_left r0

end ThreeWell

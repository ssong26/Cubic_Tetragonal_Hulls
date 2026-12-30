import Mathlib

/-! A form of Lemma 3.1 with slopes instead of derivatives. -/

namespace ThreeWell.Cert

theorem kraw {n : ℕ} (Y : Fin n → Fin n → ℝ) (E : (Fin n → ℝ) → Fin n → ℝ)
    (J : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ) {r q : ℝ} (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hJ : ∀ h h' : Fin n → ℝ, (∀ b, |h b| ≤ r) → (∀ b, |h' b| ≤ r) → ∀ a,
      E h a - E h' a = ∑ b, J h h' a b * (h b - h' b))
    (hq : ∀ h h' : Fin n → ℝ, (∀ b, |h b| ≤ r) → (∀ b, |h' b| ≤ r) → ∀ a,
      ∑ b, |(if a = b then 1 else 0) - ∑ c, Y a c * J h h' c b| ≤ q)
    (h0 : ∀ a, |∑ c, Y a c * E 0 c| ≤ (1 - q) * r) :
    ∃ h : Fin n → ℝ, (∀ b, |h b| ≤ r) ∧ ∀ a, E h a = 0 := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun h a => h a - ∑ c, Y a c * E h c
  let S : Set (Fin n → ℝ) := Metric.closedBall 0 r
  have hS : ∀ h, h ∈ S ↔ ∀ b, |h b| ≤ r := by
    intro h; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]; rfl
  have diff : ∀ h ∈ S, ∀ h' ∈ S, ∀ a, |Φ h a - Φ h' a| ≤ q * ‖h - h'‖ := by
    intro h hh h' hh' a
    rw [hS] at hh hh'
    have e : Φ h a - Φ h' a =
        ∑ b, ((if a = b then 1 else 0) - ∑ c, Y a c * J h h' c b) * (h b - h' b) := by
      have e1 : ∑ c, Y a c * E h c - ∑ c, Y a c * E h' c = ∑ b, (∑ c, Y a c * J h h' c b) * (h b - h' b) := by
        rw [← Finset.sum_sub_distrib]
        simp only [← mul_sub, hJ h h' hh hh', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp only [sub_mul, Finset.sum_sub_distrib, ← e1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      simp only [Φ]; ring
    rw [e]
    calc |∑ b, ((if a = b then 1 else 0) - ∑ c, Y a c * J h h' c b) * (h b - h' b)|
        ≤ ∑ b, |((if a = b then 1 else 0) - ∑ c, Y a c * J h h' c b) * (h b - h' b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |(if a = b then 1 else 0) - ∑ c, Y a c * J h h' c b| * ‖h - h'‖ := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (h - h') b) (abs_nonneg _)
      _ ≤ q * ‖h - h'‖ := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hq h h' hh hh' a) (norm_nonneg _)
  have zS : (0 : Fin n → ℝ) ∈ S := by rw [hS]; intro b; simpa using hr
  have maps : Set.MapsTo Φ S S := by
    intro h hh
    have hn : ‖h - 0‖ ≤ r := by rw [sub_zero]; simpa [S] using hh
    have d := diff h hh 0 zS
    rw [hS]; intro a
    have e0 : Φ 0 a = -∑ c, Y a c * E 0 c := by simp [Φ]
    have : Φ h a = (Φ h a - Φ 0 a) + Φ 0 a := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have h1 := (d a).trans (mul_le_mul_of_nonneg_left hn hq0)
    have h2 : |Φ 0 a| ≤ (1 - q) * r := by rw [e0, abs_neg]; exact h0 a
    linarith
  have lip : LipschitzOnWith ⟨q, hq0⟩ Φ S := by
    refine LipschitzOnWith.of_dist_le_mul fun h hh h' hh' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hq0 (norm_nonneg _))).2 fun a => diff h hh h' hh' a
  have hc : ContractingWith ⟨q, hq0⟩ (maps.restrict Φ S S) :=
    ⟨by exact_mod_cast hq1, lip.mapsToRestrict maps⟩
  obtain ⟨h, hh, hfix, -⟩ := hc.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) maps zS
    (edist_ne_top _ _)
  refine ⟨h, (hS h).1 hh, ?_⟩
  have hz : ∀ a, ∑ c, Y a c * E h c = 0 := by
    intro a
    have : Φ h a = h a := congrFun hfix a
    simp only [Φ] at this; linarith
  -- `Y` is injective
  have hh' := (hS h).1 hh
  let A : Matrix (Fin n) (Fin n) ℝ := fun a b => ∑ c, Y a c * J h h c b
  have hA : IsUnit A := by
    have hN : ∀ u : Fin n → ℝ, A.mulVec u = 0 → u = 0 := by
      intro u hu
      have b1 : ∀ a, |u a| ≤ q * ‖u‖ := by
        intro a
        have e : u a = ∑ b, ((if a = b then 1 else 0) - A a b) * u b := by
          have : ∑ b, A a b * u b = 0 := congrFun hu a
          simp only [sub_mul, Finset.sum_sub_distrib, this]; simp
        rw [e]
        calc _ ≤ ∑ b, |((if a = b then 1 else 0) - A a b) * u b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, |(if a = b then 1 else 0) - A a b| * ‖u‖ := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u b) (abs_nonneg _)
          _ ≤ q * ‖u‖ := by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hq h h hh' hh' a) (norm_nonneg _)
      have b2 : ‖u‖ ≤ q * ‖u‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg hq0 (norm_nonneg _))).2 b1
      have : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
      exact norm_eq_zero.1 this
    exact Matrix.isUnit_iff_isUnit_det A |>.2 (isUnit_iff_ne_zero.2 fun hd => by
      obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
      exact hu0 (hN u hu))
  let Ym : Matrix (Fin n) (Fin n) ℝ := Y
  let Jm : Matrix (Fin n) (Fin n) ℝ := J h h
  have hYJ : A = Ym * Jm := by
    ext a b; rw [Matrix.mul_apply]
  have hY : IsUnit Ym := by
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    rw [hYJ, Matrix.det_mul] at hA
    exact isUnit_of_mul_isUnit_left hA
  have hE : Ym.mulVec (E h) = 0 := by ext a; exact hz a
  intro a
  obtain ⟨W, hW⟩ := hY.exists_left_inv
  have : E h = 0 := by
    calc E h = (W * Ym).mulVec (E h) := by rw [hW, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero]
  rw [this]; rfl

end ThreeWell.Cert

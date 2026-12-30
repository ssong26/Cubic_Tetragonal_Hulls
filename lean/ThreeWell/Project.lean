import ThreeWell.Null

/-! The image of a homogeneous gradient Young measure on `3×3` matrices under
`X ↦ P (X - A) Q` is a homogeneous gradient Young measure on `2×2` matrices. -/

open MeasureTheory Matrix
open scoped ContDiff

namespace ThreeWell

/-- The first two columns of `W` are those of `Q`. -/
def ExtendsCols (W : M3) (Q : Matrix (Fin 3) (Fin 2) ℝ) : Prop := ∀ i, W i 0 = Q i 0 ∧ W i 1 = Q i 1

theorem mulVec_insert {W : M3} {Q : Matrix (Fin 3) (Fin 2) ℝ} (hW : ExtendsCols W Q)
    (s : ℝ) (z : Fin 2 → ℝ) :
    W *ᵥ (Fin.insertNth (α := fun _ => ℝ) 2 s z) = Q *ᵥ z + s • (fun i => W i 2) := by
  have e0 : Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) s z 0 = z 0 :=
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (2 : Fin 3) s z 0
  have e1 : Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) s z 1 = z 1 :=
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (2 : Fin 3) s z 1
  have e2 : Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) s z 2 = s :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) (2 : Fin 3) s z
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, e0, e1, e2, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, (hW i).1, (hW i).2]
  ring

theorem injective_of_extends {W : M3} {Q : Matrix (Fin 3) (Fin 2) ℝ} (hW : ExtendsCols W Q)
    (hdet : W.det ≠ 0) : Function.Injective fun z : Fin 2 → ℝ => Q *ᵥ z := by
  intro z z' h
  have h' : W *ᵥ (Fin.insertNth (α := fun _ => ℝ) 2 (0:ℝ) z)
      = W *ᵥ (Fin.insertNth (α := fun _ => ℝ) 2 (0:ℝ) z') := by
    rw [mulVec_insert hW, mulVec_insert hW]; simpa using h
  have := (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet.isUnit)) h'
  exact (Fin.insertNth_inj (α := fun _ => ℝ)).1 this |>.2

section slice
variable {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (P : Matrix (Fin 2) (Fin 3) ℝ)
  (Q : Matrix (Fin 3) (Fin 2) ℝ) (w : Fin 3 → ℝ)

/-- The perturbation on a plane. -/
noncomputable def slice (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  P *ᵥ φ (Q *ᵥ z + w)

theorem slice_contDiff (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (slice P Q w φ) := by
  have h1 : ContDiff ℝ ∞ fun z : Fin 2 → ℝ => Q *ᵥ z + w :=
    (Q.mulVecLin.toContinuousLinearMap.contDiff).add contDiff_const
  exact (P.mulVecLin.toContinuousLinearMap.contDiff).comp (hφ.comp h1)

theorem slice_grad (hφ : ContDiff ℝ ∞ φ) (z : Fin 2 → ℝ) :
    grad (slice P Q w φ) z = P * grad φ (Q *ᵥ z + w) * Q := by
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => Q *ᵥ z + w) Q.mulVecLin.toContinuousLinearMap z :=
    (Q.mulVecLin.toContinuousLinearMap.hasFDerivAt).add_const w
  have h2 : HasFDerivAt φ (fderiv ℝ φ (Q *ᵥ z + w)) (Q *ᵥ z + w) :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt
  have h3 := (P.mulVecLin.toContinuousLinearMap.hasFDerivAt (x := φ (Q *ᵥ z + w))).comp z (h2.comp z h1)
  have h4 : fderiv ℝ (slice P Q w φ) z = _ := h3.fderiv
  ext i j
  rw [grad, of_apply, h4]
  have key : ∀ v : Fin 3 → ℝ, fderiv ℝ φ (Q *ᵥ z + w) v = grad φ (Q *ᵥ z + w) *ᵥ v := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    ext a
    simp only [Finset.sum_apply, mulVec, dotProduct, grad, of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : (Pi.single b (v b) : Fin 3 → ℝ) = v b • Pi.single b 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul]; simp [mul_comm]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, key]
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
  rfl

theorem slice_support (hs : HasCompactSupport φ)
    (hQ : Function.Injective fun z : Fin 2 → ℝ => Q *ᵥ z) : HasCompactSupport (slice P Q w φ) := by
  have h1 : Topology.IsClosedEmbedding fun z : Fin 2 → ℝ => Q *ᵥ z + w :=
    (Homeomorph.addRight w).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (f := Q.mulVecLin) (LinearMap.ker_eq_bot.2 hQ))
  exact (hs.comp_isClosedEmbedding h1).comp_left (g := fun v : Fin 3 → ℝ => P *ᵥ v) (by simp)

end slice

theorem quasiconvex_pullback {h : M2 → ℝ} (hh : Quasiconvex h) (P : Matrix (Fin 2) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 2) ℝ) (A W : M3) (hW : ExtendsCols W Q) (hdet : W.det ≠ 0) :
    Quasiconvex fun X : M3 => h (P * (X - A) * Q) := by
  refine ⟨hh.1.comp (by fun_prop), fun D φ hφ hs => ?_⟩
  set D' := P * (D - A) * Q with hD'
  set G : (Fin 3 → ℝ) → ℝ := fun x => h (D' + P * grad φ x * Q) - h D' with hG
  have e : ∀ x, h (P * (D + grad φ x - A) * Q) - h D' = G x := fun x => by
    have : P * (D + grad φ x - A) * Q = D' + P * grad φ x * Q := by
      rw [hD', ← Matrix.add_mul, ← Matrix.mul_add]; congr 2; abel
    rw [this]
  change 0 ≤ ∫ x, (h (P * (D + grad φ x - A) * Q) - h D')
  rw [integral_congr_ae (Filter.Eventually.of_forall e)]
  have cG : Continuous G := by
    have := continuous_grad hφ
    exact (hh.1.comp (by fun_prop)).sub continuous_const
  have sG : HasCompactSupport G :=
    (grad_support hs).comp_left (g := fun B : M3 => h (D' + P * B * Q) - h D') (by simp)
  -- linear change of variables
  set L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := W.mulVecLin with hL
  have dL : LinearMap.det L ≠ 0 := by
    rw [hL, Matrix.det_mulVecLin]; exact hdet
  have injL : Function.Injective L :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet.isUnit)
  have cL : Continuous L := L.continuous_of_finiteDimensional
  have cGL : Continuous (G ∘ L) := cG.comp cL
  have sGL : HasCompactSupport (G ∘ L) :=
    sG.comp_isClosedEmbedding (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 injL))
  have iGL : Integrable (G ∘ L) := cGL.integrable_of_hasCompactSupport sGL
  have h1 : ∫ z, G (L z) = |(LinearMap.det L)⁻¹| * ∫ x, G x := by
    rw [← integral_map (φ := L) (f := G) cL.aemeasurable cG.aestronglyMeasurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ dL, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  -- Fubini
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h2 : ∫ z, G (L z) = ∫ s : ℝ, ∫ z : Fin 2 → ℝ,
      G (L (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) s z)) := by
    have i2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 iGL
    rw [← mp.integral_comp' (g := fun z => G (L z))]
    exact integral_prod _ i2
  have h3 : 0 ≤ ∫ z, G (L z) := by
    rw [h2]
    refine integral_nonneg fun s => ?_
    have := hh.2 D' (slice P Q (s • fun i => W i 2) φ) (slice_contDiff P Q _ hφ)
      (slice_support P Q _ hs (injective_of_extends hW hdet))
    simp_rw [slice_grad P Q _ hφ] at this
    simp only [hG, hL, mulVecLin_apply, mulVec_insert hW, Pi.zero_apply]
    exact this
  rw [h1] at h3
  exact (mul_nonneg_iff_of_pos_left (abs_pos.2 (inv_ne_zero dL))).1 h3

theorem triple_apply (P : Matrix (Fin 2) (Fin 3) ℝ) (B : M3) (Q : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 2) : (P * B * Q) i j = ∑ b, (∑ a, P i a * B a b) * Q b j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_apply]

theorem HomGYM.project {ν : Measure M3} (hν : HomGYM ν) (P : Matrix (Fin 2) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 2) ℝ) (A W : M3) (hW : ExtendsCols W Q) (hdet : W.det ≠ 0) :
    HomGYM (ν.map fun X => P * (X - A) * Q) := by
  have cT : Continuous fun X : M3 => P * (X - A) * Q := by fun_prop
  have := hν.prob
  have hm : mean (ν.map fun X => P * (X - A) * Q) = P * (mean ν - A) * Q := by
    ext i j
    rw [mean, of_apply, integral_map (f := fun X : M2 => X i j) cT.aemeasurable
      (Continuous.matrix_elem continuous_id i j).aestronglyMeasurable]
    have I : ∀ a b, Integrable (fun X : M3 => X a b) ν := fun a b => hν.integrable (by fun_prop)
    have I' : ∀ a b, Integrable (fun X : M3 => (X - A) a b) ν := fun a b =>
      hν.integrable (by fun_prop)
    have m : ∀ a b, ∫ X : M3, (X - A) a b ∂ν = (mean ν - A) a b := fun a b => by
      simp only [Matrix.sub_apply]
      rw [integral_sub (I a b) (integrable_const _)]
      simp [mean]
    have ex : ∀ X : M3, (P * (X - A) * Q) i j = ∑ b, (∑ a, P i a * (X - A) a b) * Q b j :=
      fun X => triple_apply P (X - A) Q i j
    rw [integral_congr_ae (Filter.Eventually.of_forall ex), triple_apply]
    rw [integral_finsetSum _ fun b _ => (hν.integrable (by fun_prop))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, integral_finsetSum _ fun a _ => (I' a b).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, m]
  refine ⟨(Measure.isProbabilityMeasure_map_iff cT.aemeasurable).2 hν.prob, ?_, fun h hh => ?_⟩
  · obtain ⟨C, hC, h0⟩ := hν.cpt
    refine ⟨_, hC.image cT, ?_⟩
    rw [Measure.map_apply cT.measurable (hC.image cT).measurableSet.compl]
    refine measure_mono_null (fun X hX => ?_) h0
    exact fun hc => hX ⟨X, hc, rfl⟩
  · rw [hm, integral_map cT.aemeasurable hh.1.aestronglyMeasurable]
    exact hν.jensen _ (quasiconvex_pullback hh P Q A W hW hdet)

end ThreeWell

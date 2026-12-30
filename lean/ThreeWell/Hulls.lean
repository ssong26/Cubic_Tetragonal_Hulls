import ThreeWell.Null

/-! The determinant is a null Lagrangian; `K^qc ⊆ K^pc`; both hulls commute with scaling. -/

open MeasureTheory Matrix
open scoped ContDiff

namespace ThreeWell

section
variable {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}

/-- second derivatives -/
noncomputable def hess (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (i b a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ (fun y => grad φ y i b) x (Pi.single a 1)

theorem contDiff_grad (hφ : ContDiff ℝ ∞ φ) (i b : Fin 3) : ContDiff ℝ ∞ fun x => grad φ x i b := by
  simp_rw [grad_apply hφ]
  exact ((comp_contDiff hφ i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hess_symm (hφ : ContDiff ℝ ∞ φ) (i a b : Fin 3) (x : Fin 3 → ℝ) : hess φ i b a x = hess φ i a b x := by
  have cg := comp_contDiff hφ i
  have hsym : IsSymmSndFDerivAt ℝ (fun y => φ y i) x := cg.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y => φ y i) x :=
    ((cg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have e : ∀ b v, fderiv ℝ (fun y => grad φ y i b) x v = fderiv ℝ (fderiv ℝ fun y => φ y i) x v (Pi.single b 1) := by
    intro b v
    simp_rw [grad_apply hφ]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hess, hess, e, e]
  exact hsym _ _

/-- cofactors of the first row -/
noncomputable def cr (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p q : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  grad φ x 1 p * grad φ x 2 q - grad φ x 1 q * grad φ x 2 p

theorem cr_deriv (hφ : ContDiff ℝ ∞ φ) (p q a : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (cr φ p q) x (Pi.single a 1) =
      hess φ 1 p a x * grad φ x 2 q + grad φ x 1 p * hess φ 2 q a x -
        (hess φ 1 q a x * grad φ x 2 p + grad φ x 1 q * hess φ 2 p a x) := by
  have d := fun i b => ((contDiff_grad hφ i b).differentiable (by simp)) x
  have h := ((d 1 p).hasFDerivAt.mul (d 2 q).hasFDerivAt).sub ((d 1 q).hasFDerivAt.mul (d 2 p).hasFDerivAt)
  have h' : HasFDerivAt (cr φ p q) _ x := h
  rw [h'.fderiv]
  simp [hess]; ring

theorem integral_row (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (p q a : Fin 3) :
    Integrable (fun x => grad φ x 0 a * cr φ p q x) ∧
    Integrable (fun x => φ x 0 * fderiv ℝ (cr φ p q) x (Pi.single a 1)) ∧
    ∫ x, grad φ x 0 a * cr φ p q x = - ∫ x, φ x 0 * fderiv ℝ (cr φ p q) x (Pi.single a 1) := by
  have cc : ContDiff ℝ ∞ (cr φ p q) :=
    ((contDiff_grad hφ 1 p).mul (contDiff_grad hφ 2 q)).sub ((contDiff_grad hφ 1 q).mul (contDiff_grad hφ 2 p))
  have cf := comp_contDiff hφ 0
  have sf : HasCompactSupport fun y => φ y 0 := comp_support hs 0
  have I1 : Integrable (fun x => grad φ x 0 a * cr φ p q x) :=
    ((continuous_grad_apply hφ 0 a).mul cc.continuous).integrable_of_hasCompactSupport
      (grad_apply_support hs 0 a).mul_right
  have I2 : Integrable (fun x => φ x 0 * fderiv ℝ (cr φ p q) x (Pi.single a 1)) :=
    (cf.continuous.mul ((cc.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport sf.mul_right
  refine ⟨I1, I2, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y => φ y 0) (g := cr φ p q) (v := Pi.single a 1)
    (by simpa [← grad_apply hφ] using I1) I2
    ((cf.continuous.mul cc.continuous).integrable_of_hasCompactSupport sf.mul_right)
    (fun x _ => (cf.differentiable (by simp)) x) (fun x _ => (cc.differentiable (by simp)) x)
  rw [h, neg_neg]
  simp [grad_apply hφ]

/-- `∫ det ∇φ = 0` -/
theorem integral_det_grad (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => (grad φ x).det) ∧ ∫ x, (grad φ x).det = 0 := by
  obtain ⟨a1, b1, c1⟩ := integral_row hφ hs 1 2 0
  obtain ⟨a2, b2, c2⟩ := integral_row hφ hs 2 0 1
  obtain ⟨a3, b3, c3⟩ := integral_row hφ hs 0 1 2
  have e : (fun x => (grad φ x).det) = fun x => grad φ x 0 0 * cr φ 1 2 x + grad φ x 0 1 * cr φ 2 0 x +
      grad φ x 0 2 * cr φ 0 1 x := by
    ext x; rw [det_fin_three]; simp only [cr]; ring
  have a12 : Integrable (fun x => grad φ x 0 0 * cr φ 1 2 x + grad φ x 0 1 * cr φ 2 0 x) := a1.add a2
  have b12 : Integrable (fun x => φ x 0 * fderiv ℝ (cr φ 1 2) x (Pi.single 0 1) +
    φ x 0 * fderiv ℝ (cr φ 2 0) x (Pi.single 1 1)) := b1.add b2
  rw [e]
  refine ⟨a12.add a3, ?_⟩
  rw [integral_add a12 a3, integral_add a1 a2, c1, c2, c3]
  have z : ∫ x, (φ x 0 * fderiv ℝ (cr φ 1 2) x (Pi.single 0 1) + φ x 0 * fderiv ℝ (cr φ 2 0) x (Pi.single 1 1) +
      φ x 0 * fderiv ℝ (cr φ 0 1) x (Pi.single 2 1)) = 0 := by
    rw [← integral_zero (Fin 3 → ℝ) ℝ (μ := volume)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [cr_deriv hφ]
    rw [hess_symm hφ 1 0 1, hess_symm hφ 2 0 2, hess_symm hφ 1 0 2, hess_symm hφ 2 0 1, hess_symm hφ 1 1 2,
      hess_symm hφ 2 1 2]
    ring
  rw [integral_add b12 b3, integral_add b1 b2] at z
  linarith

theorem quasiconvex_det (c : ℝ) : Quasiconvex fun A : M3 => c * A.det := by
  refine ⟨by fun_prop, fun D φ hφ hs => ?_⟩
  have e : ∀ x, c * (D + grad φ x).det - c * D.det = c * (((∑ i, ∑ j, cof D i j * grad φ x i j) +
      ∑ i, ∑ j, D i j * (grad φ x (i+1) (j+1) * grad φ x (i+2) (j+2) - grad φ x (i+1) (j+2) * grad φ x (i+2) (j+1))) +
      (grad φ x).det) := fun x => by
    simp only [cof_apply, det_fin_three, Matrix.add_apply, Fin.sum_univ_three]
    simp; ring
  have I := fun a b => (integrable_grad hφ hs a b).const_mul (cof D a b)
  have J : ∀ i j, Integrable (fun x => D i j * (grad φ x (i+1) (j+1) * grad φ x (i+2) (j+2) -
      grad φ x (i+1) (j+2) * grad φ x (i+2) (j+1))) := fun i j =>
    ((integrable_grad_mul hφ hs _ _ _ _).sub (integrable_grad_mul hφ hs _ _ _ _)).const_mul _
  obtain ⟨d1, d2⟩ := integral_det_grad hφ hs
  have S1 : Integrable fun x => ∑ i, ∑ j, cof D i j * grad φ x i j :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j
  have S2 : Integrable fun x => ∑ i, ∑ j, D i j * (grad φ x (i+1) (j+1) * grad φ x (i+2) (j+2) -
      grad φ x (i+1) (j+2) * grad φ x (i+2) (j+1)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J i j
  have S12 : Integrable fun x => (∑ i, ∑ j, cof D i j * grad φ x i j) + ∑ i, ∑ j, D i j *
      (grad φ x (i+1) (j+1) * grad φ x (i+2) (j+2) - grad φ x (i+1) (j+2) * grad φ x (i+2) (j+1)) := S1.add S2
  simp_rw [e, integral_const_mul]
  rw [integral_add S12 d1, integral_add S1 S2, d2,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J i j]
  simp_rw [integral_finsetSum _ fun j _ => I _ j, integral_finsetSum _ fun j _ => J _ j, integral_const_mul,
    integral_grad hφ hs, integral_minor hφ hs]
  simp

/-- quasiconvexity is invariant under scaling of the argument -/
theorem quasiconvex_smul {h : M3 → ℝ} (hh : Quasiconvex h) (r : ℝ) : Quasiconvex fun X : M3 => h (r • X) := by
  refine ⟨hh.1.comp (by fun_prop), fun D φ hφ hs => ?_⟩
  have e : ∀ x, r • (D + grad φ x) = r • D + grad (fun y => r • φ y) x := by
    intro x
    rw [smul_add]; congr 1
    ext i j
    have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
    simp only [grad, of_apply, Matrix.smul_apply]
    rw [fderiv_fun_const_smul hd]; rfl
  simp_rw [e]
  exact hh.2 (r • D) _ (hφ.const_smul r) (hs.comp_left (g := fun v => r • v) (by simp))
end

theorem HomGYM.integral_det {ν : Measure M3} (hν : HomGYM ν) : ∫ X, X.det ∂ν = (mean ν).det := by
  have a := hν.jensen _ (quasiconvex_det 1)
  have b := hν.jensen _ (quasiconvex_det (-1))
  simp only [integral_const_mul] at a b
  linarith

/-- the quasiconvex hull is contained in the polyconvex hull -/
theorem qcHull_subset_pcHull (S : Set M3) : qcHull S ⊆ pcHull S := by
  rintro F ⟨ν, hν, h0, rfl⟩
  exact ⟨ν, hν.prob, h0, rfl, hν.integral_cof, hν.integral_det⟩

/-! ### Scaling -/

theorem mean_smul (ν : Measure M3) (r : ℝ) : mean (ν.map fun X => r • X) = r • mean ν := by
  have cT : Continuous fun X : M3 => r • X := by fun_prop
  ext i j
  rw [mean, of_apply, integral_map (f := fun X : M3 => X i j) cT.aemeasurable
    (Continuous.matrix_elem continuous_id i j).aestronglyMeasurable]
  simp [mean, integral_const_mul]

theorem supp_smul {ν : Measure M3} {S S' : Set M3} {r : ℝ} (h : ∀ X ∈ S, r • X ∈ S') (h0 : ν Sᶜ = 0)
    (hm : MeasurableSet S') : (ν.map fun X => r • X) S'ᶜ = 0 := by
  have cT : Continuous fun X : M3 => r • X := by fun_prop
  rw [Measure.map_apply cT.measurable hm.compl]
  exact measure_mono_null (t := Sᶜ) (fun X hX hS => hX (h X hS)) h0

theorem HomGYM.smul {ν : Measure M3} (hν : HomGYM ν) (r : ℝ) : HomGYM (ν.map fun X => r • X) := by
  have cT : Continuous fun X : M3 => r • X := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff cT.aemeasurable).2 hν.prob, ?_, fun h hh => ?_⟩
  · obtain ⟨C, hC, h0⟩ := hν.cpt
    exact ⟨_, hC.image cT, supp_smul (fun X hX => ⟨X, hX, rfl⟩) h0 (hC.image cT).measurableSet⟩
  · rw [mean_smul, integral_map cT.aemeasurable hh.1.aestronglyMeasurable]
    exact hν.jensen _ (quasiconvex_smul hh r)

theorem qcHull_smul {S S' : Set M3} {r : ℝ} (h : ∀ X ∈ S, r • X ∈ S') (hm : MeasurableSet S') {F : M3}
    (hF : F ∈ qcHull S) : r • F ∈ qcHull S' := by
  obtain ⟨ν, hν, h0, rfl⟩ := hF
  exact ⟨_, hν.smul r, supp_smul h h0 hm, mean_smul ν r⟩

theorem cof_smul' (r : ℝ) (A : M3) (i j : Fin 3) : cof (r • A) i j = r ^ 2 * cof A i j := by
  simp only [cof_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem pcHull_smul {S S' : Set M3} {r : ℝ} (h : ∀ X ∈ S, r • X ∈ S') (hm : MeasurableSet S') {F : M3}
    (hF : F ∈ pcHull S) : r • F ∈ pcHull S' := by
  obtain ⟨μ, hp, h0, h1, h2, h3⟩ := hF
  have cT : Continuous fun X : M3 => r • X := by fun_prop
  refine ⟨_, (Measure.isProbabilityMeasure_map_iff cT.aemeasurable).2 hp, supp_smul h h0 hm, ?_, fun i j => ?_, ?_⟩
  · rw [mean_smul, h1]
  · rw [integral_map cT.aemeasurable (continuous_cof i j).aestronglyMeasurable]
    simp_rw [cof_smul', integral_const_mul, h2]
  · rw [integral_map cT.aemeasurable (by fun_prop : Continuous fun X : M3 => X.det).aestronglyMeasurable]
    simp_rw [det_smul, integral_const_mul, h3]

end ThreeWell

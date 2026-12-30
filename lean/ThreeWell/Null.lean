import ThreeWell.Defs

/-! Linear functions and cofactors are null Lagrangians, so gradient Young measures commute with them. -/

open MeasureTheory Matrix
open scoped ContDiff

namespace ThreeWell

section
variable {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}

theorem grad_apply (hφ : ContDiff ℝ ∞ φ) (x : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    grad φ x i j = fderiv ℝ (fun y => φ y i) x (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
  rw [grad, of_apply, fderiv_pi (fun i => (differentiableAt_pi.1 hd i))]
  rfl

theorem comp_contDiff (hφ : ContDiff ℝ ∞ φ) (i : Fin m) : ContDiff ℝ ∞ (fun y => φ y i) :=
  contDiff_pi.1 hφ i

theorem comp_support (hs : HasCompactSupport φ) (i : Fin m) :
    HasCompactSupport (fun y => φ y i) :=
  hs.comp_left (g := fun v : Fin m → ℝ => v i) rfl

theorem continuous_grad_apply (hφ : ContDiff ℝ ∞ φ) (i : Fin m) (j : Fin n) :
    Continuous fun x => grad φ x i j := by
  simp_rw [grad_apply hφ]
  exact ((comp_contDiff hφ i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_grad (hφ : ContDiff ℝ ∞ φ) : Continuous fun x => grad φ x :=
  continuous_matrix fun i j => continuous_grad_apply hφ i j

theorem grad_support (hs : HasCompactSupport φ) : HasCompactSupport (fun x => grad φ x) := by
  have := (hs.fderiv (𝕜 := ℝ))
  exact this.comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) =>
    (of fun i j => L (Pi.single j 1) i : Matrix (Fin m) (Fin n) ℝ)) (by ext; simp)

theorem grad_apply_support (hs : HasCompactSupport φ) (i : Fin m) (j : Fin n) :
    HasCompactSupport (fun x => grad φ x i j) :=
  (grad_support hs).comp_left (g := fun A : Matrix (Fin m) (Fin n) ℝ => A i j) rfl

theorem integrable_grad (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (i : Fin m) (j : Fin n) :
    Integrable fun x => grad φ x i j :=
  (continuous_grad_apply hφ i j).integrable_of_hasCompactSupport (grad_apply_support hs i j)

theorem integrable_grad_mul (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (i i' : Fin m)
    (j j' : Fin n) : Integrable fun x => grad φ x i j * grad φ x i' j' :=
  ((continuous_grad_apply hφ i j).mul (continuous_grad_apply hφ i' j')).integrable_of_hasCompactSupport
    ((grad_apply_support hs i j).mul_right)

theorem integral_grad (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (i : Fin m) (j : Fin n) :
    ∫ x, grad φ x i j = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin n → ℝ => (1:ℝ)) (g := fun y => φ y i) (v := Pi.single j 1)
    (by simp) (by simpa [← grad_apply hφ] using integrable_grad hφ hs i j)
    (by simpa using (comp_contDiff hφ i).continuous.integrable_of_hasCompactSupport (comp_support hs i))
    (fun x _ => by fun_prop) (fun x _ => ((comp_contDiff hφ i).differentiable (by simp)) x)
  simpa [← grad_apply hφ] using h

/-- `∫ (∂_j f ∂_{j'} g - ∂_{j'} f ∂_j g) = 0`. -/
theorem integral_minor (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (i i' : Fin m)
    (j j' : Fin n) :
    ∫ x, (grad φ x i j * grad φ x i' j' - grad φ x i j' * grad φ x i' j) = 0 := by
  set f := fun y => φ y i with hf
  set g := fun y => φ y i' with hg
  have cf : ContDiff ℝ ∞ f := comp_contDiff hφ i
  have cg : ContDiff ℝ ∞ g := comp_contDiff hφ i'
  have sf : HasCompactSupport f := comp_support hs i
  have key : ∀ a b : Fin n, ∫ x, grad φ x i a * grad φ x i' b =
      - ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y (Pi.single b 1)) x (Pi.single a 1) := by
    intro a b
    have cgb : ContDiff ℝ ∞ (fun y => fderiv ℝ g y (Pi.single b 1)) :=
      (cg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := f) (g := fun y => fderiv ℝ g y (Pi.single b 1)) (v := Pi.single a 1)
      (by simpa [← grad_apply hφ, hf, hg] using integrable_grad_mul hφ hs i i' a b)
      ((cf.continuous.mul ((cgb.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport sf.mul_right)
      ((cf.continuous.mul cgb.continuous).integrable_of_hasCompactSupport sf.mul_right)
      (fun x _ => (cf.differentiable (by simp)) x) (fun x _ => (cgb.differentiable (by simp)) x)
    rw [h, neg_neg]
    simp [grad_apply hφ, hf, hg]
  rw [integral_sub (integrable_grad_mul hφ hs i i' j j') (integrable_grad_mul hφ hs i i' j' j),
    key, key, sub_eq_zero]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  have hsym : IsSymmSndFDerivAt ℝ g x := cg.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((cg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have e : ∀ b v, fderiv ℝ (fun y => fderiv ℝ g y b) x v = fderiv ℝ (fderiv ℝ g) x v b := by
    intro b v
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact hsym _ _
end

theorem quasiconvex_entry {m n : ℕ} (c : ℝ) (i : Fin m) (j : Fin n) :
    Quasiconvex fun A : Matrix (Fin m) (Fin n) ℝ => c * A i j := by
  refine ⟨by fun_prop, fun D φ hφ hs => ?_⟩
  have : ∀ x, c * (D + grad φ x) i j - c * D i j = c * grad φ x i j := fun x => by
    simp [mul_add]
  simp_rw [this, integral_const_mul, integral_grad hφ hs]
  simp

theorem continuous_cof (i j : Fin 3) : Continuous fun A : M3 => cof A i j := by
  simp_rw [cof_apply]; fun_prop

theorem integral_five {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c d e : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ)
    (he : Integrable e μ) : ∫ x, (a x + b x - c x - d x + e x) ∂μ =
      ∫ x, a x ∂μ + ∫ x, b x ∂μ - ∫ x, c x ∂μ - ∫ x, d x ∂μ + ∫ x, e x ∂μ := by
  have h1 := ha.add hb
  have h2 := h1.sub hc
  have h3 := h2.sub hd
  have e1 := integral_add h3 he
  have e2 := integral_sub h2 hd
  have e3 := integral_sub h1 hc
  have e4 := integral_add ha hb
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]

theorem quasiconvex_cof (c : ℝ) (i j : Fin 3) : Quasiconvex fun A : M3 => c * cof A i j := by
  refine ⟨continuous_const.mul (continuous_cof i j), fun D φ hφ hs => ?_⟩
  have e : ∀ x, c * cof (D + grad φ x) i j - c * cof D i j =
      c * (D (i+1) (j+1) * grad φ x (i+2) (j+2) + D (i+2) (j+2) * grad φ x (i+1) (j+1)
        - D (i+1) (j+2) * grad φ x (i+2) (j+1) - D (i+2) (j+1) * grad φ x (i+1) (j+2)
        + (grad φ x (i+1) (j+1) * grad φ x (i+2) (j+2) -
            grad φ x (i+1) (j+2) * grad φ x (i+2) (j+1))) := fun x => by
    simp only [cof_apply, Matrix.add_apply]; ring
  have I := fun a b (d : ℝ) => (integrable_grad hφ hs a b).const_mul d
  have J := fun a b a' b' => integrable_grad_mul hφ hs a a' b b'
  simp_rw [e, integral_const_mul]
  have J' : Integrable (fun x => grad φ x (i+1) (j+1) * grad φ x (i+2) (j+2) -
      grad φ x (i+1) (j+2) * grad φ x (i+2) (j+1)) := (J _ _ _ _).sub (J _ _ _ _)
  rw [integral_five (I _ _ _) (I _ _ _) (I _ _ _) (I _ _ _) J']
  simp only [integral_const_mul, integral_grad hφ hs, integral_minor hφ hs]
  simp

theorem HomGYM.integrable {m n : ℕ} {ν : Measure (Matrix (Fin m) (Fin n) ℝ)} (hν : HomGYM ν)
    {h : Matrix (Fin m) (Fin n) ℝ → ℝ} (hc : Continuous h) : Integrable h ν := by
  have := hν.prob
  obtain ⟨C, hC, h0⟩ := hν.cpt
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable b
    ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => hb x (by simpa using hx))

theorem HomGYM.integral_cof {ν : Measure M3} (hν : HomGYM ν) (i j : Fin 3) :
    ∫ X, cof X i j ∂ν = cof (mean ν) i j := by
  have a := hν.jensen _ (quasiconvex_cof 1 i j)
  have b := hν.jensen _ (quasiconvex_cof (-1) i j)
  simp only [integral_const_mul] at a b
  linarith

end ThreeWell

import ThreeWell.Cert.EBil
import ThreeWell.Cert.EMeaning
import ThreeWell.Cert.Sound

/-! The forms `f_l = 4 ℓ_l² + e g_l`, and the scaled condition (C3). -/

open Matrix Finset

namespace ThreeWell.Cert

theorem fb_symm (e : ℝ) (s z : Nat → ℝ) (l : Nat) (x y : V4 ℝ) : fb e s z l x y = fb e s z l y x := by
  simp only [fb, gb, erow_symm e l x y, drow_symm e l x y]; ring

theorem ell_lin (z : Nat → ℝ) (l : Nat) (x : V4 ℝ) : ell z l x = ∑ a : Fin 4, x.get a * ell z l (unit a) := by
  simp only [Fin.sum_univ_four, V4.get, unit, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, ell]
  ring

theorem swap3 {M : ℕ} (f : Nat → Fin 4 → Fin 4 → ℝ) (c : Nat → ℝ) (u v : Fin 4 → ℝ) :
    ∑ m ∈ range M, (∑ a, ∑ b, u a * v b * f m a b) * c m = ∑ a, ∑ b, u a * v b * ∑ m ∈ range M, f m a b * c m := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring

theorem fb_bil (e : ℝ) (s z : Nat → ℝ) (l : Nat) (x y : V4 ℝ) :
    fb e s z l x y = ∑ a : Fin 4, ∑ b : Fin 4, x.get a * y.get b * fb e s z l (unit a) (unit b) := by
  have h1 : ∑ m ∈ range 19, erow e l x y m * s m =
      ∑ a : Fin 4, ∑ b : Fin 4, x.get a * y.get b * ∑ m ∈ range 19, erow e l (unit a) (unit b) m * s m := by
    rw [← swap3]; exact Finset.sum_congr rfl fun m _ => by rw [erow_bil]
  have h2 : ∑ m ∈ range 19, drow e l x y m * kv z m =
      ∑ a : Fin 4, ∑ b : Fin 4, x.get a * y.get b * ∑ m ∈ range 19, drow e l (unit a) (unit b) m * kv z m := by
    rw [← swap3]; exact Finset.sum_congr rfl fun m _ => by rw [drow_bil]
  simp only [fb, gb]
  rw [h1, h2, ell_lin z l x, ell_lin z l y]
  generalize hE : (fun a b : Fin 4 => ∑ m ∈ range 19, erow e l (unit a) (unit b) m * s m) = E
  generalize hD : (fun a b : Fin 4 => ∑ m ∈ range 19, drow e l (unit a) (unit b) m * kv z m) = D
  have E' : ∀ a b : Fin 4, ∑ m ∈ range 19, erow e l (unit a) (unit b) m * s m = E a b := fun a b => by rw [← hE]
  have D' : ∀ a b : Fin 4, ∑ m ∈ range 19, drow e l (unit a) (unit b) m * kv z m = D a b := fun a b => by rw [← hD]
  simp only [E', D']
  simp only [Fin.sum_univ_four]
  ring

/-- the matrix of `-f_l` -/
def HF (e : ℝ) (s z : Nat → ℝ) (l : Nat) : Matrix (Fin 4) (Fin 4) ℝ := fun a b => -fb e s z l (unit a) (unit b)
def S4.of (f : Nat → Nat → ℝ) : S4 ℝ := ⟨f 0 0, f 0 1, f 0 2, f 0 3, f 1 1, f 1 2, f 1 3, f 2 2, f 2 3, f 3 3⟩
theorem S4.of_get {f : Nat → Nat → ℝ} (h : ∀ a b, f a b = f b a) (a b : Fin 4) : (S4.of f).get a b = f a b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact h _ _
def SF (e : ℝ) (s z : Nat → ℝ) (l : Nat) : S4 ℝ := S4.of fun a b => fb e s z l (unit a) (unit b)

theorem HF_symm (e : ℝ) (s z : Nat → ℝ) (l : Nat) : (HF e s z l).IsSymm := by
  ext a b; simp only [HF, transpose_apply]; rw [fb_symm]

theorem SF_get (e : ℝ) (s z : Nat → ℝ) (l : Nat) (a b : Fin 4) :
    (SF e s z l).get a b = fb e s z l (unit a) (unit b) := S4.of_get (fun _ _ => fb_symm _ _ _ _ _ _) a b

theorem HF_bil (e : ℝ) (s z : Nat → ℝ) (l : Nat) (x y : V4 ℝ) :
    bil (HF e s z l) (toQ x) (toQ y) = -fb e s z l x y := by
  rw [fb_bil, bil]
  simp only [dotProduct, mulVec, HF, toQ_get, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- the Schur complement carries a factor `e` -/
theorem schur_eq (e lp la lb gpp gpa gpb gab : ℝ) :
    (4 * lp * lp + e * gpp) * (4 * la * lb + e * gab) - (4 * lp * la + e * gpa) * (4 * lp * lb + e * gpb) =
      e * schur e lp la lb gpp gpa gpb gab := by simp only [schur, four]; ring

theorem min3_eq (h : S4 ℝ) (a b d : Nat) : h.get a a * min3 h a b d =
    (h.get a a * h.get b b - h.get a b * h.get a b) * (h.get a a * h.get d d - h.get a d * h.get a d) -
      (h.get a a * h.get b d - h.get a b * h.get a d) ^ 2 := by simp only [min3, min2]; ring

/-! ### (C3) -/

theorem cofM_smul (r : ℝ) (A : M33 ℝ) : cofM (smulM r A) = smulM (r ^ 2) (cofM A) := by
  simp only [cofM, smulM, M33.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem well_scaled {e : ℝ} {y : V4 ℝ} (h : scale e (toQ y) ≠ 0) (i : Fin 3) :
    Rq (scale e (toQ y)) * U (1 + e) i = 1 + toM (smulM (e / eW e y y) (eX e i y y)) := by
  have hW : eW e y y ≠ 0 := by rw [eW_eq, ← nsq_scale]; exact (nsq_pos h).ne'
  have h1 := scaled_X e i (toQ y)
  rw [Pq_eq h, nsq_scale, ← eW_eq, ← toM_eX, Matrix.smul_mul] at h1
  have := congrArg (fun A => (eW e y y)⁻¹ • A) h1
  simp only [smul_smul, inv_mul_cancel₀ hW, one_smul, smul_add] at this
  rw [this, toM_smulM, div_eq_inv_mul]

theorem cof_eX (e : ℝ) (i : Fin 3) (y : V4 ℝ) : cofM (eX e i y y) = smulM (eW e y y) (eC e i y y) := by
  apply toM_inj
  rw [toM_cofM, toM_eX, scaled_C, toM_smulM, toM_eC, eW_eq]

theorem esep_eq (p q : Nat → ℝ) {e : ℝ} (i k : Fin 3) (y x : V4 ℝ) (hy : scale e (toQ y) ≠ 0)
    (hx : scale e (toQ x) ≠ 0) :
    e ^ 2 * esep p q e i k y x x = eW e y y * eW e x x *
      ((![p 0, p 1, p 2]) ⬝ᵥ (cof (Rq (scale e (toQ y)) * U (1 + e) i - Rq (scale e (toQ x)) * U (1 + e) k) *ᵥ
        ![q 0, q 1, q 2])) := by
  have hW : eW e y y ≠ 0 := by rw [eW_eq, ← nsq_scale]; exact (nsq_pos hy).ne'
  have hW' : eW e x x ≠ 0 := by rw [eW_eq, ← nsq_scale]; exact (nsq_pos hx).ne'
  rw [well_scaled hy, well_scaled hx, add_sub_add_left_eq_sub, ← con_cof, cofM_smul, cofM_smul, cof_eX, cof_eX,
    con_smul, con_smul, con_smul, con_smul, frob_smul, esep]
  field_simp

set_option maxHeartbeats 2000000 in
theorem esep_comb (p q : Nat → ℝ) (e : ℝ) (i k : Nat) (y u w : V4 ℝ) (α β : ℝ) :
    esep p q e i k y (comb α β u w) (comb α β u w) =
      α ^ 2 * esep p q e i k y u u + 2 * α * β * esep p q e i k y u w + β ^ 2 * esep p q e i k y w w := by
  simp only [esep]
  generalize con p q (eC e i y y) = c0
  generalize eW e y y = c1
  generalize cofB (eX e i y y) (outer p q) = L
  rcases k with _ | _ | k <;>
  · simp only [con, eX, eC, eA, eB, eB0, eB1, eW, eav, trs, ll, ms, pick, dgn, madd, msub, frob, comb]
    ring

theorem scale_ne {e : ℝ} (he : e ≠ 0) {x : Q4} (hx : x ≠ 0) : scale e x ≠ 0 := by
  intro h; apply hx
  have g := fun i => congrFun h i
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
  simp [scale, he] at g0 g1 g2 g3
  ext i; fin_cases i <;> simpa

/-- `y ↦ (y₀, e a)` as a linear isomorphism -/
noncomputable def scaleL {e : ℝ} (he : e ≠ 0) : Q4 ≃ₗ[ℝ] Q4 where
  toFun := scale e
  invFun := scale e⁻¹
  map_add' x y := by ext i; fin_cases i <;> simp [scale] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [scale] <;> ring
  left_inv x := by ext i; fin_cases i <;> simp [scale, he]
  right_inv x := by ext i; fin_cases i <;> simp [scale, he]

theorem scaleL_apply {e : ℝ} (he : e ≠ 0) (x : Q4) : scaleL he x = scale e x := rfl

end ThreeWell.Cert

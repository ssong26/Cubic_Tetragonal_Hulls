import ThreeWell.Cert.ESlope
import ThreeWell.Cert.Meaning
import ThreeWell.Scaled

/-! The scaled functions with real arguments, in terms of the definitions of `Scaled.lean`. -/

open Matrix Finset

namespace ThreeWell.Cert

theorem eW_eq (e : ℝ) (x : V4 ℝ) : eW e x x = Wf e (toQ x) := by simp [eW, eav, Wf, toQ]; ring

theorem toM_eX (e : ℝ) (l : Fin 3) (x : V4 ℝ) : toM (eX e l x x) = Xh e l (toQ x) := by
  ext a b
  rw [Xh_apply, Bf_entries]
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp [toM, eX, eB, eB0, eB1, eW, eav, ms, pick, dgn, madd, toQ, Wf] <;> ring

theorem toM_eC (e : ℝ) (l : Fin 3) (x : V4 ℝ) : toM (eC e l x x) = Ch e l (toQ x) := by
  ext a b
  rw [Ch_apply, Bf_entries]
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp [toM, eC, eA, eB, eB0, eB1, trs, ll, ms, pick, dgn, madd, msub, toQ, av] <;> ring

theorem esq_eq (l : Fin 3) (x : V4 ℝ) : esq l x x = av (toQ x) l ^ 2 := by
  fin_cases l <;> simp [esq, av, toQ, V4.get, sq]

theorem erow_eq (e : ℝ) (l : Fin 3) (x : V4 ℝ) (m : Fin 19) : erow e l x x m = basis e m l (toQ x) := by
  have hX := toM_eX e l x
  have hC := toM_eC e l x
  have X := fun a b => congrFun (congrFun hX a) b
  have C := fun a b => congrFun (congrFun hC a) b
  fin_cases m
  · exact eW_eq e x
  · exact X 0 0
  · exact X 1 1
  · exact X 0 1
  · exact X 0 2
  · exact X 1 2
  · change _ = Sf e 0 1 l (toQ x)
    rw [Sf_apply, Bf_entries]
    fin_cases l <;> simp [erow, eA, eB, eB0, eB1, ms, pick, madd, toQ, av] <;> ring
  · change _ = Sf e 0 2 l (toQ x)
    rw [Sf_apply, Bf_entries]
    fin_cases l <;> simp [erow, eA, eB, eB0, eB1, ms, pick, madd, toQ, av] <;> ring
  · change _ = Sf e 1 2 l (toQ x)
    rw [Sf_apply, Bf_entries]
    fin_cases l <;> simp [erow, eA, eB, eB0, eB1, ms, pick, madd, toQ, av] <;> ring
  · change _ = Tf e l (toQ x)
    rw [Tf, Bf_entries]
    fin_cases l <;> simp [erow, eA, eB, eB0, eB1, ms, pick, madd, toQ, ll] <;> ring
  · exact C 0 0
  · exact C 0 1
  · exact C 0 2
  · exact C 1 0
  · exact C 1 1
  · exact C 1 2
  · exact C 2 0
  · exact C 2 1
  · exact esq_eq l x

set_option maxHeartbeats 4000000 in
theorem erow_drow (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) : erow e l x y m = erow 0 l x y m + e * drow e l x y m := by
  rcases l with _ | _ | l <;>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [erow, drow, eX, eC, dX, dC, eA, eB, eB0, eB1, eW, eav, trs, ll, ms, pick, dgn, madd, msub] <;> ring

theorem sum19 (f : ℕ → ℝ) : ∑ b ∈ range 19, f b = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
    f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

set_option maxHeartbeats 4000000 in
theorem sum_kv (z : Nat → ℝ) (l : Fin 3) (x y : V4 ℝ) :
    ∑ m ∈ range 19, erow 0 l x y m * kv z m = 4 * ell z l x * ell z l y := by
  rw [sum19]
  fin_cases l <;>
    simp only [erow, eX, eC, eA, eB, eB0, eB1, eW, eav, trs, ll, ms, pick, dgn, madd, msub, kv, ell] <;> ring

theorem lrow_eq (z : Nat → ℝ) (l : Fin 3) (y : V4 ℝ) : ∑ b ∈ range 6, lrow l y b * z b = ell z l y := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  fin_cases l <;> simp [lrow, ell] <;> ring

/-- the bilinear form of `g_l` -/
def gb (e : ℝ) (s z : Nat → ℝ) (l : Nat) (x y : V4 ℝ) : ℝ :=
  ∑ m ∈ range 19, erow e l x y m * s m + ∑ m ∈ range 19, drow e l x y m * kv z m
/-- the bilinear form of `f_l` -/
def fb (e : ℝ) (s z : Nat → ℝ) (l : Nat) (x y : V4 ℝ) : ℝ :=
  4 * ell z l x * ell z l y + e * gb e s z l x y

/-- `f` belongs to the space (4.4) -/
theorem fb_eq (e : ℝ) (s z : Nat → ℝ) (l : Fin 3) (x : V4 ℝ) :
    fb e s z l x x = ∑ m : Fin 19, (kv z m + e * s m) * basis e m l (toQ x) := by
  rw [← Finset.sum_range (fun m => (kv z m + e * s m) * (if h : m < 19 then basis e ⟨m, h⟩ l (toQ x) else 0)) |>.trans
    (Finset.sum_congr rfl fun m _ => by simp), fb, ← sum_kv, gb, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [dif_pos hm', ← erow_eq e l x ⟨m, hm'⟩, erow_drow e]
  ring

theorem single_sum (a b : Fin 3) (r : ℝ) (M : M3) : ∑ i, ∑ j, Matrix.single a b r i j * M i j = r * M a b := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single_apply]

/-- functions of the space (4.4) are polyaffine -/
theorem polyaff_of_mem {e : ℝ} (he : e ≠ 0) {F : Triple} (hF : F ∈ Fspace e) :
    ∃ (α β : M3) (c : ℝ), ∀ l y, G α β c (1 + e) l (scale e y) = -F l y := by
  rw [Fspace_eq he] at hF
  have hG : ∀ α β c l y, G α β c (1 + e) l (scale e y) =
      ∑ a, ∑ b, α a b * ((Wf e y • (1 : M3) + e • Xh e l y) a b) +
      ∑ a, ∑ b, β a b * ((Wf e y • (1 : M3) + e • ((Xh e l y).trace • (1 : M3) - (Xh e l y)ᵀ) + e ^ 2 • Ch e l y) a b) -
        c * Wf e y := by
    intro α β c l y; rw [G, scaled_X, scaled_cofU, nsq_scale]
  induction hF using Submodule.span_induction with
  | mem F h =>
    rcases h with (h | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨a, b⟩, rfl⟩
    · obtain rfl := h
      exact ⟨0, 0, 1, fun l y => by rw [hG]; simp⟩
    · refine ⟨Matrix.single a b (-e⁻¹), 0, -e⁻¹ * (1 : M3) a b, fun l y => ?_⟩
      rw [hG]
      rw [single_sum]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp; ring
    · -- `e² Ĉ = P cof U - W - e (tr X̂ - X̂ᵀ)`, `e X̂ = P U - W`
      refine ⟨(e ^ 2)⁻¹ • ((1 : M3) a b • (1 : M3) - Matrix.single b a 1), Matrix.single a b (-(e ^ 2)⁻¹),
        (e ^ 2)⁻¹ * (1 : M3) a b, fun l y => ?_⟩
      rw [hG]
      have h1 : ∀ M : M3, ∑ i, ∑ j, ((e ^ 2)⁻¹ • ((1 : M3) a b • (1 : M3) - Matrix.single b a 1) : M3) i j * M i j =
          (e ^ 2)⁻¹ * ((1 : M3) a b * M.trace - M b a) := by
        intro M
        have := single_sum b a 1 M
        rw [one_mul] at this
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_assoc, sub_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, this]
        congr 2
        simp [Fin.sum_univ_three, Matrix.trace_fin_three]
      rw [single_sum, h1]
      have h2 : (1 : M3) b a = (1 : M3) a b := by rw [Matrix.one_apply, Matrix.one_apply]; simp [eq_comm]
      simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, h2, Fintype.card_fin]
      field_simp; push_cast; ring
  | zero => exact ⟨0, 0, 0, fun l y => by simp [G]⟩
  | add F F' _ _ h h' =>
    obtain ⟨α, β, c, h⟩ := h
    obtain ⟨α', β', c', h'⟩ := h'
    refine ⟨α + α', β + β', c + c', fun l y => ?_⟩
    have : -(F + F') l y = -F l y + -F' l y := by simp; ring
    rw [this, ← h, ← h']
    simp only [G, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; ring
  | smul r F _ h =>
    obtain ⟨α, β, c, h⟩ := h
    refine ⟨r • α, r • β, r * c, fun l y => ?_⟩
    have : -(r • F) l y = r * -F l y := by simp
    rw [this, ← h]
    simp only [G, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

end ThreeWell.Cert

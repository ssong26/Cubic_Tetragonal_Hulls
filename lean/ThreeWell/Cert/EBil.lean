import ThreeWell.Cert.EGen
import ThreeWell.Cert.Slope

/-! The rows `erow`, `drow` are symmetric and bilinear. -/

open Finset

namespace ThreeWell.Cert

set_option maxHeartbeats 4000000 in
theorem erow_symm (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) : erow e l x y m = erow e l y x m := by
  rcases l with _ | _ | l <;>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [erow, eX, eC, eA, eB, eB0, eB1, eW, eav, trs, ll, ms, pick, dgn, madd, msub, V4.get] <;> ring

set_option maxHeartbeats 4000000 in
theorem erow_lin (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) :
    erow e l x y m = x.a * erow e l (unit 0) y m + x.b * erow e l (unit 1) y m + x.c * erow e l (unit 2) y m +
      x.d * erow e l (unit 3) y m := by
  rcases l with _ | _ | l <;>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [erow, eX, eC, eA, eB, eB0, eB1, eW, eav, trs, ll, ms, pick, dgn, madd, msub, V4.get, unit, mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero] <;> ring

theorem erow_bil (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) :
    erow e l x y m = ∑ a : Fin 4, ∑ b : Fin 4, x.get a * y.get b * erow e l (unit a) (unit b) m := by
  have h : ∀ a, erow e l (unit a) y m = y.a * erow e l (unit a) (unit 0) m + y.b * erow e l (unit a) (unit 1) m +
      y.c * erow e l (unit a) (unit 2) m + y.d * erow e l (unit a) (unit 3) m := by
    intro a
    rw [erow_symm, erow_lin, erow_symm e l (unit 0), erow_symm e l (unit 1), erow_symm e l (unit 2),
      erow_symm e l (unit 3)]
  rw [erow_lin, h, h, h, h]
  simp only [Fin.sum_univ_four, V4.get, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

set_option maxHeartbeats 4000000 in
theorem drow_symm (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) : drow e l x y m = drow e l y x m := by
  rcases l with _ | _ | l <;>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [drow, dX, dC, eB, eB0, eB1, eav, trs, ll, ms, pick, dgn, madd, msub] <;> ring

set_option maxHeartbeats 4000000 in
theorem drow_lin (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) :
    drow e l x y m = x.a * drow e l (unit 0) y m + x.b * drow e l (unit 1) y m + x.c * drow e l (unit 2) y m +
      x.d * drow e l (unit 3) y m := by
  rcases l with _ | _ | l <;>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [drow, dX, dC, eB, eB0, eB1, eav, trs, ll, ms, pick, dgn, madd, msub, unit, mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero] <;> ring

theorem drow_bil (e : ℝ) (l : Nat) (x y : V4 ℝ) (m : Nat) :
    drow e l x y m = ∑ a : Fin 4, ∑ b : Fin 4, x.get a * y.get b * drow e l (unit a) (unit b) m := by
  have h : ∀ a, drow e l (unit a) y m = y.a * drow e l (unit a) (unit 0) m + y.b * drow e l (unit a) (unit 1) m +
      y.c * drow e l (unit a) (unit 2) m + y.d * drow e l (unit a) (unit 3) m := by
    intro a
    rw [drow_symm, drow_lin, drow_symm e l (unit 0), drow_symm e l (unit 1), drow_symm e l (unit 2),
      drow_symm e l (unit 3)]
  rw [drow_lin, h, h, h, h]
  simp only [Fin.sum_univ_four, V4.get, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

end ThreeWell.Cert

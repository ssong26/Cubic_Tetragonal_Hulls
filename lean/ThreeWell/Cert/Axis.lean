import ThreeWell.Cert.Core
import ThreeWell.Lemma51
import ThreeWell.Limit

/-! The axes of a two-dimensional space of quaternions, and the exact degeneracy of (C3) at `t = 0`. -/

open Matrix

namespace ThreeWell

/-- imaginary part of `ū w` -/
def ax (u w : Q4) : Fin 3 → ℝ :=
  ![u 0 * w 1 - w 0 * u 1 - (u 2 * w 3 - u 3 * w 2), u 0 * w 2 - w 0 * u 2 - (u 3 * w 1 - u 1 * w 3),
    u 0 * w 3 - w 0 * u 3 - (u 1 * w 2 - u 2 * w 1)]
/-- imaginary part of `w ū` -/
def ax' (u w : Q4) : Fin 3 → ℝ :=
  ![u 0 * w 1 - w 0 * u 1 + (u 2 * w 3 - u 3 * w 2), u 0 * w 2 - w 0 * u 2 + (u 3 * w 1 - u 1 * w 3),
    u 0 * w 3 - w 0 * u 3 + (u 1 * w 2 - u 2 * w 1)]

theorem axis_id (u w : Q4) (α β : ℝ) :
    Pq (α • u + β • w) *ᵥ ax u w = nsq (α • u + β • w) • ax' u w := by
  ext a
  fin_cases a <;> simp [Pq, nsq, ax, ax', mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem ax_ne {u w : Q4} (h : ∃ m n : Fin 4, u m * w n - u n * w m ≠ 0) : 0 < ∑ a, ax u w a ^ 2 := by
  obtain ⟨m, n, h⟩ := h
  have e : (∑ a, ax u w a ^ 2) = (u 0 * w 1 - w 0 * u 1) ^ 2 + (u 0 * w 2 - w 0 * u 2) ^ 2 +
      (u 0 * w 3 - w 0 * u 3) ^ 2 + (u 2 * w 3 - u 3 * w 2) ^ 2 + (u 3 * w 1 - u 1 * w 3) ^ 2 +
      (u 1 * w 2 - u 2 * w 1) ^ 2 := by
    simp [ax, Fin.sum_univ_three]; ring
  rw [e]
  have h2 : 0 < (u m * w n - u n * w m) ^ 2 := by positivity
  have p1 := sq_nonneg (u 0 * w 1 - w 0 * u 1); have p2 := sq_nonneg (u 0 * w 2 - w 0 * u 2)
  have p3 := sq_nonneg (u 0 * w 3 - w 0 * u 3); have p4 := sq_nonneg (u 2 * w 3 - u 3 * w 2)
  have p5 := sq_nonneg (u 3 * w 1 - u 1 * w 3); have p6 := sq_nonneg (u 1 * w 2 - u 2 * w 1)
  fin_cases m <;> fin_cases n <;> simp at h2 <;> nlinarith

/-- a two-dimensional space of quaternions has a common pair `R n = n'` -/
theorem exists_axis {u w : Q4} (h : ∃ m n : Fin 4, u m * w n - u n * w m ≠ 0) :
    ∃ (c : ℝ) (n n' : Fin 3 → ℝ), c ≠ 0 ∧ (∀ a, n a = c * ax u w a) ∧ (∀ a, n' a = c * ax' u w a) ∧
      ∑ a, n a ^ 2 = 1 ∧ ∀ z ∈ Submodule.span ℝ {u, w}, z ≠ 0 → Rq z *ᵥ n = n' := by
  have h0 := ax_ne h
  set S := ∑ a, ax u w a ^ 2 with hS
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 h0
  refine ⟨(Real.sqrt S)⁻¹, (Real.sqrt S)⁻¹ • ax u w, (Real.sqrt S)⁻¹ • ax' u w, inv_ne_zero hs.ne',
    fun a => rfl, fun a => rfl, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← hS, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  · intro z hz hz0
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hz
    rw [mulVec_smul, Rq, smul_mulVec, axis_id, smul_smul _ (nsq _), inv_mul_cancel₀ (nsq_pos hz0).ne', one_smul]

theorem indep_li {u w : Q4} (h : ∃ m n : Fin 4, u m * w n - u n * w m ≠ 0) : LinearIndependent ℝ ![u, w] := by
  obtain ⟨m, n, h⟩ := h
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e1 := congrFun e m; have e2 := congrFun e n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
  constructor
  · refine (mul_eq_zero.1 (?_ : s * (u m * w n - u n * w m) = 0)).resolve_right h
    linear_combination w n * e1 - w m * e2
  · refine (mul_eq_zero.1 (?_ : t * (u m * w n - u n * w m) = 0)).resolve_right h
    linear_combination u m * e2 - u n * e1

namespace Cert

/-- the form `|z|² + c · P(z) e₁`, polarised -/
def hf (c : Fin 3 → ℝ) (x z : V4 ℝ) : ℝ :=
  ip x z + (c 0 * (pol x z).p01 + c 1 * (pol x z).p11 + c 2 * (pol x z).p21)

/-- `u e₂` -/
def ue (u : V4 ℝ) : V4 ℝ := ⟨-u.d, u.c, -u.b, u.a⟩

theorem hf_comb (c : Fin 3 → ℝ) (u : V4 ℝ) (X Y : ℝ) :
    hf c u u * hf c (comb X Y u (ue u)) (comb X Y u (ue u)) - hf c u (comb X Y u (ue u)) ^ 2 =
      Y ^ 2 * (hf c u u * hf c (ue u) (ue u) - hf c u (ue u) ^ 2) := by
  simp only [hf, pol, ip, comb, ue]; ring

theorem hf_ue (c : Fin 3 → ℝ) (u : V4 ℝ) (hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1)
    (h : c 0 * (pol u u).p02 + c 1 * (pol u u).p12 + c 2 * (pol u u).p22 = 0) :
    hf c u u * hf c (ue u) (ue u) - hf c u (ue u) ^ 2 = 0 := by
  have : hf c u u * hf c (ue u) (ue u) - hf c u (ue u) ^ 2 = (ip u u) ^ 2 * (1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) +
      (c 0 * (pol u u).p02 + c 1 * (pol u u).p12 + c 2 * (pol u u).p22) ^ 2 := by
    simp only [hf, pol, ip, ue]; ring
  rw [this, hc, h]; ring

/-- the plane of quaternions with `P(z) e₂ = |z|² n` is spanned by `u` and `u e₂` -/
theorem plane_eq {u w : V4 ℝ} {n : Fin 3 → ℝ} (hu : 0 < ip u u)
    (u0 : (pol u u).p02 = ip u u * n 0) (u1 : (pol u u).p12 = ip u u * n 1) (u2 : (pol u u).p22 = ip u u * n 2)
    (w0 : (pol u w).p02 = ip u w * n 0) (w1 : (pol u w).p12 = ip u w * n 1) (w2 : (pol u w).p22 = ip u w * n 2) :
    w = comb (ip u w / ip u u) (ip (ue u) w / ip u u) u (ue u) := by
  have o1 : ip (⟨-u.b, u.a, u.d, -u.c⟩ : V4 ℝ) w = 0 := by
    have : ip u u * (ip u u * ip (⟨-u.b, u.a, u.d, -u.c⟩ : V4 ℝ) w) = 0 := by
      have e : ip u u * ip (⟨-u.b, u.a, u.d, -u.c⟩ : V4 ℝ) w =
          -((pol u u).p01 * (pol u w).p02 + (pol u u).p11 * (pol u w).p12 + (pol u u).p21 * (pol u w).p22) := by
        simp only [pol, ip]; ring
      have f : (pol u u).p01 * (pol u u).p02 + (pol u u).p11 * (pol u u).p12 + (pol u u).p21 * (pol u u).p22 = 0 := by
        simp only [pol]; ring
      rw [e, w0, w1, w2]
      rw [u0, u1, u2] at f
      linear_combination (-ip u w) * f
    simpa [hu.ne'] using this
  have o2 : ip (⟨-u.c, -u.d, u.a, u.b⟩ : V4 ℝ) w = 0 := by
    have : ip u u * (ip u u * ip (⟨-u.c, -u.d, u.a, u.b⟩ : V4 ℝ) w) = 0 := by
      have e : ip u u * ip (⟨-u.c, -u.d, u.a, u.b⟩ : V4 ℝ) w =
          ((pol u u).p00 * (pol u w).p02 + (pol u u).p10 * (pol u w).p12 + (pol u u).p20 * (pol u w).p22) := by
        simp only [pol, ip]; ring
      have f : (pol u u).p00 * (pol u u).p02 + (pol u u).p10 * (pol u u).p12 + (pol u u).p20 * (pol u u).p22 = 0 := by
        simp only [pol]; ring
      rw [e, w0, w1, w2]
      rw [u0, u1, u2] at f
      linear_combination (ip u w) * f
    simpa [hu.ne'] using this
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨a', b', c', d'⟩ := w
  have hu' := hu.ne'
  simp only [ip, comb, ue, V4.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hu']
  · linear_combination (-b) * o1 - c * o2
  · linear_combination a * o1 - d * o2
  · linear_combination d * o1 + a * o2
  · linear_combination (-c) * o1 + b * o2

theorem hf_det {c n : Fin 3 → ℝ} {u w : V4 ℝ} (hu : 0 < ip u u) (hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1)
    (hn : c 0 * n 0 + c 1 * n 1 + c 2 * n 2 = 0)
    (u0 : (pol u u).p02 = ip u u * n 0) (u1 : (pol u u).p12 = ip u u * n 1) (u2 : (pol u u).p22 = ip u u * n 2)
    (w0 : (pol u w).p02 = ip u w * n 0) (w1 : (pol u w).p12 = ip u w * n 1) (w2 : (pol u w).p22 = ip u w * n 2) :
    hf c u u * hf c w w - hf c u w ^ 2 = 0 := by
  rw [plane_eq hu u0 u1 u2 w0 w1 w2, hf_comb, hf_ue c u hc (by rw [u0, u1, u2]; linear_combination ip u u * hn),
    mul_zero]

theorem comb11 (u w : V4 ℝ) : ip (comb 1 1 u w) (comb 1 1 u w) = ip u u + 2 * ip u w + ip w w := by
  simp only [ip, comb]; ring

/-- the separation form degenerates on `L_k` at `t = 0`; wells `i = 1`, `j = 0`, `k = 2` -/
theorem sep_zero {p q : Nat → ℝ} (hq : q 0 = 0) {y u w : V4 ℝ} (hy : toQ y ≠ 0) (hi : Indep u w) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hz : ∀ z ∈ Submodule.span ℝ {toQ u, toQ w}, z ≠ 0 → ∀ a, Rq z a 2 = σ * Rq (toQ y) a 1) :
    sep p q 0 1 2 y u u * sep p q 0 1 2 y w w - sep p q 0 1 2 y u w * sep p q 0 1 2 y u w = 0 := by
  have li := indep_li hi
  rw [LinearIndependent.pair_iff] at li
  obtain ⟨o1, -, -⟩ := mem_SO (Rq_mem hy)
  set A := Rq (toQ y) with hA
  let c : Fin 3 → ℝ := fun a => σ * A a 2
  let n : Fin 3 → ℝ := fun a => σ * A a 1
  have nz : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → toQ (comb α β u w) ≠ 0 := by
    intro α β h e
    rw [toQ_comb] at e
    have := li α β e
    rcases h with h | h
    exacts [h this.1, h this.2]
  have mem : ∀ α β : ℝ, toQ (comb α β u w) ∈ Submodule.span ℝ {toQ u, toQ w} := fun α β => by
    rw [toQ_comb]; exact Submodule.mem_span_pair.2 ⟨α, β, rfl⟩
  have key : ∀ z : V4 ℝ, toQ z ≠ 0 → toQ z ∈ Submodule.span ℝ {toQ u, toQ w} →
      ((pol z z).p02 = ip z z * n 0 ∧ (pol z z).p12 = ip z z * n 1 ∧ (pol z z).p22 = ip z z * n 2) ∧
      sep p q 0 1 2 y z z = nsq (toQ y) * ((∑ a, (![p 0, p 1, p 2]) a * A a 1) * (q 1 + σ * q 2)) * hf c z z := by
    intro z z0 zm
    have e : ∀ a b, toM (pol z z) a b = nsq (toQ z) * Rq (toQ z) a b := by
      intro a b; rw [toM_pol, Pq_eq z0]; rfl
    have h2 := hz _ zm z0
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · have := e 0 2; rw [h2] at this; rw [ip_self]; exact this
      · have := e 1 2; rw [h2] at this; rw [ip_self]; exact this
      · have := e 2 2; rw [h2] at this; rw [ip_self]; exact this
    · have l := lemma52 (Rq_mem hy) (Rq_mem z0) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) hσ h2
        ![p 0, p 1, p 2] ![q 0, q 1, q 2] hq
      have s := sep_eq p q 0 1 2 y z hy z0
      have e0 : (pol z z).p01 = nsq (toQ z) * Rq (toQ z) 0 1 := e 0 1
      have e1 : (pol z z).p11 = nsq (toQ z) * Rq (toQ z) 1 1 := e 1 1
      have e2 : (pol z z).p21 = nsq (toQ z) * Rq (toQ z) 2 1 := e 2 1
      refine s.trans ?_
      rw [l, hf, e0, e1, e2, ip_self]
      simp only [Fin.sum_univ_three, c]
      simp
      ring
  have cu : comb 1 0 u w = u := by simp [comb]
  have cw : comb 0 1 u w = w := by simp [comb]
  have ku := key u (by simpa [cu] using nz 1 0 (by simp)) (by simpa [cu] using mem 1 0)
  have kw := key w (by simpa [cw] using nz 0 1 (by simp)) (by simpa [cw] using mem 0 1)
  have ks := key (comb 1 1 u w) (nz 1 1 (by simp)) (mem 1 1)
  obtain ⟨⟨a0, a1, a2⟩, a3⟩ := ku
  obtain ⟨⟨b0, b1, b2⟩, b3⟩ := kw
  obtain ⟨⟨d0, d1, d2⟩, d3⟩ := ks
  set C0 := nsq (toQ y) * ((∑ a, (![p 0, p 1, p 2]) a * A a 1) * (q 1 + σ * q 2))
  have hu : 0 < ip u u := by rw [ip_self]; exact nsq_pos (by simpa [cu] using nz 1 0 (by simp))
  rw [comb11] at d0 d1 d2
  have m0 : (pol u w).p02 = ip u w * n 0 := by
    simp only [pol, comb] at a0 b0 d0 ⊢; linear_combination (d0 - a0 - b0) / 2
  have m1 : (pol u w).p12 = ip u w * n 1 := by
    simp only [pol, comb] at a1 b1 d1 ⊢; linear_combination (d1 - a1 - b1) / 2
  have m2 : (pol u w).p22 = ip u w * n 2 := by
    simp only [pol, comb] at a2 b2 d2 ⊢; linear_combination (d2 - a2 - b2) / 2
  have m3 : sep p q 0 1 2 y u w = C0 * hf c u w := by
    rw [sep_comb, a3, b3] at d3
    have : hf c (comb 1 1 u w) (comb 1 1 u w) = hf c u u + 2 * hf c u w + hf c w w := by
      simp only [hf, pol, ip, comb]; ring
    rw [this] at d3
    linarith
  have o : ∀ a b : Fin 3, A 0 a * A 0 b + A 1 a * A 1 b + A 2 a * A 2 b = (1 : M3) a b := by
    intro a b; rw [← o1]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have o22 := o 2 2; have o21 := o 2 1
  simp at o22 o21
  have hd := hf_det (c := c) (n := n) hu (by simp only [c]; linear_combination σ ^ 2 * o22 + hσ)
    (by simp only [c, n]; linear_combination σ ^ 2 * o21) a0 a1 a2 m0 m1 m2
  rw [a3, b3, m3]
  linear_combination C0 ^ 2 * hd

end Cert
end ThreeWell

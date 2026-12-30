import ThreeWell.Cert.Pair
import ThreeWell.Cert.Axis

/-! (C3) near `t = ∞`, written with `s = 1/t`; the wells are `i = 2`, `j = 0`, `k = 1`. Polynomial functions, their
geometric meaning and their exact zeros at `s = 0`. -/

open Matrix

namespace ThreeWell.Cert

section

structure V3 (R : Type) where
  x : R
  y : R
  z : R

section
variable {R : Type} [Add R] [Sub R] [Mul R]
def d3 (a b : V3 R) : R := a.x * b.x + a.y * b.y + a.z * b.z
def x3 (a b : V3 R) : V3 R := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def ax3 (a : V3 R) (s : R) (b : V3 R) : V3 R := ⟨a.x + s * b.x, a.y + s * b.y, a.z + s * b.z⟩
def c0 (P : M33 R) : V3 R := ⟨P.p00, P.p10, P.p20⟩
def c1 (P : M33 R) : V3 R := ⟨P.p01, P.p11, P.p21⟩
def c2 (P : M33 R) : V3 R := ⟨P.p02, P.p12, P.p22⟩

/-- `(1/s) N m p · cof (A C₂ - Y C₀) q`, with `N A = PA`, `m Y = P`, `p = PA e₂ + s b` -/
def gJ0 (s : R) (q b p : V3 R) (PA : M33 R) (N : R) (P : M33 R) (m : R) : R :=
  q.x * (m * d3 p (c0 PA) + N * (s * d3 p (c0 P)) - s * d3 p (x3 (c1 PA) (c2 P)) + d3 p (x3 (c2 PA) (c1 P))) +
  q.y * (m * d3 p (c1 PA) + N * d3 p (c1 P) - d3 b (x3 (c2 PA) (c0 P)) + s * d3 p (x3 (c0 PA) (c2 P))) +
  q.z * (m * (s * d3 p (c2 PA)) + N * d3 p (c2 P) - s * d3 p (x3 (c0 PA) (c1 P)) + d3 p (x3 (c1 PA) (c0 P)))
/-- the same for `cof (A C₂ - Y C₁)` -/
def gK0 (s : R) (q b p : V3 R) (PA : M33 R) (N : R) (P : M33 R) (m : R) : R :=
  q.x * (m * d3 p (c0 PA) + N * d3 p (c0 P) - s * d3 p (x3 (c1 PA) (c2 P)) + d3 b (x3 (c2 PA) (c1 P))) +
  q.y * (m * d3 p (c1 PA) + N * (s * d3 p (c1 P)) - d3 p (x3 (c2 PA) (c0 P)) + s * d3 p (x3 (c0 PA) (c2 P))) +
  q.z * (m * (s * d3 p (c2 PA)) + N * d3 p (c2 P) - d3 p (x3 (c0 PA) (c1 P)) + s * d3 p (x3 (c1 PA) (c0 P)))
def gJ (s : R) (q b : V3 R) (y x z : V4 R) : R :=
  gJ0 s q b (ax3 (c2 (pol y y)) s b) (pol y y) (ip y y) (pol x z) (ip x z)
def gK (s : R) (q b : V3 R) (y x z : V4 R) : R :=
  gK0 s q b (ax3 (c2 (pol y y)) s b) (pol y y) (ip y y) (pol x z) (ip x z)
end

namespace Par
variable {S Tp : Type} [Add S] [Sub S] [Mul S] [Zero S] [One S] [Add Tp] [Sub Tp] [Mul Tp] [Zero Tp] [One Tp]
  {ρ : S → Tp → Prop}

structure R3 (ρ : S → Tp → Prop) (x : V3 S) (X : V3 Tp) : Prop where
  px : ρ x.x X.x
  py : ρ x.y X.y
  pz : ρ x.z X.z

variable (H : Rl ρ)
include H

theorem d3_mem {a b : V3 S} {A B : V3 Tp} (ha : R3 ρ a A) (hb : R3 ρ b B) : ρ (d3 a b) (d3 A B) :=
  H.add (H.add (H.mul ha.px hb.px) (H.mul ha.py hb.py)) (H.mul ha.pz hb.pz)
theorem x3_mem {a b : V3 S} {A B : V3 Tp} (ha : R3 ρ a A) (hb : R3 ρ b B) : R3 ρ (x3 a b) (x3 A B) :=
  ⟨H.sub (H.mul ha.py hb.pz) (H.mul ha.pz hb.py), H.sub (H.mul ha.pz hb.px) (H.mul ha.px hb.pz),
    H.sub (H.mul ha.px hb.py) (H.mul ha.py hb.px)⟩
theorem ax3_mem {a b : V3 S} {A B : V3 Tp} {s : S} {s' : Tp} (hs : ρ s s') (ha : R3 ρ a A) (hb : R3 ρ b B) :
    R3 ρ (ax3 a s b) (ax3 A s' B) :=
  ⟨H.add ha.px (H.mul hs hb.px), H.add ha.py (H.mul hs hb.py), H.add ha.pz (H.mul hs hb.pz)⟩
omit H in
theorem c0_mem {P : M33 S} {P' : M33 Tp} (h : RM ρ P P') : R3 ρ (c0 P) (c0 P') := ⟨h.p00, h.p10, h.p20⟩
omit H in
theorem c1_mem {P : M33 S} {P' : M33 Tp} (h : RM ρ P P') : R3 ρ (c1 P) (c1 P') := ⟨h.p01, h.p11, h.p21⟩
omit H in
theorem c2_mem {P : M33 S} {P' : M33 Tp} (h : RM ρ P P') : R3 ρ (c2 P) (c2 P') := ⟨h.p02, h.p12, h.p22⟩

theorem gJ_mem {s : S} {s' : Tp} (hs : ρ s s') {q b : V3 S} {q' b' : V3 Tp} (hq : R3 ρ q q') (hb : R3 ρ b b')
    {y x z : V4 S} {y' x' z' : V4 Tp} (hy : RV ρ y y') (hx : RV ρ x x') (hz : RV ρ z z') :
    ρ (gJ s q b y x z) (gJ s' q' b' y' x' z') := by
  have hA := pol_mem H hy hy
  have hN := ip_mem H hy hy
  have hP := pol_mem H hx hz
  have hm := ip_mem H hx hz
  have hp := ax3_mem H hs (c2_mem hA) hb
  have dA0 := d3_mem H hp (c0_mem hA); have dA1 := d3_mem H hp (c1_mem hA); have dA2 := d3_mem H hp (c2_mem hA)
  have dP0 := d3_mem H hp (c0_mem hP); have dP1 := d3_mem H hp (c1_mem hP); have dP2 := d3_mem H hp (c2_mem hP)
  have e1 := d3_mem H hp (x3_mem H (c1_mem hA) (c2_mem hP)); have e2 := d3_mem H hp (x3_mem H (c2_mem hA) (c1_mem hP))
  have e3 := d3_mem H hb (x3_mem H (c2_mem hA) (c0_mem hP)); have e4 := d3_mem H hp (x3_mem H (c0_mem hA) (c2_mem hP))
  have e5 := d3_mem H hp (x3_mem H (c0_mem hA) (c1_mem hP)); have e6 := d3_mem H hp (x3_mem H (c1_mem hA) (c0_mem hP))
  exact H.add (H.add
    (H.mul hq.px (H.add (H.sub (H.add (H.mul hm dA0) (H.mul hN (H.mul hs dP0))) (H.mul hs e1)) e2))
    (H.mul hq.py (H.add (H.sub (H.add (H.mul hm dA1) (H.mul hN dP1)) e3) (H.mul hs e4))))
    (H.mul hq.pz (H.add (H.sub (H.add (H.mul hm (H.mul hs dA2)) (H.mul hN dP2)) (H.mul hs e5)) e6))

theorem gK_mem {s : S} {s' : Tp} (hs : ρ s s') {q b : V3 S} {q' b' : V3 Tp} (hq : R3 ρ q q') (hb : R3 ρ b b')
    {y x z : V4 S} {y' x' z' : V4 Tp} (hy : RV ρ y y') (hx : RV ρ x x') (hz : RV ρ z z') :
    ρ (gK s q b y x z) (gK s' q' b' y' x' z') := by
  have hA := pol_mem H hy hy
  have hN := ip_mem H hy hy
  have hP := pol_mem H hx hz
  have hm := ip_mem H hx hz
  have hp := ax3_mem H hs (c2_mem hA) hb
  have dA0 := d3_mem H hp (c0_mem hA); have dA1 := d3_mem H hp (c1_mem hA); have dA2 := d3_mem H hp (c2_mem hA)
  have dP0 := d3_mem H hp (c0_mem hP); have dP1 := d3_mem H hp (c1_mem hP); have dP2 := d3_mem H hp (c2_mem hP)
  have e1 := d3_mem H hp (x3_mem H (c1_mem hA) (c2_mem hP)); have e2 := d3_mem H hb (x3_mem H (c2_mem hA) (c1_mem hP))
  have e3 := d3_mem H hp (x3_mem H (c2_mem hA) (c0_mem hP)); have e4 := d3_mem H hp (x3_mem H (c0_mem hA) (c2_mem hP))
  have e5 := d3_mem H hp (x3_mem H (c0_mem hA) (c1_mem hP)); have e6 := d3_mem H hp (x3_mem H (c1_mem hA) (c0_mem hP))
  exact H.add (H.add
    (H.mul hq.px (H.add (H.sub (H.add (H.mul hm dA0) (H.mul hN dP0)) (H.mul hs e1)) e2))
    (H.mul hq.py (H.add (H.sub (H.add (H.mul hm dA1) (H.mul hN (H.mul hs dP1))) e3) (H.mul hs e4))))
    (H.mul hq.pz (H.add (H.sub (H.add (H.mul hm (H.mul hs dA2)) (H.mul hN dP2)) e5) (H.mul hs e6)))
end Par

/-! ### Real identities -/

theorem gJ_comb (s : ℝ) (q b : V3 ℝ) (y u w : V4 ℝ) (α β : ℝ) :
    gJ s q b y (comb α β u w) (comb α β u w) =
      α ^ 2 * gJ s q b y u u + 2 * α * β * gJ s q b y u w + β ^ 2 * gJ s q b y w w := by
  simp only [gJ]
  generalize pol y y = PA; generalize ip y y = N; generalize ax3 (c2 PA) s b = p
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := PA
  obtain ⟨p1, p2, p3⟩ := p
  simp only [gJ0, d3, x3, c0, c1, c2]
  generalize e1 : p1 * a1 + p2 * a4 + p3 * a7 = k1; generalize e2 : p1 * a2 + p2 * a5 + p3 * a8 = k2
  generalize e3 : p1 * a3 + p2 * a6 + p3 * a9 = k3
  simp only [pol, ip, comb]; ring

theorem gK_comb (s : ℝ) (q b : V3 ℝ) (y u w : V4 ℝ) (α β : ℝ) :
    gK s q b y (comb α β u w) (comb α β u w) =
      α ^ 2 * gK s q b y u u + 2 * α * β * gK s q b y u w + β ^ 2 * gK s q b y w w := by
  simp only [gK]
  generalize pol y y = PA; generalize ip y y = N; generalize ax3 (c2 PA) s b = p
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := PA
  obtain ⟨p1, p2, p3⟩ := p
  simp only [gK0, d3, x3, c0, c1, c2]
  generalize e1 : p1 * a1 + p2 * a4 + p3 * a7 = k1; generalize e2 : p1 * a2 + p2 * a5 + p3 * a8 = k2
  generalize e3 : p1 * a3 + p2 * a6 + p3 * a9 = k3
  simp only [pol, ip, comb]; ring

/-- the components as a function on the natural numbers -/
def v3 (b : V3 ℝ) : Nat → ℝ
  | 0 => b.x | 1 => b.y | _ => b.z

theorem con_cof_J (s : ℝ) (q p : V3 ℝ) (A Y : M33 ℝ) :
    con (v3 p) (v3 q) (cofM (msub (scC 2 s A) (scC 0 s Y))) =
      q.x * (s * d3 p (c0 (cofM A)) + s * (s * d3 p (c0 (cofM Y))) - s * (s * d3 p (x3 (c1 A) (c2 Y))) + s * d3 p (x3 (c2 A) (c1 Y))) +
      q.y * (s * d3 p (c1 (cofM A)) + s * d3 p (c1 (cofM Y)) - d3 p (x3 (c2 A) (c0 Y)) + s * (s * d3 p (x3 (c0 A) (c2 Y)))) +
      q.z * (s * (s * d3 p (c2 (cofM A))) + s * d3 p (c2 (cofM Y)) - s * (s * d3 p (x3 (c0 A) (c1 Y))) + s * d3 p (x3 (c1 A) (c0 Y))) := by
  simp only [con, v3, cofM, msub, scC, d3, x3, c0, c1, c2]
  have h : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' → a + b + c = a' + b' + c' := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  ring

theorem con_cof_K (s : ℝ) (q p : V3 ℝ) (A Y : M33 ℝ) :
    con (v3 p) (v3 q) (cofM (msub (scC 2 s A) (scC 1 s Y))) =
      q.x * (s * d3 p (c0 (cofM A)) + s * d3 p (c0 (cofM Y)) - s * (s * d3 p (x3 (c1 A) (c2 Y))) + d3 p (x3 (c2 A) (c1 Y))) +
      q.y * (s * d3 p (c1 (cofM A)) + s * (s * d3 p (c1 (cofM Y))) - s * d3 p (x3 (c2 A) (c0 Y)) + s * (s * d3 p (x3 (c0 A) (c2 Y)))) +
      q.z * (s * (s * d3 p (c2 (cofM A))) + s * d3 p (c2 (cofM Y)) - s * d3 p (x3 (c0 A) (c1 Y)) + s * (s * d3 p (x3 (c1 A) (c0 Y)))) := by
  simp only [con, v3, cofM, msub, scC, d3, x3, c0, c1, c2]
  ring

theorem gJ_id (s N m : ℝ) (q b : V3 ℝ) {A Y : M33 ℝ} (hA : cofM A = A) (hY : cofM Y = Y) :
    s * gJ0 s q b (ax3 (c2 (smulM N A)) s b) (smulM N A) N (smulM m Y) m =
      N * m * con (v3 (ax3 (c2 (smulM N A)) s b)) (v3 q) (cofM (msub (scC 2 s A) (scC 0 s Y))) := by
  rw [con_cof_J, hA, hY]
  have e : d3 (ax3 (c2 (smulM N A)) s b) (x3 (c2 A) (c0 Y)) = s * d3 b (x3 (c2 A) (c0 Y)) := by
    simp only [d3, x3, ax3, c0, c2, smulM]; ring
  rw [e]
  generalize ax3 (c2 (smulM N A)) s b = p
  simp only [gJ0, d3, x3, c0, c1, c2, smulM]; ring

theorem gK_id (s N m : ℝ) (q b : V3 ℝ) {A Y : M33 ℝ} (hA : cofM A = A) (hY : cofM Y = Y) :
    s * gK0 s q b (ax3 (c2 (smulM N A)) s b) (smulM N A) N (smulM m Y) m =
      N * m * con (v3 (ax3 (c2 (smulM N A)) s b)) (v3 q) (cofM (msub (scC 2 s A) (scC 1 s Y))) := by
  rw [con_cof_K, hA, hY]
  have e : d3 (ax3 (c2 (smulM N A)) s b) (x3 (c2 A) (c1 Y)) = s * d3 b (x3 (c2 A) (c1 Y)) := by
    simp only [d3, x3, ax3, c1, c2, smulM]; ring
  rw [e]
  generalize ax3 (c2 (smulM N A)) s b = p
  simp only [gK0, d3, x3, c0, c1, c2, smulM]; ring

/-! ### The values at `s = 0` -/

/-- value at `s = 0` on the circle of `L_k`: `Y e₁ = σ A e₂` -/
theorem gK_zero {q b : V3 ℝ} {N m σ : ℝ} {A Y : M33 ℝ}
    (a1 : d3 (c0 A) (c2 A) = 0) (a2 : d3 (c1 A) (c2 A) = 0) (y1 : d3 (c0 Y) (c1 Y) = 0) (y2 : d3 (c2 Y) (c1 Y) = 0)
    (hσ : σ ^ 2 = 1) (h : c1 Y = ⟨σ * (c2 A).x, σ * (c2 A).y, σ * (c2 A).z⟩) :
    gK0 0 q b (ax3 (c2 (smulM N A)) 0 b) (smulM N A) N (smulM m Y) m = 0 := by
  obtain ⟨A00, A01, A02, A10, A11, A12, A20, A21, A22⟩ := A
  obtain ⟨Y00, Y01, Y02, Y10, Y11, Y12, Y20, Y21, Y22⟩ := Y
  simp only [c0, c1, c2, V3.mk.injEq, d3] at *
  obtain ⟨rfl, rfl, rfl⟩ := h
  have z1 : Y00 * A02 + Y10 * A12 + Y20 * A22 = 0 := by linear_combination σ * y1 - (Y00 * A02 + Y10 * A12 + Y20 * A22) * hσ
  have z2 : Y02 * A02 + Y12 * A12 + Y22 * A22 = 0 := by linear_combination σ * y2 - (Y02 * A02 + Y12 * A12 + Y22 * A22) * hσ
  simp only [gK0, d3, x3, ax3, c0, c1, c2, smulM]
  linear_combination (q.x * m * N ^ 2) * a1 + (q.x * m * N ^ 2) * z1 + (q.y * m * N ^ 2) * a2 + (q.z * m * N ^ 2) * z2

theorem frame {a e y0 y1 y2 n' : V3 ℝ} {n1 n2 : ℝ} (hq : y0 = x3 y1 y2) (a3 : d3 a a = 1) (a1 : d3 e a = 0)
    (h1 : d3 y1 y2 = 0) (h2 : d3 y1 y1 = 1) (h3 : d3 y2 y2 = 1) (hn : n1 ^ 2 + n2 ^ 2 = 1)
    (h : n' = ⟨n1 * y1.x + n2 * y2.x, n1 * y1.y + n2 * y2.y, n1 * y1.z + n2 * y2.z⟩) (ho : d3 n' a = 0) (b : V3 ℝ) :
    d3 a y1 = n2 * d3 y0 (x3 a n') ∧ d3 a y2 = - n1 * d3 y0 (x3 a n') ∧
      d3 b (x3 a y0) = - d3 y0 (x3 a n') * d3 b n' ∧ d3 e y0 = d3 y0 (x3 a n') * d3 e (x3 a n') ∧ d3 n' y0 = 0 := by
  have n0 : d3 n' y0 = 0 := by rw [hq, h]; simp only [d3, x3]; ring
  have nn : d3 n' n' = 1 := by
    have : d3 n' n' = n1 ^ 2 * d3 y1 y1 + 2 * n1 * n2 * d3 y1 y2 + n2 ^ 2 * d3 y2 y2 := by
      rw [h]; simp only [d3]; ring
    rw [this, h1, h2, h3]; linarith
  have ps : d3 y0 (x3 a n') = n2 * d3 a y1 - n1 * d3 a y2 := by
    have : d3 y0 (x3 a n') = n2 * (d3 a y1 * d3 y2 y2 - d3 a y2 * d3 y1 y2) - n1 * (d3 a y2 * d3 y1 y1 - d3 a y1 * d3 y1 y2) := by
      rw [hq, h]; simp only [d3, x3]; ring
    rw [this, h1, h2, h3]; ring
  have oo : n1 * d3 a y1 + n2 * d3 a y2 = 0 := by rw [← ho, h]; simp only [d3]; ring
  have key : ∀ b : V3 ℝ, d3 b (x3 a y0) = - d3 y0 (x3 a n') * d3 b n' := by
    intro b
    have : d3 b (x3 a y0) * d3 n' n' = - d3 y0 (x3 a n') * d3 b n' -
        (d3 n' y0 * d3 b (x3 n' a) - d3 n' a * d3 b (x3 n' y0)) := by simp only [d3, x3]; ring
    rw [nn, n0, ho] at this; linarith
  refine ⟨?_, ?_, key b, ?_, n0⟩
  · rw [ps]; linear_combination (-d3 a y1) * hn + n1 * oo
  · rw [ps]; linear_combination (-d3 a y2) * hn + n2 * oo
  · have k := key (x3 e a)
    have k1 : d3 (x3 e a) (x3 a y0) = d3 e a * d3 a y0 - d3 e y0 * d3 a a := by simp only [d3, x3]; ring
    have k2 : d3 (x3 e a) n' = d3 e (x3 a n') := by simp only [d3, x3]; ring
    rw [k1, k2, a1, a3] at k; linarith

/-- value at `s = 0` on the circle of `L_j`: `Y n = n'` with `n₀ = 0` and `n' ⟂ A e₂` -/
theorem gJ_zero {q b n' : V3 ℝ} {N m n1 n2 : ℝ} {A Y : M33 ℝ} (hA : cofM A = A) (hY : cofM Y = Y)
    (a1 : d3 (c0 A) (c2 A) = 0) (a2 : d3 (c1 A) (c2 A) = 0) (a3 : d3 (c2 A) (c2 A) = 1)
    (y1 : d3 (c1 Y) (c2 Y) = 0) (y2 : d3 (c1 Y) (c1 Y) = 1) (y3 : d3 (c2 Y) (c2 Y) = 1)
    (hn : n1 ^ 2 + n2 ^ 2 = 1) (h : n' = ⟨n1 * (c1 Y).x + n2 * (c2 Y).x, n1 * (c1 Y).y + n2 * (c2 Y).y, n1 * (c1 Y).z + n2 * (c2 Y).z⟩)
    (ho : d3 n' (c2 A) = 0) :
    gJ0 0 q b (ax3 (c2 (smulM N A)) 0 b) (smulM N A) N (smulM m Y) m =
      N * (N * (q.y * n2 - q.z * n1 - q.z * d3 (c0 A) (x3 (c2 A) n')) + q.y * d3 b n') *
        (m * d3 (c0 Y) (x3 (c2 A) n')) := by
  have hq : c0 Y = x3 (c1 Y) (c2 Y) := by
    have e : c0 (cofM Y) = x3 (c1 Y) (c2 Y) := by simp only [c0, c1, c2, x3, cofM, V3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    rw [← e, hY]
  obtain ⟨f1, f2, f3, f4, f5⟩ := frame (a := c2 A) (e := c0 A) hq a3 a1 y1 y2 y3 hn h ho b
  have e0 : gJ0 0 q b (ax3 (c2 (smulM N A)) 0 b) (smulM N A) N (smulM m Y) m =
      N * m * (q.x * N * d3 (c0 A) (c2 A) + q.y * (N * d3 (c1 A) (c2 A) + N * d3 (c2 A) (c1 Y) - d3 b (x3 (c2 A) (c0 Y))) +
        q.z * (N * d3 (c2 A) (c2 Y) + N * d3 (c2 A) (x3 (c1 A) (c0 Y)))) := by
    simp only [gJ0, d3, x3, ax3, c0, c1, c2, smulM]; ring
  have e1 : d3 (c2 A) (x3 (c1 A) (c0 Y)) = - d3 (c0 A) (c0 Y) := by
    have e : c0 (cofM A) = x3 (c1 A) (c2 A) := by simp only [c0, c1, c2, x3, cofM, V3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    rw [hA] at e
    rw [e]; simp only [d3, x3]; ring
  rw [e0, e1, a1, a2, f1, f2, f3, f4]; ring

end

section

/-- the rotation of a quaternion as a record -/
noncomputable def rr (y : V4 ℝ) : M33 ℝ := ofM (Rq (toQ y))

theorem rr_cof {y : V4 ℝ} (hy : toQ y ≠ 0) : cofM (rr y) = rr y := by
  apply toM_inj; rw [toM_cofM, rr, toM_ofM, cof_rot (Rq_mem hy)]

theorem pol_rr {y : V4 ℝ} (hy : toQ y ≠ 0) : pol y y = smulM (nsq (toQ y)) (rr y) := by
  apply toM_inj; rw [toM_pol, toM_smulM, rr, toM_ofM, Pq_eq hy]

theorem rr_orth {y : V4 ℝ} (hy : toQ y ≠ 0) : d3 (c0 (rr y)) (c0 (rr y)) = 1 ∧ d3 (c1 (rr y)) (c1 (rr y)) = 1 ∧
    d3 (c2 (rr y)) (c2 (rr y)) = 1 ∧ d3 (c0 (rr y)) (c1 (rr y)) = 0 ∧ d3 (c0 (rr y)) (c2 (rr y)) = 0 ∧
    d3 (c1 (rr y)) (c2 (rr y)) = 0 := by
  obtain ⟨o1, -, -⟩ := mem_SO (Rq_mem hy)
  have o : ∀ a b : Fin 3, Rq (toQ y) 0 a * Rq (toQ y) 0 b + Rq (toQ y) 1 a * Rq (toQ y) 1 b +
      Rq (toQ y) 2 a * Rq (toQ y) 2 b = (1 : M3) a b := by
    intro a b; rw [← o1]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 := o 0 0; have h2 := o 1 1; have h3 := o 2 2; have h4 := o 0 1; have h5 := o 0 2; have h6 := o 1 2
  simp at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def vec (b : V3 ℝ) : Fin 3 → ℝ := ![b.x, b.y, b.z]

theorem con_mean (p q : V3 ℝ) (s : ℝ) {y x : V4 ℝ} (i l : Fin 3) :
    con (v3 p) (v3 q) (cofM (msub (scC i s (rr y)) (scC l s (rr x)))) =
      vec p ⬝ᵥ (cof (Rq (toQ y) * cof (U s i) - Rq (toQ x) * cof (U s l)) *ᵥ vec q) := by
  have : Rq (toQ y) * cof (U s i) - Rq (toQ x) * cof (U s l) = toM (msub (scC i s (rr y)) (scC l s (rr x))) := by
    have e : ∀ A B : M33 ℝ, toM (msub A B) = toM A - toM B := by
      intro A B; ext i j; fin_cases i <;> fin_cases j <;> simp [toM, msub]
    rw [e, toM_scC, toM_scC, rr, rr, toM_ofM, toM_ofM]
  rw [this, ← toM_cofM]
  simp [con, v3, vec, toM, dotProduct, mulVec, Fin.sum_univ_three]
  ring

/-- the vector `p` -/
def pv (s : ℝ) (b : V3 ℝ) (y : V4 ℝ) : V3 ℝ := ax3 (c2 (pol y y)) s b

theorem gJ_eq (s : ℝ) (q b : V3 ℝ) {y x : V4 ℝ} (hy : toQ y ≠ 0) (hx : toQ x ≠ 0) :
    s * gJ s q b y x x = nsq (toQ y) * nsq (toQ x) *
      (vec (pv s b y) ⬝ᵥ (cof (Rq (toQ y) * cof (U s 2) - Rq (toQ x) * cof (U s 0)) *ᵥ vec q)) := by
  rw [← con_mean, gJ, pv, pol_rr hy, pol_rr hx, ip_self, ip_self]
  exact gJ_id s _ _ q b (rr_cof hy) (rr_cof hx)

theorem gK_eq (s : ℝ) (q b : V3 ℝ) {y x : V4 ℝ} (hy : toQ y ≠ 0) (hx : toQ x ≠ 0) :
    s * gK s q b y x x = nsq (toQ y) * nsq (toQ x) *
      (vec (pv s b y) ⬝ᵥ (cof (Rq (toQ y) * cof (U s 2) - Rq (toQ x) * cof (U s 1)) *ᵥ vec q)) := by
  rw [← con_mean, gK, pv, pol_rr hy, pol_rr hx, ip_self, ip_self]
  exact gK_id s _ _ q b (rr_cof hy) (rr_cof hx)

/-- three vectors of the plane are enough for the bilinear form -/
theorem plane3 {u w : V4 ℝ} (hi : Indep u w) :
    (toQ u ≠ 0 ∧ toQ u ∈ Submodule.span ℝ {toQ u, toQ w}) ∧ (toQ w ≠ 0 ∧ toQ w ∈ Submodule.span ℝ {toQ u, toQ w}) ∧
      (toQ (comb 1 1 u w) ≠ 0 ∧ toQ (comb 1 1 u w) ∈ Submodule.span ℝ {toQ u, toQ w}) := by
  have li := indep_li hi
  rw [LinearIndependent.pair_iff] at li
  refine ⟨⟨fun e => ?_, Submodule.subset_span (by simp)⟩, ⟨fun e => ?_, Submodule.subset_span (by simp)⟩,
    fun e => ?_, ?_⟩
  · exact one_ne_zero (li 1 0 (by simp [e])).1
  · exact one_ne_zero (li 0 1 (by simp [e])).2
  · rw [toQ_comb] at e; exact one_ne_zero (li 1 1 e).1
  · rw [toQ_comb]; exact Submodule.mem_span_pair.2 ⟨1, 1, rfl⟩

theorem gK_van {q b : V3 ℝ} {y u w : V4 ℝ} (hy : toQ y ≠ 0) (hi : Indep u w) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hz : ∀ z ∈ Submodule.span ℝ {toQ u, toQ w}, z ≠ 0 → ∀ a, Rq z a 1 = σ * Rq (toQ y) a 2) :
    gK 0 q b y u u = 0 ∧ gK 0 q b y u w = 0 ∧ gK 0 q b y w w = 0 := by
  have key : ∀ z : V4 ℝ, toQ z ≠ 0 ∧ toQ z ∈ Submodule.span ℝ {toQ u, toQ w} → gK 0 q b y z z = 0 := by
    rintro z ⟨z0, zm⟩
    have h := hz _ zm z0
    obtain ⟨-, -, -, -, a1, a2⟩ := rr_orth hy
    obtain ⟨-, -, -, b1, -, b2⟩ := rr_orth z0
    rw [gK, pol_rr hy, pol_rr z0, ip_self, ip_self]
    refine gK_zero (σ := σ) a1 a2 b1 (by rw [← b2]; simp only [d3]; ring) hσ ?_
    simp only [c1, c2, rr, ofM, V3.mk.injEq]
    exact ⟨h 0, h 1, h 2⟩
  obtain ⟨p1, p2, p3⟩ := plane3 hi
  have k1 := key u p1; have k2 := key w p2; have k3 := (gK_comb 0 q b y u w 1 1).symm.trans (key _ p3)
  rw [k1, k2] at k3
  exact ⟨k1, by linarith, k2⟩

theorem gJ_van {q : V3 ℝ} {y u w : V4 ℝ} (hy : toQ y ≠ 0) (hi : Indep u w) {n n' : Fin 3 → ℝ} (h1 : ∑ a, n a ^ 2 = 1)
    (hz : ∀ z ∈ Submodule.span ℝ {toQ u, toQ w}, z ≠ 0 → Rq z *ᵥ n = n') (n0 : n 0 = 0)
    (ho : ∑ a, n' a * Rq (toQ y) a 2 = 0) :
    ∃ (C : V3 ℝ → ℝ) (φ : V4 ℝ → V4 ℝ → ℝ), ∀ b, gJ 0 q b y u u = C b * φ u u ∧ gJ 0 q b y u w = C b * φ u w ∧
      gJ 0 q b y w w = C b * φ w w := by
  let N := nsq (toQ y)
  let m' : V3 ℝ := ⟨n' 0, n' 1, n' 2⟩
  let C : V3 ℝ → ℝ := fun b => N * (N * (q.y * n 2 - q.z * n 1 - q.z * d3 (c0 (rr y)) (x3 (c2 (rr y)) m')) + q.y * d3 b m')
  let φ : V4 ℝ → V4 ℝ → ℝ := fun x z => d3 (c0 (pol x z)) (x3 (c2 (rr y)) m')
  refine ⟨C, φ, fun b => ?_⟩
  obtain ⟨-, -, a3, -, a1, a2⟩ := rr_orth hy
  have key : ∀ z : V4 ℝ, toQ z ≠ 0 ∧ toQ z ∈ Submodule.span ℝ {toQ u, toQ w} → gJ 0 q b y z z = C b * φ z z := by
    rintro z ⟨z0, zm⟩
    have h := hz _ zm z0
    obtain ⟨-, y2, y3, -, -, y1⟩ := rr_orth z0
    rw [gJ, pol_rr hy, ip_self, ip_self]
    simp only [φ]
    rw [pol_rr z0, gJ_zero (n' := m') (n1 := n 1) (n2 := n 2) (rr_cof hy) (rr_cof z0) a1 a2 a3 y1 y2 y3
      (by rw [Fin.sum_univ_three, n0] at h1; linarith) ?_ ?_]
    · simp only [C, N, d3, c0, smulM]; ring
    · have e : ∀ a, n' a = n 1 * Rq (toQ z) a 1 + n 2 * Rq (toQ z) a 2 := by
        intro a; rw [← h]; simp only [mulVec, dotProduct, Fin.sum_univ_three, n0]; ring
      simp only [m', c1, c2, rr, ofM, V3.mk.injEq]
      exact ⟨e 0, e 1, e 2⟩
    · rw [Fin.sum_univ_three] at ho; exact ho
  obtain ⟨p1, p2, p3⟩ := plane3 hi
  have k1 := key u p1; have k2 := key w p2; have k3 := (gJ_comb 0 q b y u w 1 1).symm.trans (key _ p3)
  rw [k1, k2] at k3
  have : φ (comb 1 1 u w) (comb 1 1 u w) = φ u u + 2 * φ u w + φ w w := by
    simp only [φ, d3, c0, pol, comb]; ring
  rw [this] at k3
  exact ⟨k1, by linarith, k2⟩

/-- `b₀ + λ d` -/
def ba (b d : V3 ℝ) (l : ℝ) : V3 ℝ := ⟨b.x + l * d.x, b.y + l * d.y, b.z + l * d.z⟩

theorem gJ_affine (q b d : V3 ℝ) (y x z : V4 ℝ) (l : ℝ) :
    gJ 0 q (ba b d l) y x z = gJ 0 q b y x z + l * (gJ 0 q (ba b d 1) y x z - gJ 0 q b y x z) := by
  simp only [gJ, gJ0, ax3, zero_mul, add_zero, one_mul, d3, ba]; ring

/-- choice of `λ`: all three values vanish -/
theorem gJ_lam {q b d : V3 ℝ} {y u w : V4 ℝ} {C : V3 ℝ → ℝ} {φ : V4 ℝ → V4 ℝ → ℝ} {x z : V4 ℝ} {l : ℝ}
    (h : ∀ b, gJ 0 q b y u u = C b * φ u u ∧ gJ 0 q b y u w = C b * φ u w ∧ gJ 0 q b y w w = C b * φ w w)
    (hk : ∀ b, gJ 0 q b y x z = C b * φ x z) (hd : gJ 0 q (ba b d 1) y x z - gJ 0 q b y x z ≠ 0)
    (hl : gJ 0 q b y x z + l * (gJ 0 q (ba b d 1) y x z - gJ 0 q b y x z) = 0) :
    gJ 0 q (ba b d l) y u u = 0 ∧ gJ 0 q (ba b d l) y u w = 0 ∧ gJ 0 q (ba b d l) y w w = 0 := by
  have hφ : φ x z ≠ 0 := by
    intro e; apply hd; rw [hk, hk, e]; ring
  have hC : C (ba b d l) = 0 := by
    have := gJ_affine q b d y x z l
    rw [hl, hk] at this
    exact (mul_eq_zero.1 this).resolve_right hφ
  obtain ⟨e1, e2, e3⟩ := h (ba b d l)
  rw [e1, e2, e3, hC]; simp

end

end ThreeWell.Cert

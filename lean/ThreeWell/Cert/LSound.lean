import ThreeWell.Cert.LGeo
import ThreeWell.Cert.Small

/-! The box that contains `t = ∞`, in the variable `s = 1/t`: the checker and its soundness. -/

open Matrix

namespace ThreeWell.Cert

section

variable {θ : ℝ}

/-! ### From `s` to `1/s` -/

theorem U_inv {s t : ℝ} (h : t * s = 1) (l : Fin 3) : U t l = t • cof (U s l) := by
  rw [cof_U]; ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hl : a = l
    · simp [U, hl]
    · simp [U, hl, h]
  · simp [U, hab]
theorem cof_U_inv {s t : ℝ} (h : t * s = 1) (l : Fin 3) : cof (U t l) = t • U s l := by
  rw [cof_U]; ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hl : a = l
    · simp [U, hl, h]
    · simp [U, hl]
  · simp [U, hab]

theorem cof_cof (A : M3) : cof (cof A) = A.det • A := by
  ext i j
  rw [cof_apply]
  simp only [cof_apply, det_fin_three, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring
theorem det_cof (A : M3) : (cof A).det = A.det ^ 2 := by
  rw [cof, det_transpose, det_adjugate]; simp

theorem c1_inv {s t : ℝ} (h : t * s = 1) {A : M3} {n : ℕ} {w : Fin n → Fin 3} {y : Fin n → Q4} (C : C1 s A w y) :
    C1 t (t • cof A) w y where
  mass := C.mass
  hM := by
    rw [C.hcof, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [U_inv h, Matrix.mul_smul]
  hcof := by
    rw [cof_smul, cof_cof, C.hdet, smul_smul]
    have : t ^ 2 * s = t := by linear_combination t * h
    rw [this]
    nth_rw 1 [C.hM]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [cof_U_inv h, Matrix.mul_smul]
  hdet := by
    rw [det_smul, det_cof, C.hdet, Fintype.card_fin]
    linear_combination (t ^ 2 * s + t) * h

theorem HG_inv {s t : ℝ} (h : t * s = 1) (α β : M3) (c : ℝ) (l : Fin 3) :
    HG (s • β) (s • α) c t l = HG α β c s l := by
  have h' : s * t = 1 := by rw [mul_comm]; exact h
  rw [HG, HG, U_inv h, cof_smul, cof_cof, U_det, smul_smul]
  congr 1
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul, h', one_smul]
  have : s * (t ^ 2 * s) = 1 := by linear_combination (s * t + 1) * h
  rw [this, one_smul, add_comm]

theorem core_inv {i j k : Fin 3} {s t : ℝ} {v : Vec5 ℝ} (h : t * s = 1) (K : Core i j k s v) : Core i j k t v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, α, β, c, hf⟩ := K
  refine ⟨h1, h2, h3, h4, h5, h6, s • β, s • α, c, fun l y => ?_⟩
  have := hf l y
  rw [G_eq_bil] at this ⊢
  rwa [HG_inv h]

/-! ### The checker -/

theorem mem_rl (hθ : |θ| ≤ 1) : Par.Rl (Mem θ) where
  add := mem_add
  sub := mem_sub
  mul := mem_mul hθ
  zero := mem_zero
  one := mem_one

theorem MV.toRV {x : V4 ℝ} {X : V4 TM} (h : MV θ x X) : Par.RV (Mem θ) x X := ⟨h.a, h.b, h.c, h.d⟩

/-- second component of `ax` -/
def axy {R : Type} [Add R] [Sub R] [Mul R] (u w : V4 R) : R := u.a * w.c - w.a * u.c - (u.d * w.b - u.b * w.d)
theorem axy_eq (u w : V4 ℝ) : axy u w = ax (toQ u) (toQ w) 1 := by simp [axy, ax, toQ]
theorem axy_mem (hθ : |θ| ≤ 1) {u w : V4 ℝ} {U W : V4 TM} (hu : MV θ u U) (hw : MV θ w W) :
    Mem θ (axy u w) (axy U W) :=
  mem_sub (mem_sub (mem_mul hθ hu.a hw.c) (mem_mul hθ hw.a hu.c))
    (mem_sub (mem_mul hθ hu.d hw.b) (mem_mul hθ hu.b hw.d))
theorem indep_of_axy {u w : V4 ℝ} (h : axy u w ≠ 0) : Indep u w := by
  by_contra hc
  simp only [Indep, not_exists, not_not] at hc
  apply h
  have h1 := hc 0 2; have h2 := hc 3 1
  simp [toQ] at h1 h2
  simp only [axy]; linear_combination h1 - h2

/-- constants, scaled by `2⁵⁶` -/
def kc (n : Int) : TM := ⟨n, 0, 0, 0, 0, 0⟩
noncomputable def kr (n : Int) : ℝ := n / KI
theorem kc_mem (n : Int) : Mem θ (kr n) (kc n) := by
  have : kr n * KI - ev θ (kc n) = 0 := by
    simp only [kr, ev, kc]
    rw [div_mul_cancel₀ _ (by norm_num)]; push_cast; ring
  rw [Mem, this, abs_zero]; exact Nat.cast_nonneg _

/-- constants for (C3): `q`, `b₀`, `d`, `e` and an enclosure of `λ` -/
structure LC where
  q : V3 Int
  b : V3 Int
  d : V3 Int
  e : V3 Int
  lam : Int
  rl : Nat
  m : Nat
  n : Nat

def m3 {A B : Type} (f : A → B) (x : V3 A) : V3 B := ⟨f x.x, f x.y, f x.z⟩

theorem m3_mem (x : V3 Int) : Par.R3 (Mem θ) (m3 kr x) (m3 kc x) := ⟨kc_mem _, kc_mem _, kc_mem _⟩

namespace LC
variable (c : LC) (L : Lim)
def LAM : TM := ⟨c.lam, 0, 0, 0, 0, c.rl⟩
/-- enclosure of `b₀ + λ d + s e` -/
def bP : V3 (PT L.T) :=
  ⟨(kc c.b.x + c.LAM * kc c.d.x, kc c.e.x), (kc c.b.y + c.LAM * kc c.d.y, kc c.e.y),
    (kc c.b.z + c.LAM * kc c.d.z, kc c.e.z)⟩
def qP : V3 (PT L.T) := m3 (fun n => pc (kc n)) c.q
def J (m n : Nat) : PT L.T := gJ pT (c.qP L) (c.bP L) (L.VP.get 0) (L.VP.get m) (L.VP.get n)
def K (m n : Nat) : PT L.T := gK pT (c.qP L) (c.bP L) (L.VP.get 0) (L.VP.get m) (L.VP.get n)
def g0 : TM := gJ 0 (m3 kc c.q) (m3 kc c.b) (L.B0.V.get 0) (L.B0.V.get c.m) (L.B0.V.get c.n)
def g1 : TM := gJ 0 (m3 kc c.q) ⟨kc c.b.x + 1 * kc c.d.x, kc c.b.y + 1 * kc c.d.y, kc c.b.z + 1 * kc c.d.z⟩
  (L.B0.V.get 0) (L.B0.V.get c.m) (L.B0.V.get c.n)
def okL : Bool :=
  decide (L.i = 2 ∧ L.j = 0 ∧ L.k = 1 ∧ (c.m = 1 ∧ c.n = 1 ∨ c.m = 1 ∧ c.n = 2 ∨ c.m = 2 ∧ c.n = 2)) &&
  nz (L.B0.V.y.a) && nz (axy L.B0.V.u L.B0.V.w) && nz (axy L.B0.V.u' L.B0.V.w') &&
  (c.g1 L - c.g0 L).pos &&
  ((c.g1 L - c.g0 L).smul c.rl - ((c.g0 L).smul KI + (c.g1 L - c.g0 L).smul c.lam)).pos &&
  ((c.g1 L - c.g0 L).smul c.rl + ((c.g0 L).smul KI + (c.g1 L - c.g0 L).smul c.lam)).pos &&
  (c.J L 1 1).2.pos && ((c.J L 1 1).2 * (c.J L 2 2).2 - (c.J L 1 2).2 * (c.J L 1 2).2).pos &&
  (c.K L 3 3).2.pos && ((c.K L 3 3).2 * (c.K L 4 4).2 - (c.K L 3 4).2 * (c.K L 3 4).2).pos &&
  (let F := colsq (Cv L.i L.j L.k L.T L.B.V) 2
   nz (F - 1) && nz (F - L.T * L.T))
end LC

theorem lam_mem {c : LC} {g D : ℝ} {G E : TM} (hθ : |θ| ≤ 1) (hg : Mem θ g G) (hD : Mem θ D E)
    (h0 : E.pos = true) (h1 : (E.smul c.rl - (G.smul KI + E.smul c.lam)).pos = true)
    (h2 : (E.smul c.rl + (G.smul KI + E.smul c.lam)).pos = true) : 0 < D ∧ Mem θ (-g / D) c.LAM := by
  have d := pos_of_pos hθ hD h0
  have a1 := pos_of_pos hθ (mem_sub (mem_smul _ hD) (mem_add (mem_smul _ hg) (mem_smul _ hD))) h1
  have a2 := pos_of_pos hθ (mem_add (mem_smul _ hD) (mem_add (mem_smul _ hg) (mem_smul _ hD))) h2
  refine ⟨d, ?_⟩
  rw [Mem]
  have e : -g / D * KI - ev θ c.LAM = -(KI * g + c.lam * D) / D := by
    simp only [ev, LC.LAM]; field_simp; push_cast; ring
  rw [e, abs_div, abs_of_pos d, div_le_iff₀ d, abs_le]
  simp only [LC.LAM]
  push_cast at a1 a2 ⊢
  constructor <;> linarith

end

section

variable {θ : ℝ}

theorem pos_core {s N α β A B D f F : ℝ} (hs : 0 < s) (hN : 0 < N) (hA : 0 < A) (hD : 0 < A * D - B * B)
    (hne : α ≠ 0 ∨ β ≠ 0) (e : f = s * (α ^ 2 * A + 2 * α * β * B + β ^ 2 * D)) (h : s * f = N * F) : 0 < F := by
  have q2 := mul_pos hs (mul_pos hs (quad2 hA hD hne))
  rw [← e, h] at q2
  exact (mul_pos_iff_of_pos_left hN).1 q2

/-- from a positive definite form at `s` to (C3) at `t = 1/s` -/
theorem posform {s t : ℝ} (hs : 0 < s) (h : t * s = 1) {f : V4 ℝ → V4 ℝ → ℝ} {y u w : V4 ℝ} {p q : Fin 3 → ℝ} {i l : Fin 3}
    (hy : toQ y ≠ 0)
    (hc : ∀ α β, f (comb α β u w) (comb α β u w) = α ^ 2 * f u u + 2 * α * β * f u w + β ^ 2 * f w w)
    (he : ∀ x, toQ x ≠ 0 → s * f x x = nsq (toQ y) * nsq (toQ x) *
      (p ⬝ᵥ (cof (Rq (toQ y) * cof (U s i) - Rq (toQ x) * cof (U s l)) *ᵥ q)))
    {A B D : ℝ} (e1 : f u u = s * A) (e2 : f u w = s * B) (e3 : f w w = s * D) (hA : 0 < A) (hD : 0 < A * D - B * B)
    {x : Q4} (hx : x ∈ Submodule.span ℝ {toQ u, toQ w}) (hx0 : x ≠ 0) :
    0 < p ⬝ᵥ (cof (Rq (toQ y) * U t i - Rq x * U t l) *ᵥ q) := by
  have ht : 0 < t := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hs.le
    rw [h] at this; exact absurd this (by norm_num)
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [← toQ_comb] at hx0 ⊢
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx0
    rw [toQ_comb, hc.1, hc.2]; simp
  have e : f (comb α β u w) (comb α β u w) = s * (α ^ 2 * A + 2 * α * β * B + β ^ 2 * D) := by
    rw [hc, e1, e2, e3]; ring
  have v := pos_core hs (mul_pos (nsq_pos hy) (nsq_pos hx0)) hA hD hne e (he (comb α β u w) hx0)
  have r : Rq (toQ y) * U t i - Rq (toQ (comb α β u w)) * U t l =
      t • (Rq (toQ y) * cof (U s i) - Rq (toQ (comb α β u w)) * cof (U s l)) := by
    rw [U_inv h i, U_inv h l, Matrix.mul_smul, Matrix.mul_smul, smul_sub]
  rw [r]
  generalize Rq (toQ y) * cof (U s i) - Rq (toQ (comb α β u w)) * cof (U s l) = X at v ⊢
  rw [cof_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (pow_pos ht 2) v

/-- `b₀ + λ d` and `b₀ + λ d + s e` -/
noncomputable def b0r (c : LC) (l : ℝ) : V3 ℝ := ba (m3 kr c.b) (m3 kr c.d) l
noncomputable def bsr (c : LC) (l s : ℝ) : V3 ℝ := ax3 (b0r c l) s (m3 kr c.e)

theorem bP_mem (hθ : |θ| ≤ 1) (c : LC) (L : Lim) {s l : ℝ} (hl : Mem θ l c.LAM) :
    Par.R3 (PR θ s L.T)
      (⟨((bsr c l s).x, (b0r c l).x), ((bsr c l s).y, (b0r c l).y), ((bsr c l s).z, (b0r c l).z)⟩ : V3 (ℝ × ℝ)) (c.bP L) :=
  ⟨⟨mem_add (kc_mem _) (mem_mul hθ hl (kc_mem _)), _, kc_mem _, rfl⟩,
    ⟨mem_add (kc_mem _) (mem_mul hθ hl (kc_mem _)), _, kc_mem _, rfl⟩,
    ⟨mem_add (kc_mem _) (mem_mul hθ hl (kc_mem _)), _, kc_mem _, rfl⟩⟩

section
variable (c : LC) (L : Lim)

theorem J_mem (hθ : |θ| ≤ 1) {s l : ℝ} (hs : Mem θ s L.T) (hl : Mem θ l c.LAM) {v0 w : Vec5 ℝ}
    (hv0 : M5 θ v0 L.B0.V) (hw : M5 θ w L.W) (m n : Nat)
    (h0 : gJ 0 (m3 kr c.q) (b0r c l) (v0.get 0) (v0.get m) (v0.get n) = 0) :
    ∃ d, Mem θ d (c.J L m n).2 ∧
      gJ s (m3 kr c.q) (bsr c l s) ((lin5 v0 s w).get 0) ((lin5 v0 s w).get m) ((lin5 v0 s w).get n) = s * d := by
  have hz := zip5_mem (t := s) (T := L.T) hv0 hw
  have hq : Par.R3 (PR θ s L.T) (m3 (fun n => (kr n, kr n)) c.q) (c.qP L) :=
    ⟨pc_mem (kc_mem _), pc_mem (kc_mem _), pc_mem (kc_mem _)⟩
  obtain ⟨-, d, hd, e⟩ := Par.gJ_mem (pr_rl hθ hs) (pT_mem (t := s)) hq (bP_mem hθ c L (s := s) hl) (hz.get 0) (hz.get m) (hz.get n)
  have f1 := Par.gJ_mem fst_rl (s := s) (s' := (s, (0:ℝ))) rfl (q := m3 kr c.q) (q' := m3 (fun n => (kr n, kr n)) c.q) ⟨rfl, rfl, rfl⟩
    (b := bsr c l s) (b' := ⟨((bsr c l s).x, (b0r c l).x), ((bsr c l s).y, (b0r c l).y), ((bsr c l s).z, (b0r c l).z)⟩)
    ⟨rfl, rfl, rfl⟩ ((fst5 (lin5 v0 s w) v0).get 0) ((fst5 (lin5 v0 s w) v0).get m) ((fst5 (lin5 v0 s w) v0).get n)
  have f2 := Par.gJ_mem snd_rl (s := (0:ℝ)) (s' := (s, (0:ℝ))) rfl (q := m3 kr c.q) (q' := m3 (fun n => (kr n, kr n)) c.q) ⟨rfl, rfl, rfl⟩
    (b := b0r c l) (b' := ⟨((bsr c l s).x, (b0r c l).x), ((bsr c l s).y, (b0r c l).y), ((bsr c l s).z, (b0r c l).z)⟩)
    ⟨rfl, rfl, rfl⟩ ((snd5 (lin5 v0 s w) v0).get 0) ((snd5 (lin5 v0 s w) v0).get m) ((snd5 (lin5 v0 s w) v0).get n)
  refine ⟨d, hd, ?_⟩
  rw [h0] at f2
  rw [f1]
  refine e.trans ?_
  rw [show (gJ _ _ _ _ _ _ : ℝ × ℝ).2 = 0 from f2.symm, zero_add]

theorem K_mem (hθ : |θ| ≤ 1) {s l : ℝ} (hs : Mem θ s L.T) (hl : Mem θ l c.LAM) {v0 w : Vec5 ℝ}
    (hv0 : M5 θ v0 L.B0.V) (hw : M5 θ w L.W) (m n : Nat)
    (h0 : gK 0 (m3 kr c.q) (b0r c l) (v0.get 0) (v0.get m) (v0.get n) = 0) :
    ∃ d, Mem θ d (c.K L m n).2 ∧
      gK s (m3 kr c.q) (bsr c l s) ((lin5 v0 s w).get 0) ((lin5 v0 s w).get m) ((lin5 v0 s w).get n) = s * d := by
  have hz := zip5_mem (t := s) (T := L.T) hv0 hw
  have hq : Par.R3 (PR θ s L.T) (m3 (fun n => (kr n, kr n)) c.q) (c.qP L) :=
    ⟨pc_mem (kc_mem _), pc_mem (kc_mem _), pc_mem (kc_mem _)⟩
  obtain ⟨-, d, hd, e⟩ := Par.gK_mem (pr_rl hθ hs) (pT_mem (t := s)) hq (bP_mem hθ c L (s := s) hl) (hz.get 0) (hz.get m) (hz.get n)
  have f1 := Par.gK_mem fst_rl (s := s) (s' := (s, (0:ℝ))) rfl (q := m3 kr c.q) (q' := m3 (fun n => (kr n, kr n)) c.q) ⟨rfl, rfl, rfl⟩
    (b := bsr c l s) (b' := ⟨((bsr c l s).x, (b0r c l).x), ((bsr c l s).y, (b0r c l).y), ((bsr c l s).z, (b0r c l).z)⟩)
    ⟨rfl, rfl, rfl⟩ ((fst5 (lin5 v0 s w) v0).get 0) ((fst5 (lin5 v0 s w) v0).get m) ((fst5 (lin5 v0 s w) v0).get n)
  have f2 := Par.gK_mem snd_rl (s := (0:ℝ)) (s' := (s, (0:ℝ))) rfl (q := m3 kr c.q) (q' := m3 (fun n => (kr n, kr n)) c.q) ⟨rfl, rfl, rfl⟩
    (b := b0r c l) (b' := ⟨((bsr c l s).x, (b0r c l).x), ((bsr c l s).y, (b0r c l).y), ((bsr c l s).z, (b0r c l).z)⟩)
    ⟨rfl, rfl, rfl⟩ ((snd5 (lin5 v0 s w) v0).get 0) ((snd5 (lin5 v0 s w) v0).get m) ((snd5 (lin5 v0 s w) v0).get n)
  refine ⟨d, hd, ?_⟩
  rw [h0] at f2
  rw [f1]
  refine e.trans ?_
  rw [show (gK _ _ _ _ _ _ : ℝ × ℝ).2 = 0 from f2.symm, zero_add]
end

end

section

variable {θ : ℝ}

theorem G0_mem (hθ : |θ| ≤ 1) (c : LC) (L : Lim) {v0 : Vec5 ℝ} (hv0 : M5 θ v0 L.B0.V) :
    Mem θ (gJ 0 (m3 kr c.q) (m3 kr c.b) (v0.get 0) (v0.get c.m) (v0.get c.n)) (c.g0 L) :=
  Par.gJ_mem (mem_rl hθ) mem_zero (m3_mem _) (m3_mem _) (hv0.get 0).toRV (hv0.get _).toRV (hv0.get _).toRV

theorem b1_mem (hθ : |θ| ≤ 1) (b d : V3 Int) : Par.R3 (Mem θ) (ba (m3 kr b) (m3 kr d) 1)
    ⟨kc b.x + 1 * kc d.x, kc b.y + 1 * kc d.y, kc b.z + 1 * kc d.z⟩ := by
  constructor
  · exact mem_add (kc_mem b.x) (mem_mul hθ mem_one (kc_mem d.x))
  · exact mem_add (kc_mem b.y) (mem_mul hθ mem_one (kc_mem d.y))
  · exact mem_add (kc_mem b.z) (mem_mul hθ mem_one (kc_mem d.z))

theorem G1_mem (hθ : |θ| ≤ 1) (c : LC) (L : Lim) {v0 : Vec5 ℝ} (hv0 : M5 θ v0 L.B0.V) :
    Mem θ (gJ 0 (m3 kr c.q) (ba (m3 kr c.b) (m3 kr c.d) 1) (v0.get 0) (v0.get c.m) (v0.get c.n)) (c.g1 L) := by
  have h := b1_mem hθ c.b c.d
  rw [LC.g1]
  exact Par.gJ_mem (mem_rl hθ) mem_zero (m3_mem c.q) h (hv0.get 0).toRV (hv0.get c.m).toRV (hv0.get c.n).toRV

/-- the exact value of `λ` -/
theorem lam_ex (hθ : |θ| ≤ 1) (c : LC) (L : Lim) {v0 : Vec5 ℝ} (hv0 : M5 θ v0 L.B0.V)
    (l1 : (c.g1 L - c.g0 L).pos = true)
    (l2 : ((c.g1 L - c.g0 L).smul c.rl - ((c.g0 L).smul KI + (c.g1 L - c.g0 L).smul c.lam)).pos = true)
    (l3 : ((c.g1 L - c.g0 L).smul c.rl + ((c.g0 L).smul KI + (c.g1 L - c.g0 L).smul c.lam)).pos = true)
    (hkey : c.m = 1 ∧ c.n = 1 ∨ c.m = 1 ∧ c.n = 2 ∨ c.m = 2 ∧ c.n = 2)
    {CC : V3 ℝ → ℝ} {φ : V4 ℝ → V4 ℝ → ℝ}
    (hφ : ∀ b, gJ 0 (m3 kr c.q) b (v0.get 0) (v0.get 1) (v0.get 1) = CC b * φ (v0.get 1) (v0.get 1) ∧
      gJ 0 (m3 kr c.q) b (v0.get 0) (v0.get 1) (v0.get 2) = CC b * φ (v0.get 1) (v0.get 2) ∧
      gJ 0 (m3 kr c.q) b (v0.get 0) (v0.get 2) (v0.get 2) = CC b * φ (v0.get 2) (v0.get 2)) :
    ∃ l, Mem θ l c.LAM ∧ gJ 0 (m3 kr c.q) (b0r c l) (v0.get 0) (v0.get 1) (v0.get 1) = 0 ∧
      gJ 0 (m3 kr c.q) (b0r c l) (v0.get 0) (v0.get 1) (v0.get 2) = 0 ∧
      gJ 0 (m3 kr c.q) (b0r c l) (v0.get 0) (v0.get 2) (v0.get 2) = 0 := by
  obtain ⟨hD, hl⟩ := lam_mem (c := c) hθ (G0_mem hθ c L hv0) (mem_sub (G1_mem hθ c L hv0) (G0_mem hθ c L hv0)) l1 l2 l3
  refine ⟨_, hl, gJ_lam hφ (x := v0.get c.m) (z := v0.get c.n) ?_ hD.ne' ?_⟩
  · intro b
    obtain ⟨r1, r2, r3⟩ := hφ b
    rcases hkey with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [r1, r2, r3]
  · rw [div_mul_cancel₀ _ hD.ne']; ring

set_option maxHeartbeats 400000 in
theorem large_sound (hθ : |θ| ≤ 1) (L : Lim) (c : LC) {s t : ℝ} (hs : Mem θ s L.T) (hs0 : 0 < s) (hts : t * s = 1)
    (h0 : L.B0.ok1 = true) (h1 : L.okw = true) (h2 : L.B.ok2 = true) (h3 : L.B.ok3 = true) (h4 : L.B.ok4 = true)
    (h5 : c.okL L = true) : ∃ M, Nonempty (Data t M) := by
  obtain ⟨v0, w, hv0, hw, hv, hE0, hE⟩ := lim_branch hθ L hs hs0.ne' h0 h1
  have K : Core L.i L.j L.k t (lin5 v0 s w) := core_inv hts (core hθ L.B hs hv h2 h3 h4)
  have C0 := c1_of L.i L.j L.k 0 v0 hE0
  have Cs := c1_of L.i L.j L.k s (lin5 v0 s w) hE
  have C := c1_inv hts Cs
  have pos := fun {x : ℝ} {X : TM} (h : Mem θ x X) (h' : X.pos = true) => pos_of_pos hθ h h'
  simp only [LC.okL, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ei, ej, ek, hkey⟩, y0⟩, x1⟩, x2⟩, l1⟩, l2⟩, l3⟩, j1⟩, j2⟩, k1⟩, k2⟩, n1, n2⟩ := h5
  have hC := Cv_mem hθ L.i L.j L.k hs hv
  have nn := colsq_mem hθ hC 2
  have x1' := ne_of_nz hθ (axy_mem hθ hv0.u hv0.w) x1
  have x2' := ne_of_nz hθ (axy_mem hθ hv0.u' hv0.w') x2
  have I1 := indep_of_axy x1'
  have I2 := indep_of_axy x2'
  have hy0 : toQ v0.y ≠ 0 := fun h => ne_of_nz hθ hv0.y.a y0 (congrFun h 0)
  obtain ⟨hij, hik, hjk⟩ := (⟨K.hij, K.hik, K.hjk⟩ : L.i ≠ L.j ∧ L.i ≠ L.k ∧ L.j ≠ L.k)
  obtain ⟨c1, n, n', hc1, a1, -, a3, a4⟩ := exists_axis I1
  obtain ⟨c2, m1, m1', hc2, b1, -, b3, b4⟩ := exists_axis I2
  obtain ⟨⟨u1, u2⟩, -, σ, hσ, hz⟩ := lemma51 C0 hij hik hjk (L := Lsp L.i L.j v0) (yF_mem hij hik hjk v0) hy0 (Lsp_i _ _ _)
    ⟨0, rfl, hy0⟩ ⟨1, 2, rfl, rfl, indep_li I1⟩ ⟨3, 4, rfl, rfl, indep_li I2⟩ a3 b3
    (by rw [Lsp_j hij]; exact a4) (by rw [Lsp_k hik hjk]; exact b4)
    (by rw [a1, ek, ← axy_eq]; exact mul_ne_zero hc1 x1') (by rw [b1, ek, ← axy_eq]; exact mul_ne_zero hc2 x2')
  rw [Lsp_k hik hjk, ek, ei] at hz
  rw [ej] at u1
  rw [ei] at u2
  -- the exact zeros at `s = 0`
  obtain ⟨CC, φ, hφ⟩ := gJ_van (q := m3 kr c.q) hy0 I1 a3 a4 u1 u2
  obtain ⟨l, hl, z1, z2, z3⟩ := lam_ex hθ c L hv0 l1 l2 l3 hkey hφ
  obtain ⟨w1, w2, w3⟩ := gK_van (q := m3 kr c.q) (b := b0r c l) hy0 I2 hσ hz
  obtain ⟨A, hA, eA⟩ := J_mem c L hθ hs hl hv0 hw 1 1 z1
  obtain ⟨B, hB, eB⟩ := J_mem c L hθ hs hl hv0 hw 1 2 z2
  obtain ⟨D, hD, eD⟩ := J_mem c L hθ hs hl hv0 hw 2 2 z3
  obtain ⟨A', hA', eA'⟩ := K_mem c L hθ hs hl hv0 hw 3 3 w1
  obtain ⟨B', hB', eB'⟩ := K_mem c L hθ hs hl hv0 hw 3 4 w2
  obtain ⟨D', hD', eD'⟩ := K_mem c L hθ hs hl hv0 hw 4 4 w3
  have ht : t ≠ 0 := by rintro rfl; simp at hts
  have hcol : ∀ a, (t • cof (toM (Fv L.i L.j L.k s (lin5 v0 s w)))) a L.i = t * toM (Cv L.i L.j L.k s (lin5 v0 s w)) a 2 := by
    intro a
    rw [Cs.hcof, ← toM_Cv, ei]; rfl
  have hsum : ∑ a, (t • cof (toM (Fv L.i L.j L.k s (lin5 v0 s w)))) a L.i ^ 2 =
      t ^ 2 * colsq (Cv L.i L.j L.k s (lin5 v0 s w)) 2 := by
    rw [Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (hcol a)]
    simp only [mul_pow, ← Finset.mul_sum]
    exact congrArg _ (colsq_eq _ 2).symm
  refine ⟨_, mk_data K C (vec (pv s (bsr c l s) (lin5 v0 s w).y)) (vec (m3 kr c.q)) ?_ ?_ ?_ ?_⟩
  · intro x hx hx0
    rw [ei, ej]
    exact posform hs0 hts K.hy (fun α β => gJ_comb s _ _ _ _ _ α β) (fun x hx => gJ_eq s _ _ K.hy hx) eA eB eD
      (pos hA j1) (pos (mem_sub (mem_mul hθ hA hD) (mem_mul hθ hB hB)) j2) hx hx0
  · intro x hx hx0
    rw [ei, ek]
    exact posform hs0 hts K.hy (fun α β => gK_comb s _ _ _ _ _ α β) (fun x hx => gK_eq s _ _ K.hy hx) eA' eB' eD'
      (pos hA' k1) (pos (mem_sub (mem_mul hθ hA' hD') (mem_mul hθ hB' hB')) k2) hx hx0
  · rw [hsum]
    have := ne_of_nz hθ (mem_sub nn (mem_mul hθ hs hs)) n2
    intro e
    apply this
    linear_combination s ^ 2 * e - colsq (Cv L.i L.j L.k s (lin5 v0 s w)) 2 * (t * s + 1) * hts
  · rw [hsum]
    have := ne_of_nz hθ (mem_sub nn mem_one) n1
    intro e
    exact this (sub_eq_zero.2 (mul_left_cancel₀ (pow_ne_zero 2 ht) (e.trans (mul_one _).symm)))

end

end ThreeWell.Cert

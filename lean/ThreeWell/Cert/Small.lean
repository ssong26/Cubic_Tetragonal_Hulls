import ThreeWell.Cert.Pair
import ThreeWell.Cert.Axis

/-! The box that contains `t = 0`. -/

open Matrix

namespace ThreeWell.Cert

variable {θ : ℝ}

/-- third component of `ax` -/
def axz {R : Type} [Add R] [Sub R] [Mul R] (u w : V4 R) : R := u.a * w.d - w.a * u.d - (u.b * w.c - u.c * w.b)

theorem axz_eq (u w : V4 ℝ) : axz u w = ax (toQ u) (toQ w) 2 := by simp [axz, ax, toQ]

theorem axz_mem (hθ : |θ| ≤ 1) {u w : V4 ℝ} {U W : V4 TM} (hu : MV θ u U) (hw : MV θ w W) :
    Mem θ (axz u w) (axz U W) :=
  mem_sub (mem_sub (mem_mul hθ hu.a hw.d) (mem_mul hθ hw.a hu.d))
    (mem_sub (mem_mul hθ hu.b hw.c) (mem_mul hθ hu.c hw.b))

theorem indep_of_axz {u w : V4 ℝ} (h : axz u w ≠ 0) : Indep u w := by
  by_contra hc
  simp only [Indep, not_exists, not_not] at hc
  apply h
  have h1 := hc 0 3; have h2 := hc 1 2
  simp [toQ] at h1 h2
  simp only [axz]; linear_combination h1 - h2

/-- constants of (C3) -/
def cst (P : List Int) (a : Nat) : TM := (1 : TM).smul (P.getD a 0)
def cstR (P : List Int) (a : Nat) : ℝ := ((P.getD a 0 : Int) : ℝ) * 1
theorem cst_mem (P : List Int) (a : Nat) : Mem θ (cstR P a) (cst P a) := mem_smul _ mem_one

namespace Lim
variable (L : Lim)
def VP : Vec5 (PT L.T) := pair5 L.B0.V L.W
def sp (P Q : List Int) (k m n : Nat) : PT L.T :=
  sep (fun a => pc (cst P a)) (fun a => pc (cst Q a)) pT L.i k (L.VP.get 0) (L.VP.get m) (L.VP.get n)
def val (x : PT L.T) : TM := x.1 + L.T * x.2

/-- the check for (C3) and (C4), small `t` -/
def okS (P Q : List Int) : Bool :=
  decide (L.i = 1 ∧ L.j = 0 ∧ L.k = 2 ∧ Q.getD 0 0 = 0) &&
  nz (L.B0.V.y.a) && nz (axz L.B0.V.u L.B0.V.w) && nz (axz L.B0.V.u' L.B0.V.w') &&
  (L.val (L.sp P Q L.j 1 1)).pos &&
  (L.val (L.sp P Q L.j 1 1) * L.val (L.sp P Q L.j 2 2) - L.val (L.sp P Q L.j 1 2) * L.val (L.sp P Q L.j 1 2)).pos &&
  (L.val (L.sp P Q L.k 3 3)).pos &&
  (L.sp P Q L.k 3 3 * L.sp P Q L.k 4 4 - L.sp P Q L.k 3 4 * L.sp P Q L.k 3 4).2.pos &&
  L.B.ok6
end Lim

theorem sp_mem (hθ : |θ| ≤ 1) (L : Lim) {t : ℝ} (ht : Mem θ t L.T) {v0 w : Vec5 ℝ} (hv0 : M5 θ v0 L.B0.V)
    (hw : M5 θ w L.W) (P Q : List Int) (k m n : Nat) :
    PR θ t L.T (sep (cstR P) (cstR Q) t L.i k ((lin5 v0 t w).get 0) ((lin5 v0 t w).get m) ((lin5 v0 t w).get n),
      sep (cstR P) (cstR Q) 0 L.i k (v0.get 0) (v0.get m) (v0.get n)) (L.sp P Q k m n) := by
  have hz := zip5_mem (t := t) (T := L.T) hv0 hw
  have h := Par.sep_mem (pr_rl hθ ht) (p := fun a => (cstR P a, cstR P a)) (q := fun a => (cstR Q a, cstR Q a))
    (P := fun a => pc (cst P a)) (Q := fun a => pc (cst Q a)) (fun a => pc_mem (cst_mem P a))
    (fun a => pc_mem (cst_mem Q a)) (pT_mem (t := t)) L.i k (hz.get 0) (hz.get m) (hz.get n)
  have f1 := Par.sep_mem fst_rl (p := cstR P) (q := cstR Q) (P := fun a => (cstR P a, cstR P a))
    (Q := fun a => (cstR Q a, cstR Q a)) (fun _ => rfl) (fun _ => rfl) (t := t) (T := (t, (0:ℝ))) rfl L.i k
    ((fst5 (lin5 v0 t w) v0).get 0) ((fst5 (lin5 v0 t w) v0).get m) ((fst5 (lin5 v0 t w) v0).get n)
  have f2 := Par.sep_mem snd_rl (p := cstR P) (q := cstR Q) (P := fun a => (cstR P a, cstR P a))
    (Q := fun a => (cstR Q a, cstR Q a)) (fun _ => rfl) (fun _ => rfl) (t := (0:ℝ)) (T := (t, (0:ℝ))) rfl L.i k
    ((snd5 (lin5 v0 t w) v0).get 0) ((snd5 (lin5 v0 t w) v0).get m) ((snd5 (lin5 v0 t w) v0).get n)
  rw [f1, f2]; exact h

theorem val_mem (hθ : |θ| ≤ 1) (L : Lim) {t : ℝ} (ht : Mem θ t L.T) {x : ℝ × ℝ} {X : PT L.T}
    (h : PR θ t L.T x X) : Mem θ x.1 (L.val X) := by
  obtain ⟨h1, d, h2, h3⟩ := h
  rw [h3]; exact mem_add h1 (mem_mul hθ ht h2)

set_option maxHeartbeats 1000000 in
theorem small_sound (hθ : |θ| ≤ 1) (L : Lim) (P Q : List Int) {t : ℝ} (ht : Mem θ t L.T) (ht0 : 0 < t)
    (h0 : L.B0.ok1 = true) (h1 : L.okw = true) (h2 : L.B.ok2 = true) (h3 : L.B.ok3 = true) (h4 : L.B.ok4 = true)
    (h5 : L.okS P Q = true) : ∃ M, Nonempty (Data t M) := by
  obtain ⟨v0, w, hv0, hw, hv, hE0, hE⟩ := lim_branch hθ L ht ht0.ne' h0 h1
  have K := core hθ L.B ht hv h2 h3 h4
  set v := lin5 v0 t w with hvd
  have C := c1_of L.i L.j L.k t v hE
  have C0 := c1_of L.i L.j L.k 0 v0 hE0
  have pos := fun {x : ℝ} {X : TM} (h : Mem θ x X) (h' : X.pos = true) => pos_of_pos hθ h h'
  simp only [Lim.okS, Box.ok6, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ei, ej, ek, hq⟩, y0⟩, x1⟩, x2⟩, s1⟩, s2⟩, s3⟩, s4⟩, n1, n2⟩ := h5
  have hF := Fv_mem hθ L.i L.j L.k ht hv
  have nn := colsq_mem hθ hF L.i
  have x1' := ne_of_nz hθ (axz_mem hθ hv0.u hv0.w) x1
  have x2' := ne_of_nz hθ (axz_mem hθ hv0.u' hv0.w') x2
  have I1 := indep_of_axz x1'
  have I2 := indep_of_axz x2'
  have hy0 : toQ v0.y ≠ 0 := fun h => ne_of_nz hθ hv0.y.a y0 (congrFun h 0)
  have m := sp_mem hθ L ht hv0 hw P Q
  obtain ⟨hij, hik, hjk⟩ := (⟨K.hij, K.hik, K.hjk⟩ : L.i ≠ L.j ∧ L.i ≠ L.k ∧ L.j ≠ L.k)
  -- Lemma 5.1 for the solution at `t = 0`
  obtain ⟨c1, n, n', hc1, a1, -, a3, a4⟩ := exists_axis I1
  obtain ⟨c2, m1, m1', hc2, b1, -, b3, b4⟩ := exists_axis I2
  obtain ⟨-, -, σ, hσ, hz⟩ := lemma51 C0 hij hik hjk (L := Lsp L.i L.j v0) (yF_mem hij hik hjk v0) hy0 (Lsp_i _ _ _)
    ⟨0, rfl, hy0⟩ ⟨1, 2, rfl, rfl, indep_li I1⟩ ⟨3, 4, rfl, rfl, indep_li I2⟩ a3 b3
    (by rw [Lsp_j hij]; exact a4) (by rw [Lsp_k hik hjk]; exact b4)
    (by rw [a1, ek, ← axz_eq]; exact mul_ne_zero hc1 x1') (by rw [b1, ek, ← axz_eq]; exact mul_ne_zero hc2 x2')
  rw [Lsp_k hik hjk, ek, ei] at hz
  have Z := sep_zero (p := cstR P) (q := cstR Q) (by simp only [cstR, hq]; simp) hy0 I2 hσ hz
  refine ⟨_, mk_data K C ![cstR P 0, cstR P 1, cstR P 2] ![cstR Q 0, cstR Q 1, cstR Q 2] ?_ ?_ ?_ ?_⟩
  · intro x hx hx0
    have A := val_mem hθ L ht (m L.j 1 1)
    have B := val_mem hθ L ht (m L.j 2 2)
    have D := val_mem hθ L ht (m L.j 1 2)
    change _ < _ ⬝ᵥ (cof (Rq (toQ v.y) * U t L.i - Rq x * U t L.j) *ᵥ _)
    exact sep_pos (i := L.i) (k := L.j) (p := cstR P) (q := cstR Q) K.hy (pos A s1)
      (pos (mem_sub (mem_mul hθ A B) (mem_mul hθ D D)) s2) hx hx0
  · intro x hx hx0
    have A := val_mem hθ L ht (m L.k 3 3)
    have H := pr_rl hθ ht
    obtain ⟨-, d, hd, e⟩ := H.sub (H.mul (m L.k 3 3) (m L.k 4 4)) (H.mul (m L.k 3 4) (m L.k 3 4))
    have e' : _ = _ + t * d := e
    change _ < _ ⬝ᵥ (cof (Rq (toQ v.y) * U t L.i - Rq x * U t L.k) *ᵥ _)
    refine sep_pos (i := L.i) (k := L.k) (p := cstR P) (q := cstR Q) K.hy (pos A s3) ?_ hx hx0
    have Z' : (sep (cstR P) (cstR Q) 0 L.i L.k (v0.get 0) (v0.get 3) (v0.get 3) *
      sep (cstR P) (cstR Q) 0 L.i L.k (v0.get 0) (v0.get 4) (v0.get 4) -
      sep (cstR P) (cstR Q) 0 L.i L.k (v0.get 0) (v0.get 3) (v0.get 4) *
      sep (cstR P) (cstR Q) 0 L.i L.k (v0.get 0) (v0.get 3) (v0.get 4)) = 0 := by rw [ei, ek]; exact Z
    have hp := mul_pos ht0 (pos hd s4)
    have e2 := e'.trans (congrArg (· + t * d) Z')
    simp only [zero_add] at e2
    rw [← e2] at hp
    exact hp
  · rw [← colsq_eq]
    exact sub_ne_zero.1 (ne_of_nz hθ (mem_sub nn mem_one) n1)
  · rw [← colsq_eq, sq]
    exact sub_ne_zero.1 (ne_of_nz hθ (mem_sub nn (mem_mul hθ ht ht)) n2)

end ThreeWell.Cert

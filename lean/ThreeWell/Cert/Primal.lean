import ThreeWell.Cert.Slope
import ThreeWell.Cert.Mem
import ThreeWell.Cert.Linear

/-! Existence of an exact solution of (3.1) in the box. -/

namespace ThreeWell.Cert

open Finset

variable {θ : ℝ}

/-- offset in the free components -/
def off {n : ℕ} (free : Fin n → Fin 5 × Fin 4) (h : Fin n → ℝ) (s : Fin 5 × Fin 4) : ℝ :=
  ∑ b, if free b = s then h b else 0

theorem off_sum {n : ℕ} (free : Fin n → Fin 5 × Fin 4) (h h' : Fin n → ℝ) (J : Fin 5 × Fin 4 → ℝ) :
    ∑ s, (off free h s - off free h' s) * J s = ∑ b, J (free b) * (h b - h' b) := by
  simp only [off, ← sum_sub_distrib, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (free b)]
  · simp; ring
  · intro s _ hs; simp [Ne.symm hs]
  · simp

theorem off_le {n : ℕ} (free : Fin n → Fin 5 × Fin 4) (h : Fin n → ℝ) {r : ℝ} (hr : ∀ b, |h b| ≤ r) (h0 : 0 ≤ r)
    (s : Fin 5 × Fin 4) : |off free h s| ≤ n * r := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |if free b = s then h b else 0| ≤ ∑ _b : Fin n, r := by
        refine sum_le_sum fun b _ => ?_
        split_ifs
        · exact hr b
        · simpa using h0
    _ = n * r := by simp

def V4.add (x : V4 ℝ) (o : Fin 4 → ℝ) : V4 ℝ := ⟨x.a + o 0, x.b + o 1, x.c + o 2, x.d + o 3⟩
def Vec5.add (x : Vec5 ℝ) (o : Fin 5 × Fin 4 → ℝ) : Vec5 ℝ :=
  ⟨x.y.add fun a => o (0, a), x.u.add fun a => o (1, a), x.w.add fun a => o (2, a),
   x.u'.add fun a => o (3, a), x.w'.add fun a => o (4, a)⟩

theorem Vec5.add_get (x : Vec5 ℝ) (o : Fin 5 × Fin 4 → ℝ) (s : Fin 5 × Fin 4) :
    ((x.add o).get s.1).get s.2 = (x.get s.1).get s.2 + o s := by
  obtain ⟨m, a⟩ := s
  fin_cases m <;> fin_cases a <;> rfl

theorem V4.widen_mem {x : V4 ℝ} {X : V4 TM} (h : MV θ x X) {o : Fin 4 → ℝ} {r : ℕ}
    (ho : ∀ a, |o a| * KI ≤ r) : MV θ (x.add o) (X.widen r) :=
  ⟨mem_widen h.a (ho 0), mem_widen h.b (ho 1), mem_widen h.c (ho 2), mem_widen h.d (ho 3)⟩

theorem Vec5.widen_mem {x : Vec5 ℝ} {X : Vec5 TM} (h : M5 θ x X) {o : Fin 5 × Fin 4 → ℝ} {r : ℕ}
    (ho : ∀ s, |o s| * KI ≤ r) : M5 θ (x.add o) (X.widen r) :=
  ⟨V4.widen_mem h.y fun a => ho (0, a), V4.widen_mem h.u fun a => ho (1, a),
   V4.widen_mem h.w fun a => ho (2, a), V4.widen_mem h.u' fun a => ho (3, a),
   V4.widen_mem h.w' fun a => ho (4, a)⟩

/-- the centre of an enclosure -/
noncomputable def ctr (θ : ℝ) (X : TM) : ℝ := ev θ X / KI

theorem ctr_mem (X : TM) : Mem θ (ctr θ X) X := by
  have hK : ((KI : Int) : ℝ) ≠ 0 := by norm_num
  rw [Mem, ctr, div_mul_cancel₀ _ hK, sub_self, abs_zero]
  exact Nat.cast_nonneg _

noncomputable def ctrV (θ : ℝ) (X : V4 TM) : V4 ℝ := ⟨ctr θ X.a, ctr θ X.b, ctr θ X.c, ctr θ X.d⟩
theorem ctrV_mem (X : V4 TM) : MV θ (ctrV θ X) X := ⟨ctr_mem _, ctr_mem _, ctr_mem _, ctr_mem _⟩
noncomputable def ctr5 (θ : ℝ) (X : Vec5 TM) : Vec5 ℝ :=
  ⟨ctrV θ X.y, ctrV θ X.u, ctrV θ X.w, ctrV θ X.u', ctrV θ X.w'⟩
theorem ctr5_mem (X : Vec5 TM) : M5 θ (ctr5 θ X) X :=
  ⟨ctrV_mem _, ctrV_mem _, ctrV_mem _, ctrV_mem _, ctrV_mem _⟩

theorem MV.mid {x y : V4 ℝ} {X : V4 TM} (hx : MV θ x X) (hy : MV θ y X) : MV θ (x.mid y) X :=
  ⟨mem_mid hx.a hy.a, mem_mid hx.b hy.b, mem_mid hx.c hy.c, mem_mid hx.d hy.d⟩

theorem MM.mid {x y : M33 ℝ} {X : M33 TM} (hx : MM θ x X) (hy : MM θ y X) : MM θ (x.mid y) X :=
  ⟨mem_mid hx.p00 hy.p00, mem_mid hx.p01 hy.p01, mem_mid hx.p02 hy.p02, mem_mid hx.p10 hy.p10,
   mem_mid hx.p11 hy.p11, mem_mid hx.p12 hy.p12, mem_mid hx.p20 hy.p20, mem_mid hx.p21 hy.p21,
   mem_mid hx.p22 hy.p22⟩

theorem Vec5.add_zero (x : Vec5 ℝ) : x.add (fun _ => 0) = x := by
  simp [Vec5.add, V4.add]

theorem primal (hθ : |θ| ≤ 1) (B : Box) {t : ℝ} (ht : Mem θ t B.t) (h1 : B.ok1 = true) :
    ∃ v : Vec5 ℝ, M5 θ v B.V ∧
      ∀ c < 11, Evec (Fv B.i B.j B.k t v) (Cv B.i B.j B.k t v) (Wv v) t c = 0 := by
  let free : Fin 11 → Fin 5 × Fin 4 := fun b => B.free.getD b (0, 0)
  let v : (Fin 11 → ℝ) → Vec5 ℝ := fun h => (ctr5 θ B.v).add (off free h)
  have hK : (0:ℝ) < ((KI : Int) : ℝ) := by norm_num
  have hv : ∀ h : Fin 11 → ℝ, (∀ b, |h b| ≤ B.r / KI) → M5 θ (v h) B.V := by
    intro h hh
    refine Vec5.widen_mem (ctr5_mem _) fun s => ?_
    have := off_le free h hh (div_nonneg (Nat.cast_nonneg _) hK.le) s
    calc |off free h s| * KI ≤ ((11 : ℕ) * (B.r / KI)) * KI := mul_le_mul_of_nonneg_right this hK.le
      _ = ((11 * B.r : ℕ) : ℝ) := by rw [mul_assoc, div_mul_cancel₀ _ hK.ne']; push_cast; ring
  obtain ⟨h, hh, hE⟩ := kraw_check hθ (n := 11) h1
    (fun h c => Evec (Fv B.i B.j B.k t (v h)) (Cv B.i B.j B.k t (v h)) (Wv (v h)) t c)
    (fun h h' c b => Jcol ((Fv B.i B.j B.k t (v h)).mid (Fv B.i B.j B.k t (v h')))
      ((Cv B.i B.j B.k t (v h)).mid (Cv B.i B.j B.k t (v h'))) t (wel B.i B.j B.k (free b).1)
        (((v h).get (free b).1).mid ((v h').get (free b).1)) (free b).2 c)
    (by
      intro h h' _ _ c
      rw [slope, ← off_sum free h h' (fun s => Jcol ((Fv B.i B.j B.k t (v h)).mid (Fv B.i B.j B.k t (v h')))
        ((Cv B.i B.j B.k t (v h)).mid (Cv B.i B.j B.k t (v h'))) t (wel B.i B.j B.k s.1)
        (((v h).get s.1).mid ((v h').get s.1)) s.2 c)]
      refine sum_congr rfl fun s _ => ?_
      simp only [v, Vec5.add_get]
      congr 1; ring)
    (by
      intro h h' hh hh' c b
      have m := hv h hh
      have m' := hv h' hh'
      exact Jcol_mem hθ ((Fv_mem hθ _ _ _ ht m).mid (Fv_mem hθ _ _ _ ht m'))
        ((Cv_mem hθ _ _ _ ht m).mid (Cv_mem hθ _ _ _ ht m')) ht _ ((m.get _).mid (m'.get _)) _ _)
    (by
      intro c
      have e : v 0 = ctr5 θ B.v := by
        have : off free 0 = fun _ => 0 := by ext s; simp [off]
        simp only [v, this, Vec5.add_zero]
      simp only [e]
      have m := ctr5_mem (θ := θ) B.v
      exact Evec_mem hθ (Fv_mem hθ _ _ _ ht m) (Cv_mem hθ _ _ _ ht m) (Wv_mem hθ m) ht c)
  exact ⟨v h, hv h hh, fun c hc => hE ⟨c, hc⟩⟩

/-- existence of the function `f` of (C2): solution of the 18 equations -/
theorem dual (hθ : |θ| ≤ 1) (B : Box) {t : ℝ} (ht : Mem θ t B.t) {v : Vec5 ℝ} (hv : M5 θ v B.V)
    (h2 : B.ok2 = true) :
    ∃ s : Nat → ℝ, (∀ b, Mem θ (s b) (B.S b)) ∧ ∀ c < 18,
      ∑ b ∈ range 18, grow t (pairK B.i B.j B.k c) (pairX v B.a B.b B.a' B.b' c) (pairY v c) b * s b =
        ip (pairX v B.a B.b B.a' B.b' c) (pairY v c) := by
  have hK : (0:ℝ) < ((KI : Int) : ℝ) := by norm_num
  let A : ℕ → ℕ → ℝ := fun c b => grow t (pairK B.i B.j B.k c) (pairX v B.a B.b B.a' B.b' c) (pairY v c) b
  have hA : ∀ c b, Mem θ (A c b) (B.M c b) := fun c b =>
    grow_mem hθ ht _ (pairX_mem hv _ _ _ _ c) (pairY_mem hv c) b
  let s0 : ℕ → ℝ := fun b => ctr θ (B.s0 b)
  let n : ℕ → ℝ := fun c => ip (pairX v B.a B.b B.a' B.b' c) (pairY v c)
  let ex : (Fin 18 → ℝ) → ℕ → ℝ := fun h b => if hb : b < 18 then h ⟨b, hb⟩ else 0
  obtain ⟨h, hh, hE⟩ := kraw_check hθ (n := 18) h2
    (fun h c => ∑ b ∈ range 18, A c b * (s0 b + ex h b) - n c)
    (fun _ _ c b => A c b)
    (by
      intro h h' _ _ c
      rw [sub_sub_sub_cancel_right, ← sum_sub_distrib, sum_range]
      refine sum_congr rfl fun b _ => ?_
      simp only [ex, b.2, dif_pos]; ring)
    (fun _ _ _ _ c b => hA c b)
    (by
      intro c
      refine mem_sub ?_ (ip_mem hθ (pairX_mem hv _ _ _ _ _) (pairY_mem hv _))
      refine tsum_mem _ (fun b => A c b * (s0 b + ex 0 b)) (fun b => ?_) 18
      have : s0 b + ex 0 b = s0 b := by simp [ex]
      rw [this]
      exact mem_mul hθ (hA c b) (ctr_mem _))
  refine ⟨fun b => s0 b + ex h b, fun b => mem_widen (ctr_mem _) ?_, fun c hc => ?_⟩
  · have : |ex h b| ≤ B.rd / KI := by
      simp only [ex]; split_ifs with hb
      · exact hh _
      · simp only [abs_zero]; positivity
    rwa [le_div_iff₀ hK] at this
  · have := hE ⟨c, hc⟩
    simp only [] at this
    exact sub_eq_zero.1 this

end ThreeWell.Cert

import ThreeWell.Cert.EMem
import ThreeWell.Cert.ESlope
import ThreeWell.Cert.Primal

/-! Solutions of the systems in the scaled variables. -/

namespace ThreeWell.Cert

open Finset

variable {θ : ℝ}

/-- a linear system -/
theorem lin_solve (hθ : |θ| ≤ 1) {N : ℕ} {Y : List (List Int)} {A' : Nat → Nat → TM} {E' : Nat → TM} {r : Nat}
    (hok : krawOK N Y A' E' r N = true) (A : ℕ → ℕ → ℝ) (hA : ∀ c b, Mem θ (A c b) (A' c b))
    (s0 n : ℕ → ℝ) (h0 : ∀ c, Mem θ (∑ b ∈ range N, A c b * s0 b + n c) (E' c)) :
    ∃ s : ℕ → ℝ, (∀ b, ∃ d : ℝ, s b = s0 b + d ∧ |d| * KI ≤ r) ∧ ∀ c < N, ∑ b ∈ range N, A c b * s b + n c = 0 := by
  have hK : (0:ℝ) < ((KI : Int) : ℝ) := by norm_num
  let ex : (Fin N → ℝ) → ℕ → ℝ := fun h b => if hb : b < N then h ⟨b, hb⟩ else 0
  obtain ⟨h, hh, hE⟩ := kraw_check hθ (n := N) hok
    (fun h c => ∑ b ∈ range N, A c b * (s0 b + ex h b) + n c)
    (fun _ _ c b => A c b)
    (by
      intro h h' _ _ c
      rw [add_sub_add_right_eq_sub, ← sum_sub_distrib, sum_range]
      refine sum_congr rfl fun b _ => ?_
      simp only [ex, b.2, dif_pos]; ring)
    (fun _ _ _ _ c b => hA c b)
    (by
      intro c
      have : ∀ b, s0 b + ex 0 b = s0 b := by intro b; simp [ex]
      simp only [this]
      exact h0 c)
  refine ⟨fun b => s0 b + ex h b, fun b => ⟨ex h b, rfl, ?_⟩, fun c hc => hE ⟨c, hc⟩⟩
  have : |ex h b| ≤ r / KI := by
    simp only [ex]; split_ifs with hb
    · exact hh _
    · simp only [abs_zero]; positivity
  rwa [le_div_iff₀ hK] at this

theorem eprimal (hθ : |θ| ≤ 1) (B : EBox) {t : ℝ} (ht : Mem θ t B.t) (h1 : B.ok1 = true) :
    ∃ v : Vec5 ℝ, M5 θ v B.V ∧
      ∀ c < 11, eE (eF B.i B.j B.k t v) (eCv B.i B.j B.k t v) (eWv t v) (eT B.i B.j B.k v) c = 0 := by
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
    (fun h c => eE (eF B.i B.j B.k t (v h)) (eCv B.i B.j B.k t (v h)) (eWv t (v h)) (eT B.i B.j B.k (v h)) c)
    (fun h h' c b => eJ ((eF B.i B.j B.k t (v h)).mid (eF B.i B.j B.k t (v h')))
      ((eCv B.i B.j B.k t (v h)).mid (eCv B.i B.j B.k t (v h'))) t (wel B.i B.j B.k (free b).1)
        (((v h).get (free b).1).mid ((v h').get (free b).1)) (free b).2 c)
    (by
      intro h h' _ _ c
      rw [eslope, ← off_sum free h h' (fun s => eJ ((eF B.i B.j B.k t (v h)).mid (eF B.i B.j B.k t (v h')))
        ((eCv B.i B.j B.k t (v h)).mid (eCv B.i B.j B.k t (v h'))) t (wel B.i B.j B.k s.1)
        (((v h).get s.1).mid ((v h').get s.1)) s.2 c)]
      refine sum_congr rfl fun s _ => ?_
      simp only [v, Vec5.add_get]
      congr 1; ring)
    (by
      intro h h' hh hh' c b
      have m := hv h hh
      have m' := hv h' hh'
      exact eJ_mem hθ ((eF_mem hθ ht m _ _ _).mid (eF_mem hθ ht m' _ _ _))
        ((eCv_mem hθ ht m _ _ _).mid (eCv_mem hθ ht m' _ _ _)) ht _ ((m.get _).mid (m'.get _)) _ _)
    (by
      intro c
      have e : v 0 = ctr5 θ B.v := by
        have : off free 0 = fun _ => 0 := by ext s; simp [off]
        simp only [v, this, Vec5.add_zero]
      simp only [e]
      have m := ctr5_mem (θ := θ) B.v
      exact eE_mem hθ (eF_mem hθ ht m _ _ _) (eCv_mem hθ ht m _ _ _) (eWv_mem hθ ht m) (eT_mem hθ m _ _ _) c)
  exact ⟨v h, hv h hh, fun c hc => hE ⟨c, hc⟩⟩

/-- the linear forms `ℓ_l` -/
theorem eline (hθ : |θ| ≤ 1) (B : EBox) {v : Vec5 ℝ} (hv : M5 θ v B.V) (h : B.okn = true) :
    ∃ z : ℕ → ℝ, (∀ b, Mem θ (z b) (B.Z b)) ∧
      ∀ c < 5, ∑ b ∈ range 6, lrow (wel B.i B.j B.k c) (v.get c) b * z b = 0 := by
  let A : ℕ → ℕ → ℝ := fun c b => lrow (wel B.i B.j B.k c) (v.get c) b
  have hA : ∀ c b, Mem θ (A c b) (B.A c b) := fun c b => lrow_mem _ (hv.get c) b
  obtain ⟨s, hs, hE⟩ := lin_solve hθ (N := 5) h (fun c b => A c (sk B.nf b)) (fun c b => hA _ _)
    (fun b => ctr θ (B.z0 b)) (fun c => A c B.nf)
    (fun c => mem_add (tsum_mem _ _ (fun b => mem_mul hθ (hA _ _) (ctr_mem _)) 5) (hA _ _))
  refine ⟨insv B.nf 1 s, insv_mem _ mem_one fun b => ?_, fun c hc => ?_⟩
  · obtain ⟨d, e, hd⟩ := hs b
    rw [e]; exact mem_widen (ctr_mem _) hd
  · rw [sum_insv B.nf B.nf.2, mul_one]; exact hE c hc

/-- the forms `g_l` -/
theorem edual (hθ : |θ| ≤ 1) (B : EBox) {t : ℝ} (ht : Mem θ t B.t) {v : Vec5 ℝ} (hv : M5 θ v B.V)
    {z : ℕ → ℝ} (hz : ∀ b, Mem θ (z b) (B.Z b)) (h2 : B.ok2 = true) :
    ∃ s : ℕ → ℝ, (∀ b, Mem θ (s b) (B.S b)) ∧ ∀ c < 18,
      ∑ m ∈ range 19, erow t (pairK B.i B.j B.k c) (pairX v B.a B.b B.a' B.b' c) (pairY v c) m * s m +
      ∑ m ∈ range 19, drow t (pairK B.i B.j B.k c) (pairX v B.a B.b B.a' B.b' c) (pairY v c) m * kv z m = 0 := by
  have hx := fun c => pairX_mem hv B.a B.b B.a' B.b' c
  have hy := fun c => pairY_mem hv c
  let A : ℕ → ℕ → ℝ := fun c b => erow t (pairK B.i B.j B.k c) (pairX v B.a B.b B.a' B.b' c) (pairY v c) b
  have hA : ∀ c b, Mem θ (A c b) (B.M c b) := fun c b => erow_mem hθ (hx c) (hy c) ht _ b
  let n : ℕ → ℝ := fun c =>
    ∑ m ∈ range 19, drow t (pairK B.i B.j B.k c) (pairX v B.a B.b B.a' B.b' c) (pairY v c) m * kv z m
  obtain ⟨s, hs, hE⟩ := lin_solve hθ (N := 18) h2 (fun c b => A c (sk B.kz b)) (fun c b => hA _ _)
    (fun b => ctr θ (B.s0 b)) n
    (fun c => mem_add (tsum_mem _ _ (fun b => mem_mul hθ (hA _ _) (ctr_mem _)) 18)
      (tsum_mem _ _ (fun b => mem_mul hθ (drow_mem hθ (hx c) (hy c) ht _ b) (kv_mem hθ hz b)) 19))
  refine ⟨insv B.kz 0 s, insv_mem _ mem_zero fun b => ?_, fun c hc => ?_⟩
  · obtain ⟨d, e, hd⟩ := hs b
    rw [e]; exact mem_widen (ctr_mem _) hd
  · rw [sum_insv B.kz B.kz.2, mul_zero, add_zero]; exact hE c hc

end ThreeWell.Cert

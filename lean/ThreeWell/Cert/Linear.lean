import ThreeWell.Cert.Check
import ThreeWell.Cert.Kraw

/-! Soundness of the linear algebra part of the checker. -/

namespace ThreeWell.Cert

variable {θ : ℝ}

theorem lsum_mem (row : List Int) (f : Nat → TM) (x : Nat → ℝ) (c : Nat)
    (h : ∀ i, c ≤ i → i < c + row.length → Mem θ (x i) (f i)) :
    Mem θ (∑ i ∈ Finset.range row.length, (row.getD i 0 : ℝ) * x (c + i)) (lsum row f c) := by
  induction row generalizing c with
  | nil => simpa [lsum] using mem_zero
  | cons n ns ih =>
    rw [List.length_cons, Finset.sum_range_succ', add_comm, lsum]
    refine mem_add ?_ ?_
    · simpa using mem_smul n (h c le_rfl (by simp))
    · have := ih (c + 1) (fun i h1 h2 => h i (by omega) (by simp only [List.length_cons]; omega))
      convert this using 2 with i
      rw [List.getD_cons_succ]; congr 2; omega

theorem lsum_mem_fin {n : ℕ} (row : List Int) (hr : row.length = n) (f : Nat → TM) (x : Fin n → ℝ)
    (h : ∀ i : Fin n, Mem θ (x i) (f i)) : Mem θ (∑ i : Fin n, (row.getD i 0 : ℝ) * x i) (lsum row f 0) := by
  have := lsum_mem (θ := θ) row f (fun i => if h : i < n then x ⟨i, h⟩ else 0) 0 (by
    intro i _ hi
    have hi' : i < n := by omega
    simpa [hi'] using h ⟨i, hi'⟩)
  rw [hr] at this
  convert this using 1
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem tsum_mem (f : Nat → TM) (x : Nat → ℝ) (h : ∀ i, Mem θ (x i) (f i)) (n : ℕ) :
    Mem θ (∑ i ∈ Finset.range n, x i) (tsum f n) := by
  induction n with
  | zero => simpa [tsum] using mem_zero
  | succ n ih => rw [Finset.sum_range_succ, add_comm, tsum]; exact mem_add (h n) ih

theorem d30_mem : Mem θ (1073741824 : ℝ) D30 := by
  have := mem_smul (θ := θ) Q30 mem_one
  have e : ((Q30 : Int) : ℝ) * 1 = 1073741824 := by norm_num
  rw [e] at this; exact this

theorem rowdev_sound (hθ : |θ| ≤ 1) {n : ℕ} (row : List Int) (hr : row.length = n) (A : Nat → Nat → TM)
    (x : Fin n → Fin n → ℝ) (h : ∀ c b : Fin n, Mem θ (x c b) (A c b)) (a : Fin n) :
    (∑ b : Fin n, |(∑ c : Fin n, (row.getD c 0 : ℝ) * x c b) - if a = b then 1073741824 else 0|) * KI ≤
      rowdev row A a n := by
  have key : ∀ k, k ≤ n → (∑ b ∈ Finset.range k, (if hb : b < n then
      |(∑ c : Fin n, (row.getD c 0 : ℝ) * x c ⟨b, hb⟩) - if a = ⟨b, hb⟩ then 1073741824 else 0| else 0)) * KI ≤
      rowdev row A a k := by
    intro k
    induction k with
    | zero => intro _; simp [rowdev]
    | succ k ih =>
      intro hk
      have hb : k < n := hk
      rw [Finset.sum_range_succ, add_mul, dif_pos hb, rowdev, Nat.cast_add, add_comm]
      refine add_le_add ?_ (ih (by omega))
      refine mem_bd hθ (mem_sub (lsum_mem_fin row hr _ _ fun c => h c ⟨k, hb⟩) ?_)
      by_cases hab : a = ⟨k, hb⟩
      · have : Nat.beq a k = true := by rw [Nat.beq_eq]; rw [hab]
        rw [if_pos hab, this]; exact d30_mem
      · have : Nat.beq a k = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; intro h; exact hab (Fin.ext h)
        rw [if_neg hab, this]; exact mem_zero
  have := key n le_rfl
  rw [Finset.sum_range] at this
  convert this using 3 with b
  simp

theorem krawOK_row {n : ℕ} {Y : List (List Int)} {A : Nat → Nat → TM} {E : Nat → TM} {r : Nat} :
    ∀ k, krawOK n Y A E r k = true → ∀ a < k, (Y.getD a []).length = n ∧
      rowdev (Y.getD a []) A a n * 8 ≤ 7 * (1073741824 * 72057594037927936) ∧
      (lsum (Y.getD a []) E 0).bd * 8 ≤ r * 1073741824 := by
  intro k
  induction k with
  | zero => intro _ a ha; omega
  | succ k ih =>
    intro h a ha
    simp only [krawOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · exact ih h4 a h
    · exact ⟨h1, h2, h3⟩

/-- Soundness of `krawOK`. -/
theorem kraw_check (hθ : |θ| ≤ 1) {n : ℕ} {Y : List (List Int)} {A : Nat → Nat → TM} {E0 : Nat → TM} {r : Nat}
    (hok : krawOK n Y A E0 r n = true) (E : (Fin n → ℝ) → Fin n → ℝ)
    (J : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hJ : ∀ h h' : Fin n → ℝ, (∀ b, |h b| ≤ r / KI) → (∀ b, |h' b| ≤ r / KI) → ∀ a,
      E h a - E h' a = ∑ b, J h h' a b * (h b - h' b))
    (hA : ∀ h h' : Fin n → ℝ, (∀ b, |h b| ≤ r / KI) → (∀ b, |h' b| ≤ r / KI) → ∀ c b : Fin n,
      Mem θ (J h h' c b) (A c b))
    (h0 : ∀ c : Fin n, Mem θ (E 0 c) (E0 c)) :
    ∃ h : Fin n → ℝ, (∀ b, |h b| ≤ r / KI) ∧ ∀ a, E h a = 0 := by
  have hrow := krawOK_row n hok
  have hK : (0:ℝ) < KI := by norm_num
  have hK' : ((KI : Int) : ℝ) = 72057594037927936 := by norm_num
  have cast : ∀ a b : Fin n, ((((Y.getD a []).getD b 0 : Int) : ℝ)) = (Y.getD a []).getD b 0 := fun _ _ => rfl
  refine kraw (fun a c => ((Y.getD a []).getD c 0 : ℝ) / 1073741824) E J (q := 7 / 8) (by positivity)
    (by norm_num) (by norm_num) hJ ?_ ?_
  · intro h h' hh hh' a
    obtain ⟨l, d, -⟩ := hrow a a.2
    have s := rowdev_sound hθ _ l A (J h h') (hA h h' hh hh') a
    have d' : (rowdev (Y.getD a []) A a n : ℝ) * 8 ≤ 7 * (1073741824 * 72057594037927936) := by exact_mod_cast d
    have e : ∑ b, |(if a = b then 1 else 0) - ∑ c : Fin n, ((Y.getD a []).getD c 0 : ℝ) / 1073741824 * J h h' c b| =
        (∑ b : Fin n, |(∑ c : Fin n, ((Y.getD a []).getD c 0 : ℝ) * J h h' c b) -
          if a = b then 1073741824 else 0|) / 1073741824 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [abs_sub_comm, ← abs_of_pos (show (0:ℝ) < 1073741824 by norm_num), ← abs_div,
        abs_of_pos (show (0:ℝ) < 1073741824 by norm_num), sub_div, Finset.sum_div]
      congr 2
      · exact Finset.sum_congr rfl fun c _ => by ring
      · split_ifs <;> norm_num
    rw [e, div_le_iff₀ (by norm_num)]
    rw [hK'] at s
    linarith
  · intro a
    obtain ⟨l, -, d⟩ := hrow a a.2
    have s := mem_bd hθ (lsum_mem_fin (θ := θ) _ l E0 (E 0) h0)
    have d' : ((lsum (Y.getD a []) E0 0).bd : ℝ) * 8 ≤ r * 1073741824 := by exact_mod_cast d
    have e : ∑ c : Fin n, ((Y.getD a []).getD c 0 : ℝ) / 1073741824 * E 0 c =
        (∑ c : Fin n, ((Y.getD a []).getD c 0 : ℝ) * E 0 c) / 1073741824 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 1073741824 by norm_num), div_le_iff₀ (by norm_num)]
    have : (1 - 7 / 8) * (r / KI) * 1073741824 = (r * 1073741824 / 8) / ((KI : Int) : ℝ) := by ring
    rw [this, le_div_iff₀ hK]
    refine s.trans ?_
    linarith

end ThreeWell.Cert

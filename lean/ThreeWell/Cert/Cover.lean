import ThreeWell.Cert.Sound

/-! Many boxes. -/

namespace ThreeWell.Cert

def isz : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem isz_eq {n : Int} (h : isz n = true) : n = 0 := by
  unfold isz at h; split at h <;> simp_all

/-- the intervals of the boxes form a chain that covers `(a, b]` (scaled numbers) -/
noncomputable def cov (b : Int) : Int → List Box → Bool
  | a, [] => Int.ble' b a
  | a, B :: L => Int.ble' (B.t.c0 - B.t.c1) a && (Int.blt' 0 B.t.c1 && (isz B.t.c2 && (isz B.t.c3 &&
      (isz B.t.c4 && cov b (B.t.c0 + B.t.c1) L))))

theorem cov_sound (AF : ZeroOneLaw) (b : Int) (L : List Box) (hL : ∀ B ∈ L, B.ok = true) :
    ∀ a : Int, cov b a L = true → ∀ t : ℝ, 0 < t → (a : ℝ) < t * KI → t * KI ≤ b →
      ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  induction L with
  | nil =>
    intro a h t _ h1 h2
    simp only [cov, Int.ble'_eq_true] at h
    have : (b : ℝ) ≤ a := by exact_mod_cast h
    exact absurd (h1.trans_le (h2.trans this)) (lt_irrefl _)
  | cons B L ih =>
    intro a h t h0 h1 h2
    simp only [cov, Bool.and_eq_true, Int.ble'_eq_true, Int.blt'_eq_true] at h
    obtain ⟨c1, c2, c3, c4, c5, h⟩ := h
    by_cases h3 : t * KI ≤ (B.t.c0 + B.t.c1 : Int)
    · refine box_theorem AF B (hL B (by simp)) ⟨isz_eq c3, isz_eq c4, isz_eq c5⟩ c2 h0 ?_
      have c1' : ((B.t.c0 : ℝ) - B.t.c1) ≤ a := by exact_mod_cast c1
      rw [Int.cast_add] at h3
      generalize ((KI : Int) : ℝ) = k at *
      rw [abs_le]; constructor <;> linarith
    · exact ih (fun B' h' => hL B' (by simp [h'])) _ h t h0 (lt_of_not_ge h3) h2

end ThreeWell.Cert

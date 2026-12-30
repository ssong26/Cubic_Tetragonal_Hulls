import ThreeWell.Cert.Sound
import ThreeWell.Cert.Box2

namespace ThreeWell.Cert

set_option maxRecDepth 100000

theorem box2_ok1 : box2.ok1 = true := by decide +kernel
theorem box2_ok2 : box2.ok2 = true := by decide +kernel
theorem box2_ok3 : box2.ok3 = true := by decide +kernel
theorem box2_ok4 : box2.ok4 = true := by decide +kernel
theorem box2_ok5 : box2.ok5 = true := by decide +kernel
theorem box2_ok6 : box2.ok6 = true := by decide +kernel

theorem box2_ok : box2.ok = true := by
  rw [Box.ok, box2_ok1, box2_ok2, box2_ok3, box2_ok4, box2_ok5, box2_ok6]; rfl

/-- For `1.991 ≤ t ≤ 2.009`: a point of `K^pc` outside `K^qc`, under the zero–one law. -/
theorem near_two (AF : ZeroOneLaw) {t : ℝ} (h1 : 1.991 ≤ t) (h2 : t ≤ 2.009) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  refine box_theorem AF box2 box2_ok ⟨rfl, rfl, rfl⟩ (by decide) (by linarith) ?_
  have e1 : ((box2.t.c0 : Int) : ℝ) = 2 * 72057594037927936 := by simp [box2]; norm_num
  have e2 : (72057594037927936 : ℝ) * 0.009 ≤ ((box2.t.c1 : Int) : ℝ) := by simp [box2]; norm_num
  have e3 : ((KI : Int) : ℝ) = 72057594037927936 := by norm_num
  rw [e1, e3, abs_le]
  constructor <;> linarith

theorem two (AF : ZeroOneLaw) : qcHull (K 2) ≠ pcHull (K 2) := by
  obtain ⟨M, h1, h2⟩ := near_two AF (t := 2) (by norm_num) (by norm_num)
  exact fun h => h2 (h ▸ h1)

end ThreeWell.Cert

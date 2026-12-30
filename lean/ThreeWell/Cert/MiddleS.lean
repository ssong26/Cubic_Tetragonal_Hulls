import ThreeWell.Cert.Cover
import ThreeWell.Cert.BoxesS0
import ThreeWell.Cert.BoxesS1

namespace ThreeWell.Cert

theorem covS0 : cov 1369085160439012 136909428672063 listS0 = true := by decide +kernel

theorem covS1 : cov 3646114258319154 1369085160439012 listS1 = true := by decide +kernel

/-- `0.0019 < t ≤ 0.0506` -/
theorem middleS (AF : ZeroOneLaw) {t : ℝ} (h1 : 0.0019 < t) (h2 : t ≤ 0.0506) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  have h0 : 0 < t := by linarith
  have i1 : ((136909428672063 : Int) : ℝ) < t * KI := by push_cast; linarith
  have i2 : t * KI ≤ ((3646114258319154 : Int) : ℝ) := by push_cast; linarith
  rcases le_or_gt (t * KI) ((1369085160439012 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listS0 listS0_ok _ covS0 t h0 i1 h
  exact cov_sound AF _ listS1 listS1_ok _ covS1 t h0 i1 i2

end ThreeWell.Cert

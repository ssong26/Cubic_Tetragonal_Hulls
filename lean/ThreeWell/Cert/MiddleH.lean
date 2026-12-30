import ThreeWell.Cert.Cover
import ThreeWell.Cert.BoxesH0
import ThreeWell.Cert.BoxesH1
import ThreeWell.Cert.BoxesH2
import ThreeWell.Cert.BoxesH3
import ThreeWell.Cert.BoxesH4

namespace ThreeWell.Cert

theorem covH0 : cov 1169945774048122912 789390942685500538 listH0 = true := by decide +kernel

theorem covH1 : cov 1835755917359664592 1169945774048122912 listH1 = true := by decide +kernel

theorem covH2 : cov 2906467104006030272 1835755917359664592 listH2 = true := by decide +kernel

theorem covH3 : cov 4623465868583153536 2906467104006030272 listH3 = true := by decide +kernel

theorem covH4 : cov 7241788200811757568 4623465868583153536 listH4 = true := by decide +kernel

/-- `10.955 < t ≤ 100.5` -/
theorem middleH (AF : ZeroOneLaw) {t : ℝ} (h1 : 10.955 < t) (h2 : t ≤ 100.5) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  have h0 : 0 < t := by linarith
  have i1 : ((789390942685500538 : Int) : ℝ) < t * KI := by push_cast; linarith
  have i2 : t * KI ≤ ((7241788200811757568 : Int) : ℝ) := by push_cast; linarith
  rcases le_or_gt (t * KI) ((1169945774048122912 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listH0 listH0_ok _ covH0 t h0 i1 h
  rcases le_or_gt (t * KI) ((1835755917359664592 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listH1 listH1_ok _ covH1 t h0 i1 h
  rcases le_or_gt (t * KI) ((2906467104006030272 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listH2 listH2_ok _ covH2 t h0 i1 h
  rcases le_or_gt (t * KI) ((4623465868583153536 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listH3 listH3_ok _ covH3 t h0 i1 h
  exact cov_sound AF _ listH4 listH4_ok _ covH4 t h0 i1 i2

end ThreeWell.Cert

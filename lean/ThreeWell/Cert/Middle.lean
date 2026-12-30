import ThreeWell.Cert.Cover
import ThreeWell.Cert.BoxesA0
import ThreeWell.Cert.BoxesA1
import ThreeWell.Cert.BoxesA2
import ThreeWell.Cert.BoxesA3
import ThreeWell.Cert.BoxesA4
import ThreeWell.Cert.BoxesC0
import ThreeWell.Cert.BoxesC1
import ThreeWell.Cert.BoxesC2
import ThreeWell.Cert.BoxesC3
import ThreeWell.Cert.BoxesC4

namespace ThreeWell.Cert

theorem covA0 : cov 8844568230753104 3638908498915360 listA0 = true := by decide +kernel

theorem covA1 : cov 26713059692365902 8844568230753104 listA1 = true := by decide +kernel

theorem covA2 : cov 39217167927616083 26713059692365902 listA2 = true := by decide +kernel

theorem covA3 : cov 54853827294700328 39217167927616083 listA3 = true := by decide +kernel

theorem covA4 : cov 61429098917333566 54853827294700328 listA4 = true := by decide +kernel

/-- `0.0505 < t ≤ 0.8525` -/
theorem middleA (AF : ZeroOneLaw) {t : ℝ} (h1 : 0.0505 < t) (h2 : t ≤ 0.8525) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  have h0 : 0 < t := by linarith
  have i1 : ((3638908498915360 : Int) : ℝ) < t * KI := by push_cast; linarith
  have i2 : t * KI ≤ ((61429098917333566 : Int) : ℝ) := by push_cast; linarith
  rcases le_or_gt (t * KI) ((8844568230753104 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listA0 listA0_ok _ covA0 t h0 i1 h
  rcases le_or_gt (t * KI) ((26713059692365902 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listA1 listA1_ok _ covA1 t h0 i1 h
  rcases le_or_gt (t * KI) ((39217167927616083 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listA2 listA2_ok _ covA2 t h0 i1 h
  rcases le_or_gt (t * KI) ((54853827294700328 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listA3 listA3_ok _ covA3 t h0 i1 h
  exact cov_sound AF _ listA4 listA4_ok _ covA4 t h0 i1 i2

theorem covC0 : cov 103802476796331506 85027960964754964 listC0 = true := by decide +kernel

theorem covC1 : cov 138194085711122251 103802476796331506 listC1 = true := by decide +kernel

theorem covC2 : cov 221756870934290949 138194085711122251 listC2 = true := by decide +kernel

theorem covC3 : cov 413160372110404128 221756870934290949 listC3 = true := by decide +kernel

theorem covC4 : cov 789751230655690179 413160372110404128 listC4 = true := by decide +kernel

/-- `1.18 < t ≤ 10.96` -/
theorem middleC (AF : ZeroOneLaw) {t : ℝ} (h1 : 1.18 < t) (h2 : t ≤ 10.96) :
    ∃ M, M ∈ pcHull (K t) \ qcHull (K t) := by
  have h0 : 0 < t := by linarith
  have i1 : ((85027960964754964 : Int) : ℝ) < t * KI := by push_cast; linarith
  have i2 : t * KI ≤ ((789751230655690179 : Int) : ℝ) := by push_cast; linarith
  rcases le_or_gt (t * KI) ((103802476796331506 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listC0 listC0_ok _ covC0 t h0 i1 h
  rcases le_or_gt (t * KI) ((138194085711122251 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listC1 listC1_ok _ covC1 t h0 i1 h
  rcases le_or_gt (t * KI) ((221756870934290949 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listC2 listC2_ok _ covC2 t h0 i1 h
  rcases le_or_gt (t * KI) ((413160372110404128 : Int) : ℝ) with h | i1
  · exact cov_sound AF _ listC3 listC3_ok _ covC3 t h0 i1 h
  exact cov_sound AF _ listC4 listC4_ok _ covC4 t h0 i1 i2

end ThreeWell.Cert

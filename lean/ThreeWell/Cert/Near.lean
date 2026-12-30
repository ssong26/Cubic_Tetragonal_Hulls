import ThreeWell.Cert.ESound
import ThreeWell.Cert.EP0
import ThreeWell.Cert.EP1
import ThreeWell.Cert.EP2
import ThreeWell.Cert.EP3
import ThreeWell.Cert.EP4
import ThreeWell.Cert.EP5
import ThreeWell.Cert.EP6
import ThreeWell.Cert.EN0
import ThreeWell.Cert.EN1
import ThreeWell.Cert.EN2
import ThreeWell.Cert.EN3
import ThreeWell.Cert.EN4
import ThreeWell.Cert.EN5

/-! `t` near `1`. -/

namespace ThreeWell.Cert

theorem nearP (AF : ZeroOneLaw) {e : ℝ} (h1 : 0 < e) (h2 : e ≤ 0.1805) :
    ∃ M, M ∈ pcHull (K (1 + e)) \ qcHull (K (1 + e)) := by
  have h0 : 0 < 1 + e := by linarith
  rcases le_or_gt e (0.02857) with h | h
  · refine ebox_theorem AF eP0 eP0_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP0] at h, fun _ => h1⟩ ?_
    simp only [eP0]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (0.05755) with h | h
  · refine ebox_theorem AF eP1 eP1_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP1] at h, fun _ => h1⟩ ?_
    simp only [eP1]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (0.087017) with h | h
  · refine ebox_theorem AF eP2 eP2_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP2] at h, fun _ => h1⟩ ?_
    simp only [eP2]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (0.11698) with h | h
  · refine ebox_theorem AF eP3 eP3_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP3] at h, fun _ => h1⟩ ?_
    simp only [eP3]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (0.147448) with h | h
  · refine ebox_theorem AF eP4 eP4_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP4] at h, fun _ => h1⟩ ?_
    simp only [eP4]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (0.178428) with h | h
  · refine ebox_theorem AF eP5 eP5_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP5] at h, fun _ => h1⟩ ?_
    simp only [eP5]; rw [abs_le]; push_cast; constructor <;> linarith
  · refine ebox_theorem AF eP6 eP6_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun h => by simp [eP6] at h, fun _ => h1⟩ ?_
    simp only [eP6]; rw [abs_le]; push_cast; constructor <;> linarith

theorem nearN (AF : ZeroOneLaw) {e : ℝ} (h1 : -0.1479 ≤ e) (h2 : e < 0) :
    ∃ M, M ∈ pcHull (K (1 + e)) \ qcHull (K (1 + e)) := by
  have h0 : 0 < 1 + e := by linarith
  rcases le_or_gt e (-0.140914) with h | h
  · refine ebox_theorem AF eN5 eN5_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun _ => h2, fun h => by simp [eN5] at h⟩ ?_
    simp only [eN5]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (-0.113705) with h | h
  · refine ebox_theorem AF eN4 eN4_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun _ => h2, fun h => by simp [eN4] at h⟩ ?_
    simp only [eN4]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (-0.086953) with h | h
  · refine ebox_theorem AF eN3 eN3_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun _ => h2, fun h => by simp [eN3] at h⟩ ?_
    simp only [eN3]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (-0.057479) with h | h
  · refine ebox_theorem AF eN2 eN2_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun _ => h2, fun h => by simp [eN2] at h⟩ ?_
    simp only [eN2]; rw [abs_le]; push_cast; constructor <;> linarith
  rcases le_or_gt e (-0.0285) with h | h
  · refine ebox_theorem AF eN1 eN1_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun _ => h2, fun h => by simp [eN1] at h⟩ ?_
    simp only [eN1]; rw [abs_le]; push_cast; constructor <;> linarith
  · refine ebox_theorem AF eN0 eN0_ok ⟨rfl, rfl, rfl⟩ (by decide) h0 ⟨fun _ => h2, fun h => by simp [eN0] at h⟩ ?_
    simp only [eN0]; rw [abs_le]; push_cast; constructor <;> linarith

end ThreeWell.Cert

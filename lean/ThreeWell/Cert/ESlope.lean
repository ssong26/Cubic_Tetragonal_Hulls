import ThreeWell.Cert.EGen
import ThreeWell.Cert.Slope

/-! The slopes of the system (4.3), and the linear algebra with an inserted unknown. -/

namespace ThreeWell.Cert

open Finset

def elin (F C D Q : M33 ℝ) (τ n : ℝ) : Nat → ℝ := vec11 (msub (cofB D F) Q) (col0 D C + col0 F Q - four τ) n

theorem elin_wsum {ι : Type} [DecidableEq ι] (s : Finset ι) (δ : ι → ℝ) (D Q : ι → M33 ℝ) (τ n : ι → ℝ)
    (F C : M33 ℝ) (c : Nat) :
    ∑ i ∈ s, δ i * elin F C (D i) (Q i) (τ i) (n i) c =
      elin F C (wsum s δ D) (wsum s δ Q) (∑ i ∈ s, δ i * τ i) (∑ i ∈ s, δ i * n i) c := by
  induction s using Finset.induction_on with
  | empty =>
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> simp [elin, vec11, msub, cofB, col0, wsum, four]
  | insert a s ha ih =>
    rw [sum_insert ha, ih]
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
      simp only [elin, vec11, msub, cofB, col0, wsum, sum_insert ha, four] <;> ring

theorem eE_diff (F C F' C' : M33 ℝ) (w w' T T' : ℝ) (c : Nat) :
    eE F C w T c - eE F' C' w' T' c =
      elin (F.mid F') (C.mid C') (msub F F') (msub C C') (T - T') (w - w') c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
    simp only [eE, elin, vec11, msub, cofM, cofB, col0, M33.mid, four] <;> ring

theorem eX_diff (e : ℝ) (l : Nat) (x y : V4 ℝ) : msub (eX e l x x) (eX e l y y) =
    wsum (univ : Finset (Fin 4)) (fun a => x.get a - y.get a)
      (fun a => madd (eX e l (unit a) (x.mid y)) (eX e l (unit a) (x.mid y))) := by
  rcases l with _ | _ | l <;>
  · simp only [msub, eX, eB, eB0, eB1, eW, eav, ms, pick, dgn, wsum, madd, V4.mid, Fin.sum_univ_four, unit, V4.get,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, M33.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem eC_diff (e : ℝ) (l : Nat) (x y : V4 ℝ) : msub (eC e l x x) (eC e l y y) =
    wsum (univ : Finset (Fin 4)) (fun a => x.get a - y.get a)
      (fun a => madd (eC e l (unit a) (x.mid y)) (eC e l (unit a) (x.mid y))) := by
  rcases l with _ | _ | l <;>
  · simp only [msub, eC, eA, eB, eB0, eB1, trs, ll, ms, pick, dgn, wsum, madd, V4.mid, Fin.sum_univ_four, unit,
      V4.get, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      M33.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem eW_diff (e : ℝ) (x y : V4 ℝ) : eW e x x - eW e y y =
    ∑ a : Fin 4, (x.get a - y.get a) * (eW e (unit a) (x.mid y) + eW e (unit a) (x.mid y)) := by
  simp only [eW, eav, V4.mid, Fin.sum_univ_four, V4.get, unit, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

theorem esq_diff (l : Nat) (x y : V4 ℝ) : esq l x x - esq l y y =
    ∑ a : Fin 4, (x.get a - y.get a) * (esq l (unit a) (x.mid y) + esq l (unit a) (x.mid y)) := by
  rcases l with _ | _ | l <;>
  · simp only [esq, V4.mid, Fin.sum_univ_four, V4.get, unit, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    ring

theorem eslope (i j k : Nat) (e : ℝ) (v v' : Vec5 ℝ) (c : Nat) :
    eE (eF i j k e v) (eCv i j k e v) (eWv e v) (eT i j k v) c -
      eE (eF i j k e v') (eCv i j k e v') (eWv e v') (eT i j k v') c =
      ∑ s : Fin 5 × Fin 4, ((v.get s.1).get s.2 - (v'.get s.1).get s.2) *
        eJ ((eF i j k e v).mid (eF i j k e v')) ((eCv i j k e v).mid (eCv i j k e v')) e (wel i j k s.1)
          ((v.get s.1).mid (v'.get s.1)) s.2 c := by
  have eJ_eq : ∀ (F C : M33 ℝ) (l : Nat) (y : V4 ℝ) (a : Nat), eJ F C e l y a c =
      elin F C (madd (eX e l (unit a) y) (eX e l (unit a) y)) (madd (eC e l (unit a) y) (eC e l (unit a) y))
        (esq l (unit a) y + esq l (unit a) y) (eW e (unit a) y + eW e (unit a) y) c := fun _ _ _ _ _ => rfl
  simp only [eJ_eq]
  rw [elin_wsum, eE_diff]
  have hF : msub (eF i j k e v) (eF i j k e v') =
      wsum (univ : Finset (Fin 5 × Fin 4)) (fun s => (v.get s.1).get s.2 - (v'.get s.1).get s.2)
        (fun s => madd (eX e (wel i j k s.1) (unit s.2) ((v.get s.1).mid (v'.get s.1)))
          (eX e (wel i j k s.1) (unit s.2) ((v.get s.1).mid (v'.get s.1)))) := by
    rw [eF, eF, msub_sum5]
    simp only [eX_diff]
    exact sum5_wsum (fun m a => (v.get m).get a - (v'.get m).get a)
      (fun m a => madd (eX e (wel i j k m) (unit a) ((v.get m).mid (v'.get m)))
          (eX e (wel i j k m) (unit a) ((v.get m).mid (v'.get m)))) _ (fun m => rfl)
  have hC : msub (eCv i j k e v) (eCv i j k e v') =
      wsum (univ : Finset (Fin 5 × Fin 4)) (fun s => (v.get s.1).get s.2 - (v'.get s.1).get s.2)
        (fun s => madd (eC e (wel i j k s.1) (unit s.2) ((v.get s.1).mid (v'.get s.1)))
          (eC e (wel i j k s.1) (unit s.2) ((v.get s.1).mid (v'.get s.1)))) := by
    rw [eCv, eCv, msub_sum5]
    simp only [eC_diff]
    exact sum5_wsum (fun m a => (v.get m).get a - (v'.get m).get a)
      (fun m a => madd (eC e (wel i j k m) (unit a) ((v.get m).mid (v'.get m)))
          (eC e (wel i j k m) (unit a) ((v.get m).mid (v'.get m)))) _ (fun m => rfl)
  have hW : eWv e v - eWv e v' = ∑ s : Fin 5 × Fin 4, ((v.get s.1).get s.2 - (v'.get s.1).get s.2) *
      (eW e (unit s.2) ((v.get s.1).mid (v'.get s.1)) + eW e (unit s.2) ((v.get s.1).mid (v'.get s.1))) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    simp only [← eW_diff]
    simp only [eWv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl]
    ring
  have hT : eT i j k v - eT i j k v' = ∑ s : Fin 5 × Fin 4, ((v.get s.1).get s.2 - (v'.get s.1).get s.2) *
      (esq (wel i j k s.1) (unit s.2) ((v.get s.1).mid (v'.get s.1)) +
        esq (wel i j k s.1) (unit s.2) ((v.get s.1).mid (v'.get s.1))) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    simp only [← esq_diff]
    simp only [eT, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl]
    ring
  rw [hF, hC, hW, hT]

/-- insertion of a prescribed unknown -/
theorem sum_insv {N : ℕ} (n : ℕ) (hn : n < N + 1) (x : ℝ) (s : Nat → ℝ) (f : Nat → ℝ) :
    ∑ b ∈ range (N + 1), f b * insv n x s b = ∑ b ∈ range N, f (sk n b) * s b + f n * x := by
  rw [sum_range, Fin.sum_univ_succAbove _ ⟨n, hn⟩, add_comm, sum_range]
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    by_cases h : (b : ℕ) < n
    · have e : ((⟨n, hn⟩ : Fin (N + 1)).succAbove b : ℕ) = b := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
      have h' : Nat.blt b n = true := by rw [Nat.blt_eq]; exact h
      rw [e, insv, sk, h']; rfl
    · have e : ((⟨n, hn⟩ : Fin (N + 1)).succAbove b : ℕ) = b + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; rfl
      have h' : Nat.blt b n = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
      have h2 : Nat.blt (b + 1) n = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
      have h3 : Nat.beq (b + 1) n = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      rw [e, insv, sk, h', h2, h3]; rfl
  · have h2 : Nat.blt n n = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    have h3 : Nat.beq n n = true := by rw [Nat.beq_eq]
    simp [insv, h2, h3]

end ThreeWell.Cert

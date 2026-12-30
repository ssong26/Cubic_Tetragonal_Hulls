import ThreeWell.Cert.Generic

/-! The slopes of the system (3.1). -/

namespace ThreeWell.Cert

open Finset

/-- factor of column `b` in `P U_k` and `P cof U_k` -/
def cf (k : Nat) (t : ℝ) (b : Nat) : ℝ := if min k 2 = b then t else 1
def cg (k : Nat) (t : ℝ) (b : Nat) : ℝ := if min k 2 = b then 1 else t

theorem sc_eq (k : Nat) (t : ℝ) (P : M33 ℝ) : sc k t P =
    ⟨P.p00 * cf k t 0, P.p01 * cf k t 1, P.p02 * cf k t 2, P.p10 * cf k t 0, P.p11 * cf k t 1, P.p12 * cf k t 2,
     P.p20 * cf k t 0, P.p21 * cf k t 1, P.p22 * cf k t 2⟩ := by
  rcases k with _ | _ | k <;> simp [sc, cf]

theorem scC_eq (k : Nat) (t : ℝ) (P : M33 ℝ) : scC k t P =
    ⟨P.p00 * cg k t 0, P.p01 * cg k t 1, P.p02 * cg k t 2, P.p10 * cg k t 0, P.p11 * cg k t 1, P.p12 * cg k t 2,
     P.p20 * cg k t 0, P.p21 * cg k t 1, P.p22 * cg k t 2⟩ := by
  rcases k with _ | _ | k <;> simp [scC, cg]

noncomputable def V4.mid (x y : V4 ℝ) : V4 ℝ := ⟨(x.a + y.a) / 2, (x.b + y.b) / 2, (x.c + y.c) / 2, (x.d + y.d) / 2⟩
noncomputable def M33.mid (x y : M33 ℝ) : M33 ℝ :=
  ⟨(x.p00 + y.p00) / 2, (x.p01 + y.p01) / 2, (x.p02 + y.p02) / 2, (x.p10 + y.p10) / 2, (x.p11 + y.p11) / 2,
   (x.p12 + y.p12) / 2, (x.p20 + y.p20) / 2, (x.p21 + y.p21) / 2, (x.p22 + y.p22) / 2⟩

/-- sums of matrices, entry by entry -/
def wsum {ι : Type} (s : Finset ι) (δ : ι → ℝ) (D : ι → M33 ℝ) : M33 ℝ :=
  ⟨∑ i ∈ s, δ i * (D i).p00, ∑ i ∈ s, δ i * (D i).p01, ∑ i ∈ s, δ i * (D i).p02,
   ∑ i ∈ s, δ i * (D i).p10, ∑ i ∈ s, δ i * (D i).p11, ∑ i ∈ s, δ i * (D i).p12,
   ∑ i ∈ s, δ i * (D i).p20, ∑ i ∈ s, δ i * (D i).p21, ∑ i ∈ s, δ i * (D i).p22⟩

/-- the linear part -/
def lin (F C D Q : M33 ℝ) (n : ℝ) : Nat → ℝ := vec11 (msub (cofB D F) Q) (col0 D C + col0 F Q) n

theorem lin_wsum {ι : Type} [DecidableEq ι] (s : Finset ι) (δ : ι → ℝ) (D Q : ι → M33 ℝ) (n : ι → ℝ)
    (F C : M33 ℝ) (c : Nat) :
    ∑ i ∈ s, δ i * lin F C (D i) (Q i) (n i) c =
      lin F C (wsum s δ D) (wsum s δ Q) (∑ i ∈ s, δ i * n i) c := by
  induction s using Finset.induction_on with
  | empty =>
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> simp [lin, vec11, msub, cofB, col0, wsum]
  | insert a s ha ih =>
    rw [sum_insert ha, ih]
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
      simp only [lin, vec11, msub, cofB, col0, wsum, sum_insert ha] <;> ring

theorem Evec_diff (F C F' C' : M33 ℝ) (w w' t : ℝ) (c : Nat) :
    Evec F C w t c - Evec F' C' w' t c =
      lin (F.mid F') (C.mid C') (msub F F') (msub C C') (w - w') c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
    simp only [Evec, lin, vec11, msub, cofM, cofB, col0, M33.mid] <;> ring

theorem Jcol_eq (F C : M33 ℝ) (t : ℝ) (k : Nat) (y : V4 ℝ) (a : Nat) :
    Jcol F C t k y a = lin F C (sc k t (madd (pol (unit a) y) (pol (unit a) y)))
      (scC k t (madd (pol (unit a) y) (pol (unit a) y))) (y.get a + y.get a) := rfl

/-- the derivative of `P` -/
theorem pol_diff (x y : V4 ℝ) : msub (pol x x) (pol y y) =
    wsum (univ : Finset (Fin 4)) (fun a => x.get a - y.get a)
      (fun a => madd (pol (unit a) (x.mid y)) (pol (unit a) (x.mid y))) := by
  simp only [msub, pol, wsum, madd, V4.mid, Fin.sum_univ_four, unit, V4.get, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, M33.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem ip_diff (x y : V4 ℝ) : ip x x - ip y y =
    ∑ a : Fin 4, (x.get a - y.get a) * ((x.mid y).get a + (x.mid y).get a) := by
  simp only [ip, V4.mid, Fin.sum_univ_four, V4.get, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

theorem msub_sc (k : Nat) (t : ℝ) (A B : M33 ℝ) : msub (sc k t A) (sc k t B) = sc k t (msub A B) := by
  simp only [sc_eq, msub, M33.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
theorem msub_scC (k : Nat) (t : ℝ) (A B : M33 ℝ) : msub (scC k t A) (scC k t B) = scC k t (msub A B) := by
  simp only [scC_eq, msub, M33.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem sc_wsum {ι : Type} (s : Finset ι) (δ : ι → ℝ) (D : ι → M33 ℝ) (k : Nat) (t : ℝ) :
    sc k t (wsum s δ D) = wsum s δ fun i => sc k t (D i) := by
  simp only [sc_eq, wsum, sum_mul, mul_assoc]
theorem scC_wsum {ι : Type} (s : Finset ι) (δ : ι → ℝ) (D : ι → M33 ℝ) (k : Nat) (t : ℝ) :
    scC k t (wsum s δ D) = wsum s δ fun i => scC k t (D i) := by
  simp only [scC_eq, wsum, sum_mul, mul_assoc]

theorem msub_sum5 (f g : Nat → M33 ℝ) : msub (sum5 f) (sum5 g) = sum5 fun m => msub (f m) (g m) := by
  simp only [sum5, msub, madd, M33.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem sum5_wsum (δ : Fin 5 → Fin 4 → ℝ) (D : Nat → Fin 4 → M33 ℝ) (δ' : Nat → Fin 4 → ℝ)
    (h : ∀ m : Fin 5, δ' m = δ m) :
    sum5 (fun m => wsum univ (δ' m) (D m)) =
      wsum (univ : Finset (Fin 5 × Fin 4)) (fun s => δ s.1 s.2) (fun s => D s.1 s.2) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl] at h0 h1 h2 h3 h4
  simp only [sum5, wsum, madd, Fintype.sum_prod_type, Fin.sum_univ_five, h0, h1, h2, h3, h4, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, add_assoc]

/-- the slope identity -/
theorem slope (i j k : Nat) (t : ℝ) (v v' : Vec5 ℝ) (c : Nat) :
    Evec (Fv i j k t v) (Cv i j k t v) (Wv v) t c - Evec (Fv i j k t v') (Cv i j k t v') (Wv v') t c =
      ∑ s : Fin 5 × Fin 4, ((v.get s.1).get s.2 - (v'.get s.1).get s.2) *
        Jcol ((Fv i j k t v).mid (Fv i j k t v')) ((Cv i j k t v).mid (Cv i j k t v')) t (wel i j k s.1)
          ((v.get s.1).mid (v'.get s.1)) s.2 c := by
  simp only [Jcol_eq]
  rw [lin_wsum, Evec_diff]
  have hF : msub (Fv i j k t v) (Fv i j k t v') =
      wsum (univ : Finset (Fin 5 × Fin 4)) (fun s => (v.get s.1).get s.2 - (v'.get s.1).get s.2)
        (fun s => sc (wel i j k s.1) t (madd (pol (unit s.2) ((v.get s.1).mid (v'.get s.1)))
          (pol (unit s.2) ((v.get s.1).mid (v'.get s.1))))) := by
    rw [Fv, Fv, msub_sum5]
    simp only [msub_sc, pol_diff, sc_wsum]
    exact sum5_wsum (fun m a => (v.get m).get a - (v'.get m).get a)
      (fun m a => sc (wel i j k m) t (madd (pol (unit a) ((v.get m).mid (v'.get m)))
          (pol (unit a) ((v.get m).mid (v'.get m))))) _ (fun m => rfl)
  have hC : msub (Cv i j k t v) (Cv i j k t v') =
      wsum (univ : Finset (Fin 5 × Fin 4)) (fun s => (v.get s.1).get s.2 - (v'.get s.1).get s.2)
        (fun s => scC (wel i j k s.1) t (madd (pol (unit s.2) ((v.get s.1).mid (v'.get s.1)))
          (pol (unit s.2) ((v.get s.1).mid (v'.get s.1))))) := by
    rw [Cv, Cv, msub_sum5]
    simp only [msub_scC, pol_diff, scC_wsum]
    exact sum5_wsum (fun m a => (v.get m).get a - (v'.get m).get a)
      (fun m a => scC (wel i j k m) t (madd (pol (unit a) ((v.get m).mid (v'.get m)))
          (pol (unit a) ((v.get m).mid (v'.get m))))) _ (fun m => rfl)
  have hW : Wv v - Wv v' = ∑ s : Fin 5 × Fin 4, ((v.get s.1).get s.2 - (v'.get s.1).get s.2) *
      (((v.get s.1).mid (v'.get s.1)).get s.2 + ((v.get s.1).mid (v'.get s.1)).get s.2) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    simp only [← ip_diff]
    simp only [Wv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl]
    ring
  rw [hF, hC, hW]

end ThreeWell.Cert

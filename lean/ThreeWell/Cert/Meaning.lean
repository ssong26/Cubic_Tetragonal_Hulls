import ThreeWell.Cert.Slope
import ThreeWell.Dual

/-! The polynomial functions with real arguments, in terms of the definitions used in the criterion. -/

open Matrix

namespace ThreeWell.Cert

def toQ (x : V4 ℝ) : Q4 := ![x.a, x.b, x.c, x.d]
def toM (P : M33 ℝ) : M3 := !![P.p00, P.p01, P.p02; P.p10, P.p11, P.p12; P.p20, P.p21, P.p22]
def ofM (A : M3) : M33 ℝ := ⟨A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2⟩

theorem toM_inj {A B : M33 ℝ} (h : toM A = toM B) : A = B := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := A
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := B
  have e := fun i j => congrFun (congrFun h i) j
  have e1 := e 0 0; have e2 := e 0 1; have e3 := e 0 2
  have e4 := e 1 0; have e5 := e 1 1; have e6 := e 1 2
  have e7 := e 2 0; have e8 := e 2 1; have e9 := e 2 2
  simp [toM] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp [*]

theorem toM_ofM (A : M3) : toM (ofM A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem toM_pol (x : V4 ℝ) : toM (pol x x) = Pq (toQ x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, pol, Pq, toQ] <;> ring

theorem ip_self (x : V4 ℝ) : ip x x = nsq (toQ x) := by simp [ip, nsq, toQ]; ring

theorem toM_madd (A B : M33 ℝ) : toM (madd A B) = toM A + toM B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, madd]

theorem toM_sc (k : Fin 3) (t : ℝ) (P : M33 ℝ) : toM (sc k t P) = toM P * U t k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [toM, sc, U, mul_diagonal]

theorem toM_scC (k : Fin 3) (t : ℝ) (P : M33 ℝ) : toM (scC k t P) = toM P * cof (U t k) := by
  rw [cof_U]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [toM, scC, mul_diagonal]

theorem toM_cofM (P : M33 ℝ) : toM (cofM P) = cof (toM P) := by
  ext i j
  rw [cof_apply]
  fin_cases i <;> fin_cases j <;> simp [toM, cofM]

def welF (i j k : Fin 3) : Fin 5 → Fin 3 := ![i, j, j, k, k]
def yF (v : Vec5 ℝ) : Fin 5 → Q4 := ![toQ v.y, toQ v.u, toQ v.w, toQ v.u', toQ v.w']

theorem toM_Fv (i j k : Fin 3) (t : ℝ) (v : Vec5 ℝ) :
    toM (Fv i j k t v) = ∑ s, Pq (yF v s) * U t (welF i j k s) := by
  simp only [Fv, sum5, toM_madd, Fin.sum_univ_five, wel, Vec5.get, toM_sc, toM_pol, add_assoc]; rfl

theorem toM_Cv (i j k : Fin 3) (t : ℝ) (v : Vec5 ℝ) :
    toM (Cv i j k t v) = ∑ s, Pq (yF v s) * cof (U t (welF i j k s)) := by
  simp only [Cv, sum5, toM_madd, Fin.sum_univ_five, wel, Vec5.get, toM_scC, toM_pol, add_assoc]; rfl

theorem Wv_eq (v : Vec5 ℝ) : Wv v = ∑ s, nsq (yF v s) := by
  simp only [Wv, Fin.sum_univ_five, Vec5.get, ip_self, add_assoc]; rfl

/-- the solution gives (C1) -/
theorem c1_of (i j k : Fin 3) (t : ℝ) (v : Vec5 ℝ)
    (h : ∀ c < 11, Evec (Fv i j k t v) (Cv i j k t v) (Wv v) t c = 0) :
    C1 t (toM (Fv i j k t v)) (welF i j k) (yF v) := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num); have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num); have h10 := h 10 (by norm_num)
  simp only [Evec, vec11, msub] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hc : cofM (Fv i j k t v) = Cv i j k t v := by
    generalize cofM (Fv i j k t v) = X at *
    generalize Cv i j k t v = Z at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := X
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := Z
    simp only [M33.mk.injEq]
    simp only [sub_eq_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, toM_Fv i j k t v, ?_, ?_⟩
  · rw [← Wv_eq]; linarith
  · rw [← toM_cofM, hc, toM_Cv]
  · rw [← hc] at h9
    rw [← sub_eq_zero, ← h9, det_fin_three]
    simp [toM, col0, cofM]; ring

theorem sum18 (f : ℕ → ℝ) : ∑ b ∈ Finset.range 18, f b = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
    f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- the rows of the linear system -/
theorem grow_eq (s : Nat → ℝ) (t : ℝ) (k : Fin 3) (x y : V4 ℝ) :
    ∑ b ∈ Finset.range 18, grow t k x y b * s b - ip x y =
      bil (HG (toM (alph s)) (toM (bet s)) 1 t k) (toQ x) (toQ y) := by
  rw [HG, ← toM_sc, ← toM_scC, ← toM_madd, sum18]
  simp only [grow, sc_eq, scC_eq, pol, ip, alph, bet, madd]
  generalize cf k t 0 = f0; generalize cf k t 1 = f1; generalize cf k t 2 = f2
  generalize cg k t 0 = g0; generalize cg k t 1 = g1; generalize cg k t 2 = g2
  simp [bil, HE, toM, toQ, dotProduct, mulVec, Fin.sum_univ_four]
  ring

theorem Hm_eq (s : Nat → ℝ) (t : ℝ) (k : Fin 3) (a b : Fin 4) :
    (Hm s t k).get a b = -HG (toM (alph s)) (toM (bet s)) 1 t k a b := by
  rw [HG, ← toM_sc, ← toM_scC, ← toM_madd, Hm]
  generalize madd (sc k t (alph s)) (scC k t (bet s)) = E
  fin_cases a <;> fin_cases b <;> simp [S4.get, HE, toM] <;> ring

/-! ### (C3) -/

def smulM (r : ℝ) (A : M33 ℝ) : M33 ℝ :=
  ⟨r * A.p00, r * A.p01, r * A.p02, r * A.p10, r * A.p11, r * A.p12, r * A.p20, r * A.p21, r * A.p22⟩

theorem toM_smulM (r : ℝ) (A : M33 ℝ) : toM (smulM r A) = r • toM A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, smulM]

theorem con_cof (p q : Nat → ℝ) (A B : M33 ℝ) :
    con p q (cofM A) + con p q (cofM B) - frob (cofB A (outer p q)) B =
      (![p 0, p 1, p 2]) ⬝ᵥ (cof (toM A - toM B) *ᵥ ![q 0, q 1, q 2]) := by
  have : toM A - toM B = toM (msub A B) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toM, msub]
  rw [this, ← toM_cofM]
  simp [con, cofM, frob, cofB, outer, toM, msub, dotProduct, mulVec, Fin.sum_univ_three]
  ring

theorem con_smul (p q : Nat → ℝ) (r : ℝ) (A : M33 ℝ) : con p q (smulM r A) = r * con p q A := by
  simp only [con, smulM]; ring

theorem frob_smul (r r' : ℝ) (A O B : M33 ℝ) :
    frob (cofB (smulM r A) O) (smulM r' B) = r * r' * frob (cofB A O) B := by
  simp only [frob, cofB, smulM]; ring

theorem sep_eq (p q : Nat → ℝ) (t : ℝ) (i k : Fin 3) (y x : V4 ℝ) (hy : toQ y ≠ 0) (hx : toQ x ≠ 0) :
    sep p q t i k y x x = nsq (toQ y) * nsq (toQ x) *
      ((![p 0, p 1, p 2]) ⬝ᵥ (cof (Rq (toQ y) * U t i - Rq (toQ x) * U t k) *ᵥ ![q 0, q 1, q 2])) := by
  have h1 : ∀ (z : V4 ℝ) (k : Fin 3), toQ z ≠ 0 →
      sc k t (pol z z) = smulM (nsq (toQ z)) (ofM (Rq (toQ z) * U t k)) := by
    intro z k hz
    apply toM_inj
    rw [toM_sc, toM_pol, toM_smulM, toM_ofM, Pq_eq hz, Matrix.smul_mul]
  have h2 : ∀ (z : V4 ℝ) (k : Fin 3), toQ z ≠ 0 →
      scC k t (pol z z) = smulM (nsq (toQ z)) (cofM (ofM (Rq (toQ z) * U t k))) := by
    intro z k hz
    apply toM_inj
    rw [toM_scC, toM_pol, toM_smulM, toM_cofM, toM_ofM, Pq_eq hz, Matrix.smul_mul, cof_well (Rq_mem hz)]
  rw [← toM_ofM (Rq (toQ y) * U t i), ← toM_ofM (Rq (toQ x) * U t k), ← con_cof]
  simp only [sep]
  rw [h1 y i hy, h2 y i hy, h1 x k hx, h2 x k hx, ip_self, ip_self, con_smul, con_smul, frob_smul]
  ring

def comb (α β : ℝ) (u w : V4 ℝ) : V4 ℝ :=
  ⟨α * u.a + β * w.a, α * u.b + β * w.b, α * u.c + β * w.c, α * u.d + β * w.d⟩

theorem toQ_comb (α β : ℝ) (u w : V4 ℝ) : toQ (comb α β u w) = α • toQ u + β • toQ w := by
  ext a; fin_cases a <;> simp [toQ, comb]

theorem sep_comb (p q : Nat → ℝ) (t : ℝ) (i k : Nat) (y u w : V4 ℝ) (α β : ℝ) :
    sep p q t i k y (comb α β u w) (comb α β u w) =
      α ^ 2 * sep p q t i k y u u + 2 * α * β * sep p q t i k y u w + β ^ 2 * sep p q t i k y w w := by
  simp only [sep]
  generalize con p q (scC i t (pol y y)) = c0
  generalize ip y y = c1
  generalize cofB (sc i t (pol y y)) (outer p q) = L
  simp only [con, sc_eq, scC_eq, frob, pol, ip, comb]
  generalize cf k t 0 = f0; generalize cf k t 1 = f1; generalize cf k t 2 = f2
  generalize cg k t 0 = g0; generalize cg k t 1 = g1; generalize cg k t 2 = g2
  ring

theorem colsq_eq (F : M33 ℝ) (i : Fin 3) : colsq F i = ∑ a, toM F a i ^ 2 := by
  fin_cases i <;> simp [colsq, toM, Fin.sum_univ_three] <;> ring

theorem toQ_get (x : V4 ℝ) (a : Fin 4) : toQ x a = x.get a := by fin_cases a <;> rfl

theorem toQ_unit (a : Fin 4) : toQ (unit a) = Pi.single a 1 := by
  ext b; fin_cases a <;> fin_cases b <;> simp [toQ, unit]

end ThreeWell.Cert

import ThreeWell.Circle
import ThreeWell.Remark

/-! Lemma 5.1. -/

open Matrix

namespace ThreeWell

theorem sum3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ) :
    ∑ a, f a = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;> ring

/-- The matrix part of Lemma 5.1. -/
theorem lemma51_aux {Nm Pi Pj Pk : M3} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdet : Nm.det = 0)
    (ci : ∀ a, cof Nm a i = Pi a i) (cj : ∀ a, cof Nm a j = Pj a j) (ck : ∀ a, cof Nm a k = Pk a k)
    (ni : ∀ a, Nm a i = Pj a i + Pk a i) (nj : ∀ a, Nm a j = Pi a j + Pk a j)
    (nk : ∀ a, Nm a k = Pi a k + Pj a k)
    {ν : ℝ} (hν : 0 < ν) {R : M3} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hPi : Pi = ν • R)
    {u u' v v' : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) (hv : ∑ a, v a ^ 2 = 1) (hv' : ∑ a, v' a ^ 2 = 1)
    {m g h m' g' h' : ℝ} (hm : 0 < m) (hg : 0 < g) (hm' : 0 < m') (hg' : 0 < g')
    (Pu : Pj *ᵥ u = m • u') (Pv : Pk *ᵥ v = m' • v')
    (Qj : ∀ b c, (Pjᵀ * Pj) b c = g * (u b * u c) + h * (1 : M3) b c)
    (Qk : ∀ b c, (Pkᵀ * Pk) b c = g' * (v b * v c) + h' * (1 : M3) b c)
    (huk : u k ≠ 0) (hvk : v k ≠ 0) :
    u j = 0 ∧ ∑ a, u' a * R a i = 0 ∧ v i = 0 ∧ v j = 0 ∧
      ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ a, v k * v' a = σ * R a i := by
  obtain ⟨r1, -, -⟩ := mem_SO hR
  have ro : ∀ b c, ∑ a, R a b * R a c = (1 : M3) b c := by
    intro b c; rw [← r1, Matrix.mul_apply]; rfl
  have xx : ∑ a, R a i * R a i = 1 := by rw [ro]; simp
  have pi : ∀ a b, Pi a b = ν * R a b := by intro a b; rw [hPi]; rfl
  -- `Nᵀ x = 0`
  have hNx : ∀ b, ∑ a, Nm a b * R a i = 0 := by
    intro b
    have h1 : ∑ a, Nm a b * cof Nm a i = 0 := by
      have h2 : (Nm.adjugate * Nm) i b = 0 := by rw [adjugate_mul, hdet]; simp
      rw [Matrix.mul_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun a _ => by rw [cof, transpose_apply, mul_comm]
    have h3 : ν * ∑ a, Nm a b * R a i = 0 := by
      rw [← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [ci, pi]; ring
    exact (mul_eq_zero.1 h3).resolve_left hν.ne'
  -- the columns of `cof N` are parallel to `x`
  have par : ∀ b a, cof Nm a b = (∑ c, cof Nm c b * R c i) * R a i := by
    intro b
    have cc : cof (cof Nm) = 0 := by
      have : cof (cof Nm) = Nm.det • Nm := by
        ext a c
        simp only [cof_apply, det_fin_three, Matrix.smul_apply, smul_eq_mul]
        fin_cases a <;> fin_cases c <;> simp <;> ring
      rw [this, hdet, zero_smul]
    have cr : ∀ a c, cof Nm a b * R c i = cof Nm c b * R a i := by
      intro a c
      have : cof Nm a b * cof Nm c i = cof Nm c b * cof Nm a i := by
        set C := cof Nm with hC
        have z := fun a c => congrFun (congrFun cc a) c
        simp only [cof_apply] at z
        have z00 := z 0 0; have z01 := z 0 1; have z02 := z 0 2
        have z10 := z 1 0; have z11 := z 1 1; have z12 := z 1 2
        have z20 := z 2 0; have z21 := z 2 1; have z22 := z 2 2
        simp at z00 z01 z02 z10 z11 z12 z20 z21 z22
        clear * - z00 z01 z02 z10 z11 z12 z20 z21 z22
        fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases i <;> simp <;> linarith
      rw [ci, ci, pi, pi] at this
      have h4 : ν * (cof Nm a b * R c i) = ν * (cof Nm c b * R a i) := by linarith
      exact mul_left_cancel₀ hν.ne' h4
    intro a
    calc cof Nm a b = cof Nm a b * ∑ c, R c i * R c i := by rw [xx, mul_one]
      _ = ∑ c, (cof Nm a b * R c i) * R c i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ c, cof Nm c b * R c i * R a i := Finset.sum_congr rfl fun c _ => by rw [cr a c]; ring
      _ = _ := by rw [Finset.sum_mul]
  set β := ∑ c, cof Nm c j * R c i with hβ
  set α := ∑ c, cof Nm c k * R c i with hα
  have Pjj : ∀ a, Pj a j = β * R a i := fun a => by rw [← cj, par j a]
  have Pkk : ∀ a, Pk a k = α * R a i := fun a => by rw [← ck, par k a]
  -- the vectors `(P^l)ᵀ x`
  set X : Fin 3 → ℝ := fun b => ∑ a, Pj a b * R a i with hX
  set Y : Fin 3 → ℝ := fun b => ∑ a, Pk a b * R a i with hY
  have xi : ∀ b, i ≠ b → ∑ a, Pi a b * R a i = 0 := by
    intro b hb
    have := ro b i
    rw [Matrix.one_apply_ne hb.symm] at this
    calc ∑ a, Pi a b * R a i = ν * ∑ a, R a b * R a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [pi]; ring
      _ = 0 := by rw [this, mul_zero]
  have Yj : Y j = 0 := by
    have := hNx j
    simp only [nj, add_mul, Finset.sum_add_distrib] at this
    rw [xi j hij, zero_add] at this; exact this
  have Xk : X k = 0 := by
    have := hNx k
    simp only [nk, add_mul, Finset.sum_add_distrib] at this
    rw [xi k hik, zero_add] at this; exact this
  have XY : X i + Y i = 0 := by
    have := hNx i
    simp only [ni, add_mul, Finset.sum_add_distrib] at this; exact this
  have Xj : X j = β := by
    simp only [hX, Pjj, mul_assoc]; rw [← Finset.mul_sum, xx, mul_one]
  have Yk : Y k = α := by
    simp only [hY, Pkk, mul_assoc]; rw [← Finset.mul_sum, xx, mul_one]
  have qj : ∀ b, β * X b = g * (u b * u j) + h * (1 : M3) b j := by
    intro b
    rw [← Qj b j, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [transpose_apply, Pjj]; ring
  have qk : ∀ b, α * Y b = g' * (v b * v k) + h' * (1 : M3) b k := by
    intro b
    rw [← Qk b k, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [transpose_apply, Pkk]; ring
  -- (a)
  have uj : u j = 0 := by
    have := qj k
    rw [Xk, Matrix.one_apply_ne hjk.symm] at this
    have h5 : g * u k * u j = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hg.ne' huk)
  have Xu : X i * u i + X j * u j + X k * u k = m * ∑ a, u' a * R a i := by
    rw [← sum3 hij hik hjk fun b => X b * u b, Finset.mul_sum]
    have : ∀ a, m * (u' a * R a i) = ∑ b, Pj a b * u b * R a i := by
      intro a
      have : ∑ b, Pj a b * u b = m * u' a := congrFun Pu a
      rw [← Finset.sum_mul, this]; ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hX, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have bX : β * X i = 0 := by
    have := qj i
    rw [uj, Matrix.one_apply_ne hij] at this; linarith
  have hsq : β * β = h := by
    have := qj j
    rw [uj, Xj, Matrix.one_apply_eq] at this; linarith
  have Xi : X i = 0 := by
    rcases mul_eq_zero.1 bX with hb | hb
    · -- `β = 0`: then `P^j = m n' ⊗ n`
      have h0 : h = 0 := by rw [← hsq, hb]; ring
      have col : ∀ b a, Pj a b = m * u b * u' a := by
        intro b
        have ab : ∀ a, ∑ c, Pj a c * u c = m * u' a := by
          intro a
          exact congrFun Pu a
        -- `|P e_b - u_b P u|² = 0`
        have qq : ∀ b c, ∑ a, Pj a b * Pj a c = g * (u b * u c) := by
          intro b c; have := Qj b c; rw [h0, zero_mul, add_zero, Matrix.mul_apply] at this
          exact this
        have e2 : ∑ a, (Pj a b - u b * ∑ c, Pj a c * u c) ^ 2 = 0 := by
          have s1 : ∑ a, Pj a b * ∑ c, Pj a c * u c = g * u b := by
            calc ∑ a, Pj a b * ∑ c, Pj a c * u c = ∑ c, (∑ a, Pj a b * Pj a c) * u c := by
                  simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              _ = g * u b * ∑ c, u c ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [qq]; ring
              _ = g * u b := by rw [hu, mul_one]
          have s2 : ∑ a, (∑ c, Pj a c * u c) * ∑ c, Pj a c * u c = g := by
            calc ∑ a, (∑ c, Pj a c * u c) * ∑ c, Pj a c * u c
                = ∑ d, u d * ∑ a, Pj a d * ∑ c, Pj a c * u c := by
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm, Finset.sum_comm]
                  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => by ring
              _ = ∑ d, u d * (g * u d) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  congr 1
                  calc ∑ a, Pj a d * ∑ c, Pj a c * u c = ∑ c, (∑ a, Pj a d * Pj a c) * u c := by
                        simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                    _ = g * u d * ∑ c, u c ^ 2 := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [qq]; ring
                    _ = g * u d := by rw [hu, mul_one]
              _ = g * ∑ d, u d ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = g := by rw [hu, mul_one]
          have s3 := qq b b
          calc ∑ a, (Pj a b - u b * ∑ c, Pj a c * u c) ^ 2
              = ∑ a, Pj a b * Pj a b - 2 * u b * ∑ a, Pj a b * ∑ c, Pj a c * u c
                + u b ^ 2 * ∑ a, (∑ c, Pj a c * u c) * ∑ c, Pj a c * u c := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [s1, s2, s3]; ring
        intro a
        have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 e2 a (Finset.mem_univ _)
        have := pow_eq_zero_iff (two_ne_zero) |>.1 this
        rw [ab] at this; linarith
      have Xb : ∀ b, X b = m * u b * ∑ a, u' a * R a i := by
        intro b
        simp only [hX]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [col]; ring
      have z : ∑ a, u' a * R a i = 0 := by
        have := Xb k
        rw [Xk] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero hm.ne' huk)
      rw [Xb, z, mul_zero]
    · exact hb
  have a2 : ∑ a, u' a * R a i = 0 := by
    rw [Xi, uj, Xk] at Xu
    have : m * ∑ a, u' a * R a i = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hm.ne'
  -- (b)
  have Yi : Y i = 0 := by linarith
  have vi : v i = 0 := by
    have := qk i
    rw [Yi, Matrix.one_apply_ne hik] at this
    have h5 : g' * v k * v i = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hg'.ne' hvk)
  have vj : v j = 0 := by
    have := qk j
    rw [Yj, Matrix.one_apply_ne hjk] at this
    have h5 : g' * v k * v j = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hg'.ne' hvk)
  have vk : v k ^ 2 = 1 := by
    rw [sum3 hij hik hjk, vi, vj] at hv; linarith
  have e : ∀ a, α * v k * R a i = m' * v' a := by
    intro a
    have : ∑ b, Pk a b * v b = m' * v' a := congrFun Pv a
    rw [sum3 hij hik hjk, vi, vj, Pkk] at this
    linarith
  refine ⟨uj, a2, vi, vj, α / m', ?_, fun a => ?_⟩
  · have : α ^ 2 = m' ^ 2 := by
      calc α ^ 2 = ∑ a, (α * v k * R a i) ^ 2 := by
            have : ∀ a, (α * v k * R a i) ^ 2 = α ^ 2 * v k ^ 2 * (R a i * R a i) := fun a => by ring
            simp only [this]; rw [← Finset.mul_sum, xx, vk]; ring
        _ = ∑ a, m' ^ 2 * v' a ^ 2 := Finset.sum_congr rfl fun a _ => by rw [e]; ring
        _ = m' ^ 2 := by rw [← Finset.mul_sum, hv', mul_one]
    rw [div_pow, this, div_self (pow_ne_zero 2 hm'.ne')]
  · have := e a
    field_simp
    linear_combination (-v k) * this + (α * R a i) * vk

/-- **Lemma 5.1.**  `n l`, `n' l` are the unit vectors with `R n = n'` on the circle of `L_l`. -/
theorem lemma51 {Nm : M3} {N : ℕ} {w : Fin N → Fin 3} {y : Fin N → Q4} (h : C1 0 Nm w y)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {L : Fin 3 → Submodule ℝ Q4} (hyL : ∀ s, y s ∈ L (w s))
    {yi : Q4} (hyi : yi ≠ 0) (hLi : L i = Submodule.span ℝ {yi})
    (hZi : ∃ s, w s = i ∧ y s ≠ 0)
    (hZj : ∃ s r, w s = j ∧ w r = j ∧ LinearIndependent ℝ ![y s, y r])
    (hZk : ∃ s r, w s = k ∧ w r = k ∧ LinearIndependent ℝ ![y s, y r])
    {nj nj' nk nk' : Fin 3 → ℝ} (h1 : ∑ a, nj a ^ 2 = 1) (h2 : ∑ a, nk a ^ 2 = 1)
    (hnj : ∀ z ∈ L j, z ≠ 0 → Rq z *ᵥ nj = nj') (hnk : ∀ z ∈ L k, z ≠ 0 → Rq z *ᵥ nk = nk')
    (hjk0 : nj k ≠ 0) (hkk0 : nk k ≠ 0) :
    (nj j = 0 ∧ ∑ a, nj' a * Rq yi a i = 0) ∧
    ((nk i = 0 ∧ nk j = 0 ∧ nk k ^ 2 = 1) ∧
      ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ z ∈ L k, z ≠ 0 → ∀ a, Rq z a k = σ * Rq yi a i) := by
  have circ : ∀ (l : Fin 3) (n n' : Fin 3 → ℝ), ∑ a, n a ^ 2 = 1 →
      (∀ z ∈ L l, z ≠ 0 → Rq z *ᵥ n = n') →
      (∃ s r, w s = l ∧ w r = l ∧ LinearIndependent ℝ ![y s, y r]) →
      ∃ m > (0:ℝ), ∃ g > (0:ℝ), ∃ h : ℝ, wellP w y l *ᵥ n = m • n' ∧
        ∀ b c, ((wellP w y l)ᵀ * wellP w y l) b c = g * (n b * n c) + h * (1 : M3) b c := by
    intro l n n' hn hR ⟨s, r, hs, hr, hi⟩
    refine circle_form _ (by rwa [Fin.sum_univ_three] at hn) (fun q hq => ?_) ⟨s, r, by simpa [hs, hr] using hi⟩
    by_cases hw : w q = l
    · simp only [hw, if_true] at hq ⊢
      exact hR _ (hw ▸ hyL q) hq
    · simp [hw] at hq
  obtain ⟨m, hm, g, hg, c, Pu, Qj⟩ := circ j nj nj' h1 hnj hZj
  obtain ⟨m', hm', g', hg', c', Pv, Qk⟩ := circ k nk nk' h2 hnk hZk
  have hv' : ∑ a, nk' a ^ 2 = 1 := by
    obtain ⟨s, r, hs, hr, hi⟩ := hZk
    have hs0 : y s ≠ 0 := by simpa using hi.ne_zero 0
    have e := hnk _ (hs ▸ hyL s) hs0
    obtain ⟨o1, -, -⟩ := mem_SO (Rq_mem hs0)
    have : nk' ⬝ᵥ nk' = nk ⬝ᵥ nk := by
      rw [← e, dotProduct_mulVec, vecMul_mulVec, o1, ← dotProduct_mulVec, one_mulVec]
    simp only [dotProduct, ← sq] at this
    rw [this, h2]
  -- the well `i`
  have hPi : ∃ ν > (0:ℝ), wellP w y i = ν • Rq yi := by
    refine ⟨∑ s, nsq (if w s = i then y s else 0), ?_, ?_⟩
    · obtain ⟨s, hs, h0⟩ := hZi
      exact Finset.sum_pos' (fun s _ => nsq_nonneg _) ⟨s, Finset.mem_univ _, by simpa [hs] using nsq_pos h0⟩
    · rw [wellP, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : w s = i
      · simp only [hs, if_true]
        have := hyL s
        rw [hs, hLi, Submodule.mem_span_singleton] at this
        obtain ⟨r, hr⟩ := this
        by_cases hr0 : r = 0
        · rw [← hr, hr0, zero_smul, Pq_zero, nsq_zero, zero_smul]
        · rw [← hr, Pq_eq (smul_ne_zero hr0 hyi), Rq_smul hr0]
      · simp [hs, Pq_zero, nsq_zero]
  obtain ⟨ν, hν, hPi⟩ := hPi
  have eN : ∀ a b, Nm a b = wellP w y i a b * (if b = i then 0 else 1) +
      wellP w y j a b * (if b = j then 0 else 1) + wellP w y k a b * (if b = k then 0 else 1) := by
    intro a b
    rw [h.hM]
    exact sum_wells w y (fun l b => if b = l then 0 else 1) hij hik hjk a b
  have eC : ∀ a b, cof Nm a b = wellP w y i a b * (if b = i then 1 else 0) +
      wellP w y j a b * (if b = j then 1 else 0) + wellP w y k a b * (if b = k then 1 else 0) := by
    intro a b
    rw [h.hcof]
    simp only [cof_U]
    exact sum_wells w y (fun l b => if b = l then 1 else 0) hij hik hjk a b
  obtain ⟨r1, r2, r3, r4, σ, r5, r6⟩ := lemma51_aux hij hik hjk h.hdet
    (fun a => by rw [eC]; simp [hij, hik]) (fun a => by rw [eC]; simp [hij.symm, hjk])
    (fun a => by rw [eC]; simp [hik.symm, hjk.symm]) (fun a => by rw [eN]; simp [hij, hik])
    (fun a => by rw [eN]; simp [hij.symm, hjk]) (fun a => by rw [eN]; simp [hik.symm, hjk.symm])
    hν (Rq_mem hyi) hPi h1 h2 hv' hm hg hm' hg' Pu Pv Qj Qk hjk0 hkk0
  have vk : nk k ^ 2 = 1 := by rw [sum3 hij hik hjk, r3, r4] at h2; linarith
  refine ⟨⟨r1, r2⟩, ⟨r3, r4, vk⟩, σ, r5, fun z hz hz0 a => ?_⟩
  have e := congrFun (hnk z hz hz0) a
  simp only [mulVec, dotProduct] at e
  rw [sum3 hij hik hjk, r3, r4] at e
  rw [← r6 a, ← e]
  linear_combination (-Rq z a k) * vk

end ThreeWell

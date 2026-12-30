import Mathlib

/-! Taylor models with integer coefficients: `x` is enclosed by `(c0 + c1 θ + … + c4 θ⁴ ± e) / 2⁵⁶`
for a parameter `|θ| ≤ 1`. All operations are on integers, so that the kernel can evaluate them. -/

namespace ThreeWell.Cert

/-- the scale `2⁵⁶` -/
abbrev KI : Int := 72057594037927936
abbrev KN : Nat := 72057594037927936

structure TM where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  e : Nat

namespace TM

def mag (a : TM) : Nat :=
  a.c0.natAbs + (a.c1.natAbs + (a.c2.natAbs + (a.c3.natAbs + a.c4.natAbs)))

/-- upper bound of the absolute value (scaled) -/
def bd (a : TM) : Nat := a.mag + a.e

/-- the enclosure is positive -/
def pos (a : TM) : Bool :=
  match a.c0 with
  | Int.ofNat n => Nat.blt (a.c1.natAbs + (a.c2.natAbs + (a.c3.natAbs + (a.c4.natAbs + a.e)))) n
  | _ => false

instance : Add TM := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.e + b.e⟩⟩
instance : Sub TM := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.e + b.e⟩⟩
instance : Zero TM := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One TM := ⟨⟨KI, 0, 0, 0, 0, 0⟩⟩

def mul (a b : TM) : TM :=
  ⟨(a.c0 * b.c0) / KI,
   (a.c0 * b.c1 + a.c1 * b.c0) / KI,
   (a.c0 * b.c2 + (a.c1 * b.c1 + a.c2 * b.c0)) / KI,
   (a.c0 * b.c3 + (a.c1 * b.c2 + (a.c2 * b.c1 + a.c3 * b.c0))) / KI,
   (a.c0 * b.c4 + (a.c1 * b.c3 + (a.c2 * b.c2 + (a.c3 * b.c1 + a.c4 * b.c0)))) / KI,
   (a.mag * b.e + (b.mag * a.e + (a.e * b.e +
    ((a.c1 * b.c4 + (a.c2 * b.c3 + (a.c3 * b.c2 + a.c4 * b.c1))).natAbs +
     ((a.c2 * b.c4 + (a.c3 * b.c3 + a.c4 * b.c2)).natAbs +
      ((a.c3 * b.c4 + a.c4 * b.c3).natAbs + (a.c4 * b.c4).natAbs)))))) / KN + 6⟩

instance : Mul TM := ⟨mul⟩

/-- enlarge the error -/
def widen (a : TM) (r : Nat) : TM := ⟨a.c0, a.c1, a.c2, a.c3, a.c4, a.e + r⟩

/-- multiplication by an integer -/
def smul (n : Int) (a : TM) : TM :=
  ⟨n * a.c0, n * a.c1, n * a.c2, n * a.c3, n * a.c4, n.natAbs * a.e⟩

end TM

/-- the polynomial part -/
def ev (θ : ℝ) (a : TM) : ℝ := a.c0 + a.c1 * θ + a.c2 * θ ^ 2 + a.c3 * θ ^ 3 + a.c4 * θ ^ 4

/-- `x` lies in the enclosure `a` at the parameter `θ` -/
def Mem (θ x : ℝ) (a : TM) : Prop := |x * KI - ev θ a| ≤ a.e

variable {θ x y : ℝ} {a b : TM}

theorem mem_zero : Mem θ 0 0 := by
  change |(0:ℝ) * KI - ev θ ⟨0, 0, 0, 0, 0, 0⟩| ≤ ((0 : ℕ) : ℝ); simp [ev]

theorem mem_one : Mem θ 1 1 := by
  change |(1:ℝ) * KI - ev θ ⟨KI, 0, 0, 0, 0, 0⟩| ≤ ((0 : ℕ) : ℝ); simp [ev]

theorem mem_add (ha : Mem θ x a) (hb : Mem θ y b) : Mem θ (x + y) (a + b) := by
  change |(x + y) * KI - ev θ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.e + b.e⟩|
    ≤ ((a.e + b.e : ℕ) : ℝ)
  have e : (x + y) * KI - ev θ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.e + b.e⟩ =
      (x * KI - ev θ a) + (y * KI - ev θ b) := by simp only [ev]; push_cast; ring
  rw [e, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem mem_sub (ha : Mem θ x a) (hb : Mem θ y b) : Mem θ (x - y) (a - b) := by
  change |(x - y) * KI - ev θ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.e + b.e⟩|
    ≤ ((a.e + b.e : ℕ) : ℝ)
  have e : (x - y) * KI - ev θ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.e + b.e⟩ =
      (x * KI - ev θ a) - (y * KI - ev θ b) := by simp only [ev]; push_cast; ring
  rw [e, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem mem_smul (n : Int) (ha : Mem θ x a) : Mem θ (n * x) (a.smul n) := by
  have e : (n * x) * KI - ev θ (a.smul n) = n * (x * KI - ev θ a) := by
    simp only [ev, TM.smul]; push_cast; ring
  rw [Mem, e, abs_mul]
  simp only [TM.smul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem mem_widen {r : Nat} {d : ℝ} (ha : Mem θ x a) (hd : |d| * KI ≤ r) : Mem θ (x + d) (a.widen r) := by
  have e : (x + d) * KI - ev θ (a.widen r) = (x * KI - ev θ a) + d * KI := by
    simp only [ev, TM.widen]; ring
  rw [Mem, e]
  simp only [TM.widen, Nat.cast_add]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]; simpa using hd

/-- enclosures are convex -/
theorem mem_mid (hx : Mem θ x a) (hy : Mem θ y a) : Mem θ ((x + y) / 2) a := by
  rw [Mem, abs_le] at *
  generalize ((KI : Int) : ℝ) = K at *
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem abs_ev_tail (hθ : |θ| ≤ 1) (n : Int) (k : ℕ) : |(n : ℝ) * θ ^ k| ≤ (n.natAbs : ℝ) := by
  rw [abs_mul, Nat.cast_natAbs, Int.cast_abs, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hθ)

theorem abs_ev (hθ : |θ| ≤ 1) (a : TM) : |ev θ a| ≤ a.mag := by
  have h0 := abs_ev_tail hθ a.c0 0
  have h1 := abs_ev_tail hθ a.c1 1
  have h2 := abs_ev_tail hθ a.c2 2
  have h3 := abs_ev_tail hθ a.c3 3
  have h4 := abs_ev_tail hθ a.c4 4
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  simp only [ev, TM.mag]; push_cast
  rw [abs_le] at *
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem mem_bd (hθ : |θ| ≤ 1) (ha : Mem θ x a) : |x| * KI ≤ a.bd := by
  have h1 := abs_ev hθ a
  have e : |x| * KI = |x * KI| := by rw [abs_mul]; simp
  rw [e, TM.bd, Nat.cast_add]
  have : x * KI = ev θ a + (x * KI - ev θ a) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add h1 ha)

theorem pos_of_pos (hθ : |θ| ≤ 1) (ha : Mem θ x a) (h : a.pos = true) : 0 < x := by
  unfold TM.pos at h
  split at h
  · rename_i n hn
    rw [Nat.blt_eq] at h
    have h' : ((a.c1.natAbs + (a.c2.natAbs + (a.c3.natAbs + (a.c4.natAbs + a.e))) : ℕ) : ℝ) < n := by
      exact_mod_cast h
    push_cast at h'
    have h1 := abs_ev_tail hθ a.c1 1
    have h2 := abs_ev_tail hθ a.c2 2
    have h3 := abs_ev_tail hθ a.c3 3
    have h4 := abs_ev_tail hθ a.c4 4
    have hc : (a.c0 : ℝ) = n := by rw [hn]; simp
    rw [Mem, ev, hc] at ha
    simp only [pow_one] at h1
    simp only [Nat.cast_natAbs, Int.cast_abs] at h1 h2 h3 h4 h'
    rw [abs_le] at h1 h2 h3 h4 ha
    have : 0 < x * KI := by linarith [h1.1, h2.1, h3.1, h4.1, ha.1]
    have hK : (0:ℝ) < KI := by norm_num
    exact pos_of_mul_pos_left this hK.le
  · simp at h

theorem floor_err (n : Int) : |(n : ℝ) - KI * ((n / KI : Int) : ℝ)| ≤ KI := by
  have h1 := Int.emod_add_mul_ediv n KI
  have h2 := Int.emod_nonneg n (show KI ≠ 0 by norm_num)
  have h3 := Int.emod_lt_of_pos n (show 0 < KI by norm_num)
  have h4 : (n : ℝ) - KI * ((n / KI : Int) : ℝ) = ((n % KI : Int) : ℝ) := by
    have : (n : ℝ) = ((n % KI + KI * (n / KI) : Int) : ℝ) := by rw [h1]
    rw [this]; push_cast; ring
  rw [h4, abs_le]
  constructor
  · have : (0:ℝ) ≤ ((n % KI : Int) : ℝ) := by exact_mod_cast h2
    linarith [show (0:ℝ) ≤ KI by norm_num]
  · exact_mod_cast h3.le

theorem nat_div_ge (n : ℕ) : (n : ℝ) ≤ KI * (((n / KN : ℕ) : ℝ) + 1) := by
  have h := Nat.lt_div_mul_add (a := n) (show 0 < KN by norm_num)
  have h' : (n : ℝ) < ((n / KN * KN + KN : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

theorem mem_mul (hθ : |θ| ≤ 1) (ha : Mem θ x a) (hb : Mem θ y b) : Mem θ (x * y) (a * b) := by
  change Mem θ (x * y) (a.mul b)
  have hA := abs_ev hθ a
  have hB := abs_ev hθ b
  -- the exact product coefficients
  obtain ⟨f0, h0⟩ : ∃ f, f = a.c0 * b.c0 := ⟨_, rfl⟩
  obtain ⟨f1, h1⟩ : ∃ f, f = a.c0 * b.c1 + a.c1 * b.c0 := ⟨_, rfl⟩
  obtain ⟨f2, h2⟩ : ∃ f, f = a.c0 * b.c2 + (a.c1 * b.c1 + a.c2 * b.c0) := ⟨_, rfl⟩
  obtain ⟨f3, h3⟩ : ∃ f, f = a.c0 * b.c3 + (a.c1 * b.c2 + (a.c2 * b.c1 + a.c3 * b.c0)) := ⟨_, rfl⟩
  obtain ⟨f4, h4⟩ : ∃ f, f = a.c0 * b.c4 + (a.c1 * b.c3 + (a.c2 * b.c2 + (a.c3 * b.c1 + a.c4 * b.c0))) :=
    ⟨_, rfl⟩
  obtain ⟨f5, h5⟩ : ∃ f, f = a.c1 * b.c4 + (a.c2 * b.c3 + (a.c3 * b.c2 + a.c4 * b.c1)) := ⟨_, rfl⟩
  obtain ⟨f6, h6⟩ : ∃ f, f = a.c2 * b.c4 + (a.c3 * b.c3 + a.c4 * b.c2) := ⟨_, rfl⟩
  obtain ⟨f7, h7⟩ : ∃ f, f = a.c3 * b.c4 + a.c4 * b.c3 := ⟨_, rfl⟩
  obtain ⟨f8, h8⟩ : ∃ f, f = a.c4 * b.c4 := ⟨_, rfl⟩
  have hprod : ev θ a * ev θ b = f0 + f1 * θ + f2 * θ ^ 2 + f3 * θ ^ 3 + f4 * θ ^ 4 +
      (f5 * θ ^ 5 + f6 * θ ^ 6 + f7 * θ ^ 7 + f8 * θ ^ 8) := by
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]; simp only [ev]; push_cast; ring
  rw [Mem, TM.mul, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  obtain ⟨E, hE⟩ : ∃ E, E = a.mag * b.e + (b.mag * a.e + (a.e * b.e +
    (f5.natAbs + (f6.natAbs + (f7.natAbs + f8.natAbs))))) := ⟨_, rfl⟩
  rw [← hE]
  simp only [ev] at *
  have t5 := abs_ev_tail hθ f5 5
  have t6 := abs_ev_tail hθ f6 6
  have t7 := abs_ev_tail hθ f7 7
  have t8 := abs_ev_tail hθ f8 8
  -- the error of the product
  set A := (a.c0 : ℝ) + a.c1 * θ + a.c2 * θ ^ 2 + a.c3 * θ ^ 3 + a.c4 * θ ^ 4
  set B := (b.c0 : ℝ) + b.c1 * θ + b.c2 * θ ^ 2 + b.c3 * θ ^ 3 + b.c4 * θ ^ 4
  have ha' : |x * KI - A| ≤ a.e := ha
  have hb' : |y * KI - B| ≤ b.e := hb
  have p1 : |A * (y * KI - B) + B * (x * KI - A) + (x * KI - A) * (y * KI - B)| ≤
      a.mag * b.e + b.mag * a.e + a.e * b.e := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      rw [abs_mul] <;> gcongr
  have r0 : |((f0 : ℝ) - KI * ((f0 / KI : Int) : ℝ)) * 1| ≤ KI := by rw [mul_one]; exact floor_err f0
  have rk : ∀ (f : Int) (k : ℕ), |((f : ℝ) - KI * ((f / KI : Int) : ℝ)) * θ ^ k| ≤ KI := by
    intro f k
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hθ)).trans (floor_err f)
  have r1 := rk f1 1
  have r2 := rk f2 2
  have r3 := rk f3 3
  have r4 := rk f4 4
  have hdiv := nat_div_ge E
  have hEr : (E : ℝ) = a.mag * b.e + (b.mag * a.e + (a.e * b.e +
    (f5.natAbs + (f6.natAbs + (f7.natAbs + f8.natAbs))))) := by rw [hE]; push_cast; ring
  have hK : (0:ℝ) < KI := by norm_num
  have main : |(x * y * KI - (((f0 / KI : Int) : ℝ) + ((f1 / KI : Int) : ℝ) * θ + ((f2 / KI : Int) : ℝ) * θ ^ 2 +
      ((f3 / KI : Int) : ℝ) * θ ^ 3 + ((f4 / KI : Int) : ℝ) * θ ^ 4)) * KI| ≤ (((E / KN + 6 : ℕ) : ℝ)) * KI := by
    have e : (x * y * KI - (((f0 / KI : Int) : ℝ) + ((f1 / KI : Int) : ℝ) * θ + ((f2 / KI : Int) : ℝ) * θ ^ 2 +
      ((f3 / KI : Int) : ℝ) * θ ^ 3 + ((f4 / KI : Int) : ℝ) * θ ^ 4)) * KI =
      (A * (y * KI - B) + B * (x * KI - A) + (x * KI - A) * (y * KI - B)) +
      (f5 * θ ^ 5 + f6 * θ ^ 6 + f7 * θ ^ 7 + f8 * θ ^ 8) +
      (((f0 : ℝ) - KI * ((f0 / KI : Int) : ℝ)) * 1 + ((f1 : ℝ) - KI * ((f1 / KI : Int) : ℝ)) * θ ^ 1 +
       ((f2 : ℝ) - KI * ((f2 / KI : Int) : ℝ)) * θ ^ 2 + ((f3 : ℝ) - KI * ((f3 / KI : Int) : ℝ)) * θ ^ 3 +
       ((f4 : ℝ) - KI * ((f4 / KI : Int) : ℝ)) * θ ^ 4) := by
      linear_combination hprod
    rw [e]
    have hd : (((E / KN + 6 : ℕ) : ℝ)) * KI = KI * (((E / KN : ℕ) : ℝ) + 1) + 5 * KI := by push_cast; ring
    rw [hd]
    clear e hd hprod ha hb hA hB ha' hb' h0 h1 h2 h3 h4 h5 h6 h7 h8 hE
    generalize A * (y * KI - B) + B * (x * KI - A) + (x * KI - A) * (y * KI - B) = P at *
    generalize (f5 : ℝ) * θ ^ 5 = g5 at *
    generalize (f6 : ℝ) * θ ^ 6 = g6 at *
    generalize (f7 : ℝ) * θ ^ 7 = g7 at *
    generalize (f8 : ℝ) * θ ^ 8 = g8 at *
    generalize ((f0 : ℝ) - KI * ((f0 / KI : Int) : ℝ)) * 1 = q0 at *
    generalize ((f1 : ℝ) - KI * ((f1 / KI : Int) : ℝ)) * θ ^ 1 = q1 at *
    generalize ((f2 : ℝ) - KI * ((f2 / KI : Int) : ℝ)) * θ ^ 2 = q2 at *
    generalize ((f3 : ℝ) - KI * ((f3 / KI : Int) : ℝ)) * θ ^ 3 = q3 at *
    generalize ((f4 : ℝ) - KI * ((f4 / KI : Int) : ℝ)) * θ ^ 4 = q4 at *
    generalize KI * (((E / KN : ℕ) : ℝ) + 1) = W at *
    generalize ((KI : Int) : ℝ) = K at *
    rw [abs_le] at *
    constructor <;> linarith [p1.1, p1.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, r0.1, r0.2, r1.1, r1.2,
      r2.1, r2.2, r3.1, r3.2, r4.1, r4.2]
  rw [abs_mul, abs_of_pos hK] at main
  exact le_of_mul_le_mul_right main hK

end ThreeWell.Cert

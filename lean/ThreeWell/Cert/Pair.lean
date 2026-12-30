import ThreeWell.Cert.Param
import ThreeWell.Cert.Primal

/-! Solution branches `v(t) = v₀ + t w(t)` starting from an exact solution `v₀` at `t = 0`.

A pair `(a, b)` stands for `a + t b`; the products are exact, so the term without `t` is the value at `t = 0`. -/

namespace ThreeWell.Cert

variable {θ : ℝ}

def PT (_ : TM) : Type := TM × TM

variable {T : TM}
instance : Add (PT T) := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
instance : Sub (PT T) := ⟨fun x y => (x.1 - y.1, x.2 - y.2)⟩
instance : Mul (PT T) := ⟨fun x y => (x.1 * y.1, x.1 * y.2 + (x.2 * y.1 + T * (x.2 * y.2)))⟩
instance : Zero (PT T) := ⟨(0, 0)⟩
instance : One (PT T) := ⟨(1, 0)⟩

/-- first component: the value at `t`; second component: the value at `0` -/
def PR (θ t : ℝ) (T : TM) (x : ℝ × ℝ) (X : PT T) : Prop := Mem θ x.2 X.1 ∧ ∃ d, Mem θ d X.2 ∧ x.1 = x.2 + t * d

theorem pr_rl (hθ : |θ| ≤ 1) {t : ℝ} (ht : Mem θ t T) : Par.Rl (PR θ t T) where
  add := by
    rintro ⟨x, x0⟩ ⟨y, y0⟩ X Y ⟨h1, d, h2, h3⟩ ⟨k1, d', k2, k3⟩
    exact ⟨mem_add h1 k1, d + d', mem_add h2 k2, by simp only at h3 k3 ⊢; rw [Prod.fst_add, Prod.snd_add, h3, k3]; ring⟩
  sub := by
    rintro ⟨x, x0⟩ ⟨y, y0⟩ X Y ⟨h1, d, h2, h3⟩ ⟨k1, d', k2, k3⟩
    exact ⟨mem_sub h1 k1, d - d', mem_sub h2 k2, by simp only at h3 k3 ⊢; rw [Prod.fst_sub, Prod.snd_sub, h3, k3]; ring⟩
  mul := by
    rintro ⟨x, x0⟩ ⟨y, y0⟩ X Y ⟨h1, d, h2, h3⟩ ⟨k1, d', k2, k3⟩
    exact ⟨mem_mul hθ h1 k1, x0 * d' + (d * y0 + t * (d * d')),
      mem_add (mem_mul hθ h1 k2) (mem_add (mem_mul hθ h2 k1) (mem_mul hθ ht (mem_mul hθ h2 k2))),
      by simp only at h3 k3 ⊢; rw [Prod.fst_mul, Prod.snd_mul, h3, k3]; ring⟩
  zero := ⟨mem_zero, 0, mem_zero, by simp⟩
  one := ⟨mem_one, 0, mem_zero, by simp⟩

/-- the parameter itself -/
def pT : PT T := (0, 1)
theorem pT_mem {t : ℝ} : PR θ t T (t, 0) pT := ⟨mem_zero, 1, mem_one, by simp⟩
/-- constants -/
def pc (x : TM) : PT T := (x, 0)
theorem pc_mem {t x : ℝ} {X : TM} (h : Mem θ x X) : PR θ t T (x, x) (pc X) := ⟨h, 0, mem_zero, by simp⟩

def pair4 (a b : V4 TM) : V4 (PT T) := ⟨(a.a, b.a), (a.b, b.b), (a.c, b.c), (a.d, b.d)⟩
def pair5 (a b : Vec5 TM) : Vec5 (PT T) :=
  ⟨pair4 a.y b.y, pair4 a.u b.u, pair4 a.w b.w, pair4 a.u' b.u', pair4 a.w' b.w'⟩
def zip4 (a b : V4 ℝ) : V4 (ℝ × ℝ) := ⟨(a.a, b.a), (a.b, b.b), (a.c, b.c), (a.d, b.d)⟩
def zip5 (a b : Vec5 ℝ) : Vec5 (ℝ × ℝ) :=
  ⟨zip4 a.y b.y, zip4 a.u b.u, zip4 a.w b.w, zip4 a.u' b.u', zip4 a.w' b.w'⟩

section
variable {R : Type} [Add R] [Mul R]
def lin4 (a : V4 R) (t : R) (b : V4 R) : V4 R := ⟨a.a + t * b.a, a.b + t * b.b, a.c + t * b.c, a.d + t * b.d⟩
def lin5 (a : Vec5 R) (t : R) (b : Vec5 R) : Vec5 R :=
  ⟨lin4 a.y t b.y, lin4 a.u t b.u, lin4 a.w t b.w, lin4 a.u' t b.u', lin4 a.w' t b.w'⟩
end

theorem lin4_mem (hθ : |θ| ≤ 1) {a b : V4 ℝ} {A B : V4 TM} {t : ℝ} (ht : Mem θ t T) (ha : MV θ a A) (hb : MV θ b B) :
    MV θ (lin4 a t b) (lin4 A T B) :=
  ⟨mem_add ha.a (mem_mul hθ ht hb.a), mem_add ha.b (mem_mul hθ ht hb.b), mem_add ha.c (mem_mul hθ ht hb.c),
    mem_add ha.d (mem_mul hθ ht hb.d)⟩
theorem lin5_mem (hθ : |θ| ≤ 1) {a b : Vec5 ℝ} {A B : Vec5 TM} {t : ℝ} (ht : Mem θ t T) (ha : M5 θ a A)
    (hb : M5 θ b B) : M5 θ (lin5 a t b) (lin5 A T B) :=
  ⟨lin4_mem hθ ht ha.y hb.y, lin4_mem hθ ht ha.u hb.u, lin4_mem hθ ht ha.w hb.w, lin4_mem hθ ht ha.u' hb.u',
    lin4_mem hθ ht ha.w' hb.w'⟩

theorem zip4_mem {a b : V4 ℝ} {A B : V4 TM} {t : ℝ} (ha : MV θ a A) (hb : MV θ b B) :
    Par.RV (PR θ t T) (zip4 (lin4 a t b) a) (pair4 A B) :=
  ⟨⟨ha.a, _, hb.a, rfl⟩, ⟨ha.b, _, hb.b, rfl⟩, ⟨ha.c, _, hb.c, rfl⟩, ⟨ha.d, _, hb.d, rfl⟩⟩
theorem zip5_mem {a b : Vec5 ℝ} {A B : Vec5 TM} {t : ℝ} (ha : M5 θ a A) (hb : M5 θ b B) :
    Par.R5 (PR θ t T) (zip5 (lin5 a t b) a) (pair5 A B) :=
  ⟨zip4_mem ha.y hb.y, zip4_mem ha.u hb.u, zip4_mem ha.w hb.w, zip4_mem ha.u' hb.u', zip4_mem ha.w' hb.w'⟩

/-- the projections respect the operations -/
theorem fst_rl : Par.Rl (fun (x : ℝ) (X : ℝ × ℝ) => x = X.1) where
  add := by rintro x y X Y rfl rfl; rfl
  sub := by rintro x y X Y rfl rfl; rfl
  mul := by rintro x y X Y rfl rfl; rfl
  zero := rfl
  one := rfl
theorem snd_rl : Par.Rl (fun (x : ℝ) (X : ℝ × ℝ) => x = X.2) where
  add := by rintro x y X Y rfl rfl; rfl
  sub := by rintro x y X Y rfl rfl; rfl
  mul := by rintro x y X Y rfl rfl; rfl
  zero := rfl
  one := rfl
theorem fst4 (a b : V4 ℝ) : Par.RV (fun (x : ℝ) (X : ℝ × ℝ) => x = X.1) a (zip4 a b) := ⟨rfl, rfl, rfl, rfl⟩
theorem snd4 (a b : V4 ℝ) : Par.RV (fun (x : ℝ) (X : ℝ × ℝ) => x = X.2) b (zip4 a b) := ⟨rfl, rfl, rfl, rfl⟩
theorem fst5 (a b : Vec5 ℝ) : Par.R5 (fun (x : ℝ) (X : ℝ × ℝ) => x = X.1) a (zip5 a b) :=
  ⟨fst4 _ _, fst4 _ _, fst4 _ _, fst4 _ _, fst4 _ _⟩
theorem snd5 (a b : Vec5 ℝ) : Par.R5 (fun (x : ℝ) (X : ℝ × ℝ) => x = X.2) b (zip5 a b) :=
  ⟨snd4 _ _, snd4 _ _, snd4 _ _, snd4 _ _, snd4 _ _⟩

/-- the whole system -/
def Esys {R : Type} [Add R] [Sub R] [Mul R] [One R] (i j k : Nat) (t : R) (v : Vec5 R) : Nat → R :=
  Evec (Fv i j k t v) (Cv i j k t v) (Wv v) t

theorem Esys_par {S Tp : Type} [Add S] [Sub S] [Mul S] [Zero S] [One S] [Add Tp] [Sub Tp] [Mul Tp] [Zero Tp] [One Tp]
    {ρ : S → Tp → Prop} (H : Par.Rl ρ) (i j k : Nat) {t : S} {T : Tp} (ht : ρ t T) {v : Vec5 S} {V : Vec5 Tp}
    (hv : Par.R5 ρ v V) (c : Nat) : ρ (Esys i j k t v c) (Esys i j k T V c) :=
  Par.Evec_mem H (Par.Fv_mem H i j k ht hv) (Par.Cv_mem H i j k ht hv) (Par.Wv_mem H hv) ht c

/-- data for a box with left end `t = 0` -/
structure Lim where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  T : TM
  v0 : Vec5 TM
  free : List (Fin 5 × Fin 4)
  r0 : Nat
  Y0 : List (List Int)
  w : Vec5 TM
  rw : Nat
  Y : List (List Int)
  s : List TM
  rd : Nat
  Yd : List (List Int)
  a : Fin 4
  b : Fin 4
  m : Fin 4
  n : Fin 4
  a' : Fin 4
  b' : Fin 4
  m' : Fin 4
  n' : Fin 4

namespace Lim
variable (L : Lim)
def B0 : Box where
  i := L.i; j := L.j; k := L.k; t := 0; v := L.v0; free := L.free; r := L.r0; Y := L.Y0
  s := []; rd := 0; Yd := []; m1 := 0; a := 0; b := 0; m := 0; n := 0; a' := 0; b' := 0; m' := 0; n' := 0; p := []; q := []
def W : Vec5 TM := L.w.widen (11 * L.rw)
def B : Box where
  i := L.i; j := L.j; k := L.k; t := L.T; v := lin5 L.B0.V L.T L.W; free := L.free; r := 0; Y := L.Y
  s := L.s; rd := L.rd; Yd := L.Yd; m1 := 0; a := L.a; b := L.b; m := L.m; n := L.n
  a' := L.a'; b' := L.b'; m' := L.m'; n' := L.n'; p := []; q := []
def E1 (c : Nat) : TM := (Esys L.i L.j L.k (pT : PT L.T) (pair5 L.B0.V L.w) c).2
def okw : Bool := krawOK 11 L.Y L.B.J L.E1 L.rw 11
end Lim

theorem V4.widen_zero_mem {x : V4 ℝ} {X : V4 TM} (h : MV θ x X) : MV θ x (X.widen (11 * 0)) := by
  have := V4.widen_mem (r := 11 * 0) h (o := fun _ => 0) (fun a => by simp)
  simpa [V4.add] using this
theorem Vec5.widen_zero_mem {x : Vec5 ℝ} {X : Vec5 TM} (h : M5 θ x X) : M5 θ x (X.widen (11 * 0)) :=
  ⟨V4.widen_zero_mem h.y, V4.widen_zero_mem h.u, V4.widen_zero_mem h.w, V4.widen_zero_mem h.u', V4.widen_zero_mem h.w'⟩

open Finset in
theorem lim_branch (hθ : |θ| ≤ 1) (L : Lim) {t : ℝ} (ht : Mem θ t L.T) (ht0 : t ≠ 0) (h0 : L.B0.ok1 = true)
    (h1 : L.okw = true) : ∃ v0 w : Vec5 ℝ, M5 θ v0 L.B0.V ∧ M5 θ w L.W ∧ M5 θ (lin5 v0 t w) L.B.V ∧
      (∀ c < 11, Esys L.i L.j L.k 0 v0 c = 0) ∧ ∀ c < 11, Esys L.i L.j L.k t (lin5 v0 t w) c = 0 := by
  obtain ⟨v0, hv0, hE0⟩ := primal hθ L.B0 (t := 0) mem_zero h0
  have hE0' : ∀ c < 11, Esys L.i L.j L.k 0 v0 c = 0 := hE0
  let free : Fin 11 → Fin 5 × Fin 4 := fun b => L.free.getD b (0, 0)
  let w : (Fin 11 → ℝ) → Vec5 ℝ := fun h => (ctr5 θ L.w).add (off free h)
  let v : (Fin 11 → ℝ) → Vec5 ℝ := fun h => lin5 v0 t (w h)
  have hK : (0:ℝ) < ((KI : Int) : ℝ) := by norm_num
  have hw : ∀ h : Fin 11 → ℝ, (∀ b, |h b| ≤ L.rw / KI) → M5 θ (w h) L.W := by
    intro h hh
    refine Vec5.widen_mem (ctr5_mem _) fun s => ?_
    have := off_le free h hh (div_nonneg (Nat.cast_nonneg _) hK.le) s
    calc |off free h s| * KI ≤ ((11 : ℕ) * (L.rw / KI)) * KI := mul_le_mul_of_nonneg_right this hK.le
      _ = ((11 * L.rw : ℕ) : ℝ) := by rw [mul_assoc, div_mul_cancel₀ _ hK.ne']; push_cast; ring
  have hv : ∀ h : Fin 11 → ℝ, (∀ b, |h b| ≤ L.rw / KI) → M5 θ (v h) L.B.V := fun h hh =>
    Vec5.widen_zero_mem (lin5_mem hθ ht hv0 (hw h hh))
  have get : ∀ h (s : Fin 5 × Fin 4), ((v h).get s.1).get s.2 = (v0.get s.1).get s.2 +
      t * (((ctr5 θ L.w).get s.1).get s.2 + off free h s) := by
    intro h s
    rw [← Vec5.add_get]
    obtain ⟨m, a⟩ := s
    fin_cases m <;> fin_cases a <;> rfl
  obtain ⟨h, hh, hE⟩ := kraw_check hθ (n := 11) h1
    (fun h c => Esys L.i L.j L.k t (v h) c / t)
    (fun h h' c b => Jcol ((Fv L.i L.j L.k t (v h)).mid (Fv L.i L.j L.k t (v h')))
      ((Cv L.i L.j L.k t (v h)).mid (Cv L.i L.j L.k t (v h'))) t (wel L.i L.j L.k (free b).1)
        (((v h).get (free b).1).mid ((v h').get (free b).1)) (free b).2 c)
    (by
      intro h h' _ _ c
      rw [← sub_div]
      change (Evec _ _ _ _ _ - Evec _ _ _ _ _) / t = _
      rw [slope, ← off_sum free h h' (fun s => Jcol ((Fv L.i L.j L.k t (v h)).mid (Fv L.i L.j L.k t (v h')))
        ((Cv L.i L.j L.k t (v h)).mid (Cv L.i L.j L.k t (v h'))) t (wel L.i L.j L.k s.1)
        (((v h).get s.1).mid ((v h').get s.1)) s.2 c), sum_div]
      refine sum_congr rfl fun s _ => ?_
      rw [get, get]
      field_simp; ring)
    (by
      intro h h' hh hh' c b
      have m := hv h hh
      have m' := hv h' hh'
      exact Jcol_mem hθ ((Fv_mem hθ _ _ _ ht m).mid (Fv_mem hθ _ _ _ ht m'))
        ((Cv_mem hθ _ _ _ ht m).mid (Cv_mem hθ _ _ _ ht m')) ht _ ((m.get _).mid (m'.get _)) _ _)
    (by
      intro c
      have e : w 0 = ctr5 θ L.w := by
        have : off free 0 = fun _ => 0 := by ext s; simp [off]
        simp only [w, this, Vec5.add_zero]
      have p := Esys_par (pr_rl hθ ht) L.i L.j L.k (pT_mem (t := t)) (zip5_mem (t := t) (T := L.T) hv0 (ctr5_mem L.w)) c
      have f1 := Esys_par fst_rl L.i L.j L.k (t := t) (T := (t, (0:ℝ))) rfl (fst5 (lin5 v0 t (ctr5 θ L.w)) v0) c
      have f2 := Esys_par snd_rl L.i L.j L.k (t := (0:ℝ)) (T := (t, (0:ℝ))) rfl (snd5 (lin5 v0 t (ctr5 θ L.w)) v0) c
      obtain ⟨-, d, hd, hd'⟩ := p
      rw [← f1, ← f2, hE0' c c.2, zero_add] at hd'
      simp only [v, e]
      rw [hd', mul_div_cancel_left₀ _ ht0]
      exact hd)
  refine ⟨v0, w h, hv0, hw h hh, hv h hh, hE0', fun c hc => ?_⟩
  have := hE ⟨c, hc⟩
  simpa [ht0] using this

end ThreeWell.Cert

import ThreeWell.Cert.Sound

/-! The parts of `Sound.lean` in a form that is used for the two limits. -/

open Matrix

namespace ThreeWell.Cert

variable {θ : ℝ}

/-- the spaces `L_l` -/
def Lsp (i j : Fin 3) (v : Vec5 ℝ) (l : Fin 3) : Submodule ℝ Q4 :=
  if l = i then Submodule.span ℝ {toQ v.y} else
    if l = j then Submodule.span ℝ {toQ v.u, toQ v.w} else Submodule.span ℝ {toQ v.u', toQ v.w'}

theorem Lsp_i (i j : Fin 3) (v : Vec5 ℝ) : Lsp i j v i = Submodule.span ℝ {toQ v.y} := by simp [Lsp]
theorem Lsp_j {i j : Fin 3} (h : i ≠ j) (v : Vec5 ℝ) : Lsp i j v j = Submodule.span ℝ {toQ v.u, toQ v.w} := by
  simp [Lsp, h.symm]
theorem Lsp_k {i j k : Fin 3} (h : i ≠ k) (h' : j ≠ k) (v : Vec5 ℝ) :
    Lsp i j v k = Submodule.span ℝ {toQ v.u', toQ v.w'} := by simp [Lsp, h.symm, h'.symm]

/-- independence of two quaternions -/
def Indep (u w : V4 ℝ) : Prop := ∃ m n : Fin 4, toQ u m * toQ w n - toQ u n * toQ w m ≠ 0

structure Core (i j k : Fin 3) (t : ℝ) (v : Vec5 ℝ) : Prop where
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  hy : toQ v.y ≠ 0
  mu : Indep v.u v.w
  mu' : Indep v.u' v.w'
  forms : ∃ (α β : M3) (c : ℝ), ∀ l y, G α β c t l y ≤ 0 ∧ (G α β c t l y = 0 ↔ y ∈ Lsp i j v l)

theorem core (hθ : |θ| ≤ 1) (B : Box) {t : ℝ} (ht : Mem θ t B.t) {v : Vec5 ℝ} (hv : M5 θ v B.V)
    (h2 : B.ok2 = true) (h3 : B.ok3 = true) (h4 : B.ok4 = true) : Core B.i B.j B.k t v := by
  obtain ⟨s, hs, hG⟩ := dual hθ B ht hv h2
  simp only [Box.ok3, Box.ok4, Bool.and_eq_true, decide_eq_true_eq] at h3 h4
  obtain ⟨⟨⟨⟨⟨⟨hij, hik, hjk⟩, d⟩, d'⟩, y0⟩, mn⟩, mn'⟩ := h3
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h4
  have hH := fun k => Hm_mem hθ hs ht k
  have pos := fun {x : ℝ} {X : TM} (h : Mem θ x X) (h' : X.pos = true) => pos_of_pos hθ h h'
  have y0' : toQ v.y B.m1 ≠ 0 := by rw [toQ_get]; exact ne_of_nz hθ (hv.y.get _) y0
  have hy : toQ v.y ≠ 0 := fun h => y0' (by rw [h]; rfl)
  have mu : toQ v.u B.m * toQ v.w B.n - toQ v.u B.n * toQ v.w B.m ≠ 0 := by
    simp only [toQ_get]; exact ne_of_nz hθ (minor_mem hθ hv.u hv.w _ _) mn
  have mu' : toQ v.u' B.m' * toQ v.w' B.n' - toQ v.u' B.n' * toQ v.w' B.m' ≠ 0 := by
    simp only [toQ_get]; exact ne_of_nz hθ (minor_mem hθ hv.u' hv.w' _ _) mn'
  have G : ∀ c < 18, ∀ (k : Fin 3), pairK B.i B.j B.k c = k →
      bil (HG (toM (alph s)) (toM (bet s)) 1 t k) (toQ (pairX v B.a B.b B.a' B.b' c)) (toQ (pairY v c)) = 0 := by
    intro c hc k hk
    rw [← grow_eq, ← hk, hG c hc, sub_self]
  refine ⟨hij, hik, hjk, hy, ⟨_, _, mu⟩, ⟨_, _, mu'⟩, toM (alph s), toM (bet s), 1, ?_⟩
  intro l z
  rw [G_eq_bil]
  have sy := HE_symm (toM (alph s) * U t l + toM (bet s) * cof (U t l)) 1
  have : l = B.i ∨ l = B.j ∨ l = B.k := by
    have a1 := hij; have a2 := hik; have a3 := hjk
    generalize B.i = i at *; generalize B.j = j at *; generalize B.k = k at *
    clear * - a1 a2 a3; revert i j k l; decide
  rcases this with rfl | rfl | rfl
  · rw [Lsp_i]
    refine line_kernel sy (Hm_eq s t B.i) B.m1 (pos ((hH _).get _ _) g1) (pos (min2_mem hθ (hH _) _ _) g2)
      (pos (min3_mem hθ (hH _) _ _ _) g3) y0' (fun a => ?_) z
    rw [← toQ_unit]
    fin_cases a
    exacts [G 0 (by norm_num) B.i rfl, G 1 (by norm_num) B.i rfl, G 2 (by norm_num) B.i rfl,
      G 3 (by norm_num) B.i rfl]
  · rw [Lsp_j hij]
    refine plane_kernel sy (Hm_eq s t B.j) d (pos ((hH _).get _ _) g4) (pos (min2_mem hθ (hH _) _ _) g5) mu
      (G 4 (by norm_num) B.j rfl) (G 5 (by norm_num) B.j rfl) (G 6 (by norm_num) B.j rfl) ?_ ?_ ?_ ?_ z <;>
      rw [← toQ_unit]
    exacts [G 7 (by norm_num) B.j rfl, G 8 (by norm_num) B.j rfl, G 9 (by norm_num) B.j rfl,
      G 10 (by norm_num) B.j rfl]
  · rw [Lsp_k hik hjk]
    refine plane_kernel sy (Hm_eq s t B.k) d' (pos ((hH _).get _ _) g6) (pos (min2_mem hθ (hH _) _ _) g7) mu'
      (G 11 (by norm_num) B.k rfl) (G 12 (by norm_num) B.k rfl) (G 13 (by norm_num) B.k rfl) ?_ ?_ ?_ ?_ z <;>
      rw [← toQ_unit]
    exacts [G 14 (by norm_num) B.k rfl, G 15 (by norm_num) B.k rfl, G 16 (by norm_num) B.k rfl,
      G 17 (by norm_num) B.k rfl]

theorem yF_mem {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : Vec5 ℝ) (n : Fin 5) :
    yF v n ∈ Lsp i j v (welF i j k n) := by
  fin_cases n
  · change toQ v.y ∈ Lsp i j v i; rw [Lsp_i]; exact Submodule.mem_span_singleton_self _
  · change toQ v.u ∈ Lsp i j v j; rw [Lsp_j hij]; exact Submodule.subset_span (by simp)
  · change toQ v.w ∈ Lsp i j v j; rw [Lsp_j hij]; exact Submodule.subset_span (by simp)
  · change toQ v.u' ∈ Lsp i j v k; rw [Lsp_k hik hjk]; exact Submodule.subset_span (by simp)
  · change toQ v.w' ∈ Lsp i j v k; rw [Lsp_k hik hjk]; exact Submodule.subset_span (by simp)

theorem mk_data {i j k : Fin 3} {t : ℝ} {M : M3} {v : Vec5 ℝ} (K : Core i j k t v)
    (C : C1 t M (welF i j k) (yF v)) (p q : Fin 3 → ℝ)
    (hj : ∀ z ∈ Submodule.span ℝ {toQ v.u, toQ v.w}, z ≠ 0 →
      0 < p ⬝ᵥ (cof (Rq (toQ v.y) * U t i - Rq z * U t j) *ᵥ q))
    (hk : ∀ z ∈ Submodule.span ℝ {toQ v.u', toQ v.w'}, z ≠ 0 →
      0 < p ⬝ᵥ (cof (Rq (toQ v.y) * U t i - Rq z * U t k) *ᵥ q))
    (h1 : ∑ a, M a i ^ 2 ≠ 1) (h2 : ∑ a, M a i ^ 2 ≠ t ^ 2) : Nonempty (Data t M) := by
  obtain ⟨hij, hik, hjk, hy, ⟨m, n, mu⟩, ⟨m', n', mu'⟩, α, β, c, hf⟩ := K
  exact ⟨{
    i := i, j := j, k := k, hij := hij, hik := hik, hjk := hjk, L := Lsp i j v
    yi := toQ v.y, hyi := hy, hLi := Lsp_i i j v
    hLj := by rw [Lsp_j hij]; exact finrank_pair mu
    hLk := by rw [Lsp_k hik hjk]; exact finrank_pair mu'
    N := 5, w := welF i j k, y := yF v
    hyL := yF_mem hij hik hjk v
    mass := C.mass, hM := C.hM, hcof := C.hcof, hdet := C.hdet
    α := α, β := β, c := c
    hG := fun l y => (hf l y).1
    hker := fun l y => (hf l y).2
    p := p, q := q
    hsep := by
      rintro l (rfl | rfl) x hx hx0
      · rw [Lsp_j hij] at hx; exact hj x hx hx0
      · rw [Lsp_k hik hjk] at hx; exact hk x hx hx0
    hone := h1
    ht := h2 }⟩

end ThreeWell.Cert

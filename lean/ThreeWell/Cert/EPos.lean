import ThreeWell.Cert.EForm
open Matrix Finset
namespace ThreeWell.Cert

theorem pos_aux {E E' X k : ℝ} (h : 0 < E) (hk : 0 < k) (e : k * E = E' * X) (W : 0 ≤ E') : 0 < X :=
  pos_of_mul_pos_right (e ▸ mul_pos hk h) W

theorem esep_pos {p q : Nat → ℝ} {e : ℝ} (he : e ≠ 0) {i k : Fin 3} {y u w : V4 ℝ} (hy : toQ y ≠ 0)
    (h1 : 0 < esep p q e i k y u u)
    (h2 : 0 < esep p q e i k y u u * esep p q e i k y w w - esep p q e i k y u w * esep p q e i k y u w)
    {x : Q4} (hx : x ∈ Submodule.span ℝ {toQ u, toQ w}) (hx0 : x ≠ 0) :
    0 < (![p 0, p 1, p 2]) ⬝ᵥ (cof (Rq (scale e (toQ y)) * U (1 + e) i - Rq (scale e x) * U (1 + e) k) *ᵥ
      ![q 0, q 1, q 2]) := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [← toQ_comb] at hx0 ⊢
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx0
    rw [toQ_comb, hc.1, hc.2]; simp
  have q2 : 0 < esep p q e i k y (comb α β u w) (comb α β u w) := by
    have e1 := esep_comb p q e i k y u w α β
    revert e1 h1 h2
    generalize esep p q e i k y (comb α β u w) (comb α β u w) = E
    generalize esep p q e i k y u u = A
    generalize esep p q e i k y u w = B
    generalize esep p q e i k y w w = C
    intro h1 h2 e1
    rw [e1]; exact quad2 h1 h2 hne
  have e2 := esep_eq p q i k y (comb α β u w) (scale_ne he hy) (scale_ne he hx0)
  have W : ∀ x : V4 ℝ, 0 ≤ eW e x x := fun x => by rw [eW_eq, ← nsq_scale]; exact nsq_nonneg _
  have W' := mul_nonneg (W y) (W (comb α β u w))
  have he2 : 0 < e ^ 2 := by positivity
  exact pos_aux q2 he2 e2 W'

end ThreeWell.Cert

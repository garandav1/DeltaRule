module

public import DeltaMathlib.Reducido

/-!
# Fase 3 (II): la derivada formal `pderiv` sobre polinomios reducidos

`MvPolynomial.pderiv x` es la derivada parcial formal de Mathlib y es una
`Derivation` (cumple la regla de Leibniz). Sobre polinomios reducidos de F₂[σ]
coincide con la derivada booleana:

* `pderiv_reducido`: la derivada de un polinomio reducido es reducida.
* `eval_pderiv`: ∂a/∂x (w) = a(w[x:=1]) − a(w[x:=0])  (Prop. 1 de [Calc09]).
* `libre_iff`: para a reducido, x no aparece en a sii el valor de a no
  depende de x sii ∂a/∂x = 0.

Sin la hipótesis de reducido falla: ∂(x²)/∂x = 2x = 0, pero x² ≡ x.
-/

@[expose] public section

namespace DeltaMathlib

open MvPolynomial

variable {σ : Type} [DecidableEq σ]

omit [DecidableEq σ] in
theorem pderiv_reducido {p : Pol σ} (hp : Reducido p) (x : σ) : Reducido (pderiv x p) := by
  rw [as_sum p, map_sum]
  refine reducido_sum _ _ fun m hm => ?_
  rw [pderiv_monomial]
  refine reducido_monomial (fun i => ?_) _
  rw [Finsupp.tsub_apply]
  exact tsub_le_self.trans ((reducido_iff p).mp hp m hm i)

/-- El valor de un monomio sin x no depende de x. -/
theorem eval_update_monomial {m : σ →₀ ℕ} {x : σ} (hx : m x = 0) (w : σ → ZMod 2) (b : ZMod 2)
    (c : ZMod 2) : eval (Function.update w x b) (monomial m c) = eval w (monomial m c) := by
  rw [eval_monomial, eval_monomial]
  congr 1
  apply Finsupp.prod_congr
  intro i hi
  have hix : i ≠ x := fun e => (Finsupp.mem_support_iff.mp hi) (e ▸ hx)
  rw [Function.update_of_ne hix]

theorem eval_pderiv_monomial {m : σ →₀ ℕ} {x : σ} (hm : m x ≤ 1) (w : σ → ZMod 2) (c : ZMod 2) :
    eval w (pderiv x (monomial m c)) =
      eval (Function.update w x 1) (monomial m c) - eval (Function.update w x 0) (monomial m c) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h0 | h1
  · rw [pderiv_monomial, h0, Nat.cast_zero, mul_zero, monomial_zero, map_zero,
      eval_update_monomial h0, eval_update_monomial h0, sub_self]
  · set m' := m - Finsupp.single x 1 with hm'
    have hle : Finsupp.single x 1 ≤ m := Finsupp.single_le_iff.mpr h1.ge
    have hsplit : m = m' + Finsupp.single x 1 := (tsub_add_cancel_of_le hle).symm
    have hx' : m' x = 0 := by
      rw [hm', Finsupp.tsub_apply, h1, Finsupp.single_eq_same]
    rw [pderiv_monomial, h1, Nat.cast_one, mul_one, ← hm', hsplit, monomial_add_single, pow_one,
      map_mul, map_mul, eval_X, eval_X, Function.update_self, Function.update_self,
      eval_update_monomial hx', eval_update_monomial hx', mul_one, mul_zero, sub_zero]

/-- **La derivada formal es la derivada booleana** sobre polinomios reducidos
(Prop. 1 de [Calc09], versión algebraica). -/
theorem eval_pderiv {p : Pol σ} (hp : Reducido p) (x : σ) (w : σ → ZMod 2) :
    eval w (pderiv x p) = eval (Function.update w x 1) p - eval (Function.update w x 0) p := by
  rw [as_sum p]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m hm =>
    eval_pderiv_monomial ((reducido_iff p).mp hp m hm x) w _

omit [DecidableEq σ] in
/-- Si la derivada de un polinomio reducido es nula, x no aparece en él. -/
theorem libre_of_pderiv_eq_zero {p : Pol σ} (hp : Reducido p) {x : σ} (h : pderiv x p = 0) :
    ∀ m ∈ p.support, m x = 0 := by
  intro m hm
  by_contra hne
  have hm1 : m x = 1 :=
    le_antisymm ((reducido_iff p).mp hp m hm x) (Nat.one_le_iff_ne_zero.mpr hne)
  have hc := coeff_pderiv (i := x) p (m - Finsupp.single x 1)
  rw [h, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm1.ge),
    Finsupp.tsub_apply, hm1, Finsupp.single_eq_same] at hc
  have h0 : p.coeff m = 0 := by simpa [eq_comm] using hc
  exact (mem_support_iff.mp hm) h0

omit [DecidableEq σ] in
theorem mem_vars_iff_exists {p : Pol σ} {x : σ} : x ∈ p.vars ↔ ∃ m ∈ p.support, m x ≠ 0 := by
  rw [mem_vars_iff_mem_support]
  simp only [Finsupp.mem_support_iff]

/-- Para polinomios reducidos son equivalentes: x no aparece, el valor no
depende de x, y la derivada respecto de x es nula. -/
theorem libre_iff {p : Pol σ} (hp : Reducido p) (x : σ) :
    (x ∉ p.vars ↔ ∀ (w : σ → ZMod 2) (b : ZMod 2), eval (Function.update w x b) p = eval w p) ∧
    (x ∉ p.vars ↔ pderiv x p = 0) := by
  have h1 : x ∉ p.vars → ∀ (w : σ → ZMod 2) (b : ZMod 2),
      eval (Function.update w x b) p = eval w p := by
    intro hx w b
    rw [mem_vars_iff_exists] at hx
    simp only [not_exists, not_and, ne_eq, not_not] at hx
    rw [as_sum p]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun m hm => eval_update_monomial (hx m hm) w b _
  have h2 : (∀ (w : σ → ZMod 2) (b : ZMod 2), eval (Function.update w x b) p = eval w p) →
      pderiv x p = 0 := by
    intro h
    apply reducido_eq_zero (pderiv_reducido hp x)
    intro w
    rw [eval_pderiv hp, h, h, sub_self]
  have h3 : pderiv x p = 0 → x ∉ p.vars := by
    intro h hx
    obtain ⟨m, hm, hne⟩ := mem_vars_iff_exists.mp hx
    exact hne (libre_of_pderiv_eq_zero hp h m hm)
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

end DeltaMathlib

module

public import DeltaMathlib.Derivada

/-!
# Fase 3 (III): la regla δ en F₂[σ] con la derivación `pderiv`

Definición 2 de [Calc09], escrita con las operaciones de Mathlib:

  δₓ(a₁, a₂) = Φ(1 + (1 + a₁a₂)(1 + a₁ ∂ₓa₂ + a₂ ∂ₓa₁ + ∂ₓa₁ ∂ₓa₂)).

Para a₁, a₂ reducidos:

* `eval_δ`: δₓ(a₁, a₂)(w) = 1 − (1 − a₁a₂)(w[x:=0]) · (1 − a₁a₂)(w[x:=1]),
  es decir, δ es ∃x (a₁ ∧ a₂)  (`δ_eq_one_iff`).
* `reducido_δ` y `x_no_en_δ`: δ es reducido y x no aparece en él.
-/

@[expose] public section

namespace DeltaMathlib

open MvPolynomial

variable {σ : Type} [DecidableEq σ]

/-- La regla δ (Def. 2 de [Calc09]). -/
noncomputable def δ (x : σ) (a b : Pol σ) : Pol σ :=
  Φ (1 + (1 + a * b) * (1 + a * pderiv x b + b * pderiv x a + pderiv x a * pderiv x b))

omit [DecidableEq σ] in
theorem reducido_δ (x : σ) (a b : Pol σ) : Reducido (δ x a b) := reducido_Φ _

/-- Identidad de F₂ que hay detrás de la regla. -/
theorem identidad_F₂ (a0 a1 b0 b1 : ZMod 2) :
    1 + (1 + a0 * b0) * (1 + a0 * (b1 - b0) + b0 * (a1 - a0) + (a1 - a0) * (b1 - b0)) =
      1 - (1 - a0 * b0) * (1 - a1 * b1) ∧
    1 + (1 + a1 * b1) * (1 + a1 * (b1 - b0) + b1 * (a1 - a0) + (a1 - a0) * (b1 - b0)) =
      1 - (1 - a0 * b0) * (1 - a1 * b1) := by
  revert a0 a1 b0 b1
  decide

/-- **Valor de la regla**: δₓ(a₁, a₂) vale ∃x (a₁ ∧ a₂). -/
theorem eval_δ {a b : Pol σ} (ha : Reducido a) (hb : Reducido b) (x : σ) (w : σ → ZMod 2) :
    eval w (δ x a b) =
      1 - (1 - eval (Function.update w x 0) a * eval (Function.update w x 0) b) *
          (1 - eval (Function.update w x 1) a * eval (Function.update w x 1) b) := by
  simp only [δ, eval_Φ, map_add, map_mul, map_one, eval_pderiv ha, eval_pderiv hb]
  rcases zmod2_cases (w x) with h | h
  · have hw : Function.update w x 0 = w := by rw [← h]; exact Function.update_eq_self x w
    rw [hw]
    exact (identidad_F₂ _ _ _ _).1
  · have hw : Function.update w x 1 = w := by rw [← h]; exact Function.update_eq_self x w
    rw [hw]
    exact (identidad_F₂ _ _ _ _).2

theorem zmod2_one_sub_mul (a b : ZMod 2) :
    1 - (1 - a) * (1 - b) = 1 ↔ a = 1 ∨ b = 1 := by
  revert a b; decide

theorem zmod2_mul_eq_one (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b; decide

/-- **Corrección y exactitud** (Prop. 2 y Cor. 1 de [Calc09], en F₂[σ]):
w satisface δₓ(a₁, a₂) sii alguna variante de w en x satisface a₁ y a₂. -/
theorem δ_eq_one_iff {a b : Pol σ} (ha : Reducido a) (hb : Reducido b) (x : σ)
    (w : σ → ZMod 2) :
    eval w (δ x a b) = 1 ↔
      ∃ t : ZMod 2, eval (Function.update w x t) a = 1 ∧ eval (Function.update w x t) b = 1 := by
  rw [eval_δ ha hb, zmod2_one_sub_mul, zmod2_mul_eq_one, zmod2_mul_eq_one]
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨t, h⟩
    rcases zmod2_cases t with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

/-- El valor de δₓ(a₁, a₂) no depende de x. -/
theorem eval_δ_update {a b : Pol σ} (ha : Reducido a) (hb : Reducido b) (x : σ)
    (w : σ → ZMod 2) (t : ZMod 2) :
    eval (Function.update w x t) (δ x a b) = eval w (δ x a b) := by
  rw [eval_δ ha hb, eval_δ ha hb, Function.update_idem, Function.update_idem]

/-- **δ elimina x**: x no aparece en δₓ(a₁, a₂) y su derivada respecto de x es nula. -/
theorem x_no_en_δ {a b : Pol σ} (ha : Reducido a) (hb : Reducido b) (x : σ) :
    x ∉ (δ x a b).vars ∧ pderiv x (δ x a b) = 0 := by
  have h := ((libre_iff (reducido_δ x a b) x).1).2 (eval_δ_update ha hb x)
  exact ⟨h, ((libre_iff (reducido_δ x a b) x).2).1 h⟩


/-! ## Regla del producto -/

/-- **Regla del producto de la derivada booleana**: sobre polinomios reducidos,
∂(ab) = a ∂b + b ∂a + ∂a ∂b (tras Φ). -/
theorem pderiv_producto {a b : Pol σ} (ha : Reducido a) (hb : Reducido b) (x : σ) :
    pderiv x (Φ (a * b)) = Φ (a * pderiv x b + b * pderiv x a + pderiv x a * pderiv x b) := by
  refine reducido_ext (pderiv_reducido (reducido_Φ _) x) (reducido_Φ _) fun w => ?_
  rw [eval_pderiv (reducido_Φ _), eval_Φ, eval_Φ, eval_Φ]
  simp only [map_add, map_mul, eval_pderiv ha, eval_pderiv hb]
  rcases zmod2_cases (w x) with h | h
  · have hw : Function.update w x 0 = w := by rw [← h]; exact Function.update_eq_self x w
    rw [hw]
    generalize eval w a = a0
    generalize eval w b = b0
    generalize eval (Function.update w x 1) a = a1
    generalize eval (Function.update w x 1) b = b1
    revert a0 b0 a1 b1
    decide
  · have hw : Function.update w x 1 = w := by rw [← h]; exact Function.update_eq_self x w
    rw [hw]
    generalize eval w a = a1
    generalize eval w b = b1
    generalize eval (Function.update w x 0) a = a0
    generalize eval (Function.update w x 0) b = b0
    revert a0 b0 a1 b1
    decide

/-- **La regla es f ∨ ∂f aplicada al producto**: por la regla del producto, el
segundo factor de la Def. 2 es 1 + ∂ₓ(a₁a₂); así δₓ(a₁, a₂) = Φ(1 + (1 + f)(1 + ∂ₓ f))
con f = Φ(a₁a₂), es decir f ∨ ∂ₓ f. -/
theorem δ_producto {a b : Pol σ} (ha : Reducido a) (hb : Reducido b) (x : σ) :
    δ x a b = Φ (1 + (1 + Φ (a * b)) * (1 + pderiv x (Φ (a * b)))) := by
  rw [pderiv_producto ha hb x]
  unfold δ
  rw [Φ_eq_iff]
  intro w
  simp only [map_add, map_mul, map_one, eval_Φ]
  ring

/-- La regla de Leibniz no vale para la derivada booleana: con a = b = x,
∂(Φ(x·x)) = 1, pero x ∂x + x ∂x = 0. -/
theorem leibniz_falla (x : σ) :
    pderiv x (Φ (X x * X x : Pol σ)) ≠ X x * pderiv x (X x) + X x * pderiv x (X x) := by
  intro h
  have e := congrArg (eval (fun _ => (0 : ZMod 2))) h
  rw [eval_pderiv (reducido_Φ _), eval_Φ, eval_Φ] at e
  simp at e

end DeltaMathlib

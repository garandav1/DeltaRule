import DeltaLean.Regla

/-!
# Ejemplos de los artículos, demostrados

* [Calc09], p. 51: ∂_b(c → a ∨ b, d → a ∧ b). El artículo da ¬c ∨ a ∨ ¬d;
  el resultado correcto es d → a. Se demuestran las dos cosas: el valor
  correcto y que el del artículo **no** es equivalente.
* [Calc09], p. 52: ∂ₓ₁(x₁(1 + x₂), x₁(1 + x₂)) ≡ 1 + x₂, es decir ¬x₂.
* [CLA08], sec. 6: ∂_La(A → ¬La, Le ∧ Mo → La) ≡ ¬(A ∧ Le ∧ Mo); el
  artículo da 1 + A + A·Le·Mo (A → Le ∧ Mo), que no es equivalente.
-/

namespace Delta.Ejemplos

open Delta

-- variables: a = 0, b = 1, c = 2, d = 3
private def a := Form.var 0
private def b := Form.var 1
private def c := Form.var 2
private def d := Form.var 3

/-- [Calc09], p. 51: el resultado correcto es d → a. -/
theorem calc09_p51 (v : Val) :
    (deltaF (.impl c (.disj a b)) (.impl d (.conj a b)) 1).eval v = (Form.impl d a).eval v := by
  simp only [deltaF_eval, Form.eval, a, b, c, d, upd]
  cases v 0 <;> cases v 2 <;> cases v 3 <;> simp

/-- [Calc09], p. 51: el resultado del artículo, ¬c ∨ a ∨ ¬d, no es equivalente
    (contraejemplo: c = ⊥, d = ⊤, a = ⊥). -/
theorem calc09_p51_articulo_incorrecto :
    ∃ v : Val, (deltaF (.impl c (.disj a b)) (.impl d (.conj a b)) 1).eval v ≠
               (Form.disj (.neg c) (.disj a (.neg d))).eval v := by
  refine ⟨fun n => n == 3, ?_⟩
  simp only [deltaF_eval]; simp [Form.eval, a, b, c, d, upd]

/-- [Calc09], p. 52: ∂ₓ₁(x₁ ∧ ¬x₂, x₁ ∧ ¬x₂) ≡ ¬x₂. -/
theorem calc09_p52 (v : Val) :
    (deltaF (.conj a (.neg b)) (.conj a (.neg b)) 0).eval v = (Form.neg b).eval v := by
  simp only [deltaF_eval, Form.eval, a, b, upd]
  cases v 0 <;> cases v 1 <;> simp

-- CLA08: A = 0, La = 1, Le = 2, Mo = 3
private def A  := Form.var 0
private def La := Form.var 1
private def Le := Form.var 2
private def Mo := Form.var 3

/-- [CLA08], sec. 6: ∂_La(A → ¬La, Le ∧ Mo → La) ≡ ¬(A ∧ Le ∧ Mo). -/
theorem cla08_sec6 (v : Val) :
    (deltaF (.impl A (.neg La)) (.impl (.conj Le Mo) La) 1).eval v =
      (Form.neg (.conj A (.conj Le Mo))).eval v := by
  simp only [deltaF_eval, Form.eval, A, La, Le, Mo, upd]
  cases v 0 <;> cases v 2 <;> cases v 3 <;> simp

/-- [CLA08], sec. 6: el resultado del artículo (A → Le ∧ Mo) no es consecuencia
    de las premisas (contraejemplo: A = ⊤, Le = ⊥, La = ⊥). -/
theorem cla08_sec6_articulo_incorrecto :
    ∃ v : Val, (Form.impl A (.neg La)).eval v = true ∧
               (Form.impl (.conj Le Mo) La).eval v = true ∧
               (Form.impl A (.conj Le Mo)).eval v = false := by
  refine ⟨fun n => n == 0, ?_⟩
  simp [Form.eval, A, La, Le, Mo]

end Delta.Ejemplos

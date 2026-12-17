import DeltaMathlib.Puente

/-!
# Fase 3 (V): los ejemplos de los artículos, en F₂[x]

Cada igualdad es una igualdad de polinomios de Mathlib. Se obtiene con
`pol_delta` y `pol_normP`: δ se calcula con la forma normal ejecutable de
la biblioteca y el núcleo de Lean comprueba el cálculo (`decide`).

Variables: a = x₀, b = x₁, c = x₂, d = x₃ (en [CLA08]: A = x₀, La = x₁,
Le = x₂, Mo = x₃).
-/

namespace DeltaMathlib.Ejemplos

open MvPolynomial Delta DeltaMathlib

/-- [Calc09], p. 52: δ_{x₀}(x₀(1 + x₁), x₀(1 + x₁)) = 1 + x₁. -/
theorem calc09_p52 :
    δ 0 (X 0 * (1 + X 1) : Pol ℕ) (X 0 * (1 + X 1)) = 1 + X 1 := by
  have hF : Φ (pol (tr (.conj (.var 0) (.neg (.var 1))))) = (X 0 * (1 + X 1) : Pol ℕ) := by
    rw [← pol_normP, show normP (tr (.conj (.var 0) (.neg (.var 1)))) = [[0], [0, 1]] from by
      decide]
    simp; ring
  rw [← hF, ← pol_delta, ← pol_normP]
  rw [show normP (delta (tr (.conj (.var 0) (.neg (.var 1))))
      (tr (.conj (.var 0) (.neg (.var 1)))) 0) = [[], [1]] from by
    set_option maxRecDepth 20000 in decide]
  simp

/-- [Calc09], p. 51: δ_b(π(c → a ∨ b), π(d → a ∧ b)) = 1 + d + ad, que es π(d → a).
(El artículo da ¬c ∨ a ∨ ¬d, que no es equivalente: ver `DeltaLean.Ejemplos`.) -/
theorem calc09_p51 :
    δ 1 (Φ (polF (.impl (.var 2) (.disj (.var 0) (.var 1)))))
        (Φ (polF (.impl (.var 3) (.conj (.var 0) (.var 1))))) =
      (1 + X 3 + X 0 * X 3 : Pol ℕ) := by
  rw [← pol_tr, ← pol_tr, ← pol_delta, ← pol_normP]
  rw [show normP (delta (tr (.impl (.var 2) (.disj (.var 0) (.var 1))))
      (tr (.impl (.var 3) (.conj (.var 0) (.var 1)))) 1) = [[], [3], [0, 3]] from by
    set_option maxRecDepth 20000 in decide]
  simp; ring

/-- [CLA08], sec. 6: δ_La(π(A → ¬La), π(Le ∧ Mo → La)) = 1 + A·Le·Mo, es decir
¬(A ∧ Le ∧ Mo). (El artículo da 1 + A + A·Le·Mo.) -/
theorem cla08_sec6 :
    δ 1 (Φ (polF (.impl (.var 0) (.neg (.var 1)))))
        (Φ (polF (.impl (.conj (.var 2) (.var 3)) (.var 1)))) =
      (1 + X 0 * (X 2 * X 3) : Pol ℕ) := by
  rw [← pol_tr, ← pol_tr, ← pol_delta, ← pol_normP]
  rw [show normP (delta (tr (.impl (.var 0) (.neg (.var 1))))
      (tr (.impl (.conj (.var 2) (.var 3)) (.var 1))) 1) = [[], [0, 2, 3]] from by
    set_option maxRecDepth 20000 in decide]
  simp

end DeltaMathlib.Ejemplos

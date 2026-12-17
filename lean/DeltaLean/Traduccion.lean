import DeltaLean.Basico

/-!
# Traducciones entre fórmulas y polinomios

`tr` es la proyección polinomial π de los artículos y `theta` es Θ.
Se demuestra que ambas conservan el valor de verdad en toda valoración:
de ahí se siguen Θ(π(F)) ≡ F y, semánticamente, π(Θ(a)) = a.
-/

namespace Delta

/-- π: fórmula → polinomio (como `tr` en Polinomios.hs). -/
def tr : Form → Poly
  | .top      => uno
  | .bot      => cero
  | .var n    => [[n]]
  | .neg a    => suma uno (tr a)
  | .conj a b => mul (tr a) (tr b)
  | .disj a b => suma (suma (tr a) (tr b)) (mul (tr a) (tr b))
  | .impl a b => suma uno (suma (tr a) (mul (tr a) (tr b)))
  | .equi a b => suma uno (suma (tr a) (tr b))

/-- Θ sobre monomios: conjunción de sus variables. -/
def thetaM : Mono → Form
  | []      => .top
  | n :: ns => .conj (.var n) (thetaM ns)

/-- Θ: polinomio → fórmula, con Θ(a + b) = ¬(Θ(a) ↔ Θ(b)). -/
def theta : Poly → Form
  | []      => .bot
  | m :: ms => .neg (.equi (thetaM m) (theta ms))

/-- `tr` es correcta: el polinomio y la fórmula tienen la misma tabla de verdad. -/
theorem tr_correcta (v : Val) (f : Form) : evalP v (tr f) = f.eval v := by
  induction f with
  | top => rfl
  | bot => rfl
  | var n => simp [tr, Form.eval]
  | neg a ih => simp [tr, Form.eval, ih]
  | conj a b iha ihb => simp [tr, Form.eval, iha, ihb]
  | disj a b iha ihb =>
    simp [tr, Form.eval, iha, ihb]; cases a.eval v <;> cases b.eval v <;> rfl
  | impl a b iha ihb =>
    simp [tr, Form.eval, iha, ihb]; cases a.eval v <;> cases b.eval v <;> rfl
  | equi a b iha ihb =>
    simp [tr, Form.eval, iha, ihb]; cases a.eval v <;> cases b.eval v <;> rfl

theorem thetaM_correcta (v : Val) (m : Mono) : (thetaM m).eval v = evalM v m := by
  induction m with
  | nil => rfl
  | cons n ns ih => simp [thetaM, Form.eval, ih]

/-- `theta` es correcta. -/
theorem theta_correcta (v : Val) (p : Poly) : (theta p).eval v = evalP v p := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    simp only [theta, Form.eval, thetaM_correcta, ih, evalP_cons]
    cases evalM v m <;> cases evalP v ms <;> rfl

/-- Θ(π(F)) ≡ F. -/
theorem theta_tr (v : Val) (f : Form) : (theta (tr f)).eval v = f.eval v := by
  rw [theta_correcta, tr_correcta]

end Delta

/-!
# Fórmulas proposicionales y polinomios sobre F₂

Fase 1 de la verificación formal de la regla de independencia (regla δ).

* Las variables son números naturales y una valoración es `Var → Bool`.
* Un monomio es una lista de variables (su producto); un polinomio, una
  lista de monomios (su suma en F₂). La semántica de un polinomio es la
  suma XOR de sus monomios, de modo que no hace falta forma canónica para
  razonar sobre su valor: la aplicación Φ (x² = x) de los artículos queda
  implícita en la evaluación booleana.
-/

namespace Delta

abbrev Var := Nat
abbrev Val := Var → Bool
abbrev Mono := List Var
abbrev Poly := List Mono

/-! ## Fórmulas -/

inductive Form where
  | top
  | bot
  | var (n : Var)
  | neg (f : Form)
  | conj (f g : Form)
  | disj (f g : Form)
  | impl (f g : Form)
  | equi (f g : Form)
  deriving Repr, DecidableEq

/-- Valor de verdad de una fórmula en una valoración. -/
def Form.eval (v : Val) : Form → Bool
  | .top      => true
  | .bot      => false
  | .var n    => v n
  | .neg f    => !f.eval v
  | .conj f g => f.eval v && g.eval v
  | .disj f g => f.eval v || g.eval v
  | .impl f g => !f.eval v || g.eval v
  | .equi f g => f.eval v == g.eval v

/-! ## Polinomios -/

/-- Valor de un monomio: conjunción de sus variables. -/
def evalM (v : Val) (m : Mono) : Bool := m.all v

/-- Valor de un polinomio: XOR de sus monomios. -/
def evalP (v : Val) : Poly → Bool
  | []      => false
  | m :: ms => evalM v m ^^ evalP v ms

def cero : Poly := []
def uno  : Poly := [[]]

/-- Suma en F₂: concatenación (la semántica es el XOR). -/
def suma (p q : Poly) : Poly := p ++ q

def mulM (m : Mono) (q : Poly) : Poly := q.map (fun m' => m ++ m')

/-- Producto: todos los productos de monomios. -/
def mul : Poly → Poly → Poly
  | [],      _ => []
  | m :: ms, q => mulM m q ++ mul ms q

/-! ## Lemas de evaluación -/

section
variable {v : Val}

@[simp] theorem evalP_nil : evalP v [] = false := rfl
@[simp] theorem evalP_cons (m : Mono) (ms : Poly) :
    evalP v (m :: ms) = (evalM v m ^^ evalP v ms) := rfl

@[simp] theorem evalM_nil : evalM v [] = true := rfl
@[simp] theorem evalM_cons (n : Var) (m : Mono) :
    evalM v (n :: m) = (v n && evalM v m) := rfl

theorem evalM_append (m m' : Mono) : evalM v (m ++ m') = (evalM v m && evalM v m') := by
  induction m with
  | nil => simp
  | cons n m ih => simp [ih, Bool.and_assoc]

theorem evalP_append (p q : Poly) : evalP v (p ++ q) = (evalP v p ^^ evalP v q) := by
  induction p with
  | nil => simp
  | cons m ms ih => simp [ih]

@[simp] theorem evalP_suma (p q : Poly) : evalP v (suma p q) = (evalP v p ^^ evalP v q) :=
  evalP_append p q

@[simp] theorem evalP_cero : evalP v cero = false := rfl
@[simp] theorem evalP_uno : evalP v uno = true := rfl

theorem evalP_mulM (m : Mono) (q : Poly) : evalP v (mulM m q) = (evalM v m && evalP v q) := by
  induction q with
  | nil => simp [mulM]
  | cons m' ms ih =>
    simp only [mulM, List.map_cons, evalP_cons] at *
    rw [evalM_append, ih]
    cases evalM v m <;> simp

@[simp] theorem evalP_mul (p q : Poly) : evalP v (mul p q) = (evalP v p && evalP v q) := by
  induction p with
  | nil => simp [mul]
  | cons m ms ih =>
    simp only [mul, evalP_append, evalP_mulM, ih, evalP_cons]
    cases evalM v m <;> cases evalP v ms <;> cases evalP v q <;> rfl

end

end Delta

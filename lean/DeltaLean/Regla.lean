import DeltaLean.Traduccion

/-!
# Derivada booleana y regla de independencia (regla δ)

Formalización de [Calc09] = G. A. Aranda-Corral, J. Borrego-Díaz,
M. M. Fernández-Lebrón, *Conservative Retractions of Propositional Logic
Theories by Means of Boolean Derivatives: Theoretical Foundations*,
Calculemus 2009, LNAI 5625, pp. 45–58.

Resultados demostrados (sin `sorry` ni axiomas adicionales):

* `shannon`: todo polinomio se descompone como a = b + x·c, con b y c sin x.
* `deriv_booleana`: la derivada ∂/∂x es la derivada booleana:
  su valor es F{x/⊤} ⊕ F{x/⊥}  (Prop. 1 de [Calc09], versión semántica).
* `deltaDef2_eq`: las dos formas de la regla (Def. 2 de [Calc09]) coinciden.
* `delta_exacta`: el valor de ∂ₓ(a₁, a₂) es ∃x (a₁ ∧ a₂).
* `deltaF_correcta`: corrección, {F, G} ⊨ ∂ₚ(F, G)  (Prop. 2).
* `deltaF_exacta`: v ⊨ ∂ₚ(F, G) sii v se extiende a un modelo de {F, G}  (Cor. 1).
* `deltaF_sin_variable`: p no aparece en ∂ₚ(F, G).
-/

namespace Delta

/-! ## Valoraciones modificadas -/

/-- `upd v x b` es la valoración v con x := b. -/
def upd (v : Val) (x : Var) (b : Bool) : Val := fun y => if y = x then b else v y

section
variable {v : Val} {x : Var}

@[simp] theorem upd_self (b : Bool) : upd v x b x = b := by simp [upd]

theorem upd_ne {y : Var} (b : Bool) (h : y ≠ x) : upd v x b y = v y := by simp [upd, h]

@[simp] theorem upd_upd (b c : Bool) : upd (upd v x c) x b = upd v x b := by
  funext y; unfold upd; by_cases h : y = x <;> simp [h]

theorem upd_eq_self : upd v x (v x) = v := by
  funext y; unfold upd; by_cases h : y = x <;> simp [h]
end

/-! ## Parte independiente y derivada de un polinomio -/

/-- Quita la variable x de un monomio. -/
def quitar (x : Var) (m : Mono) : Mono := m.filter (fun y => decide (y ≠ x))

/-- b: monomios que no contienen x. -/
def indep (p : Poly) (x : Var) : Poly := p.filter (fun m => !decide (x ∈ m))

/-- c = ∂a/∂x: monomios que contienen x, sin x. -/
def deriv (p : Poly) (x : Var) : Poly :=
  (p.filter (fun m => decide (x ∈ m))).map (quitar x)

/-- x no aparece en ningún monomio de p. -/
def Libre (x : Var) (p : Poly) : Prop := ∀ m ∈ p, x ∉ m

theorem no_mem_quitar (x : Var) (m : Mono) : x ∉ quitar x m := by
  simp [quitar, List.mem_filter]

theorem libre_indep (p : Poly) (x : Var) : Libre x (indep p x) := by
  intro m hm
  simp only [indep, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hm
  exact hm.2

theorem libre_deriv (p : Poly) (x : Var) : Libre x (deriv p x) := by
  intro m hm
  simp only [deriv, List.mem_map] at hm
  obtain ⟨m0, _, rfl⟩ := hm
  exact no_mem_quitar x m0

theorem libre_append {p q : Poly} (hp : Libre x p) (hq : Libre x q) : Libre x (p ++ q) := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact hp m h
  · exact hq m h

theorem libre_mul {p q : Poly} (hp : Libre x p) (hq : Libre x q) : Libre x (mul p q) := by
  induction p with
  | nil => intro m hm; simp [mul] at hm
  | cons m0 ms ih =>
    have hm0 : x ∉ m0 := hp m0 (List.mem_cons_self ..)
    have hms : Libre x ms := fun m hm => hp m (List.mem_cons_of_mem _ hm)
    apply libre_append
    · intro m hm
      simp only [mulM, List.mem_map] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      simp only [List.mem_append, not_or]
      exact ⟨hm0, hq m' hm'⟩
    · exact ih hms

theorem libre_uno : Libre x uno := by
  intro m hm; simp [uno] at hm; subst hm; simp

/-! ## Evaluación -/

theorem evalM_upd_de_no_mem {v : Val} {x : Var} (b : Bool) :
    ∀ {m : Mono}, x ∉ m → evalM (upd v x b) m = evalM v m
  | [], _ => rfl
  | n :: ns, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [evalM_cons, upd_ne b (fun e => h.1 e.symm), evalM_upd_de_no_mem b h.2]

theorem evalP_upd_libre {v : Val} {x : Var} (b : Bool) :
    ∀ {p : Poly}, Libre x p → evalP (upd v x b) p = evalP v p
  | [], _ => rfl
  | m :: ms, h => by
    simp only [evalP_cons]
    rw [evalM_upd_de_no_mem b (h m (List.mem_cons_self ..)),
        evalP_upd_libre b (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))]

/-- Un monomio vale lo mismo que (x ∈ m → v x) ∧ (m sin x). -/
theorem evalM_quitar (v : Val) (x : Var) :
    ∀ m : Mono, evalM v m = ((!decide (x ∈ m) || v x) && evalM v (quitar x m))
  | [] => by simp [quitar]
  | n :: ns => by
    have ih := evalM_quitar v x ns
    by_cases h : n = x
    · subst h
      simp only [evalM_cons, quitar, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or,
        decide_true, Bool.not_true, Bool.false_or] at ih ⊢
      rw [ih]
      cases v n <;> cases decide (n ∈ ns) <;> simp
    · have h' : ¬ x = n := fun e => h e.symm
      simp only [evalM_cons, quitar, List.filter_cons, ne_eq, h, not_false_eq_true,
        decide_true, ↓reduceIte, List.mem_cons, h', false_or] at ih ⊢
      rw [ih]
      cases v n <;> cases v x <;> cases decide (x ∈ ns) <;> simp

/-- **Descomposición de Shannon**: a = b + x·c, con b = `indep a x`, c = `deriv a x`. -/
theorem shannon (v : Val) (x : Var) :
    ∀ p : Poly, evalP v p = (evalP v (indep p x) ^^ (v x && evalP v (deriv p x)))
  | [] => by simp [indep, deriv]
  | m :: ms => by
    have ih := shannon v x ms
    by_cases hm : x ∈ m
    · have e := evalM_quitar v x m
      simp only [hm, decide_true, Bool.not_true, Bool.false_or] at e
      simp only [indep, deriv, List.filter_cons, hm, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, evalP_cons] at ih ⊢
      rw [ih, e]
      cases v x <;> cases evalM v (quitar x m) <;>
        cases evalP v (List.filter (fun m => !decide (x ∈ m)) ms) <;>
        cases evalP v (List.map (quitar x) (List.filter (fun m => decide (x ∈ m)) ms)) <;> rfl
    · simp only [indep, deriv, List.filter_cons, hm, decide_false, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, evalP_cons] at ih ⊢
      rw [ih, Bool.xor_assoc]

/-- Shannon en la valoración con x := b (b y c no dependen de x). -/
theorem shannon_upd (v : Val) (x : Var) (b : Bool) (p : Poly) :
    evalP (upd v x b) p = (evalP v (indep p x) ^^ (b && evalP v (deriv p x))) := by
  rw [shannon (upd v x b) x p, upd_self,
      evalP_upd_libre b (libre_indep p x), evalP_upd_libre b (libre_deriv p x)]

/-! ## Derivada booleana (Prop. 1 de [Calc09]) -/

/-- La derivada ∂π(F)/∂x vale F{x/⊤} ⊕ F{x/⊥}: es la derivada booleana. -/
theorem deriv_booleana (v : Val) (x : Var) (f : Form) :
    evalP v (deriv (tr f) x) = (f.eval (upd v x true) ^^ f.eval (upd v x false)) := by
  rw [← tr_correcta, ← tr_correcta, shannon_upd, shannon_upd]
  cases evalP v (indep (tr f) x) <;> cases evalP v (deriv (tr f) x) <;> rfl

/-! ## La regla de independencia -/

/-- Regla δ en la forma de coeficientes de [Calc09]:
    ∂ₓ(b₁ + x c₁, b₂ + x c₂) = 1 + (1 + b₁b₂)(1 + (b₁ + c₁)(b₂ + c₂)),
    escrita como u + w + u·w con u = b₁b₂ y w = (b₁ + c₁)(b₂ + c₂). -/
def delta (a1 a2 : Poly) (x : Var) : Poly :=
  let u := mul (indep a1 x) (indep a2 x)
  let w := mul (suma (indep a1 x) (deriv a1 x)) (suma (indep a2 x) (deriv a2 x))
  suma (suma u w) (mul u w)

/-- Regla δ tal como la escribe la Def. 2 de [Calc09]:
    1 + (1 + a₁a₂)(1 + a₁ ∂a₂ + a₂ ∂a₁ + ∂a₁ ∂a₂). -/
def deltaDef2 (a1 a2 : Poly) (x : Var) : Poly :=
  let c1 := deriv a1 x
  let c2 := deriv a2 x
  suma uno (mul (suma uno (mul a1 a2))
                (suma uno (suma (suma (mul a1 c2) (mul a2 c1)) (mul c1 c2))))

/-- **Teorema central**: el valor de ∂ₓ(a₁, a₂) es ∃x (a₁ ∧ a₂). -/
theorem delta_exacta (v : Val) (a1 a2 : Poly) (x : Var) :
    evalP v (delta a1 a2 x) =
      ((evalP (upd v x false) a1 && evalP (upd v x false) a2) ||
       (evalP (upd v x true) a1 && evalP (upd v x true) a2)) := by
  simp only [delta, evalP_suma, evalP_mul, shannon_upd]
  cases evalP v (indep a1 x) <;> cases evalP v (indep a2 x) <;>
    cases evalP v (deriv a1 x) <;> cases evalP v (deriv a2 x) <;> rfl

/-- Las dos formas de la regla dan el mismo valor (Def. 2 de [Calc09]). -/
theorem deltaDef2_eq (v : Val) (a1 a2 : Poly) (x : Var) :
    evalP v (deltaDef2 a1 a2 x) = evalP v (delta a1 a2 x) := by
  simp only [deltaDef2, delta, evalP_suma, evalP_mul, evalP_uno]
  rw [shannon v x a1, shannon v x a2]
  cases v x <;> cases evalP v (indep a1 x) <;> cases evalP v (indep a2 x) <;>
    cases evalP v (deriv a1 x) <;> cases evalP v (deriv a2 x) <;> rfl

/-- La regla δ elimina x (sintácticamente). -/
theorem delta_libre (a1 a2 : Poly) (x : Var) : Libre x (delta a1 a2 x) := by
  have hb1 := libre_indep a1 x; have hb2 := libre_indep a2 x
  have hc1 := libre_deriv a1 x; have hc2 := libre_deriv a2 x
  simp only [delta, suma]
  have hu := libre_mul hb1 hb2
  have hw := libre_mul (libre_append hb1 hc1) (libre_append hb2 hc2)
  exact libre_append (libre_append hu hw) (libre_mul hu hw)

/-! ## La regla sobre fórmulas: ∂ₚ(F, G) := Θ(∂ₓ(π F, π G)) -/

def deltaF (f g : Form) (x : Var) : Form := theta (delta (tr f) (tr g) x)

theorem deltaF_eval (v : Val) (f g : Form) (x : Var) :
    (deltaF f g x).eval v =
      ((f.eval (upd v x false) && g.eval (upd v x false)) ||
       (f.eval (upd v x true) && g.eval (upd v x true))) := by
  simp [deltaF, theta_correcta, delta_exacta, tr_correcta]

/-- **Cor. 1 de [Calc09]**: v ⊨ ∂ₚ(F, G) sii alguna extensión de v
    (variando solo p) es modelo de {F, G}. -/
theorem deltaF_exacta (v : Val) (f g : Form) (x : Var) :
    (deltaF f g x).eval v = true ↔
      ∃ b : Bool, f.eval (upd v x b) = true ∧ g.eval (upd v x b) = true := by
  rw [deltaF_eval]
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h1, h2⟩
    cases b <;> simp [h1, h2]

/-- **Prop. 2 de [Calc09]** (corrección): {F, G} ⊨ ∂ₚ(F, G). -/
theorem deltaF_correcta {v : Val} {f g : Form} (x : Var)
    (hf : f.eval v = true) (hg : g.eval v = true) : (deltaF f g x).eval v = true :=
  (deltaF_exacta v f g x).2 ⟨v x, by rw [upd_eq_self]; exact hf, by rw [upd_eq_self]; exact hg⟩

/-- El valor de ∂ₚ(F, G) no depende de p. -/
theorem deltaF_no_depende (v : Val) (f g : Form) (x : Var) (b : Bool) :
    (deltaF f g x).eval (upd v x b) = (deltaF f g x).eval v := by
  simp [deltaF_eval]

/-! ## p no aparece en ∂ₚ(F, G) -/

/-- Variables de una fórmula. -/
def Form.vars : Form → List Var
  | .top | .bot => []
  | .var n      => [n]
  | .neg f      => f.vars
  | .conj f g | .disj f g | .impl f g | .equi f g => f.vars ++ g.vars

theorem vars_thetaM (m : Mono) : (thetaM m).vars = m := by
  induction m with
  | nil => rfl
  | cons n ns ih => simp [thetaM, Form.vars, ih]

theorem mem_vars_theta {x : Var} : ∀ {p : Poly}, x ∈ (theta p).vars → ∃ m ∈ p, x ∈ m
  | [], h => by simp [theta, Form.vars] at h
  | m :: ms, h => by
    simp only [theta, Form.vars, vars_thetaM, List.mem_append] at h
    rcases h with h | h
    · exact ⟨m, List.mem_cons_self .., h⟩
    · obtain ⟨m', hm', hx⟩ := mem_vars_theta h
      exact ⟨m', List.mem_cons_of_mem _ hm', hx⟩

theorem deltaF_sin_variable (f g : Form) (x : Var) : x ∉ (deltaF f g x).vars := by
  intro h
  obtain ⟨m, hm, hx⟩ := mem_vars_theta h
  exact delta_libre (tr f) (tr g) x m hm hx

end Delta

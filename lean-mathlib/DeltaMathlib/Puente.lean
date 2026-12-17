import DeltaLean
import DeltaMathlib.Regla

/-!
# Fase 3 (IV): puente entre la biblioteca ejecutable y Mathlib

La biblioteca `DeltaLean` trabaja con polinomios como listas de monomios
(`Delta.Poly`). Aquí se interpretan en F₂[ℕ] = `MvPolynomial ℕ (ZMod 2)`:

* `pol : Poly → Pol ℕ` (suma de productos de variables) y `polF : Form → Pol ℕ`,
  la traducción π de los artículos escrita con las operaciones del anillo.
* `pol_tr`: π de la biblioteca (`tr`) y `polF` coinciden exactamente.
* `pol_normP`: la forma normal ejecutable `normP` calcula Φ.
* `pol_deriv`: la derivada ejecutable `deriv` es `pderiv` (tras Φ).
* `pol_delta`, `pol_deltaDef2`: la regla ejecutable es la regla algebraica δ.
* `polF_deltaF`: **π(∂ₚ(F, G)) ≡ δₚ(π F, π G) (mód I₂)**, el enunciado
  algebraico ∂ = Θ ∘ δ ∘ π de los artículos.
* `caracterizacion_deltaF`: una fórmula H es equivalente a ∂ₚ(F, G) sii
  Φ(π H) = δₚ(Φ(π F), Φ(π G)).
-/

namespace DeltaMathlib

open MvPolynomial Delta

/-! ## Interpretación de valoraciones y polinomios -/

/-- Valor booleano en F₂. -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem b2z_true : b2z true = 1 := rfl
@[simp] theorem b2z_false : b2z false = 0 := rfl

theorem b2z_xor (a b : Bool) : b2z (a ^^ b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_or (a b : Bool) : b2z (a || b) = 1 - (1 - b2z a) * (1 - b2z b) := by
  cases a <;> cases b <;> decide

theorem b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Una valoración booleana como punto de F₂^ℕ. -/
def aZ (v : Val) : ℕ → ZMod 2 := fun i => b2z (v i)

/-- Un punto de F₂^ℕ como valoración booleana. -/
def aB (w : ℕ → ZMod 2) : Val := fun i => decide (w i = 1)

theorem aZ_aB (w : ℕ → ZMod 2) : aZ (aB w) = w := by
  funext i
  rcases zmod2_cases (w i) with h | h <;> simp [aZ, aB, b2z, h]

theorem update_aZ (v : Val) (x : Var) (b : Bool) :
    Function.update (aZ v) x (b2z b) = aZ (upd v x b) := by
  funext y
  by_cases h : y = x
  · subst h; simp [aZ]
  · rw [Function.update_of_ne h]; simp [aZ, upd, h]

theorem update_aZ_one (v : Val) (x : Var) : Function.update (aZ v) x 1 = aZ (upd v x true) :=
  update_aZ v x true

theorem update_aZ_zero (v : Val) (x : Var) : Function.update (aZ v) x 0 = aZ (upd v x false) :=
  update_aZ v x false

/-- Monomio como producto de variables. -/
noncomputable def polM (m : Mono) : Pol ℕ := (m.map X).prod

/-- Polinomio de la biblioteca como elemento de F₂[ℕ]. -/
noncomputable def pol (p : Poly) : Pol ℕ := (p.map polM).sum

@[simp] theorem polM_nil : polM [] = 1 := rfl
@[simp] theorem polM_cons (n : Var) (m : Mono) : polM (n :: m) = X n * polM m := by
  simp [polM]
@[simp] theorem pol_nil : pol [] = 0 := rfl
@[simp] theorem pol_cons (m : Mono) (p : Poly) : pol (m :: p) = polM m + pol p := by
  simp [pol]

theorem polM_append (m m' : Mono) : polM (m ++ m') = polM m * polM m' := by
  simp [polM, List.prod_append]

theorem pol_append (p q : Poly) : pol (p ++ q) = pol p + pol q := by
  simp [pol, List.sum_append]

@[simp] theorem pol_suma (p q : Poly) : pol (suma p q) = pol p + pol q := pol_append p q
@[simp] theorem pol_uno : pol uno = 1 := by simp [uno]
@[simp] theorem pol_cero : pol cero = 0 := rfl

theorem pol_mulM (m : Mono) (q : Poly) : pol (mulM m q) = polM m * pol q := by
  induction q with
  | nil => simp [mulM]
  | cons m' ms ih =>
    simp only [mulM, List.map_cons, pol_cons] at *
    rw [polM_append, ih, mul_add]

@[simp] theorem pol_mul (p q : Poly) : pol (mul p q) = pol p * pol q := by
  induction p with
  | nil => simp [mul]
  | cons m ms ih => simp only [mul, pol_append, pol_mulM, ih, pol_cons, add_mul]

theorem eval_polM (v : Val) (m : Mono) : eval (aZ v) (polM m) = b2z (evalM v m) := by
  induction m with
  | nil => simp
  | cons n ns ih => simp only [polM_cons, map_mul, eval_X, ih, evalM_cons, b2z_and]; rfl

theorem eval_pol (v : Val) (p : Poly) : eval (aZ v) (pol p) = b2z (evalP v p) := by
  induction p with
  | nil => simp
  | cons m ms ih => simp only [pol_cons, map_add, eval_polM, ih, evalP_cons, b2z_xor]

/-! ## La traducción π en el anillo -/

/-- π escrita con las operaciones de F₂[ℕ]. -/
noncomputable def polF : Form → Pol ℕ
  | .top      => 1
  | .bot      => 0
  | .var n    => X n
  | .neg a    => 1 + polF a
  | .conj a b => polF a * polF b
  | .disj a b => polF a + polF b + polF a * polF b
  | .impl a b => 1 + polF a + polF a * polF b
  | .equi a b => 1 + polF a + polF b

/-- La π ejecutable de la biblioteca (`tr`) es exactamente π. -/
theorem pol_tr (f : Form) : pol (tr f) = polF f := by
  induction f with
  | top => simp [tr, polF]
  | bot => simp [tr, polF]
  | var n => simp [tr, polF]
  | neg a ih => simp [tr, polF, ih]
  | conj a b iha ihb => simp [tr, polF, iha, ihb]
  | disj a b iha ihb => simp [tr, polF, iha, ihb]
  | impl a b iha ihb => simp [tr, polF, iha, ihb]; ring
  | equi a b iha ihb => simp [tr, polF, iha, ihb]; ring

theorem eval_polF (v : Val) (f : Form) : eval (aZ v) (polF f) = b2z (f.eval v) := by
  rw [← pol_tr, eval_pol, tr_correcta]

/-- Igualdad de Φ comprobada sobre valoraciones booleanas. -/
theorem Φ_eq_of_eval {p q : Pol ℕ} (h : ∀ v : Val, eval (aZ v) p = eval (aZ v) q) : Φ p = Φ q :=
  (Φ_eq_iff p q).mpr fun w => by rw [← aZ_aB w]; exact h _

/-! ## La forma normal ejecutable calcula Φ -/

theorem pairwise_insV (x : Var) : ∀ {m : Mono}, m.Pairwise (· < ·) → (insV x m).Pairwise (· < ·)
  | [], _ => by simp [insV]
  | y :: ys, h => by
    unfold insV
    split
    · rename_i hxy
      refine List.Pairwise.cons (fun z hz => ?_) h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact lt_trans hxy (List.rel_of_pairwise_cons h hz)
    · split
      · exact h
      · rename_i hxy hne
        have hyx : y < x := Nat.lt_of_le_of_ne (Nat.not_lt.mp hxy) (fun e => hne e.symm)
        refine List.Pairwise.cons (fun z hz => ?_) (pairwise_insV x h.of_cons)
        rcases mem_insV hz with rfl | hz
        · exact hyx
        · exact List.rel_of_pairwise_cons h hz

theorem pairwise_normM (m : Mono) : (normM m).Pairwise (· < ·) := by
  induction m with
  | nil => simp [normM]
  | cons x xs ih =>
    simp only [normM, List.foldr_cons] at *
    exact pairwise_insV x ih

/-- Exponentes de un monomio: cuántas veces aparece cada variable. -/
noncomputable def expo (m : Mono) : ℕ →₀ ℕ := (m.map fun i => Finsupp.single i 1).sum

theorem expo_nil : expo [] = 0 := rfl

theorem expo_cons (n : Var) (m : Mono) : expo (n :: m) = Finsupp.single n 1 + expo m := by
  simp [expo]

theorem polM_eq_monomial (m : Mono) : polM m = monomial (expo m) 1 := by
  induction m with
  | nil => rw [polM_nil, expo_nil, one_def]
  | cons n ns ih => rw [polM_cons, ih, expo_cons, X, monomial_mul_monomial, one_mul]

theorem expo_apply (m : Mono) (i : ℕ) : expo m i = m.count i := by
  induction m with
  | nil => simp [expo_nil]
  | cons n ns ih =>
    rw [expo_cons, show (Finsupp.single n 1 + expo ns : ℕ →₀ ℕ) i = Finsupp.single n 1 i + expo ns i from rfl,
      ih, List.count_cons, Finsupp.single_apply]
    by_cases h : n = i
    · subst h; simp [Nat.add_comm]
    · simp [h, Ne.symm h]

theorem reducido_polM {m : Mono} (h : m.Nodup) : Reducido (polM m) := by
  rw [polM_eq_monomial]
  refine reducido_monomial (fun i => ?_) 1
  rw [expo_apply]
  exact List.nodup_iff_count_le_one.mp h i

theorem reducido_normP (p : Poly) : Reducido (pol (normP p)) := by
  have key : ∀ q : Poly, (∀ m ∈ q, m.Nodup) → Reducido (pol q) := by
    intro q hq
    induction q with
    | nil => exact reducido_zero
    | cons m ms ih =>
      rw [pol_cons]
      exact reducido_add (reducido_polM (hq m (List.mem_cons_self ..)))
        (ih fun m' hm' => hq m' (List.mem_cons_of_mem _ hm'))
  apply key
  have hn : ∀ q : Poly, (∀ m ∈ q, m.Nodup) → ∀ m : Mono, ∀ m' ∈ toggle (normM m) q, m'.Nodup := by
    intro q hq m m' hm'
    rcases mem_toggle hm' with rfl | h
    · exact (pairwise_normM m).imp (fun h => h.ne)
    · exact hq m' h
  induction p with
  | nil => intro m hm; simp [normP] at hm
  | cons m ms ih =>
    simp only [normP, List.foldr_cons] at ih ⊢
    exact hn _ ih m

/-- **La forma normal ejecutable `normP` calcula Φ.** -/
theorem pol_normP (p : Poly) : pol (normP p) = Φ (pol p) := by
  rw [← Φ_of_reducido (reducido_normP p)]
  exact Φ_eq_of_eval fun v => by rw [eval_pol, eval_pol, evalP_normP]

/-! ## La derivada y la regla ejecutables son las de Mathlib -/

/-- Valor de la derivada ejecutable: a(v[x:=⊤]) ⊕ a(v[x:=⊥]). -/
theorem evalP_deriv (v : Val) (p : Poly) (x : Var) :
    evalP v (deriv p x) = (evalP (upd v x true) p ^^ evalP (upd v x false) p) := by
  rw [shannon_upd, shannon_upd]
  cases evalP v (indep p x) <;> cases evalP v (deriv p x) <;> rfl

/-- **La derivada ejecutable es `pderiv`**: Φ(π(∂a/∂x)) = ∂Φ(π a)/∂x. -/
theorem pol_deriv (p : Poly) (x : Var) : Φ (pol (deriv p x)) = pderiv x (Φ (pol p)) := by
  refine reducido_ext (reducido_Φ _) (pderiv_reducido (reducido_Φ _) x) fun w => ?_
  rw [← aZ_aB w, eval_Φ, eval_pol, eval_pderiv (reducido_Φ _), eval_Φ, eval_Φ,
    update_aZ_one, update_aZ_zero, eval_pol, eval_pol, evalP_deriv, b2z_xor]
  generalize evalP (upd (aB w) x true) p = a
  generalize evalP (upd (aB w) x false) p = b
  cases a <;> cases b <;> decide

/-- Valor de δ en una valoración booleana. -/
theorem eval_δ_aZ (a b : Poly) (x : Var) (v : Val) :
    eval (aZ v) (δ x (Φ (pol a)) (Φ (pol b))) =
      b2z ((evalP (upd v x false) a && evalP (upd v x false) b) ||
           (evalP (upd v x true) a && evalP (upd v x true) b)) := by
  rw [eval_δ (reducido_Φ _) (reducido_Φ _), update_aZ_zero, update_aZ_one, eval_Φ, eval_Φ,
    eval_Φ, eval_Φ, eval_pol, eval_pol, eval_pol, eval_pol, b2z_or, b2z_and, b2z_and]

/-- **La regla ejecutable (forma de coeficientes) es la regla algebraica δ.** -/
theorem pol_delta (a b : Poly) (x : Var) :
    Φ (pol (delta a b x)) = δ x (Φ (pol a)) (Φ (pol b)) := by
  rw [← Φ_of_reducido (reducido_δ x _ _)]
  exact Φ_eq_of_eval fun v => by rw [eval_pol, delta_exacta, eval_δ_aZ]

/-- **La regla ejecutable (forma de la Def. 2) es la regla algebraica δ.** -/
theorem pol_deltaDef2 (a b : Poly) (x : Var) :
    Φ (pol (deltaDef2 a b x)) = δ x (Φ (pol a)) (Φ (pol b)) := by
  rw [← pol_delta]
  exact Φ_eq_of_eval fun v => by rw [eval_pol, eval_pol, deltaDef2_eq]

/-! ## El enunciado algebraico ∂ = Θ ∘ δ ∘ π -/

/-- **π(∂ₚ(F, G)) y δₚ(π F, π G) tienen el mismo representante reducido.** -/
theorem polF_deltaF (f g : Form) (x : Var) :
    Φ (polF (deltaF f g x)) = δ x (Φ (polF f)) (Φ (polF g)) := by
  simp only [← pol_tr]
  rw [← pol_delta]
  exact Φ_eq_of_eval fun v => by rw [eval_pol, eval_pol, tr_correcta, deltaF, theta_correcta]

/-- La misma igualdad en el cociente F₂[ℕ]/I₂, con la expresión de la Def. 2:
π(∂ₚ(F, G)) ≡ 1 + (1 + AB)(1 + A ∂B + B ∂A + ∂A ∂B) (mód I₂), con A = Φ(π F), B = Φ(π G). -/
theorem polF_deltaF_cociente (f g : Form) (x : Var) :
    let A := Φ (polF f)
    let B := Φ (polF g)
    Ideal.Quotient.mk I₂ (polF (deltaF f g x)) =
      Ideal.Quotient.mk I₂
        (1 + (1 + A * B) * (1 + A * pderiv x B + B * pderiv x A + pderiv x A * pderiv x B)) := by
  intro A B
  rw [← mk_Φ (polF (deltaF f g x)), polF_deltaF, δ, mk_Φ]

/-- **Caracterización de ∂ₚ(F, G)**: una fórmula H es equivalente a ∂ₚ(F, G)
sii su polinomio reducido es δₚ(Φ(π F), Φ(π G)). -/
theorem caracterizacion_deltaF (h f g : Form) (x : Var) :
    (∀ v : Val, h.eval v = (deltaF f g x).eval v) ↔
      Φ (polF h) = δ x (Φ (polF f)) (Φ (polF g)) := by
  rw [← polF_deltaF, Φ_eq_iff]
  constructor
  · intro hv w
    rw [← aZ_aB w, eval_polF, eval_polF, hv]
  · intro hw v
    apply b2z_inj
    rw [← eval_polF, ← eval_polF, hw]

/-- δ ejecutable sin x: Φ(π(∂ₚ(F, G))) no contiene p. -/
theorem x_no_en_polF_deltaF (f g : Form) (x : Var) : x ∉ (Φ (polF (deltaF f g x))).vars := by
  rw [polF_deltaF]
  exact (x_no_en_δ (reducido_Φ _) (reducido_Φ _) x).1

end DeltaMathlib

import DeltaLean.Regla

/-!
# La regla sobre conjuntos de fórmulas

* `dSet x Γ` = ∂ₓ[Γ] = {∂ₓ(F, G) : F, G ∈ Γ}.
* `dSet_exacta`: ⋀ ∂ₓ[Γ] ≡ ∃x ⋀Γ. Es el paso clave de la prueba del
  Teorema 2 de [Calc09]: si una valoración no se extiende a un modelo de Γ
  ni con x = ⊥ (falla F₀) ni con x = ⊤ (falla F₁), entonces ∂ₓ(F₀, F₁) es falsa.
* `elimCon`: eliminación iterada de una lista de variables, para cualquier
  "paso" que cumpla la propiedad anterior (así sirve también para la
  versión optimizada). `elimCon_exacta`: el resultado equivale a
  ∃xs ⋀Γ; `elimCon_vars`: no contiene ninguna variable eliminada.
-/

namespace Delta

/-! ## Modelos de conjuntos de fórmulas -/

/-- v es modelo de todas las fórmulas de Γ. -/
def modelo (v : Val) (Γ : List Form) : Bool := Γ.all (fun f => f.eval v)

theorem modelo_eq_true {v : Val} {Γ : List Form} :
    modelo v Γ = true ↔ ∀ f ∈ Γ, f.eval v = true := by
  simp [modelo]

theorem modelo_eq_false {v : Val} {Γ : List Form} :
    modelo v Γ = false ↔ ∃ f ∈ Γ, f.eval v = false := by
  constructor
  · intro h
    induction Γ with
    | nil => simp [modelo] at h
    | cons f fs ih =>
      simp only [modelo, List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact ⟨f, List.mem_cons_self .., h⟩
      · obtain ⟨g, hg, e⟩ := ih h
        exact ⟨g, List.mem_cons_of_mem _ hg, e⟩
  · rintro ⟨f, hf, e⟩
    cases h : modelo v Γ
    · rfl
    · rw [modelo_eq_true] at h
      rw [h f hf] at e
      exact absurd e (by decide)

@[simp] theorem modelo_append (v : Val) (Γ Δ : List Form) :
    modelo v (Γ ++ Δ) = (modelo v Γ && modelo v Δ) := by
  simp [modelo, List.all_append]

/-- Dos listas con los mismos elementos tienen los mismos modelos
    (justifica quitar repetidos). -/
theorem modelo_congr_mem {v : Val} {Γ Δ : List Form} (h : ∀ f, f ∈ Γ ↔ f ∈ Δ) :
    modelo v Γ = modelo v Δ := by
  cases hΓ : modelo v Γ <;> cases hΔ : modelo v Δ <;> try rfl
  · rw [modelo_eq_false] at hΓ; rw [modelo_eq_true] at hΔ
    obtain ⟨f, hf, e⟩ := hΓ; rw [hΔ f ((h f).1 hf)] at e; exact absurd e (by decide)
  · rw [modelo_eq_true] at hΓ; rw [modelo_eq_false] at hΔ
    obtain ⟨f, hf, e⟩ := hΔ; rw [hΓ f ((h f).2 hf)] at e; exact absurd e (by decide)

/-! ## El valor de una fórmula solo depende de sus variables -/

theorem eval_congr {v w : Val} : ∀ (f : Form), (∀ y ∈ f.vars, w y = v y) → f.eval w = f.eval v
  | .top, _ => rfl
  | .bot, _ => rfl
  | .var n, h => by simp [Form.eval, h n (by simp [Form.vars])]
  | .neg f, h => by simp [Form.eval, eval_congr f (by simpa [Form.vars] using h)]
  | .conj f g, h | .disj f g, h | .impl f g, h | .equi f g, h => by
    have hf : ∀ y ∈ f.vars, w y = v y := fun y hy => h y (by simp [Form.vars, hy])
    have hg : ∀ y ∈ g.vars, w y = v y := fun y hy => h y (by simp [Form.vars, hy])
    simp [Form.eval, eval_congr f hf, eval_congr g hg]

theorem eval_upd_no_mem {v : Val} {x : Var} {f : Form} (b : Bool) (h : x ∉ f.vars) :
    f.eval (upd v x b) = f.eval v :=
  eval_congr f (fun _ hy => upd_ne b (fun e => h (e ▸ hy)))

/-! ## Variables de ∂ₚ(F, G) -/

/-- Todas las variables de los monomios de p cumplen P. -/
def En (P : Var → Prop) (p : Poly) : Prop := ∀ m ∈ p, ∀ z ∈ m, P z

section
variable {P Q : Var → Prop}

theorem En.mono {p : Poly} (h : En P p) (hPQ : ∀ z, P z → Q z) : En Q p :=
  fun m hm z hz => hPQ z (h m hm z hz)

theorem en_append {p q : Poly} (hp : En P p) (hq : En P q) : En P (p ++ q) := by
  intro m hm z hz
  rcases List.mem_append.mp hm with h | h
  · exact hp m h z hz
  · exact hq m h z hz

theorem en_mul {p q : Poly} (hp : En P p) (hq : En P q) : En P (mul p q) := by
  induction p with
  | nil => intro m hm; simp [mul] at hm
  | cons m0 ms ih =>
    apply en_append
    · intro m hm z hz
      simp only [mulM, List.mem_map] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      rcases List.mem_append.mp hz with h | h
      · exact hp m0 (List.mem_cons_self ..) z h
      · exact hq m' hm' z h
    · exact ih (fun m hm => hp m (List.mem_cons_of_mem _ hm))

theorem en_uno : En P uno := by
  intro m hm z hz; simp [uno] at hm; subst hm; simp at hz

theorem en_indep {p : Poly} {x : Var} (h : En P p) : En (fun z => P z ∧ z ≠ x) (indep p x) := by
  intro m hm z hz
  have hx := libre_indep p x m hm
  simp only [indep, List.mem_filter] at hm
  exact ⟨h m hm.1 z hz, fun e => hx (e ▸ hz)⟩

theorem en_deriv {p : Poly} {x : Var} (h : En P p) : En (fun z => P z ∧ z ≠ x) (deriv p x) := by
  intro m hm z hz
  simp only [deriv, List.mem_map, List.mem_filter] at hm
  obtain ⟨m0, ⟨hm0, _⟩, rfl⟩ := hm
  simp only [quitar, List.mem_filter, decide_eq_true_eq] at hz
  exact ⟨h m0 hm0 z hz.1, hz.2⟩

theorem en_delta {a1 a2 : Poly} {x : Var} (h1 : En P a1) (h2 : En P a2) :
    En (fun z => P z ∧ z ≠ x) (delta a1 a2 x) := by
  have b1 := en_indep (x := x) h1; have b2 := en_indep (x := x) h2
  have c1 := en_deriv (x := x) h1; have c2 := en_deriv (x := x) h2
  simp only [delta, suma]
  have hu := en_mul b1 b2
  have hw := en_mul (en_append b1 c1) (en_append b2 c2)
  exact en_append (en_append hu hw) (en_mul hu hw)
end

theorem en_tr : ∀ f : Form, En (· ∈ f.vars) (tr f)
  | .top => en_uno
  | .bot => by intro m hm; simp [tr, cero] at hm
  | .var n => by intro m hm z hz; simp [tr] at hm; subst hm; simpa [Form.vars] using hz
  | .neg a => by
    simp only [tr, suma, Form.vars]; exact en_append en_uno (en_tr a)
  | .conj a b => by
    simp only [tr, Form.vars]
    exact en_mul ((en_tr a).mono (by simp_all)) ((en_tr b).mono (by simp_all))
  | .disj a b => by
    simp only [tr, suma, Form.vars]
    have ha := (en_tr a).mono (Q := (· ∈ a.vars ++ b.vars)) (by simp_all)
    have hb := (en_tr b).mono (Q := (· ∈ a.vars ++ b.vars)) (by simp_all)
    exact en_append (en_append ha hb) (en_mul ha hb)
  | .impl a b => by
    simp only [tr, suma, Form.vars]
    have ha := (en_tr a).mono (Q := (· ∈ a.vars ++ b.vars)) (by simp_all)
    have hb := (en_tr b).mono (Q := (· ∈ a.vars ++ b.vars)) (by simp_all)
    exact en_append en_uno (en_append ha (en_mul ha hb))
  | .equi a b => by
    simp only [tr, suma, Form.vars]
    have ha := (en_tr a).mono (Q := (· ∈ a.vars ++ b.vars)) (by simp_all)
    have hb := (en_tr b).mono (Q := (· ∈ a.vars ++ b.vars)) (by simp_all)
    exact en_append en_uno (en_append ha hb)

/-- Las variables de ∂ₚ(F, G) son variables de F o de G, distintas de p. -/
theorem deltaF_vars {f g : Form} {x y : Var} (h : y ∈ (deltaF f g x).vars) :
    (y ∈ f.vars ∨ y ∈ g.vars) ∧ y ≠ x := by
  obtain ⟨m, hm, hy⟩ := mem_vars_theta h
  have hf := (en_tr f).mono (Q := fun z => z ∈ f.vars ∨ z ∈ g.vars) (fun _ h => Or.inl h)
  have hg := (en_tr g).mono (Q := fun z => z ∈ f.vars ∨ z ∈ g.vars) (fun _ h => Or.inr h)
  exact en_delta (x := x) hf hg m hm y hy

/-! ## ∂ₓ[Γ] -/

/-- ∂ₓ[Γ] = {∂ₓ(F, G) : F, G ∈ Γ}. -/
def dSet (x : Var) (Γ : List Form) : List Form :=
  Γ.flatMap (fun f => Γ.map (fun g => deltaF f g x))

theorem mem_dSet {x : Var} {Γ : List Form} {h : Form} :
    h ∈ dSet x Γ ↔ ∃ f ∈ Γ, ∃ g ∈ Γ, deltaF f g x = h := by
  simp [dSet, List.mem_flatMap, List.mem_map]

theorem existe_bool {v : Val} {x : Var} {Γ : List Form} :
    (modelo (upd v x false) Γ || modelo (upd v x true) Γ) = true ↔
      ∃ b, modelo (upd v x b) Γ = true := by
  constructor
  · intro h; simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩; cases b <;> simp [h]

/-- **⋀ ∂ₓ[Γ] ≡ ∃x ⋀Γ** (paso clave de la prueba del Teorema 2 de [Calc09]). -/
theorem dSet_exacta (v : Val) (x : Var) (Γ : List Form) :
    modelo v (dSet x Γ) = (modelo (upd v x false) Γ || modelo (upd v x true) Γ) := by
  cases h0 : modelo (upd v x false) Γ <;> cases h1 : modelo (upd v x true) Γ
  · -- ninguna extensión es modelo: falla F₀ con x = ⊥ y F₁ con x = ⊤
    rw [Bool.or_false, modelo_eq_false]
    obtain ⟨f0, hf0, e0⟩ := modelo_eq_false.1 h0
    obtain ⟨f1, hf1, e1⟩ := modelo_eq_false.1 h1
    refine ⟨deltaF f0 f1 x, mem_dSet.2 ⟨f0, hf0, f1, hf1, rfl⟩, ?_⟩
    rw [deltaF_eval, e0, e1]; simp
  all_goals
    simp only [Bool.or_true, Bool.true_or]
    rw [modelo_eq_true]
    intro h hh
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_dSet.1 hh
    try rw [modelo_eq_true] at h0
    try rw [modelo_eq_true] at h1
    simp_all [deltaF_eval]

theorem dSet_vars {x : Var} {Γ : List Form} {h : Form} (hh : h ∈ dSet x Γ) {y : Var}
    (hy : y ∈ h.vars) : y ≠ x ∧ ∃ f ∈ Γ, y ∈ f.vars := by
  obtain ⟨f, hf, g, hg, rfl⟩ := mem_dSet.1 hh
  obtain ⟨hfg, hx⟩ := deltaF_vars hy
  rcases hfg with h | h
  · exact ⟨hx, f, hf, h⟩
  · exact ⟨hx, g, hg, h⟩

/-! ## Eliminación iterada, para cualquier paso exacto -/

/-- Un paso de eliminación es *exacto* si ⋀ paso x Γ ≡ ∃x ⋀Γ. -/
def PasoExacto (paso : Var → List Form → List Form) : Prop :=
  ∀ v x Γ, modelo v (paso x Γ) = (modelo (upd v x false) Γ || modelo (upd v x true) Γ)

/-- Un paso *elimina* x si no introduce variables nuevas y quita x. -/
def PasoElimina (paso : Var → List Form → List Form) : Prop :=
  ∀ x Γ h, h ∈ paso x Γ → ∀ y ∈ h.vars, y ≠ x ∧ ∃ f ∈ Γ, y ∈ f.vars

theorem dSet_exacto : PasoExacto dSet := dSet_exacta
theorem dSet_elimina : PasoElimina dSet := fun _ _ _ hh _ hy => dSet_vars hh hy

/-- Elimina las variables xs, una a una y en ese orden. -/
def elimCon (paso : Var → List Form → List Form) : List Var → List Form → List Form
  | [],      Γ => Γ
  | x :: xs, Γ => elimCon paso xs (paso x Γ)

/-- v coincide con w fuera de xs. -/
def Fuera (xs : List Var) (w v : Val) : Prop := ∀ y, y ∉ xs → w y = v y

/-- **El resultado de eliminar xs equivale a ∃xs ⋀Γ.** -/
theorem elimCon_exacta {paso} (hp : PasoExacto paso) :
    ∀ (xs : List Var) (Γ : List Form) (v : Val),
      modelo v (elimCon paso xs Γ) = true ↔ ∃ w, Fuera xs w v ∧ modelo w Γ = true
  | [], Γ, v => by
    simp only [elimCon]
    constructor
    · intro h; exact ⟨v, fun _ _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩
      have : w = v := funext fun y => hw y (by simp)
      exact this ▸ h
  | x :: xs, Γ, v => by
    simp only [elimCon]
    rw [elimCon_exacta hp xs (paso x Γ) v]
    constructor
    · rintro ⟨w, hw, hd⟩
      rw [hp, existe_bool] at hd
      obtain ⟨b, hb⟩ := hd
      refine ⟨upd w x b, fun y hy => ?_, hb⟩
      simp only [List.mem_cons, not_or] at hy
      rw [upd_ne b hy.1]; exact hw y hy.2
    · rintro ⟨w', hw', hm⟩
      refine ⟨upd w' x (v x), fun y hy => ?_, ?_⟩
      · by_cases hyx : y = x
        · subst hyx; simp
        · rw [upd_ne _ hyx]; exact hw' y (by simp [hyx, hy])
      · rw [hp, existe_bool]
        exact ⟨w' x, by rw [upd_upd, upd_eq_self]; exact hm⟩

/-- El resultado no contiene variables eliminadas ni variables nuevas. -/
theorem elimCon_vars {paso} (hp : PasoElimina paso) :
    ∀ (xs : List Var) (Γ : List Form) (h : Form), h ∈ elimCon paso xs Γ →
      ∀ y ∈ h.vars, y ∉ xs ∧ ∃ f ∈ Γ, y ∈ f.vars
  | [], Γ, h, hh, y, hy => ⟨by simp, h, hh, hy⟩
  | x :: xs, Γ, h, hh, y, hy => by
    simp only [elimCon] at hh
    obtain ⟨hnx, f', hf', hy'⟩ := elimCon_vars hp xs (paso x Γ) h hh y hy
    obtain ⟨hyx, f, hf, hyf⟩ := hp x Γ f' hf' y hy'
    exact ⟨by simp [hyx, hnx], f, hf, hyf⟩

/-- **Conmutatividad** (Sec. 6 de [Calc09]): el orden de eliminación no
    importa, ni el paso exacto que se use. Justifica la heurística de v2.1. -/
theorem elimCon_orden {paso paso'} (hp : PasoExacto paso) (hp' : PasoExacto paso')
    {xs ys : List Var} (hxy : ∀ y, y ∈ xs ↔ y ∈ ys) (Γ : List Form) (v : Val) :
    modelo v (elimCon paso xs Γ) = modelo v (elimCon paso' ys Γ) := by
  have e : (∃ w, Fuera xs w v ∧ modelo w Γ = true) ↔ (∃ w, Fuera ys w v ∧ modelo w Γ = true) := by
    constructor <;> rintro ⟨w, hw, h⟩
    · exact ⟨w, fun y hy => hw y (fun h' => hy ((hxy y).1 h')), h⟩
    · exact ⟨w, fun y hy => hw y (fun h' => hy ((hxy y).2 h')), h⟩
  have := (elimCon_exacta hp xs Γ v).trans (e.trans (elimCon_exacta hp' ys Γ v).symm)
  cases h1 : modelo v (elimCon paso xs Γ) <;> cases h2 : modelo v (elimCon paso' ys Γ) <;> simp_all

end Delta

import DeltaLean.Retraccion

/-!
# Normalización y procedimiento ejecutable

La formalización trabaja con polinomios sin forma canónica, lo que facilita
las demostraciones pero hace crecer los polinomios sin control al ejecutar.
Aquí se añade:

* `normM`, `normP`: forma normal (monomios ordenados sin repetidos y sin
  monomios repetidos, cancelando por pares), con `evalP_normP`: conserva el
  valor. Es la forma normal algebraica (ANF): x·x = x (Φ) y m + m = 0.
* `dSetN`: el paso que usa la versión Haskell v2.1. Combina la partición
  (Prop. 3.2), la normalización, quitar repetidos y quitar fórmulas válidas.
  Se demuestra `dSetN_exacto` y `dSetN_elimina`, así que hereda todos los
  teoremas de la eliminación.
* `refutableN`, `retraccionN`: procedimientos ejecutables y certificados.
-/

namespace Delta

/-! ## Monomios normales -/

/-- Inserta x en un monomio ordenado sin repetidos. -/
def insV (x : Var) : Mono → Mono
  | []      => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insV x ys

theorem evalM_insV (v : Val) (x : Var) : ∀ m, evalM v (insV x m) = (v x && evalM v m)
  | [] => by simp [insV]
  | y :: ys => by
    unfold insV
    split
    · rfl
    · split
      · rename_i h; subst h; simp only [evalM_cons]; cases v x <;> rfl
      · simp only [evalM_cons, evalM_insV v x ys]
        cases v x <;> cases v y <;> rfl

theorem mem_insV {x z : Var} : ∀ {m : Mono}, z ∈ insV x m → z = x ∨ z ∈ m
  | [], h => by simp [insV] at h; exact Or.inl h
  | y :: ys, h => by
    unfold insV at h
    split at h
    · simpa using h
    · split at h
      · exact Or.inr h
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact Or.inr (by simp [h])
        · rcases mem_insV h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [h])

def normM (m : Mono) : Mono := m.foldr insV []

theorem evalM_normM (v : Val) : ∀ m, evalM v (normM m) = evalM v m
  | [] => rfl
  | x :: xs => by
    simp only [normM, List.foldr_cons] at *
    rw [evalM_insV]
    have := evalM_normM v xs
    simp only [normM] at this
    rw [this]; rfl

theorem mem_normM {z : Var} : ∀ {m : Mono}, z ∈ normM m → z ∈ m
  | [], h => by simp [normM] at h
  | x :: xs, h => by
    simp only [normM, List.foldr_cons] at h
    rcases mem_insV h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (mem_normM (m := xs) h)

/-! ## Polinomios normales -/

/-- Suma de un monomio con cancelación (m + m = 0). -/
def toggle (m : Mono) (q : Poly) : Poly := if m ∈ q then q.erase m else m :: q

theorem evalP_erase (v : Val) {m : Mono} : ∀ {q : Poly}, m ∈ q →
    evalP v q = (evalM v m ^^ evalP v (q.erase m))
  | [], h => by simp at h
  | m' :: qs, h => by
    by_cases e : m' = m
    · subst e; simp
    · have hm : m ∈ qs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.erase_cons_tail (by simpa using e), evalP_cons, evalP_cons, evalP_erase v hm]
      cases evalM v m <;> cases evalM v m' <;> cases evalP v (qs.erase m) <;> rfl

theorem evalP_toggle (v : Val) (m : Mono) (q : Poly) :
    evalP v (toggle m q) = (evalM v m ^^ evalP v q) := by
  unfold toggle
  split
  · rename_i h
    rw [evalP_erase v h]
    cases evalM v m <;> cases evalP v (q.erase m) <;> rfl
  · rfl

theorem mem_toggle {m m' : Mono} {q : Poly} (h : m' ∈ toggle m q) : m' = m ∨ m' ∈ q := by
  unfold toggle at h
  split at h
  · exact Or.inr (List.mem_of_mem_erase h)
  · exact List.mem_cons.1 h

def normP (p : Poly) : Poly := p.foldr (fun m acc => toggle (normM m) acc) []

theorem evalP_normP (v : Val) : ∀ p, evalP v (normP p) = evalP v p
  | [] => rfl
  | m :: ms => by
    have ih := evalP_normP v ms
    simp only [normP, List.foldr_cons] at ih ⊢
    rw [evalP_toggle, ih, evalM_normM]; rfl

theorem en_normP {P : Var → Prop} : ∀ {p : Poly}, En P p → En P (normP p)
  | [], _ => by intro m hm; simp [normP] at hm
  | m0 :: ms, h => by
    intro m hm z hz
    simp only [normP, List.foldr_cons] at hm
    rcases mem_toggle hm with e | hm
    · subst e; exact h m0 (List.mem_cons_self ..) z (mem_normM hz)
    · exact en_normP (p := ms) (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) m hm z hz

/-! ## ∂ₚ(F, G) con normalización -/

def deltaFN (f g : Form) (x : Var) : Form := theta (normP (delta (tr f) (tr g) x))

theorem deltaFN_eval (v : Val) (f g : Form) (x : Var) :
    (deltaFN f g x).eval v = (deltaF f g x).eval v := by
  simp [deltaFN, deltaF, theta_correcta, evalP_normP]

theorem deltaFN_vars {f g : Form} {x y : Var} (h : y ∈ (deltaFN f g x).vars) :
    (y ∈ f.vars ∨ y ∈ g.vars) ∧ y ≠ x := by
  obtain ⟨m, hm, hy⟩ := mem_vars_theta h
  have hf := (en_tr f).mono (Q := fun z => z ∈ f.vars ∨ z ∈ g.vars) (fun _ h => Or.inl h)
  have hg := (en_tr g).mono (Q := fun z => z ∈ f.vars ∨ z ∈ g.vars) (fun _ h => Or.inr h)
  exact en_normP (en_delta (x := x) hf hg) m hm y hy

/-! ## El paso ejecutable -/

/-- Pares de fórmulas de Γ transformados por d. -/
def pares (d : Form → Form → Form) (Γ : List Form) : List Form :=
  Γ.flatMap (fun f => Γ.map (fun g => d f g))

theorem mem_pares {d : Form → Form → Form} {Γ : List Form} {h : Form} :
    h ∈ pares d Γ ↔ ∃ f ∈ Γ, ∃ g ∈ Γ, d f g = h := by
  simp [pares, List.mem_flatMap, List.mem_map]

theorem modelo_pares_congr {v : Val} {d d' : Form → Form → Form} {Γ : List Form}
    (h : ∀ f g, (d f g).eval v = (d' f g).eval v) :
    modelo v (pares d Γ) = modelo v (pares d' Γ) := by
  cases h1 : modelo v (pares d Γ) <;> cases h2 : modelo v (pares d' Γ) <;> try rfl
  · obtain ⟨k, hk, e⟩ := modelo_eq_false.1 h1
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_pares.1 hk
    have := modelo_eq_true.1 h2 (d' f g) (mem_pares.2 ⟨f, hf, g, hg, rfl⟩)
    rw [h] at e; rw [this] at e; exact absurd e (by decide)
  · obtain ⟨k, hk, e⟩ := modelo_eq_false.1 h2
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_pares.1 hk
    have := modelo_eq_true.1 h1 (d f g) (mem_pares.2 ⟨f, hf, g, hg, rfl⟩)
    rw [← h] at e; rw [this] at e; exact absurd e (by decide)

/-- Paso de v2.1: partición, normalización, sin repetidos y sin válidas. -/
def dSetN (x : Var) (Γ : List Form) : List Form :=
  ((Γ.filter (fun f => !decide (x ∈ f.vars)) ++
    pares (fun f g => deltaFN f g x) (Γ.filter (fun f => decide (x ∈ f.vars)))).eraseDups).filter
    (fun h => h != theta uno)

theorem theta_uno_valida (w : Val) : (theta uno).eval w = true := by
  rw [theta_correcta]; rfl

theorem dSetN_exacto : PasoExacto dSetN := by
  intro v x Γ
  rw [← dSetOpt_exacto v x Γ]
  unfold dSetN dSetOpt
  rw [modelo_filter_validas v _ (fun f hf w => by
        simp only [bne_eq_false_iff_eq] at hf; subst hf; exact theta_uno_valida w)]
  rw [modelo_congr_mem (fun f => List.mem_eraseDups)]
  simp only [modelo_append]
  congr 1
  exact modelo_pares_congr (fun f g => deltaFN_eval v f g x)

theorem dSetN_elimina : PasoElimina dSetN := by
  intro x Γ h hh y hy
  simp only [dSetN, List.mem_filter, List.mem_eraseDups] at hh
  rcases List.mem_append.1 hh.1 with hh | hh
  · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hh
    exact ⟨fun e => hh.2 (e ▸ hy), h, hh.1, hy⟩
  · obtain ⟨f, hf, g, hg, rfl⟩ := mem_pares.1 hh
    obtain ⟨hfg, hx⟩ := deltaFN_vars hy
    rcases hfg with h' | h'
    · exact ⟨hx, f, (List.mem_filter.1 hf).1, h'⟩
    · exact ⟨hx, g, (List.mem_filter.1 hg).1, h'⟩

/-! ## Procedimientos ejecutables certificados -/

def retraccionN : List Form → List Var → List Form := retraccionCon dSetN

def refutableN (Γ : List Form) : Bool :=
  (elimCon dSetN (varsL Γ) Γ).any (fun h => !h.eval (fun _ => false))

theorem refutableN_correcto (Γ : List Form) : refutableN Γ = true ↔ Insatisfacible Γ := by
  rw [completitud_refutacional dSetN_exacto dSetN_elimina Γ]
  simp only [refutableN, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, fun v => by
      rw [eval_cerrada (elimCon_todas_cerradas dSetN_elimina Γ h hh) v (fun _ => false)]
      exact e⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, e _⟩

theorem demostrableN_correcto (Γ : List Form) (G : Form) :
    refutableN (.neg G :: Γ) = true ↔ Consecuencia Γ G := by
  rw [refutableN_correcto, consecuencia_iff_insatisfacible]

theorem retraccionN_conservativa {Γ : List Form} {L : List Var} {G : Form}
    (hG : ∀ y ∈ G.vars, y ∈ L) :
    Consecuencia (retraccionN Γ L) G ↔ Consecuencia Γ G :=
  retraccion_conservativa dSetN_exacto hG

theorem retraccionN_lenguaje (Γ : List Form) (L : List Var) :
    ∀ h ∈ retraccionN Γ L, ∀ y ∈ h.vars, y ∈ L :=
  retraccion_lenguaje dSetN_elimina Γ L

end Delta

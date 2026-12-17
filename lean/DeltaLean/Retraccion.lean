import DeltaLean.Conjuntos

/-!
# Retracción conservativa, completitud refutacional y optimizaciones

Resultados de [Calc09] demostrados aquí:

* `elimCon_correcta`: todo lo que se obtiene es consecuencia de Γ (corrección).
* `elimCon_conservativa`, `retraccion_conservativa`: **Cor. 2** (principio de
  localización). Para toda G sin las variables eliminadas,
  Γ ⊨ G ⇔ ∂_Q[Γ] ⊨ G; es decir, ∂_{L∖L′}[Γ] es una retracción conservativa
  [Γ, L′] (problema CRP de [Calc09]).
* `retraccion_lenguaje`: la retracción solo usa variables de L′.
* `completitud_refutacional`: **Teorema 2**. Γ es insatisfacible sii, tras
  eliminar todas sus variables, aparece una fórmula falsa (⊥).
* `refutable_correcto`, `demostrable_correcto`, `teorema_correcto`:
  procedimiento de decisión **certificado**.

Optimizaciones de la versión Haskell v2.1, demostradas correctas:

* `dSetOpt`: solo se emparejan las fórmulas que contienen la variable
  (Prop. 3.2 y 3.3 de [Calc09]); `dSetOpt_exacto`, `dSetOpt_elimina`.
* `elimCon_orden` (en `Conjuntos`): cualquier orden de eliminación, y en
  particular la heurística de v2.1, da un resultado equivalente.
* `modelo_congr_mem` (en `Conjuntos`) y `modelo_filter_validas`: quitar
  repetidos y quitar fórmulas válidas (el polinomio 1) no cambia los modelos.
-/

namespace Delta

/-- G es consecuencia de Γ. -/
def Consecuencia (Γ : List Form) (G : Form) : Prop :=
  ∀ v, modelo v Γ = true → G.eval v = true

/-- Γ no tiene modelos. -/
def Insatisfacible (Γ : List Form) : Prop := ∀ v, modelo v Γ = false

/-- Variables de Γ. -/
def varsL (Γ : List Form) : List Var := Γ.flatMap Form.vars

theorem mem_varsL {Γ : List Form} {y : Var} : y ∈ varsL Γ ↔ ∃ f ∈ Γ, y ∈ f.vars := by
  simp [varsL, List.mem_flatMap]

section
variable {paso : Var → List Form → List Form}

/-- **Corrección**: cada fórmula obtenida es consecuencia de Γ. -/
theorem elimCon_correcta (hp : PasoExacto paso) (xs : List Var) (Γ : List Form) :
    ∀ h ∈ elimCon paso xs Γ, Consecuencia Γ h := by
  intro h hh v hv
  have := (elimCon_exacta hp xs Γ v).2 ⟨v, fun _ _ => rfl, hv⟩
  exact modelo_eq_true.1 this h hh

/-- **Cor. 2 de [Calc09]** (principio de localización): si G no contiene
    variables eliminadas, Γ ⊨ G ⇔ ∂_Q[Γ] ⊨ G. -/
theorem elimCon_conservativa (hp : PasoExacto paso) {xs : List Var} {Γ : List Form}
    {G : Form} (hG : ∀ y ∈ G.vars, y ∉ xs) :
    Consecuencia (elimCon paso xs Γ) G ↔ Consecuencia Γ G := by
  constructor
  · intro h v hv
    exact h v ((elimCon_exacta hp xs Γ v).2 ⟨v, fun _ _ => rfl, hv⟩)
  · intro h v hv
    obtain ⟨w, hw, hm⟩ := (elimCon_exacta hp xs Γ v).1 hv
    rw [← eval_congr G (fun y hy => hw y (hG y hy))]
    exact h w hm

/-! ## Retracción conservativa a un sublenguaje -/

/-- [Γ, L]: elimina de Γ las variables que no están en L. -/
def retraccionCon (paso : Var → List Form → List Form) (Γ : List Form) (L : List Var) :
    List Form :=
  elimCon paso ((varsL Γ).filter (fun y => !decide (y ∈ L))) Γ

/-- La retracción solo usa variables de L. -/
theorem retraccion_lenguaje (hp : PasoElimina paso) (Γ : List Form) (L : List Var) :
    ∀ h ∈ retraccionCon paso Γ L, ∀ y ∈ h.vars, y ∈ L := by
  intro h hh y hy
  obtain ⟨hn, f, hf, hyf⟩ := elimCon_vars hp _ Γ h hh y hy
  by_cases hL : y ∈ L
  · exact hL
  · exfalso; apply hn
    simp only [List.mem_filter, mem_varsL, hL, decide_false, Bool.not_false, and_true]
    exact ⟨f, hf, hyf⟩

/-- **[Γ, L] es una retracción conservativa**: para toda G en el lenguaje L,
    Γ ⊨ G ⇔ [Γ, L] ⊨ G. -/
theorem retraccion_conservativa (hp : PasoExacto paso) {Γ : List Form} {L : List Var}
    {G : Form} (hG : ∀ y ∈ G.vars, y ∈ L) :
    Consecuencia (retraccionCon paso Γ L) G ↔ Consecuencia Γ G := by
  apply elimCon_conservativa hp
  intro y hy hmem
  simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hmem
  exact hmem.2 (hG y hy)

theorem retraccion_correcta (hp : PasoExacto paso) (Γ : List Form) (L : List Var) :
    ∀ h ∈ retraccionCon paso Γ L, Consecuencia Γ h :=
  elimCon_correcta hp _ Γ

/-! ## Completitud refutacional (Teorema 2 de [Calc09]) -/

/-- Una fórmula sin variables vale lo mismo en todas las valoraciones. -/
theorem eval_cerrada {h : Form} (hc : ∀ y ∈ h.vars, False) (v w : Val) :
    h.eval v = h.eval w :=
  eval_congr h (fun y hy => (hc y hy).elim)

/-- Tras eliminar todas las variables de Γ solo quedan fórmulas cerradas. -/
theorem elimCon_todas_cerradas (hp : PasoElimina paso) (Γ : List Form) :
    ∀ h ∈ elimCon paso (varsL Γ) Γ, ∀ y ∈ h.vars, False := by
  intro h hh y hy
  obtain ⟨hn, f, hf, hyf⟩ := elimCon_vars hp _ Γ h hh y hy
  exact hn (mem_varsL.2 ⟨f, hf, hyf⟩)

/-- **Teorema 2 de [Calc09]**: Γ es insatisfacible sii al eliminar todas sus
    variables aparece una fórmula falsa en toda valoración (⊥). -/
theorem completitud_refutacional (hp : PasoExacto paso) (hp' : PasoElimina paso)
    (Γ : List Form) :
    Insatisfacible Γ ↔ ∃ h ∈ elimCon paso (varsL Γ) Γ, ∀ v, h.eval v = false := by
  constructor
  · intro hI
    let v0 : Val := fun _ => false
    have hm : modelo v0 (elimCon paso (varsL Γ) Γ) = false := by
      cases e : modelo v0 (elimCon paso (varsL Γ) Γ)
      · rfl
      · obtain ⟨w, _, hw⟩ := (elimCon_exacta hp _ Γ v0).1 e
        rw [hI w] at hw; exact absurd hw (by decide)
    obtain ⟨h, hh, e⟩ := modelo_eq_false.1 hm
    exact ⟨h, hh, fun v => by
      rw [eval_cerrada (elimCon_todas_cerradas hp' Γ h hh) v v0]; exact e⟩
  · rintro ⟨h, hh, hf⟩ v
    cases e : modelo v Γ
    · rfl
    · have := elimCon_correcta hp _ Γ h hh v e
      rw [hf v] at this; exact absurd this (by decide)
end

/-! ## Procedimiento de decisión certificado -/

/-- Eliminación por saturación, como en [Calc09]. -/
def elim : List Var → List Form → List Form := elimCon dSet

/-- [Γ, L] con la saturación de [Calc09]. -/
def retraccion : List Form → List Var → List Form := retraccionCon dSet

/-- Γ es refutable: tras eliminar todas las variables queda alguna fórmula
    (cerrada) falsa. -/
def refutable (Γ : List Form) : Bool :=
  (elim (varsL Γ) Γ).any (fun h => !h.eval (fun _ => false))

/-- `refutable` decide la insatisfacibilidad. -/
theorem refutable_correcto (Γ : List Form) : refutable Γ = true ↔ Insatisfacible Γ := by
  rw [completitud_refutacional dSet_exacto dSet_elimina Γ]
  simp only [refutable, elim, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, fun v => by
      rw [eval_cerrada (elimCon_todas_cerradas dSet_elimina Γ h hh) v (fun _ => false)]
      exact e⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, e _⟩

theorem consecuencia_iff_insatisfacible (Γ : List Form) (G : Form) :
    Consecuencia Γ G ↔ Insatisfacible (.neg G :: Γ) := by
  constructor
  · intro h v
    simp only [modelo, List.all_cons, Form.eval]
    cases hv : modelo v Γ
    · simp_all [modelo]
    · have := h v hv; simp_all [modelo]
  · intro h v hv
    have := h v
    simp only [modelo, List.all_cons, Form.eval] at this hv
    cases hG : G.eval v
    · rw [hG, hv] at this; exact absurd this (by decide)
    · rfl

/-- `refutable` decide la consecuencia lógica. -/
theorem demostrable_correcto (Γ : List Form) (G : Form) :
    refutable (.neg G :: Γ) = true ↔ Consecuencia Γ G := by
  rw [refutable_correcto, consecuencia_iff_insatisfacible]

/-- `refutable` decide la validez. -/
theorem teorema_correcto (G : Form) :
    refutable [.neg G] = true ↔ ∀ v, G.eval v = true := by
  rw [demostrable_correcto]
  constructor
  · intro h v; exact h v rfl
  · intro h v _; exact h v

/-! ## Optimizaciones de v2.1 -/

/-- Un paso que solo empareja las fórmulas que contienen x; las demás pasan
    sin cambios (Prop. 3.2 y 3.3 de [Calc09]). -/
def dSetOpt (x : Var) (Γ : List Form) : List Form :=
  Γ.filter (fun f => !decide (x ∈ f.vars)) ++ dSet x (Γ.filter (fun f => decide (x ∈ f.vars)))

theorem modelo_particion (v : Val) (x : Var) :
    ∀ Γ : List Form, modelo v Γ =
      (modelo v (Γ.filter (fun f => !decide (x ∈ f.vars))) &&
       modelo v (Γ.filter (fun f => decide (x ∈ f.vars))))
  | [] => rfl
  | f :: fs => by
    have ih := modelo_particion v x fs
    by_cases hx : x ∈ f.vars
    · simp only [List.filter_cons, hx, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, modelo, List.all_cons] at ih ⊢
      rw [ih]; cases f.eval v <;> simp
    · simp only [List.filter_cons, hx, decide_false, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, modelo, List.all_cons] at ih ⊢
      rw [ih]; cases f.eval v <;> simp

theorem modelo_congr_eval {v w : Val} :
    ∀ {Γ : List Form}, (∀ f ∈ Γ, f.eval w = f.eval v) → modelo w Γ = modelo v Γ
  | [], _ => rfl
  | f :: fs, h => by
    have ih := modelo_congr_eval (Γ := fs) (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [modelo, List.all_cons] at ih ⊢
    rw [h f (List.mem_cons_self ..), ih]

theorem modelo_sin_x (v : Val) (x : Var) (b : Bool) (Γ : List Form) :
    modelo (upd v x b) (Γ.filter (fun f => !decide (x ∈ f.vars))) =
      modelo v (Γ.filter (fun f => !decide (x ∈ f.vars))) := by
  apply modelo_congr_eval
  intro f hf
  simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  exact eval_upd_no_mem b hf.2

theorem dSetOpt_exacto : PasoExacto dSetOpt := by
  intro v x Γ
  simp only [dSetOpt, modelo_append, dSet_exacta]
  rw [modelo_particion (upd v x false) x Γ, modelo_particion (upd v x true) x Γ,
      modelo_sin_x v x false, modelo_sin_x v x true]
  cases modelo v (Γ.filter (fun f => !decide (x ∈ f.vars))) <;> simp

theorem dSetOpt_elimina : PasoElimina dSetOpt := by
  intro x Γ h hh y hy
  rcases List.mem_append.1 hh with hh | hh
  · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hh
    exact ⟨fun e => hh.2 (e ▸ hy), h, hh.1, hy⟩
  · obtain ⟨hyx, f, hf, hyf⟩ := dSet_vars hh hy
    exact ⟨hyx, f, (List.mem_filter.1 hf).1, hyf⟩

/-- Eliminación optimizada: equivale a la saturación de [Calc09] con
    cualquier orden de las mismas variables. -/
theorem elimOpt_equivalente {xs ys : List Var} (hxy : ∀ y, y ∈ xs ↔ y ∈ ys)
    (Γ : List Form) (v : Val) :
    modelo v (elimCon dSetOpt xs Γ) = modelo v (elim ys Γ) :=
  elimCon_orden dSetOpt_exacto dSet_exacto hxy Γ v

/-- Quitar fórmulas válidas (el polinomio 1 en v2.1) no cambia los modelos. -/
theorem modelo_filter_validas (v : Val) (p : Form → Bool)
    (hval : ∀ f, p f = false → ∀ w, f.eval w = true) :
    ∀ Γ : List Form, modelo v (Γ.filter p) = modelo v Γ
  | [] => rfl
  | f :: fs => by
    have ih := modelo_filter_validas v p hval fs
    cases hf : p f
    · simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, modelo,
        List.all_cons, hval f hf v, Bool.true_and] at ih ⊢
      exact ih
    · simp only [List.filter_cons, hf, ↓reduceIte, modelo, List.all_cons] at ih ⊢
      rw [ih]

end Delta

namespace Delta

/-! ## Procedimiento optimizado, también certificado -/

/-- [Γ, L] con el paso optimizado. -/
def retraccionOpt : List Form → List Var → List Form := retraccionCon dSetOpt

/-- Refutación con el paso optimizado. -/
def refutableOpt (Γ : List Form) : Bool :=
  (elimCon dSetOpt (varsL Γ) Γ).any (fun h => !h.eval (fun _ => false))

theorem refutableOpt_correcto (Γ : List Form) : refutableOpt Γ = true ↔ Insatisfacible Γ := by
  rw [completitud_refutacional dSetOpt_exacto dSetOpt_elimina Γ]
  simp only [refutableOpt, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, fun v => by
      rw [eval_cerrada (elimCon_todas_cerradas dSetOpt_elimina Γ h hh) v (fun _ => false)]
      exact e⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, e _⟩

theorem retraccionOpt_conservativa {Γ : List Form} {L : List Var} {G : Form}
    (hG : ∀ y ∈ G.vars, y ∈ L) :
    Consecuencia (retraccionOpt Γ L) G ↔ Consecuencia Γ G :=
  retraccion_conservativa dSetOpt_exacto hG

theorem retraccionOpt_lenguaje (Γ : List Form) (L : List Var) :
    ∀ h ∈ retraccionOpt Γ L, ∀ y ∈ h.vars, y ∈ L :=
  retraccion_lenguaje dSetOpt_elimina Γ L

end Delta

import DeltaLean.Conjuntos

/-!
# Fase 4: la regla de independencia sobre implicaciones

Lema 1 de [Cap19] (G. A. Aranda-Corral, J. Borrego-Díaz, J. Galán-Páez,
*On Experimental Efficiency for Retraction Operator to Stem Basis*,
SCI 796, 2019), que viene de [CLA08].

Una implicación Y₁ → Y₂ es la fórmula ⋀Y₁ → ⋀Y₂. El lema da una regla
∂ᶜₓ(C₁, C₂) que devuelve implicaciones sin x.

* `dc_exacta`: **la regla corregida es exacta**: ⋀ ∂ᶜₓ(C₁, C₂) ≡ ∃x (C₁ ∧ C₂).
* `dcArticulo_falla`: la regla tal como está publicada no lo es
  (contraejemplo {q → p ∧ r}).
* `dcArticulo_horn_exacta`: la regla publicada sí es exacta si los
  consecuentes tienen un solo atributo (Horn), que es el caso de [CLA08].
* `dcSet_exacta`, `elimI_exacta`: lo mismo para conjuntos e iterando.
* `pasoOpt_exacto`: la eliminación optimizada (implicaciones sin x, las que
  tienen x en el consecuente sin x, y los resolventes), que es la versión
  `Opt` de la v2.2 en Haskell.
* `retraccionI_igual_formulas`: retraer por implicaciones da lo mismo que
  retraer las fórmulas con ∂ (fases 1 y 2).
* `simplificaHechos_correcta`, `quitarHechos_falla`: la optimización de los
  hechos ∅ → Y de la versión Scala es correcta solo si se conserva el hecho.
-/

namespace Delta

/-- Implicación Y₁ → Y₂. -/
structure Imp where
  ant : List Var
  con : List Var
  deriving Repr, DecidableEq

namespace Imp

/-- Valor de ⋀Y₁ → ⋀Y₂. -/
def eval (v : Val) (c : Imp) : Bool := !(c.ant.all v) || c.con.all v

/-- Normalización: quita del consecuente lo que ya está en el antecedente. -/
def norm (c : Imp) : Imp := ⟨c.ant, c.con.filter (fun y => !decide (y ∈ c.ant))⟩

/-- Y₁ \ {x} → Y₂ \ {x}. -/
def quitarI (x : Var) (c : Imp) : Imp := ⟨quitar x c.ant, quitar x c.con⟩

/-- Fórmula ⋀Y₁ → ⋀Y₂. -/
def toForm (c : Imp) : Form := .impl (conjVars c.ant) (conjVars c.con)
where
  conjVars : List Var → Form
    | [] => .top
    | y :: ys => .conj (.var y) (conjVars ys)

end Imp

/-- Resolvente de C₁ (x en el consecuente) y C₂ (x en el antecedente):
    Y₁ ∪ (Z₁ \ {x}) → Z₂, sin x. -/
def resolvente (x : Var) (c1 c2 : Imp) : Imp :=
  ⟨quitar x c1.ant ++ quitar x c2.ant, quitar x c2.con⟩

/-- v satisface todas las implicaciones de Γ. -/
def modeloI (v : Val) (Γ : List Imp) : Bool := Γ.all (Imp.eval v)

/-! ## Lemas de evaluación -/

theorem all_eq_quitar (w : Val) (x : Var) (l : List Var) :
    l.all w = ((!decide (x ∈ l) || w x) && (quitar x l).all w) :=
  evalM_quitar w x l

theorem all_quitar_upd (v : Val) (x : Var) (b : Bool) (l : List Var) :
    (quitar x l).all (upd v x b) = (quitar x l).all v :=
  evalM_upd_de_no_mem b (no_mem_quitar x l)

theorem quitar_quitar (x : Var) (l : List Var) : quitar x (quitar x l) = quitar x l := by
  simp [quitar, List.filter_filter]

theorem quitar_append (x : Var) (l l' : List Var) :
    quitar x (l ++ l') = quitar x l ++ quitar x l' := by
  simp [quitar, List.filter_append]

theorem decide_mem_quitar (x : Var) (l : List Var) : decide (x ∈ quitar x l) = false := by
  simp [no_mem_quitar]

/-- Descomposición de una implicación respecto de x. -/
theorem eval_desc (w : Val) (x : Var) (c : Imp) :
    c.eval w = (!((!decide (x ∈ c.ant) || w x) && (quitar x c.ant).all w) ||
                ((!decide (x ∈ c.con) || w x) && (quitar x c.con).all w)) := by
  unfold Imp.eval
  rw [all_eq_quitar w x c.ant, all_eq_quitar w x c.con]

theorem eval_norm (w : Val) (c : Imp) : c.norm.eval w = c.eval w := by
  unfold Imp.eval Imp.norm
  simp only
  cases ha : c.ant.all w
  · simp
  · congr 1
    have hall : ∀ y ∈ c.ant, w y = true := by simpa using ha
    induction c.con with
    | nil => rfl
    | cons y ys ih =>
      by_cases hy : y ∈ c.ant
      · simp [hy, hall y hy, ih]
      · simp [hy, ih]

theorem norm_disj (c : Imp) (x : Var) : x ∈ c.norm.ant → x ∉ c.norm.con := by
  simp [Imp.norm, List.mem_filter]
  intro h _; exact h

theorem toForm_eval (v : Val) (c : Imp) : c.toForm.eval v = c.eval v := by
  have h : ∀ l : List Var, (Imp.toForm.conjVars l).eval v = l.all v := by
    intro l; induction l with
    | nil => rfl
    | cons y ys ih => simp [Imp.toForm.conjVars, Form.eval, ih]
  simp [Imp.toForm, Form.eval, h, Imp.eval]

theorem modeloI_eq_modelo (v : Val) (Γ : List Imp) :
    modeloI v Γ = modelo v (Γ.map Imp.toForm) := by
  unfold modeloI modelo
  rw [List.all_map]
  congr 1
  funext c
  simp [toForm_eval]

/-! ## La regla corregida -/

/-- Lema 1 corregido, sobre implicaciones normalizadas. La lista vacía es ⊤. -/
def dcN (x : Var) (c1 c2 : Imp) : List Imp :=
  if x ∉ c1.ant ∧ x ∉ c1.con ∧ x ∉ c2.ant ∧ x ∉ c2.con then [c1, c2]
  else if x ∈ c1.ant ∧ x ∉ c2.ant ∧ x ∉ c2.con then [c2]
  else if x ∈ c2.ant ∧ x ∉ c1.ant ∧ x ∉ c1.con then [c1]
  else if x ∈ c1.con ∧ x ∉ c2.ant ∧ x ∉ c2.con then [c1.quitarI x, c2]
  else if x ∈ c2.con ∧ x ∉ c1.ant ∧ x ∉ c1.con then [c2.quitarI x, c1]
  else if x ∈ c1.ant ∧ x ∈ c2.ant then []
  else if x ∈ c1.con ∧ x ∈ c2.con then [c1.quitarI x, c2.quitarI x]
  else if x ∈ c1.ant then [resolvente x c2 c1, c2.quitarI x]
  else [resolvente x c1 c2, c1.quitarI x]

/-- Lema 1 corregido. -/
def dc (x : Var) (c1 c2 : Imp) : List Imp := dcN x c1.norm c2.norm

/-- Lema 1 tal como está publicado: da ⊤ si x está en los dos consecuentes y
    solo el resolvente si x está en un consecuente y en el otro antecedente. -/
def dcArticuloN (x : Var) (c1 c2 : Imp) : List Imp :=
  if x ∉ c1.ant ∧ x ∉ c1.con ∧ x ∉ c2.ant ∧ x ∉ c2.con then [c1, c2]
  else if x ∈ c1.ant ∧ x ∉ c2.ant ∧ x ∉ c2.con then [c2]
  else if x ∈ c2.ant ∧ x ∉ c1.ant ∧ x ∉ c1.con then [c1]
  else if x ∈ c1.con ∧ x ∉ c2.ant ∧ x ∉ c2.con then [c1.quitarI x, c2]
  else if x ∈ c2.con ∧ x ∉ c1.ant ∧ x ∉ c1.con then [c2.quitarI x, c1]
  else if x ∈ c1.ant ∧ x ∈ c2.ant then []
  else if x ∈ c1.con ∧ x ∈ c2.con then []
  else if x ∈ c1.ant then [resolvente x c2 c1]
  else [resolvente x c1 c2]

def dcArticulo (x : Var) (c1 c2 : Imp) : List Imp := dcArticuloN x c1.norm c2.norm

/-- ∃x (C₁ ∧ C₂) en v. -/
def existePar (v : Val) (x : Var) (c1 c2 : Imp) : Bool :=
  (c1.eval (upd v x false) && c2.eval (upd v x false)) ||
  (c1.eval (upd v x true) && c2.eval (upd v x true))

theorem dcN_exacta (v : Val) (x : Var) (c1 c2 : Imp)
    (h1 : x ∈ c1.ant → x ∉ c1.con) (h2 : x ∈ c2.ant → x ∉ c2.con) :
    (dcN x c1 c2).all (Imp.eval v) = existePar v x c1 c2 := by
  have e := fun w c => eval_desc w x c
  unfold dcN existePar
  by_cases a1 : x ∈ c1.ant <;> by_cases b1 : x ∈ c1.con <;>
    by_cases a2 : x ∈ c2.ant <;> by_cases b2 : x ∈ c2.con
  all_goals first
    | exact absurd b1 (h1 a1)
    | exact absurd b2 (h2 a2)
    | (simp only [a1, b1, a2, b2, not_true_eq_false, not_false_eq_true, and_true,
        and_false, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, e,
        Imp.quitarI, resolvente, quitar_quitar, quitar_append,
        List.all_append, all_quitar_upd, upd_self, decide_true, decide_false,
        List.mem_append, no_mem_quitar, or_self]
       generalize (quitar x c1.ant).all v = A1
       generalize (quitar x c1.con).all v = B1
       generalize (quitar x c2.ant).all v = A2
       generalize (quitar x c2.con).all v = B2
       generalize v x = vx
       revert A1 B1 A2 B2 vx
       decide)

/-- **Lema 1 corregido: ⋀ ∂ᶜₓ(C₁, C₂) ≡ ∃x (C₁ ∧ C₂).** -/
theorem dc_exacta (v : Val) (x : Var) (c1 c2 : Imp) :
    (dc x c1 c2).all (Imp.eval v) = existePar v x c1 c2 := by
  unfold dc
  rw [dcN_exacta v x _ _ (norm_disj c1 x) (norm_disj c2 x)]
  simp [existePar, eval_norm]

/-- ∂ᶜₓ(C₁, C₂) no contiene x. -/
theorem dc_sin_x (x : Var) (c1 c2 : Imp) : ∀ c ∈ dc x c1 c2, x ∉ c.ant ∧ x ∉ c.con := by
  have key : (dc x c1 c2).all (fun c => !decide (x ∈ c.ant) && !decide (x ∈ c.con)) = true := by
    unfold dc dcN
    have n1 := norm_disj c1 x
    have n2 := norm_disj c2 x
    by_cases a1 : x ∈ c1.norm.ant <;> by_cases b1 : x ∈ c1.norm.con <;>
      by_cases a2 : x ∈ c2.norm.ant <;> by_cases b2 : x ∈ c2.norm.con <;>
      simp_all [Imp.quitarI, resolvente, no_mem_quitar]
  intro c hc
  have := List.all_eq_true.mp key c hc
  simpa using this

/-! ## La regla publicada -/

/-- **La regla publicada no es exacta**: con C = q → p ∧ r da ⊤, pero
    ∃p C ≡ q → r es falsa si q es verdadera y r falsa. -/
theorem dcArticulo_falla :
    let c : Imp := ⟨[1], [0, 2]⟩          -- q → p ∧ r   (p = 0, q = 1, r = 2)
    let v : Val := fun y => y == 1        -- q verdadera; p, r falsas
    (dcArticulo 0 c c).all (Imp.eval v) = true ∧ existePar v 0 c c = false := by
  decide

/-- El otro contraejemplo: {p ∧ q → r, s → p ∧ t} pierde s → t. -/
theorem dcArticulo_falla_2 :
    let c1 : Imp := ⟨[0, 1], [2]⟩         -- p ∧ q → r
    let c2 : Imp := ⟨[3], [0, 4]⟩         -- s → p ∧ t
    let v : Val := fun y => y == 3        -- s verdadera; el resto falsas
    (dcArticulo 0 c1 c2).all (Imp.eval v) = true ∧ existePar v 0 c1 c2 = false := by
  decide

theorem quitar_horn {x : Var} {l : List Var} (h : x ∈ l) (hl : l.length ≤ 1) : quitar x l = [] := by
  match l, h, hl with
  | [y], h, _ => simp at h; subst h; simp [quitar]

/-- **La regla publicada es exacta para implicaciones de Horn** (consecuente
    con un atributo como máximo), que es el caso de [CLA08]. -/
theorem dcArticuloN_horn_exacta (v : Val) (x : Var) (c1 c2 : Imp)
    (h1 : x ∈ c1.ant → x ∉ c1.con) (h2 : x ∈ c2.ant → x ∉ c2.con)
    (l1 : c1.con.length ≤ 1) (l2 : c2.con.length ≤ 1) :
    (dcArticuloN x c1 c2).all (Imp.eval v) = existePar v x c1 c2 := by
  have e := fun w c => eval_desc w x c
  unfold dcArticuloN existePar
  by_cases a1 : x ∈ c1.ant <;> by_cases b1 : x ∈ c1.con <;>
    by_cases a2 : x ∈ c2.ant <;> by_cases b2 : x ∈ c2.con
  all_goals first
    | exact absurd b1 (h1 a1)
    | exact absurd b2 (h2 a2)
    | (simp only [a1, b1, a2, b2, not_true_eq_false, not_false_eq_true, and_true,
        and_false, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, e,
        Imp.quitarI, resolvente, quitar_quitar, quitar_append,
        List.all_append, all_quitar_upd, upd_self, decide_true, decide_false,
        List.mem_append, no_mem_quitar, or_self]
       try simp only [quitar_horn b1 l1, List.all_nil]
       try simp only [quitar_horn b2 l2, List.all_nil]
       generalize (quitar x c1.ant).all v = A1
       generalize (quitar x c1.con).all v = B1
       generalize (quitar x c2.ant).all v = A2
       generalize (quitar x c2.con).all v = B2
       generalize v x = vx
       revert A1 B1 A2 B2 vx
       decide)

theorem norm_horn (c : Imp) (h : c.con.length ≤ 1) : c.norm.con.length ≤ 1 :=
  Nat.le_trans (List.length_filter_le _ _) h

theorem dcArticulo_horn_exacta (v : Val) (x : Var) (c1 c2 : Imp)
    (l1 : c1.con.length ≤ 1) (l2 : c2.con.length ≤ 1) :
    (dcArticulo x c1 c2).all (Imp.eval v) = existePar v x c1 c2 := by
  unfold dcArticulo
  rw [dcArticuloN_horn_exacta v x _ _ (norm_disj c1 x) (norm_disj c2 x)
        (norm_horn c1 l1) (norm_horn c2 l2)]
  simp [existePar, eval_norm]

/-! ## Conjuntos de implicaciones -/

/-- ∂ᶜₓ[Γ]: la regla sobre todos los pares. -/
def dcSet (x : Var) (Γ : List Imp) : List Imp :=
  Γ.flatMap (fun c => Γ.flatMap (fun d => dc x c d))

theorem modeloI_eq_true {v : Val} {Γ : List Imp} :
    modeloI v Γ = true ↔ ∀ c ∈ Γ, c.eval v = true := by
  simp [modeloI]

theorem modeloI_eq_false {v : Val} {Γ : List Imp} :
    modeloI v Γ = false ↔ ∃ c ∈ Γ, c.eval v = false := by
  rw [← Bool.not_eq_true, modeloI_eq_true]
  simp

theorem existe_boolI {v : Val} {x : Var} {Γ : List Imp} :
    (modeloI (upd v x false) Γ || modeloI (upd v x true) Γ) = true ↔
      ∃ b, modeloI (upd v x b) Γ = true := by
  constructor
  · intro h; simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩; cases b <;> simp [h]

/-- **⋀ ∂ᶜₓ[Γ] ≡ ∃x ⋀Γ.** -/
theorem dcSet_exacta (v : Val) (x : Var) (Γ : List Imp) :
    modeloI v (dcSet x Γ) = (modeloI (upd v x false) Γ || modeloI (upd v x true) Γ) := by
  cases h0 : modeloI (upd v x false) Γ <;> cases h1 : modeloI (upd v x true) Γ
  · rw [Bool.or_false, modeloI_eq_false]
    obtain ⟨c0, hc0, e0⟩ := modeloI_eq_false.1 h0
    obtain ⟨c1, hc1, e1⟩ := modeloI_eq_false.1 h1
    have hd : (dc x c0 c1).all (Imp.eval v) = false := by
      rw [dc_exacta]; simp [existePar, e0, e1]
    obtain ⟨c, hc, ec⟩ : ∃ c ∈ dc x c0 c1, c.eval v = false := by
      simpa using hd
    exact ⟨c, by simp only [dcSet, List.mem_flatMap]; exact ⟨c0, hc0, c1, hc1, hc⟩, ec⟩
  all_goals
    simp only [Bool.or_true, Bool.true_or]
    rw [modeloI_eq_true]
    intro c hc
    simp only [dcSet, List.mem_flatMap] at hc
    obtain ⟨c1, hc1, c2, hc2, hc⟩ := hc
    have hall := dc_exacta v x c1 c2
    try rw [modeloI_eq_true] at h0
    try rw [modeloI_eq_true] at h1
    have : (dc x c1 c2).all (Imp.eval v) = true := by
      rw [hall]; simp_all [existePar]
    simp only [List.all_eq_true] at this
    exact this c hc

/-! ## Eliminación iterada -/

/-- Un paso de eliminación sobre implicaciones es exacto si ⋀ paso x Γ ≡ ∃x ⋀Γ. -/
def PasoExactoI (paso : Var → List Imp → List Imp) : Prop :=
  ∀ v x Γ, modeloI v (paso x Γ) = (modeloI (upd v x false) Γ || modeloI (upd v x true) Γ)

def elimI (paso : Var → List Imp → List Imp) : List Var → List Imp → List Imp
  | [],      Γ => Γ
  | x :: xs, Γ => elimI paso xs (paso x Γ)

theorem dcSet_exacto : PasoExactoI dcSet := dcSet_exacta

/-- **Eliminar xs por implicaciones equivale a ∃xs ⋀Γ.** -/
theorem elimI_exacta {paso} (hp : PasoExactoI paso) :
    ∀ (xs : List Var) (Γ : List Imp) (v : Val),
      modeloI v (elimI paso xs Γ) = true ↔ ∃ w, Fuera xs w v ∧ modeloI w Γ = true
  | [], Γ, v => by
    simp only [elimI]
    constructor
    · intro h; exact ⟨v, fun _ _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩
      have : w = v := funext fun y => hw y (by simp)
      exact this ▸ h
  | x :: xs, Γ, v => by
    simp only [elimI]
    rw [elimI_exacta hp xs (paso x Γ) v]
    constructor
    · rintro ⟨w, hw, hd⟩
      rw [hp, existe_boolI] at hd
      obtain ⟨b, hb⟩ := hd
      refine ⟨upd w x b, fun y hy => ?_, hb⟩
      simp only [List.mem_cons, not_or] at hy
      rw [upd_ne b hy.1]; exact hw y hy.2
    · rintro ⟨w', hw', hm⟩
      refine ⟨upd w' x (v x), fun y hy => ?_, ?_⟩
      · by_cases hyx : y = x
        · subst hyx; simp
        · rw [upd_ne _ hyx]; exact hw' y (by simp [hyx, hy])
      · rw [hp, existe_boolI]
        exact ⟨w' x, by rw [upd_upd, upd_eq_self]; exact hm⟩

/-- **Retraer por implicaciones da lo mismo que retraer las fórmulas con ∂.** -/
theorem retraccionI_igual_formulas {paso} (hp : PasoExactoI paso) (xs : List Var)
    (Γ : List Imp) (v : Val) :
    modeloI v (elimI paso xs Γ) = modelo v (elimCon dSet xs (Γ.map Imp.toForm)) := by
  have e1 := elimI_exacta hp xs Γ v
  have e2 := elimCon_exacta dSet_exacto xs (Γ.map Imp.toForm) v
  simp only [← modeloI_eq_modelo] at e2
  exact Bool.eq_iff_iff.mpr (e1.trans e2.symm)

/-! ## La eliminación optimizada (versión `Opt` de la v2.2) -/

/-- Implicaciones sin x, las que tienen x en el consecuente (sin x) y los
    resolventes de estas con las que tienen x en el antecedente. Es la
    eliminación de Davis–Putnam para implicaciones. -/
def pasoOptN (x : Var) (N : List Imp) : List Imp :=
  let pos := N.filter (fun c => decide (x ∈ c.con))
  let neg := N.filter (fun c => decide (x ∈ c.ant))
  N.filter (fun c => !decide (x ∈ c.ant) && !decide (x ∈ c.con)) ++
  pos.map (Imp.quitarI x) ++
  pos.flatMap (fun c => neg.map (fun d => resolvente x c d))

def pasoOpt (x : Var) (Γ : List Imp) : List Imp := pasoOptN x (Γ.map Imp.norm)

theorem eval_quitarI (v : Val) (x : Var) (c : Imp) :
    (c.quitarI x).eval v = (!(quitar x c.ant).all v || (quitar x c.con).all v) := by
  rw [eval_desc v x]; simp [Imp.quitarI, no_mem_quitar, quitar_quitar]

theorem eval_resolvente (v : Val) (x : Var) (c d : Imp) :
    (resolvente x c d).eval v =
      (!((quitar x c.ant).all v && (quitar x d.ant).all v) || (quitar x d.con).all v) := by
  rw [eval_desc v x]
  simp [resolvente, no_mem_quitar, quitar_quitar, quitar_append, List.all_append]

theorem eval_upd_desc (v : Val) (x : Var) (b : Bool) (c : Imp) :
    c.eval (upd v x b) = (!((!decide (x ∈ c.ant) || b) && (quitar x c.ant).all v) ||
                          ((!decide (x ∈ c.con) || b) && (quitar x c.con).all v)) := by
  rw [eval_desc _ x, upd_self, all_quitar_upd, all_quitar_upd]

theorem modeloI_norm (w : Val) (Γ : List Imp) : modeloI w (Γ.map Imp.norm) = modeloI w Γ := by
  unfold modeloI
  rw [List.all_map]
  congr 1
  funext c
  simp [eval_norm]

/-- **La eliminación optimizada es exacta.** -/
theorem pasoOpt_exacto : PasoExactoI pasoOpt := by
  intro v x Γ
  rw [← modeloI_norm (upd v x false), ← modeloI_norm (upd v x true)]
  unfold pasoOpt
  have hN : ∀ c ∈ Γ.map Imp.norm, x ∈ c.ant → x ∉ c.con := by
    intro c hc; simp only [List.mem_map] at hc
    obtain ⟨c', _, rfl⟩ := hc; exact norm_disj c' x
  generalize Γ.map Imp.norm = N at hN ⊢
  -- Valor de cada clase de implicación
  have libre : ∀ (c : Imp) (b : Bool), x ∉ c.ant → x ∉ c.con →
      c.eval (upd v x b) = (!(quitar x c.ant).all v || (quitar x c.con).all v) := by
    intro c b ha hb; rw [eval_upd_desc]; simp [ha, hb]
  have libre_v : ∀ c : Imp, x ∉ c.ant → x ∉ c.con →
      c.eval v = (!(quitar x c.ant).all v || (quitar x c.con).all v) := by
    intro c ha hb; rw [eval_desc v x]; simp [ha, hb]
  have posi : ∀ (c : Imp) (b : Bool), x ∈ c.con → x ∉ c.ant →
      c.eval (upd v x b) = (!(quitar x c.ant).all v || (b && (quitar x c.con).all v)) := by
    intro c b hb ha; rw [eval_upd_desc]; simp [ha, hb]
  have nega : ∀ (c : Imp) (b : Bool), x ∈ c.ant → x ∉ c.con →
      c.eval (upd v x b) = (!(b && (quitar x c.ant).all v) || (quitar x c.con).all v) := by
    intro c b ha hb; rw [eval_upd_desc]; simp [ha, hb]
  -- Lado derecho como proposición
  have hR : (modeloI (upd v x false) N || modeloI (upd v x true) N) = true ↔
      ∃ b, ∀ c ∈ N, c.eval (upd v x b) = true := by
    rw [existe_boolI]; simp [modeloI_eq_true]
  have hL : modeloI v (pasoOptN x N) = true ↔
      (∀ c ∈ N, x ∉ c.ant → x ∉ c.con → c.eval v = true) ∧
      (∀ c ∈ N, x ∈ c.con → (c.quitarI x).eval v = true) ∧
      (∀ c ∈ N, x ∈ c.con → ∀ d ∈ N, x ∈ d.ant → (resolvente x c d).eval v = true) := by
    simp only [pasoOptN, modeloI_eq_true, List.mem_append, List.mem_filter, List.mem_map,
      List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨fun c hc ha hb => h c (Or.inl (Or.inl ⟨hc, ha, hb⟩)),
        fun c hc hb => h _ (Or.inl (Or.inr ⟨c, ⟨hc, hb⟩, rfl⟩)),
        fun c hc hb d hd ha => h _ (Or.inr ⟨c, ⟨hc, hb⟩, d, ⟨hd, ha⟩, rfl⟩)⟩
    · rintro ⟨h1, h2, h3⟩ c hc
      rcases hc with (⟨hc, ha, hb⟩ | ⟨c', ⟨hc', hb'⟩, rfl⟩) | ⟨c', ⟨hc', hb'⟩, d, ⟨hd, ha⟩, rfl⟩
      · exact h1 c hc ha hb
      · exact h2 c' hc' hb'
      · exact h3 c' hc' hb' d hd ha
  apply Bool.eq_iff_iff.mpr
  rw [hL, hR]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hneg : ∀ d ∈ N, x ∈ d.ant → (!(quitar x d.ant).all v || (quitar x d.con).all v) = true
    · refine ⟨true, fun c hc => ?_⟩
      by_cases ha : x ∈ c.ant
      · rw [nega c true ha (hN c hc ha)]; simpa using hneg c hc ha
      · by_cases hb : x ∈ c.con
        · rw [posi c true hb ha]; have := h2 c hc hb; rw [eval_quitarI] at this; simpa using this
        · rw [libre c true ha hb]; have := h1 c hc ha hb; rwa [libre_v c ha hb] at this
    · obtain ⟨d0, hd⟩ := Classical.not_forall.mp hneg
      obtain ⟨hd0, hd'⟩ := Classical.not_imp.mp hd
      obtain ⟨ha0, hv0⟩ := Classical.not_imp.mp hd'
      have hA0 : (quitar x d0.ant).all v = true := by
        cases h : (quitar x d0.ant).all v <;> simp_all
      have hB0 : (quitar x d0.con).all v = false := by
        cases h : (quitar x d0.con).all v <;> simp_all
      refine ⟨false, fun c hc => ?_⟩
      by_cases ha : x ∈ c.ant
      · rw [nega c false ha (hN c hc ha)]; simp
      · by_cases hb : x ∈ c.con
        · rw [posi c false hb ha]
          have := h3 c hc hb d0 hd0 ha0
          rw [eval_resolvente, hA0, hB0] at this
          simpa using this
        · rw [libre c false ha hb]; have := h1 c hc ha hb; rwa [libre_v c ha hb] at this
  · rintro ⟨b, hb⟩
    refine ⟨fun c hc ha hbx => ?_, fun c hc hbx => ?_, fun c hc hbx d hd ha => ?_⟩
    · have := hb c hc; rw [libre c b ha hbx] at this; rw [libre_v c ha hbx]; exact this
    · have hna : x ∉ c.ant := fun h => hN c hc h hbx
      have h1 := hb c hc; rw [posi c b hbx hna] at h1
      rw [eval_quitarI]
      revert h1
      generalize (quitar x c.ant).all v = A
      generalize (quitar x c.con).all v = B
      cases A <;> cases B <;> cases b <;> decide
    · have hna : x ∉ c.ant := fun h => hN c hc h hbx
      have hc' := hb c hc; rw [posi c b hbx hna] at hc'
      have hd' := hb d hd; rw [nega d b ha (hN d hd ha)] at hd'
      rw [eval_resolvente]
      revert hc' hd'
      generalize (quitar x c.ant).all v = A1
      generalize (quitar x c.con).all v = B1
      generalize (quitar x d.ant).all v = A2
      generalize (quitar x d.con).all v = B2
      cases A1 <;> cases B1 <;> cases A2 <;> cases B2 <;> cases b <;> decide

/-- La eliminación optimizada quita x. -/
theorem pasoOpt_sin_x (x : Var) (Γ : List Imp) : ∀ c ∈ pasoOpt x Γ, x ∉ c.ant ∧ x ∉ c.con := by
  intro c hc
  simp only [pasoOpt, pasoOptN, List.mem_append, List.mem_filter, List.mem_map, List.mem_flatMap,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  rcases hc with (⟨_, ha, hb⟩ | ⟨c', _, rfl⟩) | ⟨c', _, d, _, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨no_mem_quitar x _, no_mem_quitar x _⟩
  · simp [resolvente, no_mem_quitar]

/-- Retracción optimizada: elimina xs en el orden dado. -/
def retraccionImpOpt (xs : List Var) (Γ : List Imp) : List Imp := elimI pasoOpt xs Γ

theorem retraccionImpOpt_exacta (xs : List Var) (Γ : List Imp) (v : Val) :
    modeloI v (retraccionImpOpt xs Γ) = true ↔ ∃ w, Fuera xs w v ∧ modeloI w Γ = true :=
  elimI_exacta pasoOpt_exacto xs Γ v

/-! ## Los hechos ∅ → Y (versión V2 de Scala) -/

/-- Borra los atributos de Y de todas las implicaciones y añade el hecho ∅ → Y. -/
def simplificaHechos (Y : List Var) (Γ : List Imp) : List Imp :=
  ⟨[], Y⟩ :: Γ.map (fun c => ⟨c.ant.filter (fun y => !decide (y ∈ Y)),
                               c.con.filter (fun y => !decide (y ∈ Y))⟩)

theorem all_filter_de_all {v : Val} {Y : List Var} (hY : Y.all v = true) (l : List Var) :
    (l.filter (fun y => !decide (y ∈ Y))).all v = l.all v := by
  simp only [List.all_eq_true] at hY
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y ∈ Y
    · simp [hy, hY y hy, ih]
    · simp [hy, ih]

/-- **Con el hecho, la simplificación es correcta.** -/
theorem simplificaHechos_correcta (v : Val) (Y : List Var) (Γ : List Imp) :
    modeloI v (simplificaHechos Y Γ) = modeloI v (⟨[], Y⟩ :: Γ) := by
  simp only [simplificaHechos, modeloI, List.all_cons, List.all_map]
  cases hY : Y.all v
  · simp [Imp.eval, hY]
  · simp only [Imp.eval, List.all_nil, Bool.not_true, Bool.false_or, hY, Bool.true_and]
    congr 1
    funext c
    simp [Function.comp, Imp.eval, all_filter_de_all hY]

/-- **Sin el hecho no lo es** (fallo de la V2 de Scala): con Γ = {∅ → q},
    quitar q y descartar el hecho deja ⊤. -/
theorem quitarHechos_falla :
    let Γ : List Imp := [⟨[], [1]⟩]
    let v : Val := fun _ => false
    modeloI v ((simplificaHechos [1] Γ).tail) = true ∧ modeloI v Γ = false := by
  decide

end Delta

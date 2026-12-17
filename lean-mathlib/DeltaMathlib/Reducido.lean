module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Fase 3 (I): polinomios reducidos sobre F₂, Φ y el ideal I₂

En los artículos, π lleva las fórmulas al anillo F₂[x₁, …, xₙ] y la
aplicación Φ reduce cada potencia xᵢᵏ (k ≥ 1) a xᵢ. Aquí se formaliza con
`MvPolynomial σ (ZMod 2)` de Mathlib, para cualquier tipo de variables σ:

* `Reducido p`: cada variable aparece con exponente ≤ 1 (polinomio multilineal).
* `Φ p`: el polinomio reducido que se obtiene cambiando cada exponente e ≥ 1 por 1.
* `I₂ = ⟨xᵢ² − xᵢ⟩`.

Resultados principales:

* `reducido_eq_zero`: un polinomio reducido que se anula en todos los puntos
  de F₂^σ es el polinomio cero (se apoya en `MvPolynomial.eq_zero_of_eval_eq_zero`).
* `sub_mem_I₂_iff`: p − q ∈ I₂ ⟺ p y q toman los mismos valores en F₂^σ.
  Es decir, I₂ es exactamente el núcleo de la evaluación.
* `mk_Φ`, `Φ_unico`: Φ p es el único representante reducido de la clase de p
  en F₂[σ]/I₂.
* `cociente_booleano`: F₂[σ]/I₂ es un anillo de Boole (a² = a).
* `pderiv_no_pasa_al_cociente`: la derivada formal no está bien definida en
  el cociente; por eso los artículos aplican Φ antes de derivar.
-/

@[expose] public section

namespace DeltaMathlib

open MvPolynomial

variable {σ : Type}

/-- El anillo F₂[σ]. -/
abbrev Pol (σ : Type) := MvPolynomial σ (ZMod 2)

/-! ## Aritmética de F₂ -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_pow (a : ZMod 2) {k : ℕ} (hk : k ≠ 0) : a ^ k = a := by
  rcases zmod2_cases a with rfl | rfl
  · exact zero_pow hk
  · exact one_pow k

/-! ## Polinomios reducidos -/

/-- Un polinomio es reducido si cada variable aparece con exponente ≤ 1. -/
def Reducido (p : Pol σ) : Prop := p ∈ restrictDegree σ (ZMod 2) 1

theorem reducido_iff (p : Pol σ) : Reducido p ↔ ∀ m ∈ p.support, ∀ i, m i ≤ 1 :=
  mem_restrictDegree σ p 1

theorem reducido_monomial {s : σ →₀ ℕ} (hs : ∀ i, s i ≤ 1) (c : ZMod 2) :
    Reducido (monomial s c : Pol σ) := by
  rw [reducido_iff]
  intro m hm i
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact hs i

theorem reducido_zero : Reducido (0 : Pol σ) := Submodule.zero_mem _

theorem reducido_add {p q : Pol σ} (hp : Reducido p) (hq : Reducido q) : Reducido (p + q) :=
  Submodule.add_mem _ hp hq

theorem reducido_sub {p q : Pol σ} (hp : Reducido p) (hq : Reducido q) : Reducido (p - q) :=
  Submodule.sub_mem _ hp hq

theorem reducido_sum {ι : Type} (s : Finset ι) (f : ι → Pol σ) (h : ∀ i ∈ s, Reducido (f i)) :
    Reducido (∑ i ∈ s, f i) :=
  Submodule.sum_mem _ h

/-! ## La reducción Φ -/

/-- Reducción de un monomio: cada exponente e pasa a min e 1. -/
noncomputable def red (m : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (fun e => min e 1) (by simp) m

@[simp] theorem red_apply (m : σ →₀ ℕ) (i : σ) : red m i = min (m i) 1 := by
  simp [red]

/-- Φ: cambia cada xᵢᵏ (k ≥ 1) por xᵢ. -/
noncomputable def Φ (p : Pol σ) : Pol σ :=
  ∑ m ∈ p.support, monomial (red m) (p.coeff m)

theorem min_one_ne_zero {k : ℕ} (hk : k ≠ 0) : min k 1 ≠ 0 :=
  (Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hk, Nat.one_pos⟩).ne'

theorem eval_monomial_red (w : σ → ZMod 2) (m : σ →₀ ℕ) (c : ZMod 2) :
    eval w (monomial (red m) c) = eval w (monomial m c) := by
  rw [eval_monomial, eval_monomial, red, Finsupp.prod_mapRange_index (fun _ => pow_zero _)]
  congr 1
  apply Finsupp.prod_congr
  intro i hi
  have h : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [zmod2_pow _ (min_one_ne_zero h), zmod2_pow _ h]

/-- Φ conserva el valor en todo punto de F₂^σ. -/
theorem eval_Φ (w : σ → ZMod 2) (p : Pol σ) : eval w (Φ p) = eval w p := by
  conv_rhs => rw [as_sum p]
  simp only [Φ, map_sum, eval_monomial_red]

/-- Φ p es reducido. -/
theorem reducido_Φ (p : Pol σ) : Reducido (Φ p) :=
  reducido_sum _ _ fun m _ => reducido_monomial (fun i => by rw [red_apply]; exact min_le_right _ _) _

/-! ## El ideal I₂ = ⟨xᵢ² − xᵢ⟩ -/

/-- I₂ = ⟨xᵢ² − xᵢ⟩. -/
noncomputable def I₂ : Ideal (Pol σ) := Ideal.span (Set.range fun i => X i ^ 2 - X i)

theorem X_sq_sub_mem (i : σ) : (X i ^ 2 - X i : Pol σ) ∈ (I₂ : Ideal (Pol σ)) :=
  Ideal.subset_span ⟨i, rfl⟩

theorem mk_X_pow (i : σ) {k : ℕ} (hk : k ≠ 0) :
    Ideal.Quotient.mk I₂ (X i ^ k : Pol σ) = Ideal.Quotient.mk I₂ (X i) := by
  have h : IsIdempotentElem (Ideal.Quotient.mk (I₂ : Ideal (Pol σ)) (X i)) := by
    unfold IsIdempotentElem
    rw [← map_mul, Ideal.Quotient.eq, ← sq]
    exact X_sq_sub_mem i
  rw [map_pow, h.pow_eq hk]

theorem mk_monomial_red (m : σ →₀ ℕ) (c : ZMod 2) :
    Ideal.Quotient.mk I₂ (monomial (red m) c : Pol σ) = Ideal.Quotient.mk I₂ (monomial m c) := by
  rw [monomial_eq, monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd, red,
    Finsupp.prod_mapRange_index (fun _ => by simp)]
  congr 1
  apply Finsupp.prod_congr
  intro i hi
  have h : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [mk_X_pow i (min_one_ne_zero h), mk_X_pow i h]

/-- Φ p ≡ p (mód I₂). -/
theorem Φ_sub_mem (p : Pol σ) : Φ p - p ∈ (I₂ : Ideal (Pol σ)) := by
  have e : Φ p - p = ∑ m ∈ p.support, (monomial (red m) (p.coeff m) - monomial m (p.coeff m)) := by
    rw [Finset.sum_sub_distrib, ← as_sum]
    rfl
  rw [e]
  exact Ideal.sum_mem _ fun m _ => Ideal.Quotient.eq.mp (mk_monomial_red m _)

/-- I₂ está contenido en el núcleo de cada evaluación en F₂^σ. -/
theorem I₂_le_ker (w : σ → ZMod 2) : (I₂ : Ideal (Pol σ)) ≤ RingHom.ker (eval w) := by
  rw [I₂, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, eval_X, zmod2_pow _ two_ne_zero,
    sub_self]

/-! ## Unicidad del representante reducido -/

/-- **Un polinomio reducido que se anula en todo F₂^σ es nulo.**
Se reduce al caso de finitas variables (`exists_finset_rename`) y se aplica
`MvPolynomial.eq_zero_of_eval_eq_zero` de Mathlib. -/
theorem reducido_eq_zero {p : Pol σ} (hp : Reducido p) (h : ∀ w : σ → ZMod 2, eval w p = 0) :
    p = 0 := by
  classical
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  have hq : q ∈ restrictDegree { x // x ∈ s } (ZMod 2) (Fintype.card (ZMod 2) - 1) := by
    rw [ZMod.card, mem_restrictDegree]
    intro m hm i
    have h1 := (reducido_iff _).mp hp (m.mapDomain Subtype.val) (by
      rw [support_rename_of_injective Subtype.val_injective]
      exact Finset.mem_image_of_mem _ hm) i.val
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at h1
    exact h1.trans (by norm_num)
  have hq0 : q = 0 := by
    refine eq_zero_of_eval_eq_zero _ _ q (fun w => ?_) hq
    let v : σ → ZMod 2 := fun n => if hn : n ∈ s then w ⟨n, hn⟩ else 0
    have hv : v ∘ Subtype.val = w := by
      funext i
      simp [v, i.2]
    rw [← hv, ← eval_rename]
    exact h v
  rw [hq0, map_zero]

/-- **I₂ es el núcleo de la evaluación**: p ≡ q (mód I₂) sii p y q tienen
la misma tabla de valores en F₂^σ. -/
theorem sub_mem_I₂_iff (p q : Pol σ) :
    p - q ∈ (I₂ : Ideal (Pol σ)) ↔ ∀ w : σ → ZMod 2, eval w p = eval w q := by
  constructor
  · intro h w
    have := I₂_le_ker w h
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  · intro h
    have h0 : Φ (p - q) = 0 := reducido_eq_zero (reducido_Φ _) fun w => by
      rw [eval_Φ, map_sub, h, sub_self]
    have := Φ_sub_mem (p - q)
    rwa [h0, zero_sub, neg_mem_iff] at this

theorem mk_eq_mk_iff (p q : Pol σ) :
    Ideal.Quotient.mk I₂ p = Ideal.Quotient.mk I₂ q ↔ ∀ w : σ → ZMod 2, eval w p = eval w q := by
  rw [Ideal.Quotient.eq, sub_mem_I₂_iff]

/-- Dos polinomios reducidos con la misma tabla de valores son iguales. -/
theorem reducido_ext {p q : Pol σ} (hp : Reducido p) (hq : Reducido q)
    (h : ∀ w : σ → ZMod 2, eval w p = eval w q) : p = q := by
  rw [← sub_eq_zero]
  exact reducido_eq_zero (reducido_sub hp hq) fun w => by rw [map_sub, h, sub_self]

/-! ## Φ es el representante canónico de F₂[σ]/I₂ -/

theorem mk_Φ (p : Pol σ) : Ideal.Quotient.mk I₂ (Φ p) = Ideal.Quotient.mk I₂ p :=
  Ideal.Quotient.eq.mpr (Φ_sub_mem p)

theorem Φ_eq_iff (p q : Pol σ) : Φ p = Φ q ↔ ∀ w : σ → ZMod 2, eval w p = eval w q :=
  ⟨fun h w => by rw [← eval_Φ, h, eval_Φ],
   fun h => reducido_ext (reducido_Φ p) (reducido_Φ q) fun w => by rw [eval_Φ, eval_Φ, h]⟩

theorem Φ_eq_iff_mk (p q : Pol σ) :
    Φ p = Φ q ↔ Ideal.Quotient.mk I₂ p = Ideal.Quotient.mk I₂ q := by
  rw [Φ_eq_iff, mk_eq_mk_iff]

theorem Φ_of_reducido {p : Pol σ} (hp : Reducido p) : Φ p = p :=
  reducido_ext (reducido_Φ p) hp (fun w => eval_Φ w p)

theorem Φ_Φ (p : Pol σ) : Φ (Φ p) = Φ p := Φ_of_reducido (reducido_Φ p)

/-- Φ p es el único polinomio reducido congruente con p módulo I₂. -/
theorem Φ_unico {p r : Pol σ} (hr : Reducido r) (h : r - p ∈ (I₂ : Ideal (Pol σ))) : r = Φ p :=
  reducido_ext hr (reducido_Φ p) fun w => by rw [eval_Φ]; exact (sub_mem_I₂_iff r p).mp h w

/-- F₂[σ]/I₂ es un anillo de Boole. -/
theorem cociente_booleano (a : Pol σ ⧸ (I₂ : Ideal (Pol σ))) : a * a = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, mk_eq_mk_iff]
  intro w
  rw [map_mul, ← sq, zmod2_pow _ two_ne_zero]

/-- La derivada formal no pasa al cociente: xᵢ² − xᵢ ∈ I₂, pero su derivada
respecto de xᵢ (que es 2xᵢ − 1 = 1) no está en I₂. -/
theorem pderiv_no_pasa_al_cociente (i : σ) :
    (X i ^ 2 - X i : Pol σ) ∈ (I₂ : Ideal (Pol σ)) ∧
      pderiv i (X i ^ 2 - X i : Pol σ) ∉ (I₂ : Ideal (Pol σ)) := by
  refine ⟨X_sq_sub_mem i, fun h => ?_⟩
  have h' := (sub_mem_I₂_iff (pderiv i (X i ^ 2 - X i : Pol σ)) 0).mp (by rwa [sub_zero]) 0
  simp at h'

end DeltaMathlib

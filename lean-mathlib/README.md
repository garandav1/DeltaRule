# DeltaMathlib: fase 3, la regla δ en el lenguaje algebraico de Mathlib

Este proyecto conecta la biblioteca ejecutable `DeltaLean` (carpeta `../lean`) con el álgebra de Mathlib. Formaliza el enunciado algebraico de los artículos, ∂ = Θ ∘ δ ∘ π, en el anillo F₂[σ] = `MvPolynomial σ (ZMod 2)`. En ese enunciado intervienen la derivada formal `pderiv`, que en Mathlib es una `Derivation`, la reducción Φ y el ideal I₂ = ⟨xᵢ² − xᵢ⟩.

- Comprobado con Lean 4.37.0 y Mathlib `v4.37.0`.
- 859 líneas y 95 declaraciones de teorema (incluidos los auxiliares).
- Ningún `sorry`.
- Solo usa los axiomas estándar (`propext`, `Classical.choice`, `Quot.sound`). Lo comprueba `Axiomas.lean`.

## Ficheros

| Fichero | Contenido |
|---|---|
| `DeltaMathlib/Reducido.lean` | Polinomios reducidos, Φ, el ideal I₂ y el cociente F₂[σ]/I₂ |
| `DeltaMathlib/Derivada.lean` | `pderiv` sobre polinomios reducidos: derivada booleana y eliminación de variables |
| `DeltaMathlib/Regla.lean` | La regla δ de la Def. 2 de [Calc09] en F₂[σ] |
| `DeltaMathlib/Puente.lean` | Puente con `DeltaLean`: la π, Φ, ∂ y δ ejecutables son las de Mathlib |
| `DeltaMathlib/Ejemplos.lean` | Los ejemplos de los artículos como igualdades de polinomios |
| `Axiomas.lean` | `#print axioms` de los teoremas principales |

## Teoremas

### El anillo F₂[σ]/I₂ (`Reducido.lean`)

Valen para cualquier tipo de variables σ.

| Teorema | Enunciado |
|---|---|
| `reducido_eq_zero` | un polinomio reducido que se anula en todo F₂^σ es el polinomio 0 |
| `sub_mem_I₂_iff` | p − q ∈ I₂ ⇔ p y q toman los mismos valores en F₂^σ, es decir, I₂ es el núcleo de la evaluación |
| `eval_Φ`, `reducido_Φ`, `Φ_sub_mem` | Φ conserva los valores, da un polinomio reducido y Φ(p) ≡ p (mód I₂) |
| `Φ_unico`, `Φ_eq_iff_mk` | Φ(p) es el único representante reducido de la clase de p |
| `cociente_booleano` | F₂[σ]/I₂ es un anillo de Boole: a² = a |
| `pderiv_no_pasa_al_cociente` | xᵢ² − xᵢ ∈ I₂, pero su derivada (que vale 1) no está en I₂ |

El último teorema explica por qué los artículos aplican Φ antes de derivar: la derivada formal no está bien definida en el cociente.

### La derivada (`Derivada.lean`)

| Teorema | Enunciado | [Calc09] |
|---|---|---|
| `pderiv_reducido` | la derivada de un polinomio reducido es reducida | — |
| `eval_pderiv` | ∂a/∂x (w) = a(w[x:=1]) − a(w[x:=0]) si a es reducido | Prop. 1 |
| `libre_iff` | si a es reducido, son equivalentes: x ∉ var(a), el valor de a no depende de x, y ∂a/∂x = 0 | — |

### La regla δ (`Regla.lean`)

δₓ(a₁, a₂) = Φ(1 + (1 + a₁a₂)(1 + a₁ ∂ₓa₂ + a₂ ∂ₓa₁ + ∂ₓa₁ ∂ₓa₂)), con `pderiv`.

| Teorema | Enunciado | [Calc09] |
|---|---|---|
| `eval_δ` | δₓ(a₁, a₂)(w) = 1 − (1 − a₁a₂)(w[x:=0]) · (1 − a₁a₂)(w[x:=1]) | Def. 2 |
| `δ_eq_one_iff` | w ⊨ δₓ(a₁, a₂) ⇔ ∃t, w[x:=t] ⊨ a₁ y a₂ | **Prop. 2, Cor. 1** |
| `x_no_en_δ` | x ∉ var(δₓ(a₁, a₂)) y ∂ₓ δₓ(a₁, a₂) = 0 | §3 |
| `pderiv_producto` | regla del producto de la derivada booleana: ∂ₓΦ(ab) = Φ(a ∂ₓb + b ∂ₓa + ∂ₓa ∂ₓb), con a, b reducidos | — (nuevo) |
| `leibniz_falla` | la regla de Leibniz no vale: ∂ₓΦ(x·x) = 1, pero x ∂ₓx + x ∂ₓx = 0 | — (nuevo) |
| `δ_producto` | δₓ(a₁, a₂) = Φ(1 + (1 + f)(1 + ∂ₓf)) con f = Φ(a₁a₂), es decir, f ∨ ∂ₓf | — (nuevo) |

### Puente con la biblioteca ejecutable (`Puente.lean`)

`pol` interpreta los polinomios de `DeltaLean` (listas de monomios) en F₂[ℕ], y `polF` es π escrita con las operaciones del anillo.

| Teorema | Enunciado |
|---|---|
| `pol_tr` | la π ejecutable (`tr`) es exactamente π |
| `pol_normP` | **la forma normal ejecutable `normP` calcula Φ** |
| `pol_deriv` | la derivada ejecutable es `pderiv`: Φ(π(∂a/∂x)) = ∂Φ(π a)/∂x |
| `pol_delta`, `pol_deltaDef2` | las dos formas ejecutables de la regla son la regla algebraica δ |
| `polF_deltaF` | **Φ(π(∂ₚ(F, G))) = δₚ(Φ(π F), Φ(π G))**: el enunciado ∂ = Θ ∘ δ ∘ π |
| `polF_deltaF_cociente` | lo mismo en F₂[ℕ]/I₂, con la expresión literal de la Def. 2 |
| `caracterizacion_deltaF` | H ≡ ∂ₚ(F, G) ⇔ Φ(π H) = δₚ(Φ(π F), Φ(π G)) |
| `x_no_en_polF_deltaF` | p no aparece en Φ(π(∂ₚ(F, G))) |

Como Θ y π son inversas módulo equivalencia (`theta_tr` en `DeltaLean`), `caracterizacion_deltaF` dice que ∂ₚ(F, G) es, salvo equivalencia, la fórmula cuyo polinomio reducido es δₚ(π F, π G).

### Ejemplos (`Ejemplos.lean`)

El núcleo de Lean comprueba el cálculo con la forma normal ejecutable.

| Teorema | Igualdad en F₂[x] |
|---|---|
| `calc09_p52` | δ_{x₀}(x₀(1 + x₁), x₀(1 + x₁)) = 1 + x₁ |
| `calc09_p51` | δ_b(π(c → a∨b), π(d → a∧b)) = 1 + d + ad = π(d → a) |
| `cla08_sec6` | δ_La(π(A → ¬La), π(Le∧Mo → La)) = 1 + A·Le·Mo |

## Compilar

Hacen falta Lean 4 (elan), git y conexión a internet. La primera vez se descarga Mathlib ya compilado: unos 1–2 GB de descarga y unos 6 GB en disco.

En Windows basta con hacer doble clic en `instalar_mathlib.bat`. Deja el registro en `instalar_mathlib.log`. A mano, en esta carpeta:

```
lake exe cache get
lake build
lake env lean Axiomas.lean
```

`lake-manifest.json` fija la versión exacta de Mathlib (`v4.37.0`, commit `b19a33db`). La biblioteca `DeltaLean` se toma de la carpeta `../lean`.

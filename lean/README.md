# DeltaLean: verificación formal de la regla de independencia en Lean 4

Formalización en Lean 4 de la regla de independencia (regla δ), basada en derivadas booleanas sobre F₂[x], y de la retracción conservativa de teorías proposicionales.

- Comprobado con Lean 4.37.0, sin Mathlib.
- 1919 líneas (con `Demo.lean`).
- Ningún `sorry`.
- Solo usa los axiomas estándar de Lean (`propext`, `Classical.choice`, `Quot.sound`). Se puede ver con `#print axioms`.

**Referencias**

- [Calc09] G. A. Aranda-Corral, J. Borrego-Díaz, M. M. Fernández-Lebrón. *Conservative Retractions of Propositional Logic Theories by Means of Boolean Derivatives: Theoretical Foundations*. Calculemus 2009, LNAI 5625, pp. 45–58.
- [CLA08] J. A. Alonso-Jiménez et al. *Extending Attribute Exploration by Means of Boolean Derivatives*. CLA 2008, pp. 121–132.
- [Cap19] G. A. Aranda-Corral, J. Borrego-Díaz, J. Galán-Páez. *On Experimental Efficiency for Retraction Operator to Stem Basis*. Trends in Mathematics and Computational Intelligence, SCI 796, pp. 73–79 (2019).

## Ficheros

| Fichero | Contenido |
|---|---|
| `DeltaLean/Basico.lean` | Fórmulas (`Form`), polinomios sobre F₂ como listas de monomios, evaluación, suma y producto |
| `DeltaLean/Traduccion.lean` | π (`tr`) y Θ (`theta`) |
| `DeltaLean/Regla.lean` | Derivada, descomposición de Shannon y regla δ sobre dos fórmulas |
| `DeltaLean/Conjuntos.lean` | ∂ₓ[Γ], eliminación iterada genérica, variables y conmutatividad |
| `DeltaLean/Retraccion.lean` | Retracción conservativa, completitud refutacional, procedimiento de decisión y optimizaciones |
| `DeltaLean/Normal.lean` | Forma normal (ANF) y procedimiento ejecutable certificado |
| `DeltaLean/Ejemplos.lean` | Ejemplos de los artículos, incluidos dos resultados publicados que no son correctos |
| `DeltaLean/Implicaciones.lean` | Fase 4: la regla sobre implicaciones (Lema 1 de [Cap19], corregido), conjuntos, la eliminación optimizada y los hechos |
| `Demo.lean` | Ejecución de los procedimientos con los ejemplos de los artículos |

## Teoremas

### Fase 1: la regla sobre dos fórmulas

| Teorema | Enunciado | [Calc09] |
|---|---|---|
| `tr_correcta`, `theta_correcta` | π y Θ conservan el valor de verdad | §2 |
| `shannon` | a = b + x·c, con b y c sin x | Lema 2 |
| `deriv_booleana` | el valor de ∂π(F)/∂x es F{x/⊤} ⊕ F{x/⊥} | Prop. 1 |
| `deltaDef2_eq` | las dos formas de la regla dan el mismo valor | Def. 2 |
| `delta_exacta` | el valor de ∂ₓ(a₁, a₂) es ∃x (a₁ ∧ a₂) | — |
| `deltaF_correcta` | {F, G} ⊨ ∂ₚ(F, G) | **Prop. 2** |
| `deltaF_exacta` | v ⊨ ∂ₚ(F, G) ⇔ ∃b, v[p:=b] ⊨ {F, G} | **Cor. 1** |
| `deltaF_sin_variable` | p ∉ var(∂ₚ(F, G)) | §3 |

### Fase 2: conjuntos de fórmulas

| Teorema | Enunciado | [Calc09] |
|---|---|---|
| `dSet_exacta` | ⋀∂ₓ[Γ] ≡ ∃x ⋀Γ | paso clave del Teo. 2 |
| `elimCon_exacta` | eliminar xs equivale a ∃xs ⋀Γ, para cualquier paso exacto | — |
| `elimCon_vars` | el resultado no contiene variables eliminadas ni variables nuevas | — |
| `elimCon_orden` | el orden de eliminación da igual | **§6** (conmutatividad) |
| `elimCon_correcta` | todo lo obtenido es consecuencia de Γ | corrección |
| `elimCon_conservativa` | si G no tiene variables eliminadas: Γ ⊨ G ⇔ ∂_Q[Γ] ⊨ G | **Cor. 2** |
| `retraccion_conservativa`, `retraccion_lenguaje` | `retraccion Γ L` es una retracción conservativa [Γ, L] y solo usa variables de L | problema CRP |
| `completitud_refutacional` | Γ insatisfacible ⇔ al eliminar todas sus variables aparece una fórmula falsa (⊥) | **Teo. 2** |
| `refutable_correcto` | `refutable` decide la insatisfacibilidad | — |
| `demostrable_correcto`, `teorema_correcto` | `refutable` decide la consecuencia y la validez | — |

### Las optimizaciones de la versión Haskell v2.1, demostradas correctas

| Teorema | Optimización |
|---|---|
| `dSetOpt_exacto`, `dSetOpt_elimina` | emparejar solo las fórmulas que contienen la variable (Prop. 3.2 y 3.3) |
| `elimCon_orden`, `elimOpt_equivalente` | cualquier orden de eliminación, incluida la heurística |
| `modelo_congr_mem` | quitar repetidos |
| `modelo_filter_validas` | quitar fórmulas válidas (el polinomio 1) |
| `evalP_normP` | la forma normal (ANF: x·x = x, m + m = 0) conserva el valor |
| `dSetN_exacto`, `refutableN_correcto`, `retraccionN_conservativa` | el paso que combina todo lo anterior hereda todos los teoremas |

### Fase 4: implicaciones (Lema 1 de [Cap19])

Una implicación Y₁ → Y₂ es la fórmula ⋀Y₁ → ⋀Y₂.

| Teorema | Enunciado |
|---|---|
| `dc_exacta` | **el Lema 1 corregido es exacto**: ⋀∂ᶜₓ(C₁, C₂) ≡ ∃x (C₁ ∧ C₂) |
| `dc_sin_x` | ∂ᶜₓ(C₁, C₂) no contiene x |
| `dcArticulo_falla`, `dcArticulo_falla_2` | **el Lema 1 publicado no es exacto**: con {q → p∧r} da ⊤, y con {p∧q → r, s → p∧t} pierde s → t |
| `dcArticulo_horn_exacta` | el Lema 1 publicado sí es exacto para implicaciones de Horn (un atributo en el consecuente), que es el caso de [CLA08] |
| `dcSet_exacta`, `elimI_exacta` | lo mismo para conjuntos de implicaciones, eliminando una variable o varias |
| `retraccionI_igual_formulas` | retraer por implicaciones da lo mismo que retraer las fórmulas con ∂ (fases 1 y 2) |
| `pasoOpt_exacto`, `pasoOpt_sin_x`, `retraccionImpOpt_exacta` | la eliminación optimizada de la v2.2 (versión `Opt`: implicaciones sin x, las que tienen x en el consecuente sin x, y los resolventes) es exacta y elimina x |
| `simplificaHechos_correcta` | borrar de las demás implicaciones los atributos de un hecho ∅ → Y es correcto si se conserva el hecho |
| `quitarHechos_falla` | si se descarta el hecho, como hace la V2 del código Scala, no lo es |

El código Scala usa una tercera variante: no es exacta par a par, pero sí para conjuntos, porque también empareja cada implicación consigo misma. Eso se comprueba en las pruebas de la v2.2 en Haskell.

### Ejemplos de los artículos

| Teorema | Resultado |
|---|---|
| `calc09_p51` | ∂_b(c → a∨b, d → a∧b) ≡ d → a |
| `calc09_p51_articulo_incorrecto` | el resultado publicado (¬c ∨ a ∨ ¬d) **no** es equivalente |
| `calc09_p52` | ∂ₓ₁(x₁∧¬x₂, x₁∧¬x₂) ≡ ¬x₂ |
| `cla08_sec6` | ∂_La(A → ¬La, Le∧Mo → La) ≡ ¬(A ∧ Le ∧ Mo) |
| `cla08_sec6_articulo_incorrecto` | el resultado publicado (A → Le∧Mo) **no** es consecuencia de las premisas |

## Ejecución

```
lake env lean Demo.lean
```

`refutableN` y `retraccionN` son ejecutables, y su corrección está demostrada. La demo:

- Refuta el conjunto de [Calc09], p. 52.
- Retrae la ontología Σ de [Calc09], p. 46, eliminando MobileEntity, y comprueba que el resultado implica Mammals → Animal y Animal → ¬Plant pero no Virus → Animal.
- Comprueba con el ejemplo de [CLA08] que el resultado publicado no se sigue.

Todo tarda menos de un segundo.

## Compilar

Hay que instalar Lean 4 con elan (<https://lean-lang.org/install/>). Después, en esta carpeta:

```
lake build
```

## Fase 3: enlace con Mathlib

Está en la carpeta `../lean-mathlib`, que es un proyecto aparte para que esta biblioteca siga sin depender de Mathlib. Formaliza el enunciado algebraico ∂ = Θ∘δ∘π en `MvPolynomial σ (ZMod 2)`, con `pderiv`, Φ y el ideal I₂. Allí también se demuestra que la π, la forma normal `normP`, la derivada y la regla de esta biblioteca son exactamente las de Mathlib.

## Pendiente

- **Fase 5**: rendimiento, por ejemplo con una representación más eficiente de los monomios. El procedimiento ya es ejecutable y certificado, pero no está optimizado para tamaños grandes.

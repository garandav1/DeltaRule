# delta-polinomios v2.2

Lógica proposicional mediante polinomios de Zhegalkin (polinomios sobre F2), regla de independencia (regla δ), **retracción conservativa** de teorías y retracción de **conjuntos de implicaciones y bases de Stem**.

Historia de esta versión:

- **v2.0**: v1.5 (septiembre de 2009) más la simplificación de fórmulas de v1.2.
- **v2.1** añade:
  - las optimizaciones del procedimiento (ver `../_analisis/teoria/TEORIA_VS_CODIGO.md`);
  - el módulo `Retraccion`: retracción conservativa, decisión optimizada y fusión de teorías, según [Calc09].
- **v2.2** añade la traducción a Haskell del retractor de implicaciones escrito en Scala ([github.com/Truji92/Logic](https://github.com/Truji92/Logic), commit `a27aa24`):
  - el módulo `Implicaciones`, con el Lema 1 de [Cap19] corregido, las versiones V1 y V2 de Scala (V2 con la corrección de los hechos) y una versión optimizada;
  - el módulo `FCA`, con contextos, NextClosure y base de Stem, en lugar de `conexp.jar` y `Aleatorio.jar`;
  - el programa `retractor` (traducción de `App.scala`) y el experimento `experimentos` (traducción de `ExperimentalRunner.scala`).

[Calc09] G. A. Aranda-Corral, J. Borrego-Díaz, M. M. Fernández-Lebrón. *Conservative Retractions of Propositional Logic Theories by Means of Boolean Derivatives: Theoretical Foundations*. Calculemus 2009, LNAI 5625, pp. 45–58.

[Cap19] G. A. Aranda-Corral, J. Borrego-Díaz, J. Galán-Páez. *On Experimental Efficiency for Retraction Operator to Stem Basis*. Trends in Mathematics and Computational Intelligence, SCI 796, pp. 73–79 (2019).

## Módulos

| Módulo | Contenido |
|---|---|
| `Logica` | Sintaxis y semántica de `FProp` (v1.5, sin cambios) |
| `Polinomios` | Polinomios canónicos, `tr`, `theta`, `deriv`, `delta`, `deltap`, `deltap'`, `deltaRefutable`… (v1.5 con los cambios de v2.1 indicados abajo) |
| `Simplificacion` | `simplificaPF`, `deltaS` (v2.0) |
| `Retraccion` | `retraccion`, `eliminar`, `refutable`, `demostrable`, `teorema`, `demostrableLocal`, `fusionables`, `fusionJerarquica` (v2.1) |
| `Implicaciones` | **nuevo (v2.2)**: implicaciones, regla `deltaC` (Lema 1 corregido), `eliminarAtributos` en las versiones `V1`, `V2` y `Opt`, `retraccionImp`, lectura del formato `a,b=>c` y salida en formato Otter |
| `FCA` | **nuevo (v2.2)**: contextos formales, `cierreC`, `siguienteCierre` (NextClosure), `baseStem`, `pseudoIntensiones`, `contextoAleatorio` |

### Cambios en `Polinomios` (v2.1)

- **`suma` y `producto` en tiempo lineal.**
  - La suma es la diferencia simétrica de las listas ordenadas, por mezcla.
  - El producto forma todos los productos de monomios, los ordena y cancela los repetidos un número par de veces.
  - Las versiones de v1.5 se conservan como `sumaV15` y `productoV15`, y hay propiedades que comprueban que dan lo mismo.
- **`delta` usa `deltap'`**, la forma de la regla con coeficientes b y c: 3 productos en vez de 5, y el mismo polinomio.
- Se añaden las propiedades del producto de [CLAI 2009]: asociativo, neutro e idempotente.
- Se corrige `prop_delta_1`, que solo comprobaba la variable `"p"`.

`deltaRefutable` y `derivadas` se mantienen tal como los describe el artículo, como implementación de referencia.

### Correcciones en `Polinomios` (v2.2)

Dos fallos heredados de v1.5 hacían que la batería fallara de vez en cuando, más o menos una de cada 40 ejecuciones:

- **`deriv` no siempre devolvía un polinomio canónico.** Al quitar x, los monomios podían quedar desordenados. Por ejemplo, gr·q + gr·op·p da [gr, gr·op·p], que no está ordenado. Ahora se ordena el resultado. Esto no afectaba a la regla δ ni a la retracción, porque `deltap'` solo usa `deriv` dentro de un producto, y el producto ordena.
- **`prop_deriv_prod` comprobaba la regla de Leibniz**, ∂(pq) = ∂p·q + p·∂q, que es **falsa** para la derivada booleana: con p = q = x da 1 = 0. La regla correcta es ∂(pq) = ∂p·q + p·∂q + ∂p·∂q. El fallo solo aparecía cuando p y q contenían la variable, que con variables aleatorias es raro. Ahora la propiedad usa la regla correcta y se comprueba con todas las variables de p y q. El contraejemplo de Leibniz queda como ejemplo fijo.

## Retracción conservativa

`retraccion t l` es [T, L′]: una teoría en el lenguaje `l` cuyas consecuencias en `l` son exactamente las de `t` (Cor. 2 de [Calc09]). `eliminar qs t` hace lo complementario: elimina las variables `qs` (es ∂_Q[T]). En los dos casos el resultado es lógicamente equivalente a ∃Q (⋀T).

```
*Retraccion> let [vi,an,me,ma,pl] = map Atom ["Virus","Animal","MobileEntity","Mammals","Plant"]
*Retraccion> eliminar ["MobileEntity"] [vi --> an \/ me, ma --> an /\ me, an --> no pl]
[((Animal /\ Mammals) <--> Mammals),no (Animal /\ Plant)]
     -- es decir {Mammals --> Animal, Animal --> no Plant}, como en [Calc09], p. 46
*Retraccion> retraccion [c --> a \/ b, d --> a /\ b] ["a","c","d"]
[((a /\ d) <--> d)]                 -- d --> a
*Retraccion> retraccion [p, no p, q] ["q"]
[F]                                 -- teoría inconsistente
*Retraccion> retraccion [p --> q, q --> r] []
[]                                  -- sin consecuencias en el lenguaje vacío (equivale a T)
```

Las fórmulas del resultado salen simplificadas con `simplificaPF`, pero la simplificación es solo sintáctica. Con teorías grandes, las fórmulas pueden ser largas aunque el resultado sea correcto. Si necesitas trabajar con polinomios, `retraccionP` y `eliminarP` hacen lo mismo sin pasar a fórmulas.

### Optimizaciones (todas justificadas en [Calc09])

1. Todo el proceso trabaja con polinomios (π∘Θ = id).
2. Los polinomios se guardan en un conjunto. Como F ≡ G ⇔ π(F) = π(G), las fórmulas equivalentes se cuentan una sola vez. Se descartan los 1 y se para en cuanto aparece el 0.
3. Al eliminar x, solo se emparejan los polinomios que contienen x (Prop. 3.2 y 3.3).
4. Se elimina primero la variable que aparece en menos polinomios. Se puede elegir el orden porque las ∂ₚ conmutan.
5. Se usan `deltap'` y la aritmética lineal.

## Implicaciones y bases de Stem (v2.2)

Una implicación Y₁ → Y₂ es la fórmula ⋀Y₁ → ⋀Y₂. Se escribe `["a","b"] |-> ["c"]` o, en los ficheros, `a,b=>c`, como en la versión Scala.

### El Lema 1 de [Cap19]

El lema da una regla ∂ᶜₓ(C₁, C₂) sobre implicaciones. **Tal como está publicado no es correcto** cuando un consecuente tiene varios atributos:

- con {q → p ∧ r}, el caso «p en los dos consecuentes» da ⊤, pero lo correcto es q → r;
- con {p ∧ q → r, s → p ∧ t}, se pierde s → t.

Es correcto para implicaciones de Horn (un atributo en el consecuente), que es el caso de CLA 2008. `deltaC` es la versión corregida y equivale exactamente a ∃x (C₁ ∧ C₂). `deltaArticulo` es la publicada y `deltaScala` es la del código Scala. La de Scala no es exacta par a par, pero sí lo es para el conjunto, porque también empareja cada implicación consigo misma. Las tres están demostradas en Lean (fase 4, `../lean/DeltaLean/Implicaciones.lean`).

### Versiones de la eliminación

| Versión | Qué es |
|---|---|
| `V1` | `removeVarV1` de Scala: todos los pares |
| `V2` | `removeVar` de Scala, con la corrección de los hechos ∅ → Y (el original los pierde) |
| `V2SinCorregir` | `removeVar` de Scala tal cual, para reproducir el fallo |
| `Opt` | Nueva: implicaciones sin x, las que tienen x en el consecuente (sin x) y los resolventes. Después se propagan los hechos, se juntan las implicaciones con el mismo antecedente y se quitan las que se deducen de otra |

`retraccionImp g l` retrae a un sublenguaje con `Opt`, eliminando primero el atributo que da menos resolventes.

```
*Implicaciones> eliminarAtributos V2 ["p"] [[] |-> ["q"], ["q","s"] |-> ["p"], ["p"] |-> ["r"]]
[( => q),(s => r)]
*Implicaciones> eliminarAtributos V2SinCorregir ["p"] [[] |-> ["q"], ["q","s"] |-> ["p"], ["p"] |-> ["r"]]
[(s => r)]                          -- pierde el hecho => q
```

### Bases de Stem y retracción

`baseStem k` calcula la base de Duquenne–Guigues con el algoritmo de Ganter. Las pruebas comprueban tres cosas:

- la base es válida y completa;
- sus antecedentes son exactamente las pseudo-intensiones;
- con el ejemplo de los seres vivos de Ganter–Wille da 10 implicaciones y 19 conceptos.

La propiedad que motiva [Cap19] también está comprobada: **la retracción de la base de Stem de K a L′ tiene por modelos exactamente las intensiones del contexto K|L′**.

### Programas

```
retractor FICHERO -v A,B [-t] [-o] [-T] [--version1 | --original | --opt]   # elimina A, B en ese orden
retractor FICHERO -l A,B [-o] [-T]                                         # retrae al lenguaje {A, B}
experimentos [TAMAÑO [SEMILLA [LIMITE_S]]]                                  # como ExperimentalRunner
```

### Experimento (16 objetos × 16 atributos, semilla 1, límite de 30 s por versión)

Para cada densidad se calcula la base de Stem de un contexto aleatorio y se eliminan los 16 atributos uno a uno. Los resultados completos están en `resultados/`.

| Densidad | Base | V1: pasos / ms | V2: pasos / ms | **Opt: ms** | Tamaño máx. V2 | **Tamaño máx. Opt** | Stem(K\|L′) máx. |
|---|---|---|---|---|---|---|---|
| 0,1 | 37 | 16 / 9 725 | 16 / 6 234 | **1,9** | 1 626 | **35** | 35 |
| 0,2 | 52 | 16 / 14 186 | 16 / 9 629 | **3,5** | 1 882 | **50** | 43 |
| 0,3 | 80 | 3 / >30 000 | 3 / >30 000 | **22,8** | ≥12 262 | **118** | 68 |
| 0,4 | 104 | 4 / >30 000 | 4 / >30 000 | **24,6** | ≥6 279 | **123** | 89 |
| 0,5 | 127 | 5 / >30 000 | 16 / 21 042 | **73,7** | 4 614 | **216** | 103 |
| 0,6 | 113 | 16 / 29 418 | 16 / 13 725 | **74,5** | 2 898 | **188** | 98 |
| 0,7 | 120 | 16 / 26 845 | 16 / 13 235 | **19,3** | 2 761 | **130** | 89 |
| 0,8 | 70 | 16 / 145 | 16 / 58 | **2,1** | 133 | **60** | 48 |
| 0,9 | 9 | 16 / 0 | 16 / 0 | **0,1** | 8 | **7** | 7 |

«Pasos» es cuántas de las 16 eliminaciones terminan antes de agotar los 30 s. Los tamaños cuentan implicaciones no triviales. La última columna es el tamaño de la base de Stem del contexto restringido, es decir, la base mínima equivalente al resultado.

- En las densidades en que V1 y V2 terminan, `Opt` es entre 30 y 5.000 veces más rápida.
- En las densidades 0,3 y 0,4 solo termina `Opt`.
- Su resultado se queda cerca de la base mínima, mientras que V1 y V2 llegan a miles de implicaciones.

## Compilar, probar y medir

```
cabal build
cabal test --test-show-details=direct     # 200 casos por propiedad
cabal test --test-options=2000            # más casos
cabal bench rendimiento --benchmark-options=10   # límite de 10 s por instancia
cabal bench experimentos                  # experimento de [Cap19] (unos minutos)
cabal run retractor -- FICHERO -v A,B     # programa de línea de órdenes
cabal repl delta-polinomios               # :m + Logica Polinomios Simplificacion Retraccion Implicaciones FCA
```

Sin Hackage: `runhaskell Setup.hs configure --enable-tests --enable-benchmarks --user`, luego `build`, `test` y `bench`.

## Pruebas

La batería (`test/Propiedades.hs`) tiene dos partes, y termina con error si algo falla:

- **21 ejemplos fijos.** Incluyen los de [Calc09] (pp. 46, 51 y 52) y el de CLA 2008 (sección 6) con su resultado corregido. Los 9 nuevos de v2.2 son los contraejemplos del Lema 1, el fallo de los hechos de la V2 de Scala, la lectura del formato de ficheros, la base de Stem de los seres vivos y el contraejemplo de la regla de Leibniz.
- **61 propiedades QuickCheck.** Las 13 nuevas de v2.2 comprueban:
  - que `deltaC` es exacta;
  - que la regla de Scala es exacta para conjuntos;
  - que la regla publicada es exacta para implicaciones de Horn;
  - que V1, V2 y Opt son exactas (≡ ∃Q) y coinciden entre sí y con la retracción por polinomios de v2.1;
  - que la base de Stem es válida y completa, y que sus antecedentes son las pseudo-intensiones;
  - que la retracción de la base de Stem coincide con el contexto restringido.

  Las de v2.1 son:
  - la retracción usa solo el lenguaje pedido, es correcta y es exacta (≡ ∃Q ⋀T);
  - coincide con la saturación de v1.5;
  - `refutable` coincide con `esInconsistente` y con `deltaRefutable`;
  - `demostrable`, `teorema` y el principio de localización;
  - el Teorema 3 y la Definición 3 (fusión jerárquica);
  - la equivalencia de la nueva aritmética con la de v1.5.

Se comprobó que las pruebas detectan errores introducidos a propósito:

- al quitar la optimización 3 fallan 10 comprobaciones;
- al estropear la suma fallan 29;
- al volver al caso «⊤» del Lema 1 y quitar una parte de `Opt` fallan 6.

Verificado con GHC 9.4.7 y QuickCheck 2.14.3: todo correcto con 300 y con 5000 casos por propiedad, y en 100 ejecuciones seguidas de la batería con 300 casos. También compila y pasa las pruebas con GHC 9.10.3 y QuickCheck 2.19.

### Rendimiento (`cabal bench`, límite de 10 s por instancia)

| 3-CNF | `deltaRefutable` (v1.5) | `refutable` (v2.1) |
|---|---|---|
| n=5, m=21 (20 inst.) | 0,16 s | 0,005 s |
| n=8, m=34 (10 inst.) | 8 de 10 no terminan | 0,02 s |
| n=12, m=51 (10 inst.) | 10 de 10 no terminan | 0,39 s |

Retraer una 3-CNF de 16 variables y 40 cláusulas a 8 variables lleva entre 0,01 y 0,08 s.

## Pendiente

- Construir un modelo a partir de la prueba del Teorema 2, para obtener un SAT que devuelva un testigo.
- Simplificación más fuerte de las fórmulas resultantes (sección 5 del artículo).
- Representar los monomios y los conjuntos de atributos como conjuntos de bits.
- Hacer mínimo el resultado de `Opt` (por ejemplo, calculando su base canónica).

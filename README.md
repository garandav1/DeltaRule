# DeltaRule

Formal verification in Lean 4 of the independence rule (δ-rule) based on Boolean derivatives over F₂[x], and of conservative retraction of propositional theories and of implicational bases, together with the Haskell library that implements and tests the calculus.

Companion code for the manuscript *Verifying and repairing an algebraic calculus for conservative retraction in Lean 4, with an application to implicational bases* (G. A. Aranda-Corral, J. A. Alonso-Jiménez, J. Borrego-Díaz, M. M. Fernández-Lebrón; submitted to JLAMP).

| Folder | Content | Build / run |
|---|---|---|
| `lean/` | **DeltaLean**: executable calculus, exactness, conservative retraction, refutational completeness, verified optimisations, corrected implicational rule and Davis–Putnam step. Lean core only. | `cd lean && lake build` |
| `lean-mathlib/` | **DeltaMathlib**: F₂[x]/I₂, reduced polynomials, Boolean derivative and product rule, bridge to the executable library. | `cd lean-mathlib && lake exe cache get && lake build` |
| `haskell/` | **delta-polinomios v2.2**: Zhegalkin polynomials, δ-rule, conservative retraction, implicational rule (corrected Lemma 1, Scala versions V1/V2 and the optimised step Opt), formal contexts, NextClosure and Stem basis; QuickCheck properties; experiments of the paper. | `cd haskell && cabal test` |

## Lean

Both developments use Lean `v4.37.0` (see `lean-toolchain`); DeltaMathlib uses Mathlib commit `b19a33db`. No `sorry`; theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (see `AxiomasFase4.lean`, `Axiomas.lean`). Each folder has its own README (in Spanish) with the list of theorems.

## Haskell

`cabal test` runs the QuickCheck properties and fixed examples (tested with GHC 9.4.7 + QuickCheck 2.14 and GHC 9.10.3 + QuickCheck 2.19). The folder also contains:

- `bench/ExpAleatorio.hs`, `bench/ExpReales.hs`: the experiments of Section 7 of the paper (random 16×16 contexts with seeds 1–10, and real contexts); build with
  `ghc -O2 -isrc -outputdir build -o build/expaleatorio bench/ExpAleatorio.hs` (likewise for `ExpReales`). See `resultados/LEEME_experimentos_v3.md`.
- `datos/`: formal contexts derived from the Orange 3.38.1 data sets `zoo`, `lenses`, `titanic` and `heart_disease` (nominal scaling; `convertir_orange.py`).
- `resultados/`: raw results (CSV) used for the tables of the paper.
- `src/Canonica.hs`, `bench/ExpCanonica.hs`, `resultados/concepts/`: canonical (Stem) basis from any implicational basis, and the experiments of the companion CONCEPTS paper (projecting Stem bases without the context).
- `app/Retractor.hs`: command-line retractor (translation of the Scala `App.scala`).

The Haskell README is in Spanish.

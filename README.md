# DeltaRule

Formal verification in Lean 4 of the independence rule (δ-rule) based on Boolean derivatives over F₂[x], and of conservative retraction of propositional theories and of implicational bases.

Companion code for the manuscript *Verifying and repairing an algebraic calculus for conservative retraction in Lean 4, with an application to implicational bases* (G. A. Aranda-Corral, submitted to JLAMP).

| Folder | Content | Build |
|---|---|---|
| `lean/` | **DeltaLean**: executable calculus, exactness, conservative retraction, refutational completeness, verified optimisations, corrected implicational rule and Davis–Putnam step. Lean core only. | `cd lean && lake build` |
| `lean-mathlib/` | **DeltaMathlib**: F₂[x]/I₂, reduced polynomials, Boolean derivative and product rule, bridge to the executable library. | `cd lean-mathlib && lake exe cache get && lake build` |

Both use Lean `v4.37.0` (see `lean-toolchain`). No `sorry`; theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (see `AxiomasFase4.lean`, `Axiomas.lean`). Each folder has its own README (in Spanish) with the list of theorems.

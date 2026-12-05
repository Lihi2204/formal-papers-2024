/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17922.Circle.Forms
public import Papers.arxiv_2406_17922.Circle.Partition
public import Papers.arxiv_2406_17922.Circle.Action

/-!
# Induced $L_\infty$ Action of Circle Diffeomorphisms on Cochains

Umbrella module for Section 4 (`Circle`, Eqs. (52)–(78)) of Andrey Losev, Dmitrii Sheptunov,
and Xin Geng, *On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922`).

## Submodules

* `Papers.arxiv_2406_17922.Circle.Forms` (Eqs. (52)–(55)): smooth `2π`-periodic `ℂ`-valued
  differential forms (`CircleForm0`, `CircleForm1`, `CircleForms`), exterior derivative `circleD`,
  complexified vector fields `CircleVectorField`, Witt generators `wittGen` with bracket
  `lie_wittGen`, interior product `circleInterior`, Cartan Lie derivative `circleLieDeriv`
  satisfying Cartan's magic formula `circleLieDeriv_eq_cartan`, `[d, L_V] = 0`, and representation
  homomorphism `circleLieDerivHom`.
* `Papers.arxiv_2406_17922.Circle.Partition` (Eqs. (57)–(67), Eq. (71)): simplicial partitions
  `CirclePartition n`, periodic primitives `alpha`/`beta` (`extDeriv_alpha`), explicit `C^∞`
  partition witness `CirclePartition.smoothBump n` (for all `n ≥ 1`), trigonometric witness
  `CirclePartition.trigTwo`, cyclic cochains `Cochains n`, homotopy retraction (`projZ`, `inclZ`,
  `homotopy`), and `TauCeti.LinearSpecialContraction` (`circleContraction`).
* `Papers.arxiv_2406_17922.Circle.Action` (Eqs. (72)–(78)): explicit induced action components
  (`pairBeta_extDeriv_alpha`, `pairAlpha_lieDeriv_alpha`, `pairBeta_lieDeriv_beta`,
  `homotopy_lieDeriv_beta`, `lieDeriv_homotopy_lieDeriv_beta`), single-field quadratic component
  `pairAlpha_lieDeriv_homotopy_lieDeriv_beta` and cochain sector `inducedActionFunctional_eq`,
  antisymmetrized `2`-ary bracket `transferredBracket2_beta_coeff` recovering Eq. (77) verbatim
  under Grassmann-odd coordinates, transferred `DifferentialGraded.IsLInfinityModule` hierarchy
  (`transferredBracket1`, `transferredBracket2`, `transferredBrackets`,
  `isLInfinityModule_transferredBrackets`, `transferredBrackets_eq_zero_of_two_le`), and concrete
  `smoothBump 3` / `trigTwo` witnesses.

## Source correspondence

Corresponds to Section 4 (`Circle`, Eqs. (52)–(78)) of `arXiv:2406.17922`.

## Formalization Notes

None.
-/

@[expose] public section

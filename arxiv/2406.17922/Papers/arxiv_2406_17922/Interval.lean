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

public import Papers.arxiv_2406_17922.Interval.Forms
public import Papers.arxiv_2406_17922.Interval.Partition
public import Papers.arxiv_2406_17922.Interval.Action

/-!
# Induced $L_\infty$-Action on Cochains of the Unit Interval

Umbrella module for Section 3 (`Interval`, Eqs. (21)–(51)) of Andrey Losev, Dmitrii Sheptunov,
and Xin Geng, *On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922`).

## Submodules

* `Papers.arxiv_2406_17922.Interval.Forms` (Eqs. (21)–(24)): smooth differential `0`- and
  `1`-forms (`IntervalForm0`, `IntervalForm1`, `IntervalForms`), exterior derivative `intervalD`,
  polynomial vector fields (`IntervalVectorField`, `basisVF`, `wittStructConst`), Witt bracket
  `lie_basisVF`, `sl₂(ℝ)` subalgebra (`sl2Subalgebra`), and Cartan Lie derivative `lieDerivRep`.
* `Papers.arxiv_2406_17922.Interval.Partition` (Eqs. (26)–(43)): cellular cochains `Cochains n`,
  simplicial partitions `IntervalPartition n`, dual forms `alpha`/`beta`, duality pairings,
  uniform-grid Lagrange witness `IntervalPartition.lagrange`, homotopy retraction (`projZ`,
  `inclZ`, `homotopy`), and `TauCeti.LinearSpecialContraction` (`intervalContraction`).
* `Papers.arxiv_2406_17922.Interval.Action` (Eqs. (43)–(51)): explicit matrix elements
  (`pairBeta_d_alpha`, `pairAlpha_lieDeriv_alpha`, `pairBeta_lieDeriv_beta`), single-field
  quadratic component `pairAlpha_lieDeriv_homotopy_lieDeriv_beta` and full single-field pairing
  `inducedActionMatter_eq`, antisymmetrized `2`-ary bracket `transferredBracket2_beta_coeff`
  recovering Eq. (50) verbatim under Grassmann-odd coordinates, explicit
  `DifferentialGraded.IsLInfinityModule` homotopy transfer (`isLInfinityModule_transferredBrackets`,
  `transferredBrackets_eq_zero_of_two_le`), and concrete `lagrange 2` witnesses.

## Source correspondence

Corresponds to Section 3 (`Interval`, Eqs. (21)–(51)) of `arXiv:2406.17922`.

## Formalization Notes

None.
-/

@[expose] public section

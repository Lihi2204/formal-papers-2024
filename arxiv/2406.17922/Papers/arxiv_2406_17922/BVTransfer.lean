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

public import Papers.arxiv_2406_17922.BVTransfer.Examples
public import Papers.arxiv_2406_17922.BVTransfer.MasterEquation

/-!
# BV Formalism, $L_\infty$-Module Structure, BV Integral, and Homotopy Transfer

Umbrella module for Section 2 (§2.1–§2.5, Eqs. (1)–(20)) of Andrey Losev, Dmitrii Sheptunov, and
Xin Geng, *On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922v1`):

* `Papers.arxiv_2406_17922.BVTransfer.MasterEquation` (§§2.1–2.4, Eqs. (1)–(19)): semidirect
  $L \oplus M$ Lie and $L_\infty$ extensions, Batalin–Vilkovisky Classical Master Equation
  characterizations for $S_L$, $S_M$, $S_{L_\infty}$, and $S_{M_\infty}$, semiclassical Lagrangian
  extremum evaluation, subcomplex decomposition $M = M_Z \oplus M_A$ with acyclic $M_A$, Grassmann
  factorial cancellation, and BV homotopy transfer (`isClassicalMasterEquation_inducedBVAction`).
* `Papers.arxiv_2406_17922.BVTransfer.Examples` (§2.5, Eq. (20)): Lie-homomorphism bracket
  pullback (`isLInfinityModule_pullbackBrackets`) and concrete finite-dimensional BV Master Equation
  instantiations with nonvanishing higher brackets on $[0, 1]$ ($\mathfrak{sl}_2(\mathbb{R})$),
  $S^1$ ($\mathfrak{sl}_2(\mathbb{C})$), and $[0, 1]^2$ ($\mathfrak{sl}_3(\mathbb{R})$).

## Source correspondence

Corresponds to Section 2 (`L74–270`, Eqs. (1)–(20)) of `arXiv:2406.17922v1`.

## Formalization Notes

None.
-/

public section

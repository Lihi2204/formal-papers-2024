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

public import Papers.arxiv_2406_17922.Square.Action
public import Papers.arxiv_2406_17922.Square.Forms
public import Papers.arxiv_2406_17922.Square.Transfer
public import Papers.arxiv_2406_17922.Square.Whitney

/-!
# Induced $L_\infty$ Action of Diffeomorphisms on Whitney Cochains of the Square

Umbrella module for Section 5 (*Square*) of Andrey Losev, Dmitrii Sheptunov, and Xin Geng,
*On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922`,
`L-infinity_action.tex`, Eqs. (79)–(122)).

* `Papers.arxiv_2406_17922.Square.Forms`: smooth differential forms `SquareForm0`,
  `SquareForm1`, `SquareForm2`, `SquareForms` on $\mathbb{R}^2$ (restricted to $[0, 1]^2$),
  exterior derivatives `d0`, `d1`, `squareD`, planar vector fields `SquareVectorField`, Cartan
  calculus `interior1`, `interior2`, `lieDeriv0`, `lieDeriv1`, `lieDeriv2`, `lieDerivSquare`,
  monomial basis `monomialVecX`, `monomialVecY`, and projective $\mathfrak{sl}_3(\mathbb{R})$
  embedding `projectiveSl3Hom`.
* `Papers.arxiv_2406_17922.Square.Whitney`: triangulation chains `squareVertex`, `evalAlpha`,
  `evalBeta`, `evalGamma`, Whitney forms `alphaForm`, `betaForm`, `gammaForm`, projector `projZ`,
  inclusion `inclZ`, auxiliary operator `homotopyI1`, `homotopyI2`, homotopy `squareHomotopy`,
  and `squareContraction : TauCeti.LinearSpecialContraction squareD squareCochainD` via Stokes
  and Fubini.
* `Papers.arxiv_2406_17922.Square.Action`: explicit induced action pairings (Eqs. (112)–(122)),
  polarized bilinear $(V, W)$ and single-field repaired formulas for
  $\langle \alpha^i, \mathcal{L}_V h \mathcal{L}_W \beta_j \rangle$ (Eq. (119)) and
  $\xi(V, W) := \mathcal{L}_V h \mathcal{L}_W \gamma$ (Eq. (120)), disambiguated cubic formula
  (Eq. (121)), `inducedActionMatter_eq` (Eq. (122)), and nonzero cubic witness
  `cubicWitnessField`.
* `Papers.arxiv_2406_17922.Square.Transfer`: full `DifferentialGraded.IsLInfinityModule`
  homotopy transfer (`lieDerivSquareHom`, `transferredBrackets`,
  `isLInfinityModule_transferredBrackets`, `transferredBrackets_eq_zero_of_three_le`), polarized
  `2`-ary bracket links (`transferredBrackets_one_betaForm`, `transferredBrackets_one_gammaForm`),
  and nonzero `3`-ary alternating witness `cubic_transferredBracket_two_nonvanishing_witness`.

## Source correspondence

* `L-infinity_action.tex`, `\section{Square}`, Eqs. (79)–(122).

## Formalization Notes

* Equations (119)–(120) in the source contain sign/component/limit discrepancies in
  $\mathcal{L}_{v_c} I(\nu_c^x\, dy - \nu_c^y\, dx)$ (including the Grassmann-odd diagonal term
  upon antisymmetrizing $(V, W) - (W, V)$) and omit a factor of $2$ on
  $\mathrm{div}(v_c)(\nu_c^x\, dy - \nu_c^y\, dx)$ inside $\frac{1}{2}(\cdots)$ in $\xi$; exact
  polarized and single-field identities are proved in
  `lieDeriv0_homotopyI1_interior2_gammaForm_two`, `lieDeriv0_homotopyI1_interior2_gammaForm`,
  `evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two`,
  `evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit`, `xiFormTwo_eq`, and
  `xiForm_eq`. Equation (121) reuses the free index $i$ for the inner summation, disambiguated in
  `evalAlpha_cubic_gammaForm`.
-/

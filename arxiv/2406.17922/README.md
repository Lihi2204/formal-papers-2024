# On Induced $L_\infty$ Action of Diffeomorphisms on Cochains (`arXiv:2406.17922v1`)

Lean 4 formalization of every section, construction, formula, and proof of `arXiv:2406.17922v1`.

## Formalization Notes

The notes below record two statement discrepancies in Section 5 (*Square*) of:

> Andrey Losev, Dmitrii Sheptunov, and Xin Geng, *On induced L-infinity action of diffeomorphisms on Cochains*, `arXiv:2406.17922v1` (https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723, licensed under CC BY 4.0; see `Papers/arxiv_2406_17922/README.md` for full source attribution).

All line numbers below refer to `L-infinity_action.tex` (`arXiv:2406.17922v1`). Both discrepancies remain non-zero under the paper's Grassmann-odd BV ghost coordinates $c^a \in L[1]$ ($v_c = \sum_a c^a v_a$). Machine-checked Grassmann-odd and single-field counterexamples, together with the amended identities, are formalized in `Papers.arxiv_2406_17922.Errata` (`Papers/arxiv_2406_17922/Errata.lean`), building on `Papers.arxiv_2406_17922.Square.Action` and `Papers.arxiv_2406_17922.Square.Transfer`.

---

### 1. Quadratic Edge-to-Vertex Pairing $\langle \alpha^i, \mathcal{L}_{v_c} h \mathcal{L}_{v_c} \beta_j \rangle$ (`L-infinity_action.tex:613–621`)

#### Printed formula

In Section 5 (`L-infinity_action.tex:613–621`), expanding $\langle \alpha^i, \mathcal{L}_{v_c} h \mathcal{L}_{v_c} \beta_j \rangle$ decomposes $h(\iota_{v_c} d\beta_j) = h(\nu_c^x\, dy - \nu_c^y\, dx) = I(\nu_c^x\, dy - \nu_c^y\, dx) - \sum_k \bigl(\int_{\beta^k} (\nu_c^x\, dy - \nu_c^y\, dx)\bigr) I(\beta_k)$ and writes the middle contribution $\langle \alpha^i, \mathcal{L}_{v_c} I(\nu_c^x\, dy - \nu_c^y\, dx) \rangle$ (`L618–619`) as

$$
\frac{1}{2} \Big\langle \alpha^i,\, \nu_c^x(x, y)\,\nu_c^x(x, 0) - \nu_c^x \int_0^y \frac{\partial \nu_c^y}{\partial x}(x, \tilde{y})\, d\tilde{y} \Big\rangle
+ \frac{1}{2} \Big\langle \alpha^i,\, -\nu_c^y(x, y)\,\nu_c^y(0, y) + \nu_c^y \int_0^y \frac{\partial \nu_c^x}{\partial x}(\tilde{x}, y)\, d\tilde{x} \Big\rangle.
$$

#### Exact derivation

For a $1$-form $f = f_x\, dx + f_y\, dy$, the rectangle-boundary operator $I$ (`L559–560`) is

$$
I(f)(x, y) = \frac{1}{2} \left( \int_0^x f_x(\tilde{x}, 0)\, d\tilde{x} + \int_0^y f_y(x, \tilde{y})\, d\tilde{y} + \int_0^y f_y(0, \tilde{y})\, d\tilde{y} + \int_0^x f_x(\tilde{x}, y)\, d\tilde{x} \right),
$$

with partial derivatives (`Square.fderiv_homotopyI1_one_zero` and `Square.fderiv_homotopyI1_zero_one`, matching `L587–588`):

$$
\frac{\partial I(f)}{\partial x}(x, y) = \frac{1}{2} \left( f_x(x, 0) + f_x(x, y) + \int_0^y \frac{\partial f_y}{\partial x}(x, \tilde{y})\, d\tilde{y} \right), \qquad
\frac{\partial I(f)}{\partial y}(x, y) = \frac{1}{2} \left( f_y(x, y) + f_y(0, y) + \int_0^x \frac{\partial f_x}{\partial y}(\tilde{x}, y)\, d\tilde{x} \right).
$$

Substituting $f = \iota_W \gamma = \nu_W^x\, dy - \nu_W^y\, dx$ (so $f_x = -\nu_W^y$ and $f_y = \nu_W^x$) and applying an outer vector field $V = \nu_V^x \partial_x + \nu_V^y \partial_y$ gives

$$
\bigl(\mathcal{L}_V I(\iota_W \gamma)\bigr)(x, y)
= \frac{1}{2}\,\nu_V^x(x, y) \left( -\nu_W^y(x, 0) - \nu_W^y(x, y) + \int_0^y \frac{\partial \nu_W^x}{\partial x}(x, \tilde{y})\, d\tilde{y} \right)
+ \frac{1}{2}\,\nu_V^y(x, y) \left( \nu_W^x(x, y) + \nu_W^x(0, y) - \int_0^x \frac{\partial \nu_W^y}{\partial y}(\tilde{x}, y)\, d\tilde{x} \right).
$$

Compared with this identity:

1. In `L618–619`, the boundary evaluations use $\nu_c^x(x, 0)$ and $-\nu_c^y(0, y)$ instead of $-\nu_c^y(x, 0)$ and $+\nu_c^x(0, y)$, the integral integrands swap $-\partial_x \nu_c^y$ with $+\partial_x \nu_c^x$ and $+\partial_x \nu_c^x$ with $-\partial_y \nu_c^y$, and the second integral uses upper limit $y$ instead of $x$.
2. For a single commuting vector field $V = W$, the diagonal terms $-\frac{1}{2}\nu_V^x \nu_V^y + \frac{1}{2}\nu_V^y \nu_V^x$ cancel, but for Grassmann-odd coordinates $v_c = c^0 V + c^1 W$ ($c^0, c^1 \in L[1]$), antisymmetrizing $(V, W) - (W, V)$ retains the non-vanishing diagonal contribution $-(\nu_V^x(x, y)\,\nu_W^y(x, y) - \nu_W^x(x, y)\,\nu_V^y(x, y))$.

#### Counterexamples and amended theorems in Lean

* **Grassmann-odd counterexample** (`Papers.arxiv_2406_17922.Errata.square_quadBeta_grassmann_counterexample`): for $V = \partial_x$ (`Square.monomialVecX 0 0`) and $W = y\,\partial_x$ (`Square.monomialVecX 0 1`) at vertex $\alpha^2 = (1, 1)$ (`i = 2`) and edge $\beta_0 = (1 - y)\, dx$ (`j = 0`):
  - The true antisymmetrized middle term vanishes ($0$), whereas `printedSquareMiddleTwo V W (1, 1) - printedSquareMiddleTwo W V (1, 1) = -1 / 2`.
  - On the full $2$-ary homotopy-transferred bracket, `(Square.transferredBrackets 1 ![V, W] (0, Pi.single 0 1, 0)).1 2 = 0`, whereas `printedSquareQuadBetaTwo V W 2 0 - printedSquareQuadBetaTwo W V 2 0 = -1 / 2` (difference $1 / 2 \neq 0$).
  - Inside `DifferentialGraded.BVAlgebra ℝ (Fin 0) (Fin 2)` with odd generators $c^0 = \mathrm{bvOddField}\; 0$ and $c^1 = \mathrm{bvOddField}\; 1$ ($v_c = c^0 V + c^1 W$), the true Grassmann quadratic element ($0$) and the printed Grassmann quadratic element ($-\frac{1}{2}\, c^0 c^1$) differ by $\frac{1}{2}\, c^0 c^1 \neq 0$.
* **Single-field counterexample** (`Papers.arxiv_2406_17922.Errata.square_quadBeta_singleField_counterexample`): for $V = \partial_x$ at $(i, j) = (1, 0)$ ($\alpha^1 = (1, 0)$), $\langle \alpha^1, \mathcal{L}_{\partial_x} h \mathcal{L}_{\partial_x} \beta_0 \rangle = 0$ whereas `printedSquareQuadBeta V 1 0 = 1 / 2`.
* **Amended identities**:
  - Polarized bilinear form: `Papers.arxiv_2406_17922.Square.lieDeriv0_homotopyI1_interior2_gammaForm_two`, `Papers.arxiv_2406_17922.Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two`, and `Papers.arxiv_2406_17922.Errata.square_quadBeta_two_repaired`.
  - Antisymmetrized $2$-ary bracket form: `Papers.arxiv_2406_17922.Square.lieDeriv0_homotopyI1_interior2_gammaForm_antisymm` and `Papers.arxiv_2406_17922.Errata.square_quadBeta_antisymm_repaired`.
  - Single-field specialization: `Papers.arxiv_2406_17922.Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit` and `Papers.arxiv_2406_17922.Errata.square_quadBeta_singleField_repaired`.

---

### 2. Intermediate $1$-Form $\xi := \mathcal{L}_{v_c} h \mathcal{L}_{v_c} \gamma$ (`L-infinity_action.tex:624–631`)

#### Printed formula

In Section 5 (`L-infinity_action.tex:624–631`), the intermediate $1$-form $\xi := \mathcal{L}_{v_c} h \mathcal{L}_{v_c} \gamma = \mathcal{L}_{v_c} h(\mathrm{div}(v_c)\, dx\, dy)$ is written (`L627–629`) as

$$
\begin{aligned}
\frac{1}{2} \Bigg(
& d \Big( \nu_c^y \big(\nu_c^x(x, y) - \nu_c^x(0, y) + \int_0^x \frac{\partial \nu_c^y}{\partial y}\, d\tilde{x}\big)
- \nu_c^x \big(\nu_c^y(x, y) - \nu_c^y(x, 0) + \int_0^y \frac{\partial \nu_c^x}{\partial x}\, d\tilde{y}\big) \Big) \\
& + \mathrm{div}(v_c)\,\bigl(\nu_c^x\, dy - \nu_c^y\, dx\bigr)
- \Big(\int_{[0, 1]^2} \mathrm{div}(v_c)\, dx\, dy\Big) \Big( d\bigl(v_c(\beta_1 + \beta_2)\bigr) + 2(\nu_c^x\, dy - \nu_c^y\, dx) \Big)
\Bigg).
\end{aligned}
$$

#### Exact derivation

For outer vector field $V$ and inner vector field $W$, $h(\mathcal{L}_W \gamma) = I(\mathrm{div}(W)\,\gamma) - \frac{1}{2}\langle \gamma^*, \mathcal{L}_W \gamma \rangle (\beta_1 + \beta_2)$ (`Square.squareHomotopy2_eq`). Applying Cartan's formula $\mathcal{L}_V = d\iota_V + \iota_V d$ to $I(\mathrm{div}(W)\,\gamma)$:

* $d\bigl(\iota_V I(\mathrm{div}(W)\,\gamma)\bigr)$ contributes the $\frac{1}{2}\, d(\cdots)$ potential term from the $\frac{1}{2}$ prefactor in $I$ (`L554`).
* Because $d(I(e)) = e$ (`L578`, `Square.d1_homotopyI2`) cancels the $\frac{1}{2}$ prefactor of $I$, $\iota_V d\bigl(I(\mathrm{div}(W)\,\gamma)\bigr) = \iota_V(\mathrm{div}(W)\,\gamma) = \mathrm{div}(W)\,(\nu_V^x\, dy - \nu_V^y\, dx)$ has overall coefficient $1$ — hence coefficient **$2$**, not $1$, when factored inside $\frac{1}{2}(\cdots)$.
* In addition, in $\mathcal{L}_{v_c} h \mathcal{L}_{v_c} \gamma = \sum_{a,b} c^a c^b\, \mathcal{L}_{v_a} h \mathcal{L}_{v_b} \gamma$, the outer ghost coordinate sits on the left and the inner divergence coordinate sits on the right; writing $\mathrm{div}(v_c)$ and $\int_{[0,1]^2} \mathrm{div}(v_c)\, dx\, dy$ to the left of $v_c$ in `L628–629` reverses the odd factor order in those two terms (`c^a c^b = -c^b c^a` for $a \neq b$).

#### Counterexamples and amended theorems in Lean

* **Grassmann-odd counterexample** (`Papers.arxiv_2406_17922.Errata.square_xiForm_grassmann_counterexample`): for $V = \partial_x$ (`Square.monomialVecX 0 0`) and $W = x^2\,\partial_x$ (`Square.monomialVecX 2 0`) integrated along edge $\beta^1 = [(1, 0), (1, 1)]$:
  - The true antisymmetrized $2$-ary transferred bracket component `(Square.transferredBrackets 1 ![V, W] (0, 0, 1)).2.1 1` and `Square.evalBeta 1 (Square.xiFormTwo V W - Square.xiFormTwo W V)` evaluate to $\frac{1}{2}(-2 + 4 - 1) = \frac{1}{2}$.
  - Keeping operator factor order $(V, W)$ while using the printed coefficient $1$ on $\mathrm{div}(W)\,\iota_V \gamma$ inside $\frac{1}{2}(\cdots)$ (`printedXiFormTwo`) gives `Square.evalBeta 1 (printedXiFormTwo V W - printedXiFormTwo W V)` $= \frac{1}{2}(-2 + 2 - 1) = -\frac{1}{2} \neq \frac{1}{2}$.
  - Expanding `L627–629` in literal left-to-right Grassmann factor order (`printedXiFormLiteralTwo`) gives `Square.evalBeta 1 (printedXiFormLiteralTwo V W - printedXiFormLiteralTwo W V)` $= \frac{1}{2}(-2 - 2 + 1) = -\frac{3}{2}$, distinct from both $\frac{1}{2}$ and $-\frac{1}{2}$.
  - Inside `DifferentialGraded.BVAlgebra ℝ (Fin 0) (Fin 2)` with odd generators $c^0, c^1$, the resulting elements $\frac{1}{2}\, c^0 c^1$, $-\frac{1}{2}\, c^0 c^1$, and $-\frac{3}{2}\, c^0 c^1$ are pairwise distinct.
* **Single-field counterexample** (`Papers.arxiv_2406_17922.Errata.square_xiForm_singleField_counterexample`): for $V = x^2\,\partial_x$ along $\beta^1$, $\langle \beta^1, \xi \rangle = \frac{1}{2}$ whereas `Square.evalBeta 1 (printedXiForm V) = -1 / 2`.
* **Amended identities**:
  - Polarized bilinear form and exact difference: `Papers.arxiv_2406_17922.Square.xiFormTwo_eq`, `Papers.arxiv_2406_17922.Errata.square_xiFormTwo_diff`, and `Papers.arxiv_2406_17922.Errata.square_xiFormTwo_repaired`.
  - Single-field specialization and exact difference: `Papers.arxiv_2406_17922.Square.xiForm_eq`, `Papers.arxiv_2406_17922.Errata.square_xiForm_diff`, and `Papers.arxiv_2406_17922.Errata.square_xiForm_repaired`.

## Source & Attribution

- **Title**: *On induced L-infinity action of diffeomorphisms on Cochains*
- **Author(s)**: Andrey Losev, Dmitrii Sheptunov, Xin Geng
- **Copyright**: Copyright © 2024 Andrey Losev, Dmitrii Sheptunov, Xin Geng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17922 (`arXiv:2406.17922v1`); DOI: https://doi.org/10.1016/j.geomphys.2025.105723; *Journal of Geometry and Physics*, Volume 221, 2026, 105723, ISSN 0393-0440.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given a Lie algebra $L$ of vector fields acting via the Cartan Lie derivative $\mathcal{L}_v = d\iota_v + \iota_v d$ on the de Rham complex $(\Omega^\bullet(X), d)$ of differential forms on a manifold $X$, decomposing $\Omega^\bullet(X) = \Omega_Z \oplus \Omega_A$ into dual triangulation forms $\Omega_Z$ (with $d\Omega_Z \subseteq \Omega_Z$) and zero-chain-integral forms $\Omega_A$ equipped with a special contracting homotopy $h$ ($dh + hd = \mathrm{Proj}_{\Omega_A}$, $h^2 = 0$, $h|_{\Omega_Z} = 0$) induces a higher $L_\infty$-module structure $(T_p)_{p \ge 0}$ on cellular cochains by semiclassical Batalin–Vilkovisky saddle-point elimination (homotopy transfer):

$$
S^{\mathrm{ind}} = \langle w_Z^*, Q w_Z \rangle + \frac{1}{2} f_{ab}^d c^a c^b c_d^* + \sum_{k = 1}^{\infty} c^{a_1} \cdots c^{a_k} \langle w_Z^*, \pi T_{a_1} h \cdots h T_{a_k} \iota w_Z \rangle.
$$

In dimension $1$ ($X = [0, 1]$ and $X = S^1$), the induced $L_\infty$-module brackets truncate after the binary operation $T_2$ ($T_p = 0$ for all $p + 1 \ge 3$), whereas in dimension $2$ ($X = [0, 1]^2$) the cubic operation $T_3$ is nonvanishing even on the $8$-dimensional projective subalgebra $\mathfrak{sl}_3(\mathbb{R}) \hookrightarrow \mathrm{Vect}([0, 1]^2)$, and all $4$-ary and higher brackets vanish ($T_p = 0$ for all $p + 1 \ge 4$).

## Module Map

All declarations reside in `namespace Papers.arxiv_2406_17922` (exported via `Papers/arxiv_2406_17922.lean`) and build on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.lieDerivForm`, `TauCeti.extDeriv`, `TauCeti.LinearSpecialContraction`, `DifferentialGraded.BVAlgebra`, `DifferentialGraded.bvBracket`, `DifferentialGraded.IsClassicalMasterEquation`, `DifferentialGraded.IsLInfinityModule`, `DifferentialGraded.homotopyTransferBracket`, and `LieAlgebra.SpecialLinear.sl`):

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_17922/BVTransfer/{MasterEquation,Examples}.lean` (`BVTransfer.lean`) | Section 2 (§2.1–§2.5, Eqs. (1)–(20)) | `semidirectBracket_leibniz_iff`, `semidirectBracket_jacobi_iff`, `semidirectLInf_iff_isLInfinityModule`, `isClassicalMasterEquation_iff_parity_sum`, `bvInducedEffectiveAction_eq_extremum`, `cme_actionLieUnscaled_iff`, `cme_actionLieModule_iff`, `cme_actionLInfinity_iff`, `cme_actionLInfinityModule_iff`, `isCompl_subcomplexZ_subcomplexA`, `subcomplexA_acyclic`, `homotopy_conditions`, `bvModT_homotopyTransferBracket_eq_tree_sum`, `isClassicalMasterEquation_inducedBVAction`, and concrete finite-dimensional BV Master Equation theorems `isClassicalMasterEquation_intervalSl2BVAction`, `isClassicalMasterEquation_circleSl2BVAction`, `isClassicalMasterEquation_squareSl3BVAction` with nonvanishing higher-bracket witnesses `intervalSl2_bracket_one_ne_zero`, `circleSl2_brackets_ne_zero`, `squareSl3_cubic_bracket_ne_zero`. |
| `Papers/arxiv_2406_17922/Interval/{Forms,Partition,Action}.lean` (`Interval.lean`) | Section 3 (*Interval*, Eqs. (21)–(51)) | Smooth forms `IntervalForms`, exterior derivative `intervalD`, polynomial vector fields `IntervalVectorField` (`lie_basisVF`, `sl2Subalgebra`, `lieDerivRep`), simplicial partitions `IntervalPartition` with uniform-grid witness `IntervalPartition.lagrange`, special contraction `intervalContraction`, explicit matrix elements and antisymmetrized `2`-ary bracket `transferredBracket2_beta_coeff` (Eq. (50)), `isLInfinityModule_transferredBrackets`, `transferredBrackets_eq_zero_of_two_le`, and `lagrange2_transferredBracket_one_nonvanishing_witness`. |
| `Papers/arxiv_2406_17922/Circle/{Forms,Partition,Action}.lean` (`Circle.lean`) | Section 4 (*Circle*, Eqs. (52)–(78)) | Smooth $2\pi$-periodic $\mathbb{C}$-valued forms `CircleForms`, complexified vector fields `CircleVectorField` and Witt generators `wittGen` (`lie_wittGen`), Cartan magic formula `circleLieDeriv_eq_cartan`, periodic partitions `CirclePartition` with $C^\infty$ bump witness `CirclePartition.smoothBump` (for all $n \ge 1$) and `CirclePartition.trigTwo`, special contraction `circleContraction`, `transferredBracket2_beta_coeff` (Eq. (77)), `isLInfinityModule_transferredBrackets`, `transferredBrackets_eq_zero_of_two_le`, and `trigTwo_t1_t2_nonzero_witness`. |
| `Papers/arxiv_2406_17922/Square/{Forms,Whitney,Action,Transfer}.lean` (`Square.lean`) | Section 5 (*Square*, Eqs. (79)–(122)) | Smooth forms `SquareForms`, Cartan calculus and projective $\mathfrak{sl}_3(\mathbb{R})$ embedding `projectiveSl3Hom`, Whitney forms `alphaForm`/`betaForm`/`gammaForm`, rectangle-boundary operator `homotopyI1`/`homotopyI2` and Stokes/Fubini special contraction `squareContraction`, repaired polarized and single-field quadratic formulas (`evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two`, `xiFormTwo_eq`), disambiguated cubic formula `evalAlpha_cubic_gammaForm`, `isLInfinityModule_transferredBrackets`, `transferredBrackets_eq_zero_of_three_le`, and `cubic_transferredBracket_two_nonvanishing_witness`. |
| `Papers/arxiv_2406_17922/Errata.lean` | Section 5 (`L613–631`) | Machine-checked Grassmann-odd BV (`BVAlgebra ℝ (Fin 0) (Fin 2)`) and single-field counterexamples `square_quadBeta_grassmann_counterexample`, `square_quadBeta_singleField_counterexample`, `square_xiForm_grassmann_counterexample`, `square_xiForm_singleField_counterexample`, and amended theorems (see `## Formalization Notes`). |

## Formalization Notes & Notation Conventions

* **Section 5 intermediate display discrepancies (`## Formalization Notes`)**: Two component/factor discrepancies in the expanded Section 5 intermediate displays (`L-infinity_action.tex:613–621` and `L-infinity_action.tex:624–631`) remain nonzero under Grassmann-odd ghost coordinates $c^a \in L[1]$. Full derivations, Grassmann-odd BV counterexamples, and amended statements are documented in `## Formalization Notes` and verified in `Papers/arxiv_2406_17922/Errata.lean`.
* **Grassmann-odd vanishing of $(\nu_c^i)^2$ in Sections 3 and 4 (`L370–383`, `L492–501`)**: Because $v_c = \sum_k c^k v_k$ carries Grassmann-odd ghost coordinates $c^k \in L[1]$, $(\nu_c(t_i))^2 = 0$ identically, so the quadratic Interval and Circle formulas hold verbatim on the antisymmetrized $2$-ary homotopy-transfer brackets (`Interval.IntervalPartition.transferredBracket2_beta_coeff` and `Circle.transferredBracket2_beta_coeff`). In `L635`, the inner summation index shadowing the outer vertex index $i$ is written with bound index $k$ in `Square.evalAlpha_cubic_gammaForm`.

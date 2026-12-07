# Blowing-Up Solutions to Competitive Critical Systems in Dimension 3 (`arXiv:2411.07951`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Minor Source Discrepancies and Mathematical Notes (`arXiv:2411.07951v2`)

While formalizing Antonio J. Fernández, María Medina, and Angela Pistoia, *Blowing-up solutions to
competitive critical systems in dimension 3* (`arXiv:2411.07951v2`, `FMP-2025-09-17.tex`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), we noted three minor local
discrepancies in intermediate formulas and indexing conventions. None of these affects the validity
of the main results (**Theorem 1.1**, **Theorem 2.1**, and **Theorem 3.1**). Each item below
records both the counterexample to the literal unadjusted formula (proved in
`Papers/arxiv_2411_07951/Errata.lean`) and the amended formulation used in the formalization.

---

### 1. Kelvin Non-Invariance of $Z_{k,t}$ in Eq. (2.22) (`FMP-2025-09-17.tex`, L787–797)

### Source Statement
After defining the Kelvin-invariant symmetry space $X_k \subset \dot{H}^1(\mathbb{R}^3)$
(Eq. (2.11), L697–699) and the dilation kernel sum
$Z_{k,t} = \sum_{j=1}^k Z^{(0)}_{t\delta_\beta, \xi_{t,j}}$ (Eq. (2.21), L783–785), Eq. (2.22)
(L787–789) writes
$$\mathcal{K}_{k,t} := X_k \cap \operatorname{span}\{Z_{k,t}\}, \qquad
\mathcal{K}_{k,t}^\perp := \{\psi \in X_k : \langle \psi, Z_{k,t} \rangle = 0\},$$
and L794–797 states $X_k = \mathcal{K}_{k,t} \oplus \mathcal{K}_{k,t}^\perp$, while L1365 and
L1643 treat $Z_{k,t}$ itself as the multiplier direction in $X_k$ (projecting residuals in
Eq. (2.31), L917, and Eq. (2.39), L1145).

### Issue
Although each bubble $U_{t\delta_\beta, \xi_{t,j}}$ is fixed by the Kelvin transform
$K[u](x) = |x|^{-1} u(x / |x|^2)$ when $(t\delta_\beta)^2 + |\xi_{t,j}|^2 = 1$, its $\delta$-derivative
$Z^{(0)}_{t\delta_\beta, \xi_{t,j}}$ is **not** fixed by $K$: for every $x \ne 0$,
$$K[Z^{(0)}_{\delta,\xi}](x) - Z^{(0)}_{\delta,\xi}(x)
  = \frac{3^{1/4} \delta^{5/2} (1 - |x|^2)}{(\delta^2 + |x - \xi|^2)^{3/2}}.$$
Inside the ball $|x| < 1/2$, every summand over $j = 1, \dots, k$ is strictly positive, so
$K[Z_{k,t}] \ne Z_{k,t}$ and therefore $Z_{k,t} \notin X_k$. Consequently
$X_k \cap \operatorname{span}\{Z_{k,t}\} = \{0\}$ literally, so
$\mathcal{K}_{k,t} \ne (\mathcal{K}_{k,t}^\perp)^\perp \cap X_k$ and the direct-sum
decomposition $X_k = \mathcal{K}_{k,t} \oplus \mathcal{K}_{k,t}^\perp$ fails unless
$\mathcal{K}_{k,t}$ is replaced by $\operatorname{span}\{P_{X_k}(Z_{k,t})\}$.

- **Counterexample in Lean**: `Papers.arxiv_2411_07951.errata_E_Kk_Zkt_notMem_Xk` (`Errata.lean`)
  proves `ZktD1p0 k t β ∉ Xk k` for all $k \ge 1$, $t > 0$, $\beta < -\sqrt{2}$, and
  $t \delta_\beta \le 1$.

### Formalization
For every $\psi \in X_k$, $\langle \psi, Z_{k,t} \rangle = \langle \psi, P_{X_k}(Z_{k,t}) \rangle$
where $P_{X_k} : \dot{H}^1(\mathbb{R}^3) \to X_k$ is orthogonal projection onto $X_k$. Hence the
orthogonal complement of $\mathcal{K}_{k,t}^\perp$ inside $X_k$ is spanned by
$$P_{X_k}(Z_{k,t}) = \tfrac{1}{2}(Z_{k,t} + K[Z_{k,t}]) \in X_k,$$
which satisfies $\|Z_{k,t} - P_{X_k}(Z_{k,t})\|_{\dot{H}^1} = O(\delta_\beta)$ and
$\|P_{X_k}(Z_{k,t})\|_{\dot{H}^1}^2 = k \frac{15\sqrt{3}\pi^2}{64} + O(\delta_\beta) > 0$.
Replacing the Lagrange multiplier direction in $X_k$ by `c • (Xk k).starProjection (ZktD1p0 k t β)`
(`starProjection_Xk_ZktD1p0_eq` in `SymmetryAndProjections.lean`) preserves $\mathcal{K}_{k,t}^\perp$,
all coercive estimates, and both finite-dimensional reductions (`prop_nonlinear`, `thm_mainResult2eq`,
`prop_nonlinear3`, and `tildeCProj_eq_cSol_mul_norm_sq`).

---

### 2. Component Index Convention in Theorem 1.1 (`FMP-2025-09-17.tex`, L515 vs Eq. (1.7))

### Source Statement
In **Theorem 1.1**, Eq. (1.7) (L509–512) specifies the
coupling matrix $(\beta_{ij})_{1 \le i,j \le m}$ by
$$\beta_{ii} = \beta_{mm} = 1, \qquad
\beta_{ij} = \alpha \ \ (i \ne j,\ i,j \in \{1,\dots,m-1\}), \qquad
\beta_{im} = \beta_{mi} = \beta \ \ (i \in \{1,\dots,m-1\}),$$
placing the distinguished competitive coupling $\beta$ in row/column $m$. Consistently throughout
the body of the paper (L593, L1443, and Remark 3.2(i) at L1476), the single radial bubble sits in
the $m$-th component ($u_m = U + \varphi_\beta$) and the $m - 1$ rotated $k$-polygons sit in
components $1, \dots, m - 1$. However, display L515 in the introduction writes the components in
the shifted order $u_1 = U + \varphi_\beta$ and $u_i = v_\beta \circ \mathscr{R}_{i-2,k}$ for
$i = 2, \dots, m$.

### Issue
For $m \ge 3$ and $\alpha \ne \beta$, placing $u_1 = u$ in index $1$ while keeping $\beta_{im} =
\beta_{mi} = \beta$ breaks the cyclic permutation symmetry among the $m - 1$ polygon components:
testing the weak equations for $u_2 = v$ and $u_m = v \circ \mathscr{R}_{m-2,k}$ and subtracting
after changing variables by $\mathscr{R}_{m-2,k}$ forces
$$(\alpha - \beta)\left(\int_{\mathbb{R}^3} u^3 v^3 \, dx + \sum_{r \notin \{0, m-2\}}
\int_{\mathbb{R}^3} v^3 (v \circ \mathscr{R}_{r,k})^3 \, dx\right) = 0,$$
hence $\int_{\mathbb{R}^3} u^3 v^3 \, dx = 0$, which is impossible whenever $u > 0$ a.e. (since
$v \ge 0$, $v \ne 0$) and impossible on any $O(\delta_\beta(1 + |\beta|))$ Lyapunov–Schmidt ball
around $(U, V)$ (where $\int U^3 V^3 \sim 3 \mathtt{c}_2 (t\delta_\beta)^{3/2}|\log \delta_\beta| > 0$).

- **Counterexamples in Lean**:
  - `Papers.arxiv_2411_07951.errata_T_mainResultIntro_strictPos_impossible` (`Errata.lean`)
  - `Papers.arxiv_2411_07951.errata_T_mainResultIntro_lsBall_impossible` (`Errata.lean`)

### Formalization
In `ReductionM3.lean` we prove both:
- `Papers.arxiv_2411_07951.thm_mainResultIntro`, using the paper body's canonical vector
  `uVec m k u v` ($u_i = v \circ \mathscr{R}_{i,k}$ for $0 \le i < m - 1$, $u_{m-1} = u$) solving
  `IsWeakSysM (couplingMatrix m α β)`, and
- `Papers.arxiv_2411_07951.thm_mainResultIntro_reindexed`, using display L515's vector
  `uVecIntro m k u v` ($u_0 = u$, $u_i = v \circ \mathscr{R}_{i-1,k}$ for $1 \le i < m$) solving
  the correspondingly reindexed system `IsWeakSysM (couplingMatrixIntro m α β)` ($\beta_{1j} =
  \beta_{j1} = \beta$).

---

### 3. Remainder Order in Proposition 3.7 (`FMP-2025-09-17.tex`, L1657 vs L1732)

### Source Statement
In **Proposition 3.7** (L1650–1660), the expansion of the direct reduction
functional $\tilde{\mathtt{c}}(t)$ is written at L1655–1657 as
$$\tilde{\mathtt{c}}(t) = -\tilde{\mathtt{c}}_1 t \delta_\beta
  - \tilde{\mathtt{c}}_2 \beta (t\delta_\beta)^{3/2} |\log \delta_\beta| + \theta_{3,\beta}(t),
  \qquad |\theta_{3,\beta}(t)| \le C \delta_\beta^2 (1 + |\beta|)^2.$$

### Issue
Since $\delta_\beta^{1/2}|\log \delta_\beta| = -1/\beta$, the stated bound equals
$\delta_\beta^2(1 + |\beta|)^2 \asymp \delta_\beta / |\log \delta_\beta|^2$. In the proof of
Proposition 3.7 itself (L1720–1732), the integral $I_2 = \beta \int_{\mathbb{R}^3} U^3 V^2 Z_{k,t}$
naturally produces $|\log(t\delta_\beta)| = |\log \delta_\beta| - \log t$ plus $O(|\beta|\delta_\beta^{3/2})$
constants, which L1732 accurately records as
$$I_2 = \tilde{\mathtt{c}}_2 \beta (t\delta_\beta)^{3/2}|\log \delta_\beta|
  + O(|\beta|\delta_\beta^{3/2}).$$
However, $|\beta|\delta_\beta^{3/2} = \delta_\beta / |\log \delta_\beta|$, which is larger than
$\delta_\beta / |\log \delta_\beta|^2$ by a factor of $|\log \delta_\beta| \to +\infty$. Indeed,
because $I_1$ and $\int_{\mathbb{R}^3} U^3 V^2 Z_{k,t}$ depend on $(t, \beta)$ solely through the
product $\varepsilon = t \delta_\beta$, comparing $(t = 2, \beta_1)$ and $(t = 1, \beta_2)$ with
$\delta_{\beta_2} = 2\delta_{\beta_1}$ isolates the exact non-vanishing term
$(\tilde{\mathtt{c}}_2 2^{3/2} \log 2)\,\delta_{\beta_1} / |\log \delta_{\beta_1}|$.

- **Counterexample in Lean**: `Papers.arxiv_2411_07951.errata_P_reduction3_remainder`
  (`Errata.lean`) refutes $|\theta_{3,\beta}(t)| \le C \delta_\beta^2 (1 + |\beta|)^2$ on
  $t \in [1, 2]$ at $m = 3, k = 2, \alpha = 0$.

### Formalization
In `Papers.arxiv_2411_07951.prop_reduction3` (`ReductionM3.lean`), we prove the sharp remainder
bound matching L1732:
$$|\theta_{3,\beta}(t)| \le C \frac{\delta_\beta}{|\log \delta_\beta|} \qquad \forall t \in [a, b].$$
Since the leading terms of $\tilde{\mathtt{c}}(t)$ are of order $\delta_\beta$ while
$\delta_\beta / |\log \delta_\beta| = o(\delta_\beta)$ as $\beta \to -\infty$, the intermediate
value argument in the proof of **Theorem 3.1** (`thm_mainResultmgeq3`, L1744–1758) goes through
verbatim with $t_\beta \to t^*(k)$.

## Source & Attribution

- **Title**: *Blowing-up solutions to competitive critical systems in dimension 3*
- **Author(s)**: Antonio J. Fernández, María Medina, Angela Pistoia
- **Copyright**: Copyright © 2025 Antonio J. Fernández, María Medina, Angela Pistoia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07951 (`arXiv:2411.07951v2`, source file `FMP-2025-09-17.tex`); DOI: https://doi.org/10.4171/rmi/1597; *Revista Matemática Iberoamericana*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes in Lean 4 the entire paper of Fernández, Medina, and Pistoia on
multi-bubble blowing-up solutions to weakly coupled critical Yamabe systems in $\mathbb{R}^3$:

$$-\Delta u_i = \sum_{j=1}^m \beta_{ij} u_i^2 u_j^3, \qquad u_i \ge 0 \text{ in } \mathbb{R}^3, \qquad i = 1, \dots, m,$$

for arbitrary system size $m \ge 2$, polygon order $k \ge 2$, arbitrary intra-polygon coupling
$\alpha \in \mathbb{R}$, and large competitive coupling $\beta \to -\infty$. Every theorem,
proposition, lemma, definition, and mathematical remark in `FMP-2025-09-17.tex`
is proved on canonical homogeneous Sobolev spaces (`TauCeti.D1p0`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms or
megatheorems.

## Reusable `PaperLib` Foundations Added

Four general homogeneous Sobolev / Yamabe modules (with paired 1:1 `.tex` expositions in
`PaperLib`) were contributed to `PaperLib`:

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.Analysis.Sobolev.KelvinTransform` | Pointwise Kelvin transform and dual Kelvin transform on $\mathbb{R}^n$ ($n \ge 3$), $L^{2^*}$ / $L^{(2^*)'}$ isometries, and involutive linear isometry `Sobolev.kelvinD1p0Equiv` on $\dot{H}^1(\mathbb{R}^n)$ |
| `PaperLib.Analysis.Sobolev.RieszInverse` | Riesz inverse Laplacian $(- \Delta)^{-1} : L^{(2^*)'}(\mathbb{R}^n) \toL[\mathbb{R}] \dot{H}^1(\mathbb{R}^n)$ via Lax–Milgram duality, equivariance under orthogonal transformations and Kelvin inversion, and compact Rellich–Kondrachov composition on bounded domains |
| `PaperLib.Analysis.Sobolev.SharpStability.TalentiTangentModes` | $\dot{H}^1(\mathbb{R}^n)$ membership and weak linearized Yamabe equations $-\Delta Z = (2^* - 1) U^{2^* - 2} Z$ for the $n + 1$ Talenti dilation and translation modes |
| `PaperLib.Analysis.Sobolev.SharpStability.LinearizedKernel` | Nondegeneracy of the critical Yamabe linearization: every weak solution to $-\Delta v = (2^* - 1) U^{2^* - 2} v$ in $\dot{H}^1(\mathbb{R}^n)$ is a linear combination of the $n + 1$ Talenti tangent modes |

## TeX-to-Lean Correspondence (`namespace Papers.arxiv_2411_07951`)

### Core Carriers & Definitions

| TeX Reference (`FMP-2025-09-17.tex`) | Mathematical Object | Lean Declaration (`Papers.arxiv_2411_07951.*`) | Module |
|:--- |:--- |:--- |:--- |
| Eq. (1.1), Section 3 system (L437–439, L1416–1417) | Weak $\dot{H}^1(\mathbb{R}^3)$ solution of $m$-component critical system | `IsWeakSysM`, `isWeakSysM_def` | `Defs.lean` |
| Eq. (1.7) (L509–512) | Competitive/cooperative coupling matrix $(\beta_{ij})$ | `couplingMatrix`, `couplingMatrix_def` | `Defs.lean` |
| Eqs. (1.2), (2.3), (2.4) (L449–451, L659–665) | Standard and $(\delta,\xi)$-rescaled Talenti bubbles $U, U_{\delta,\xi}$ | `U`, `U_D1p0`, `bubble`, `bubbleD1p0` | `Bubbles.lean` |
| Eqs. (1.6), (1.11), Section 3 rotations (L493–498, L571–573, L1421–1423) | Planar rotations $\mathscr{R}_\theta$, reflections, and fractional polygon rotations $\mathscr{R}_{r,k}$ | `rotMatrix`, `rot`, `reflX2`, `reflX3`, `rotPoly`, `rotPolyOp` | `PolygonAnsatz.lean`, `GeneralSystem.lean` |
| Eqs. (2.1), (2.2) (L604–611, L639–646) | Weak $\dot{H}^1(\mathbb{R}^3)$ solution of 2-component system | `IsWeakSys2`, `isWeakSys2_def`, `IsWeakSys2PosPart` | `Defs.lean` |
| Eq. (2.6) (L672–674) | Unique concentration scale $\delta_\beta \in (0, e^{-2})$ solving $\delta^{1/2}|\log \delta| = -1/\beta$ | `deltaBeta`, `existsUnique_deltaBeta`, `sqrt_deltaBeta_mul_abs_log` | `PolygonAnsatz.lean` |
| Eqs. (2.7), (2.21) (L676–678, L783–785) | Polygon centers $\xi_{t,j}$, multi-bubble ansatz $V$, and dilation kernel mode $Z_{k,t}$ | `xi`, `Utj`, `UtjD1p0`, `V`, `VD1p0`, `Z0`, `Ztrans`, `Z0tj`, `Zkt`, `ZktD1p0` | `Bubbles.lean`, `PolygonAnsatz.lean` |
| Eqs. (2.11), (2.22) (L697–699, L787–789) | Symmetry subspaces $X_k, \tilde{X}_k$ and reduced subspace $\mathcal{K}_{k,t}^\perp \subset X_k$ | `Xk`, `tildeXk`, `KktPerp`, `starProjection_Xk_ZktD1p0_eq` | `Defs.lean`, `SymmetryAndProjections.lean` |
| Eq. (2.24) (L814–816) | Voronoi angular sector $\Omega_1$ and Premoselli–Vétois rate functions $f_1, f_2$ | `Omega1`, `f1`, `f2` | `VoronoiSector.lean` |
| Eqs. (2.15)–(2.17) (L737–766) | $m = 2$ error terms, linearized operators $L_1^*, L_2^*$, and nonlinearities $N_1^*, N_2^*$ | `E1`, `E2`, `E1Star`, `E2Star`, `L1StarDotH1`, `L2StarDotH1`, `N1Star`, `N2Star` | `ErrorEstimates.lean`, `LinearOperators.lean`, `CouplingEstimates.lean` |
| Section 2.4 reduced energy, Remark 2.9 (L1230–1236, L1347–1349) | Variational energy $J_\beta$, constants $\mathtt{c}_1, \mathtt{c}_2, \tilde{\mathtt{c}}_1, \tilde{\mathtt{c}}_2$, and optimal scale $t^*(k)$ | `Jbeta`, `Fbeta`, `gProfile`, `c1Const`, `c2Const`, `tildeC1Const`, `tildeC2Const`, `tStar` | `AnsatzIntegrals.lean`, `EnergyExpansion.lean` |
| Section 3 nonlocal system, Remark 3.2 (L1425–1487) | Nonlocal 2-component reduction for $m \ge 3$ and $m$-vector reconstruction | `IsWeakNonlocalSys`, `IsWeakNonlocalSysPosPart`, `uVec`, `uVecIntro`, `couplingMatrixIntro` | `Defs.lean`, `GeneralSystem.lean`, `ReductionM3.lean` |
| Section 3 nonlocal operators and projection (L1514–1648) | $m \ge 3$ nonlocal error/coupling operators and multiplier functional $\tilde{\mathtt{c}}(t)$ | `tildeE1Star`, `tildeE2Star`, `tildeN1Star`, `tildeN2Star`, `tildeCProj` | `NonlocalLinear.lean`, `NonlocalNonlinear.lean`, `ProjectionEstimatesM3.lean` |

### Theorems, Propositions, Lemmas, and Remarks

| TeX Item (`FMP-2025-09-17.tex`) | Lean Theorem (`Papers.arxiv_2411_07951.*`) | Module |
|:--- |:--- |:--- |
| **Theorem 1.1** (L507–525) | `thm_mainResultIntro`, `thm_mainResultIntro_reindexed` | `ReductionM3.lean` |
| **Theorem 2.1** (L614–627) | `thm_mainResult2eq` | `EnergyExpansion.lean` |
| **Lemma 2.2** (L812–840; Premoselli–Vétois Lemma A.1) | `lemma_PremoselliVetois`, `lemma_PremoselliVetois_fixed_k` | `PremoselliVetois.lean` |
| **Proposition 2.3** (L846–852) | `prop_error`, `prop_error_star` | `ErrorEstimates.lean` |
| **Proposition 2.4** (L928–934) | `prop_linear_bound`, `prop_linear_prod_bound`, `LPerpStarEquiv`, `exists_norm_le_mul_L1Star`, `exists_beta_norm_le_mul_L2PerpStar` | `LinearTheory.lean` |
| **Proposition 2.5** (L1143–1153) | `prop_nonlinear`, `lyapunov_schmidt_nonlinear_c1` | `NonlinearTheory.lean` |
| **Lemma 2.6** (L1157–1167) | `lemma_linearCoupling_contraction`, `lemma_linearCoupling_ball`, `norm_N1Star_N2Star_sub_le` | `CouplingEstimates.lean` |
| **Lemma 2.7** (L1240–1249) | `lemma_firstExpansionEnergy`, `abs_Jbeta_add_sub_le` | `EnergyExpansion.lean` |
| **Proposition 2.8** (L1281–1289) | `prop_expansion2`, `integral_V_pow_six_rem_le`, `integral_U_cubed_V_cubed_sub_le` | `EnergyExpansion.lean`, `SelfInteractionIntegrals.lean`, `CoupledAnsatzIntegrals.lean` |
| **Remark 2.9** (L1341–1352; on natural domain $[0, \infty)$) | `remark_tstar`, `tStar_pos`, `c1Const_pos`, `c2Const_pos` | `EnergyExpansion.lean`, `AnsatzIntegrals.lean` |
| **Theorem 3.1** (L1454–1467) | `thm_mainResultmgeq3` | `ReductionM3.lean` |
| **Remark 3.2** (L1469–1490: reduction, distinctness, separation) | `isWeakSysM_of_isWeakNonlocalSys`, `isWeakNonlocalSys_of_posPart`, `xiRot_sep_ge`, `uVec_ansatz_pairwise_ne` | `GeneralSystem.lean` |
| **Remark 3.3** (unlabeled, L1496–1498: $\tilde{X}_k = X_{qk}$) | `tildeXk_eq_Xk_mul` | `GeneralSystem.lean` |
| **Proposition 3.4** (L1537–1543) | `prop_error3`, `tildeE1Star_mem_tildeXk`, `tildeE2Star_mem_Xk` | `NonlocalLinear.lean` |
| **Proposition 3.5** (L1573–1579) | `prop_linear3_bound`, `prop_linear3_prod_bound`, `tildeLPerpStarEquiv`, `exists_norm_le_mul_tildeL1Star` | `NonlocalLinear.lean` |
| **Proposition 3.6** (L1593–1603) | `prop_nonlinear3`, `norm_tildeN1Star_tildeN2Star_sub_le` | `NonlocalNonlinear.lean` |
| **Proposition 3.7** (L1650–1660) | `prop_reduction3`, `abs_tildeCProj_add_I1_add_I2_add_I3_le` | `ReductionM3.lean` |

## Formalization Context

All main theorems of the paper hold unconditionally. During formalization we identified and
repaired three minor local discrepancies in intermediate formulas/conventions, proving both the
amended statements used downstream and explicit counterexamples to the literal unadjusted formulas
in `Papers/arxiv_2411_07951/Errata.lean` (detailed in `## Formalization Notes`):

1. **Kelvin invariance of $Z_{k,t}$ (Eq. (2.22), L787–797)**: $Z_{k,t} \notin X_k$
   (`errata_E_Kk_Zkt_notMem_Xk`), so $X_k \cap \operatorname{span}\{Z_{k,t}\} = \{0\}$ literally
   and the rank-one Lyapunov–Schmidt complement in $X_k$ is spanned by
   $P_{X_k}(Z_{k,t}) = \tfrac{1}{2}(Z_{k,t} + K[Z_{k,t}])$ (`starProjection_Xk_ZktD1p0_eq`),
   satisfying $\|Z_{k,t} - P_{X_k}(Z_{k,t})\|_{\dot{H}^1} = O(\delta_\beta)$.
2. **Component index convention in Theorem 1.1 (L515 vs Eq. (1.7) / L593 / L1443 / L1476)**:
   Eq. (1.7) singles out component $m$ ($\beta_{im} = \beta_{mi} = \beta$), matching
   the body of the paper ($u_m = u$), whereas display L515 writes the single-bubble component first
   ($u_1 = U + \varphi_\beta$). We formalize both `thm_mainResultIntro` (using the body indexing
   `uVec` for `couplingMatrix`) and `thm_mainResultIntro_reindexed` (using display L515's
   `uVecIntro` for `couplingMatrixIntro`), together with `errata_T_mainResultIntro_strictPos_impossible`
   and `errata_T_mainResultIntro_lsBall_impossible` showing that `uVecIntro` cannot solve
   `couplingMatrix` when $m \ge 3$ and $\alpha \ne \beta$.
3. **Logarithmic subleading remainder in Proposition 3.7 (L1657 vs L1732)**:
   In $I_2$, rewriting $|\log(t \delta_\beta)| = |\log \delta_\beta| - \log t$ produces a subleading
   term of exact order $|\beta|\,\delta_\beta^{3/2} = \delta_\beta / |\log \delta_\beta|$ (correctly
   noted at L1732), which is strictly larger by $|\log \delta_\beta|$ than the bound
   $O(\delta_\beta^2(1 + |\beta|)^2) = O(\delta_\beta / |\log \delta_\beta|^2)$ written in L1657
   (`errata_P_reduction3_remainder`). Since $\delta_\beta / |\log \delta_\beta| = o(\delta_\beta)$,
   the amended bound $|\theta_{3,\beta}(t)| \le C\,\delta_\beta / |\log \delta_\beta|$ proved in
   `prop_reduction3` suffices unchanged for Theorem 3.1 and Theorem 1.1.

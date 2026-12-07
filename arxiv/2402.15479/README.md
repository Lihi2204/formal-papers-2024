# Formalization of `arXiv:2402.15479v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of U. R. Olimov and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator* (`arXiv:2402.15479v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dynamical systems of an infinite-dimensional non-linear operator*
- **Author(s)**: U. R. Olimov, U. A. Rozikov
- **Copyright**: Copyright © 2024 U. R. Olimov, U. A. Rozikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15479 (`arXiv:2402.15479v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This development formalizes all compiled definitions, lemmas, propositions, theorems, and remarks in Sections 2 and 3 of `arXiv:2402.15479v1` under standard Lean axioms, building on canonical `Mathlib` spaces (`lp (fun _ : ℕ ↦ ℝ) 1`, `ℝ × ℝ`, `ℂ`) and `PaperLib` discrete-time monotone and interval dynamical systems libraries (`PaperLib.Dynamics.Interval.Sharkovskii.Coppel`, `PaperLib.Dynamics.FixedPoint.MonotoneMap.DancerHess`, `PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder`, `PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury`).

Eight statement discrepancies and boundary edge cases in `arXiv:2402.15479v1` (the $(2, 1)$ Jacobian matrix entry in Section 3.4.2, the swapped $\hat{L}_1(\theta)$ and $\hat{L}_2(\theta)$ cases in Lemma 5(2) and Theorem 3(2), the boundary ray $L = 4(\theta - 1)$ in Theorem 5(2), the southeast basin and repulsion sets in $A_{1,4}$ in Theorem 5(3)–(4), the $\theta \le 5$ and $L = 4(\theta - 1)$ boundary regimes in Proposition 2(1), the $p \in M_- \cup M_0$ and order-betweenness hypotheses in Theorem 5(5), the Cardano $0/0$ locus $L = 6 + 6\theta$ for $\theta > 17$, and the triple intersection point in the parameter-region partition) are repaired sharply in the main theorems and accompanied by compiling counterexamples on the paper's operators and domains in `Papers.arxiv_2402_15479.ErrataCounterexamples` (see [Formalization Notes](#formalization-notes)).

## Module Map

- [`Papers/arxiv_2402_15479/Defs.lean`](Papers/arxiv_2402_15479/Defs.lean) — Section 2: topological discrete-time dynamical systems definitions (`IsInvariantSet`, `IsAttractingFixedPt`, `IsRepellingFixedPt`, `IsHyperbolicFixedPt1D`, `omegaLimitSet`), one-dimensional hyperbolic fixed-point stability/instability (Theorem 1), positive cone $l^1_+$ (`l1Pos`), the infinite-dimensional operator $F : l^1_+ \to l^1_+$ (`opF`, Lemma 1), the planar operator $W$ (`opW`, `opWSym`), and exact reduction of trajectories, fixed points, and limits of $F$ to $W$ (Lemma 2, Remark 2).
- [`Papers/arxiv_2402_15479/Regions.lean`](Papers/arxiv_2402_15479/Regions.lean) — Sections 3.1 & 3.3: bifurcation threshold curves $\hat{L}_1(\theta)$, $\hat{L}_2(\theta)$ (`LHat1`, `LHat2`) and parameter regions $A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}$ (`regionA10`–`regionA34`, `mem_union_regions_of_pos`).
- [`Papers/arxiv_2402_15479/SymmetricFixedPoints.lean`](Papers/arxiv_2402_15479/SymmetricFixedPoints.lean) — Section 3.1: Cardano cubic discriminant and root formulas $N, u_1, u_2, u_3$ (`cardanoDisc`, `cardanoN`, `cardanoU1`, `cardanoU2`, `cardanoU3`) and symmetric fixed points $p_i^* = (x_i, x_i)$ (`symFixedPt1`–`symFixedPt3`).
- [`Papers/arxiv_2402_15479/FixedPoints.lean`](Papers/arxiv_2402_15479/FixedPoints.lean) — Section 3.1: closed-form asymmetric fixed points $p_1, p_2, p_3, p_4$ (`asymFixedPt1`–`asymFixedPt4`) and complete classification of $\mathrm{Fix}(W)$ (Lemma 3) and $\mathrm{Fix}(F)$ (Theorem 2, `fixedPoints_opF` and `fixedPoints_opF_regions`) across all seven parameter regions.
- [`Papers/arxiv_2402_15479/DiagDynamics.lean`](Papers/arxiv_2402_15479/DiagDynamics.lean) — Sections 3.2 & 3.3: forward invariance of $M_-, M_0, M_+$ (`setMMinus`, `setMZero`, `setMPlus`, Lemma 4), diagonal restriction $f(x) = L((1+x)/(1+\theta+2x))^2$ (`diagMapF`), fixed-point hyperbolicity/stability classification (Lemma 5), nonexistence of $p$-periodic points with $p \ge 2$ via Sharkovskii's theorem (Lemma 6), and global convergence on $M_0$ (Theorem 3).
- [`Papers/arxiv_2402_15479/OffDiagDynamics.lean`](Papers/arxiv_2402_15479/OffDiagDynamics.lean) — Sections 3.4.1–3.4.3: monotone boundary orbit $\ell_n = W^n(0, L)$ and sandwich bounds (Lemma 7, Proposition 1), Jacobian matrix and local attraction of $p_2 \in M_-$ versus convergence to $M_0$ for $L < 4(\theta - 1)$ (Proposition 2), and global convergence to $M_0$ under $L\Lambda(\theta) < 1$ in sum-difference coordinates (Proposition 3).
- [`Papers/arxiv_2402_15479/ConeOrder.lean`](Papers/arxiv_2402_15479/ConeOrder.lean) — Section 3.4.4 (supporting order theory): relative stability (`IsRelativelyStableFixedPt`, `IsRelativelyAsymptoticallyStableFixedPt`), closed-cone partial orders (`ConeLE`, `ConeLT`, `ConeStrongLT`, `coneInterval`, `IsConeMonotoneOn`, `IsStronglyConeMonotoneOn`, `orthantProperCone`), and the general closed-salient-cone Kulenović–Merino bundle (`theorem4_cone_bundle`).
- [`Papers/arxiv_2402_15479/LimitPoints.lean`](Papers/arxiv_2402_15479/LimitPoints.lean) — Section 3.4.4 (part 1): the Kulenović–Merino order-interval theorem for general closed salient cones on $\mathbb{R}^n$ (`theorem4_part1`–`theorem4_part4` and orthant / planar South-East specializations), the Dancer–Hess basin trichotomy (`proposition4_orthant`, `proposition4_southEast`), southeast competitiveness of $W$ (Lemma 8), and northeast/southeast cone comparison around fixed points (Proposition 5).
- [`Papers/arxiv_2402_15479/NullclinePartition.lean`](Papers/arxiv_2402_15479/NullclinePartition.lean) — Section 3.4.4 (part 2): nullcline function $\psi(x)$ and four-cone partition $\mathbb{R}^2_+ = A_{se}^< \cup A_{se}^> \cup A_{ne}^< \cup A_{ne}^>$ (Proposition 6), southeast basin/repulsion subsets $B^<(p), B^>(p), R^<(p), R^>(p)$, forward-invariance (Lemma 9), and monotone southeast convergence helpers.
- [`Papers/arxiv_2402_15479/BasinClassification.lean`](Papers/arxiv_2402_15479/BasinClassification.lean) — Section 3.4.4 (part 3): regional basin classification for $W$ (`theorem5_part1_A10`–`theorem5_part5_A22_A32`, Theorem 5), coordinate-reflection symmetry and $\omega$-limit localization (Remark 3), and convergence of iterates of $F$ in $l^1_+$ (Theorem 6).
- [`Papers/arxiv_2402_15479/ErrataCounterexamples.lean`](Papers/arxiv_2402_15479/ErrataCounterexamples.lean) — Genuine-carrier counterexamples for the eight documented statement discrepancies and boundary edge cases in `arXiv:2402.15479v1`.

## Formalization Notes

This document records eight statement discrepancies and boundary edge cases identified while formalizing U. R. Olimov and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator* (`arXiv:2402.15479v1`, compiled source `main.tex`), together with their sharp repairs, compiling counterexamples in `Papers.arxiv_2402_15479.ErrataCounterexamples`, and formalization-scope clarifications:

- **Regularity and cone-order scope clarifications**:
  - Definition 3 (`IsHyperbolicFixedPt1D`, `Defs.lean`) explicitly includes `DifferentiableAt ℝ f xStar` (standing $C^1$ assumption in `main.tex`, line 177) so that `deriv f xStar` is not evaluated at non-differentiable points.
  - Theorem 4 (`theorem4_part1`–`theorem4_part4`, `LimitPoints.lean`, `main.tex`, lines 911–918) is formalized for a general closed salient (`∀ x ∈ P, -x ∈ P → x = 0`) pointed convex cone `P : ProperCone ℝ (Fin n → ℝ)` (implicitly assumed closed/salient for order-interval compactness and continuity in the cited Kulenović–Merino theorem), with explicit `ContinuousOn T (coneInterval P a b)` in parts (ii)–(iv); orthant and planar South-East specializations are also provided.

### 1. Jacobian Matrix $(2, 1)$ Entry (Section 3.4.2, `main.tex`, line 825)

- **Compiled statement**: At a fixed point $(u, v) \in \mathrm{Fix}(W)$ with $L_1 = L_2 = L$, the Jacobian matrix $J(u, v)$ is displayed as
  $$J(u,v) = \begin{pmatrix} \frac{2u(\theta+v)}{(1+\theta+u+v)(1+u)} & -\frac{2u}{1+\theta+u+v} \\ -\frac{2u}{1+\theta+u+v} & \frac{2v(\theta+u)}{(1+\theta+u+v)(1+v)} \end{pmatrix}.$$
- **Discrepancy**: Differentiating $W_2(x, y) = L\bigl(\frac{1+y}{1+\theta+x+y}\bigr)^2$ with respect to $x$ at $(u, v)$ and substituting $v = L\bigl(\frac{1+v}{1+\theta+u+v}\bigr)^2$ yields
  $$\frac{\partial W_2}{\partial x}(u, v) = -\frac{2L(1+v)^2}{(1+\theta+u+v)^3} = -\frac{2v}{1+\theta+u+v},$$
  so the $(2, 1)$ entry has numerator $-2v$ rather than $-2u$ whenever $u \ne v$. (The subsequent trace and determinant calculations for $J(p_2)$ in lines 835–837 use the correct off-diagonal product $\frac{4uv}{(1+\theta+u+v)^2}$.)
- **Counterexample**: `Papers.arxiv_2402_15479.erratum_jacobian_entry_counterexample` (`ErrataCounterexamples.lean`), evaluated at $(\theta, L) = (6, 25) \in A_{1,2}$ and $p_2 \in M_- \subset \mathbb{R}^2_+$.
- **Repaired formalization**: `jacobianOpWSym` and `planarJacobianMatrix_opWSym_eq` in `Papers/arxiv_2402_15479/OffDiagDynamics.lean`.

### 2. Swapped $\hat{L}_1(\theta)$ and $\hat{L}_2(\theta)$ Cases in Lemma 5(2) and Theorem 3(2) (Section 3.3, `main.tex`, lines 511 and 618–624)

- **Compiled statement**: For $\theta > 17$, Lemma 5(2) (line 511) states that when $L = \hat{L}_1(\theta)$ (respectively, $L = \hat{L}_2(\theta)$), $f$ has two fixed points $x_1 < x_2$ where $x_1$ is saddle ($|f'(x_1)| = 1$) and $x_2$ is attracting (respectively, $x_1$ is attracting and $x_2$ is saddle). Theorem 3(2) (lines 618–624) correspondingly states that for $L = \hat{L}_1(\theta)$, $\lim_{n\to\infty} f^n(x) = x_1$ on $(0, x_1]$ and $x_2$ on $(x_1, +\infty)$, whereas for $L = \hat{L}_2(\theta)$, $\lim_{n\to\infty} f^n(x) = x_1$ on $(0, x_2)$ and $x_2$ on $[x_2, +\infty)$.
- **Discrepancy**: For $\theta > 17$, $\hat{L}_1(\theta) < \hat{L}_2(\theta)$ (`LHat1_lt_LHat2`). At $L = \hat{L}_1(\theta)$, the lower fixed point $x_1$ satisfies $|f'(x_1)| < 1$ (attracting) and attracts $(0, x_2)$, while the upper fixed point $x_2 = \frac{\theta - 5 + \sqrt{\theta^2 - 18\theta + 17}}{4}$ satisfies $f'(x_2) = 1$ (non-hyperbolic / saddle-node) and attracts $[x_2, +\infty)$. Conversely, at $L = \hat{L}_2(\theta)$, the lower fixed point $x_1 = \frac{\theta - 5 - \sqrt{\theta^2 - 18\theta + 17}}{4}$ satisfies $f'(x_1) = 1$ and attracts $(0, x_1]$, while $x_2 > x_1$ satisfies $|f'(x_2)| < 1$ and attracts $(x_1, +\infty)$. (In the proof of Lemma 5 at lines 565–578, the text computes the derivatives with $x_1, x_2$ indexed in reverse order $x_1 > x_2$.)
- **Counterexamples**: `Papers.arxiv_2402_15479.erratum_diag_LHat1_counterexample` and `Papers.arxiv_2402_15479.erratum_diag_LHat2_counterexample` (`ErrataCounterexamples.lean`), evaluated at $\theta = 18 > 17$.
- **Repaired formalization**: `fixedPt_type_diagMapF_case2a`, `fixedPt_type_diagMapF_case2b`, `tendsto_iterate_diagMapF_case2a`, `tendsto_iterate_diagMapF_case2b`, `tendsto_iterate_opWSym_setMZero_case2a`, and `tendsto_iterate_opWSym_setMZero_case2b` in `Papers/arxiv_2402_15479/DiagDynamics.lean`.

### 3. Boundary Ray $L = 4(\theta - 1)$, $\theta > 5$ in Theorem 5(2) (Section 3.4.4, `main.tex`, line 1513)

- **Compiled statement**: Theorem 5 (line 1513) states that if $(\theta, L) \in A_{1,2}$, then $\lim_{n\to\infty} W^n(v^{(0)}) = p_2$ for every $v^{(0)} \in M_-$.
- **Discrepancy**: Region $A_{1,2}$ includes the boundary ray $\{(\theta, L) : L = 4(\theta - 1),\, \theta > 5\}$ (line 304). On this ray, the unique symmetric fixed point $p_1^* = (x_1, x_1)$ satisfies $0 < x_1 < 1$ and is an attracting planar equilibrium of $W$, so an open neighborhood of $p_1^*$ in $\mathbb{R}^2_+$ intersects $M_-$ and converges to $p_1^* \ne p_2$. Global convergence $\lim_{n\to\infty} W^n(v^{(0)}) = p_2$ on $M_-$ holds on $A_{1,2} \setminus \{L = 4(\theta - 1)\}$.
- **Counterexample**: `Papers.arxiv_2402_15479.erratum_theorem5_A12_boundary_counterexample` (`ErrataCounterexamples.lean`) at $(\theta, L) = (6, 20) \in A_{1,2}$.
- **Repaired formalization**: `theorem5_part2_A12` in `Papers/arxiv_2402_15479/BasinClassification.lean`.

### 4. South-East Basin and Repulsion Sets in Region $A_{1,4}$ in Theorem 5(3)–(4) (Section 3.4.4, `main.tex`, lines 1514–1517)

- **Compiled statement**: Theorem 5 (lines 1514–1517) states that for $(\theta, L) \in A_{1,4}$:
  $$\lim_{n\to\infty} W^n(v^{(0)}) = p_2 \quad \forall v^{(0)} \in (B^<(p_2) \cup B^>(p_2)) \cup (R^<(p_4) \cup R^>(p_4)),$$
  $$\lim_{n\to\infty} W^n(v^{(0)}) = p_4 \quad \forall v^{(0)} \in (B^<(p_4) \cup B^>(p_4)) \cup (R^<(p_2) \cup R^>(p_2)).$$
- **Discrepancy**: In region $A_{1,4}$, the two off-diagonal fixed points in $M_-$ and the unique symmetric fixed point $p_1^* = (x_1, x_1) \in M_0$ satisfy $0 < t_2 < t_4 < x_1 < 1 < t_3 < t_1$, so $p_2 \prec_{se} p_4 \prec_{se} p_1^*$ where $p_2 \in M_-$ and $p_1^* \in M_0$ are attracting while $p_4 \in M_-$ is a saddle. Analyzing the nullcline cones gives $B^<(p_4) = B^<(p_2)$, $B^>(p_4) = \emptyset$, $R^<(p_2) = \emptyset$, and $R^>(p_4) \subseteq R^>(p_2)$. Every trajectory in $B^<(p_2) \cup B^>(p_2) \cup R^<(p_4)$ (including $B^<(p_4)$) converges to $p_2$, whereas every trajectory in $R^>(p_2)$ (including $R^>(p_4)$) increases in $\preceq_{se}$ with second coordinate $< t_3$ and converges to the symmetric equilibrium $p_1^* \in M_0$ rather than $p_2$ or $p_4$.
- **Counterexamples**: `Papers.arxiv_2402_15479.erratum_theorem5_A14_counterexamples` (for all $(\theta, L) \in A_{1,4}$) and `Papers.arxiv_2402_15479.erratum_theorem5_A14_repel_and_basin_counterexample` (explicit witnesses $z_0 = (1/2, 9/5) \in R^>(p_4) \subseteq R^>(p_2)$ converging to $p_1^* \notin \{p_2, p_4\}$ and $\ell_1 \in B^<(p_4)$ converging to $p_2 \ne p_4$ at $(\theta, L) = (10, 40) \in A_{1,4}$) in `ErrataCounterexamples.lean`.
- **Repaired formalization**: `regionA14_basin_structure`, `theorem5_part3_A14_p2`, `theorem5_part4_A14_repel_to_sym`, and `theorem5_part4_A14_symFixedPt1` in `Papers/arxiv_2402_15479/BasinClassification.lean`.

### 5. Parameter Domain and Boundary Ray in Proposition 2(1) (Section 3.4.2, `main.tex`, line 866)

- **Compiled statement**: Proposition 2(1) (`main.tex`, line 866) states without restriction on $\theta > 0$ that if $L \ge 4(\theta - 1)$, then $p_2 \in M_-$ is locally attracting (`\lim_{n\to\infty} W^n(v_0) = p_2` on an open neighborhood $U_2 \subset M_-$ of $p_2$).
- **Discrepancy**: Two boundary regimes require sharpening: (i) when $0 < \theta \le 5$ and $4(\theta - 1) \le L \le (\theta + 3)^2 / 4$, $(\theta, L) \in A_{1,0}$ so $W$ has no fixed point in $M_-$ at all; and (ii) when $\theta > 5$ and $L = 4(\theta - 1)$, the Jacobian eigenvalue $\mu_1(p_2) = 1$ (saddle-node bifurcation) and every neighborhood of $p_2$ in $M_-$ intersects $R^>(p_2)$, which repels away from $p_2$. Local attraction of $p_2 \in M_-$ holds whenever $(\theta \le 5 \land (\theta + 3)^2 / 4 < L) \lor (\theta > 5 \land 4(\theta - 1) < L)$.
- **Counterexamples**: `Papers.arxiv_2402_15479.erratum_proposition2_part1_theta_le_5` at $(\theta, L) = (2, 5) \in A_{1,0}$ and `Papers.arxiv_2402_15479.erratum_proposition2_part1_boundary_six_twenty` at $(\theta, L) = (6, 20) \in A_{1,2}$ (`ErrataCounterexamples.lean`).
- **Repaired formalization**: `isPlanarAttractingFixedPt_offDiagFixedPtP2` and `proposition2_part1` in `Papers/arxiv_2402_15479/OffDiagDynamics.lean`.

### 6. Missing $p \in M_- \cup M_0$ and Order-Betweenness Hypotheses in Theorem 5(5) (Section 3.4.4, `main.tex`, lines 1518–1519)

- **Compiled statement**: Theorem 5 (lines 1518–1519) states that for $(\theta, L) \in \bigcup_{i=2,3;\, j=2,4} A_{i,j}$ and $p \in \mathrm{Fix}(W)$, $\lim_{n\to\infty} W^n(v^{(0)}) = p$ for every $v^{(0)} \in B^<(p) \cup B^>(p)$.
- **Discrepancy**: First, $B^<(p), B^>(p) \subseteq M_-$ while $M_-$ is forward-invariant with $\hat{\ell}_1 \le \hat{\ell}_2$, so if $p \notin M_- \cup M_0$ is chosen as $p_1 \in M_+$, $\ell_1 \in B^<(p_1)$ cannot converge to $p_1$. Second, in $A_{2,4} \cup A_{3,4}$, both $p_2 \prec_{se} p_4$ lie in $\mathrm{Fix}(W) \cap M_-$; then $\ell_1 \in B^<(p_2) \subseteq B^<(p_4)$ converges to $\hat{\ell}$ with $\hat{\ell}_1 \le t_2 < t_4$, so it does not converge to $p_4$. Convergence holds when $p \in \mathrm{Fix}(W) \cap (M_- \cup M_0)$ and no other fixed point in $M_- \cup M_0$ lies between $v^{(0)}$ and $p$ in $\preceq_{se}$ (which holds automatically for $p = p_2$ on $A_{2,2} \cup A_{3,2}$).
- **Counterexamples**: `Papers.arxiv_2402_15479.erratum_theorem5_part5_missing_mNeg` at $(20, 136) \in A_{3,2}$ and `Papers.arxiv_2402_15479.erratum_theorem5_part5_missing_no_between` across $A_{2,4} \cup A_{3,4}$ with witness $(25, 180) \in A_{3,4}$ (`ErrataCounterexamples.lean`).
- **Repaired formalization**: `theorem5_part5_multi` and `theorem5_part5_A22_A32` in `Papers/arxiv_2402_15479/BasinClassification.lean`.

### 7. Cardano $0/0$ Cancellation on $L = 6 + 6\theta$, $\theta > 17$ (Eq. (3.1), `main.tex`, lines 296–299)

- **Compiled statement**: Display (3.1) (`main.tex`, lines 296–301) writes the roots of $2u^3 - \sqrt{L}u^2 + (1 + \theta)u - \sqrt{L} = 0$ via $N = \bigl((45 - 9\theta + L)\sqrt{L} + \sqrt{D}\bigr)^{1/3}$ and divides $(6 + 6\theta - L)$ by $6N$ (or $12N$).
- **Discrepancy**: Along the half-line $L = 6 + 6\theta$ with $\theta > 17$, one has $6 + 6\theta - L = 0$ and $(45 - 9\theta + L)\sqrt{L} = 3(17 - \theta)\sqrt{L} < 0$, so $\sqrt{D} = -(45 - 9\theta + L)\sqrt{L}$ gives $N = 0$ and $(6 + 6\theta - L) / (6N) = 0 / 0$ (whereas the other branch of the cube root is nonzero).
- **Counterexample**: `Papers.arxiv_2402_15479.erratum_cardano_zero_div_zero` at $(\theta, L) = (18, 114) \in A_{1,2}$ (`ErrataCounterexamples.lean`).
- **Repaired formalization**: `cardanoU1_real_of_disc_pos` (`SymmetricFixedPoints.lean`) and `fixedPoints_opWSym` (`FixedPoints.lean`) explicitly exclude $17 < \theta \land L = 6 + 6\theta$ for the literal `cardanoN` formula, while `fixedPoints_diagMapF_Ioi_case1` (`DiagDynamics.lean`), `theorem5_part2_A12`, `theorem5_part3_A14_p2`, and `theorem5_part4_A14_repel_to_sym` (`BasinClassification.lean`) hold unconditionally across $L = 6 + 6\theta$.

### 8. Boundary Curves and Triple Intersection Point in Regions $A_{1,0}$–$A_{3,4}$ (Section 3.1, `main.tex`, lines 302–309)

- **Compiled statement**: Lines 302–309 partition $\{(\theta, L) : \theta > 0, L > 0\}$ into seven parameter sets $A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}$ according to the counts $(i, j)$ of symmetric and off-diagonal fixed points.
- **Discrepancy**: In line 304 ($A_{1,2}$) and line 307 ($A_{3,2}$), strict inequalities $L > (\theta + 3)^2 / 4$ omit the pitchfork curve $L = (\theta + 3)^2 / 4$ on $5 < \theta \le 17$ (where $W$ has $(1, 2)$ fixed points) and on $\theta > 9 + 8\sqrt{2}$ (where $W$ has $(3, 2)$ fixed points), and at $\theta_0 = 9 + 8\sqrt{2}$, $L_0 = (\theta_0 + 3)^2 / 4 = \hat{L}_1(\theta_0)$ (where $W$ has $(2, 2)$ fixed points) is excluded by strict inequalities in $A_{2,2}$ and $A_{2,4}$.
- **Counterexample**: `Papers.arxiv_2402_15479.erratum_triple_point_omitted_from_regions` (`ErrataCounterexamples.lean`).
- **Repaired formalization**: `regionA12` and `regionA32` include $L = (\theta + 3)^2 / 4$ on $5 < \theta \le 17$ and $\theta > 9 + 8\sqrt{2}$ respectively, and `mem_union_regions_of_pos` (`Papers/arxiv_2402_15479/Regions.lean`) proves that $A_{1,0} \cup \dots \cup A_{3,4}$ partitions $\{(\theta, L) : \theta > 0, L > 0\} \setminus \{(\theta_0, L_0)\}$.

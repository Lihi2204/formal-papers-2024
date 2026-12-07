# Towards a Representer Theorem for Identification of Passive Systems (`arXiv:2404.08297v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, proposition, lemma, theorem, corollary, and
analytical benchmark construction in `arXiv:2404.08297v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven hypotheses.

## Formalization Notes

The notes below record four minor statement discrepancies observed while formalizing the compiled TeX
source `towards_passive_representer.tex` of Brayan M. Shali and Henk J. van Waarde, *"Towards a
representer theorem for identification of passive systems"*, `arXiv:2404.08297v1` (2024). In each
case, both the literal compiled expression (with a machine-checked counterexample on canonical
carriers satisfying all standing hypotheses) and the amended theorem matching the paper's intended
mathematics are formalized inside `namespace Papers.arxiv_2404_08297` under standard Lean axioms.

---

### 1. Unsquared vs. Squared Hilbert Norm in the Classical Linear RKHS Objective (Section IV-C)

- **Source location**: `towards_passive_representer.tex` (`arXiv:2404.08297v1`), Section IV-C,
  equation (18) (line 280), Proposition 2 (lines 286–296, equations (19)–(20)), and equation
  (23) (line 310).
- **Observation**: Equations (18) and (23) write the regularized least-squares objectives with an
  unsquared Hilbert norm, $\min_{G \in \mathcal{H}} L(G) + \gamma \|G\|_{\mathcal{H}}$ and
  $\min_{w \in \bar{\mathcal{W}}} L(w) + \gamma \|w\|_{\mathcal{W}}$, whereas Proposition 2 states
  that for every $\gamma > 0$ and dataset $(u_i, y_i)_{i=1}^n$ the unique minimizer is
  $\hat{G} u = \sum_{i=1}^n k(u, u_i) c_i$ where $(K + \gamma I)(c_1, \dots, c_n) = (y_1, \dots, y_n)$.
  The linear normal system $(K + \gamma I) c = y$ is the first-order optimality condition for the
  squared-norm Tikhonov objective $L(G) + \gamma \|G\|_{\mathcal{H}}^2$
  (equivalently $L(w) + \gamma \|w\|_{\mathcal{W}}^2$).
- **Counterexample**: In `Papers/arxiv_2404_08297/RKHS.lean`,
  `rkhsUnsquaredCost_zero_lt_representer` and `not_isMinOn_rkhsUnsquaredCost_representer`
  instantiate $\mathcal{U} = \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) with the identity feature
  map $\phi(u) = I$, $n = 1$, $u_1 = y_1 = e_0$, and $\gamma = 2 > 0$. Here $(K + \gamma I) c = y$
  gives $c_1 = \frac{1}{3} e_0$, for which the unsquared cost is
  $(1 - \frac{1}{3})^2 + 2 \cdot \frac{1}{3} = \frac{10}{9} > 1 = L(0) + 2 \|0\|$, so $\hat{G}$
  does not minimize the unsquared functional `rkhsUnsquaredCost`.
- **Formalized resolution**: `RKHS.lean` formalizes both `rkhsUnsquaredCost` and the squared-norm
  objectives `rkhsRidgeCost` and `featureRidgeCost`, proving unique global optimality of
  `representerOp` and `representerWeight` in `isMinOn_rkhsRidgeCost_iff_eq_representerOp` and
  `mem_and_isMinOn_featureRidgeCost_iff_eq_representerWeight`.

---

### 2. Omitted Regularization Weight $\gamma$ in Corollary 1's Display Objective (Section V)

- **Source location**: `towards_passive_representer.tex` (`arXiv:2404.08297v1`), Section V,
  Corollary 1 (lines 513–519) and equation (52) (line 516); see also intermediate proof displays
  (38)–(41) (lines 437–452).
- **Observation**: Equations (29) (line 353) and (36) (line 425) carry the regularization weight
  $\gamma > 0$ in $L(Q) + \gamma \|Q\|$ and
  $L(\Phi M \Phi^*) + \gamma \|\Phi M \Phi^*\|$, and Section VI restores $\gamma$ in the SDP
  objective $\sum_{i=1}^n p_i + \gamma p_0$ (line 560). In Corollary 1's display equation (52),
  however, $\gamma$ is omitted before $\|K^{1/2} M K^{1/2}\|$, reading
  $\min_{M \in \mathscr{B}^+(\mathcal{U}^n)} \sum_{i=1}^n \|K_i^* M K_i u_i - y_i\|_{\mathcal{U}}^2 + \|K^{1/2} M K^{1/2}\|$.
- **Counterexample**: In `Papers/arxiv_2404_08297/NonnegativeRepresenter.lean`,
  `exists_minimizer_kernelNonnegCostUnscaled_not_minimizer_nonnegRegCost` instantiates
  $\mathcal{U} = \mathcal{W} = \mathbb{R}^1$ (`FiniteDimensional ℝ U`) with $\phi(u) = I$, $n = 1$,
  $u_1 = e_0$, $y_1 = 2 e_0$, and $\gamma = 10 > 0$. On $\mathscr{B}^+(\mathcal{U}^1)$, the
  unscaled objective `kernelNonnegCostUnscaled` has unique global minimizer $M_1 = \frac{3}{2} I$,
  whereas $\hat{Q} = \Phi M_1 \Phi^*$ has `nonnegRegCost` value
  $(\frac{3}{2} - 2)^2 + 10 \cdot \frac{3}{2} = \frac{61}{4} > 4 = \mathrm{nonnegRegCost}(0)$.
- **Formalized resolution**: `NonnegativeRepresenter.lean` defines both `kernelNonnegCostUnscaled`
  and the $\gamma$-weighted `kernelNonnegCost`, proving `reducedNonnegCost_eq_kernelNonnegCost`,
  `exists_isMinOn_nonnegRegCost_iff_kernelNonnegCost`, and the amended Corollary 1 in
  `isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp`.

---

### 3. Implicit Nonnegativity $0 \le p_0$ When $K = 0$ in the SDP Reformulation (Section VI)

- **Source location**: `towards_passive_representer.tex` (`arXiv:2404.08297v1`), Section VI,
  equations (55)–(58) (lines 534–554) and Corollary 2 (lines 557–564).
- **Observation**: Lines 546–554 deduce equivalence of the square-root LMI (55),
  $\begin{bmatrix} p_0 I & K^{1/2} M K^{1/2} \\ K^{1/2} M^\top K^{1/2} & p_0 I \end{bmatrix} \ge 0$,
  and the $K^{1/2}$-free Gram LMI (56),
  $\begin{bmatrix} p_0 K & K M K \\ K M^\top K & p_0 K \end{bmatrix} \ge 0$, by dropping
  $p_0 (z_1^\top z_1 + z_2^\top z_2)$ for $z_1, z_2 \in \ker K^{1/2}$ on the grounds that
  $z_1^\top z_1 \ge 0$ and $z_2^\top z_2 \ge 0$. That step requires $0 \le p_0$. Whenever
  $K \neq 0$, positive semidefiniteness of the top-left block $p_0 K$ in (56) automatically forces
  $0 \le p_0$, so (55) $\iff$ (56) and Corollary 2 hold without any added constraint. In the
  degenerate case $K = 0$ (which arises, for instance, for the paper's bilinear kernel
  $k(v_1, v_2) = (v_1^\top v_2) I$ when all sample inputs vanish), (56) reduces to $0 \ge 0$ for
  every $p_0 \in \mathbb{R}$, so $\sum_{i=1}^n p_i + \gamma p_0$ is unbounded below as
  $p_0 \to -\infty$ when $\gamma > 0$.
- **Counterexample**: In `Papers/arxiv_2404_08297/SemidefiniteProgram.lean`,
  `exists_sdpLiteralFeasibleSet_unbounded_of_gramMatrix_eq_zero` takes $m = 1$, $n = 1$,
  $\gamma = 1 > 0$, the symmetric positive semidefinite bilinear kernel
  $k(v_1, v_2) = \langle v_1, v_2 \rangle I$, and $u_1 = y_1 = 0$: `sdpGramNormBlock (-1) K 0` is
  positive semidefinite while `sdpOpNormBlock (-1) (K^{1/2} 0 K^{1/2})` is not, and
  `sdpLiteralFeasibleSet` admits feasible points of arbitrarily negative cost (hence no minimizer)
  even though $M = 0$ minimizes `kernelNonnegCost`.
- **Formalized resolution**: `SemidefiniteProgram.lean` proves both:
  1. Unconditional equivalence and SDP attainment on `sdpFeasibleSet` (incorporating $0 \le p_0$)
     for all symmetric positive semidefinite kernels (`posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_nonneg`,
     `isMinOn_sdpObjective_sdpFeasibleSet_iff`, `exists_isMinOn_sdpObjective_sdpFeasibleSet`);
  2. Identity `sdpLiteralFeasibleSet = sdpFeasibleSet` and verbatim SDP attainment whenever
     `gramMatrix k u ≠ 0` (`sdpLiteralFeasibleSet_eq_sdpFeasibleSet_of_gramMatrix_ne_zero`,
     `isMinOn_kernelNonnegCost_of_isMinOn_sdpLiteralFeasibleSet`,
     `exists_isMinOn_sdpObjective_sdpLiteralFeasibleSet_of_gramMatrix_ne_zero`), instantiated on
     all three Section VII benchmark kernels in `IllustrativeExample.lean`.

---

### 4. Indexing Shift ($2i + 1$ vs. $2i + 2$) in the Legendre Derivative Recurrence (Section VII)

- **Source location**: `towards_passive_representer.tex` (`arXiv:2404.08297v1`), Section VII,
  lines 591–595, equation (62).
- **Observation**: Citing Canuto et al. [21, Section 2.3.2], lines 591–594 state that the
  $1$-indexed Legendre polynomials on $[-1, 1]$ ($i \in \mathbb{N} = \{1, 2, \dots\}$) are given by
  $L_1(t) = 1$, $L_2(t) = t$, and $\frac{d}{dt} L_{i+2} = \frac{d}{dt} L_i + (2i + 2) L_{i+1}$.
  For classical $0$-indexed Legendre polynomials $P_k$ ($P_0(t) = 1$, $P_1(t) = t$, $P_k(1) = 1$),
  Canuto et al. [21, eq. (2.3.12)] gives $P'_{k+2} - P'_k = (2k + 3) P_{k+1}$; under the $1$-based
  re-indexing $L_i = P_{i-1}$ ($k = i - 1$), the coefficient is $2(i - 1) + 3 = 2i + 1$ rather than
  $2i + 2$ (together with boundary condition $L_i(1) = 1$ fixing each antiderivative).
- **Counterexample**: In `Papers/arxiv_2404_08297/LegendreApproximation.lean`,
  `not_exists_orthogonal_of_literal_legendre_recurrence` (together with
  `not_orthogonal_rescaled_literal_legendre_recurrence` and
  `not_orthogonal_shifted_literal_legendre_recurrence`) proves that no differentiable family
  $(L_i)_{i \ge 1}$ on $\mathbb{R}$ with $L_1(t) = 1$, $L_2(t) = t$, and
  $L'_{i+2}(t) = L'_i(t) + (2i + 2) L_{i+1}(t)$ can satisfy both
  $\int_{-1}^1 L_1(t) L_3(t) \, dt = 0$ and $\int_{-1}^1 L_2(t) L_4(t) \, dt = 0$ (nor after
  nonzero scalar normalization or affine transformation to $[0, T]$), because $i = 1$ and
  $\int_{-1}^1 L_3 = 0$ force $L_3(t) = 2 t^2 - \frac{2}{3}$, which at $i = 2$ forces
  $L_4(t) = 4 t^3 - 3 t + c_4$ and $\int_{-1}^1 t L_4(t) \, dt = -\frac{2}{5} \neq 0$.
- **Formalized resolution**: `LegendreApproximation.lean` proves the repaired $1$-indexed
  derivative recurrence with $(2i + 1)$ (`derivative_legendreOneIndexed_add_two` and
  `deriv_eval_legendreOneIndexed_add_two`) and constructs the normalized shifted Legendre
  `HilbertBasis` (`legendreSignalBasis`) of `ContFiniteSignal T ℝ`.

## Source & Attribution

- **Title**: *Towards a representer theorem for identification of passive systems*
- **Author(s)**: Brayan M. Shali, Henk J. van Waarde
- **Copyright**: Copyright © 2024 Brayan M. Shali, Henk J. van Waarde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08297 (`arXiv:2404.08297v1`, posted 2024-04-12); arXiv `math.OC` (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2404.08297v1` (`towards_passive_representer.tex`).
- **Axiomatic footprint**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture assumptions.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2404_08297` and are exported via `Papers/arxiv_2404_08297.lean`.
- **Empirical plots & numerical simulation outputs**: All analytical equations, differential-algebraic well-posedness and passivity properties of the proof-mass actuator system, shifted Legendre basis expansions, reproducing kernels, and semidefinite programming attainment theorems in Section VII are formalized; empirical floating-point residual statistics reported from numerical SDP solver runs (`1.6547 × 10⁻⁴`, `3.7949 × 10⁻²`, etc.) and plot figures (`dataMisfit.tex`, `randomPlot.tex`) are numerical simulation illustrations rather than mathematical theorems.
- **Statement notes**: Four minor statement discrepancies in `arXiv:2404.08297v1` (unsquared vs. squared norm in the classical linear RKHS representer objective of Proposition 2, omitted weight `γ` in Corollary 1's display equation (52), implicit `0 ≤ p₀` in the degenerate `K = 0` case of Corollary 2, and `1`-indexed vs. `0`-indexed coefficient `2i + 1` vs. `2i + 2` in the Legendre derivative recurrence (62)) are documented in `## Formalization Notes` with machine-checked counterexamples and amended theorems.

## Module Structure

| Module | Paper sections | Mathematical contents |
|:--- |:--- |:--- |
| `Operators.lean` | Sections II, III, V | Nonnegative operators `IsNonnegOp`, closed convex cone `nonnegCLMSet` (`ℬ⁺(U)`), rank-one outer operators `vecToCLM` / `outerCLM`, `SignalTuple` (`Uⁿ`), block/row/column operator equivalences (`blockCLM`, `rowCLM`, `colCLM`), and empirical `dataMisfit`. |
| `SignalSpaces.lean` | Sections II-A, II-B, III | Hilbert signal spaces `ContHalfLineSignal` (`L₂(ℝ⁺, R)`), `ContFiniteSignal` (`L₂([0, T], R)`), `DiscHalfLineSignal` (`ℓ₂(ℤ⁺, R)`), and `DiscFiniteSignal` (`ℓ₂({0, …, T}, R)`), orthogonal truncation projections `SignalSpace.truncProj`, `IsPassiveOp`, `IsCausalOp`, equivalence of passivity and nonnegativity under causality, and non-causal sharpness witness. |
| `RKHS.lean` | Section IV | Operator-valued reproducing kernels (`IsReproducingKernel`), automatic evaluation boundedness, symmetry (`IsSymmetricKernel`) and positive semidefiniteness (`IsPosSemidefKernel`), Moore–Aronszajn theorem, block Gram operators (`gramOp`), feature-map factorizations (Proposition 1), closed feature-span RKHS realization (`featureClosure`), and regularized least-squares representer theorem (Proposition 2). |
| `NonnegativeRepresenter.lean` | Section V | Scalar difference-quotient factorization (Example 1), sum-of-squares input-output operators `sosInputOutputOp`, sample feature projection reduction (Lemma 1), self-adjoint projection factorization `Π = Φ N Φ*` (Lemma 2), finite cone parametrization `Q̂ = {Φ M Φ* : M ∈ ℬ⁺(Uⁿ)}` (Lemma 3), finite-dimensional representer theorem (Theorem 1), unconditional coercive attainment, Gram square-root norm identity `‖Φ M Φ*‖ = ‖K^{1/2} M K^{1/2}‖` (Lemma 4), and kernel representer corollary (Corollary 1). |
| `SemidefiniteProgram.lean` | Section VI | Isometric reduction `U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)`, matrix representations (`matrixToTupleCLM`, `kernelColMatrix`, `gramMatrix`, `gramSqrtMatrix`), characterization `M ∈ ℬ⁺((ℝᵐ)ⁿ) ↔ (M + Mᵀ).PosSemidef`, Schur-complement LMI equivalences (equations (54)–(56)), and semidefinite programming reformulation (Corollary 2). |
| `ActuatorSystem.lean` | Section VII (eqs. 59–61) | Nonlinear rotational/translational proof-mass actuator system on `[0, T]`, mechanical storage energy `actuatorEnergy`, global Carathéodory existence and causal uniqueness, and causality, passivity, and nonnegativity of `actuatorTrueOp` on `ContFiniteSignal T ℝ`. |
| `LegendreApproximation.lean` | Section VII (eqs. 62–66) | `0`- and `1`-indexed Legendre polynomials and derivative recurrence, orthonormal shifted Legendre `HilbertBasis` (`legendreSignalBasis`) on `ContFiniteSignal T ℝ`, coefficient equivalence `isNonnegOp_legendreCoeffOp_iff`, `m`-term Legendre subspace reduction, the `9`-signal benchmark dataset on `[0, 20]`, and Gaussian, Laplacian, and bilinear operator-valued reproducing kernels. |
| `IllustrativeExample.lean` | Section VII (synthesis) | End-to-end SDP attainment on `sdpLiteralFeasibleSet` and nonnegative operator recovery on `ℝ¹⁰`, `legendreSubspace 20 10`, and `ContFiniteSignal 20 ℝ` for the Gaussian, Laplacian, and bilinear kernels (`T = 20`, `n = 9`, `m = 10`, `γ = 10⁻³`, `σ = 100`). |

# Formalization of *Proper splittings of Hilbert space operators* (`arXiv:2403.10247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This repository contains a complete Lean 4 formalization of *Proper splittings of Hilbert space operators* by Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`, *Journal of Mathematical Analysis and Applications*, 2025, DOI: https://doi.org/10.1016/j.jmaa.2024.129093).

## Scope

- **Source text**: `main.tex` (`arXiv:2403.10247v1`), Sections 1–7, including Section 6.1 on symmetric frame approximations.
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2403_10247` and are built over canonical Hilbert-space, operator-algebra, spectral-calculus, polar-decomposition, Moore–Penrose, Douglas-factorization, group-inverse, operator-order, and Hilbert-frame types.
- **Source discrepancies**: Three compiled statements in `arXiv:2403.10247v1` are mathematically false under the paper's standing assumptions. Each is documented with a verified Hilbert-space counterexample and sharp repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Coverage in `arXiv:2403.10247v1` |
| --- | --- |
| [`Papers/arxiv_2403_10247.lean`](Papers/arxiv_2403_10247/) | Top-level export importing all nine paper submodules |
| [`Papers/arxiv_2403_10247/Defs.lean`](Papers/arxiv_2403_10247/Defs.lean) | Range projections `P_T` and `P_{T*}`, real spectral radius, closed-complement reduced solutions, product classes `𝒫 · ℒ^h`, `𝒫 · ℒ^+`, `𝒫 · 𝒫`, and definitions of general, polar, `Q_T`, group, Moore–Penrose, and projection proper splittings |
| [`Papers/arxiv_2403_10247/Preliminaries.lean`](Papers/arxiv_2403_10247/Preliminaries.lean) | Section 2: Douglas' theorem and repaired squared-norm infimum formulas, Moore–Penrose characterizations and reverse-order law, Loewner-order antitonicity and Baksalary–Liski–Trenkler criterion, group-inverse and EP characterizations, polar decomposition uniqueness, and star/minus/sharp order characterizations |
| [`Papers/arxiv_2403_10247/GeneralSplitting.lean`](Papers/arxiv_2403_10247/GeneralSplitting.lean) | Section 3: iterative convergence `X_{k+1} = Y_M X_k + Z_M` iff `ρ(U⁺ V) < 1`, complement independence, closedness and resolvent identity `T⁺ = (I - U⁺ V)⁻¹ U⁺`, Proposition 3.5 / Theorem 3.7 counterexample and sharp positivity splits, and compact convergence equivalences |
| [`Papers/arxiv_2403_10247/PolarSplitting.lean`](Papers/arxiv_2403_10247/PolarSplitting.lean) | Section 4 (Definition 4.1 through Remark 4.7): algebraic and norm identities for the polar splitting `T = U_T - V`, repaired Proposition 4.2(3) positivity equivalence, convergence criterion `‖T‖ < 2`, star-order monotonicity and spectral-radius bounds, and `ℂ³` separation examples for the minus and sharp orders |
| [`Papers/arxiv_2403_10247/SplitAndInduced.lean`](Papers/arxiv_2403_10247/SplitAndInduced.lean) | Sections 5 and 7: `Q_T`- and group proper splittings for split operators, split-operator characterizations of `𝒫 · ℒ^h`, `𝒫 · ℒ^+`, and `𝒫 · 𝒫`, star/sharp-order inheritance, and induced splittings under right multiplication by invertible or unitary operators and unitary conjugation |
| [`Papers/arxiv_2403_10247/HermitianSplitting.lean`](Papers/arxiv_2403_10247/HermitianSplitting.lean) | Section 6 (Definition 6.1 through Proposition 6.15): Moore–Penrose and projection proper splittings for closed-range Hermitian operators, modulus-splitting positivity rigidity, spectral-radius comparisons, induced splittings in `𝒫 · ℒ^h` and `𝒫 · ℒ^+`, and star/sharp/minus inheritance |
| [`Papers/arxiv_2403_10247/ProjHermitianDilation.lean`](Papers/arxiv_2403_10247/ProjHermitianDilation.lean) | Section 4 (Proposition 4.8 and supporting dilation machinery): lower dilation norm bound, forward polar convergence transfer, orthogonal direct-sum decompositions, Borel spectral-threshold splitting, and minimum-norm self-adjoint dilations in `𝒫 · ℒ^h` |
| [`Papers/arxiv_2403_10247/ProjHermitianPolar.lean`](Papers/arxiv_2403_10247/ProjHermitianPolar.lean) | Section 4 (Proposition 4.8): invertible closed-range self-adjoint dilations of norm `< 2` via two-stage Schur-complement perturbations and the polar proper splitting convergence equivalence for `𝒫 · ℒ^h` |
| [`Papers/arxiv_2403_10247/SymmetricFrames.lean`](Papers/arxiv_2403_10247/SymmetricFrames.lean) | Subsection 6.1: compactness equivalences for the polar splitting and iterative proper-splitting convergence to the adjoint synthesis operator of the Frank–Paulsen–Tiballi symmetric frame approximation |

Paper-independent operator-algebra prerequisites added in `PaperLib` alongside this formalization live in `PaperLib.Analysis.InnerProductSpace.GroupInverse`, `PaperLib.Analysis.InnerProductSpace.OperatorOrder`, and `PaperLib.Analysis.InnerProductSpace.MoorePenroseOrder`.

## Formalization Notes

1. **Section 2 (Douglas' norm formula)**: Printed `‖X_r‖ = inf {λ : S S* ≤ λ T T*}` omits the square on `‖X_r‖` (counterexample `T = I, S = 2 I` on `ℂ¹`) and `λ ≥ 0` (when `S = T = 0`). Verified counterexample and repaired formulas `‖X_r‖^2 = inf {λ ≥ 0 : S S* ≤ λ T T*}` and `‖X_r‖ = inf {λ ≥ 0 : S S* ≤ λ^2 T T*}` in [`Papers/arxiv_2403_10247/Preliminaries.lean`](Papers/arxiv_2403_10247/Preliminaries.lean).
2. **Section 3 (Proposition 3.5 and Theorem 3.7)**: Counterexample `T = I, U = -I, V = -2 I` on `ℂ¹` satisfies `(2)`, `(5)`, `(6)`, and compactness of `U⁺ V`, while failing `(1)`, `(3)`, `(4)` and diverging with `ρ(U⁺ V) = 2 ≠ 2 / 3`. Split sharply into upper and lower triples, full equivalence under `0 ≤ U⁺ T`, and convergence under `0 ≤ T⁺ V` (or `0 ≤ U⁺ T` and `0 ≤ U⁺ V`) in [`Papers/arxiv_2403_10247/GeneralSplitting.lean`](Papers/arxiv_2403_10247/GeneralSplitting.lean).
3. **Section 4 (Proposition 4.2(3))**: Printed `(P_T - |T*|)^2 ≤ λ (|T*| - P_T)` reverses the sign of `U_T V* = P_T - |T*|`; refuted at `T = (1/2) I` on `ℂ¹` and repaired to `(P_T - |T*|)^2 ≤ λ (P_T - |T*|)` in [`Papers/arxiv_2403_10247/PolarSplitting.lean`](Papers/arxiv_2403_10247/PolarSplitting.lean).

### 1. Section 2 — Unsquared Scalar in Douglas' Reduced-Solution Norm Formula

- **Compiled location**: `main.tex`, Section 2 (*Preliminaries*, Douglas' Theorem, lines 172–182, specifically line 181).
- **Printed statement**: For $S, T \in \mathcal{L}(\mathcal{H})$ with $\mathcal{R}(S) \subseteq \mathcal{R}(T)$, the Douglas reduced solution $X_r$ of $T X = S$ is stated to satisfy
  $$\|X_r\| = \inf \{\lambda : S S^* \leq \lambda T T^*\}.$$
- **Discrepancy**: In the Gram-operator formulation $S S^* \leq \lambda T T^*$, the optimal constant $\lambda \geq 0$ equals $\|X_r\|^2$ rather than $\|X_r\|$ (and when $S = T = 0$, the set of real $\lambda$ without $\lambda \geq 0$ is unbounded below). On the Hilbert space $\mathcal{H} = \mathbb{C}^1$ (`EuclideanSpace ℂ (Fin 1)`) with $T = I$ and $S = 2 I$, one has $\mathcal{R}(S) \subseteq \mathcal{R}(T)$, $X_r = 2 I$, and $\|X_r\| = 2$, whereas $\{ \lambda \in \mathbb{R} : S S^* \leq \lambda T T^* \} = [4, \infty)$ has infimum $4 \neq 2$.
- **Verified counterexample**: `Papers.arxiv_2403_10247.douglas_norm_formula_erratum_counterexample` (`Papers/arxiv_2403_10247/Preliminaries.lean`).
- **Repaired statements**:
  - `Papers.arxiv_2403_10247.opNorm_sq_rightFactorThru_eq_sInf`: $\|X_r\|^2 = \inf \{\lambda \geq 0 : S S^* \leq \lambda T T^*\}$.
  - `Papers.arxiv_2403_10247.opNorm_rightFactorThru_eq_sInf_sq`: $\|X_r\| = \inf \{\lambda \geq 0 : S S^* \leq \lambda^2 T T^*\}$.

### 2. Section 3 — Positivity Equivalences and Compact Convergence Criterion for General Proper Splittings

- **Compiled location**: `main.tex`, Section 3 (*Proper splittings of operators and an iterative process*), Proposition 3.5 (lines 335–363) and Theorem 3.7 (lines 383–394).
- **Printed statements**:
  - Proposition 3.5 states that for a closed-range operator $T \in \mathcal{L}(\mathcal{H})$ and a proper splitting $T = U - V$, the six conditions (1) $T^\dagger V \in \mathcal{L}^+$, (2) $U^\dagger V \in \mathcal{L}^+$, (3) $0 \leq U^\dagger V \leq P_{V^*}$, (4) $0 \leq U^\dagger T \leq P_{T^*}$, (5) $U X = V$ has a positive solution, and (6) $U^\dagger T \in \mathcal{L}^h$ with $(P_{T^*} - U^\dagger T)^2 \leq \lambda (P_{T^*} - U^\dagger T)$ for some $\lambda \geq 0$ are all equivalent.
  - Theorem 3.7 states that if $T = U - V$ is a proper splitting of a closed-range operator $T$ and $U^\dagger V \in \mathcal{L}^+ \cap \mathcal{K}$, then the proper splitting converges and $\rho(U^\dagger V) = \frac{\rho(T^\dagger V)}{1 + \rho(T^\dagger V)} < 1$.
- **Discrepancy**: In the proof of `(2) → (1)` in Proposition 3.5 (line 347), $0 \leq U^\dagger V = P_{T^*} - U^\dagger T$ yields $U^\dagger T \leq P_{T^*}$, which does not force $0 \leq U^\dagger T$ when $U^\dagger T$ has negative spectrum; Theorem 2.3 applies only to positive operators in $\mathcal{L}^+$. On $\mathcal{H} = \mathbb{C}^1$ (`EuclideanSpace ℂ (Fin 1)`), $T = I$, $U = -I$, and $V = -2 I$ form a proper splitting of the closed-range operator $T$ with $U^\dagger V = 2 I \in \mathcal{L}^+ \cap \mathcal{K}$, positive solution $X = 2 I$ to $U X = V$, and $(P_{T^*} - U^\dagger T)^2 = 4 I \leq 2 (2 I)$, so (2), (5), and (6) as well as the hypotheses of Theorem 3.7 hold; however, $T^\dagger V = -2 I \notin \mathcal{L}^+$, $U^\dagger T = -I \not\geq 0$, $U^\dagger V = 2 I \not\leq I = P_{V^*}$, the splitting diverges ($\rho(U^\dagger V) = 2 \geq 1$), and $\rho(U^\dagger V) = 2 \neq \frac{2}{1 + 2} = \frac{2}{3}$.
- **Verified counterexample**: `Papers.arxiv_2403_10247.prop_3_5_and_thm_3_7_erratum_counterexample` (`Papers/arxiv_2403_10247/GeneralSplitting.lean`).
- **Repaired statements**:
  - `Papers.arxiv_2403_10247.properSplitting_pos_upper_tfae`: equivalence of the stronger triple `(1) ↔ (3) ↔ (4)`.
  - `Papers.arxiv_2403_10247.properSplitting_pos_lower_tfae`: equivalence of the weaker triple `(2) ↔ (5) ↔ (6)`.
  - `Papers.arxiv_2403_10247.properSplitting_pos_imp_lower`: unconditional implication `(1) → (2)`.
  - `Papers.arxiv_2403_10247.properSplitting_pos_all_six_tfae_of_nonneg_moorePenrose_comp`: full six-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4) ↔ (5) ↔ (6)` under the additional hypothesis $0 \leq U^\dagger T$.
  - `Papers.arxiv_2403_10247.properSplittingConverges_of_nonneg_of_isCompactOperator` and `Papers.arxiv_2403_10247.properSplittingConverges_of_nonneg_moorePenrose_comp_of_isCompactOperator`: convergence and exact spectral-radius identity $\rho(U^\dagger V) = \frac{\rho(T^\dagger V)}{1 + \rho(T^\dagger V)} < 1$ when $U^\dagger V \in \mathcal{K}$ and either $T^\dagger V \in \mathcal{L}^+$ or both $U^\dagger V \in \mathcal{L}^+$ and $U^\dagger T \in \mathcal{L}^+$.

### 3. Section 4 — Transposed Sign on the Right-Hand Side of Proposition 4.2(3)

- **Compiled location**: `main.tex`, Section 4 (*The polar proper splitting*), Proposition 4.2 (lines 411–426, specifically lines 416 and 425).
- **Printed statement**: Item (3) of Proposition 4.2 writes $(P_T - |T^*|)^2 \leq \lambda (|T^*| - P_T)$ for some $\lambda \geq 0$ as equivalent to (1) $U_T^* V \in \mathcal{L}^+$ and (2) $\|T\| \leq 1$.
- **Discrepancy**: Because $V = U_T - T$ and $T = |T^*| U_T$, the product $U_T V^* = U_T (U_T^* - T^*) = P_T - |T^*|$ has the opposite sign from $|T^*| - P_T$ in line 425. On $\mathcal{H} = \mathbb{C}^1$ (`EuclideanSpace ℂ (Fin 1)`) with $T = \frac{1}{2} I$, $T$ has closed range, $\|T\| = \frac{1}{2} \leq 1$, and $U_T^* V = \frac{1}{2} I \in \mathcal{L}^+$, whereas $(P_T - |T^*|)^2 = \frac{1}{4} I > 0$ and $\lambda (|T^*| - P_T) = -\frac{\lambda}{2} I \leq 0$ for every $\lambda \geq 0$.
- **Verified counterexample**: `Papers.arxiv_2403_10247.polar_splitting_pos_erratum_counterexample` (`Papers/arxiv_2403_10247/PolarSplitting.lean`).
- **Repaired statement**: `Papers.arxiv_2403_10247.polarSplitting_pos_tfae`: equivalence of (1) $U_T^* V \in \mathcal{L}^+$, (2) $\|T\| \leq 1$, and (3) $(P_T - |T^*|)^2 \leq \lambda (P_T - |T^*|)$ for some $\lambda \geq 0$.

## Source & Attribution

- **Title**: Proper splittings of Hilbert space operators
- **Authors / Creators**: Guillermina Fongi, María Celeste Gonzalez
- **Copyright**: Copyright © 2024 Guillermina Fongi, María Celeste Gonzalez
- **Source**: `arXiv:2403.10247v1` (https://arxiv.org/abs/2403.10247); published in *Journal of Mathematical Analysis and Applications* (2025), DOI: https://doi.org/10.1016/j.jmaa.2024.129093
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer**: Distributed on an "AS IS" basis without warranties or representations of any kind, per CC BY 4.0 §5 (Disclaimer of Warranties and Limitation of Liability).
- **Modification notice**: This repository is an AI-generated Lean 4 formalization and documentation adapted from the `arXiv:2403.10247v1` preprint. Mathematical definitions, statements, and proofs were translated and formalized in Lean 4, and three source discrepancies were documented and repaired in [Formalization Notes](#formalization-notes).
- **Non-endorsement**: No endorsement of this adaptation or its authors by the original paper authors or publisher is implied.

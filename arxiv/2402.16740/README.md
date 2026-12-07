# Formalization of *Decoherence Implies Information Gain* (`arXiv:2402.16740v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three remark-level statement discrepancies identified during formalization of Dorje C. Brody and Lane P. Hughston, *"Decoherence Implies Information Gain"* (`arXiv:2402.16740v2`, `main.tex`). None of these discrepancies affects Propositions 1–4 under the paper's standing assumptions; in each case we document the compiled source statement, give an explicit Lean-verified counterexample satisfying the relevant assumptions, and prove the sharp equivalence in Lean.

---

### 1. Equality Condition in the Cauchy–Schwarz Inequality for $\mathbb{E}[|XY|]$

- **Source location**: `main.tex` (`arXiv:2402.16740v2`), lines 246–252.
- **Source statement**: For $X, Y \in \mathcal{L}^2$, the paper writes
  $$|\mathbb{E}[XY]| \le \mathbb{E}[|XY|] \le \|X\|_2 \|Y\|_2,$$
  "with equality on the right if and only if $X$ and $Y$ are linearly dependent."
- **Note**: Linear dependence of $X$ and $Y$ (almost surely) is necessary and sufficient for equality between the outer terms $|\mathbb{E}[XY]| = \|X\|_2 \|Y\|_2$, whereas equality on the right, $\mathbb{E}[|XY|] = \|X\|_2 \|Y\|_2$, holds if and only if $|X|$ and $|Y|$ are linearly dependent almost surely. Notice that Propositions 1 and 2 in the paper apply this inequality only to the nonnegative random variables $\sqrt{\pi_i}$ and $\sqrt{\pi_j}$, for which $|\sqrt{\pi_i}| = \sqrt{\pi_i}$, so the main arguments are unaffected.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2402_16740/Inequalities.lean`)**:
  - Counterexample: [`exists_counterexample_cauchySchwarz_abs_eq`](Papers/arxiv_2402_16740/Inequalities.lean) constructs $X \equiv 1$ and $Y(\mathrm{true}) = 1, Y(\mathrm{false}) = -1$ on a fair Bernoulli space (`Bool`); both lie in $L^2$, they are almost surely linearly independent, yet $\mathbb{E}[|XY|] = 1 = \|X\|_2 \|Y\|_2$.
  - Sharp characterizations: [`abs_integral_mul_eq_l2Norm_mul_iff`](Papers/arxiv_2402_16740/Inequalities.lean) characterizes $|\mathbb{E}[XY]| = \|X\|_2 \|Y\|_2$ by almost-sure linear dependence of $X$ and $Y$, while [`integral_abs_mul_eq_l2Norm_mul_iff`](Papers/arxiv_2402_16740/Inequalities.lean) characterizes $\mathbb{E}[|XY|] = \|X\|_2 \|Y\|_2$ by almost-sure linear dependence of $|X|$ and $|Y|$.

---

### 2. Equality Condition in the Complex Expectation Triangle Inequality

- **Source location**: `main.tex` (`arXiv:2402.16740v2`), lines 277–281.
- **Source statement**: For any complex-valued random variable $Z$ with integrable real and imaginary parts, the paper states
  $$\mathbb{E}[|Z|] \ge |\mathbb{E}[Z]|,$$
  "with equality only if $Z$ is constant."
- **Note**: By the equality case of the complex triangle inequality, $\mathbb{E}[|Z|] = |\mathbb{E}[Z]|$ holds if and only if either $Z = 0$ almost surely or $Z = |Z| u$ almost surely for a fixed unit complex number $u \in \mathbb{C}$ ($|u| = 1$). In particular, any nonnegative (or fixed-ray) integrable random variable with nonconstant modulus attains equality.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2402_16740/Inequalities.lean`)**:
  - Counterexample: [`exists_counterexample_complex_jensen_eq_nonconst`](Papers/arxiv_2402_16740/Inequalities.lean) constructs $Z(\mathrm{true}) = 1$, $Z(\mathrm{false}) = 2$ on a fair Bernoulli space (`Bool`), which is integrable and not almost surely constant, yet $|\mathbb{E}[Z]| = 3/2 = \mathbb{E}[|Z|]$.
  - Sharp characterization: [`norm_integral_eq_integral_norm_iff`](Papers/arxiv_2402_16740/Inequalities.lean) proves the exact equivalence $|\mathbb{E}[Z]| = \mathbb{E}[|Z|] \iff (\mathbb{E}[Z] = 0 \land Z = 0\text{ a.e.}) \lor (\exists u, \|u\| = 1 \land Z = |Z| u\text{ a.e.})$.

---

### 3. Equality Under Independence of $\{\pi_i\}$ and $\{\phi_i\}$

- **Source location**: `main.tex` (`arXiv:2402.16740v2`), lines 294–295 (referring to `\label{inequality for matrix elements of state}`, lines 284–287).
- **Source statement**: Following the bound $|\rho_{ij}| \le \mathbb{E}\!\left[|\sqrt{\pi_i \pi_j}\, e^{\mathrm{i}(\phi_i - \phi_j)}|\right] = \mathbb{E}[\sqrt{\pi_i \pi_j}]$, the paper remarks: "If $\{\pi_i\}$ and $\{\phi_i\}$ are independent, then the leftmost inequality of \eqref{inequality for matrix elements of state} is an equality, but we still obtain \eqref{basic inequality} for $i \neq j$."
- **Note**: Under independence of the families $\{\pi_i\}$ and $\{\phi_i\}$, the matrix element factors as $\rho_{ij} = \mathbb{E}[\sqrt{\pi_i \pi_j}] \cdot \mathbb{E}[e^{\mathrm{i}(\phi_i - \phi_j)}]$, so $|\rho_{ij}| = \mathbb{E}[\sqrt{\pi_i \pi_j}] \cdot |\mathbb{E}[e^{\mathrm{i}(\phi_i - \phi_j)}]|$. Since $|\mathbb{E}[e^{\mathrm{i}(\phi_i - \phi_j)}]| \le 1$ with equality if and only if $e^{\mathrm{i}(\phi_i - \phi_j)}$ is almost surely constant, independence alone gives $|\rho_{ij}| = \mathbb{E}[\sqrt{\pi_i \pi_j}]$ if and only if $\mathbb{E}[\sqrt{\pi_i \pi_j}] = 0$ or $e^{\mathrm{i}(\phi_i - \phi_j)}$ is almost surely constant. When the phase difference $\phi_i - \phi_j$ varies non-trivially modulo $2\pi$, the leftmost inequality remains strict even under independence.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2402_16740/SpecialCases.lean`)**:
  - Counterexample: [`exists_counterexample_indep_phases_strict`](Papers/arxiv_2402_16740/SpecialCases.lean) constructs on `Bool × Bool` (product of two fair Bernoulli coins) strictly positive probabilities $\pi_0 \in \{1/4, 3/4\}$, $\pi_1 = 1 - \pi_0$ (depending only on the first coordinate, satisfying `IsProbDist`, `AeLinIndep`, and $\mathbb{E}[\pi_k] = 1/2$) and independent phases $\phi_0 \in \{0, \pi\}$, $\phi_1 = 0$ (depending only on the second coordinate), for which $|\rho_{01}| = 0 < \sqrt{3}/4 = \mathbb{E}[\sqrt{\pi_0 \pi_1}]$.
  - Sharp factorization and equality characterization: [`indep_meanDensityMatrix_eq_mul`](Papers/arxiv_2402_16740/SpecialCases.lean), [`indep_meanDensityMatrix_norm_eq`](Papers/arxiv_2402_16740/SpecialCases.lean), and [`indep_meanDensityMatrix_norm_eq_left_iff`](Papers/arxiv_2402_16740/SpecialCases.lean).

## Source & Attribution

- **Title**: *Decoherence Implies Information Gain*
- **Author(s)**: Dorje C. Brody, Lane P. Hughston
- **Copyright**: Copyright © 2024 Dorje C. Brody, Lane P. Hughston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16740 (`arXiv:2402.16740v2`); DOI: https://doi.org/10.1103/PhysRevResearch.7.L012040; Physical Review Research 7, L012040 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Verification Scope

This directory contains a formalization in Lean 4 of Dorje C. Brody and Lane P. Hughston, *"Decoherence Implies Information Gain"* (`arXiv:2402.16740v2`, `main.tex`). All definitions, theorems, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external theorems, or open conjectures. All Lean declarations live strictly inside `namespace Papers.arxiv_2402_16740`.

### Formalized Results

1. **Quantum states, density matrices, and unrecorded measurements (`Basic.lean`)**:
   - Nondegenerate observable `observableOp b x` with real eigenvalues `x` in an orthonormal eigenbasis `b`, pure-state expansion `stateVector b p θ`, pure-state density matrix `pureDensityMatrix b ψ`, and ensemble mean density matrix `meanDensityMatrix b π φ P`.
   - Verification that `stateVector b p θ` is normalized when `p` is a finite probability distribution (`isNormalizedState_stateVector`), `pureDensityMatrix` and `meanDensityMatrix` are genuine density matrices (`isDensityMatrix_pureDensityMatrix`, `isDensityMatrix_meanDensityMatrix`), expectation values match matrix traces (`expectationValue_eq_re_trace_mul_pureDensityMatrix`, `integral_expectationValue_eq_re_trace_mul_meanDensityMatrix`), and `vonNeumannEntropy_pureDensityMatrix_eq_zero` gives $H_0^{\mathrm{vN}} = 0$.
   - Projective measurement without outcome recording (`measurement_meanDensityMatrix_eq_diagonal`, `vonNeumannEntropy_measurement_meanDensityMatrix`, `vonNeumannEntropy_measurement_meanDensityMatrix_pos`): the post-measurement mean density matrix is diagonal in the observable eigenbasis and has von Neumann entropy equal to the Shannon entropy $-\sum_k p_k \log p_k$ (strictly positive when $\forall k, p_k < 1$).

2. **Analytic and probabilistic inequalities (`Inequalities.lean`)**:
   - Almost-sure linear independence `AeLinIndep π P`, equivalence with linear independence in $L^2(\mathbb{R}, P)$ (`aeLinIndep_iff_linearIndependent_toLp`), and equivalence for two random probabilities summing to $1$ with neither being almost surely constant (`aeLinIndep_fin_two_iff_not_ae_const`).
   - $L^2$ Cauchy–Schwarz inequalities over `ProbabilityTheory.l2Norm` (`abs_integral_mul_le_integral_abs_mul`, `ProbabilityTheory.integral_abs_mul_le_l2Norm_mul`, `l2Norm_sqrt`), exact equality characterizations (`abs_integral_mul_eq_l2Norm_mul_iff`, `integral_abs_mul_eq_l2Norm_mul_iff`), and strict inequality for square roots of linearly independent nonnegative variables (`integral_sqrt_mul_lt_sqrt_integral_mul`).
   - Complex expectation triangle inequality (`norm_integral_le_integral_norm_complex`) and its ray equality characterization (`norm_integral_eq_integral_norm_iff`).
   - Strict Jensen inequalities for $x \mapsto x^2$, $x \mapsto x \log x$, and `Real.negMulLog` (`sq_integral_lt_integral_sq`, `integral_mul_log_gt_of_not_ae_const`, `integral_negMulLog_lt_of_not_ae_const`).

3. **Propositions 1–4 (`Propositions.lean`)**:
   - Conditional probability random variables `condProbRV P mI X x` with measurability, integrability, almost-sure probability-distribution law (`ae_isProbDist_condProbRV`), and the tower property $\mathbb{E}[\pi_k] = p_k$ (`integral_condProbRV_eq`).
   - Equivalence of `AeLinIndep (condProbRV P mI X x) P` and non-independence of $\mathscr{I}$ and $X$ for two-level systems (`aeLinIndep_condProbRV_fin_two_iff_not_indep`).
   - **Proposition 1** (`proposition1`, `proposition1_decoherence`, `proposition1_fin_two`): conditioning on an informative $\sigma$-algebra yields $|\rho_{ij}| \le \mathbb{E}[\sqrt{\pi_i \pi_j}] < \sqrt{p_i p_j} = |r_{ij}|$ for $i \neq j$. Note that for general finite dimension $n$, the standing linear-independence assumption (`AeLinIndep`) from line 228 is passed explicitly; for two-level observables (`Fin 2`), it is derived directly from non-independence of $\mathscr{I}$ and $X$.
   - **Proposition 2** (`proposition2`, `proposition2_decoherence`): any random state transformation conserving diagonal probabilities in expectation ($\mathbb{E}[\pi_k] = p_k$) with linearly independent $\{\pi_k\}$ exhibits strict off-diagonal decoherence.
   - **Proposition 3** (`proposition3`, `proposition3_expectationValue_sub_sq`): under the same hypotheses for a nondegenerate observable on a nontrivial Hilbert space, expected observable variance strictly decreases.
   - **Proposition 4** (`proposition4`): under the same hypotheses, expected Shannon entropy in the decoherence basis strictly decreases ($\mathbb{E}[H^{\mathrm{Shan}}(\pi)] < H^{\mathrm{Shan}}(p)$).

4. **Special regimes, von Neumann monotonicity, and joint non-vacuity (`SpecialCases.lean`)**:
   - Non-decrease of von Neumann entropy after random pure-state transformation (`vonNeumannEntropy_pureDensityMatrix_le_meanDensityMatrix`).
   - Independent probabilities and phases (`indep_meanDensityMatrix_eq_mul`, `indep_meanDensityMatrix_norm_eq`, `indep_meanDensityMatrix_norm_eq_left_iff`).
   - Maximal information $\sigma[X] \le \mathscr{I}$ (`maximalInfo_condProbRV_eq_indicator`, `maximalInfo_meanDensityMatrix_offDiag_eq_zero`), where off-diagonal elements vanish.
   - Almost surely constant probabilities with random phases (`const_prob_sqrt_integral_eq`, `const_prob_random_phase_decoherence`, `const_prob_random_phase_decoherence_of_not_ae_const`, `const_prob_variance_and_entropy_eq`): decoherence occurs from phase averaging while expected variance and Shannon entropy remain unchanged.
   - Concrete joint non-vacuity witness (`exists_joint_nonvacuity_witness`) on `EuclideanSpace ℂ (Fin 2)` and `Bool × Bool`, simultaneously realizing every hypothesis and strict conclusion of Propositions 1–4.
   - Explicit counterexamples for three remark-level overstatements (`exists_counterexample_cauchySchwarz_abs_eq`, `exists_counterexample_complex_jensen_eq_nonconst`, `exists_counterexample_indep_phases_strict`), documented in `## Formalization Notes`.

## Module Map

| File | Description |
|:--- |:--- |
| [`Papers/arxiv_2402_16740.lean`](Papers/arxiv_2402_16740/) | Root export umbrella (`Papers.arxiv_2402_16740`) |
| [`Papers/arxiv_2402_16740/Basic.lean`](Papers/arxiv_2402_16740/Basic.lean) | Observables, pure/mean density matrices, unrecorded measurement entropy |
| [`Papers/arxiv_2402_16740/Inequalities.lean`](Papers/arxiv_2402_16740/Inequalities.lean) | `AeLinIndep`, $L^2$ Cauchy–Schwarz, complex Jensen, strict entropy Jensen |
| [`Papers/arxiv_2402_16740/Propositions.lean`](Papers/arxiv_2402_16740/Propositions.lean) | Conditional probabilities `condProbRV` and Propositions 1–4 |
| [`Papers/arxiv_2402_16740/SpecialCases.lean`](Papers/arxiv_2402_16740/SpecialCases.lean) | Special regimes, phase-independence counterexample, joint non-vacuity witness |
| `## Formalization Notes` | Statement clarifications, adjusted formulations, and Lean-verified counterexamples |

## Canonical Upstream Carriers Used

- Hilbert space & orthonormal eigenbasis: `OrthonormalBasis ι ℂ H`, `EuclideanSpace.basisFun` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- Quantum observables, expectation, variance, normalized states: `QuantumInformation.IsNormalizedState`, `QuantumInformation.expectationValue`, `QuantumInformation.variance` (`PaperLib.LinearAlgebra.QuantumInformation.Basic`).
- Density matrices & von Neumann entropy: `Matrix.pureVecDensity`, `Matrix.isDensityMatrix_pureVecDensity`, `Matrix.vonNeumannEntropy_pureVecDensity`, `Matrix.IsDensityMatrix` (`PaperLib.InformationTheory.QuantumEntropy.Bipartite`), `Matrix.vonNeumannEntropy` (`TauCeti.Analysis.Matrix.Entropy`), `cfc` (`TauCeti.Analysis.Matrix.FunctionalCalculus`).
- Finite probability distributions, $L^2$ norm, & Shannon entropy: `ProbabilityTheory.IsProbDist` (`PaperLib.Probability.ProbabilityMassFunction.Basic`), `ProbabilityTheory.l2Norm`, `ProbabilityTheory.integral_abs_mul_le_l2Norm_mul` (`PaperLib.Probability.EmpiricalProcess.L2Bracketing`), `InformationTheory.finiteShannonEntropy` (`PaperLib.InformationTheory.Entropy.Tsallis`).
- Probability & convexity: `MeasureTheory.condExp`, `ProbabilityTheory.Indep`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.bernoulliMeasure`, `StrictConvexOn.ae_eq_const_or_map_average_lt`, `Real.strictConvexOn_mul_log`, `Real.strictConcaveOn_negMulLog`.

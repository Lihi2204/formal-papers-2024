# Fully Coupled Nonlinear FBS$\bigtriangleup$Es: Solvability and LQ Control Insights (`arXiv:2410.01749`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang, *Fully Coupled Nonlinear FBS$\bigtriangleup$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749v2`, first submitted October 2024, revised 2025-07-31; compiled source `FBSDE2500801new.tex`), exported via [`Papers/arxiv_2410_01749.lean`](Papers/arxiv_2410_01749/) inside `namespace Papers.arxiv_2410_01749`.

## Formalization Scope

- **Axioms**: Every theorem and counterexample is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero external axiomatized pillars.
- **Coverage**: Formalizes every compiled mathematical definition, assumption, lemma, remark, and theorem across Sections 2–4 (`sec:2`, `sec:3`, `sec:4` of `FBSDE2500801new.tex`), built directly on Mathlib's canonical `EuclideanSpace ℝ (Fin n)`, `Matrix`, `ProbabilityTheory.Filtration`, `MeasureTheory.lpMeas`, `PiLp 2`, and `PMF` carriers. Section 1 (`sec:1`) is an expository introduction and Section 5 (`sec:5`) is a prose conclusion with no formal theorems.
- **Section 4.1 (`thm:4.1`) statement repair & disproof**: Verbatim Section 4.1 (`FBSDE2500801new.tex:1080, 1124–1136`) assumes $G \in L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$, under which the Hamiltonian system (`eq:4.6`) need not admit an $L^2$ solution; see [Formalization Notes](#formalization-notes) for full details. Both the literal disproof (`Papers.arxiv_2410_01749.flq_verbatim_L2_hypotheses`, `Papers.arxiv_2410_01749.flq_verbatim_L2_counterexample` in [`Errata.lean`](Papers/arxiv_2410_01749/Errata.lean)) and the sharp repaired theorem with $G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$ (`Papers.arxiv_2410_01749.flq_solvable_unique` in [`ForwardLQSolvability.lean`](Papers/arxiv_2410_01749/ForwardLQSolvability.lean)) are formally proved.
- **Assumption 4.2(i) (`ass:4.2`)**: The source phrase "$M$ is positive" for $M \in \mathbb{S}^n$ (`FBSDE2500801new.tex:1238`) is formalized as positive definiteness `M.PosDef` (`IsBackwardLQAss`), matching the uniqueness step at `FBSDE2500801new.tex:1327`.
- **Non-vacuity**: Joint satisfiability of all standing and theorem hypotheses on nontrivial systems with nonzero solutions is witnessed by `Papers.arxiv_2410_01749.nonvacuity_thm_3_1`, `Papers.arxiv_2410_01749.nonvacuity_flq_repaired`, and `Papers.arxiv_2410_01749.nonvacuity_blq` in [`Errata.lean`](Papers/arxiv_2410_01749/Errata.lean).

## Source & Attribution

- **Title**: *Fully Coupled Nonlinear FBS$\bigtriangleup$Es: Solvability and LQ Control Insights*
- **Author(s)**: Zhipeng Niu, Qingxin Meng, Xun Li, Maoning Tang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.01749 (`arXiv:2410.01749v2`, first submitted October 2024, revised 2025-07-31); arXiv math.OC (2024, revised 2025-07-31)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`MatrixBounds.lean`](Papers/arxiv_2410_01749/MatrixBounds.lean) | Euclidean matrix action (`euclMul`), Frobenius norm, positive-definite and coercive matrix inverse bounds, triple space norm (`tripleNorm`), and driver pairing (`driverInner`) |
| [`Spaces.lean`](Papers/arxiv_2410_01749/Spaces.lean) | Shifted filtration `shiftedFiltration`, unit-variance martingale differences (`IsMartingaleDiffSeq`), adapted $L^2$/$L^\infty$ spaces (`SliceL2`, `AdaptedPathL2`, `CoupledPathL2`, `PerturbationSpace`), `sliceZeroIso`, telescoping identity |
| [`StepOperators.lean`](Papers/arxiv_2410_01749/StepOperators.lean) | Conditional expectation (`condExpStepL2`), diffusive (`mdsDiffusiveStepL2`), and conditional covariance (`mdsCondCovStepL2`) operators, `liftLipschitzLpMeas`, and discrete Rademacher martingale witness |
| [`DifferenceEquations.lean`](Papers/arxiv_2410_01749/DifferenceEquations.lean) | Decoupled $\mathrm{S}\Delta\mathrm{E}$ (`eq:2.1`, `ass:2.1`, `lem:2.2`) and $\mathrm{BS}\Delta\mathrm{E}$ (`eq:2.6`, `ass:2.2`, `lem:2.3`) solvability and $L^2$ stability/growth bounds |
| [`LQVariational.lean`](Papers/arxiv_2410_01749/LQVariational.lean) | Random-matrix $L^\infty$ action and inverse adaptedness, quadratic-form coercivity (`quadFormIntegral`), and discrete stochastic summation by parts |
| [`DominationMonotonicity.lean`](Papers/arxiv_2410_01749/DominationMonotonicity.lean) | Assumptions 3.1–3.2 (`IsFBSDECoeff`, `IsDominationMonotone`) and Remark 3.1 symmetry/scaling reductions (`IsSymmetricDominationMonotone`, `IsDominationMonotoneScaled`) |
| [`HomotopySystem.lean`](Papers/arxiv_2410_01749/HomotopySystem.lean) | Fully coupled $\mathrm{FBS}\Delta\mathrm{E}$ (`eq:1.1`, `IsFBSDESolution`), homotopy system (`eq:3.8`–`eq:3.10`, `IsPerturbedFBSDESolution`), and unique solvability at $\alpha = 0$ |
| [`APrioriPairing.lean`](Papers/arxiv_2410_01749/APrioriPairing.lean) | Discrete pairing inequality (`eq:3.16`), Young bootstrap, homotopy slice bounds, and frozen-argument $\mathrm{S}\Delta\mathrm{E}$/$\mathrm{BS}\Delta\mathrm{E}$ adapters |
| [`APrioriEstimate.lean`](Papers/arxiv_2410_01749/APrioriEstimate.lean) | Uniform $L^2$ a priori stability estimate across $\alpha \in [0, 1]$ (`lem:3.2`, `eq:3.11`–`eq:3.12`) |
| [`ContinuationStep.lean`](Papers/arxiv_2410_01749/ContinuationStep.lean) | Fixed-step Banach contraction continuation lemma (`lem:3.3`) |
| [`Continuation.lean`](Papers/arxiv_2410_01749/Continuation.lean) | Method of continuation to $\alpha = 1$, Theorem 3.1 (`thm:3.1`, `eq:3.4`, `eq:3.6`), and Remark 3.1 solvability corollaries (`rmk:3.1`) |
| [`ForwardLQ.lean`](Papers/arxiv_2410_01749/ForwardLQ.lean) | Problem (FLQ) coefficients, Assumption 4.1 (`ass:4.1`), forward state (`eq:4.1`), quadratic cost (`eq:4.2`), Hamiltonian system (`eq:4.6`), and feedback formulas (`eq:4.7`–`eq:4.8`) |
| [`ForwardLQSolvability.lean`](Papers/arxiv_2410_01749/ForwardLQSolvability.lean) | Reduced $\mathrm{FBS}\Delta\mathrm{E}$ verification, Hamiltonian solvability, variational cost comparison (`eq:4.10`–`eq:411`), and repaired Theorem 4.1 (`thm:4.1`, `flq_solvable_unique`) |
| [`BackwardLQ.lean`](Papers/arxiv_2410_01749/BackwardLQ.lean) | Problem (BLQ) coefficients, Assumption 4.2 (`ass:4.2`), backward state (`eq:4.14`), cost (`eq:4.131`), Hamiltonian system (`eq:4.17`), variational comparison (`eq:4.19`–`eq:4.191`), and Theorem 4.2 (`thm:4.2`, `blq_solvable_unique`) |
| [`Errata.lean`](Papers/arxiv_2410_01749/Errata.lean) | Standing-hypothesis non-vacuity witnesses (`nonvacuity_thm_3_1`, `nonvacuity_flq_repaired`, `nonvacuity_blq`) and $G \in L^2 \setminus L^\infty$ disproof of verbatim Theorem 4.1 |

## Correspondence with Source Claims

| Source Label (`FBSDE2500801new.tex`) | Formal Declaration(s) (`Papers.arxiv_2410_01749.*`) |
| :--- | :--- |
| Section 2 (`sec:2:255–345`) | `shiftedFiltration`, `IsMartingaleDiffSeq`, `SliceL2`, `TerminalL2`, `AdaptedStepL2`, `AdaptedPathL2`, `AdmissibleControlL2`, `CoupledPathL2`, `DriverTupleL2`, `PerturbationSpace` |
| Assumption 2.1 (`ass:2.1:374–394`), Lemma 2.2 (`lem:2.2:396–414`) | `IsLipschitzSDEDriver`, `IsSDESolution`, `existsUnique_sde_solution`, `sde_solution_sq_integral_le`, `sde_solution_sub_sq_integral_le` |
| Assumption 2.2 (`ass:2.2:508–522`), Lemma 2.3 (`lem:2.3:523–545`) | `IsLipschitzBSDEDriver`, `IsBSDESolution`, `existsUnique_bsde_solution`, `bsde_solution_sq_integral_le`, `bsde_solution_sub_sq_integral_le` |
| System (`eq:1.1`, `sec:3:598–609`), Assumptions 3.1–3.2 (`ass:3.1`, `ass:3.2:612–661`) | `IsFBSDESolution`, `IsFBSDECoeff`, `IsDominationMonotone` |
| Remark 3.1 (`rmk:3.1:662–676`) | `IsDominationMonotoneScaled`, `IsSymmetricDominationMonotone`, `existsUnique_fbsdeSolution_of_scaled`, `existsUnique_fbsdeSolution_of_symmetric` |
| Theorem 3.1 (`thm:3.1:688–720`, `eq:3.4`, `eq:3.6`) | `existsUnique_fbsdeSolution`, `fbsdeSolution`, `fbsdeSolution_estimates_integral`, `fbsdeSolution_sq_integral_le`, `fbsdeSolution_sub_sq_integral_le` |
| Lemma 3.2 (`lem:3.2:783–798`, `eq:3.11`–`eq:3.12`) | `perturbedFBSDESolution_sub_sq_le`, `perturbedFBSDESolution_sub_sq_integral_le` |
| Lemma 3.3 (`lem:3.3:976–979`) | `existsUnique_perturbedFBSDESolution_step` |
| Assumption 4.1 (`ass:4.1:1097–1101`), Problem (FLQ) (`eq:4.1`–`eq:4.8`) | `IsForwardLQCoeff`, `IsForwardLQAss`, `flqState`, `flqCost`, `IsForwardLQHamiltonianTriple`, `flqOptimalInitialState`, `flqOptimalControl` |
| Theorem 4.1 (`thm:4.1:1080, 1124–1136`) — statement repair & disproof | Disproof (`G ∈ L²`): `flq_verbatim_L2_hypotheses`, `flq_verbatim_L2_counterexample`; Repair (`G ∈ L^∞`): `flq_solvable_unique` |
| Assumption 4.2 (`ass:4.2:1237–1241`), Problem (BLQ) (`eq:4.14`–`eq:4.18`), Theorem 4.2 (`thm:4.2:1254–1261`) | `IsBackwardLQCoeff`, `IsBackwardLQAss`, `blqState`, `blqCost`, `IsBackwardLQHamiltonianTriple`, `blqOptimalControl`, `blq_solvable_unique` |

## Formalization Notes

Notes on source discrepancies observed while formalizing Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang, *Fully Coupled Nonlinear FBS$\bigtriangleup$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749v2`, first submitted October 2024, revised 2025-07-31; `FBSDE2500801new.tex`).

### 1. Terminal Matrix Regularity in Problem (FLQ) / Theorem 4.1

- **Source location**: `FBSDE2500801new.tex` (line 1080, together with lines 1120–1136; `ass:4.1`, `eq:4.6`, `thm:4.1`, `arXiv:2410.01749v2`).
- **Discrepancy**: Section 4.1 introduces Problem (FLQ) with $G \in L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$ (line 1080) and invokes Assumption 3.2 and Theorem 3.1 (`thm:3.1`) on the reduced $\mathrm{FBS}\Delta\mathrm{E}$ whose terminal map is $\Phi(x) = G x$ (lines 1120–1122, 1141). However, Assumption 3.2 (`ass:3.2`, line 632) requires $G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{R}^{\tilde{m}\times n})$, and the uniform Lipschitz property of $\Phi(x) = Gx$ in Assumption 3.1(ii) (`ass:3.1`, line 623) likewise fails when $G \notin L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$. Under the literal $G \in L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$ hypothesis, the Hamiltonian system (`eq:4.6`) need not admit a solution in $N^2(\overline{\mathbb{T}}; \mathbb{R}^{2n})$.
- **Formal counterexample (standard Lean axioms only)**: Verified in [`Errata.lean`](Papers/arxiv_2410_01749/Errata.lean) by `Papers.arxiv_2410_01749.flq_verbatim_L2_hypotheses` and `Papers.arxiv_2410_01749.flq_verbatim_L2_counterexample` on the discrete probability space:
  - $\Omega = \mathbb{N} \times \{\mathrm{false}, \mathrm{true}\}$ with discrete $\sigma$-algebra and probability mass function $P(\{(j, s)\}) = \frac{63}{128} \cdot 64^{-j}$;
  - horizon $N = 1$, dimensions $n = m = 1$, $w_0(j, s) = (\pm 1)\sqrt{20/21}\,2^j$ (a unit-variance martingale difference sequence whose generated $\sigma$-algebra $\mathcal{F}_0$ is discrete);
  - coefficients $A = B = C = D = Q = 0$, $b = 0$, $\sigma_0 = e_0$, $M = 1$, $R = 1$, and $G(j, s) = 4^j \cdot 1 \in L^2(P; \mathbb{S}^1) \setminus L^\infty(P; \mathbb{S}^1)$ (strictly positive definite for every $\omega \in \Omega$).
  Every standing assumption and every clause of Assumption 4.1 (`ass:4.1`) holds, yet any candidate solution $(x, y)$ to (`eq:4.6`) satisfies $x_1 = w_0$ and $y_1 = G x_1 = 4^j w_0$, giving $\mathbb{E}[|y_1|^2] = \sum_{j=0}^\infty \frac{15}{16} = +\infty$ and contradicting $y_1 \in L^2(P)$.
- **Sharp repair**: Strengthening $G \in L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$ to $G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$ (`IsTerminalEssBounded ℱ P G` in `IsForwardLQCoeff`) places the reduced $\mathrm{FBS}\Delta\mathrm{E}$ within Assumptions 3.1 and 3.2 (scaled $\mu > 0, \nu = 0$), and every conclusion of Theorem 4.1 (`eq:4.6`, `eq:4.7`, `eq:4.8`, uniqueness, and optimality) is proved in `Papers.arxiv_2410_01749.flq_solvable_unique` (`ForwardLQSolvability.lean`), with non-vacuity witnessed by `Papers.arxiv_2410_01749.nonvacuity_flq_repaired`.

### 2. Assumption 4.2(i) Notation Note

- **Source location**: `FBSDE2500801new.tex` (line 1238, `ass:4.2`, together with line 1327).
- **Clarification**: Assumption 4.2(i) writes "$M$ is positive" for $M \in \mathbb{S}^n$, whereas the uniqueness proof (line 1327) explicitly invokes positive definiteness of $M$. In [`BackwardLQ.lean`](Papers/arxiv_2410_01749/BackwardLQ.lean), `IsBackwardLQAss` formalizes this clause as `M.PosDef`.

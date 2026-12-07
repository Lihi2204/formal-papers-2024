# Adaptive Dynamics for Individual Payoff Game-Theoretic Models of Vaccination

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nataliya A. Balabanova** and **Manh Hong Duong**, *"Adaptive dynamics for individual payoff game-theoretic models of vaccination"*, `arXiv:2411.09519v3` (2024).

## Formalization Notes

The notes below record statement and formula discrepancies identified in the compiled LaTeX source (`main.tex`) of Nataliya A. Balabanova and Manh Hong Duong, *"Adaptive dynamics for individual payoff game-theoretic models of vaccination"*, `arXiv:2411.09519v3` (submitted 14 November 2024), together with the corresponding Lean 4 counterexamples in `Papers/arxiv_2411_09519/Errata.lean` and amended statements in `Papers/arxiv_2411_09519/{Defs,Equilibria,Bifurcations,Examples}.lean`.

---

### 1. Focal Strategy Variable in Eq. (2.1) vs. Eq. (2.3)

- **Location**: `main.tex`, Section 2.1, Eq. (2.1) (line 76) vs. Eq. (2.3) (line 88) in `arXiv:2411.09519v3`.
- **Observation**: Eq. (2.1) writes the expected individual payoff as $E(P, p) = -r p - \pi(p)(1 - P)$ with lowercase population coverage $p$ in the first term, whereas substituting $p = \epsilon P + (1 - \epsilon) Q$ in Eq. (2.3) gives $E(P, \epsilon P + (1 - \epsilon) Q) = -r P - \pi(\epsilon P + (1 - \epsilon) Q)(1 - P)$ with the focal individual's strategy $P$ (matching Bauch and Earn, 2004, and yielding Eq. (2.6) upon differentiating with respect to $P$ at $P = Q$). Substituting $p = \epsilon P + (1 - \epsilon) Q$ into $-r p - \pi(p)(1 - P)$ instead produces $-\epsilon r P - (1 - \epsilon) r Q - \pi(p)(1 - P)$, whose selection gradient at $P = Q$ has leading term $-\epsilon r$ rather than $-r$.
- **Lean verification**: `Papers.arxiv_2411_09519.deriv_literal_generalPayoff_substitution` and `Papers.arxiv_2411_09519.literal_generalPayoff_substitution_ne_mutantPayoff` (`Errata.lean`).
- **Formalization**: `Papers.arxiv_2411_09519.expectedPayoff` (`Defs.lean`) is defined as `-r * P - π p * (1 - P)`, so `mutantPayoff` and `selectionGradient_mutantPayoff` match Eqs. (2.3)–(2.6) identically.

---

### 2. Boundary Endpoints in Standing Property 2 on $\pi(p)$

- **Location**: `main.tex`, Section 3, list of assumptions on $\pi(p)$, Property 2 (line 130) alongside Properties 4–5 (lines 132–133) and line 174 in `arXiv:2411.09519v3`.
- **Observation**: Property 2 states $0 < \pi(p) < 1$ when $p \in [0, 1]$ on the closed unit interval, while Property 4 stipulates $\pi(0) = 1$ and Property 5 stipulates $\pi(p) = 0$ for $p > p^{\ast}$ (with $\pi(1) = 0$ used in line 174). No function $\pi : \mathbb{R} \to \mathbb{R}$ can satisfy $0 < \pi(p) < 1$ at $p = 0$ together with $\pi(0) = 1$, or on $[0, 1]$ when $p^{\ast} < 1$ and $\pi(p) = 0$ for $p > p^{\ast}$.
- **Lean verification**: `Papers.arxiv_2411_09519.not_exists_pos_lt_one_on_Icc_and_apply_zero` and `Papers.arxiv_2411_09519.not_exists_pos_lt_one_on_Icc_and_eq_zero_of_gt` (`Errata.lean`).
- **Formalization**: `Papers.arxiv_2411_09519.IsVaccinationProbability` (`Defs.lean`) requires strict interior bounds $0 < \pi(p) < 1$ on the open pre-threshold interval $p \in (0, p^{\ast})$, together with $\pi(0) = 1$, monotonicity on $[0, 1]$, and $\pi(p) = 0$ for $p > p^{\ast}$ (from which $0 \le \pi(p) \le 1$ on $[0, 1]$ and $\pi(p) = 0$ on $[p^{\ast}, 1]$ follow).

---

### 3. Upper-Bound Preimage Expression in Theorem 3.1(ii) and Fixed-$\epsilon$ Limit in Remark 3.2

- **Location**: `main.tex`, Section 3, Theorem 3.1(ii) (lines 151 and 249–254) and Remark 3.2 (line 269) in `arXiv:2411.09519v3`.
- **Observation**:
  1. Theorem 3.1(ii) states that when $\pi$ is convex, the unique equilibrium $P_0$ lies in $[\pi^{-1}(r), \min\{p^{\ast}, (\pi')^{-1}((1 - r)/\epsilon)\}]$. In the proof (line 249), evaluating the decreasing auxiliary rational function $g(P)$ at $P = 0$ gives the valid inequality $\pi'(\bar{P}) = g(\bar{P}) \le g(0) = (1 - r)/\epsilon$. However, because $\pi$ is nonincreasing on $[0, 1]$, $\pi'(P) \le 0$ for all $P \in [0, 1]$, whereas $(1 - r)/\epsilon > 0$ for $r \in (0, 1)$ and $\epsilon > 0$. Consequently, $(1 - r)/\epsilon$ never lies in the image of $\pi'$ on $[0, 1]$ (nor on $\mathbb{R}$ for globally nonincreasing smooth convex $\pi$), so the preimage $(\pi')^{-1}(\{(1 - r)/\epsilon\}) \cap [0, 1]$ is empty. Moreover, negating the argument to $-(1 - r)/\epsilon$ does not yield a valid upper bound either: for the smooth convex vaccination probability `convexPayoff (1 / 2)` at $r = 1/10$ and $\epsilon = 1$, the unique $q \in [0, 1]$ with $\pi'(q) = -(1 - r)/\epsilon = -9/10$ satisfies $q < P_0$.
  2. Remark 3.2 notes that $P_0 \to 0$ as $r \to 1$. For a smooth convex vaccination probability $\pi$, $\pi'(0) < 0$, so at fixed $\epsilon \in (0, 1]$ and $r = 1$ we have $f(0) = -\epsilon \pi'(0) > 0 > -1 = f(p^{\ast})$; hence as $r \to 1^-$ with $\epsilon > 0$ held fixed, $P_0(r, \epsilon)$ converges to the unique root $P_1 \in (0, p^{\ast})$ of $\pi(P_1) - 1 = \epsilon \pi'(P_1)(1 - P_1)$ (consistent with Section 4.1, line 321) rather than to $0$, while $P_0 \to 0$ holds at $\epsilon = 0$ and jointly as $(r, \epsilon) \to (1^-, 0^+)$.
- **Lean verification**: `Papers.arxiv_2411_09519.deriv_preimage_one_sub_r_div_eps_empty_on_Icc`, `Papers.arxiv_2411_09519.deriv_convexPayoff_preimage_one_sub_r_div_eps_empty`, `Papers.arxiv_2411_09519.neg_one_sub_r_div_eps_preimage_lt_convexEquilibrium`, and `Papers.arxiv_2411_09519.not_tendsto_convexEquilibrium_convexPayoff_r_one_zero` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2411_09519.convexEquilibrium_mem_Icc_chordUpperBound` and `Papers.arxiv_2411_09519.convexEquilibrium_mem_Ico_pStar` prove $P_0 \in [\pi^{-1}(r), \bar{P}] \subset [\pi^{-1}(r), p^{\ast})$ where $\bar{P} \in (0, p^{\ast})$ is the unique root of Eq. (3.2) (`chordUpperBound`); `Papers.arxiv_2411_09519.tendsto_convexEquilibrium_r_one_zero_eps`, `Papers.arxiv_2411_09519.tendsto_convexEquilibrium_r_one_eps_zero`, and `Papers.arxiv_2411_09519.tendsto_convexEquilibrium_r_one_of_eps_pos` (`Equilibria.lean`) establish the exact $r \to 1^-$ limits.

---

### 4. Higher-Order Cubic Inflection Degeneracies in Lemma 3.4(1), Observation 4.1(1), and Lemma 4.4

- **Location**: `main.tex`, Section 3, Lemma 3.4(1) (line 282), Section 4.1, Observation 4.1(1) (line 316), and Section 4.2, Lemma 4.4 (line 440) in `arXiv:2411.09519v3`.
- **Observation**:
  1. Lemma 3.4(2) explicitly assumes that *all* equilibria are nondegenerate, whereas Lemma 3.4(1) states without that hypothesis that there can only be an odd number of nondegenerate equilibrium points. If $f$ crosses from positive to negative at a cubic-inflection degenerate equilibrium ($f(P_0) = f'(P_0) = f''(P_0) = 0$), the number of nondegenerate equilibria can be $0$ (even).
  2. Similarly, Observation 4.1(1) and Lemma 4.4 state that varying $r$ or $\epsilon$ produces only saddle-node bifurcations (creation or disappearance of a stable–unstable pair). While parameter transversality ($\partial_r f = -1 \ne 0$, and $\partial_\epsilon f = -\pi'(P)(1 - P) > 0$ when $\pi'(P) < 0$ on $[0, p^{\ast})$) unconditionally rules out transcritical and pitchfork parameter degeneracies, at a nongeneric cubic inflection point ($f''(P_0) = 0$) the local equilibrium count can persist as $1 \to 1 \to 1$ in $r$ or undergo a $1 \leftrightarrow 3$ cusp transition in $\epsilon$ without a zero-equilibrium side.
- **Lean verification**: `Papers.arxiv_2411_09519.cubicInflectionPayoff` (`isVaccinationProbability_cubicInflectionPayoff`, `deriv_cubicInflectionPayoff_lt_zero`) satisfies all standing assumptions with $p^{\ast} = 5/8$ and strictly negative derivative on $[0, 5/8)$; at interior parameters $r_0 = \text{cubicInflectionCritR} \in (0, 1)$ and $\epsilon_0 = 1/2 \in (0, 1)$, `nonDegenerateEquilibria_cubicInflectionPayoff_empty` shows the set of nondegenerate equilibria is empty (cardinality $0$), `existsUnique_equilibrium_cubicInflectionPayoff_nhds_r` shows a unique equilibrium persists on both sides of $r_0$, and `local_equilibria_cubicInflectionPayoff_nonempty_nhds_eps` shows local equilibria remain nonempty on both sides of $\epsilon_0 = 1/2$ (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2411_09519.odd_ncard_equilibria_of_forall_nonDegenerate` (`Equilibria.lean`) proves finiteness and odd cardinality when all equilibria are nondegenerate; `Papers.arxiv_2411_09519.saddleNode_r_of_iteratedDeriv_two_ne_zero` and `Papers.arxiv_2411_09519.saddleNode_eps_of_iteratedDeriv_two_ne_zero` (`Bifurcations.lean`) prove the saddle-node bifurcation theorems under quadratic nondegeneracy $f''(P_0) \ne 0$.

---

### 5. Threshold Inclusion at $r = 0$ and Nonvanishing Derivative Hypothesis in Section 4.2

- **Location**: `main.tex`, Section 4.1 (line 321) and Section 4.2, Eq. (4.1) & Observation 4.3 (lines 343–355) in `arXiv:2411.09519v3`.
- **Observation**:
  1. Line 321 writes that the equilibria corresponding to $r = 0$ are all points with $P > p^{\ast}$. Because $\pi$ is smooth and vanishes above $p^{\ast}$, $\pi(p^{\ast}) = \pi'(p^{\ast}) = 0$, so $P = p^{\ast}$ is also an equilibrium at $r = 0$ (the equilibrium set in $[0, 1]$ is the closed interval $[p^{\ast}, 1]$).
  2. Line 343 writes that $\pi'(P)(1 - P)$ does not vanish unless $P > p^{\ast}$, and Observation 4.3 characterizes the $\epsilon$-bifurcation diagram for $r \ne 0$ as the rotated cutoff graph of $(\pi(P) - r) / (\pi'(P)(1 - P))$. Under the standing assumptions of Section 3 alone, a smooth strictly decreasing function $\pi$ on $[0, p^{\ast}]$ can have an interior horizontal inflection point $P_1 \in (0, p^{\ast})$ with $\pi'(P_1) = 0$; at $r = \pi(P_1) \in (0, 1)$, $(\epsilon, P_1)$ is an equilibrium for every $\epsilon \in [0, 1]$, forming a segment $[0, 1] \times \{P_1\}$ that is not the rotated graph of any single-valued function of $P$.
- **Lean verification**: `Papers.arxiv_2411_09519.pStar_mem_equilibria_r_zero` and `Papers.arxiv_2411_09519.inflectionSlopePayoff` (`isVaccinationProbability_inflectionSlopePayoff`, `strictAntiOn_inflectionSlopePayoff`, `deriv_inflectionSlopePayoff_half`, `not_exists_swap_graph_epsBifurcationSet_inflectionSlopePayoff` in `Errata.lean`).
- **Amended statements**: `Papers.arxiv_2411_09519.equilibria_r_zero` proves `equilibria π 0 ε = Icc pStar 1`, and `Papers.arxiv_2411_09519.epsBifurcationSet_eq_swap_cutoffGraph` (`Bifurcations.lean`) states the explicit pre-threshold negativity hypothesis `∀ P ∈ Ico 0 pStar, deriv π P < 0` (which is proved to hold for convex $\pi$ and for the concrete models in Section 5).

---

### 6. Affine Gluing Shifts and Initial Normalization in Section 5 Examples

- **Location**: `main.tex`, Section 5, Example 5.1 (lines 639 and 644–647) and Example 5.2 (lines 659 and 668) in `arXiv:2411.09519v3`.
- **Observation**:
  1. In Example 5.1, line 639 writes $\widetilde{g}(x) := 1 - g(10 x - 5)$ while stating that $\widetilde{g}$ equals $1$ for $x \le 7/10$, decreases on $[7/10, 4/5]$, and vanishes for $x > 4/5$. Since $g$ transitions on $[0, 1]$, $1 - g(10 x - 5)$ transitions on $[1/2, 3/5]$ and already equals $0$ at $x = 7/10$; the affine argument transitioning on $[7/10, 4/5]$ is $1 - g(10 x - 7)$. In addition, Eq. (5.5) (line 644) writes $\pi(p) = (1 - \frac{1}{5(1 - p)})\widetilde{g}(p)$ while line 647 states $\pi(0) = 1$; at $p = 0$ this unnormalized expression evaluates to $4/5$, whereas scaling by $5/4$ normalizes $\pi(0) = 1$.
  2. In Example 5.2, line 659 writes $\widetilde{g}(x) = 1 - g(8 x)$ while stating that the transition occurs on $[7/16, 9/16]$ and differentiating $1 - H(8(2x - 1))/H(1) = 1 - g(8x - 7/2)$ in Eq. (5.7) (line 668); literally $1 - g(8x)$ transitions on $[0, 1/8]$ and vanishes at $x = 7/16$.
- **Lean verification**: `Papers.arxiv_2411_09519.literal_example1Gluing_seven_tenths`, `Papers.arxiv_2411_09519.example1UnnormPayoff_zero_ne_one`, and `Papers.arxiv_2411_09519.literal_example2Gluing_seven_sixteenths` (`Errata.lean`).
- **Amended constructions**: `Papers.arxiv_2411_09519.example1Gluing` (`1 - glueTransition (10 * x - 7)`), both `example1UnnormPayoff` and normalized `example1Payoff` (`isVaccinationProbability_example1Payoff`, `existsUnique_equilibrium_example1UnnormPayoff`, `existsUnique_equilibrium_example1Payoff`), and `Papers.arxiv_2411_09519.example2Gluing` (`1 - glueTransition (8 * x - 7 / 2)`) with `example2Payoff` (`isVaccinationProbability_example2Payoff`, `deriv_example2Payoff_on_Ioo`, `exists_three_equilibria_example2Payoff_localized`) in `Examples.lean`.

## Source & Attribution

- **Title**: *Adaptive dynamics for individual payoff game-theoretic models of vaccination*
- **Author(s)**: Nataliya A. Balabanova, Manh Hong Duong
- **Copyright**: Copyright © 2024 Nataliya A. Balabanova, Manh Hong Duong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09519 (`arXiv:2411.09519v3`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, analytical results, concrete smooth gluing examples, and discrepancy counterexamples from `arXiv:2411.09519v3` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2411_09519`, with zero custom axioms or external megatheorems.

The paper analyzes the evolutionary dynamics of individual vaccination probabilities $P \in [0, 1]$ under a Bauch–Earn morbidity-risk payoff $E(P, p) = -r P - \pi(p)(1 - P)$ with relative vaccination risk $r \in (0, 1)$, mutant population share $\epsilon \in [0, 1]$, and smooth infection-probability function $\pi : \mathbb{R} \to \mathbb{R}$ vanishing above a herd-immunity threshold $p^{\ast} \in (0, 1]$. Evaluating the selection gradient at a monomorphic resident strategy yields the nonlinear scalar ordinary differential equation

$$\dot{P} = f(P) := -r - \epsilon \pi'(P)(1 - P) + \pi(P).$$

Statement and formula discrepancies encountered in `arXiv:2411.09519v3` (together with smooth standing-assumption-compliant counterexamples and sharp amended statements) are recorded in `## Formalization Notes`. Qualitative numerical decimal approximations mentioned in Section 5 (`1 / H(1) ≈ 2.25228...` and approximate root decimals) are represented via exact analytical existence, uniqueness, and interval-localization theorems (`existsUnique_equilibrium_example1Payoff`, `existsUnique_equilibrium_example1UnnormPayoff`, `exists_three_equilibria_example2Payoff_localized`).

## Section-to-Module Mapping

| Source section (`arXiv:2411.09519v3`) | Lean module | Key formalized content |
|:--- |:--- |:--- |
| Section 2 & Section 3 (standing model) | `Papers/arxiv_2411_09519/Defs.lean` | `populationCoverage`, `expectedPayoff`, `mutantPayoff`, `InvasionSucceeds`, `selectionGradient`, `adaptiveVectorField` and exact selection-gradient derivation (`selectionGradient_mutantPayoff`); `IsVaccinationProbability`; ODE trajectories `IsAdaptiveSolution`, affine evolution above $p^{\ast}$, and global forward existence, $[0, 1]$-invariance, and uniqueness (`exists_isAdaptiveSolution_Ici`); linear stability, nonlinear asymptotic stability (`IsLinearlyStableEquilibrium.isAsymptoticallyStableEquilibrium`), and symmetric Nash equilibria (`IsSymmetricNashEquilibrium`, `IsLinearlyStableEquilibrium.isStrictLocalNashEquilibrium`). |
| Section 3 (Solutions and equilibrium analysis) | `Papers/arxiv_2411_09519/Equilibria.lean` | General equilibrium existence in $(0, p^{\ast})$ (`exists_equilibrium`, `exists_equilibrium_mem_Ioo_pStar`); convex-$\pi$ uniqueness (`existsUnique_equilibrium_of_convexOn`), global ODE attractivity (`tendsto_convexEquilibrium_of_isAdaptiveSolution`), unique global symmetric Nash optimality (`convexEquilibrium_isSymmetricNashEquilibrium`), implicit-function derivatives and strict monotonicity in $r$ and $\epsilon$, sharp interval bounds $[\pi^{-1}(r), \bar{P}] \subset [\pi^{-1}(r), p^{\ast})$, and endpoint limits; finiteness, odd cardinality (`odd_ncard_equilibria_of_forall_nonDegenerate`), and alternating stability (`alternating_stability_of_forall_nonDegenerate`) when all equilibria are nondegenerate. |
| Section 4 (Parameters and bifurcations) | `Papers/arxiv_2411_09519/Bifurcations.lean` | Boundary equilibrium sets at $r = 0$ and $r = 1$; rotated cutoff-graph characterizations of the $r$- and $\epsilon$-bifurcation sets (`rBifurcationSet_eq_swap_cutoffGraph`, `epsBifurcationSet_eq_swap_cutoffGraph`); parameter transversality and opposite monotonicity of stable and unstable branches; saddle-node bifurcation theorems in $r$ (`saddleNode_r_of_iteratedDeriv_two_ne_zero`) and $\epsilon$ (`saddleNode_eps_of_iteratedDeriv_two_ne_zero`); joint $(P, r, \epsilon)$ bifurcation surface and parametric tangency curve `(bifurcationEpsilon, bifurcationR)` (`isDegenerateEquilibrium_iff_bifurcationCurve`). |
| Section 5 (Examples) | `Papers/arxiv_2411_09519/Examples.lean` | Smooth convex vaccination probability `convexPayoff` (`isVaccinationProbability_convexPayoff`, `convexOn_convexPayoff`); smooth bump and transition functions `glueBump`, `glueIntegral`, and `glueTransition`; first example (`example1Payoff`, `example1UnnormPayoff`) with sign-changing second derivative and unique equilibrium at $r = 1/5$ for all $\epsilon \in [0, 1]$; second example (`example2Payoff`), exact derivative identity Eq. (5.7) (`deriv_example2Payoff_on_Ioo`), unique equilibrium at $\epsilon = 0$, and at least three distinct equilibria in $(0, 3/8)$, $(3/8, 1/2)$, and $(1/2, 9/16)$ at $\epsilon = 0.188$, $r = 0.909$ (`exists_three_equilibria_example2Payoff_localized`). |
| Companion source notes | `Papers/arxiv_2411_09519/Errata.lean` | Smooth standing-assumption-compliant counterexamples (`cubicInflectionPayoff`, `inflectionSlopePayoff`, `convexPayoff (1 / 2)`, `example2Payoff`) verifying the statement and formula notes in `## Formalization Notes`. |
| Paper umbrella | `Papers/arxiv_2411_09519.lean` | Re-exports all five modules above. |

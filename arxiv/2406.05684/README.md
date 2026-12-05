# Takagi–van der Waerden Functions in Metric Spaces and Their Lipschitz Derivatives

Lean 4 formalization of Oleksandr V. Maslyuchenko and Ziemowit M. Wójcicki, *Takagi--van der Waerden functions in metric spaces and their Lipschitz derivatives* (`arXiv:2406.05684`).

## Formalization Notes

### 1. Converse radius inequality in Proposition 6.2 (`main.tex`, lines 753 and 758–764)

#### Compiled Source Statement
In Section 6 of `main.tex` (line 753), the radius of hermeticity at $x \in X$ for $\lambda < H(X, x)$ is defined using a strict inequality:
$$RH_\lambda(X, x) = \sup\big\{r > 0 : \operatorname{lip}_r d_x(x) > \lambda\big\}.$$
Proposition 6.2 (line 763) then states:
> Conversely, if there is $\varepsilon > 0$ such that for any $0 \le r < \varepsilon$ there is $u \in X$ with $\lambda r \le |x - u|_X \le r$, then $H(X, x) \ge \lambda$ and $RH_\lambda(X, x) \ge \varepsilon$.

#### Mathematical Discrepancy & Counterexample
While the hermeticity lower bound $H(X, x) \ge \lambda$ holds unconditionally, the radius bound $RH_\lambda(X, x) \ge \varepsilon$ can fail at the boundary $\lambda' = \lambda$ (even when $\lambda < H(X, x)$) because the covering hypothesis on $[0, \varepsilon)$ implies only the non-strict inequality $\operatorname{lip}_r d_x(x) \ge \lambda$, whereas $RH_\lambda(X, x)$ takes the supremum over radii satisfying the strict inequality $\operatorname{lip}_r d_x(x) > \lambda$.

Concretely, take $M = [0, 1/4] \cup [1/2, 1] \subseteq \mathbb{R}$ with the induced Euclidean metric, $x_0 = 0 \in M$, $\lambda = 1/2$, and $\varepsilon = 1$:
- For $0 \le r \le 1/4$, taking $u = r \in M$ gives $|u - 0| = r \in [r/2, r]$.
- For $1/4 < r < 1/2$, taking $u = 1/4 \in M$ gives $|u - 0| = 1/4 \in [r/2, r]$.
- For $1/2 \le r < 1$, taking $u = r \in M$ gives $|u - 0| = r \in [r/2, r]$.
- Meanwhile, $H(M, 0) = 1 > 1/2$, yet at $\rho = 1/2$ we have $B_M(0, 1/2) = [0, 1/4]$ and hence $\operatorname{Lip}^{1/2} d_0(0) = \frac{1/4}{1/2} = 1/2 = \lambda$. Consequently, $\operatorname{lip}_r d_0(0) \le 1/2$ for all $r > 1/2$, so $RH_{1/2}(M, 0) \le 1/2 < 1 = \varepsilon$.

#### Formalization & Repair
In [`Papers/arxiv_2406_05684/HermeticSpaces.lean`](Papers/arxiv_2406_05684/HermeticSpaces.lean):
- `le_pointwiseHermeticity` proves the exact lower bound $\lambda \le H(X, x)$.
- `le_hermeticityRadius_of_lt` proves the sharp radius lower bound $\varepsilon \le RH_{\lambda'}(X, x)$ for every $0 \le \lambda' < \lambda$ (which suffices for all downstream applications in Lemma 6.4 and Theorem 6.5, where $\lambda$ is chosen strictly below $H(X)$).
- `prop_6_2_counterexample` formalizes the counterexample above on $M = [0, 1/4] \cup [1/2, 1]$.

## Source & Attribution

- **Title**: *Takagi--van der Waerden functions in metric spaces and their Lipschitz derivatives*
- **Author(s)**: Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki
- **Copyright**: Copyright © 2024 Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05684 (`arXiv:2406.05684`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate lemmas, propositions, and main theorems in Sections 2–7 of `arXiv:2406.05684` inside `namespace Papers.arxiv_2406_05684`, proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lipschitz Derivatives (`LipschitzDerivatives.lean`)**: Extended-real-valued (`ℝ≥0∞`) global Lipschitz constant `‖f‖_lip`, local Lipschitz derivative `𝕃ip f(x)`, big Lipschitz derivative `Lip f(x)` (bridged to `TauCeti.localLipschitzConstant`), and little Lipschitz derivative `lip f(x)`, together with ball-restricted difference-quotient envelopes, open-ball vs. closed-ball `limsup` equivalences at non-isolated points, monotonicity and comparison inequalities `lip f(x) ≤ Lip f(x) ≤ 𝕃ip f(x)`, and regularity classes / infinite-derivative sets.
2. **Borel Classification & Pairs of Hahn (`BorelClassification.lean`)**: `(F_σ-)`lower and upper semicontinuity, pairs of Hahn and `F_σ`-pairs of Hahn on `EReal` and `ℝ≥0∞`, Lebesgue-type Borel hierarchy classification (`G_δ`, `F_σ`, `G_{δσ}`, `F_{σδ}` via `Descriptive.IsBoldfaceSigma0` / `Descriptive.IsBoldfacePi0` and `IsGδ`), countable suprema and infima, semicontinuity of `Lip_r f`, `lip_r f`, `Lip f`, `lip f`, and `𝕃ip f`, and the Borel classification of `L(f)`, `L^∞(f)`, `ℓ(f)`, `ℓ^∞(f)`, `𝕃(f)`, and `𝕃^∞(f)`.
3. **Takagi–van der Waerden Functions (`TakagiVanDerWaerden.lean`)**: `ε`-separated, maximal `ε`-separated, and `ε`-dense sets in metric spaces (including existence via Zorn's lemma and monotone nested sequences), Takagi–van der Waerden functions of type `(a, b)` and monotonic type `(a, b)`, standard examples on `ℝ` (`S_n = a^{-n} ℤ`), uniform continuity and range bounds, partial-sum Lipschitz bounds, and `Lip f(x) = ∞` at every non-isolated point `x ∈ X^d` for monotonic TW-functions with `a > b > 2`.
4. **Hermetic Metric Spaces (`HermeticSpaces.lean`)**: Open shells `B(x, R) \ closedBall x r`, shell porosity `p^s(X, x)`, pointwise hermeticity `H(X, x)`, global hermeticity `H(X)`, `ℝ≥0∞`-valued radius of hermeticity `RH_λ(X, x)`, the duality `p^s(X, x) = 1 - H(X, x)`, hermeticity of subsets `M ⊆ Int(closure M)` of nontrivial normed spaces, and `lip f(x) = ∞` at every non-isolated point `x ∈ X^d` on hermetic metric spaces when `2b / (a - b) + 1 / (b - 1) < H(X) / 8`.
5. **Open-Set Realization Problem (`OpenSetProblem.lean`)**: `α`-Lipschitz distance cutoff functions vanishing on `X \ G` and continuous realizations `f : X → ℝ` satisfying `L^∞(f) = ℓ^∞(f) = G` and `𝕃^∞(f) = closure G` for open `G ⊆ X^d` in a hermetic metric space, as well as `L^∞(f) = G` and `𝕃^∞(f) = closure G` for open `G ⊆ X` in any metric space without isolated points (`PerfectSpace X`).

For a boundary refinement in the converse of Proposition 6.2 (`RH_{λ'}(X, x) ≥ ε` for all `0 ≤ λ' < λ`), together with a compiling counterexample on `[0, 1/4] ∪ [1/2, 1]`, see `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2406_05684.lean`](Papers/arxiv_2406_05684/) | Barrel export | Imports all 5 formalization modules |
| [`LipschitzDerivatives.lean`](Papers/arxiv_2406_05684/LipschitzDerivatives.lean) | Section 2 | `lipschitzConst`, `localLipDeriv`, `bigLipDeriv`, `littleLipDeriv`, `bigLipDeriv_eq_limsup_ball`, `bigLipDeriv_eq_limsup_closedBall`, `littleLipDeriv_le_bigLipDeriv`, `bigLipDeriv_le_localLipDeriv`, `localLipFiniteSet_subset_bigLipFiniteSet`, `bigLipFiniteSet_subset_littleLipFiniteSet` |
| [`BorelClassification.lean`](Papers/arxiv_2406_05684/BorelClassification.lean) | Section 3 | `IsFSigmaLowerSemicontinuous`, `IsFSigmaUpperSemicontinuous`, `IsHahnPair`, `IsFSigmaHahnPair`, `isFSigmaLowerSemicontinuous_iSup_of_upperSemicontinuous`, `isFSigmaUpperSemicontinuous_iInf_of_lowerSemicontinuous`, `isBoldfaceSigma0_two_bigLipFiniteSet`, `isGδ_bigLipInfiniteSet`, `isBoldfaceSigma0_three_littleLipFiniteSet`, `isBoldfacePi0_three_littleLipInfiniteSet`, `isOpen_localLipFiniteSet`, `isClosed_localLipInfiniteSet` |
| [`TakagiVanDerWaerden.lean`](Papers/arxiv_2406_05684/TakagiVanDerWaerden.lean) | Sections 4–5 | `IsEpsilonSeparated`, `IsMaximalEpsilonSeparated`, `IsEpsilonDense`, `exists_isMaximalEpsilonSeparated`, `exists_monotone_isMaximalEpsilonSeparated`, `isMaximalEpsilonSeparated_iff_isEpsilonDense`, `IsTWFunction`, `IsMonotoneTWFunction`, `continuous_twFunction`, `twFunction_le`, `lipschitzWith_twPartialSum`, `bigLipDeriv_eq_top_of_isMonotoneTWFunction` |
| [`HermeticSpaces.lean`](Papers/arxiv_2406_05684/HermeticSpaces.lean) | Section 6 | `openShell`, `shellPorosity`, `pointwiseHermeticity`, `hermeticity`, `IsHermetic`, `shellPorosity_eq_one_sub_pointwiseHermeticity`, `hermeticityRadius`, `exists_dist_mem_Icc_of_lt_hermeticityRadius`, `le_pointwiseHermeticity`, `le_hermeticityRadius_of_lt`, `prop_6_2_counterexample`, `pointwiseHermeticity_subtype_eq_one_of_subset_interior_closure`, `exists_abs_sub_infDist_ge_of_isMaximalEpsilonSeparated`, `littleLipDeriv_eq_top_of_isTWFunction` |
| [`OpenSetProblem.lean`](Papers/arxiv_2406_05684/OpenSetProblem.lean) | Section 7 | `cutoffDistFunc`, `exists_lipschitzWith_preimage_singleton_zero_eq_compl`, `exists_continuous_littleLipInfiniteSet_eq_bigLipInfiniteSet_eq`, `exists_continuous_bigLipInfiniteSet_eq` |

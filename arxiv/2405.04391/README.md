# On small densities defined without pseudorandomness (`arXiv:2405.04391v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Karam, *"On small densities defined without pseudorandomness"* (`arXiv:2405.04391v1`).

## Formalization Notes

This document records the statement discrepancies encountered while formalizing Thomas Karam, *"On small densities defined without pseudorandomness"* (`arXiv:2405.04391v1`, `main.tex`), together with compiling Lean counterexamples on genuine carriers satisfying all standing paper assumptions and the sharp repaired formalizations (all declarations in `Papers.arxiv_2405_04391`).

1. **Translation-invariant sumset threshold $L^*(S, E)$ in Theorem 1.4 (`line 139`), the optimality remark (`line 155`), Proposition 3.2 (`line 270`), and Corollary 3.4 (`line 298`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `lines 139, 155, 270, 276, 298`)**: Conditioning on $\phi_0(x) = y$ in the proof of Proposition 3.2 (`line 276`) shifts each target set $E_i$ to $E_i - \{y\}$. When $0 \in S \setminus E$, the unshifted threshold satisfies $L(S, E) = 0$ (and even under a positive-integer convention $L \ge 1$, equals $1$ for $S = \{0, 1\}$, $E = \{1, 2\}$ over $\mathbb{F}_3$ or $\mathbb{F}_5$), whereas $L(S, E - \{1\}) = 2$. Using unshifted $L(S, E_t)$ allows $\phi_0 = x_0$, $\phi_i = x_i$ (in the sunflower case) or $\phi_i = x_0 + x_i$ (with pairwise support distance $2 \ge 2 \cdot 1 - 1$ in Theorem 1.4) to have density at least $1/2$ on $\{0, 1\}^n$ whenever $x_0 = 1$, independent of $k$. Likewise, in the optimality remark (`line 155`), when $0 \in S \setminus E$, $L(S, E) = 0$ makes the $(L - 1)$-summand construction $a_1, \dots, a_{L-1}$ and pairwise support distance $2L - 2$ degenerate.
   - **Lean counterexamples**: `Finset.sumsetThreshold_witness_zmod_five` (`PaperLib/Combinatorics/Additive/SumsetThreshold.lean`), `not_cubeDensity_sunflower_of_sumsetThreshold_zmod_three`, and `not_main_result_of_sumsetThreshold` (`Papers/arxiv_2405_04391/Errata.lean`).
   - **Amended formalization**: Replace `L(S, E)` (`Finset.sumsetThreshold`) with the translation-invariant threshold $L^*(S, E) := \max_{y \in \mathbb{F}_p} L(S, E - \{y\})$ (`Finset.transSumsetThreshold`) in `cubeDensity_le_of_sunflower`, `cubeDensity_fin_le_of_sunflower`, `cubeDensity_le_of_ball` (`SunflowerBalls.lean`), `main_result`, `main_result_atTop` (`MainTheorem.lean`), and `LinearMap.CubeDensityPowerDecayConjecture` (`PaperLib/Combinatorics/Additive/LinearFormSunflower.lean`); in `Preliminaries.lean`, `exists_disjoint_support_sub_of_sumsetThreshold` assumes $1 \le L(S, E)$ while `exists_separated_sub_of_transSumsetThreshold` constructs forms at distance $2 L^*(S, E) - 2$ with density at least $|S|^{-1}$ for every nonempty $E \subsetneq \mathbb{F}_p$. Note that Corollary 1.5 (`line 150`, `corollary_main_result`, `corollary_main_result_atTop`) holds verbatim because Cauchy–Davenport bounds $L^*(S, E_t) \le \lfloor (|E_t| - 1) / (|S| - 1) \rfloor + 1$ uniformly across all translates.

2. **Shifted sunflower center and $t^{r+1}$ threshold in Proposition 3.3 (`lines 284–292`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `lines 286, 292`)**:
     (a) In the inductive step (`line 292`), fixing a common coordinate $z$ and nonzero coefficient $u$ replaces $\phi_i$ with $\phi_i - u x_z$, shifting the sunflower center from $\phi_0$ to $\phi_0 + u x_z$; taking $\phi_0 = 0$ and $\phi_1 = \dots = \phi_k = x_0$ over $\mathbb{F}_3$ admits no $2$-element sunflower with center $\phi_0$.
     (b) The threshold $k \ge p^r r! t^r$ is insufficient at $r = 0$ (where $p^0 0! t^0 = 1 < t$ for $t \ge 2$) and even at $r = 1$ with an arbitrary shifted center $\phi_0'$: taking $p = 5$, $t = 4$, $n = 3$, and $k = 24 \ge 5^1 \cdot 1! \cdot 4^1 = 20$ forms consisting of two copies of each $c x_z$ ($z \in \{0, 1, 2\}$, $c \in \mathbb{F}_5^\times$) yields no $4$-element sunflower around any center $\phi_0'$.
   - **Lean counterexamples**: `not_exists_sunflower_same_center_zmod_three`, `not_exists_sunflower_pow_r_at_zero_zmod_three`, and `not_exists_sunflower_pow_r_at_one_zmod_five` (`Papers/arxiv_2405_04391/Errata.lean`).
   - **Amended formalization**: `exists_sunflower_subset_of_ball` and `exists_sunflower_from_ball` (`SunflowerBalls.lean`) using threshold $k \ge p^r r! t^{r + 1}$ and allowing an existentially quantified center $\phi_0'$.

3. **Pairwise separation and $1/(r+1)$ exponent in Corollary 3.4 (`lines 296–298`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `line 298`)**: Once the sunflower extracted by Proposition 3.3 may shift its center to $\phi_0'$, the hypotheses $\max_i L^*(S, E_i) \le |Z(\phi_i)| \le r$ alone allow all $\phi_i = x_0$ to coincide, shifting to $\phi_0' = x_0$ and giving density $1/2$ on $\{0, 1\}^n$ independent of $k$. Additionally, using $k \ge p^r r! t^{r+1}$ replaces the exponent $1/r$ by $1/(r+1)$.
   - **Lean counterexample**: `not_cubeDensity_ball_without_sep_zmod_three` (`Papers/arxiv_2405_04391/Errata.lean`).
   - **Amended formalization**: `cubeDensity_mem_le_pow_of_ball`, `cubeDensity_mem_le_of_ball`, `cubeDensity_le_pow_of_ball`, and `cubeDensity_le_of_ball` (`SunflowerBalls.lean`), adding the pairwise separation assumption $|Z(\phi_j - \phi_i)| \ge 2 \max_u L^*(S, E_u) - 1$ ($i \ne j$) and exponent $1 / (r + 1)$.

4. **Reversed inequality direction in the proof of Theorem 1.4 (`line 312`, equation (8))**
   - **Discrepancy (`arXiv:2405.04391v1`, `line 312`)**: The proof states $k \le 2 p^u p^r r! (\beta(p, S)^{-1} \log(p \varepsilon^{-1}))^r$ (and the expanded equation (8)) as a sufficient condition for the density bound to be at most $\varepsilon$, reversing $\ge$ (`k = 1`, `p = 3`, `S = {0, 1}`, `E_0 = {0}`, `φ_0 = x_0`, `ε = 1/4` satisfies the `≤` inequality while having density `1/2 > ε`).
   - **Lean counterexample**: `not_four_terms_reversed_ineq` (`Papers/arxiv_2405_04391/Errata.lean`).
   - **Amended formalization**: `cubeDensity_le_eps_of_sep_and_k_ge` (`GreedyBallDichotomy.lean`) proves the density bound `≤ ε` under the reversed (correct) lower bound $k \ge p^u p^r r! (\beta(p, S)^{-1} \log(p \varepsilon^{-1}) + 2)^{r + 1}$.

5. **Example 2.2 upper summation index (`line 208`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `line 208`)**: $\psi_i = x_{(2i-2)q+1} + \dots + x_{2(i-1)q}$ repeats the lower block's upper index $2(i-1)q$ instead of $(2i-1)q$. Taken literally as an empty interval for each $i$, $\psi_i = 0$ and $\phi = \sum_i \psi_i = 0$, giving $|Z(\phi - \sum_i 0 \cdot \phi_i)| = 0 < r$ for $r \ge 1$.
   - **Lean counterexample**: `example2_literal_psi_vanishes` (`Papers/arxiv_2405_04391/Errata.lean`).
   - **Amended formalization**: `example2Psi` (`Papers/arxiv_2405_04391/AddedConditionExamples.lean`) sums over `[(2i)q, (2i + 1)q)` (1-based `[(2i-2)q + 1, (2i-1)q]`), satisfying `example2_zmodSupport_sub_ge` and `example2_implies_new_eq_zero`.

6. **Example 2.3 maximizer vs. minimizer choice (`line 218`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `line 218`)**: Defining $E$ as the set of $y \in \mathbb{F}_p$ minimizing $D(u - y)$ drives the conditional density ratio $\mathbb{P}(\phi_1 = u, \dots, \phi_k = u, \phi \in E) / \mathbb{P}(\phi_1 = u, \dots, \phi_k = u)$ to $0$ as $k \to \infty$ rather than $1$.
   - **Lean counterexample**: `example3_minSet_tendsto_zero` (`Papers/arxiv_2405_04391/AmplifiedBiasExample.lean`).
   - **Amended formalization**: `example3_maxSet_exp_rate` (explicit exponential rate $1 - C c^k \le \text{ratio} \le 1$ with $0 < c < 1$) and `example3_maxSet_tendsto_one` (`Papers/arxiv_2405_04391/AmplifiedBiasExample.lean`), using the maximizer set `example3MaxSet` of $y \in \mathbb{F}_p$ maximizing $D(u - y)$.

7. **Section 4.2 density-reducing codomain (`line 364`), ball criterion (`line 368`), and $S = \mathbb{F}_p$ edge cases (`line 376`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `lines 364, 368, 376`)**:
     (a) `line 364` types the upper-bound function as $F : \mathbb{N} \to \mathbb{N}$ tending to $0$ at infinity, forcing $F(k) = 0$ eventually and excluding the immediate example $\{x_i = 0 : i \ge 1\}$ on $\{0, 1\}^n$ (which has density $2^{-k} > 0$).
     (b) On `line 368`, requiring only that $\{\phi_i : i \in I\}$ cannot be contained in finitely many balls of radius $2p - 1$ (or even of every radius $r \in \mathbb{N}$) fails even for an injective family $\varphi$ whose every individual ball of every radius is finite, because arbitrarily large finite blocks can each lie inside a radius-$1$ ball and keep satisfying-set density bounded away from $0$; a uniform finite bound $\exists M$ on radius-$(2p - 2)$ index balls across all centers is needed.
     (c) On `line 376`, under the literal `IsDensityReducing` quantifier over finite index subsets $I' \subseteq I$, finite compatible families vacuously satisfy `IsDensityReducing`, and repeating a satisfiable condition infinitely often breaks both infinite-span sufficiency and global-incompatibility sufficiency.
   - **Lean counterexamples**: `not_coordZero_densityReducing_natCodomain`, `not_isDensityReducing_of_no_finite_ball_cover`, `isDensityReducing_finite_compatible_trivial`, and `not_isDensityReducing_infinite_span_with_repeats` (`Papers/arxiv_2405_04391/Errata.lean`); `not_isDensityReducing_univ_of_incompatible_finitelyMany_distinct` and `not_isDensityReducing_univ_of_infiniteDim_repeated` (`Papers/arxiv_2405_04391/FullSpaceAndDeduction.lean`).
   - **Amended formalization**: `IsDensityReducing` with $F : \mathbb{N} \to \mathbb{R}$ and `isDensityReducing_coordZero_bool` (`DensityReducing.lean`), `isDensityReducing_of_bounded_ball_card` requiring a uniform finite bound `∃ M, B.card ≤ M` on radius-`(2 * p - 2)` index balls (`MainTheorem.lean`), `isDensityReducing_univ_of_infinite_boundedMult` and `isDensityReducing_univ_iff_finite_satisfiable_of_finitelyMany_distinct` (`FullSpaceAndDeduction.lean`).

8. **Section 4.1 Conjecture 4.2 (Sunflower Conjecture) core-agreement quantifier and parameter dependence (`line 351`)**
   - **Discrepancy (`arXiv:2405.04391v1`, `line 351`)**:
     (a) The conjecture writes "the restrictions of $v_1, \dots, v_k$ to their coordinates in $X_0$ coincide" (ranging over all $1 \le i \le k$ rather than $i \in I$); taking $v_0 = 0$ and $v_i = e_0$ ($1 \le i < k$) over any $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 2$) forces $0 \in X_0$ on $I \setminus \{0\}$, contradicting agreement with $v_0$.
     (b) The conjecture writes $k \ge c_1(p) t^{c_2(p)}$ without showing $r$-dependence, whereas a binary-encoding gadget of $2^r$ vectors in $(\mathbb{Z}/p\mathbb{Z})^{2r}$ forces $c_1 \cdot 3^{c_2} > 2^r$. Conversely, allowing $c_1, c_2$ to depend arbitrarily on $r$ (`ZMod.LinearFormSunflowerConjecture`) makes the statement unconditionally true by Erdős–Rado with $c_1 = p^r r!$ and $c_2 = r + 1$, failing to eliminate $r!$.
   - **Lean counterexamples & triviality proof**: `not_sunflower_all_k_coincide_on_core` (`Papers/arxiv_2405_04391/Errata.lean`), `two_pow_lt_sunflower_threshold` and `not_exists_uniform_sunflower_constants`, and `zmod_linearFormSunflowerConjecture_holds` (`Papers/arxiv_2405_04391/QuantitativeQuestions.lean`).
   - **Amended formalization**: `ExpLinearFormSunflowerConjectureAt` and `ExpLinearFormSunflowerConjecture` (`Papers/arxiv_2405_04391/QuantitativeQuestions.lean`), restricting core agreement to $i, j \in I$ and taking $r$-uniform constants $c_1(p), c_2(p) > 0$ with threshold $k \ge (c_1(p) t^{c_2(p)})^r$; this genuinely eliminates $r!$ in `cubeDensity_le_of_ball_of_sunflowerConjecture`, `cubeDensity_le_of_ball_of_full_sunflowerConjecture`, and `cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture`.

## Source & Attribution

- **Title**: On small densities defined without pseudorandomness
- **Author**: Thomas Karam
- **Source**: [arXiv:2405.04391](https://arxiv.org/abs/2405.04391) (`arXiv:2405.04391v1`, arXiv math.NT, published 2024-05-07)
- **Copyright**: Copyright © 2024 Thomas Karam (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This formalization (`Papers/arxiv_2405_04391/*.lean` and `README.md`) is an AI-generated Lean 4 adaptation of the source preprint, translating and formalizing the paper's definitions, theorems, examples, and proofs into Lean 4 and applying the statement adjustments recorded in [Formalization Notes](#formalization-notes).
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Formalized version**: `arXiv:2405.04391v1` (`main.tex`).
- **Scope**: Covers all compiled definitions, propositions, theorems, corollaries, examples, remarks, conjectures, and open questions across Sections 1–4 of the paper (`lines 95–388`).
- **Axioms**: Every proved theorem in both `PaperLib` and `Papers/arxiv_2405_04391` is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Open questions and the linear-form sunflower conjecture of Section 4 are represented strictly as `Prop` predicates, with conditional reductions proved under standard Lean axioms.
- **Discrepancies**: Statement adjustments between `arXiv:2405.04391v1` and the sharp statements proved here are documented with compiling Lean counterexamples on genuine carriers in [Formalization Notes](#formalization-notes).

## Module Overview

### Reusable Background (`PaperLib/Combinatorics/Additive/`)

- `PaperLib/Combinatorics/Additive/CubeLinearForm.lean`: coordinate support (`LinearMap.zmodSupport`), `r`-separated linear-form families (`LinearMap.IsSeparated`), normalized discrete cube density (`Finset.cubeDensity`) bridged to `ProbabilityTheory.uniformOn`, disjoint-coordinate product factorization, partition summation, and coordinate-slice evaluation.
- `PaperLib/Combinatorics/Additive/SumsetThreshold.lean`: iterated Cauchy–Davenport lower bound (`Finset.card_sum_smul_ge_cauchy_davenport`), sumset escape thresholds (`Finset.sumsetThreshold`, `Finset.transSumsetThreshold`), escape of large-support linear forms (`Finset.linearForm_not_mapsTo_of_transSumsetThreshold_le`), and `ZMod 5` separation witnesses.
- `PaperLib/Combinatorics/Additive/CubeEquidistribution.lean`: Gowers–Karam exponential-sum bias bound (`ZMod.norm_expect_stdAddChar_mul_le`), Fourier equidistribution (`LinearMap.abs_cubeDensity_sub_inv_pow_le`), and strict-subset upper bounds for `r`-separated families.
- `PaperLib/Combinatorics/Additive/CubeAnticoncentration.lean`: minimum nonzero fiber probability (`Finset.minNonzeroCubeProb`), fiber probability dichotomy (`LinearMap.cubeDensity_eq_zero_or_ge`), strict-subset upper bounds (`LinearMap.cubeDensity_mem_le_one_sub_of_transSumsetThreshold_le`), and `ZMod 3` / `ZMod 5` witnesses.
- `PaperLib/Combinatorics/Additive/LinearFormSunflower.lean`: `r`-dependent linear-form sunflower predicate (`ZMod.LinearFormSunflowerConjectureAt`, `ZMod.LinearFormSunflowerConjecture`), unconditional base cases (`p = 1`, `r = 0`, `r = 1`), `p = 0` sharpness, and the inverse-power cube-density decay conjectures (`LinearMap.CubeDensityPowerDecayConjecture`, `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`).

### Paper Formalization (`Papers/arxiv_2405_04391`, `namespace Papers.arxiv_2405_04391`)

- `Papers/arxiv_2405_04391/Preliminaries.lean`: Section 1 (`lines 95–180`) — support metric (`supportDist`), balls (`supportBall`), paper-level Fourier equidistribution and nonzero fiber bounds, Cauchy–Davenport threshold bounds and initial-interval equalities, optimality constructions at pairwise support distance `2 * L - 2` / `2 * L* - 2`, and the inverse-power lower bound (`exists_powerLowerBound_boolCube`).
- `Papers/arxiv_2405_04391/AddedConditionExamples.lean`: Section 2 (`lines 196–210`) — coordinate block sums (`blockProjSum`), Example 2.1 (`example1Forms`, `example1Augmented`, non-independence), and Example 2.2 (`example2Phi`, `example2New`, support lower bound `≥ r`, and implied condition on `{0, 1} ^ n`).
- `Papers/arxiv_2405_04391/AmplifiedBiasExample.lean`: Section 2.1 (`lines 212–218`) — Example 2.3 (`example3Psi`, `example3Phi`, `example3New`, `example3Dist`, product factorization `example3_cubeDensity_prod_eq`, explicit exponential convergence `example3_maxSet_exp_rate`, maximizer ratio convergence to `1` via `example3_maxSet_tendsto_one`, and minimizer convergence to `0` via `example3_minSet_tendsto_zero`).
- `Papers/arxiv_2405_04391/SeparatedPowerLowerBound.lean`: Section 2.2 (`lines 223–250`) — Example 2.4 (`exists_example4_separated_forms`, `eventually_exists_example4_cubeDensity_ge_rpow`) and Remark 2.5 (`example4_tail_surjective_on_boolCube`, `card_coeff_support_le_p_sub_two_le`).
- `Papers/arxiv_2405_04391/SunflowerBalls.lean`: Sections 3.1–3.2 (`lines 260–298`) — linear-form sunflowers (`IsLinearFormSunflower`), exponentially small sunflower density bounds (`cubeDensity_le_of_sunflower`), Erdős–Rado sunflower extraction from support balls (`exists_sunflower_subset_of_ball`), petal pruning (`exists_petal_subset_card_pred_of_sep`), and stretched-exponential ball bounds (`cubeDensity_le_of_ball`).
- `Papers/arxiv_2405_04391/GreedyBallDichotomy.lean`: Section 3.3 (`lines 302–312`) — greedy maximal `(r + 1)`-separated subset dichotomy (`exists_separated_sub_or_ball_partition`) and quantitative fixed-`ε` bound (`cubeDensity_le_eps_of_sep_and_k_ge`).
- `Papers/arxiv_2405_04391/MainTheorem.lean`: Sections 1.2, 3.3 & 4.2 (`lines 137–153`, `312`, `368`) — `main_result`, `main_result_atTop`, `corollary_main_result`, `corollary_main_result_atTop`, bounded-ball qualitative density reduction (`isDensityReducing_of_bounded_ball_card`), and the non-vacuity witness `main_result_witness_zmod_five`.
- `Papers/arxiv_2405_04391/QuantitativeQuestions.lean`: Section 4.1 (`lines 337–358`) — specialization `cubeDensityPowerDecayConjecture_implies_boundedCard`, sharp exponential-in-`r` Conjecture 4.2 (`ExpLinearFormSunflowerConjecture`, `cubeDensity_le_of_ball_of_sunflowerConjecture`, `cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture`), unconditional Erdős–Rado proof `zmod_linearFormSunflowerConjecture_holds`, exponential lower bound `two_pow_lt_sunflower_threshold`, and impossibility of `r`-uniform constants `not_exists_uniform_sunflower_constants`.
- `Papers/arxiv_2405_04391/DensityReducing.lean`: Section 4.2 (`lines 362–374`) — finitely supported linear forms on `ℕ → ZMod p` (`finsuppFormEval`, `finsuppFormProj`, `linearMapFiniteSupportEquiv`), `satisfyingSetDensity`, `IsDensityReducing`, Boolean examples (`isDensityReducing_coordZero_bool`, `not_isDensityReducing_pairSum_bool`), and `IsDensityReducingCharacterization`.
- `Papers/arxiv_2405_04391/FullSpaceAndDeduction.lean`: Section 4.2 (`lines 376–388`) — full-space `S = ZMod p` rank bound and characterizations, infinite-dimensional Boolean refutation (`not_isDensityReducingCharacterization_infiniteDim_bool`), sumset deduction (`filter_and_subset_add_mem_add`), inductive formal closure (`FormalConditionClosure`), and completeness predicate (`IsCompleteConditionClosure`).
- `Papers/arxiv_2405_04391/Errata.lean`: compiling counterexamples on genuine carriers for the discrepancies documented in [Formalization Notes](#formalization-notes).

## Source Correspondence

| Source item (`arXiv:2405.04391v1`) | Lean declarations | Module |
|:--- |:--- |:--- |
| Sec. 1.1 Def. 1.1 (`lines 95–101`) | `LinearMap.zmodSupport`, `LinearMap.IsSeparated` | `CubeLinearForm` |
| Sec. 1.1 Prop. 1.2 (`lines 103–113`) | `prop_equidistribution_cube`, `prop_equidistribution_cube_bool` | `Preliminaries` |
| Sec. 1.2 Def. 1.3 & eq. (1) (`lines 128–135`) | `sumsetThreshold_ineq`, `transSumsetThreshold_ineq`, `sumsetThreshold_image_range` | `Preliminaries` |
| Sec. 1.2 Thm. 1.4 (`lines 137–141`) | `main_result`, `main_result_atTop` | `MainTheorem` |
| Sec. 1.2 Cor. 1.5 (`lines 148–153`) | `corollary_main_result`, `corollary_main_result_atTop` | `MainTheorem` |
| Sec. 1.2 Optimality remark (`line 155`) | `exists_disjoint_support_sub_of_sumsetThreshold`, `exists_separated_sub_of_transSumsetThreshold` | `Preliminaries` |
| Sec. 1.2 Prop. 1.6 (`line 161`) | `prop_nonzero_prob_lower_bound`, `prop_nonzero_prob_lower_bound_of_nonempty` | `Preliminaries` |
| Sec. 1.2 Ex. 1.7 (`lines 165–169`) | `powerLowerBound_boolCube_of_disjoint`, `exists_powerLowerBound_boolCube` | `Preliminaries` |
| Sec. 1.2 Support distance (`line 179`) | `supportDist`, `supportBall` | `Preliminaries` |
| Sec. 2 Ex. 2.1 (`line 201`) | `isSeparated_one_example1Forms`, `example1_cubeDensity_not_indep`, `example1_augmented_cubeDensity_not_indep` | `AddedConditionExamples` |
| Sec. 2.1 Ex. 2.2 (`lines 208–210`) | `example2_zmodSupport_sub_ge`, `example2_implies_new_eq_zero`, `example2_cubeDensity_and_eq` | `AddedConditionExamples` |
| Sec. 2.1 Ex. 2.3 (`lines 212–218`) | `example3_zmodSupport_sub_ge`, `example3_cubeDensity_prod_eq`, `example3_maxSet_exp_rate`, `example3_maxSet_tendsto_one` | `AmplifiedBiasExample` |
| Sec. 2.2 Ex. 2.4 (`lines 223–239`) | `exists_example4_separated_forms`, `eventually_exists_example4_cubeDensity_ge_rpow` | `SeparatedPowerLowerBound` |
| Sec. 2.2 Rem. 2.5 (`lines 246–250`) | `example4_tail_surjective_on_boolCube`, `card_coeff_support_le_p_sub_two_le` | `SeparatedPowerLowerBound` |
| Sec. 3 Def. 3.1 (`lines 260–262`) | `IsLinearFormSunflower` | `SunflowerBalls` |
| Sec. 3.1 Prop. 3.2 (`lines 270–277`) | `cubeDensity_le_of_sunflower`, `cubeDensity_fin_le_of_sunflower` | `SunflowerBalls` |
| Sec. 3.2 Prop. 3.3 (`lines 284–292`) | `exists_sunflower_subset_of_ball`, `exists_sunflower_from_ball` | `SunflowerBalls` |
| Sec. 3.2 Cor. 3.4 (`lines 296–298`) | `cubeDensity_mem_le_of_ball`, `cubeDensity_le_of_ball` | `SunflowerBalls` |
| Sec. 3.3 Proof of Thm. 1.4 (`lines 302–312`) | `exists_separated_sub_or_ball_partition`, `cubeDensity_le_eps_of_sep_and_k_ge` | `GreedyBallDichotomy` |
| Sec. 4.1 Question 4.1 & Conj. 4.2 (`lines 341–356`) | `LinearMap.CubeDensityPowerDecayConjecture`, `ExpLinearFormSunflowerConjecture`, `cubeDensity_le_of_ball_of_sunflowerConjecture`, `cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture`, `two_pow_lt_sunflower_threshold` | `LinearFormSunflower`, `QuantitativeQuestions` |
| Sec. 4.2 Def. & Ex. (`lines 364–366`) | `IsDensityReducing`, `isDensityReducing_coordZero_bool`, `not_isDensityReducing_pairSum_bool` | `DensityReducing` |
| Sec. 4.2 Criterion (`line 368`) | `isDensityReducing_of_bounded_ball_card` | `MainTheorem` |
| Sec. 4.2 Question 4.3 & `S = F_p` (`lines 370–376`) | `IsDensityReducingCharacterization`, `satisfyingSetDensity_univ_le_of_finrank`, `isDensityReducing_univ_of_infinite_boundedMult`, `isDensityReducing_univ_iff_finite_satisfiable_of_finitelyMany_distinct` | `DensityReducing`, `FullSpaceAndDeduction` |
| Sec. 4.2 Question 4.4 (`lines 384–388`) | `filter_and_subset_add_mem_add`, `ImpliesCondition`, `FormalConditionClosure`, `IsCompleteConditionClosure` | `FullSpaceAndDeduction` |

# Classifying the Concentration of the Boolean Cube for Dependent Distributions (`arXiv:2408.02540`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source examined: Jonathan Root and Mark Kon, *Classifying the Concentration of the Boolean Cube for Dependent Distributions* (`arXiv:2408.02540`, submitted `2024-08-05`, compiled source `main.tex`).

### 1. Unnumbered Counting Theorem in Section 2.2.2

- **Source location**: Section 2.2.2 (`\subsubsection{A Positive Correlation Condition for Concentration}`, `main.tex`, unnumbered theorem immediately following Eq. `(\ref{sumerror})`), `arXiv:2408.02540` (`2024-08-05`).
- **Note**:
  1. **Vector count formula**: The theorem states that if $\mu$ is a probability distribution on $I_n = \{0, 1\}^n$ with $\mu^{(i)}(0) = 1/2$ for all $1 \leq i \leq n$ and the weighted error magnitudes are constant in $k \in \{1, \dots, n - 1\}$, then there exist
     $$2^{n - \lceil \frac{n-1}{2} \rceil} \binom{n}{\lceil \frac{n-1}{2} \rceil}$$
     vectors $y \in I_n$ satisfying $\int_{I_n} e^{t(d_H(x,y) - \E d_H(x,y))} \, d\mu(x) \leq e^{nt^2/2}$. For $n = 3$, this expression evaluates to $2^{3 - 1}\binom{3}{1} = 12$, whereas $I_3 = \{0, 1\}^3$ contains only $2^3 = 8$ vectors in total (and similarly exceeds $2^n$ for every $n \geq 3$). In the inductive decomposition, there are $n - 1$ error terms $k = 1, \dots, n - 1$ (which depend on $y_2, \dots, y_n$, while $y_1 \in \{0, 1\}$ is unconstrained), and requiring at least $\lceil \frac{n-1}{2} \rceil$ of these $n - 1$ terms to be nonpositive yields
     $$2 \sum_{j = \lceil \frac{n-1}{2} \rceil}^{n-1} \binom{n-1}{j} \geq 2^{n-1}$$
     vectors $y \in I_n$ (for instance, $6 \geq 4$ vectors at $n = 3$).
  2. **Weight exponent in the proportionality assumption**: In Theorem `errorbound` and Eq. `(\ref{sumerror})`, the $k$-th error term $E_{k, x', y', t}$ enters with weight $e^{(n - k - 1)t^2 / 2}$, whereas the theorem statement omits the factor $1/2$ in the exponent and writes $e^{(n - k - 1)t^2} \lvert E_{k, y', x', t} \rvert$. Including the factor $1/2$ in the exponent aligns the hypothesis with Eq. `(\ref{sumerror})` so that negative weighted error terms cancel positive ones of equal weighted magnitude.
- **Counterexample in Lean**: `Papers.arxiv_2408_02540.unnumbered_thm_sec2_2_2_counterexample` in [`InductiveError.lean`](Papers/arxiv_2408_02540/InductiveError.lean) takes $n = 3$, $t = 1$, and the fair product distribution `uniformCubeMeasure 3` on `Fin 3 → Bool` (which satisfies $\mu^{(i)}(\{\mathrm{false}\}) = 1/2$ for all $i$ and $e^{(3 - k - 1)t^2}\lvert E_k \rvert = 0$ for all $1 \leq k < 3$) and proves that no `S : Finset (Fin 3 → Bool)` can have cardinality $2^{3 - \lceil (3 - 1)/2 \rceil} \binom{3}{\lceil (3 - 1)/2 \rceil} = 12$.
- **Amended formalization in Lean**:
  - `Papers.arxiv_2408_02540.exists_card_eq_two_mul_sum_choose_integral_centeredExpHamming_le` proves that for $n \geq 1$, $t > 0$, $\mu^{(i)}(\{\mathrm{false}\}) = 1/2$, and constant $e^{(n - k - 1)t^2 / 2} \lvert E_{k, x', y', t} \rvert$ across $1 \leq k < n$, there exists a subset `S : Finset (Fin n → Bool)` of cardinality $2 \sum_{j = \lceil (n - 1)/2 \rceil}^{n-1} \binom{n-1}{j}$ on which $\int_{I_n} e^{t(d_H(x,y) - \E d_H(x,y))} \, d\mu(x) \leq e^{nt^2/2}$.
  - `Papers.arxiv_2408_02540.exists_card_ge_two_pow_sub_one_integral_centeredExpHamming_le` deduces the lower bound $2^{n - 1} \leq \lvert S \rvert$.

### 2. Routine Formalization Notes

- **Nonzero subset measure in Section 3**: In Section 3, the theorem assumes $A \subset I_n$ is nonempty and divides by $\mu_n(A)$ on the right-hand side. To avoid division by zero on null subsets while also preserving the full hypothesis of nonempty subsets, [`LipschitzConcentration.lean`](Papers/arxiv_2408_02540/LipschitzConcentration.lean) provides both the cleared-denominator inequality `measureReal_mul_integral_exp_hammingSetDist_le` for all nonempty `A : Set (Fin n → Bool)` and the division form `integral_exp_hammingSetDist_le` under `0 < μ.real A` (while omitting the unused assumptions $c_k \leq 1$ and $c_k \downarrow 1/2$).

## Source & Attribution

- **Title**: *Classifying the Concentration of the Boolean Cube for Dependent Distributions*
- **Author(s)**: Jonathan Root, Mark Kon
- **Copyright**: Copyright © 2024 Jonathan Root, Mark Kon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02540 (`arXiv:2408.02540v2`); arXiv math.PR (2024), submitted 2024-08-05
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formalizable compiled definitions, lemmas, propositions, and theorems in Sections 2 and 3 of Jonathan Root and Mark Kon, *Classifying the Concentration of the Boolean Cube for Dependent Distributions* (`arXiv:2408.02540`, compiled source `main.tex`, stopping at `\end{document}` and excluding `%`-commented draft lines), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Boolean cube and conditional structure**: Modeled directly on `Fin n → Bool` equipped with `Measure (Fin n → Bool)`, `hammingDist`, `Hamming.toHamming`, `Metric.infDist`, `ProbabilityTheory.cond`, and `eLpNorm`.
- **Statement discrepancies**: The unnumbered counting theorem in Section 2.2.2 has a cardinality formula (`12 > 8` at `n = 3`) and an un-halved weight exponent that do not match the inductive sum; both a concrete counterexample and the repaired counting theorem with its $2^{n-1}$ corollary are formalized and documented in `## Formalization Notes`.
- **Generalizations**: The Section 3 exponential concentration bound for `hammingSetDist x A` omits the unused monotonicity and `c_k ≤ 1` hypotheses on the upper bounds `c_k`, and is proved both in cleared-denominator form for all nonempty `A` and in exact division form whenever `0 < μ.real A`.

## Module Structure & Source Correspondence

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2408_02540.lean`](Papers/arxiv_2408_02540/) | Re-exports all four paper modules |
| Sec. 2.1: Marginals & conditional deviations | [`Preliminaries.lean`](Papers/arxiv_2408_02540/Preliminaries.lean) | `prefixProj`, `prefixMeasure`, `coordMeasure`, `condProbBit`, `condDev`, `integral_hammingDist_eq_sum_coordMeasure` |
| Sec. 2.1: Lemma `hoeffding` | [`Preliminaries.lean`](Papers/arxiv_2408_02540/Preliminaries.lean) | `cosh_le_exp_sq_div_two`, `hoeffding_lemma_of_abs_le`, `hoeffding_lemma`, `integral_centeredExp_single_coord_le` |
| Sec. 2.2.1: Theorem `errorbound` | [`InductiveError.lean`](Papers/arxiv_2408_02540/InductiveError.lean) | `centeredExpHamming`, `inductiveErrorTerm`, `weightedInductiveErrorSum`, `integral_centeredExpHamming_succ_eq`, `integral_centeredExpHamming_le` |
| Sec. 2.2.2: Proposition `positiveprop` | [`InductiveError.lean`](Papers/arxiv_2408_02540/InductiveError.lean) | `inductiveErrorTerm_nonpos_iff`, `inductiveErrorTerm_neg_iff`, `inductiveErrorTerm_opposite_sign` |
| Sec. 2.2.2: Def. `PA`, Lemma `NAcondition`, Theorem `PAtheorem` | [`InductiveError.lean`](Papers/arxiv_2408_02540/InductiveError.lean) | `HasPosCorr`, `HasNegCorr`, `HasPosCorr.negCorr_update_not`, `integral_centeredExpHamming_le_of_hasPosCorr`, `exists_hasPosCorr_and_integral_centeredExpHamming_le` |
| Sec. 2.2.2: Unnumbered counting theorem (formalization note & repair) | [`InductiveError.lean`](Papers/arxiv_2408_02540/InductiveError.lean) | `unnumbered_thm_sec2_2_2_counterexample`, `exists_card_eq_two_mul_sum_choose_integral_centeredExpHamming_le`, `exists_card_ge_two_pow_sub_one_integral_centeredExpHamming_le` |
| Sec. 2.2.3: Lemma `productformulasmallvariance` | [`SmallVariance.lean`](Papers/arxiv_2408_02540/SmallVariance.lean) | `prod_add_exp_sq_div_two_eq` |
| Sec. 2.2.3: Proposition `boundonerror` | [`SmallVariance.lean`](Papers/arxiv_2408_02540/SmallVariance.lean) | `condDevSupNorm`, `smallVarFactor`, `smallVarCoeff`, `abs_inductiveErrorTerm_one_le`, `abs_inductiveErrorTerm_le` |
| Sec. 2.2.3: Theorem `smallvariancebound` & witness | [`SmallVariance.lean`](Papers/arxiv_2408_02540/SmallVariance.lean) | `integral_centeredExpHamming_le_smallVariance`, `integral_centeredExpHamming_uniformCubeMeasure_le`, `exists_nontrivial_smallVariance_witness` |
| Sec. 3: Unnumbered theorem (`Lipschitzuniform`) & witness | [`LipschitzConcentration.lean`](Papers/arxiv_2408_02540/LipschitzConcentration.lean) | `hammingSetDist`, `abs_hammingSetDist_sub_le`, `sliceFalse`, `sliceTrue`, `measureReal_mul_integral_exp_hammingSetDist_le`, `integral_exp_hammingSetDist_le`, `exists_nontrivial_dependent_cube_witness` |

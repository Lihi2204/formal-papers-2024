# Nearest Neighbor Representations of Neural Circuits (`arXiv:2402.08751v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kordag Mehmet Kilic, Jin Sima, and Jehoshua Bruck,
*"Nearest Neighbor Representations of Neural Circuits"* (`arXiv:2402.08751v2`, 2024).

All definitions, intermediate constructions, and headline theorems are formalized unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2402_08751`, building on `Mathlib`, `Cslib`, and `CslibFrontier`
(`Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.BitString.weight`,
`Cslib.BooleanFunction.IsSymmetric`, `Cslib.threshold`, `Cslib.parity`, `Cslib.parityOn`).

## Source & Attribution

- **Title**: *Nearest Neighbor Representations of Neural Circuits*
- **Author(s)**: Kordag Mehmet Kilic, Jin Sima, Jehoshua Bruck
- **Copyright**: Copyright © 2024 Kordag Mehmet Kilic, Jin Sima, Jehoshua Bruck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08751 (`arXiv:2402.08751v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2402_08751/Basic.lean`: Definitions 1–4 (`NNRep`, `RationalNNRep`, `nnComplexity`,
  `ratResolution`, `vecResolution`, `matResolution`, `diagGram`), threshold gates
  (`linearThresholdFn`, `exactThresholdFn`, `IsLinearThreshold`, `IsExactThreshold`), polytopes
  (`polytopeFn`, `linearSystemFn`), regularity conditions (`RegularityConditions`), symmetric
  interval boundaries (`rightBoundaries`, `leftBoundaries`, `bothBoundaries`, `intervalCount`),
  Linear/Exact Decision Lists (`LinearDecisionList`, `ExactDecisionList`), Equation (2)
  (`domGate`, `evalDecisionListAux_eq_domGate`), and benchmark Boolean functions (`andFn`, `orFn`,
  `eqFn`, `compFn`, `ip2Fn`, `ombFn`, `composeDisjoint`).
- `Papers/arxiv_2402_08751/Polytope.lean`: Theorem 1 (`theorem_polytope`), single-positive-anchor
  converse remark (`nnRep_single_pos_is_polytope`), and Corollary 1.1 (`corollary_polytope_eq`).
- `Papers/arxiv_2402_08751/Muroga.lean`: Muroga's integer weight bound (`exists_muroga_weights`)
  and rational unit-sphere stereographic approximation (`exists_ratUnit_threshold`), used to
  obtain the exact `O(n log n)` resolution bounds in Corollary 3.1.
- `Papers/arxiv_2402_08751/SymELT.lean`: Theorem 2 (`theorem_sym_elt`) and Corollary 2.1
  (`corollary_and_eq`, `corollary_or_eq`, `corollary_parity_eq`).
- `Papers/arxiv_2402_08751/SymLT.lean`: Theorem 3 (`theorem_sym_lt`), constant-`g` counterexample
  (`theorem_sym_lt_const_counterexample`), Corollary 3.1 (`corollary_and_lt`, `corollary_or_lt`,
  `corollary_parity_lt`), `theorem_ip2`, and `theorem_parity_comp`.
- `Papers/arxiv_2402_08751/LDL.lean`: Unified LDL anchor engine (`ldl_engine`) and Theorem 4
  (`theorem_ldl`).
- `Papers/arxiv_2402_08751/LDLGeneralized.lean`: Full-rank integer perturbation, SPD Gram-matrix
  Hadamard/adjugate bounds, Theorem 5 (`theorem_ldl_generalized`), Corollary 5.1
  (`corollary_sym_ldl`), and Conjecture 1 (`ldlComplexity`, `ldlNNConjecture`,
  `nnComplexity_le_ldlComplexity_add_one`).
- `Papers/arxiv_2402_08751/EDL.lean`: Theorem 6 (`theorem_edl`) and Corollary 6.1
  (`corollary_omb_eq`, `corollary_omb_eq_of_le_pow`).

## Theorem Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2402_08751.*`) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:199-201`) | `NNRep`, `RationalNNRep`, `RationalNNRep.toNNRep` | Real and rational nearest neighbor representations over `{0,1}^n` |
| Definition 2 (`main.tex:203-205`) | `nnComplexity` | Minimum anchor count `NN(f)` of an NN representation |
| Definition 3 (`main.tex:222-226`) | `ratResolution`, `vecResolution`, `matResolution`, `RationalNNRep.resolution` | Bit-length resolution `RES` of rational scalars, vectors, matrices, and NN representations |
| Definition 4 (`main.tex:311-315`) | `Cslib.BooleanFunction.IsSymmetric`, `intervalCount`, `leftBoundaries`, `rightBoundaries`, `bothBoundaries` | Symmetric Boolean functions and their Hamming-weight intervals `I(f)` |
| Equation (2) (`main.tex:336-339`) | `domGate`, `evalDecisionListAux_eq_domGate` | Equivalence of decision lists and `DOM` gates |
| Table 1 (`main.tex:470-500`) | `theorem_ip2`, `theorem_parity_comp` | `IP2_{2n}` has size `2^n`, resolution `≤ 3`; `PARITY_m ∘ COMP_{2n}` has size `≤ 2^m`, resolution `≤ 2n + 5` |
| Section 2 Converse Remark (`main.tex:505-507`) | `nnRep_single_pos_is_polytope` | Converse: any NN representation with one positive anchor computes a polytope |
| Theorem 1 (`main.tex:553-556`) | `theorem_polytope` | Polytopes `A x ≤ b` have size `≤ m + 1` and resolution `O(RES(diag(A Aᵀ)))` |
| Corollary 1.1 (`main.tex:663-666`) | `corollary_polytope_eq` | Linear systems `W x = b` have size `≤ 2m + 1` and resolution `O(RES(diag(W Wᵀ)))` |
| Regularity Conditions (`main.tex:680-686`) | `RegularityConditions` | Equal row norms, row orthogonality, and binary feasibility `W x* = b` |
| Theorem 2 (`main.tex:690-695`) | `theorem_sym_elt` | `SYM ∘ ELT` under regularity: size `≤ ∑_{t ∈ L(g)} C(m, m - t) 2^{m - t}` and resolution `O(log m + RES(diag(W Wᵀ)))` |
| Corollary 2.1 (`main.tex:803-825`) | `corollary_and_eq`, `corollary_or_eq`, `corollary_parity_eq` | `AND_m ∘ EQ_{2n}` (`≤ 2m + 1`), `OR_m ∘ EQ_{2n}` (`≤ (m + 2) 2^{m-1}`), `PARITY_m ∘ EQ_{2n}` (`≤ 3^m`), all with `O(n)` resolution |
| Theorem 3 (`main.tex:831-836`) | `theorem_sym_lt`, `theorem_sym_lt_const_counterexample` | `SYM ∘ LT` for non-constant `g` under regularity: size `≤ ∑_{t ∈ 𝒯} C(m, m - t)` and resolution `O(log m + RES(diag(W Wᵀ)))` |
| Corollary 3.1 (`main.tex:869-890`) | `corollary_and_lt`, `corollary_or_lt`, `corollary_parity_lt` | `AND_m ∘ LT_n` (`≤ m + 1`), `OR_m ∘ LT_n` (`≤ m + 1`), `PARITY_m ∘ LT_n` (`≤ 2^m`), all with `O(n log n)` resolution |
| Theorem 4 (`main.tex:1036-1039`) | `theorem_ldl` | `LDL` of depth `m` under regularity: size `≤ m + 1`, resolution `O((m + 1)(RES(diag(W Wᵀ)) + 1))` |
| Theorem 5 (`main.tex:1125-1128`) | `theorem_ldl_generalized` | Arbitrary `LDL` of depth `m ≤ n`: size `≤ m + 1`, resolution `O((m + 1)(RES(diag(W Wᵀ)) + 1))` |
| Corollary 5.1 (`main.tex:1191-1194`) | `corollary_sym_ldl` | For every symmetric Boolean function `f`, `NN(f) ≤ I(f)` |
| Conjecture 1 & Remark (`main.tex:1247-1251`) | `ldlComplexity`, `ldlNNConjecture`, `nnComplexity_le_ldlComplexity_add_one` | Statement of `NN(f) ≤ LDL(f) + 1` and unconditional proof whenever `LDL(f) ≤ n` |
| Theorem 6 (`main.tex:1255-1258`) | `theorem_edl` | `EDL` of depth `m` under regularity: size `≤ (m + 1) 2^m`, resolution `O(log m + RES(diag(W Wᵀ)))` |
| Corollary 6.1 (`main.tex:1337-1340`) | `corollary_omb_eq`, `corollary_omb_eq_of_le_pow` | `OMB_m ∘ EQ_{2n}`: size `≤ (m + 1) 2^m`, resolution `O(log m + n)` unconditionally and `O(n)` for `m ≤ 2^n` |

## Formalization Notes

1. **Definition 3 (`ratResolution`, `main.tex:222-226`) sign-invariant resolution.**
   Definition 3 in `main.tex:223` literally writes
   `RES(a/b) = ⌈max{log₂ |a + 1|, log₂ |b + 1|}⌉` for coprime integers `a, b` (`b ≠ 0`).
   Taking `|a + 1|` literally yields `log₂ 0` at `a = -1` (e.g., `q = -1`) and breaks sign
   invariance (`|(-2) + 1| = 1 < 3 = |2 + 1|`, witnessed by
   `Papers.arxiv_2402_08751.ratResolution_literal_num_defect`) as well as invariance under
   `(a, b) ↦ (-a, -b)`. `Papers.arxiv_2402_08751.ratResolution` defines `RES(q)` for reduced
   `q = a / b` (`a = q.num`, `b = q.den > 0`) as `⌈max{log₂(|a| + 1), log₂(b + 1)}⌉`, which is
   sign-invariant (`ratResolution_neg`), well-defined and nonzero at `-1` (`ratResolution_neg_one`),
   agrees identically with the literal expression for all `q ≥ 0` (including `diagGram` and the
   `0.5` example at `main.tex:228`), and dominates `|a + 1|` everywhere
   (`abs_num_add_one_le_natAbs_add_one`), so every anchor-resolution upper bound strictly implies
   the corresponding bound for the literal numerator wherever it is finite.

2. **Corollary 2.1(b) (`corollary_or_eq`, `main.tex:803-825`) positivity guard.**
   In Corollary 2.1 (`main.tex:818`), the stated size bound `(m + 2) 2^{m - 1}` for
   `OR_m ∘ EQ_{2n}` implicitly assumes `m ≥ 1` (since `2^{m - 1}` is `2^{-1}` for `m = 0`).
   `Papers.arxiv_2402_08751.corollary_or_eq` explicitly includes `0 < m` so the bound avoids
   natural-number subtraction truncation at `m = 0`.

3. **Theorem 3 (`main.tex:831-836`) constant top gate boundary case.**
   In Section 3 of `main.tex` (`main.tex:831-836`), Theorem 3 sums `C(m, m - t)` over the boundary
   set `𝒯 = bothBoundaries g` (which collects right endpoints `k` and left endpoints `k + 1` of
   transitions between adjacent Hamming-weight intervals). When `g` is a constant symmetric
   function (`intervalCount g = 1`), `bothBoundaries g` is empty and the stated sum evaluates to
   `0`, whereas every Boolean function satisfies `1 ≤ nnComplexity f`. The compiling witness
   `Papers.arxiv_2402_08751.theorem_sym_lt_const_counterexample` records this boundary case under
   all regularity conditions, and `Papers.arxiv_2402_08751.theorem_sym_lt` explicitly includes the
   non-constancy hypothesis `2 ≤ intervalCount g`.

4. **Theorem 4 (`main.tex:1036-1039`) integer weight matrix hypothesis.**
   The prose statement of Theorem 4 (`main.tex:1038`) writes `W ∈ ℝ^{m × n}`, while Section 1,
   the Section 3 regularity conditions, and the proof (`main.tex:1044-1046`) use integer weights
   with integer scaling `2 wᵀ x ≥ 2 b - 1` and the rational bit-length resolution
   `RES(diag(W Wᵀ))`. In `Papers.arxiv_2402_08751.theorem_ldl`, `LinearDecisionList` uses integer
   weights `W ∈ ℤ^{m × n}` and biases `b ∈ ℤ^m`, matching the paper's proof and Theorem 5.

5. **Theorem 5 (`main.tex:1125-1128`) resolution bound without `RES(W⁺)`.**
   Theorem 5 (`main.tex:1127`) states resolution `O(RES(W⁺) + m RES(diag(W Wᵀ)))`. Using
   a row-by-row integer perturbation `W̃_i ∈ {4 W_i, 4 W_i + e_j}` and an elementary rational
   Schur-complement proof of Hadamard's inequality for symmetric positive definite Gram matrices
   `G = W̃ W̃ᵀ` (bounding both `G.det ≤ M^m` and `|(adj G)_{ij}| ≤ M^{m - 1}`),
   `Papers.arxiv_2402_08751.theorem_ldl_generalized` proves the strictly stronger resolution bound
   `14 * (m + 1) * (vecResolution (diagGram L.weights) + 6)` (`O((m + 1)(RES(diag(W Wᵀ)) + 1))`),
   which requires no `RES(W⁺)` term.

6. **Corollary 3.1 (`main.tex:869-890`) exact `O(n log n)` resolution without equal norms.**
   For `SYM_m ∘ LT_n` (`main.tex:871`), arbitrary `n`-input LTFs need not have equal-norm integer
   weights across the `m` gates. `Papers.arxiv_2402_08751.Muroga` proves Muroga's integer weight
   bound (`exists_muroga_weights`: `|w_j|, |b| ≤ (n + 1)^{n + 1}`) and rational stereographic
   projection onto the unit sphere (`exists_ratUnit_threshold`), allowing
   `Papers.arxiv_2402_08751.corollary_and_lt`, `corollary_or_lt`, and `corollary_parity_lt` to
   establish the literal `O(n log n)` resolution bounds (with explicit bound
   `16 * (n + 2) * Nat.clog 2 (n + 2) + 40` for `PARITY_m ∘ LT_n`) with zero equal-norm assumption
   and zero `log m` dependence.

7. **Corollary 6.1 (`main.tex:1337-1340`) resolution regime.**
   For `OMB_m ∘ EQ_{2n}` (`main.tex:1339`), the construction of Theorem 6 places
   coefficients `(k + 1) / ((m + 1) S)` on the `m` disjoint `2n`-bit blocks, giving denominator
   `(m + 1) S` of bit-length `⌈log₂(m + 2)⌉ + O(n)`. `Papers.arxiv_2402_08751.corollary_omb_eq`
   proves the sharp unconditional bound `Nat.clog 2 (m + 2) + 2 * n + 4` (`O(log m + n)`), and
   `Papers.arxiv_2402_08751.corollary_omb_eq_of_le_pow` derives the `O(n)` bound `3 * n + 6`
   whenever `m ≤ 2^n`.

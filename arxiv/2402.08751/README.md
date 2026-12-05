# Nearest Neighbor Representations of Neural Circuits (`arXiv:2402.08751`)

Lean 4 formalization of Kordag Mehmet Kilic, Jin Sima, and Jehoshua Bruck,
*"Nearest Neighbor Representations of Neural Circuits"* (`arXiv:2402.08751`, 2024).

All definitions, intermediate constructions, and headline theorems are formalized unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2402_08751`, building on `Mathlib` and `Cslib` (`Cslib.BitString`,
`Cslib.BooleanFunction`, `Cslib.BitString.weight`, `Cslib.BooleanFunction.IsSymmetric`,
`Cslib.threshold`, `Cslib.parity`, `Cslib.parityOn`).

## Source & Attribution

- **Title**: *Nearest Neighbor Representations of Neural Circuits*
- **Author(s)**: Kordag Mehmet Kilic, Jin Sima, Jehoshua Bruck
- **Copyright**: Copyright © 2024 Kordag Mehmet Kilic, Jin Sima, Jehoshua Bruck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08751 (`arXiv:2402.08751`, v2)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2402_08751.lean`: Barrel module re-exporting all eight submodules.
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
| Definition 1 (Section 1) | `NNRep`, `RationalNNRep`, `NNRep.ofRational` | Real and rational nearest neighbor representations over `{0,1}^n` |
| Definition 2 (Section 1) | `nnComplexity` | Minimum anchor count `NN(f)` of an NN representation |
| Definition 3 (Section 1) | `ratResolution`, `vecResolution`, `matResolution`, `RationalNNRep.resolution` | Bit-length resolution `RES` of rational scalars, vectors, matrices, and NN representations |
| Definition 4 (Section 1) | `Cslib.BooleanFunction.IsSymmetric`, `intervalCount`, `leftBoundaries`, `rightBoundaries`, `bothBoundaries` | Symmetric Boolean functions and their Hamming-weight intervals `I(f)` |
| Equation (2) (`eq:ldl_lt`, Section 1) | `domGate`, `evalDecisionListAux_eq_domGate` | Equivalence of decision lists and `DOM` gates |
| Table 1 (`tab:nn`, Section 1) | `theorem_ip2`, `theorem_parity_comp` | `IP2_{2n}` has size `2^n`, resolution `≤ 3`; `PARITY_m ∘ COMP_{2n}` has size `≤ 2^m`, resolution `≤ 2n + 5` |
| Section 2 Converse Remark | `nnRep_single_pos_is_polytope` | Converse: any NN representation with one positive anchor computes a polytope |
| Theorem 1 (`th:polytope`, Section 2) | `theorem_polytope` | Polytopes `A x ≤ b` have size `≤ m + 1` and resolution `O(RES(diag(A Aᵀ)))` |
| Corollary 1.1 (`cor:polytope_eq`, Section 2) | `corollary_polytope_eq` | Linear systems `W x = b` have size `≤ 2m + 1` and resolution `O(RES(diag(W Wᵀ)))` |
| Regularity Conditions (Section 3) | `RegularityConditions` | Equal row norms, row orthogonality, and binary feasibility `W x* = b` |
| Theorem 2 (`th:sym_elt`, Section 3) | `theorem_sym_elt` | `SYM ∘ ELT` under regularity: size `≤ ∑_{t ∈ L(g)} C(m, m - t) 2^{m - t}` and resolution `O(log m + RES(diag(W Wᵀ)))` |
| Corollary 2.1 (`cor:sym_eq`, Section 3) | `corollary_and_eq`, `corollary_or_eq`, `corollary_parity_eq` | `AND_m ∘ EQ_{2n}` (`≤ 2m + 1`), `OR_m ∘ EQ_{2n}` (`≤ (m + 2) 2^{m-1}`), `PARITY_m ∘ EQ_{2n}` (`≤ 3^m`), all with `O(n)` resolution |
| Theorem 3 (`th:sym_lt`, Section 3) | `theorem_sym_lt`, `theorem_sym_lt_const_counterexample` | `SYM ∘ LT` for non-constant `g` under regularity: size `≤ ∑_{t ∈ 𝒯} C(m, m - t)` and resolution `O(log m + RES(diag(W Wᵀ)))` |
| Corollary 3.1 (`cor:sym_lt`, Section 3) | `corollary_and_lt`, `corollary_or_lt`, `corollary_parity_lt` | `AND_m ∘ LT_n` (`≤ m + 1`), `OR_m ∘ LT_n` (`≤ m + 1`), `PARITY_m ∘ LT_n` (`≤ 2^m`), all with `O(n log n)` resolution |
| Theorem 4 (`th:ldl`, Section 4) | `theorem_ldl` | `LDL` of depth `m` under regularity: size `≤ m + 1`, resolution `O((m + 1)(RES(diag(W Wᵀ)) + 1))` |
| Theorem 5 (`th:ldl_generalized`, Section 4) | `theorem_ldl_generalized` | Arbitrary `LDL` of depth `m ≤ n`: size `≤ m + 1`, resolution `O((m + 1)(RES(diag(W Wᵀ)) + 1))` |
| Corollary 5.1 (`cor:sym_ldl`, Section 4) | `corollary_sym_ldl` | For every symmetric Boolean function `f`, `NN(f) ≤ I(f)` |
| Conjecture 1 & Remark (Section 4) | `ldlComplexity`, `ldlNNConjecture`, `nnComplexity_le_ldlComplexity_add_one` | Statement of `NN(f) ≤ LDL(f) + 1` and unconditional proof whenever `LDL(f) ≤ n` |
| Theorem 6 (`th:edl`, Section 4) | `theorem_edl` | `EDL` of depth `m` under regularity: size `≤ (m + 1) 2^m`, resolution `O(log m + RES(diag(W Wᵀ)))` |
| Corollary 6.1 (`cor:edl`, Section 4) | `corollary_omb_eq`, `corollary_omb_eq_of_le_pow` | `OMB_m ∘ EQ_{2n}`: size `≤ (m + 1) 2^m`, resolution `O(log m + n)` unconditionally and `O(n)` for `m ≤ 2^n` |

## Formalization Notes

1. **Theorem 3 (`th:sym_lt`) constant top gate boundary case.**
   In Section 3 of `main.tex`, Theorem 3 sums `C(m, m - t)` over the boundary set
   `𝒯 = bothBoundaries g` (which collects right endpoints `k` and left endpoints `k + 1` of
   transitions between adjacent Hamming-weight intervals). When `g` is a constant symmetric
   function (`intervalCount g = 1`), `bothBoundaries g` is empty and the stated sum evaluates to
   `0`, whereas every Boolean function satisfies `1 ≤ nnComplexity f`. The compiling witness
   `Papers.arxiv_2402_08751.theorem_sym_lt_const_counterexample` records this boundary case under
   all regularity conditions, and `Papers.arxiv_2402_08751.theorem_sym_lt` explicitly includes the
   non-constancy hypothesis `2 ≤ intervalCount g`.

2. **Theorem 4 (`th:ldl`) integer weight matrix hypothesis.**
   The prose statement of Theorem 4 (Section 4 of `main.tex`) writes `W ∈ ℝ^{m × n}`, while the
   proof uses integer scaling `2 wᵀ x ≥ 2 b - 1` and the rational bit-length resolution
   `RES(diag(W Wᵀ))`. In `Papers.arxiv_2402_08751.theorem_ldl`, `LinearDecisionList` uses integer
   weights `W ∈ ℤ^{m × n}` and biases `b ∈ ℤ^m`, matching the paper's proof and Theorem 5.

3. **Theorem 5 (`th:ldl_generalized`) resolution bound without `RES(W⁺)`.**
   Theorem 5 (Section 4 of `main.tex`) states resolution `O(RES(W⁺) + m RES(diag(W Wᵀ)))`. Using
   a row-by-row integer perturbation `W̃_i ∈ {4 W_i, 4 W_i + e_j}` and an elementary rational
   Schur-complement proof of Hadamard's inequality for symmetric positive definite Gram matrices
   `G = W̃ W̃ᵀ` (bounding both `G.det ≤ M^m` and `|(adj G)_{ij}| ≤ M^{m - 1}`),
   `Papers.arxiv_2402_08751.theorem_ldl_generalized` proves the strictly stronger resolution bound
   `14 * (m + 1) * (vecResolution (diagGram L.weights) + 6)` (`O((m + 1)(RES(diag(W Wᵀ)) + 1))`),
   which requires no `RES(W⁺)` term.

4. **Corollary 3.1 (`cor:sym_lt`) exact `O(n log n)` resolution.**
   For `PARITY_m ∘ LT_n` (Section 3 of `main.tex`), an arbitrary `n`-input LTF need not have
   equal-norm weights across the `m` gates. `Papers.arxiv_2402_08751.Muroga` proves Muroga's
   integer weight bound (`exists_muroga_weights`: `|w_j|, |b| ≤ (n + 1)^{n + 1}`) and rational
   stereographic projection onto the unit sphere (`exists_ratUnit_threshold`), allowing
   `Papers.arxiv_2402_08751.corollary_parity_lt` to establish the literal `O(n log n)` resolution
   bound `16 * (n + 2) * Nat.clog 2 (n + 2) + 40` with zero equal-norm assumption and zero `log m`
   dependence.

5. **Corollary 6.1 (`cor:edl`) resolution regime.**
   For `OMB_m ∘ EQ_{2n}` (Section 4 of `main.tex`), the construction of Theorem 6 places
   coefficients `(k + 1) / ((m + 1) S)` on the `m` disjoint `2n`-bit blocks, giving denominator
   `(m + 1) S` of bit-length `⌈log₂(m + 2)⌉ + O(n)`. `Papers.arxiv_2402_08751.corollary_omb_eq`
   proves the sharp unconditional bound `Nat.clog 2 (m + 2) + 2 * n + 4` (`O(log m + n)`), and
   `Papers.arxiv_2402_08751.corollary_omb_eq_of_le_pow` derives the `O(n)` bound `3 * n + 6`
   whenever `m ≤ 2^n`.

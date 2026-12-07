# Formalization of "Permanental Inequalities for Totally Positive Matrices"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement and display discrepancies identified while formalizing
Mark Skandera and Daniel Soskin, *"Permanental Inequalities for Totally Positive Matrices"*
(`main.tex`, `arXiv:2406.00963v1`, 2025-01-31). Routine minor
typos fixed directly in signatures (for instance, writing `q` in place of `r` in the second
multinomial denominator `(n; \mu_1, \dots, \mu_r)` in Problem 4.3, `main.tex` line 2082, and
clarifying "sum of products of `1 × 1` and `2 × 2` matrix minors" for homogeneous degree-`3`
expressions at `main.tex` line 2118) are also noted here for completeness.

### 1. Bijectivity of `M \mapsto \iota(M)` without surjectivity (`main.tex` line 1188)

- **Source location**: `main.tex`, Section 2, line 1188
  (`arXiv:2406.00963v1`): *"Clearly the map $M \mapsto \iota(M)$ is bijective, with inverse given
  by $(\alpha_1, \dots, \alpha_n)$."*
- **Note**: Earlier in Section 2 (`\label{eq:MO}`, `main.tex` line 1021),
  $r$-element multisets of $[n]$ are defined with multiplicities $\alpha_i \ge 0$ (allowing zero
  multiplicities, i.e., multisets omitting elements of $[n]$). On arbitrary `r`-element multisets
  `M : Fin r →o Fin n`, the map `parabolicGenSet : (Fin r →o Fin n) → Set (Fin (r - 1))` fails
  to be injective and fails to be surjective onto parabolic generator subsets whose complement has
  size `n - 1`:
  - Two distinct constant multisets `OrderHom.const (Fin 2) 0` and `OrderHom.const (Fin 2) 1` on
    `n = 2, r = 2` both map to `Set.univ : Set (Fin 1)`.
  - For `n = 2, r = 3`, the empty set `∅ : Set (Fin 2)` has complement of cardinality `2 ≠ 1` and
    does not lie in the range of `parabolicGenSet`.
  - When `r = 0` and `n ≥ 1`, no multiset maps onto $[n]$.
- **Lean witnesses & repair (`Papers.arxiv_2406_00963.DoubleCosets`)**:
  - Counterexamples: `erratum_parabolicGenSet_not_injective` (`n = 2, r = 2`) and
    `erratum_parabolicGenSet_not_surjective` (`n = 2, r = 3`).
  - Exact repair: `surjectiveMultisetEquivParabolic` proves that for `1 ≤ n` and `1 ≤ r`,
    `parabolicGenSet` restricts to an exact bijection between surjective `r`-element multisets
    `{M : Fin r →o Fin n // Function.Surjective M}` (all multiplicities `α_i ≥ 1`) and subsets
    `S : Finset (Fin (r - 1))` satisfying `(Finset.univ \ S).card = n - 1`.

### 2. Extra nonvanishing summand in the `\mathcal{A}_{1123, 1222}` minor decomposition (`main.tex` line 1594)

- **Source location**: `main.tex`, Section 2, line 1594
  (`arXiv:2406.00963v1`), in the worked decomposition of
  `(x_{1123, 1222})^{1234, 1234} - (x_{1123, 1222})^{1234, 2314}` following Theorem 2.6:
  `= \det [x_{1,1} x_{1,2}; x_{1,1} x_{2,2}] x_{2,2} x_{3,2} + x_{1,2} \det [x_{1,1} x_{1,2}; x_{2,1} x_{2,2}] x_{3,2}`.
- **Note**: In the Bruhat covering chain `1234 < 2134 < 2314`, the first step
  exchanges rows `[1, 1]` and columns `[1, 2]`, so the resulting `2 × 2` minor is
  `\det [x_{1,1} x_{1,2}; x_{1,1} x_{1,2}] = 0` (the monomial difference
  `(x_{1123, 1222})^{1234, 1234} - (x_{1123, 1222})^{1234, 2134}` vanishes identically). Line 1594
  prints `x_{2,2}` instead of `x_{1,2}` in the `(2, 2)` entry of the first `2 × 2` minor, creating
  a nonzero spurious summand `\det [x_{1,1} x_{1,2}; x_{1,1} x_{2,2}] x_{2,2} x_{3,2}` whose
  evaluation differs from `x_{1,1} x_{1,2} x_{2,2} x_{3,2} - x_{1,2}^2 x_{2,1} x_{3,2}` on totally
  positive `3 × 3` matrices.
- **Lean witnesses & repair (`Papers.arxiv_2406_00963.MonomialOrder`)**:
  - Counterexample on `TP_3`: `erratum_example1123_minor_decomp_ne_displayed` exhibits an explicit
    totally positive `3 × 3` matrix at which the displayed right-hand side evaluates strictly larger
    than `(x_{1123, 1222})^{1234, 1234} - (x_{1123, 1222})^{1234, 2314}`.
  - Exact identity: `permMonomial_example1123_one_sub_2134` proves the first step vanishes
    identically (`0`), and `permMonomial_example1123_one_sub_2314` proves the second summand
    `x_{1,2} \det(x_{12,12}) x_{3,2}` alone equals the full monomial difference.

### 3. Reversed inequality direction in the proof of Proposition 3.2 (`main.tex` lines 1707–1708)

- **Source location**: `main.tex`, Section 3, proof of
  Proposition 3.2, lines 1707–1708 (`arXiv:2406.00963v1`): *"The first
  inequality follows from the fact that $a_{1,w_1} \cdots a_{n,w_n} > 0$ for all $w \in \sn$.
  The second inequality follows from the fact (Theorem \ref{t:DGS}) that
  $a_{1,1} \cdots a_{n,n} \leq a_{1,w_1} \cdots a_{n,w_n}$ for all $w \in \sn$."*
- **Note**: Two slips occur in the proof prose (while the statement of
  Proposition 3.2 itself is completely valid):
  1. Because `A` is assumed totally nonnegative (`A ∈ TNN_n`), permutation monomials
     `∏ i, A i (w i)` satisfy `≥ 0`, not strictly `> 0` (e.g. `A = 0`).
  2. Since `e ≤ w` in strong Bruhat order on `S_n`, Theorem 2.4 yields
     `∏ i, A i (w i) ≤ ∏ i, A i i`, which is the opposite direction from line 1708 (`a_{1,1} ⋯
     a_{n,n} ≤ a_{1,w_1} ⋯ a_{n,w_n}`). The reversed direction directly implies the stated upper
     bound `per(A) ≤ n! ∏ i, A i i`.
- **Lean witness & repair (`Papers.arxiv_2406_00963.BruhatOrder`)**:
  - Counterexample on `TP_2`: `erratum_prop32_proof_ineq_reversed` constructs a totally positive
    `2 × 2` matrix with diagonal product `> off-diagonal product` (`a_{1,2} a_{2,1} < a_{1,1} a_{2,2}`),
    refuting the displayed direction at line 1708.
  - Formalized proof: `permanent_bounds_of_isTotallyNonneg` proves the exact Proposition 3.2 bounds
    via `Matrix.IsTotallyNonneg.prod_diag_le_permanent` and the Bruhat bound
    `∏ i, A i (w i) ≤ ∏ i, A i i` from `isTotallyNonnegPoly_diagPermMonomial_sub_iff`.

### 4. Determinant vs. permanent evaluation on `A(\epsilon)` (`main.tex` line 1899)

- **Source location**: `main.tex`, Section 3, lines
  1898–1900 (`arXiv:2406.00963v1`):
  `\lim_{\epsilon \to 0^+} R(A) = \lim_{\epsilon \to 0^+} \frac{(\epsilon^2 - \epsilon^3)^2}{\epsilon^4} = \lim_{\epsilon \to 0^+} 1 - 2\epsilon + \epsilon^2 = 1`.
- **Note**: For the `4 × 4` symmetric matrix `A(ε)` in lines 1864–1869,
  the `2 × 2` submatrix `A(ε)_{12, 34} = [[ε, ε^3], [1, ε]]` has determinant `ε^2 - ε^3` (line 1885),
  whereas its permanent is `ε^2 + ε^3` (`+` instead of `-`). Thus `R(A(ε))` equals
  `(ε^2 + ε^3)^2 / ε^4 = (1 + ε)^2 = 1 + 2ε + ε^2` for `ε ≠ 0`, rather than `1 - 2ε + ε^2`.
  The limiting value as `ε → 0⁺` remains `1`.
- **Lean witness & repair (`Papers.arxiv_2406_00963.DensityBounds`)**:
  - Counterexample on `TP_4`: `erratum_fourByFourExampleRatio_ne_displayed` shows that for every
    `0 < ε < 1/5`, `tightnessMatrix ε` is totally positive and
    `fourByFourExampleRatio (tightnessMatrix ε) ≠ 1 - 2 * ε + ε ^ 2`.
  - Exact evaluation & limit: `fourByFourExampleRatio_tightnessMatrix` proves
    `fourByFourExampleRatio (tightnessMatrix ε) = (1 + ε) ^ 2` for `ε ≠ 0`, and
    `tendsto_fourByFourExampleRatio_tightnessMatrix` proves convergence to `1` as `ε → 0⁺`.

### 5. Minor notation and phrasing notes (`main.tex` lines 2082, 2118)

- **Line 2082 (Problem 4.3)**: For partition `\mu = (\mu_1, \dots, \mu_q)`,
  the second multinomial denominator prints `\tbinom{n}{\mu_1, \dots, \mu_r}` with `r` instead
  of `q`; formalized with `q` in `barrettJohnsonPermDiffPoly` (`Papers.arxiv_2406_00963.SetPartitions`).
- **Line 2118**: The homogeneous degree-`3` polynomial `3 per(x_{12,12}) x_{3,3} - per(x)` is
  described in prose as *"a sum of matrix minors"*; more precisely, it is a sum of four products of
  `1 × 1` and `2 × 2` minors (`three_mul_perm12_sub_permanent_eq_minors` in
  `Papers.arxiv_2406_00963.SetPartitions`).

## Source & Attribution

- **Title**: *Permanental Inequalities for Totally Positive Matrices*
- **Author(s)**: Mark Skandera, Daniel Soskin
- **Copyright**: Copyright © 2025 Mark Skandera, Daniel Soskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00963 (`arXiv:2406.00963v1`, 2025-01-31); DOI: https://doi.org/10.37236/13098; *The Electronic Journal of Combinatorics* **32**(1) (2025), Paper P1.28.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This Lean 4 formalization covers every compiled mathematical definition, algorithm, lemma,
proposition, theorem, corollary, conjecture equivalence, open-problem formulation, and worked
example in `main.tex` (`arXiv:2406.00963v1`) up to
`\end{document}`, working entirely inside `namespace Papers.arxiv_2406_00963` on top of shared
total-positivity, permanent, Coxeter, and Bruhat infrastructure in `Mathlib`, `TauCeti`, and
`PaperLib`. All results verify cleanly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no custom axioms.

- **Open Conjecture 4.2**: The paper's Conjecture 4.2 is an open problem. It
  is formalized cleanly as an equivalence (`forall_isTotallyNonnegPoly_parityBlockPermDiffPoly_iff`)
  with `Matrix.ParityBlockPermanentConjecture` (`PaperLib.LinearAlgebra.Permanent.TotallyNonneg`),
  proved unconditionally for half-dimensions `n = 0, 1, 2`
  (`isTotallyNonnegPoly_parityBlockPermDiffPoly_zero`, `_one`, `_two`), and derived for general
  `n` only conditionally on an explicit `(h : Matrix.ParityBlockPermanentConjecture)` hypothesis
  (`isTotallyNonnegPoly_parityBlockPermDiffPoly_of_conjecture`).
- **Open Problems 4.1, 4.3, 4.4**: Formulated via their defining coordinate polynomials
  (`permProdDiffPoly`, `barrettJohnsonPermDiffPoly`, `avgMinusPermPoly`) together with every
  proven case, cardinality non-determination example, and complete `n = 3` analysis established in
  Section 4.
- **Non-formalized prose boundaries**: Informal historical remarks and unproved numerical/belief
  observations in prose (such as the remark following Proposition 3.6 mentioning sample extreme
  values `2/3` and `121/114`) are outside the formal theorem scope. Four minor statement/display
  discrepancies in `arXiv:2406.00963v1` are documented with compiling counterexamples and exact
  repairs in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2406_00963`](Papers/arxiv_2406_00963/) | Root export umbrella for all paper modules. |
| [`Papers.arxiv_2406_00963.Defs`](Papers/arxiv_2406_00963/Defs.lean) | Coordinate polynomial evaluation, `IsTotallyNonnegPoly`, ordered multisets and multiset union, generalized submatrix scaling, permutation/exponent monomials, marginals, `prefixSum`, and real step matrices. |
| [`Papers.arxiv_2406_00963.Multigrading`](Papers/arxiv_2406_00963/Multigrading.lean) | Multigraded `ℤ`-components `𝒜_{M, O}`, Algorithm 2.1 (`permOfExpMatrix`), monomial `ℤ`-basis and `finrank`, internal direct-sum multigrading of `ℤ[x]`, and `(1123, 1222)` worked example. |
| [`Papers.arxiv_2406_00963.DoubleCosets`](Papers/arxiv_2406_00963/DoubleCosets.lean) | Parabolic generator sets `ι(M)` and repaired surjective-multiset bijection, extremal double-coset representatives (Proposition 2.2), Douglass's three-way equivalence, and the prefix-sum Bruhat criterion (Proposition 2.3). |
| [`Papers.arxiv_2406_00963.BruhatOrder`](Papers/arxiv_2406_00963/BruhatOrder.lean) | Drake–Gerrish–Skandera Bruhat theorem (Theorem 2.4), total nonnegativity partial order `≤_T` on monomials (Lemma 2.5), and permanent bounds (Proposition 3.2). |
| [`Papers.arxiv_2406_00963.MonomialOrder`](Papers/arxiv_2406_00963/MonomialOrder.lean) | Graded Bruhat covering chains, `2 × 2` minor-monomial products, four-way characterization of totally nonnegative monomial differences (Theorem 2.6), global monomial order, `ExpMatrixWithMarginals M O ≃o (MODoubleCosetQuotient M O)ᵒᵈ`, and the `𝒜_{1123, 1222}` example. |
| [`Papers.arxiv_2406_00963.DensityBounds`](Papers/arxiv_2406_00963/DensityBounds.lean) | Whitney density equivalences (`TP_n ↔ TNN_n`), classical Fischer–Fan/Lieb/Koteljanskii bounds and permanental counterexamples, `4 × 4` tightness family `A(ε)`, and `[1/2, 2]` bounds on the `3 × 3` Koteljanskii ratio (Proposition 3.6). |
| [`Papers.arxiv_2406_00963.PermanentRatios`](Papers/arxiv_2406_00963/PermanentRatios.lean) | Necessary multiset-union condition (Proposition 3.1), full upper-boundedness characterization and factorial bounds (Theorem 3.3), equal-exponent and principal-submatrix corollaries (Corollaries 3.4 and 3.5), and permanental Koteljanskii ratio bounds. |
| [`Papers.arxiv_2406_00963.SetPartitions`](Papers/arxiv_2406_00963/SetPartitions.lean) | Open Problems 4.1, 4.3, and 4.4, Conjecture 4.2 equivalence and small-`n` proofs, `ℕ`-span and normalized set-partition bounds, and complete `n = 3` shape-`(2, 1)` analysis. |

## Reusable Library Extensions (`PaperLib`)

Two paper-independent modules added to `PaperLib/` supply the underlying analytic density and
permanent-inequality infrastructure:

- [`PaperLib.Analysis.TotalPositivity.Density`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/TotalPositivity/Density.lean):
  Gaussian smoothing, Whitney's density theorem (`closure {A | A.IsTotallyPositive} = {A | A.IsTotallyNonnegRect}`), Koteljanskii's principal-minor inequality, and Fischer–Fan and Hadamard inequalities.
- [`PaperLib.LinearAlgebra.Permanent.TotallyNonneg`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Permanent/TotallyNonneg.lean):
  Lieb–Marcus diagonal and partition permanent bounds, `TNN_3 ∩ HPS_3` permanental Koteljanskii counterexample, and `Matrix.ParityBlockPermanentConjecture` with proofs for `n = 0, 1, 2`.

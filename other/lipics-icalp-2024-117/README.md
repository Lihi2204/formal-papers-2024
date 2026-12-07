# Bounds on the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2024.117`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bounds on the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle* by Aaron Potechin and Aaron Zhang (LIPIcs ICALP 2024, `doi:10.4230/LIPIcs.ICALP.2024.117`).

All definitions, lemmas, propositions, corollaries, examples, remarks, and main theorems (Theorems 1, 2, 4, 29, and 32) are proved unconditionally under the standard Lean axioms in `namespace Papers.lipics_icalp_2024_117`, reusing canonical propositional logic and algebraic proof-complexity definitions from `Cslib` / `CslibFrontier` and `Mathlib`.

## Source & Attribution

- **Title**: *Bounds on the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle*
- **Author(s)**: Aaron Potechin, Aaron Zhang
- **Copyright**: Copyright © Aaron Potechin, Aaron Zhang (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2024-117`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117; LIPIcs ICALP 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.lipics_icalp_2024_117.TotalCoeffSize` | Boolean twin variables and monomials, total coefficient size `T(f)`, Nullstellensatz & unary proofs, LP weak duality (Defs 5–9, Remark 10, Example 11, Prop 12), bridge to `Cslib.Logic.PL.NS.IsProof` |
| `Papers.lipics_icalp_2024_117.SizeSeparation` | Strict separation between total coefficient size (`≤ 14`) and monomial size (`≥ 17`) on a 6-variable system (Remark 3, Appendix A) |
| `Papers.lipics_icalp_2024_117.PigeonholeDual` | `PHP_n` & `FPHP_n` built on `Cslib.Logic.PL.CNF.pigeonhole`, inner product on `[n]^[n+1]`, symmetric dual function `D` (Defs 13–15, 22, Lemma 16, Corollary 17) |
| `Papers.lipics_icalp_2024_117.PigeonholeLowerBound` | Allowed-hole sets, single-pigeon flips, alternating signed weakenings, `‖D‖₂` norm bound, and `Ω(n^{3/4} (2/√e)^n)` lower bound for `FPHP_n` and `PHP_n` (Defs 18, 20, 23, Lemmas 19, 24–26, Corollaries 21, 27, Theorem 1) |
| `Papers.lipics_icalp_2024_117.PigeonholeUpperBound` | Buss–Pitassi divide-and-conquer unary Nullstellensatz proof of `PHP_n` of size `≤ 2^{5(n+1)}` (Def 28, Theorems 2 and 29) |
| `Papers.lipics_icalp_2024_117.OrderingPrinciple` | Ordering principle `ORD_n`, nice transitivity weakenings, and base upper bounds for `n = 1, 2` (Defs 30–31) |
| `Papers.lipics_icalp_2024_117.OrderingUpperBound` | Inductive `{0, 1}`-coefficient unary Nullstellensatz proof of `ORD_n` of exact size `2^n - n` for all `n ≥ 3` (Theorem 32) |
| `Papers.lipics_icalp_2024_117.OrderingTightness` | `S_n`-invariant dual certificates proving exact tightness `2^n - n` for `1 ≤ n ≤ 5` and Headline Theorem 4 |

## Main Results

All declarations below live in `namespace Papers.lipics_icalp_2024_117`.

| Paper Item | Lean Declaration(s) |
| :--- | :--- |
| **Theorem 1** (`FPHP_n` & `PHP_n` lower bound) | `theorem1_fphp_lower_bound`, `theorem1_php_lower_bound`, `theorem1_fphp_lower_bound_exact`, `theorem1_php_lower_bound_exact` |
| **Theorem 2** (`PHP_n` upper bound `≤ 2^{5(n+1)}`) | `theorem2_php_upper_bound` |
| **Remark 3** & **Appendix A** (total coeff size `<` monomial size) | `remark3_totalCoeffSize_lt_monomialSize`, `appendixA_three_point_separation`, `appendixA_totalCoeffSize_le`, `appendixA_monomialSize_ge` |
| **Theorem 4** (`ORD_n` upper bound `2^n - n` & tightness for `n ≤ 5`) | `theorem4_ordering_principle`, `theorem4_ord_upper_bound`, `theorem4_ord_tight_le_five`, `ord_lower_bound_one`..`ord_lower_bound_five` |
| **Definitions 5–7** (twin variables, Boolean monomials, `T(f)`) | `BoolMonomial`, `totalCoeffSize`, `def7_example_totalCoeffSize` (reusing `Cslib.Logic.PL.Literal`, `boolAxiom`, `complementAxiom`) |
| **Definitions 8–9**, **Remark 10** (weakenings, NS & unary NS proofs) | `IsWeakening`, `NSProof`, `NSProof.totalCoeffSize`, `NSProof.monomialSize`, `UnaryNSProof`, `UnaryNSProof.unarySize`, `NSProof.exists_cslib_isProof`, `forall_eval_eq_zero_iff_exists_bool_twin_comb` |
| **Example 11** (2-variable LP example) | `example11Axioms`, `example11_upper_bound`, `example11_lower_bound` |
| **Proposition 12** (dual certificate / LP weak duality) | `dualEval`, `proposition12_linearMap`, `proposition12_weak_duality` |
| **Definition 13** (`PHP_n` & `FPHP_n`) | `phpAxioms`, `fphpAxioms`, `toPCRPoly_pigeonClause`, `toPCRPoly_holeClause`, `exists_fphp_nsProof_of_php` (built directly on `Cslib.Logic.PL.CNF.pigeonhole`) |
| **Definitions 14–15**, **Lemma 16**, **Corollary 17** (`I_S`, `c_S`, `D`) | `injIndicator`, `dualCoeff`, `phpDual`, `lemma16_phpExpect_phpDual_mul`, `corollary17_phpExpect_phpDual` |
| **Definition 18**, **Lemma 19** (allowed holes & vanishing expectation) | `monomialAllowedHoles`, `holeWeakeningAllowedHoles`, `lemma19_phpExpect_phpDual_mul_eq_zero`, `lemma19_of_two_le`, `lemma19_n_eq_one_boundary` |
| **Definition 20**, **Corollary 21** (single-pigeon flip) | `flipMultiplier`, `flipWeakening`, `corollary21_phpExpect_phpDual_mul_flipWeakening` |
| **Definitions 22–23**, **Lemmas 24–25** (inner product, signed weakening, Cauchy–Schwarz bound) | `phpExpect`, `phpInner`, `phpNorm`, `abs_phpInner_le_mul_phpNorm`, `signedWeakening`, `lemma24_signedWeakening_eq_sum`, `lemma24_phpExpect_phpDual_mul_signedWeakening`, `lemma25_abs_phpExpect_phpDual_mul_weakening_le`, `lemma25_dual_value_ge` |
| **Lemma 26**, **Corollary 27** (exact norm formula & upper bound for `D`) | `lemma26_phpNorm_sq_phpDual`, `corollary27_phpExpect_phpDual_sq_le` |
| **Definition 28**, **Theorem 29** (Buss–Pitassi clauses & unary `PHP_n` upper bound) | `bussPitassiClause`, `theorem29_php_unary_upper_bound` |
| **Definitions 30–31**, **Theorem 32** (`ORD_n`, nice transitivity weakenings, `2^n - n` construction) | `OrdVar`, `OrdTransIndex`, `ordAxioms`, `IsOrdMin`, `ordWeakeningGraph`, `IsNiceTransitivityWeakening`, `theorem32_ord_upper_bound`, `ord_upper_bound_one`, `ord_upper_bound_two` |

### Non-Vacuity & Upstream Reuse

Every lower-bound hypothesis family is explicitly inhabited on concrete intended-domain objects: `theorem2_php_upper_bound` and `exists_fphp_nsProof_of_php` construct explicit `NSProof` witnesses for `PHP_n` and `FPHP_n` for every `n`, `example11_upper_bound` and `appendixA_totalCoeffSize_le` exhibit explicit proofs for Example 11 and Appendix A, and `ord_upper_bound_one`, `ord_upper_bound_two`, and `theorem32_ord_upper_bound` construct explicit `{0, 1}`-coefficient proofs of `ORD_n` for every `n ≥ 1`.

The formalization reuses `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF.pigeonhole`, `Cslib.Logic.PL.Clause.toPCRPoly`, `Cslib.Logic.PL.Algebraic.boolAxiom`, `Cslib.Logic.PL.PCR.complementAxiom`, `Cslib.Logic.PL.Algebraic.pigeonIndicator`, `Cslib.Logic.PL.NS.IsProof`, `Cslib.Logic.PL.NS.exists_isProof_of_sum`, `MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination`, and `Stirling.le_factorial_stirling`.

## Formalization Notes

1. **Lemma 19 at `n = 1`** (`paper.md`, Section 3.1, `doi:10.4230/LIPIcs.ICALP.2024.117`): The paper states that $\mathbb{E}[D \cdot W] = 0$ whenever there exists a pigeon $i \in [n+1]$ such that $H_{W, i} = [n]$ (remarking parenthetically that this means $W$ contains no terms $x_{i, j}$ or $\bar{x}_{i, j}$). For every $n \ge 2$, the equality $H_{W, i} = [n]$ implies $i \notin \{i_1, i_2\}$ automatically because the hole axiom $x_{i_1, j} x_{i_2, j}$ forces $|H_{W, i_1}|, |H_{W, i_2}| \le 1 < n$; this is formalized verbatim as `Papers.lipics_icalp_2024_117.lemma19_of_two_le`. At $n = 1$, however, the hole axiom $W = x_{0, 0} x_{1, 0}$ satisfies $H_{W, 0} = \{0\} = [1]$ while containing $x_{0, 0}$, and has $\mathbb{E}[D \cdot W] = 1 \ne 0$; this boundary witness is proved under standard Lean axioms in `Papers.lipics_icalp_2024_117.lemma19_n_eq_one_boundary`. Adding the explicit side condition $i \notin \{i_1, i_2\}$ (matching the paper's parenthetical characterization) gives `Papers.lipics_icalp_2024_117.lemma19_phpExpect_phpDual_mul_eq_zero` for all $n \ge 1$, and all downstream results (Corollary 21, Lemmas 24–25, and Theorem 1) hold unconditionally for all $n \ge 1$.
2. **Appendix B proof exposition** (`paper.md`, Appendix B, `doi:10.4230/LIPIcs.ICALP.2024.117`): In the divide-and-conquer proof of Theorem 29, the text writes $k > 2$ in place of $k \ge 2$ for the recursive case, $\lfloor k / 2 \rfloor$ in place of $\lfloor (k + 1) / 2 \rfloor$ in the first product of the intermediate display, and $S(n) = 2^{2(n+1)} S(\lceil (n+2)/2 \rceil)$ (indexing by the pigeon count rather than the hole count $\lfloor (n+1)/2 \rfloor$). Recursing cleanly on the hole split $m_1 = \lfloor (k+1)/2 \rfloor$ and $m_2 = \lfloor k/2 \rfloor$ establishes $S(k) \le 2^{5k}$ for all $k \ge 1$, proving Theorem 29 (`theorem29_php_unary_upper_bound`) and Theorem 2 (`theorem2_php_upper_bound`) verbatim for all $n \in \mathbb{N}$ (and in particular all $n \ge 1$).
3. **Appendix C case wording** (`paper.md`, Appendix C, `doi:10.4230/LIPIcs.ICALP.2024.117`): In the $x_{n+1, 1} = 1$ branch of the inductive proof of Theorem 32, the prose labels for items 3 and 4 swap *"do have a minimum"* and *"do not"*; item 3 corresponds to assignments with no minimum among $\{2, \dots, n+1\}$ and item 4 to assignments with a minimum among $\{2, \dots, n+1\}$. Theorem 32 (`theorem32_ord_upper_bound`) and Theorem 4 (`theorem4_ordering_principle`) hold verbatim as stated.

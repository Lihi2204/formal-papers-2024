# SAT and Lattice Reduction for Integer Factorization (`arXiv:2406.20071`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *SAT and Lattice Reduction for Integer
Factorization* by Yameen Ajani and Curtis Bright (`arXiv:2406.20071`, ISSAC '24).

## Source & Attribution

- **Title**: *SAT and Lattice Reduction for Integer Factorization*
- **Author(s)**: Yameen Ajani, Curtis Bright
- **Copyright**: Copyright © 2024 Yameen Ajani and Curtis Bright (`\copyrightyear{2024}`)
- **Source**: https://arxiv.org/abs/2406.20071 (`arXiv:2406.20071v1`); DOI: https://doi.org/10.1145/3666000.3669712
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical claim in the compiled source `main.tex`
is formalized and proved in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including:

1. **Low Public Exponent (`e = 3`) RSA Analysis (§§2.1, 4.3):**
   Equation (2) (`3d + 2(p + q) = 2N + 3`), Equation (3) (`0 ≤ d̃ - d < 3√N`), **Lemma 1**
   (`\label{lem:msb_d}`: sharp error bound `0 ≤ d̃ - d < √(2N)` and certified upper-bit matching),
   and the explicit 20-bit counterexample `N = 827 * 953` refuting the high-bit claims of
   Boneh–Durfee–Frankel (1998) and Heninger–Shacham (2009).
2. **LLL Bounds and Coppersmith's Method (§§2.5–2.7, 4.2):**
   The Lenstra–Lenstra–Lovász Proposition (1.6) determinant bound built directly on top of the
   executable LLL algorithm `Cslib.Algorithms.LatticeReduction.lll`, Howgrave–Graham's small-root
   criterion, MSB factoring together with the worked Figure 2 example (`N = 16803551 = 2837 * 5923`),
   LSB monic polynomial Equation (1), and the complete dimension-5 Coppersmith
   lattice root-recovery theorem for `X ≤ N^{1/5} / 4`.
3. **SAT Factoring Encoding and Programmatic Blocking Clauses (§§2.3, 4.1–4.3):**
   Tseytin CNF encodings of binary half and full adders, equisatisfiability of the multiplier-circuit
   SAT factoring encoding (`factoringCNF`) built from `Cslib.Circuits.Boolean.Modular.multiply` and
   `Cslib.Circuits.Boolean.tseitinCNF`, soundness of Coppersmith-certified blocking clauses
   (`coppersmith_blockingClause_sound`, including the concrete `???10011` example), and soundness of
   fixing the certified upper bits of `d` via Lemma 1(b).

Section 5 (`main.tex:728-941`, Figures 3a–3d) reports empirical runtime measurements on a compute
cluster rather than mathematical theorems and is outside the mathematical theorem scope.
Throughout §4.3, the paper's standing assumptions from §§2.1, 2.7.1, and 4.1 that `N = pq` is an odd
semiprime with distinct equal-bitlength primes and canonical decryption exponent
`d < (p - 1)(q - 1)` are stated explicitly as hypotheses.

## Modules

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2406_20071.LowExponentRSA` | §§2.1, 4.1, 4.3 | RSA recalls, bitlength bounds, Eq. (2), Eq. (3), Lemma 1, `N = 827 * 953` counterexample |
| `Papers.arxiv_2406_20071.CoppersmithLattice` | §§2.5–2.7, 4.2 | LLL determinant bound, Howgrave–Graham lemma, Fig. 2 example, Eq. (1), dim-5 Coppersmith |
| `Papers.arxiv_2406_20071.SATEncoding` | §§2.3, 4.1–4.3 | Half/full adder Tseytin CNF, `factoringCNF` equisatisfiability, blocking-clause soundness |
| `Papers.arxiv_2406_20071` | All | Re-export umbrella module |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2406_20071.*`) |
| :--- | :--- |
| §2.1 RSA inverse maps (`L234-235`) | `rsa_invert_eval`, `rsa_eval_invert`, `rsa_eval_bijective` |
| §2.5 LLL shortest-vector bound (`L353-355`) | `lll_shortest_vector_approx`, `isReduced_norm_pow_le_gramPrefixDet`, `lll_first_row_sq_norm_pow_le_det_sq` |
| §2.6 Howgrave–Graham small-root criterion (`L369-370`) | `howgrave_graham_int`, `howgrave_graham_real` |
| §2.7 MSB Coppersmith & Fig. 2 example (`L382,396,406-431`) | `msbPoly_eval_dvd`, `msb_lattice_eval_dvd`, `fig2_coppersmith_example` |
| §2.7.1 Eq. (1) `\label{eq:def_f}` & LSB extraction (`L436-452`) | `coppersmithLSBPoly`, `coppersmithLSBPoly_monic`, `coppersmithLSBPoly_eval_mod_p`, `coppersmithLSBPoly_gcd_eq_prime`, `highBits_lt_two_pow_sub` |
| §4.1 Tseytin adders & SAT factoring (`L508-544`) | `halfAdderCNF`, `eval_halfAdderCNF_iff`, `halfAdder_arith`, `fullAdderCNF`, `eval_fullAdderCNF_iff`, `fullAdder_arith`, `factoringCNF`, `eval_factoringCNF_iff`, `satisfiable_factoringCNF_iff`, `bitLength_mul_eq`, `testBit_bitLength_sub_one` |
| §4.2 Dimension-5 Coppersmith lattice (`L582-606`) | `coppersmithDim5Basis`, `coppersmithDim5Basis_det`, `coppersmithDim5ReducedPoly`, `coppersmithDim5ReducedPoly_ne_zero`, `coppersmithDim5ReducedPoly_eval_eq_zero`, `coppersmithDim5_recovers_pHat`, `highBits_lt_of_sub_le_log` |
| §4.2 Programmatic blocking clauses (`L608-622`) | `lowBitBlockingClause`, `eval_lowBitBlockingClause_iff`, `example_blockingClause_10011`, `coppersmith_blockingClause_sound`, `factoringCNF_cons_blockingClause_satisfiable` |
| §4.3 Eq. (2) `\label{eq:enc_d}` (`L638`) | `low_exp_rsa_equation`, `low_exp_rsa_equation_of_ne_three` |
| §4.3 Eq. (3) `\label{eq:bounds}` (`L642-647`) | `same_bitLength_sum_lt_three_sqrt`, `dTilde_sub_d_lt_three_sqrt` |
| §4.3 `N = 827 * 953` counterexample (`L649-668`) | `counterexampleRSADesc`, `counterexample_values`, `counterexample_no_high_bit_match`, `exists_counterexample_high_bits` |
| §4.3 **Lemma 1** `\label{lem:msb_d}` (`L677-716`) | `lem_msb_d_part_a`, `lem_msb_d_part_b`, `lem_msb_d`, `dTilde_eq_floor_real`, `floor_sqrt_two_mul_le_dTilde`, `dTilde_lt_two_pow_bitLength` |
| §4.3 Fixing certified high bits of `d` (`L718-726`) | `fixedHighBitsCNF`, `lowExp_highBits_clauses_sound` |
| Joint non-vacuity witnesses | `nonvacuity_lem_msb_d`, `nonvacuity_coppersmithDim5`, `nonvacuity_coppersmith_blockingClause` |

## Upstream Libraries Reused

- `CslibFrontier.Crypto.Computational.RSATrapdoor`: `Cslib.Crypto.RSADesc`, `rsaEval`, `rsaInvert`, `rsaInvert_rsaEval`, `rsaEval_rsaInvert`, `rsaEval_bijective_fin`
- `CslibFrontier.Crypto.Computational.Factoring.PollardRho`: `Cslib.Crypto.IsNontrivialFactor`
- `CslibFrontier.Algorithms.LatticeReduction.LLL`: `Cslib.Algorithms.LatticeReduction.lll`, `IsReduced`, `gramPrefixDet`, `isReduced_lll`, `span_lll`, `dotProduct_lll_zero_le`
- `CslibFrontier.Logics.Propositional.CNF`: `Cslib.Logic.PL.CNF`, `Clause`, `Literal`, `CNF.eval`, `CNF.Satisfiable`
- `CslibFrontier.Computability.Circuit.Boolean.Tseitin`: `Cslib.Circuits.Boolean.tseitinCNF`, `unitClause`, `eval_tseitinCNF_eq_true_iff_evalCode`
- `CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply`: `Cslib.Circuits.Boolean.Modular.multiply`, `val_eval_multiply`
- `CslibFrontier.Computability.RAM.Cost`: `Cslib.RAM.bitLength`
- `CslibFrontier.Foundations.Data.BitString.{Basic,BitVec}`: `Cslib.BitString.equivFin`, `equivBitVec`

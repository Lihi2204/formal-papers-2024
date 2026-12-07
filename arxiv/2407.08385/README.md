# Approximate Degree Composition for Recursive Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximate Degree Composition for Recursive Functions* by Sourav
Chakraborty, Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, and Nitin Saurabh
(`arXiv:2407.08385v2`), built on top of `Mathlib`, `Cslib`, and `CslibFrontier` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximate Degree Composition for Recursive Functions*
- **Author(s)**: Sourav Chakraborty, Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, Nitin Saurabh
- **Copyright**: Copyright © 2024 Sourav Chakraborty, Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, Nitin Saurabh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08385 (`arXiv:2407.08385v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All 43 compiled definitions, lemmas, propositions, claims, facts, observations, theorems, and
corollaries of `arXiv:2407.08385v2` are formalized in `namespace Papers.arxiv_2407_08385` and
re-exported through `Papers/arxiv_2407_08385/Umbrella.lean` (zero `sorry`, zero `admit`, zero
`native_decide`). Every theorem — including all cited preliminary results (Sherstov error
reduction, approximate-degree and sign-degree LP duality, Sherstov robustification and robust
composition, Goldreich's and Valiant's majority constructions, Paturi's upper bound, the
David–Ben-David–Garg–Kothari symmetric outer composition theorem via Paturi's lower bound,
Sherstov promise dual composition, and Belovs's dual adversary span program with a non-commuting
Chebyshev matrix Lipschitz bound, Sherstov's full sign-degree composition theorem, Saks/Anthony
threshold-degree counting, and Bun–Thaler one-sided approximate degree duality) — is proved
directly under standard Lean axioms, with the single explicitly stated conditional exception
documented under `## Conditional Hypotheses` and `## Formalization Notes` below
(`SpectralSensitivityLinearInApproxDegree`, used solely for Theorem 3.2 and the approximate-degree
lower bound of Corollary 3.4; the quantum query lower bounds, approximate-degree upper bounds, and
Corollary 3.6's approximate-degree lower bound `corollary_3_6_andOr_adeg_lb` are all proved
unconditionally).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2407_08385.SpectralSensitivityLinearInApproxDegree`: the open conjecture
    `∃ C : ℝ, 0 < C ∧ ∀ {n} (f : BooleanFunction n), spectralSensitivity f ≤ C * approxDegree (1 / 3) f`
    (`λ(f) = O(adeg(f))`), passed explicitly to `corollary_3_4_recMaj_adeg_lb_of_linear` (and
    the conditional companion `corollary_3_6_andOr_adeg_lb_of_linear`, whereas Corollary 3.6 is
    proved unconditionally in `corollary_3_6_andOr_adeg_lb`, and the unconditional quantum lower
    bounds `corollary_3_4_recMaj_quantum_lb` and `corollary_3_6_andOr_quantum_lb` use the upstream
    theorem `Cslib.Quantum.spectralSensitivity_le_thirty_six_mul`).

## Module Structure

- `Papers/arxiv_2407_08385/Umbrella.lean` — Root umbrella re-exporting the 17 primary submodules
  (and importing helper `ChebyshevMatrixLipschitz`) plus unconditional non-degenerate
  joint-hypothesis witnesses for the main theorems.
- `Papers/arxiv_2407_08385/Defs.lean` — Block composition (`hetGenComp`, `genComp`, `boolComp`),
  recursive trees (`recBool`), base gadgets (`and2`, `or2`, `maj3`, `andOr2`),
  projections/restrictions (`IsProjection`, `IsRestriction`, Fact 3.11), `signDegree`,
  `oneSidedApproxDegree`, `IsRobustApprox`, `IsRobustApproxOnUnitCube`, `multilinearExt`, and
  `DependsOnAll`, built on `Cslib`/`CslibFrontier` carriers (`BooleanFunction`, `approxDegree`,
  `spectralSensitivity`, `IsMinimalSensitiveBlock`, `threshold`, `majority`, `parity`).
- `Papers/arxiv_2407_08385/DualityAndErrorReduction.lean` — Bernstein majority polynomial
  (`bernsteinMaj`), error reduction (Lemma 2.4 + counterexample at `ε = 1/2`), LP duality for
  approximate degree and sign degree (Lemma 2.5 + counterexample at `d = 0`), folklore
  multilinear robustness (Theorem 2.9 on `[0, 1]^n`, unrestricted counterexample for `and2`, and
  unrestricted `(δ/(7n), δ)` repair), and inductive dual-witness lower bound
  `recBool_andOr2_approxDegree_ge` (`2^d ≤ adeg_ε((AND_2 ∘ OR_2)^d)`).
- `Papers/arxiv_2407_08385/MajorityFormulas.lean` — Goldreich's randomized `Maj_3`-tree
  construction (Theorem 2.11) and Valiant's monotone `AND_2 ∘ OR_2`-tree construction
  (Theorem 2.12).
- `Papers/arxiv_2407_08385/MajorityAmplification.lean` — Dual distributions (`dualPosDist`,
  `dualNegDist`), Lemmas 3.7–3.10, and majority hardness amplification (Lemma 1.3).
- `Papers/arxiv_2407_08385/Robustification.lean` — Sherstov's robustification theorem
  (Theorem 2.8) and robust composition upper bound (Theorem 2.6).
- `Papers/arxiv_2407_08385/SpanProgram.lean` — Decomposed span programs (`DecompSpanProgram`) and
  their `O(W)` approximate-degree upper bound via Chebyshev spectral filtering.
- `Papers/arxiv_2407_08385/SpectralSensitivity.lean` — Composition invariance and exact spectral
  sensitivity of `Maj_3^d` (Lemma 3.3) and `(AND_2 ∘ OR_2)^d` (Lemma 3.5), unconditional quantum
  lower bounds (`corollary_3_4_recMaj_quantum_lb`, `corollary_3_6_andOr_quantum_lb`), unconditional
  `adeg` lower bound for Corollary 3.6 (`corollary_3_6_andOr_adeg_lb`), and conditional `adeg`
  lower-bound companions under `SpectralSensitivityLinearInApproxDegree`.
- `Papers/arxiv_2407_08385/TreeUpperBounds.lean` — Explicit span-program approximate-degree upper
  bounds `O(2^d)` for `Maj_3^d` (Corollary 3.4) and `(AND_2 ∘ OR_2)^d` (Corollary 3.6).
- `Papers/arxiv_2407_08385/AndOrSimulation.lean` — Structural dichotomy (Lemma 4.2), monotone
  minimal-1-input Hamming-weight analysis (Claim 4.3 counterexample + repair), and `AND_2`/`OR_2`
  simulation by non-trivial `h^3` (Lemma 4.1).
- `Papers/arxiv_2407_08385/FullSignDegree.lean` — Block averaging operator, Lemmas 5.1 and
  5.3–5.5, Sherstov's full sign-degree composition theorem (Theorem 5.2), Corollaries 5.6 and 5.7,
  and exact sign/approximate degree of `PARITY_n`.
- `Papers/arxiv_2407_08385/SignDegreeCounting.lean` — Counting argument showing almost all Boolean
  functions have sign degree `Ω(n)` (Theorem 5.8) and recursive composition for full sign-degree
  base functions (Theorem 5.9).
- `Papers/arxiv_2407_08385/RecursiveComposition.lean` — Recursive majority and alternating `AND-OR`
  composition (Theorem 1.2) and recursive inner/outer composition for non-`{AND_t, OR_t}` base
  functions (Theorem 1.1(2) and Theorem 1.1(1) non-`AND/OR` cases).
- `Papers/arxiv_2407_08385/Paturi.lean` — Symmetric functions (`IsSymmetric`, `symProfile`),
  promise approximate degree (`IsPromiseApprox`, `promiseApproxDegree`, error reduction, LP
  duality), and Paturi's upper bound (`paturi_upper_bound`).
- `Papers/arxiv_2407_08385/PromiseComposition.lean` — Paturi interior promise lower bound
  (`promise_threshold_degree_lower_bound`) and Sherstov dual composition for full-degree promise
  outer functions (`full_promise_outer_comp_promise_inner`,
  `full_promise_outer_comp_total_inner`).
- `Papers/arxiv_2407_08385/ChebyshevMatrixLipschitz.lean` — Real Euclidean operator norm
  (`OpNormLe`), spectral calculus for real symmetric matrices, exact non-commuting telescoping for
  `T_r(A) - T_r(B)`, and polynomial-degree Chebyshev matrix Lipschitz filter
  (`chebyshev_filter_mat_spec`).
- `Papers/arxiv_2407_08385/BelovsSpanProgram.lean` — Belovs 1D dual adversary for `PrMaj_{2s}`
  against `PrOR_s` queries and orthogonal-projection span program (`prMaj_comp_of_prOR_comp`).
- `Papers/arxiv_2407_08385/SymmetricComposition.lean` — Theorem 2.10 (`theorem_2_10_symmetric_outer`)
  and unified Theorem 1.1(1) (`theorem_1_1_outer`, `theorem_1_1_outer_polylog`) covering all
  `DependsOnAll h` including `OR_t` and `AND_t`.
- `Papers/arxiv_2407_08385/OneSided.lean` — Appendix A one-sided approximate degree LP duality
  (Lemma A.3), error reduction, `odeg` lower bound for `OR`, amplification for `AND_n ∘ g`
  (Observation A.5), and `adeg`/`odeg` composition for `AND_n` (Corollary A.4).

## Coverage of Compiled Paper Statements (`arXiv:2407.08385v2`)

| Source item (`main.tex` line) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1.1 (`th:for any recursive function`, L356) | `theorem_1_1_outer`, `theorem_1_1_outer_polylog`, `theorem_1_1_inner`, `theorem_1_1_inner_polylog` | Proved (see Formalization Notes on arity `t` and `DependsOnAll`) |
| Theorem 1.2 (`th: RecMaj composition`, L399) | `theorem_1_2_recMaj_inner`, `theorem_1_2_recMaj_outer`, `theorem_1_2_andOr_inner`, `theorem_1_2_andOr_outer` | Proved |
| Lemma 1.3 (`lem: Maj as amplification function`, L417) | `lemma_1_3_maj_amplification` | Proved |
| Definition 2.1 (`defi: Generalized composition of functions`, L590) | `genComp`, `boolComp` | Defined |
| Definition 2.2 (`def: recursive functions`, L599) | `recBool` | Defined |
| Definition 2.3 (`defi: approximate degree`, L604) | `Cslib.QueryComplexity.approxDegree` | Reused upstream |
| Lemma 2.4 (`lem:error-reduction-adeg`, L616) | `lemma_2_4_error_reduction`, `approxDegree_error_reduction_log`, `lemma_2_4_counterexample_at_half` | Proved with `ε < 1/2` (see Formalization Notes) |
| Lemma 2.5 (`lem:adeg-dual`, L622) | `approxDegree_ge_iff_dual`, `signDegree_ge_iff_dual`, `lemma_2_5_counterexample_at_zero` | Proved with `d ≥ 1` (see Formalization Notes) |
| Theorem 2.6 (`thm:robust-comp`, L635) | `theorem_2_6_robust_comp` | Proved |
| Definition 2.7 (`(δ, ε)`-robust polynomial, L641) | `IsRobustApprox`, `IsRobustApproxOnUnitCube` | Defined |
| Theorem 2.8 (`thm:robustification`, L648) | `theorem_2_8_sherstov_robustification` | Proved |
| Theorem 2.9 (`folklorerobust`, L657) | `multilinearExt_isRobustApproxOnUnitCube`, `multilinearExt_isRobustApprox_unrestricted`, `and2_not_isRobustApprox_half` | Repaired (see Formalization Notes) |
| Theorem 2.10 (`th: outerfunctionsymmetric`, L673) | `theorem_2_10_symmetric_outer` | Proved |
| Theorem 2.11 (`thm: Goldreich's Maj Constuction`, L680) | `theorem_2_11_goldreich_maj` | Proved |
| Theorem 2.12 (`thm: Valiant MAJ construction`, L685) | `theorem_2_12_valiant_maj` | Proved |
| Definition 3.1 (`defi:spectral sensitivity`, L712) | `Cslib.QueryComplexity.spectralSensitivity` | Reused upstream |
| Theorem 3.2 (L722) | `SpectralSensitivityLinearInApproxDegree`, `Cslib.Quantum.spectralSensitivity_le_thirty_six_mul` | Explicit open hypothesis + upstream quantum theorem (see Formalization Notes) |
| Lemma 3.3 (`lem: lambda recMaj`, L727) | `lemma_3_3_lambda_recMaj` | Proved |
| Corollary 3.4 (`lem: approximate degree of recMaj`, L762) | `corollary_3_4_recMaj_adeg_ub`, `corollary_3_4_recMaj_quantum_lb`, `corollary_3_4_recMaj_adeg_lb_of_linear` | Upper bound & quantum LB unconditional; `adeg` LB conditional on Theorem 3.2 |
| Lemma 3.5 (`lem:lambdaofand-or`, L772) | `lemma_3_5_lambda_andOr` | Proved |
| Corollary 3.6 (`lem: approximate degree of and-or formula`, L791) | `corollary_3_6_andOr_adeg_ub`, `corollary_3_6_andOr_adeg_lb`, `corollary_3_6_andOr_quantum_lb`, `corollary_3_6_andOr_adeg_lb_of_linear` | Proved unconditionally (`corollary_3_6_andOr_adeg_ub`, `corollary_3_6_andOr_adeg_lb`, `corollary_3_6_andOr_quantum_lb`) |
| Lemma 3.7 (`lem:avg-mu-1`, L840) | `lemma_3_7_avg_mu_1` | Proved |
| Lemma 3.8 (`lem:avg-mu-0`, L862) | `lemma_3_8_avg_mu_0` | Proved |
| Lemma 3.9 (`lem:L-decreases-deg`, L889) | `lemma_3_9_L_decreases_deg` | Proved |
| Lemma 3.10 (L914) | `lemma_3_10_approx_f` | Proved |
| Fact 3.11 (`fact:projections`, L951) | `IsProjection.approxDegree_le` | Proved |
| Lemma 4.1 (`thm:simulate_AND-OR`, L1057) | `lemma_4_1_simulate_and_or` | Proved |
| Lemma 4.2 (`lem:structure_boolean`, L1109) | `lemma_4_2_structure_boolean` | Proved |
| Claim 4.3 (L1137) | `claim_4_3_monotone_repaired`, `claim_4_3_counterexample_and2` | Repaired `> 2` to `≥ 2` (see Formalization Notes) |
| Lemma 5.1 (`lem: full degree function as hardness amplifier function `, L1198) | `lemma_5_1_full_sign_degree_amplifier` | Proved with `t = Ω(log n)` (see Formalization Notes) |
| Theorem 5.2 (`th:fulladegcompositionsherstov`, L1213) | `theorem_5_2_full_sign_degree_comp`, `theorem_5_2_full_sign_degree_comp_adeg` | Proved with `ε^t` (see Formalization Notes) |
| Lemma 5.3 (`lem:ampavg-mu-1`, L1235) | `lemma_5_3_amp_avg_mu` | Proved with `ε^t` (see Formalization Notes) |
| Lemma 5.4 (`lem:L-reduces-degH`, L1271) | `lemma_5_4_blockAvgOp_decreases_deg` | Proved with `ε^t` and `amp_t ∘ g` |
| Lemma 5.5 (`lem:mainapproximatngLH`, L1283) | `lemma_5_5_blockAvgOp_approx` | Proved with `ε^t` |
| Corollary 5.6 (L1349) | `corollary_5_6_high_error_inner` | Proved |
| Corollary 5.7 (L1355) | `corollary_5_7_sign_degree_inner` | Proved |
| Theorem 5.8 (`th: full sign degree`, L1371) | `theorem_5_8_almost_all_high_sign_degree`, `theorem_5_8_almost_all_high_sign_degree_bound` | Proved |
| Theorem 5.9 (`th: recursive function composition`, L1381) | `theorem_5_9_recursive_full_sign_degree_comp` | Proved |
| Definition A.1 (One-sided approximation, L1483) | `IsOneSidedApprox` | Defined |
| Definition A.2 (One-sided approximate degree, L1490) | `oneSidedApproxDegree` | Defined |
| Lemma A.3 (`lem:odeg-char`, L1493) | `lemma_A_3_odeg_char` | Proved |
| Corollary A.4 (`cor: onesided amp`, L1510) | `corollary_A_4_onesided_amp` | Proved |
| Observation A.5 (`obs: and amplification`, L1523) | `observation_A_5_and_amplification` | Proved |

## Formalization Notes

During formalization of `arXiv:2407.08385v2`, several minor boundary conditions, notational slips,
and citation scope details in the source preprint were clarified and documented with compiling
witnesses under standard Lean axioms:

1. **Folklore multilinear robustness (Theorem 2.9, `folklorerobust`, `main.tex:657`)**:
   The statement asserts that every multilinear polynomial `p : {0,1}^n → {0,1}` is
   `(δ/n, δ)`-robust. For unrestricted perturbations `Δ ∈ [-δ/n, δ/n]^n` (Definition 2.7), the
   product `p(x₁, x₂) = x₁ x₂` (`AND_2`) at `x = (1, 1)` with `Δ = (δ/2, δ/2)` has error
   `δ + δ²/4 > δ` for every `δ > 0`, as witnessed by
   `Papers.arxiv_2407_08385.and2_not_isRobustApprox_half`. The intended `(δ/n, δ)` bound holds on
   the unit cube `[0, 1]^n` (`multilinearExt_isRobustApproxOnUnitCube`), and an unrestricted
   `(δ/(7n), δ)` bound holds for `0 < δ ≤ 1` (`multilinearExt_isRobustApprox_unrestricted`).

2. **Error-reduction threshold (Lemma 2.4, `lem:error-reduction-adeg`, `main.tex:616`)**:
   The statement quantifies over all `ε > 0`, whereas for `ε ≥ 1/2` the constant polynomial `1/2`
   achieves `adeg_ε(f) = 0` for every Boolean function `f` (witnessed by
   `lemma_2_4_counterexample_at_half`). Restricting to `0 < ε < 1/2` yields the stated
   equivalence (`lemma_2_4_error_reduction` and `approxDegree_error_reduction_log`).

3. **Approximate-degree LP duality boundary (Lemma 2.5, `lem:adeg-dual`, `main.tex:622`)**:
   The characterization `adeg_ε(f) ≥ d ↔ ∃ ψ ...` requires `d ≥ 1`: at `d = 0` and `f = 0`,
   `adeg_ε(f) = 0 ≥ 0` holds trivially, whereas no dual witness `ψ` can satisfy
   `∑_x ψ(x) f(x) > ε` for `ε ≥ 0` (witnessed by `lemma_2_5_counterexample_at_zero`). The sharp
   characterization for `d ≥ 1` is proved in `approxDegree_ge_iff_dual`.

4. **Spectral sensitivity and approximate degree (Theorem 3.2, `main.tex:722`; Corollaries 3.4 &
   3.6, `main.tex:762, 791, 796`)**:
   Theorem 3.2 cites Aaronson–Ben-David–Kothari–Rao–Tal (`AaronsonBKRT21`) for
   `λ(f) = O(adeg(f))`. In `AaronsonBKRT21`, the proved inequality is `λ(f) = O(Q(f))` against
   quantum query complexity (formalized upstream as
   `Cslib.Quantum.spectralSensitivity_le_thirty_six_mul`), while `λ(f) = O(adeg(f))` remains an
   open question in the literature (noting also a reversed inequality `adeg ≤ λ` in the proof text
   at `main.tex:796`). We therefore prove the exact spectral sensitivities unconditionally
   (`lemma_3_3_lambda_recMaj`, `lemma_3_5_lambda_andOr`), prove the `O(2^d)` approximate-degree
   upper bounds unconditionally via span programs (`corollary_3_4_recMaj_adeg_ub`,
   `corollary_3_6_andOr_adeg_ub`), prove the `Ω(2^d)` quantum query lower bounds unconditionally
   (`corollary_3_4_recMaj_quantum_lb`, `corollary_3_6_andOr_quantum_lb`), and prove Corollary 3.6's
   `Ω(2^d)` approximate-degree lower bound `2^d ≤ adeg_{1/3}((AND_2 ∘ OR_2)^d)` unconditionally via
   inductive composition of a pure-high-degree-2 zero-error dual witness
   (`recBool_andOr2_approxDegree_ge`, `corollary_3_6_andOr_adeg_lb`). The remaining `Ω(2^d)`
   approximate-degree lower-bound companion for Corollary 3.4 (`corollary_3_4_recMaj_adeg_lb_of_linear`,
   along with the conditional companion `corollary_3_6_andOr_adeg_lb_of_linear`) is conditioned
   explicitly on the open hypothesis `SpectralSensitivityLinearInApproxDegree`.

5. **Monotone minimal-1-input Hamming weight (Claim 4.3, `main.tex:1137–1139`)**:
   The statement asserts that if a monotone function `h : {0,1}^t → {0,1}` depending on all
   variables has no minimal 1-input of Hamming weight `> 2` (strict inequality), then `h = OR_t`.
   However, `AND_2` is monotone, depends on both variables, has its unique minimal 1-input `(1, 1)`
   of Hamming weight `2` (so none of weight `> 2`), and is not `OR_2`, as witnessed by
   `claim_4_3_counterexample_and2`. Replacing the strict bound `weight > 2` with `weight ≥ 2`
   (i.e., every minimal 1-input has Hamming weight `< 2`) yields the exact characterization
   `h = OR_t` needed for Lemma 4.1, proved unconditionally in `claim_4_3_monotone_repaired`.

6. **Arity dependence and non-degeneracy in Theorem 1.1 (`th:for any recursive function`,
   `main.tex:356–364`)**:
   As noted in the source proof (`main.tex:1075`), when the base arity `t` is not fixed, the
   overhead factor is `t^{O(log log n)}` (`theorem_1_1_outer`, `theorem_1_1_inner`), specializing
   to `polylog(n)` for every fixed `t ≥ 2` (`theorem_1_1_outer_polylog`,
   `theorem_1_1_inner_polylog`). Both Part (1) (`theorem_1_1_outer`, `theorem_1_1_outer_polylog`)
   and Part (2) (`theorem_1_1_inner`, `theorem_1_1_inner_polylog`) explicitly assume
   `DependsOnAll h` from the recursive function setup (non-degeneracy of the base function `h`).

7. **Exponent sign and notation in Section 5 (`main.tex:1198–1338`)**:
   Lemma 5.1 (`main.tex:1198`) requires `t = Ω(log n)` for amplification of `n`-bit outer
   functions (`lemma_5_1_full_sign_degree_amplifier`). In Theorem 5.2 and Lemmas 5.3–5.5
   (`main.tex:1213–1338`), the source writes `ε^{-t}` with `0 < ε < 1` where `ε^t` is intended
   (and writes `g` for `amp_t ∘ g` at `main.tex:1225` and `1274`); `FullSignDegree.lean`
   formalizes these statements with the intended `ε^t` error parameter and `amp_t ∘ g`.

8. **Generalized composition arities and majority amplification (`main.tex:417–423, 590–597`)**:
   Definition 2.1 (`main.tex:590–597`) allows the inner functions `g_1, ..., g_n` to have
   varying arities `m_i`; this full variable-arity form is defined as `hetGenComp` (with
   projection monotonicity `IsProjection.hetGenComp_right` and mutual projections with the
   uniform-arity specialization `genComp` used in `AndOrSimulation.lean` and `boolComp`).
   Similarly, Lemma 1.3 (`main.tex:417–423`) is proved both for odd arities `t = 2k + 1`
   (`lemma_1_3_maj_amplification_odd`) and unconditionally for all integer arities
   `t ≥ 4 ⌈log₂(n + 1)⌉ + 9` (`lemma_1_3_maj_amplification`), reducing the even case
   `t = 2k + 2` to `2k + 1` via `isProjection_majority_odd_succ`.

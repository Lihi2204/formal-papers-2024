# Quantum Threshold is Powerful (`arXiv:2411.04953v1`)

Lean 4 (`v4.36.0`) formalization of Daniel Grier and Jackson Morris, *"Quantum Threshold is
Powerful"* (`arXiv:2411.04953v1`, 2024-11-07).

## Scope & Status

All sound definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2411.04953v1` are
formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), including exact and approximate quantum circuit foundations, Theorem 19 (`GRID`, with
its sharp `O(|S| 2^{-n})` fidelity bound), Theorem 1 and Corollary 20 (`BQTC^0 = BQNC^0_{wf}`),
Theorem 2 for `|S_m| = Θ(2^m / poly(m))` parity-restricted families, Lemma 22 (`RESTRICT`) and the
small-family branch (`|S_n| ≤ 2^{n - ω(log n)}`) of Corollary 23, Lemma 27 (`MODA`), Theorem 25
(`NCMOD`, `QNC^i[p] = QNC^i_{wf}` for all integers `p ≥ 2`), and the five-way constant-depth
collapse `QNC^i[p] = QNC^i_{wf} = QAC^i_{wf} = QAC^i[q] = QTC^i_{wf}`.

Two claims in `arXiv:2411.04953v1` are false as stated under all standing hypotheses and are
formally refuted rather than assumed: **Lemma 21 (`SUBS`)** (`main.tex:414-425`) and the
large-family branch (`|S_n| ≥ Ω(2^n)`) of Corollary 23 (`main.tex:109, 413, 426, 440-442`); strictly
dependent claims are omitted and documented in [`## Refuted Key Results`](#refuted-key-results).
Two quantitative bounds (Theorem 19 (`GRID`) and Lemma 16 (`approx-NEK-PAR-FAN`)) require sharp
square-root adjustments that preserve all downstream bootstrapping theorems; see
[`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *Quantum Threshold is Powerful*
- **Author(s)**: Daniel Grier, Jackson Morris
- **Copyright**: Copyright © 2024 Daniel Grier, Jackson Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04953v1 (`arXiv:2411.04953v1`, submitted 2024-11-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Lemma 21 (`SUBS`, `main.tex:414-425`, `arXiv:2411.04953v1`)** — refuted by
  `Papers.arxiv_2411_04953.disproof_lemma_subs_literal` (explicit finite counterexample for
  `n = 5`, `c = 2`: an `8`-element parity-restricted subset `S ⊆ evenWeightSet 5` with
  `|S| = 2^{5-2}` for which no single translation `t ∈ {0, 1}^5` covers `evenWeightSet 5` via
  `S ∪ (S ⊕ t)`) and `Papers.arxiv_2411_04953.disproof_lemma_subs_any_const` (asymptotic counting
  disproof: for every constant `k : ℕ`, there exist `n ≥ 2` and `S ⊆ evenWeightSet n` with
  `|S| = 2^{n-2}` such that no set `T` of at most `k` translations covers `evenWeightSet n` via
  `⋃_{t ∈ T} (S ⊕ t)`). The proof in `main.tex:421-425` assumes that `S ∪ {t_1, …, t_{c-1}}`
  spanning `ℰ_n` implies every vector of `ℰ_n` is a sum of *one* element of `S` and an element of
  `Span(t_1, …, t_{c-1})`, which fails whenever `S` is not a linear subspace.
- **Corollary 23 (Branch 1, `|S_n| ≥ Ω(2^n)`, `main.tex:109, 413, 426, 440-442`,
  `arXiv:2411.04953v1`)** — refuted by `Papers.arxiv_2411_04953.not_branch1_nekomata_const_depth`
  and `Papers.arxiv_2411_04953.not_branch1_parity_const_depth` (via the quantitative light-cone
  lower bounds `Papers.arxiv_2411_04953.disproof_branch1_nekomata` and
  `Papers.arxiv_2411_04953.disproof_branch1_parity`), with standing-hypothesis non-vacuity witness
  `Papers.arxiv_2411_04953.branch1_and_subs_standing_hypotheses_nonvacuous`. On
  `S_m = evenWeightSet m` (`|S_m| = 2^{m - 1} ≥ 2^m / 2`), `parityRestrictedGate (evenWeightSet m)`
  is diagonal with entries `(-1)^{|x| % 2 = 0} = -∏_i Z_i` (a depth-`0` product of single-qubit
  Pauli-`Z` gates up to global phase `-1`), so every depth-`d` `QNC_{S_m}` circuit is unitarily
  equivalent to a depth-`d` `QNC` circuit
  (`Papers.arxiv_2411_04953.exists_qnc_eq_of_evenWeightFamily`). By light-cone locality
  (`Papers.arxiv_2411_04953.card_lightCone_le`), no `QNC_{evenWeightSet}` circuit with `2^d < n`
  approximates `Parity_n` to error `< 1/2`, and none with `4^d < n` prepares an `n`-nekomata to
  fidelity error `< 1/2`.

Downstream results not formalized (depend on refuted Lemma 21 / Corollary 23 Branch 1): the
large-family (`|S_n| ≥ Ω(2^n)`) branch of Corollary 23 (`main.tex:440-442`), and the informal
`QNC^0_S` parity/nekomata claim for `|S| ≥ 2^{n - O(1)}` in `main.tex:109, 413, 426`. (The
small-family branch `|S_n| ≤ 2^{n - ω(log n)}` of Corollary 23 is independent of Lemma 21 and is
fully formalized in `RestrictToffoli.lean`.)

## Formalization Notes

1. **Theorem 19 (`GRID`) fidelity bound (`main.tex:343-398`, `arXiv:2411.04953v1`)**:
   - In the statement of Theorem 19 (`GRID`, `main.tex:343-345`), the fidelity error of the
     grid-prepared nekomata is stated as `O(|S|^2 2^{-2n})`. However, each column contributes an
     unentangled collision probability `Θ(|S| 2^{-n})` via the single-column overlap `|S| / 2^n`,
     so the true fidelity error of the `m = ⌊2^{2n} / (16 |S|^2)⌋`-column grid construction is
     `Θ(|S| 2^{-n})` rather than `O(|S|^2 2^{-2n})` (matching the proof's conclusion
     `|S| / 2^{n - 3}` at `main.tex:397`).
   - We formalize the sharp repaired bound `≤ 8 |S| 2^{-n}` in
     `Papers.arxiv_2411_04953.theorem_grid`, prove a matching lower bound in
     `Papers.arxiv_2411_04953.theorem_grid_sharpness`, and formally disprove the literal
     `O(|S|^2 2^{-2n})` claim in `Papers.arxiv_2411_04953.disproof_grid_quadratic_error`.
   - All downstream bootstrapping results (Theorem 1, Corollary 20 (`BQTC^0 = BQNC^0_{wf}`),
     Theorem 2, and Branch 2 of Corollary 23) remain unconditionally true without extra hypotheses:
     choosing `N = poly(n, 1/ε)` slightly larger makes `8 |S_N| 2^{-N} ≤ ε^2` while keeping depth
     constant and size/ancillas polynomial.
2. **Lemma 16 (`approx-NEK-PAR-FAN`) error scaling (`main.tex:290-299, 581-622`, `arXiv:2411.04953v1`)**:
   - In the proof of Lemma 16 (`approx-NEK-PAR-FAN`, `main.tex:603-622`), an `ε`-approximate
     `n`-nekomata (squared overlap `|⟨ν|φ⟩|^2 ≥ 1 - ε`, Definition 15) has Euclidean state distance
     `‖φ - ν‖ = Θ(√ε)`, not `O(ε)`. Consequently, the nekomata-to-parity circuit achieves
     operator-norm error `≤ 6 √ε` (not `O(ε)`), and achieves operator-norm error `≤ 6 ε` under
     fidelity `≥ 1 - ε^2`.
   - We prove the sharp `6 √ε` operator-norm bound in
     `Papers.arxiv_2411_04953.approxImplements_nekomataToParityCircuit`, the `1 - ε^2`-fidelity
     equivalence in `Papers.arxiv_2411_04953.lemma_approx_nek_par_fan_sqrt_fidelity`, and the
     `Θ(√ε)` sharpness counterexample in
     `Papers.arxiv_2411_04953.nekomataToParity_sharpness_counterexample`. All downstream results
     remain unaffected by passing `ε^2` to Theorem 19 (`GRID`).
3. **Lemma 21 (`SUBS`) and Branch 1 of Corollary 23 (`main.tex:109, 413-426, 440-442`, `arXiv:2411.04953v1`)**:
   - Lemma 21 (`SUBS`, `main.tex:414-425`) is refuted in
     `Papers.arxiv_2411_04953.disproof_lemma_subs_literal` and
     `Papers.arxiv_2411_04953.disproof_lemma_subs_any_const`, and Branch 1 (`|S_n| ≥ Ω(2^n)`) of
     Corollary 23 (`main.tex:440-442`) is refuted in
     `Papers.arxiv_2411_04953.not_branch1_nekomata_const_depth` and
     `Papers.arxiv_2411_04953.not_branch1_parity_const_depth` (via
     `Papers.arxiv_2411_04953.disproof_branch1_nekomata` and
     `Papers.arxiv_2411_04953.disproof_branch1_parity`, with standing-hypothesis witness
     `Papers.arxiv_2411_04953.branch1_and_subs_standing_hypotheses_nonvacuous`); see
     [`## Refuted Key Results`](#refuted-key-results) above.
4. **General modulus `p ≥ 2` in Section 4 (`main.tex:450-550`, `arXiv:2411.04953v1`)**:
   - The paper states Theorem 25 (`NCMOD`) for primes `p` and deduces `QNC^0[a] = QNC^0_{wf}` for
     all `a > 1` as Corollary 28 (`main.tex:545-550`). Since `ZMod p` is a finite commutative ring
     and `Cslib.Quantum.qft p` is unitary for every `p ≥ 1`, the one-hot qudit Fourier construction
     works directly for every integer `p ≥ 2` (`Papers.arxiv_2411_04953.theorem_ncmod`), yielding
     both Theorem 3 (`theorem_intro_mod`) and Corollary 28 (`corollary_qncMod_gt_one`) for all
     `p ≥ 2` and all `i : ℕ`.

## Claim Correspondence

| Paper Claim (`main.tex`) | Status | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Defs. 4–8 (generalized Toffoli, threshold, fanout, `MOD_p`, parity-restricted gates, L169-227) | Formalized | `genToffoli`, `thresholdGate`, `fanoutGate`, `modGate`, `parityGate`, `parityRestrictedGate`, `qncGates`..`qacParityFamilyGates` | `Gates.lean` |
| Defs. 9–12, 14–15, 17 (depth, size, circuits, exact/bounded-error classes, nekomata, L229-309) | Formalized | `LayeredCircuit`, `ExactImplements`, `ApproxImplements`, `ExactClass`, `BoundedErrorClass`, `QNC`..`BQNCwf`, `IsNekomata`, `IsApproxNekomata` | `Defs.lean` |
| Prop. 13 (`EQUIV`: `QNC^i_{wf} = QAC^i_{wf} = QTC^i_{wf}`, `QAC^i[p] ⊆ QNC^i_{wf}`, L260-269) | Formalized | `qacWf_eq_qncWf`, `qtcWf_eq_qncWf`, `qacMod_subset_qncWf`, `qncMod_subset_qncWf`, `proposition_equiv` | `ExactSymmetric.lean` |
| Lemma 16 (`approx-NEK-PAR-FAN`, L290-299, 581-622) | Repaired + Sharpness | `approxImplements_nekomataToParityCircuit`, `approxNekomata_of_approxFanout`, `lemma_approx_nek_par_fan_sqrt_fidelity`, `nekomataToParity_sharpness_counterexample` | `NekomataParity.lean` |
| Lemma 18 (`approx-nek`, L318-323) | Formalized | `lemma_approx_nek`, `lemma_approx_nek_perm` | `CatParity.lean` |
| Theorem 19 (`GRID`, L343-398) | Repaired + Disproof of `O(\|S\|^2 2^{-2n})` | `theorem_grid`, `theorem_grid_sharpness`, `disproof_grid_quadratic_error` | `GridConstruction.lean` |
| Theorem 1 (L93-96) & Corollary 20 (`BQTC^0 = BQNC^0_{wf}`, L400-411) | Formalized | `exists_poly_approx_fanout_qtc`, `bqtc_zero_eq_bqncWf_zero`, `theorem_intro_main` | `Bootstrapping.lean` |
| Theorem 2 (L105-108) | Formalized | `exists_poly_approx_fanout_qacFamily`, `theorem_intro_general`, `theorem2_twoHalfCentralSlice_nonvacuous` | `Bootstrapping.lean`, `ModGates.lean` |
| Lemma 21 (`SUBS`, L414-425) | **Refuted** | `disproof_lemma_subs_literal`, `disproof_lemma_subs_any_const` | `SubsRefutation.lean` |
| Lemma 22 (`RESTRICT`, L427-438) | Formalized | `lemma_restrict`, `lemma_restrict_log` | `RestrictToffoli.lean` |
| Corollary 23, Branch 1 (`\|S_n\| ≥ Ω(2^n)`, L109, 413, 426, 440-442) | **Refuted** | `exists_qnc_eq_of_evenWeightFamily`, `disproof_branch1_parity`, `disproof_branch1_nekomata`, `not_branch1_parity_const_depth`, `not_branch1_nekomata_const_depth`, `branch1_and_subs_standing_hypotheses_nonvacuous` | `RemoveToffoli.lean` |
| Corollary 23, Branch 2 (`\|S_n\| ≤ 2^{n - ω(log n)}`, L440-442) | Formalized | `exists_exact_genToffoli_of_small_family`, `corollary_remove_toffoli_small` | `RestrictToffoli.lean` |
| Proposition 26 (`cat-to-fanout`, Moore 1999, L460-467) | Formalized | `proposition_cat_to_fanout`, `parityOfCatCopy_spec`, `exactImplements_fanout_of_parity` | `CatParity.lean` |
| Lemma 27 (`MODA`, L482-484, 624-644) | Formalized | `lemma_moda`, `lemma_moda_fanout` | `QuditMod.lean` |
| Theorem 24 (L446-448), Theorem 25 (`NCMOD`, L450-452), 5-way collapse (L455), Corollary 28 (L545-550), Theorem 3 (L116-118) | Formalized | `exists_exact_encoded_quditFanout`, `exists_exact_fanout_over_qncMod`, `theorem_ncmod`, `theorem_qacMod_eq_qacWf`, `constant_depth_collapse_five`, `corollary_qncMod_gt_one`, `theorem_intro_mod` | `QuditMod.lean`, `ModGates.lean` |
| Non-vacuity witnesses for `QNC^0_{wf}`, `BQTC^0`, `QNC^0[p]` | Formalized | `parityLang_mem_qncWf`, `parityLang_mem_bqtc`, `parityLang_mem_qncMod` | `ModGates.lean` |

## Upstream Libraries Reused

- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.Gate`, `Qubits`, `ket`, `unitaryEquiv`,
  `PlacedGate`, `Circuit`, `measureProb`, `AgreeOff`, `embedState`, `glue`, `Cslib.Quantum.qft`
  (`CslibFrontier.Foundations.Quantum.Fourier`).
- **`TauCeti`**: `Nat.centralBinom_mul_sqrt_le_four_pow`,
  `Nat.four_pow_le_two_mul_add_one_mul_centralBinom` (`TauCeti.Data.Nat.Choose.Central`).
- **`Mathlib`**: `unitaryGroup`, `EuclideanSpace`, `ZMod`, `ZMod.stdAddChar`, `Real.log`,
  `Nat.choose`, `Finset`, and standard algebra/analysis APIs.

## Modules

- `Papers/arxiv_2411_04953.lean` — package umbrella exporting all submodules.
- `Papers/arxiv_2411_04953/Gates.lean` — multi-qubit gates (`genToffoli`, `thresholdGate`,
  `fanoutGate`, `modGate`, `parityGate`, `parityRestrictedGate`) and gate-set families.
- `Papers/arxiv_2411_04953/Defs.lean` — `LayeredCircuit`, `ExactImplements`, `ApproxImplements`,
  `ExactClass`, `BoundedErrorClass`, `IsNekomata`, `IsApproxNekomata`.
- `Papers/arxiv_2411_04953/Parallel.lean` — parallel composition (`parallelList`,
  `parallelCopies`), `swapGate`, `HasCNOT`, `HasSwap`, `HasMaj9`.
- `Papers/arxiv_2411_04953/Substitution.lean` — exact and approximate gate substitution
  (`substituteLayered`, `exactClass_subset_of_exact_gate_sim`).
- `Papers/arxiv_2411_04953/CatParity.lean` — Hadamard duality between Parity and Fanout,
  Moore's Proposition 26 (`cat-to-fanout`), and Lemma 18 (`approx-nek`).
- `Papers/arxiv_2411_04953/Amplification.lean` — 9-copy majority error amplification and
  `boundedErrorClass_subset_of_approx_gate_sim`.
- `Papers/arxiv_2411_04953/NekomataParity.lean` — approximate Nekomata–Parity–Fanout reduction and
  `Θ(√ε)` sharpness counterexample.
- `Papers/arxiv_2411_04953/ExactNor.lean` — exact `QNC^0_{wf}` circuits for `Parity_n` and
  `NOR_t`.
- `Papers/arxiv_2411_04953/UnitaryDecomp.lean` — `U(2)` Euler `ZYZ` factorization, unitary square
  roots, and exact zero-ancilla multi-controlled single-qubit gates.
- `Papers/arxiv_2411_04953/ExactWeightEq.lean` — exact `QTC^0` circuits for `ExactWeight_{N, k}`
  and exact `QNC^0_{wf}` circuits for `Threshold_{n, t}`.
- `Papers/arxiv_2411_04953/ExactSymmetric.lean` — exact `QTC^0` synthesis of arbitrary symmetric
  Boolean phase gates and Proposition 13 (`EQUIV`).
- `Papers/arxiv_2411_04953/GridReflection.lean` — column-reflection gadgets and phase-kickback
  algebra for Theorem 19 (`GRID`).
- `Papers/arxiv_2411_04953/UnitarySynthesis.lean` — two-level unitary decomposition, exact fixed-arity
  synthesis over `HasCNOT`, and standard inclusions (`QNC ⊆ QAC ⊆ QTC`).
- `Papers/arxiv_2411_04953/GridConstruction.lean` — Theorem 19 (`GRID`, `≤ 8 |S| 2^{-n}`),
  sharpness witness, and disproof of the literal `O(|S|^2 2^{-2n})` bound.
- `Papers/arxiv_2411_04953/Bootstrapping.lean` — Theorem 1, Corollary 20 (`BQTC^0 = BQNC^0_{wf}`),
  and Theorem 2.
- `Papers/arxiv_2411_04953/SubsRefutation.lean` — `evenWeightSet` and disproofs of Lemma 21 (`SUBS`).
- `Papers/arxiv_2411_04953/RemoveToffoli.lean` — light-cone locality lower bounds and disproofs
  of Branch 1 (`|S_n| ≥ Ω(2^n)`) of Corollary 23.
- `Papers/arxiv_2411_04953/RestrictToffoli.lean` — Lemma 22 (`RESTRICT`) and Branch 2
  (`|S_n| ≤ 2^{n - ω(log n)}`) of Corollary 23.
- `Papers/arxiv_2411_04953/QuditMod.lean` — Lemma 27 (`MODA`), one-hot encoding, and exact
  constant-depth encoded qudit Fanout over `QNC^0[p]`.
- `Papers/arxiv_2411_04953/ModGates.lean` — Theorem 25 (`NCMOD`), the five-way constant-depth
  collapse, Theorem 3, and joint non-vacuity witnesses.

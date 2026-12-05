# Quantum CORDIC -- Arcsin on a Budget (`arXiv:2411.14434v1`)

Lean 4 (`v4.36.0`) formalization of *Quantum CORDIC -- Arcsin on a Budget* by Iain Burge,
Michel Barbeau, and Joaquin Garcia-Alfaro (`arXiv:2411.14434v1`). Every theorem and definition is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.

## Source & Attribution

- **Title**: *Quantum CORDIC -- Arcsin on a Budget*
- **Author(s)**: Iain Burge, Michel Barbeau, Joaquin Garcia-Alfaro
- **Copyright**: Copyright © 2024 Iain Burge, Michel Barbeau, Joaquin Garcia-Alfaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14434 (`arXiv:2411.14434v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

This formalization covers all compiled mathematical results in `main.tex` (`arXiv:2411.14434v1`,
Sections 3--7 and Appendix A), excluding the empirical Qiskit/classical simulation plots in
Section 7 (`Figure 5`, `main.tex:524-546`).

Canonical upstream carriers and libraries reused:

- **`CslibFrontier` (`Cslib.Quantum`)**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`,
  `Cslib.Quantum.measureProb`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
  `Cslib.Quantum.Circuit`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Gate.controlled`,
  `Cslib.Quantum.Gate.cnot`, and `Cslib.Quantum.Gate.toffoli`.
- **`Mathlib`**: `Real.arcsin`, `Real.arctan`, `Real.goldenRatio`, `Nat.fib`, `Nat.clog`,
  `Matrix`, `EuclideanSpace`, and `Asymptotics.IsBigO`.

## Modules

- [`Papers/arxiv_2411_14434.lean`](Papers/arxiv_2411_14434/): top-level umbrella module exporting
  all four submodules.
- [`Papers/arxiv_2411_14434/DivMult.lean`](Papers/arxiv_2411_14434/DivMult.lean): Appendix A reversible `Div`
  (Algorithm 3) and `Mult` (Algorithm 2), exact reversibility, Lemma 0.1,
  Remark 0.1 (the alternating geometric-sum remark), the repaired Appendix A convergence theorem
  (Theorem 0.2), exponential accuracy of `Mult`, and discrepancy witnesses.
- [`Papers/arxiv_2411_14434/Cordic.lean`](Papers/arxiv_2411_14434/Cordic.lean): Sections 4--6 two's complement
  fixed-point representation in `[-2, 2)` and arithmetic right shifts, stretch-product bound
  `∏_{i=1}^n (1 + 4^{-i}) < e^{1/3} < 2`, reversible LDU shear factorization of Step 3, SWAP
  conjugation of Steps 2 and 4, Step 6 controlled-negation update, quadrant-safe Step 1
  direction bit, exact CORDIC convergence to `arcsin t`, Remark 6.1, and Remark 6.2.
- [`Papers/arxiv_2411_14434/QuantumCircuits.lean`](Papers/arxiv_2411_14434/QuantumCircuits.lean): concrete
  `Cslib.Quantum.Circuit` implementations of `R_y(ω)`, Figure 1 (`R`), Section 5 Step 1 (four-gate
  Toffoli/CNOT circuit), Figure 4 (`R'`), Section 3 uncomputation conjugation (`V⁻¹ U V` /
  `F⁻¹ R F`), and end-to-end `≤ 2^{-n}` digital-to-amplitude state-norm and measurement-probability
  accuracy bounds.
- [`Papers/arxiv_2411_14434/Complexity.lean`](Papers/arxiv_2411_14434/Complexity.lean): Section 7 `< 14 n` addition-count
  inequality, iteration-schedule formalization note and linear-addition (`≤ 21 n`) repair,
  asymptotic `O(n log n)` layer and `O(n^2)` CNOT bounds, and `5 n - 1` / `5 n` qubit counts.

## Main Results Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2411_14434.*`) |
| :--- | :--- |
| Section 3, Eq. (1) & `V⁻¹ U V` / `F⁻¹ R F` (`L171-234`) | `uncompute_conjugate_sum` |
| Section 3, Fig. 1 circuit `R` (`L237-262`) | `encodeBinaryCircuit`, `eval_encodeBinaryCircuit_ket` |
| Section 4--5, two's complement & right shift (`L314-328`) | `twosCompVal_mem_Ico`, `twosCompVal_lt_zero_iff`, `twosCompVal_arithShiftRight_bounds` |
| Section 5, stretch product `< e^{1/3} < 2` (`L318-320`) | `cordicStretch_lt_exp_one_third`, `cordicStretch_lt_two` |
| Section 5, Step 1 Toffoli/CNOT circuit (`L290-292, L343-350`) | `step1SignCircuit`, `eval_step1SignCircuit_ket`, `step1DirBit_eq_decide_gt` |
| Section 5, Steps 2--6 LDU / SWAP / angle (`L293-304, L354-393`) | `pseudoRotMat_eq_ldu`, `doublePseudoRot_eq_rot`, `swap_doublePseudoRot_swap_eq`, `step6_angle_update` |
| Section 4--5, CORDIC convergence & no-overflow (`L286-288, L314-319`) | `cordicIter_invariant`, `cordicIter_converges` |
| Section 6, Remark 6.1 (`L410-415`) | `arcsin_sqrt_eq`, `cos_sin_pi_div_four_add_half_arcsin` |
| Section 6, Remark 6.2 (`L439-445`) | `cordic_half_arcsin_approx`, `cordic_half_arcsin_approx_from_zero` |
| Section 6, Fig. 4 circuit `R'` & Eq. (2) / `|κ₄⟩` (`L447-498`) | `encodeDirCircuit`, `eval_encodeDirCircuit_ket`, `cordic_amplitude_encoding_error`, `cordic_amplitude_encoding_superposition_error`, `cordic_amplitude_measureProb_error` |
| Section 7, addition bound `< 14 n` (`L508-511`) | `section7_addition_sum_eq_even`, `section7_addition_sum_lt_14n` |
| Section 7, `O(n log n)` layers, `O(n^2)` CNOTs, `5n-1` qubits (`L513-521`) | `totalCordicAdditions_le`, `cordic_layer_complexity_isBigO`, `cordic_cnot_complexity_isBigO`, `cordicQubitCount_eq`, `binaryToAmpQubitCount_eq` |
| Appendix A, Lemma 0.1 (`L630-637`) | `divLoop_even_eq`, `divLoop_odd_eq` |
| Appendix A, Remark 0.1 (Geometric Sum Remark, `L675-680`) | `geom_sum_divRatio`, `geom_sum_divRatio_even` |
| Appendix A, Theorem 0.2 (`L682-724`) & inverse `Mult` | `divAlg_correct`, `multAlg_correct`, `multAlg_divAlg`, `divAlg_multAlg` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2411.14434v1`), the
following minor statement discrepancies and typographical slips were identified, verified with
compiling witnesses under standard Lean axioms, and paired with sharp repairs:

1. **Denominator sign in the Appendix A Theorem 0.2 statement (`main.tex:685`)**:
   The theorem statement writes `in ≈ z / (1 - 2^{-m})`, whereas Algorithm 3 (`Div`) is the
   inverse of multiplying by `1 + 2^{-m}` (`main.tex:357, 628`) and uses `r = -2^{-m}`
   (`main.tex:636`), matching `1 + 2^{-m}` in the preceding Remark 0.1 (`main.tex:678`) and the proof
   body (`main.tex:719`).
   - Counterexample witness: `Papers.arxiv_2411_14434.appendix_theorem_minus_sign_counterexample`
     proves that for `z = 1`, `m = 1`, and every even `J ≥ 2`, `|in - 1 / (1 - 2^{-1})| ≥ 1`.
   - Sharp repair: `Papers.arxiv_2411_14434.divAlg_correct` proves convergence to
     `z / (1 + 2^{-m})` with `|in - z / (1 + 2^{-m})| ≤ 2^{-m φ^{J-1}}` (and `< 2^{-m φ^J + 1}`)
     and `|aux| ≤ 2^{-m φ^{J-1} + 2}` for `|z| ≤ 2`, `m ≥ 1`, and even `J ≥ 2`, and
     `Papers.arxiv_2411_14434.multAlg_correct` establishes the corresponding exponential accuracy
     for the inverse algorithm `Mult`.

2. **Parity condition and sign range in the Appendix A Remark 0.1 (Geometric Sum Remark, `main.tex:675-680`)**:
   The remark states `r ∈ (0, 1)` and writes `(1 - r^J)/(1 - r) = (1 - 2^{-J m})/(1 + 2^{-m})` for
   an integer `J`. For `r = -2^{-m} ∈ (-1, 0)` (`m ≥ 1`), the exact numerator is
   `1 - (-1)^J 2^{-J m}`, which agrees with `1 - 2^{-J m}` precisely when `J` is even.
   - Counterexample witness: `Papers.arxiv_2411_14434.appendix_remark_odd_counterexample` verifies
     the discrepancy at `m = 1, J = 1` (`1 ≠ 1 / 3`).
   - Sharp repair: `Papers.arxiv_2411_14434.geom_sum_divRatio` (all `J`) and
     `Papers.arxiv_2411_14434.geom_sum_divRatio_even` (even `J`).

3. **Boundary case `k = 1` and intermediate index in the Appendix A proof (`main.tex:709, 719, 722`)**:
   - Line 709 states `φ^{k-1} < F[k]` for positive `k` (with `F[0] = 1, F[1] = 1, F[2] = 2, ...`
     fixed by the `i = 0` base case at `main.tex:640`). At `k = 1`, equality holds (`φ^0 = 1 = F[1]`,
     witnessed by `fib1_one_eq_goldenRatio_pow_zero`); strict inequality holds for all `k ≥ 2`
     (`goldenRatio_pow_lt_fib1`), and non-strict inequality holds for all `k ≥ 1`
     (`goldenRatio_pow_le_fib1`).
   - Line 719 writes `F[J]` instead of `F[J+1]` for `in`, leading to the intermediate inequality
     `2 · 2^{-m F[J]} ≤ 2^{-m φ^{J-1}}` at line 722, which fails at `J = 2, m = 1` (witnessed by
     `appendix_proof_line722_counterexample`). Retaining the exact index `F[J+1]` from Lemma 0.1
     (`divAlg_in_eq`) recovers the stated bound `|in - z / (1 + 2^{-m})| ≤ 2^{-m φ^{J-1}}` without
     loss (`divAlg_correct`).
   - In the proof of Lemma 0.1 (`main.tex:651, 653, 663`), `2^{m F[i]}` is a typographical slip for
     `2^{-m F[i]}`, as confirmed by `r = -2^{-m}` (`main.tex:636`) and the lemma statement itself,
     which holds verbatim (`divLoop_even_eq`).

4. **Iteration-count formula for `Mult` (`main.tex:506, 643`)**:
   While the displayed Section 7 sum (`main.tex:508-511`) satisfies the strict `< 14 n` bound
   verbatim (`section7_addition_sum_lt_14n`), using `⌈√5 φ^{-m} n⌉` iterations does not always
   satisfy `m · F[J] ≥ n` when `m` is large relative to `log n`:
   - Counterexample witness: `Papers.arxiv_2411_14434.mult_iter_formula_insufficient_counterexample`
     shows that at `n = 100, m = 20`, `⌈√5 φ^{-20} · 100⌉ = 1`, yielding `m · F[1] = 20 < 100`.
   - Sharp repair: `Papers.arxiv_2411_14434.sufficientMultIters` defines an explicit even
     schedule `J(m, n) = 2 · max 1 (clog 2 ⌈n / m⌉)` satisfying `m · F[J] ≥ n`
     (`sufficientMultIters_spec`) while preserving the linear `O(n)` total addition count
     (`totalCordicAdditions_le`, `≤ 21 n`), `O(n log n)` layers (`cordic_layer_complexity_isBigO`),
     and `O(n^2)` CNOTs (`cordic_cnot_complexity_isBigO`).

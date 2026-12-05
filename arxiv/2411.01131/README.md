# Efficient Explicit Circuit for Quantum State Preparation of Piecewise Continuous Functions (`arXiv:2411.01131`)

Lean 4 (`v4.36.0`) formalization of Nikita Guseynov and Nana Liu, *Efficient explicit circuit for quantum state preparation of piecewise continuous functions* (`arXiv:2411.01131v1`, 2024; journal version DOI `10.1103/plc3-2jyx`, 2025).

All definitions, intermediate constructions, lemmas, corollaries, remarks, and headline state-preparation theorems in the LaTeX source (`main.tex`) of `arXiv:2411.01131v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms. All declarations live inside `namespace Papers.arxiv_2411_01131` and build directly on `Mathlib` and `Cslib.Quantum` (`Gate`, `Qubits`, `Circuit`, `PlacedGate`, `place`, `ket`, `unitaryEquiv`). Five subtle points in the source manuscript (pure-ancilla semantics of the Rattew–Koczor oracle, Remark 1 rescaling, post-selection probability scaling, discrete breakpoint indexing, and small-$n$ ancilla/gate constants) are documented with compiling standard-Lean-axioms witnesses in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Efficient explicit circuit for quantum state preparation of piecewise continuous functions*
- **Author(s)**: Nikita Guseynov, Nana Liu
- **Copyright**: Copyright © 2024–2025 Nikita Guseynov, Nana Liu (2024 arXiv preprint `arXiv:2411.01131v1`; 2025 journal publication DOI `10.1103/plc3-2jyx`; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01131 (`arXiv:2411.01131v1`, 2024); journal version DOI: https://doi.org/10.1103/plc3-2jyx (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`Cslib.Quantum`** (`Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate`, `Cslib.Quantum.Qubits`): `Qubits n` (`EuclideanSpace ℂ (Fin n → Bool)`), computational basis `ket`, `Gate n` (`Matrix.unitaryGroup (Fin n → Bool) ℂ`), `unitaryEquiv`, `place`, `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.matrix`, `Circuit.IsOver`, `Circuit.mapWires`, standard single-qubit gates (`Gate.hadamard`, `Gate.not`, `Gate.pauliZ`, `Gate.phaseT`, `Gate.cnot`).
- **`Mathlib`**: `Polynomial`, `Matrix.unitaryGroup`, `Matrix.diagonal`, `EuclideanSpace`, `Real.sin`/`Real.cos`/`Real.sqrt`, `Complex.exp`, `IsAlgClosed` / `Polynomial.roots` (for the unconditional Fejér–Riesz polynomial spectral factorization in `FejerRiesz.lean`).

## Source-to-Lean Theorem and Definition Map

Every formalizable compiled item in `main.tex` maps 1:1 to declarations under `namespace Papers.arxiv_2411_01131`:

| Source item (`main.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1: Multi-control operator $C_U^b$ (`main.tex:156-160`) | `multiControlOp`, `unitaryEquiv_multiControlOp_tensor` | `Defs.lean` |
| Definition 2: Pure ancilla (`main.tex:162-167`) | `HasPureAncilla`, `hasPureAncilla_iff` | `Defs.lean` |
| Definition 3: Block-encoding (`main.tex:170-176`) | `IsBlockEncoding`, `IsPostSelectedBlockEncoding` | `Defs.lean` |
| Theorem 1: Linear combination of polynomials (`main.tex:231-245`) | `linear_combination_of_polynomials` | `LinearCombPoly.lean` |
| Theorem 2: Piece-wise polynomial function (`main.tex:247-267`) | `piecewise_polynomial_statePrep` | `MainTheorems.lean` |
| Appendix A: Explicit multi-control circuits (`main.tex:318-336`) | `multiControlNotClean`, `multiControlOp_appendixA_circuit`, `multiControlNotDirty` | `MultiControl.lean` |
| Definition 4: Coordinate-polynomial-oracle $\hat{O}_{P_s}$ (`main.tex:387-398`) | `IsValidPolyComponent`, `IsCoordPolyOracle` | `Defs.lean` |
| Lemma 1: Singular value transformation by real polynomials (`main.tex:403-421`) | `singularValueTransformation_realPoly` | `QSP.lean` |
| Theorem 3: Linear combination of polynomials (`main.tex:426-463`) | `four_polynomial_decomp`, `exists_polyCombOracleCircuit`, `linear_combination_of_polynomials` | `PolyPrep.lean`, `LinearCombPoly.lean` |
| Definition 5: Coordinate-superposition-unitary $U_x$ (`main.tex:470-474`) | `IsCoordSuperpositionUnitary`, `coordSuperpositionUnitary_exists` | `Defs.lean`, `CoordSuperposition.lean` |
| Theorem 4: Discrete Hadamard–Walsh transform (`main.tex:478-495`) | `walshHadamard_poly_support` | `WalshAnsatz.lean` |
| Theorem 5: Finite binary norm state preparation (`main.tex:499-522`) | `finiteBinaryNorm_statePrep` | `WalshAnsatz.lean` |
| Lemma 2: Eigensystem of $-\frac{1}{2} W_p^\dagger (G_p + G_p^\dagger) W_p$ (`main.tex:563-565`) | `eigensystem_diagBlockEncoding`, `eigensystem_diagBlockEncoding_gen` | `RattewBlockEncoding.lean` |
| Theorem 6: Diagonal block-encoding of amplitudes (`main.tex:569-580`) | `diagonal_blockEncoding_of_amplitudes` | `AmplitudeOracle.lean` |
| Corollary 1: Amplitude-oracle for $x$ (`main.tex:583-599`) | `amplitudeOracle_x` | `AmplitudeOracle.lean` |
| Definition 6: Alternating phase modulation sequence $U_\Phi$ (`main.tex:605-618`) | `phaseReflection`, `alternatingPhaseSeq` | `Defs.lean` |
| Theorem 7: Singular value transformation by real polynomials (`main.tex:638-655`) | `qsp_poly_completion`, `qsp_real_poly_phases`, `singularValueTransformation_realPoly` | `FejerRiesz.lean`, `QSP.lean` |
| Remark 1: Rescaled $P_s(x/\sqrt{2})$ / $P_s(\sqrt{2} x)$ (`main.tex:657-661`) | `singularValueTransformation_realPoly_rescaled`, `not_rescaled_poly_bounded` | `QSP.lean` |
| Theorem 8: Piece-wise polynomial function (`main.tex:703-726`) | `intervalIndicatorClean`, `intervalIndicatorCompact`, `piecewise_polynomial_statePrep` | `MainTheorems.lean` |

*Note on Appendix B (`main.tex:338-380`):* Appendix B is an expository reference table (Table 1) summarizing standard series truncations and error formulas from Childs et al. and Abramowitz–Stegun, with no standalone numbered theorem or proof in the manuscript.

## Module Overview

- `Papers/arxiv_2411_01131.lean`: Root export module re-exporting all 16 submodules below.
- `Papers/arxiv_2411_01131/Defs.lean`: Core definitions (Definitions 1–6), bit-string/tensor/post-selection algebra, elementary gate counting (`elementaryGateSet`, `oneQubitCount`, `cnotCount`), circuit adjoints, coordinate grid `coordGrid`, discrete function states, and piecewise breakpoint indexing (`piecewiseBreakIndex`, `pieceIndex`, `evalPiecewisePoly`).
- `Papers/arxiv_2411_01131/ElementaryGates.lean`: Exact `ZYZ` Euler decomposition, single-control `R_y` and arbitrary single-qubit gate circuits (`ctrlOneCircuit`), generalized Toffoli decompositions (`genToffoliCircuit`), and general single-control circuit lifting (`controlCircuit`).
- `Papers/arxiv_2411_01131/Multiplexers.lean`: Multiplexed $R_z$ and $R_y$ circuits and exact direct diagonal block-encoding for small $n \in \{1, 2\}$ (`directDiagBlockEncCircuit`) requiring zero pure ancillas.
- `Papers/arxiv_2411_01131/Comparator.lean`: Explicit $n$-qubit threshold comparators (`comparatorCircuit` using $n - 1$ clean ancillas for $n \ge 1$; `compactComparatorCircuit` using $n - 3$ clean ancillas and $1$ dirty ancilla for $n \ge 3$).
- `Papers/arxiv_2411_01131/MultiControl.lean`: Appendix A clean-ancilla multi-control $C_X^b$ and $C_U^b$ (`multiControlOp_appendixA_circuit`) plus Barenco Lemma 7.2 dirty-ancilla $C_X^b$ (`multiControlNotDirty`).
- `Papers/arxiv_2411_01131/WalshAnsatz.lean`: Hadamard–Walsh transform polynomial support theorem (`walshHadamard_poly_support`, Theorem 4) and finite binary norm state-preparation ansatz (`finiteBinaryNorm_statePrep`, Theorem 5).
- `Papers/arxiv_2411_01131/CoordSuperposition.lean`: Controlled and uncontrolled coordinate-superposition unitary $U_x$ (`coordSuperpositionUnitary_exists`, Definition 5) with gate counts `8n² + 15 - 21n` single-qubit gates and `≤ 6n² + 10 - 6n` CNOTs (exact `6n² + 10 - 16n`).
- `Papers/arxiv_2411_01131/RattewBlockEncoding.lean`: Rattew–Koczor diagonal block-encoding operator algebra, generalized Lemma 2 (`eigensystem_diagBlockEncoding_gen`, `eigensystem_diagBlockEncoding`), post-selected block-encoding proof, and Formalization Note #1 witness (`not_strict_pure_ancilla_U_p`).
- `Papers/arxiv_2411_01131/RattewCircuit.lean`: Elementary circuit realization of the Rattew–Koczor block-encoding (`rattewCircuitGen`) and data-register preservation (`rattewBlockEncGen_preserves_data`).
- `Papers/arxiv_2411_01131/AmplitudeOracle.lean`: Modified Rattew–Koczor diagonal block-encoding theorem (`diagonal_blockEncoding_of_amplitudes`, Theorem 6) and Corollary 1 amplitude-oracle $\hat{O}_x$ (`amplitudeOracle_x`) with both exact $\alpha = 1$ (Part (a)) and $\alpha = \sqrt{2}$ (Part (b)) realizations.
- `Papers/arxiv_2411_01131/FejerRiesz.lean`: Unconditional proof of real palindromic Fejér–Riesz spectral factorization (`fejerRiesz_palindromic_real`) and QSP complementary polynomial existence (`qsp_poly_completion`) over `Mathlib`.
- `Papers/arxiv_2411_01131/QSP.lean`: Exact QSP phase-factor extraction (`qsp_real_poly_phases`), elementary Eq. (4) LCU QSVT circuit (`qsvtRealPolyCircuit`), Lemma 1 / Theorem 7 (`singularValueTransformation_realPoly`), Remark 1 (`singularValueTransformation_realPoly_rescaled`), and Formalization Note #2 witness (`not_rescaled_poly_bounded`).
- `Papers/arxiv_2411_01131/PolyPrep.lean`: Exact 4-polynomial parity/real-imaginary decomposition (`four_polynomial_decomp`) and 2-qubit LCU state-preparation circuit (`twoQubitPrepCircuit`).
- `Papers/arxiv_2411_01131/LinearCombPoly.lean`: Combined polynomial-combination block-encoding oracle (`exists_polyCombOracleCircuit`) and Theorems 1 & 3 (`linear_combination_of_polynomials`).
- `Papers/arxiv_2411_01131/MainTheorems.lean`: Clean and compact interval indicators (`intervalIndicatorClean`, `intervalIndicatorCompact`), ancilla count bound (`piecewiseAncCount_le`), and Theorems 2 & 8 (`piecewise_polynomial_statePrep`).
- `Papers/arxiv_2411_01131/Witnesses.lean`: Formalization Note #3 and #4 witnesses (`prob_decay_linear_normalized`, `ceil_vs_floor_breakpoint`) and intended-domain non-vacuity witnesses (`linear_combination_of_polynomials_nonvacuous`, `piecewise_polynomial_statePrep_nonvacuous`).

## Formalization Notes

During formalization of `arXiv:2411.01131`, five technical points in `main.tex` required clarification or sharp repair; each is accompanied by a compiling Lean 4 theorem proved strictly under standard Lean axioms.

1. **Pure-ancilla convention in the Rattew–Koczor oracle `U_p` (`main.tex:162-176, 544-599`).**
   In `main.tex:162-167`, Definition 2 defines a pure ancilla as returning unconditionally to $|0\rangle^m$ on *every* input state $|0\rangle^m |\psi\rangle^n$, whereas the Rattew–Koczor operator $U_{(p)}^{(S)}$ (`main.tex:544-580`) only restores its $(h+1)$-qubit auxiliary register to $|0\rangle^{h+1}$ conditionally upon post-selecting the leading signal qubit in $|0\rangle$ (the orthogonal $|1\rangle$-branch can leave non-zero amplitude outside $|0\rangle^{h+1}$). The theorem `Papers.arxiv_2411_01131.not_strict_pure_ancilla_U_p` (`RattewBlockEncoding.lean`) gives an explicit $h = 1$ normalized witness where the $(h+1)$-qubit register is not an unconditional Definition 2 pure ancilla. Accordingly, `Defs.lean` introduces `IsPostSelectedBlockEncoding`, capturing exact ancilla restoration in the post-selected $|0\rangle^a$-branch, which suffices for exact QSVT composition (Lemma 1 / Theorem 7) and Theorems 1–3 & 8.

2. **Remark 1 rescaling $P_s(\sqrt{2} x)$ (`main.tex:657-661`).**
   Remark 1 notes that using the $\alpha = \sqrt{2}$ amplitude oracle yields $P_s(x / \sqrt{2})$ and suggests redefining $\tilde{P}_s(x) := P_s(\sqrt{2} x)$ to absorb the $1/\sqrt{2}$ factor. However, a polynomial satisfying $|P_s(x)| < 1$ on $[-1, 1]$ need not satisfy $|P_s(\sqrt{2} x)| < 1$ on $[-1, 1]$, as witnessed by `Papers.arxiv_2411_01131.not_rescaled_poly_bounded` (`QSP.lean`, using $P(x) = \frac{3}{4} x$ at $x = 1$). We formalize both the valid rescaled QSVT result `Papers.arxiv_2411_01131.singularValueTransformation_realPoly_rescaled` (evaluating $P_s(x_k / \sqrt{2})$) and the unrescaled $\alpha = 1$ realization (`singularValueTransformation_realPoly` via Corollary 1 Part (a)).

3. **Post-selection success-probability scaling (`main.tex:238, 258, 439, 721`).**
   Theorems 1–3 and 8 in `main.tex` state a success probability $P = \mathcal{O}(1)$ alongside the coordinate normalization $\sum_k x_k^2 = 1$. In the explicit circuit, the exact post-selection probability is $P = \|\mathrm{unnormFunctionState}(n, a, b, f)\|^2 / (2^n \Lambda^2)$, which we prove as an exact identity in both `linear_combination_of_polynomials` and `piecewise_polynomial_statePrep`. For the linear function $f(x) = x$ on any normalized coordinate grid $\sum_k x_k^2 = 1$, this exact formula simplifies to $1 / (2^n \Lambda^2)$, decaying exponentially in $n$ (`Papers.arxiv_2411_01131.prob_decay_linear_normalized` in `Witnesses.lean`). Achieving $P = \Omega(1)$ requires the stronger function-level condition $\|f\|_{\ell^2}^2 / (2^n \Lambda^2) = \Omega(1)$ (as happens, for instance, for $\Theta(1)$-amplitude functions such as $f(x) \approx c \neq 0$ with $\|f\|_{\ell^2}^2 = \Theta(2^n)$).

4. **Discrete breakpoint index formula (`main.tex:676`).**
   Appendix E (`main.tex:676`) defines the discrete threshold for the breakpoint $K$ by the ceiling formula $K_n = \lceil (K - a) / \Delta x \rceil$ and routes $k \ge K_n$ to the piece $x > K$. When $(K - a) / \Delta x$ is an exact integer (so $K$ coincides with a grid point $x_k$), the ceiling formula assigns $x_k = K$ to the upper piece $x > K$ rather than $x \le K$. The theorem `Papers.arxiv_2411_01131.ceil_vs_floor_breakpoint` (`Witnesses.lean`) witnesses this on $n = 2$, $a = 0$, $b = 3$, $K = 1$ ($\Delta x = 1$, $x_1 = 1 = K$). Using `piecewiseBreakIndex n a b K = ⌊(K - a) / Δx⌋ + 1` (for $K \ge a$) satisfies $k \ge K_n \iff x_k > K$ everywhere (`bitsToNat_ge_piecewiseBreakIndex_iff`), giving exact agreement with the half-open partition $K_{g-1} < x \le K_g$ for all real breakpoints.

5. **Small-$n$ ancilla count and explicit gate-count constants (`main.tex:239-243, 259-262, 434-439, 721-725`).**
   For $n \in \{1, 2\}$, the Rattew–Koczor ancilla count $n + 1$ exceeds $2n - 1$ at $n = 1$, and the Appendix E comparator requires $n - 1$ ancillas. In our formalization, `amplitudeOracle_x` uses an exact direct multiplexer diagonal block-encoding (`directDiagBlockEncCircuit`, $0$ pure ancillas) for $n \le 2$ and the Rattew–Koczor oracle ($n + 1$ ancillas) for $n \ge 3$, while `piecewise_polynomial_statePrep` pairs clean comparators for $n \le 2$ with the compact 1-dirty-ancilla comparator (`compactComparatorCircuit`, reusing an oracle ancilla wire as the dirty ancilla) for $n \ge 3$. This establishes `piecewiseAncCount n ≤ 2 * n - 1` unconditionally for *all* $n \ge 1$, together with exact Theorem 3 gate counts in `linear_combination_of_polynomials` and explicit closed-form $\mathcal{O}((\sum_g Q_g) n^2)$ bounds (`≤ 16400 * (∑ g, Q g) * n ^ 2` single-qubit gates and `≤ 10500 * (∑ g, Q g) * n ^ 2` CNOTs) in `piecewise_polynomial_statePrep`.

## Non-Vacuity Witnesses

Both main state-preparation theorems are instantiated on concrete intended-domain $n = 3$ normalized coordinate grids ($a = 0$, $b = 7 / \sqrt{140}$, $\sum_k x_k^2 = 1$) with non-constant mixed-parity polynomials and strictly positive post-selection probability:

- `Papers.arxiv_2411_01131.linear_combination_of_polynomials_nonvacuous` (`Witnesses.lean`)
- `Papers.arxiv_2411_01131.piecewise_polynomial_statePrep_nonvacuous` (`Witnesses.lean`)

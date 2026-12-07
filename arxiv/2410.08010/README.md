# Securing HHL Quantum Algorithm against Quantum Computer Attacks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, 4-qubit HHL benchmark circuit, Initial Information Attack (IIA) vulnerability analysis, 3-level transmon qutrit attack model (IIA and Higher Energy State Attack / HEA), and 5-qutrit defended HHL circuit from Tan, Kukina, and Szefer (`arXiv:2410.08010`).

## Source & Attribution

- **Title**: *Securing HHL Quantum Algorithm against Quantum Computer Attacks*
- **Author(s)**: Yizhuo Tan, Hrvoje Kukina, Jakub Szefer
- **Copyright**: Copyright © 2024 Yizhuo Tan, Hrvoje Kukina, Jakub Szefer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08010 (`arXiv:2410.08010v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

All formalizable mathematical statements in `arXiv:2410.08010`—general HHL spectral linear algebra (Section 2.1, Eqs. (1)–(4)), the $2 \times 2$ benchmark linear system (Section 5, Eqs. (5)–(6)), exact 4-qubit HHL execution and IIA output distributions/variational distances (Section 7, Table 4), the 3-level transmon qutrit gate/discriminator/reset model (Sections 2.3 and 3), and the 11-part 5-qutrit defended HHL circuit (Section 6, Tables 1–3 and Subsection 6.6)—are proved unconditionally in the ideal quantum/qutrit model under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical noisy simulator shot counts and IBM Brisbane hardware measurements (Sections 4, 7–9, Tables 5–8) are experimental observations outside pure-mathematics formalization scope.

## Module Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2410_08010` and are re-exported from [Papers/arxiv_2410_08010.lean](Papers/arxiv_2410_08010/). Upstream carriers reused directly include `Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `ket`, `pureState`, `unitaryEquiv`, `POVM`, `isDensityMatrix`), `Cslib.Probability.PMF` (`dist` for total variation distance), and `Mathlib` spectral theory (`Matrix.IsHermitian.eigenvectorBasis`, `Matrix.PosDef`, `EuclideanSpace`, `LinearIsometryEquiv`).

| Module | Summary |
| :--- | :--- |
| [LinearAlgebra.lean](Papers/arxiv_2410_08010/LinearAlgebra.lean) | General HHL spectral decomposition, Hermitian dilation, exact QPE/post-selection/uncomputation (Eqs. (1)–(4)), and the $2 \times 2$ benchmark system $A \vec{x} = \vec{b}$ with $1 : 9$ solution ratio (Eqs. (5)–(6)). |
| [HHL4Qubit.lean](Papers/arxiv_2410_08010/HHL4Qubit.lean) | Exact 4-qubit HHL circuit built on `Cslib.Quantum.Circuit`, 2-qubit inverse QFT verification, baseline `1 : 9` distribution, and exact distributions, ratios, and variational distances (`PMF.dist`) for all 5 IIA attack targets (Section 7, Table 4). |
| [QutritModel.lean](Papers/arxiv_2410_08010/QutritModel.lean) | 3-level transmon state space (`Fin 3`), `|2⟩`-invariant 1- and 2-qutrit gate lifting with exact qubit-subspace agreement, 2-outcome readout discriminator POVM (`Cslib.Quantum.POVM`), and CPTP conditional reset channel. |
| [DefenseCore.lean](Papers/arxiv_2410_08010/DefenseCore.lean) | 11-part 5-qutrit defended HHL circuit, exact CPTP/POVM Part 2 (`b`-defense) verification across all 15 rows of Table 2 and all 27 `(a, na, b)` states, exact Part 7 (`ancilla`-defense) verification across all 5 rows of Table 1, probability normalization, and `|2⟩`-wire support invariance. |
| [DefenseCircuit.lean](Papers/arxiv_2410_08010/DefenseCircuit.lean) | Exact `c_clock_defense` distributions for all 7 rows of Table 3 (including non-determinism witnesses on `clock1` attacks), complete 7-bit soundness and completeness across all $3^5 = 243$ initial configurations (Subsection 6.6), cross-register attack disambiguation, and non-vacuity witnesses. |

## Paper-to-Lean Claim Mapping

| Paper Reference (`main.tex`) | Mathematical Claim | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2.1, Eqs. (1)–(3) (`main.tex:129-141`) | Spectral decomposition $A = \sum_i \lambda_i \lvert u_i\rangle\langle u_i\rvert$, eigenbasis expansion of $b$, unique solution $x = A^{-1} b$ | `hermitian_spectral_decomp`, `eigenbasis_expansion`, `spectralSolution`, `mulVec_spectralSolution`, `spectralSolution_unique`, `spectralSolution_eq_inv_mulVec` |
| Section 2.1, Eq. (4) (`main.tex:145-153`) | Hermitian dilation $\begin{bsmallmatrix}0 & A \\ A^* & 0\end{bsmallmatrix}$ preserves invertibility and solves $A x = b$ | `hermitianDilation`, `hermitianDilation_isHermitian`, `hermitianDilation_mulVec_iff`, `hermitianDilation_isUnit_iff` |
| Section 2.1 (`main.tex:122-160`) | Ideal HHL QPE + controlled rotation + ancilla post-selection + clock uncomputation | `qftUnitary`, `exactQPEUnitary`, `ctrlRotUnitary`, `exactHHLPostSelect`, `general_hhl_postselect_and_uncompute` |
| Section 5, Eqs. (5)–(6) (`main.tex:258-277`) | Benchmark $A = \begin{bsmallmatrix}3/4 & 1/4 \\ 1/4 & 3/4\end{bsmallmatrix}$ is positive definite, $A x = b$, and $\lvert x_0\rvert^2 : \lvert x_1\rvert^2 = 1 : 9$ | `benchmarkA_isHermitian`, `benchmarkA_posDef`, `benchmarkA_mulVec_eigenU0`, `benchmarkA_mulVec_eigenU1`, `benchmarkA_mulVec_benchmarkX`, `benchmarkX_ratio_one_to_nine` |
| Section 5 & Fig. 1 (`main.tex:160, 258-281`) | 4-qubit HHL circuit, $U = e^{i \pi A}$, 2-qubit inverse QFT, and exact baseline $1 : 9$ output distribution | `expPiAGate_mulVec_eigenU0`, `expPiAGate_mulVec_eigenU1`, `invQFT2_matrix_eq_star_qft4`, `hhl4_baseline_probs`, `hhl4_baseline_ratio_one_to_nine` |
| Section 7, Table 4 (`main.tex:473-520`) | Exact ideal output ratios and variational distances under IIA on `ancilla` (`1:1`, TVD `1/2`), `b` (`9:1`, TVD `1/2`), `clock0` (`1:1`, TVD `1/2`), `clock1` (`(4-√3):(4+√3)`, TVD `1/4`), and `clock0, clock1` (`(4-√3):(4+√3)`, TVD `1/4`), proving `clock1`/`clock01` have strictly smaller TVD (`1/4 < 1/2`) | `hhl4_iia_ancilla_ratio_and_tvd`, `hhl4_iia_b_ratio_and_tvd`, `hhl4_iia_clock0_ratio_and_tvd`, `hhl4_iia_clock1_ratio_and_tvd`, `hhl4_iia_clock01_ratio_and_tvd`, `hhl4_iia_effectiveness_summary` |
| Sections 2.3 & 3 (`main.tex:174-245`) | 3-level transmon model: qubit gates leave $\lvert 2\rangle$ invariant, readout maps $\lvert 2\rangle \mapsto 1$, conditional `Reset` resets $\lvert 1\rangle \mapsto \lvert 0\rangle$ while leaving $\lvert 2\rangle$ unchanged | `qutritEval1_agrees_qubit`, `qutritEval2_agrees_qubit`, `singleDiscriminatorPOVM_prob_ket`, `wireDiscriminatorPOVM_isProjective`, `resetKraus_complete`, `resetChannel_isDensityMatrix`, `resetChannel_pureState_ket` |
| Section 6.3, Table 1 (`main.tex:303-317, 364-374`) | Part 7 `c_ancilla_defense` outcomes across all 5 rows for arbitrary 5-qutrit states | `part7_table1_noAttack`, `part7_table1_hea_ancilla`, `part7_table1_hea_newAnc`, `part7_table1_hea_both`, `defense_nonvacuity_witness` |
| Section 6.4, Table 2 (`main.tex:319-343, 375-385`) | Part 2 `c_b_defense` CPTP/POVM execution, all 15 rows of Table 2, `c_b_defense = 000 ↔ (a, na, b) = (0, 0, 0)`, and IIA neutralization on `ancilla`/`new_ancilla` while preserving `b` | `part2_quantum_execution_exact`, `part2_table2_all_rows`, `part2_noAttack_iff`, `part2_neutralizes_iia_preserves_b` |
| Section 6.5, Table 3 (`main.tex:345-361, 386-393`) | Exact `c_clock_defense` distributions for all 7 rows of Table 3, non-determinism witnesses on `clock1` attacks, and `P(00) = 0` for all 8 non-zero `(c0, c1)` initializations | `clock_defense_noAttack`, `clock_defense_hea_clock0`, `clock_defense_iia_clock0`, `clock_defense_hea_clock01`, `clock_defense_hea_clock1`, `clock_defense_iia_clock1`, `clock_defense_iia_clock01`, `clock_defense_nondeterministic_witnesses`, `clock_defense_detects_all_nonzero` |
| Section 6.6 (`main.tex:300, 373, 384, 394-397`) | Full 7-bit soundness and completeness across all 243 initial 5-qutrit configurations, `1 : 9` HHL ratio preservation under no attack, and cross-register attack disambiguation | `combined_defense_no_attack`, `combined_defense_detects_all_attacks`, `combined_defense_sound_and_complete`, `disambiguate_noAttack_vs_hea_newAnc`, `disambiguate_hea_vs_iia_ancilla` |

## Formalization Notes

1. **Clock-defense output distribution under mid-circuit ancilla measurement (Table 3 & Subsection 6.5, `main.tex:345-361, 389-390`, `arXiv:2410.08010`)**:
   Subsection 6.5 describes the inverse QPE uncomputation (Parts 8–9) as returning attacked clock qubits deterministically to their initial states, and Table 3 lists a single expected `c_clock_defense` value per row. In the defended circuit of Fig. 5, however, Part 7 performs a mid-circuit projective measurement on `ancilla` and `new_ancilla` after the controlled rotations of Part 6 and before Parts 8–9. When `clock1` is initialized in $\lvert 1\rangle$ or $\lvert 2\rangle$, the post-Part-6 entanglement between `ancilla` and `clock0` causes the mid-circuit projection to break exact cancellation of the `clock0` superposition during inverse QPE. Our formalization proves the exact ideal distributions for all 7 rows of Table 3 and explicitly witnesses the strictly positive secondary outcomes (`Papers.arxiv_2410_08010.clock_defense_nondeterministic_witnesses`):
   - `No attack` (`clock_defense_noAttack`), `HEA on clock0` (`clock_defense_hea_clock0`), `IIA on clock0` (`clock_defense_iia_clock0`), and `HEA on clock0 and clock1` (`clock_defense_hea_clock01`) are deterministic with probability $1$ on `00`, `10`, `10`, and `11`, respectively.
   - `HEA on clock1` (`Papers.arxiv_2410_08010.clock_defense_hea_clock1`): $P(\texttt{01}) = 3/4$ (strict majority, matching Table 3), $P(\texttt{11}) = 1/4 > 0$, and $P(\texttt{00}) = P(\texttt{10}) = 0$.
   - `IIA on clock1` (`Papers.arxiv_2410_08010.clock_defense_iia_clock1`): $P(\texttt{01}) = (2 + \sqrt{3})/4$ (strict majority, matching Table 3), $P(\texttt{11}) = (2 - \sqrt{3})/4 > 0$, and $P(\texttt{00}) = P(\texttt{10}) = 0$.
   - `IIA on clock0 and clock1` (`Papers.arxiv_2410_08010.clock_defense_iia_clock01`): $P(\texttt{11}) = (2 + \sqrt{3})/4$ (strict majority, matching Table 3), $P(\texttt{01}) = (2 - \sqrt{3})/4 > 0$, and $P(\texttt{00}) = P(\texttt{10}) = 0$.
   - Importantly, $P(\texttt{c\_clock\_defense} = \texttt{00}) = 0$ holds across all 8 non-zero clock initializations (`Papers.arxiv_2410_08010.clock_defense_detects_all_nonzero`), so the paper's main security guarantee—100% attack detection and 7-bit soundness and completeness across all $3^5 = 243$ initial 5-qutrit states (`Papers.arxiv_2410_08010.combined_defense_sound_and_complete`)—holds unconditionally.

2. **Minor typographical conventions in compiled text (`main.tex:140, 300, 384`, `arXiv:2410.08010`)**:
   - Eq. (3) (`main.tex:140`) prints `b_j` inside the summation over `i`; the formalization uses the matched eigenbasis coefficient $b_i$ (`Papers.arxiv_2410_08010.spectralSolution`, `mulVec_spectralSolution`).
   - Section 6 overview prose (`main.tex:300`) writes `00` for the 3-bit `b_defense` no-attack value, whereas Table 2 (`main.tex:326`) and Subsection 6.6 (`main.tex:396`) consistently specify `000` (`Papers.arxiv_2410_08010.part2_noAttack_iff`, `combined_defense_no_attack`).
   - Subsection 6.4 prose (`main.tex:384`) prints `10` for the shared `c_b_defense` readout under `HEA on ancilla` and `IIA on ancilla`, whereas Table 2 (`main.tex:329-330`) and the 3-bit Part 2 circuit yield `001` (`Papers.arxiv_2410_08010.part2_table2_all_rows`, `disambiguate_hea_vs_iia_ancilla`).

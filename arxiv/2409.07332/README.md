# Quantum State Preparation via Piecewise QSVT (`arXiv:2409.07332`)

Lean 4 (`v4.36.0`) formalization of Oliver O'Brien and Christoph Sünderhauf, *"Quantum state preparation via piecewise QSVT"* (`arXiv:2409.07332`, *Quantum* 2025).

## Source & Attribution

- **Title**: *Quantum state preparation via piecewise QSVT*
- **Author(s)**: Oliver O'Brien, Christoph Sünderhauf
- **Copyright**: Copyright © 2024 Oliver O'Brien, Christoph Sünderhauf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07332 (`arXiv:2409.07332`); DOI: https://doi.org/10.22331/q-2025-07-03-1786
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All mathematical results — including real Fejér–Riesz spectral factorization, indefinite-parity QSP phase-factor existence, Trefethen's Bernstein-ellipse Chebyshev approximation bound (Eq. 7), piecewise approximations of $x^\alpha$ and $\log x$, B-spline self-convolution, Fourier transform, QPE normalization asymptotics (Lemma 1.1), exponential tail decay (Lemma 1.2), ancilla complexity (Theorem 1), and Algorithm 1 optimality and query bounds — are proved unconditionally under standard Lean axioms with zero `sorry`s. Three small boundary discrepancies in the source text are repaired sharply with compiling counterexamples documented in [Formalization Notes](#formalization-notes).

## Architecture & Module Guide

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (Eq. 1, Conds. 1–3) | Bitstring encoding, `DyadicSegment`, `DyadicPartition`, `PiecewisePoly`, `desiredState`, `uniformSuperposition` on `Cslib.Quantum.Qubits` |
| `BlockEncoding.lean` | §2.1, §4.1, Figs. 1–3, Fns. 1 & 3 | Fig. 3 ripple-carry `Cslib.Quantum.Circuit` (`toffoliCount_computeCarries`), Hermitian involutive `linearBlockEncoding`, `[0, 1)` variant, block-encoding Toffoli costs |
| `FejerRiesz.lean` | §2.2 (background) | Unconditional Real Fejér–Riesz theorem via Cayley lift (`exists_real_fejer_riesz`) |
| `QSP.lean` | §2.2 (Fig. 5) | `rxMatrix`, `qspProduct`, indefinite-parity QSP phase-factor existence (`qsp_exists_phases`) |
| `PiecewiseQSVT.lean` | §2.2–§2.4, §4.2, Eqs. 2–6, Fig. 5 | `piecewiseQSVT`, Eq. (2) block encoding, Eq. (3) uniform application, §4.2 priors, 2D amplitude amplification & Eq. (4), Eqs. (5)–(6) Toffoli & qubit counts |
| `ChebyshevApprox.lean` | §3.1.1 (Eq. 7) | Open Bernstein ellipse `bernsteinEllipse`, `chebyshevTrunc`, unconditional proof of Trefethen Theorems 8.1 & 8.2 (`chebyshevApprox_error_le`) |
| `NearlyAnalytic.lean` | §3.1.1–§3.1.2, Eqs. 8–17, Table 1 (1–2) | Shifted-disk Chebyshev bounds for $x^\alpha$, Taylor bounds for $\log x$, norms, Case-1 counterexamples & sharp repairs, Toffoli scaling |
| `BSplineWindow.lean` | §3.2, Eqs. 18–21, Table 1 (3) | Recursive `bsplineWindow`, exact closed form `bsplineClosedForm`, `bsplinePiecePoly`, Fourier transform (`sinc^m`), Eq. (20) prefactor identity, Toffoli scaling |
| `BSplineQPE.lean` | §3.2 (Thm. 1), Appendix A (Lemmas 1.1–1.2) | `bsplineQPEGrid`, `bsplineQPENorm`, `bsplineQPEState`, `bsplineTailProb`, Gaussian integral, sharp `sinc` bounds, Lemma 1.1 asymptotic, Lemma 1.2 bound & `IsBigO`, Theorem 1 |
| `OptimalAlgorithm.lean` | §3.3, Algorithm 1 | Computable `optimalDyadicPartition`, exact segment-count optimality (no monotonicity assumed), query potential bounds, `n = 1` counterexample & repairs |
| `Papers/arxiv_2409_07332.lean` | Umbrella & witnesses | Public re-export of all 10 modules plus concrete non-degenerate joint-hypothesis witnesses |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2409_07332.*`) |
| :--- | :--- |
| §2 Eq. (1) & Conditions (1)–(3) (lines 140–154) | `DyadicSegment`, `DyadicPartition`, `PiecewisePoly`, `desiredState` |
| §2.1 Fig. 3 ripple-carry adder (lines 345–391) | `computeCarriesCircuit`, `toffoliCount_computeCarries`, `computeCarries_eval_ket` |
| §2.1 Fig. 1 linear block encoding & proof (lines 162–262) | `linearBlockEncoding`, `linearBlockEncoding_isHermitian`, `linearBlockEncoding_mul_self`, `linearBlockEncoding_topLeft_entry` |
| §2.1 & §4.1 Footnotes 1 & 3 `[0, 1)` variant (lines 464, 737) | `linearBlockEncodingZeroOne`, `linearBlockEncodingZeroOne_topLeft_entry` |
| §2.1 & §4.1 block-encoding Toffoli costs (lines 391, 737–741) | `linearBlockEncodingToffoliCost_eq`, `equalSegmentBlockEncodingToffoliCost_eq`, `uniqueSizesBlockEncodingToffoliCost_le` |
| §2.2 Fig. 5 & Eq. (2) piecewise QSVT (lines 463–530) | `piecewiseQSVT`, `qsp_exists_phases`, `exists_piecewiseQSVT_blockEncoding` |
| §2.3 Eq. (3) uniform state preparation (lines 534–537) | `piecewiseQSVT_apply_uniform` |
| §2.3 Eq. (4) amplitude amplification & rescaling (lines 538–544) | `amplitudeAmplification_iterate`, `amplitudeAmplification_steps_bound`, `amplitudeAmplification_rescaled_factor` |
| §2.4 Eqs. (5)–(6) Toffoli & qubit costs (lines 550–560) | `qsvtToffoliCost_bound`, `statePrepToffoliCost_bound`, `statePrepToffoliCost_linear_segments`, `totalQubitCount_eq` |
| §3.1.1 Eq. (7) Trefethen Theorem 8.1/8.2 (lines 585–588) | `bernsteinEllipse`, `mem_bernsteinEllipse_iff_joukowsky`, `chebyshevApprox_error_le` |
| §3.1.1 Eqs. (8)–(10) $x^\alpha$ bounds & norm (lines 589–604) | `rpow_segment_error_le`, `rpowNorm_bounds`, `rpowNorm_gt_one_of_ge_three`, `rpow_piecewise_error_le_of_ge_three` |
| §3.1.2 Eqs. (11)–(17) $\log x$ Taylor bounds & norm (lines 606–640) | `iteratedDeriv_log`, `log_taylor_remainder`, `log_segment_left_error_le`, `log_segment_right_error_le`, `logNorm_bounds`, `log_piecewise_error_le_sharp`, `log_piecewise_error_le_of_ge_seven`, `log_small_segment_exact` |
| §3.2 Eqs. (18)–(21) B-spline window & FT (lines 642–664) | `bsplineWindow`, `bsplineWindow_eq_closedForm`, `bsplineWindow_eq_piecePoly`, `bsplineWindow_fourierIntegral`, `bsplineWindow_fourier_at_dft`, `bsplineEq20_prefactor_eq` |
| Table 1 rows 1–3 Toffoli scaling (lines 695–706) | `nearlyAnalytic_toffoli_cost_bound`, `bspline_toffoli_cost_bound`, `bspline_toffoli_cost_table1` |
| §3.3 Algorithm 1 optimality & queries (lines 709–734) | `optimalDyadicPartition`, `optimalDyadicPartition_good`, `optimalDyadicPartition_optimal`, `algLiteralQueries_le`, `algLiteralQueries_le_N_log_N`, `algSkipSingletonQueries_le` |
| §4.2 Priors (line 742) | `piecewiseQSVT_apply_prior` |
| Appendix A Lemma 1.1 (`lemma:bspline_norm`, lines 784–803) | `bspline_gaussian_integral`, `bsplineQPENorm_sq_ge_one_sixth`, `bsplineQPENorm_asymptotic` |
| Appendix A Lemma 1.2 (`lemma:bspline_prob`, lines 805–828) | `bsplineTailProb_eq_sum_state_norm_sq`, `bsplineTailProb_le`, `bsplineTailProb_isBigO` |
| §3.2 & Appendix A Theorem 1 (`theroem:b_spline`, lines 669–672, 830–838) | `bspline_qpe_ancilla_bound` |

## Formalization Notes

During formalization of `arXiv:2409.07332` (`main.tex`), three minor boundary hypotheses required sharpening; each is accompanied by a compiling counterexample and sharp repair proved under standard Lean axioms:

1. **Normalization bound $1 / \mathcal{N} < 1$ for $x^\alpha$ (`main.tex:593`, Section 3.1.1).**
   The text states that $1 / \mathcal{N} < 1$ holds for $n > 1$ (to deduce Equation (9) from Equation (8)). At $n = 2$ and $\alpha = 9/10 \in (0, 1)$, however, $\mathcal{N}^2 = (1/4)^{9/5} + (1/2)^{9/5} + (3/4)^{9/5} < 1$, so $1 / \mathcal{N} > 1$ (proved in `Papers.arxiv_2409_07332.rpowNorm_lt_one_counterexample`). For all $n \ge 3$ and all $\alpha \in (0, 1)$, `Papers.arxiv_2409_07332.rpowNorm_gt_one_of_ge_three` establishes $\mathcal{N} > 1$, yielding Equation (9) for all $n \ge 3$ in `Papers.arxiv_2409_07332.rpow_piecewise_error_le_of_ge_three` (while Equation (8) holds for all $n \ge 1$ in `Papers.arxiv_2409_07332.rpow_segment_error_le`).

2. **Normalization factor in Equation (16) for $\log x$ (`main.tex:630–633`, Section 3.1.2).**
   From $|\log 2^{-n}| / \mathcal{N} < 1$ one obtains $\mathcal{N} > n \ln 2$, which combined with Equation (15) yields $|\tilde{f} - f_d| \le \frac{1}{n(d+1)\ln 2} 2^{-d-1}$ for all $n \ge 2$ (`Papers.arxiv_2409_07332.log_piecewise_error_le_sharp`). The printed Equation (16) bound $\frac{1}{n(d+1)} 2^{-d-2}$ requires $\mathcal{N} \ge 2n$ and does not hold at $n = 2, d = 0, x = 3/4 \in [1/2, 3/4]$, where $|\log(3/4)/\mathcal{N} - P_0(3/4)/\mathcal{N}| > 1/8$ (`Papers.arxiv_2409_07332.log_piecewise_error_counterexample_n2`). Using Equation (17), $\mathcal{N} \ge 2n$ holds for all $n \ge 7$, and literal Equation (16) is proved verbatim for all $n \ge 7$ in `Papers.arxiv_2409_07332.log_piecewise_error_le_of_ge_seven`.

3. **Query count of Algorithm 1 at $n = 1$ (`main.tex:717`, Section 3.3).**
   The Algorithm 1 caption states that at most $N \log_2 N$ queries to `ErrPolyApprox` are performed. At $n = 1$ ($N = 2$), when the length-2 segment $[0, 2)$ fails the error threshold, the literal `while`-loop executes $3 > 2 = 2 \log_2 2$ queries (`Papers.arxiv_2409_07332.algLiteralQueries_counterexample_n1`). Via a binary-popcount potential function, `Papers.arxiv_2409_07332.algLiteralQueries_le` proves that the literal loop uses at most $2N - 1$ queries for all $n$, hence at most $N \log_2 N$ queries for every $n \ge 2$ (`Papers.arxiv_2409_07332.algLiteralQueries_le_N_log_N`), while skipping redundant singleton queries gives at most $N - 1 \le N \log_2 N$ queries for all $n \ge 0$ (`Papers.arxiv_2409_07332.algSkipSingletonQueries_le`).

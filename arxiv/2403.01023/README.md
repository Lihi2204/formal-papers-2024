# Federated Learning via Lattice Joint Source-Channel Coding (`arXiv:2403.01023v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seyed Mohammad Azimi-Abarghouyi and Lav R. Varshney, *Federated Learning via Lattice Joint Source-Channel Coding*, `arXiv:2403.01023v1` (`isit_arXiv2.tex`).

## Module Map

- [`Papers/arxiv_2403_01023/Defs.lean`](Papers/arxiv_2403_01023/Defs.lean):
  - `FedAvg` local SGD iteration, local model update, ideal equal-weight global update (Eq. (2)), and global model recursion (`Section II-B`).
  - Generator lattice `Λ = G ℤ^s`, Euclidean nearest-point lattice quantizer `Q_Λ`, fundamental Voronoi cell `V`, tie-broken quantizer Voronoi region `Ω(Q_Λ)`, and per-dimension second moment `σ_q^2` (`Section II-C`, Definitions 1–4).
  - Empirical update mean `ϑ_k`, variance `σ_k^2`, standard deviation `σ_k`, normalized update `Δŵ_k`, dithered lattice-quantized update `Δw̄_k`, subtractive quantization error `ε_k`, and power-scaled transmit signal `x_k` (`Section III-A`).
  - Complex-to-real stacked channel and signal representations (Eq. (5)), equalized signal `bᵀ Y`, decoded lattice point, effective decoding noise, `DMSE(a, b)`, optimal equalizer `b_opt`, Layer-2 global model update estimate (Eq. (13)), `QMSE(a, η)`, optimal scaling `η_opt`, and coefficient selection objective (`Section III-B`).
- [`Papers/arxiv_2403_01023/Transmitter.lean`](Papers/arxiv_2403_01023/Transmitter.lean):
  - Telescoping identity for local SGD updates and single-round global increment (Eq. (2)).
  - Lattice subgroup closure, nearest-point optimality, lattice-shift equivariance, central symmetry of `V`, a.e. equivalence of `Ω(Q_Λ)` and `V`, positivity of `σ_q^2`, and quadratic dilation scaling `σ_q^2(ρ G) = ρ^2 σ_q^2(G)` (`Section II-C` & `Section IV`).
  - Exact reconstruction `Δw_k = σ_k Δŵ_k + ϑ_k 1`, zero mean, and unit per-dimension variance of `Δŵ_k` (`Section III-A`).
  - Zamir–Feder subtractive dithering invariance (Crypto Lemma on `Ω(Q_Λ)`), unbiasedness `𝔼[ε_k] = 0`, exact per-dimension second moment `(1 / s) 𝔼[‖ε_k‖^2] = σ_q^2`, exact expectation power decomposition `(1 / s) 𝔼[‖Δw̄_k‖^2] = 1 + 2 σ_q^2 + (2 / s) 𝔼[⟨d_k, ε_k⟩]`, unconditional repair `≤ 1 + 4 σ_q^2` (yielding `(1 / s) 𝔼[‖x_k‖^2] ≤ P` under `√(P / (1 + 4 σ_q^2))`), conditional bound under `𝔼[⟨d_k, ε_k⟩] ≤ 0`, pathwise bound `‖x_k‖^2 / s ≤ P` when `‖Δw̄_k‖^2 / s ≤ 1 + 2 σ_q^2`, and an explicit `s = 2` counterexample showing `(1 / s) 𝔼[‖x_k‖^2] ≤ P` fails in general under the unadjusted scaling `√(P / (1 + 2 σ_q^2))` (`Section III-A`).
- [`Papers/arxiv_2403_01023/Receiver.lean`](Papers/arxiv_2403_01023/Receiver.lean):
  - Complex-to-real multiple-access channel equivalence (Eq. (5)).
  - **Theorem 1** (Eq. (9)) and minimum DMSE (Eqs. (11)–(12)): positive definiteness of `(1 / SNR) I + H Hᵀ`, completing-the-square identity, global optimality and uniqueness of `b_opt = ((1 / SNR) I + H Hᵀ)⁻¹ H a`, and minimum DMSE in subtraction and Woodbury forms `(1 + 2 σ_q^2) aᵀ (I + SNR Hᵀ H)⁻¹ a`.
  - **Remarks 1 & 2**: exact recovery of `aᵀ ΔW̄` when effective decoding noise lies in `Ω(Q_Λ)` and additive propagation of lattice decoding errors.
  - Layer-2 global update error decomposition (Eq. (14)), spatial/statistical unbiasedness, **Theorem 2** (Eq. (16), global optimality and uniqueness of `η_opt = ((1 + σ_q^2) ‖a‖^2) / (aᵀ diag(σ) a)`), minimum QMSE (Eq. (19)), and nonnegativity via Cauchy–Schwarz.
  - Positive definiteness of `(I + SNR Hᵀ H)⁻¹` and strict convexity of the relaxed integer-coefficient selection problem (`Section III-B`).
- [`Papers/arxiv_2403_01023/EndToEnd.lean`](Papers/arxiv_2403_01023/EndToEnd.lean):
  - End-to-end single-round `FedCPU` theorem combining all transmitter, channel, equalization, lattice decoding, and Layer-2 aggregation guarantees, plus specialization to unit integer coefficients (`FedAvg`).
  - Formal verification of Section IV's 2D lattice generator matrix `G_2 = [[0.25, 0], [0.125, 0.25]]`, its determinant `1 / 16`, quadratic scaling under `ρ • G_2`, packing-radius Voronoi protection criterion, and joint non-vacuity witnesses (`K = 30, M = 30, SNR = 10, ρ = 0.5` and end-to-end zero-error decoding).

## Scope

- All definitions, propositions, remarks, and theorems in `arXiv:2403.01023v1` are formalized inside `namespace Papers.arxiv_2403_01023` with zero `sorry`s and verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical MNIST CNN training curves in Section IV (`Fig. 3(a)–(c)`) are numerical experiments rather than mathematical theorems; the analytical model, lattice generator `G_2`, scaling `ρ G_2`, and parameter regime (`K = 30, M = 30, SNR = 10`) underlying Section IV are formalized in `EndToEnd.lean`.

## Formalization Notes

- **Per-dimension normalization in Section III-A Steps 3–4 (`isit_arXiv2.tex:265, 271-273`)**: Definition 4 (`isit_arXiv2.tex:239`) defines `σ_q^2` as the per-dimension second moment `(∫_V ‖x‖^2 dx) / (s ∫_V dx)`, and Step 1 defines `Δŵ_k` with per-dimension variance `‖Δŵ_k‖^2 / s = 1`. In Steps 3–4 (`isit_arXiv2.tex:265, 271-273`), the manuscript omits the factor `1 / s` when writing `𝔼{‖ε_k‖^2} = σ_q^2` and `𝔼{‖x_k‖^2} ≤ ... = P`; normalizing per dimension gives `(1 / s) 𝔼[‖ε_k‖^2] = σ_q^2` (`Papers.arxiv_2403_01023.perDimMeanSq_quantizationError_eq`).
- **Average transmit power bound in Section III-A Step 4 (`isit_arXiv2.tex:271-273`)**: Expanding `Δw̄_k = Δŵ_k + d_k + ε_k` and taking expectation over uniform `d_k ∈ Ω(Q_Λ)` eliminates `⟨Δŵ_k, d_k⟩` and `⟨Δŵ_k, ε_k⟩` (by symmetry of `V` and the Zamir–Feder Crypto Lemma), yielding the exact identity `(1 / s) 𝔼[‖Δw̄_k‖^2] = 1 + 2 σ_q^2 + (2 / s) 𝔼[⟨d_k, ε_k⟩]` (`Papers.arxiv_2403_01023.perDimMeanSq_quantizedUpdate_eq`). The manuscript's unconditioned inequality `(1 / s) 𝔼[‖Δw̄_k‖^2] ≤ 1 + 2 σ_q^2` (and hence `(1 / s) 𝔼[‖x_k‖^2] ≤ P` for `x_k = √(P / (1 + 2 σ_q^2)) Δw̄_k`) omits the cross-term `(2 / s) 𝔼[⟨d_k, ε_k⟩]`, which can be strictly positive: `Papers.arxiv_2403_01023.exists_counterexample_perDimMeanSq_transmitSignal_gt` proves for `s = 2`, `G = 2 I_2` (`σ_q^2 = 1 / 3`), and `Δw = (1, -1)` that `(1 / 2) 𝔼[‖Δw̄‖^2] = 2 > 5 / 3 = 1 + 2 σ_q^2` and `(1 / 2) 𝔼[‖x‖^2] = (6 / 5) P > P` for all `P > 0`. Unconditionally, `‖d_k + ε_k‖^2 ≤ 2 ‖d_k‖^2 + 2 ‖ε_k‖^2` yields `(1 / s) 𝔼[‖Δw̄_k‖^2] ≤ 1 + 4 σ_q^2` (`Papers.arxiv_2403_01023.perDimMeanSq_quantizedUpdate_le`), so the repaired scaling `√(P / (1 + 4 σ_q^2)) Δw̄_k` achieves `(1 / s) 𝔼[‖x_k‖^2] ≤ P` unconditionally (`Papers.arxiv_2403_01023.perDimMeanSq_transmitSignal_repaired_le`), while the unadjusted scaling satisfies `≤ P` under `𝔼[⟨d_k, ε_k⟩] ≤ 0` (`Papers.arxiv_2403_01023.perDimMeanSq_transmitSignal_le_of_inner_nonpos`) or pathwise when `‖Δw̄_k‖^2 / s ≤ 1 + 2 σ_q^2` (`Papers.arxiv_2403_01023.transmitSignal_perDimPower_le`).
- **Closed-form MSE objectives (`Defs.lean:398-408, 444-453`)**: `dmse` and `qmse` are defined directly via the closed-form quadratic RHS expressions of Eqs. (8) and (15) (`isit_arXiv2.tex:332-336, 400-406`), on which Theorems 1 and 2 (`isit_arXiv2.tex:337-365, 433-460`) operate.

## Source & Attribution

- **Title**: Federated Learning via Lattice Joint Source-Channel Coding
- **Authors**: Seyed Mohammad Azimi-Abarghouyi, Lav R. Varshney
- **Source**: `arXiv:2403.01023v1` (<https://arxiv.org/abs/2403.01023>), compiled from `isit_arXiv2.tex`
- **License**: Public domain dedication under CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties (see CC0 1.0 §4).
- **Adaptation Notice**: AI-generated Lean 4 formalization and documentation adapted from the preprint above; no endorsement by the original authors is implied.

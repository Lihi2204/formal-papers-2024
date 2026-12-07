# Classical Certification of Quantum Gates under the Dimension Assumption

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Nöller, Nikolai Miklin, Martin Kliesch, and Mariami Gachechiladze, *Classical certification of quantum gates under the dimension assumption* (`arXiv:2401.17006`, Quantum **9**, 1825 (2025)), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Classical certification of quantum gates under the dimension assumption*
- **Author(s)**: Jan Nöller, Nikolai Miklin, Martin Kliesch, Mariami Gachechiladze
- **Copyright**: Copyright © 2024 Jan Nöller, Nikolai Miklin, Martin Kliesch, Mariami Gachechiladze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17006 (`arXiv:2401.17006`); DOI: https://doi.org/10.22331/q-2025-08-08-1825
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, protocol specifications, theorems, corollaries, and supporting lemmas in `main.tex` (`arXiv:2401.17006`), under standard Lean axioms:

- **Section 2 (`sec:protocol`)**: Protocol 1 (single-round passing probability and $N$-repetition acceptance probability for independent, possibly non-identical rounds), quantum models (Definition 1), and correct implementation up to unitary gauge and optional entrywise complex conjugation (Definition 2), together with Choi–Jamiołkowski states and qubit average gate fidelity.
- **Section 3.1 & Appendix A (`th:selftest_S`, `cor:sample_S`, `app:th_selftest_S`)**: Linear-scaling $O(\varepsilon)$ robust self-testing of the single-qubit model $(|+\rangle\langle+|, (S, S^\dagger), (|+\rangle\langle+|, |-\rangle\langle-|))$ under uniform sampling over the five gate sequences $\{\epsilon, ss, ss^{-1}, s^{-1}s, s^{-1}s^{-1}\}$ (Theorem 3, proved with explicit linear constant $C = 750$, plus exact $\varepsilon = 0$ specialization), completeness with acceptance probability $1$, and $O(\varepsilon^{-1})\ln(\delta^{-1})$ sample complexity for $N$ independent repetitions at confidence level $1 - \delta$ (Corollary 4, both non-i.i.d. and i.i.d.).
- **Section 3.3 (`th:universal`)**: Ideal self-testing of the universal single-qubit gate set $\{S, S^\dagger, H, \sqrt{S}\}$ (with $\sqrt{S} \in \{T, ZT\}$) from the twelve deterministic sequences $\mathcal{X}_{\mathrm{uni}}$ under any strictly positive sampling distribution $\mu$ (Theorem 5), its direct link to Definition 2 (`ImplementsCorrectly`), and exact completeness for both $T$ and $ZT$ targets.
- **Appendix B (`app:lemmata`)**: Supporting Lemmas 6 (Horn block-PSD inequality on arbitrary finite index types without invertibility), 7 (double-channel purity for qubit channels), and 8 (unitarity of a qubit channel mapping an ONB to an ONB and an intermediate pure state to a pure state).
- **Non-mathematical empirical section**: Section 3.2 (`main.tex:478-504`, Figure 3) reports numerical Monte Carlo simulations estimating the empirical linear constant ($\approx 5$) across random noisy models and contains no formal mathematical theorems.

## Module Structure

All declarations live in `namespace Papers.arxiv_2401_17006` and are re-exported by [`Papers/arxiv_2401_17006.lean`](Papers/arxiv_2401_17006/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2401_17006/Defs.lean) | CPTP `QuantumChannel`, Choi–Jamiołkowski state & Hilbert–Schmidt adjoint, `avgGateFidelity`, `QuantumModel` (Def. 1), Protocol 1 probabilities, `UnitaryTargetModel` & `ImplementsCorrectly` (Def. 2), single-qubit gates/states/POVMs and protocol instances. |
| [`Lemmas.lean`](Papers/arxiv_2401_17006/Lemmas.lean) | Rank-1 `ketBra` calculus, qubit spectral decomposition & operator norm, Lemma 6 (`horn_block_posSemidef_ineq`), Lemma 7 (`double_channel_purity`), and Lemma 8 (`unitarity_of_maps_onb_and_pure`). |
| [`ChoiBounds.lean`](Papers/arxiv_2401_17006/ChoiBounds.lean) | Phase alignment (`exists_aligned_onbs`), product-basis Choi matrix elements, Horn block bound (`horn_b2_add_b3_bound`), completing-the-square real-algebra core (`algebraic_choi_overlap_bound`), and the gauge unitary `U = |ψ⟩⟨+| - i|ψ⊥⟩⟨-|` (`gaugeUnitary`). |
| [`SGateSelfTest.lean`](Papers/arxiv_2401_17006/SGateSelfTest.lean) | Single-channel fidelity core, Theorem 3 (`selftest_S_gate_explicit`, `selftest_S_gate`, `selftest_S_gate_ideal`), completeness (`sGateTargetModel_passProb_eq_one`), and Corollary 4 (`IsEpsCloseToSGateTarget`, `sample_complexity_S_gate`, `sample_complexity_S_gate_iid`). |
| [`UniversalSelfTest.lean`](Papers/arxiv_2401_17006/UniversalSelfTest.lean) | Hadamard phase equation, Theorem 5 (`selftest_universal_gate_set`), Definition 2 equivalence (`selftest_universal_gate_set_implementsCorrectly`), `ImplementsCorrectly` statistical invariance, and completeness (`univTargetModel_passProb_eq_one`, `univTargetModelZT_passProb_eq_one`). |
| [`Witnesses.lean`](Papers/arxiv_2401_17006/Witnesses.lean) | Concrete non-degenerate joint-hypothesis witnesses for Theorem 3 (noisy $\varepsilon = 1/100$), Corollary 4 (rejected identity-gate model with $\neg\mathrm{IsEpsCloseToSGateTarget}$), Theorem 5 (twisted $U = H$, `conj = true`, $ZT$ model), and Lemmas 6–8. |

## Paper-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2401_17006.*`) |
| :--- | :--- |
| Protocol 1 (`protocol`, L310–323) | `QuantumModel.singleRoundPassProb`, `protocolAcceptProb` |
| Definition 1 (`def:q_model`, L330–332) | `QuantumModel` |
| Definition 2 (`def:correct_model`, L337–346) | `UnitaryTargetModel`, `ImplementsCorrectly`, `ImplementsCorrectly.outcomeProb_eq` |
| Eqs. (2)–(3) (Choi state & $\mathrm{F}_{\mathrm{avg}}$, L352–358) | `QuantumChannel.choiState`, `QuantumChannel.avgGateFidelity`, `QuantumChannel.avgGateFidelity_qubit` |
| Target model & sequences Eqs. (4)–(6) (L376–394) | `sGateTargetModel`, `sGateSequences`, `sGateOutcome`, `sGateUniformDist`, `sGateSingleRoundPassProb` |
| Theorem 3 (`th:selftest_S` / `app:eq:th_selftest_S`, L401–413, L650–662) | `selftest_S_gate`, `selftest_S_gate_explicit`, `selftest_S_gate_ideal` |
| Corollary 4 (`cor:sample_S`, L444–467) | `IsEpsCloseToSGateTarget`, `sGateTargetModel_passProb_eq_one`, `sample_complexity_S_gate`, `sample_complexity_S_gate_iid` |
| Universal sequences Eqs. (10)–(11) (L514–531) | `univTargetModel`, `univTargetModelZT`, `univGateSequences`, `univGateOutcome` |
| Theorem 5 (`th:universal`, L534–555) | `selftest_universal_gate_set`, `selftest_universal_gate_set_implementsCorrectly`, `univTargetModel_passProb_eq_one`, `univTargetModelZT_passProb_eq_one` |
| Lemma 6 (`app:lemma_Horn`, L922–940) | `horn_block_posSemidef_ineq` |
| Lemma 7 (`lemma:double_channel_purity`, L945–954) | `double_channel_purity` |
| Lemma 8 (`app:lemma_unitarity`, L956–976) | `unitarity_of_maps_onb_and_pure` |

## Upstream Libraries Reused

This formalization directly reuses canonical quantum information and matrix analysis carriers from `Mathlib` and `CslibFrontier` (on qubit index type `Bool`, with `false = |0⟩` and `true = |1⟩`):

- `CslibFrontier.Foundations.Quantum`: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.densityConj`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.densityProb`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.Gate.hadamardMatrix`.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix`: `Matrix.PosSemidef.trace_mul_nonneg`, `Matrix.PosSemidef.diag_nonneg`.
- `Mathlib`: `Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `Matrix.toEuclideanCLM` (spectral norm `‖·‖_∞`), `EuclideanSpace`, and real/complex analysis (`Real.log`, `Real.exp`, `Real.sqrt`, `Complex.exp`).

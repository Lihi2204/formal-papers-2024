# Exponential Quantum One-Wayness and EFI Pairs (`arXiv:2404.13699`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giulio Malavolta, Tomoyuki Morimae, Michael Walter, and Takashi Yamakawa, *"Exponential Quantum One-Wayness and EFI Pairs"* (`arXiv:2404.13699`). All definitions, theorems, lemmas, and corollaries from the paper—including full unconditional proofs of Aaronson's shadow tomography theorem (via Golden–Thompson, Matrix Multiplicative Weights, and the Quantum OR Lemma), Yan / Hhan–Morimae–Yamakawa flavor conversion, and the Morimae–Yamakawa EFI-to-SV-SI-OWSG reduction—are formalized in `namespace Papers.arxiv_2404_13699` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Exponential Quantum One-Wayness and EFI Pairs*
- **Author(s)**: Giulio Malavolta, Tomoyuki Morimae, Michael Walter, Takashi Yamakawa
- **Copyright**: Copyright © 2024 Giulio Malavolta, Tomoyuki Morimae, Michael Walter, Takashi Yamakawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13699 (`arXiv:2404.13699v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Coverage

All declarations reside in `namespace Papers.arxiv_2404_13699` and are re-exported by `Papers.arxiv_2404_13699`.

| Paper item (`main.tex` line) | Lean declaration | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:1100`): Pairwise-Independent Hash Family | `PairwiseIndependentHashFamily` (aliasing `Cslib.Probability.IsPairwiseIndependentHash`) | `Defs.lean` |
| Definition 2 (`main.tex:1112`): Shadow Tomography Problem | `ShadowTomographyProtocol`, `ShadowTomographySolvable` | `Defs.lean` |
| Theorem 1 / `lem:ST` (`main.tex:1123`): Aaronson's Shadow Tomography | `shadow_tomography` | `ShadowTomography.lean` |
| Definition 3 (`main.tex:1136`): EFI Pair | `EFIPair` | `Defs.lean` |
| Definition 4 / `def:canonical_com` (`main.tex:1156`): Canonical Quantum Bit Commitments | `CanonicalBitCommitment`, `IsCompHidingEps`, `IsCompHiding`, `IsStatHidingEps`, `IsStatHiding`, `IsCompBindingEps`, `IsCompBinding`, `IsStatBindingEps`, `IsStatBinding` | `Defs.lean` |
| Equation `eq:stat hiding via TD` (`main.tex:1184`): Trace-distance characterization of statistical hiding | `CanonicalBitCommitment.isStatHidingEps_iff_traceDistance` | `Defs.lean` |
| Lemma 1 / `lem:com_to_EFI` (`main.tex:1190`): EFI pairs ↔ comp-hiding, stat-`(1 - 1/poly)`-binding commitments | `exists_efiPair_iff_exists_compHiding_statBinding` | `CommitmentsEFI.lean` |
| Lemma 2 / `lem:flavor_conversion` (`main.tex:1198`): Flavor conversion (`ε`-hiding → `√ε`-binding) | `flavor_conversion` | `CommitmentsEFI.lean` |
| Corollary 1 / `cor:com_to_EFI` (`main.tex:1204`): Stat-`(1 - 1/poly)`-hiding, comp-binding commitments → EFI pairs | `exists_efiPair_of_statHiding_compBinding` | `CommitmentsEFI.lean` |
| Definition 5 (`main.tex:1216`): One-Way State Generator (OWSG) | `OWSG`, `OWSG.toIVOWSG` | `Defs.lean` |
| Definition 6 (`main.tex:1243`): Inefficiently-Verifiable OWSG (IV-OWSG) | `IVOWSG` | `Defs.lean` |
| Definition 7 (`main.tex:1250`): Exponential Security of (IV-)OWSGs | `IVOWSG.ExpSecure`, `OWSG.ExpSecure` | `Defs.lean` |
| Definition 8 (`main.tex:1266`): SV-SI-OWSG | `SVSIOWSG` | `Defs.lean` |
| Lemma 3 / `lem:efi-to-sv-si-owsg` (`main.tex:1290`): EFI pairs → SV-SI-OWSGs | `exists_svsiOWSG_of_efiPair` | `EFIToIVOWSG.lean` |
| Theorem 2 / `thm1` (`main.tex:1296`): EFI pairs → IV-OWSGs | `exists_ivOWSG_of_efiPair` | `EFIToIVOWSG.lean` |
| Lemma 4 / `lem:1` (`main.tex:1340`): Good-key cardinality bound (`1 ≤ |G_k| ≤ 2^r`) | `IVOWSG.goodKeys`, `goodKeys_card_bound` (see Formalization Notes) | `GoodKeys.lean` |
| Theorem 3 / `thm:EFI_from_IV-OWSG` (`main.tex:1396`): `δ`-exponentially-secure IV-OWSGs (`δ(λ) ≥ (0.5 + D)λ`) → EFI pairs | `exists_efiPair_of_expSecure_ivOWSG` | `IVOWSGToEFI.lean` |

## Module Architecture

- `QuantumGates.lean` — Explicit universal Clifford+T gate-code representation (`QGateCode`), multi-tape polynomial-time encoding (`encQGateCode`), controlled/Toffoli/wire-remapping semantics, and matrix-unitary evaluation built on `CslibFrontier.Computability.Circuit.Quantum.*` and `CslibFrontier.Computability.Machines.Turing.MultiTape.*`.
- `QuantumGadgets.lean` — Reusable polynomial-time circuit gadgets (`hadamardLayer`, `copyLayer`, `swapLayer`, `affineHashCircuit`, `cnotControlNot`), exact ket evaluation, and well-formedness lemmas.
- `GoldenThompson.lean` — Unconditional proof of the Golden–Thompson inequality via Lie–Trotter product formula and the Peierls–Bogoliubov / Klein inequality, plus the Matrix Multiplicative Weights Update (MMWU) mistake bound (`mmwu_mistake_bound`) on `TauCeti.Analysis.Matrix.FunctionalCalculus` and `CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy*`.
- `QuantumModel.lean` — Uniform QPT circuits (`UniformQPTCircuit`), non-uniform QPT adversaries with quantum advice (`NonUniformQPTAdversary`, `NonUniformQPTDistinguisher`, `NonUniformQPTKeyAdversary`, `NonUniformQPTBindingAdversary`), partial trace, tensor power density matrices, Naimark/Uhlmann binding norm (`bindingNorm`), and Fuchs–van de Graaf / Helstrom characterizations built on `CslibFrontier.Foundations.Quantum.*`.
- `Defs.lean` — Definitions 1–8, `isStatHidingEps_iff_traceDistance`, `isStatBindingEps_iff_rootFidelity`, and non-degenerate domain witnesses (`witness_pairwiseIndependentHashFamily`, `witness_canonicalBitCommitment_statHiding`).
- `QuantumOR.lean` — Gentle measurement lemma and the Harrow–Lin–Montanaro Quantum OR Lemma with median-of-samples amplification.
- `ShadowTomography.lean` — Unconditional proof of Aaronson's Shadow Tomography Theorem (`shadow_tomography`) combining `mmwu_mistake_bound` and dyadic binary search over amplified Quantum OR tests.
- `CommitmentsEFI.lean` — Proof of Lemma 1 (`exists_efiPair_iff_exists_compHiding_statBinding`), Lemma 2 (`flavor_conversion` via the canonical dual commitment construction), and Corollary 1 (`exists_efiPair_of_statHiding_compBinding`).
- `SVSIConstruction.lean` — Construction of the candidate SV-SI-OWSG from an EFI pair via parallel repetition and Helstrom-POVM statistical invertibility.
- `SlotDistinguisher.lean` — Single-slot hybrid distinguisher circuit and exact acceptance-probability analysis for reducing SV-SI-OWSG inversion to EFI distinguishing.
- `EFIToIVOWSG.lean` — Non-uniform hybrid reduction completing Lemma 3 (`exists_svsiOWSG_of_efiPair`) and Theorem 2 (`exists_ivOWSG_of_efiPair`).
- `GoodKeys.lean` — Proof of Lemma 4 (`goodKeys_card_bound`), sharpness counterexample (`goodKeys_card_bound_false_of_p_eq_one`), polynomial-time constant division, and flat-seed pairwise-independent affine hashing (`flatAffineHash`, `flatAffineHash_unique_prob_ge`) wrapping `Cslib.BitString.LinearHash.affineHash`.
- `IVOWSGCommit.lean` — Explicit uniform QPT circuit (`ivCommit`) preparing the canonical bit commitment states `|ψ_0⟩` and `|ψ_1⟩` from an IV-OWSG and an affine hash family, with exact amplitude characterization (`ivCommit_commitPure_apply`).
- `IVOWSGBindAdversary.lean` — Key-recovery reduction adversary (`bindToKeyAdversary`) and exact output-probability analysis (`bindToKeyAdversary_outputProb`) reducing commitment binding to IV-OWSG key recovery.
- `IVOWSGBinding.lean` — Reduction proving computational binding (`ivCommit_isCompBinding`) from `δ`-exponential security of the underlying IV-OWSG.
- `IVOWSGToEFI.lean` — Shadow-tomography + Naimark-dilation statistical hiding proof (`ivCommit_isStatHiding`) and assembly of Theorem 3 (`exists_efiPair_of_expSecure_ivOWSG`).

## Formalization Notes

- **Sharp threshold assumption in Lemma 4 (`lem:1`, `main.tex:1340`, `arXiv:2404.13699`)**: Lemma 4 states the cardinality bound `Pr[1 ≤ |G_k| ≤ 2^{r(λ)}] ≥ 1 - negl(λ)` for "an arbitrary polynomial `p = p(λ)`", using `1 - 1 / p(λ)` as a positive lower bound when rearranging the trivial-attack inequality (`main.tex:1384–1391`). For the constant polynomial `p(λ) = 1`, the threshold `1 - 1 / p(λ) = 0` is satisfied by every key `k' ∈ {0, 1}^λ`, so `G_k = {0, 1}^λ` has cardinality `2^λ` and `Pr[1 ≤ |G_k| ≤ 2^{r(λ)}] = 0` whenever `r(λ) < λ` eventually. We verify this formally via `Papers.arxiv_2404_13699.goodKeys_card_bound_false_of_p_eq_one` (under standard Lean axioms) and state the sharp theorem `Papers.arxiv_2404_13699.goodKeys_card_bound` with the explicit hypothesis `∀ᶠ n in atTop, 2 ≤ p n`, which is satisfied at `p ≡ 2` in the proof of Theorem 3 (`main.tex:1550`).

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2404_13699
lake exe axioms --module Papers.arxiv_2404_13699
lake exe runLinter --no-build
```

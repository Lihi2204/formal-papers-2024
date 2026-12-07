# Pseudo-Random Generators Using Linear Feedback Shift Registers with Output Extraction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions and exact analytical properties in Holger Nobach, *Pseudo-random generators using linear feedback shift registers with output extraction* (`arXiv:2404.12011`).

## Source & Attribution

- **Title**: *Pseudo-random generators using linear feedback shift registers with output extraction*
- **Author(s)**: Holger Nobach
- **Copyright**: Copyright © 2024 Holger Nobach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12011 (`arXiv:2404.12011v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical construction and exact analytical claim in the source paper `main.tex` (Sections 1–8, Figures 1–6, and Tables 1–5) is formalized in `namespace Papers.arxiv_2404_12011` and proved unconditionally under standard Lean axioms with zero `sorry` and zero `native_decide`.

Empirical numerical measurements reported in Section 7 — specifically the FIPS 140-1 statistical test outputs in Table 6 (`tab:tests_tests`, evaluated on an unspecified initial seed) and the empirical simulation plots in Figures 7–13 (whose external plot graphics are not included in the source) — are computational observations outside the scope of mathematical proof. The exact mathematical properties underlying Section 7 (full-period Table 5 counts and efficiencies, zero/one balance, circular autocorrelation periodicity/symmetry/normalization, discrete Parseval spectral power split, and exact exponential LFSR waiting-time / run-length counts up to maximum length $n$) are all proved formally.

## Upstream Reuse

The formalization directly builds on and bridges to canonical upstream carriers and theorems:

- **`CslibFrontier.Foundations.Data.BitString.Basic`** (`Cslib.BitString`): binary state registers `Fin n → Bool` and XOR inner products (`CslibFrontier.Foundations.Data.BitString.List.Dot`).
- **`CslibFrontier.Crypto.Primitives.PRG.LFSR`** (`Cslib.Crypto.PRG.LFSR.{step, output, generator, predictor, predictionExperiment_predictor, advantage_predictionTest_predictor}`): proved identical to `sLFSRStep` via `Papers.arxiv_2404_12011.ofFn_sLFSRStep` and used to derive exact next-bit predictability (`sLFSR_nextBit_predictable`).
- **`PaperLib.InformationTheory.Coding.BerlekampMassey.Basic`** (`InformationTheory.{IsLFSRGenerator, berlekampMasseyRun, eq_connPoly_of_isLFSRGenerator_of_two_mul_le}`): bridged via `sLFSRStream_isLFSRGenerator` to prove exact $2n$-bit Berlekamp–Massey connection-polynomial recovery (`sLFSR_berlekampMassey_recovery`).
- **`CslibFrontier.Probability.DDGTree.Biased`** (`Cslib.Probability.DDGTree.vonNeumann`, `vonNeumann_generatesWith_coin`, `expectedFlipsWith_coin_vonNeumann`): bridged in `vonNeumann_biased_coin_unbiased` for unbiasedness and expected flip count $1/(p(1-p))$ (equal to $4$ at $p = 1/2$, efficiency $1/4$) on arbitrary biased coins $p \in (0, 1)$.

## Module Overview

- `Papers/arxiv_2404_12011/Defs.lean`: Fibonacci `sLFSR` and `eLFSR` dynamics, characteristic polynomials, `IsPrimitiveTaps`, `IsMaximalLFSR`, `sLFSR16Taps`, literal-`NAND` transition `eLFSRNandStep`, translation tables for the von Neumann, three-bit, run (triplet and run-length), and four-bit extractors, cyclic run decompositions (`BitRun`, `IsCyclicRunDecomp`), circular autocorrelation, and discrete Fourier power spectra.
- `Papers/arxiv_2404_12011/LFSR.lean`: bridges to `Cslib.Crypto.PRG.LFSR` and Berlekamp–Massey recovery, primitivity-to-maximality proof via `AdjoinRoot.powerBasis'`, `sLFSR`/`eLFSR` $k$-tuple distributions, extended-LFSR all-zero splice theorem (period $2^n$), coprimality laws ($\gcd(2^n-1, 2) = 1$, $\gcd(2^n-1, 3) = 1 \iff 2 \nmid n$, $\gcd(2^n, 3) = 1$, $\gcd(2^n-1, 4) = 1$), and literal-`NAND` vs. Fig. 3 `NOR` analysis.
- `Papers/arxiv_2404_12011/LFSR16.lean`: kernel-verified (zero `native_decide`) primitivity and full-period proofs for Fig. 1's 16-bit LFSR ($X^{16} + X^5 + X^3 + X^2 + 1$, period $65535$) and Fig. 3's `eLFSR16` (period $65536$).
- `Papers/arxiv_2404_12011/VonNeumannAndThreeBit.lean`: master stride-$d$ counting lemmas, biased-coin von Neumann bridge, bit-recycling alternation theorem (`vonNeumannSliding_alternates`), and exact general-$n$ periods, valid/zero/one counts, efficiencies, and asymptotic limits for `sLFSR-vNe` ($1/4$), `eLFSR-3be` ($5/12$), and `sLFSR-4be` ($17/32$).
- `Papers/arxiv_2404_12011/RunExtractor.lean`: exact equivalence of the three-bit and run-length interpretations (`runTriplet_eq_runLength_cyclic`), exact equality of `sLFSR-Re` and `eLFSR-Re` valid output streams for $n \ge 3$ (`sLFSR_run_validBits_eq_eLFSR_run_validBits`) with $n = 2$ sharpness witness (`sLFSR2_run_ne_eLFSR2_run`), general-$n$ counts and efficiencies ($1/2$), and exact LFSR exponential run-length / waiting-time distribution up to maximum run length $n$.
- `Papers/arxiv_2404_12011/Characterization.lean`: circular autocorrelation periodicity/symmetry/lag-zero normalization, discrete Parseval identity and balanced power-spectrum split (DC $1/4$, non-zero total $1/4$), end-to-end extractor balance and spectral theorem, complete 15-entry Table 5 (`tab:basic_stats`) theorem (`table5_basic_stats`), maximum 16-bit run length (`sLFSR16_max_run_length_16`), and unconditional non-degenerate inhabitation witnesses (`main_theorems_nonvacuity`).
- `Papers/arxiv_2404_12011.lean`: top-level re-export umbrella.

## Correspondence with Source Paper (`arXiv:2404.12011`)

All line references refer to the arXiv source file `main.tex`.

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2404_12011` |
| :--- | :--- |
| §1 LFSR predictability & $2n$-bit Berlekamp–Massey recovery (`L43–45`) | `sLFSR_nextBit_predictable`, `sLFSR_berlekampMassey_recovery` |
| §1 Von Neumann unbiasedness on biased inputs (`L53–56`) | `vonNeumann_biased_coin_unbiased` |
| §2 Fig. 1 `sLFSR16` primitive polynomial & period $2^n - 1$ (`L108–175`) | `sLFSRStep`, `charPoly`, `IsPrimitiveTaps.isMaximalLFSR`, `sLFSR16Taps_isPrimitive`, `sLFSR16Taps_isMaximal` |
| §2 / §7 Maximal LFSR $k$-tuple & $n$-bit pattern balance (`L174, L622`) | `IsMaximalLFSR.count_kTuple_ne_zero`, `IsMaximalLFSR.count_kTuple_zero`, `IsMaximalLFSR.eLFSR_count_kTuple` |
| §3 Fig. 2 & Tab. 1 von Neumann extractor (`L182–233`) | `vonNeumannStep`, `vonNeumannStep_table`, `vonNeumannOutput`, `vonNeumannValidList` |
| §3 / §5 Bit-recycling alternation (`L215–216, L440–447`) | `vonNeumannSliding_alternates` |
| §3–4 Period-vs-chunk coprimality laws (`L218–219, L327–340, L762`) | `coprime_two_pow_sub_one_two`, `coprime_two_pow_sub_one_three_iff`, `coprime_two_pow_three`, `coprime_two_pow_sub_one_four` |
| §4 Fig. 3 Extended LFSR (`eLFSR`) all-zero splice & period $2^n$ (`L239–340`) | `prefixNor`, `eLFSRStep`, `IsMaximalLFSR.eLFSR_full_cycle`, `eLFSR16_full_cycle` |
| §5 Fig. 4 & Tab. 2 Three-bit extractor (`L346–396`) | `threeBitStep`, `threeBitStep_table_counts`, `threeBitStep_twoBit_covers_all`, `IsMaximalLFSR.eLFSR_threeBit_periodic`, `IsMaximalLFSR.eLFSR_threeBit_counts`, `IsMaximalLFSR.eLFSR_threeBit_efficiency` |
| §6 Figs. 5–6 & Tabs. 3–4 Run extractor equivalence (`L402–515`) | `runTripletStep_table`, `runLengthBit_table`, `runTriplet_eq_runLength_cyclic` |
| §6 `sLFSR-Re` vs `eLFSR-Re` stream equality & efficiencies (`L456–459`) | `IsMaximalLFSR.sLFSR_run_validBits_eq_eLFSR_run_validBits`, `sLFSR2_run_ne_eLFSR2_run`, `IsMaximalLFSR.sLFSR_run_counts`, `IsMaximalLFSR.eLFSR_run_counts`, `IsMaximalLFSR.sLFSR_run_efficiency`, `IsMaximalLFSR.eLFSR_run_efficiency`, `tendsto_run_efficiency` |
| §7 Table 5 (`tab:basic_stats`) & asymptotic efficiencies (`L542–565`) | `table5_basic_stats`, `IsMaximalLFSR.sLFSR_vonNeumann_counts`, `IsMaximalLFSR.sLFSR_vonNeumann_efficiency`, `tendsto_vonNeumann_efficiency` |
| §7 Circular autocorrelation properties (`L663–666`) | `circularAutocorr_periodic`, `circularAutocorr_symm`, `circularAutocorr_zero_of_balanced` |
| §7 Discrete Parseval identity & power-spectrum split (`L684–689`) | `seqMean_of_balanced`, `sum_powerSpectrum_eq_mean`, `powerSpectrum_balanced_split`, `IsMaximalLFSR.extractors_balanced_and_spectral` |
| §7 Waiting-time / LFSR exponential run-length law (`L728–734`) | `vonNeumann_input_bits_even_ge_two`, `IsMaximalLFSR.count_runs_of_le_sub_two`, `IsMaximalLFSR.exists_one_run_of_length_n`, `IsMaximalLFSR.no_run_longer_than_n`, `sLFSR16_max_run_length_16` |
| §8 Four-bit extractor extension & $17/32$ efficiency (`L762–765`) | `fourBitStep`, `fourBitStep_table_counts`, `IsMaximalLFSR.sLFSR_fourBit_counts`, `IsMaximalLFSR.sLFSR_fourBit_efficiency`, `tendsto_fourBit_efficiency` |

## Formalization Notes

1. **Section 4 gate wording ("NAND gate" vs. Figure 3 `NOR` gate; `main.tex:245, 333–337`, `arXiv:2404.12011`).**
   The prose in Section 4 describes the extended-LFSR modification as adding *"one extra XOR gate and a NAND gate with $n-1$ inputs"* (`main.tex:333–334`), and immediately specifies its intended behavior: it *"inverts the input line if the first $n-1$ bits are zero"*, inserting the all-zero state between $(0,\dots,0,1)$ and $(1,0,\dots,0)$ (`main.tex:334–337`). The TikZ schematic in Figure 3 (`main.tex:245`) correspondingly draws a `nor gate` on $r_1, \dots, r_{15}$, which is the exact gate satisfying that specification (`Papers.arxiv_2404_12011.prefixNor_eq_true_iff`, `Papers.arxiv_2404_12011.IsMaximalLFSR.eLFSR_full_cycle`).

   Under a literal $(n-1)$-input NAND gate (`Papers.arxiv_2404_12011.prefixNand`), the gate instead outputs `true` whenever at least one of the first $n-1$ bits is zero; in particular, for every $n \ge 3$ it also inverts the input line on `firstFlipFlopState` (`Papers.arxiv_2404_12011.prefixNand_firstFlipFlopState_eq_true`). Notably, whenever the feedback taps have even Hamming weight (including `sLFSR16Taps`, weight 4), the literal-NAND transition `eLFSRNandStep` is bit-complement conjugate to the Figure 3 NOR transition `eLFSRStep` (`Papers.arxiv_2404_12011.eLFSRNandStep_conj_eLFSRStep`) and therefore still visits all $2^n$ states in a single cycle (`Papers.arxiv_2404_12011.IsMaximalLFSR.eLFSRNand_full_cycle`, `Papers.arxiv_2404_12011.eLFSR16Nand_full_cycle`), splicing in the all-ones state rather than the all-zeros state. Throughout the main development we follow Figure 3 and `main.tex:334–337` (`eLFSRStep` with `prefixNor`).

2. **Minimum register length for `sLFSR-Re = eLFSR-Re` (`main.tex:458–459`, `arXiv:2404.12011`).**
   Section 6 states that the run extractor yields *"exactly the same output sequence with both LFSR types"* (`main.tex:458–459`). Because inserting the all-zero state extends the unique maximal zero-run of length $n-1$ to length $n$, the run-length mapping (Table 4: length $= 1$ vs. length $\ge 2$) is preserved if and only if $n - 1 \ge 2$, i.e., $n \ge 3$. We prove exact valid-stream equality for every maximal-length LFSR with $n \ge 3$ (`Papers.arxiv_2404_12011.IsMaximalLFSR.sLFSR_run_validBits_eq_eLFSR_run_validBits`), and record the $n = 2$ boundary witness (`Papers.arxiv_2404_12011.sLFSR2_run_ne_eLFSR2_run`, where the unique 2-bit primitive LFSR $X^2 + X + 1$ has valid output `[true, true]` under `sLFSR-Re` versus `[false, true]` under `eLFSR-Re`).

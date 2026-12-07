# Some Notes on an Identity of Frisch (`arXiv:2405.10978v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kunle Adegoke** and **Robert Frontczak**, *"Some notes on an identity of Frisch"* (`arXiv:2405.10978v3`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external `megatheorem` axioms or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Some notes on an identity of Frisch*
- **Author(s)**: Kunle Adegoke, Robert Frontczak
- **Copyright**: Copyright © 2024 Kunle Adegoke, Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10978 (`arXiv:2405.10978v3`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, corollary, and mathematical remark in the compiled preprint `main.tex` (`arXiv:2405.10978v3`) is formalized inside `namespace Papers.arxiv_2405_10978` under standard Lean axioms, built on canonical shared carriers:

- Classical rational harmonic numbers `harmonic : ℕ → ℚ` (`Mathlib.NumberTheory.Harmonic.Defs`) and real generalized and odd harmonic numbers `Harmonic.genHarmonic` and `Harmonic.oddHarmonic` (`PaperLib.NumberTheory.Harmonic.Defs`).
- Generalized complex and real Gamma-binomial coefficients `Complex.gammaChoose` (`PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial`) and `Real.gammaChoose` (`PaperLib.Analysis.SpecialFunctions.GammaBinomial`), defined via Euler's Gamma function `Complex.Gamma` / `Real.Gamma`, together with complex parameter differentiation in terms of `Complex.digamma` and `Complex.polygamma`.
- First- and second-order complex harmonic numbers `Complex.harmonicNumber` and `Complex.harmonicNumberTwo` (`PaperLib.NumberTheory.Harmonic.ComplexHarmonic`), extending `harmonic n` and `Harmonic.genHarmonic n 2` meromorphically to `ℂ` via `Complex.digamma` and `Complex.polygamma 1`.
- The self-inverse alternating binomial transform `Combinatorics.altBinomialTransform` and positive-index bounded binomial inversion (`PaperLib.Combinatorics.Enumerative.BinomialTransform`).

## Module Map

### Shared `PaperLib` Foundations

- `PaperLib/Analysis/SpecialFunctions/ComplexGammaBinomial.lean`: generalized complex Gamma-binomial coefficient `Complex.gammaChoose`, shift and Pascal recurrences, complex analyticity and parameter derivatives with respect to upper and lower arguments, Legendre duplication formulas at `±1/2`, and Gould's half-integer binomial identities.
- `PaperLib/Combinatorics/Enumerative/BinomialTransform.lean`: involutive alternating binomial transform `Combinatorics.altBinomialTransform` over additive commutative groups and rings, bounded prefix inversion, and positive-index (`Finset.Icc 1 n`) inversion.
- `PaperLib/NumberTheory/Harmonic/ComplexHarmonic.lean`: first- and second-order complex harmonic numbers `Complex.harmonicNumber` and `Complex.harmonicNumberTwo`, unit-shift recurrences, complex derivatives, punctured origin limit `H_b / b → π² / 6`, partial-fraction series, half-integer evaluations in terms of `Harmonic.oddHarmonic`, and dyadic parity decompositions of `harmonic`.

### Paper Formalization (`Papers/arxiv_2405_10978.lean`)

- `Papers/arxiv_2405_10978/Frisch.lean` (Section 1 & Section 2): Frisch's complex binomial identity, open regularity domains, reciprocal Gamma-binomial derivatives, upper- and lower-parameter differentiation of Frisch's identity, binomial-transform inversion, quadratic-denominator sums, and classical harmonic binomial transforms.
- `Papers/arxiv_2405_10978/HarmonicIdentities.lean` (Section 2): positive-index reciprocal-binomial harmonic sums, self-specialization of Frisch's identity at `c = b`, linear- and quadratic-denominator harmonic transforms, and weighted `H_k` transforms.
- `Papers/arxiv_2405_10978/HigherHarmonicIdentities.lean` (Section 2, `\label{eq.soe68bj}`–`\label{eq.qr5oi89}`): cubic-denominator complex harmonic sums and Bai's identity, second-order complex harmonic transforms and inverses, quadratic `H_k H_{k + b}` sums, central-binomial specializations, and punctured origin limits recovering the `H_k / k` and `1 / k^2` sums.
- `Papers/arxiv_2405_10978/OddHarmonicLinear.lean` (Section 3, Gould's Lemma, `\label{main_odd1}`–`\label{main_odd4}`): even/odd harmonic splitting, half-integer complex harmonic evaluations, Gould's half-integer generalized binomial identities, and four families of linear odd-harmonic binomial transforms and their inverses.
- `Papers/arxiv_2405_10978/OddHarmonicHigher.lean` (Section 3, cubic odd-harmonic sum): mixed `H_k` and `O_k` central-binomial sums, `H_{2k}` central-binomial transform, cubic `(2k - 1)^{-3}` sum in terms of `O_n` and `O_n^{(2)}`, second-order odd-harmonic transforms, and the mixed `H_k O_k` central-binomial identity.
- `Papers/arxiv_2405_10978/FinalComments.lean` (Section 4): product representation of `(Complex.gammaChoose (n + b) b)⁻¹`, the Peterson–Nakata linear product identity, Peterson's squared identity, and the `(m - 1)`-fold complex derivative representation of Peterson's general `m`-th power binomial sum.

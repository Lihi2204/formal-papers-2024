# On One-Way Functions and the Average Time Complexity of Almost-Optimal Compression (`arxiv-2412.03392`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Zimand, *On one-way functions and the average time complexity of
almost-optimal compression* (`arXiv:2412.03392`), establishing unconditionally under standard Lean
axioms the equivalence between the existence of uniform one-way functions and average-case hardness
of almost-optimal prefix-free Kolmogorov compression (Theorem 1 and the power-slack Remark),
together with self-contained proofs of the coding lemmas (Lemmas 1–2), the Impagliazzo–Levin
average-case density approximation theorem (Theorem 2), and the Bauwens–Zimand probabilistic
polynomial-time universal compression theorem (Theorem 3).

## Source & Attribution

- **Title**: *On one-way functions and the average time complexity of almost-optimal compression*
- **Author(s)**: Marius Zimand
- **Copyright**: Copyright © 2024 Marius Zimand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03392 (`arXiv:2412.03392v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Paper claim (`main.tex`) | Lean declaration (`Papers.arxiv_2412_03392.*`) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`l:coding-upperbound`, `main.tex:116-119`) | `coding_upper_bound` | `CodingLemmas` |
| Lemma 2 (`l:coding-lowerbound`, `main.tex:121-125`) | `coding_lower_bound` | `CodingLemmas` |
| Combined two-sided bound (`main.tex:201-204`) | `coding_two_sided_bound` | `CodingLemmas` |
| Theorem 1, (1) ⇒ (2) (`main.tex:213-274`) | `existsOWF_imp_compressionHardOnAverage` | `OwfToCompression` |
| Remark (`main.tex:165`), (1) ⇒ (2) | `existsOWF_imp_compressionHardOnAveragePower` | `OwfToCompression` |
| Theorem 2 (`t:impag-levin`, `main.tex:173-179`) | `impagliazzo_levin_approx` | `ImpagliazzoLevin` |
| Theorem 3 (`t:bau-zim`, `main.tex:182-188`) | `bauwens_zimand_compress` | `UniversalCompression` |
| Theorem 1, (2) ⇒ (1) (`main.tex:193-210`) | `compressionHardOnAverage_imp_existsOWF` | `Main` |
| Theorem 1 (`t:main`, `main.tex:134-160`) | `existsOWF_iff_compressionHardOnAverage` | `Main` |
| Remark (`main.tex:165`, slack `n^γ`, `γ ∈ (0, 1)`) | `existsOWF_iff_compressionHardOnAveragePower` | `Main` |
| Non-degenerate intended-domain witness | `nonvacuity_witness` | `Main` |

## Module Structure

- `Papers/arxiv_2412_03392/Defs.lean` — Prefix-free Kolmogorov complexity `K`, ensembles (`IsEnsemble`, `IsSamplable`, `IsPSamplable`), `ExistsOWF`, `CompressionFailsAt`, `compressionFailureProb`, `CompressionHardOnAverage`, `CompressionHardOnAveragePower`, and formalization-note witnesses.
- `Papers/arxiv_2412_03392/CodingLemmas.lean` — Unconditional proofs of Lemmas 1–2 (`coding_upper_bound`, `coding_lower_bound`, `coding_two_sided_bound`).
- `Papers/arxiv_2412_03392/OwfToCompression.lean` — Direction (1) ⇒ (2) via the HILL pseudorandom generator (`OneWay.exists_pseudorandomGenerator`) and compression-based distinguishing.
- `Papers/arxiv_2412_03392/ImpagliazzoLevin.lean` — Unconditional proof of Theorem 2 (`impagliazzo_levin_approx`) via pairwise-independent hashing, a one-wayness reduction, and Hoeffding/Chernoff concentration.
- `Papers/arxiv_2412_03392/TrinomialCode.lean` — Polynomial-time Horner evaluation over `TrinomialField` and explicit polynomial-time Reed–Solomon/Hadamard list-decodable code.
- `Papers/arxiv_2412_03392/PolyWeakDesign.lean` — Explicit polynomial-time Hartman–Raz weak designs and polynomial-time linear strong Trevisan extractor.
- `Papers/arxiv_2412_03392/GuvCondenser.lean` — Explicit polynomial-time Guruswami–Umans–Vadhan condenser using the irreducible binomial `Y^(3^r) - ζ` over `TrinomialField`.
- `Papers/arxiv_2412_03392/CondenserCombinators.lean` — Chain-rule conditional min-entropy lemma, condenser/extractor composition combinators, and standardized polynomial-time wrappers.
- `Papers/arxiv_2412_03392/StepExtractor.lean` — Depth-2 strong seeded extractor combining the GUV condenser and Trevisan extractor with logarithmic seed length.
- `Papers/arxiv_2412_03392/AllScalesCondenser.lean` — Recursive all-scales condenser with `O(log(m+2) · (log(n+2) + e²))` combined seed length and entropy loss.
- `Papers/arxiv_2412_03392/OnlinePeeling.lean` — Polynomial-evaluation fingerprinting and online peeling algorithm with high-probability recovery guarantee.
- `Papers/arxiv_2412_03392/UniversalDecoder.lean` — Kraft cardinality bound, prefix-monotone dovetailing enumeration `enumK`, and single fixed prefix-free `Partrec` decoder (`exists_bauwensZimandCode`).
- `Papers/arxiv_2412_03392/UniversalCompression.lean` — Strict PPT encoder `bauwensZimandCompress` and unconditional proof of Theorem 3 (`bauwens_zimand_compress`).
- `Papers/arxiv_2412_03392/Main.lean` — Direction (2) ⇒ (1), Theorem 1 (`existsOWF_iff_compressionHardOnAverage`), power-slack Remark (`existsOWF_iff_compressionHardOnAveragePower`), and `nonvacuity_witness`.
- `Papers/arxiv_2412_03392.lean` — Public umbrella exporting all submodules.

## Formalization Notes

1. **Quantifier order on `c` in Assertion (2) (`main.tex:154`, `arXiv:2412.03392`):** The prose
   statement at `main.tex:154` writes "There exists a $P$-samplable distribution $D$ and a constant
   $c$ with the following property: For every probabilistic polynomial-time algorithm $\mathrm{Comp}$..."
   Under a literal existential quantification of $c \in \mathbb{R}$, taking $D$ to be the uniform
   ensemble and $c = 0$ makes the failure event hold with probability $1$ unconditionally (since no
   valid program for $x$ can have length strictly below $K(x)$), which is verified by
   `Papers.arxiv_2412_03392.compressionHardOnAverageExistC_unconditional`. The paper's proof of
   (2) ⇒ (1) (`main.tex:201-209`) constructs a compressor with an overhead constant depending on the
   ensemble $D$ and the universal machine, and the proof of (1) ⇒ (2) (`main.tex:233`) works for
   every constant $c$. Accordingly, `CompressionHardOnAverage` universally quantifies `c : ℝ` after
   choosing `D`, matching the intended mathematical statement and both proof directions.

2. **Failure event wording in Assertion (2) (`main.tex:156-158`, `arXiv:2412.03392`):** The display
   at `main.tex:156` writes the event as "`Comp(x)` outputs a program of `x` of length $\ge K(x) +
   c \log^2 n$", and the parenthetical immediately following at `main.tex:158` clarifies that this
   event expresses the *failure* of almost-optimal compression. If the event literally required
   `Comp(x)` to output a valid halting program of `x` (excluding non-halting outputs or wrong
   strings), a constant PPT algorithm outputting a fixed non-halting string would make the event
   probability $0$, refuting the literal statement unconditionally; this is verified by
   `Papers.arxiv_2412_03392.not_compressionHardOnAverageLiteralEvent`. In accordance with
   `main.tex:158` and the proof at `main.tex:231-244`, `CompressionFailsAt` formalizes the intended
   failure event `¬ (universalPrefixBits.Produces z x ∧ (z.length : ℝ) < K x + slack n)`.

3. **Scope of the Remark (`main.tex:161-166`, `arXiv:2412.03392`):** The second part of the Remark
   (`main.tex:165`), replacing the additive slack $c \log^2 n$ by $n^\gamma$ for any $\gamma \in
   (0, 1)$, is proved unconditionally in `existsOWF_iff_compressionHardOnAveragePower`. The first
   part of the Remark (`main.tex:161-163`), stating the infinitely-often analogue, is not
   formalized in this package because the upstream HILL pseudorandom generator construction
   (`Cslib.Crypto.OneWay.exists_pseudorandomGenerator`) is formulated for standard
   (almost-everywhere) one-way functions rather than infinitely-often one-way functions.

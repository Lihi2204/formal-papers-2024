# Explicit Folded Reed--Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2408.15925v3`, carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Source & Attribution

- **Title**: *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds*
- **Author(s)**: Yeyuan Chen, Zihan Zhang
- **Copyright**: Copyright © 2025 Yeyuan Chen, Zihan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15925 (`arXiv:2408.15925v3`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2408.15925v3`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the following scope notes:

- **Open conjecture (`conj:tight`)**: Conjecture 3.4 is formalized canonically as the universe-polymorphic `: Prop` predicate `InformationTheory.TightListRecoveryConjecture` in `PaperLib/InformationTheory/Coding/ListRecoveryConjectures.lean` (unproved, matching its open status in the preprint); the `(ℓ, L) = (2, 3)` case (`thm:special` and `conj_tight_two_three`) is proved unconditionally in `Papers/arxiv_2408_15925/ListRecoverySpecial.lean`.

## Formalization Notes

During formalization of `arXiv:2408.15925v3` (`main.tex`), two minor side-condition discrepancies in compiled restatements were identified, verified via concrete counterexamples on canonical carriers, and sharply repaired with all downstream results proved:

1. **Appendix A restatement of `thm:main_mul` (`main.tex:1285-1287`)**:
   - **Discrepancy**: The Appendix A restatement allows arbitrary `k ≥ 1` (implicitly `k ≤ s * n` for rate `R = k / (s * n)`) without requiring `k ≤ p` (which is enforced via `k ∈ [n]` with distinct evaluation points `α₁, ..., α_n ∈ 𝔽_p` in Section 1.1 `thm:main_mul`, `main.tex:610-612`, and `p > k` in `cor:exact_mult`, `main.tex:1289-1291`), and without explicitly stating `L ≤ s`. When `k > p`, the classical Hasse Wronskian criterion (`lem:classical_wrons_ind`, `main.tex:1258-1259`) fails in positive characteristic `p` because Frobenius powers have vanishing Hasse derivatives.
   - **Counterexample**: Verified in `Papers.arxiv_2408_15925.counterexample_appendixA_mult_without_k_le_p` (`Papers/arxiv_2408_15925/Counterexamples.lean`). Over `ZMod 3` (`p = 3`), with `s = 9`, `n = 3`, `α = ![0, 1, 2]` injective, `k = 10 ≤ s * n = 27`, and `L = 2 ≤ s`, the rate is `R = 10 / 27` and the formula radius is `(2 / 3) * (1 - 9 * (10 / 27) / 8) = 7 / 18`, yet the three distinct polynomials `X ^ 9`, `2 * X ^ 9`, and `1` encode to codewords at normalized Hamming distance `1 / 3 < 7 / 18` from `((0, 0, …), (1, 0, …), (1, 0, …))`, violating `(7 / 18, 2)`-list-decodability.
   - **Repair**: In `Papers/arxiv_2408_15925/MultiplicityListDecoding.lean`, `Papers.arxiv_2408_15925.thm_main_mul` formalizes Section 1.1's `k ≤ n` theorem, `Papers.arxiv_2408_15925.thm_main_mul_repaired` proves the `k ≤ s * n` form under the sharp hypotheses `k ≤ p` and `1 ≤ L ≤ s`, and `Papers.arxiv_2408_15925.isAverageRadiusListDecodable_mult_of_char` generalizes both to any field `F` satisfying `ringChar F = 0 ∨ k ≤ ringChar F`.

2. **Section 3, Theorem 3.1 (`\label{thm:listrec}`, `main.tex:996-1000`, proof line `1131`)**:
   - **Discrepancy**: The proof constructs `L + 1` distinct codewords agreeing on at least `n - ⌈(L + 1 - ℓ)(n - p) / (L + 1)⌉` coordinates with lists of size at most `ℓ`, proving non-list-recoverability at radius `d / n` where `d = ⌈(L + 1 - ℓ)(n - p) / (L + 1)⌉`, and then deduces `ρ ≤ (d - 1) / n ≤ ((L + 1 - ℓ) / (L + 1)) * (1 - p / n)` (`main.tex:1131`). When `ρ * n` is not an integer, `(ρ, ℓ, L)`-list-recoverability allows agreement threshold `⌈(1 - ρ) * n⌉ = n - ⌊ρ * n⌋`, so failure at distance `d / n` implies only `⌊ρ * n⌋ ≤ d - 1`, not `ρ ≤ (d - 1) / n`.
   - **Counterexample**: Verified in `Papers.arxiv_2408_15925.counterexample_listrec_fractional_radius` (`Papers/arxiv_2408_15925/Counterexamples.lean`). For `q = 5`, `γ = 2`, `s = 1`, `n = 3`, `k = 2`, `α = ![1, 2, 3]`, `ℓ = 2`, `L = 3`, we have `m = ⌈log_2 4⌉ = 2` and `p = ⌊(2 / 1) * ⌊1 / 1⌋⌋ = 2`, and all hypotheses of `thm:listrec` hold. Any codeword within normalized Hamming distance `ρ = 1 / 4` of a `2`-list tuple must lie in all `3` lists (`⌈(1 - 1 / 4) * 3⌉ = 3`), and an affine-linearity counting argument shows at most `3` codewords can agree with any `2 × 2 × 2` tuple; thus the code is `(1 / 4, 2, 3)`-list-recoverable, whereas `((L + 1 - ℓ) / (L + 1)) * (1 - p / n) = (2 / 4) * (1 - 2 / 3) = 1 / 6 < 1 / 4`.
   - **Repair**: `Papers/arxiv_2408_15925/ListRecoveryBounds.lean` proves non-list-recoverability at `d / n` (`Papers.arxiv_2408_15925.not_isListRecoverable_ceil_frs`) and the sharp repaired bounds `ρ < d / n`, `(⌊ρ * n⌋ : ℝ) / n ≤ ((L + 1 - ℓ) / (L + 1)) * (1 - p / n)`, and `ρ < ((L + 1 - ℓ) / (L + 1)) * (1 - p / n) + 1 / n` (`Papers.arxiv_2408_15925.thm_listrec_lt`). Because of the `+ 1 / n` vs `+ 5 / n` slack, `Papers.arxiv_2408_15925.thm_bound_clean` (`Papers.arxiv_2408_15925.cor_bound_clean_app`) and `Papers.arxiv_2408_15925.cor_rewrite_bound` (`Papers.arxiv_2408_15925.cor_FRSnot`) hold verbatim without modification.

## Module Map

All paper-specific declarations live in `namespace Papers.arxiv_2408_15925` exported by `Papers/arxiv_2408_15925.lean`:

- `Papers/arxiv_2408_15925/AffineHypergraph.lean`: geometric agreement hypergraphs (`def:agr_graph`), hyperedge and hypergraph weights, affine dimension (`fact:transform_tildedim`), and hyperedge loss.
- `Papers/arxiv_2408_15925/AffineFlatPartition.lean`: affine flats and the transversal partition lemma (`lem:dg`).
- `Papers/arxiv_2408_15925/LossBound.lean`: warm-up and full hyperedge loss upper bounds (`thm:bound_loss`), minimal heavy subset extraction, and dimension lower bounds.
- `Papers/arxiv_2408_15925/FoldedRSListDecoding.lean`: folded geometric polynomials (`lem:geometric_poly`), root-multiplicity lower bounds (`thm:lower_bound_root`), heavy-hypergraph non-distinctness (`lem:non_distinct`), average-radius list-decodability of folded Reed--Solomon codes (`thm:main`, `thm:main_restate`), and capacity-achieving corollaries (`cor:exact_fold`, `cor:main`, `open`).
- `Papers/arxiv_2408_15925/ListRecoveryBounds.lean`: cyclic-interval balanced subsets (`cl:distinct`), non-list-recoverability and sharp repaired `thm:listrec` forms, simplified bound (`thm:bound_clean`, `cor_bound_clean_app`), and exponential list-size lower bound (`cor:rewrite_bound`, `cor:FRSnot`).
- `Papers/arxiv_2408_15925/ListRecoverySpecial.lean`: unconditional tightness for `(ℓ, L) = (2, 3)` (`thm:special`, `conj_tight_two_three` instantiating `InformationTheory.TightListRecoveryConjecture`) and a `ZMod 7` witness.
- `Papers/arxiv_2408_15925/MultiplicityListDecoding.lean`: Hasse derivative properties (`pro:hasse`, `clm:two_derivative`), classical Hasse Wronskian criterion (`lem:classical_wrons_ind`), multiplicity geometric polynomials (`lem:classical_geometric_poly`), root bounds (`thm:mult_lower_bound_root`), and list-decodability / capacity corollaries (`thm:main_mul`, `thm_main_mul_repaired`, `cor:exact_mult`, `cor:main_mul`).
- `Papers/arxiv_2408_15925/SubspaceDesignableCodes.lean`: coordinate evaluation kernel subspaces, strong subspace designable codes (`def:designcodes`), modular list-decoding theorem (`thm:lowerbounddesign`, `lem:non-distinctdesign`, `thm:generalize`), and specializations to folded Reed--Solomon and multiplicity codes.
- `Papers/arxiv_2408_15925/Counterexamples.lean`: concrete counterexamples verifying the two source discrepancies in `arXiv:2408.15925v3`.

### Supporting Reusable `PaperLib` Modules

- `PaperLib.Algebra.Polynomial.FoldedWronskian`: `2 × 2` expansion, ring-homomorphism functoriality, `degreeLT` degree bound, common-vanishing divisibility, and finite-field multiplicative-generator criterion extending `PaperLib.InformationTheory.Coding.FoldedReedSolomon.Wronskian` (`lem:wrons_ind`).
- `PaperLib.Algebra.Polynomial.HasseWronskianChar`: classical Hasse Wronskian independence criterion in characteristic zero or `k ≤ ringChar F`, plus Hasse root-multiplicity transfer.
- `PaperLib.InformationTheory.Coding.AverageRadius`: average-radius list-decodability (`IsAverageRadiusListDecodable`) and implication to standard list-decodability.
- `PaperLib.InformationTheory.Coding.FoldedReedSolomon`: folded Reed--Solomon codes, linear encoding maps, appropriate evaluation points, and folded evaluation equivalences.
- `PaperLib.InformationTheory.Coding.ListRecoveryConjectures`: universe-polymorphic `InformationTheory.TightListRecoveryConjecture` (`conj:tight`), unfolding API, transport lemmas, universe-level invariance, and parameter positivity.
- `PaperLib.InformationTheory.Coding.MultiplicityCode`: univariate multiplicity evaluation maps, linear codes, and evaluation injectivity.
- `PaperLib.InformationTheory.Coding.SubspaceDesign`: `(ℓ, A)`-strong subspace designs (`IsStrongSubspaceDesign`), coordinate kernel subspaces (`frsKernelSubspace`, `multKernelSubspace`), and explicit folded RS and multiplicity subspace design theorems.

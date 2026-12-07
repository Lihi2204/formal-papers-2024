# Fast and Post-Quantum Authentication for Real-time Next Generation Networks with Bloom Filter

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kiarash Sedghighadikolaei and Attila A. Yavuz,
*"Fast and Post-Quantum Authentication for Real-time Next Generation Networks with Bloom Filter"*
(`arXiv:2409.10813`), proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

All declarations live in `namespace Papers.arxiv_2409_10813` and are exported through the umbrella
module `Papers/arxiv_2409_10813.lean`. Where upstream abstractions already exist in `Mathlib` and
`CslibFrontier`, this formalization reuses them directly (`Cslib.Crypto.Signature.Scheme`,
`Cslib.Crypto.Signature.Scheme.oneTimeEufCmaExperiment`, `Cslib.Crypto.Game`,
`Cslib.Crypto.Negligible`, `Cslib.Crypto.secondPreimageExperiment`,
`Cslib.Crypto.OneTimeSignature.horsSet`, `Cslib.DataStructure.ApproximateMembership`,
`Cslib.BitString`, and `Cslib.Probability.PMF.uniformOfFintype`).

## Source & Attribution

- **Title**: *Fast and Post-Quantum Authentication for Real-time Next Generation Networks with Bloom Filter*
- **Author(s)**: Kiarash Sedghighadikolaei, Attila A Yavuz
- **Copyright**: Copyright © 2024 Kiarash Sedghighadikolaei, Attila A Yavuz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10813 (`arXiv:2409.10813v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2409_10813/Defs.lean`: Definitions 1–6 (`OneTimeHashSignature`, `HORS`, `PDS`,
  `OHBF`, `RSR`/`SPR`, `OHBF-CR`/`OHBF-OW` and `k`-reveal `OHBF-CR_k`/`OHBF-OW_k`, `OEU-CMA`),
  bit-level truncation/splitting (`truncSplit`), and Algorithm 1 (`TVPD-HORS`).
- `Papers/arxiv_2409_10813/OhbfAnalysis.lean`: Chinese Remainder Theorem bijection for pairwise
  coprime `OHBF` partitions, exact uniform-hash false positive probability
  `∏_{j=1}^p (1 - (1 - 1/n_j)^t)`, concavity/Jensen sandwich inequalities comparing against
  Equation (1), verification of the Section IV.B 32-bit concrete parameters (`995` bytes,
  `< 2^{-32}`), and exact weak-message distinct-index probability `t.descFactorial k / t^k`.
- `Papers/arxiv_2409_10813/SecurityReduction.lean`: functional completeness (`tvpdHorsScheme_correct`),
  time-validity and weak-message rejection, exhaustive four-way forgery decomposition, explicit
  concrete and asymptotic `OEU-CMA` security reductions repairing Theorem 1, `0`-query (`EU-KOA`)
  reduction to literal Definition 5 `OHBF-CR`/`OHBF-OW`, and an unconditional non-degenerate
  witness on the Section IV.B 32-bit parameters (`tvpdHors_nonvacuity_sec32`).
- `Papers/arxiv_2409_10813/Counterexamples.lean`: concrete unconditional counterexamples under
  standard Lean axioms backing the items in `## Formalization Notes`.
- `Papers/arxiv_2409_10813.lean`: public re-export umbrella for the package.

## Correspondence with `main.tex`

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2409_10813.*`) | Notes |
| :--- | :--- | :--- |
| Definition 1 (`def:sgn`, L244–252) | `OneTimeHashSignature` | Direct `abbrev` for `Cslib.Crypto.Signature.Scheme`. |
| Definition 2 (`def:hors`, L257–266) | `HorsParams`, `horsKeyGen`, `horsSign`, `horsVerify`, `horsScheme`, `horsScheme_correct`, `truncSplit` | Faithful `HORS` signature scheme and completeness proof. |
| Definition 3 (`def:pds`, L270–279) | `Pds`, `pdsInit`, `pdsInsert`, `pdsInsertAll`, `pdsCheck`, `pdsRunTranscript`, `pds_noFalseNegatives` | Connects directly to `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`. |
| Definition 4 (`def:hashrsrspr`, L282–298) | `rsrLiteralExperiment`, `rsrExperiment`, `strictRsrExperiment`, `collExperiment`, `sprExperiment` | `sprExperiment` reuses `Cslib.Crypto.secondPreimageExperiment`; see Note 1 on distinctness. |
| Definition 5 (`def:pdscrow`, L302–321) | `OhbfAdversary`, `ohbfCrExperiment`, `ohbfOwExperiment`, `OhbfRevealAdversary`, `ohbfRevealCrExperiment`, `ohbfRevealOwExperiment` | Literal non-adaptive Definition 5 games plus `k`-reveal adaptive variants (`CR_k`, `OW_k`). |
| Definition 6 (`def:onetimeeucma`, L335–346) | `oeuCmaExperiment` | Direct `abbrev` for `Cslib.Crypto.Signature.Scheme.oneTimeEufCmaExperiment`. |
| Algorithm 1 (`alg:bfhors`, L355–401) | `OhbfParams`, `ohbfInsertFin`, `ohbfCheck`, `TimeValidConfig`, `timeValid`, `TvpdHorsParams`, `tvpdHorsKeyGen`, `tvpdHorsFindCtr`, `tvpdHorsSign`, `tvpdHorsVerifySig`, `tvpdHorsVerify`, `tvpdHorsScheme`, `bitHashIdxMap`, `tvpdHorsScheme_correct`, `tvpdHorsVerify_eq_false_of_expired`, `tvpdHorsVerify_eq_false_of_not_injective` | Exact `TVPD-HORS` construction, completeness, time-validity check, and weak-message check. |
| Section III & Eq. (1) (`eq:placeholder`, L403–439) | `ohbfResidueEquiv`, `exactOhbfFpp`, `coe_succProbability_ohbfUniformFppGame`, `eq1OhbfFpp`, `eq1OhbfFpp_eq_exp_mean`, `prod_one_sub_exp_le_eq1OhbfFpp`, `prod_one_sub_exp_le_exactOhbfFpp`, `exactOhbfFpp_le_exp_mean_pred`, `exactOhbfFpp_le_prod_div`, `eq1OhbfFpp_lt_exactOhbfFpp_example` | CRT bijection, exact FPP, and exact analytical comparison with Eq. (1); see Note 5. |
| Section IV.B 32-bit parameters (L443–447) | `sec32Partitions`, `sec32OhbfParams`, `sec32_total_bits`, `sec32_hors_security`, `sec32_eq1OhbfFpp_lt`, `sec32_exactOhbfFpp_lt`, `sec32TvpdHorsParams`, `tvpdHors_nonvacuity_sec32` | Verified 8-prime partition set (`995` bytes, both Eq. (1) and exact FPP `< 2^{-32}`). |
| Table II(a) note on `μ` (L587) | `distinctIndicesGame`, `coe_succProbability_distinctIndices` | Exact probability `t.descFactorial k / t^k`; see Note 6. |
| Theorem 1 (Section V, L644–676) | `tvpdHors_forgery_cases`, `rsrReduction`, `rsrReduction1`, `pdsRevealReduction`, `koaPdsReduction`, `succProbability_oeuCma_le_four_terms`, `succProbability_oeuCma_le_three_terms`, `succProbability_koa_le_ohbf`, `tvpdHors_oeuCma_negligible`, `tvpdHors_oeuCma_secure` | Repaired concrete and asymptotic `OEU-CMA` bounds plus `0`-query `EU-KOA` bound; see Notes 1–4. |

## Formalization Notes

During formalization of `arXiv:2409.10813`, several literal formulations in the compiled source
(`main.tex`) required slight mathematical refinements to yield sound
machine-checked proofs. In each case, we formalize both a concrete counterexample (under standard
Lean axioms) illustrating why the literal statement cannot hold as written and the corresponding
sharp repaired theorem.

1. **Missing distinct-message condition in Definition 4 (`main.tex:287`, `arXiv:2409.10813`)**:
   The literal `r`-subset-resilience condition prints
   `H(M_{r+1}) ⊆ ⋃_{j=1}^r H(M_j)` without stating the standard Reyzin–Reyzin requirement
   `M_{r+1} ∉ {M_1, ..., M_r}`. Without distinctness, repeating any single message `x₀` wins with
   probability `1` for every hash function and every `r ≥ 1`
   (`Papers.arxiv_2409_10813.not_rsr_without_distinctness`). Our repaired definitions (`rsrWin`,
   `rsrExperiment`) include `∀ j, target ≠ inputs j`.

2. **Equality (`=`) vs. union-bound inequality (`≤`) in Theorem 1 (`main.tex:648-652`,
   `arXiv:2409.10813`)**:
   The displayed security formula in Theorem 1 uses `=` between `InSec^{OEU-CMA}_{TVPD-HORS}` and
   the sum of the four component insecurity terms. Even when all terms are valid probabilities, the
   union bound is an inequality `≤`: for example, in time-valid mode outside `[T_0, T_0 + T_Δ]`,
   `OEU-CMA` success probability is identically `0` whereas a trivial constant guess achieves
   strictly positive `OHBF-OW` probability `1 / 2^l > 0`
   (`Papers.arxiv_2409_10813.not_oeuCma_eq_sum_expired`). Our repaired bounds
   (`succProbability_oeuCma_le_four_terms`, `succProbability_oeuCma_le_three_terms`) establish the
   exact zero-loss `≤` union bounds.

3. **Non-adaptive Definition 5 `OHBF` security vs. `1`-query `OEU-CMA` (`main.tex:302-321, 644-653`,
   `arXiv:2409.10813`)**:
   Definition 5 defines `OHBF` collision resistance (`CR`) and one-wayness (`OW`) non-adaptively
   (the adversary sees only `bv` and receives no signing/reveal query). In `OEU-CMA`, however, the
   forger queries one message `m₀` and learns `k` secret values `{s_{i_j}}` before forging on
   `m₁ ≠ m₀`. For a hash function `h(s, i) = h₀(s) mod M + i · M` (`M = ∏ n_j`,
   `Papers.arxiv_2409_10813.replayOhbfHash`), raw outputs are injective in the slot index `i`
   (`replayOhbfHash_index_injective`), both literal Definition 5 `CR` and `OW` games are identically
   preserved against all public-`h` adversaries (`ohbf_replay_preserves_cr_ow`), and in a uniform
   random-function family paired with the containment-free HORS index map
   `Cslib.Crypto.OneTimeSignature.horsSet 4 2` (`horsSet42IdxMap`), all four literal component
   terms (`1-RSR`, `SPR`, `OHBF-CR`, `OHBF-OW`) are unconditionally `Negligible`, yet the `1`-query
   `replayForger` wins `OEU-CMA` with probability `1`
   (`Papers.arxiv_2409_10813.asymptotic_nonadaptive_ohbf_counterexample`).
   We formalize two sharp positive resolutions:
   - Under `k`-reveal `OHBF` security (`ohbfRevealCrExperiment`, `ohbfRevealOwExperiment`, where the
     adversary may make one `k`-subset reveal query and must output an unrevealed `(s', i')`),
     Theorem 1 holds cleanly (`succProbability_oeuCma_le_three_terms`,
     `succProbability_oeuCma_le_four_terms`, `tvpdHors_oeuCma_negligible`,
     `tvpdHors_oeuCma_secure`).
   - Against `0`-query (`EU-KOA`) adversaries, literal non-adaptive Definition 5 `OHBF-CR` and
     `OHBF-OW` already suffice (`Papers.arxiv_2409_10813.succProbability_koa_le_ohbf`).

4. **Random-input `SPR` + `StrictRSR` vs. chosen-message collisions (`main.tex:293-297, 658-660`,
   `arXiv:2409.10813`)**:
   In `OEU-CMA`, the adversary chooses both the queried message `m₀` and the forged message `m₁`. A
   hash index map that is injective everywhere except on a single planted pair `m₀ ≠ m₁`
   (`plantedCollIdxMap`) has `StrictRSR = 0` and random-input `SPR ≤ 2 / 2^(κ+2)` (negligible), yet
   admits a probability-`1` chosen-message `OEU-CMA` forgery
   (`Papers.arxiv_2409_10813.asymptotic_spr_strictRsr_counterexample`). Replacing random-input
   `SPR` with chosen-message truncated-hash collision resistance (`collExperiment`, or subsuming
   both `StrictRSR` and `Coll` into standard distinct-message `1-RSR` via `rsrExperiment 1`) closes
   the reduction (`succProbability_oeuCma_le_four_terms`, `succProbability_oeuCma_le_three_terms`).

5. **Equation (1) approximation and sign typo in proof prose (`main.tex:436-439, 662`,
   `arXiv:2409.10813`)**:
   - The exact false positive probability of an `OHBF` with pairwise coprime partition sizes
     `n_1, ..., n_p` under uniform hashes is `exactOhbfFpp t P = ∏_{j=1}^p (1 - (1 - 1/n_j)^t)`
     (`coe_succProbability_ohbfUniformFppGame`). Equation (1),
     `eq1OhbfFpp t P = (1 - (∏_{j=1}^p exp(-t/n_j))^(1/p))^p`, is the standard exponential/Jensen
     approximation: we prove the exact lower/upper relationships `prod_one_sub_exp_le_eq1OhbfFpp`,
     `prod_one_sub_exp_le_exactOhbfFpp`, and `exactOhbfFpp_le_exp_mean_pred`, note that
     `eq1OhbfFpp` can strictly underestimate `exactOhbfFpp` (`eq1OhbfFpp_lt_exactOhbfFpp_example`
     for `p = 1, n_0 = 2, t = 2`), and independently verify that for the concrete Section IV.B
     32-bit parameters both `eq1OhbfFpp` and `exactOhbfFpp` are strictly below `2^{-32}`
     (`sec32_eq1OhbfFpp_lt`, `sec32_exactOhbfFpp_lt`).
   - In the Theorem 1 proof prose (`main.tex:662`), the outer exponent is printed as `-p` instead of
     `p`; for any `p > 0` and `t > 0`, raising a number in `(0, 1)` to `-p` yields a quantity
     strictly greater than `1` (`Papers.arxiv_2409_10813.prose_neg_exp_gt_one`).

6. **Weak-message distinct-index product endpoint (`main.tex:587`, `arXiv:2409.10813`)**:
   The Table II(a) note writes the distinct-index probability `μ` with numerator `t(t-1)...(t-k)`
   (which has `k + 1` factors) rather than the `k`-factor falling factorial `t(t-1)...(t-k+1)`. We
   prove the exact formula `t.descFactorial k / t^k` in
   `Papers.arxiv_2409_10813.coe_succProbability_distinctIndices`.

# Ciphertext-Only Attack on a Secure $k$-NN Computation on Cloud

Lean 4 (`v4.36.0`) formalization of the encryption scheme recap, ciphertext-difference algebra, Algorithm 1 span-membership distinguisher, finite-set probabilistic linear-independence bounds, and multi-message Ciphertext-Only Attack (COA) insecurity proof from Shyam Murthy, Santosh Kumar Upadhyaya, and Srinivas Vivek, *Ciphertext-Only Attack on a Secure $k$-NN Computation on Cloud* (`arXiv:2403.09080`).

## Source & Attribution

- **Title**: *Ciphertext-Only Attack on a Secure $k$-NN Computation on Cloud*
- **Author(s)**: Shyam Murthy, Santosh Kumar Upadhyaya, Srinivas Vivek
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.09080 (`arXiv:2403.09080`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, intermediate lemmas, and main theorems live under `namespace Papers.arxiv_2403_09080` and are exported through `Papers/arxiv_2403_09080.lean`. Security games, negligible functions, encryption schemes, and multivariate polynomial zero-counting are built directly on `Mathlib`, `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `Cslib.Crypto.Negligible`, `CslibFrontier.Crypto.Game`, `CslibFrontier.Crypto.Game.HiddenBit`, and `CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`.

### Module Layout

| Module | Contents | Source Section (`main.tex`) |
|---|---|---|
| `Papers/arxiv_2403_09080/Scheme.lean` | Sanyashi et al. key generation (`SecretKey`, `uniformKeyGen`), encryption Eq. (1) (`preprocess`, `encryptDet`, `sanyashiEncScheme`), decryption Eq. (2) (`decryptRaw`, `decrypt`, `decrypt_encryptDet`), ciphertext-difference cancellation Eq. (4) (`encryptDet_sub_encryptDet`), `ε`-dimensional `nonceSubspace`, `(d + 1 + ε)`-dimensional `activeSubspace`, and row-vs-column witnesses | §2 (`main.tex:78-118`), §3.2 (`main.tex:146-192`) |
| `Papers/arxiv_2403_09080/Attack.lean` | Streaming greedy span counter (`GreedySpanState`, `greedySpanFold`), exact formalization of Algorithm 1 (`algorithm1State`, `algorithm1`), key independence, deterministic `b = 0` correctness (`algorithm1_zeroMultiMessage`), deterministic `b = 1` correctness for `2ε ≤ d` (`algorithm1_canonicalDistinctMultiMsg_of_two_mul_le`), sharp `d < ε` boundary (`algorithm1_eq_false_of_lt`), and generalized subspace-rank distinguisher (`rankAttack`) for all `d, ε ≥ 1` | §3.2 (`main.tex:144-255`), Algorithm 1 |
| `Papers/arxiv_2403_09080/Probability.lean` | Finite-set product spaces (`tupleVecFinset`, `distinctMsgFinset`), affine hyperplane zero counting (`card_filter_linearFunctional_add_eq_zero_le`), quadratic-linear Schwartz–Zippel zero counting (`card_filter_diffActive_functional_eq_zero_le`), and finite-set linear-independence failure bounds for randomized and fixed multi-messages | §2.1 Remark (`main.tex:83`), §3.2 (`main.tex:153, 189-214`) |
| `Papers/arxiv_2403_09080/COAGame.lean` | Multi-message COA indistinguishability game (`multiEncrypt`, `MultiMessageCOAAdversary`, `coaBitGame`, `coaGuessGame`, `IsCOASecure`), concrete adversaries (`deterministicAlg1Adversary`, `randomAlg1Adversary`, `randomDistinctAlg1Adversary`, `rankAttackAdversary`), finite-parameter distinguishing advantage lower bounds, asymptotic COA insecurity theorems, and concrete Section 4 benchmark instantiations over `ℝ` | §1.1 (`main.tex:68`), §3.1 (`main.tex:120-143`), §3.2 (`main.tex:144-255`), §4 (`main.tex:257-270`), §5 (`main.tex:296-299`) |

### Main Formalized Results

1. **Scheme Correctness and Difference Subspaces (`Scheme.lean`)**
   - `Papers.arxiv_2403_09080.decrypt_encryptDet`: over any field `K` with `NeZero (2 : K)`, decryption exactly recovers `m` for every key `(s, M, w)` with `M ∈ GL_η(K)` and every nonce `z`.
   - `Papers.arxiv_2403_09080.encryptDet_sub_encryptDet`: subtracting two ciphertexts cancels both secret vectors `s` and `w` identically (`Eq. (4)`).
   - `Papers.arxiv_2403_09080.finrank_nonceSubspace` & `Papers.arxiv_2403_09080.nonceSubspace_eq_span_last_rows`: differences of ciphertexts encrypting the same plaintext lie in the `ε`-dimensional subspace spanned by the last `ε` rows of `M⁻¹`.
   - `Papers.arxiv_2403_09080.finrank_activeSubspace` & `Papers.arxiv_2403_09080.encryptDet_sub_mem_activeSubspace`: all ciphertext differences lie in a `(d + 1 + ε)`-dimensional subspace.

2. **Algorithm 1 and Deterministic Characterization (`Attack.lean`)**
   - `Papers.arxiv_2403_09080.greedySpanFold_notInSpan_eq_finrank_sub`: exact streaming rank-growth invariant `notInSpan = finrank(span β_final) - finrank(span β_init)`.
   - `Papers.arxiv_2403_09080.algorithm1_eq_false_iff` & `Papers.arxiv_2403_09080.algorithm1_eq_true_iff`: exact rank characterization of Algorithm 1's output bit (`0` iff the rank grows by at most `ε` over steps `i = ε, ..., 3ε - 1`).
   - `Papers.arxiv_2403_09080.algorithm1_zeroMultiMessage`: on the all-zero multi-message `a`, Algorithm 1 returns `false` (`0`) deterministically for every secret key and every nonce tuple.
   - `Papers.arxiv_2403_09080.algorithm1_canonicalDistinctMultiMsg_of_two_mul_le`: whenever `2ε ≤ d` and `3ε ≤ n`, Algorithm 1 returns `true` (`1`) deterministically on `canonicalDistinctMultiMsg` for every secret key and every nonce tuple.

3. **Finite-Set Probabilistic Bounds and COA Insecurity (`Probability.lean`, `COAGame.lean`)**
   - `Papers.arxiv_2403_09080.coaGame_deterministicAlg1_of_two_mul_le`: whenever `2ε ≤ d` and `3ε ≤ n`, `deterministicAlg1Adversary` achieves **exact** distinguishing advantage `1` and game win probability `1` (`guessingAdvantage = 1 / 2`) for arbitrary key and nonce distributions.
   - `Papers.arxiv_2403_09080.coaGame_deterministicAlg1_advantage_ge`: whenever `ε ≤ d` and `3ε ≤ n` with uniform finite-set nonces on `S`, `deterministicAlg1Adversary` achieves distinguishing advantage at least `1 - (2ε - d) / |S|`.
   - `Papers.arxiv_2403_09080.coaGame_randomAlg1_advantage_ge` & `Papers.arxiv_2403_09080.coaGame_randomDistinctAlg1_advantage_ge`: for the paper's randomized multi-message `b` (`main.tex:153, 260`) when `ε ≤ d`, Algorithm 1 achieves distinguishing advantage at least `1 - 2(2ε + 1) / |S|` (and the exact distinct-message ratio bound over `distinctMsgFinset`).
   - `Papers.arxiv_2403_09080.coaGame_rankAttack_advantage_ge`: for all positive dimensions `d, ε ≥ 1` (including `d < ε`), `rankAttackAdversary` achieves distinguishing advantage at least `1 - (ε - d) / |S|`.
   - `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_algorithm1_deterministic`, `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_algorithm1_random`, and `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_all_params`: asymptotic refutation of multi-message COA security (`¬ IsCOASecure ...`) under `Cslib.Crypto.Negligible`.
   - `Papers.arxiv_2403_09080.section4_benchmark_nonvacuity_d8`, `Papers.arxiv_2403_09080.section4_benchmark_nonvacuity_d16`, and `Papers.arxiv_2403_09080.asymptotic_nonvacuity_real`: concrete real-valued instantiations over `{-50, ..., 50} ⊂ ℝ` matching Section 4 (`c = ε = 5`, `d = 8, 16`, `n = η`).

4. **Empirical Benchmarks Scope**
   - Section 4 Table 1 (`main.tex:273-294`) reports empirical SageMath wall-clock execution timings in seconds across `d ∈ {8, 16, 32, 64, 128}` (`c = ε = 5`); hardware timing measurements lie outside formal proof scope, while the mathematical accuracy and distinguishing advantage claims for those parameter regimes are formally proved in `COAGame.lean`.

## Formalization Notes

During formalization of `arXiv:2403.09080`, three minor discrepancies between the informal prose and the algebraic equations / pseudocode were observed and documented with compiling Lean witnesses:

1. **Rows of `M⁻¹` vs. columns of `M` / `M⁻¹` (`main.tex:146, 204` vs. Eqs. (1) and (4), `main.tex:101, 172`):**
   Equations (1) and (4) multiply a row vector on the right by `M⁻¹`, i.e., `(0, z') M⁻¹`. Consequently, equal-message ciphertext differences lie in the subspace spanned by the last `ε` **rows** of `M⁻¹` (`Papers.arxiv_2403_09080.nonceSubspace_eq_span_last_rows`), rather than the last `ε` columns of `M` (`main.tex:146`) or the last `ε` columns of `M⁻¹` (`main.tex:204`). Concrete counterexamples showing that `(0, z') M⁻¹` need not lie in either column span are proved in `Papers.arxiv_2403_09080.not_always_mem_span_last_cols_M` and `Papers.arxiv_2403_09080.not_always_mem_span_last_cols_Minv`. Since the attack depends only on the dimension `ε` of this subspace, the COA attack itself is completely unaffected.

2. **Prose threshold `in_span > ε` / `2ε - 1` iterations (`main.tex:199`) and `not_in_span ≥ ε` (`main.tex:213`) vs. Algorithm 1 (`main.tex:208, 239, 249`):**
   Algorithm 1 executes `2ε` loop iterations (`i = ε` through `3ε - 1`) and returns `0` iff `in_span_cnt ≥ ε` (`main.tex:239, 249`), which guarantees output `0` on every encryption of the all-zero multi-message (`Papers.arxiv_2403_09080.algorithm1_zeroMultiMessage`). In contrast, the earlier prose at `main.tex:199` describes `2ε - 1` iterations and a strict threshold `in_span > ε`. Even over the full `2ε` iterations, `in_span_cnt = ε` can occur on the all-zero multi-message when the initial `ε` differences are all zero and the next `ε` differences span the nonce subspace, as witnessed by `Papers.arxiv_2403_09080.algorithm1_zeroMultiMessage_inSpan_eq_eps_counterexample`. Whenever at least one of the initial `ε` differences is nonzero, the strict inequality `in_span_cnt > ε` does hold (`Papers.arxiv_2403_09080.algorithm1_zeroMultiMessage_inSpan_gt_of_ne_zero`). In addition, because `in_span_cnt + not_in_span_cnt = 2ε` (`Papers.arxiv_2403_09080.algorithm1State_inSpan_add_notInSpan`), the output-`1` condition `in_span_cnt < ε` corresponds to `not_in_span_cnt ≥ ε + 1` rather than `not_in_span_cnt ≥ ε` (`main.tex:213`).

3. **Parameter boundary `d ≥ ε` for Algorithm 1 vs. general `d, ε ≥ 1` (`main.tex:82, 213, 225`):**
   Every ciphertext difference lies in the `(d + 1 + ε)`-dimensional active subspace (`Papers.arxiv_2403_09080.finrank_activeSubspace`). If `d < ε` and the first `ε` differences are linearly independent, then at most `d + 1 ≤ ε` of the subsequent `2ε` differences can increase the rank, forcing `in_span_cnt ≥ ε` and causing Algorithm 1 to output `0` regardless of the underlying plaintexts (`Papers.arxiv_2403_09080.algorithm1_eq_false_of_lt`, witnessed at `d = 1, ε = 2` by `Papers.arxiv_2403_09080.algorithm1_lt_counterexample`). Under the regime `d ≥ ε` (consistent with the paper's `η ≫ ε` assumption at `main.tex:206, 225` and satisfied by all Section 4 benchmarks `d ∈ {8, 16, 32, 64, 128}, ε = 5`), Algorithm 1 breaks COA security as formalized in `coaGame_deterministicAlg1_advantage_ge`, `coaGame_randomAlg1_advantage_ge`, and `coaGame_deterministicAlg1_of_two_mul_le`. Furthermore, the direct subspace-rank distinguisher `Papers.arxiv_2403_09080.rankAttack` (`finrank > ε`) breaks COA security for **all** positive dimensions `d, ε ≥ 1`, including `d < ε` (`Papers.arxiv_2403_09080.coaGame_rankAttack_advantage_ge`, `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_all_params`).

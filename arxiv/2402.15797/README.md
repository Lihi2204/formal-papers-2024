# Gait-Based Privacy Protection for Smart Wearable Devices (`arXiv:2402.15797`)

Lean 4 formalization of the mathematical constructions, correctness analyses, and security analyses in *"Gait-Based Privacy Protection for Smart Wearable Devices"* (`arXiv:2402.15797`). All proofs in `Papers.arxiv_2402_15797` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

**Scope summary:** All formalizable mathematical definitions, algebraic identities, Algorithm 1 preprocessing, and BBE decryption correctness from Sections III.B–III.D and IV.B.1 are formalized in full. The Section IV.A IND-CPA security claim for SOT (`main.tex:491-494`, referencing Definition 1 at `main.tex:469-472`) does not hold as stated and is formally refuted under both fixed-position and fresh-random-position readings (see `## Refuted Key Results`). The Section III.D / IV.B.2 BBE selective-ID security game and DBDH reduction contain two statement discrepancies in Stage 2 that are witnessed by compiling counterexamples and repaired sharply to obtain full concrete and asymptotic DBDH security reductions (see `## Formalization Notes`). Empirical neural-network training, dataset accuracy benchmarks, and Raspberry Pi runtime measurements (Section V) are outside theorem-proving scope.

## Source & Attribution

- **Title**: *Gait-Based Privacy Protection for Smart Wearable Devices*
- **Author(s)**: Yu Su, Yongjiao Li, Zhu Cao
- **Copyright**: Copyright © 2024 Yu Su, Yongjiao Li, Zhu Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15797v1 (`arXiv:2402.15797v1`); DOI: https://doi.org/10.1109/JIOT.2023.3296650
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Unnumbered proposition in Section IV.A (`main.tex:491-494`, `arXiv:2402.15797`)** — SOT IND-CPA security claim (Equation (31), claiming SOT satisfies Definition 1, `main.tex:469-494`; referred to here as Proposition IV.A (main.tex:492)): Refuted by `Papers.arxiv_2402_15797.not_sotIndCPASecure_fixedPos` (constant guessing advantage `1/2` under Section III.C's fixed secret-key insertion position `p`, `main.tex:298-314`) and `Papers.arxiv_2402_15797.not_sotIndCPASecure_randomPos` (guessing advantage at least `1 / (2 * (n + 3))` even under Section IV.A's fresh uniform position `p` per encryption, `main.tex:491`), paired with the concrete joint non-vacuity witness `Papers.arxiv_2402_15797.sot_refutation_nonvacuity` (`n = 600`).

Downstream results not formalized (depend on refuted Section IV.A IND-CPA security claim): no downstream results in the paper depend on SOT IND-CPA security (the algebraic SOT matching identities, multi-parameter SOT extension, Algorithm 1 preprocessing, BBE correctness, and the BBE-to-DBDH security reduction are logically independent and formalized in full).

## Formalization Notes

1. **Section IV.A — SOT IND-CPA security analysis (`main.tex:454-496`, `arXiv:2402.15797`):**
   - The analysis in `main.tex:477-494` bounds the probability that two SOT encryptions are literally equal as `(1 / (n + 3)) * (1 / 2) * (2⁻λ)² = (1 / (n + 3)) * 2^{-(2λ + 1)}` (verified algebraically in `sot_collision_prob_eq` and numerically for `λ = 128, n = 600` in `sot_collision_prob_benchmark_bounds`).
   - However, because `M ∈ O(n + 3)` is an invertible isometry and multiplying by a fresh positive scalar `α > 0` preserves the unit-normalized direction `v / ‖v‖` (`unitNormalize`), a single-query adversary `sotCollinearityAdversary` querying `Enc_sk(0)` and submitting `(0, e₀)` distinguishes `B = 0` from `B = 1` without requiring ciphertext equality.
   - Under Section III.C's fixed secret-key position `p` (`main.tex:314`), `unitNormalize_sotEncrypt_eq_iff` gives win probability `1` and guessing advantage `1/2` (`sotCPAGameFixedPos_collinearity_advantage`, `Papers.arxiv_2402_15797.not_sotIndCPASecure_fixedPos`).
   - Even if `p` is freshly drawn uniformly from `{1, …, n + 3}` on every encryption (`main.tex:491`), `sotExtendRef p a 0` has `2` nonzero entries while `sotExtendRef p a e₀` has `4` nonzero entries (`unitNormalize_sotEncrypt_basis_ne_zero`), yielding guessing advantage at least `1 / (2 * (n + 3))`, which is non-negligible for any polynomially bounded template dimension `n` (`sotCPAGameRandomPos_collinearity_advantage_ge`, `Papers.arxiv_2402_15797.not_sotIndCPASecure_randomPos`).
   - Joint satisfiability of all standing and local hypotheses of both refutations on the paper's benchmark template dimension `n = 600` is witnessed by `Papers.arxiv_2402_15797.sot_refutation_nonvacuity`.

2. **Section III.D & Section IV.B.2 — BBE Stage-2 query restriction and reduction simulation (`main.tex:353,530-540`, `arXiv:2402.15797`):**
   - **Clarified Stage-2 query restriction (`main.tex:353,530`):** Because decryption succeeds whenever `⟨w, z⟩ = 0` (`main.tex:412`), permitting private-key queries with `⟨w*, z⟩ = 0` in Stage 2 allows a single-query adversary (`bbeLiteralZeroQueryAdversary`, querying `z = 0`) to decrypt any challenge ciphertext and win with probability `1` (guessing advantage `1/2`, proved in `bbeLiteralSelectiveExperiment_broken` and `bbeLiteralAdvantage_zeroQuery_eq_half`). The standard selective-ID restriction is `⟨w*, z⟩ ≠ 0`.
   - **Clarified Stage-2 simulator exponent (`main.tex:533,540`):** With the literal formula `t = η⁻¹ φ₃ + t'`, the simulated key component `sk₁` in `main.tex:533` differs from the real key component `D` by `((1 - ⟨w*, z⟩) * φ₂ * φ₃) • g` (`bbeLiteralSimSK1_sub_real`), which is nonzero both when `⟨w*, z⟩ = 0` and whenever `⟨w*, z⟩ ≠ 1` and `φ₂ φ₃ ≠ 0` (`bbeLiteralSimSK1_counterexamples`).
   - **Sharp repair:** Enforcing `⟨w*, z⟩ ≠ 0` in the key oracle (`bbeKeyOracle`), sampling `η ∈ (ZMod q)ˣ`, and setting `t = (η * ⟨w*, z⟩)⁻¹ * φ₃ + t'` (`bbeSimSKDet`, `bbeToDBDH`) yields exact algebraic simulation (`bbeSimMPK_eq`, `bbeSimSKDet_eq`, `bbeSimCT_eq`), pointwise oracle equivalence (`eval_bbeSimKeyOracle_eq`), exact random-world one-time-pad hiding (`eval_dbdhRandomExperiment_bbeToDBDH`), exact unit-scalar advantage equality (`bbeUnitsAdvantage_eq_dbdhUnitsAdvantage`), the concrete full-`ZMod q` bound `Adv_A^BBE ≤ Adv_{B(A)}^DBDH + 3 / q` (`bbeAdvantage_le_dbdhAdvantage_add`), and asymptotic selective-ID security from `Cslib.Crypto.PairingGroupFamily.DecisionBDH` (`bbe_selective_secure_of_dbdh`).

3. **Group notation & scalar sampling conventions:**
   - Following `Cslib.Crypto.PairingGroupFamily`, prime-order pairing groups `G` and `GT` are written additively as `ZMod q`-modules (`g ^ a` is `a • g`, `C_I · e₁⁻¹ · e₀` is `ct.cMsg - e₁ + e₀`).
   - When `(β, r, s)` and `(φ₁, φ₂, φ₃)` are sampled from `(ZMod q)ˣ`, the simulated and real BBE views are identically distributed (`eval_dbdhRealUnitsExperiment_bbeToDBDH`). When sampled from all of `ZMod q` (matching `main.tex:375,391,396` and `Cslib.Crypto.dbdhRealExperiment`), coupling on the nonzero event `((ZMod q)ˣ)³` yields statistical distance at most `1 - (1 - 1/q)³ ≤ 3 / q`, which is at most `6 · 2⁻λ` (negligible in `λ`) when `p` has bit-length at least `λ` (`2 ^ (λ - 1) ≤ p`).

4. **ABLSTM & empirical sections:**
   - Section III.B's ABLSTM architecture equations (`main.tex:128-262`, compiled Eqs. (1)–(10), LaTeX labels `eq:1`–`eq23`) and their analytic well-posedness properties are formalized in `ABLSTM.lean`. Section V reports empirical PyTorch accuracy and hardware timing benchmarks and contains no formal mathematical theorems.

## Modules & Main Declarations

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2402.15797/ABLSTM.lean` | §III.B (`128-262`) | `GaitSignal`, `segmentChannel`, `lstmStep`, `lstm_gates_mem_Ioo`, `lstmStep_hidden_abs_lt_one`, `blstmFeature`, `softmax`, `sum_softmax_eq_one`, `scaledDotProductAttention`, `fcClassifier`, `crossEntropyLoss`, `crossEntropyLoss_oneHot_nonneg` |
| `Papers/arxiv-2402.15797/SOT.lean` | §III.C (`264-335`), Alg. 1 (`422-445`), §IV.A (`454-496`) | `templateDist`, `inner_expandRef_expandIdf`, `sotEncrypt`, `sot_inner_encrypted`, `sot_match_iff`, `sotEncrypt_apply_last`, `sotMulti_inner_encrypted`, `algo1Preprocess`, `algo1_inner_eq_zero_iff`, `algo1_sot_encrypted_inner_eq_zero_iff`, `sotCPAGame`, `not_sotIndCPASecure_fixedPos`, `not_sotIndCPASecure_randomPos`, `sot_refutation_nonvacuity` |
| `Papers/arxiv-2402.15797/BBE/Basic.lean` | §III.D (`367-416`), §IV.B.1 (`501-507`) | `BBEMPK`, `BBEMSK`, `BBESK`, `BBECiphertext`, `bbeSetupDet`, `bbeKeyGenDet`, `bbeEncryptDet`, `bbeDecrypt`, `bbeSetup`, `bbeKeyGen`, `bbeEncrypt`, `bbeDecrypt_bbeEncryptDet`, `bbe_correct`, `bbeDecrypt_ne_of_dotProduct_ne_zero`, `symPair`, `bbe_correctness_witness` |
| `Papers/arxiv-2402.15797/BBE/Security.lean` | §III.D Def. 2 (`347-384`), §IV.B.2 (`509-568`) | `BBESelectiveAdversary`, `bbeLiteralSelectiveExperiment_broken`, `bbeLiteralAdvantage_zeroQuery_eq_half`, `bbeLiteralSimSK1_sub_real`, `bbeLiteralSimSK1_counterexamples`, `bbeToDBDH`, `eval_bbeSimKeyOracle_eq`, `eval_dbdhRandomExperiment_bbeToDBDH`, `bbeUnitsAdvantage_eq_dbdhUnitsAdvantage`, `bbeAdvantage_le_dbdhAdvantage_add`, `bbe_selective_indistinguishable_of_dbdh_class`, `bbe_selective_secure_of_dbdh`, `bbe_selective_indistinguishable_of_dbdh`, `bbe_security_nonvacuity` |
| `Papers/arxiv-2402.15797.lean` | Top-level export | Re-exports all four submodules |

## Upstream Dependencies Reused

- **Mathlib**: `EuclideanSpace`, `Matrix.orthogonalGroup`, `Real.sigmoid`, `Real.tanh`, `ZMod`, `LinearMap` bilinear maps, `PMF`.
- **Cslib**: `Cslib.Crypto.Negligible`, `Cslib.Probability.PMF.uniformOfFintype`.
- **CslibFrontier**: `Cslib.Crypto.Game`, `Cslib.Crypto.Game.guessingAdvantage`, `Cslib.Crypto.Game.Indistinguishable`, `Cslib.Crypto.Game.uniform_bool_bind_map_beq_const`, `Cslib.Crypto.PairingGroupFamily`, `Cslib.Crypto.dbdhRealExperiment`, `Cslib.Crypto.dbdhRandomExperiment`, `Cslib.Crypto.dbdhAdvantage`, `Cslib.Crypto.PairingGroupFamily.DecisionBDH`, `Cslib.Crypto.uniformOfFintype_bind_smul_add`, `Cslib.Crypto.not_negligible_const`, `Cslib.Crypto.negligible_geometric`, `Cslib.OracleComp`, `Cslib.ProbOracleComp`, `Cslib.ProbOracleComp.run`.

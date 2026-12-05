module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Kumar, Harshdeep Singh, Indivar
   Gupta, Ashok Ji Gupta, "Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of
   Operation", arXiv:2408.04490 (v1), https://arxiv.org/abs/2408.04490. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04490.SecurityGames
public import Papers.arxiv_2408_04490.StringTransformations
public import Papers.arxiv_2408_04490.SebqScheme
public import Papers.arxiv_2408_04490.SecurityAnalysis
public import Papers.arxiv_2408_04490.LeftOrRightSecurity
public import Papers.arxiv_2408_04490.TildeSebqSecurity
public import Papers.arxiv_2408_04490.ComplexityAndSecurityLevel

/-!
# Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation

Formalization in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Satish Kumar, Harshdeep Singh, Indivar Gupta, and Ashok Ji Gupta, *Symmetric Encryption Scheme
Based on Quasigroup Using Chained Mode of Operation* (`arXiv:2408.04490v1`,
`https://arxiv.org/abs/2408.04490`).

## Scope

This formalization covers all mathematical definitions, constructions, security experiments,
complexity bounds, and threshold propositions across Sections 1–5 of `arXiv:2408.04490v1`
(`interactnlmsample.tex`):
- **Section 1.2** (`Papers.arxiv_2408_04490.SecurityGames`): finite-depth adaptive oracle
  programs, symmetric encryption schemes (`SymmEncScheme`, `SymmEncScheme.Correct`), IND-CPA,
  IND-CCA, LOR-CPA, and LOR-CCA security experiments and advantages, and 1-decryption-query
  IND-CCA attacks against CBC (`cbcScheme`) and CTR (`ctrScheme`) achieving advantage `1`.
- **Section 2** (`Papers.arxiv_2408_04490.StringTransformations`, built on
  `PaperLib.Combinatorics.LatinSquare.Basic` and
  `PaperLib.Combinatorics.LatinSquare.Enumeration`): quasigroups and left-division
  parastrophes (`\ref{eq:parastropheofQ}`), the non-associative order-5 example
  (`\ref{table:quasigroup}`), Shao–Wei exact enumeration formulas for Latin squares and Latin
  rectangles (`\ref{eq:latinsquare}`, `\ref{eq:lainsquare1}`), Dénes–Keedwell lower and
  Brégman–Minc upper bounds (`\ref{eq:boundsonlatinsquare}`), exact small-order counts `L(1)–L(4)`
  (`\ref{table:latinsquare}`), the $\mathfrak{e}$- and $\mathfrak{d}$-transformations
  (`\ref{def:e-transformation}`, `\ref{def:d-transformation}`), and mutual inversion and
  bijectivity (`\ref{thm:useofstringtrans}`).
- **Section 3** (`Papers.arxiv_2408_04490.SebqScheme`): key generation (`sebqKeygen`) and key
  space cardinality `|SebqKey k| = L(2^k)`, intermediate maps $E_*$ (`\ref{eq:encryptionmap}`)
  and $D_\backslash$ (`\ref{dec_sub}`), chained encryption and decryption (`sebqEncryptWithIV`,
  `sebqDecryptWithIV`), 2D state-table algorithms (`\ref{algo:encscheme}` Algorithm 5 and Section
  `\ref{dec_sub}` Algorithm 6) proved equivalent to `eTransform` and `dTransform`, probabilistic
  scheme `sebqScheme`, decryption correctness (`sebqScheme_correct`), and concrete non-associative
  witnesses on $\mathbb{F}_2^2$ and `Fin 5`.
- **Section 4.1 (IND-CPA & IND-CCA2)** (`Papers.arxiv_2408_04490.SecurityAnalysis`):
  repeated-message IND-CPA attacks (`\ref{thm:indcpa}`, Bullet 1) under chosen IV
  (`sebqChosenIVCpa_adv_eq_one`) and uniform random IV (`sebqRepeatedCpa_adv_eq`,
  `sebqRepeatedCpa_adv_tendsto`); non-repeated-message IND-CPA security for `(l = 1, n = 1)`
  (`sebq_indcpa_nonrepeated`, `\ref{thm:indcpa}` Bullet 2) paired with Erratum 5 zero-query
  counterexamples for `l ≥ 2` and `n ≥ 2` (`sebqMultiBlockZeroQueryCpa_adv_pos`,
  `sebqMultiBlockOneBitCpa_adv_eq_one`, `sebqMultiIvZeroQueryCpa_adv_eq_one`); and IND-CCA2
  insecurity (`\ref{prop:indcca}`) for single-block (`sebqIndCca_adv_eq_one`) and general
  `k ≥ 1, l ≥ 1, n ≥ 1` (`sebqMultiBlockIndCca_adv_eq_one`).
- **Section 4.1 (Left-or-Right Reductions)** (`Papers.arxiv_2408_04490.LeftOrRightSecurity`):
  adaptive program combinators (`OracleProg.bind`, `OracleProg.mapQuery`), exact IND-to-LOR
  reductions (`indCpaToLorCpa`, `indCcaToLorCca`) preserving advantage identically, and SEBQ
  LOR-CCA / LOR-CPA insecurity corollaries (`sebqLorCca_adv_eq_one`,
  `sebqMultiBlockLorCca_adv_eq_one`, `sebqRepeatedLorCpa_adv_eq`, `interactnlmsample.tex` l. 941).
- **Section 4.1 ($\widetilde{\mathrm{SEBQ}}$ & Authenticated Repair)**
  (`Papers.arxiv_2408_04490.TildeSebqSecurity`): Algorithm `\ref{se_trans}` (`tildeSebqScheme`,
  `tildeSebqScheme_correct`), Erratum 2 IND-CCA and LOR-CCA attacks for all `k₀ : ℕ`
  (`tildeSebqScheme_indCca_adv_eq_one`, `tildeSebqMultiBlockCca_adv_eq_one`), zero-query IND-CPA
  break on unkeyed `tildeSebqScheme` (`tildeSebq_zeroQuery_indCpa_adv_eq_one`), and Encrypt-then-MAC
  (`repairedTildeSebqScheme`) reducing IND-CCA / LOR-CCA security to MAC unforgeability plus
  IND-CPA of the inner scheme (`repairedTildeSebqScheme_indCca_bound`,
  `repairedTildeSebqScheme_lorCca_bound`); full IND-CCA security additionally requires an
  IND-CPA-secure inner scheme.
- **Section 5** (`Papers.arxiv_2408_04490.ComplexityAndSecurityLevel`): cost-instrumented
  evaluators (`sebqEncTableWithOps`, `sebqDecTableWithOps`) and exact operation-count theorems
  (`sebqEnc_exact_ops_match`, `sebqDec_exact_ops_match`), stated operation formulas
  (`\ref{prop:number of operation for enc scheme}`, `\ref{prop:operationfor decryption}`) and
  $\mathcal{O}(nl)$ linear bounds, analysis of the 64-bit plaintext / 16-bit IV count, and the
  128-bit and 256-bit security thresholds (`\ref{prop:securitylevel}`, `\ref{prop:256security}`).

Empirical NIST Statistical Test Suite and bit-avalanche tables in Sections 4.2–4.3 (`Tables 3–9`)
are experimental statistical benchmarks rather than mathematical theorems and are not formalized.
In Table 2 (`\ref{table:latinsquare}`), exact Latin square counts `L(1) = 1`, `L(2) = 2`,
`L(3) = 12`, and `L(4) = 576` are proved in Lean, while literature values for `m = 5, …, 10` are
not re-tabulated; the Dénes–Keedwell lower bound and Brégman–Minc upper bound are proved in full
generality for all `m`.

## Main declarations

- **Security games & CBC/CTR attacks** (`SecurityGames`): `OracleProg`, `OracleProg.run`,
  `OracleProg.runWithState`, `OracleProg.queryCount`, `OracleProg.encQueries`,
  `OracleProg.decQueries`, `SymmEncScheme`, `SymmEncScheme.Correct`, `IndCpaAdversary`,
  `indCpaExp`, `indCpaAdv`, `IndCcaAdversary`, `indCcaExp`, `indCcaAdv`, `LorCpaAdversary`,
  `lorCpaExp`, `lorCpaAdv`, `LorCcaAdversary`, `lorCcaExp`, `lorCcaAdv`, `BlockCipher`,
  `xorBlockCipher`, `cbcScheme`, `cbcScheme_correct`, `cbcIndCcaAdv`, `cbcIndCca_adv_eq_one`,
  `ctrScheme`, `ctrScheme_correct`, `ctrIndCcaAdv`, `ctrIndCca_adv_eq_one`.
- **Quasigroups, enumeration & string transformations** (`StringTransformations`):
  `quasigroupOp`, `quasigroupParastrophe`, `quasigroup_parastrophe_iff`,
  `quasigroup_parastrophe_left_inv`, `quasigroup_parastrophe_right_inv`,
  `parastropheLatinSquare`, `table1Quasigroup`, `table1Parastrophe`,
  `table1Parastrophe_eq_ldiv`, `table1Quasigroup_not_associative`, `shaoWei_latinSquare_count`,
  `shaoWei_latinRectangle_count`, `denesKeedwell_latinSquare_lower`,
  `bregman_latinSquare_upper`, `latinSquare_count_one`..`latinSquare_count_four`, `eStep`,
  `xorTail`, `xorTailEquiv`, `xorTail_involutive`, `eFold`, `eVecAux`, `eVec`, `eTransform`,
  `eTransformText`, `gStep`, `dFold`, `gVecAuxLit`, `dVecLit`, `dTransformLit`,
  `dTransformLit_counterexample`, `gVecAux`, `dVec`, `dTransform`, `dTransformText`,
  `dTransform_eTransform`, `eTransform_dTransform`, `dTransformText_eTransformText`,
  `eTransformText_dTransformText`, `eTransformTextPerm`, `dTransformTextPerm`,
  `dTransformTextPerm_eq_symm`.
- **SEBQ construction & correctness** (`SebqScheme`): `sebqEncStep`, `sebqDecStep`,
  `sebqDecStep_sebqEncStep`, `sebqEncStep_sebqDecStep`, `sebqEncryptWithIV`,
  `sebqDecryptWithIV`, `sebqEncryptWithIV_bijective`, `sebqDecryptWithIV_bijective`,
  `sebqDecryptWithIV_sebqEncryptWithIV`, `sebqEncryptWithIV_sebqDecryptWithIV`,
  `sebqEncColumn`, `sebqEncTable`, `sebqEncTable_eq_eTransform`, `sebqDecColumn`, `sebqDecTable`,
  `sebqDecTable_eq_dTransform`, `sebqDecTable_sebqEncTable`, `SebqKey`, `SebqPlaintext`,
  `SebqCiphertext`, `sebqKeygen`, `sebqEnc`, `sebqDec`, `sebqScheme`, `sebqScheme_correct`,
  `sebqKeySpace_card`, `sebqSampleQuasigroup2`, `sebqSampleQuasigroup2_not_associative`,
  `sebqSampleQuasigroup2_roundtrip`, `table1Quasigroup_roundtrip`.
- **SEBQ IND-CPA & IND-CCA2 analysis** (`SecurityAnalysis`): `sebqChosenIVScheme`,
  `sebqChosenIVScheme_correct`, `sebqChosenIVCpaAdv`, `sebqChosenIVCpa_adv_eq_one`,
  `sebqRepeatedCpaAdv`, `sebqRepeatedCpa_adv_eq`, `sebqRepeatedCpa_adv_tendsto`,
  `OracleProg.QueriesAvoid`, `OracleProg.AllLeaves`, `NonRepeatedSingleBlockCpaAdv`,
  `swapColsKey`, `swapColsEquiv`, `sebq_indcpa_nonrepeated`, `sebqMultiBlockZeroQueryCpaAdv`,
  `sebqMultiBlockZeroQueryCpa_adv_eq`, `sebqMultiBlockZeroQueryCpa_adv_pos`,
  `sebqMultiBlockOneBitCpaAdv`, `sebqMultiBlockOneBitCpa_adv_eq_one`,
  `sebqMultiIvZeroQueryCpaAdv`, `sebqMultiIvZeroQueryCpa_adv_eq_one`, `sebqIndCcaAdv`,
  `sebqIndCca_adv_eq_one`, `sebqMultiBlockIndCcaAdv`, `sebqMultiBlockIndCca_adv_eq_one`.
- **Left-or-Right reductions & SEBQ LOR corollaries** (`LeftOrRightSecurity`):
  `OracleProg.bind`, `OracleProg.mapQuery`, `indCpaToLorCpa`, `indCpaToLorCpa_encQueryBound`,
  `lorCpaAdv_indCpaToLorCpa`, `indCcaToLorCca`, `indCcaToLorCca_encQueryBound`,
  `indCcaToLorCca_decQueryBound`, `lorCcaAdv_indCcaToLorCca`, `sebqLorCcaAdv`,
  `sebqLorCca_adv_eq_one`, `sebqMultiBlockLorCcaAdv`, `sebqMultiBlockLorCca_adv_eq_one`,
  `sebqRepeatedLorCpaAdv`, `sebqRepeatedLorCpa_adv_eq`, `sebqRepeatedLorCpa_adv_tendsto`.
- **Transformed $\widetilde{\mathrm{SEBQ}}$ & Encrypt-then-MAC repair** (`TildeSebqSecurity`):
  `uniformIVPMF`, `tildeSebqScheme`, `tildeSebqScheme_correct`, `tildeSebqScheme_indCca_adv_eq_one`,
  `tildeSebqScheme_lorCca_adv_eq_one`, `tildeSebqMultiBlockCcaAdv`,
  `tildeSebqMultiBlockCca_adv_eq_one`, `tildeSebqMultiBlockLorCca_adv_eq_one`,
  `tildeSebqZeroQueryCpaAdv`, `tildeSebq_zeroQuery_indCpa_adv_eq_one`, `repairedTildeSebqScheme`,
  `repairedTildeSebqScheme_correct`, `repairedToTildeCpaAdv`,
  `repairedToTildeCpaAdv_encQueryBound`, `repairedMacForgeProb`,
  `repairedTildeSebqScheme_indCca_bound`, `repairedTildeSebqScheme_lorCca_bound`.
- **Complexity & security thresholds** (`ComplexityAndSecurityLevel`): `sebqQuasigroupOps`,
  `sebqBlockXorOps`, `sebqBitXorOps`, `sebqExactBlockOps`, `sebqExactBitOps`, `paperEncOps`,
  `paperDecOps`, `paperTotalOps`, `sebqEncTableWithOps`, `sebqDecTableWithOps`,
  `sebqEnc_exact_ops_match`, `sebqDec_exact_ops_match`, `sebqEnc_exact_total_ops_match`,
  `sebqDec_exact_total_ops_match`, `sebqDecTableWithOps_sebqEncTableWithOps`,
  `paperEncOps_linear_bound`, `paperTotalOps_linear_bound`, `paperEncOps_128bit_params`,
  `paperEncOps_256bit_params`, `paperEncOps_one_block_lt_exact`, `paperEncOps_64bit_discrepancy`,
  `sebqExact_64bit_discrepancy`, `pow128_le_denesKeedwellLower_mul_380`,
  `pow128_le_latinSquare_count_mul_380`, `latinSquare_count_mul_380_lt_pow128_of_le_nine`,
  `prop_securitylevel_counterexample_eleven`, `prop_securitylevel_128_sharpness_and_counterexample`,
  `latinSquare_count_mul_380_lt_pow256_of_le_twelve`, `pow256_le_denesKeedwellLower_mul_380`,
  `pow256_le_latinSquare_count_mul_380`, `pow256_le_latinSquare_count_mul_256bit_ops`,
  `prop_256security_sharpness`.

## Source correspondence

- **Section 1.2** (`\label{algo:ind-cpa}`, LOR experiments, CBC & CTR
  IND-CCA propositions): `SecurityGames`.
- **Section 2** (`\label{sec:prelims}`,
  `\label{table:latinsquare}` orders `1–4`): `StringTransformations`.
- **Section 3** (`\label{sec:mobq}`,
  `\label{algo:encscheme}` Algorithm 5, Algorithm 6): `SebqScheme`.
- **Section 4.1**: `SecurityAnalysis`; LOR remark (`line 941`) and reductions:
  `LeftOrRightSecurity`; Algorithm `\label{se_trans}`, Eq. `\label{dec_oracle}`, and repair:
  `TildeSebqSecurity`.
- **Section 5** (`\label{sec:analysisof scheme}`, 64-bit operation example):
  `ComplexityAndSecurityLevel`.

## Formalization Notes

Five statement discrepancies in `arXiv:2408.04490v1` are accompanied by formal Lean
counterexamples and repaired or scoped theorems (see `README.md#formalization-notes`):
1. Reversed component composition in `\label{def:d-transformation}` item `(ii)`: disproved by
   `dTransformLit_counterexample` and repaired by `gVecAux` / `dTransform` in
   `StringTransformations.lean`.
2. Chosen-ciphertext vulnerability of unauthenticated $\widetilde{\mathrm{SEBQ}}$: disproved for
all `k₀ : ℕ` by `tildeSebqScheme_indCca_adv_eq_one`
   (`l = 1`), `tildeSebqMultiBlockCca_adv_eq_one` (`l = 2`), and their LOR-CCA corollaries (plus
   the 0-query IND-CPA break `tildeSebq_zeroQuery_indCpa_adv_eq_one`), with Encrypt-then-MAC
   reducing IND-CCA/LOR-CCA to MAC unforgeability plus inner IND-CPA in
   `repairedTildeSebqScheme_indCca_bound` (`TildeSebqSecurity.lean`).
3. Omitted single-block vector-update XORs in `\label{prop:number of operation for enc scheme}`
   (`paperEncOps_one_block_lt_exact`) and operation count `70` for 64-bit plaintext / 16-bit IV
   (`paperEncOps_64bit_discrepancy`, `sebqExact_64bit_discrepancy`), paired with exact
   cost-instrumented evaluators `sebqEncTableWithOps` and `sebqDecTableWithOps` in
   `ComplexityAndSecurityLevel.lean`.
4. Strict `m > 11` threshold in `\label{prop:securitylevel}` for 128-bit security: disproved at
   `m = 11` by `prop_securitylevel_counterexample_eleven` and repaired by
   `pow128_le_latinSquare_count_mul_380`
   (`∀ m ≥ 11, 2 ^ 128 ≤ LatinSquare.squareCount (Fin m) * 380`)
   in `ComplexityAndSecurityLevel.lean`.
5. Single-block single-IV `(l = 1, n = 1)` scope of `\label{thm:indcpa}` Bullet 2: the column-swap
   proof yields `indCpaAdv = 0` for `l = 1, n = 1` (`sebq_indcpa_nonrepeated`), whereas 0-query
   non-repeated adversaries already achieve positive IND-CPA advantage for `l ≥ 2` and `n ≥ 2`
   (`sebqMultiBlockZeroQueryCpa_adv_pos`, `sebqMultiBlockOneBitCpa_adv_eq_one`,
   `sebqMultiIvZeroQueryCpa_adv_eq_one`) in `SecurityAnalysis.lean`.
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

end

end Papers.arxiv_2408_04490

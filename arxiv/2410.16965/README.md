# Downtime Required for Bitcoin Quantum-Safety (`arXiv:2410.16965`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, block-packing optimization, cumulative and
throttled downtime lower bounds, Just-in-Time (JIT) quantum attack deadline analysis, and
post-quantum signature size comparisons from Jamie J. Pont, Joseph J. Kearney, Jack Moyler, and
Carlos A. Perez-Delgado, *"Downtime Required for Bitcoin Quantum-Safety"* (`arXiv:2410.16965`).

All theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), reusing `Cslib.Algorithms.Lean.BinPacking.IsPacking`
(`CslibFrontier.Algorithms.Lean.BinPacking.Basic`) for the bin-packing volume and counting
bounds. Non-mathematical narrative commentary in the source preprint (historical fork examples,
governance discussion, and external survey statistics) is outside the formal scope.

## Source & Attribution

- **Title**: *Downtime Required for Bitcoin Quantum-Safety*
- **Author(s)**: Jamie J. Pont, Joseph J. Kearney, Jack Moyler, Carlos A. Perez-Delgado
- **Copyright**: Copyright © 2024 Jamie J. Pont, Joseph J. Kearney, Jack Moyler, Carlos A. Perez-Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16965 (`arXiv:2410.16965v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2410_16965.lean`: top-level re-export umbrella for `Papers.arxiv_2410_16965`.
- `Papers/arxiv_2410_16965/BlockWeight.lean`: SegWit field scale factors and transaction weight
  accounting (Tables 2–3), multi-transaction upgrade block model, single-transaction batching
  optimality, exact per-block capacities and sharpness witnesses, and canonical bin-packing bridge
  to `Cslib.Algorithms.Lean.BinPacking.IsPacking`.
- `Papers/arxiv_2410_16965/DowntimeBounds.lean`: interleaved-block (`InterleavedSchedule`) and
  fractional-block (`FractionalBlockSchedule`) throttling models, mixed ECDSA/Schnorr
  convex-combination lower bounds, complete verification of all 16 Table 1 entries for the
  June 2024 Bitcoin UTXO set (`186,676,874` UTXOs), two-decimal rounding correspondence,
  partial Taproot adoption (`≤ 1%`), non-tightness witnesses, and Bitcoin-scale non-vacuity
  witnesses.
- `Papers/arxiv_2410_16965/JITAttack.lean`: quantum ECDSA gate-count and `1 kHz` key-recovery
  time (`65.536` seconds vs. `600`-second blocktime), post-BIP-16 mempool front-running model for
  JIT quantum attacks, and combined quantum-safe start-deadline theorems linking Section 2 and
  Section 4.
- `Papers/arxiv_2410_16965/ThrottlingAndSignatures.lean`: comparison of interleaved vs.
  fractional-block throttling (Footnote 2), regular-transaction latency slowdown under throttling,
  and NIST post-quantum signature size ratios and post-upgrade SegWit block capacities (Table 4).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`, `arXiv:2410.16965`) | Lean Declaration(s) in `Papers.arxiv_2410_16965` | Summary |
| :--- | :--- | :--- |
| §2 (`sec:jit`, `main.tex:84`) | `ecdsa256_quantum_gates`, `ecdsa256_crack_time_1kHz`, `ecdsa256_crack_time_lt_blockTime`, `ecdsa256_crack_time_lt_blockTime_of_clock_gt` | `256^2 = 65,536` gates; `65.536` s (`≈ 66` s) at `1 kHz` `< 600` s blocktime |
| §2 (`sec:jit`, `main.tex:74-86`) | `UTXOSpendEvent.jit_hijack_ignores_hidden_key`, `UTXOSpendEvent.jit_safe_requires_broadcast_before_arrival`, `jit_attack_256bit_1kHz_witness` | Post-BIP-16 hidden-key UTXOs remain JIT-hijackable after `T_Q`; JIT safety requires pre-`T_Q` broadcast |
| Abstract, §1, §2, §5 (`main.tex:36, 63-65, 86, 230-231`) | `quantum_safe_lead_time_ecdsa_2024`, `quantum_safe_lead_time_ecdsa_2024_from_jit_safety` | Combined JIT-safety lead-time deadline (`> 1,827.96` h / `> 76.16` d at `100%`, `> 7,311.83` h at `25%`) |
| §4, Tables 2–3 (`tab:weights`, `tab:tx`, `main.tex:130-164, 185`) | `SegWitTxBytes`, `singleInOutTx_rawBytes`, `singleInOutTx_weightUnits`, `singleInOutTx_metadataWU`, `singleInOutTx_table3_cumulative` | SegWit scale factors (`4, 1, 4, 4, 1, 4`), `163` bytes, `445` WU, cumulative `16, 18, 186, 362, 429, 445` |
| §4.1 (`main.tex:178-187`) | `UpgradeBlock.batchAll_weight_le`, `UpgradeBlock.oneInOneOut_tx_count_le`, `UpgradeBlock.oneInOneOut_tx_count_achievable`, `UpgradeBlock.ecdsa_block_capacity_le`, `UpgradeBlock.ecdsa_block_capacity_achievable_no_meta`, `UpgradeBlock.ecdsa_block_capacity_achievable_with_meta` | Single-tx 1-output batching optimality; `8,988` 1-in-1-out txs/block; `17,020` ECDSA UTXOs/block |
| §4, §4.2 (`main.tex:176, 182, 210`) | `UpgradeBlock.ecdsa_block_capacity_le_with_header`, `UpgradeBlock.schnorr_block_capacity_le_with_meta`, `UpgradeBlock.schnorr_block_capacity_achievable_with_meta`, `UpgradeBlock.schnorr_block_capacity_le_no_meta`, `UpgradeBlock.schnorr_block_capacity_achievable_no_meta` | Header-overhead non-tightness (`≤ 17,018`); Taproot Schnorr capacity `23,807` (with metadata) and `23,808` (metadata omitted) |
| §4.1–4.2 (`main.tex:185, 210`) | `UpgradeBlock.isPacking_marginalItems_of_valid_blocks`, `UpgradeBlock.linear_capacity_of_valid_blocks`, `UpgradeBlock.oneInOneOut_isPacking_count_le` | Canonical bin-packing bridge to `Cslib.Algorithms.Lean.BinPacking.IsPacking` |
| §3, §4.2, Table 1 (`tab:bandwidths`, `main.tex:90-112, 192-211`) | `InterleavedSchedule.mixed_hours_ge`, `FractionalBlockSchedule.mixed_hours_ge`, `interleaved_ecdsa_2024_table1`, `fractional_ecdsa_2024_table1`, `interleaved_schnorr_2024_table1`, `fractional_schnorr_2024_table1`, `table1_continuous_rounding_exact`, `partial_taproot_under_one_percent_hours` | Convex-combination mixed-UTXO bound, strict verification of all 16 Table 1 bounds under both throttling models, exact 2-decimal rounding match, `< 1%` Taproot bound |
| §3, §4 (`main.tex:117, 182, 185`) | `oneInOneOut_2024_min_blocks`, `realistic_header_ecdsa_2024_min_blocks`, `interleaved_ecdsa_2024_witness`, `interleaved_schnorr_2024_witness_with_meta`, `fractional_ecdsa_2024_quarter_witness` | Non-tightness witnesses (`20,770` and `10,970` blocks) and Bitcoin-scale schedule inhabitation witnesses |
| §5, Footnote 2 (`main.tex:224`) | `interleaved_ge_fractional_capacity`, `interleaved_strictly_beats_fractional_ecdsa_25pct`, `interleaved_strictly_beats_fractional_schnorr_25pct` | Interleaved full blocks dominate per-block fractional slices in the fixed-overhead weight model |
| §1, §3, §5 (`main.tex:61, 115, 228`) | `regularTimeMultiplier_half`, `regularTimeFractionalIncrease_inv`, `inv_k_lt_exact_fractional_increase`, `throttling_half_counterexample_to_exact_inv_k` | `50%` throttling doubles regular transaction time; exact `1 / (k - 1)` latency increase for `1/k` bandwidth |
| §5, Table 4 (`table:signatures`, `main.tex:237-260`) | `falcon_is_smallest_nist_pqc`, `falcon_gt_ten_times_ecdsa`, `dilithium_and_sphincsPlus_ratios`, `postUpgradeSingleTx_mono`, `postUpgrade_singleTx_capacities` | FALCON (`5,328` bits, `333/32 > 10×` ECDSA), Dilithium (`19,360` bits), SPHINCS+ (`62,848` bits), and post-upgrade SegWit block capacities |

## Formalization Notes

1. **Taproot Schnorr block count and metadata convention (Subsection 4.2, `main.tex:210`, `arXiv:2410.16965`)**:
   In Section 4 (`main.tex:180`), the authors simplify the single-transaction upgrade block by
   omitting the `34`-WU transaction metadata (Version `16` + Marker/Flag `2` + Lock time `16`),
   which does not change the ECDSA integer capacity (`⌊(4,000,000 - 176) / 235⌋ = ⌊(4,000,000 - 210) / 235⌋ = 17,020`).
   For Taproot Schnorr (`main.tex:210`), retaining `34`-WU metadata alongside `176`-WU output and
   `67`-WU aggregated witness yields `⌊(4,000,000 - 277) / 168⌋ = 23,807` UTXOs per block
   (`UpgradeBlock.schnorr_block_capacity_le_with_meta`), whereas omitting `34`-WU metadata yields
   `⌊(4,000,000 - 243) / 168⌋ = 23,808` UTXOs per block
   (`UpgradeBlock.schnorr_block_capacity_le_no_meta`).
   At `23,807` UTXOs per block, `7,841` blocks accommodate only
   `7,841 × 23,807 = 186,670,687 < 186,676,874` UTXOs (a shortfall of `6,187` UTXOs), as
   formally verified by `Papers.arxiv_2410_16965.schnorr_7841_blocks_insufficient_at_23807`;
   completing all `186,676,874` UTXOs requires `⌈186,676,874 / 23,807⌉ = 7,842` blocks (`1,307`
   hours exact, `schnorr_2024_min_blocks_with_meta`). Under the metadata-omitted capacity
   `23,808` UTXOs per block, the exact minimum is `7,841` blocks (`7,841 × 23,808 = 186,678,528`,
   `schnorr_2024_min_blocks_no_meta`). Under both conventions and both throttling models, every
   Taproot Schnorr entry in Table 1 (`1,306.80` hours / `54.45` days at `100%`, and the `25%`,
   `50%`, and `75%` entries) remains a strictly valid lower bound
   (`interleaved_schnorr_2024_table1`, `fractional_schnorr_2024_table1`), and matches the exact
   two-decimal rounding of the continuous relaxation `168 × 186,676,874 / (6 β (4,000,000 - 176))`
   (`table1_continuous_rounding_exact`).

2. **Regular-transaction latency increase under `1/k` bandwidth throttling (Section 5, `main.tex:228`, `arXiv:2410.16965`)**:
   Section 5 (`main.tex:228`) writes that allocating a `1/k` portion of Bitcoin's transaction
   bandwidth to upgrade transactions results in an unavoidable `1/k` increase in transaction
   times. When a fraction `β = 1/k` (`k > 1`) of bandwidth is allocated to upgrades, the
   remaining regular-transaction bandwidth fraction is `1 - 1/k = (k - 1)/k`, scaling regular
   transaction processing time by `1 / (1 - 1/k) = k / (k - 1) = 1 + 1 / (k - 1)`
   (`regularTimeFractionalIncrease_inv`). For every `k > 1`, the exact fractional increase
   `1 / (k - 1)` is strictly larger than `1 / k` (`inv_k_lt_exact_fractional_increase`); for
   instance, at `k = 2` (`50%` bandwidth), regular transaction time doubles (`+100%` increase,
   consistent with Section 1 `main.tex:61` and Section 3 `main.tex:115`) rather than increasing
   by `+50%` (`throttling_half_counterexample_to_exact_inv_k`). Thus the `1/k` figure holds
   strictly as a lower bound on the fractional increase, while `1 / (k - 1)` gives the exact
   scaling formula.

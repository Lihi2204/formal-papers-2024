module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Zahra Mobini, Hien
   Quoc Ngo, Michail Matthaiou, "Next Generation Multiple Access with Cell-Free Massive MIMO",
   arXiv:2408.14598 (v1), https://arxiv.org/abs/2408.14598. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14598.ChannelEstimationAndPrecoding
public import Papers.arxiv_2408_14598.UplinkDetection
public import Papers.arxiv_2408_14598.MultiAntennaAndPower

/-!
# Signal Processing in Cell-Free Massive MIMO Systems

Umbrella module re-exporting the three Section III formalization modules for Mohammadali Mohammadi,
Zahra Mobini, Hien Quoc Ngo, and Michail Matthaiou, *"Next Generation Multiple Access with
Cell-Free Massive MIMO"*, `arXiv:2408.14598v1`, under standard Lean axioms:

* `Papers.arxiv_2408_14598.ChannelEstimationAndPrecoding` — Section III.A (uplink pilot training,
  MMSE channel estimation, Gaussian estimate/error laws and independence, pilot contamination and
  Definition 8) and Section III.B (centralized and distributed downlink precoding: CZF, CB, NCB,
  ECB, FZF, PZF, PPZF).
* `Papers.arxiv_2408_14598.UplinkDetection` — Section III.C single-antenna UE four-level uplink
  detection hierarchy (Levels 4, 3, 2, and 1, Equations 18–27), C-MMSE optimality, complex Hermitian
  generalized Rayleigh quotient optimality of LSFD, and probabilistic Level-3/Level-2 bridge.
* `Papers.arxiv_2408_14598.MultiAntennaAndPower` — Section III.C multi-antenna UE ($L$ antennas)
  MMSE-SIC capacity bounds (Equations 28–30) and Section III.D downlink power control and energy
  efficiency optimization models (Equations 31–34).
-/

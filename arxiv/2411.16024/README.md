# Stealth Attacks Against Moving Target Defense for Smart Grid (`arXiv:2411.16024v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the DC state-estimation, moving target defense (MTD), stealth data injection attack (DIA), and spanning-tree countermeasure theory from Ke Sun, Iñaki Esnaola, and H. Vincent Poor, *"Stealth Attacks Against Moving Target Defense for Smart Grid"* (`arXiv:2411.16024v1`).

## Source & Attribution

- **Title**: *Stealth Attacks Against Moving Target Defense for Smart Grid*
- **Author(s)**: Ke Sun, Iñaki Esnaola, H. Vincent Poor
- **Copyright**: Copyright © 2024 Ke Sun, Iñaki Esnaola, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16024 (`arXiv:2411.16024v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All theoretical results in Sections II–IV and Appendices A–G of `arXiv:2411.16024v1` (Definitions 1–2, Lemmas 1–5, and Theorems 1–3), together with deterministic graph connectivity, spanning-tree optimality, and stealth attack witnesses on the 14-bus, 20-branch IEEE test system (Section V, Fig. 3 and Table 1).
- **Unformalized empirical simulations**: Monte Carlo detection-probability curves under additive white Gaussian noise and empirical minimum-spanning-tree weight experiments across larger IEEE benchmarks in Section V (Figs. 2 and 4, and Table 2) are numerical simulations rather than formal theorems.
- **Tacit well-posedness conventions made explicit**:
  1. WLS estimator well-posedness requires the normal matrix $\mathbf{H}^{\mathsf{T}} \mathbf{W} \mathbf{H}$ (and post-MTD $\mathbf{H}'^{\mathsf{T}} \mathbf{W} \mathbf{H}'$) to be nonsingular. Alongside general statements parameterized by `IsUnit (H'ᵀ * W * H').det`, we provide corollaries discharging nonsingularity automatically from network connectivity, nonzero post-MTD branch admittances ($b'_k \neq 0$), and strictly positive diagonal WLS weights ($W_{ii} > 0$).
  2. Following Eq. (10), the system Jacobian $\mathbf{H}$ keeps all $n + 1$ bus-injection rows while deleting the reference-bus column (bus `0`), matching the measurement dimension $m = (n + 1) + 2l$ in Lemmas 2, 3, and 4; `slackReduced_busSusceptance_eq` also establishes exact agreement with the $n \times n$ slack-reduced bus susceptance block of Eq. (11).

## Paper-to-Module Mapping

| Paper Item | Source Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Incidence & admittance matrices | §II-B, Eqs. (6)–(7) | `branchIncidenceMatrix`, `admittanceMatrix` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| Lemma 1 (unreduced Jacobian rank) | §II-B, Lemma 1 (`lemma:rank`), App. A | `rank_unreducedJacobian`, `rank_unreducedJacobian_flat` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| Reference-bus reduction & rank | §II-B, Eqs. (10)–(11) | `systemJacobian`, `slackReduced_busSusceptance_eq`, `rank_systemJacobian` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| Lemma 2 (branchwise sum) | §II-B, Lemma 2 (`lemma:N1`), App. B | `branchUnitJacobian`, `systemJacobian_eq_sum_branchUnitJacobian` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| WLS estimator & residual | §II-A, Eqs. (4)–(5) | `wlsGain`, `wlsResidual`, `l2NormSq_eq_euclid_norm_sq` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| Definition 1 (stealth attack) | §II-C, Def. 1 (`Def:S`) | `IsStealthAttack` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| Theorem 1 (range stealth attacks) | §II-C, Thm. 1 (`Theorem:Liu`) | `stealthAttack_of_mem_range`, `stealthAttack_of_systemJacobian` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| MTD admittance & Definition 2 | §II-D, Eqs. (16)–(17), Def. 2 (`Def:SMTD`) | `mtdAdmittance`, `mtdJacobian`, `IsMtdStealthAttack` | [`SystemModel.lean`](Papers/arxiv_2411_16024/SystemModel.lean) |
| Theorem 2 (Single-Branch MTD) | §III, Thm. 2 (`Theorem:2`), App. C | `singleBranchMTD_stealthAttack_of_ne_ref`, `singleBranchMTD_stealthAttack_of_eq_ref`, `singleBranchMTD_stealthAttack` | [`SingleBranchMTD.lean`](Papers/arxiv_2411_16024/SingleBranchMTD.lean) |
| Lemma 3 (zero protected branch flow) | §III, Lemma 3 (`lemma2`), App. D | `singleBranchMTD_flow_injection_eq_zero_blocks`, `singleBranchMTD_flow_injection_eq_zero` | [`SingleBranchMTD.lean`](Papers/arxiv_2411_16024/SingleBranchMTD.lean) |
| Theorem 3 (Multiple-Branch MTD) | §IV-A, Thm. 3 (`Theorem:3`), App. E | `multiBranchMTD_stealthAttack_of_forall_ne_ref`, `multiBranchMTD_stealthAttack_case2`, `multiBranchMTD_stealthAttack` | [`MultiBranchMTD.lean`](Papers/arxiv_2411_16024/MultiBranchMTD.lean) |
| Lemma 4 (zero protected flows) | §IV-A, Lemma 4 (`lemma3`), App. F | `multiBranchMTD_flow_injection_eq_zero_blocks`, `multiBranchMTD_flow_injection_eq_zero` | [`MultiBranchMTD.lean`](Papers/arxiv_2411_16024/MultiBranchMTD.lean) |
| Lemma 5 (spanning-tree defense) | §IV-B, Lemma 5 (`lemma4`), App. G | `not_forall_ne_ref_of_isSpanningTree`, `no_multiBranchMTD_attack_of_isSpanningTree`, `no_multiBranchMTD_attack_of_isSpanningTree_case2` | [`MultiBranchMTD.lean`](Papers/arxiv_2411_16024/MultiBranchMTD.lean) |
| Spanning-tree existence & minimality | §IV-B, Tables 1–2 | `exists_spanningTree_countermeasure`, `card_eq_of_isSpanningTree_countermeasure`, `min_card_of_connected_countermeasure` | [`MultiBranchMTD.lean`](Papers/arxiv_2411_16024/MultiBranchMTD.lean) |
| IEEE 14-bus MST & attack witness | §V, Fig. 3, Table 1 | `ieee14_mst_countermeasure_witness`, `ieee14_partial_mtd_attack_witness` | [`MultiBranchMTD.lean`](Papers/arxiv_2411_16024/MultiBranchMTD.lean) |

# On BASTA for Discrete-Time Queues (`arXiv:2410.05032`)

Lean 4 formalization of Muhammad El-Taha, *"On BASTA for Discrete-Time Queues"* (`arXiv:2410.05032`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Muhammad El-Taha, *"On BASTA for Discrete-Time Queues"* (`arXiv:2410.05032`, compiled source `main.tex`).

### 1. Theorem 3.1 (`thm:cov`, Section 3.1): Slot-Edge $\pi(B)$ vs. Pre-Arrival $\pi^A(B)$ in the Existence Equivalence

- **Source statement (`arXiv:2410.05032`, Section 3.1, Theorem 3.1)**:
  > Consider a discrete-time queueing system with any scheduling rule. For any set of states $B \in \mathcal{B}(S)$ assume that limits $\lambda$ and $\lambda(B)$ exist, then $\pi(B)$ exists if and only if $\pi^{PA}(B)$ exists, in which case
  > $$\lambda(B)\pi^{PA}(B) = \lambda\pi^A(B).$$

- **Note**:
  1. The equivalence clause writes $\pi(B)$ (the long-run frequency at slot edges $\tau$) in place of $\pi^A(B)$ (the long-run frequency seen at pre-arrival epochs $\tau^A_k -$), even though the conclusion relates $\pi^{PA}(B)$ to $\pi^A(B)$ and the proof compares $\lambda\pi^A(B)$ and $\lambda(B)\pi^{PA}(B)$ without reference to $\pi(B)$. As shown later in the paper (Corollary 3.4 and the remark after Lemma 3.5), slot-edge frequencies $\pi(B)$ and potential-arrival frequencies $\pi^{PA}(B)$ represent distinct observation epochs under `LAS-IA`, `LAS-DA`, and `LA-DF` scheduling, so the existence of $\pi(B)$ does not imply the existence of $\pi^{PA}(B)$.
  2. For the corrected equivalence between the existence of $\pi^A(B)$ and $\pi^{PA}(B)$, non-degeneracy hypotheses ($\lambda > 0$, $\lambda(B) > 0$, eventual positivity of $\sum_{u=1}^\tau \mathbf{1}\{Z(u^A -) \in B\}$, and $A(\tau^A_n)/n \to 1$ to control batch jumps at single slots) are required so that neither side of $\lambda(B)\pi^{PA}(B) = \lambda\pi^A(B)$ degenerates to zero while the other factor oscillates.

- **Lean counterexample (`Papers/arxiv-2410.05032/ErrataCounterexamples.lean`)**:
  `base4OscillatingLAS_IA` constructs a `LAS-IA` simple-arrival discrete-time queue with arrival rate $\lambda = 1 > 0$, state-$\{1\}$ arrival rate $\lambda(\{1\}) = 1 > 0$, and alternating slot-edge states $Z(u) = u \bmod 2$. Theorem `thm_cov_edge_exists_but_preArr_diverges` proves that $\pi(\{1\}) = 1/2$ exists, whereas the pre-potential-arrival averages $\tau^{-1}\sum_{u=1}^\tau \mathbf{1}\{Z(u^A -) = 1\}$ exceed $3/4$ at $\tau = 4^{2k+1} - 1$ and fall below $1/4$ at $\tau = 4^{2k+2} - 1$, so $\pi^{PA}(\{1\})$ does not exist.

- **Amended formalization (`Papers/arxiv-2410.05032/CovarianceASTA.lean`)**:
  - `thm_cov_identity` establishes $\lambda(B)\pi^{PA}(B) = \lambda\pi^A(B)$ whenever $\lambda, \lambda(B), \pi^A(B), \pi^{PA}(B)$ exist (with $A(\tau^A) \to \infty$ and $\sum_{u=1}^\tau \mathbf{1}\{Z(u^A -) \in B\} > 0$ eventually).
  - `thm_cov_preArrDist_of_arrDist`, `thm_cov_arrDist_of_preArrDist`, and `thm_cov_exists_arrDist_iff_exists_preArrDist` establish the forward transfer, converse transfer, and bidirectional equivalence between the existence of $\pi^A(B)$ and $\pi^{PA}(B)$ under $\lambda > 0$ and $\lambda(B) > 0$.

### 2. Lemma 3.5 (Section 3.1): Typographical Index in Proof Prose

- **Source statement (`arXiv:2410.05032v1`, Section 3.1, Lemma 3.5, `eq:las11`)**:
  > $$\pi^A(n) = \frac{1}{\alpha}\left[\alpha(n)(1-\beta(n))\pi(n) + \alpha(n+1)\beta(n+1)\pi(n+1)\right].$$

- **Note**:
  In the proof of Lemma 3.5, the final step writes $p(Z(\tau)=n+1 \mid Z(\tau-1)=n+1, N(\tau-)=1) = \beta(n)$ in prose where the displayed formula (`eq:las11`) and preceding sum use $\beta(n+1)$. The Lean formalization (`lem_ladf_pre_arrival` in `Papers/arxiv-2410.05032/BirthDeathQueue.lean`) follows the exact formula `eq:las11` with $\beta(n+1)$.

## Source & Attribution

- **Title**: *On BASTA for Discrete-Time Queues*
- **Author(s)**: Muhammad El-Taha
- **Copyright**: Copyright © 2024 Muhammad El-Taha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05032v1 (`arXiv:2410.05032v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, propositions, lemmas, theorems, and corollaries of `arXiv:2410.05032` under standard Lean axioms:

- **Discrete-time queueing trajectories & scheduling rules (`Defs.lean`)**: Formalizes the five scheduling regimes (`EAS`, `LAS-IA`, `LAS-DA`, `LA-AF`, `LA-DF`), sample-path trajectories recording slot-edge states $Z(\tau)$, slot-center states $Z(\tau - 0.5)$, potential pre-arrival states $Z(\tau^A -)$, arrival event epochs $\tau^A_n$, the Galois counting equivalence $n \le A(\tau^A) \iff \tau^A_n \le \tau$, the simple-arrival finite-sum identity, and asymptotic sample-path frequencies $\lambda, \lambda(B), \pi(B), \pi^A(B), \pi^{PA}(B), \pi^O(B)$.
- **Discrete-time covariance & ASTA characterization (`CovarianceASTA.lean`)**: Formalizes the discrete-time $Y = \lambda X$ composition limit, the covariance identity $\lambda(B)\pi^{PA}(B) = \lambda \pi^A(B)$ (Theorem 3.1), existence transfer between $\pi^A(B)$ and $\pi^{PA}(B)$, and necessary and sufficient conditions for discrete-time ASTA (Corollary 3.2).
- **BASTA across scheduling rules (`BASTAScheduling.lean`)**: Formalizes the probabilistic `LAA → LDA → LBA` hierarchy, BASTA at potential arrival epochs for any scheduling rule (Corollary 3.3), the identification of $\pi^A(n)$ with $\pi(n)$ for `EAS`, with $\pi(n) = \pi^O(n)$ for `LA-AF`, and with $\pi^O(n)$ for `LAS-IA` and `LAS-DA` (Corollary 3.4), together with explicit realizations across all five scheduling rules.
- **LA-DF & birth-death discrete-time queues (`BirthDeathQueue.lean`)**: Formalizes the `LA-DF` generalized birth-death pre-arrival formula and geometric-service specialization (Lemma 3.5), the birth-death detailed balance and normalization formula (`eq:bdg`), and the stationary pre-arrival distributions under both scheduling-rule boundary regimes $\beta(0) = 0$ (`LAS-DA`, `LA-AF`) and $\beta(0) = \beta$ (`EAS`, `LAS-IA`, `LA-DF`) (Theorem 3.6).
- **Source statement note (`## Formalization Notes` & `ErrataCounterexamples.lean`)**: Documents a statement discrepancy in Theorem 3.1 (`thm:cov`) pairing $\pi(B)$ instead of $\pi^A(B)$ with $\pi^{PA}(B)$ in the existence equivalence, accompanied by a compiling counterexample on a `LAS-IA` discrete-time queue.

## Source-to-Module Correspondence

| Paper Location (`arXiv:2410.05032`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2, Section 3.1 (Setup & Limits) | `Papers/arxiv-2410.05032/Defs.lean` | `SchedulingRule`, `QueueTrace`, `IsSchedulingConsistent`, `SimpleArrivalTrace.arrTimeHits_eq_sum_arrInd`, `HasArrivalRate`, `HasStateArrivalRate`, `HasEdgeDist`, `HasArrDist`, `HasPreArrDist`, `HasCenterDist` |
| Section 3.1, Theorem 3.1 (`thm:cov`) | `Papers/arxiv-2410.05032/CovarianceASTA.lean` | `tendsto_arrTimeHits_div`, `thm_cov_identity`, `thm_cov_preArrDist_of_arrDist`, `thm_cov_arrDist_of_preArrDist`, `thm_cov_exists_arrDist_iff_exists_preArrDist` |
| Section 3.1, Corollary 3.2 (`cor:astadisc`) | `Papers/arxiv-2410.05032/CovarianceASTA.lean` | `cor_astadisc_iff`, `cor_astadisc_tfae` |
| Section 3.1, `eq:LAA2`, `LAA`/`LDA`/`LBA` | `Papers/arxiv-2410.05032/BASTAScheduling.lean` | `HasLAA`, `HasLDA`, `HasLBA`, `laa_implies_lda`, `lda_implies_lba`, `lba_cond_prob_eq` |
| Section 3.1, Corollary 3.3 (`cor:basta1`) | `Papers/arxiv-2410.05032/BASTAScheduling.lean` | `cor_basta1` |
| Section 3.1, Corollary 3.4 (`cor:basta2`) | `Papers/arxiv-2410.05032/BASTAScheduling.lean` | `hasEdgeDist_shift_iff`, `cor_basta2_eas`, `cor_basta2_laAF`, `cor_basta2_las`, `exists_jointly_consistent_basta_trace` |
| Section 3.1, Lemma 3.5 (`eq:las11`, `eq:las12`) | `Papers/arxiv-2410.05032/BirthDeathQueue.lean` | `IsLADFStationary`, `lem_ladf_pre_arrival`, `lem_ladf_pre_arrival_const_arr`, `ladf_geom_service_isLADFStationary`, `ladf_geom_service_pre_arrival` |
| Section 3.2, `eq:bdg` & Theorem 3.6 (`thm:BD`) | `Papers/arxiv-2410.05032/BirthDeathQueue.lean` | `bdRatio`, `bdPreArrDist`, `bdPreArrDist_detailed_balance`, `bdPreArrDist_summable_and_tsum_eq_one`, `bdPreArrDist_unique_of_detailed_balance`, `thm_BD_lasDA_laAF`, `thm_BD_eas_lasIA_laDF`, `thm_BD_geom_service` |
| Section 3.1, Theorem 3.1 (`thm:cov`) note | `Papers/arxiv-2410.05032/ErrataCounterexamples.lean` | `base4OscillatingLAS_IA`, `thm_cov_edge_exists_but_preArr_diverges` |
| Root export | `Papers/arxiv-2410.05032.lean` | Re-exports all modules above |

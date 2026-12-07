# Simultaneous Information and Energy Transmission with Short Packets and Finite Constellations (`arXiv:2408.07807v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below pertain strictly to compiled source files of `arXiv:2408.07807v1` (*"Simultaneous Information and Energy Transmission with Short Packets and Finite Constellations"*, Sadaf ul Zuhra, Samir M. Perlaza, H. Vincent Poor, Mikael Skoglund). Each item documents a discrepancy in a literal source statement relative to the standing assumptions of the paper, pairs it with a compiling counterexample on genuine `NMXCode` or `LayeredCode` objects in [`Errata.lean`](Papers/arxiv_2408_07807/Errata.lean), and identifies the repaired formal statement.

---

### 1. Prefactor $(M - 1)$ in the DEP Converse Bound ($M \ge 3$)

- **Compiled location (`arXiv:2408.07807v1`)**: Theorem 3.1 (DEP inequality, `impossibility.tex`, lines 48–49) and Appendix Theorem 0.1 (`impossibility_proofs.tex`, lines 3–13).
- **Note**: The source states the constant-composition DEP lower bound as
  $$\epsilon \ge (M - 1)\,\mathrm{Q}\!\left(\sqrt{\frac{\sum_{\ell=1}^L n P_{\mathscr{C}}(x^{(\ell)}) |x^{(\ell)} - \bar{x}^{(\ell)}|^2}{2\sigma^2}}\right)$$
  for arbitrary $M$. In the proof of Appendix Theorem 0.1 (`impossibility_proofs.tex`, lines 25–26), the error probability $\mathbb{P}(\boldsymbol{Y} \notin \mathcal{D}_i \mid \boldsymbol{u}(i))$ is expanded as a sum of pairwise half-space probabilities over $j \ne i$, which is exact (and hence a valid lower bound) for $M = 2$, whereas for $M \ge 3$ the pairwise error half-spaces overlap and the sum upper-bounds (rather than lower-bounds) $\gamma_i(\mathscr{C})$. Consequently, $(M - 1)\mathrm{Q}(\cdots)$ can strictly exceed $1$ even though $\gamma(\mathscr{C}) \le 1$.
- **Counterexample (`Errata.lean`)**: `counterexample_dep_factor_m_ge_three` constructs a constant-composition $(4, 4, \{1, -1\})$-code at $\sigma = 20$ satisfying `IsNMEDCode` with $\epsilon = 1$ (and valid `IsFarthestNeighbor` map $x \mapsto -x$) where $3\,\mathrm{Q}(\sqrt{1/50}) > 1 \ge \gamma(\mathscr{C})$.
- **Amended statements (`Impossibility.lean`)**: `gaussianQ_le_avgDEP`, `impossibility_dep_lower`, and `impossibility_theorem` establish the single-pair Neyman–Pearson converse $\mathrm{Q}(\cdots) \le \gamma(\mathscr{C}) \le \epsilon$ for all $M \ge 2$, while `impossibility_dep_two` and `impossibility_theorem_two` retain the $(M - 1)$ factor specifically when $M = 2$.

---

### 2. Boundary Case $\delta = 1$ in the Constant-Composition Energy Upper Bound

- **Compiled location (`arXiv:2408.07807v1`)**: Theorem 3.1 (energy upper bound, `impossibility.tex`, lines 54–55).
- **Note**: Theorem 3.1 asserts $B \le e_{\mathscr{C}}$ for any constant-composition $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code without requiring $\delta < 1$. When $\delta = 1$, the EOP condition $\theta(\mathscr{C}, B) = \mathbf{1}_{\{e_{\mathscr{C}} < B\}} \le 1 = \delta$ holds for every $B \in \mathbb{R}$, including $B > e_{\mathscr{C}}$.
- **Counterexample (`Errata.lean`)**: `counterexample_energy_upper_delta_one` constructs a constant-composition $(2, 2, \{1, -1\})$-code satisfying `IsNMEDCode` with $\delta = 1$ and $B = e_{\mathscr{C}} + 1 > e_{\mathscr{C}}$.
- **Amended statements (`Impossibility.lean`)**: `impossibility_energy_upper` and `impossibility_theorem` explicitly include `hδ : δ < 1`.

---

### 3. Non-Strict Inequality in the Energy Quantile Index $j^+$

- **Compiled location (`arXiv:2408.07807v1`)**: Lemma 3.3 (`impossibility.tex`, lines 137–148) and its proof (`impossibility_proofs.tex`, lines 214–224); Theorem 4.1 (`achievability.tex`, lines 149–150); Appendix Lemma 0.10 (`lemmas_achievability.tex`, lines 266–276).
- **Note**: For distinct sorted codeword energies $\bar{e}_1 < \dots < \bar{e}_{M'}$, the source defines
  $$j^+ \triangleq \min\left\{j \in \{1,\dots,M'\} : \delta \le \frac{1}{M}\sum_{k=1}^j \sum_{i=1}^M \mathbf{1}_{\{e_i = \bar{e}_k\}}\right\}$$
  and concludes $B \le \bar{e}_{j^+}$. When $\delta < 1$ coincides exactly with an interior cumulative probability mass $\frac{1}{M}\sum_{k=1}^j \sum_{i=1}^M \mathbf{1}_{\{e_i = \bar{e}_k\}}$, the next energy threshold $B = \bar{e}_{j+1}$ still yields $\theta(\mathscr{C}, B) = \delta$, violating $B \le \bar{e}_{j}$ (and at $\delta = 1$, no upper bound on $B$ holds).
- **Counterexample (`Errata.lean`)**: `counterexample_quantile_energy_boundary` constructs a two-ring `LayeredCode` over $\{2, 1\}$ with $n = 1$, $M = 2$, $\bar{e}_0 = 2$, $\bar{e}_1 = 20$, $B = 20$, and $\delta = 1/2 < 1$, satisfying `IsNMEDCode` while $1/2 \le \text{energyCumProb } 0$ and $\text{sortedEnergy } 0 = 2 < 20$.
- **Amended statements (`Impossibility.lean`, `Achievability.lean`)**: `strictEnergyQuantileIdx` uses the strict threshold $\delta < \text{energyCumProb } j$ together with $\delta < 1$, proving $B \le \bar{e}_{j^+}$ in `energy_le_sortedEnergy_strictQuantile` and `lemma_b_achievable` (with `nonStrictEnergyQuantile_eq_zero_of_nonpos` confirming agreement at the first level whenever $\delta \le 0$).

---

### 4. Sign Reversal in Adjacent-Layer Amplitude Separation

- **Compiled location (`arXiv:2408.07807v1`)**: Section 4.3 (adjacent-layer amplitude separation, `achievability.tex`, lines 108–112).
- **Note**: Under the convention $A_1 > A_2 > \dots > A_C > 0$ (Section 4.1) and positive radii $r_c > 0$, the source writes $A_{c+1} - A_c \ge r_{c+1} + r_c$, which asks a negative quantity to dominate a positive quantity.
- **Counterexample (`Errata.lean`, `LayeredConstellation.lean`)**: `counterexample_amplitude_difference_sign` and `not_literal_eqAmplitudesDifference` refute the literal inequality on `LayeredFamilyParams 2` with $A = (2, 1)$ and $r = (1/4, 1/4)$.
- **Amended formulation (`LayeredConstellation.lean`)**: `LayeredFamilyParams.radial_sep` encodes the reversed sign $r_{c+1} + r_c \le A_c - A_{c+1}$ (with strict separation used in `mkLayeredCode` when closed disks on adjacent rings must be set-theoretically disjoint).

---

### 5. Omitted Intra-Layer Disk Disjointness (and $r_c \le 2A_c$) in the PSK Packing Bound

- **Compiled location (`arXiv:2408.07807v1`)**: Appendix Lemma 0.12 (`misc_lemmas_dep.tex`, lines 43–49), Appendix Lemma 0.6 (`lemmas_achievability.tex`, lines 97–103), and Theorem 4.1 (`achievability.tex`, line 146).
- **Note**: The source states $L_c \le \lfloor \pi / (2 \arcsin(r_c / (2 A_c))) \rfloor$ for any code in the layered family ${\sf C}(C, \boldsymbol{A}, \boldsymbol{L}, \boldsymbol{\alpha}, \boldsymbol{p}, \boldsymbol{r})$, relying solely on the radial ring separation condition (Section 4.3). That hypothesis only separates symbols on *different* rings; without requiring pairwise disjointness of decoding disks *within* each ring (`HasDisjointLayerDisks P`, together with $r_c \le 2 A_c$), a layered code using e.g. antipodal subsets of a larger ring still has pairwise disjoint codeword decoding regions while violating the packing inequality.
- **Counterexample (`Errata.lean`, `LayeredConstellation.lean`)**: `counterexample_lemma_lc_without_disjointness` / `exists_layeredCode_gt_packing_floor` exhibits a valid `LayeredCode 2 2 1 P` on a 4-PSK ring ($A_0 = 1$, $r_0 = 9/10 \le 2 A_0$) satisfying `IsNMEDCode` while $\lfloor \pi / (2 \arcsin(r_0 / (2 A_0))) \rfloor = 3 < 4 = L_0$.
- **Amended statements (`LayeredConstellation.lean`, `Achievability.lean`)**: `layer_symbol_count_le`, `lemma_achievable_rate_packing`, and `achievable_region_bounds` require explicit `HasDisjointLayerDisks P` and $r_c \le 2 A_c$ hypotheses.

---

### 6. Equality vs. Inequality in Constant-Composition Layered-Code EOP

- **Compiled location (`arXiv:2408.07807v1`)**: Appendix Lemma 0.9 (`lemmas_achievability.tex`, lines 238–244).
- **Note**: For a constant-composition layered $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code, the source writes $\delta = \mathbf{1}_{\{k_1 \sum_{c=1}^C n p_c A_c^2 + k_2 \sum_{c=1}^C n p_c A_c^4 < B\}}$, whereas Definition 2.2 (Eq. (30)) only constrains $\theta(\mathscr{C}, B) \le \delta$.
- **Counterexample (`Errata.lean`)**: `counterexample_lemma_amplitude_c_eq` constructs a constant-composition `LayeredCode 2 2 2 P` satisfying `IsNMEDCode` with $B = 0$ and $\delta = 1/2$, for which $\theta(\mathscr{C}, 0) = 0 \ne 1/2$.
- **Amended statements (`Achievability.lean`)**: `layeredCode_eop_constComp_eq` establishes the exact equality for $\theta(\mathscr{C}, B)$, and `lemma_amplitude_c_ineq` establishes $\mathbf{1}_{\{\dots < B\}} \le \delta$.

## Source & Attribution

- **Title**: *Simultaneous Information and Energy Transmission with Short Packets and Finite Constellations*
- **Author(s)**: Sadaf ul Zuhra, Samir M. Perlaza, H. Vincent Poor, Mikael Skoglund
- **Copyright**: Copyright © 2024 Sadaf ul Zuhra, Samir M. Perlaza, H. Vincent Poor, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07807 (`arXiv:2408.07807v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, converse bounds, layered PSK code construction, achievability theorems, analytic trade-off properties, and statement repairs for `arXiv:2408.07807v1`.

All declarations live strictly inside `namespace Papers.arxiv_2408_07807` and are proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, no extra axioms, and no external conjecture or unproved theorem assumptions.

### Scope & Explicit Modeling Boundaries

- **Explicit domain hypotheses**: Standard tacit domain restrictions from the preprint are stated explicitly in Lean to preserve full mathematical soundness and avoid totalized-arithmetic artifacts: positive blocklength `0 < n`, positive code size `0 < M` (or `2 ≤ M` for nontrivial DEP pairwise bounds), positive AWGN noise standard deviation `0 < σ`, probability bound `ε ≤ 1` in the equal-radius minimum radius corollary `corollary_radius_lower`, positive empirical support `∀ x ∈ X, 0 < codeType C x` (with uniform base-2 logarithms `Real.logb 2`) in the Robbins–Stirling information rate relaxation `infoRate_le_entropy_relaxation`, strict outage threshold `δ < 1` and strict energy quantile index `strictEnergyQuantileIdx` in the energy upper bounds, and intra-layer disk disjointness `HasDisjointLayerDisks P` with `P.r c ≤ 2 * P.A c` in the intra-layer PSK packing bound `layer_symbol_count_le`.
- **Statement discrepancies**: Six literal discrepancies identified in `arXiv:2408.07807v1` are amended in the main theorems and backed by compiling genuine-carrier counterexamples in [`Errata.lean`](Papers/arxiv_2408_07807/Errata.lean) and `## Formalization Notes`.
- **Numerical figures & literature plots**: Section 5 (`Discussion`) and the numerical examples in Section 4 contain numerical comparison figures (including numerical plotting of the finite-blocklength converse from Polyanskiy–Poor–Verdú 2010 Theorem 54). The underlying mathematical rate/energy/DEP/packing trade-offs and analytic monotonicity properties are formalized in [`Achievability.lean`](Papers/arxiv_2408_07807/Achievability.lean), whereas the generated numerical plot curves themselves are empirical illustrations rather than formal theorems.
- **Joint intended-domain non-vacuity**: Theorem `exists_joint_siet_witness` in [`Achievability.lean`](Papers/arxiv_2408_07807/Achievability.lean) instantiates a concrete 4-codeword, 4-channel-use, 2-ring PSK constant-composition code (`witnessLayeredCode`) over $\{4, -4, 1, -1\} \subset \mathbb{C}$ satisfying both the converse bounds and the achievability bounds simultaneously.

---

## Module Map

- [`Papers/arxiv_2408_07807.lean`](Papers/arxiv_2408_07807/) — Root umbrella module exporting all five leaves.
- [`Defs.lean`](Papers/arxiv_2408_07807/Defs.lean) — Normalized sinc (`normSinc`), baseband/RF transmit and channel waveforms (`basebandSignal`, `rfSignal`, `irChannelOutput`, `ehChannelOutput`), complex AWGN density and canonical proper complex Gaussian measure (`awgnSymbolPDF`, `awgnBlockPDF`, `awgnChannelMeasure`), `(n, M, \mathcal{X})`-codes (`NMXCode`), DEP and rate (`messageDEP`, `avgDEP`, `infoRate`), non-linear energy harvesting and EOP (`codewordEnergy`, `condEnergyPMF`, `harvestedEnergyPMF`, `eop`), `(n, M, \mathcal{X}, \epsilon, B, \delta)`-codes (`IsNMEDCode`), empirical types (`codewordType`, `codeType`, `codeTypePMF`), and constant-composition codes (`IsConstantComposition`, `constCompEnergy`).
- [`Impossibility.lean`](Papers/arxiv_2408_07807/Impossibility.lean) — MAP/minimum-distance decoding equivalence (`mapDecodingRegion`, `mem_mapDecodingRegion_iff_dist_sq_le`), exact pairwise AWGN half-space probabilities (`awgnChannelMeasure_real_dist_sq_lt`/`le`, `two_mul_gaussianQ_le_messageDEP_add`), DEP converse (`impossibility_dep_lower`, `impossibility_dep_two`), multinomial codeword counting (`card_constantComposition_words`, `infoRate_le_multinomial_logb`), Robbins–Stirling entropy relaxation (`infoRate_le_entropy_relaxation`), general and constant-composition EOP bounds (`lemma_eop_lower`, `impossibility_eop_lower`, `impossibility_energy_upper`), strict sorted energy quantiles (`sortedEnergy`, `energyCumProb`, `strictEnergyQuantileIdx`, `energy_le_sortedEnergy_strictQuantile`), and joint converse (`impossibility_theorem`, `impossibility_theorem_two`).
- [`LayeredConstellation.lean`](Papers/arxiv_2408_07807/LayeredConstellation.lean) — Multi-ring PSK constellations (`layerSymbol`, `layerSet`, `multiRingConstellation`), circular decoding disks (`symbolDisk`, `symbolDisk_eq_closedBall`), concentric layered family parameters and codes (`LayeredFamilyParams`, `LayeredCode`, `mkLayeredCode`), closed-form AWGN disk integral (`integral_symbolDisk_awgnSymbolPDF`) and product Fubini DEP formula (`setIntegral_pi_awgnBlockPDF`, `layeredCode_avgDEP_eq`, `layeredCode_dep_bound`), equal-radius lower bound (`corollary_radius_lower`), subtended-angle chord geometry and intra-layer packing bound (`subtendedAngle`, `chord_layerSymbol_adjacent`, `layer_symbol_count_le`), plus two-ring non-vacuity and non-disjoint counterexample (`exists_twoRing_layeredCode`, `exists_layeredCode_gt_packing_floor`).
- [`Achievability.lean`](Papers/arxiv_2408_07807/Achievability.lean) — Achievable DEP, rate, EOP, and quantile bounds for general and constant-composition layered codes (`cor_radius_homogeneous`, `lemma_achievable_rate_packing`, `lemma_achievable_rate_constComp`, `lemma_achievable_eop`, `lemma_amplitude_c_ineq`, `lemma_b_achievable`), exact characterization of `(n, M, \mathcal{X}, \epsilon, B, \delta)` layered codes (`isNMEDCode_layeredCode_iff`, `achievable_region_sufficient`, `achievable_region_bounds`), trade-off monotonicities (`dep_antitone_radius`, `packingBound_antitone_radius`, `packingBound_mono_amp`, `gaussianQ_sqrt_strictAnti`, `twoRingEnergy_strictMono_prob`, `twoRingEnergy_strictMono_A₂`, `twoRingSymEntropyBits_max`), and joint witness (`exists_joint_siet_witness`).
- [`Errata.lean`](Papers/arxiv_2408_07807/Errata.lean) — Explicit genuine-carrier counterexamples for all six source statement discrepancies documented in `## Formalization Notes`.

---

## Correspondence with Compiled Source (`arXiv:2408.07807v1`)

| Source Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1.3 Notation (Eqs. (1)–(2)) | `normSinc`, `ProbabilityTheory.gaussianQ` | `Defs.lean` |
| Section 2 System model & AWGN law (Eqs. (8)–(9)) | `awgnSymbolPDF`, `awgnBlockPDF`, `awgnChannelMeasure` | `Defs.lean` |
| Definition 2.1 ($(n, M, \mathcal{X})$-code, Eqs. (10)–(17), (21)–(28)) | `NMXCode`, `messageDEP`, `avgDEP`, `infoRate`, `eop` | `Defs.lean` |
| Definition 2.2 ($(n, M, \mathcal{X}, \epsilon, B, \delta)$-code, Eqs. (29)–(30)) | `IsNMEDCode` | `Defs.lean` |
| Section 3 Constant Composition Codes | `IsConstantComposition`, `constCompEnergy` | `Defs.lean` |
| Section 3 / Appendix MAP decoding region | `mapDecodingRegion`, `mem_mapDecodingRegion_iff_dist_sq_le` | `Impossibility.lean` |
| Theorem 3.1 | `impossibility_theorem`, `impossibility_theorem_two` | `Impossibility.lean` |
| Lemma 3.2 | `lemma_eop_lower` | `Impossibility.lean` |
| Lemma 3.3 | `strictEnergyQuantileIdx`, `energy_le_sortedEnergy_strictQuantile` | `Impossibility.lean` |
| Theorem 3.4 | `infoRate_le_entropy_relaxation` | `Impossibility.lean` |
| Section 3 Remark (exact multinomial count) | `card_constantComposition_words` | `Impossibility.lean` |
| Appendix Theorem 0.1 | `impossibility_dep_lower`, `impossibility_dep_two` | `Impossibility.lean` |
| Appendix Lemma 0.2 | `infoRate_le_multinomial_logb` | `Impossibility.lean` |
| Appendix Theorem 0.3 | `impossibility_eop_lower` | `Impossibility.lean` |
| Section 4.1–4.3 Layered family & decoding disks | `multiRingConstellation`, `LayeredFamilyParams`, `LayeredCode` | `LayeredConstellation.lean` |
| Appendix Lemma 0.11 | `corollary_radius_lower`, `layeredCode_avgDEP_eq_of_const_radius` | `LayeredConstellation.lean` |
| Appendix Lemma 0.12 & Section 4 Constellation Figure | `subtendedAngle`, `chord_layerSymbol_adjacent`, `layer_symbol_count_le` | `LayeredConstellation.lean` |
| Appendix Lemma 0.4 | `layeredCode_dep_bound`, `avgDEP_le_of_layeredDepBound` | `LayeredConstellation.lean` / `Achievability.lean` |
| Appendix Corollary 0.5 | `cor_radius_homogeneous`, `constComp_layeredCode_avgDEP_eq` | `Achievability.lean` |
| Appendix Lemma 0.6 | `lemma_achievable_rate_packing` | `Achievability.lean` |
| Appendix Lemma 0.7 | `lemma_achievable_rate_constComp` | `Achievability.lean` |
| Appendix Lemma 0.8 | `lemma_achievable_eop`, `eop_le_of_layeredEopBound` | `Achievability.lean` |
| Appendix Lemma 0.9 | `lemma_amplitude_c_ineq`, `layeredCode_eop_constComp_eq` | `Achievability.lean` |
| Appendix Lemma 0.10 | `lemma_b_achievable` | `Achievability.lean` |
| Theorem 4.1 | `isNMEDCode_layeredCode_iff`, `achievable_region_sufficient`, `achievable_region_bounds` | `Achievability.lean` |
| Section 5 Discussion & analytic trade-offs | `dep_antitone_radius`, `packingBound_antitone_radius`, `twoRingEnergy_strictMono_prob`, `twoRingSymEntropyBits_max` | `Achievability.lean` |

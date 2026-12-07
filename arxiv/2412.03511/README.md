# Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable algorithms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and
rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`, *Stochastic Processes and
their Applications*, DOI `10.1016/j.spa.2025.104792`).

## Scope

All definitions, intermediate lemmas, propositions, theorems, remarks, and quantitative threshold
results in `main.tex` are formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized
theorems.

- Every numbered theorem and lemma (Theorems 1.1, 1.2, 1.3, 3.1; Lemmas 2.1, 2.2, 5.1, 5.2), both
  remarks (Remark 1 and Remark 2), the Ising dynamical threshold asymptotics
  (Eq. 1.3), the high-temperature lower bound $(1 - 2^{-p})\sqrt{2\log 2} \le \beta_c(p)$, and all
  quantitative spherical threshold comparisons in Section 6 ($\bar{\beta}_d^{\mathrm{sph}}$,
  $\beta_d^{\mathrm{sph}}$, $C$, and $E_{\mathrm{ALG}}$) are proved from first principles on
  canonical Mathlib, TauCeti, and PaperLib carriers.
- In Section 6, the paper states in prose that the Ising shattering and algorithmic-rarity proofs
  extend to the spherical Gibbs measure by analogous arguments; this formalization proves all
  explicit spherical threshold identities, limits, and inequalities of Section 6 in
  `SphericalThresholds.lean` without re-implementing the spherical Gibbs measure analogue of
  Sections 2–5.
- Five genuine mathematical discrepancies identified in `main.tex`
  are documented in [Formalization Notes](#formalization-notes), each paired with a compiling counterexample on the
  genuine mixed/pure $p$-spin carriers and its sharp repaired theorem.

## Formalized Results

| Source Location | Description | Lean Declaration(s) |
| --- | --- | --- |
| Sec. 1, Eq. (1.1)–(1.2) | Mixed $p$-spin Hamiltonian, covariance identity, Gibbs measure | `Defs.hamiltonian`, `Defs.gibbsMeasure`, `DynamicsThreshold.integral_hamiltonian_mul_hamiltonian` |
| Sec. 1, Eq. (1.3) | Ising dynamical threshold $\beta_d$ and $\beta_d(p) \sim \sqrt{(2\log p)/p}$ | `DynamicsThreshold.isingDynThreshold`, `DynamicsThreshold.tendsto_isingDynThreshold_div_sqrt_purePSpin` |
| Sec. 1, static $\beta_c$ | $(1 - 2^{-p})\sqrt{2\log 2} \le \beta_c(p) \le \sqrt{2\log 2}$ ($p \ge 4$) | `FreeEnergy.criticalInvTemp_purePSpin_le`, `HighTempLowerBound.purePSpin_sub_exp_le_criticalInvTemp` |
| **Theorem 1.1** (`thm:main1`) | Pure $p$-spin shattering on $[(1+\varepsilon)\sqrt{(2\log p)/p}, (1-\varepsilon)\sqrt{2\log 2}]$ | `Shattering.shattering_purePSpin` (+ `not_shattering_purePSpin_uniform_rate`) |
| **Theorem 1.2** (`thm:main2`) | Rarity of solutions returned by $L$-Lipschitz algorithms | `ExceptionalSet.rare_solutions_of_lipschitz_algorithm`, `rare_solutions_of_lipschitz_algorithm_unbounded` |
| **Remark 1** | Near-level-set $S_{\beta,\varepsilon}$ relative-cardinality rarity | `ExceptionalSet.remark_1_3_energyNearLevelSet_rarity`, `remark_1_3_energyNearLevelSet_rarity_unbounded` |
| **Theorem 1.3** (`thm:soft_ogp0`) | Soft overlap gap property for $\beta \in (\bar{\beta}_d, \beta_c)$ | `SoftOGP.soft_ogp0` |
| **Lemma 2.1** (`lem:contig0`) | Radon–Nikodym likelihood ratio & exponential contiguity | `Contiguity.plantedMeasure_eq_withDensity_nullMeasure`, `exponential_contiguity_of_plantedMeasure_le` (+ `ContiguityErratum.not_printed_eq_2_4_likelihood_concentration`) |
| **Lemma 2.2** (`lem:typical`) | Exponential concentration on $S_{\beta,\varepsilon}$ and $S_{(1-\varepsilon)\beta}$ | `Contiguity.expected_gibbsMeasure_energyNearLevelSet_ge`, `expected_gibbsMeasure_energySuperLevelSet_ge` |
| **Theorem 3.1** (`thm:soft_ogp`) | Interpolated & $\tau = 1$ soft OGP (general & pure $p$-spin) + Eq. (3.12) | `SoftOGP.soft_ogp_general`, `SoftOGP.soft_ogp_purePSpin`, `SliceComparison.upperDynThreshold_purePSpin_le_asymptotic` |
| **Remark 2** (`rmk:separation`) | Most-cluster separation ($2r \le R$ and $< 5r$ repairs) | `ShatteringSeparation.expected_sum_cluster_pair_nonsep_le`, `expected_sum_cluster_pair_nonsep_lt_five_mul_le`, `tendsto_expected_sum_cluster_pair_nonsep_of_even` (+ `ShatteringSeparationErratum.not_cluster_separation_lt_three_mul_of_lt`) |
| **Lemma 5.1** (`lem:almostall`) | Small Gibbs mass of $E_\tau(\mathbf{G})$ and $E_{\tau=1}(\mathbf{G}) = \emptyset$ | `ExceptionalCore.exceptionalSliceSet_almostall`, `exceptionalSliceSet_one_eq_empty` |
| **Lemma 5.2** (`lem:chiN`) | Continuity, monotonicity, $L^2$-Lipschitz regularity, and concentration of $\chi_N$ | `ExceptionalSet.chiN_regularity_and_concentration` (+ `not_chiN_unitScale_concentration`) |
| Sec. 6, Eq. (6.1)–(6.4) | Spherical thresholds $\bar{\beta}_d^{\mathrm{sph}}$, $\beta_d^{\mathrm{sph}}$, $C$, $E_{\mathrm{ALG}}$ | `SphericalThresholds.tendsto_sphericalUpperDynThreshold_purePSpin`, `tendsto_sphericalDynThreshold`, `sphericalAllClusterConst_mem_Ioo`, `sphericalAlgThreshold_purePSpin` |

## Module Structure

### Paper modules (`Papers/arxiv_2412_03511/`)

- `Papers/arxiv_2412_03511.lean`: top-level umbrella re-exporting all 19 paper submodules.
- `Defs.lean`: finite-degree mixtures, spin embeddings, normalized Hamming distance, disorder space,
  Hamiltonian, Gibbs measure, free energy, $\beta_c$, $\bar{\beta}_d$, level sets, and
  $\nu_{\mathrm{pl}} / \nu_{\mathrm{rd}}$.
- `FreeEnergy.lean`: Gaussian concentration, monotonicity, $\beta_c \le \sqrt{2\log 2}$, and
  annealed-limit persistence below $\beta_c$.
- `PurePSpinAnalytic.lean`: binary entropy and truncated second-moment exponent estimates for
  pure $p$-spin models ($p \ge 4$).
- `HighTempLowerBound.lean`: $1/\sqrt{2\xi(1)} \le \beta_c$,
  $(1 - 2^{-p})\sqrt{2\log 2} \le \beta_c(p)$ ($p \ge 4$), and $\beta_c(p) \to \sqrt{2\log 2}$.
- `DynamicsThreshold.lean`: Hamiltonian covariance identity, Ising dynamical threshold $\beta_d$,
  and $\beta_d(p) / \sqrt{(2\log p)/p} \to 1$.
- `SphericalThresholds.lean`: spherical thresholds $\bar{\beta}_d^{\mathrm{sph}}$,
  $\beta_d^{\mathrm{sph}}$, $C$, $E_{\mathrm{ALG}}$, and transposed-interval collapse proof.
- `Contiguity.lean` & `ContiguityErratum.lean`: Radon–Nikodym likelihood ratio, concentration,
  Lemmas 2.1 and 2.2, and counterexample to the printed Eq. (2.4) exponent.
- `SliceComparison.lean` & `SoftOGP.lean`: Sudakov–Fernique overlap-slice comparison, pure $p$-spin
  parameter selection, Theorem 3.1, Theorem 1.3, and joint non-vacuity of $(\bar{\beta}_d, \beta_c)$.
- `ShatteringClusters.lean` & `Shattering.lean`: regular set $S_{\mathrm{reg}}$, cluster
  equivalence and measurable indexing, Theorem 1.1, and counterexample to a $p$-independent rate
  $c(\varepsilon)$.
- `DisjointSubclusters.lean`, `ReplicaOverlap.lean`, `PurePSpinReplicaDecay.lean`,
  `ShatteringSeparation.lean`, & `ShatteringSeparationErratum.lean`: disjoint subcluster partition,
  replica overlap decay, Remark 2 most-cluster separation bounds, and $r < R < 2r$ counterexample.
- `ExceptionalCore.lean` & `ExceptionalSet.lean`: slices $E_\tau$, Lemma 5.1, Lemma 5.2, Theorem
  1.2, Remark 1, $B$-omission counterexample, and unbounded radial-projection generalizations.

### Reusable library modules (`PaperLib/Probability/GaussianOverlap/`)

- `PaperLib/Probability/GaussianOverlap/Basic.lean`: correlated Gaussian interpolation
  $\mathbf{G}_\tau = (1-\tau)\mathbf{G} + \sqrt{2\tau - \tau^2}\mathbf{G}'$, measure preservation,
  and normalized overlap correlation $\chi_N(\tau)$.
- `PaperLib/Probability/GaussianOverlap/Concentration.lean`: Gaussian concentration of empirical
  overlaps for bounded $L$-Lipschitz maps and sharpness counterexample for the $B$-free scaling.
- `PaperLib/Probability/GaussianOverlap/Regularity.lean`: Gaussian integration by parts,
  continuity, antitonicity, and $L^2$-Lipschitz regularity of $\chi_N(\tau)$ on $[0, 1]$.

## Source & Attribution

- **Title**: *Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable algorithms*
- **Author(s)**: Ahmed El Alaoui
- **Copyright**: Copyright © 2024 Ahmed El Alaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03511 (`arXiv:2412.03511v2`); DOI: https://doi.org/10.1016/j.spa.2025.104792; Stochastic Processes and their Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and rarity of
solutions returned by stable algorithms*, `arXiv:2412.03511v2` (*Stochastic Processes and their
Applications*, DOI `10.1016/j.spa.2025.104792`), compiled source
`main.tex`.

The following five discrepancies were identified between statements printed in `main.tex` and what
holds mathematically under the paper's standing assumptions. For each item, the formalization
includes a compiling counterexample on the paper's genuine mixed/pure $p$-spin carriers together
with the sharp repaired theorem.

---

### 1. Theorem 1.1 (`thm:main1`, `main.tex` line 167): Dependence of the exponential rate $c$ on $(p, \beta)$

- **Printed statement**: In Theorem 1.1 (`main.tex` lines 158–168), the exponential rate in the
  small-mass and collective-coverage bounds is stated as $c = c(\varepsilon) > 0$, independent of
  $p$ and $\beta$ across all $p \ge p_0(\varepsilon)$ and
  $\beta \in [(1+\varepsilon)\sqrt{(2\log p)/p}, (1-\varepsilon)\sqrt{2\log 2}]$.
- **Why the printed quantifier fails**: At the lower endpoint
  $\beta = (1+\varepsilon)\sqrt{(2\log p)/p} \to 0$ as $p \to \infty$, the Gibbs measure
  $\mu_{\beta,\mathbf{G}}$ is exponentially close to the uniform measure on $\{-1,+1\}^N$ at a rate
  vanishing with $\beta$, so no $p$-independent constant $c(\varepsilon) > 0$ can simultaneously
  bound the non-coverage probability for all large $p$. In Section 4 (`main.tex` lines 459 and 468),
  the paper's own proof produces rates $c'(\beta, \varepsilon') > 0$ and $c(\beta, \varepsilon) > 0$
  depending on $\beta$ and $p$.
- **Formalized counterexample**: `Papers.arxiv_2412_03511.not_shattering_purePSpin_uniform_rate`
  in `Papers/arxiv_2412_03511/Shattering.lean` proves that for every $\varepsilon \in (0, 1)$, no
  tuple $(p_0, c, \delta)$ with $c > 0$ independent of $p$ satisfies the diameter, separation, and
  collective-coverage bounds across all $p \ge p_0$.
- **Sharp repair**: `Papers.arxiv_2412_03511.shattering_purePSpin` in
  `Papers/arxiv_2412_03511/Shattering.lean` establishes Theorem 1.1 with $r = 1 / p^{1+\delta}$,
  $R = \delta / p$, and $c = c(\beta, \varepsilon, p) > 0$.

---

### 2. Section 2, Eq. (2.4) (`eq:concent`, `main.tex` lines 278–281): Placement of $\beta^2 \xi(1)$ in the likelihood-ratio concentration exponent

- **Printed statement**:
  $$\mathbb{P}_{\nu_{\mathrm{rd}}}\!\left(\frac{1}{N}\left|\log \frac{\mathrm{d}\nu_{\mathrm{pl}}}{\mathrm{d}\nu_{\mathrm{rd}}}\right| \ge t\right) \le e^{-\beta^2 \xi(1)(t - o_N(1))^2 N / 2}.$$
- **Why the printed bound fails**: As noted on line 281 of `main.tex`,
  $\mathbf{G} \mapsto \log(\mathrm{d}\nu_{\mathrm{pl}}/\mathrm{d}\nu_{\mathrm{rd}})$ has Lipschitz
  constant $\beta\sqrt{\xi(1)N}$. By Gaussian concentration of Lipschitz functions, the variance
  factor $\beta^2 \xi(1)$ enters the denominator of the exponent (together with the two-sided
  prefactor $2$), yielding $2 e^{-(t - o_N(1))^2 N / (2 \beta^2 \xi(1))}$. When
  $\beta^2 \xi(1) > 1$, the printed exponent decays strictly faster than the actual Gaussian tail.
- **Formalized counterexample**:
  `Papers.arxiv_2412_03511.not_printed_eq_2_4_likelihood_concentration` in
  `Papers/arxiv_2412_03511/ContiguityErratum.lean` proves that for the pure $4$-spin model
  ($\xi(1) = 1$) at $\beta = 21/20 \in (0, \beta_c(4))$ and $t = 30$, no sequence $\eta_N \to 0$
  satisfies the printed inequality for all sufficiently large $N$.
- **Sharp repair**: `Papers.arxiv_2412_03511.nullMeasure_real_abs_log_likelihoodRatio_ge_le` in
  `Papers/arxiv_2412_03511/Contiguity.lean` establishes the two-sided Gaussian tail bound
  $2 \exp(-N (t - |\frac{1}{N}\mathbb{E}\log(\mathrm{d}\nu_{\mathrm{pl}}/\mathrm{d}\nu_{\mathrm{rd}})|)^2 / (2 \beta^2 \xi(1)))$,
  which yields Lemma 2.1 (`exponential_contiguity_of_plantedMeasure_le`) unchanged.

---

### 3. Section 4, Remark 2 (`rmk:separation`, `main.tex` lines 472–478): Non-separated cluster distance bound under $r < R$

- **Printed statement**: Remark 2 states that assuming only $r < R$ (without $r < R/3$),
  $d_N(\mathcal{C}_i, \mathcal{C}_j) \le R$ implies $d_N(\sigma_1, \sigma_2) < 3r$ for every
  $\sigma_1 \in \mathcal{C}_i$ and $\sigma_2 \in \mathcal{C}_j$.
- **Why the printed bound fails**: In Section 4 (item 1, `main.tex` line 439), the cluster
  diameter bound $\mathrm{diam}_{d_N}(\mathcal{C}_i) \le r$ relies on $R > 2r$ (or $2r \le R$).
  When $r < R < 2r$, a ball cluster $C(\sigma_0) = S_{\mathrm{reg}} \cap B_N(\sigma_0, r)$ only
  satisfies $\mathrm{diam}_{d_N}(C(\sigma_0)) \le 2r$, so points $\sigma_1 \in \mathcal{C}_i$ and
  $\sigma_2 \in \mathcal{C}_j$ with $d_N(\mathcal{C}_i, \mathcal{C}_j) \le R$ can be separated by
  up to $2r + r + 2r = 5r$ rather than $< 3r$.
- **Formalized counterexample**:
  `Papers.arxiv_2412_03511.not_cluster_separation_lt_three_mul_of_lt` in
  `Papers/arxiv_2412_03511/ShatteringSeparationErratum.lean` constructs an explicit $2$-spin
  disorder with $N = 100$, $\beta = 1$, $\varepsilon = 1/10$, $r = 7/100$, and $R = 11/100$
  ($0 < r < R < 2r$ and $3r < 1/2$) admitting two distinct disjoint clusters
  $\mathcal{C}_i, \mathcal{C}_j$ with $d_H(\mathcal{C}_i, \mathcal{C}_j) \le RN$ and points
  $\sigma_1 \in \mathcal{C}_i, \sigma_2 \in \mathcal{C}_j$ satisfying
  $d_N(\sigma_1, \sigma_2) = 30/100 \ge 3r$.
- **Sharp repairs**: In `Papers/arxiv_2412_03511/ShatteringSeparation.lean`:
  1. Under $2r \le R$ and $3r < 1/2$, `cluster_separation_lt_three_mul`,
     `expected_sum_cluster_pair_nonsep_le`, and `tendsto_expected_sum_cluster_pair_nonsep` prove
     the $< 3r$ separation bound and vanishing non-separated cluster-pair mass.
  2. Without $2r \le R$, `cluster_separation_lt_five_mul` and
     `subset_shatteringCluster_separation_lt_five_mul` prove the sharp $< 5r$ separation bound, and
     `expected_sum_cluster_pair_nonsep_lt_five_mul_le` /
     `tendsto_expected_sum_cluster_pair_nonsep_of_even` establish vanishing non-separated pair mass
     under $5r < 1/2$ on the disjoint subcluster partition `shatteringClusterAtDisj`.

---

### 4. Section 5, Lemma 5.2 (`lem:chiN`, `main.tex` lines 524–528): Missing norm-bound factor $B$ in overlap concentration

- **Printed statement**: For an $L$-Lipschitz algorithm $\mathcal{A} : \mathbb{R}^M \to \mathbb{R}^N$
  satisfying $\sup_{\mathbf{G}} \|\mathcal{A}(\mathbf{G})\| \le \sqrt{BN}$, Lemma 5.2 prints
  $$\mathbb{P}\!\left(\left|\frac{1}{N}\langle \mathcal{A}(\mathbf{G}), \mathcal{A}(\mathbf{G}_\tau)\rangle - \chi_N(\tau)\right| \ge t\right) \le 2 e^{-N t^2 / (8 L^2)}.$$
- **Why the printed bound fails**: The Lipschitz constant of
  $(\mathbf{G}, \mathbf{G}') \mapsto \frac{1}{N}\langle \mathcal{A}(\mathbf{G}), \mathcal{A}(\mathbf{G}_\tau)\rangle$
  is $2 L \sqrt{B / N}$, giving variance proxy $4 B L^2 / N$ and exponent $-N t^2 / (8 B L^2)$
  rather than $-N t^2 / (8 L^2)$.
- **Formalized counterexample**: `Papers.arxiv_2412_03511.not_chiN_unitScale_concentration` and
  `exists_disorderSpace_violating_unitScale_chiN` in `Papers/arxiv_2412_03511/ExceptionalSet.lean`
  (via `GaussianOverlap.exists_oneLipschitz_violating_unitScale_concentration` in
  `PaperLib/Probability/GaussianOverlap/Concentration.lean`) exhibit, for every $N \ge 1$ and
  $P \ge 2$, a $1$-Lipschitz map with $\|\mathcal{A}(\mathbf{G})\| \le \sqrt{100 N}$ violating the
  printed $B$-free bound at $\tau = 0$, $t = 8 / \sqrt{N}$.
- **Sharp repairs**:
  1. `chiN_concentration` and `chiN_regularity_and_concentration` in
     `Papers/arxiv_2412_03511/ExceptionalSet.lean` establish the sharp bound
     $2 \exp(-N t^2 / (8 B L^2))$.
  2. For Theorem 1.2 and Remark 1, `rare_solutions_of_lipschitz_algorithm_unbounded` and
     `remark_1_3_energyNearLevelSet_rarity_unbounded` (along with their norm-bounded corollaries
     `rare_solutions_of_lipschitz_algorithm` and `remark_1_3_energyNearLevelSet_rarity`) compose
     $\mathcal{A}$ with the $1$-Lipschitz radial projection onto the ball of radius $2\sqrt{N}$,
     recovering the printed $B$-independent rate $c_1 = c_1(\beta, L, \xi) > 0$ (and $B$-independent
     $\varepsilon_0$) while removing the norm bound $\sqrt{BN}$ altogether.

---

### 5. Section 6, display equation for $C$ (`main.tex` line 604): Transposed interval endpoints $[\lambda_1, \lambda_2]$

- **Printed statement**: Section 6 defines the spherical all-cluster separation constant as
  $$C = \inf\!\left\{v \ge \bar{\beta}_d^{\mathrm{sph}} : \exists\,\lambda_1 > 3\lambda_2 \text{ s.t. } \frac{\sqrt{2\lambda}}{1 - e^{-\lambda}} \le v,\ \forall\,\lambda \in [\lambda_1, \lambda_2]\right\} = 2.342\ldots,$$
  with $\lambda_2 = 0.71\ldots$ and $\lambda_1 = 2.13\ldots$.
- **Why the printed display fails literally**: Since $\lambda_1 > 3\lambda_2 > 0$, the closed
  interval $[\lambda_1, \lambda_2]$ is empty, making the universal condition vacuous and collapsing
  the infimum to $\bar{\beta}_d^{\mathrm{sph}} \approx 2.2160 < 2.342$. The endpoints correspond to
  $q \in [1 - \lambda_1/p, 1 - \lambda_2/p]$ and should read $\lambda \in [\lambda_2, \lambda_1]$.
- **Formalized proof of collapse and repair**: In
  `Papers/arxiv_2412_03511/SphericalThresholds.lean`, `sInf_sphericalAllCluster_swapped_eq` proves
  that the literally written infimum equals `sphericalLimitingUpperDyn`, while
  `sphericalAllClusterConst` (using $\lambda \in [\lambda_2, \lambda_1]$) satisfies
  `sphericalAllClusterConst_mem_Ioo` ($C \in (2.3, 2.4)$) and
  `sphericalLimitingUpperDyn_lt_sphericalAllClusterConst`.

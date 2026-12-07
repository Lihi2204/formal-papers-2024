# Linear Isometries of $\mathrm{Hol}(\mathbb{D})$ (`arXiv:2402.14671`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in `main.tex` (`arXiv:2402.14671v2`, *"Linear isometries of $\mathrm{Hol}(\mathbb{D})$"*, I. Chalendar, L. Oger, and J. R. Partington), together with compiling Lean 4 counterexamples under all standing assumptions of the relevant sections and the corresponding amended statements formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Statement Notes

#### 1. Nonvanishing of eigenfunctions at $0$ in Section 3.3 (`main.tex` line 795)

- **Compiled claim**: In Section 3.3, Case 3 (elliptic aperiodic symbol $\varphi(z) = \beta z$), given $\lambda \in \sigma_p(W_{m, \varphi}) \cap \mathbb{T}$ and nonzero $f \in \mathrm{Hol}(\mathbb{D})$ satisfying $W_{m, \varphi}(f) = \lambda f$, `main.tex` line 795 asserts: *"Then, for all $z \in \mathbb{D}$, $f(z) \neq 0$"* (arguing from forward iterates $f(\beta^n z_0) = 0$) and defines $U = M_f$ as an invertible multiplication operator.
- **Note**: Every standing assumption of Case 3 permits $f(0) = 0$: the forward orbit $\{\beta^n \cdot 0 : n \ge 0\} = \{0\}$ is a singleton rather than a circle, so vanishing at $z_0 = 0$ does not contradict the identity principle, and $M_f$ is not invertible when $f(0) = 0$.
- **Compiling counterexample**: `Papers.arxiv_2402_14671.main_tex_795_eigenfunction_zero_counterexample` in [SpectralSummary.lean](Papers/arxiv_2402_14671/SpectralSummary.lean) exhibits $m = 1$ (zero-free on $\mathbb{D}$), $\beta = e^{2i\pi\sqrt{2}}$ (aperiodic), $\varphi(z) = \beta z$ (elliptic automorphism), invertible $W_{1, \varphi}$, eigenvalue $\lambda = \beta \in \mathbb{T}$, and eigenfunction $f(z) = z \neq 0$, verifying $W_{1,\varphi}(f) = \beta f$ while $f(0) = 0$ and `¬ IsUnit (mulOp f)`.
- **Amended proof**: Factor $f(z) = z^k g(z)$ with $g(0) \neq 0$ (`exists_eq_pow_mul_ne_zero`), shifting the unimodular eigenvalue to $\lambda \beta^{-k}$, and propagate zeros backward along $(\beta^{-1})^n z_0$ to deduce that $g$ is zero-free on $\mathbb{D}$ (`SimilarityWeighted.lean`, `weightedCompOp_aperiodic_similar_iff`). The theorem statement itself (Theorem 3.2(iii)) holds unchanged.

#### 2. Missing unimodular prefactor $\alpha$ in Section 5.1 Diophantine inclusion (`main.tex` line 907)

- **Compiled claim**: For $\xi \in \mathcal{D}(\tau)$ ($\tau > 2$) and $\beta = e^{2i\pi\xi}$, `main.tex` line 907 writes:
  $$\sigma(T_{\alpha, \beta}) \subset \{e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{1\}.$$
- **Note**: Because $T_{\alpha, \beta}(1) = \alpha \cdot 1$, the constant $\alpha$ always belongs to $\sigma_p(T_{\alpha, \beta}) \subset \sigma(T_{\alpha, \beta})$. Whenever $\alpha \in \mathbb{T} \setminus \{1\}$ is a root of unity (e.g., $\alpha = -1 = e^{2i\pi(1/2)}$), $\alpha$ is missing from the unshifted right-hand side.
- **Compiling counterexample**: `Papers.arxiv_2402_14671.main_tex_907_unshifted_counterexample` in [TwoSeminormSpectrum.lean](Papers/arxiv_2402_14671/TwoSeminormSpectrum.lean) verifies for $\alpha = -1$ and $\xi = \sqrt{2} \in \mathcal{D}(2)$ that $-1 \in \sigma(T_{-1, \beta})$ while $-1 \notin \{e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{1\}$.
- **Formalized statement**: `Papers.arxiv_2402_14671.spectrum_rotIsoOp_exp_diophantine` in [TwoSeminormSpectrum.lean](Papers/arxiv_2402_14671/TwoSeminormSpectrum.lean) proves the corrected inclusion
  $$\sigma(T_{\alpha, \beta}) \subset \{\alpha e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{\alpha\}.$$

#### 3. Periodic rotation period bound $N \ge 2$ in Section 5.2 (`main.tex` line 922)

- **Compiled claim**: In Section 5.2, Case 2 (periodic $\beta$), `main.tex` line 922 asserts: *"If $\beta$ is periodic, then there exists $N \in \mathbb{N}$, $N \ge 2$ such that $\beta^N = 1$ and $\beta^k \neq 1$ for $k < N$."*
- **Note**: By Definition 3.5 (`main.tex` line 705), $\beta = 1$ is periodic ($1^1 = 1$), so its minimal positive period is $N = 1$, and no $N \ge 2$ satisfies $\beta^k \neq 1$ for all $1 \le k < N$.
- **Compiling counterexample**: `Papers.arxiv_2402_14671.main_tex_922_periodic_one_counterexample` in [SpectralSummary.lean](Papers/arxiv_2402_14671/SpectralSummary.lean) verifies that $\beta = 1$ satisfies `IsPeriodicRotation 1` with `orderOf 1 = 1`, admits no $N \ge 2$ with $(1 : S^1)^k \neq 1$ for $0 < k < N$, and for $r = 1/2$, $A = \{0\}$ satisfies $\sigma(T) = B(0, 2)$.
- **Formalized statement**: `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation` in [OneSeminormSpectrum.lean](Papers/arxiv_2402_14671/OneSeminormSpectrum.lean) holds for all minimal periods $N = \mathrm{orderOf}\,\beta \ge 1$.

#### 4. Boundary regularity on $\overline{\mathbb{D}}$ in Section 5.2 Jensen calculation (`main.tex` lines 931–935)

- **Compiled claim**: For $T(f)(z) = B(z / r) f(\beta z)$ from Theorem 4.2 with $B$ a finite Blaschke product, `main.tex` line 935 writes for $m(z) = B(z / r)$: *"Since $m$ is well defined in $\overline{\mathbb{D}}$, the equation (7.2) of [ABBC-rot] is also valid for $M_R$ with $R \to 1$, that is for $M_1 = M$."*
- **Note**: For $B \in \mathrm{Hol}(r^{-1}\mathbb{D})$ to be a finite Blaschke product whose composition $B(z / r)$ lies in $\mathrm{Hol}(\mathbb{D})$ (Theorem 4.2), every zero $a \in A$ of $B$ need only satisfy $\lvert a \rvert \le r$ (and when $\lvert a \rvert = r$, $B$ remains holomorphic on the open disc $r^{-1}\mathbb{D}$). Whenever some zero $a \in A$ has $\lvert a \rvert = r$, the factor denominator $1 - \overline{a}(z / r)$ vanishes at $z = r / \overline{a} \in \partial\mathbb{D} \subset \overline{\mathbb{D}}$, creating a boundary pole on $\partial\mathbb{D}$ so $m$ is unbounded on $\mathbb{D}$ and not defined on $\overline{\mathbb{D}}$.
- **Compiling counterexample**: `Papers.arxiv_2402_14671.main_tex_935_boundary_pole_counterexample` in [SpectralSummary.lean](Papers/arxiv_2402_14671/SpectralSummary.lean) exhibits $r = 1/2$, $u = 1$, $A = \{1/2\}$, and $\beta = e^{2i\pi\sqrt{2}}$, verifying that `blaschkeWeightedCompOp` satisfies all single-seminorm isometry hypotheses at radius $1/2$ (`preserves_one_discSeminorm_iff`), yet at $z = 1 \in \overline{\mathbb{D}}$ the cleared denominator $1 - \overline{a}(z/r)$ vanishes while the numerator is nonzero, and $m(z) = B(z/r)$ is unbounded on $\mathbb{D}$.
- **Amended proof**: `circleAverage_log_norm_blaschkeDilated` and `tendsto_exp_circleAverage_log_norm_blaschkeDilated` in [OneSeminormSpectrum.lean](Papers/arxiv_2402_14671/OneSeminormSpectrum.lean) evaluate Jensen's circle average directly on subcircles $\lvert z \rvert = R \in (r, 1)$ (giving $M_R = (R / r)^{\lvert A \rvert}$ for all $\lvert a \rvert \le r$), recovering $\lim_{R \to 1^-} M_R = r^{-\lvert A \rvert}$ and the spectral inclusion $\sigma(T) \subseteq B(0, r^{-\lvert A \rvert})$ without requiring regularity on $\overline{\mathbb{D}}$.

### Proof and Convention Notes

- **Step 3 Blaschke index pairing (`main.tex` lines 429–436)**: In the proof of Theorem 2.1, equating zeros and poles uses the same index $j$ for both $r_2 \beta_j$ and $r_2 / \overline{\beta_j}$ without ruling out cross-pairing. [TwoSeminorms.lean](Papers/arxiv_2402_14671/TwoSeminorms.lean) closes this by analytic continuation of the cleared-denominator polynomial identity to $\mathbb{C}$ and examining a nonzero Blaschke zero of minimal modulus.
- **Fixed-zero $< 1$ subcase (`main.tex` lines 719–722)**: In the proof of Lemma 3.6, the argument that $\lvert m(0) \rvert < 1$ is impossible applies continuity of $U$ in the reversed direction on a single seminorm index. [SimilarityWeighted.lean](Papers/arxiv_2402_14671/SimilarityWeighted.lean) closes this via the invertible inverses $W^{-1}$ and $V^{-1}$ (`weightedCompOp_fixed_zero_norm_eq_one`).
- **Natural-number indexing convention**: Following French usage, `main.tex` uses $\mathbb{N}$ for positive integers $\{1, 2, \dots\}$ (`ℕ+` / `0 < n`) in lines 170, 179, 231, 705–706, and 904, and $\mathbb{N}_0$ for $\{0, 1, 2, \dots\}$ (`ℕ`). The formalization respects this distinction in `discExhaustionRadius`, `IsPeriodicRotation`, `IsAperiodicRotation`, and `DiophantineOrderSet`.

## Source & Attribution

- **Title**: *Linear isometries of Hol(D)*
- **Author(s)**: I. Chalendar, L. Oger, J. R. Partington
- **Copyright**: Copyright © 2024 I. Chalendar, L. Oger, J. R. Partington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14671 (`arXiv:2402.14671v2`, updated 2024-05-16); DOI: https://doi.org/10.1016/j.jmaa.2024.128619; *Journal of Mathematical Analysis and Applications* (2024-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every theorem, proposition, lemma, corollary, definition, and remark** in the compiled LaTeX source (`main.tex`, `arXiv:2402.14671v2`) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero external theorem assumptions. All declarations live inside `namespace Papers.arxiv_2402_14671` over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Four statement discrepancies discovered in the compiled preprint—concerning the possibility of an eigenfunction vanishing at $0$ in Section 3.3, the missing unimodular prefactor $\alpha$ in Section 5.1's Diophantine inclusion, the periodic rotation $\beta = 1$ ($N = 1$) in Section 5.2, and boundary poles on $\partial\mathbb{D}$ when a Blaschke zero lies on $\partial(r\mathbb{D})$ in Section 5.2—are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2402_14671/`)

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2402_14671/Basic.lean) | Sec. 1 & 3 preliminaries, Fréchet metrics, ACC lemma | `HolUnitDisc`, `discExhaustionSeminorm`, `frechetMinDistOne_isometry_iff`, `frechetQuotDistOne_isometry_iff`, `compOp`, `mulOp`, `weightedCompOp`, `rotIsoOp`, `isCompOp_iff_map_monom` |
| [SectionOne.lean](Papers/arxiv_2402_14671/SectionOne.lean) | Sec. 1 finite Blaschke characterization and dilated-disc rotation rigidity | `finite_or_eq_sphere_of_annulus`, `jonathan_improved`, `eq_rot_of_mapsTo_dilated_ball` |
| [TwoSeminorms.lean](Papers/arxiv_2402_14671/TwoSeminorms.lean) | Sec. 2 two-seminorm isometry classification & Corollary 2.2 | `eq_rotIsoOp_of_preserves_two_discSeminorm`, `isHolIsometry_iff_exists_rotIsoOp`, `isometry_holMinDist_iff_exists_rotIsoOp`, `isometry_holQuotDist_iff_exists_rotIsoOp`, `IsHolIsometry.isUnit` |
| [Similarity.lean](Papers/arxiv_2402_14671/Similarity.lean) | Sec. 3.1–3.2 composition & multiplication similarity; Sec. 3.3 invertibility | `compOp_similar_isHolIsometry_iff`, `mulOp_similar_isHolIsometry_iff`, `mulOp_similar_isHolIsometry_iff_isHolIsometry`, `isUnit_weightedCompOp_iff`, `weightedCompOp_isUnit_of_similar_isHolIsometry` |
| [SimilarityWeighted.lean](Papers/arxiv_2402_14671/SimilarityWeighted.lean) | Sec. 3.3 non-elliptic, fixed-$0$, periodic, and aperiodic weighted composition similarity; Thm 3.2(iii) | `pointSpectrum_weightedCompOp_non_elliptic`, `weightedCompOp_fixed_zero_norm_eq_one`, `weightedCompOp_periodic_similar_iff`, `weightedCompOp_aperiodic_similar_iff`, `weightedCompOp_similar_isHolIsometry_iff`, `similar_isHolIsometry_classification` |
| [OneSeminorm.lean](Papers/arxiv_2402_14671/OneSeminorm.lean) | Sec. 4 El-Gebeily--Wolfe boundary representation and single-seminorm isometries | `diskAlgebra_linearIsometry_boundary_rep`, `eq_blaschke_weightedComp_of_preserves_one_discSeminorm`, `preserves_one_discSeminorm_iff`, `preserves_half_not_threeQuarters_blaschkeWeightedCompOp` |
| [TwoSeminormSpectrum.lean](Papers/arxiv_2402_14671/TwoSeminormSpectrum.lean) | Sec. 5.1 spectra of two-seminorm isometries $T_{\alpha,\beta}$ | `pointSpectrum_rotIsoOp`, `spectrum_rotIsoOp_of_isPeriodicRotation`, `spectrum_rotIsoOp_of_isAperiodicRotation`, `DiophantineOrderSet`, `spectrum_rotIsoOp_exp_diophantine`, `main_tex_907_unshifted_counterexample` |
| [OneSeminormSpectrum.lean](Papers/arxiv_2402_14671/OneSeminormSpectrum.lean) | Sec. 5.2 spectra of single-seminorm Blaschke weighted composition isometries | `blaschkeWeightedCompOp_eq_rotIsoOp`, `pointSpectrum_blaschkeWeightedCompOp_eq_empty`, `spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation`, `pow_mul_blaschkeProduct_zero_mem_spectrum`, `dense_pow_mul_blaschkeProduct_zero_sphere`, `circleAverage_log_norm_blaschkeDilated`, `spectrum_blaschkeWeightedCompOp_subset_ball` |
| [SpectralSummary.lean](Papers/arxiv_2402_14671/SpectralSummary.lean) | Sec. 5.2 Case 1 reduction & formalization notes counterexamples | `spectrum_blaschkeWeightedCompOp_zero_periodic`, `spectrum_blaschkeWeightedCompOp_zero_aperiodic`, `spectrum_blaschkeWeightedCompOp_zero_exp_diophantine`, `main_tex_795_eigenfunction_zero_counterexample`, `main_tex_922_periodic_one_counterexample`, `main_tex_935_boundary_pole_counterexample` |

### Reusable `PaperLib` Modules

- `PaperLib.Analysis.LocallyConvex.FrechetMetric`: general Fréchet metric characterizations (`isometry_frechetMinDistOne_iff`, `isometry_frechetQuotDistOne_iff`) over `ℕ+`-indexed monotone seminorm families via elementary norm scaling and Laplace-moment uniqueness (avoiding external $H^\infty(\mathbb{C}_+)$ reproducing-kernel appeals).
- `PaperLib.Analysis.Complex.BlaschkeCharacterization`: boundary unimodularity dichotomy via Schwarz reflection (`finite_or_eq_sphere_of_differentiableOn_annulus`, `finite_or_eq_sphere_of_differentiableOn_ball`), finite Blaschke product characterization on dilated discs, surjectivity of nonconstant finite Blaschke products, and dilated-disc rotation rigidity (`eq_circle_mul_of_mapsTo_dilated_ball`).
- `PaperLib.Analysis.Complex.DiskAlgebraIsometry`: El-Gebeily--Wolfe boundary weighted-composition representation (`DiskAlgebra.exists_boundary_weightedComp_of_linearIsometry`) for (not necessarily surjective) $\mathbb{C}$-linear isometries of the disc algebra `Complex.DiskAlgebra`.

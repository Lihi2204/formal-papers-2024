# Generalized Wasserstein Barycenters (`arXiv:2411.06838v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generalized Wasserstein Barycenters* by Francesco Tornabene, Marco Veneroni, and Giuseppe Savaré (`arXiv:2411.06838v2`, compiled source `TVS_Arxiv_v2.tex`). All theorems, lemmas, propositions, corollaries, examples, and counterexamples in the compiled paper are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Generalized Wasserstein Barycenters*
- **Author(s)**: Francesco Tornabene, Marco Veneroni, Giuseppe Savaré
- **Copyright**: Copyright © 2025 Francesco Tornabene, Marco Veneroni, Giuseppe Savaré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06838 (`arXiv:2411.06838v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built over `TauCeti.WassersteinSpace 2 H` (`𝒫₂(H)` with the `W₂` metric), `MeasureTheory.Measure.exists_glue_of_standardBorel_right` (measure gluing), `TauCeti.WassersteinSpace.quantileLp` / `isometry_quantileLp` (1D quantile isometry `𝒫₂(ℝ) ≃ L²(0, 1)`), `TauCeti.TendstoGamma` (Γ-convergence), `MeasureTheory.exists_skorohodRepresentation_unitInterval` (`PaperLib`), and Mathlib's `WeakBilin (innerₗ H)` and `SignedMeasure`.

## Module Map

- [Papers/arxiv_2411_06838.lean](Papers/arxiv_2411_06838/) — Umbrella export of all paper modules.
- [Defs.lean](Papers/arxiv_2411_06838/Defs.lean) — Hahn–Jordan decompositions, moments (`secondMomentSq`, `totalVariationSecondMomentSq`), `barycenterEnergy`, `interactionTerm`, Lemma 4.1 (`lower_bound_barycenterEnergy`), and negative-weight unboundedness (`not_bddBelow_sum_norm_sq_of_sum_neg`).
- [WeakTopology.lean](Papers/arxiv_2411_06838/WeakTopology.lean) — Weak Hilbert topology `WeakBilin (innerₗ H)`, weak subquadratic tests `IsWeakSubquadraticTest`, weak Wasserstein topology `weakWassersteinTopology H`, compactness/metrizability of weak balls, and exhaustion tightness selection (`exists_subseq_tendsto_probabilityMeasure_of_tight_exhaustion`).
- [StrongWeakCoupling.lean](Papers/arxiv_2411_06838/StrongWeakCoupling.lean) — Strong-weak product tests `IsStrongWeakSubquadraticTest`, strong-weak coupling topology `strongWeakCouplingTopology H`, `-2⟪x, y⟫` membership, and Proposition 2.3 (`tendsto_strongWeakCoupling_iff`).
- [WeakCompactness.lean](Papers/arxiv_2411_06838/WeakCompactness.lean) — Corollary 2.4-(i) (`tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove`), weak lsc of `m₂²`, strong-to-weak continuity, and Corollary 2.4-(ii) (`isRelativelySeqCompact_weakWasserstein_iff_bddAbove`).
- [OneDimensional.lean](Papers/arxiv_2411_06838/OneDimensional.lean) — Remark 3.2 (via `Variational.Quasivariational.hilbertProj`), Theorem 3.1, Theorem 1.3 (`existsUnique_minimizer_barycenterEnergy_real`, `quantileLp_barycenter_eq`), discrete stability Lemma 3.4, Remark 3.5, Gaussian-to-Dirac example (Subsection 3.2), and sticky-particle generalized barycenter characterization (`stickyParticle_projection_eq_barycenter_formula`, `stickyParticle_isUnique_barycenter_real`).
- [Existence.lean](Papers/arxiv_2411_06838/Existence.lean) — Naldi–Savaré Theorem 3.8 (`isOptimalCoupling_of_tendsto_strong_weak`), Lemma 4.2 (`tendsto_interactionTerm_of_tendsto_strong_weak`), weak lsc of `barycenterEnergy`, and Theorem 1.1-(i) (`exists_minimizer_barycenterEnergy`).
- [Uniqueness.lean](Papers/arxiv_2411_06838/Uniqueness.lean) — Lemma 2.2 (`exists_threePlan_gluing`), generalized geodesics (Definition 5.1), Lemma 5.2 (`exists_curveExtension_plan`), `1`-convexity (Theorem 5.3), Corollary 5.5, and Theorem 1.1-(ii) (`existsUnique_minimizer_barycenterEnergy_of_posPart_dirac`, `existsUnique_minimizer_barycenterEnergy_of_support_posPart_eq_singleton`).
- [TwoPositiveWeightsCounterexample.lean](Papers/arxiv_2411_06838/TwoPositiveWeightsCounterexample.lean) — Subsection 5.3 counterexample to uniqueness in `ℝ²` (`not_unique_minimizer_two_positive_weights_euclidean_two`).
- [GammaConvergence.lean](Papers/arxiv_2411_06838/GammaConvergence.lean) — Definitions 6.1–6.2 (`IsEquicoerciveSeq`, `IsGammaConvergent`, `IsMoscoConvergent`, `TauCeti.TendstoGamma` bridges), moment/`W₂²` convergence, Lemma 6.4 (`tendsto_integral_interactionTerm_of_tendsto_secondMomentSq`), Lemmas 6.5–6.7, and Theorem 1.2-(i),(ii),(iii).
- Supporting library prerequisites in `PaperLib/`:
  - [DyadicInterleaving.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/FunctionalLimit/DyadicInterleaving.lean)
  - [SkorohodRepresentation.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/FunctionalLimit/SkorohodRepresentation.lean) (`MeasureTheory.exists_skorohodRepresentation_unitInterval`)

## Correspondence with Compiled Source (`TVS_Arxiv_v2.tex`)

| Paper Reference | Description | Lean Declaration(s) (`Papers.arxiv_2411_06838.*`) |
|:--- |:--- |:--- |
| Section 1.1 | Unboundedness when total weight `< 0` | `not_bddBelow_sum_norm_sq_of_sum_neg` |
| Section 1.1, Eq. (1.11) | Sticky-particle projection & generalized barycenter characterization | `stickyParticle_projection_eq_barycenter_formula`, `stickyParticle_isUnique_barycenter_real` |
| Theorem 1.1-(i) | Existence of generalized Wasserstein barycenter | `exists_minimizer_barycenterEnergy` |
| Theorem 1.1-(ii) | Uniqueness when `supp(λ⁺)` is an atom | `existsUnique_minimizer_barycenterEnergy_of_support_posPart_eq_singleton`, `existsUnique_minimizer_barycenterEnergy_of_posPart_dirac` |
| Theorem 1.2-(i) | Strong `W₂` & weak `𝒫₂^w(H)` Γ-/Mosco-convergence | `tendstoGamma_barycenterEnergy_weak`, `tendstoGamma_barycenterEnergy_strong`, `isMoscoConvergent_barycenterEnergy` |
| Theorem 1.2-(ii) | Precompactness of minimizers in `𝒫₂^w(H)` | `isRelativelySeqCompact_minimizers_barycenterEnergy` |
| Theorem 1.2-(iii) | Cluster points minimize limit energy & infima converge | `isMinOn_and_tendsto_barycenterEnergy_of_subseq_minimizers`, `tendsto_barycenterEnergy_minimizers_iInf`, `tendsto_iInf_barycenterEnergy` |
| Theorem 1.3 | 1D existence, uniqueness & quantile projection formula | `existsUnique_minimizer_barycenterEnergy_real`, `quantileLp_barycenter_eq` |
| Lemma 2.2 | Three-plan gluing along a common marginal | `exists_threePlan_gluing` |
| Proposition 2.3 | Characterization of convergence in `𝒫₂^{sw}(H_s × H_w)` | `tendsto_strongWeakCoupling_iff` |
| Corollary 2.4-(i),(ii) | Sequential convergence & compactness in `𝒫₂^w(H)` | `tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove`, `isRelativelySeqCompact_weakWasserstein_iff_bddAbove` |
| Theorem 3.1 & Remark 3.2 | Hilbert & `L²(0,1)` monotone-cone minimization | `existsUnique_minimizer_hilbert_signedEnergy`, `existsUnique_minimizer_l2_monotoneCone` |
| Lemma 3.4 | 1D discrete barycenter `W₂`-stability | `dist_discrete_barycenter_real_le` |
| Remark 3.5 & §3.2 | Weight inversion & Gaussian-to-Dirac example | `invert_barycenter_weights_real`, `dirac_is_unique_generalized_barycenter_of_gaussians` |
| Lemma 4.1 | Coercive quadratic lower bound on `ℰ(μ)` | `lower_bound_barycenterEnergy` |
| Naldi–Savaré Thm 3.8 | Strong-weak stability of `Γ_o` optimal couplings | `isOptimalCoupling_of_tendsto_strong_weak` |
| Lemma 4.2 | Continuity of `ℛ(ν, μ)` in `W₂ × 𝒫₂^w(H)` | `tendsto_interactionTerm_of_tendsto_strong_weak` |
| Def 5.1 & Lemma 5.2 | Generalized geodesics & curve extension lemma | `IsGeneralizedGeodesicWithBasepoint`, `exists_curveExtension_plan` |
| Theorem 5.3 & Corollary 5.5 | `1`-convexity & Cauchy minimizing sequences | `onePositiveEnergy_one_convex`, `cauchySeq_of_tendsto_iInf_onePositiveEnergy` |
| Subsection 5.3 | Counterexample to uniqueness in `ℝ²` (`λ⁺` non-atomic) | `not_unique_minimizer_two_positive_weights_euclidean_two` |
| Defs 6.1–6.2 | Equicoercivity & Mosco/Γ-convergence definitions | `IsEquicoerciveSeq`, `IsGammaConvergent`, `IsMoscoConvergent` |
| Theorem 6.3 (`[0,1]`) | Skorohod representation on a Polish space | `MeasureTheory.exists_skorohodRepresentation_unitInterval` (`PaperLib`) |
| Lemma 6.4 | Continuity of `∫ ℛ(ν, μ_k) dη_k` | `tendsto_integral_interactionTerm_of_tendsto_secondMomentSq` |
| Lemmas 6.5–6.7 | Γ-liminf, constant recovery Γ-limsup, equicoercivity | `barycenterEnergy_le_liminf_gamma`, `limsup_barycenterEnergy_const_le`, `isEquicoerciveSeq_barycenterEnergy` |

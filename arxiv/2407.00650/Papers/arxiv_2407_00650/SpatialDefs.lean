module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00650.EnergyScore
import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Order.Prod.Lex.Basic

/-!
# Spatial Grid, Patch Summary Statistics, and Anisotropy Definitions

This module defines the spatial grid carriers, localized marginal projections, patch summary
statistics, spatial and directed variograms, axes and bisector isotropy transformations,
anisotropic scores, patched energy score, $p$-variation transformation and score, CRPS of spatial
mean, squared error of fraction of threshold exceedance, and the power-exponential Gaussian random
field model from Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules for Multivariate
Probabilistic Forecasts based on Aggregation and Transformation* (`arXiv:2407.00650v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.Grid2D`, `Papers.arxiv_2407_00650.gridPoint`,
  `Papers.arxiv_2407_00650.siteProj`, `Papers.arxiv_2407_00650.pairProj`,
  `Papers.arxiv_2407_00650.bivariatePairScore`, `Papers.arxiv_2407_00650.subvectorProj`,
  `Papers.arxiv_2407_00650.patchProjectionScore`, `Papers.arxiv_2407_00650.gridPatchEmb`, and
  `Papers.arxiv_2407_00650.gridPatchProj`.
* `Papers.arxiv_2407_00650.patchMean`, `Papers.arxiv_2407_00650.patchTotal`,
  `Papers.arxiv_2407_00650.patchMin`, `Papers.arxiv_2407_00650.patchMax`,
  `Papers.arxiv_2407_00650.patchVariance`, `Papers.arxiv_2407_00650.patchMoment`, and
  `Papers.arxiv_2407_00650.patchFTE`.
* `Papers.arxiv_2407_00650.spatialVariogramTransform`,
  `Papers.arxiv_2407_00650.spatialVariogramScore`, `Papers.arxiv_2407_00650.validShiftPairs`,
  `Papers.arxiv_2407_00650.validGridShifts`, `Papers.arxiv_2407_00650.directedVariogram`,
  `Papers.arxiv_2407_00650.axesIsotropyTransform`,
  `Papers.arxiv_2407_00650.bisectorIsotropyTransform`,
  `Papers.arxiv_2407_00650.anisotropicScoreAgg`, and
  `Papers.arxiv_2407_00650.anisotropicScoreSingle`.
* `Papers.arxiv_2407_00650.spatialEnergyScore`,
  `Papers.arxiv_2407_00650.patchedEnergyScore`, `Papers.arxiv_2407_00650.cell00`,
  `Papers.arxiv_2407_00650.cell10`, `Papers.arxiv_2407_00650.cell01`,
  `Papers.arxiv_2407_00650.cell11`, `Papers.arxiv_2407_00650.pVariationDiff`,
  `Papers.arxiv_2407_00650.pVariationTransform`, `Papers.arxiv_2407_00650.pVariationScore`,
  `Papers.arxiv_2407_00650.crpsSpatialMean`, `Papers.arxiv_2407_00650.seFTE`,
  `Papers.arxiv_2407_00650.powerExpCovMatrix`,
  `Papers.arxiv_2407_00650.posSemidef_powerExpCovMatrix`, and
  `Papers.arxiv_2407_00650.powerExpGaussianField`.

## Source correspondence

* Section 4.1 (lines 396–417): `siteProj`, `pairProj`, `bivariatePairScore`, `subvectorProj`,
  `patchProjectionScore`, `gridPatchEmb`, `gridPatchProj`.
* Section 4.2, Eqs. (17)–(19) (`\label{eq:mean_P}`,
  lines 420–477): `patchMean`, `patchTotal`, `patchMin`, `patchMax`, `patchVariance`,
  `patchMoment`, `patchFTE`, `spatialVariogramTransform`, `validShiftPairs`, `validGridShifts`,
  `directedVariogram`, `axesIsotropyTransform`.
* Section 5, Eq. (20) (`\label{eq:obs_simu}`, lines 499–503), Section 5.2 (lines 580–592),
  Section 5.3, Eqs. (21)–(22) (`\label{eq:as_wh}`, lines 667–679),
  Section 5.4 (lines 705–736), and Appendix E (lines 1162–1236): `Grid2D`, `gridPoint`,
  `spatialVariogramScore`, `spatialEnergyScore`, `patchedEnergyScore`, `pVariationDiff`,
  `pVariationTransform`, `pVariationScore`, `bisectorIsotropyTransform`, `anisotropicScoreAgg`,
  `anisotropicScoreSingle`, `crpsSpatialMean`, `seFTE`, `powerExpCovMatrix`,
  `posSemidef_powerExpCovMatrix`, `powerExpGaussianField`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00650

/-! ### Regular 2D Spatial Grid and Localized Marginal Projections -/

section GridAndProjections

@[fun_prop]
private lemma continuous_eval_euclidean {ι : Type*} (i : ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i

/-- Regular two-dimensional grid $\mathcal{D} = \{1, \dots, d\} \times \{1, \dots, d\}$, indexed by
`Fin d × Fin d`. -/
abbrev Grid2D (d : ℕ) : Type := Fin d × Fin d

/-- Euclidean embedding of a grid site $s = (i, j) \in \mathrm{Grid2D}\,d$ as
$(i + 1, j + 1) \in \{1, \dots, d\}^2 \subset \mathbb{R}^2$. -/
noncomputable def gridPoint {d : ℕ} (s : Grid2D d) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(s.1 : ℝ) + 1, (s.2 : ℝ) + 1]

/-- Unfolding lemma for `gridPoint`. -/
theorem gridPoint_def {d : ℕ} (s : Grid2D d) :
    gridPoint s = WithLp.toLp 2 ![(s.1 : ℝ) + 1, (s.2 : ℝ) + 1] := by rfl

/-- First coordinate of `gridPoint`. -/
@[simp, grind =]
theorem gridPoint_zero {d : ℕ} (s : Grid2D d) :
    gridPoint s 0 = (s.1 : ℝ) + 1 := by rfl

/-- Second coordinate of `gridPoint`. -/
@[simp, grind =]
theorem gridPoint_one {d : ℕ} (s : Grid2D d) :
    gridPoint s 1 = (s.2 : ℝ) + 1 := by rfl

/-- Coordinatewise difference of two embedded grid points:
$\mathrm{gridPoint}(s) - \mathrm{gridPoint}(s') = (s_1 - s'_1, s_2 - s'_2)$. -/
theorem gridPoint_sub {d : ℕ} (s s' : Grid2D d) :
    gridPoint s - gridPoint s' =
      WithLp.toLp 2 ![(s.1 : ℝ) - (s'.1 : ℝ), (s.2 : ℝ) - (s'.2 : ℝ)] := by
  ext k
  fin_cases k <;> simp [add_sub_add_right_eq_sub]

/-- Univariate site projection $T_s(\bm{x}) = x_s$ on `EuclideanSpace ℝ ι`. -/
def siteProj {ι : Type*} (s : ι) (x : EuclideanSpace ℝ ι) : ℝ := x s

/-- Unfolding lemma for `siteProj`. -/
theorem siteProj_def {ι : Type*} (s : ι) (x : EuclideanSpace ℝ ι) :
    siteProj s x = x s := by rfl

/-- Pointwise evaluation of `siteProj`. -/
@[simp, grind =]
theorem siteProj_apply {ι : Type*} (s : ι) (x : EuclideanSpace ℝ ι) :
    siteProj s x = x s := by rfl

/-- On `Fin d`, `siteProj i` agrees identically with `coordProj i`. -/
theorem siteProj_eq_coordProj {d : ℕ} (i : Fin d) :
    siteProj i = coordProj i := by
  ext x
  simp

/-- Continuity of `siteProj s` on a Euclidean space. -/
@[fun_prop]
theorem continuous_siteProj {ι : Type*} (s : ι) :
    Continuous (siteProj s) :=
  PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) s

/-- Measurability of `siteProj s` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_siteProj {ι : Type*} [Finite ι] (s : ι) :
    Measurable (siteProj s) :=
  (continuous_siteProj s).measurable

/-- Bivariate pair projection $T_{(i, j)}(\bm{x}) = (x_i, x_j) \in \mathbb{R}^2$. -/
noncomputable def pairProj {ι : Type*} (i j : ι) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x i, x j]

/-- Unfolding lemma for `pairProj`. -/
theorem pairProj_def {ι : Type*} (i j : ι) (x : EuclideanSpace ℝ ι) :
    pairProj i j x = WithLp.toLp 2 ![x i, x j] := by rfl

/-- First coordinate of `pairProj`. -/
@[simp, grind =]
theorem pairProj_zero {ι : Type*} (i j : ι) (x : EuclideanSpace ℝ ι) :
    pairProj i j x 0 = x i := by rfl

/-- Second coordinate of `pairProj`. -/
@[simp, grind =]
theorem pairProj_one {ι : Type*} (i j : ι) (x : EuclideanSpace ℝ ι) :
    pairProj i j x 1 = x j := by rfl

/-- Continuity of `pairProj i j` on a Euclidean space. -/
@[fun_prop]
theorem continuous_pairProj {ι : Type*} (i j : ι) :
    Continuous (pairProj i j) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
  · exact PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j

/-- Measurability of `pairProj i j` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_pairProj {ι : Type*} [Finite ι] (i j : ι) :
    Measurable (pairProj i j) :=
  (continuous_pairProj i j).measurable

/-- Aggregated bivariate projection scoring rule over distinct ordered pairs $(i, j)$ with
$i \neq j$: $\sum_{i \neq j} w_{i, j} S(T_{(i, j)}(F), T_{(i, j)}(\bm{y}))$. -/
noncomputable def bivariatePairScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ScoringRule (EuclideanSpace ℝ (Fin 2))) (w : ι → ι → ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * transformScoringRule S (pairProj i j) F y

/-- Unfolding lemma for `bivariatePairScore`. -/
theorem bivariatePairScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ScoringRule (EuclideanSpace ℝ (Fin 2))) (w : ι → ι → ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    bivariatePairScore S w F y =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * transformScoringRule S (pairProj i j) F y := by
  rfl

/-- Pointwise evaluation of `bivariatePairScore`. -/
@[simp, grind =]
theorem bivariatePairScore_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ScoringRule (EuclideanSpace ℝ (Fin 2))) (w : ι → ι → ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    bivariatePairScore S w F y =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * transformScoringRule S (pairProj i j) F y := by
  rfl

/-- Localized $k$-dimensional marginal projection $T_p(\bm{x}) = (x_{p(r)})_{r \in \mathrm{Fin}\,k}$
determined by an injection $p : \mathrm{Fin}\,k \hookrightarrow \iota$. -/
noncomputable def subvectorProj {ι : Type*} {k : ℕ} (p : Fin k ↪ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun r ↦ x (p r))

/-- Unfolding lemma for `subvectorProj`. -/
theorem subvectorProj_def {ι : Type*} {k : ℕ} (p : Fin k ↪ ι) (x : EuclideanSpace ℝ ι) :
    subvectorProj p x = WithLp.toLp 2 (fun r ↦ x (p r)) := by rfl

/-- Coordinate evaluation of `subvectorProj`. -/
@[simp, grind =]
theorem subvectorProj_apply {ι : Type*} {k : ℕ} (p : Fin k ↪ ι) (x : EuclideanSpace ℝ ι)
    (r : Fin k) : subvectorProj p x r = x (p r) := by rfl

/-- Continuity of `subvectorProj p`. -/
@[fun_prop]
theorem continuous_subvectorProj {ι : Type*} {k : ℕ} (p : Fin k ↪ ι) :
    Continuous (subvectorProj p) :=
  (PiLp.continuous_toLp 2 fun _ : Fin k ↦ ℝ).comp
    (continuous_pi fun r ↦ PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (p r))

/-- Measurability of `subvectorProj p`. -/
@[fun_prop]
theorem measurable_subvectorProj {ι : Type*} [Finite ι] {k : ℕ} (p : Fin k ↪ ι) :
    Measurable (subvectorProj p) :=
  (continuous_subvectorProj p).measurable

/-- Aggregated $k$-dimensional patch-projection scoring rule
$\sum_{p \in \mathcal{P}} w_p S(T_p(F), T_p(\bm{y}))$. -/
noncomputable def patchProjectionScore {ι : Type*} {k : ℕ}
    (S : ScoringRule (EuclideanSpace ℝ (Fin k))) (patches : Finset (Fin k ↪ ι))
    (w : (Fin k ↪ ι) → ℝ) (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ p ∈ patches, w p * transformScoringRule S (subvectorProj p) F y

/-- Unfolding lemma for `patchProjectionScore`. -/
theorem patchProjectionScore_def {ι : Type*} {k : ℕ}
    (S : ScoringRule (EuclideanSpace ℝ (Fin k))) (patches : Finset (Fin k ↪ ι))
    (w : (Fin k ↪ ι) → ℝ) (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    patchProjectionScore S patches w F y =
      ∑ p ∈ patches, w p * transformScoringRule S (subvectorProj p) F y := by rfl

/-- Pointwise evaluation of `patchProjectionScore`. -/
@[simp, grind =]
theorem patchProjectionScore_apply {ι : Type*} {k : ℕ}
    (S : ScoringRule (EuclideanSpace ℝ (Fin k))) (patches : Finset (Fin k ↪ ι))
    (w : (Fin k ↪ ι) → ℝ) (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    patchProjectionScore S patches w F y =
      ∑ p ∈ patches, w p * transformScoringRule S (subvectorProj p) F y := by rfl

/-- Deterministic lexicographic enumeration $\mathrm{Fin}\,|P| \hookrightarrow \mathrm{Grid2D}\,d$
of a spatial patch $P \subseteq \mathrm{Grid2D}\,d$. -/
def gridPatchEmb {d : ℕ} (P : Finset (Grid2D d)) : Fin P.card ↪ Grid2D d :=
  (((P.map toLex.toEmbedding).orderEmbOfFin (Finset.card_map _)).toEmbedding).trans
    ofLex.toEmbedding

/-- Every index produced by `gridPatchEmb P` belongs to `P`. -/
theorem gridPatchEmb_mem {d : ℕ} (P : Finset (Grid2D d)) (r : Fin P.card) :
    gridPatchEmb P r ∈ P := by
  have hmem := Finset.orderEmbOfFin_mem (P.map toLex.toEmbedding) (Finset.card_map _) r
  rcases Finset.mem_map.mp hmem with ⟨s, hs, hseq⟩
  change ofLex ((P.map toLex.toEmbedding).orderEmbOfFin (Finset.card_map _) r) ∈ P
  rw [← hseq]
  exact hs

/-- The image of `Finset.univ` under `gridPatchEmb P` is `P`. -/
theorem map_univ_gridPatchEmb {d : ℕ} (P : Finset (Grid2D d)) :
    Finset.univ.map (gridPatchEmb P) = P := by
  refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) (by simp)
  rcases Finset.mem_map.mp hs with ⟨r, -, rfl⟩
  exact gridPatchEmb_mem P r

/-- Projection of a spatial field on `Grid2D d` onto a patch `P : Finset (Grid2D d)`, valued in
`EuclideanSpace ℝ (Fin P.card)`. -/
noncomputable def gridPatchProj {d : ℕ} (P : Finset (Grid2D d))
    (x : EuclideanSpace ℝ (Grid2D d)) : EuclideanSpace ℝ (Fin P.card) :=
  subvectorProj (gridPatchEmb P) x

/-- Unfolding lemma for `gridPatchProj`. -/
theorem gridPatchProj_def {d : ℕ} (P : Finset (Grid2D d))
    (x : EuclideanSpace ℝ (Grid2D d)) :
    gridPatchProj P x = subvectorProj (gridPatchEmb P) x := by rfl

/-- Coordinate evaluation of `gridPatchProj`. -/
@[simp, grind =]
theorem gridPatchProj_apply {d : ℕ} (P : Finset (Grid2D d))
    (x : EuclideanSpace ℝ (Grid2D d)) (r : Fin P.card) :
    gridPatchProj P x r = x (gridPatchEmb P r) := by rfl

/-- Continuity of `gridPatchProj P`. -/
@[fun_prop]
theorem continuous_gridPatchProj {d : ℕ} (P : Finset (Grid2D d)) :
    Continuous (gridPatchProj P) :=
  continuous_subvectorProj (gridPatchEmb P)

/-- Measurability of `gridPatchProj P`. -/
@[fun_prop]
theorem measurable_gridPatchProj {d : ℕ} (P : Finset (Grid2D d)) :
    Measurable (gridPatchProj P) :=
  measurable_subvectorProj (gridPatchEmb P)

end GridAndProjections

/-! ### Patch Summary Statistics -/

section PatchSummaryStatistics

variable {ι : Type*}

/-- Spatial mean summary transformation over a patch `P`:
$\mathrm{mean}_P(\bm{x}) = \frac{1}{|P|} \sum_{i \in P} x_i$. -/
noncomputable def patchMean (P : Finset ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ i ∈ P, x i

/-- Unfolding lemma for `patchMean`. -/
theorem patchMean_def (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchMean P x = (P.card : ℝ)⁻¹ * ∑ i ∈ P, x i := by rfl

/-- Pointwise evaluation of `patchMean`. -/
@[simp, grind =]
theorem patchMean_apply (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchMean P x = (P.card : ℝ)⁻¹ * ∑ i ∈ P, x i := by rfl

/-- Continuity of `patchMean P` on a Euclidean space. -/
@[fun_prop]
theorem continuous_patchMean (P : Finset ι) :
    Continuous (patchMean P) := by
  unfold patchMean
  fun_prop

/-- Measurability of `patchMean P` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchMean [Finite ι] (P : Finset ι) :
    Measurable (patchMean P) :=
  (continuous_patchMean P).measurable

/-- Total (sum) summary transformation over a patch `P`:
$\mathrm{total}_P(\bm{x}) = \sum_{i \in P} x_i$. -/
noncomputable def patchTotal (P : Finset ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i ∈ P, x i

/-- Unfolding lemma for `patchTotal`. -/
theorem patchTotal_def (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchTotal P x = ∑ i ∈ P, x i := by rfl

/-- Pointwise evaluation of `patchTotal`. -/
@[simp, grind =]
theorem patchTotal_apply (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchTotal P x = ∑ i ∈ P, x i := by rfl

/-- Continuity of `patchTotal P` on a Euclidean space. -/
@[fun_prop]
theorem continuous_patchTotal (P : Finset ι) :
    Continuous (patchTotal P) := by
  unfold patchTotal
  fun_prop

/-- Measurability of `patchTotal P` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchTotal [Finite ι] (P : Finset ι) :
    Measurable (patchTotal P) :=
  (continuous_patchTotal P).measurable

/-- Minimum summary transformation over a nonempty patch `P`:
$\mathrm{min}_P(\bm{x}) = \min_{i \in P} x_i$. -/
def patchMin (P : Finset ι) (hP : P.Nonempty) (x : EuclideanSpace ℝ ι) : ℝ :=
  P.inf' hP (fun i ↦ x i)

/-- Unfolding lemma for `patchMin`. -/
theorem patchMin_def (P : Finset ι) (hP : P.Nonempty) (x : EuclideanSpace ℝ ι) :
    patchMin P hP x = P.inf' hP (fun i ↦ x i) := by rfl

/-- Pointwise evaluation of `patchMin`. -/
@[simp, grind =]
theorem patchMin_apply (P : Finset ι) (hP : P.Nonempty) (x : EuclideanSpace ℝ ι) :
    patchMin P hP x = P.inf' hP (fun i ↦ x i) := by rfl

/-- Continuity of `patchMin P hP` on a Euclidean space. -/
@[fun_prop]
theorem continuous_patchMin (P : Finset ι) (hP : P.Nonempty) :
    Continuous (patchMin P hP) := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hEq : patchMin {a} (Finset.singleton_nonempty a) =
        fun x : EuclideanSpace ℝ ι ↦ x a := by
      ext x
      simp
    rw [hEq]
    exact PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a
  | cons a s ha hs ih =>
    have hEq : patchMin (Finset.cons a s ha) (Finset.cons_nonempty ha) =
        fun x : EuclideanSpace ℝ ι ↦ min (x a) (patchMin s hs x) := by
      ext x
      exact Finset.inf'_cons hs _
    rw [hEq]
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).min ih

/-- Measurability of `patchMin P hP` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchMin [Finite ι] (P : Finset ι) (hP : P.Nonempty) :
    Measurable (patchMin P hP) :=
  (continuous_patchMin P hP).measurable

/-- Maximum summary transformation over a nonempty patch `P`:
$\mathrm{max}_P(\bm{x}) = \max_{i \in P} x_i$. -/
def patchMax (P : Finset ι) (hP : P.Nonempty) (x : EuclideanSpace ℝ ι) : ℝ :=
  P.sup' hP (fun i ↦ x i)

/-- Unfolding lemma for `patchMax`. -/
theorem patchMax_def (P : Finset ι) (hP : P.Nonempty) (x : EuclideanSpace ℝ ι) :
    patchMax P hP x = P.sup' hP (fun i ↦ x i) := by rfl

/-- Pointwise evaluation of `patchMax`. -/
@[simp, grind =]
theorem patchMax_apply (P : Finset ι) (hP : P.Nonempty) (x : EuclideanSpace ℝ ι) :
    patchMax P hP x = P.sup' hP (fun i ↦ x i) := by rfl

/-- Continuity of `patchMax P hP` on a Euclidean space. -/
@[fun_prop]
theorem continuous_patchMax (P : Finset ι) (hP : P.Nonempty) :
    Continuous (patchMax P hP) := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hEq : patchMax {a} (Finset.singleton_nonempty a) =
        fun x : EuclideanSpace ℝ ι ↦ x a := by
      ext x
      simp
    rw [hEq]
    exact PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a
  | cons a s ha hs ih =>
    have hEq : patchMax (Finset.cons a s ha) (Finset.cons_nonempty ha) =
        fun x : EuclideanSpace ℝ ι ↦ max (x a) (patchMax s hs x) := by
      ext x
      exact Finset.sup'_cons hs _
    rw [hEq]
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).max ih

/-- Measurability of `patchMax P hP` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchMax [Finite ι] (P : Finset ι) (hP : P.Nonempty) :
    Measurable (patchMax P hP) :=
  (continuous_patchMax P hP).measurable

/-- Empirical variance summary transformation over a patch `P`:
$\mathrm{Var}_P(\bm{x}) = \frac{1}{|P|} \sum_{i \in P} (x_i - \mathrm{mean}_P(\bm{x}))^2$. -/
noncomputable def patchVariance (P : Finset ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i - patchMean P x) ^ 2

/-- Unfolding lemma for `patchVariance`. -/
theorem patchVariance_def (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchVariance P x = (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i - patchMean P x) ^ 2 := by rfl

/-- Pointwise evaluation of `patchVariance`. -/
@[simp, grind =]
theorem patchVariance_apply (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchVariance P x = (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i - patchMean P x) ^ 2 := by rfl

/-- Continuity of `patchVariance P` on a Euclidean space. -/
@[fun_prop]
theorem continuous_patchVariance (P : Finset ι) :
    Continuous (patchVariance P) := by
  unfold patchVariance
  fun_prop

/-- Measurability of `patchVariance P` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchVariance [Finite ι] (P : Finset ι) :
    Measurable (patchVariance P) :=
  (continuous_patchVariance P).measurable

/-- Raw $n$-th moment summary transformation over a patch `P`:
$\mathrm{M}_{n, P}(\bm{x}) = \frac{1}{|P|} \sum_{i \in P} x_i^n$. -/
noncomputable def patchMoment (n : ℕ) (P : Finset ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i) ^ n

/-- Unfolding lemma for `patchMoment`. -/
theorem patchMoment_def (n : ℕ) (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchMoment n P x = (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i) ^ n := by rfl

/-- Pointwise evaluation of `patchMoment`. -/
@[simp, grind =]
theorem patchMoment_apply (n : ℕ) (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchMoment n P x = (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i) ^ n := by rfl

/-- Continuity of `patchMoment n P` on a Euclidean space. -/
@[fun_prop]
theorem continuous_patchMoment (n : ℕ) (P : Finset ι) :
    Continuous (patchMoment n P) := by
  unfold patchMoment
  fun_prop

/-- Measurability of `patchMoment n P` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchMoment [Finite ι] (n : ℕ) (P : Finset ι) :
    Measurable (patchMoment n P) :=
  (continuous_patchMoment n P).measurable

/-- Fraction of threshold exceedance (FTE) over a patch `P` at threshold `t`:
$\mathrm{FTE}_{P, t}(\bm{x}) = \frac{1}{|P|} \sum_{i \in P} \mathbf{1}_{\{x_i \ge t\}}$. -/
noncomputable def patchFTE (P : Finset ι) (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ i ∈ P, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i)

/-- Unfolding lemma for `patchFTE`. -/
theorem patchFTE_def (P : Finset ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    patchFTE P t x =
      (P.card : ℝ)⁻¹ * ∑ i ∈ P, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i) := by rfl

/-- Pointwise evaluation of `patchFTE`. -/
@[simp, grind =]
theorem patchFTE_apply (P : Finset ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    patchFTE P t x =
      (P.card : ℝ)⁻¹ * ∑ i ∈ P, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i) := by rfl

/-- Measurability of `patchFTE P t` on a finite-dimensional Euclidean space. -/
@[fun_prop]
theorem measurable_patchFTE [Finite ι] (P : Finset ι) (t : ℝ) :
    Measurable (patchFTE P t) :=
  measurable_const.mul (Finset.measurable_sum P fun i _ ↦
    (measurable_const.indicator measurableSet_Ici).comp
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable)

end PatchSummaryStatistics

/-! ### Spatial Variogram, Directed Variogram, Isotropy, and Anisotropic Scores -/

section SpatialVariogramAndIsotropy

/-- Spatial pairwise variogram transformation of order `p` on `Grid2D d`:
$\gamma_{\bm{i}, \bm{j}}(\bm{x}) = |x_{\bm{i}} - x_{\bm{j}}|^p$. -/
noncomputable def spatialVariogramTransform {d : ℕ} (p : ℝ) (i j : Grid2D d)
    (x : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  |x i - x j| ^ p

/-- Unfolding lemma for `spatialVariogramTransform`. -/
theorem spatialVariogramTransform_def {d : ℕ} (p : ℝ) (i j : Grid2D d)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramTransform p i j x = |x i - x j| ^ p := by rfl

/-- Pointwise evaluation of `spatialVariogramTransform`. -/
@[simp, grind =]
theorem spatialVariogramTransform_apply {d : ℕ} (p : ℝ) (i j : Grid2D d)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramTransform p i j x = |x i - x j| ^ p := by rfl

/-- Measurability of `spatialVariogramTransform p i j`. -/
@[fun_prop]
theorem measurable_spatialVariogramTransform {d : ℕ} (p : ℝ) (i j : Grid2D d) :
    Measurable (spatialVariogramTransform p i j) := by
  have hdiff : Continuous (fun x : EuclideanSpace ℝ (Grid2D d) ↦ |x i - x j|) :=
    ((PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ j)).abs
  exact hdiff.measurable.pow_const p

/-- Spatial variogram score of order `p` on `Grid2D d`:
$\mathrm{VS}_p(F, \bm{y}) = \sum_{s, s' \in \mathcal{D}} w_{s, s'}
(\mathbb{E}_F[|X_s - X_{s'}|^p] - |y_s - y_{s'}|^p)^2$. -/
noncomputable def spatialVariogramScore {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  ∑ s : Grid2D d, ∑ s' : Grid2D d,
    w s s' * ((∫ x, |x s - x s'| ^ p ∂F) - |y s - y s'| ^ p) ^ 2

/-- Unfolding lemma for `spatialVariogramScore`. -/
theorem spatialVariogramScore_def {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramScore p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * ((∫ x, |x s - x s'| ^ p ∂F) - |y s - y s'| ^ p) ^ 2 := by rfl

/-- Pointwise evaluation of `spatialVariogramScore`. -/
@[simp, grind =]
theorem spatialVariogramScore_apply {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramScore p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * ((∫ x, |x s - x s'| ^ p ∂F) - |y s - y s'| ^ p) ^ 2 := by rfl

/-- Ordered grid-point pairs $(\bm{i}, \bm{j}) \in \mathcal{D} \times \mathcal{D}$ separated by
an integer displacement $\bm{h} = (h_1, h_2) \in \mathbb{Z}^2$, i.e. $\bm{j} = \bm{i} + \bm{h}$. -/
def validShiftPairs (d : ℕ) (h : ℤ × ℤ) : Finset (Grid2D d × Grid2D d) :=
  Finset.univ.filter fun pq : Grid2D d × Grid2D d ↦
    (pq.2.1 : ℤ) = (pq.1.1 : ℤ) + h.1 ∧ (pq.2.2 : ℤ) = (pq.1.2 : ℤ) + h.2

/-- Membership characterization for `validShiftPairs`. -/
@[simp, grind =]
theorem mem_validShiftPairs {d : ℕ} {h : ℤ × ℤ} {pq : Grid2D d × Grid2D d} :
    pq ∈ validShiftPairs d h ↔
      (pq.2.1 : ℤ) = (pq.1.1 : ℤ) + h.1 ∧ (pq.2.2 : ℤ) = (pq.1.2 : ℤ) + h.2 := by
  simp [validShiftPairs]

/-- Shifted grid domain $\mathcal{D}(\bm{h}) = \{\bm{i} \in \mathcal{D} : \bm{i} + \bm{h} \in
\mathcal{D}\}$. -/
def validGridShifts (d : ℕ) (h : ℤ × ℤ) : Finset (Grid2D d) :=
  (validShiftPairs d h).image Prod.fst

/-- Unfolding lemma for `validGridShifts`. -/
theorem validGridShifts_def (d : ℕ) (h : ℤ × ℤ) :
    validGridShifts d h = (validShiftPairs d h).image Prod.fst := by rfl

/-- The first projection `Prod.fst` is injective on `validShiftPairs d h`, so
$|\mathcal{D}(\bm{h})| = |\mathrm{validShiftPairs}\,d\,\bm{h}|$. -/
theorem card_validGridShifts_eq_card_validShiftPairs (d : ℕ) (h : ℤ × ℤ) :
    (validGridShifts d h).card = (validShiftPairs d h).card := by
  refine Finset.card_image_of_injOn fun pq₁ hpq₁ pq₂ hpq₂ hfst ↦ ?_
  rw [Finset.mem_coe, mem_validShiftPairs] at hpq₁ hpq₂
  have h1 : (pq₁.1.1 : ℕ) = (pq₂.1.1 : ℕ) := congr_arg (fun s : Grid2D d ↦ (s.1 : ℕ)) hfst
  have h2 : (pq₁.1.2 : ℕ) = (pq₂.1.2 : ℕ) := congr_arg (fun s : Grid2D d ↦ (s.2 : ℕ)) hfst
  ext
  · exact h1
  · exact h2
  · omega
  · omega

/-- Coordinate-bounds characterization of membership in `validGridShifts d h`. -/
theorem mem_validGridShifts_iff {d : ℕ} {h : ℤ × ℤ} {i : Grid2D d} :
    i ∈ validGridShifts d h ↔
      0 ≤ (i.1 : ℤ) + h.1 ∧ (i.1 : ℤ) + h.1 < (d : ℤ) ∧
      0 ≤ (i.2 : ℤ) + h.2 ∧ (i.2 : ℤ) + h.2 < (d : ℤ) := by
  rw [validGridShifts, Finset.mem_image]
  constructor
  · rintro ⟨⟨i', j⟩, hpq, rfl⟩
    rw [mem_validShiftPairs] at hpq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h10, h1d, h20, h2d⟩
    refine ⟨(i, (⟨((i.1 : ℤ) + h.1).toNat, by omega⟩, ⟨((i.2 : ℤ) + h.2).toNat, by omega⟩)),
      ?_, rfl⟩
    rw [mem_validShiftPairs]
    dsimp only
    constructor <;> omega

/-- Directed empirical variogram of order `p` at lag $\bm{h} \in \mathbb{Z}^2$:
$\gamma_{\bm{x}}(\bm{h}) = \frac{1}{2 |\mathcal{D}(\bm{h})|}
\sum_{\bm{i} \in \mathcal{D}(\bm{h})} |x_{\bm{i}} - x_{\bm{i} + \bm{h}}|^p$. -/
noncomputable def directedVariogram {d : ℕ} (p : ℝ) (h : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  (2 * ((validGridShifts d h).card : ℝ))⁻¹ *
    ∑ pq ∈ validShiftPairs d h, |x pq.1 - x pq.2| ^ p

/-- Unfolding lemma for `directedVariogram`. -/
theorem directedVariogram_def {d : ℕ} (p : ℝ) (h : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    directedVariogram p h x =
      (2 * ((validGridShifts d h).card : ℝ))⁻¹ *
        ∑ pq ∈ validShiftPairs d h, |x pq.1 - x pq.2| ^ p := by rfl

/-- Pointwise evaluation of `directedVariogram`. -/
@[simp, grind =]
theorem directedVariogram_apply {d : ℕ} (p : ℝ) (h : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    directedVariogram p h x =
      (2 * ((validGridShifts d h).card : ℝ))⁻¹ *
        ∑ pq ∈ validShiftPairs d h, |x pq.1 - x pq.2| ^ p := by rfl

/-- Measurability of `directedVariogram p h`. -/
@[fun_prop]
theorem measurable_directedVariogram {d : ℕ} (p : ℝ) (h : ℤ × ℤ) :
    Measurable (directedVariogram (d := d) p h) :=
  measurable_const.mul (Finset.measurable_sum (validShiftPairs d h) fun pq _ ↦
    measurable_spatialVariogramTransform p pq.1 pq.2)

/-- Axes isotropy pre-rank transformation at integer scale `h`:
$T_{\mathrm{iso}, h}(\bm{x}) = - \frac{(\gamma_{\bm{x}}((h, 0)) - \gamma_{\bm{x}}((0, h)))^2}
{2 \gamma_{\bm{x}}((h, 0))^2 / |\mathcal{D}((h, 0))| +
 2 \gamma_{\bm{x}}((0, h))^2 / |\mathcal{D}((0, h))|}$. -/
noncomputable def axesIsotropyTransform {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  -(directedVariogram p (h, 0) x - directedVariogram p (0, h) x) ^ 2 /
    (2 * (directedVariogram p (h, 0) x) ^ 2 / ((validGridShifts d (h, 0)).card : ℝ) +
      2 * (directedVariogram p (0, h) x) ^ 2 / ((validGridShifts d (0, h)).card : ℝ))

/-- Unfolding lemma for `axesIsotropyTransform`. -/
theorem axesIsotropyTransform_def {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    axesIsotropyTransform p h x =
      -(directedVariogram p (h, 0) x - directedVariogram p (0, h) x) ^ 2 /
        (2 * (directedVariogram p (h, 0) x) ^ 2 / ((validGridShifts d (h, 0)).card : ℝ) +
          2 * (directedVariogram p (0, h) x) ^ 2 / ((validGridShifts d (0, h)).card : ℝ)) := by
  rfl

/-- Pointwise evaluation of `axesIsotropyTransform`. -/
@[simp, grind =]
theorem axesIsotropyTransform_apply {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    axesIsotropyTransform p h x =
      -(directedVariogram p (h, 0) x - directedVariogram p (0, h) x) ^ 2 /
        (2 * (directedVariogram p (h, 0) x) ^ 2 / ((validGridShifts d (h, 0)).card : ℝ) +
          2 * (directedVariogram p (0, h) x) ^ 2 / ((validGridShifts d (0, h)).card : ℝ)) := by
  rfl

/-- Measurability of `axesIsotropyTransform p h`. -/
@[fun_prop]
theorem measurable_axesIsotropyTransform {d : ℕ} (p : ℝ) (h : ℤ) :
    Measurable (axesIsotropyTransform (d := d) p h) := by
  have h1 := measurable_directedVariogram (d := d) p (h, 0)
  have h2 := measurable_directedVariogram (d := d) p (0, h)
  exact (((h1.sub h2).pow_const 2).neg).div
    (((h1.pow_const 2).const_mul 2).div_const _ |>.add
      (((h2.pow_const 2).const_mul 2).div_const _))

/-- Bisector isotropy transformation at integer scale `h` along the first and second bisectors
$(h, h)$ and $(-h, h)$:
$T^{\mathrm{bis}}_{\mathrm{iso}, h}(\bm{x}) =
- \frac{(\gamma_{\bm{x}}((h, h)) - \gamma_{\bm{x}}((-h, h)))^2}
{2 \gamma_{\bm{x}}((h, h))^2 / |\mathcal{D}((h, h))| +
 2 \gamma_{\bm{x}}((-h, h))^2 / |\mathcal{D}((-h, h))|}$. -/
noncomputable def bisectorIsotropyTransform {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  -(directedVariogram p (h, h) x - directedVariogram p (-h, h) x) ^ 2 /
    (2 * (directedVariogram p (h, h) x) ^ 2 / ((validGridShifts d (h, h)).card : ℝ) +
      2 * (directedVariogram p (-h, h) x) ^ 2 / ((validGridShifts d (-h, h)).card : ℝ))

/-- Unfolding lemma for `bisectorIsotropyTransform`. -/
theorem bisectorIsotropyTransform_def {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    bisectorIsotropyTransform p h x =
      -(directedVariogram p (h, h) x - directedVariogram p (-h, h) x) ^ 2 /
        (2 * (directedVariogram p (h, h) x) ^ 2 / ((validGridShifts d (h, h)).card : ℝ) +
          2 * (directedVariogram p (-h, h) x) ^ 2 / ((validGridShifts d (-h, h)).card : ℝ)) := by
  rfl

/-- Pointwise evaluation of `bisectorIsotropyTransform`. -/
@[simp, grind =]
theorem bisectorIsotropyTransform_apply {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    bisectorIsotropyTransform p h x =
      -(directedVariogram p (h, h) x - directedVariogram p (-h, h) x) ^ 2 /
        (2 * (directedVariogram p (h, h) x) ^ 2 / ((validGridShifts d (h, h)).card : ℝ) +
          2 * (directedVariogram p (-h, h) x) ^ 2 / ((validGridShifts d (-h, h)).card : ℝ)) := by
  rfl

/-- Measurability of `bisectorIsotropyTransform p h`. -/
@[fun_prop]
theorem measurable_bisectorIsotropyTransform {d : ℕ} (p : ℝ) (h : ℤ) :
    Measurable (bisectorIsotropyTransform (d := d) p h) := by
  have h1 := measurable_directedVariogram (d := d) p (h, h)
  have h2 := measurable_directedVariogram (d := d) p (-h, h)
  exact (((h1.sub h2).pow_const 2).neg).div
    (((h1.pow_const 2).const_mul 2).div_const _ |>.add
      (((h2.pow_const 2).const_mul 2).div_const _))

/-- Scale-aggregated Anisotropic Score:
$\mathrm{AS}(F, \bm{y}) = \sum_{h \in \mathcal{H}} w_h S(T_h(F), T_h(\bm{y}))$. -/
noncomputable def anisotropicScoreAgg {d : ℕ} (S : ScoringRule ℝ)
    (T : ℤ → EuclideanSpace ℝ (Grid2D d) → ℝ) (scales : Finset ℤ) (w : ℤ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  ∑ h ∈ scales, w h * transformScoringRule S (T h) F y

/-- Unfolding lemma for `anisotropicScoreAgg`. -/
theorem anisotropicScoreAgg_def {d : ℕ} (S : ScoringRule ℝ)
    (T : ℤ → EuclideanSpace ℝ (Grid2D d) → ℝ) (scales : Finset ℤ) (w : ℤ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    anisotropicScoreAgg S T scales w F y =
      ∑ h ∈ scales, w h * transformScoringRule S (T h) F y := by rfl

/-- Pointwise evaluation of `anisotropicScoreAgg`. -/
@[simp, grind =]
theorem anisotropicScoreAgg_apply {d : ℕ} (S : ScoringRule ℝ)
    (T : ℤ → EuclideanSpace ℝ (Grid2D d) → ℝ) (scales : Finset ℤ) (w : ℤ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    anisotropicScoreAgg S T scales w F y =
      ∑ h ∈ scales, w h * transformScoringRule S (T h) F y := by rfl

/-- Single-scale squared-error Anisotropic Score:
$S_{T_{\mathrm{iso}, h}}(F, \bm{y}) =
\mathrm{SE}(T_{\mathrm{iso}, h}(F), T_{\mathrm{iso}, h}(\bm{y}))
= (\mathbb{E}_{T_{\mathrm{iso}, h}(F)}[X] - T_{\mathrm{iso}, h}(\bm{y}))^2$. -/
noncomputable def anisotropicScoreSingle {d : ℕ} (T_h : EuclideanSpace ℝ (Grid2D d) → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  transformScoringRule univariateSE T_h F y

/-- Unfolding lemma for `anisotropicScoreSingle`. -/
theorem anisotropicScoreSingle_def {d : ℕ} (T_h : EuclideanSpace ℝ (Grid2D d) → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    anisotropicScoreSingle T_h F y = transformScoringRule univariateSE T_h F y := by rfl

/-- Pointwise evaluation of `anisotropicScoreSingle`. -/
@[simp, grind =]
theorem anisotropicScoreSingle_apply {d : ℕ} (T_h : EuclideanSpace ℝ (Grid2D d) → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    anisotropicScoreSingle T_h F y = transformScoringRule univariateSE T_h F y := by rfl

end SpatialVariogramAndIsotropy

/-! ### Patched Energy Score, $p$-Variation Score, CRPS of Spatial Mean, and SE of FTE -/

section PatchScoresAndPVariation

/-- Full-domain spatial energy score on `EuclideanSpace ℝ (Grid2D d)`:
$\mathrm{ES}_\alpha(F, \bm{y}) = \mathbb{E}_F\|\bm{X} - \bm{y}\|_2^\alpha -
\frac{1}{2}\mathbb{E}_F\|\bm{X} - \bm{X}'\|_2^\alpha$. -/
noncomputable def spatialEnergyScore {d : ℕ} (α : ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  (∫ x, ‖x - y‖ ^ α ∂F) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ α ∂(F.prod F)

/-- Unfolding lemma for `spatialEnergyScore`. -/
theorem spatialEnergyScore_def {d : ℕ} (α : ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialEnergyScore α F y =
      (∫ x, ‖x - y‖ ^ α ∂F) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ α ∂(F.prod F) := by rfl

/-- Pointwise evaluation of `spatialEnergyScore`. -/
@[simp, grind =]
theorem spatialEnergyScore_apply {d : ℕ} (α : ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialEnergyScore α F y =
      (∫ x, ‖x - y‖ ^ α ∂F) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ α ∂(F.prod F) := by rfl

/-- Patched energy score ($\alpha = 1$) aggregated over spatial patches $P \in \mathcal{P}$:
$\mathrm{ES}_{\mathcal{P}, \bm{w}}(F, \bm{y}) = \sum_{P \in \mathcal{P}} w_P
\mathrm{ES}_1(F_P, \bm{y}_P)$. -/
noncomputable def patchedEnergyScore {d : ℕ} (patches : Finset (Finset (Grid2D d)))
    (w : Finset (Grid2D d) → ℝ) (F : Measure (EuclideanSpace ℝ (Grid2D d)))
    (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  ∑ P ∈ patches, w P * transformScoringRule (energyScore 1) (gridPatchProj P) F y

/-- Unfolding lemma for `patchedEnergyScore`. -/
theorem patchedEnergyScore_def {d : ℕ} (patches : Finset (Finset (Grid2D d)))
    (w : Finset (Grid2D d) → ℝ) (F : Measure (EuclideanSpace ℝ (Grid2D d)))
    (y : EuclideanSpace ℝ (Grid2D d)) :
    patchedEnergyScore patches w F y =
      ∑ P ∈ patches, w P * transformScoringRule (energyScore 1) (gridPatchProj P) F y := by rfl

/-- Pointwise evaluation of `patchedEnergyScore`. -/
@[simp, grind =]
theorem patchedEnergyScore_apply {d : ℕ} (patches : Finset (Finset (Grid2D d)))
    (w : Finset (Grid2D d) → ℝ) (F : Measure (EuclideanSpace ℝ (Grid2D d)))
    (y : EuclideanSpace ℝ (Grid2D d)) :
    patchedEnergyScore patches w F y =
      ∑ P ∈ patches, w P * transformScoringRule (energyScore 1) (gridPatchProj P) F y := by rfl

/-- Lower-left corner $\bm{s}$ of an elementary $2 \times 2$ cell indexed by
$\bm{s} \in \mathcal{D}^* = \mathrm{Grid2D}\,m$ inside $\mathrm{Grid2D}\,(m + 1)$. -/
def cell00 {m : ℕ} (s : Grid2D m) : Grid2D (m + 1) := (s.1.castSucc, s.2.castSucc)

/-- Unfolding lemma for `cell00`. -/
theorem cell00_def {m : ℕ} (s : Grid2D m) : cell00 s = (s.1.castSucc, s.2.castSucc) := by rfl

@[simp, grind =]
theorem cell00_fst {m : ℕ} (s : Grid2D m) : (cell00 s).1 = s.1.castSucc := by rfl

@[simp, grind =]
theorem cell00_snd {m : ℕ} (s : Grid2D m) : (cell00 s).2 = s.2.castSucc := by rfl

/-- Lower-right corner $\bm{s} + (1, 0)$ of an elementary $2 \times 2$ cell in
$\mathrm{Grid2D}\,(m + 1)$. -/
def cell10 {m : ℕ} (s : Grid2D m) : Grid2D (m + 1) := (s.1.succ, s.2.castSucc)

/-- Unfolding lemma for `cell10`. -/
theorem cell10_def {m : ℕ} (s : Grid2D m) : cell10 s = (s.1.succ, s.2.castSucc) := by rfl

@[simp, grind =]
theorem cell10_fst {m : ℕ} (s : Grid2D m) : (cell10 s).1 = s.1.succ := by rfl

@[simp, grind =]
theorem cell10_snd {m : ℕ} (s : Grid2D m) : (cell10 s).2 = s.2.castSucc := by rfl

/-- Upper-left corner $\bm{s} + (0, 1)$ of an elementary $2 \times 2$ cell in
$\mathrm{Grid2D}\,(m + 1)$. -/
def cell01 {m : ℕ} (s : Grid2D m) : Grid2D (m + 1) := (s.1.castSucc, s.2.succ)

/-- Unfolding lemma for `cell01`. -/
theorem cell01_def {m : ℕ} (s : Grid2D m) : cell01 s = (s.1.castSucc, s.2.succ) := by rfl

@[simp, grind =]
theorem cell01_fst {m : ℕ} (s : Grid2D m) : (cell01 s).1 = s.1.castSucc := by rfl

@[simp, grind =]
theorem cell01_snd {m : ℕ} (s : Grid2D m) : (cell01 s).2 = s.2.succ := by rfl

/-- Upper-right corner $\bm{s} + (1, 1)$ of an elementary $2 \times 2$ cell in
$\mathrm{Grid2D}\,(m + 1)$. -/
def cell11 {m : ℕ} (s : Grid2D m) : Grid2D (m + 1) := (s.1.succ, s.2.succ)

/-- Unfolding lemma for `cell11`. -/
theorem cell11_def {m : ℕ} (s : Grid2D m) : cell11 s = (s.1.succ, s.2.succ) := by rfl

@[simp, grind =]
theorem cell11_fst {m : ℕ} (s : Grid2D m) : (cell11 s).1 = s.1.succ := by rfl

@[simp, grind =]
theorem cell11_snd {m : ℕ} (s : Grid2D m) : (cell11 s).2 = s.2.succ := by rfl

/-- Elementary planar second-difference increment
$Z_{\bm{s}}(\bm{x}) = x_{\bm{s} + (1, 1)} - x_{\bm{s} + (1, 0)} - x_{\bm{s} + (0, 1)} +
x_{\bm{s}}$ for $\bm{s} \in \mathcal{D}^* = \mathrm{Grid2D}\,m$. -/
def pVariationDiff {m : ℕ} (s : Grid2D m) (x : EuclideanSpace ℝ (Grid2D (m + 1))) : ℝ :=
  x (cell11 s) - x (cell10 s) - x (cell01 s) + x (cell00 s)

/-- Unfolding lemma for `pVariationDiff`. -/
theorem pVariationDiff_def {m : ℕ} (s : Grid2D m) (x : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationDiff s x = x (cell11 s) - x (cell10 s) - x (cell01 s) + x (cell00 s) := by rfl

/-- Pointwise evaluation of `pVariationDiff`. -/
@[simp, grind =]
theorem pVariationDiff_apply {m : ℕ} (s : Grid2D m) (x : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationDiff s x = x (cell11 s) - x (cell10 s) - x (cell01 s) + x (cell00 s) := by rfl

/-- Continuity of `pVariationDiff s`. -/
@[fun_prop]
theorem continuous_pVariationDiff {m : ℕ} (s : Grid2D m) :
    Continuous (pVariationDiff s) := by
  unfold pVariationDiff
  fun_prop

/-- Local $p$-variation transformation at interior grid site $\bm{s} \in \mathcal{D}^*$:
$T_{p\text{-var}, \bm{s}}(\bm{x}) = |x_{\bm{s} + (1, 1)} - x_{\bm{s} + (1, 0)} -
x_{\bm{s} + (0, 1)} + x_{\bm{s}}|^p$. -/
noncomputable def pVariationTransform {m : ℕ} (p : ℝ) (s : Grid2D m)
    (x : EuclideanSpace ℝ (Grid2D (m + 1))) : ℝ :=
  |pVariationDiff s x| ^ p

/-- Unfolding lemma for `pVariationTransform`. -/
theorem pVariationTransform_def {m : ℕ} (p : ℝ) (s : Grid2D m)
    (x : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationTransform p s x = |pVariationDiff s x| ^ p := by rfl

/-- Pointwise evaluation of `pVariationTransform`. -/
@[simp, grind =]
theorem pVariationTransform_apply {m : ℕ} (p : ℝ) (s : Grid2D m)
    (x : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationTransform p s x =
      |x (cell11 s) - x (cell10 s) - x (cell01 s) + x (cell00 s)| ^ p := by rfl

/-- Measurability of `pVariationTransform p s`. -/
@[fun_prop]
theorem measurable_pVariationTransform {m : ℕ} (p : ℝ) (s : Grid2D m) :
    Measurable (pVariationTransform p s) :=
  (continuous_pVariationDiff s).abs.measurable.pow_const p

/-- Spatial $p$-Variation Score ($p\mathrm{VS}$) over $\mathcal{D}^* = \mathrm{Grid2D}\,m$:
$p\mathrm{VS}(F, \bm{y}) = \sum_{\bm{s} \in \mathcal{D}^*} w_{\bm{s}}
(\mathbb{E}_F[T_{p\text{-var}, \bm{s}}(\bm{X})] - T_{p\text{-var}, \bm{s}}(\bm{y}))^2$. -/
noncomputable def pVariationScore {m : ℕ} (p : ℝ) (w : Grid2D m → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D (m + 1))))
    (y : EuclideanSpace ℝ (Grid2D (m + 1))) : ℝ :=
  ∑ s : Grid2D m, w s * ((∫ x, pVariationTransform p s x ∂F) - pVariationTransform p s y) ^ 2

/-- Unfolding lemma for `pVariationScore`. -/
theorem pVariationScore_def {m : ℕ} (p : ℝ) (w : Grid2D m → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D (m + 1))))
    (y : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationScore p w F y =
      ∑ s : Grid2D m,
        w s * ((∫ x, pVariationTransform p s x ∂F) - pVariationTransform p s y) ^ 2 := by rfl

/-- Pointwise evaluation of `pVariationScore`. -/
@[simp, grind =]
theorem pVariationScore_apply {m : ℕ} (p : ℝ) (w : Grid2D m → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D (m + 1))))
    (y : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationScore p w F y =
      ∑ s : Grid2D m,
        w s * ((∫ x, pVariationTransform p s x ∂F) - pVariationTransform p s y) ^ 2 := by rfl

/-- Aggregated CRPS of spatial mean over patches $\mathcal{P}$:
$\mathrm{CRPS}_{\mathrm{mean}_{\mathcal{P}}, \bm{w}}(F, \bm{y}) =
\sum_{P \in \mathcal{P}} w_P \mathrm{CRPS}(\mathrm{mean}_P(F), \mathrm{mean}_P(\bm{y}))$. -/
noncomputable def crpsSpatialMean {ι : Type*} (patches : Finset (Finset ι)) (w : Finset ι → ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ P ∈ patches, w P * transformScoringRule Statistics.crps (patchMean P) F y

/-- Unfolding lemma for `crpsSpatialMean`. -/
theorem crpsSpatialMean_def {ι : Type*} (patches : Finset (Finset ι)) (w : Finset ι → ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    crpsSpatialMean patches w F y =
      ∑ P ∈ patches, w P * transformScoringRule Statistics.crps (patchMean P) F y := by rfl

/-- Pointwise evaluation of `crpsSpatialMean`. -/
@[simp, grind =]
theorem crpsSpatialMean_apply {ι : Type*} (patches : Finset (Finset ι)) (w : Finset ι → ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    crpsSpatialMean patches w F y =
      ∑ P ∈ patches, w P * transformScoringRule Statistics.crps (patchMean P) F y := by rfl

/-- Aggregated Squared Error of the Fraction of Threshold Exceedances (FTE) over patches
$\mathcal{P}$ at threshold $t$:
$\mathrm{SE}_{\mathrm{FTE}_{\mathcal{P}, t}, \bm{w}}(F, \bm{y}) =
\sum_{P \in \mathcal{P}} w_P \mathrm{SE}(\mathrm{FTE}_{P, t}(F), \mathrm{FTE}_{P, t}(\bm{y}))$. -/
noncomputable def seFTE {ι : Type*} (patches : Finset (Finset ι)) (w : Finset ι → ℝ) (t : ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ P ∈ patches, w P * transformScoringRule univariateSE (patchFTE P t) F y

/-- Unfolding lemma for `seFTE`. -/
theorem seFTE_def {ι : Type*} (patches : Finset (Finset ι)) (w : Finset ι → ℝ) (t : ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    seFTE patches w t F y =
      ∑ P ∈ patches, w P * transformScoringRule univariateSE (patchFTE P t) F y := by rfl

/-- Pointwise evaluation of `seFTE`. -/
@[simp, grind =]
theorem seFTE_apply {ι : Type*} (patches : Finset (Finset ι)) (w : Finset ι → ℝ) (t : ℝ)
    (F : Measure (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    seFTE patches w t F y =
      ∑ P ∈ patches, w P * transformScoringRule univariateSE (patchFTE P t) F y := by rfl

end PatchScoresAndPVariation

/-! ### Power-Exponential Spatial Gaussian Random Field Model -/

section PowerExponentialGaussianField

/-- Isotropic power-exponential spatial covariance matrix on `Grid2D d` (Section 5, Eq. (20)):
$\Sigma(s, s') = \sigma^2 \exp\!\left(-\left(\frac{\|s - s'\|_2}{\lambda}\right)^\beta\right)$. -/
noncomputable def powerExpCovMatrix (d : ℕ) (σ lam β : ℝ) :
    Matrix (Grid2D d) (Grid2D d) ℝ :=
  Matrix.of fun s s' ↦ σ ^ 2 * Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))

/-- Unfolding lemma for `powerExpCovMatrix`. -/
theorem powerExpCovMatrix_def (d : ℕ) (σ lam β : ℝ) :
    powerExpCovMatrix d σ lam β =
      Matrix.of fun s s' ↦ σ ^ 2 * Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)) := by
  rfl

/-- Entrywise evaluation of `powerExpCovMatrix`. -/
@[simp, grind =]
theorem powerExpCovMatrix_apply {d : ℕ} (σ lam β : ℝ) (s s' : Grid2D d) :
    powerExpCovMatrix d σ lam β s s' =
      σ ^ 2 * Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)) := by
  rfl

/-- Diagonal entries of `powerExpCovMatrix` equal $\sigma^2$ for $\beta > 0$. -/
theorem powerExpCovMatrix_diag {d : ℕ} (σ lam : ℝ) {β : ℝ} (hβ : 0 < β) (s : Grid2D d) :
    powerExpCovMatrix d σ lam β s s = σ ^ 2 := by
  simp [Real.zero_rpow hβ.ne']

/-- Symmetry of `powerExpCovMatrix`. -/
theorem isSymm_powerExpCovMatrix (d : ℕ) (σ lam β : ℝ) :
    (powerExpCovMatrix d σ lam β).IsSymm := by
  ext s s'
  simp [Matrix.transpose_apply, norm_sub_rev]

/-- Positive semidefiniteness of `powerExpCovMatrix d σ lam β` for all $\lambda > 0$ and
$\beta \in (0, 2]$, derived via Schoenberg's theorem on conditionally negative definite radial
powers. -/
theorem posSemidef_powerExpCovMatrix (d : ℕ) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    (powerExpCovMatrix d σ lam β).PosSemidef := by
  have hcnd : TauCeti.IsConditionallyNegDef
      (fun s s' : Grid2D d ↦ ‖gridPoint s - gridPoint s'‖ ^ β) :=
    (TauCeti.isConditionallyNegDef_norm_sub_rpow
      (V := EuclideanSpace ℝ (Fin 2)) hβ₀ hβ₂).comp gridPoint
  have ht : 0 ≤ lam ^ (-β) := Real.rpow_nonneg hlam.le (-β)
  have hbase : Matrix.PosSemidef
      (fun s s' : Grid2D d ↦ Real.exp (-(lam ^ (-β) * ‖gridPoint s - gridPoint s'‖ ^ β))) :=
    hcnd.posSemidef_real_exp_of_nonneg ht
  have hEq : powerExpCovMatrix d σ lam β =
      (σ ^ 2) • (fun s s' : Grid2D d ↦
        Real.exp (-(lam ^ (-β) * ‖gridPoint s - gridPoint s'‖ ^ β))) := by
    ext s s'
    change σ ^ 2 * Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)) =
      σ ^ 2 * Real.exp (-(lam ^ (-β) * ‖gridPoint s - gridPoint s'‖ ^ β))
    congr 2
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hlam.le),
      Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, mul_comm]
  rw [hEq]
  exact hbase.smul (sq_nonneg σ)

/-- Gaussian random field measure $\mathcal{N}(\bm{\mu}, \Sigma_{\sigma, \lambda, \beta})$ on
`EuclideanSpace ℝ (Grid2D d)` with isotropic power-exponential covariance. -/
noncomputable def powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (σ lam β : ℝ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  multivariateGaussian μ (powerExpCovMatrix d σ lam β)

/-- Unfolding lemma for `powerExpGaussianField`. -/
theorem powerExpGaussianField_def {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d)) (σ lam β : ℝ) :
    powerExpGaussianField μ σ lam β =
      multivariateGaussian μ (powerExpCovMatrix d σ lam β) := by rfl

end PowerExponentialGaussianField

end Papers.arxiv_2407_00650

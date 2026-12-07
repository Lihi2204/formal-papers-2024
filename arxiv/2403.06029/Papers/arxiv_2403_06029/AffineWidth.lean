module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v2),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.AffineSpace.Pointwise
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Affine Kolmogorov $n$-Widths, Linear Varieties, and Thickening Estimates

This module formalizes Section 2 (`sec_auxiliary`, lines 78–172) of Alexander Zuyev, Lihong Feng,
and Peter Benner, *Estimates of the Kolmogorov n-width for nonlinear transformations with
application to distributed-parameter control systems* (`arXiv:2403.06029v2`).

We define asymmetric worst-case set approximation errors in both `ℝ≥0∞` and `ℝ`, establish the
Hausdorff distance formula, characterize finite-dimensional linear and affine subspaces (`\cal L_n`
and `\mathrm{Aff}_n`) as well as affine spans via finite affine combinations, introduce the extended
and real affine Kolmogorov $n$-widths (`eAffineKolmogorovWidth`, `affineKolmogorovWidth`) alongside
the extended linear Kolmogorov $n$-width (`eKolmogorovWidth`) bridged to `Metric.kolmogorovWidth`,
prove the full width calculus and monotonicity chain $D_n \ge d_n \ge D_{n+1}$, and establish the
thickening characterization, affine-span dimension bound, and shifted-subspace thickening sum rule.

## Main declarations

* `Papers.«arxiv-2403.06029».eWorstSetApproxError`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_def`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_le`,
  `Papers.«arxiv-2403.06029».infEDist_le_eWorstSetApproxError`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_le_iff`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_eq_zero_of_subset`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_mono_set`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_anti_set`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_ne_top_of_isBounded`: extended asymmetric set
  approximation error calculus in `ℝ≥0∞`.
* `Papers.«arxiv-2403.06029».worstSetApproxError`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_def`,
  `Papers.«arxiv-2403.06029».bddAbove_image_infDist_of_isBounded`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_nonneg`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_le`,
  `Papers.«arxiv-2403.06029».infDist_le_worstSetApproxError`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_le_iff`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_eq_zero_of_subset`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_mono_set`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_anti_set`,
  `Papers.«arxiv-2403.06029».eWorstSetApproxError_eq_ofReal_worstSetApproxError`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_eq_toReal_eWorstSetApproxError`,
  `Papers.«arxiv-2403.06029».worstSetApproxError_eq_worstApproxError`,
  `Papers.«arxiv-2403.06029».hausdorffEDist_eq_max_eWorstSetApproxError`,
  `Papers.«arxiv-2403.06029».hausdorffDist_eq_max_worstSetApproxError`,
  `Papers.«arxiv-2403.06029».thickening_eq_biUnion_ball`: real worst-case set approximation error,
  `ℝ≥0∞`-to-`ℝ` bridge, Hausdorff distance identities, and open $\varepsilon$-neighborhood union.
* `Papers.«arxiv-2403.06029».IsLinearSubspaceOfRankLe`,
  `Papers.«arxiv-2403.06029».isLinearSubspaceOfRankLe_def`,
  `Papers.«arxiv-2403.06029».IsAffineSubspaceOfRankLe`,
  `Papers.«arxiv-2403.06029».isAffineSubspaceOfRankLe_def`,
  `Papers.«arxiv-2403.06029».coe_eq_shift_of_mem`,
  `Papers.«arxiv-2403.06029».exists_shift_submodule_eq`,
  `Papers.«arxiv-2403.06029».mem_affineSpan_iff_exists_finset_affineCombination`,
  `Papers.«arxiv-2403.06029».mem_affineSpan_iff_exists_fin_sum`,
  `Papers.«arxiv-2403.06029».isAffineSubspaceOfRankLe_affineSpan_union`: bounded-rank linear and
  affine subspaces, shift representation, affine-combination span characterization, and rank bound
  for the affine span of two varieties.
* `Papers.«arxiv-2403.06029».eKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_def`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_le_eWorstSetApproxError`,
  `Papers.«arxiv-2403.06029».le_eKolmogorovWidth_iff`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_antitone`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_mono_set`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_ne_top_of_isBounded`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_eq_ofReal_kolmogorovWidth`,
  `Papers.«arxiv-2403.06029».kolmogorovWidth_eq_toReal_eKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_smul`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_image_clm_le`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_def`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_le_eWorstSetApproxError`,
  `Papers.«arxiv-2403.06029».le_eAffineKolmogorovWidth_iff`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_antitone`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_mono_set`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_zero`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_ne_top_of_isBounded`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_vadd`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_smul`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_image_clm_le`: extended linear and affine
  Kolmogorov $n$-widths in `ℝ≥0∞`.
* `Papers.«arxiv-2403.06029».affineKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_def`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_eq_ofReal_affineKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_nonneg`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_le_worstSetApproxError`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_le_of_forall_infDist_le`,
  `Papers.«arxiv-2403.06029».le_affineKolmogorovWidth_iff`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_antitone`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_mono_set`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_zero`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_zero_le_of_subset_closedBall`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_eq_zero_of_subset_affineSubspace`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_vadd`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_smul`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_clm_le`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_le_eKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_succ_le_eAffineKolmogorovWidth`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_le_kolmogorovWidth`,
  `Papers.«arxiv-2403.06029».kolmogorovWidth_succ_le_affineKolmogorovWidth`: real affine Kolmogorov
  $n$-width calculus, translation invariance, and monotonicity chain $D_n \ge d_n \ge D_{n+1}$.
* `Papers.«arxiv-2403.06029».exists_affineSubspace_subset_thickening_of_ne_top`,
  `Papers.«arxiv-2403.06029».exists_affineSubspace_subset_thickening`,
  `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_le_of_forall_subset_thickening`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_le_of_forall_subset_thickening`,
  `Papers.«arxiv-2403.06029».exists_submodule_subset_thickening_of_ne_top`,
  `Papers.«arxiv-2403.06029».exists_submodule_subset_thickening`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_le_of_forall_subset_thickening`,
  `Papers.«arxiv-2403.06029».kolmogorovWidth_le_of_forall_subset_thickening`,
  `Papers.«arxiv-2403.06029».add_mem_thickening_vadd_submodule`,
  `Papers.«arxiv-2403.06029».thickening_vadd_submodule_add_thickening_subset`: thickening
  characterization of affine and linear widths and shifted-subspace thickening sum rule.

## Source correspondence

* `Kolmogorov-width-preprint_1_.tex` (`sec_auxiliary`, lines 78–172,
  `arXiv:2403.06029v2`):
  - Asymmetric/Hausdorff distances & neighborhoods (lines 80–89):
    `Papers.«arxiv-2403.06029».eWorstSetApproxError`,
    `Papers.«arxiv-2403.06029».worstSetApproxError`,
    `Papers.«arxiv-2403.06029».hausdorffEDist_eq_max_eWorstSetApproxError`,
    `Papers.«arxiv-2403.06029».hausdorffDist_eq_max_worstSetApproxError`,
    `Papers.«arxiv-2403.06029».thickening_eq_biUnion_ball`.
  - Linear/affine subspaces, shift form, & affine span (lines 90–100):
    `Papers.«arxiv-2403.06029».IsLinearSubspaceOfRankLe`,
    `Papers.«arxiv-2403.06029».IsAffineSubspaceOfRankLe`,
    `Papers.«arxiv-2403.06029».coe_eq_shift_of_mem`,
    `Papers.«arxiv-2403.06029».exists_shift_submodule_eq`,
    `Papers.«arxiv-2403.06029».mem_affineSpan_iff_exists_finset_affineCombination`,
    `Papers.«arxiv-2403.06029».mem_affineSpan_iff_exists_fin_sum`.
  - Kolmogorov widths `nwidth_D`, `nwidth`, `dn_sets`, & monotonicity chain (lines 103–129):
    `Papers.«arxiv-2403.06029».eKolmogorovWidth`,
    `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth`,
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth`,
    `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_le_eKolmogorovWidth`,
    `Papers.«arxiv-2403.06029».eKolmogorovWidth_succ_le_eAffineKolmogorovWidth`,
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth_le_kolmogorovWidth`,
    `Papers.«arxiv-2403.06029».kolmogorovWidth_succ_le_affineKolmogorovWidth`.
  - Lemma `lem1` & Remark (lines 134–155):
    `Papers.«arxiv-2403.06029».exists_affineSubspace_subset_thickening_of_ne_top`,
    `Papers.«arxiv-2403.06029».exists_affineSubspace_subset_thickening`,
    `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_le_of_forall_subset_thickening`,
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth_le_of_forall_subset_thickening`,
    `Papers.«arxiv-2403.06029».exists_submodule_subset_thickening_of_ne_top`,
    `Papers.«arxiv-2403.06029».exists_submodule_subset_thickening`,
    `Papers.«arxiv-2403.06029».eKolmogorovWidth_le_of_forall_subset_thickening`,
    `Papers.«arxiv-2403.06029».kolmogorovWidth_le_of_forall_subset_thickening`.
  - Lemma `lem2` (lines 160–163):
    `Papers.«arxiv-2403.06029».isAffineSubspaceOfRankLe_affineSpan_union`.
  - Lemma `lem3` & Corollary (lines 165–171):
    `Papers.«arxiv-2403.06029».add_mem_thickening_vadd_submodule`,
    `Papers.«arxiv-2403.06029».thickening_vadd_submodule_add_thickening_subset`.
-/

public section

open scoped NNReal ENNReal Pointwise

namespace Papers.arxiv_2403_06029

/-! ### Distances, Worst-Case Set Approximation Error, and Thickenings -/

section ExtendedSetApproxError

variable {E : Type*} [PseudoEMetricSpace E]

/-- Extended asymmetric worst-case approximation error of `K : Set E` by `W : Set E` in
`ℝ≥0∞`, defined as the supremum of `Metric.infEDist x W` over `x ∈ K`. -/
@[expose]
noncomputable def eWorstSetApproxError (K W : Set E) : ℝ≥0∞ :=
  sSup ((fun x ↦ Metric.infEDist x W) '' K)

/-- Definitional formula for `eWorstSetApproxError`. -/
theorem eWorstSetApproxError_def (K W : Set E) :
    eWorstSetApproxError K W = sSup ((fun x ↦ Metric.infEDist x W) '' K) :=
  rfl

/-- A uniform bound on `Metric.infEDist x W` over `x ∈ K` bounds `eWorstSetApproxError K W`. -/
theorem eWorstSetApproxError_le {K W : Set E} {r : ℝ≥0∞}
    (h : ∀ x ∈ K, Metric.infEDist x W ≤ r) :
    eWorstSetApproxError K W ≤ r :=
  sSup_le <| by rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- Every point `x ∈ K` has extended distance to `W` at most `eWorstSetApproxError K W`. -/
theorem infEDist_le_eWorstSetApproxError {K W : Set E} {x : E} (hx : x ∈ K) :
    Metric.infEDist x W ≤ eWorstSetApproxError K W :=
  le_sSup ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `eWorstSetApproxError K W` in `ℝ≥0∞`. -/
theorem eWorstSetApproxError_le_iff {K W : Set E} {r : ℝ≥0∞} :
    eWorstSetApproxError K W ≤ r ↔ ∀ x ∈ K, Metric.infEDist x W ≤ r := by
  rw [eWorstSetApproxError_def, sSup_le_iff, Set.forall_mem_image]

@[simp]
theorem eWorstSetApproxError_empty (W : Set E) :
    eWorstSetApproxError (∅ : Set E) W = 0 := by
  simp [eWorstSetApproxError_def]

/-- If `K ⊆ W`, then `eWorstSetApproxError K W` vanishes. -/
theorem eWorstSetApproxError_eq_zero_of_subset {K W : Set E} (h : K ⊆ W) :
    eWorstSetApproxError K W = 0 :=
  le_antisymm (eWorstSetApproxError_le fun _ hx ↦ (Metric.infEDist_zero_of_mem (h hx)).le)
    bot_le

/-- `eWorstSetApproxError` is monotone in the approximated set `K`. -/
theorem eWorstSetApproxError_mono_set {K₁ K₂ W : Set E} (hsub : K₁ ⊆ K₂) :
    eWorstSetApproxError K₁ W ≤ eWorstSetApproxError K₂ W :=
  eWorstSetApproxError_le fun _ hx ↦ infEDist_le_eWorstSetApproxError (hsub hx)

/-- `eWorstSetApproxError` is antitone in the approximating set `W`. -/
theorem eWorstSetApproxError_anti_set {K W₁ W₂ : Set E} (hW : W₁ ⊆ W₂) :
    eWorstSetApproxError K W₂ ≤ eWorstSetApproxError K W₁ :=
  eWorstSetApproxError_le fun _ hx ↦
    (Metric.infEDist_anti hW).trans (infEDist_le_eWorstSetApproxError hx)

/-- The Hausdorff edistance between two sets equals the maximum of the two asymmetric
extended approximation errors. -/
theorem hausdorffEDist_eq_max_eWorstSetApproxError (K W : Set E) :
    Metric.hausdorffEDist K W =
      max (eWorstSetApproxError K W) (eWorstSetApproxError W K) := by
  rw [Metric.hausdorffEDist_def, eWorstSetApproxError_def, eWorstSetApproxError_def,
    sSup_image', sSup_image',
    iSup_subtype'' K (fun x ↦ Metric.infEDist x W),
    iSup_subtype'' W (fun y ↦ Metric.infEDist y K)]

end ExtendedSetApproxError

section RealSetApproxError

variable {E : Type*} [PseudoMetricSpace E]

/-- Asymmetric worst-case approximation error of `K : Set E` by `W : Set E` in `ℝ`,
defined as `sSup ((fun x ↦ Metric.infDist x W) '' K)`. -/
@[expose]
noncomputable def worstSetApproxError (K W : Set E) : ℝ :=
  sSup ((fun x ↦ Metric.infDist x W) '' K)

/-- Definitional formula for `worstSetApproxError`. -/
theorem worstSetApproxError_def (K W : Set E) :
    worstSetApproxError K W = sSup ((fun x ↦ Metric.infDist x W) '' K) :=
  rfl

/-- On any bounded set `K`, the point-to-set distances `Metric.infDist x W` are bounded above. -/
theorem bddAbove_image_infDist_of_isBounded {K : Set E} (hK : Bornology.IsBounded K)
    (W : Set E) :
    BddAbove ((fun x ↦ Metric.infDist x W) '' K) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    simp
  · obtain ⟨C, hC⟩ := hK.subset_closedBall w₀
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hw₀).trans (Metric.mem_closedBall.mp (hC hx))

/-- On any bounded set `K` with nonempty approximating set `W`, `eWorstSetApproxError K W` is
finite. -/
theorem eWorstSetApproxError_ne_top_of_isBounded {K W : Set E} (hK : Bornology.IsBounded K)
    (hW : W.Nonempty) :
    eWorstSetApproxError K W ≠ ⊤ := by
  obtain ⟨M, hM⟩ := bddAbove_image_infDist_of_isBounded hK W
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
    (eWorstSetApproxError_le fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hW)]
  exact ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)

/-- `worstSetApproxError` is always nonnegative. -/
theorem worstSetApproxError_nonneg (K W : Set E) :
    0 ≤ worstSetApproxError K W :=
  Real.sSup_nonneg <| by
    rintro _ ⟨x, -, rfl⟩
    exact Metric.infDist_nonneg

/-- A nonnegative uniform bound on `Metric.infDist x W` over `K` bounds
`worstSetApproxError K W`. -/
theorem worstSetApproxError_le {K W : Set E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ K, Metric.infDist x W ≤ r) :
    worstSetApproxError K W ≤ r :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

/-- Every `x ∈ K` has distance to `W` at most `worstSetApproxError K W` when the distance image is
bounded above. -/
theorem infDist_le_worstSetApproxError {K W : Set E}
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W) '' K)) {x : E} (hx : x ∈ K) :
    Metric.infDist x W ≤ worstSetApproxError K W :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `worstSetApproxError K W` for nonempty `K` with bounded
distance image. -/
theorem worstSetApproxError_le_iff {K W : Set E} (hK : K.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W) '' K)) {r : ℝ} :
    worstSetApproxError K W ≤ r ↔ ∀ x ∈ K, Metric.infDist x W ≤ r := by
  rw [worstSetApproxError_def, csSup_le_iff hbdd (hK.image _), Set.forall_mem_image]

@[simp]
theorem worstSetApproxError_empty (W : Set E) :
    worstSetApproxError (∅ : Set E) W = 0 := by
  simp [worstSetApproxError_def]

/-- If `K ⊆ W`, then `worstSetApproxError K W` vanishes. -/
theorem worstSetApproxError_eq_zero_of_subset {K W : Set E} (h : K ⊆ W) :
    worstSetApproxError K W = 0 :=
  le_antisymm
    (worstSetApproxError_le le_rfl fun _ hx ↦ (Metric.infDist_zero_of_mem (h hx)).le)
    (worstSetApproxError_nonneg K W)

/-- `worstSetApproxError` is monotone in the approximated set `K`. -/
theorem worstSetApproxError_mono_set {K₁ K₂ W : Set E} (hsub : K₁ ⊆ K₂)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W) '' K₂)) :
    worstSetApproxError K₁ W ≤ worstSetApproxError K₂ W :=
  worstSetApproxError_le (worstSetApproxError_nonneg K₂ W) fun _ hx ↦
    infDist_le_worstSetApproxError hbdd (hsub hx)

/-- `worstSetApproxError` is antitone in the nonempty approximating set `W`. -/
theorem worstSetApproxError_anti_set {K W₁ W₂ : Set E} (hW : W₁ ⊆ W₂) (hW₁ : W₁.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W₁) '' K)) :
    worstSetApproxError K W₂ ≤ worstSetApproxError K W₁ :=
  worstSetApproxError_le (worstSetApproxError_nonneg K W₁) fun _ hx ↦
    (Metric.infDist_le_infDist_of_subset hW hW₁).trans (infDist_le_worstSetApproxError hbdd hx)

private lemma eWorstSetApproxError_ne_top_of_bddAbove {K W : Set E} (hW : W.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W) '' K)) :
    eWorstSetApproxError K W ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
    (eWorstSetApproxError_le fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hW)]
  exact ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)

private lemma bddAbove_of_eWorstSetApproxError_ne_top {K W : Set E}
    (hnt : eWorstSetApproxError K W ≠ ⊤) :
    BddAbove ((fun x ↦ Metric.infDist x W) '' K) := by
  refine ⟨(eWorstSetApproxError K W).toReal, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ENNReal.toReal_mono hnt (infEDist_le_eWorstSetApproxError hx)

/-- Agreement between `eWorstSetApproxError` and `ENNReal.ofReal` of `worstSetApproxError`
whenever `W` is nonempty and the distance image is bounded above. -/
theorem eWorstSetApproxError_eq_ofReal_worstSetApproxError {K W : Set E} (hW : W.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W) '' K)) :
    eWorstSetApproxError K W = ENNReal.ofReal (worstSetApproxError K W) := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp
  · have hnt := eWorstSetApproxError_ne_top_of_bddAbove hW hbdd
    refine le_antisymm ?_ ?_
    · refine eWorstSetApproxError_le fun x hx ↦ ?_
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hW)]
      exact ENNReal.ofReal_le_ofReal (infDist_le_worstSetApproxError hbdd hx)
    · rw [← ENNReal.ofReal_toReal hnt]
      refine ENNReal.ofReal_le_ofReal (worstSetApproxError_le ENNReal.toReal_nonneg fun x hx ↦ ?_)
      exact ENNReal.toReal_mono hnt (infEDist_le_eWorstSetApproxError hx)

/-- `worstSetApproxError` equals `(eWorstSetApproxError K W).toReal` whenever `W` is nonempty and
the distance image is bounded above. -/
theorem worstSetApproxError_eq_toReal_eWorstSetApproxError {K W : Set E} (hW : W.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x W) '' K)) :
    worstSetApproxError K W = (eWorstSetApproxError K W).toReal := by
  rw [eWorstSetApproxError_eq_ofReal_worstSetApproxError hW hbdd,
    ENNReal.toReal_ofReal (worstSetApproxError_nonneg K W)]

/-- For nonempty bounded sets `K` and `W`, the Hausdorff distance equals the maximum of the two
asymmetric worst-case approximation errors. -/
theorem hausdorffDist_eq_max_worstSetApproxError {K W : Set E} (hKne : K.Nonempty)
    (hWne : W.Nonempty) (hK : Bornology.IsBounded K) (hW : Bornology.IsBounded W) :
    Metric.hausdorffDist K W = max (worstSetApproxError K W) (worstSetApproxError W K) := by
  rw [Metric.hausdorffDist, hausdorffEDist_eq_max_eWorstSetApproxError,
    eWorstSetApproxError_eq_ofReal_worstSetApproxError hWne
      (bddAbove_image_infDist_of_isBounded hK W),
    eWorstSetApproxError_eq_ofReal_worstSetApproxError hKne
      (bddAbove_image_infDist_of_isBounded hW K),
    ← ENNReal.ofReal_max,
    ENNReal.toReal_ofReal (le_max_of_le_left (worstSetApproxError_nonneg K W))]

/-- The open `ε`-thickening of a set `W` is the union of open `ε`-balls centered at points of
`W`. -/
theorem thickening_eq_biUnion_ball (ε : ℝ) (W : Set E) :
    Metric.thickening ε W = ⋃ x ∈ W, Metric.ball x ε :=
  Metric.thickening_eq_biUnion_ball

end RealSetApproxError

/-- For a submodule `V : Submodule 𝕜 E`, `worstSetApproxError K (V : Set E)` agrees with
`Metric.worstApproxError K V`. -/
theorem worstSetApproxError_eq_worstApproxError {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (V : Submodule 𝕜 E) :
    worstSetApproxError K (V : Set E) = Metric.worstApproxError K V := by
  rw [worstSetApproxError_def, Metric.worstApproxError_def]

/-! ### Linear and Affine Subspaces of Bounded Rank and Affine Spans -/

section SubspacesAndSpan

/-- Predicate characterizing linear subspaces of `𝕜`-rank at most `n`. -/
@[expose]
def IsLinearSubspaceOfRankLe (𝕜 E : Type*) [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (n : ℕ) (V : Submodule 𝕜 E) : Prop :=
  Module.rank 𝕜 V ≤ n

/-- Definitional formula for `IsLinearSubspaceOfRankLe`. -/
theorem isLinearSubspaceOfRankLe_def {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (n : ℕ) (V : Submodule 𝕜 E) :
    IsLinearSubspaceOfRankLe 𝕜 E n V ↔ Module.rank 𝕜 V ≤ n :=
  Iff.rfl

@[simp]
theorem isLinearSubspaceOfRankLe_iff {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (n : ℕ) (V : Submodule 𝕜 E) :
    IsLinearSubspaceOfRankLe 𝕜 E n V ↔ Module.rank 𝕜 V ≤ n :=
  Iff.rfl

/-- Predicate characterizing nonempty affine subspaces whose direction has `𝕜`-rank at most `n`. -/
@[expose]
def IsAffineSubspaceOfRankLe (𝕜 E : Type*) [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (n : ℕ) (W : AffineSubspace 𝕜 E) : Prop :=
  (W : Set E).Nonempty ∧ Module.rank 𝕜 W.direction ≤ n

/-- Definitional formula for `IsAffineSubspaceOfRankLe`. -/
theorem isAffineSubspaceOfRankLe_def {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (n : ℕ) (W : AffineSubspace 𝕜 E) :
    IsAffineSubspaceOfRankLe 𝕜 E n W ↔
      (W : Set E).Nonempty ∧ Module.rank 𝕜 W.direction ≤ n :=
  Iff.rfl

@[simp]
theorem isAffineSubspaceOfRankLe_iff {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (n : ℕ) (W : AffineSubspace 𝕜 E) :
    IsAffineSubspaceOfRankLe 𝕜 E n W ↔
      (W : Set E).Nonempty ∧ Module.rank 𝕜 W.direction ≤ n :=
  Iff.rfl

/-- Any affine subspace containing `c` equals the translate of its direction submodule by `c`. -/
theorem coe_eq_shift_of_mem {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {W : AffineSubspace 𝕜 E} {c : E} (hc : c ∈ W) :
    (W : Set E) = {x | ∃ v ∈ W.direction, x = c + v} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx
    exact ⟨x - c, AffineSubspace.vsub_mem_direction hx hc, (add_sub_cancel c x).symm⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hc

/-- An affine subspace lies in `Aff_n(E)` if and only if it is a translate `c + W₀` of some linear
subspace `W₀` of rank at most `n`. -/
theorem exists_shift_submodule_eq {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {n : ℕ} {W : AffineSubspace 𝕜 E} :
    IsAffineSubspaceOfRankLe 𝕜 E n W ↔
      ∃ (c : E) (W₀ : Submodule 𝕜 E), IsLinearSubspaceOfRankLe 𝕜 E n W₀ ∧
        (W : Set E) = {x | ∃ v ∈ W₀, x = c + v} := by
  constructor
  · rintro ⟨⟨c, hc⟩, hrank⟩
    exact ⟨c, W.direction, hrank, coe_eq_shift_of_mem hc⟩
  · rintro ⟨c, W₀, hrank, hcoe⟩
    have hvadd : (W : Set E) = c +ᵥ (W₀ : Set E) := by
      rw [hcoe]
      ext x
      simp [Set.mem_vadd_set, eq_comm]
    have hdir : W.direction = W₀ := by
      rw [AffineSubspace.direction_eq_vectorSpan, hvadd, vectorSpan_vadd,
        ← Submodule.coe_toAffineSubspace, ← AffineSubspace.direction_eq_vectorSpan,
        Submodule.toAffineSubspace_direction]
    refine ⟨⟨c, ?_⟩, ?_⟩
    · rw [hcoe]
      exact ⟨0, W₀.zero_mem, (add_zero c).symm⟩
    · rwa [hdir]

/-- Over a nontrivial ring, a vector lies in `affineSpan 𝕜 S` if and only if it is a finite
affine combination of elements of `S` with weights summing to `1`. -/
theorem mem_affineSpan_iff_exists_finset_affineCombination {𝕜 E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E} {x : E} :
    x ∈ affineSpan 𝕜 S ↔
      ∃ (s : Finset E) (w : E → 𝕜), (s : Set E) ⊆ S ∧ ∑ y ∈ s, w y = 1 ∧
        x = s.affineCombination 𝕜 id w := by
  classical
  constructor
  · intro hx
    have hmem : x ∈ affineSpan 𝕜 (Set.range ((↑) : S → E)) := by simpa using hx
    obtain ⟨fs, w', hw', rfl⟩ := eq_affineCombination_of_mem_affineSpan hmem
    refine ⟨fs.map (Function.Embedding.subtype _),
      fun y ↦ if hy : y ∈ S then w' ⟨y, hy⟩ else 0, by simp, ?_, ?_⟩
    · simpa [Finset.sum_map] using hw'
    · rw [Finset.affineCombination_map]
      refine fs.affineCombination_congr (fun i _ ↦ ?_) (fun _ _ ↦ rfl)
      simp
  · rintro ⟨s, w, hsS, hw, rfl⟩
    have hmem : s.attach.affineCombination 𝕜 ((↑) : s → E) (w ∘ (↑)) ∈
        affineSpan 𝕜 (Set.range ((↑) : s → E)) :=
      affineCombination_mem_affineSpan
        (by dsimp only [Function.comp_apply]; rw [Finset.sum_attach]; exact hw) _
    rw [Finset.attach_affineCombination_coe] at hmem
    refine affineSpan_mono 𝕜 ?_ hmem
    simpa using hsS

/-- Over a nontrivial ring, a vector lies in `affineSpan 𝕜 S` if and only if it is a finite sum
$\sum_{j=1}^k \alpha_j x_j$ with $x_j \in S$ and $\sum_{j=1}^k \alpha_j = 1$. -/
theorem mem_affineSpan_iff_exists_fin_sum {𝕜 E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E} {x : E} :
    x ∈ affineSpan 𝕜 S ↔
      ∃ (k : ℕ) (p : Fin k → E) (α : Fin k → 𝕜),
        (∀ j, p j ∈ S) ∧ ∑ j, α j = 1 ∧ x = ∑ j, α j • p j := by
  rw [mem_affineSpan_iff_exists_finset_affineCombination]
  constructor
  · rintro ⟨s, w, hsS, hw, rfl⟩
    let e := s.equivFin
    refine ⟨s.card, fun j ↦ (e.symm j).1, fun j ↦ w (e.symm j).1,
      fun j ↦ hsS (e.symm j).2, ?_, ?_⟩
    · calc
        ∑ j, w (e.symm j).1 = ∑ x : s, w x.1 := Equiv.sum_comp e.symm (fun x : s ↦ w x.1)
        _ = ∑ y ∈ s, w y := Finset.sum_attach s w
        _ = 1 := hw
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      calc
        ∑ i ∈ s, w i • id i = ∑ x : s, w x.1 • x.1 :=
          (Finset.sum_attach s (fun y ↦ w y • y)).symm
        _ = ∑ j, w (e.symm j).1 • (e.symm j).1 :=
          (Equiv.sum_comp e.symm (fun x : s ↦ w x.1 • x.1)).symm
  · rintro ⟨k, p, α, hpS, hα, rfl⟩
    have hmem : Finset.univ.affineCombination 𝕜 p α ∈ affineSpan 𝕜 (Set.range p) :=
      affineCombination_mem_affineSpan hα p
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hα] at hmem
    have hsub : Set.range p ⊆ S := by
      rintro _ ⟨j, rfl⟩
      exact hpS j
    exact mem_affineSpan_iff_exists_finset_affineCombination.mp (affineSpan_mono 𝕜 hsub hmem)

/-- The affine span of the union of two nonempty affine subspaces of ranks at most `n` and `m`
is nonempty and has direction of rank at most `n + m + 1`. -/
theorem isAffineSubspaceOfRankLe_affineSpan_union {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {n m : ℕ} {W₁ W₂ : AffineSubspace 𝕜 E}
    (hW₁ : IsAffineSubspaceOfRankLe 𝕜 E n W₁) (hW₂ : IsAffineSubspaceOfRankLe 𝕜 E m W₂) :
    IsAffineSubspaceOfRankLe 𝕜 E (n + m + 1) (affineSpan 𝕜 ((W₁ : Set E) ∪ W₂)) := by
  obtain ⟨⟨p₁, hp₁⟩, hr₁⟩ := hW₁
  obtain ⟨⟨p₂, hp₂⟩, hr₂⟩ := hW₂
  have hsup : affineSpan 𝕜 ((W₁ : Set E) ∪ W₂) = W₁ ⊔ W₂ := by
    rw [AffineSubspace.span_union, AffineSubspace.affineSpan_coe, AffineSubspace.affineSpan_coe]
  refine ⟨⟨p₁, subset_affineSpan 𝕜 _ (Set.mem_union_left _ hp₁)⟩, ?_⟩
  rw [hsup, AffineSubspace.direction_sup hp₁ hp₂]
  have hr_line : Module.rank 𝕜 (Submodule.span 𝕜 {p₂ -ᵥ p₁}) ≤ 1 := by
    simpa using (rank_span_le (R := 𝕜) ({p₂ -ᵥ p₁} : Set E))
  let D : Submodule 𝕜 E := W₁.direction ⊔ W₂.direction
  let L : Submodule 𝕜 E := Submodule.span 𝕜 {p₂ -ᵥ p₁}
  calc
    Module.rank 𝕜 ↥(D ⊔ L)
        ≤ Module.rank 𝕜 D + Module.rank 𝕜 L := Submodule.rank_add_le_rank_add_rank D L
    _ ≤ (Module.rank 𝕜 W₁.direction + Module.rank 𝕜 W₂.direction) + 1 :=
          add_le_add (Submodule.rank_add_le_rank_add_rank W₁.direction W₂.direction) hr_line
    _ ≤ (n : Cardinal) + m + 1 := by gcongr
    _ = ((n + m + 1 : ℕ) : Cardinal) := by push_cast; rfl

end SubspacesAndSpan

/-! ### Extended and Real Linear and Affine Kolmogorov $n$-Widths -/

private lemma sInf_ennreal_eq_ofReal_of_ne_top {S_enn : Set ℝ≥0∞} {S_real : Set ℝ}
    (hSne : S_real.Nonempty) (hSnn : ∀ r ∈ S_real, 0 ≤ r) (hsub : ENNReal.ofReal '' S_real ⊆ S_enn)
    (hmem : ∀ r ∈ S_enn, r = ⊤ ∨ ∃ s ∈ S_real, r = ENNReal.ofReal s) :
    sInf S_enn = ENNReal.ofReal (sInf S_real) := by
  have hS_bdd : BddBelow S_real := ⟨0, hSnn⟩
  refine le_antisymm ?_ (le_sInf fun r hr ↦ ?_)
  · have hnt : sInf (ENNReal.ofReal '' S_real) ≠ ⊤ := by
      obtain ⟨s₀, hs₀⟩ := hSne
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (sInf_le ((Set.mem_image _ _ _).mpr ⟨s₀, hs₀, rfl⟩))
    refine (sInf_le_sInf hsub).trans ?_
    rw [← ENNReal.ofReal_toReal hnt]
    refine ENNReal.ofReal_le_ofReal (le_csInf hSne fun s hs ↦ ?_)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (sInf_le ((Set.mem_image _ _ _).mpr ⟨s, hs, rfl⟩))
    rwa [ENNReal.toReal_ofReal (hSnn s hs)] at hle
  · rcases hmem r hr with rfl | ⟨s, hs, hrs⟩
    · exact le_top
    · rw [hrs]
      exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd hs)

section ExtendedLinearWidth

/-- Extended Kolmogorov $n$-width of `K : Set E` in `ℝ≥0∞`, defined without boundedness
assumptions as the infimum of `eWorstSetApproxError K V` over submodules `V` of rank at most `n`. -/
@[expose]
noncomputable def eKolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ V : Submodule 𝕜 E,
    IsLinearSubspaceOfRankLe 𝕜 E n V ∧ eWorstSetApproxError K (V : Set E) = r }

/-- Definitional formula for `eKolmogorovWidth`. -/
theorem eKolmogorovWidth_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    eKolmogorovWidth 𝕜 K n = sInf { r : ℝ≥0∞ | ∃ V : Submodule 𝕜 E,
      IsLinearSubspaceOfRankLe 𝕜 E n V ∧ eWorstSetApproxError K (V : Set E) = r } :=
  rfl

/-- Every submodule `V` of rank at most `n` bounds `eKolmogorovWidth 𝕜 K n` from above. -/
theorem eKolmogorovWidth_le_eWorstSetApproxError {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : IsLinearSubspaceOfRankLe 𝕜 E n V) :
    eKolmogorovWidth 𝕜 K n ≤ eWorstSetApproxError K (V : Set E) :=
  sInf_le ⟨V, hV, rfl⟩

/-- Lower-bound characterization of `eKolmogorovWidth 𝕜 K n` in `ℝ≥0∞`. -/
theorem le_eKolmogorovWidth_iff {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {r : ℝ≥0∞} :
    r ≤ eKolmogorovWidth 𝕜 K n ↔
      ∀ V : Submodule 𝕜 E, IsLinearSubspaceOfRankLe 𝕜 E n V →
        r ≤ eWorstSetApproxError K (V : Set E) := by
  rw [eKolmogorovWidth_def, le_sInf_iff]
  exact ⟨fun h V hV ↦ h _ ⟨V, hV, rfl⟩, by rintro h _ ⟨V, hV, rfl⟩; exact h V hV⟩

@[simp]
theorem eKolmogorovWidth_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    eKolmogorovWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm
    ((eKolmogorovWidth_le_eWorstSetApproxError (V := (⊥ : Submodule 𝕜 E)) (by simp)).trans
      (by simp))
    bot_le

/-- `eKolmogorovWidth 𝕜 K` is antitone (nonincreasing) in `n`. -/
theorem eKolmogorovWidth_antitone (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) :
    Antitone (eKolmogorovWidth 𝕜 K) := by
  intro m n hmn
  refine le_eKolmogorovWidth_iff.mpr fun V hV ↦ eKolmogorovWidth_le_eWorstSetApproxError ?_
  exact hV.trans (by exact_mod_cast hmn)

/-- `eKolmogorovWidth` is monotone under subset inclusion. -/
theorem eKolmogorovWidth_mono_set (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂) (n : ℕ) :
    eKolmogorovWidth 𝕜 K₁ n ≤ eKolmogorovWidth 𝕜 K₂ n :=
  le_eKolmogorovWidth_iff.mpr fun _ hV ↦
    (eKolmogorovWidth_le_eWorstSetApproxError hV).trans (eWorstSetApproxError_mono_set hsub)

/-- On any bounded set `K`, `eKolmogorovWidth 𝕜 K n` is finite. -/
theorem eKolmogorovWidth_ne_top_of_isBounded (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E}
    (hK : Bornology.IsBounded K) (n : ℕ) :
    eKolmogorovWidth 𝕜 K n ≠ ⊤ :=
  ne_top_of_le_ne_top
    (eWorstSetApproxError_ne_top_of_isBounded hK ⟨0, (⊥ : Submodule 𝕜 E).zero_mem⟩)
    (eKolmogorovWidth_le_eWorstSetApproxError (V := (⊥ : Submodule 𝕜 E)) (by simp))

/-- Whenever `eKolmogorovWidth 𝕜 K n ≠ ⊤` (in particular for bounded `K`), it equals
`ENNReal.ofReal (Metric.kolmogorovWidth 𝕜 K n)`. -/
theorem eKolmogorovWidth_eq_ofReal_kolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ}
    (hnt : eKolmogorovWidth 𝕜 K n ≠ ⊤) :
    eKolmogorovWidth 𝕜 K n = ENNReal.ofReal (Metric.kolmogorovWidth 𝕜 K n) := by
  have hex : ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' K) := by
    by_contra hnone
    push Not at hnone
    have htop : eKolmogorovWidth 𝕜 K n = ⊤ := by
      refine top_unique (le_eKolmogorovWidth_iff.mpr fun V hV ↦ ?_)
      by_contra hlt
      exact absurd (bddAbove_of_eWorstSetApproxError_ne_top (lt_top_iff_ne_top.mp (not_le.mp hlt)))
        (hnone V hV)
    exact hnt htop
  obtain ⟨V₀, hV₀, hbdd₀⟩ := hex
  rw [eKolmogorovWidth_def, Metric.kolmogorovWidth_def]
  refine sInf_ennreal_eq_ofReal_of_ne_top
    ⟨Metric.worstApproxError K V₀, V₀, hV₀, hbdd₀, rfl⟩ ?_ ?_ ?_
  · rintro _ ⟨V, -, -, rfl⟩
    exact Metric.worstApproxError_nonneg K V
  · rintro _ ⟨_, ⟨V, hV, hbdd, rfl⟩, rfl⟩
    exact ⟨V, hV, by
      rw [← worstSetApproxError_eq_worstApproxError]
      exact eWorstSetApproxError_eq_ofReal_worstSetApproxError ⟨0, V.zero_mem⟩ hbdd⟩
  · rintro _ ⟨V, hV, rfl⟩
    by_cases hVnt : eWorstSetApproxError K (V : Set E) = ⊤
    · exact Or.inl hVnt
    · have hbdd := bddAbove_of_eWorstSetApproxError_ne_top hVnt
      refine Or.inr ⟨Metric.worstApproxError K V, ⟨V, hV, hbdd, rfl⟩, ?_⟩
      rw [← worstSetApproxError_eq_worstApproxError]
      exact eWorstSetApproxError_eq_ofReal_worstSetApproxError ⟨0, V.zero_mem⟩ hbdd

/-- Unconditional agreement between `Metric.kolmogorovWidth 𝕜 K n` and
`(eKolmogorovWidth 𝕜 K n).toReal`. -/
theorem kolmogorovWidth_eq_toReal_eKolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    Metric.kolmogorovWidth 𝕜 K n = (eKolmogorovWidth 𝕜 K n).toReal := by
  by_cases hnt : eKolmogorovWidth 𝕜 K n = ⊤
  · have hempty : { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
        BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' K) ∧
        Metric.worstApproxError K V = r } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, hV, hbdd, rfl⟩
      have hVnt := eWorstSetApproxError_ne_top_of_bddAbove ⟨0, V.zero_mem⟩ hbdd
      exact (ne_top_of_le_ne_top hVnt (eKolmogorovWidth_le_eWorstSetApproxError hV)) hnt
    rw [Metric.kolmogorovWidth_def, hempty, Real.sInf_empty, hnt, ENNReal.toReal_top]
  · rw [eKolmogorovWidth_eq_ofReal_kolmogorovWidth 𝕜 hnt,
      ENNReal.toReal_ofReal (Metric.kolmogorovWidth_nonneg 𝕜 K n)]

private lemma eKolmogorovWidth_smul_le {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (K : Set E) (n : ℕ) :
    eKolmogorovWidth 𝕜 (c • K) n ≤ ‖c‖₊ * eKolmogorovWidth 𝕜 K n := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • K) ⊆ ((⊥ : Submodule 𝕜 E) : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    refine (eKolmogorovWidth_le_eWorstSetApproxError (V := (⊥ : Submodule 𝕜 E))
      (by simp)).trans ?_
    rw [eWorstSetApproxError_eq_zero_of_subset hsub]
    simp
  · have hcn : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simp [hc]
    rw [mul_comm (‖c‖₊ : ℝ≥0∞),
      ← ENNReal.div_le_iff_le_mul (.inl hcn) (.inl ENNReal.coe_ne_top)]
    refine le_eKolmogorovWidth_iff.mpr fun V hV ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hcn) (.inl ENNReal.coe_ne_top),
      mul_comm _ (‖c‖₊ : ℝ≥0∞)]
    have hcV : c • (V : Set E) = (V : Set E) := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨c⁻¹ • y, V.smul_mem c⁻¹ hy, smul_inv_smul₀ hc y⟩⟩
      rintro ⟨v, hv, rfl⟩
      exact V.smul_mem c hv
    refine (eKolmogorovWidth_le_eWorstSetApproxError hV).trans (eWorstSetApproxError_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    conv_lhs => rw [← hcV, infEDist_smul₀ hc (V : Set E) x, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (infEDist_le_eWorstSetApproxError hx) bot_le

/-- Scaling a set `K` by `c : 𝕜` scales `eKolmogorovWidth` by `‖c‖₊`. -/
theorem eKolmogorovWidth_smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (K : Set E) (n : ℕ) :
    eKolmogorovWidth 𝕜 (c • K) n = ‖c‖₊ * eKolmogorovWidth 𝕜 K n := by
  by_cases hc : c = 0
  · subst hc
    simpa using eKolmogorovWidth_smul_le (0 : 𝕜) K n
  · refine le_antisymm (eKolmogorovWidth_smul_le c K n) ?_
    have hinv := eKolmogorovWidth_smul_le c⁻¹ (c • K) n
    rw [inv_smul_smul₀ hc, nnNorm_inv] at hinv
    calc
      (‖c‖₊ : ℝ≥0∞) * eKolmogorovWidth 𝕜 K n
          ≤ ‖c‖₊ * ((‖c‖₊⁻¹ : ℝ≥0) * eKolmogorovWidth 𝕜 (c • K) n) := by gcongr
      _ = eKolmogorovWidth 𝕜 (c • K) n := by
            rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc),
              ENNReal.coe_one, one_mul]

/-- Applying a continuous linear operator `T : E →L[𝕜] F` scales `eKolmogorovWidth` by at most
`‖T‖₊`. -/
theorem eKolmogorovWidth_image_clm_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (K : Set E) (n : ℕ) :
    eKolmogorovWidth 𝕜 (T '' K) n ≤ ‖T‖₊ * eKolmogorovWidth 𝕜 K n := by
  by_cases hT : ‖T‖₊ = 0
  · have hzero : eWorstSetApproxError (T '' K) ((⊥ : Submodule 𝕜 F) : Set F) ≤ 0 := by
      refine eWorstSetApproxError_le ?_
      rintro _ ⟨x, -, rfl⟩
      have hnorm : ‖T x‖ = 0 :=
        le_antisymm ((T.le_opNorm x).trans (by simp [← coe_nnNorm, hT]))
          (norm_nonneg _)
      exact (Metric.infEDist_le_edist_of_mem (⊥ : Submodule 𝕜 F).zero_mem).trans
        (by simp [edist_dist, dist_zero_right, hnorm])
    exact (eKolmogorovWidth_le_eWorstSetApproxError (V := (⊥ : Submodule 𝕜 F)) (by simp)).trans
      (by simpa [hT] using hzero)
  · have hTn : (‖T‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hT
    rw [mul_comm (‖T‖₊ : ℝ≥0∞),
      ← ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top)]
    refine le_eKolmogorovWidth_iff.mpr fun V hV ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top),
      mul_comm _ (‖T‖₊ : ℝ≥0∞)]
    let W : Submodule 𝕜 F := V.map T.toLinearMap
    have hW : IsLinearSubspaceOfRankLe 𝕜 F n W := by
      have h := (lift_rank_map_le T.toLinearMap V).trans (Cardinal.lift_le.mpr hV)
      simpa only [isLinearSubspaceOfRankLe_iff, Cardinal.lift_natCast,
        Cardinal.lift_le_nat_iff] using h
    refine (eKolmogorovWidth_le_eWorstSetApproxError hW).trans (eWorstSetApproxError_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hpt : Metric.infEDist (T x) (W : Set F) ≤ ‖T‖₊ * Metric.infEDist x (V : Set E) := by
      rw [mul_comm (‖T‖₊ : ℝ≥0∞),
        ← ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top), Metric.le_infEDist]
      intro v hv
      rw [ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top),
        mul_comm _ (‖T‖₊ : ℝ≥0∞)]
      exact (Metric.infEDist_le_edist_of_mem (Submodule.mem_map_of_mem hv)).trans
        (T.lipschitzWith.edist_le_mul x v)
    exact hpt.trans (mul_le_mul_of_nonneg_left (infEDist_le_eWorstSetApproxError hx) bot_le)

end ExtendedLinearWidth

section ExtendedAffineWidth

/-- Extended affine Kolmogorov $n$-width of `K : Set E` in `ℝ≥0∞`, defined as the infimum of
`eWorstSetApproxError K W` over all nonempty affine subspaces `W` of rank at most `n`. -/
@[expose]
noncomputable def eAffineKolmogorovWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ W : AffineSubspace 𝕜 E,
    IsAffineSubspaceOfRankLe 𝕜 E n W ∧ eWorstSetApproxError K (W : Set E) = r }

/-- Definitional formula for `eAffineKolmogorovWidth`. -/
theorem eAffineKolmogorovWidth_def (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 K n = sInf { r : ℝ≥0∞ | ∃ W : AffineSubspace 𝕜 E,
      IsAffineSubspaceOfRankLe 𝕜 E n W ∧ eWorstSetApproxError K (W : Set E) = r } :=
  rfl

/-- Every nonempty affine subspace `W` of rank at most `n` bounds `eAffineKolmogorovWidth 𝕜 K n`
from above. -/
theorem eAffineKolmogorovWidth_le_eWorstSetApproxError {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {W : AffineSubspace 𝕜 E}
    (hW : IsAffineSubspaceOfRankLe 𝕜 E n W) :
    eAffineKolmogorovWidth 𝕜 K n ≤ eWorstSetApproxError K (W : Set E) :=
  sInf_le ⟨W, hW, rfl⟩

/-- Lower-bound characterization of `eAffineKolmogorovWidth 𝕜 K n` in `ℝ≥0∞`. -/
theorem le_eAffineKolmogorovWidth_iff {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {r : ℝ≥0∞} :
    r ≤ eAffineKolmogorovWidth 𝕜 K n ↔
      ∀ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W →
        r ≤ eWorstSetApproxError K (W : Set E) := by
  rw [eAffineKolmogorovWidth_def, le_sInf_iff]
  exact ⟨fun h W hW ↦ h _ ⟨W, hW, rfl⟩, by rintro h _ ⟨W, hW, rfl⟩; exact h W hW⟩

private lemma singleton_zero_isAffineSubspaceOfRankLe (𝕜 E : Type*) [Ring 𝕜] [Nontrivial 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    IsAffineSubspaceOfRankLe 𝕜 E n ((⊥ : Submodule 𝕜 E).toAffineSubspace) :=
  ⟨⟨0, (⊥ : Submodule 𝕜 E).zero_mem⟩, by rw [Submodule.toAffineSubspace_direction]; simp⟩

@[simp]
theorem eAffineKolmogorovWidth_empty (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm
    ((eAffineKolmogorovWidth_le_eWorstSetApproxError
      (singleton_zero_isAffineSubspaceOfRankLe 𝕜 E n)).trans (by simp))
    bot_le

/-- `eAffineKolmogorovWidth 𝕜 K` is antitone (nonincreasing) in `n`. -/
theorem eAffineKolmogorovWidth_antitone (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) :
    Antitone (eAffineKolmogorovWidth 𝕜 K) := by
  intro m n hmn
  refine le_eAffineKolmogorovWidth_iff.mpr fun W hW ↦
    eAffineKolmogorovWidth_le_eWorstSetApproxError ?_
  exact ⟨hW.1, hW.2.trans (by exact_mod_cast hmn)⟩

/-- `eAffineKolmogorovWidth` is monotone under subset inclusion. -/
theorem eAffineKolmogorovWidth_mono_set (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 K₁ n ≤ eAffineKolmogorovWidth 𝕜 K₂ n :=
  le_eAffineKolmogorovWidth_iff.mpr fun _ hW ↦
    (eAffineKolmogorovWidth_le_eWorstSetApproxError hW).trans
      (eWorstSetApproxError_mono_set hsub)

/-- The $0$-th extended affine Kolmogorov width equals the extended Chebyshev radius of `K`. -/
theorem eAffineKolmogorovWidth_zero (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) :
    eAffineKolmogorovWidth 𝕜 K 0 =
      sInf { r : ℝ≥0∞ | ∃ c : E, eWorstSetApproxError K {c} = r } := by
  rw [eAffineKolmogorovWidth_def]
  congr 1
  ext r
  constructor
  · rintro ⟨W, ⟨⟨c, hc⟩, hr0⟩, rfl⟩
    have hdir : W.direction = ⊥ := Submodule.rank_eq_zero.mp (le_zero_iff.mp (by simpa using hr0))
    have hcoe : (W : Set E) = {c} := by
      rw [coe_eq_shift_of_mem hc, hdir]
      ext x
      simp [eq_comm]
    exact ⟨c, by rw [hcoe]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨({c} : AffineSubspace 𝕜 E),
      ⟨⟨c, AffineSubspace.mem_singleton c⟩, by rw [AffineSubspace.direction_singleton]; simp⟩, rfl⟩

/-- On any bounded set `K`, `eAffineKolmogorovWidth 𝕜 K n` is finite. -/
theorem eAffineKolmogorovWidth_ne_top_of_isBounded (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 K n ≠ ⊤ :=
  ne_top_of_le_ne_top (eWorstSetApproxError_ne_top_of_isBounded hK ⟨0, rfl⟩)
    (eAffineKolmogorovWidth_le_eWorstSetApproxError
      (singleton_zero_isAffineSubspaceOfRankLe 𝕜 E n))

private lemma eAffineKolmogorovWidth_vadd_le (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (c : E) (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 (c +ᵥ K) n ≤ eAffineKolmogorovWidth 𝕜 K n := by
  refine le_eAffineKolmogorovWidth_iff.mpr fun W hW ↦ ?_
  have hWc : IsAffineSubspaceOfRankLe 𝕜 E n (c +ᵥ W) := by
    rw [isAffineSubspaceOfRankLe_def, AffineSubspace.pointwise_vadd_direction]
    exact ⟨⟨c +ᵥ hW.1.some, Set.vadd_mem_vadd_set hW.1.some_mem⟩, hW.2⟩
  refine (eAffineKolmogorovWidth_le_eWorstSetApproxError hWc).trans (eWorstSetApproxError_le ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [AffineSubspace.coe_pointwise_vadd, Metric.infEDist_vadd]
  exact infEDist_le_eWorstSetApproxError hx

/-- Translation invariance of `eAffineKolmogorovWidth`: `eAffineKolmogorovWidth 𝕜 (c +ᵥ K) n =
eAffineKolmogorovWidth 𝕜 K n`. -/
theorem eAffineKolmogorovWidth_vadd {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (c : E) (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 (c +ᵥ K) n = eAffineKolmogorovWidth 𝕜 K n := by
  refine le_antisymm (eAffineKolmogorovWidth_vadd_le 𝕜 c K n) ?_
  have hinv := eAffineKolmogorovWidth_vadd_le 𝕜 (-c) (c +ᵥ K) n
  simpa [neg_vadd_vadd] using hinv

private lemma eAffineKolmogorovWidth_smul_le {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 (c • K) n ≤ ‖c‖₊ * eAffineKolmogorovWidth 𝕜 K n := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • K) ⊆ ((⊥ : Submodule 𝕜 E).toAffineSubspace : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    refine (eAffineKolmogorovWidth_le_eWorstSetApproxError
      (singleton_zero_isAffineSubspaceOfRankLe 𝕜 E n)).trans ?_
    rw [eWorstSetApproxError_eq_zero_of_subset hsub]
    simp
  · have hcn : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simp [hc]
    rw [mul_comm (‖c‖₊ : ℝ≥0∞),
      ← ENNReal.div_le_iff_le_mul (.inl hcn) (.inl ENNReal.coe_ne_top)]
    refine le_eAffineKolmogorovWidth_iff.mpr fun W hW ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hcn) (.inl ENNReal.coe_ne_top),
      mul_comm _ (‖c‖₊ : ℝ≥0∞)]
    have hcW : IsAffineSubspaceOfRankLe 𝕜 E n (c • W) := by
      rw [isAffineSubspaceOfRankLe_def, AffineSubspace.direction_smul hc]
      exact ⟨⟨c • hW.1.some, Set.smul_mem_smul_set hW.1.some_mem⟩, hW.2⟩
    refine (eAffineKolmogorovWidth_le_eWorstSetApproxError hcW).trans
      (eWorstSetApproxError_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [AffineSubspace.coe_smul, infEDist_smul₀ hc (W : Set E) x, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (infEDist_le_eWorstSetApproxError hx) bot_le

/-- Scaling a set `K` by `c : 𝕜` scales `eAffineKolmogorovWidth` by `‖c‖₊`. -/
theorem eAffineKolmogorovWidth_smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 (c • K) n = ‖c‖₊ * eAffineKolmogorovWidth 𝕜 K n := by
  by_cases hc : c = 0
  · subst hc
    simpa using eAffineKolmogorovWidth_smul_le (0 : 𝕜) K n
  · refine le_antisymm (eAffineKolmogorovWidth_smul_le c K n) ?_
    have hinv := eAffineKolmogorovWidth_smul_le c⁻¹ (c • K) n
    rw [inv_smul_smul₀ hc, nnNorm_inv] at hinv
    calc
      (‖c‖₊ : ℝ≥0∞) * eAffineKolmogorovWidth 𝕜 K n
          ≤ ‖c‖₊ * ((‖c‖₊⁻¹ : ℝ≥0) * eAffineKolmogorovWidth 𝕜 (c • K) n) := by gcongr
      _ = eAffineKolmogorovWidth 𝕜 (c • K) n := by
            rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc),
              ENNReal.coe_one, one_mul]

/-- Applying a continuous linear operator `T : E →L[𝕜] F` scales `eAffineKolmogorovWidth` by at
most `‖T‖₊`. -/
theorem eAffineKolmogorovWidth_image_clm_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 (T '' K) n ≤ ‖T‖₊ * eAffineKolmogorovWidth 𝕜 K n := by
  by_cases hT : ‖T‖₊ = 0
  · have hzero : eWorstSetApproxError (T '' K)
        ((⊥ : Submodule 𝕜 F).toAffineSubspace : Set F) ≤ 0 := by
      refine eWorstSetApproxError_le ?_
      rintro _ ⟨x, -, rfl⟩
      have hnorm : ‖T x‖ = 0 :=
        le_antisymm ((T.le_opNorm x).trans (by simp [← coe_nnNorm, hT]))
          (norm_nonneg _)
      exact (Metric.infEDist_le_edist_of_mem (⊥ : Submodule 𝕜 F).zero_mem).trans
        (by simp [edist_dist, dist_zero_right, hnorm])
    exact (eAffineKolmogorovWidth_le_eWorstSetApproxError
      (singleton_zero_isAffineSubspaceOfRankLe 𝕜 F n)).trans (by simpa [hT] using hzero)
  · have hTn : (‖T‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hT
    rw [mul_comm (‖T‖₊ : ℝ≥0∞),
      ← ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top)]
    refine le_eAffineKolmogorovWidth_iff.mpr fun W hW ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top),
      mul_comm _ (‖T‖₊ : ℝ≥0∞)]
    let W' : AffineSubspace 𝕜 F := W.map T.toLinearMap.toAffineMap
    have hW' : IsAffineSubspaceOfRankLe 𝕜 F n W' := by
      refine ⟨hW.1.image T, ?_⟩
      rw [AffineSubspace.map_direction]
      have h : Module.rank 𝕜 (W.direction.map T.toLinearMap) ≤ n := by
        have h' := (lift_rank_map_le T.toLinearMap W.direction).trans (Cardinal.lift_le.mpr hW.2)
        simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using h'
      exact h
    refine (eAffineKolmogorovWidth_le_eWorstSetApproxError hW').trans
      (eWorstSetApproxError_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hpt : Metric.infEDist (T x) (W' : Set F) ≤ ‖T‖₊ * Metric.infEDist x (W : Set E) := by
      rw [mul_comm (‖T‖₊ : ℝ≥0∞),
        ← ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top), Metric.le_infEDist]
      intro w hw
      rw [ENNReal.div_le_iff_le_mul (.inl hTn) (.inl ENNReal.coe_ne_top),
        mul_comm _ (‖T‖₊ : ℝ≥0∞)]
      exact (Metric.infEDist_le_edist_of_mem (AffineSubspace.mem_map_of_mem _ hw)).trans
        (T.lipschitzWith.edist_le_mul x w)
    exact hpt.trans (mul_le_mul_of_nonneg_left (infEDist_le_eWorstSetApproxError hx) bot_le)

end ExtendedAffineWidth

section RealAffineWidth

/-- The affine Kolmogorov $n$-width $d_n(K)_E$ of `K : Set E` over a scalar ring `𝕜`: the
infimum of `worstSetApproxError K (W : Set E)` over all nonempty affine subspaces `W` whose
direction has rank at most `n` and whose distances on `K` are bounded above. -/
@[expose]
noncomputable def affineKolmogorovWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
    BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) ∧
    worstSetApproxError K (W : Set E) = r }

/-- Definitional formula for `affineKolmogorovWidth`. -/
theorem affineKolmogorovWidth_def (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    affineKolmogorovWidth 𝕜 K n =
      sInf { r : ℝ | ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
        BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) ∧
        worstSetApproxError K (W : Set E) = r } :=
  rfl

private lemma bddBelow_affineKolmogorovWidthSet (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) ∧
      worstSetApproxError K (W : Set E) = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨W, -, -, rfl⟩
  exact worstSetApproxError_nonneg K (W : Set E)

/-- The affine Kolmogorov $n$-width is always nonnegative. -/
theorem affineKolmogorovWidth_nonneg (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    0 ≤ affineKolmogorovWidth 𝕜 K n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨W, -, -, rfl⟩
    exact worstSetApproxError_nonneg K (W : Set E)

/-- Whenever `eAffineKolmogorovWidth 𝕜 K n ≠ ⊤` (in particular for bounded `K`), it equals
`ENNReal.ofReal (affineKolmogorovWidth 𝕜 K n)`. -/
theorem eAffineKolmogorovWidth_eq_ofReal_affineKolmogorovWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ}
    (hnt : eAffineKolmogorovWidth 𝕜 K n ≠ ⊤) :
    eAffineKolmogorovWidth 𝕜 K n = ENNReal.ofReal (affineKolmogorovWidth 𝕜 K n) := by
  have hex : ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) := by
    by_contra hnone
    push Not at hnone
    have htop : eAffineKolmogorovWidth 𝕜 K n = ⊤ := by
      refine top_unique (le_eAffineKolmogorovWidth_iff.mpr fun W hW ↦ ?_)
      by_contra hlt
      exact absurd (bddAbove_of_eWorstSetApproxError_ne_top (lt_top_iff_ne_top.mp (not_le.mp hlt)))
        (hnone W hW)
    exact hnt htop
  obtain ⟨W₀, hW₀, hbdd₀⟩ := hex
  rw [eAffineKolmogorovWidth_def, affineKolmogorovWidth_def]
  refine sInf_ennreal_eq_ofReal_of_ne_top
    ⟨worstSetApproxError K (W₀ : Set E), W₀, hW₀, hbdd₀, rfl⟩ ?_ ?_ ?_
  · rintro _ ⟨W, -, -, rfl⟩
    exact worstSetApproxError_nonneg K (W : Set E)
  · rintro _ ⟨_, ⟨W, hW, hbdd, rfl⟩, rfl⟩
    exact ⟨W, hW, eWorstSetApproxError_eq_ofReal_worstSetApproxError hW.1 hbdd⟩
  · rintro _ ⟨W, hW, rfl⟩
    by_cases hWnt : eWorstSetApproxError K (W : Set E) = ⊤
    · exact Or.inl hWnt
    · have hbdd := bddAbove_of_eWorstSetApproxError_ne_top hWnt
      exact Or.inr ⟨worstSetApproxError K (W : Set E), ⟨W, hW, hbdd, rfl⟩,
        eWorstSetApproxError_eq_ofReal_worstSetApproxError hW.1 hbdd⟩

/-- Unconditional agreement between `affineKolmogorovWidth 𝕜 K n` and
`(eAffineKolmogorovWidth 𝕜 K n).toReal`. -/
theorem affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    affineKolmogorovWidth 𝕜 K n = (eAffineKolmogorovWidth 𝕜 K n).toReal := by
  by_cases hnt : eAffineKolmogorovWidth 𝕜 K n = ⊤
  · have hempty : { r : ℝ | ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
        BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) ∧
        worstSetApproxError K (W : Set E) = r } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, hW, hbdd, rfl⟩
      have hWnt := eWorstSetApproxError_ne_top_of_bddAbove hW.1 hbdd
      exact (ne_top_of_le_ne_top hWnt (eAffineKolmogorovWidth_le_eWorstSetApproxError hW)) hnt
    rw [affineKolmogorovWidth_def, hempty, Real.sInf_empty, hnt, ENNReal.toReal_top]
  · rw [eAffineKolmogorovWidth_eq_ofReal_affineKolmogorovWidth 𝕜 hnt,
      ENNReal.toReal_ofReal (affineKolmogorovWidth_nonneg 𝕜 K n)]

/-- Every admissible affine subspace `W` of rank at most `n` with bounded distance image bounds
`affineKolmogorovWidth 𝕜 K n` from above. -/
theorem affineKolmogorovWidth_le_worstSetApproxError {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {W : AffineSubspace 𝕜 E}
    (hW : IsAffineSubspaceOfRankLe 𝕜 E n W)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K)) :
    affineKolmogorovWidth 𝕜 K n ≤ worstSetApproxError K (W : Set E) :=
  csInf_le (bddBelow_affineKolmogorovWidthSet 𝕜 K n) ⟨W, hW, hbdd, rfl⟩

/-- If a nonempty affine subspace `W` of rank at most `n` approximates every `x ∈ K` within `r ≥ 0`,
then `affineKolmogorovWidth 𝕜 K n ≤ r`. -/
theorem affineKolmogorovWidth_le_of_forall_infDist_le {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {W : AffineSubspace 𝕜 E}
    (hW : IsAffineSubspaceOfRankLe 𝕜 E n W) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ K, Metric.infDist x (W : Set E) ≤ r) :
    affineKolmogorovWidth 𝕜 K n ≤ r := by
  have hbdd : BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) :=
    ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  exact (affineKolmogorovWidth_le_worstSetApproxError hW hbdd).trans (worstSetApproxError_le hr h)

/-- Lower-bound characterization of `affineKolmogorovWidth 𝕜 K n` on bounded sets `K`. -/
theorem le_affineKolmogorovWidth_iff {𝕜 E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) {n : ℕ}
    {r : ℝ} :
    r ≤ affineKolmogorovWidth 𝕜 K n ↔
      ∀ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W →
        r ≤ worstSetApproxError K (W : Set E) := by
  have hne : { r : ℝ | ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) ∧
      worstSetApproxError K (W : Set E) = r }.Nonempty :=
    ⟨worstSetApproxError K ((⊥ : Submodule 𝕜 E).toAffineSubspace : Set E), _,
      singleton_zero_isAffineSubspaceOfRankLe 𝕜 E n,
      bddAbove_image_infDist_of_isBounded hK _, rfl⟩
  rw [affineKolmogorovWidth_def, le_csInf_iff (bddBelow_affineKolmogorovWidthSet 𝕜 K n) hne]
  constructor
  · intro h W hW
    exact h _ ⟨W, hW, bddAbove_image_infDist_of_isBounded hK _, rfl⟩
  · rintro h _ ⟨W, hW, -, rfl⟩
    exact h W hW

@[simp]
theorem affineKolmogorovWidth_empty (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    affineKolmogorovWidth 𝕜 (∅ : Set E) n = 0 := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth, eAffineKolmogorovWidth_empty,
    ENNReal.toReal_zero]

/-- On any bounded set `K`, `affineKolmogorovWidth 𝕜 K` is antitone in `n`. -/
theorem affineKolmogorovWidth_antitone (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) :
    Antitone (affineKolmogorovWidth 𝕜 K) := by
  intro m n hmn
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  exact ENNReal.toReal_mono (eAffineKolmogorovWidth_ne_top_of_isBounded 𝕜 hK m)
    (eAffineKolmogorovWidth_antitone 𝕜 K hmn)

/-- `affineKolmogorovWidth` is monotone under subset inclusion when the larger set is bounded. -/
theorem affineKolmogorovWidth_mono_set (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂)
    (hK₂ : Bornology.IsBounded K₂) (n : ℕ) :
    affineKolmogorovWidth 𝕜 K₁ n ≤ affineKolmogorovWidth 𝕜 K₂ n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  exact ENNReal.toReal_mono (eAffineKolmogorovWidth_ne_top_of_isBounded 𝕜 hK₂ n)
    (eAffineKolmogorovWidth_mono_set 𝕜 hsub n)

/-- On any bounded set `K` over a division ring, the $0$-th affine Kolmogorov width equals the
Chebyshev radius `sInf { r | ∃ c : E, worstSetApproxError K {c} = r }`. -/
theorem affineKolmogorovWidth_zero (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) :
    affineKolmogorovWidth 𝕜 K 0 = sInf { r : ℝ | ∃ c : E, worstSetApproxError K {c} = r } := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨worstSetApproxError K {0}, 0, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    exact affineKolmogorovWidth_le_worstSetApproxError
      (W := ({c} : AffineSubspace 𝕜 E))
      ⟨⟨c, AffineSubspace.mem_singleton c⟩,
        by rw [AffineSubspace.direction_singleton, rank_bot]; simp⟩
      (bddAbove_image_infDist_of_isBounded hK _)
  · refine (le_affineKolmogorovWidth_iff hK).mpr fun W hW ↦ ?_
    obtain ⟨⟨c', hc'⟩, hr0⟩ := hW
    have hdir : W.direction = ⊥ := Submodule.rank_eq_zero.mp (le_zero_iff.mp (by simpa using hr0))
    have hcoe : (W : Set E) = {c'} := by
      rw [coe_eq_shift_of_mem hc', hdir]
      ext x
      simp [eq_comm]
    rw [hcoe]
    exact csInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact worstSetApproxError_nonneg K {a}⟩ ⟨c', rfl⟩

/-- If `K ⊆ Metric.closedBall c r` with `0 ≤ r`, then `affineKolmogorovWidth 𝕜 K 0 ≤ r`. -/
theorem affineKolmogorovWidth_zero_le_of_subset_closedBall (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {c : E} {r : ℝ} (hr : 0 ≤ r)
    (hsub : K ⊆ Metric.closedBall c r) :
    affineKolmogorovWidth 𝕜 K 0 ≤ r := by
  by_cases hnt : Nontrivial 𝕜
  · refine affineKolmogorovWidth_le_of_forall_infDist_le (W := ({c} : AffineSubspace 𝕜 E))
      ⟨⟨c, AffineSubspace.mem_singleton c⟩,
        by rw [AffineSubspace.direction_singleton, rank_subsingleton', Nat.cast_zero]⟩
      hr fun x hx ↦ ?_
    simpa [Metric.infDist_singleton, Metric.mem_closedBall] using hsub hx
  · have : Subsingleton 𝕜 := not_nontrivial_iff_subsingleton.mp hnt
    have hempty : { s : ℝ | ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E 0 W ∧
        BddAbove ((fun x ↦ Metric.infDist x (W : Set E)) '' K) ∧
        worstSetApproxError K (W : Set E) = s } = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, ⟨-, hr0⟩, -, -⟩
      simp [rank_subsingleton] at hr0
    rw [affineKolmogorovWidth_def, hempty, Real.sInf_empty]
    exact hr

/-- If `K` is contained in a nonempty affine subspace `W` of rank at most `n`, then
`affineKolmogorovWidth 𝕜 K n = 0`. -/
theorem affineKolmogorovWidth_eq_zero_of_subset_affineSubspace {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {W : AffineSubspace 𝕜 E}
    (hW : IsAffineSubspaceOfRankLe 𝕜 E n W) (hsub : K ⊆ (W : Set E)) :
    affineKolmogorovWidth 𝕜 K n = 0 :=
  le_antisymm
    (affineKolmogorovWidth_le_of_forall_infDist_le hW le_rfl
      fun _ hx ↦ (Metric.infDist_zero_of_mem (hsub hx)).le)
    (affineKolmogorovWidth_nonneg 𝕜 K n)

/-- Translation invariance of `affineKolmogorovWidth`: `affineKolmogorovWidth 𝕜 (c +ᵥ K) n =
affineKolmogorovWidth 𝕜 K n`. -/
theorem affineKolmogorovWidth_vadd {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (c : E) (K : Set E) (n : ℕ) :
    affineKolmogorovWidth 𝕜 (c +ᵥ K) n = affineKolmogorovWidth 𝕜 K n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth, eAffineKolmogorovWidth_vadd]

/-- Scaling a set `K` by `c : 𝕜` scales `affineKolmogorovWidth` by `‖c‖`. -/
theorem affineKolmogorovWidth_smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (K : Set E) (n : ℕ) :
    affineKolmogorovWidth 𝕜 (c • K) n = ‖c‖ * affineKolmogorovWidth 𝕜 K n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth, eAffineKolmogorovWidth_smul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]

/-- Applying a continuous linear operator `T : E →L[𝕜] F` to a bounded subset `K` scales its
affine Kolmogorov $n$-width by at most `‖T‖`. -/
theorem affineKolmogorovWidth_image_clm_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    affineKolmogorovWidth 𝕜 (T '' K) n ≤ ‖T‖ * affineKolmogorovWidth 𝕜 K n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  have hmul : ((‖T‖₊ : ℝ≥0∞) * eAffineKolmogorovWidth 𝕜 K n).toReal =
      ‖T‖ * (eAffineKolmogorovWidth 𝕜 K n).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]
  rw [← hmul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (eAffineKolmogorovWidth_ne_top_of_isBounded 𝕜 hK n))
    (eAffineKolmogorovWidth_image_clm_le T K n)

end RealAffineWidth

section MonotonicityChain

/-- Extended monotonicity $d_n(K) \le D_n(K)$ in `ℝ≥0∞`. -/
theorem eAffineKolmogorovWidth_le_eKolmogorovWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth 𝕜 K n ≤ eKolmogorovWidth 𝕜 K n := by
  refine le_eKolmogorovWidth_iff.mpr fun V hV ↦ ?_
  have hW : IsAffineSubspaceOfRankLe 𝕜 E n V.toAffineSubspace := by
    rw [isAffineSubspaceOfRankLe_def, Submodule.toAffineSubspace_direction]
    exact ⟨⟨0, V.zero_mem⟩, hV⟩
  exact (eAffineKolmogorovWidth_le_eWorstSetApproxError hW).trans_eq rfl

/-- Extended monotonicity $D_{n+1}(K) \le d_n(K)$ in `ℝ≥0∞`. -/
theorem eKolmogorovWidth_succ_le_eAffineKolmogorovWidth (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (K : Set E) (n : ℕ) :
    eKolmogorovWidth 𝕜 K (n + 1) ≤ eAffineKolmogorovWidth 𝕜 K n := by
  refine le_eAffineKolmogorovWidth_iff.mpr fun W ⟨⟨c, hc⟩, hrank⟩ ↦ ?_
  let V : Submodule 𝕜 E := Submodule.span 𝕜 {c} ⊔ W.direction
  have hV_rank : IsLinearSubspaceOfRankLe 𝕜 E (n + 1) V := by
    have hr1 : Module.rank 𝕜 (Submodule.span 𝕜 ({c} : Set E)) ≤ 1 := by
      simpa using rank_span_le (R := 𝕜) ({c} : Set E)
    calc
      Module.rank 𝕜 V ≤ Module.rank 𝕜 (Submodule.span 𝕜 {c}) + Module.rank 𝕜 W.direction :=
        Submodule.rank_add_le_rank_add_rank _ _
      _ ≤ 1 + (n : Cardinal) := add_le_add hr1 hrank
      _ = ((n + 1 : ℕ) : Cardinal) := by push_cast; rw [add_comm]
  have hsub : (W : Set E) ⊆ (V : Set E) := by
    intro w hw
    have hdiff : w - c ∈ W.direction := AffineSubspace.vsub_mem_direction hw hc
    have hsum : c + (w - c) ∈ V :=
      V.add_mem (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton c)))
        (Submodule.mem_sup_right hdiff)
    simpa [add_sub_cancel] using hsum
  exact (eKolmogorovWidth_le_eWorstSetApproxError hV_rank).trans
    (eWorstSetApproxError_anti_set hsub)

/-- Monotonicity $d_n(K)_E \le D_n(K)_E$ on any bounded set `K` (and whenever
`eKolmogorovWidth 𝕜 K n ≠ ⊤`). -/
theorem affineKolmogorovWidth_le_kolmogorovWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    affineKolmogorovWidth 𝕜 K n ≤ Metric.kolmogorovWidth 𝕜 K n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    kolmogorovWidth_eq_toReal_eKolmogorovWidth]
  exact ENNReal.toReal_mono (eKolmogorovWidth_ne_top_of_isBounded 𝕜 hK n)
    (eAffineKolmogorovWidth_le_eKolmogorovWidth 𝕜 K n)

/-- Monotonicity $D_{n+1}(K)_E \le d_n(K)_E$ on any bounded set `K`. -/
theorem kolmogorovWidth_succ_le_affineKolmogorovWidth (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    Metric.kolmogorovWidth 𝕜 K (n + 1) ≤ affineKolmogorovWidth 𝕜 K n := by
  rw [kolmogorovWidth_eq_toReal_eKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  exact ENNReal.toReal_mono (eAffineKolmogorovWidth_ne_top_of_isBounded 𝕜 hK n)
    (eKolmogorovWidth_succ_le_eAffineKolmogorovWidth 𝕜 K n)

end MonotonicityChain

/-! ### Thickening Characterization of Kolmogorov Widths -/

section ThickeningCharacterization

/-- Extended thickening characterization (part 1): whenever `eAffineKolmogorovWidth 𝕜 K n ≠ ⊤`,
for every `ε > 0` there exists `W ∈ Aff_n(E)` such that `K` lies in the open
`((eAffineKolmogorovWidth 𝕜 K n).toReal + ε)`-thickening of `W`. -/
theorem exists_affineSubspace_subset_thickening_of_ne_top {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ}
    (hnt : eAffineKolmogorovWidth 𝕜 K n ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      K ⊆ Metric.thickening ((eAffineKolmogorovWidth 𝕜 K n).toReal + ε) (W : Set E) := by
  rw [← affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  have hlt : eAffineKolmogorovWidth 𝕜 K n <
      ENNReal.ofReal (affineKolmogorovWidth 𝕜 K n + ε) := by
    rw [eAffineKolmogorovWidth_eq_ofReal_affineKolmogorovWidth 𝕜 hnt]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos
      (affineKolmogorovWidth_nonneg 𝕜 K n) hε)).mpr (lt_add_of_pos_right _ hε)
  rw [eAffineKolmogorovWidth_def, sInf_lt_iff] at hlt
  obtain ⟨r, ⟨W, hW, rfl⟩, hr⟩ := hlt
  refine ⟨W, hW, fun x hx ↦ ?_⟩
  rw [Metric.mem_thickening_iff_infEDist_lt]
  exact (infEDist_le_eWorstSetApproxError hx).trans_lt hr

/-- Thickening characterization for `affineKolmogorovWidth` (part 1) on bounded sets: for any
`ε > 0`, there exists `W ∈ Aff_n(E)` such that `K ⊆ B_{d_n(K) + ε}(W)`. -/
theorem exists_affineSubspace_subset_thickening {𝕜 E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      K ⊆ Metric.thickening (affineKolmogorovWidth 𝕜 K n + ε) (W : Set E) := by
  simpa [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth] using
    exists_affineSubspace_subset_thickening_of_ne_top
      (eAffineKolmogorovWidth_ne_top_of_isBounded 𝕜 hK n) hε

/-- Extended thickening characterization (part 2): if `dbar ≥ 0` and for every `r > dbar` there
exists `W ∈ Aff_n(E)` with `K ⊆ Metric.thickening r W`, then
`eAffineKolmogorovWidth 𝕜 K n ≤ ENNReal.ofReal dbar`. -/
theorem eAffineKolmogorovWidth_le_of_forall_subset_thickening {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {dbar : ℝ}
    (hdbar : 0 ≤ dbar)
    (hcov : ∀ r > dbar, ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      K ⊆ Metric.thickening r (W : Set E)) :
    eAffineKolmogorovWidth 𝕜 K n ≤ ENNReal.ofReal dbar := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨W, hW, hKW⟩ := hcov (dbar + (ε : ℝ)) (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))
  refine (eAffineKolmogorovWidth_le_eWorstSetApproxError hW).trans ?_
  refine eWorstSetApproxError_le fun x hx ↦ ?_
  have hlt := Metric.mem_thickening_iff_infEDist_lt.mp (hKW hx)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hdbar ε.coe_nonneg]
  exact hlt.le

/-- Thickening characterization for `affineKolmogorovWidth` (part 2): if `dbar ≥ 0` and for every
`r > dbar` there exists `W ∈ Aff_n(E)` with `K ⊆ Metric.thickening r W`, then
`affineKolmogorovWidth 𝕜 K n ≤ dbar`. -/
theorem affineKolmogorovWidth_le_of_forall_subset_thickening {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {dbar : ℝ}
    (hdbar : 0 ≤ dbar)
    (hcov : ∀ r > dbar, ∃ W : AffineSubspace 𝕜 E, IsAffineSubspaceOfRankLe 𝕜 E n W ∧
      K ⊆ Metric.thickening r (W : Set E)) :
    affineKolmogorovWidth 𝕜 K n ≤ dbar := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  have hle := eAffineKolmogorovWidth_le_of_forall_subset_thickening hdbar hcov
  simpa [ENNReal.toReal_ofReal hdbar] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Extended thickening characterization (part 1) for linear subspaces: whenever
`eKolmogorovWidth 𝕜 K n ≠ ⊤`, for every `ε > 0` there exists `V ∈ L_n(E)` such that `K` lies in
the open `((eKolmogorovWidth 𝕜 K n).toReal + ε)`-thickening of `V`. -/
theorem exists_submodule_subset_thickening_of_ne_top {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ}
    (hnt : eKolmogorovWidth 𝕜 K n ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Submodule 𝕜 E, IsLinearSubspaceOfRankLe 𝕜 E n V ∧
      K ⊆ Metric.thickening ((eKolmogorovWidth 𝕜 K n).toReal + ε) (V : Set E) := by
  rw [← kolmogorovWidth_eq_toReal_eKolmogorovWidth]
  have hlt : eKolmogorovWidth 𝕜 K n <
      ENNReal.ofReal (Metric.kolmogorovWidth 𝕜 K n + ε) := by
    rw [eKolmogorovWidth_eq_ofReal_kolmogorovWidth 𝕜 hnt]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos
      (Metric.kolmogorovWidth_nonneg 𝕜 K n) hε)).mpr (lt_add_of_pos_right _ hε)
  rw [eKolmogorovWidth_def, sInf_lt_iff] at hlt
  obtain ⟨r, ⟨V, hV, rfl⟩, hr⟩ := hlt
  refine ⟨V, hV, fun x hx ↦ ?_⟩
  rw [Metric.mem_thickening_iff_infEDist_lt]
  exact (infEDist_le_eWorstSetApproxError hx).trans_lt hr

/-- Thickening characterization for `Metric.kolmogorovWidth` (part 1) on bounded sets: for any
`ε > 0`, there exists `V ∈ L_n(E)` such that `K ⊆ B_{D_n(K) + ε}(V)`. -/
theorem exists_submodule_subset_thickening {𝕜 E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Submodule 𝕜 E, IsLinearSubspaceOfRankLe 𝕜 E n V ∧
      K ⊆ Metric.thickening (Metric.kolmogorovWidth 𝕜 K n + ε) (V : Set E) := by
  simpa [kolmogorovWidth_eq_toReal_eKolmogorovWidth] using
    exists_submodule_subset_thickening_of_ne_top
      (eKolmogorovWidth_ne_top_of_isBounded 𝕜 hK n) hε

/-- Extended thickening characterization (part 2) for linear subspaces in `ℝ≥0∞`. -/
theorem eKolmogorovWidth_le_of_forall_subset_thickening {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {dbar : ℝ}
    (hdbar : 0 ≤ dbar)
    (hcov : ∀ r > dbar, ∃ V : Submodule 𝕜 E, IsLinearSubspaceOfRankLe 𝕜 E n V ∧
      K ⊆ Metric.thickening r (V : Set E)) :
    eKolmogorovWidth 𝕜 K n ≤ ENNReal.ofReal dbar := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨V, hV, hKV⟩ := hcov (dbar + (ε : ℝ)) (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))
  refine (eKolmogorovWidth_le_eWorstSetApproxError hV).trans ?_
  refine eWorstSetApproxError_le fun x hx ↦ ?_
  have hlt := Metric.mem_thickening_iff_infEDist_lt.mp (hKV hx)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hdbar ε.coe_nonneg]
  exact hlt.le

/-- Thickening characterization for `Metric.kolmogorovWidth` (part 2): if `dbar ≥ 0` and for every
`r > dbar` there exists `V ∈ L_n(E)` with `K ⊆ Metric.thickening r V`, then
`Metric.kolmogorovWidth 𝕜 K n ≤ dbar`. -/
theorem kolmogorovWidth_le_of_forall_subset_thickening {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {K : Set E} {n : ℕ} {dbar : ℝ}
    (hdbar : 0 ≤ dbar)
    (hcov : ∀ r > dbar, ∃ V : Submodule 𝕜 E, IsLinearSubspaceOfRankLe 𝕜 E n V ∧
      K ⊆ Metric.thickening r (V : Set E)) :
    Metric.kolmogorovWidth 𝕜 K n ≤ dbar := by
  rw [kolmogorovWidth_eq_toReal_eKolmogorovWidth]
  have hle := eKolmogorovWidth_le_of_forall_subset_thickening hdbar hcov
  simpa [ENNReal.toReal_ofReal hdbar] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end ThickeningCharacterization

/-! ### Sum of Thickenings of Shifted Subspaces -/

section SumOfThickenings

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- If `x` lies in the `ε₁`-thickening of a shifted submodule `c +ᵥ W` and `y` lies in the
`ε₂`-thickening of `W`, then `x + y` lies in the `(ε₁ + ε₂)`-thickening of `c +ᵥ W`. -/
theorem add_mem_thickening_vadd_submodule {W : Submodule 𝕜 E} {c x y : E} {ε₁ ε₂ : ℝ}
    (hx : x ∈ Metric.thickening ε₁ (c +ᵥ (W : Set E)))
    (hy : y ∈ Metric.thickening ε₂ (W : Set E)) :
    x + y ∈ Metric.thickening (ε₁ + ε₂) (c +ᵥ (W : Set E)) := by
  obtain ⟨z₁, hz₁, hx₁⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨w₂, hw₂, hy₂⟩ := Metric.mem_thickening_iff.mp hy
  obtain ⟨w₁, hw₁, rfl⟩ := Set.mem_vadd_set.mp hz₁
  refine Metric.mem_thickening_iff.mpr
    ⟨c +ᵥ (w₁ + w₂), Set.vadd_mem_vadd_set (W.add_mem hw₁ hw₂), ?_⟩
  have hdist : dist (x + y) (c +ᵥ (w₁ + w₂)) ≤ dist x (c +ᵥ w₁) + dist y w₂ := by
    simpa [vadd_eq_add, add_assoc] using dist_add_add_le x y (c +ᵥ w₁) w₂
  exact hdist.trans_lt (add_lt_add hx₁ hy₂)

/-- The Minkowski sum of `Metric.thickening ε₁ (c +ᵥ W)` and `Metric.thickening ε₂ W` is
contained in `Metric.thickening (ε₁ + ε₂) (c +ᵥ W)`. -/
theorem thickening_vadd_submodule_add_thickening_subset (W : Submodule 𝕜 E) (c : E)
    (ε₁ ε₂ : ℝ) :
    Metric.thickening ε₁ (c +ᵥ (W : Set E)) + Metric.thickening ε₂ (W : Set E) ⊆
      Metric.thickening (ε₁ + ε₂) (c +ᵥ (W : Set E)) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact add_mem_thickening_vadd_submodule hx hy

end SumOfThickenings

end Papers.arxiv_2403_06029

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Phuoc Hai, Felipe Lara, Boris S.
   Mordukhovich, "Regular Subgradients of Marginal Functions with Applications to Calculus and
   Bilevel Programming", arXiv:2405.20737, https://arxiv.org/abs/2405.20737. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20737/README.md.
-/

public import Papers.arxiv_2405_20737.Preliminaries

/-!
# Estimates for Regular and Singular Regular Subgradients of Marginal Functions

This module formalizes Section 3 of Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich,
*Regular Subgradients of Marginal Functions with Applications to Calculus and Bilevel Programming*
(`arXiv:2405.20737`), under standard Lean axioms, working in arbitrary real seminormed spaces
without completeness or finite-dimensionality assumptions:

1. **Upper Lipschitzian selections**: domain-restricted (`HasUpperLipschitzSelectionOnAt`) and
   effective-domain (`HasUpperLipschitzSelectionAt`) calm single-valued selections of set-valued
   mappings around a reference graph point.
2. **Nearly-isolated calmness**: local (`IsLocallyNearlyIsolatedCalmAtWith`,
   `IsLocallyNearlyIsolatedCalmAt`) and semilocal (`IsSemilocallyNearlyIsolatedCalmAtWith`,
   `IsSemilocallyNearlyIsolatedCalmAt`) nearly-isolated calmness, their implication hierarchy from
   classical isolated calmness (`IsIsolatedCalmAt`), and the benchmark multifunction
   `nearlyIsolatedNotIsolatedMap` separating nearly-isolated calmness from isolated calmness.
3. **Local infimum and lower-estimate qualification conditions**: the local infimum localization
   condition `SatisfiesLocalInfimumCondition` and the unified three-branch qualification
   disjunction `SatisfiesMarginalLowerQualification`.
4. **Regular subgradient estimates for marginal functions**: upper estimates via
   `upperFrechetSubdiff` and `VariationalAnalysis.regularCoderivative` (both elementwise and
   indexed intersection forms), plus lower estimates via `VariationalAnalysis.frechetSubdiff` and
   `VariationalAnalysis.regularCoderivative` under `SatisfiesMarginalLowerQualification` and each
   individual branch.
5. **Singular regular subgradient estimates for marginal functions**: upper estimate into the
   kernel coderivative `VariationalAnalysis.regularCoderivative G xBar yBar 0` under
   `IsERealCalmAt`, lower estimates via `frechetSingularSubdiff` under
   `SatisfiesMarginalLowerQualification` and each branch, and exact singular subdifferential
   equality when both hold.
6. **Illustrative non-isolated-calm benchmark**: complete analysis of `example35Phi` and
   `example35G` on $\mathbb{R} \times \mathbb{R}$, computing the marginal function,
   nearly-isolated calmness moduli, regular coderivative, regular/singular/upper regular
   subdifferentials, and the resulting regular and singular marginal subdifferential formulas.

## Main declarations

- `Papers.«arxiv-2405.20737».HasUpperLipschitzSelectionOnAt`,
  `Papers.«arxiv-2405.20737».HasUpperLipschitzSelectionAt`.
- `Papers.«arxiv-2405.20737».IsLocallyNearlyIsolatedCalmAtWith`,
  `Papers.«arxiv-2405.20737».IsLocallyNearlyIsolatedCalmAt`,
  `Papers.«arxiv-2405.20737».IsSemilocallyNearlyIsolatedCalmAtWith`,
  `Papers.«arxiv-2405.20737».IsSemilocallyNearlyIsolatedCalmAt`,
  `Papers.«arxiv-2405.20737».nearlyIsolatedNotIsolatedMap`,
  `Papers.«arxiv-2405.20737».isLocallyNearlyIsolatedCalmAt_nearlyIsolatedNotIsolatedMap`,
  `Papers.«arxiv-2405.20737».not_isIsolatedCalmAt_nearlyIsolatedNotIsolatedMap`.
- `Papers.«arxiv-2405.20737».SatisfiesLocalInfimumCondition`,
  `Papers.«arxiv-2405.20737».SatisfiesMarginalLowerQualification`.
- `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_subset_iInter_upperFrechetSubdiff`,
  `Papers.«arxiv-2405.20737».add_regularCoderivative_subset_frechetSubdiff_marginalFun`,
  `Papers.«arxiv-2405.20737».iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun`.
- `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_subset_regularCoderivative_zero`,
  `Papers.«arxiv-2405.20737».add_regularCoderivative_subset_frechetSingularSubdiff_marginalFun`,
  `iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_eq_regularCoderivative_zero`.
- `Papers.«arxiv-2405.20737».example35Phi`, `Papers.«arxiv-2405.20737».example35G`,
  `Papers.«arxiv-2405.20737».example35_marginalFun_apply`,
  `Papers.«arxiv-2405.20737».regularCoderivative_example35G_zero`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_example35_zero`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_example35_zero`.

## Source correspondence

Read against `main.tex` (`arXiv:2405.20737v2`, Section 3):

- Definition 3.1 (`\label{upper-lip}`): `HasUpperLipschitzSelectionOnAt`,
  `HasUpperLipschitzSelectionAt`.
- Definition 3.2 (`\label{df1102024_1}`) and separation witness:
  `IsLocallyNearlyIsolatedCalmAtWith`, `IsLocallyNearlyIsolatedCalmAt`,
  `IsSemilocallyNearlyIsolatedCalmAtWith`, `IsSemilocallyNearlyIsolatedCalmAt`,
  `IsSemilocallyNearlyIsolatedCalmAt.isLocallyNearlyIsolatedCalmAt`,
  `IsIsolatedCalmAt.isLocallyNearlyIsolatedCalmAt`, `nearlyIsolatedNotIsolatedMap`,
  `isSemilocallyNearlyIsolatedCalmAtWith_nearlyIsolatedNotIsolatedMap`,
  `isLocallyNearlyIsolatedCalmAt_nearlyIsolatedNotIsolatedMap`,
  `not_isIsolatedCalmAt_nearlyIsolatedNotIsolatedMap`.
- Condition `(3.4)` (`\label{H}`) and qualification disjunction:
  `SatisfiesLocalInfimumCondition`, `SatisfiesMarginalLowerQualification`.
- Theorem 3.3 (`\label{thm1}`, `\label{1722023_3}`, `\label{1722023_4}`):
  `frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff`,
  `frechetSubdiff_marginalFun_subset_of_pair_mem_upperFrechetSubdiff`,
  `frechetSubdiff_marginalFun_subset_iInter_upperFrechetSubdiff`,
  `mem_frechetSubdiff_marginalFun_of_mem_frechetSubdiff`,
  `add_regularCoderivative_subset_frechetSubdiff_marginalFun`,
  `iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun`,
  `iUnion_frechetSubdiff_subset_marginalFun_of_semilocallyCalm`,
  `iUnion_frechetSubdiff_subset_marginalFun_of_locallyCalm`,
  `iUnion_frechetSubdiff_subset_marginalFun_of_selection`.
- Theorem 3.4 (`\label{thm192024}`, `\label{192024_3}`, `\label{192024_4}`):
  `frechetSingularSubdiff_marginalFun_subset_regularCoderivative_zero`,
  `mem_frechetSingularSubdiff_marginalFun_of_mem_frechetSingularSubdiff`,
  `add_regularCoderivative_subset_frechetSingularSubdiff_marginalFun`,
  `iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun`,
  `iUnion_frechetSingularSubdiff_subset_marginalFun_of_semilocallyCalm`,
  `iUnion_frechetSingularSubdiff_subset_marginalFun_of_locallyCalm`,
  `iUnion_frechetSingularSubdiff_subset_marginalFun_of_selection`,
  `frechetSingularSubdiff_marginalFun_eq_regularCoderivative_zero`.
- Example 3.5 (`main.tex` lines 676–710): `example35Phi`, `example35G`,
  `example35_marginalFun_apply`, `zero_mem_solutionMap_example35`,
  `isSemilocallyNearlyIsolatedCalmAtWith_example35G`,
  `isLocallyNearlyIsolatedCalmAtWith_example35G`,
  `not_isLocallyNearlyIsolatedCalmAtWith_example35G_of_lt_one`,
  `isLocallyNearlyIsolatedCalmAt_example35G`, `isSemilocallyNearlyIsolatedCalmAt_example35G`,
  `regularCoderivative_example35G_zero`, `frechetSubdiff_example35Phi_zero`,
  `frechetSingularSubdiff_example35Phi_zero`, `upperFrechetSubdiff_example35Phi_zero`,
  `iUnion_frechetSubdiff_example35_zero`,
  `lowerEstimate_frechetSubdiff_marginalFun_example35_zero`,
  `frechetSubdiff_marginalFun_example35_zero`,
  `frechetSingularSubdiff_marginalFun_example35_zero_eq_coderivative`,
  `frechetSingularSubdiff_marginalFun_example35_zero`.

## Formalization notes

- **Example 3.5 (`main.tex` lines 676–710, specifically line 690)**: In `arXiv:2405.20737v2`,
  Example 3.5 states that $G(x) = \{x\}$ for $x > 0$, $(-\infty, 0]$ for $x = 0$, and $\emptyset$
  for $x < 0$ is locally nearly-isolated calm at $(0, 0)$ "for every $L > 0$". Because
  $y = u \in G(u) \cap \mathbb{B}(0, \gamma)$ for $0 < u < \gamma$ has $|y - 0| = |u - 0|$, the
  modulus bound $|y| \le L |u|$ holds iff $L \ge 1$
  (`isLocallyNearlyIsolatedCalmAtWith_example35G_iff`, with counterexample
  `not_isLocallyNearlyIsolatedCalmAtWith_example35G_of_lt_one` for $L < 1$). Since
  `IsLocallyNearlyIsolatedCalmAt` and `IsSemilocallyNearlyIsolatedCalmAt` quantify existentially
  over $L > 0$, both properties hold at $(0, 0)$ (e.g. with $L = 1$), leaving all subdifferential
  conclusions of Example 3.5 unaffected.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_2405_20737

/-! ### Private Helpers -/

private lemma clm_apply_eq_zero_of_norm_eq_zero {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (ξ : X →L[ℝ] ℝ) {v : X} (hv : ‖v‖ = 0) : ξ v = 0 :=
  norm_le_zero_iff.1 (by simpa [hv] using ξ.le_opNorm v)

private lemma clm_prod_eta {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (ζ : (X × Y) →L[ℝ] ℝ) :
    (ζ.comp (.inl ℝ X Y)).comp (.fst ℝ X Y) + (ζ.comp (.inr ℝ X Y)).comp (.snd ℝ X Y) = ζ := by
  ext <;> simp [Prod.mk_zero_zero]

private lemma clm_prod_apply {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (ζ : (X × Y) →L[ℝ] ℝ) (p : X × Y) :
    ζ p = ζ.comp (.inl ℝ X Y) p.1 + ζ.comp (.inr ℝ X Y) p.2 :=
  (DFunLike.congr_fun (clm_prod_eta ζ) p).symm

private lemma clm_pair_comp_inl {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (xStar : X →L[ℝ] ℝ) (yStar : Y →L[ℝ] ℝ) :
    (xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y)).comp (.inl ℝ X Y) = xStar := by
  ext; simp

private lemma clm_pair_comp_inr {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (xStar : X →L[ℝ] ℝ) (yStar : Y →L[ℝ] ℝ) :
    (xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y)).comp (.inr ℝ X Y) = yStar := by
  ext; simp

private lemma mem_singleton_add_iff {E : Type*} [AddCommGroup E] {a u : E} {S : Set E} :
    u ∈ ({a} : Set E) + S ↔ u - a ∈ S := by
  rw [Set.singleton_add, Set.mem_image]
  exact ⟨fun ⟨w, hw, hwu⟩ ↦ by subst hwu; simpa [add_sub_cancel_left] using hw,
    fun h ↦ ⟨u - a, h, add_sub_cancel a u⟩⟩

private lemma prod_norm_sub_le_of_calm {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {u xBar : X} {v yBar : Y} {L M : ℝ}
    (h1 : 1 ≤ M) (hLM : L ≤ M) (hv : ‖v - yBar‖ ≤ L * ‖u - xBar‖) :
    ‖(u, v) - (xBar, yBar)‖ ≤ M * ‖u - xBar‖ := by
  rw [Prod.norm_def]
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) h1)
    (hv.trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _)))

private lemma combined_regular_lower_bound {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) {xStar wStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈
      VariationalAnalysis.frechetSubdiff φ (xBar, yBar))
    (hw : wStar ∈ VariationalAnalysis.regularCoderivative G xBar yBar yStar)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ δ₂ > (0 : ℝ), ∀ (u : X) (v : Y), v ∈ G u → ‖(u, v) - (xBar, yBar)‖ < δ₂ →
      (((marginalFun φ G xBar).toReal + (xStar + wStar) (u - xBar) -
          2 * ε' * ‖(u, v) - (xBar, yBar)‖ : ℝ) : EReal) ≤ φ (u, v) := by
  have hφ_eq := apply_eq_marginalFun_of_mem_solutionMap hyBar
  obtain ⟨_, _, hφ_ball⟩ := VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hφ
  obtain ⟨δ₁, hδ₁, hδ₁_ineq⟩ := hφ_ball ε' hε'
  rw [VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hw
  obtain ⟨δ₂', hδ₂', hδ₂'_ineq⟩ := hw.2 ε' hε'
  refine ⟨min δ₁ δ₂', lt_min hδ₁ hδ₂', fun u v hv hnorm ↦ ?_⟩
  have h₁ := hδ₁_ineq (u, v) (hnorm.trans_le (min_le_left _ _))
  have h₂ := hδ₂'_ineq (u, v) (SetValuedMap.mem_graph_iff.2 hv) (hnorm.trans_le (min_le_right _ _))
  change wStar (u - xBar) - yStar (v - yBar) ≤ ε' * ‖(u, v) - (xBar, yBar)‖ at h₂
  have htr : (φ (xBar, yBar)).toReal = (marginalFun φ G xBar).toReal := congrArg EReal.toReal hφ_eq
  have hlin : (marginalFun φ G xBar).toReal + (xStar + wStar) (u - xBar) -
      2 * ε' * ‖(u, v) - (xBar, yBar)‖ ≤
        (φ (xBar, yBar)).toReal +
          (xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y)) ((u, v) - (xBar, yBar)) -
          ε' * ‖(u, v) - (xBar, yBar)‖ := by
    change (marginalFun φ G xBar).toReal + (xStar (u - xBar) + wStar (u - xBar)) -
        2 * ε' * ‖(u, v) - (xBar, yBar)‖ ≤
      (φ (xBar, yBar)).toReal + (xStar (u - xBar) + yStar (v - yBar)) -
        ε' * ‖(u, v) - (xBar, yBar)‖
    linarith
  exact (EReal.coe_le_coe_iff.2 hlin).trans h₁

private lemma regular_bound_of_calm_point {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    {φ : X × Y → EReal} {G : X → Set Y} {xBar u : X} {yBar v : Y} {uStar : X →L[ℝ] ℝ}
    {ε L δ₂ : ℝ} (hε : 0 < ε) (hcomb : ∀ (w : Y), w ∈ G u → ‖(u, w) - (xBar, yBar)‖ < δ₂ →
      (((marginalFun φ G xBar).toReal + uStar (u - xBar) -
          2 * (ε / (2 * max 1 L)) * ‖(u, w) - (xBar, yBar)‖ : ℝ) : EReal) ≤ φ (u, w))
    (hvG : v ∈ G u) (hv_calm : ‖v - yBar‖ ≤ L * ‖u - xBar‖)
    (huM : ‖u - xBar‖ < δ₂ / max 1 L) :
    (((marginalFun φ G xBar).toReal + uStar (u - xBar) - ε * ‖u - xBar‖ : ℝ) : EReal) ≤
      φ (u, v) := by
  let M : ℝ := max 1 L
  have hM1 : 1 ≤ M := le_max_left 1 L
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hprod : ‖(u, v) - (xBar, yBar)‖ ≤ M * ‖u - xBar‖ :=
    prod_norm_sub_le_of_calm hM1 (le_max_right 1 L) hv_calm
  have hlt : ‖(u, v) - (xBar, yBar)‖ < δ₂ :=
    hprod.trans_lt ((mul_lt_mul_of_pos_left huM hM_pos).trans_eq (mul_div_cancel₀ _ hM_pos.ne'))
  have herr : 2 * (ε / (2 * M)) * ‖(u, v) - (xBar, yBar)‖ ≤ ε * ‖u - xBar‖ :=
    (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
  exact (EReal.coe_le_coe_iff.2 (by linarith)).trans (hcomb v hvG hlt)

private lemma combined_singular_lower_bound {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) {xStar wStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈
      frechetSingularSubdiff φ (xBar, yBar))
    (hw : wStar ∈ VariationalAnalysis.regularCoderivative G xBar yBar yStar)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ δ₂ > (0 : ℝ), ∀ (u : X) (v : Y) (α : ℝ), v ∈ G u → φ (u, v) ≤ (α : EReal) →
      ‖(u, v) - (xBar, yBar)‖ + |α - (marginalFun φ G xBar).toReal| < δ₂ →
        (xStar + wStar) (u - xBar) ≤
          2 * ε' * (‖(u, v) - (xBar, yBar)‖ + |α - (marginalFun φ G xBar).toReal|) := by
  have hφ_eq := apply_eq_marginalFun_of_mem_solutionMap hyBar
  obtain ⟨_, _, hφ_ball⟩ := mem_frechetSingularSubdiff_iff_exists_pos_add_norm.1 hφ
  obtain ⟨δ₁, hδ₁, hδ₁_ineq⟩ := hφ_ball ε' hε'
  rw [VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hw
  obtain ⟨δ₂', hδ₂', hδ₂'_ineq⟩ := hw.2 ε' hε'
  refine ⟨min δ₁ δ₂', lt_min hδ₁ hδ₂', fun u v α hv hφα hsum ↦ ?_⟩
  have htr : (φ (xBar, yBar)).toReal = (marginalFun φ G xBar).toReal := congrArg EReal.toReal hφ_eq
  have hsum₁ : ‖(u, v) - (xBar, yBar)‖ + |α - (φ (xBar, yBar)).toReal| < δ₁ := by
    rw [htr]; exact hsum.trans_le (min_le_left _ _)
  have hnorm₂ : ‖(u, v) - (xBar, yBar)‖ < δ₂' :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hsum.trans_le (min_le_right _ _))
  have h₁ := hδ₁_ineq (u, v) α hφα hsum₁
  have h₂ := hδ₂'_ineq (u, v) (SetValuedMap.mem_graph_iff.2 hv) hnorm₂
  change xStar (u - xBar) + yStar (v - yBar) ≤
    ε' * (‖(u, v) - (xBar, yBar)‖ + |α - (φ (xBar, yBar)).toReal|) at h₁
  change wStar (u - xBar) - yStar (v - yBar) ≤ ε' * ‖(u, v) - (xBar, yBar)‖ at h₂
  rw [htr] at h₁
  change xStar (u - xBar) + wStar (u - xBar) ≤ _
  linarith [abs_nonneg (α - (marginalFun φ G xBar).toReal),
    mul_nonneg hε'.le (abs_nonneg (α - (marginalFun φ G xBar).toReal))]

private lemma singular_step_of_approx_inf {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] {φ : X × Y → EReal} {G : X → Set Y}
    {xBar u : X} {yBar : Y} {uStar : X →L[ℝ] ℝ} {ε L δ₂ β : ℝ}
    (hε : 0 < ε) (hδ₂ : 0 < δ₂)
    (hcomb : ∀ (v : Y) (α : ℝ), v ∈ G u → φ (u, v) ≤ (α : EReal) →
      ‖(u, v) - (xBar, yBar)‖ + |α - (marginalFun φ G xBar).toReal| < δ₂ →
        uStar (u - xBar) ≤
          2 * (ε / (2 * max 1 L)) *
            (‖(u, v) - (xBar, yBar)‖ + |α - (marginalFun φ G xBar).toReal|))
    (hsum : ‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal| < δ₂ / (2 * max 1 L))
    (hex : ∀ α : ℝ, β < α → ∃ v ∈ G u, φ (u, v) ≤ (α : EReal) ∧ ‖v - yBar‖ ≤ L * ‖u - xBar‖) :
    uStar (u - xBar) ≤ ε * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) := by
  let M : ℝ := max 1 L
  have hM1 : 1 ≤ M := le_max_left 1 L
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let ε' : ℝ := ε / (2 * M)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let γ' : ℝ := min (δ₂ / 2) (η / (2 * ε' + 1))
  have hγ'_pos : 0 < γ' := lt_min (half_pos hδ₂) (div_pos hη (by positivity))
  obtain ⟨v, hvG, hφα, hv_calm⟩ := hex (β + γ') (by linarith)
  have hprod : ‖(u, v) - (xBar, yBar)‖ ≤ M * ‖u - xBar‖ :=
    prod_norm_sub_le_of_calm hM1 (le_max_right 1 L) hv_calm
  have habs : |(β + γ') - (marginalFun φ G xBar).toReal| ≤
      |β - (marginalFun φ G xBar).toReal| + γ' := by
    rw [show (β + γ') - (marginalFun φ G xBar).toReal =
      (β - (marginalFun φ G xBar).toReal) + γ' by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hγ'_pos])
  have htot_le : ‖(u, v) - (xBar, yBar)‖ + |(β + γ') - (marginalFun φ G xBar).toReal| ≤
      M * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) + γ' := by
    nlinarith [abs_nonneg (β - (marginalFun φ G xBar).toReal)]
  have hM_sum : M * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) < δ₂ / 2 :=
    (mul_lt_mul_of_pos_left hsum hM_pos).trans_eq (by dsimp [M]; field_simp [hM_pos.ne'])
  have htot_lt : ‖(u, v) - (xBar, yBar)‖ + |(β + γ') - (marginalFun φ G xBar).toReal| < δ₂ :=
    htot_le.trans_lt (by linarith [min_le_left (δ₂ / 2) (η / (2 * ε' + 1))])
  have hstep' : uStar (u - xBar) ≤
      ε * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) + 2 * ε' * γ' := calc
    uStar (u - xBar)
      ≤ 2 * ε' * (M * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) + γ') :=
        (hcomb v (β + γ') hvG hφα htot_lt).trans (mul_le_mul_of_nonneg_left htot_le (by positivity))
    _ = (2 * ε' * M) * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) + 2 * ε' * γ' := by ring
    _ = ε * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) + 2 * ε' * γ' := by
        congr 1; dsimp [ε']; field_simp [hM_pos.ne']
  have hγη : 2 * ε' * γ' ≤ η :=
    (by nlinarith [min_le_right (δ₂ / 2) (η / (2 * ε' + 1))] :
      2 * ε' * γ' ≤ (2 * ε' + 1) * (η / (2 * ε' + 1))).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  linarith

private lemma clm_real_apply (ξ : ℝ →L[ℝ] ℝ) (t : ℝ) : ξ t = t * ξ 1 := by
  simpa [smul_eq_mul] using ξ.map_smul t (1 : ℝ)

private lemma clm_prod_real_apply (ζ : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
    ζ (x, y) = x * ζ (1, 0) + y * ζ (0, 1) := by
  have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma prod_real_norm_sub_zero (x y : ℝ) :
    ‖(x, y) - ((0 : ℝ), (0 : ℝ))‖ = max |x| |y| := by
  rw [Prod.norm_def]; simp [Real.norm_eq_abs]

/-! ### Section 1: Upper Lipschitzian Selections -/

section UpperLipschitzSelections

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- A set-valued mapping $F : X \to \mathcal{P}(Y)$ restricted to $D \subseteq X$ admits an upper
Lipschitzian (calm) selection at $(\bar{x}, \bar{y}) \in \mathrm{gph}\, F$ if $\bar{x} \in D$,
$\bar{y} \in F(\bar{x})$, and there exists $h : X \to Y$ calm on $D$ at $\bar{x}$ with
$h(\bar{x}) = \bar{y}$ and $h(x) \in F(x)$ for all $x \in \mathbb{B}(\bar{x}, r) \cap D$ on some
open ball around $\bar{x}$. -/
def HasUpperLipschitzSelectionOnAt (F : X → Set Y) (D : Set X) (xBar : X) (yBar : Y) : Prop :=
  xBar ∈ D ∧ yBar ∈ F xBar ∧ ∃ h : X → Y,
    IsCalmOnAt h D xBar ∧ h xBar = yBar ∧ ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xBar r ∩ D, h x ∈ F x

theorem hasUpperLipschitzSelectionOnAt_def (F : X → Set Y) (D : Set X) (xBar : X) (yBar : Y) :
    HasUpperLipschitzSelectionOnAt F D xBar yBar = (xBar ∈ D ∧ yBar ∈ F xBar ∧ ∃ h : X → Y,
      IsCalmOnAt h D xBar ∧ h xBar = yBar ∧
        ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xBar r ∩ D, h x ∈ F x) := rfl

@[simp, grind =]
theorem hasUpperLipschitzSelectionOnAt_iff {F : X → Set Y} {D : Set X} {xBar : X} {yBar : Y} :
    HasUpperLipschitzSelectionOnAt F D xBar yBar ↔ xBar ∈ D ∧ yBar ∈ F xBar ∧ ∃ h : X → Y,
      IsCalmOnAt h D xBar ∧ h xBar = yBar ∧
        ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xBar r ∩ D, h x ∈ F x := Iff.rfl

/-- An upper Lipschitzian selection of $F : X \to \mathcal{P}(Y)$ on its effective domain
$\mathrm{dom}\, F$ at $(\bar{x}, \bar{y})$. -/
def HasUpperLipschitzSelectionAt (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  HasUpperLipschitzSelectionOnAt F (SetValuedMap.dom F) xBar yBar

theorem hasUpperLipschitzSelectionAt_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    HasUpperLipschitzSelectionAt F xBar yBar =
      HasUpperLipschitzSelectionOnAt F (SetValuedMap.dom F) xBar yBar := rfl

@[simp, grind =]
theorem hasUpperLipschitzSelectionAt_iff {F : X → Set Y} {xBar : X} {yBar : Y} :
    HasUpperLipschitzSelectionAt F xBar yBar ↔
      HasUpperLipschitzSelectionOnAt F (SetValuedMap.dom F) xBar yBar := Iff.rfl

end UpperLipschitzSelections

/-! ### Section 2: Nearly-Isolated Calmness and Separation Witness -/

section NearlyIsolatedCalmness

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Local nearly-isolated calmness of $F : X \to \mathcal{P}(Y)$ at $(\bar{x}, \bar{y})$ with
modulus $L > 0$: $(\bar{x}, \bar{y}) \in \mathrm{gph}\, F$ and there exists $\gamma > 0$ such that
$\|y - \bar{y}\| \le L \|u - \bar{x}\|$ for all $u \in \mathbb{B}(\bar{x}, \gamma) \setminus
\{\bar{x}\}$ and $y \in F(u) \cap \mathbb{B}(\bar{y}, \gamma)$. -/
def IsLocallyNearlyIsolatedCalmAtWith (F : X → Set Y) (xBar : X) (yBar : Y) (L : ℝ) : Prop :=
  yBar ∈ F xBar ∧ 0 < L ∧ ∃ γ > (0 : ℝ),
    ∀ u ∈ Metric.ball xBar γ, u ≠ xBar → ∀ y ∈ F u ∩ Metric.ball yBar γ, ‖y - yBar‖ ≤ L * ‖u - xBar‖

theorem isLocallyNearlyIsolatedCalmAtWith_def (F : X → Set Y) (xBar : X) (yBar : Y) (L : ℝ) :
    IsLocallyNearlyIsolatedCalmAtWith F xBar yBar L = (yBar ∈ F xBar ∧ 0 < L ∧ ∃ γ > (0 : ℝ),
      ∀ u ∈ Metric.ball xBar γ, u ≠ xBar →
        ∀ y ∈ F u ∩ Metric.ball yBar γ, ‖y - yBar‖ ≤ L * ‖u - xBar‖) := rfl

@[simp, grind =]
theorem isLocallyNearlyIsolatedCalmAtWith_iff {F : X → Set Y} {xBar : X} {yBar : Y} {L : ℝ} :
    IsLocallyNearlyIsolatedCalmAtWith F xBar yBar L ↔ yBar ∈ F xBar ∧ 0 < L ∧ ∃ γ > (0 : ℝ),
      ∀ u ∈ Metric.ball xBar γ, u ≠ xBar →
        ∀ y ∈ F u ∩ Metric.ball yBar γ, ‖y - yBar‖ ≤ L * ‖u - xBar‖ := Iff.rfl

/-- Local nearly-isolated calmness of $F : X \to \mathcal{P}(Y)$ at $(\bar{x}, \bar{y})$ for some
positive modulus $L > 0$. -/
def IsLocallyNearlyIsolatedCalmAt (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  ∃ L > (0 : ℝ), IsLocallyNearlyIsolatedCalmAtWith F xBar yBar L

theorem isLocallyNearlyIsolatedCalmAt_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsLocallyNearlyIsolatedCalmAt F xBar yBar =
      ∃ L > (0 : ℝ), IsLocallyNearlyIsolatedCalmAtWith F xBar yBar L := rfl

@[simp, grind =]
theorem isLocallyNearlyIsolatedCalmAt_iff {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsLocallyNearlyIsolatedCalmAt F xBar yBar ↔
      ∃ L > (0 : ℝ), IsLocallyNearlyIsolatedCalmAtWith F xBar yBar L := Iff.rfl

/-- Semilocal nearly-isolated calmness of $F : X \to \mathcal{P}(Y)$ at $(\bar{x}, \bar{y})$ with
modulus $L > 0$: $(\bar{x}, \bar{y}) \in \mathrm{gph}\, F$ and there exists $\gamma > 0$ such that
$\|y - \bar{y}\| \le L \|u - \bar{x}\|$ for all $u \in \mathbb{B}(\bar{x}, \gamma) \setminus
\{\bar{x}\}$ and all $y \in F(u)$. -/
def IsSemilocallyNearlyIsolatedCalmAtWith (F : X → Set Y) (xBar : X) (yBar : Y) (L : ℝ) : Prop :=
  yBar ∈ F xBar ∧ 0 < L ∧ ∃ γ > (0 : ℝ),
    ∀ u ∈ Metric.ball xBar γ, u ≠ xBar → ∀ y ∈ F u, ‖y - yBar‖ ≤ L * ‖u - xBar‖

theorem isSemilocallyNearlyIsolatedCalmAtWith_def (F : X → Set Y) (xBar : X) (yBar : Y) (L : ℝ) :
    IsSemilocallyNearlyIsolatedCalmAtWith F xBar yBar L = (yBar ∈ F xBar ∧ 0 < L ∧ ∃ γ > (0 : ℝ),
      ∀ u ∈ Metric.ball xBar γ, u ≠ xBar → ∀ y ∈ F u, ‖y - yBar‖ ≤ L * ‖u - xBar‖) := rfl

@[simp, grind =]
theorem isSemilocallyNearlyIsolatedCalmAtWith_iff {F : X → Set Y} {xBar : X} {yBar : Y} {L : ℝ} :
    IsSemilocallyNearlyIsolatedCalmAtWith F xBar yBar L ↔ yBar ∈ F xBar ∧ 0 < L ∧ ∃ γ > (0 : ℝ),
      ∀ u ∈ Metric.ball xBar γ, u ≠ xBar → ∀ y ∈ F u, ‖y - yBar‖ ≤ L * ‖u - xBar‖ := Iff.rfl

/-- Semilocal nearly-isolated calmness of $F : X \to \mathcal{P}(Y)$ at $(\bar{x}, \bar{y})$ for
some positive modulus $L > 0$. -/
def IsSemilocallyNearlyIsolatedCalmAt (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  ∃ L > (0 : ℝ), IsSemilocallyNearlyIsolatedCalmAtWith F xBar yBar L

theorem isSemilocallyNearlyIsolatedCalmAt_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsSemilocallyNearlyIsolatedCalmAt F xBar yBar =
      ∃ L > (0 : ℝ), IsSemilocallyNearlyIsolatedCalmAtWith F xBar yBar L := rfl

@[simp, grind =]
theorem isSemilocallyNearlyIsolatedCalmAt_iff {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsSemilocallyNearlyIsolatedCalmAt F xBar yBar ↔
      ∃ L > (0 : ℝ), IsSemilocallyNearlyIsolatedCalmAtWith F xBar yBar L := Iff.rfl

/-- Semilocal nearly-isolated calmness with modulus $L$ implies local nearly-isolated calmness with
the same modulus $L$. -/
theorem IsSemilocallyNearlyIsolatedCalmAtWith.isLocallyNearlyIsolatedCalmAtWith {F : X → Set Y}
    {xBar : X} {yBar : Y} {L : ℝ} (h : IsSemilocallyNearlyIsolatedCalmAtWith F xBar yBar L) :
    IsLocallyNearlyIsolatedCalmAtWith F xBar yBar L := by
  rcases isSemilocallyNearlyIsolatedCalmAtWith_iff.1 h with ⟨hy, hL, γ, hγ, hbd⟩
  exact ⟨hy, hL, γ, hγ, fun u hu hne y hyu ↦ hbd u hu hne y hyu.1⟩

/-- Semilocal nearly-isolated calmness implies local nearly-isolated calmness. -/
theorem IsSemilocallyNearlyIsolatedCalmAt.isLocallyNearlyIsolatedCalmAt {F : X → Set Y}
    {xBar : X} {yBar : Y} (h : IsSemilocallyNearlyIsolatedCalmAt F xBar yBar) :
    IsLocallyNearlyIsolatedCalmAt F xBar yBar := by
  rcases isSemilocallyNearlyIsolatedCalmAt_iff.1 h with ⟨L, hL, hSL⟩
  exact ⟨L, hL, hSL.isLocallyNearlyIsolatedCalmAtWith⟩

/-- Classical isolated calmness implies local nearly-isolated calmness. -/
theorem IsIsolatedCalmAt.isLocallyNearlyIsolatedCalmAt {F : X → Set Y} {xBar : X} {yBar : Y}
    (h : IsIsolatedCalmAt F xBar yBar) : IsLocallyNearlyIsolatedCalmAt F xBar yBar := by
  rcases isIsolatedCalmAt_iff.1 h with ⟨L, _, hIso⟩
  rcases isIsolatedCalmAtWith_iff.1 hIso with ⟨hy, _, γ, hγ, hbd⟩
  have hmax : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  refine ⟨max L 1, hmax, hy, hmax, γ, hγ, fun u hu _ y hyu ↦ ?_⟩
  exact (hbd u hu y hyu).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))

/-- Benchmark set-valued mapping $F : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ defined by
$F(0) := \mathbb{R}$ and $F(x) := \emptyset$ for $x \ne 0$, which is semilocally and locally
nearly-isolated calm at $(0, 0)$ for every modulus $L > 0$ without being isolated calm at
$(0, 0)$. -/
noncomputable def nearlyIsolatedNotIsolatedMap (x : ℝ) : Set ℝ :=
  if x = 0 then Set.univ else ∅

theorem nearlyIsolatedNotIsolatedMap_def (x : ℝ) :
    nearlyIsolatedNotIsolatedMap x = if x = 0 then Set.univ else ∅ := rfl

@[simp]
theorem nearlyIsolatedNotIsolatedMap_zero : nearlyIsolatedNotIsolatedMap 0 = Set.univ := by
  simp [nearlyIsolatedNotIsolatedMap_def]

theorem nearlyIsolatedNotIsolatedMap_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlyIsolatedNotIsolatedMap x = ∅ := by
  simp [nearlyIsolatedNotIsolatedMap_def, hx]

/-- `nearlyIsolatedNotIsolatedMap` is semilocally nearly-isolated calm at $(0, 0)$ with every
positive modulus $L > 0$. -/
theorem isSemilocallyNearlyIsolatedCalmAtWith_nearlyIsolatedNotIsolatedMap {L : ℝ} (hL : 0 < L) :
    IsSemilocallyNearlyIsolatedCalmAtWith nearlyIsolatedNotIsolatedMap 0 0 L := by
  refine ⟨by simp, hL, 1, zero_lt_one, fun u _ hne y hy ↦ ?_⟩
  rw [nearlyIsolatedNotIsolatedMap_of_ne_zero hne] at hy
  exact False.elim hy

/-- `nearlyIsolatedNotIsolatedMap` is locally nearly-isolated calm at $(0, 0)$ with every positive
modulus $L > 0$. -/
theorem isLocallyNearlyIsolatedCalmAtWith_nearlyIsolatedNotIsolatedMap {L : ℝ} (hL : 0 < L) :
    IsLocallyNearlyIsolatedCalmAtWith nearlyIsolatedNotIsolatedMap 0 0 L :=
  (isSemilocallyNearlyIsolatedCalmAtWith_nearlyIsolatedNotIsolatedMap
    hL).isLocallyNearlyIsolatedCalmAtWith

/-- `nearlyIsolatedNotIsolatedMap` is semilocally nearly-isolated calm at $(0, 0)$. -/
theorem isSemilocallyNearlyIsolatedCalmAt_nearlyIsolatedNotIsolatedMap :
    IsSemilocallyNearlyIsolatedCalmAt nearlyIsolatedNotIsolatedMap 0 0 :=
  ⟨1, zero_lt_one, isSemilocallyNearlyIsolatedCalmAtWith_nearlyIsolatedNotIsolatedMap zero_lt_one⟩

/-- `nearlyIsolatedNotIsolatedMap` is locally nearly-isolated calm at $(0, 0)$. -/
theorem isLocallyNearlyIsolatedCalmAt_nearlyIsolatedNotIsolatedMap :
    IsLocallyNearlyIsolatedCalmAt nearlyIsolatedNotIsolatedMap 0 0 :=
  isSemilocallyNearlyIsolatedCalmAt_nearlyIsolatedNotIsolatedMap.isLocallyNearlyIsolatedCalmAt

/-- `nearlyIsolatedNotIsolatedMap` fails to be isolated calm at $(0, 0)$ because its fiber at $0$
is all of $\mathbb{R}$. -/
theorem not_isIsolatedCalmAt_nearlyIsolatedNotIsolatedMap :
    ¬ IsIsolatedCalmAt nearlyIsolatedNotIsolatedMap 0 0 := by
  intro h
  rcases isIsolatedCalmAt_iff.1 h with ⟨L, _, hIso⟩
  rcases isIsolatedCalmAtWith_iff.1 hIso with ⟨_, _, γ, hγ, hbd⟩
  have hy : γ / 2 ∈ nearlyIsolatedNotIsolatedMap 0 ∩ Metric.ball (0 : ℝ) γ := by
    refine ⟨by simp, Metric.mem_ball.2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hγ)]
    exact half_lt_self hγ
  have hineq := hbd 0 (Metric.mem_ball_self hγ) (γ / 2) hy
  rw [sub_zero, sub_self, norm_zero, mul_zero, Real.norm_eq_abs,
    abs_of_pos (half_pos hγ)] at hineq
  linarith

end NearlyIsolatedCalmness

/-! ### Section 3: Local Infimum Condition and Lower-Estimate Qualification -/

section LowerEstimateQualification

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Local infimum condition around $(\bar{x}, \bar{y})$: for every $\varepsilon > 0$ there exists
$\gamma > 0$ such that the marginal value $\mu(x) = \inf_{y \in G(x)} \varphi(x, y)$ coincides with
the localized infimum $\inf_{y \in G(x) \cap \mathbb{B}(\bar{y}, \varepsilon)} \varphi(x, y)$ for
all $x \in \mathbb{B}(\bar{x}, \gamma)$. -/
def SatisfiesLocalInfimumCondition (φ : X × Y → EReal) (G : X → Set Y) (xBar : X) (yBar : Y) :
    Prop :=
  ∀ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ Metric.ball xBar γ,
    marginalFun φ G x = ⨅ y ∈ G x ∩ Metric.ball yBar ε, φ (x, y)

theorem satisfiesLocalInfimumCondition_def (φ : X × Y → EReal) (G : X → Set Y) (xBar : X)
    (yBar : Y) : SatisfiesLocalInfimumCondition φ G xBar yBar =
      (∀ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ Metric.ball xBar γ,
        marginalFun φ G x = ⨅ y ∈ G x ∩ Metric.ball yBar ε, φ (x, y)) := rfl

@[simp, grind =]
theorem satisfiesLocalInfimumCondition_iff {φ : X × Y → EReal} {G : X → Set Y} {xBar : X}
    {yBar : Y} : SatisfiesLocalInfimumCondition φ G xBar yBar ↔
      ∀ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ Metric.ball xBar γ,
        marginalFun φ G x = ⨅ y ∈ G x ∩ Metric.ball yBar ε, φ (x, y) := Iff.rfl

/-- Three-branch qualification condition for lower regular and singular regular subgradient
estimates of `marginalFun φ G` at $(\bar{x}, \bar{y})$: either (a) $G$ is semilocally
nearly-isolated calm at $(\bar{x}, \bar{y})$, (b) $G$ is locally nearly-isolated calm at
$(\bar{x}, \bar{y})$ and `SatisfiesLocalInfimumCondition φ G xBar yBar` holds, or (c)
`solutionMap φ G` admits an upper Lipschitzian selection on `SetValuedMap.dom G` at
$(\bar{x}, \bar{y})$. -/
def SatisfiesMarginalLowerQualification (φ : X × Y → EReal) (G : X → Set Y) (xBar : X)
    (yBar : Y) : Prop :=
  IsSemilocallyNearlyIsolatedCalmAt G xBar yBar ∨
    (IsLocallyNearlyIsolatedCalmAt G xBar yBar ∧
      SatisfiesLocalInfimumCondition φ G xBar yBar) ∨
    HasUpperLipschitzSelectionOnAt (solutionMap φ G) (SetValuedMap.dom G) xBar yBar

theorem satisfiesMarginalLowerQualification_def (φ : X × Y → EReal) (G : X → Set Y) (xBar : X)
    (yBar : Y) : SatisfiesMarginalLowerQualification φ G xBar yBar =
      (IsSemilocallyNearlyIsolatedCalmAt G xBar yBar ∨
        (IsLocallyNearlyIsolatedCalmAt G xBar yBar ∧
          SatisfiesLocalInfimumCondition φ G xBar yBar) ∨
        HasUpperLipschitzSelectionOnAt (solutionMap φ G) (SetValuedMap.dom G) xBar yBar) := rfl

@[simp, grind =]
theorem satisfiesMarginalLowerQualification_iff {φ : X × Y → EReal} {G : X → Set Y} {xBar : X}
    {yBar : Y} : SatisfiesMarginalLowerQualification φ G xBar yBar ↔
      IsSemilocallyNearlyIsolatedCalmAt G xBar yBar ∨
        (IsLocallyNearlyIsolatedCalmAt G xBar yBar ∧
          SatisfiesLocalInfimumCondition φ G xBar yBar) ∨
        HasUpperLipschitzSelectionOnAt (solutionMap φ G) (SetValuedMap.dom G) xBar yBar := Iff.rfl

/-- Semilocal nearly-isolated calmness of $G$ satisfies `SatisfiesMarginalLowerQualification`. -/
theorem IsSemilocallyNearlyIsolatedCalmAt.satisfiesMarginalLowerQualification
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (h : IsSemilocallyNearlyIsolatedCalmAt G xBar yBar) :
    SatisfiesMarginalLowerQualification φ G xBar yBar := Or.inl h

/-- Local nearly-isolated calmness of $G$ together with `SatisfiesLocalInfimumCondition` satisfies
`SatisfiesMarginalLowerQualification`. -/
theorem IsLocallyNearlyIsolatedCalmAt.satisfiesMarginalLowerQualification
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hG : IsLocallyNearlyIsolatedCalmAt G xBar yBar)
    (hinf : SatisfiesLocalInfimumCondition φ G xBar yBar) :
    SatisfiesMarginalLowerQualification φ G xBar yBar := Or.inr (Or.inl ⟨hG, hinf⟩)

/-- An upper Lipschitzian selection of `solutionMap φ G` on `SetValuedMap.dom G` satisfies
`SatisfiesMarginalLowerQualification`. -/
theorem HasUpperLipschitzSelectionOnAt.satisfiesMarginalLowerQualification
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (h : HasUpperLipschitzSelectionOnAt (solutionMap φ G) (SetValuedMap.dom G) xBar yBar) :
    SatisfiesMarginalLowerQualification φ G xBar yBar := Or.inr (Or.inr h)

end LowerEstimateQualification

/-! ### Section 4: Estimates for Regular Subgradients of Marginal Functions -/

section RegularSubgradientEstimates

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Upper regular subgradient estimate for marginal functions (elementwise form)**: if
$\bar{y} \in M(\bar{x})$ and $\zeta \in \widehat{\partial}^+ \varphi(\bar{x}, \bar{y})$, then every
regular subgradient of $\mu := \mathrm{marginalFun}\, \varphi\, G$ at $\bar{x}$ belongs to
$\zeta_X + \widehat{D}^* G(\bar{x}, \bar{y})(\zeta_Y)$, where $\zeta_X = \zeta \circ \mathrm{inl}$
and $\zeta_Y = \zeta \circ \mathrm{inr}$. -/
theorem frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) {ζ : (X × Y) →L[ℝ] ℝ}
    (hζ : ζ ∈ upperFrechetSubdiff φ (xBar, yBar)) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar ⊆
      {ζ.comp (.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative G xBar yBar (ζ.comp (.inr ℝ X Y)) := by
  intro uStar huStar
  rw [mem_singleton_add_iff, VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  obtain ⟨hyBarG, hφ_eq⟩ := mem_solutionMap_iff.1 hyBar
  obtain ⟨_, _, hμ_ball⟩ := VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 huStar
  obtain ⟨_, _, hφ_ball⟩ := mem_upperFrechetSubdiff_iff_exists_pos.1 hζ
  refine ⟨SetValuedMap.mem_graph_iff.2 hyBarG, fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, hδ₁_ineq⟩ := hμ_ball (ε / 2) hε2
  obtain ⟨δ₂, hδ₂, hδ₂_ineq⟩ := hφ_ball (ε / 2) hε2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hnorm ↦ ?_⟩
  have hfst : ‖p.1 - xBar‖ ≤ ‖p - (xBar, yBar)‖ := norm_fst_le (p - (xBar, yBar))
  have h₁ := hδ₁_ineq p.1 (hfst.trans_lt (hnorm.trans_le (min_le_left _ _)))
  have h₂ := hδ₂_ineq p (hnorm.trans_le (min_le_right _ _))
  have hmid : marginalFun φ G p.1 ≤ φ p := marginalFun_le_of_mem (SetValuedMap.mem_graph_iff.1 hp)
  have hreal := EReal.coe_le_coe_iff.1 ((h₁.trans hmid).trans h₂)
  have htr : (φ (xBar, yBar)).toReal = (marginalFun φ G xBar).toReal := congrArg EReal.toReal hφ_eq
  rw [htr, clm_prod_apply ζ (p - (xBar, yBar)), Prod.fst_sub, Prod.snd_sub] at hreal
  change (uStar (p.1 - xBar) - ζ.comp (.inl ℝ X Y) (p.1 - xBar)) -
      ζ.comp (.inr ℝ X Y) (p.2 - yBar) ≤ ε * ‖p - (xBar, yBar)‖
  linarith [mul_le_mul_of_nonneg_left hfst hε2.le]

/-- **Upper regular subgradient estimate for marginal functions (pair form)**: if
$\bar{y} \in M(\bar{x})$ and $(x^*, y^*) \in \widehat{\partial}^+ \varphi(\bar{x}, \bar{y})$, then
$\widehat{\partial} \mu(\bar{x}) \subseteq x^* + \widehat{D}^* G(\bar{x}, \bar{y})(y^*)$. -/
theorem frechetSubdiff_marginalFun_subset_of_pair_mem_upperFrechetSubdiff
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) {xStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈ upperFrechetSubdiff φ (xBar, yBar)) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar ⊆
      {xStar} + VariationalAnalysis.regularCoderivative G xBar yBar yStar := by
  have h := frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff hyBar hφ
  rwa [clm_pair_comp_inl, clm_pair_comp_inr] at h

/-- **Upper regular subgradient estimate for marginal functions (indexed intersection form)**: for
any $\bar{y} \in M(\bar{x})$,
$\widehat{\partial} \mu(\bar{x}) \subseteq \bigcap_{\zeta \in \widehat{\partial}^+ \varphi(\bar{x},
\bar{y})} (\zeta_X + \widehat{D}^* G(\bar{x}, \bar{y})(\zeta_Y))$ (which provides a nontrivial upper
bound whenever $\widehat{\partial}^+ \varphi(\bar{x}, \bar{y})$ is nonempty). -/
theorem frechetSubdiff_marginalFun_subset_iInter_upperFrechetSubdiff
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar ⊆
      ⋂ ζ ∈ upperFrechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y))) :=
  Set.subset_iInter₂ fun _ hζ ↦
    frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff hyBar hζ

/-- **Lower regular subgradient estimate for marginal functions (elementwise pair form)**: if
$\bar{y} \in M(\bar{x})$, `SatisfiesMarginalLowerQualification φ G xBar yBar` holds,
$(x^*, y^*) \in \widehat{\partial} \varphi(\bar{x}, \bar{y})$, and
$w^* \in \widehat{D}^* G(\bar{x}, \bar{y})(y^*)$, then
$x^* + w^* \in \widehat{\partial} \mu(\bar{x})$. -/
theorem mem_frechetSubdiff_marginalFun_of_mem_frechetSubdiff
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar)
    {xStar wStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈
      VariationalAnalysis.frechetSubdiff φ (xBar, yBar))
    (hw : wStar ∈ VariationalAnalysis.regularCoderivative G xBar yBar yStar) :
    xStar + wStar ∈ VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar := by
  have hφ_eq := apply_eq_marginalFun_of_mem_solutionMap hyBar
  obtain ⟨hφ_bot, hφ_top, _⟩ := VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hφ
  have hbot : marginalFun φ G xBar ≠ ⊥ := hφ_eq ▸ hφ_bot
  have htop : marginalFun φ G xBar ≠ ⊤ := hφ_eq ▸ hφ_top
  rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  rcases satisfiesMarginalLowerQualification_iff.1 hqual with hA | ⟨hB, hInf⟩ | hC
  · rcases isSemilocallyNearlyIsolatedCalmAt_iff.1 hA with ⟨L, _, hSL⟩
    rcases isSemilocallyNearlyIsolatedCalmAtWith_iff.1 hSL with ⟨_, _, γ, hγ, hcalm⟩
    have hM_pos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
    obtain ⟨δ₂, hδ₂, hcomb⟩ :=
      combined_regular_lower_bound hyBar hφ hw (div_pos hε (by positivity : 0 < 2 * max 1 L))
    refine ⟨min γ (δ₂ / max 1 L), lt_min hγ (div_pos hδ₂ hM_pos), fun u hu ↦ ?_⟩
    by_cases hux : u = xBar
    · subst hux; simp [EReal.coe_toReal htop hbot]
    · refine le_marginalFun_iff.2 fun v hv ↦ ?_
      have huγ : u ∈ Metric.ball xBar γ :=
        Metric.mem_ball.2 (by simpa [dist_eq_norm] using hu.trans_le (min_le_left _ _))
      exact regular_bound_of_calm_point hε (hcomb u) hv (hcalm u huγ hux v hv)
        (hu.trans_le (min_le_right _ _))
  · rcases isLocallyNearlyIsolatedCalmAt_iff.1 hB with ⟨L, _, hLC⟩
    rcases isLocallyNearlyIsolatedCalmAtWith_iff.1 hLC with ⟨_, _, γ₁, hγ₁, hcalm⟩
    have hM_pos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
    obtain ⟨δ₂, hδ₂, hcomb⟩ :=
      combined_regular_lower_bound hyBar hφ hw (div_pos hε (by positivity : 0 < 2 * max 1 L))
    let δ₃ : ℝ := min γ₁ (δ₂ / max 1 L)
    have hδ₃ : 0 < δ₃ := lt_min hγ₁ (div_pos hδ₂ hM_pos)
    obtain ⟨γ₂, hγ₂, hloc⟩ := satisfiesLocalInfimumCondition_iff.1 hInf δ₃ hδ₃
    refine ⟨min δ₃ γ₂, lt_min hδ₃ hγ₂, fun u hu ↦ ?_⟩
    by_cases hux : u = xBar
    · subst hux; simp [EReal.coe_toReal htop hbot]
    · have huγ₂ : u ∈ Metric.ball xBar γ₂ :=
        Metric.mem_ball.2 (by simpa [dist_eq_norm] using hu.trans_le (min_le_right _ _))
      rw [hloc u huγ₂]
      refine le_iInf₂_iff.2 fun v hv ↦ ?_
      have huδ₃ : ‖u - xBar‖ < δ₃ := hu.trans_le (min_le_left _ _)
      have huγ₁ : u ∈ Metric.ball xBar γ₁ :=
        Metric.mem_ball.2 (by simpa [dist_eq_norm] using huδ₃.trans_le (min_le_left _ _))
      have hvγ₁ : v ∈ G u ∩ Metric.ball yBar γ₁ :=
        ⟨hv.1, Metric.ball_subset_ball (min_le_left _ _) hv.2⟩
      exact regular_bound_of_calm_point hε (hcomb u) hv.1 (hcalm u huγ₁ hux v hvγ₁)
        (huδ₃.trans_le (min_le_right _ _))
  · rcases hasUpperLipschitzSelectionOnAt_iff.1 hC with ⟨_, _, h, hcalm_on, hh_eq, r₂, hr₂, hsel⟩
    rcases isCalmOnAt_iff.1 hcalm_on with ⟨ℓ, _, hcalm_with⟩
    rcases isCalmOnAtWith_iff.1 hcalm_with with ⟨_, _, r₁, hr₁, hbd⟩
    have hM_pos : 0 < max 1 ℓ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ℓ)
    obtain ⟨δ₂, hδ₂, hcomb⟩ :=
      combined_regular_lower_bound hyBar hφ hw (div_pos hε (by positivity : 0 < 2 * max 1 ℓ))
    refine ⟨min (min r₁ r₂) (δ₂ / max 1 ℓ), lt_min (lt_min hr₁ hr₂) (div_pos hδ₂ hM_pos),
      fun u hu ↦ ?_⟩
    by_cases hdom : u ∈ SetValuedMap.dom G
    · have hur : ‖u - xBar‖ < min r₁ r₂ := hu.trans_le (min_le_left _ _)
      have hur₁ : u ∈ Metric.ball xBar r₁ ∩ SetValuedMap.dom G :=
        ⟨Metric.mem_ball.2 (by simpa [dist_eq_norm] using hur.trans_le (min_le_left _ _)), hdom⟩
      have hur₂ : u ∈ Metric.ball xBar r₂ ∩ SetValuedMap.dom G :=
        ⟨Metric.mem_ball.2 (by simpa [dist_eq_norm] using hur.trans_le (min_le_right _ _)), hdom⟩
      obtain ⟨hhu_G, hhu_eq⟩ := mem_solutionMap_iff.1 (hsel u hur₂)
      exact (regular_bound_of_calm_point hε (hcomb u) hhu_G (hh_eq ▸ hbd u hur₁)
        (hu.trans_le (min_le_right _ _))).trans_eq hhu_eq
    · rw [marginalFun_of_empty φ (Set.not_nonempty_iff_eq_empty.1 (mt SetValuedMap.mem_dom_iff.2
        hdom))]
      exact le_top

/-- **Lower regular subgradient estimate for marginal functions (pair set-inclusion form)**: under
`SatisfiesMarginalLowerQualification φ G xBar yBar` at $\bar{y} \in M(\bar{x})$, every
$(x^*, y^*) \in \widehat{\partial} \varphi(\bar{x}, \bar{y})$ satisfies
$x^* + \widehat{D}^* G(\bar{x}, \bar{y})(y^*) \subseteq \widehat{\partial} \mu(\bar{x})$. -/
theorem add_regularCoderivative_subset_frechetSubdiff_marginalFun
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar)
    {xStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (ContinuousLinearMap.fst ℝ X Y) +
      yStar.comp (ContinuousLinearMap.snd ℝ X Y) ∈
        VariationalAnalysis.frechetSubdiff φ (xBar, yBar)) :
    {xStar} + VariationalAnalysis.regularCoderivative G xBar yBar yStar ⊆
      VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar := by
  intro uStar huStar
  simpa using mem_frechetSubdiff_marginalFun_of_mem_frechetSubdiff hyBar hqual hφ
    (mem_singleton_add_iff.1 huStar)

/-- **Lower regular subgradient estimate for marginal functions (indexed union form)**: under
`SatisfiesMarginalLowerQualification φ G xBar yBar` at $\bar{y} \in M(\bar{x})$,
$\bigcup_{\zeta \in \widehat{\partial} \varphi(\bar{x}, \bar{y})} (\zeta_X +
\widehat{D}^* G(\bar{x}, \bar{y})(\zeta_Y)) \subseteq \widehat{\partial} \mu(\bar{x})$. -/
theorem iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    (⋃ ζ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar :=
  Set.iUnion₂_subset fun ζ hζ ↦
    add_regularCoderivative_subset_frechetSubdiff_marginalFun hyBar hqual
      ((clm_prod_eta ζ).symm ▸ hζ)

/-- Lower regular subgradient estimate under semilocal nearly-isolated calmness of $G$. -/
theorem iUnion_frechetSubdiff_subset_marginalFun_of_semilocallyCalm
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) (hG : IsSemilocallyNearlyIsolatedCalmAt G xBar yBar) :
    (⋃ ζ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar :=
  iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun hyBar
    hG.satisfiesMarginalLowerQualification

/-- Lower regular subgradient estimate under local nearly-isolated calmness of $G$ and
`SatisfiesLocalInfimumCondition`. -/
theorem iUnion_frechetSubdiff_subset_marginalFun_of_locallyCalm
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) (hG : IsLocallyNearlyIsolatedCalmAt G xBar yBar)
    (hinf : SatisfiesLocalInfimumCondition φ G xBar yBar) :
    (⋃ ζ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar :=
  iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun hyBar
    (hG.satisfiesMarginalLowerQualification hinf)

/-- Lower regular subgradient estimate when `solutionMap φ G` admits an upper Lipschitzian
selection on `SetValuedMap.dom G` at $(\bar{x}, \bar{y})$. -/
theorem iUnion_frechetSubdiff_subset_marginalFun_of_selection
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hsel : HasUpperLipschitzSelectionOnAt (solutionMap φ G) (SetValuedMap.dom G) xBar yBar) :
    (⋃ ζ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar :=
  iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun hyBar
    hsel.satisfiesMarginalLowerQualification

end RegularSubgradientEstimates

/-! ### Section 5: Estimates for Singular Regular Subgradients of Marginal Functions -/

section SingularSubgradientEstimates

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Upper singular regular subgradient estimate for marginal functions**: if
$\bar{y} \in M(\bar{x})$ and $\varphi$ is calm at $(\bar{x}, \bar{y})$, then
$\widehat{\partial}^\infty \mu(\bar{x}) \subseteq \widehat{D}^* G(\bar{x}, \bar{y})(0)$. -/
theorem frechetSingularSubdiff_marginalFun_subset_regularCoderivative_zero
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) (hcalm : IsERealCalmAt φ (xBar, yBar)) :
    frechetSingularSubdiff (marginalFun φ G) xBar ⊆
      VariationalAnalysis.regularCoderivative G xBar yBar 0 := by
  intro uStar huStar
  obtain ⟨hyBarG, hφ_eq⟩ := mem_solutionMap_iff.1 hyBar
  rcases isERealCalmAt_iff.1 hcalm with ⟨κ, _, hcalm_with⟩
  rcases isERealCalmAtWith_iff.1 hcalm_with with ⟨_, r, hr, hφ_bd⟩
  obtain ⟨_, _, hsing⟩ := mem_frechetSingularSubdiff_iff_exists_pos.1 huStar
  rw [VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨SetValuedMap.mem_graph_iff.2 hyBarG, fun ε hε ↦ ?_⟩
  let M : ℝ := max 1 κ
  have hM1 : 1 ≤ M := le_max_left 1 κ
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  obtain ⟨γ, hγ, hball⟩ := hsing (ε / M) (div_pos hε hM_pos)
  refine ⟨min r (γ / M), lt_min hr (div_pos hγ hM_pos), fun p hp hnorm ↦ ?_⟩
  have hpr : p ∈ Metric.ball (xBar, yBar) r :=
    Metric.mem_ball.2 (by simpa [dist_eq_norm] using hnorm.trans_le (min_le_left _ _))
  obtain ⟨hb, ht, hdiff⟩ := hφ_bd p hpr
  have hμ_le : marginalFun φ G p.1 ≤ ((φ p).toReal : EReal) :=
    (marginalFun_le_of_mem (SetValuedMap.mem_graph_iff.1 hp)).trans_eq (EReal.coe_toReal ht hb).symm
  have htr : (marginalFun φ G xBar).toReal = (φ (xBar, yBar)).toReal :=
    congrArg EReal.toReal hφ_eq.symm
  have hmax_le : max ‖p.1 - xBar‖ |(φ p).toReal - (marginalFun φ G xBar).toReal| ≤
      M * ‖p - (xBar, yBar)‖ := max_le
    ((norm_fst_le (p - (xBar, yBar))).trans (le_mul_of_one_le_left (norm_nonneg _) hM1))
    (by rw [htr]; exact hdiff.trans (mul_le_mul_of_nonneg_right (le_max_right 1 κ) (norm_nonneg _)))
  have hmax_lt : max ‖p.1 - xBar‖ |(φ p).toReal - (marginalFun φ G xBar).toReal| < γ :=
    hmax_le.trans_lt ((mul_lt_mul_of_pos_left (hnorm.trans_le (min_le_right _ _)) hM_pos).trans_eq
      (mul_div_cancel₀ _ hM_pos.ne'))
  have hc := hball p.1 (φ p).toReal hμ_le hmax_lt
  have hrhs : (ε / M) * max ‖p.1 - xBar‖ |(φ p).toReal - (marginalFun φ G xBar).toReal| ≤
      ε * ‖p - (xBar, yBar)‖ :=
    (mul_le_mul_of_nonneg_left hmax_le (div_pos hε hM_pos).le).trans_eq (by field_simp [hM_pos.ne'])
  change uStar (p.1 - xBar) - 0 ≤ ε * ‖p - (xBar, yBar)‖
  linarith

/-- **Lower singular regular subgradient estimate for marginal functions (elementwise pair form)**:
if $\bar{y} \in M(\bar{x})$, `SatisfiesMarginalLowerQualification φ G xBar yBar` holds,
$(x^*, y^*) \in \widehat{\partial}^\infty \varphi(\bar{x}, \bar{y})$, and
$w^* \in \widehat{D}^* G(\bar{x}, \bar{y})(y^*)$, then
$x^* + w^* \in \widehat{\partial}^\infty \mu(\bar{x})$. -/
theorem mem_frechetSingularSubdiff_marginalFun_of_mem_frechetSingularSubdiff
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar)
    {xStar wStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈
      frechetSingularSubdiff φ (xBar, yBar))
    (hw : wStar ∈ VariationalAnalysis.regularCoderivative G xBar yBar yStar) :
    xStar + wStar ∈ frechetSingularSubdiff (marginalFun φ G) xBar := by
  have hφ_eq := apply_eq_marginalFun_of_mem_solutionMap hyBar
  obtain ⟨hφ_bot, hφ_top, _⟩ := mem_frechetSingularSubdiff_iff_exists_pos_add_norm.1 hφ
  rw [mem_frechetSingularSubdiff_iff_exists_pos_add_norm]
  refine ⟨hφ_eq ▸ hφ_bot, hφ_eq ▸ hφ_top, fun ε hε ↦ ?_⟩
  rcases satisfiesMarginalLowerQualification_iff.1 hqual with hA | ⟨hB, hInf⟩ | hC
  · rcases isSemilocallyNearlyIsolatedCalmAt_iff.1 hA with ⟨L, _, hSL⟩
    rcases isSemilocallyNearlyIsolatedCalmAtWith_iff.1 hSL with ⟨_, _, γ₁, hγ₁, hcalm⟩
    have hM_pos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
    obtain ⟨δ₂, hδ₂, hcomb⟩ :=
      combined_singular_lower_bound hyBar hφ hw (div_pos hε (by positivity : 0 < 2 * max 1 L))
    refine ⟨min γ₁ (δ₂ / (2 * max 1 L)), lt_min hγ₁ (div_pos hδ₂ (by positivity)),
      fun u β hμ hsum ↦ ?_⟩
    by_cases hnorm0 : ‖u - xBar‖ = 0
    · rw [clm_apply_eq_zero_of_norm_eq_zero (xStar + wStar) hnorm0]; positivity
    · have hux : u ≠ xBar := fun heq ↦ hnorm0 (by simp [heq])
      have huγ₁ : u ∈ Metric.ball xBar γ₁ := Metric.mem_ball.2 <| by
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hsum.trans_le (min_le_left _ _))
      refine singular_step_of_approx_inf hε hδ₂ (hcomb u) (hsum.trans_le (min_le_right _ _))
        fun α hβα ↦ ?_
      obtain ⟨v, hvG, hφα⟩ := marginalFun_lt_iff.1 (hμ.trans_lt (EReal.coe_lt_coe_iff.2 hβα))
      exact ⟨v, hvG, hφα.le, hcalm u huγ₁ hux v hvG⟩
  · rcases isLocallyNearlyIsolatedCalmAt_iff.1 hB with ⟨L, _, hLC⟩
    rcases isLocallyNearlyIsolatedCalmAtWith_iff.1 hLC with ⟨_, _, γ₁, hγ₁, hcalm⟩
    have hM_pos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
    obtain ⟨δ₂, hδ₂, hcomb⟩ :=
      combined_singular_lower_bound hyBar hφ hw (div_pos hε (by positivity : 0 < 2 * max 1 L))
    let δ₃ : ℝ := min γ₁ (δ₂ / (2 * max 1 L))
    have hδ₃ : 0 < δ₃ := lt_min hγ₁ (div_pos hδ₂ (by positivity))
    obtain ⟨γ₂, hγ₂, hloc⟩ := satisfiesLocalInfimumCondition_iff.1 hInf δ₃ hδ₃
    refine ⟨min δ₃ γ₂, lt_min hδ₃ hγ₂, fun u β hμ hsum ↦ ?_⟩
    by_cases hnorm0 : ‖u - xBar‖ = 0
    · rw [clm_apply_eq_zero_of_norm_eq_zero (xStar + wStar) hnorm0]; positivity
    · have hux : u ≠ xBar := fun heq ↦ hnorm0 (by simp [heq])
      have hu_lt_min : ‖u - xBar‖ < min δ₃ γ₂ :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hsum
      have huδ₃ : ‖u - xBar‖ < δ₃ := hu_lt_min.trans_le (min_le_left _ _)
      have huγ₁ : u ∈ Metric.ball xBar γ₁ :=
        Metric.mem_ball.2 (by simpa [dist_eq_norm] using huδ₃.trans_le (min_le_left _ _))
      have huγ₂ : u ∈ Metric.ball xBar γ₂ :=
        Metric.mem_ball.2 (by simpa [dist_eq_norm] using hu_lt_min.trans_le (min_le_right _ _))
      refine singular_step_of_approx_inf hε hδ₂ (hcomb u)
        ((hsum.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)) fun α hβα ↦ ?_
      have hlt_inf : (⨅ v ∈ G u ∩ Metric.ball yBar δ₃, φ (u, v)) < (α : EReal) := by
        rw [← hloc u huγ₂]; exact hμ.trans_lt (EReal.coe_lt_coe_iff.2 hβα)
      simp only [iInf_lt_iff, exists_prop] at hlt_inf
      obtain ⟨v, hv, hφα⟩ := hlt_inf
      exact ⟨v, hv.1, hφα.le, hcalm u huγ₁ hux v
        ⟨hv.1, Metric.ball_subset_ball (min_le_left _ _) hv.2⟩⟩
  · rcases hasUpperLipschitzSelectionOnAt_iff.1 hC with ⟨_, _, h, hcalm_on, hh_eq, r₂, hr₂, hsel⟩
    rcases isCalmOnAt_iff.1 hcalm_on with ⟨ℓ, _, hcalm_with⟩
    rcases isCalmOnAtWith_iff.1 hcalm_with with ⟨_, _, r₁, hr₁, hbd⟩
    let M : ℝ := max 1 ℓ
    have hM1 : 1 ≤ M := le_max_left 1 ℓ
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    obtain ⟨δ₂, hδ₂, hcomb⟩ :=
      combined_singular_lower_bound hyBar hφ hw (div_pos hε (by positivity : 0 < 2 * M))
    refine ⟨min (min r₁ r₂) (δ₂ / M), lt_min (lt_min hr₁ hr₂) (div_pos hδ₂ hM_pos),
      fun u β hμ hsum ↦ ?_⟩
    have hdom : u ∈ SetValuedMap.dom G := by
      by_contra hnot
      have hGu : G u = ∅ := Set.not_nonempty_iff_eq_empty.1 (mt SetValuedMap.mem_dom_iff.2 hnot)
      exact EReal.coe_ne_top β (top_le_iff.1 (marginalFun_of_empty φ hGu ▸ hμ))
    have hu_lt : ‖u - xBar‖ < min r₁ r₂ :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hsum.trans_le (min_le_left _ _))
    have hur₁ : u ∈ Metric.ball xBar r₁ ∩ SetValuedMap.dom G :=
      ⟨Metric.mem_ball.2 (by simpa [dist_eq_norm] using hu_lt.trans_le (min_le_left _ _)), hdom⟩
    have hur₂ : u ∈ Metric.ball xBar r₂ ∩ SetValuedMap.dom G :=
      ⟨Metric.mem_ball.2 (by simpa [dist_eq_norm] using hu_lt.trans_le (min_le_right _ _)), hdom⟩
    obtain ⟨hhu_G, hhu_eq⟩ := mem_solutionMap_iff.1 (hsel u hur₂)
    have hprod : ‖(u, h u) - (xBar, yBar)‖ ≤ M * ‖u - xBar‖ :=
      prod_norm_sub_le_of_calm hM1 (le_max_right 1 ℓ) (hh_eq ▸ hbd u hur₁)
    have htot_le : ‖(u, h u) - (xBar, yBar)‖ + |β - (marginalFun φ G xBar).toReal| ≤
        M * (‖u - xBar‖ + |β - (marginalFun φ G xBar).toReal|) := by
      nlinarith [abs_nonneg (β - (marginalFun φ G xBar).toReal)]
    have htot_lt : ‖(u, h u) - (xBar, yBar)‖ + |β - (marginalFun φ G xBar).toReal| < δ₂ :=
      htot_le.trans_lt ((mul_lt_mul_of_pos_left (hsum.trans_le (min_le_right _ _)) hM_pos).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne'))
    exact ((hcomb u (h u) β hhu_G (hhu_eq.trans_le hμ) htot_lt).trans
      (mul_le_mul_of_nonneg_left htot_le (by positivity))).trans_eq (by field_simp [hM_pos.ne'])

/-- **Lower singular regular subgradient estimate for marginal functions (pair set-inclusion
form)**: under `SatisfiesMarginalLowerQualification φ G xBar yBar` at $\bar{y} \in M(\bar{x})$,
every $(x^*, y^*) \in \widehat{\partial}^\infty \varphi(\bar{x}, \bar{y})$ satisfies
$x^* + \widehat{D}^* G(\bar{x}, \bar{y})(y^*) \subseteq \widehat{\partial}^\infty \mu(\bar{x})$. -/
theorem add_regularCoderivative_subset_frechetSingularSubdiff_marginalFun
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar)
    {xStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    (hφ : xStar.comp (ContinuousLinearMap.fst ℝ X Y) +
      yStar.comp (ContinuousLinearMap.snd ℝ X Y) ∈
        frechetSingularSubdiff φ (xBar, yBar)) :
    {xStar} + VariationalAnalysis.regularCoderivative G xBar yBar yStar ⊆
      frechetSingularSubdiff (marginalFun φ G) xBar := by
  intro uStar huStar
  simpa using mem_frechetSingularSubdiff_marginalFun_of_mem_frechetSingularSubdiff hyBar hqual hφ
    (mem_singleton_add_iff.1 huStar)

/-- **Lower singular regular subgradient estimate for marginal functions (indexed union form)**:
under `SatisfiesMarginalLowerQualification φ G xBar yBar` at $\bar{y} \in M(\bar{x})$,
$\bigcup_{\zeta \in \widehat{\partial}^\infty \varphi(\bar{x}, \bar{y})} (\zeta_X +
\widehat{D}^* G(\bar{x}, \bar{y})(\zeta_Y)) \subseteq \widehat{\partial}^\infty \mu(\bar{x})$. -/
theorem iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    (⋃ ζ ∈ frechetSingularSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      frechetSingularSubdiff (marginalFun φ G) xBar :=
  Set.iUnion₂_subset fun ζ hζ ↦
    add_regularCoderivative_subset_frechetSingularSubdiff_marginalFun hyBar hqual
      ((clm_prod_eta ζ).symm ▸ hζ)

/-- Lower singular regular subgradient estimate under semilocal nearly-isolated calmness of $G$. -/
theorem iUnion_frechetSingularSubdiff_subset_marginalFun_of_semilocallyCalm
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) (hG : IsSemilocallyNearlyIsolatedCalmAt G xBar yBar) :
    (⋃ ζ ∈ frechetSingularSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      frechetSingularSubdiff (marginalFun φ G) xBar :=
  iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun hyBar
    hG.satisfiesMarginalLowerQualification

/-- Lower singular regular subgradient estimate under local nearly-isolated calmness of $G$ and
`SatisfiesLocalInfimumCondition`. -/
theorem iUnion_frechetSingularSubdiff_subset_marginalFun_of_locallyCalm
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) (hG : IsLocallyNearlyIsolatedCalmAt G xBar yBar)
    (hinf : SatisfiesLocalInfimumCondition φ G xBar yBar) :
    (⋃ ζ ∈ frechetSingularSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      frechetSingularSubdiff (marginalFun φ G) xBar :=
  iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun hyBar
    (hG.satisfiesMarginalLowerQualification hinf)

/-- Lower singular regular subgradient estimate when `solutionMap φ G` admits an upper Lipschitzian
selection on `SetValuedMap.dom G` at $(\bar{x}, \bar{y})$. -/
theorem iUnion_frechetSingularSubdiff_subset_marginalFun_of_selection
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hsel : HasUpperLipschitzSelectionOnAt (solutionMap φ G) (SetValuedMap.dom G) xBar yBar) :
    (⋃ ζ ∈ frechetSingularSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y)))) ⊆
      frechetSingularSubdiff (marginalFun φ G) xBar :=
  iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun hyBar
    hsel.satisfiesMarginalLowerQualification

/-- **Exact singular regular subdifferential identity for calm costs**: if $\bar{y} \in M(\bar{x})$,
$\varphi$ is calm at $(\bar{x}, \bar{y})$, and `SatisfiesMarginalLowerQualification φ G xBar yBar`
holds, then $\widehat{\partial}^\infty \mu(\bar{x}) = \widehat{D}^* G(\bar{x}, \bar{y})(0)$. -/
theorem frechetSingularSubdiff_marginalFun_eq_regularCoderivative_zero
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar) (hcalm : IsERealCalmAt φ (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    frechetSingularSubdiff (marginalFun φ G) xBar =
      VariationalAnalysis.regularCoderivative G xBar yBar 0 := by
  refine Subset.antisymm
    (frechetSingularSubdiff_marginalFun_subset_regularCoderivative_zero hyBar hcalm) ?_
  have h0 : (0 : X →L[ℝ] ℝ).comp (.fst ℝ X Y) + (0 : Y →L[ℝ] ℝ).comp (.snd ℝ X Y) ∈
      frechetSingularSubdiff φ (xBar, yBar) := by
    simpa using zero_mem_frechetSingularSubdiff_iff.2 ⟨hcalm.ne_bot, hcalm.ne_top⟩
  simpa using add_regularCoderivative_subset_frechetSingularSubdiff_marginalFun hyBar hqual h0

end SingularSubgradientEstimates

/-! ### Section 6: Illustrative Benchmark Example -/

section IllustrativeExample

/-- Benchmark objective $\varphi : \mathbb{R} \times \mathbb{R} \to \overline{\mathbb{R}}$ defined
by $\varphi(x, y) := |x| - y$. -/
def example35Phi (p : ℝ × ℝ) : EReal := ((|p.1| - p.2 : ℝ) : EReal)

theorem example35Phi_def (p : ℝ × ℝ) : example35Phi p = ((|p.1| - p.2 : ℝ) : EReal) := rfl

/-- Benchmark constraint multifunction $G : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ defined by
$G(x) := \{x\}$ for $x > 0$, $G(0) := (-\infty, 0]$, and $G(x) := \emptyset$ for $x < 0$. -/
noncomputable def example35G (x : ℝ) : Set ℝ :=
  if 0 < x then {x} else if x = 0 then Set.Iic 0 else ∅

theorem example35G_def (x : ℝ) :
    example35G x = if 0 < x then {x} else if x = 0 then Set.Iic 0 else ∅ := rfl

theorem example35G_of_pos {x : ℝ} (hx : 0 < x) : example35G x = {x} := by simp [example35G_def, hx]

@[simp]
theorem example35G_zero : example35G 0 = Set.Iic 0 := by simp [example35G_def]

theorem example35G_of_neg {x : ℝ} (hx : x < 0) : example35G x = ∅ := by
  rw [example35G_def, ite_eq_right (not_lt_of_gt hx), ite_eq_right hx.ne]

/-- The marginal function of `(example35Phi, example35G)` equals $0$ for $x \ge 0$ and $\top$ for
$x < 0$. -/
theorem example35_marginalFun_apply (x : ℝ) :
    marginalFun example35Phi example35G x = if 0 ≤ x then 0 else ⊤ := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [ite_eq_left hx.le, marginalFun_def, example35G_of_pos hx, iInf_singleton, example35Phi_def,
      abs_of_pos hx, sub_self, EReal.coe_zero]
  · rw [ite_eq_left le_rfl]
    refine le_antisymm
      ((marginalFun_le_of_mem (y := (0 : ℝ)) (by simp)).trans_eq (by simp [example35Phi_def])) ?_
    refine le_marginalFun_iff.2 fun y hy ↦ ?_
    rw [example35G_zero, mem_Iic] at hy
    rw [example35Phi_def, abs_zero, zero_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith
  · rw [ite_eq_right (not_le_of_gt hx), marginalFun_of_empty _ (example35G_of_neg hx)]

/-- At $\bar{x} = 0$, $\bar{y} = 0$ belongs to `solutionMap example35Phi example35G 0`. -/
theorem zero_mem_solutionMap_example35 : (0 : ℝ) ∈ solutionMap example35Phi example35G 0 := by
  rw [mem_solutionMap_iff, example35G_zero, example35_marginalFun_apply, ite_eq_left le_rfl,
    example35Phi_def]
  simp

/-- `example35G` is semilocally nearly-isolated calm at $(0, 0)$ with modulus $L$ for every
$L \ge 1$. -/
theorem isSemilocallyNearlyIsolatedCalmAtWith_example35G {L : ℝ} (hL : 1 ≤ L) :
    IsSemilocallyNearlyIsolatedCalmAtWith example35G 0 0 L := by
  refine ⟨by simp, lt_of_lt_of_le zero_lt_one hL, 1, zero_lt_one, fun u _ hne y hy ↦ ?_⟩
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · rw [example35G_of_pos hu, mem_singleton_iff] at hy
    subst hy; rw [sub_zero, Real.norm_eq_abs, abs_of_pos hu]; nlinarith
  · exact False.elim (hne rfl)
  · rw [example35G_of_neg hu] at hy; exact False.elim hy

/-- `example35G` is locally nearly-isolated calm at $(0, 0)$ with modulus $L$ for every
$L \ge 1$. -/
theorem isLocallyNearlyIsolatedCalmAtWith_example35G {L : ℝ} (hL : 1 ≤ L) :
    IsLocallyNearlyIsolatedCalmAtWith example35G 0 0 L :=
  (isSemilocallyNearlyIsolatedCalmAtWith_example35G hL).isLocallyNearlyIsolatedCalmAtWith

/-- Counterexample for $L < 1$: `example35G` is not locally nearly-isolated calm at $(0, 0)$ with
modulus $L < 1$, because $y = u \in G(u) \cap \mathbb{B}(0, \gamma)$ for $0 < u < \gamma$ violates
$|y| \le L |u|$. -/
theorem not_isLocallyNearlyIsolatedCalmAtWith_example35G_of_lt_one {L : ℝ} (hL : L < 1) :
    ¬ IsLocallyNearlyIsolatedCalmAtWith example35G 0 0 L := by
  intro h
  rcases isLocallyNearlyIsolatedCalmAtWith_iff.1 h with ⟨_, _, γ, hγ, hbd⟩
  let u : ℝ := γ / 2
  have hu_pos : 0 < u := half_pos hγ
  have hu_ball : u ∈ Metric.ball (0 : ℝ) γ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact half_lt_self hγ
  have hy_mem : u ∈ example35G u ∩ Metric.ball (0 : ℝ) γ := by
    rw [example35G_of_pos hu_pos]; exact ⟨mem_singleton u, hu_ball⟩
  have hineq := hbd u hu_ball hu_pos.ne' u hy_mem
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hu_pos] at hineq
  nlinarith

/-- Exact modulus characterization: `example35G` is locally nearly-isolated calm at $(0, 0)$ with
modulus $L$ if and only if $1 \le L$. -/
theorem isLocallyNearlyIsolatedCalmAtWith_example35G_iff {L : ℝ} :
    IsLocallyNearlyIsolatedCalmAtWith example35G 0 0 L ↔ 1 ≤ L :=
  ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_isLocallyNearlyIsolatedCalmAtWith_example35G_of_lt_one hlt h,
    isLocallyNearlyIsolatedCalmAtWith_example35G⟩

/-- Exact modulus characterization: `example35G` is semilocally nearly-isolated calm at $(0, 0)$
with modulus $L$ if and only if $1 \le L$. -/
theorem isSemilocallyNearlyIsolatedCalmAtWith_example35G_iff {L : ℝ} :
    IsSemilocallyNearlyIsolatedCalmAtWith example35G 0 0 L ↔ 1 ≤ L :=
  ⟨fun h ↦ isLocallyNearlyIsolatedCalmAtWith_example35G_iff.1 h.isLocallyNearlyIsolatedCalmAtWith,
    isSemilocallyNearlyIsolatedCalmAtWith_example35G⟩

/-- `example35G` is semilocally nearly-isolated calm at $(0, 0)$. -/
theorem isSemilocallyNearlyIsolatedCalmAt_example35G :
    IsSemilocallyNearlyIsolatedCalmAt example35G 0 0 :=
  ⟨1, zero_lt_one, isSemilocallyNearlyIsolatedCalmAtWith_example35G le_rfl⟩

/-- `example35G` is locally nearly-isolated calm at $(0, 0)$. -/
theorem isLocallyNearlyIsolatedCalmAt_example35G :
    IsLocallyNearlyIsolatedCalmAt example35G 0 0 :=
  isSemilocallyNearlyIsolatedCalmAt_example35G.isLocallyNearlyIsolatedCalmAt

/-- Regular coderivative of `example35G` at $(0, 0)$: empty when $y^*(1) > 0$, and equal to
$\{x^* \in \mathbb{R}^* \mid x^*(1) \le y^*(1)\}$ when $y^*(1) \le 0$. -/
theorem regularCoderivative_example35G_zero (yStar : ℝ →L[ℝ] ℝ) :
    VariationalAnalysis.regularCoderivative example35G 0 0 yStar =
      if 0 < yStar 1 then ∅ else {xStar : ℝ →L[ℝ] ℝ | xStar 1 ≤ yStar 1} := by
  split_ifs with hy_pos
  · refine eq_empty_of_forall_notMem fun xStar hxStar ↦ ?_
    rw [VariationalAnalysis.mem_regularCoderivative_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hxStar
    obtain ⟨δ, hδ, hball⟩ := hxStar.2 (yStar 1 / 2) (half_pos hy_pos)
    let t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have hp_graph : ((0 : ℝ), -t) ∈ SetValuedMap.graph example35G := by
      rw [SetValuedMap.mem_graph_iff, example35G_zero, mem_Iic]; linarith
    have hnorm_eq : ‖((0 : ℝ), -t) - (0, 0)‖ = t := by
      rw [prod_real_norm_sub_zero, abs_zero, abs_neg, abs_of_pos ht, max_eq_right ht.le]
    have hc := hball (0, -t) hp_graph (by rw [hnorm_eq]; exact half_lt_self hδ)
    change xStar (0 - 0) - yStar (-t - 0) ≤ (yStar 1 / 2) * ‖((0 : ℝ), -t) - (0, 0)‖ at hc
    rw [sub_self, map_zero, sub_zero, clm_real_apply yStar (-t), hnorm_eq] at hc
    nlinarith
  · push Not at hy_pos
    ext xStar
    simp only [VariationalAnalysis.mem_regularCoderivative_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hcone⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hcone ε hε
      let t : ℝ := δ / 2
      have ht : 0 < t := half_pos hδ
      have hp_graph : (t, t) ∈ SetValuedMap.graph example35G := by
        rw [SetValuedMap.mem_graph_iff, example35G_of_pos ht]; exact mem_singleton t
      have hnorm_eq : ‖(t, t) - ((0 : ℝ), (0 : ℝ))‖ = t := by
        rw [prod_real_norm_sub_zero, abs_of_pos ht, max_self]
      have hc := hball (t, t) hp_graph (by rw [hnorm_eq]; exact half_lt_self hδ)
      change xStar (t - 0) - yStar (t - 0) ≤ ε * ‖(t, t) - (0, 0)‖ at hc
      rw [sub_zero, clm_real_apply xStar t, clm_real_apply yStar t, hnorm_eq] at hc
      linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * (xStar 1 - yStar 1) ≤ t * ε)]
    · intro hx_le
      refine ⟨by simp [SetValuedMap.mem_graph_iff], fun ε hε ↦ ⟨1, zero_lt_one, fun p hp _ ↦ ?_⟩⟩
      rw [SetValuedMap.mem_graph_iff] at hp
      change xStar (p.1 - 0) - yStar (p.2 - 0) ≤ ε * ‖p - (0, 0)‖
      rw [sub_zero, sub_zero, clm_real_apply xStar p.1, clm_real_apply yStar p.2]
      have hnonpos : p.1 * xStar 1 - p.2 * yStar 1 ≤ 0 := by
        rcases lt_trichotomy 0 p.1 with h1 | h1 | h1
        · rw [example35G_of_pos h1, mem_singleton_iff] at hp
          rw [hp]; nlinarith
        · rw [← h1] at hp ⊢
          rw [example35G_zero, mem_Iic] at hp
          nlinarith
        · rw [example35G_of_neg h1] at hp; exact False.elim hp
      exact hnonpos.trans (by positivity)

/-- Regular subdifferential of `example35Phi` at $(0, 0)$:
$\widehat{\partial} \varphi(0, 0) = \{\zeta \mid \zeta(1, 0) \in [-1, 1] \text{ and }
\zeta(0, 1) = -1\}$. -/
theorem frechetSubdiff_example35Phi_zero :
    VariationalAnalysis.frechetSubdiff example35Phi (0, 0) =
      {ζ : (ℝ × ℝ) →L[ℝ] ℝ | ζ (1, 0) ∈ Set.Icc (-1) 1 ∧ ζ (0, 1) = -1} := by
  ext ζ
  have hcoe : example35Phi = fun p : ℝ × ℝ ↦ ((|p.1| - p.2 : ℝ) : EReal) := rfl
  simp only [hcoe, VariationalAnalysis.mem_frechetSubdiff_coe_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h
    have hdir : ∀ u v : ℝ, max |u| |v| = 1 → u * ζ (1, 0) + v * ζ (0, 1) ≤ |u| - v := by
      intro u v huv
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h ε hε)
      let t : ℝ := δ / 2
      have ht : 0 < t := half_pos hδ
      have hnorm : ‖(t * u, t * v) - ((0 : ℝ), (0 : ℝ))‖ = t := by
        rw [prod_real_norm_sub_zero, abs_mul, abs_mul, abs_of_pos ht,
          ← mul_max_of_nonneg _ _ ht.le, huv, mul_one]
      have hdist : dist (t * u, t * v) ((0 : ℝ), (0 : ℝ)) < δ := by
        rw [dist_eq_norm, hnorm]; exact half_lt_self hδ
      have hc := hball hdist
      dsimp only at hc
      rw [abs_zero, sub_self, zero_add, hnorm, show (t * u, t * v) - ((0 : ℝ), (0 : ℝ)) =
          (t * u, t * v) by ext <;> simp,
        clm_prod_real_apply ζ (t * u) (t * v), abs_mul, abs_of_pos ht] at hc
      exact (mul_le_mul_iff_right₀ ht).1
        (by linarith : t * (u * ζ (1, 0) + v * ζ (0, 1)) ≤ t * (|u| - v + ε))
    have h1 := hdir 1 0 (by norm_num)
    have h2 := hdir (-1) 0 (by norm_num)
    have h3 := hdir 0 1 (by norm_num)
    have h4 := hdir 0 (-1) (by norm_num)
    exact ⟨⟨by norm_num at h2; linarith, by norm_num at h1; linarith⟩,
      by norm_num at h3 h4; linarith⟩
  · rintro ⟨⟨ha₁, ha₂⟩, hb⟩ ε hε
    refine Eventually.of_forall fun p ↦ ?_
    rw [abs_zero, sub_self, zero_add, show p - ((0 : ℝ), (0 : ℝ)) = p by ext <;> simp,
      clm_prod_real_apply ζ p.1 p.2, hb]
    have hp1 : p.1 * ζ (1, 0) ≤ |p.1| := calc
      p.1 * ζ (1, 0) ≤ |p.1 * ζ (1, 0)| := le_abs_self _
      _ = |p.1| * |ζ (1, 0)| := abs_mul _ _
      _ ≤ |p.1| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨ha₁, ha₂⟩) (abs_nonneg _)
      _ = |p.1| := mul_one _
    linarith [mul_nonneg hε.le (norm_nonneg p)]

/-- `example35Phi` is calm at $(0, 0)$. -/
theorem isERealCalmAt_example35Phi_zero : IsERealCalmAt example35Phi (0, 0) := by
  rw [isERealCalmAt_iff]
  refine ⟨2, by norm_num, isERealCalmAtWith_iff.2 ⟨by norm_num, 1, zero_lt_one, fun p _ ↦ ?_⟩⟩
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  simp only [example35Phi_def, abs_zero, sub_self, EReal.toReal_coe, sub_zero]
  have hp0 : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
  rw [hp0]
  have h1 : abs (|p.1| - p.2) ≤ |p.1| + |p.2| := by
    simpa [sub_eq_add_neg, abs_abs, abs_neg] using abs_add_le |p.1| (-p.2)
  have h2 : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h3 : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  linarith

/-- Singular regular subdifferential of `example35Phi` at $(0, 0)$:
$\widehat{\partial}^\infty \varphi(0, 0) = \{0\}$. -/
theorem frechetSingularSubdiff_example35Phi_zero :
    frechetSingularSubdiff example35Phi (0, 0) = {0} :=
  frechetSingularSubdiff_eq_singleton_zero_of_isERealCalmAt isERealCalmAt_example35Phi_zero

/-- Upper regular subdifferential of `example35Phi` at $(0, 0)$:
$\widehat{\partial}^+ \varphi(0, 0) = \emptyset$. -/
theorem upperFrechetSubdiff_example35Phi_zero :
    upperFrechetSubdiff example35Phi (0, 0) = ∅ := by
  refine eq_empty_of_forall_notMem fun ζ hζ ↦ ?_
  have hcoe : example35Phi = fun p : ℝ × ℝ ↦ ((|p.1| - p.2 : ℝ) : EReal) := rfl
  rw [hcoe, mem_upperFrechetSubdiff_coe_iff] at hζ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hζ (1 / 2) (by norm_num))
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have hn_pos : ‖(t, (0 : ℝ)) - ((0 : ℝ), (0 : ℝ))‖ = t := by
    rw [prod_real_norm_sub_zero, abs_of_pos ht, abs_zero, max_eq_left ht.le]
  have hn_neg : ‖(-t, (0 : ℝ)) - ((0 : ℝ), (0 : ℝ))‖ = t := by
    rw [prod_real_norm_sub_zero, abs_neg, abs_of_pos ht, abs_zero, max_eq_left ht.le]
  have h₁ := hball (y := (t, 0)) (by rw [dist_eq_norm, hn_pos]; exact half_lt_self hδ)
  have h₂ := hball (y := (-t, 0)) (by rw [dist_eq_norm, hn_neg]; exact half_lt_self hδ)
  dsimp only at h₁ h₂
  rw [abs_of_pos ht, abs_zero, sub_self, zero_add, sub_zero, hn_pos,
    show (t, (0 : ℝ)) - ((0 : ℝ), (0 : ℝ)) = (t, 0) by ext <;> simp,
    clm_prod_real_apply ζ t 0] at h₁
  rw [abs_neg, abs_of_pos ht, abs_zero, sub_self, zero_add, sub_zero, hn_neg,
    show (-t, (0 : ℝ)) - ((0 : ℝ), (0 : ℝ)) = (-t, 0) by ext <;> simp,
    clm_prod_real_apply ζ (-t) 0] at h₂
  nlinarith

/-- In the benchmark example, the lower-estimate union
$\bigcup_{\zeta \in \widehat{\partial} \varphi(0, 0)} (\zeta_X + \widehat{D}^* G(0, 0)(\zeta_Y))$
equals $\{x^* \in \mathbb{R}^* \mid x^*(1) \le 0\}$. -/
theorem iUnion_frechetSubdiff_example35_zero :
    (⋃ ζ ∈ VariationalAnalysis.frechetSubdiff example35Phi (0, 0),
        ({ζ.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)} +
          VariationalAnalysis.regularCoderivative example35G 0 0
            (ζ.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)))) =
      {xStar : ℝ →L[ℝ] ℝ | xStar 1 ≤ 0} := by
  ext uStar
  simp only [mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, hζ, hu⟩
    rw [frechetSubdiff_example35Phi_zero, Set.mem_ofPred_eq] at hζ
    rcases hζ with ⟨⟨_, ha₂⟩, hb⟩
    have hw := mem_singleton_add_iff.1 hu
    have hinr1 : (ζ.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 = -1 := hb
    rw [regularCoderivative_example35G_zero, hinr1, ite_eq_right (by norm_num),
      Set.mem_ofPred_eq] at hw
    change uStar 1 - ζ (1, 0) ≤ -1 at hw
    linarith
  · intro hu_le
    let xStar : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let yStar : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    let ζ : (ℝ × ℝ) →L[ℝ] ℝ :=
      xStar.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + yStar.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    refine ⟨ζ, ?_, ?_⟩
    · rw [frechetSubdiff_example35Phi_zero, Set.mem_ofPred_eq, Set.mem_Icc]
      simp [ζ, xStar, yStar]
    · rw [clm_pair_comp_inl, clm_pair_comp_inr, mem_singleton_add_iff,
        regularCoderivative_example35G_zero]
      have hy1 : yStar 1 = -1 := by simp [yStar]
      rw [hy1, ite_eq_right (by norm_num), Set.mem_ofPred_eq]
      change uStar 1 - 1 ≤ -1
      linarith

/-- Lower regular subgradient estimate for `(example35Phi, example35G)` at $0$, derived from the
general marginal lower-estimate theorem:
$\{x^* \in \mathbb{R}^* \mid x^*(1) \le 0\} \subseteq \widehat{\partial} \mu(0)$. -/
theorem lowerEstimate_frechetSubdiff_marginalFun_example35_zero :
    {xStar : ℝ →L[ℝ] ℝ | xStar 1 ≤ 0} ⊆
      VariationalAnalysis.frechetSubdiff (marginalFun example35Phi example35G) 0 := by
  rw [← iUnion_frechetSubdiff_example35_zero]
  exact iUnion_frechetSubdiff_subset_marginalFun_of_semilocallyCalm zero_mem_solutionMap_example35
    isSemilocallyNearlyIsolatedCalmAt_example35G

/-- Exact regular subdifferential of `marginalFun example35Phi example35G` at $0$:
$\widehat{\partial} \mu(0) = \{x^* \in \mathbb{R}^* \mid x^*(1) \le 0\}$. -/
theorem frechetSubdiff_marginalFun_example35_zero :
    VariationalAnalysis.frechetSubdiff (marginalFun example35Phi example35G) 0 =
      {xStar : ℝ →L[ℝ] ℝ | xStar 1 ≤ 0} := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_)
    lowerEstimate_frechetSubdiff_marginalFun_example35_zero
  rw [Set.mem_ofPred_eq]
  obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hxStar
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hineq⟩ := hball ε hε
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have hc := hineq t (by rw [sub_zero, Real.norm_eq_abs, abs_of_pos ht]; exact half_lt_self hδ)
  rw [example35_marginalFun_apply 0, ite_eq_left le_rfl, example35_marginalFun_apply t,
    ite_eq_left ht.le, EReal.toReal_zero, zero_add, sub_zero, clm_real_apply xStar t,
    Real.norm_eq_abs, abs_of_pos ht, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hc
  linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * xStar 1 ≤ t * ε)]

/-- Exact singular regular subdifferential identity for `(example35Phi, example35G)` at $0$ via the
upper and lower singular marginal estimates:
$\widehat{\partial}^\infty \mu(0) = \widehat{D}^* G(0, 0)(0)$. -/
theorem frechetSingularSubdiff_marginalFun_example35_zero_eq_coderivative :
    frechetSingularSubdiff (marginalFun example35Phi example35G) 0 =
      VariationalAnalysis.regularCoderivative example35G 0 0 0 :=
  frechetSingularSubdiff_marginalFun_eq_regularCoderivative_zero
    zero_mem_solutionMap_example35 isERealCalmAt_example35Phi_zero
    isSemilocallyNearlyIsolatedCalmAt_example35G.satisfiesMarginalLowerQualification

/-- Exact singular regular subdifferential of `marginalFun example35Phi example35G` at $0$:
$\widehat{\partial}^\infty \mu(0) = \{x^* \in \mathbb{R}^* \mid x^*(1) \le 0\}$. -/
theorem frechetSingularSubdiff_marginalFun_example35_zero :
    frechetSingularSubdiff (marginalFun example35Phi example35G) 0 =
      {xStar : ℝ →L[ℝ] ℝ | xStar 1 ≤ 0} := by
  rw [frechetSingularSubdiff_marginalFun_example35_zero_eq_coderivative,
    regularCoderivative_example35G_zero]
  simp

end IllustrativeExample

end Papers.arxiv_2405_20737

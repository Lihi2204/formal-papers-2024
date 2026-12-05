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

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_20737.Estimates

/-!
# Exact Calculations of Regular and Singular Regular Subdifferentials of Marginal Functions

This module formalizes Section 4 of Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich,
*Regular Subgradients of Marginal Functions with Applications to Calculus and Bilevel Programming*
(`arXiv:2405.20737`), under standard Lean axioms on arbitrary real seminormed spaces:

1. **Differentiable-cost exact formulas**: exact regular and singular regular subdifferential
   identities for `marginalFun` with Fréchet differentiable real-valued or extended-real costs
   under `SatisfiesMarginalLowerQualification`.
2. **Nearly-isolated-calm benchmark**: `example42Phi` and `example42G` on $\mathbb{R} \times
   \mathbb{R}$, where neighborhood upper Lipschitzian selections fail while semilocal
   nearly-isolated calmness yields the exact marginal subdifferential equalities.
3. **Unqualified exactness benchmark**: `example43Phi` and `example43G` on $\mathbb{R} \times
   \mathbb{R}$, where both upper Lipschitzian selection on `SetValuedMap.dom` and local
   nearly-isolated calmness fail at $(0, 0)$ while both subdifferential formulas hold.
4. **Nondifferentiable-cost exact formulas**: epigraphical normal-cone lifting, upper inclusions
   under `SatisfiesMQC2`, and exact union formulas (functional-indexed and pair-indexed) when
   combined with `SatisfiesMarginalLowerQualification`.
5. **Convex marginal benchmark**: `example45F`, `example45G`, and `example45Phi` on
   `EuclideanSpace ℝ (Fin 2)`, establishing `SatisfiesMQC2`, semilocal nearly-isolated calmness,
   and exact regular and singular subdifferentials and coderivatives.

## Main declarations

- `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_coe_eq_of_hasFDerivAt`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_coe_eq_of_hasFDerivAt`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_coe_eq_of_differentiableAt`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_coe_eq_of_differentiableAt`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_eq_of_hasFDerivAt_toReal`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_eq_of_hasFDerivAt_toReal`.
- `Papers.«arxiv-2405.20737».example42Phi`, `Papers.«arxiv-2405.20737».example42G`,
  `Papers.«arxiv-2405.20737».not_hasUpperLipschitzSelectionOnAt_univ_example42`,
  `Papers.«arxiv-2405.20737».example43Phi`, `Papers.«arxiv-2405.20737».example43G`,
  `Papers.«arxiv-2405.20737».not_hasUpperLipschitzSelectionOnAt_example43`,
  `Papers.«arxiv-2405.20737».not_isLocallyNearlyIsolatedCalmAt_example43G`.
- `Papers.«arxiv-2405.20737».comp_prodMap_mem_frechetNormalCone_epigraphSet_inter`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_eq_iUnion_of_mqc2`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2`.
- `Papers.«arxiv-2405.20737».example45F`, `Papers.«arxiv-2405.20737».example45G`,
  `Papers.«arxiv-2405.20737».example45Phi`, `Papers.«arxiv-2405.20737».satisfiesMQC2_example45`,
  `Papers.«arxiv-2405.20737».regularCoderivative_example45G_zero`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_marginalFun_example45_zero`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_marginalFun_example45_zero`.

## Source correspondence

Read against `main.tex` (`arXiv:2405.20737v2`, Section 4):

- Theorem 4.1 (`\label{thm2}`, `\label{1822023_2}`, `\label{192024_2}`):
  `frechetSubdiff_marginalFun_coe_eq_of_hasFDerivAt`,
  `frechetSingularSubdiff_marginalFun_coe_eq_of_hasFDerivAt`,
  `frechetSubdiff_marginalFun_coe_eq_of_differentiableAt`,
  `frechetSingularSubdiff_marginalFun_coe_eq_of_differentiableAt`,
  `frechetSubdiff_marginalFun_eq_of_hasFDerivAt_toReal`,
  `frechetSingularSubdiff_marginalFun_eq_of_hasFDerivAt_toReal`,
  `frechetSubdiff_marginalFun_eq_of_differentiableAt_toReal`,
  `frechetSingularSubdiff_marginalFun_eq_of_differentiableAt_toReal`.
- Example 4.2 (`\label{exa-icalm}`): `example42Phi`, `example42G`,
  `example42_marginalFun_apply`, `example42_solutionMap_apply`,
  `not_hasUpperLipschitzSelectionOnAt_univ_example42`,
  `isSemilocallyNearlyIsolatedCalmAtWith_example42G`, `hasFDerivAt_example42Phi_zero`,
  `regularCoderivative_example42G_zero`, `frechetSubdiff_marginalFun_example42_zero`,
  `frechetSingularSubdiff_marginalFun_example42_zero`.
- Example 4.3 (`\label{exa-calm1}`): `example43Phi`, `example43G`,
  `example43_marginalFun_apply`, `example43_solutionMap_apply`,
  `not_hasUpperLipschitzSelectionOnAt_example43`, `not_isLocallyNearlyIsolatedCalmAt_example43G`,
  `not_satisfiesMarginalLowerQualification_example43`, `regularCoderivative_example43G_zero`,
  `frechetSubdiff_marginalFun_example43_zero`, `frechetSingularSubdiff_marginalFun_example43_zero`.
- Theorem 4.4 (`\label{thm5}`, `\label{28062023}`, `\label{29062023}`, `\label{12202023_2}`):
  `comp_prodMap_mem_frechetNormalCone_epigraphSet_inter`,
  `frechetSubdiff_marginalFun_subset_iUnion_of_mqc2`,
  `frechetSingularSubdiff_marginalFun_subset_iUnion_of_mqc2`,
  `frechetSubdiff_marginalFun_eq_iUnion_of_mqc2`,
  `frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2`,
  `frechetSubdiff_marginalFun_eq_biUnion_pairs_of_mqc2`,
  `frechetSingularSubdiff_marginalFun_eq_biUnion_pairs_of_mqc2`.
- Example 4.5 (`\label{exa-convex}`): `example45F`, `example45G`, `example45Phi`,
  `example45_marginalFun_apply`, `convex_epigraphSet_marginalFun_example45`,
  `example45_solutionMap_apply`, `not_hasUpperLipschitzSelectionOnAt_univ_example45`,
  `frechetNormalCone_example45_inter_eq_add`, `satisfiesMQC2_example45`,
  `isSemilocallyNearlyIsolatedCalmAtWith_example45G`, `frechetSubdiff_example45Phi_zero`,
  `frechetSingularSubdiff_example45Phi_zero`, `regularCoderivative_example45G_zero`,
  `frechetSubdiff_marginalFun_example45_zero`, `frechetSingularSubdiff_marginalFun_example45_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_2405_20737

/-! ### Private Helpers on Seminormed Spaces -/

private lemma clm_apply_eq_zero_of_norm_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : E →L[ℝ] ℝ) {v : E} (hv : ‖v‖ = 0) : ξ v = 0 :=
  norm_le_zero_iff.1 (by simpa [hv] using ξ.le_opNorm v)

private lemma clm_prod_eta {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (ζ : (X × Y) →L[ℝ] ℝ) :
    (ζ.comp (.inl ℝ X Y)).comp (.fst ℝ X Y) + (ζ.comp (.inr ℝ X Y)).comp (.snd ℝ X Y) = ζ := by
  ext <;> simp [Prod.mk_zero_zero]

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

private lemma frechetSubdiff_congr_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    VariationalAnalysis.frechetSubdiff f x = VariationalAnalysis.frechetSubdiff g x := by
  ext ξ; simp only [VariationalAnalysis.mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

private lemma isERealCalmAt_of_hasFDerivAt_toReal {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {f' : E →L[ℝ] ℝ} {xBar : E}
    (hfin : ∀ᶠ x in 𝓝 xBar, f x ≠ ⊥ ∧ f x ≠ ⊤)
    (hf : HasFDerivAt (fun x ↦ (f x).toReal) f' xBar) : IsERealCalmAt f xBar := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hfin
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  rw [isERealCalmAt_iff]
  refine ⟨‖f'‖ + 1, by positivity, isERealCalmAtWith_iff.2
    ⟨by positivity, min r₁ r₂, lt_min hr₁ hr₂, fun x hx ↦ ?_⟩⟩
  have hdist : dist x xBar < min r₁ r₂ := Metric.mem_ball.1 hx
  obtain ⟨hb, ht⟩ := hball₁ (hdist.trans_le (min_le_left _ _))
  have h1 := hball₂ (hdist.trans_le (min_le_right _ _))
  rw [Real.norm_eq_abs, one_mul] at h1
  have h2 : |f' (x - xBar)| ≤ ‖f'‖ * ‖x - xBar‖ := by
    simpa [Real.norm_eq_abs] using f'.le_opNorm (x - xBar)
  have htri : |(f x).toReal - (f xBar).toReal| ≤
      |(f x).toReal - (f xBar).toReal - f' (x - xBar)| + |f' (x - xBar)| := by
    simpa [sub_add_cancel] using
      abs_add_le ((f x).toReal - (f xBar).toReal - f' (x - xBar)) (f' (x - xBar))
  exact ⟨hb, ht, by linarith⟩

private lemma isERealCalmAt_coe_of_hasFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {xBar : E} (hf : HasFDerivAt f f' xBar) :
    IsERealCalmAt (fun x ↦ (f x : EReal)) xBar :=
  isERealCalmAt_of_hasFDerivAt_toReal
    (Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hf

private lemma epigraphLinear_mem_frechetNormalCone_of_mem_frechetSubdiff {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff f x) :
    VariationalAnalysis.epigraphLinear ξ ∈
      VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
        (x, (f x).toReal) := by
  obtain ⟨hbot, htop, hball⟩ := VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hξ
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_toReal htop hbot).ge, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hineq⟩ := hball ε hε
  refine ⟨δ, hδ, fun p hp hpnorm ↦ ?_⟩
  have hfst : ‖p.1 - x‖ ≤ ‖p - (x, (f x).toReal)‖ := norm_fst_le (p - (x, (f x).toReal))
  have hle := EReal.coe_le_coe_iff.1 <|
    (hineq p.1 (hfst.trans_lt hpnorm)).trans (VariationalAnalysis.mem_epigraphSet_iff.1 hp)
  rw [VariationalAnalysis.epigraphLinear_apply, Prod.fst_sub, Prod.snd_sub]
  linarith [mul_le_mul_of_nonneg_left hfst hε.le]

private lemma mem_frechetSubdiff_of_epigraphLinear_mem_frechetNormalCone {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) {ξ : E →L[ℝ] ℝ}
    (h : VariationalAnalysis.epigraphLinear ξ ∈
      VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
        (x, (f x).toReal)) :
    ξ ∈ VariationalAnalysis.frechetSubdiff f x := by
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at h
  rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
  set r : ℝ := (f x).toReal
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  let M : ℝ := 1 + ‖ξ‖ + ε / 2
  have hM_pos : 0 < M := by positivity
  let ε' : ℝ := min (1 / 2) (ε / (4 * M))
  obtain ⟨δ, hδ, hball⟩ := h.2 ε' (lt_min (by norm_num) (div_pos hε (by positivity)))
  refine ⟨δ / M, div_pos hδ hM_pos, fun y hy_norm ↦ ?_⟩
  by_cases hy0 : ‖y - x‖ = 0
  · rw [clm_apply_eq_zero_of_norm_eq_zero ξ hy0, hy0, add_zero, mul_zero, sub_zero]
    by_contra! hlt
    have hex_t : ∃ t : ℝ, f y ≤ (t : EReal) ∧ t < r ∧ r - t < δ := by
      rcases eq_or_ne (f y) ⊥ with hyb | hyb
      · exact ⟨r - δ / 2, by simp [hyb], by linarith, by linarith⟩
      · have hyt : f y ≠ ⊤ := fun htop' ↦ EReal.coe_ne_top _ (top_le_iff.1 (htop' ▸ hlt.le))
        have htr_lt : (f y).toReal < r :=
          EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal hyt hyb).symm ▸ hlt)
        refine ⟨max (f y).toReal (r - δ / 2), ?_, max_lt htr_lt (by linarith),
          by linarith [le_max_right (f y).toReal (r - δ / 2)]⟩
        rw [← EReal.coe_toReal hyt hyb, EReal.coe_le_coe_iff]; exact le_max_left _ _
    obtain ⟨t, hfyt, htr, hrt_δ⟩ := hex_t
    have ht_pos : 0 < r - t := sub_pos.2 htr
    have hnorm_eq : ‖(y, t) - (x, r)‖ = r - t := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hy0, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos ht_pos, max_eq_right ht_pos.le]
    have hineq := hball (y, t) (VariationalAnalysis.mem_epigraphSet_iff.2 hfyt)
      (by rw [hnorm_eq]; exact hrt_δ)
    rw [VariationalAnalysis.epigraphLinear_apply, Prod.fst_sub, Prod.snd_sub,
      clm_apply_eq_zero_of_norm_eq_zero ξ hy0, hnorm_eq] at hineq
    nlinarith [min_le_left (1 / 2) (ε / (4 * M))]
  · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    by_contra! hlt
    let s : ℝ := r + ξ (y - x) - (ε / 2) * ‖y - x‖
    have hs_epi : (y, s) ∈ VariationalAnalysis.epigraphSet f :=
      VariationalAnalysis.mem_epigraphSet_iff.2 <| hlt.le.trans <| EReal.coe_le_coe_iff.2 <| by
        dsimp [s]; linarith [mul_nonneg hε.le (norm_nonneg (y - x))]
    have hsr_norm : ‖s - r‖ ≤ M * ‖y - x‖ := by
      rw [show s - r = ξ (y - x) - (ε / 2) * ‖y - x‖ by dsimp [s]; ring]
      calc ‖ξ (y - x) - (ε / 2) * ‖y - x‖‖ ≤ ‖ξ (y - x)‖ + ‖(ε / 2) * ‖y - x‖‖ := norm_sub_le _ _
        _ ≤ ‖ξ‖ * ‖y - x‖ + (ε / 2) * ‖y - x‖ :=
            add_le_add (ξ.le_opNorm _) (by rw [Real.norm_of_nonneg (by positivity)])
        _ ≤ M * ‖y - x‖ := by dsimp [M]; nlinarith
    have hprod_le : ‖(y, s) - (x, r)‖ ≤ M * ‖y - x‖ := by
      rw [Prod.norm_def]
      exact max_le (by change ‖y - x‖ ≤ M * ‖y - x‖; dsimp [M]; nlinarith [norm_nonneg ξ]) hsr_norm
    have hprod_lt : ‖(y, s) - (x, r)‖ < δ :=
      hprod_le.trans_lt ((mul_lt_mul_of_pos_left hy_norm hM_pos).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne'))
    have hineq := hball (y, s) hs_epi hprod_lt
    have hphi : VariationalAnalysis.epigraphLinear ξ ((y, s) - (x, r)) = (ε / 2) * ‖y - x‖ := by
      rw [VariationalAnalysis.epigraphLinear_apply, Prod.fst_sub, Prod.snd_sub]; dsimp [s]; ring
    have hrhs : ε' * ‖(y, s) - (x, r)‖ ≤ (ε / 4) * ‖y - x‖ := calc
      ε' * ‖(y, s) - (x, r)‖ ≤ (ε / (4 * M)) * (M * ‖y - x‖) :=
        mul_le_mul (min_le_right _ _) hprod_le (norm_nonneg _) (by positivity)
      _ = (ε / 4) * ‖y - x‖ := by field_simp [hM_pos.ne']
    rw [hphi] at hineq
    linarith [hineq.trans hrhs, mul_pos hε hpos]

/-! ### Section 1: Marginal Functions with Differentiable Costs -/

section DifferentiableCosts

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Exact regular subdifferential formula for marginal functions with differentiable real-valued
costs (`HasFDerivAt` form)**: if $\bar{y} \in M(\bar{x})$, $\varphi : X \times Y \to \mathbb{R}$
has Fréchet derivative $\varphi'$ at $(\bar{x}, \bar{y})$, and
`SatisfiesMarginalLowerQualification` holds, then
$\widehat{\partial} \mu(\bar{x}) = \varphi'_X + \widehat{D}^* G(\bar{x}, \bar{y})(\varphi'_Y)$. -/
theorem frechetSubdiff_marginalFun_coe_eq_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap (fun p ↦ (φ p : EReal)) G xBar)
    (hφ : HasFDerivAt φ φ' (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification (fun p ↦ (φ p : EReal)) G xBar yBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun (fun p ↦ (φ p : EReal)) G) xBar =
      {φ'.comp (ContinuousLinearMap.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative G xBar yBar
          (φ'.comp (ContinuousLinearMap.inr ℝ X Y)) :=
  Subset.antisymm
    (frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff hyBar
      (mem_upperFrechetSubdiff_coe_of_hasFDerivAt hφ))
    (add_regularCoderivative_subset_frechetSubdiff_marginalFun hyBar hqual
      ((clm_prod_eta φ').symm ▸ hφ.mem_frechetSubdiff))

/-- **Exact singular regular subdifferential formula for marginal functions with differentiable
real-valued costs (`HasFDerivAt` form)**: if $\bar{y} \in M(\bar{x})$,
$\varphi : X \times Y \to \mathbb{R}$ has Fréchet derivative $\varphi'$ at $(\bar{x}, \bar{y})$,
and `SatisfiesMarginalLowerQualification` holds, then
$\widehat{\partial}^\infty \mu(\bar{x}) = \widehat{D}^* G(\bar{x}, \bar{y})(0)$. -/
theorem frechetSingularSubdiff_marginalFun_coe_eq_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap (fun p ↦ (φ p : EReal)) G xBar)
    (hφ : HasFDerivAt φ φ' (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification (fun p ↦ (φ p : EReal)) G xBar yBar) :
    frechetSingularSubdiff (marginalFun (fun p ↦ (φ p : EReal)) G) xBar =
      VariationalAnalysis.regularCoderivative G xBar yBar 0 :=
  frechetSingularSubdiff_marginalFun_eq_regularCoderivative_zero hyBar
    (isERealCalmAt_coe_of_hasFDerivAt hφ) hqual

/-- **Exact regular subdifferential formula for marginal functions with differentiable real-valued
costs (`DifferentiableAt` form)**. -/
theorem frechetSubdiff_marginalFun_coe_eq_of_differentiableAt
    {φ : X × Y → ℝ} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap (fun p ↦ (φ p : EReal)) G xBar)
    (hφ : DifferentiableAt ℝ φ (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification (fun p ↦ (φ p : EReal)) G xBar yBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun (fun p ↦ (φ p : EReal)) G) xBar =
      {(fderiv ℝ φ (xBar, yBar)).comp (ContinuousLinearMap.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative G xBar yBar
          ((fderiv ℝ φ (xBar, yBar)).comp (ContinuousLinearMap.inr ℝ X Y)) :=
  frechetSubdiff_marginalFun_coe_eq_of_hasFDerivAt hyBar hφ.hasFDerivAt hqual

/-- **Exact singular regular subdifferential formula for marginal functions with differentiable
real-valued costs (`DifferentiableAt` form)**. -/
theorem frechetSingularSubdiff_marginalFun_coe_eq_of_differentiableAt
    {φ : X × Y → ℝ} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap (fun p ↦ (φ p : EReal)) G xBar)
    (hφ : DifferentiableAt ℝ φ (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification (fun p ↦ (φ p : EReal)) G xBar yBar) :
    frechetSingularSubdiff (marginalFun (fun p ↦ (φ p : EReal)) G) xBar =
      VariationalAnalysis.regularCoderivative G xBar yBar 0 :=
  frechetSingularSubdiff_marginalFun_coe_eq_of_hasFDerivAt hyBar hφ.hasFDerivAt hqual

/-- **Exact regular subdifferential formula for marginal functions with differentiable
extended-real costs (`HasFDerivAt` form)**: if $\bar{y} \in M(\bar{x})$, $\varphi$ is finite in a
neighborhood of $(\bar{x}, \bar{y})$, `fun p ↦ (φ p).toReal` has Fréchet derivative $\varphi'$ at
$(\bar{x}, \bar{y})$, and `SatisfiesMarginalLowerQualification φ G xBar yBar` holds, then
$\widehat{\partial} \mu(\bar{x}) = \varphi'_X + \widehat{D}^* G(\bar{x}, \bar{y})(\varphi'_Y)$. -/
theorem frechetSubdiff_marginalFun_eq_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hfin : ∀ᶠ p in 𝓝 (xBar, yBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar =
      {φ'.comp (ContinuousLinearMap.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative G xBar yBar
          (φ'.comp (ContinuousLinearMap.inr ℝ X Y)) := by
  have hev : (fun p ↦ ((φ p).toReal : EReal)) =ᶠ[𝓝 (xBar, yBar)] φ :=
    hfin.mono fun p ⟨hb, ht⟩ ↦ EReal.coe_toReal ht hb
  have hup : φ' ∈ upperFrechetSubdiff φ (xBar, yBar) :=
    upperFrechetSubdiff_congr_of_eventuallyEq hev ▸ mem_upperFrechetSubdiff_coe_of_hasFDerivAt hφ
  have hlow : φ' ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar) :=
    frechetSubdiff_congr_eventuallyEq hev ▸ hφ.mem_frechetSubdiff
  exact Subset.antisymm
    (frechetSubdiff_marginalFun_subset_of_mem_upperFrechetSubdiff hyBar hup)
    (add_regularCoderivative_subset_frechetSubdiff_marginalFun hyBar hqual
      ((clm_prod_eta φ').symm ▸ hlow))

/-- **Exact singular regular subdifferential formula for marginal functions with differentiable
extended-real costs (`HasFDerivAt` form)**. -/
theorem frechetSingularSubdiff_marginalFun_eq_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hfin : ∀ᶠ p in 𝓝 (xBar, yBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    frechetSingularSubdiff (marginalFun φ G) xBar =
      VariationalAnalysis.regularCoderivative G xBar yBar 0 :=
  frechetSingularSubdiff_marginalFun_eq_regularCoderivative_zero hyBar
    (isERealCalmAt_of_hasFDerivAt_toReal hfin hφ) hqual

/-- **Exact regular subdifferential formula for marginal functions with differentiable
extended-real costs (`DifferentiableAt` form)**. -/
theorem frechetSubdiff_marginalFun_eq_of_differentiableAt_toReal
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hfin : ∀ᶠ p in 𝓝 (xBar, yBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : DifferentiableAt ℝ (fun p ↦ (φ p).toReal) (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar =
      {(fderiv ℝ (fun p ↦ (φ p).toReal) (xBar, yBar)).comp (ContinuousLinearMap.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative G xBar yBar
          ((fderiv ℝ (fun p ↦ (φ p).toReal) (xBar, yBar)).comp (ContinuousLinearMap.inr ℝ X Y)) :=
  frechetSubdiff_marginalFun_eq_of_hasFDerivAt_toReal hyBar hfin hφ.hasFDerivAt hqual

/-- **Exact singular regular subdifferential formula for marginal functions with differentiable
extended-real costs (`DifferentiableAt` form)**. -/
theorem frechetSingularSubdiff_marginalFun_eq_of_differentiableAt_toReal
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hfin : ∀ᶠ p in 𝓝 (xBar, yBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : DifferentiableAt ℝ (fun p ↦ (φ p).toReal) (xBar, yBar))
    (hqual : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    frechetSingularSubdiff (marginalFun φ G) xBar =
      VariationalAnalysis.regularCoderivative G xBar yBar 0 :=
  frechetSingularSubdiff_marginalFun_eq_of_hasFDerivAt_toReal hyBar hfin hφ.hasFDerivAt hqual

end DifferentiableCosts

/-! ### Section 2: Equalities Under Nearly-Isolated Calmness Without Selection -/

section NearlyIsolatedCalmnessExample

/-- Benchmark smooth cost $\varphi(x, y) := (x - y^2)^2$ on $\mathbb{R} \times \mathbb{R}$. -/
def example42Phi (p : ℝ × ℝ) : EReal := (((p.1 - p.2 ^ 2) ^ 2 : ℝ) : EReal)

theorem example42Phi_def (p : ℝ × ℝ) :
    example42Phi p = (((p.1 - p.2 ^ 2) ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem example42Phi_apply (x y : ℝ) :
    example42Phi (x, y) = (((x - y ^ 2) ^ 2 : ℝ) : EReal) := rfl

/-- Benchmark constraint multifunction $G(0) := \mathbb{R}$ and $G(x) := \emptyset$ for
$x \ne 0$. -/
noncomputable def example42G (x : ℝ) : Set ℝ := if x = 0 then Set.univ else ∅

theorem example42G_def (x : ℝ) : example42G x = if x = 0 then Set.univ else ∅ := rfl

@[simp, grind =]
theorem example42G_zero : example42G 0 = Set.univ := by simp [example42G_def]

theorem example42G_of_ne_zero {x : ℝ} (hx : x ≠ 0) : example42G x = ∅ := by
  simp [example42G_def, hx]

/-- The marginal function of `(example42Phi, example42G)` equals $0$ at $0$ and $\top$ for
$x \ne 0$. -/
theorem example42_marginalFun_apply (x : ℝ) :
    marginalFun example42Phi example42G x = if x = 0 then 0 else ⊤ := by
  by_cases hx : x = 0
  · subst hx; rw [ite_eq_left rfl]
    refine le_antisymm
      ((marginalFun_le_of_mem (y := (0 : ℝ)) (by simp)).trans_eq (by simp))
      (le_marginalFun_iff.2 fun y _ ↦ ?_)
    rw [example42Phi_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  · rw [ite_eq_right hx, marginalFun_of_empty _ (example42G_of_ne_zero hx)]

/-- The solution map of `(example42Phi, example42G)` equals $\{0\}$ at $0$ and $\emptyset$ for
$x \ne 0$. -/
theorem example42_solutionMap_apply (x : ℝ) :
    solutionMap example42Phi example42G x = if x = 0 then {0} else ∅ := by
  by_cases hx : x = 0
  · subst hx; rw [ite_eq_left rfl]; ext y
    rw [mem_solutionMap_iff, example42G_zero, example42_marginalFun_apply, ite_eq_left rfl,
      example42Phi_apply, ← EReal.coe_zero, EReal.coe_eq_coe_iff, mem_singleton_iff]
    simp only [mem_univ, true_and, zero_sub, even_two.neg_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff]
  · rw [ite_eq_right hx]
    exact subset_empty_iff.1 ((solutionMap_subset _ _ x).trans (example42G_of_ne_zero hx).le)

/-- At $\bar{x} = 0$, $\bar{y} = 0$ belongs to `solutionMap example42Phi example42G 0`. -/
theorem zero_mem_solutionMap_example42 : (0 : ℝ) ∈ solutionMap example42Phi example42G 0 := by
  rw [example42_solutionMap_apply, ite_eq_left rfl, mem_singleton_iff]

/-- `solutionMap example42Phi example42G` admits no neighborhood upper Lipschitzian selection on
`Set.univ` at $(0, 0)$ since $M(x) = \emptyset$ for all $x \ne 0$. -/
theorem not_hasUpperLipschitzSelectionOnAt_univ_example42 :
    ¬ HasUpperLipschitzSelectionOnAt (solutionMap example42Phi example42G) Set.univ 0 0 := by
  intro h
  rcases hasUpperLipschitzSelectionOnAt_iff.1 h with ⟨_, _, s, _, _, r, hr, hsel⟩
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r ∩ Set.univ := by
    refine ⟨Metric.mem_ball.2 ?_, trivial⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have hsx := hsel (r / 2) hmem
  rw [example42_solutionMap_apply, ite_eq_right (half_pos hr).ne'] at hsx
  exact hsx

/-- `example42G` is semilocally nearly-isolated calm at $(0, 0)$ for every modulus $L > 0$. -/
theorem isSemilocallyNearlyIsolatedCalmAtWith_example42G {L : ℝ} (hL : 0 < L) :
    IsSemilocallyNearlyIsolatedCalmAtWith example42G 0 0 L :=
  isSemilocallyNearlyIsolatedCalmAtWith_iff.2 ⟨by simp, hL, 1, zero_lt_one,
    fun _ _ hne y hy ↦ False.elim (notMem_empty y (example42G_of_ne_zero hne ▸ hy))⟩

/-- `example42G` is semilocally nearly-isolated calm at $(0, 0)$. -/
theorem isSemilocallyNearlyIsolatedCalmAt_example42G :
    IsSemilocallyNearlyIsolatedCalmAt example42G 0 0 :=
  isSemilocallyNearlyIsolatedCalmAt_iff.2
    ⟨1, zero_lt_one, isSemilocallyNearlyIsolatedCalmAtWith_example42G zero_lt_one⟩

/-- The real-valued cost $(x, y) \mapsto (x - y^2)^2$ has Fréchet derivative $0$ at $(0, 0)$. -/
theorem hasFDerivAt_example42Phi_zero :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 - p.2 ^ 2) ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.2 ⟨min 1 (ε / 4), lt_min zero_lt_one (by positivity),
    fun {p} hp ↦ ?_⟩
  have hp0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  rw [hp0, dist_zero_right] at hp
  have hp1 : ‖p‖ ≤ 1 := (hp.trans_le (min_le_left _ _)).le
  have hpε : ‖p‖ ≤ ε / 4 := (hp.trans_le (min_le_right _ _)).le
  have hx : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
  have hy2 : p.2 ^ 2 ≤ ‖p‖ := by nlinarith [abs_le.1 hy, norm_nonneg p]
  have hsq : (p.1 - p.2 ^ 2) ^ 2 ≤ 4 * ‖p‖ ^ 2 := by nlinarith [abs_le.1 hx, sq_nonneg p.2]
  rw [hp0, sub_zero, zero_apply, sub_zero, show ((0 : ℝ × ℝ).1 - (0 : ℝ × ℝ).2 ^ 2) ^ 2 = 0 by
    norm_num, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p.1 - p.2 ^ 2))]
  nlinarith [norm_nonneg p]

/-- Regular coderivative of `example42G` at $(0, 0)$ and $y^* = 0$: $\widehat{D}^* G(0, 0)(0) =
\mathbb{R}^*$. -/
theorem regularCoderivative_example42G_zero :
    VariationalAnalysis.regularCoderivative example42G 0 0 0 = Set.univ := by
  have hgraph : SetValuedMap.graph example42G = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, y⟩; by_cases hx : x = 0 <;> simp [SetValuedMap.mem_graph_iff, example42G_def, hx]
  ext xStar
  rw [VariationalAnalysis.mem_regularCoderivative_iff, hgraph,
    VariationalAnalysis.mem_frechetNormalCone_prod_iff,
    VariationalAnalysis.frechetNormalCone_singleton_self,
    VariationalAnalysis.frechetNormalCone_univ, ContinuousLinearMap.zero_comp, sub_zero]
  have hinr : (xStar.comp (.fst ℝ ℝ ℝ)).comp (.inr ℝ ℝ ℝ) = 0 := by ext; simp
  simp [hinr]

/-- Regular subdifferential of `marginalFun example42Phi example42G` at $0$ via the differentiable
marginal subdifferential theorem. -/
theorem frechetSubdiff_marginalFun_example42_zero_eq_coderivative :
    VariationalAnalysis.frechetSubdiff (marginalFun example42Phi example42G) 0 =
      VariationalAnalysis.regularCoderivative example42G 0 0 0 := by
  have h := frechetSubdiff_marginalFun_coe_eq_of_hasFDerivAt zero_mem_solutionMap_example42
    hasFDerivAt_example42Phi_zero
    isSemilocallyNearlyIsolatedCalmAt_example42G.satisfiesMarginalLowerQualification
  change VariationalAnalysis.frechetSubdiff (marginalFun example42Phi example42G) 0 = _ at h
  simpa using h

/-- Exact regular subdifferential of `marginalFun example42Phi example42G` at $0$:
$\widehat{\partial} \mu(0) = \mathbb{R}^*$. -/
theorem frechetSubdiff_marginalFun_example42_zero :
    VariationalAnalysis.frechetSubdiff (marginalFun example42Phi example42G) 0 = Set.univ := by
  rw [frechetSubdiff_marginalFun_example42_zero_eq_coderivative,
    regularCoderivative_example42G_zero]

/-- Singular regular subdifferential of `marginalFun example42Phi example42G` at $0$ via the
differentiable marginal subdifferential theorem. -/
theorem frechetSingularSubdiff_marginalFun_example42_zero_eq_coderivative :
    frechetSingularSubdiff (marginalFun example42Phi example42G) 0 =
      VariationalAnalysis.regularCoderivative example42G 0 0 0 :=
  frechetSingularSubdiff_marginalFun_coe_eq_of_hasFDerivAt zero_mem_solutionMap_example42
    hasFDerivAt_example42Phi_zero
    isSemilocallyNearlyIsolatedCalmAt_example42G.satisfiesMarginalLowerQualification

/-- Exact singular regular subdifferential of `marginalFun example42Phi example42G` at $0$:
$\widehat{\partial}^\infty \mu(0) = \mathbb{R}^*$. -/
theorem frechetSingularSubdiff_marginalFun_example42_zero :
    frechetSingularSubdiff (marginalFun example42Phi example42G) 0 = Set.univ := by
  rw [frechetSingularSubdiff_marginalFun_example42_zero_eq_coderivative,
    regularCoderivative_example42G_zero]

end NearlyIsolatedCalmnessExample

/-! ### Section 3: Equalities Without Nearly-Isolated Calmness or Selection -/

section WithoutQualificationExample

/-- Benchmark smooth cost $\varphi(x, y) := (x - y^2)^2$ for the full-fiber benchmark. -/
def example43Phi : ℝ × ℝ → EReal := example42Phi

theorem example43Phi_def : example43Phi = example42Phi := rfl

@[simp, grind =]
theorem example43Phi_apply (x y : ℝ) :
    example43Phi (x, y) = (((x - y ^ 2) ^ 2 : ℝ) : EReal) := rfl

/-- Constant full-space constraint multifunction $G(x) := \mathbb{R}$. -/
def example43G (_ : ℝ) : Set ℝ := Set.univ

theorem example43G_def (x : ℝ) : example43G x = Set.univ := rfl

@[simp, grind =]
theorem example43G_apply (x : ℝ) : example43G x = Set.univ := rfl

@[simp]
theorem dom_example43G : SetValuedMap.dom example43G = Set.univ := by
  ext x; simp [SetValuedMap.mem_dom_iff]

/-- The marginal function of `(example43Phi, example43G)` equals $0$ for $0 \le x$ and $x^2$ for
$x < 0$. -/
theorem example43_marginalFun_apply (x : ℝ) :
    marginalFun example43Phi example43G x = if 0 ≤ x then 0 else ((x ^ 2 : ℝ) : EReal) := by
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    refine le_antisymm ?_ (le_marginalFun_iff.2 fun y _ ↦ ?_)
    · refine (marginalFun_le_of_mem (y := Real.sqrt x) (by simp)).trans_eq ?_
      rw [example43Phi_apply, Real.sq_sqrt hx, sub_self, zero_pow two_ne_zero, EReal.coe_zero]
    · rw [example43Phi_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  · rw [ite_eq_right hx]
    have hx_neg : x < 0 := lt_of_not_ge hx
    refine le_antisymm
      ((marginalFun_le_of_mem (y := (0 : ℝ)) (by simp)).trans_eq (by simp))
      (le_marginalFun_iff.2 fun y _ ↦ ?_)
    rw [example43Phi_apply, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg y]

/-- The solution map of `(example43Phi, example43G)` equals $\{y \mid y^2 = x\}$ for $0 \le x$ and
$\{0\}$ for $x < 0$. -/
theorem example43_solutionMap_apply (x : ℝ) :
    solutionMap example43Phi example43G x =
      if 0 ≤ x then {y : ℝ | y ^ 2 = x} else {0} := by
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]; ext y
    simp only [mem_solutionMap_iff, example43G_apply, example43_marginalFun_apply, ite_eq_left hx,
      example43Phi_apply, ← EReal.coe_zero, EReal.coe_eq_coe_iff, mem_univ, true_and, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, sub_eq_zero, Set.mem_ofPred_eq]
    exact eq_comm
  · rw [ite_eq_right hx]
    have hx_neg : x < 0 := lt_of_not_ge hx
    ext y
    simp only [mem_solutionMap_iff, example43G_apply, example43_marginalFun_apply,
      ite_eq_right hx, example43Phi_apply, EReal.coe_eq_coe_iff, mem_singleton_iff, mem_univ,
      true_and]
    refine ⟨fun h ↦ ?_, fun hy ↦ by subst hy; ring⟩
    have hfac : y ^ 2 * (y ^ 2 - 2 * x) = 0 := by
      calc y ^ 2 * (y ^ 2 - 2 * x) = (x - y ^ 2) ^ 2 - x ^ 2 := by ring
        _ = 0 := sub_eq_zero.2 h
    rcases mul_eq_zero.1 hfac with hy2 | hy2x
    · exact sq_eq_zero_iff.1 hy2
    · exfalso; linarith [sq_nonneg y]

/-- At $\bar{x} = 0$, $\bar{y} = 0$ belongs to `solutionMap example43Phi example43G 0`. -/
theorem zero_mem_solutionMap_example43 : (0 : ℝ) ∈ solutionMap example43Phi example43G 0 := by
  rw [example43_solutionMap_apply, ite_eq_left le_rfl, Set.mem_ofPred_eq]; norm_num

/-- `solutionMap example43Phi example43G` admits no upper Lipschitzian selection on
`SetValuedMap.dom example43G` at $(0, 0)$ since $|h(x)| = \sqrt{x}$ for $x > 0$. -/
theorem not_hasUpperLipschitzSelectionOnAt_example43 :
    ¬ HasUpperLipschitzSelectionOnAt
      (solutionMap example43Phi example43G) (SetValuedMap.dom example43G) 0 0 := by
  intro h
  rw [dom_example43G, hasUpperLipschitzSelectionOnAt_iff] at h
  rcases h with ⟨_, _, s, hcalm, hs0, r₂, hr₂, hsel⟩
  rcases isCalmOnAt_iff.1 hcalm with ⟨ℓ, hℓ0, hcalm_with⟩
  rcases isCalmOnAtWith_iff.1 hcalm_with with ⟨_, _, r₁, hr₁, hbd⟩
  let x : ℝ := min (min r₁ r₂ / 2) (1 / (2 * (ℓ + 1) ^ 2))
  have hx_pos : 0 < x := lt_min (half_pos (lt_min hr₁ hr₂)) (div_pos zero_lt_one (by positivity))
  have hx_lt_min : x < min r₁ r₂ := (min_le_left _ _).trans_lt (half_lt_self (lt_min hr₁ hr₂))
  have hx_r₁ : x ∈ Metric.ball (0 : ℝ) r₁ ∩ Set.univ := by
    refine ⟨Metric.mem_ball.2 ?_, trivial⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_min.trans_le (min_le_left _ _)
  have hx_r₂ : x ∈ Metric.ball (0 : ℝ) r₂ ∩ Set.univ := by
    refine ⟨Metric.mem_ball.2 ?_, trivial⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_min.trans_le (min_le_right _ _)
  have hsx_mem := hsel x hx_r₂
  rw [example43_solutionMap_apply, ite_eq_left hx_pos.le, Set.mem_ofPred_eq] at hsx_mem
  have hsx_bd := hbd x hx_r₁
  rw [hs0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos] at hsx_bd
  have hsq_bd : x ≤ (ℓ + 1) ^ 2 * x ^ 2 := by
    calc x = |s x| ^ 2 := by rw [sq_abs, hsx_mem]
      _ ≤ (ℓ * x) ^ 2 := sq_le_sq' (by nlinarith [abs_nonneg (s x)]) hsx_bd
      _ ≤ (ℓ + 1) ^ 2 * x ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left (min_le_right (min r₁ r₂ / 2) (1 / (2 * (ℓ + 1) ^ 2)))
    (sq_nonneg (ℓ + 1))
  have hcancel : (ℓ + 1) ^ 2 * (1 / (2 * (ℓ + 1) ^ 2)) = 1 / 2 := by
    field_simp [show (ℓ + 1) ≠ 0 by positivity]
  nlinarith

/-- `example43G` fails to be locally nearly-isolated calm at $(0, 0)$. -/
theorem not_isLocallyNearlyIsolatedCalmAt_example43G :
    ¬ IsLocallyNearlyIsolatedCalmAt example43G 0 0 := by
  intro h
  rcases isLocallyNearlyIsolatedCalmAt_iff.1 h with ⟨L, hL, hLC⟩
  rcases isLocallyNearlyIsolatedCalmAtWith_iff.1 hLC with ⟨_, _, γ, hγ, hbd⟩
  let u : ℝ := γ / (2 * (L + 1))
  have hu_pos : 0 < u := div_pos hγ (by positivity)
  have hy_eq : (L + 1) * u = γ / 2 := by dsimp [u]; field_simp [show L + 1 ≠ 0 by positivity]
  have hu_ball : u ∈ Metric.ball (0 : ℝ) γ :=
    Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; nlinarith)
  have hy_ball : (L + 1) * u ∈ example43G u ∩ Metric.ball (0 : ℝ) γ :=
    ⟨by simp, Metric.mem_ball.2 (by
      rw [Real.dist_eq, sub_zero, hy_eq, abs_of_pos (half_pos hγ)]; exact half_lt_self hγ)⟩
  have hineq := hbd u hu_ball hu_pos.ne' ((L + 1) * u) hy_ball
  rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu_pos,
    abs_of_pos (by positivity : 0 < (L + 1) * u)] at hineq
  linarith

/-- All three branches of `SatisfiesMarginalLowerQualification` fail for
`(example43Phi, example43G)` at $(0, 0)$. -/
theorem not_satisfiesMarginalLowerQualification_example43 :
    ¬ SatisfiesMarginalLowerQualification example43Phi example43G 0 0 := by
  rw [satisfiesMarginalLowerQualification_iff]
  rintro (hSL | ⟨hLC, _⟩ | hSel)
  · exact not_isLocallyNearlyIsolatedCalmAt_example43G hSL.isLocallyNearlyIsolatedCalmAt
  · exact not_isLocallyNearlyIsolatedCalmAt_example43G hLC
  · exact not_hasUpperLipschitzSelectionOnAt_example43 hSel

private lemma hasFDerivAt_example43MarginalReal_zero :
    HasFDerivAt (fun x : ℝ ↦ if 0 ≤ x then (0 : ℝ) else x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun {x} hx ↦ ?_⟩
  have hx_lt : |x| < ε := by simpa [Real.dist_eq] using hx
  rw [ite_eq_left (le_refl (0 : ℝ)), sub_zero, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_of_nonneg (sq_nonneg x), ← sq_abs]; nlinarith [abs_nonneg x]

private lemma marginalFun_example43_eq_coe :
    marginalFun example43Phi example43G =
      fun x : ℝ ↦ ((if 0 ≤ x then (0 : ℝ) else x ^ 2 : ℝ) : EReal) := by
  ext x; rw [example43_marginalFun_apply]; split_ifs <;> simp

/-- Regular coderivative of `example43G` at $(0, 0)$ and $y^* = 0$: $\widehat{D}^* G(0, 0)(0) =
\{0\}$. -/
theorem regularCoderivative_example43G_zero :
    VariationalAnalysis.regularCoderivative example43G 0 0 0 = {0} := by
  have hgraph : SetValuedMap.graph example43G = (Set.univ : Set (ℝ × ℝ)) := by
    ext ⟨x, y⟩; simp [SetValuedMap.mem_graph_iff]
  ext xStar
  rw [VariationalAnalysis.mem_regularCoderivative_iff, hgraph,
    VariationalAnalysis.frechetNormalCone_univ, ContinuousLinearMap.zero_comp, sub_zero,
    mem_singleton_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun t ↦ by simpa using DFunLike.congr_fun h (t, (0 : ℝ)),
    fun h ↦ by simp [h]⟩

/-- Exact regular subdifferential of `marginalFun example43Phi example43G` at $0$:
$\widehat{\partial} \mu(0) = \{0\}$. -/
theorem frechetSubdiff_marginalFun_example43_zero :
    VariationalAnalysis.frechetSubdiff (marginalFun example43Phi example43G) 0 = {0} := by
  rw [marginalFun_example43_eq_coe]
  exact hasFDerivAt_example43MarginalReal_zero.frechetSubdiff_coe_eq_singleton

/-- Exact singular regular subdifferential of `marginalFun example43Phi example43G` at $0$:
$\widehat{\partial}^\infty \mu(0) = \{0\}$. -/
theorem frechetSingularSubdiff_marginalFun_example43_zero :
    frechetSingularSubdiff (marginalFun example43Phi example43G) 0 = {0} := by
  rw [marginalFun_example43_eq_coe]
  exact frechetSingularSubdiff_eq_singleton_zero_of_isERealCalmAt
    (isERealCalmAt_coe_of_hasFDerivAt hasFDerivAt_example43MarginalReal_zero)

end WithoutQualificationExample

/-! ### Section 4: Marginal Functions with Nondifferentiable Costs -/

section NondifferentiableCosts

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Epigraphical normal-cone lifting for marginal functions**: when $\mu(\bar{x})$ is finite and
$\bar{y} \in M(\bar{x})$, every regular normal $\zeta \in \widehat{N}((\bar{x}, \mu(\bar{x}));
\mathrm{epi}\, \mu)$ lifts via $(x, y, r) \mapsto (x, r)$ into
$\widehat{N}((\bar{x}, \bar{y}, \varphi(\bar{x}, \bar{y}));
\mathrm{epi}\, \varphi \cap (\mathrm{gph}\, G \times \mathbb{R}))$. -/
theorem comp_prodMap_mem_frechetNormalCone_epigraphSet_inter
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar) {ζ : (X × ℝ) →L[ℝ] ℝ}
    (hζ : ζ ∈ VariationalAnalysis.frechetNormalCone
      (VariationalAnalysis.epigraphSet (marginalFun φ G))
      (xBar, (marginalFun φ G xBar).toReal)) :
    ζ.comp (ContinuousLinearMap.prodMap (.fst ℝ X Y) (.id ℝ ℝ)) ∈
      VariationalAnalysis.frechetNormalCone
        (VariationalAnalysis.epigraphSet φ ∩ (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ)))
        ((xBar, yBar), (φ (xBar, yBar)).toReal) := by
  obtain ⟨hyBarG, hφ_eq⟩ := mem_solutionMap_iff.1 hyBar
  have htr : (φ (xBar, yBar)).toReal = (marginalFun φ G xBar).toReal :=
    congrArg EReal.toReal hφ_eq
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hζ ⊢
  refine ⟨⟨VariationalAnalysis.mem_epigraphSet_iff.2
      (EReal.coe_toReal (hφ_eq ▸ htop) (hφ_eq ▸ hbot)).ge,
    ⟨SetValuedMap.mem_graph_iff.2 hyBarG, trivial⟩⟩, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hζ.2 ε hε
  refine ⟨δ, hδ, fun q hq hq_norm ↦ ?_⟩
  have hμ_le : marginalFun φ G q.1.1 ≤ (q.2 : EReal) :=
    (marginalFun_le_of_mem (SetValuedMap.mem_graph_iff.1 hq.2.1)).trans
      (VariationalAnalysis.mem_epigraphSet_iff.1 hq.1)
  have hproj_norm :
      ‖(q.1.1, q.2) - (xBar, (marginalFun φ G xBar).toReal)‖ ≤
        ‖q - ((xBar, yBar), (φ (xBar, yBar)).toReal)‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← htr]
    exact max_le ((norm_fst_le (q.1 - (xBar, yBar))).trans
      (norm_fst_le (q - ((xBar, yBar), (φ (xBar, yBar)).toReal))))
      (norm_snd_le (q - ((xBar, yBar), (φ (xBar, yBar)).toReal)))
  have hineq := hball (q.1.1, q.2) (VariationalAnalysis.mem_epigraphSet_iff.2 hμ_le)
    (hproj_norm.trans_lt hq_norm)
  have happly : (ζ.comp (ContinuousLinearMap.prodMap (.fst ℝ X Y) (.id ℝ ℝ)))
      (q - ((xBar, yBar), (φ (xBar, yBar)).toReal)) =
      ζ ((q.1.1, q.2) - (xBar, (marginalFun φ G xBar).toReal)) := by
    rw [ContinuousLinearMap.comp_apply]; congr 1; ext <;> simp [htr]
  rw [happly]
  exact hineq.trans (mul_le_mul_of_nonneg_left hproj_norm hε.le)

private lemma opNorm_comp_prodMap_fst_id_le (ζ : (X × ℝ) →L[ℝ] ℝ) :
    ‖ζ.comp (ContinuousLinearMap.prodMap (.fst ℝ X Y) (.id ℝ ℝ))‖ ≤ ‖ζ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ζ) fun q ↦
    (ζ.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      (max_le ((norm_fst_le q.1).trans (norm_fst_le q)) (norm_snd_le q)) (norm_nonneg ζ)

private lemma decompose_epigraphNormal_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    {η : (X × ℝ) →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.frechetNormalCone
      (VariationalAnalysis.epigraphSet (marginalFun φ G))
      (xBar, (marginalFun φ G xBar).toReal)) :
    ∃ ξC : ((X × Y) × ℝ) →L[ℝ] ℝ,
      ξC ∈ VariationalAnalysis.frechetNormalCone
        (VariationalAnalysis.epigraphSet φ) ((xBar, yBar), (φ (xBar, yBar)).toReal) ∧
      ξC ((0, 0), 1) = η (0, 1) ∧
      η.comp (.inl ℝ X ℝ) - (ξC.comp (.inl ℝ (X × Y) ℝ)).comp (.inl ℝ X Y) ∈
        VariationalAnalysis.regularCoderivative G xBar yBar
          ((ξC.comp (.inl ℝ (X × Y) ℝ)).comp (.inr ℝ X Y)) := by
  let C : Set ((X × Y) × ℝ) := VariationalAnalysis.epigraphSet φ
  let D : Set ((X × Y) × ℝ) := SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ)
  let z₀ : (X × Y) × ℝ := ((xBar, yBar), (φ (xBar, yBar)).toReal)
  have hw₀ : (xBar, (marginalFun φ G xBar).toReal) ∈
      VariationalAnalysis.epigraphSet (marginalFun φ G) :=
    VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_toReal htop hbot).ge
  rw [frechetNormalCone_epigraphSet_eq_biUnion_smul_frechetSubdiff_infDist hbot htop] at hη
  simp only [mem_iUnion, exists_prop] at hη
  obtain ⟨lam, hlam, ζμ, hζμ_dist, rfl⟩ := hη
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hw₀,
    mem_inter_iff, Metric.mem_closedBall, dist_zero_right] at hζμ_dist
  let ζLift := ζμ.comp (ContinuousLinearMap.prodMap (.fst ℝ X Y) (.id ℝ ℝ))
  rcases satisfiesMQC2_iff.1 hA1 with ⟨hz₀_CD, a, ha, hsub_mqc⟩
  have hζLift_dist : ζLift ∈ VariationalAnalysis.frechetSubdiff
      (fun q ↦ (Metric.infDist q (C ∩ D) : EReal)) z₀ := by
    rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hz₀_CD,
      mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨(opNorm_comp_prodMap_fst_id_le ζμ).trans hζμ_dist.1,
      comp_prodMap_mem_frechetNormalCone_epigraphSet_inter hbot htop hyBar hζμ_dist.2⟩
  obtain ⟨_, ⟨ζC, hζC_dist, rfl⟩, _, ⟨ζD, hζD_dist, rfl⟩, hLift_eq⟩ :=
    Set.mem_add.1 (hsub_mqc hζLift_dist)
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hz₀_CD.1] at hζC_dist
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hz₀_CD.2] at hζD_dist
  have hD_prod := VariationalAnalysis.mem_frechetNormalCone_prod_iff.1 hζD_dist.2
  have hζD_inr : ζD.comp (.inr ℝ (X × Y) ℝ) = 0 :=
    mem_singleton_iff.1 (VariationalAnalysis.frechetNormalCone_univ z₀.2 ▸ hD_prod.2)
  let c : ℝ := lam * a
  have hc_pos : 0 < c := mul_pos hlam ha
  let ξC : ((X × Y) × ℝ) →L[ℝ] ℝ := c • ζC
  let ξG : (X × Y) →L[ℝ] ℝ := c • (ζD.comp (.inl ℝ (X × Y) ℝ))
  have hrel : ∀ (p : X × Y) (r : ℝ), (lam • ζμ) (p.1, r) = ξC (p, r) + ξG p := fun p r ↦ by
    have hζD_split : ζD (p, r) = (ζD.comp (.inl ℝ (X × Y) ℝ)) p := by
      have hp : (p, r) = ContinuousLinearMap.inl ℝ (X × Y) ℝ p +
          ContinuousLinearMap.inr ℝ (X × Y) ℝ r := by ext <;> simp
      conv_lhs => rw [hp, map_add]
      rw [show ζD (ContinuousLinearMap.inr ℝ (X × Y) ℝ r) = 0 from DFunLike.congr_fun hζD_inr r,
        add_zero]; rfl
    have heval := DFunLike.congr_fun hLift_eq (p, r)
    change a * ζC (p, r) + a * ζD (p, r) = ζμ (p.1, r) at heval
    rw [hζD_split] at heval
    change lam * ζμ (p.1, r) = (lam * a) * ζC (p, r) + (lam * a) * (ζD.comp (.inl ℝ (X × Y) ℝ)) p
    rw [← heval]; ring
  refine ⟨ξC, VariationalAnalysis.smul_mem_frechetNormalCone hc_pos.le hζC_dist.2,
    by linarith [hrel (0, 0) 1, show ξG (0, 0) = 0 from map_zero ξG], ?_⟩
  rw [VariationalAnalysis.mem_regularCoderivative_iff]
  have hξG_eq : ((lam • ζμ).comp (.inl ℝ X ℝ) -
      (ξC.comp (.inl ℝ (X × Y) ℝ)).comp (.inl ℝ X Y)).comp (.fst ℝ X Y) -
      ((ξC.comp (.inl ℝ (X × Y) ℝ)).comp (.inr ℝ X Y)).comp (.snd ℝ X Y) = ξG := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have hxy : (x, y) = (x, (0 : Y)) + ((0 : X), y) := by ext <;> simp
    have hξG_add : ξG (x, y) = ξG (x, 0) + ξG (0, y) := by rw [hxy, map_add]
    change (lam • ζμ) (x, 0) - ξC ((x, 0), 0) - ξC ((0, y), 0) = ξG (x, y)
    linarith [hrel (x, 0) 0, hrel (0, y) 0, show (lam • ζμ) (0, 0) = 0 from map_zero (lam • ζμ)]
  exact hξG_eq ▸ VariationalAnalysis.smul_mem_frechetNormalCone hc_pos.le hD_prod.1

/-- **Upper regular subdifferential inclusion for marginal functions under `SatisfiesMQC2`**. -/
theorem frechetSubdiff_marginalFun_subset_iUnion_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal)) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar ⊆
      ⋃ ζ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y))) := by
  intro pStar hpStar
  have hφ_eq := apply_eq_marginalFun_of_mem_solutionMap hyBar
  obtain ⟨ξC, hξC_cone, hξC_vert, hcoderiv⟩ := decompose_epigraphNormal_of_mqc2 hbot htop hyBar hA1
    (epigraphLinear_mem_frechetNormalCone_of_mem_frechetSubdiff hpStar)
  let ζφ : (X × Y) →L[ℝ] ℝ := ξC.comp (.inl ℝ (X × Y) ℝ)
  have hξC_eq : ξC = VariationalAnalysis.epigraphLinear ζφ := by
    refine ContinuousLinearMap.ext fun ⟨p, r⟩ ↦ ?_
    have hpr : (p, r) = (p, (0 : ℝ)) + r • (((0 : X), (0 : Y)), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpr, map_add, map_smul, smul_eq_mul]
    rw [hξC_vert, VariationalAnalysis.epigraphLinear_apply,
      VariationalAnalysis.epigraphLinear_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, map_zero, ζφ]; ring
  have hζφ_mem : ζφ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar) :=
    mem_frechetSubdiff_of_epigraphLinear_mem_frechetNormalCone (hφ_eq ▸ hbot) (hφ_eq ▸ htop)
      (hξC_eq ▸ hξC_cone)
  have hp_inl : (VariationalAnalysis.epigraphLinear pStar).comp (.inl ℝ X ℝ) = pStar := by
    ext x; simp [VariationalAnalysis.epigraphLinear_apply]
  exact mem_iUnion₂.2 ⟨ζφ, hζφ_mem, mem_singleton_add_iff.2 (hp_inl ▸ hcoderiv)⟩

/-- **Upper singular regular subdifferential inclusion for marginal functions under
`SatisfiesMQC2`**. -/
theorem frechetSingularSubdiff_marginalFun_subset_iUnion_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal)) :
    frechetSingularSubdiff (marginalFun φ G) xBar ⊆
      ⋃ ζ ∈ frechetSingularSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y))) := by
  intro pStar hpStar
  have hφ_eq := apply_eq_marginalFun_of_mem_solutionMap hyBar
  obtain ⟨ξC, hξC_cone, hξC_vert, hcoderiv⟩ := decompose_epigraphNormal_of_mqc2 hbot htop hyBar hA1
    (mem_frechetSingularSubdiff_iff.1 hpStar).2.2
  let ζφ : (X × Y) →L[ℝ] ℝ := ξC.comp (.inl ℝ (X × Y) ℝ)
  have hξC_eq : ξC = ζφ.comp (.fst ℝ (X × Y) ℝ) := by
    refine ContinuousLinearMap.ext fun ⟨p, r⟩ ↦ ?_
    have hpr : (p, r) = (p, (0 : ℝ)) + r • (((0 : X), (0 : Y)), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpr, map_add, map_smul, smul_eq_mul]
    rw [hξC_vert]; simp [ζφ]
  have hζφ_mem : ζφ ∈ frechetSingularSubdiff φ (xBar, yBar) :=
    mem_frechetSingularSubdiff_iff.2 ⟨hφ_eq ▸ hbot, hφ_eq ▸ htop, hξC_eq ▸ hξC_cone⟩
  have hp_inl : (pStar.comp (.fst ℝ X ℝ)).comp (.inl ℝ X ℝ) = pStar := by ext x; simp
  exact mem_iUnion₂.2 ⟨ζφ, hζφ_mem, mem_singleton_add_iff.2 (hp_inl ▸ hcoderiv)⟩

/-- **Exact regular subdifferential formula for marginal functions with nondifferentiable costs**:
under finiteness of $\mu(\bar{x})$, $\bar{y} \in M(\bar{x})$, `SatisfiesMQC2`, and
`SatisfiesMarginalLowerQualification`, $\widehat{\partial} \mu(\bar{x}) =
\bigcup_{\zeta \in \widehat{\partial} \varphi(\bar{x}, \bar{y})}
(\zeta_X + \widehat{D}^* G(\bar{x}, \bar{y})(\zeta_Y))$. -/
theorem frechetSubdiff_marginalFun_eq_iUnion_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (hA2 : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar =
      ⋃ ζ ∈ VariationalAnalysis.frechetSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y))) :=
  Subset.antisymm (frechetSubdiff_marginalFun_subset_iUnion_of_mqc2 hbot htop hyBar hA1)
    (iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun hyBar hA2)

/-- **Exact singular regular subdifferential formula for marginal functions with nondifferentiable
costs**: under finiteness of $\mu(\bar{x})$, $\bar{y} \in M(\bar{x})$, `SatisfiesMQC2`, and
`SatisfiesMarginalLowerQualification`, $\widehat{\partial}^\infty \mu(\bar{x}) =
\bigcup_{\zeta \in \widehat{\partial}^\infty \varphi(\bar{x}, \bar{y})}
(\zeta_X + \widehat{D}^* G(\bar{x}, \bar{y})(\zeta_Y))$. -/
theorem frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (hA2 : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    frechetSingularSubdiff (marginalFun φ G) xBar =
      ⋃ ζ ∈ frechetSingularSubdiff φ (xBar, yBar),
        ({ζ.comp (ContinuousLinearMap.inl ℝ X Y)} +
          VariationalAnalysis.regularCoderivative G xBar yBar
            (ζ.comp (ContinuousLinearMap.inr ℝ X Y))) :=
  Subset.antisymm (frechetSingularSubdiff_marginalFun_subset_iUnion_of_mqc2 hbot htop hyBar hA1)
    (iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun hyBar hA2)

/-- Pair-indexed form of the exact regular subdifferential formula for nondifferentiable costs. -/
theorem frechetSubdiff_marginalFun_eq_biUnion_pairs_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (hA2 : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar =
      ⋃ (xStar : X →L[ℝ] ℝ) (yStar : Y →L[ℝ] ℝ)
        (_ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈
          VariationalAnalysis.frechetSubdiff φ (xBar, yBar)),
        ({xStar} + VariationalAnalysis.regularCoderivative G xBar yBar yStar) := by
  rw [frechetSubdiff_marginalFun_eq_iUnion_of_mqc2 hbot htop hyBar hA1 hA2]
  ext uStar; simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨ζ, hζ, hu⟩ ↦ ⟨ζ.comp (.inl ℝ X Y), ζ.comp (.inr ℝ X Y),
      (clm_prod_eta ζ).symm ▸ hζ, hu⟩,
    fun ⟨xStar, yStar, hφ, hu⟩ ↦ ⟨xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y), hφ, ?_⟩⟩
  rwa [clm_pair_comp_inl, clm_pair_comp_inr]

/-- Pair-indexed form of the exact singular regular subdifferential formula for nondifferentiable
costs. -/
theorem frechetSingularSubdiff_marginalFun_eq_biUnion_pairs_of_mqc2
    {φ : X × Y → EReal} {G : X → Set Y} {xBar : X} {yBar : Y}
    (hbot : marginalFun φ G xBar ≠ ⊥) (htop : marginalFun φ G xBar ≠ ⊤)
    (hyBar : yBar ∈ solutionMap φ G xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet φ) (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (hA2 : SatisfiesMarginalLowerQualification φ G xBar yBar) :
    frechetSingularSubdiff (marginalFun φ G) xBar =
      ⋃ (xStar : X →L[ℝ] ℝ) (yStar : Y →L[ℝ] ℝ)
        (_ : xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y) ∈
          frechetSingularSubdiff φ (xBar, yBar)),
        ({xStar} + VariationalAnalysis.regularCoderivative G xBar yBar yStar) := by
  rw [frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2 hbot htop hyBar hA1 hA2]
  ext uStar; simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨ζ, hζ, hu⟩ ↦ ⟨ζ.comp (.inl ℝ X Y), ζ.comp (.inr ℝ X Y),
      (clm_prod_eta ζ).symm ▸ hζ, hu⟩,
    fun ⟨xStar, yStar, hφ, hu⟩ ↦ ⟨xStar.comp (.fst ℝ X Y) + yStar.comp (.snd ℝ X Y), hφ, ?_⟩⟩
  rwa [clm_pair_comp_inl, clm_pair_comp_inr]

end NondifferentiableCosts

/-! ### Section 5: Subgradient Calculations for Convex Marginal Functions -/

section ConvexMarginalExample

/-- Indicator objective $f : \mathbb{R}^2 \to \overline{\mathbb{R}}$ on `EuclideanSpace ℝ (Fin 2)`
equal to $0$ at $0$ and $\top$ elsewhere. -/
noncomputable def example45F (y : EuclideanSpace ℝ (Fin 2)) : EReal := if y = 0 then 0 else ⊤

theorem example45F_def (y : EuclideanSpace ℝ (Fin 2)) :
    example45F y = if y = 0 then 0 else ⊤ := rfl

@[simp, grind =]
theorem example45F_zero : example45F 0 = 0 := by simp [example45F_def]

theorem example45F_of_ne_zero {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) : example45F y = ⊤ := by
  simp [example45F_def, hy]

/-- Convex-ray fiber multifunction $G(0) := \mathbb{R}_+ \times \{0\}$ and $G(x) := \emptyset$ for
$x \ne 0$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example45G (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if x = 0 then {y | 0 ≤ y 0 ∧ y 1 = 0} else ∅

theorem example45G_def (x : EuclideanSpace ℝ (Fin 2)) :
    example45G x = if x = 0 then {y | 0 ≤ y 0 ∧ y 1 = 0} else ∅ := rfl

@[simp, grind =]
theorem example45G_zero : example45G 0 = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ y 1 = 0} := by
  simp [example45G_def]

theorem example45G_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : example45G x = ∅ := by
  simp [example45G_def, hx]

/-- Extended-real cost $\varphi(x, y) := f(y)$ on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example45Phi
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EReal := example45F p.2

theorem example45Phi_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    example45Phi p = example45F p.2 := rfl

@[simp, grind =]
theorem example45Phi_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    example45Phi (x, y) = example45F y := rfl

/-- The marginal function of `(example45Phi, example45G)` equals $0$ at $0$ and $\top$ for
$x \ne 0$. -/
theorem example45_marginalFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    marginalFun example45Phi example45G x = if x = 0 then 0 else ⊤ := by
  by_cases hx : x = 0
  · subst hx; rw [ite_eq_left rfl]
    refine le_antisymm
      ((marginalFun_le_of_mem (y := (0 : EuclideanSpace ℝ (Fin 2))) (by simp)).trans_eq (by simp))
      (le_marginalFun_iff.2 fun y _ ↦ ?_)
    rw [example45Phi_apply]; by_cases hy : y = 0 <;> simp [hy, example45F_def]
  · rw [ite_eq_right hx, marginalFun_of_empty _ (example45G_of_ne_zero hx)]

/-- The epigraph of `marginalFun example45Phi example45G` is convex. -/
theorem convex_epigraphSet_marginalFun_example45 :
    Convex ℝ (VariationalAnalysis.epigraphSet (marginalFun example45Phi example45G)) := by
  have heq : VariationalAnalysis.epigraphSet (marginalFun example45Phi example45G) =
      ({0} : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨x, r⟩
    rw [VariationalAnalysis.mem_epigraphSet_iff, example45_marginalFun_apply, mem_prod,
      mem_singleton_iff, mem_Ici]
    by_cases hx : x = 0 <;> simp [hx, ← EReal.coe_zero]
  exact heq ▸ (convex_singleton 0).prod (convex_Ici 0)

/-- The solution map of `(example45Phi, example45G)` equals $\{0\}$ at $0$ and $\emptyset$ for
$x \ne 0$. -/
theorem example45_solutionMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    solutionMap example45Phi example45G x = if x = 0 then {0} else ∅ := by
  by_cases hx : x = 0
  · subst hx; rw [ite_eq_left rfl]; ext y
    rw [mem_solutionMap_iff, example45G_zero, example45_marginalFun_apply, ite_eq_left rfl,
      example45Phi_apply, mem_singleton_iff]
    by_cases hy : y = 0 <;> simp [hy, example45F_def]
  · rw [ite_eq_right hx]
    exact subset_empty_iff.1 ((solutionMap_subset _ _ x).trans (example45G_of_ne_zero hx).le)

/-- At $\bar{x} = 0$, $\bar{y} = 0$ belongs to `solutionMap example45Phi example45G 0`. -/
theorem zero_mem_solutionMap_example45 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ solutionMap example45Phi example45G 0 := by
  rw [example45_solutionMap_apply, ite_eq_left rfl, mem_singleton_iff]

/-- `solutionMap example45Phi example45G` admits no neighborhood upper Lipschitzian selection on
`Set.univ` at $(0, 0)$. -/
theorem not_hasUpperLipschitzSelectionOnAt_univ_example45 :
    ¬ HasUpperLipschitzSelectionOnAt (solutionMap example45Phi example45G) Set.univ 0 0 := by
  intro h
  rcases hasUpperLipschitzSelectionOnAt_iff.1 h with ⟨_, _, s, _, _, r, hr, hsel⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x : EuclideanSpace ℝ (Fin 2) := (r / 2) • e₀
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have h1 : x 0 = 0 := by simp [hx0]
    have h2 : x 0 = r / 2 := by simp [x, e₀]
    linarith [half_pos hr]
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ∩ Set.univ := by
    refine ⟨Metric.mem_ball.2 ?_, trivial⟩
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he₀, mul_one]
    exact half_lt_self hr
  have hsx := hsel x hx_mem
  rw [example45_solutionMap_apply, ite_eq_right hx_ne] at hsx
  exact hsx

private abbrev Eucl2 := EuclideanSpace ℝ (Fin 2)

private def projExample45C : ((Eucl2 × Eucl2) × ℝ) →L[ℝ] ((Eucl2 × Eucl2) × ℝ) :=
  ContinuousLinearMap.prodMap
    ((ContinuousLinearMap.inr ℝ Eucl2 Eucl2).comp (.snd ℝ Eucl2 Eucl2)) (.id ℝ ℝ)

private def projExample45D : ((Eucl2 × Eucl2) × ℝ) →L[ℝ] ((Eucl2 × Eucl2) × ℝ) :=
  (ContinuousLinearMap.inl ℝ (Eucl2 × Eucl2) ℝ).comp
    ((ContinuousLinearMap.inl ℝ Eucl2 Eucl2).comp (.fst ℝ Eucl2 Eucl2) |>.comp
      (.fst ℝ (Eucl2 × Eucl2) ℝ))

private lemma projExample45_add (q : (Eucl2 × Eucl2) × ℝ) :
    projExample45C q + projExample45D q = q := by ext <;> simp [projExample45C, projExample45D]

private lemma norm_projExample45C_le (q : (Eucl2 × Eucl2) × ℝ) : ‖projExample45C q‖ ≤ ‖q‖ := by
  change max (max ‖(0 : Eucl2)‖ ‖q.1.2‖) ‖q.2‖ ≤ max (max ‖q.1.1‖ ‖q.1.2‖) ‖q.2‖
  rw [norm_zero, max_eq_right (norm_nonneg q.1.2)]
  exact max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)

private lemma norm_projExample45D_le (q : (Eucl2 × Eucl2) × ℝ) : ‖projExample45D q‖ ≤ ‖q‖ := by
  change max (max ‖q.1.1‖ ‖(0 : Eucl2)‖) ‖(0 : ℝ)‖ ≤ max (max ‖q.1.1‖ ‖q.1.2‖) ‖q.2‖
  rw [norm_zero, norm_zero, max_eq_left (norm_nonneg q.1.1), max_eq_left (norm_nonneg q.1.1)]
  exact (le_max_left _ _).trans (le_max_left _ _)

private lemma decompose_normal_example45 {ζ : ((Eucl2 × Eucl2) × ℝ) →L[ℝ] ℝ}
    (hζ : ζ ∈ VariationalAnalysis.frechetNormalCone
      (VariationalAnalysis.epigraphSet example45Phi ∩
        (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ))) 0) :
    ζ.comp projExample45C ∈
        VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet example45Phi) 0 ∧
      ζ.comp projExample45D ∈
        VariationalAnalysis.frechetNormalCone
          (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ)) 0 := by
  have hzC : (0 : (Eucl2 × Eucl2) × ℝ) ∈ VariationalAnalysis.epigraphSet example45Phi := by
    simp [example45Phi_def]
  have hzD : (0 : (Eucl2 × Eucl2) × ℝ) ∈ SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ) := by
    simp
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hζ
  refine ⟨VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.2 ⟨hzC, fun ε hε ↦ ?_⟩,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.2 ⟨hzD, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := hζ.2 ε hε
    refine ⟨δ, hδ, fun q hq hq_norm ↦ ?_⟩
    rw [sub_zero] at hq_norm ⊢
    rw [VariationalAnalysis.mem_epigraphSet_iff, example45Phi_def] at hq
    have hy0 : q.1.2 = 0 := by
      by_contra hne
      exact EReal.coe_ne_top q.2 (top_le_iff.1 (example45F_of_ne_zero hne ▸ hq))
    have hproj_mem : projExample45C q ∈ VariationalAnalysis.epigraphSet example45Phi ∩
        (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ)) :=
      ⟨VariationalAnalysis.mem_epigraphSet_iff.2 (by simpa [projExample45C, hy0] using hq),
        ⟨by simp [projExample45C, hy0], trivial⟩⟩
    have hineq := hball (projExample45C q) hproj_mem
      (by rw [sub_zero]; exact (norm_projExample45C_le q).trans_lt hq_norm)
    rw [sub_zero] at hineq
    exact hineq.trans (mul_le_mul_of_nonneg_left (norm_projExample45C_le q) hε.le)
  · refine ⟨1, zero_lt_one, fun q hq _ ↦ ?_⟩
    rw [sub_zero]
    have hx0 : q.1.1 = 0 := by
      by_contra hne
      exact notMem_empty q.1.2 (example45G_of_ne_zero hne ▸ SetValuedMap.mem_graph_iff.1 hq.1)
    have hp0 : projExample45D q = 0 := by ext <;> simp [projExample45D, hx0]
    rw [ContinuousLinearMap.comp_apply, hp0, map_zero]; positivity

/-- Exact normal-cone sum identity at $((0, 0), 0)$ for `example45Phi` and `example45G`. -/
theorem frechetNormalCone_example45_inter_eq_add :
    VariationalAnalysis.frechetNormalCone
        (VariationalAnalysis.epigraphSet example45Phi ∩
          (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ))) ((0, 0), 0) =
      VariationalAnalysis.frechetNormalCone
          (VariationalAnalysis.epigraphSet example45Phi) ((0, 0), 0) +
        VariationalAnalysis.frechetNormalCone
          (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ)) ((0, 0), 0) := by
  have hz0 : (((0 : Eucl2), (0 : Eucl2)), (0 : ℝ)) = 0 := rfl
  rw [hz0]
  refine Subset.antisymm (fun ζ hζ ↦ ?_) ?_
  · obtain ⟨hC, hD⟩ := decompose_normal_example45 hζ
    refine ⟨ζ.comp projExample45C, hC, ζ.comp projExample45D, hD,
      ContinuousLinearMap.ext fun q ↦ ?_⟩
    change ζ (projExample45C q) + ζ (projExample45D q) = ζ q
    rw [← map_add, projExample45_add]
  · rintro _ ⟨ζ₁, h₁, ζ₂, h₂, rfl⟩
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at h₁ h₂ ⊢
    refine ⟨⟨h₁.1, h₂.1⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hnorm ↦ ?_⟩
    have hq₁ := hb₁ q hq.1 (hnorm.trans_le (min_le_left _ _))
    have hq₂ := hb₂ q hq.2 (hnorm.trans_le (min_le_right _ _))
    change ζ₁ (q - 0) + ζ₂ (q - 0) ≤ ε * ‖q - 0‖
    linarith

/-- `SatisfiesMQC2` holds for `VariationalAnalysis.frechetSubdiff`, `epigraphSet example45Phi`, and
`SetValuedMap.graph example45G ×ˢ Set.univ` at $((0, 0), \varphi(0, 0))$ with constant $a = 1$. -/
theorem satisfiesMQC2_example45 :
    SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet example45Phi)
      (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ))
      ((0, 0), (example45Phi (0, 0)).toReal) := by
  have hz0 : (((0 : Eucl2), (0 : Eucl2)), (example45Phi (0, 0)).toReal) = 0 := by ext <;> simp
  rw [hz0, satisfiesMQC2_iff]
  have hzC : (0 : (Eucl2 × Eucl2) × ℝ) ∈ VariationalAnalysis.epigraphSet example45Phi := by
    simp [example45Phi_def]
  have hzD : (0 : (Eucl2 × Eucl2) × ℝ) ∈ SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ) := by
    simp
  have hzCD : (0 : (Eucl2 × Eucl2) × ℝ) ∈ VariationalAnalysis.epigraphSet example45Phi ∩
      (SetValuedMap.graph example45G ×ˢ (Set.univ : Set ℝ)) := ⟨hzC, hzD⟩
  refine ⟨hzCD, 1, zero_lt_one, ?_⟩
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hzCD,
    frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hzC,
    frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hzD, one_smul, one_smul]
  rintro ζ ⟨hζ_ball, hζ_cone⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hζ_ball
  obtain ⟨hC_cone, hD_cone⟩ := decompose_normal_example45 hζ_cone
  have hC_norm : ‖ζ.comp projExample45C‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ζ) fun q ↦
      (ζ.le_opNorm (projExample45C q)).trans
        (mul_le_mul_of_nonneg_left (norm_projExample45C_le q) (norm_nonneg ζ))).trans hζ_ball
  have hD_norm : ‖ζ.comp projExample45D‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ζ) fun q ↦
      (ζ.le_opNorm (projExample45D q)).trans
        (mul_le_mul_of_nonneg_left (norm_projExample45D_le q) (norm_nonneg ζ))).trans hζ_ball
  refine ⟨ζ.comp projExample45C, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], hC_cone⟩,
    ζ.comp projExample45D, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], hD_cone⟩,
    ContinuousLinearMap.ext fun q ↦ ?_⟩
  change ζ (projExample45C q) + ζ (projExample45D q) = ζ q
  rw [← map_add, projExample45_add]

/-- `example45G` is semilocally nearly-isolated calm at $(0, 0)$ for every modulus $L > 0$. -/
theorem isSemilocallyNearlyIsolatedCalmAtWith_example45G {L : ℝ} (hL : 0 < L) :
    IsSemilocallyNearlyIsolatedCalmAtWith example45G 0 0 L :=
  isSemilocallyNearlyIsolatedCalmAtWith_iff.2 ⟨by simp, hL, 1, zero_lt_one,
    fun _ _ hne y hy ↦ False.elim (notMem_empty y (example45G_of_ne_zero hne ▸ hy))⟩

/-- `example45G` is semilocally nearly-isolated calm at $(0, 0)$. -/
theorem isSemilocallyNearlyIsolatedCalmAt_example45G :
    IsSemilocallyNearlyIsolatedCalmAt example45G 0 0 :=
  isSemilocallyNearlyIsolatedCalmAt_iff.2
    ⟨1, zero_lt_one, isSemilocallyNearlyIsolatedCalmAtWith_example45G zero_lt_one⟩

private lemma example45Phi_eq_charIndicator :
    example45Phi =
      VariationalAnalysis.charIndicator ((Set.univ : Set Eucl2) ×ˢ ({0} : Set Eucl2)) := by
  ext ⟨x, y⟩
  by_cases hy : y = 0
  · simp [hy, VariationalAnalysis.charIndicator_of_mem]
  · simp [hy, example45F_of_ne_zero hy, VariationalAnalysis.charIndicator_of_notMem]

/-- Regular subdifferential of `example45Phi` at $(0, 0)$:
$\widehat{\partial} \varphi(0, 0) = \{0_{\mathbb{R}^2}\} \times (\mathbb{R}^2)^*$. -/
theorem frechetSubdiff_example45Phi_zero :
    VariationalAnalysis.frechetSubdiff example45Phi (0, 0) =
      {ζ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ |
        ζ.comp (ContinuousLinearMap.inl ℝ
          (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) = 0} := by
  rw [example45Phi_eq_charIndicator, frechetSubdiff_charIndicator_eq_frechetNormalCone]
  ext ζ
  rw [VariationalAnalysis.mem_frechetNormalCone_prod_iff,
    VariationalAnalysis.frechetNormalCone_univ,
    VariationalAnalysis.frechetNormalCone_singleton_self, Set.mem_ofPred_eq]
  simp

/-- Singular regular subdifferential of `example45Phi` at $(0, 0)$:
$\widehat{\partial}^\infty \varphi(0, 0) = \{0_{\mathbb{R}^2}\} \times (\mathbb{R}^2)^*$. -/
theorem frechetSingularSubdiff_example45Phi_zero :
    frechetSingularSubdiff example45Phi (0, 0) =
      {ζ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ |
        ζ.comp (ContinuousLinearMap.inl ℝ
          (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) = 0} := by
  rw [example45Phi_eq_charIndicator, frechetSingularSubdiff_charIndicator_eq_frechetNormalCone]
  ext ζ
  rw [VariationalAnalysis.mem_frechetNormalCone_prod_iff,
    VariationalAnalysis.frechetNormalCone_univ,
    VariationalAnalysis.frechetNormalCone_singleton_self, Set.mem_ofPred_eq]
  simp

/-- Regular coderivative of `example45G` at $(0, 0)$: `Set.univ` when $0 \le y^*(e_0)$ and
$\emptyset$ otherwise, where $e_0 = (1, 0) \in \mathbb{R}^2$. -/
theorem regularCoderivative_example45G_zero (yStar : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    VariationalAnalysis.regularCoderivative example45G 0 0 yStar =
      if 0 ≤ yStar (EuclideanSpace.single 0 1) then Set.univ else ∅ := by
  let e₀ : Eucl2 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  split_ifs with hy0
  · ext xStar
    simp only [mem_univ, iff_true, VariationalAnalysis.mem_regularCoderivative_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
    refine ⟨by simp, fun ε hε ↦ ⟨1, zero_lt_one, fun p hp _ ↦ ?_⟩⟩
    rw [SetValuedMap.mem_graph_iff] at hp
    have hx0 : p.1 = 0 := by
      by_contra hne; rw [example45G_of_ne_zero hne] at hp; exact hp
    rw [hx0, example45G_zero, Set.mem_ofPred_eq] at hp
    have hy_eq : p.2 = (p.2 0) • e₀ := by
      ext i; fin_cases i <;> simp [e₀, hp.2]
    change xStar (p.1 - 0) - yStar (p.2 - 0) ≤ ε * ‖p - (0, 0)‖
    rw [hx0, sub_self, map_zero, sub_zero, hy_eq, map_smul, smul_eq_mul, zero_sub]
    have hmul : 0 ≤ p.2 0 * yStar e₀ := mul_nonneg hp.1 hy0
    exact (by linarith : -(p.2 0 * yStar e₀) ≤ 0).trans (by positivity)
  · push Not at hy0
    refine eq_empty_of_forall_notMem fun xStar hxStar ↦ ?_
    rw [VariationalAnalysis.mem_regularCoderivative_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hxStar
    let c : ℝ := -yStar e₀
    obtain ⟨δ, hδ, hball⟩ := hxStar.2 (c / 2) (half_pos (neg_pos.2 hy0))
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have hp_graph : ((0 : Eucl2), t • e₀) ∈ SetValuedMap.graph example45G := by
      rw [SetValuedMap.mem_graph_iff, example45G_zero, Set.mem_ofPred_eq]; simp [e₀, ht_pos.le]
    have hnorm : ‖((0 : Eucl2), t • e₀) - (0, 0)‖ = t := by
      rw [show ((0 : Eucl2), t • e₀) - (0, 0) = (0, t • e₀) from sub_zero _, Prod.norm_def,
        norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg ht_pos.le,
        he₀_norm, mul_one]
    have hineq := hball (0, t • e₀) hp_graph (by rw [hnorm]; exact half_lt_self hδ)
    change xStar (0 - 0) - yStar (t • e₀ - 0) ≤
      (c / 2) * ‖((0 : Eucl2), t • e₀) - (0, 0)‖ at hineq
    rw [sub_self, map_zero, sub_zero, map_smul, smul_eq_mul, hnorm] at hineq
    dsimp [c] at hineq; nlinarith

/-- Exact regular subdifferential of `marginalFun example45Phi example45G` at $0$, deduced via the
nondifferentiable marginal subdifferential theorem: $\widehat{\partial} \mu(0) =
(\mathbb{R}^2)^*$. -/
theorem frechetSubdiff_marginalFun_example45_zero :
    VariationalAnalysis.frechetSubdiff (marginalFun example45Phi example45G) 0 = Set.univ := by
  have h0 : marginalFun example45Phi example45G 0 = 0 := by
    rw [example45_marginalFun_apply, ite_eq_left rfl]
  rw [frechetSubdiff_marginalFun_eq_iUnion_of_mqc2 (h0 ▸ EReal.zero_ne_bot)
    (h0 ▸ EReal.zero_ne_top) zero_mem_solutionMap_example45 satisfiesMQC2_example45
    isSemilocallyNearlyIsolatedCalmAt_example45G.satisfiesMarginalLowerQualification]
  refine eq_univ_of_forall fun _ ↦ mem_iUnion₂.2 ⟨0, ?_, ?_⟩
  · rw [frechetSubdiff_example45Phi_zero, Set.mem_ofPred_eq, ContinuousLinearMap.zero_comp]
  · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
      regularCoderivative_example45G_zero, zero_apply, ite_eq_left le_rfl, mem_singleton_add_iff]
    exact trivial

/-- Exact singular regular subdifferential of `marginalFun example45Phi example45G` at $0$, deduced
via the nondifferentiable marginal subdifferential theorem:
$\widehat{\partial}^\infty \mu(0) = (\mathbb{R}^2)^*$. -/
theorem frechetSingularSubdiff_marginalFun_example45_zero :
    frechetSingularSubdiff (marginalFun example45Phi example45G) 0 = Set.univ := by
  have h0 : marginalFun example45Phi example45G 0 = 0 := by
    rw [example45_marginalFun_apply, ite_eq_left rfl]
  rw [frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2 (h0 ▸ EReal.zero_ne_bot)
    (h0 ▸ EReal.zero_ne_top) zero_mem_solutionMap_example45 satisfiesMQC2_example45
    isSemilocallyNearlyIsolatedCalmAt_example45G.satisfiesMarginalLowerQualification]
  refine eq_univ_of_forall fun _ ↦ mem_iUnion₂.2 ⟨0, ?_, ?_⟩
  · rw [frechetSingularSubdiff_example45Phi_zero, Set.mem_ofPred_eq, ContinuousLinearMap.zero_comp]
  · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
      regularCoderivative_example45G_zero, zero_apply, ite_eq_left le_rfl, mem_singleton_add_iff]
    exact trivial

end ConvexMarginalExample

end Papers.arxiv_2405_20737

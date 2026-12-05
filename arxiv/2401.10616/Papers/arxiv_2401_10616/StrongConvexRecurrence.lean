module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.Defs

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import Papers.arxiv_2401_10616.FeasibilityRecurrence
import Papers.arxiv_2401_10616.StochasticReformulation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!
# Strong-Convexity Stepsize-Switching Schedule and Iterate Recurrence (Lemma 4.5)

Formalization of the stepsize-switching rule, uniqueness of the constrained minimizer, one-step
strongly convex proximal-subgradient and Polyak contraction estimates, and Lemma 4.5
(`strong_convex_recurrence`) of *Mini-batch stochastic subgradient for functional constrained
optimization* (`arXiv:2401.10616v1`, Section 4.2, lines 669–690), proved under standard Lean
axioms.

## Main declarations

- `strongGamma`, `strongGamma_def`, `strongStepsize`, `strongStepsize_def`,
  `strongStepsize_eq_min`: switching stepsize schedule
  `α_k = (4 / μ) * γ_k = min (1 / L_cal) (8 / (μ * (k + 1)))`.
- `strong_convex_unique_minimizer`: uniqueness of `x^* ∈ X^*` under `μ > 0` strong convexity and
  collapse of `Optimization.metricProj (optimalSet Y f g h Fstar) z = x^*`.
- `spg_one_step_strong`, `polyak_contraction_aux`, `domain_radius_bound_of_strongConvex`,
  `stochGradSqFactor_ge_one`: shared strongly convex SPG, Polyak contraction, and domain radius
  lemmas.
- `strong_convex_recurrence` (Lemma 4.5, `q = 1`): initial-phase bounds at `k_0` for both
  `θ_{L_cal, μ} ≤ 0` and `0 < θ_{L_cal, μ}`, together with the post-switching recurrence for all
  `k > k_0`.

## Source correspondence

- `minibatch_subgradient2022.tex`, Section 4.2, lines 669–690
  (Lemma 4.5).

## Formalization Notes

- Lemma 4.5's post-switching recurrence with noise rate `O(γ_k^2)` holds in the linear-regularity
  regime `q = 1` (`HasHolderianGrowth Y h cbar 1`); see `README.md#formalization-notes` and
  `Papers/arxiv_2401_10616/StrongConvexConvergence.lean` for the general-`q ≥ 1` Hölderian rate.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

public section

/-! ### 1. Switching Stepsize Schedule and Uniqueness of Minimizer -/

/-- Strong-convexity switching parameter `γ_k`: `μ / (4 L_cal)` for `k ≤ k_0` and
`2 / (k + 1)` for `k > k_0`, where `k_0 = (strongSwitchIndex L_cal μ).toNat`. -/
noncomputable def strongGamma (L_cal μ : ℝ) (k : ℕ) : ℝ :=
  if k ≤ (strongSwitchIndex L_cal μ).toNat then μ / (4 * L_cal) else 2 / ((k : ℝ) + 1)

/-- Definitional unfolding of `strongGamma`. -/
theorem strongGamma_def (L_cal μ : ℝ) (k : ℕ) :
    strongGamma L_cal μ k =
      if k ≤ (strongSwitchIndex L_cal μ).toNat then μ / (4 * L_cal) else 2 / ((k : ℝ) + 1) := by
  rfl

/-- Strong-convexity switching stepsize schedule `α_k = (4 / μ) * γ_k`. -/
noncomputable def strongStepsize (L_cal μ : ℝ) (k : ℕ) : ℝ :=
  (4 / μ) * strongGamma L_cal μ k

/-- Definitional unfolding of `strongStepsize`. -/
theorem strongStepsize_def (L_cal μ : ℝ) (k : ℕ) :
    strongStepsize L_cal μ k = (4 / μ) * strongGamma L_cal μ k := by rfl

/-- When `0 < μ ≤ 8 * L_cal`, the switching stepsize satisfies
`strongStepsize L_cal μ k = min (1 / L_cal) (8 / (μ * (k + 1)))`. -/
theorem strongStepsize_eq_min {L_cal μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ 8 * L_cal) (k : ℕ) :
    strongStepsize L_cal μ k = min (1 / L_cal) (8 / (μ * ((k : ℝ) + 1))) := by
  have hL : 0 < L_cal := by linarith
  have hk0_nn : (0 : ℤ) ≤ strongSwitchIndex L_cal μ := by
    rw [strongSwitchIndex_def, Int.floor_nonneg, sub_nonneg, one_le_div hμ]; exact hμL
  have hk0_cast : ((strongSwitchIndex L_cal μ).toNat : ℝ) = (strongSwitchIndex L_cal μ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk0_nn
  rw [strongStepsize_def, strongGamma_def]
  split_ifs with hk
  · have h1 : (k : ℝ) ≤ (strongSwitchIndex L_cal μ : ℝ) := by
      rw [← hk0_cast]; exact_mod_cast hk
    rw [strongSwitchIndex_def] at h1
    have hmul : ((k : ℝ) + 1) * μ ≤ 8 * L_cal :=
      (le_div_iff₀ hμ).mp (by linarith [h1.trans (Int.floor_le _)])
    rw [min_eq_left (by rw [div_le_div_iff₀ hL (by positivity)]; linarith)]
    field_simp [hμ.ne', hL.ne']
  · push Not at hk
    have h1 : (strongSwitchIndex L_cal μ : ℝ) + 1 ≤ (k : ℝ) := by
      rw [← hk0_cast]; exact_mod_cast Nat.succ_le_of_lt hk
    rw [strongSwitchIndex_def] at h1
    have hmul := (div_lt_iff₀ hμ).mp
      (by linarith [Int.lt_floor_add_one (8 * L_cal / μ - 1)] : 8 * L_cal / μ < (k : ℝ) + 1)
    rw [min_eq_right (by rw [div_le_div_iff₀ (by positivity) hL]; linarith)]
    field_simp [hμ.ne']; ring

/-- Under `μ > 0` strong convexity on a convex set `Y` with convex constraints `h_j` and convex
objective `objFun f g`, any optimal solution `xStar ∈ optimalSet Y f g h Fstar` is unique, and
`Optimization.metricProj (optimalSet Y f g h Fstar) z = xStar` for all `z`. -/
theorem strong_convex_unique_minimizer {n N m : ℕ}
    {Y : Set (Vec n)} (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar μ : ℝ} (hμ : 0 < μ) (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) :
    optimalSet Y f g h Fstar = {xStar} ∧
      ∀ z : Vec n, Optimization.metricProj (optimalSet Y f g h Fstar) z = xStar := by
  rw [hasStrongConvexSubgradOn_def] at hsc
  have hF_conv := convexOn_objFun hf hg
  have hX_conv := convex_feasibleSet hY_conv hh
  have huniq : optimalSet Y f g h Fstar = {xStar} := by
    ext y; rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hyeq ↦ hyeq ▸ hxStar⟩
    rw [mem_optimalSet_iff, isOptimalSol_iff] at hxStar hy
    set mid : Vec n := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y
    have hmid_X : mid ∈ feasibleSet Y h :=
      hX_conv hxStar.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    have hmid_Y : mid ∈ Y := (mem_feasibleSet_iff.mp hmid_X).1
    have hxStar_Y : xStar ∈ Y := (mem_feasibleSet_iff.mp hxStar.1).1
    have hy_Y : y ∈ Y := (mem_feasibleSet_iff.mp hy.1).1
    have hs := canonicalSubgrad_mem_hilbertSubdiff hF_conv mid
    have h1 := hsc.2 mid hmid_Y xStar hxStar_Y _ hs
    have h2 := hsc.2 mid hmid_Y y hy_Y _ hs
    have hiz : ⟪canonicalSubgrad (objFun f g) mid, xStar - mid⟫_ℝ +
        ⟪canonicalSubgrad (objFun f g) mid, y - mid⟫_ℝ = 0 := by
      rw [← inner_add_right, show (xStar - mid) + (y - mid) = 0 by dsimp only [mid]; module,
        inner_zero_right]
    have hF_mid : Fstar ≤ objFun f g mid := hxStar.2.2 mid hmid_X
    rw [hxStar.2.1] at h1; rw [hy.2.1] at h2
    have h0 : y - mid = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith [sq_nonneg ‖xStar - mid‖]) (sq_nonneg _)))
    have hyx : (1 / 2 : ℝ) • (y - xStar) = 0 := by
      rwa [show y - mid = (1 / 2 : ℝ) • (y - xStar) by dsimp only [mid]; module] at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hyx).resolve_left (by norm_num))
  refine ⟨huniq, fun z ↦ ?_⟩
  rw [huniq]; symm
  rw [Optimization.eq_metricProj_iff (Set.singleton_nonempty xStar) isClosed_singleton
    (convex_singleton xStar)]
  exact ⟨Set.mem_singleton xStar, fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩

/-! ### 2. Shared Convex, Integration, One-Step SPG, and Polyak Contraction Helpers -/

private lemma convexOn_stochComp_aux {n N : ℕ} {φ : Fin N → Vec n → ℝ}
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) {ζ : Fin N → ℝ} (hζ : ∀ i, 0 ≤ ζ i) :
    ConvexOn ℝ Set.univ (stochComponent φ ζ) := by
  have hsum := Optimization.convexOn_finset_sum_mul convex_univ Finset.univ
    (fun i _ ↦ hζ i) (fun i _ ↦ hφ i)
  convert hsum.smul (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) using 1
  ext x; simp [stochComponent_apply]

/-- For any unbiased objective sampling vector `zeta`, `(1 / N) 𝔼[∑_i ζ_i^2] ≥ 1` by `𝔼[ζ_i] = 1`
and `(ζ_i - 1)^2 ≥ 0`. -/
lemma stochGradSqFactor_ge_one {N : ℕ} [NeZero N] {Ω₁ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {zeta : Ω₁ → Fin N → ℝ}
    (hzeta : IsUnbiasedObjSample P₁ zeta) :
    1 ≤ (1 / (N : ℝ)) * ∫ ω₁, (∑ i : Fin N, (zeta ω₁ i) ^ 2) ∂P₁ := by
  rw [isUnbiasedObjSample_def] at hzeta
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq : ∀ i : Fin N, 1 ≤ ∫ ω₁, (zeta ω₁ i) ^ 2 ∂P₁ := fun i ↦ by
    have h := integral_mono (Integrable.of_finite : Integrable _ P₁) Integrable.of_finite
      (fun ω₁ ↦ show 2 * zeta ω₁ i - 1 ≤ (zeta ω₁ i) ^ 2 by nlinarith [sq_nonneg (zeta ω₁ i - 1)])
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, mul_one, hzeta.2 i] at h
    linarith
  have hsum : (N : ℝ) ≤ ∫ ω₁, (∑ i : Fin N, (zeta ω₁ i) ^ 2) ∂P₁ := by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hsq i
  rw [one_div, le_inv_mul_iff₀ hN]; linarith

private lemma objFun_sub_Fstar_lower_bound {n N m : ℕ} [NeZero N]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ : ℝ} (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {x : Vec n} (hx : x ∈ Y) :
    (μ / 2) * ‖x - xStar‖ ^ 2 - B * Metric.infDist x (feasibleSet Y h) ≤
      objFun f g x - Fstar := by
  have hxStar_opt := hxStar
  rw [mem_optimalSet_iff, isOptimalSol_iff] at hxStar_opt
  have hxStar_Y : xStar ∈ Y := (mem_feasibleSet_iff.mp hxStar_opt.1).1
  rw [hasStrongConvexSubgradOn_def] at hsc
  have hX_conv := convex_feasibleSet hY_conv hh
  have hX_closed := isClosed_feasibleSet hY_closed hh
  obtain ⟨sStar, hsStar, hneg_nc⟩ :=
    (Optimization.isMinOn_iff_exists_neg_mem_normalCone_of_finiteDimensional hX_conv
      (convexOn_objFun hf hg) hxStar_opt.1).mp
      (fun z hz ↦ hxStar_opt.2.1 ▸ hxStar_opt.2.2 z hz)
  have hsStar_norm : ‖sStar‖ ≤ B := optPoint_grad_norm_le hf hg hbdd hxStar hsStar
  set w : Vec n := Optimization.metricProj (feasibleSet Y h) x
  have hwX : w ∈ feasibleSet Y h :=
    Optimization.metricProj_mem ⟨xStar, hxStar_opt.1⟩ hX_closed hX_conv x
  have hnc_w : 0 ≤ ⟪sStar, w - xStar⟫_ℝ := by
    have hle := (Optimization.mem_normalCone_iff.mp hneg_nc).2 w hwX
    rw [inner_neg_left] at hle; linarith
  have hcs : -⟪sStar, x - w⟫_ℝ ≤ B * ‖x - w‖ :=
    calc -⟪sStar, x - w⟫_ℝ = ⟪-sStar, x - w⟫_ℝ := (inner_neg_left _ _).symm
      _ ≤ ‖-sStar‖ * ‖x - w‖ := real_inner_le_norm _ _
      _ = ‖sStar‖ * ‖x - w‖ := by rw [norm_neg]
      _ ≤ B * ‖x - w‖ := mul_le_mul_of_nonneg_right hsStar_norm (norm_nonneg _)
  have hsplit : ⟪sStar, x - xStar⟫_ℝ = ⟪sStar, x - w⟫_ℝ + ⟪sStar, w - xStar⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hsc_x := hsc.2 xStar hxStar_Y x hx sStar hsStar
  rw [hxStar_opt.2.1] at hsc_x
  rw [infDist_eq_norm_sub_metricProj ⟨xStar, hxStar_opt.1⟩ hX_closed hX_conv x]; linarith

/-- Under `μ > 0` strong convexity and `L ≤ μ` bounded gradient growth on `Y`, every `x ∈ Y`
satisfies `‖x - xStar‖^2 ≤ 4 B^2 / μ^2`. -/
lemma domain_radius_bound_of_strongConvex {n N m : ℕ} [NeZero N]
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {Fstar B L μ : ℝ} (hμ : 0 < μ) (hLμ : L ≤ μ)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {x : Vec n} (hx : x ∈ Y) :
    ‖x - xStar‖ ^ 2 ≤ 4 * B ^ 2 / μ ^ 2 := by
  have hxStar_opt := hxStar
  rw [mem_optimalSet_iff, isOptimalSol_iff] at hxStar_opt
  have hxStar_Y : xStar ∈ Y := (mem_feasibleSet_iff.mp hxStar_opt.1).1
  have hB_nn : 0 ≤ B := by rw [hasBoundedObjGrad_def] at hbdd; exact hbdd.1
  rw [hasStrongConvexSubgradOn_def] at hsc
  have hF_conv := convexOn_objFun hf hg
  rw [le_div_iff₀ (sq_pos_of_pos hμ)]
  rcases le_or_gt 0 (objFun f g x - Fstar) with hnn | hneg
  · set s := canonicalSubgrad (objFun f g) x
    have hs : s ∈ Optimization.hilbertSubdiff (objFun f g) x :=
      canonicalSubgrad_mem_hilbertSubdiff hF_conv x
    have hstoch : stochObj f g (fun _ ↦ 1) = objFun f g := by
      ext z; simp [stochObj_apply, stochComponent_apply, objFun_apply, Finset.sum_add_distrib,
        mul_add]
    have hs_sq :=
      stochObj_subgrad_norm_sq_le hf hg hbdd (fun _ ↦ zero_le_one) hx (hstoch.symm ▸ hs)
    have hc : (∑ _ : Fin N, (1 : ℝ) ^ 2) / (N : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one]
      exact div_self (Nat.cast_pos.mpr (NeZero.pos N)).ne'
    rw [hc, one_mul] at hs_sq
    have hsc_x := hsc.2 x hx xStar hxStar_Y s hs
    rw [hxStar_opt.2.1, norm_sub_rev, ← neg_sub x xStar, inner_neg_right] at hsc_x
    have h1 := mul_le_mul_of_nonneg_right hLμ hnn
    nlinarith [real_inner_le_norm s (x - xStar), sq_nonneg (‖s‖ - (μ / 2) * ‖x - xStar‖)]
  · set sStar := canonicalSubgrad (objFun f g) xStar
    have hsStar := canonicalSubgrad_mem_hilbertSubdiff hF_conv xStar
    have h0le : ‖sStar‖ ≤ B := optPoint_grad_norm_le hf hg hbdd hxStar hsStar
    have hsc_star := hsc.2 xStar hxStar_Y x hx sStar hsStar
    rw [hxStar_opt.2.1] at hsc_star
    have hcs0 : -⟪sStar, x - xStar⟫_ℝ ≤ ‖sStar‖ * ‖x - xStar‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-sStar) (x - xStar)
    have hbound : (μ / 2) * ‖x - xStar‖ ^ 2 ≤ B * ‖x - xStar‖ := by
      nlinarith [norm_nonneg (x - xStar)]
    by_cases h0 : ‖x - xStar‖ = 0
    · rw [h0]; nlinarith [sq_nonneg B]
    · have hpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlin : μ * ‖x - xStar‖ ≤ 2 * B := by nlinarith
      nlinarith [hB_nn, norm_nonneg (x - xStar)]

private lemma proximal_step_pointwise_aux {n : ℕ} {f_ζ g_ζ : Vec n → ℝ}
    (hf_ζ : ConvexOn ℝ Set.univ f_ζ) (hg_ζ : ConvexOn ℝ Set.univ g_ζ)
    {α_k : ℝ} (hα : 0 < α_k) (x xStar sg_ζ : Vec n)
    (hsg : sg_ζ ∈ Optimization.hilbertSubdiff g_ζ x) :
    let df_ζ := canonicalSubgrad f_ζ x
    let u := realProx g_ζ α_k (x - α_k • df_ζ)
    ‖u - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - 2 * α_k * ((f_ζ x + g_ζ x) - (f_ζ xStar + g_ζ xStar)) +
      α_k ^ 2 * ‖df_ζ + sg_ζ‖ ^ 2 := by
  intro df_ζ u
  have hdf := Optimization.mem_hilbertSubdiff_iff.mp (canonicalSubgrad_mem_hilbertSubdiff hf_ζ x)
    xStar
  have hsg' := Optimization.mem_hilbertSubdiff_iff.mp hsg u
  have hprox := Optimization.mem_hilbertSubdiff_iff.mp
    (smul_sub_realProx_mem_hilbertSubdiff hg_ζ hα (x - α_k • df_ζ)) xStar
  rw [real_inner_smul_left] at hprox
  have h3' : ⟪(x - α_k • df_ζ) - u, xStar - u⟫_ℝ ≤ α_k * (g_ζ xStar - g_ζ u) := by
    have hmul := mul_le_mul_of_nonneg_left hprox hα.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at hmul; linarith
  have hpol : ‖u - xStar‖ ^ 2 = ‖(x - α_k • df_ζ) - xStar‖ ^ 2 - ‖(x - α_k • df_ζ) - u‖ ^ 2 +
      2 * ⟪(x - α_k • df_ζ) - u, xStar - u⟫_ℝ := by
    have hsub := norm_sub_sq_real ((x - α_k • df_ζ) - u) (xStar - u)
    rw [show (x - α_k • df_ζ) - u - (xStar - u) = (x - α_k • df_ζ) - xStar by abel,
      norm_sub_rev xStar u] at hsub; linarith
  have hexp1 : ‖(x - α_k • df_ζ) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α_k * ⟪df_ζ, x - xStar⟫_ℝ + α_k ^ 2 * ‖df_ζ‖ ^ 2 := by
    have hsub := norm_sub_sq_real (x - xStar) (α_k • df_ζ)
    rw [show (x - xStar) - α_k • df_ζ = (x - α_k • df_ζ) - xStar by abel, real_inner_smul_right,
      real_inner_comm df_ζ (x - xStar), norm_smul, Real.norm_of_nonneg hα.le, mul_pow] at hsub
    linarith
  have hexp2 : ‖(x - α_k • df_ζ) - u‖ ^ 2 =
      ‖u - x‖ ^ 2 + 2 * α_k * ⟪df_ζ, u - x⟫_ℝ + α_k ^ 2 * ‖df_ζ‖ ^ 2 := by
    have hadd := norm_add_sq_real (u - x) (α_k • df_ζ)
    rw [show (u - x) + α_k • df_ζ = u - (x - α_k • df_ζ) by abel,
      norm_sub_rev u (x - α_k • df_ζ), real_inner_smul_right, real_inner_comm df_ζ (u - x),
      norm_smul, Real.norm_of_nonneg hα.le, mul_pow] at hadd
    linarith
  have hcomp : -‖u - x‖ ^ 2 - 2 * α_k * ⟪df_ζ + sg_ζ, u - x⟫_ℝ =
      α_k ^ 2 * ‖df_ζ + sg_ζ‖ ^ 2 - ‖(u - x) + α_k • (df_ζ + sg_ζ)‖ ^ 2 := by
    have hnorm := norm_add_sq_real (u - x) (α_k • (df_ζ + sg_ζ))
    rw [real_inner_smul_right, real_inner_comm (df_ζ + sg_ζ) (u - x), norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow] at hnorm; linarith
  have hinner_df : ⟪df_ζ, xStar - x⟫_ℝ = -⟪df_ζ, x - xStar⟫_ℝ := by
    rw [← neg_sub x xStar, inner_neg_right]
  rw [inner_add_left] at hcomp; nlinarith [sq_nonneg ‖(u - x) + α_k • (df_ζ + sg_ζ)‖]

/-- One-step strongly convex stochastic proximal-subgradient descent bound for `v_k = Π_Y(u_k)`
when `0 < α_k` and `α_k L_cal ≤ 1`. -/
lemma spg_one_step_strong {n N m : ℕ} [NeZero N] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ : ℝ} (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    (xi : Ω₂ → Fin m → ℝ) {α : ℕ → ℝ} (β : ℝ) {x₀ xStar : Vec n}
    (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar) (k : ℕ)
    (hα_pos : 0 < α k)
    (hα_le : α k * (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L) ≤ 1) :
    let X := feasibleSet Y h
    let ρ := (1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁
    let B_cal := Real.sqrt ρ * B; let L_cal := ρ * L
    let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α β x₀; let v := sspV Y f g h zeta xi α β x₀
    ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M ≤
      (1 - (μ / 2) * α k * (2 - α k * L_cal)) * ∫ ω, ‖x ω k - xStar‖ ^ 2 ∂M +
        α k * (2 - α k * L_cal) * B_cal * ∫ ω, Metric.infDist (x ω k) X ∂M +
        (α k) ^ 2 * B_cal ^ 2 := by
  intro X ρ B_cal L_cal M x v
  have hxStar_opt := hxStar
  rw [mem_optimalSet_iff, isOptimalSol_iff] at hxStar_opt
  have hxStar_Y : xStar ∈ Y := (mem_feasibleSet_iff.mp hxStar_opt.1).1
  have hB_nn : 0 ≤ B := by rw [hasBoundedObjGrad_def] at hbdd; exact hbdd.1
  have hzeta_nn : ∀ ω₁ i, 0 ≤ zeta ω₁ i := by rw [isUnbiasedObjSample_def] at hzeta; exact hzeta.1
  obtain ⟨d₁⟩ := Measure.nonempty_of_neZero P₁; obtain ⟨d₂⟩ := Measure.nonempty_of_neZero P₂
  let extT : (Fin (k + 1) → Ω₁ × Ω₂) → (ℕ → Ω₁ × Ω₂) :=
    fun y t ↦ if ht : t < k + 1 then y ⟨t, ht⟩ else (d₁, d₂)
  have hstep_int : ∀ (Φ : (ℕ → Ω₁ × Ω₂) → ℝ),
      (∀ ω ω', (∀ t < k + 1, ω t = ω' t) → Φ ω = Φ ω') →
      ∫ ω, Φ ω ∂M = ∫ ω_prev : Fin k → Ω₁ × Ω₂, ∫ z : Ω₁ × Ω₂,
        Φ (extT (Fin.snoc ω_prev z)) ∂(P₁.prod P₂) ∂(Measure.pi fun _ : Fin k ↦ P₁.prod P₂) :=
    fun Φ hc ↦ by
      rw [show (fun ω ↦ Φ ω) = fun ω ↦ Φ (extT (fun t : Fin (k + 1) ↦ ω t.1)) from funext fun ω ↦
        hc ω _ fun t ht ↦ by dsimp only [extT]; rw [dite_eq_left_of_eq_true (eq_true ht)]]
      exact integral_trajMeasure_step P₁ P₂ k (fun y ↦ Φ (extT y))
  have hcv : ∀ ω ω', (∀ t < k + 1, ω t = ω' t) → ‖v ω k - xStar‖ ^ 2 = ‖v ω' k - xStar‖ ^ 2 :=
    fun _ _ hω ↦ by
      dsimp only [v]
      rw [sspV_congr_prefix Y f g h zeta xi α β x₀ k (fun t ht ↦ hω t (Nat.lt_succ_of_le ht))]
  have hcx : ∀ ω ω', (∀ t < k + 1, ω t = ω' t) → ‖x ω k - xStar‖ ^ 2 = ‖x ω' k - xStar‖ ^ 2 :=
    fun _ _ hω ↦ by
      dsimp only [x]
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ k (fun t ht ↦ hω t (Nat.lt_succ_of_lt ht))]
  have hcd : ∀ ω ω', (∀ t < k + 1, ω t = ω' t) →
      Metric.infDist (x ω k) X = Metric.infDist (x ω' k) X := fun _ _ hω ↦ by
    dsimp only [x]
    rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ k (fun t ht ↦ hω t (Nat.lt_succ_of_lt ht))]
  have hρ_ge1 : 1 ≤ ρ := stochGradSqFactor_ge_one hzeta
  have hB_le : B ≤ B_cal := by
    have : 1 ≤ Real.sqrt ρ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ_ge1
    nlinarith [hB_nn]
  have hB_cal_sq : B_cal ^ 2 = ρ * B ^ 2 := by
    dsimp only [B_cal]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hinner_pt : ∀ ω_prev : Fin k → Ω₁ × Ω₂,
      ∫ z : Ω₁ × Ω₂, ‖v (extT (Fin.snoc ω_prev z)) k - xStar‖ ^ 2 ∂(P₁.prod P₂) ≤
        ∫ z : Ω₁ × Ω₂, ((1 - (μ / 2) * α k * (2 - α k * L_cal)) *
            ‖x (extT (Fin.snoc ω_prev z)) k - xStar‖ ^ 2 +
          α k * (2 - α k * L_cal) * B_cal * Metric.infDist (x (extT (Fin.snoc ω_prev z)) k) X +
          (α k) ^ 2 * B_cal ^ 2) ∂(P₁.prod P₂) := by
    intro ω_prev; set xk : Vec n := x (extT (Fin.snoc ω_prev (d₁, d₂))) k
    have hxk_eq : ∀ z : Ω₁ × Ω₂, x (extT (Fin.snoc ω_prev z)) k = xk := fun z ↦
      sspIter_congr_prefix Y f g h zeta xi α β x₀ k fun t ht ↦ by
        dsimp only [extT]
        rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt ht)),
          dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt ht))]
        simp [Fin.snoc, ht]
    have hxk_Y : xk ∈ Y := sspIter_mem hY_closed hY_conv f g h zeta xi α β hx₀ _ k
    have hv_bound : ∀ z : Ω₁ × Ω₂,
        ‖v (extT (Fin.snoc ω_prev z)) k - xStar‖ ^ 2 ≤
          ‖xk - xStar‖ ^ 2 -
            2 * α k * (stochObj f g (zeta z.1) xk - stochObj f g (zeta z.1) xStar) +
            (α k) ^ 2 * (((∑ i : Fin N, (zeta z.1 i) ^ 2) / (N : ℝ)) *
              (B ^ 2 + L * (objFun f g xk - Fstar))) := fun z ↦ by
      have hz_at : (extT (Fin.snoc ω_prev z) k).1 = z.1 := by
        dsimp only [extT]; rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self k))]
        exact congrArg Prod.fst (Fin.snoc_last _ _)
      have hv_ne : ‖v (extT (Fin.snoc ω_prev z)) k - xStar‖ ^ 2 ≤
          ‖sspU Y f g h zeta xi α β x₀ (extT (Fin.snoc ω_prev z)) k - xStar‖ ^ 2 := by
        dsimp only [v]; rw [sspV_eq_metricProj]
        have hlip := (Optimization.lipschitzWith_one_metricProj Y).dist_le_mul
          (sspU Y f g h zeta xi α β x₀ (extT (Fin.snoc ω_prev z)) k) xStar
        rw [Optimization.metricProj_eq_self hxStar_Y, NNReal.coe_one, one_mul, dist_eq_norm,
          dist_eq_norm] at hlip
        exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hfζ := convexOn_stochComp_aux hf (hzeta_nn z.1)
      have hgζ := convexOn_stochComp_aux hg (hzeta_nn z.1)
      set dfζ := canonicalSubgrad (stochComponent f (zeta z.1)) xk
      set sgζ := canonicalSubgrad (stochComponent g (zeta z.1)) xk
      have hsgζ := canonicalSubgrad_mem_hilbertSubdiff hgζ xk
      have hprox :
          ‖realProx (stochComponent g (zeta z.1)) (α k) (xk - α k • dfζ) - xStar‖ ^ 2 ≤
            ‖xk - xStar‖ ^ 2 -
              2 * α k * (stochObj f g (zeta z.1) xk - stochObj f g (zeta z.1) xStar) +
              (α k) ^ 2 * ‖dfζ + sgζ‖ ^ 2 := by
        simpa only [← stochObj_def] using
          proximal_step_pointwise_aux hfζ hgζ hα_pos xk xStar sgζ hsgζ
      have hu_eq : sspU Y f g h zeta xi α β x₀ (extT (Fin.snoc ω_prev z)) k =
          realProx (stochComponent g (zeta z.1)) (α k) (xk - α k • dfζ) := by
        rw [sspU_def, sspStep_def]; dsimp only
        change realProx (stochComponent g (zeta (extT (Fin.snoc ω_prev z) k).1)) (α k)
          (x (extT (Fin.snoc ω_prev z)) k - α k • canonicalSubgrad
            (stochComponent f (zeta (extT (Fin.snoc ω_prev z) k).1))
            (x (extT (Fin.snoc ω_prev z)) k)) = _
        rw [hz_at, hxk_eq z]
      have hsum_sub : dfζ + sgζ ∈ Optimization.hilbertSubdiff (stochObj f g (zeta z.1)) xk := by
        rw [Optimization.mem_hilbertSubdiff_iff]; intro y
        have h1 := Optimization.mem_hilbertSubdiff_iff.mp
          (canonicalSubgrad_mem_hilbertSubdiff hfζ xk) y
        have h2 := Optimization.mem_hilbertSubdiff_iff.mp hsgζ y
        rw [stochObj_apply, stochObj_apply, inner_add_left]; linarith
      have hgrad := stochObj_subgrad_norm_sq_le hf hg hbdd (hzeta_nn z.1) hxk_Y hsum_sub
      rw [← hu_eq] at hprox
      have hgrad_mul := mul_le_mul_of_nonneg_left hgrad (sq_nonneg (α k))
      linarith [hv_ne, hprox, hgrad_mul]
    have hint := integral_mono (Integrable.of_finite : Integrable _ (P₁.prod P₂))
      Integrable.of_finite hv_bound
    have hprod_eval : ∀ φ : Ω₁ → ℝ, ∫ z : Ω₁ × Ω₂, φ z.1 ∂(P₁.prod P₂) = ∫ ω₁, φ ω₁ ∂P₁ :=
      fun φ ↦ by rw [integral_prod (f := fun z : Ω₁ × Ω₂ ↦ φ z.1) Integrable.of_finite]; simp
    have hrhs_eval : ∫ z : Ω₁ × Ω₂,
        (‖xk - xStar‖ ^ 2 -
          2 * α k * (stochObj f g (zeta z.1) xk - stochObj f g (zeta z.1) xStar) +
          (α k) ^ 2 * (((∑ i : Fin N, (zeta z.1 i) ^ 2) / (N : ℝ)) *
            (B ^ 2 + L * (objFun f g xk - Fstar)))) ∂(P₁.prod P₂) =
        ‖xk - xStar‖ ^ 2 - α k * (2 - α k * L_cal) * (objFun f g xk - Fstar) +
          (α k) ^ 2 * B_cal ^ 2 := by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
        hprod_eval (fun ω₁ ↦ stochObj f g (zeta ω₁) xk - stochObj f g (zeta ω₁) xStar),
        hprod_eval (fun ω₁ ↦ ((∑ i : Fin N, (zeta ω₁ i) ^ 2) / (N : ℝ)) *
          (B ^ 2 + L * (objFun f g xk - Fstar))),
        integral_sub Integrable.of_finite Integrable.of_finite,
        integral_stochObj (isUnbiasedObjSample_def P₁ zeta ▸ hzeta).2 f g xk,
        integral_stochObj (isUnbiasedObjSample_def P₁ zeta ▸ hzeta).2 f g xStar,
        hxStar_opt.2.1, integral_mul_const, integral_div, hB_cal_sq]
      dsimp only [L_cal, ρ]; ring
    rw [hrhs_eval] at hint
    have hlow : (μ / 2) * ‖xk - xStar‖ ^ 2 - B * Metric.infDist xk X ≤ objFun f g xk - Fstar :=
      objFun_sub_Fstar_lower_bound hY_closed hY_conv hf hg hh hbdd hsc hxStar hxk_Y
    simp_rw [hxk_eq]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hαL : α k * L_cal ≤ 1 := hα_le
    have hαw_nn : 0 ≤ α k * (2 - α k * L_cal) := mul_nonneg hα_pos.le (by linarith)
    have hm1 := mul_le_mul_of_nonneg_left hlow hαw_nn
    have hm2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB_le (Metric.infDist_nonneg (x := xk) (s := X))) hαw_nn
    have hrw1 : α k * (2 - α k * L_cal) *
        ((μ / 2) * ‖xk - xStar‖ ^ 2 - B * Metric.infDist xk X) =
        (μ / 2) * α k * (2 - α k * L_cal) * ‖xk - xStar‖ ^ 2 -
          α k * (2 - α k * L_cal) * (B * Metric.infDist xk X) := by ring
    have hrw2 : α k * (2 - α k * L_cal) * (B_cal * Metric.infDist xk X) =
        α k * (2 - α k * L_cal) * B_cal * Metric.infDist xk X := by ring
    linarith
  have hfull := integral_mono
    (Integrable.of_finite : Integrable _ (Measure.pi fun _ : Fin k ↦ P₁.prod P₂))
    Integrable.of_finite hinner_pt
  rw [← hstep_int (fun ω ↦ ‖v ω k - xStar‖ ^ 2) hcv, ← hstep_int
    (fun ω ↦ (1 - (μ / 2) * α k * (2 - α k * L_cal)) * ‖x ω k - xStar‖ ^ 2 +
      α k * (2 - α k * L_cal) * B_cal * Metric.infDist (x ω k) X + (α k) ^ 2 * B_cal ^ 2)
    (fun ω ω' hω ↦ by rw [hcx ω ω' hω, hcd ω ω' hω])] at hfull
  have hix : Integrable (fun ω ↦ ‖x ω k - xStar‖ ^ 2) M :=
    integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) hcx
  have hid : Integrable (fun ω ↦ Metric.infDist (x ω k) X) M :=
    integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) hcd
  have hadd1 := integral_add (μ := M)
    ((hix.const_mul (1 - (μ / 2) * α k * (2 - α k * L_cal))).add
      (hid.const_mul (α k * (2 - α k * L_cal) * B_cal)))
    (integrable_const ((α k) ^ 2 * B_cal ^ 2))
  have hadd2 := integral_add (μ := M)
    (hix.const_mul (1 - (μ / 2) * α k * (2 - α k * L_cal)))
    (hid.const_mul (α k * (2 - α k * L_cal) * B_cal))
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const,
    show M.real Set.univ = 1 from probReal_univ, smul_eq_mul, one_mul] at hfull
  exact hfull

/-- Polyak feasibility-projection contraction inequality for `x_{k+1} = Π_Y(z_k)` under
`0 < β < 2`, bounded constraint subgradients, and `(cbar, q)`-Hölderian growth. -/
lemma polyak_contraction_aux {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {B_h : Fin m → ℝ} (hBh : HasBoundedConstrSubgrad Y h B_h)
    {cbar q : ℝ} (hhg : HasHolderianGrowth Y h cbar q)
    (zeta : Ω₁ → Fin N → ℝ) {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ}
    (hxi : IsPositiveConstrSample P₂ xi xiBar) (α : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ xStar : Vec n} (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ feasibleSet Y h) (k : ℕ) :
    let X := feasibleSet Y h; let B_h_cal := xiBar * ⨆ j : Fin m, B_h j
    let c := cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂
    let C := constrStepsizeConst β c B_h_cal; let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α β x₀; let v := sspV Y f g h zeta xi α β x₀
    0 < C ∧ ∫ ω, ‖x ω (k + 1) - xStar‖ ^ 2 ∂M ≤
      ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M - C * ∫ ω, (Metric.infDist (x ω (k + 1)) X) ^ (2 * q) ∂M := by
  intro X B_h_cal c C M x v
  have hxi_raw := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos₀, _, hHolderStoch⟩ :=
    stoch_holderian_growth P₂ hhg (fun ω₂ j ↦ (hxi_raw.1 ω₂ j).1) hxi_raw.2
  have hc_pos : 0 < c := by dsimp only [c]; rwa [← stochHolderConst_def]
  have hBh_pos : 0 < B_h_cal := by
    dsimp only [B_h_cal]; rw [← stochConstrB_def]
    exact stochConstrB_pos P₂ hBh hxi
  have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos hBh_pos
  refine ⟨hC_pos, ?_⟩
  have hq1 : 1 ≤ q := (hasHolderianGrowth_def Y h cbar q ▸ hhg).2.1
  have hxStar_Y : xStar ∈ Y := feasibleSet_subset_domain Y h hxStar
  let _ : Fintype Ω₁ := Fintype.ofFinite Ω₁; let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  obtain ⟨d₁⟩ := Measure.nonempty_of_neZero P₁; obtain ⟨d₂⟩ := Measure.nonempty_of_neZero P₂
  rw [integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ k (fun ω ω' hω ↦ by
      dsimp only [x]; rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ (k + 1) hω]),
    integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ k (fun ω ω' hω ↦ by
      dsimp only [v]
      rw [sspV_congr_prefix Y f g h zeta xi α β x₀ k fun t ht ↦ hω t (Nat.lt_succ_of_le ht)]),
    integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ k (fun ω ω' hω ↦ by
      dsimp only [x]; rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ (k + 1) hω])]
  let ν := Measure.pi fun _ : Fin k ↦ P₁.prod P₂
  let ΨL : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦ ‖x (extTraj d₁ d₂ (k + 1) y) (k + 1) - xStar‖ ^ 2
  let ΨV : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦ ‖v (extTraj d₁ d₂ (k + 1) y) k - xStar‖ ^ 2
  let ΨD : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ :=
    fun y ↦ (Metric.infDist (x (extTraj d₁ d₂ (k + 1) y) (k + 1)) X) ^ (2 * q)
  change (∫ ω_prev, ∫ z, ΨL (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) ≤
    (∫ ω_prev, ∫ z, ΨV (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) -
      C * (∫ ω_prev, ∫ z, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν)
  have hstep (ω_prev : Fin k → Ω₁ × Ω₂) :
      ∫ z : Ω₁ × Ω₂, ΨL (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ≤
        (∫ z : Ω₁ × Ω₂, ΨV (Fin.snoc ω_prev z) ∂(P₁.prod P₂)) -
          C * (∫ z : Ω₁ × Ω₂, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂)) := by
    rw [integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite,
      integral_prod _ Integrable.of_finite]
    have hω₁_step (ω₁ : Ω₁) :
        ∫ ω₂ : Ω₂, ΨL (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂ ≤
          (∫ ω₂ : Ω₂, ΨV (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂) -
            C * (∫ ω₂ : Ω₂, ΨD (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂) := by
      let traj₀ := extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, d₂))
      set vk := v traj₀ k
      have hvk_indep (ω₂ : Ω₂) :
          v (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, ω₂))) k = vk := by
        dsimp only [vk, v, traj₀]
        rw [sspV_eq_metricProj, sspV_eq_metricProj, sspU_apply, sspU_apply]
        have hx_eq := sspIter_congr_prefix Y f g h zeta xi α β x₀ k
          (ω := extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, ω₂)))
          (ω' := extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, d₂))) fun t ht ↦ by
            rw [extTraj_snoc_lt _ _ _ _ ht, extTraj_snoc_lt _ _ _ _ ht]
        rw [hx_eq, show (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, ω₂)) k).1 =
          (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, d₂)) k).1 by simp]
      have hvk_Y : vk ∈ Y := sspV_mem ⟨x₀, hx₀⟩ hY_closed hY_conv f g h zeta xi α β x₀ traj₀ k
      have hΨV_eval : ∫ ω₂ : Ω₂, ΨV (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂ = ‖vk - xStar‖ ^ 2 := by
        dsimp only [ΨV]; simp_rw [hvk_indep]; simp
      rw [hΨV_eval]
      have hpt (ω₂ : Ω₂) : ΨL (Fin.snoc ω_prev (ω₁, ω₂)) ≤
          ‖vk - xStar‖ ^ 2 -
            (β * (2 - β) / B_h_cal ^ 2) * (max 0 (stochConstr h (xi ω₂) vk)) ^ 2 := by
        let traj := extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, ω₂))
        have hsnd : (traj k).2 = ω₂ := by simp [traj]
        have hxStar_feas : max 0 (stochConstr h (xi (traj k).2) xStar) = 0 := by
          rw [hsnd]; refine max_eq_left (stochConstr_le_iff.mpr fun j ↦
            mul_nonpos_of_nonneg_of_nonpos (hxi_raw.1 ω₂ j).1 ((mem_feasibleSet_iff.mp hxStar).2 j))
        have hcontr := feasibility_step_contraction hY_closed hY_conv f g hh hBh zeta xi α
          hβ₀ hβ₂ hx₀ traj k (fun j ↦ hsnd ▸ hxi_raw.1 ω₂ j) hxStar_Y hxStar_feas
        dsimp only [ΨL, x] at *
        have hv_t : sspV Y f g h zeta xi α β x₀ traj k = vk := hvk_indep ω₂
        rw [hv_t, hsnd, stochConstrB_def] at hcontr
        exact hcontr.trans_eq (by ring)
      have hint_L := integral_mono (μ := P₂) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul] at hint_L
      have hdist_pt (ω₂ : Ω₂) :
          ΨD (Fin.snoc ω_prev (ω₁, ω₂)) ≤ (Metric.infDist vk X) ^ (2 * q) := by
        let traj := extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev (ω₁, ω₂))
        have hsnd : (traj k).2 = ω₂ := by simp [traj]
        have hrpow := dist_sq_rpow_iter_le_prev hY_closed hY_conv f g hh hBh zeta xi α
          hβ₀ hβ₂ hx₀ ⟨xStar, hxStar⟩ traj k (fun j ↦ hsnd ▸ hxi_raw.1 ω₂ j) hq1
        exact (hvk_indep ω₂) ▸ hrpow
      have hint_D : ∫ ω₂ : Ω₂, ΨD (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂ ≤
          (Metric.infDist vk X) ^ (2 * q) := by
        have hm := integral_mono (μ := P₂) Integrable.of_finite Integrable.of_finite hdist_pt
        rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
      have hhg_v : (Metric.infDist vk X) ^ (2 * q) ≤
          c * ∫ ω₂, (max 0 (stochConstr h (xi ω₂) vk)) ^ 2 ∂P₂ := by
        dsimp only [c, X]; rw [← stochHolderConst_def]; exact hHolderStoch vk hvk_Y
      have hC_eq : (β * (2 - β) / B_h_cal ^ 2) *
          ∫ ω₂, (max 0 (stochConstr h (xi ω₂) vk)) ^ 2 ∂P₂ =
          C * (c * ∫ ω₂, (max 0 (stochConstr h (xi ω₂) vk)) ^ 2 ∂P₂) := by
        dsimp only [C]; rw [constrStepsizeConst_def]; field_simp [hc_pos.ne', hBh_pos.ne']
      rw [hC_eq] at hint_L
      linarith [mul_le_mul_of_nonneg_left hint_D hC_pos.le,
        mul_le_mul_of_nonneg_left hhg_v hC_pos.le]
    have hint1 := integral_mono (μ := P₁) Integrable.of_finite Integrable.of_finite hω₁_step
    rwa [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul] at hint1
  have hint_outer := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hstep
  rwa [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul] at hint_outer

/-! ### 3. Lemma 4.5 (`strong_convex_recurrence`) -/

/-- Strongly convex switching-stepsize iterate recurrence for `0 < μ ≤ 8 L_cal`, `0 < β < 2`,
and `q = 1` linear regularity: establishes initial-phase bounds at
`k₀ = (strongSwitchIndex L_cal μ).toNat` (both `θ ≤ 0` and `0 < θ`) and the post-switching
recurrence for all `k > k₀`. -/
theorem strong_convex_recurrence {n N m : ℕ} [NeZero N] [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ cbar : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hμ : 0 < μ)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar 1)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ xStar : Vec n}
    (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hμL : μ ≤ 8 * (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L)) :
    let X := feasibleSet Y h; let ρ := (1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁
    let B_cal := Real.sqrt ρ * B; let L_cal := ρ * L
    let B_h_cal := xiBar * ⨆ j : Fin m, B_h j
    let c := cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂
    let C := constrStepsizeConst β c B_h_cal
    let k₀ : ℕ := (strongSwitchIndex L_cal μ).toNat; let θ : ℝ := strongTheta L_cal μ
    let γ := strongGamma L_cal μ; let α := strongStepsize L_cal μ
    let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α β x₀; let v := sspV Y f g h zeta xi α β x₀
    0 < C ∧
    (θ ≤ 0 → ∫ ω, ‖v ω k₀ - xStar‖ ^ 2 ∂M ≤ B_cal ^ 2 / L_cal ^ 2) ∧
    (0 < θ → ∫ ω, ‖v ω k₀ - xStar‖ ^ 2 ∂M ≤
      θ ^ k₀ * ∫ ω, ‖v ω 0 - xStar‖ ^ 2 ∂M +
        ((1 - θ ^ k₀) / (1 - θ)) * (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2)) ∧
    (∀ k : ℕ, k₀ < k →
      ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M + γ k * ∫ ω, ‖x ω k - xStar‖ ^ 2 ∂M +
          (1 / 6) * C * ∫ ω, (Metric.infDist (x ω k) X) ^ 2 ∂M ≤
        (1 - γ k) * ∫ ω, ‖v ω (k - 1) - xStar‖ ^ 2 ∂M +
          (1 + 6 / C) * (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2) := by
  intro X ρ B_cal L_cal B_h_cal c C k₀ θ γ α M x v
  have hxStar_feas : xStar ∈ feasibleSet Y h :=
    (isOptimalSol_iff.mp (mem_optimalSet_iff.mp hxStar)).1
  have hbdd_raw := hbdd; rw [hasBoundedObjGrad_def] at hbdd_raw
  have hL_pos : 0 < L_cal := by linarith
  have hρ_ge1 : 1 ≤ ρ := stochGradSqFactor_ge_one hzeta
  have hB_le : B ≤ B_cal := by
    have : 1 ≤ Real.sqrt ρ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ_ge1
    nlinarith [hbdd_raw.1]
  have hC_pos : 0 < C :=
    (polyak_contraction_aux P₁ P₂ hY_closed hY_conv f g hh hBh hhg zeta hxi α hβ₀ hβ₂ hx₀
      hxStar_feas 0).1
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    dsimp only [α]; rw [strongStepsize_eq_min hμ hμL k]
    exact lt_min (by positivity) (by positivity)
  have hαL_le1 : ∀ k, α k * L_cal ≤ 1 := fun k ↦ by
    dsimp only [α]; rw [strongStepsize_eq_min hμ hμL k]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le).trans_eq
      (one_div_mul_cancel hL_pos.ne')
  have hspg : ∀ k, ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M ≤
      (1 - (μ / 2) * α k * (2 - α k * L_cal)) * ∫ ω, ‖x ω k - xStar‖ ^ 2 ∂M +
        α k * (2 - α k * L_cal) * B_cal * ∫ ω, Metric.infDist (x ω k) X ∂M +
        (α k) ^ 2 * B_cal ^ 2 := fun k ↦
    spg_one_step_strong P₁ P₂ hY_closed hY_conv hf hg hh hbdd hsc hzeta xi β
      hx₀ hxStar k (hα_pos k) (hαL_le1 k)
  have hpoly : ∀ t, ∫ ω, ‖x ω (t + 1) - xStar‖ ^ 2 ∂M ≤
      ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M - C * ∫ ω, (Metric.infDist (x ω (t + 1)) X) ^ 2 ∂M := fun t ↦ by
    simpa only [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] using
      (polyak_contraction_aux P₁ P₂ hY_closed hY_conv f g hh hBh hhg zeta hxi α hβ₀ hβ₂
        hx₀ hxStar_feas t).2
  have hcs_dist : ∀ t, (∫ ω, Metric.infDist (x ω t) X ∂M) ^ 2 ≤
      ∫ ω, (Metric.infDist (x ω t) X) ^ 2 ∂M := fun t ↦ by
    have hcd : ∀ ω ω', (∀ j < t, ω j = ω' j) →
        Metric.infDist (x ω t) X = Metric.infDist (x ω' t) X :=
      fun _ _ hω ↦ by dsimp only [x]; rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t hω]
    have hj := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 2)).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
      isClosed_Ici (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
      (integrable_trajMeasure_of_prefix P₁ P₂ t hcd)
      (integrable_trajMeasure_of_prefix P₁ P₂ t fun ω ω' hω ↦ by
        dsimp only [Function.comp_def]; rw [hcd ω ω' hω])
    simpa only [Function.comp_def, Real.rpow_two] using hj
  have hrad_v : L ≤ μ → ∀ t, ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M ≤ 4 * B_cal ^ 2 / μ ^ 2 := fun hLμ t ↦ by
    have hpt : ∀ ω, ‖v ω t - xStar‖ ^ 2 ≤ 4 * B_cal ^ 2 / μ ^ 2 := fun ω ↦
      (domain_radius_bound_of_strongConvex hμ hLμ hf hg hbdd hsc hxStar
        (sspV_mem ⟨x₀, hx₀⟩ hY_closed hY_conv f g h zeta xi α β x₀ ω t)).trans
        (div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hbdd_raw.1 hB_le 2])
          (sq_nonneg μ))
    have hi := integral_mono (integrable_trajMeasure_of_prefix P₁ P₂ (t + 1) fun _ _ hω ↦ by
        dsimp only [v]
        rw [sspV_congr_prefix Y f g h zeta xi α β x₀ t
          (fun j hj ↦ hω j (Nat.lt_succ_of_le hj))]) (integrable_const _) hpt
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  refine ⟨hC_pos, ?_, ?_, ?_⟩
  · intro hθ0
    have h4Lμ : 4 * L_cal ≤ μ :=
      (one_le_div (by positivity)).mp
        (by dsimp only [θ] at hθ0; rw [strongTheta_def] at hθ0; linarith)
    have hLμ : L ≤ μ := by
      have hρL : ρ * L ≤ L_cal := le_rfl
      nlinarith [hbdd_raw.2.1, hρ_ge1]
    have hsq_Lμ : 16 * L_cal ^ 2 ≤ μ ^ 2 := by nlinarith
    refine (hrad_v hLμ k₀).trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hμ) (sq_pos_of_pos hL_pos)]
    nlinarith [sq_nonneg B_cal]
  · intro hθ_pos
    have hθ_lt1 : θ < 1 := by
      dsimp only [θ]; rw [strongTheta_def]; linarith [div_pos hμ (by positivity : 0 < 4 * L_cal)]
    have hstep_init : ∀ t : ℕ, t + 1 ≤ k₀ → ∫ ω, ‖v ω (t + 1) - xStar‖ ^ 2 ∂M ≤
        θ * ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M + (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) := by
      intro t ht
      have hαt : α (t + 1) = 1 / L_cal := by
        dsimp only [α]; rw [strongStepsize_def, strongGamma_def,
          ite_eq_left_iff.mpr fun hc ↦ (hc ht).elim]
        field_simp [hμ.ne', hL_pos.ne']
      set Vt := ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M; set V1 := ∫ ω, ‖v ω (t + 1) - xStar‖ ^ 2 ∂M
      set X1 := ∫ ω, ‖x ω (t + 1) - xStar‖ ^ 2 ∂M
      set D := ∫ ω, Metric.infDist (x ω (t + 1)) X ∂M
      set D2 := ∫ ω, (Metric.infDist (x ω (t + 1)) X) ^ 2 ∂M
      have hs : V1 ≤ (1 - (μ / 2) * α (t + 1) * (2 - α (t + 1) * L_cal)) * X1 +
          α (t + 1) * (2 - α (t + 1) * L_cal) * B_cal * D + (α (t + 1)) ^ 2 * B_cal ^ 2 :=
        hspg (t + 1)
      rw [hαt] at hs
      have hc1 : 1 - (μ / 2) * (1 / L_cal) * (2 - 1 / L_cal * L_cal) ≤ θ := by
        dsimp only [θ]; rw [strongTheta_def]
        have heq : 1 - (μ / 2) * (1 / L_cal) * (2 - 1 / L_cal * L_cal) = 1 - μ / (2 * L_cal) := by
          field_simp [hL_pos.ne']; ring
        rw [heq]
        have hle : μ / (4 * L_cal) ≤ μ / (2 * L_cal) :=
          div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
        linarith
      have hc2 : (1 / L_cal) * (2 - 1 / L_cal * L_cal) = 1 / L_cal := by
        field_simp [hL_pos.ne']; ring
      rw [hc2] at hs
      have hX1_nn : 0 ≤ X1 := integral_nonneg fun _ ↦ sq_nonneg _
      have hc1_mul := mul_le_mul_of_nonneg_right hc1 hX1_nn
      have hp : X1 ≤ Vt - C * D2 := hpoly t; have hcs : D ^ 2 ≤ D2 := hcs_dist (t + 1)
      have hθC : 0 < θ * C := mul_pos hθ_pos hC_pos
      have hamgm : (1 / L_cal) * B_cal * D ≤
          θ * C * D ^ 2 + (1 / (4 * C * θ)) * (B_cal ^ 2 / L_cal ^ 2) := by
        have hsq : Real.sqrt (θ * C) ^ 2 = θ * C := Real.sq_sqrt hθC.le
        have hrt : Real.sqrt (θ * C) ≠ 0 := (Real.sqrt_pos.mpr hθC).ne'
        have hid : (Real.sqrt (θ * C) * D - B_cal / (2 * L_cal * Real.sqrt (θ * C))) ^ 2 =
            θ * C * D ^ 2 - (1 / L_cal) * B_cal * D +
              (1 / (4 * C * θ)) * (B_cal ^ 2 / L_cal ^ 2) := by
          field_simp [hrt, hL_pos.ne', hθ_pos.ne', hC_pos.ne']; rw [hsq]; ring
        linarith [sq_nonneg (Real.sqrt (θ * C) * D - B_cal / (2 * L_cal * Real.sqrt (θ * C)))]
      have hwk : (1 / (4 * C * θ)) * (B_cal ^ 2 / L_cal ^ 2) ≤
          (2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) :=
        mul_le_mul_of_nonneg_right
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith) (by positivity)
      have hsq1 : (1 / L_cal) ^ 2 * B_cal ^ 2 = B_cal ^ 2 / L_cal ^ 2 := by ring
      have hp_θ := mul_le_mul_of_nonneg_left hp hθ_pos.le
      have hcs_θC := mul_le_mul_of_nonneg_left hcs hθC.le
      have hrw_θ : θ * (Vt - C * D2) = θ * Vt - θ * C * D2 := by ring
      have hrw_rhs : (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) =
          B_cal ^ 2 / L_cal ^ 2 + (2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) := by ring
      linarith
    have hind : ∀ t ≤ k₀, ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M ≤
        θ ^ t * ∫ ω, ‖v ω 0 - xStar‖ ^ 2 ∂M +
          ((1 - θ ^ t) / (1 - θ)) * (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht; have h1mθ : 1 - θ ≠ 0 := (sub_pos.mpr hθ_lt1).ne'
        have hid : θ * ((1 - θ ^ t) / (1 - θ)) + 1 = (1 - θ ^ (t + 1)) / (1 - θ) := by
          field_simp [h1mθ]; ring
        have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hθ_pos.le
        have hcomb : θ * (θ ^ t * ∫ ω, ‖v ω 0 - xStar‖ ^ 2 ∂M +
            ((1 - θ ^ t) / (1 - θ)) * (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2)) +
            (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) =
            θ ^ (t + 1) * ∫ ω, ‖v ω 0 - xStar‖ ^ 2 ∂M +
              ((1 - θ ^ (t + 1)) / (1 - θ)) * (1 + 2 / (C * θ)) * (B_cal ^ 2 / L_cal ^ 2) := by
          rw [pow_succ', ← hid]; ring
        linarith [hstep_init t ht]
    exact hind k₀ le_rfl
  · intro k hk
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
    have hγk : γ k = 2 / ((k : ℝ) + 1) := by
      dsimp only [γ]; rw [strongGamma_def, ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr hk hc).elim]
    have hαk : α k = (4 / μ) * γ k := by dsimp only [α]; rw [strongStepsize_def]
    rcases eq_or_lt_of_le hk_pos with rfl | hk2
    · have h4L_lt_μ : 4 * L_cal < μ := by
        have hk0_nn : (0 : ℤ) ≤ strongSwitchIndex L_cal μ := by
          rw [strongSwitchIndex_def, Int.floor_nonneg, sub_nonneg, one_le_div hμ]; exact hμL
        have hlt : strongSwitchIndex L_cal μ < 1 := by omega
        rw [strongSwitchIndex_def] at hlt
        have h2 : 8 * L_cal / μ - 1 < 1 := by
          by_contra hge; push Not at hge
          have : (1 : ℤ) ≤ ⌊8 * L_cal / μ - 1⌋ := Int.le_floor.mpr (by exact_mod_cast hge)
          omega
        linarith [(div_lt_iff₀ hμ).mp (by linarith : 8 * L_cal / μ < 2)]
      have hLμ : L ≤ μ := by
        have hρL : ρ * L ≤ L_cal := le_rfl
        nlinarith [hbdd_raw.2.1, hρ_ge1]
      have hγ1 : γ 1 = 1 := by rw [hγk]; norm_num
      set Vk := ∫ ω, ‖v ω 1 - xStar‖ ^ 2 ∂M
      set Vp := ∫ ω, ‖v ω 0 - xStar‖ ^ 2 ∂M
      set Xk := ∫ ω, ‖x ω 1 - xStar‖ ^ 2 ∂M
      set D2k := ∫ ω, (Metric.infDist (x ω 1) X) ^ 2 ∂M
      have hpk : Xk ≤ Vp - C * D2k := hpoly 0
      have hD2_nn : 0 ≤ D2k := integral_nonneg fun _ ↦ sq_nonneg _
      have hCD_nn : 0 ≤ C * D2k := mul_nonneg hC_pos.le hD2_nn
      have hv1 : Vk ≤ 4 * B_cal ^ 2 / μ ^ 2 := hrad_v hLμ 1
      have hv0 : Vp ≤ 4 * B_cal ^ 2 / μ ^ 2 := hrad_v hLμ 0
      have hC_nn : 0 ≤ (6 / C) * (16 / μ ^ 2) * B_cal ^ 2 := by positivity
      have hB4_nn : 0 ≤ 4 * B_cal ^ 2 / μ ^ 2 := by positivity
      have hre : (1 + 6 / C) * (16 / μ ^ 2) * (1 : ℝ) ^ 2 * B_cal ^ 2 =
          4 * (4 * B_cal ^ 2 / μ ^ 2) + (6 / C) * (16 / μ ^ 2) * B_cal ^ 2 := by ring
      have hc1_sub : (1 - (1 : ℝ)) * Vp = 0 := by ring
      have hc1_mul : (1 : ℝ) * Xk = Xk := one_mul Xk
      have hc1_cd : (1 / 6) * C * D2k = (1 / 6) * (C * D2k) := by ring
      rw [hγ1]
      change Vk + 1 * Xk + (1 / 6) * C * D2k ≤
        (1 - 1) * Vp + (1 + 6 / C) * (16 / μ ^ 2) * 1 ^ 2 * B_cal ^ 2
      linarith
    · have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hγ_le : γ k ≤ 2 / 3 := by
        rw [hγk, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h1mγ_ge : (1 / 3 : ℝ) ≤ 1 - γ k := by linarith
      have hpk := hpoly (k - 1); rw [Nat.sub_add_cancel hk_pos] at hpk
      set Vk := ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M; set Vp := ∫ ω, ‖v ω (k - 1) - xStar‖ ^ 2 ∂M
      set Xk := ∫ ω, ‖x ω k - xStar‖ ^ 2 ∂M; set Dk := ∫ ω, Metric.infDist (x ω k) X ∂M
      set D2k := ∫ ω, (Metric.infDist (x ω k) X) ^ 2 ∂M
      have hD2_nn : 0 ≤ D2k := integral_nonneg fun _ ↦ sq_nonneg _
      have hs : Vk ≤ (1 - (μ / 2) * α k * (2 - α k * L_cal)) * Xk +
          α k * (2 - α k * L_cal) * B_cal * Dk + (α k) ^ 2 * B_cal ^ 2 := hspg k
      have hcs : Dk ^ 2 ≤ D2k := hcs_dist k
      have h2m_ge1 : 1 ≤ 2 - α k * L_cal := by linarith [hαL_le1 k]
      have h2m_le2 : 2 - α k * L_cal ≤ 2 := by
        have hnn : 0 ≤ α k * L_cal := mul_nonneg (hα_pos k).le hL_pos.le
        linarith
      have hX_nn : 0 ≤ Xk := integral_nonneg fun _ ↦ sq_nonneg _
      have hD_nn : 0 ≤ Dk := integral_nonneg fun _ ↦ Metric.infDist_nonneg
      have hB_nn : 0 ≤ B_cal := mul_nonneg (Real.sqrt_nonneg _) hbdd_raw.1
      have h1m_le : 1 - (μ / 2) * α k * (2 - α k * L_cal) ≤ 1 - 2 * γ k := by
        have hEq : (μ / 2) * α k = 2 * γ k := by rw [hαk]; field_simp [hμ.ne']; ring
        have hγ_nn : 0 ≤ 2 * γ k := by rw [hγk]; positivity
        rw [hEq]
        linarith [mul_le_mul_of_nonneg_left h2m_ge1 hγ_nn]
      have hB_term : α k * (2 - α k * L_cal) * B_cal * Dk ≤ (8 / μ) * γ k * B_cal * Dk := by
        have h1 : α k * (2 - α k * L_cal) ≤ (8 / μ) * γ k :=
          (mul_le_mul_of_nonneg_left h2m_le2 (hα_pos k).le).trans_eq (by rw [hαk]; ring)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hB_nn) hD_nn
      have hamgm : (8 / μ) * γ k * B_cal * Dk ≤
          (1 / 6) * C * Dk ^ 2 + (6 / C) * (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2 := by
        set a := Real.sqrt ((1 / 6) * C)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
        have ha_sq : a ^ 2 = (1 / 6) * C := Real.sq_sqrt (by positivity)
        have hid : (a * Dk - (4 / (μ * a)) * γ k * B_cal) ^ 2 =
            (1 / 6) * C * Dk ^ 2 - (8 / μ) * γ k * B_cal * Dk +
              (6 / C) * (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2 := by
          field_simp [ha_pos.ne', hμ.ne', hC_pos.ne']
          rw [ha_sq]; ring
        linarith [sq_nonneg (a * Dk - (4 / (μ * a)) * γ k * B_cal)]
      have hα_sq : (α k) ^ 2 * B_cal ^ 2 = (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2 := by
        rw [hαk]; ring
      have hstep_comb : (1 - γ k) * Xk ≤ (1 - γ k) * Vp - (1 / 3) * C * D2k := by
        have hmul := mul_le_mul_of_nonneg_left hpk (by linarith : 0 ≤ 1 - γ k)
        have hCD := mul_le_mul_of_nonneg_right h1mγ_ge (mul_nonneg hC_pos.le hD2_nn)
        have hrw1 : (1 - γ k) * (Vp - C * D2k) = (1 - γ k) * Vp - (1 - γ k) * (C * D2k) := by ring
        have hrw2 : (1 / 3) * C * D2k = (C * D2k) * (1 / 3) := by ring
        have hrw3 : (1 - γ k) * (C * D2k) = (C * D2k) * (1 - γ k) := by ring
        linarith
      have hcs_m := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (1 / 6) * C)
      have h1m_m := mul_le_mul_of_nonneg_right h1m_le hX_nn
      have hrw_x : (1 - 2 * γ k) * Xk = (1 - γ k) * Xk - γ k * Xk := by ring
      have hrw_rhs : (1 + 6 / C) * (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2 =
          (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2 +
            (6 / C) * (16 / μ ^ 2) * (γ k) ^ 2 * B_cal ^ 2 := by ring
      linarith

end

end Papers.arxiv_2401_10616

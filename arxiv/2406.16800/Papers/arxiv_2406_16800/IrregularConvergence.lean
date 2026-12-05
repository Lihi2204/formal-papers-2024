module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.ExtendedWalshSemigroup
public import Papers.arxiv_2406_16800.CosineConvergence

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Irregular Semigroup Convergence Outside the Regularity Space and Laplace Uniqueness

Formalization of Section 4.1 (Theorem `\label{coo:thm1}`(b) and the accompanying semigroup
elaboration at line 592) of Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **Dirichlet-residual representation**: for any $g \in \mathfrak{F}_k$ and $t > 0$,
   $\bigl(e^{t A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}} g - D_t g\bigr)_i(y) =
   \int_0^\infty 2 K_t(z + y) \bigl(g_i(z) + I_{\varepsilon^{-1} c}(g)(z)_i\bigr)\,\mathrm{d}z$,
   vanishing at $y = \infty$.
2. **Theorem 4.1(b) (`\label{coo:thm1}`(b))**: decomposing $f = \Pi f + (f - \Pi f)$ into the
   regularity component in $\mathfrak{F}_k^0$ (handled uniformly on $[0, \infty)$ by Theorem 5.1(b))
   and the null-projection component $g = f - \Pi f$, the snapping-out semigroups converge uniformly
   on compact intervals $[a, b] \subset (0, \infty)$ — and in particular on $(t_0^{-1}, t_0)$ for
   all $t_0 > 1$ — to `walshExtendedOp` on $\mathfrak{F}_k$ and `walshExtendedSemigroupOnRay` on
   $C(S_k)$, even for $f \in C(S_k) \setminus C(K_{1,k})$ where right-continuity at $0^+$ fails.
3. **Positivity, contraction bound, and Laplace/Lerch identification**: passing to the
   $\varepsilon \to 0^+$ limit yields sharp contraction (`≤ 1`) and positivity of
   `walshExtendedOp` / `walshExtendedSemigroupOnRay`, identifies their Laplace transforms on
   $(0, \infty)$ with the $\varepsilon \to 0^+$ limit resolvents `limitResolventFk` /
   `limitResolventOnRay`, and characterizes `walshExtendedOp` / `walshExtendedSemigroupOnRay` as the
   unique $(0, \infty)$-continuous Laplace inverse via Lerch's uniqueness theorem.
4. **Non-vacuity witness**: explicit asymmetric 3-ray witness outside $C(K_{1,3})$ verifying
   Theorem 4.1(b) on $(1/2, 2)$, jump failure at $0^+$, and the resolvent Laplace transform
   identity.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `nonStickySnappingOutFkSemigroup_sub_dirichletHalfLineOp_top`,
  `nonStickySnappingOutFkSemigroup_sub_dirichletHalfLineOp_ofReal`.
* `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Icc`,
  `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ioo`,
  `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_of_not_mem`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Icc`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ioo`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_of_not_mem`,
  `tendsto_nonStickySnappingOutFkSemigroup_of_pos`,
  `tendsto_nonStickySnappingOutSemigroup_of_pos`.
* `norm_walshExtendedOp_le_one`, `walshExtendedOp_nonneg`,
  `norm_walshExtendedSemigroupOnRay_le_one`, `walshExtendedSemigroupOnRay_nonneg`,
  `laplace_walshExtendedOp_eq_limitResolventFk`,
  `laplace_walshExtendedSemigroupOnRay_eq_limitResolventOnRay`,
  `eqOn_walshExtendedOp_of_laplace_eq_limitResolventFk`,
  `eqOn_walshExtendedSemigroupOnRay_of_laplace_eq_limitResolventOnRay`,
  `exists_irregularConvergence_witness_fin_three`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 4.1, Theorem `\label{coo:thm1}`(b) (line 589):
  `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ioo`,
  `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_of_not_mem`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ioo`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_of_not_mem`.
* Section 4.1, elaboration after Theorem `\label{coo:thm1}` (line 592):
  `norm_walshExtendedOp_le_one`, `walshExtendedOp_nonneg`,
  `laplace_walshExtendedOp_eq_limitResolventFk`,
  `laplace_walshExtendedSemigroupOnRay_eq_limitResolventOnRay`,
  `eqOn_walshExtendedOp_of_laplace_eq_limitResolventFk`,
  `eqOn_walshExtendedSemigroupOnRay_of_laplace_eq_limitResolventOnRay`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2406_16800
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Dirichlet-kernel residual identity for snapping-out semigroups -/

section ResidualIdentity

variable {k : ℕ}

private lemma continuous_weierstrassKernel' {t : ℝ} : Continuous (weierstrassKernel t) := by
  rw [show weierstrassKernel t =
      fun s ↦ (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(s ^ 2 / (4 * t))) from
    funext (weierstrassKernel_def t)]
  fun_prop

private lemma toEReal_ofReal_eq_coe'' {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal); rw [Real.coe_toNNReal x hx]

private def fkEvalCLM' (k : ℕ) (i : Fin k) (x : ℝ≥0∞) : FkSpace k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f i x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact ((f i).norm_coe_le_norm x).trans (norm_le_pi_norm f i))

/-- At `x = ⊤`, `(nonStickySnappingOutFkSemigroup hk hc).realOperator t g i ⊤` equals
`dirichletHalfLineOp ht (g i) ⊤ = g i ⊤` for all `t > 0` and all `g ∈ FkSpace k`. -/
theorem nonStickySnappingOutFkSemigroup_sub_dirichletHalfLineOp_top (hk : 2 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 < t) (g : FkSpace k) (i : Fin k) :
    (nonStickySnappingOutFkSemigroup hk hc).toStronglyContinuousSemigroup.realOperator t g i ⊤ -
      dirichletHalfLineOp ht (g i) ⊤ = 0 := by
  rw [← snappingOutCosineFamily_weierstrassSemigroup_eq hk hc,
    StronglyContinuousCosineFamily.weierstrassSemigroup_realOperator,
    StronglyContinuousCosineFamily.weierstrassOp_apply_of_pos _ _ ht, dirichletHalfLineOp_top]
  let L := fkEvalCLM' k i ⊤
  have hint := (snappingOutCosineFamily hk hc).integrable_weierstrassKernel_smul
    (snappingOutCosineFamily_hasUniformBound hk hc) ht g
  have hcomm := (L.integral_comp_comm hint).symm
  change L (∫ s : ℝ, weierstrassKernel t s • snappingOutCosineFamily hk hc s g) - g i ⊤ = 0
  rw [hcomm]
  have hint_eq : (fun s : ℝ ↦ L (weierstrassKernel t s • snappingOutCosineFamily hk hc s g)) =
      fun s : ℝ ↦ weierstrassKernel t s * g i ⊤ := funext fun s ↦ by
    change (weierstrassKernel t s • snappingOutCosineFamily hk hc s g) i ⊤ =
      weierstrassKernel t s * g i ⊤
    rw [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, snappingOutCosineFamily_apply,
      restrictionOp_apply, EReal.coe_ennreal_top, productCosineFamily_apply,
      basicCosineFamily_apply]
    simp_rw [translateEReal_top, kelvinExtensionOp_apply_top]
    ring
  rw [hint_eq, MeasureTheory.integral_mul_const, integral_weierstrassKernel ht, one_mul, sub_self]

/-- Exact Weierstrass-Kelvin residual formula on `[0, ∞)` for `g ∈ FkSpace k`:
`(T_t g - D_t g)_i(y) = ∫ z in Ioi 0, 2 * K_t(z + y) * (g_i(z) + I_c(g)(z)_i)`. -/
theorem nonStickySnappingOutFkSemigroup_sub_dirichletHalfLineOp_ofReal (hk : 2 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 < t) (g : FkSpace k) (i : Fin k)
    {y : ℝ} (hy : 0 ≤ y) :
    (nonStickySnappingOutFkSemigroup hk hc).toStronglyContinuousSemigroup.realOperator t g i
        (ENNReal.ofReal y) -
      dirichletHalfLineOp ht (g i) (ENNReal.ofReal y) =
      ∫ z in Set.Ioi (0 : ℝ),
        2 * weierstrassKernel t (z + y) *
          (g i (ENNReal.ofReal z) + kelvinIntegralVec c g z i) := by
  rw [dirichletHalfLineOp_ofReal ht (g i) hy,
    ← snappingOutCosineFamily_weierstrassSemigroup_eq hk hc,
    StronglyContinuousCosineFamily.weierstrassSemigroup_realOperator,
    StronglyContinuousCosineFamily.weierstrassOp_apply_of_pos _ _ ht]
  let L := fkEvalCLM' k i (ENNReal.ofReal y)
  have hint := (snappingOutCosineFamily hk hc).integrable_weierstrassKernel_smul
    (snappingOutCosineFamily_hasUniformBound hk hc) ht g
  have hcomm := (L.integral_comp_comm hint).symm
  change L (∫ s : ℝ, weierstrassKernel t s • snappingOutCosineFamily hk hc s g) -
      dirichletHalfLineFun t (g i) y = _
  rw [hcomm]
  let E : C(EReal, ℝ) := kelvinExtensionOp hk hc g i
  have hE_pos : ∀ z : ℝ, 0 ≤ z → E (z : EReal) = g i (ENNReal.ofReal z) := fun z hz ↦
    kelvinExtensionOp_apply_nonneg hk hc g i hz
  have hE_neg : ∀ z : ℝ, 0 ≤ z →
      E ((-z : ℝ) : EReal) = g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i :=
    fun z hz ↦ by
      dsimp only [E]
      rw [kelvinExtensionOp_apply_neg_of_nonneg hk hc g i hz, kelvinNegBranch_ofReal hk hc g i hz]
  have hL_eq : ∀ s : ℝ, L (weierstrassKernel t s • snappingOutCosineFamily hk hc s g) =
      (1 / 2 : ℝ) * (weierstrassKernel t s * E (y + s : ℝ) +
        weierstrassKernel t s * E (y + -s : ℝ)) := fun s ↦ by
    change (weierstrassKernel t s • snappingOutCosineFamily hk hc s g) i (ENNReal.ofReal y) = _
    rw [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, snappingOutCosineFamily_apply,
      restrictionOp_apply, toEReal_ofReal_eq_coe'' hy, productCosineFamily_apply,
      basicCosineFamily_apply, translateEReal_coe, translateEReal_coe]
    dsimp only [E]; ring
  have hI_plus : Integrable (fun s : ℝ ↦ weierstrassKernel t s * E (y + s : ℝ)) := by
    have hcE : Continuous (fun s : ℝ ↦ weierstrassKernel t s * E (y + s : ℝ)) :=
      continuous_weierstrassKernel'.mul
        (E.continuous.comp (continuous_coe_real_ereal.comp (continuous_const.add continuous_id)))
    refine ((integrable_weierstrassKernel ht).mul_const ‖E‖).mono' hcE.aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht s)]
    exact mul_le_mul_of_nonneg_left (E.norm_coe_le_norm _) (weierstrassKernel_nonneg ht s)
  have hI_minus_int : Integrable (fun s : ℝ ↦ weierstrassKernel t s * E (y + -s : ℝ)) :=
    (hI_plus.comp_neg).congr (ae_of_all _ fun s ↦ by simp [weierstrassKernel_neg])
  have hI_minus :
      (∫ s : ℝ, weierstrassKernel t s * E (y + -s : ℝ)) =
        ∫ s : ℝ, weierstrassKernel t s * E (y + s : ℝ) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp [weierstrassKernel_neg]
  have hsym : (∫ s : ℝ, L (weierstrassKernel t s • snappingOutCosineFamily hk hc s g)) =
      ∫ s : ℝ, weierstrassKernel t s * E (y + s : ℝ) := by
    simp_rw [hL_eq]
    rw [integral_const_mul, MeasureTheory.integral_add hI_plus hI_minus_int, hI_minus]
    ring
  have hshift : (∫ s : ℝ, weierstrassKernel t s * E (y + s : ℝ)) =
      ∫ z : ℝ, weierstrassKernel t (z - y) * E (z : EReal) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun z : ℝ ↦ weierstrassKernel t (z - y) * E (z : EReal)) y]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, add_comm s y]
  have hInt_z : Integrable (fun z : ℝ ↦ weierstrassKernel t (z - y) * E (z : EReal)) := by
    have hcE : Continuous (fun z : ℝ ↦ weierstrassKernel t (z - y) * E (z : EReal)) :=
      (continuous_weierstrassKernel'.comp (continuous_id.sub continuous_const)).mul
        (E.continuous.comp continuous_coe_real_ereal)
    refine (((integrable_weierstrassKernel ht).comp_sub_right y).mul_const ‖E‖).mono'
      hcE.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
    exact mul_le_mul_of_nonneg_left (E.norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
  have hIic : (∫ z in Set.Iic (0 : ℝ), weierstrassKernel t (z - y) * E (z : EReal)) =
      ∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z + y) *
        (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i) := by
    have hcomp := _root_.integral_comp_neg_Iic (0 : ℝ)
      (fun z : ℝ ↦ weierstrassKernel t (-z - y) * E ((-z : ℝ) : EReal))
    simp only [neg_zero, neg_neg] at hcomp
    rw [hcomp]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [show -z - y = -(z + y) by ring, weierstrassKernel_neg, hE_neg z (le_of_lt hz)]
  have hIoi : (∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z - y) * E (z : EReal)) =
      ∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z - y) * g i (ENNReal.ofReal z) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [hE_pos z (le_of_lt hz)]
  have h1_int : IntegrableOn
      (fun z : ℝ ↦ weierstrassKernel t (z + y) *
        (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i))
      (Set.Ioi 0) := by
    have hcont : Continuous
        (fun z : ℝ ↦ weierstrassKernel t (z + y) *
          (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i)) :=
      (continuous_weierstrassKernel'.comp (continuous_id.add continuous_const)).mul
        (((g i).continuous.comp ENNReal.continuous_ofReal).add
          (continuous_const.mul ((continuous_apply i).comp (continuous_kelvinIntegralVec c g))))
    refine (((integrable_weierstrassKernel ht).comp_add_right y).integrableOn.mul_const
      (kelvinBoundConst hk c * ‖g‖)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
    exact mul_le_mul_of_nonneg_left
      (abs_add_two_mul_kelvinIntegralVec_le hk hc g (le_of_lt hz) i)
      (weierstrassKernel_nonneg ht _)
  have h2_int : IntegrableOn
      (fun z : ℝ ↦ weierstrassKernel t (z - y) * g i (ENNReal.ofReal z))
      (Set.Ioi 0) := by
    have hcont : Continuous
        (fun z : ℝ ↦ weierstrassKernel t (z - y) * g i (ENNReal.ofReal z)) :=
      (continuous_weierstrassKernel'.comp (continuous_id.sub continuous_const)).mul
        ((g i).continuous.comp ENNReal.continuous_ofReal)
    refine (((integrable_weierstrassKernel ht).comp_sub_right y).integrableOn.mul_const
      ‖g i‖).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
    exact mul_le_mul_of_nonneg_left ((g i).norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
  have hdir_int : IntegrableOn
      (fun z : ℝ ↦ dirichletKernel t y z * g i (ENNReal.ofReal z)) (Set.Ioi 0) :=
    (((integrable_weierstrassKernel ht).comp_sub_right y).sub
      ((integrable_weierstrassKernel ht).comp_add_right y)).integrableOn.norm.mul_const ‖g i‖
        |>.mono'
      (Continuous.aestronglyMeasurable
        (((continuous_weierstrassKernel'.comp (continuous_id.sub continuous_const)).sub
          (continuous_weierstrassKernel'.comp (continuous_id.add continuous_const))).mul
          ((g i).continuous.comp ENNReal.continuous_ofReal)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, dirichletKernel_def]
        exact mul_le_mul_of_nonneg_left ((g i).norm_coe_le_norm _) (abs_nonneg _))
  have h12_int : IntegrableOn
      (fun z : ℝ ↦
        weierstrassKernel t (z + y) *
          (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i) +
        weierstrassKernel t (z - y) * g i (ENNReal.ofReal z))
      (Set.Ioi 0) :=
    h1_int.add h2_int
  have hadd :
      (∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z + y) *
          (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i)) +
        ∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z - y) * g i (ENNReal.ofReal z) =
      ∫ z in Set.Ioi (0 : ℝ),
        (weierstrassKernel t (z + y) *
          (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i) +
          weierstrassKernel t (z - y) * g i (ENNReal.ofReal z)) :=
    (MeasureTheory.integral_add h1_int h2_int).symm
  have hsub :
      (∫ z in Set.Ioi (0 : ℝ),
          (weierstrassKernel t (z + y) *
            (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i) +
            weierstrassKernel t (z - y) * g i (ENNReal.ofReal z))) -
        ∫ z in Set.Ioi (0 : ℝ), dirichletKernel t y z * g i (ENNReal.ofReal z) =
      ∫ z in Set.Ioi (0 : ℝ),
        ((weierstrassKernel t (z + y) *
            (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec c g z i) +
            weierstrassKernel t (z - y) * g i (ENNReal.ofReal z)) -
          dirichletKernel t y z * g i (ENNReal.ofReal z)) :=
    (MeasureTheory.integral_sub h12_int hdir_int).symm
  rw [hsym, hshift, ← MeasureTheory.integral_add_compl measurableSet_Iic hInt_z,
    show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) from Set.compl_Iic, hIic, hIoi, hadd,
    dirichletHalfLineFun_def, hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [dirichletKernel_def]; ring

end ResidualIdentity

/-! ### 2. Theorem 4.1(b) (`\label{coo:thm1}`(b)): irregular uniform convergence on `(t₀⁻¹, t₀)` -/

section IrregularConvergence

variable {k : ℕ}

private lemma abs_two_mul_add_kelvinIntegralVec_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) (g : FkSpace k) {z : ℝ} (hz : 0 ≤ z)
    (i : Fin k) :
    |2 * (g i (ENNReal.ofReal z) + kelvinIntegralVec (ε⁻¹ • c) g z i)| ≤
      (kelvinBoundConst hk c + 1) * ‖g‖ := by
  have h1 := abs_add_two_mul_kelvinIntegralVec_le hk (scaledPermeability_pos hc hε) g hz i
  rw [kelvinBoundConst_smul hk c (inv_pos.mpr hε)] at h1
  have h2 : |g i (ENNReal.ofReal z)| ≤ ‖g‖ :=
    ((g i).norm_coe_le_norm _).trans (norm_le_pi_norm g i)
  have hsplit : 2 * (g i (ENNReal.ofReal z) + kelvinIntegralVec (ε⁻¹ • c) g z i) =
      (g i (ENNReal.ofReal z) + 2 * kelvinIntegralVec (ε⁻¹ • c) g z i) +
        g i (ENNReal.ofReal z) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma integrableOn_residual_Ioi (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (g : FkSpace k) (i : Fin k) (y : ℝ) :
    IntegrableOn
      (fun z : ℝ ↦ 2 * weierstrassKernel t (z + y) *
        (g i (ENNReal.ofReal z) + kelvinIntegralVec (ε⁻¹ • c) g z i))
      (Set.Ioi 0) := by
  have hcont : Continuous (fun z : ℝ ↦ 2 * weierstrassKernel t (z + y) *
      (g i (ENNReal.ofReal z) + kelvinIntegralVec (ε⁻¹ • c) g z i)) :=
    (continuous_const.mul
      (continuous_weierstrassKernel'.comp (continuous_id.add continuous_const))).mul
      (((g i).continuous.comp ENNReal.continuous_ofReal).add
        ((continuous_apply i).comp (continuous_kelvinIntegralVec (ε⁻¹ • c) g)))
  have hM : 0 ≤ (kelvinBoundConst hk c + 1) * ‖g‖ :=
    mul_nonneg (add_nonneg (zero_le_one.trans (one_le_kelvinBoundConst hk hc)) zero_le_one)
      (norm_nonneg g)
  refine (((integrable_weierstrassKernel ht).comp_add_right y).integrableOn.mul_const
    ((kelvinBoundConst hk c + 1) * ‖g‖)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,
    show 2 * weierstrassKernel t (z + y) *
        (g i (ENNReal.ofReal z) + kelvinIntegralVec (ε⁻¹ • c) g z i) =
      weierstrassKernel t (z + y) *
        (2 * (g i (ENNReal.ofReal z) + kelvinIntegralVec (ε⁻¹ • c) g z i)) by ring,
    abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
  exact mul_le_mul_of_nonneg_left
    (abs_two_mul_add_kelvinIntegralVec_le hk hc hε g (le_of_lt hz) i)
    (weierstrassKernel_nonneg ht _)

private lemma tendstoUniformlyOn_dirichletResidual_Icc (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : FkSpace k) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        fun i : Fin k ↦
          if ht : 0 < t then
            (nonStickySnappingOutFkSemigroup hk
              (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
            ).toStronglyContinuousSemigroup.realOperator t
              (f - walshProj (walshWeights c) f) i -
            dirichletHalfLineOp ht ((f - walshProj (walshWeights c) f) i)
          else 0)
      (fun _ : ℝ ↦ (0 : FkSpace k)) posZeroFilter (Set.Icc a b) := by
  let α : Fin k → ℝ := walshWeights c
  let g : FkSpace k := f - walshProj α f
  have hsum : ∑ j : Fin k, α j = 1 := sum_walshWeights (by omega) hc
  have hgProj : walshProj α g = 0 := by
    dsimp only [g]
    rw [map_sub, ← ContinuousLinearMap.comp_apply, walshProj_idempotent hsum, sub_self]
  have hProjVec_zero : ∀ z : ℝ, walshProjVec α (fun j ↦ g j (ENNReal.ofReal z)) = 0 := fun z ↦ by
    ext i
    have hi := congrArg (fun φ : FkSpace k ↦ φ i (ENNReal.ofReal z)) hgProj
    simpa only [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply,
      walshProjVec_apply] using hi
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hM1 : 1 ≤ kelvinBoundConst hk c := one_le_kelvinBoundConst hk hc
  set MK : ℝ := (kelvinBoundConst hk c + 1) * ‖g‖ + 1
  have hMK : 0 < MK := by positivity
  set Ca : ℝ := (2 * Real.sqrt (Real.pi * a))⁻¹ * MK
  have hCa : 0 < Ca := by positivity
  set δ : ℝ := η / (4 * Ca)
  have hδ : 0 < δ := by positivity
  have hkel := tendstoUniformlyOn_kelvinIntegralVec_of_pos_Ici hk hc g hδ
  rw [Metric.tendstoUniformlyOn_iff] at hkel
  filter_upwards [hkel (η / 16) (by positivity)] with ε hε t ht_mem
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  have htpos : 0 < t := ha.trans_le (Set.mem_Icc.mp ht_mem).1
  have hat : a ≤ t := (Set.mem_Icc.mp ht_mem).1
  rw [dist_zero_left]
  rw [pi_norm_lt_iff hη]
  intro i
  simp only [htpos, ↓reduceDIte]
  rw [ContinuousMap.norm_lt_iff _ hη]
  intro x
  cases x with
  | top =>
      rw [ContinuousMap.sub_apply,
        nonStickySnappingOutFkSemigroup_sub_dirichletHalfLineOp_top hk
          (scaledPermeability_pos hc hεpos) htpos g i,
        norm_zero]
      exact hη
  | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, ContinuousMap.sub_apply,
        nonStickySnappingOutFkSemigroup_sub_dirichletHalfLineOp_ofReal hk
          (scaledPermeability_pos hc hεpos) htpos g i y.coe_nonneg,
        Real.norm_eq_abs]
      have hint_full := integrableOn_residual_Ioi hk hc hεpos htpos g i (y : ℝ)
      have hunion := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Set.Ioc_subset_Ioi_self)
        (hint_full.mono_set (Set.Ioi_subset_Ioi hδ.le))
      rw [Set.Ioc_union_Ioi_eq_Ioi hδ.le] at hunion
      rw [hunion]
      have hhead : |∫ z in Set.Ioc (0 : ℝ) δ,
          2 * weierstrassKernel t (z + y) *
            (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)| ≤ η / 4 := by
        calc |∫ z in Set.Ioc (0 : ℝ) δ,
              2 * weierstrassKernel t (z + y) *
                (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)|
            ≤ ∫ z in Set.Ioc (0 : ℝ) δ,
                |2 * weierstrassKernel t (z + y) *
                  (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Ioc (0 : ℝ) δ, Ca := by
              refine MeasureTheory.setIntegral_mono_on
                (hint_full.mono_set Set.Ioc_subset_Ioi_self).norm
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun z hz ↦ ?_
              have hker : weierstrassKernel t (z + y) ≤ (2 * Real.sqrt (Real.pi * a))⁻¹ := by
                have hle_t : weierstrassKernel t (z + y) ≤ (2 * Real.sqrt (Real.pi * t))⁻¹ := by
                  rw [weierstrassKernel_def]
                  exact mul_le_of_le_one_right (by positivity)
                    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _)
                      (by positivity))))
                have hinv : (2 * Real.sqrt (Real.pi * t))⁻¹ ≤
                    (2 * Real.sqrt (Real.pi * a))⁻¹ := by
                  have hsq : 0 < 2 * Real.sqrt (Real.pi * a) := by positivity
                  exact inv_anti₀ hsq (mul_le_mul_of_nonneg_left
                    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hat Real.pi_pos.le)) zero_le_two)
                exact hle_t.trans hinv
              have hval := abs_two_mul_add_kelvinIntegralVec_le hk hc hεpos g hz.1.le i
              rw [show 2 * weierstrassKernel t (z + y) *
                    (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i) =
                  weierstrassKernel t (z + y) *
                    (2 * (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i))
                  by ring,
                abs_mul, abs_of_nonneg (weierstrassKernel_nonneg htpos _)]
              calc weierstrassKernel t (z + y) *
                    |2 * (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)|
                  ≤ (2 * Real.sqrt (Real.pi * a))⁻¹ * ((kelvinBoundConst hk c + 1) * ‖g‖) :=
                    mul_le_mul hker hval (abs_nonneg _) (by positivity)
                _ ≤ Ca := by
                    dsimp only [Ca, MK]
                    gcongr; linarith
          _ = Ca * δ := by
              rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hδ.le, sub_zero,
                smul_eq_mul, mul_comm]
          _ = η / 4 := by dsimp only [δ]; field_simp [hCa.ne']
      have htail : |∫ z in Set.Ioi δ,
          2 * weierstrassKernel t (z + y) *
            (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)| ≤ η / 8 := by
        calc |∫ z in Set.Ioi δ,
              2 * weierstrassKernel t (z + y) *
                (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)|
            ≤ ∫ z in Set.Ioi δ,
                |2 * weierstrassKernel t (z + y) *
                  (g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i)| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ z in Set.Ioi δ, weierstrassKernel t (z + y) * (η / 8) := by
              refine MeasureTheory.setIntegral_mono_on
                (hint_full.mono_set (Set.Ioi_subset_Ioi hδ.le)).norm
                (((integrable_weierstrassKernel htpos).comp_add_right
                  (y : ℝ)).integrableOn.mul_const (η / 8))
                measurableSet_Ioi fun z hz ↦ ?_
              have hkz : 0 ≤ 2 * weierstrassKernel t (z + y) :=
                mul_nonneg zero_le_two (weierstrassKernel_nonneg htpos _)
              have hkel_z := hε z (le_of_lt hz)
              rw [dist_comm, dist_eq_norm, pi_norm_lt_iff (by positivity)] at hkel_z
              have hi_z := hkel_z i
              have heq_i : (kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z -
                  (walshProjVec α (fun j ↦ g j (ENNReal.ofReal z)) -
                    fun j ↦ g j (ENNReal.ofReal z))) i =
                  g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i := by
                have hp := congrFun (hProjVec_zero z) i
                simp only [Pi.zero_apply] at hp
                simp only [Pi.sub_apply] at hi_z ⊢
                rw [hp]; ring
              rw [heq_i, Real.norm_eq_abs] at hi_z
              rw [abs_mul, abs_of_nonneg hkz]
              calc 2 * weierstrassKernel t (z + y) *
                    |g i (ENNReal.ofReal z) + kelvinIntegralVec ((ε : ℝ)⁻¹ • c) g z i|
                  ≤ 2 * weierstrassKernel t (z + y) * (η / 16) :=
                    mul_le_mul_of_nonneg_left hi_z.le hkz
                _ = weierstrassKernel t (z + y) * (η / 8) := by ring
          _ ≤ (∫ z : ℝ, weierstrassKernel t (z + y)) * (η / 8) := by
              rw [MeasureTheory.integral_mul_const]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact MeasureTheory.setIntegral_le_integral
                ((integrable_weierstrassKernel htpos).comp_add_right (y : ℝ))
                (ae_of_all _ fun _ ↦ weierstrassKernel_nonneg htpos _)
          _ = η / 8 := by
              rw [MeasureTheory.integral_add_right_eq_self (weierstrassKernel t) (y : ℝ),
                integral_weierstrassKernel htpos, one_mul]
      exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Uniform convergence on compact subintervals of `(0, ∞)` in $\mathfrak{F}_k$**: for every
$f \in \mathfrak{F}_k$ and every $0 < a \le b$,
$e^{t A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}} f \to e^{t A^{\mathrm{sp}}_{0, \alpha(c)}} f$
uniformly on `[a, b]` as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Icc (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : FkSpace k) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦
        walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      posZeroFilter (Set.Icc a b) := by
  have hk1 : 1 ≤ k := by omega
  have hα : ∀ i, 0 ≤ walshWeights c i := fun i ↦ (walshWeights_pos hc i).le
  have hsum : ∑ i : Fin k, walshWeights c i = 1 := sum_walshWeights (by omega) hc
  let pf := walshProjToF0 (walshWeights c) f
  let g : FkSpace k := f - walshProj (walshWeights c) f
  have hreg := (tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ici hk hc pf).mono
    (fun t (ht : t ∈ Set.Icc a b) ↦ Set.mem_Ici.mpr (ha.le.trans ht.1))
  have hdir := tendstoUniformlyOn_dirichletResidual_Icc hk hc f ha b
  rw [Metric.tendstoUniformlyOn_iff] at hreg hdir ⊢
  intro η hη
  filter_upwards [hreg (η / 2) (half_pos hη), hdir (η / 2) (half_pos hη)] with ε hεr hεd t ht
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  have htpos : 0 < t := ha.trans_le (Set.mem_Icc.mp ht).1
  let Tε := (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc hεpos)
    ).toStronglyContinuousSemigroup
  let W := (walshF0Semigroup hk1 le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup
  have hdecomp : Tε.realOperator t f - walshExtendedOp hk1 hα hsum t f =
      (Tε.realOperator t (pf : FkSpace k) - (W.realOperator t pf : FkSpace k)) +
        (fun i : Fin k ↦ Tε.realOperator t g i - dirichletHalfLineOp htpos (g i)) := by
    ext i x
    have hf_split : f = (pf : FkSpace k) + g := by simp [pf, g]
    have hT_split : Tε.realOperator t f =
        Tε.realOperator t (pf : FkSpace k) + Tε.realOperator t g := by
      conv_lhs => rw [hf_split, map_add]
    have hW_split := walshExtendedOp_of_pos hk1 hα hsum htpos f i
    simp only [Pi.sub_apply, Pi.add_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply]
    have hTi := congrArg (fun φ : FkSpace k ↦ φ i x) hT_split
    have hWi := congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ x) hW_split
    simp only [Pi.add_apply, ContinuousMap.add_apply] at hTi hWi
    change Tε.realOperator t f i x - walshExtendedOp hk1 hα hsum t f i x = _
    rw [hTi, hWi]
    dsimp only [pf, g, W]
    ring
  have h1 : ‖Tε.realOperator t (pf : FkSpace k) - (W.realOperator t pf : FkSpace k)‖ < η / 2 := by
    have hstep := hεr t ht
    rw [dist_comm, dist_eq_norm] at hstep
    exact hstep
  have h2 : ‖fun i : Fin k ↦ Tε.realOperator t g i - dirichletHalfLineOp htpos (g i)‖ <
      η / 2 := by
    have hstep := hεd t ht
    rw [dist_zero_left] at hstep
    simpa only [htpos, ↓reduceDIte] using hstep
  rw [dist_comm, dist_eq_norm, hdecomp]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Theorem 4.1(b) (`\label{coo:thm1}`(b)) on `(t₀⁻¹, t₀)` in $\mathfrak{F}_k$**: for every
`t₀ > 1` and every `f ∈ FkSpace k`, the snapping-out semigroups converge uniformly on
`(t₀⁻¹, t₀)` to `walshExtendedOp`. -/
theorem tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ioo (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : FkSpace k) {t₀ : ℝ} (ht₀ : 1 < t₀) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦
        walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      posZeroFilter (Set.Ioo t₀⁻¹ t₀) :=
  (tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Icc hk hc f
    (inv_pos.mpr (zero_lt_one.trans ht₀)) t₀).mono Set.Ioo_subset_Icc_self

/-- **Theorem 4.1(b) & Section 4.1 elaboration (line 592) outside $\mathfrak{F}_k^0$**: for every
`f ∉ F0Submodule k` and `t₀ > 1`, convergence to `walshExtendedOp` holds uniformly on
`(t₀⁻¹, t₀)`, while right-continuity at `t = 0⁺` fails. -/
theorem tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_of_not_mem (hk : 2 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : f ∉ F0Submodule k)
    {t₀ : ℝ} (ht₀ : 1 < t₀) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦
        walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      posZeroFilter (Set.Ioo t₀⁻¹ t₀) ∧
    ¬ Tendsto
        (fun t : ℝ ↦
          walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f)
        (𝓝[>] 0) (𝓝 f) :=
  ⟨tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ioo hk hc f ht₀,
    fun hlim ↦ hf ((tendsto_walshExtendedOp_nhdsGT_zero_iff (by omega : 1 ≤ k)
      (fun i ↦ (walshWeights_pos hc i).le) (sum_walshWeights (by omega) hc) f).mp hlim)⟩

private lemma similarIsometry_realOperator_apply'' {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (t : ℝ) (x : X) :
    (S.similarIsometry e).toStronglyContinuousSemigroup.realOperator t (e x) =
      e (S.toStronglyContinuousSemigroup.realOperator t x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.similarIsometry_apply_apply, e.symm_apply_apply]

private lemma nonStickySnappingOutFkSemigroup_realOperator_apply (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (t : ℝ) (f : C(RayUnion k, ℝ)) :
    (nonStickySnappingOutFkSemigroup hk hc).toStronglyContinuousSemigroup.realOperator t
        (rayContinuousEquivFk k f) =
      rayContinuousEquivFk k
        ((nonStickySnappingOutSemigroup hk hc).toStronglyContinuousSemigroup.realOperator t f) :=
  similarIsometry_realOperator_apply'' (snappingOutSemigroup hk (fun _ ↦ le_rfl)
    (fun _ ↦ one_pos) (fun i ↦ (hc i).le)) (rayContinuousEquivFk k) t f

/-- **Uniform convergence on `[a, b] ⊂ (0, ∞)` in $C(S_k)$**: for every $f \in C(S_k)$ and
$0 < a \le b$, $e^{t A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}} f \to
e^{t A^{\mathrm{sp}}_{0,\alpha(c)}} f$ uniformly on `[a, b]` as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_nonStickySnappingOutSemigroup_Icc (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : C(RayUnion k, ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦
        walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      posZeroFilter (Set.Icc a b) := by
  have hFk := tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Icc hk hc
    (rayContinuousEquivFk k f) ha b
  rw [Metric.tendstoUniformlyOn_iff] at hFk ⊢
  intro η hη
  filter_upwards [hFk η hη] with ε hε t ht
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  have hstep := hε t ht
  rw [← rayContinuousEquivFk_walshExtendedSemigroupOnRay (by omega : 1 ≤ k)
      (fun i ↦ (walshWeights_pos hc i).le) (sum_walshWeights (by omega) hc) t f,
    nonStickySnappingOutFkSemigroup_realOperator_apply hk (scaledPermeability_pos hc hεpos) t f,
    dist_eq_norm, ← map_sub, (rayContinuousEquivFk k).norm_map, ← dist_eq_norm] at hstep
  exact hstep

/-- **Theorem 4.1(b) (`\label{coo:thm1}`(b)) on `(t₀⁻¹, t₀)` in $C(S_k)$**: for every `t₀ > 1`
and `f ∈ C(RayUnion k, ℝ)`, `nonStickySnappingOutSemigroup` converges uniformly on `(t₀⁻¹, t₀)` to
`walshExtendedSemigroupOnRay`. -/
theorem tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ioo (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : C(RayUnion k, ℝ)) {t₀ : ℝ} (ht₀ : 1 < t₀) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦
        walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      posZeroFilter (Set.Ioo t₀⁻¹ t₀) :=
  (tendstoUniformlyOn_nonStickySnappingOutSemigroup_Icc hk hc f
    (inv_pos.mpr (zero_lt_one.trans ht₀)) t₀).mono Set.Ioo_subset_Icc_self

/-- **Theorem 4.1(b) & Section 4.1 elaboration (line 592) on $C(S_k) \setminus C(K_{1,k})$**: for
every $f \in C(S_k) \setminus C(K_{1,k})$ and $t_0 > 1$, convergence holds uniformly on
$(t_0^{-1}, t_0)$, while right-continuity at $0^+$ fails. -/
theorem tendstoUniformlyOn_nonStickySnappingOutSemigroup_of_not_mem (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : C(RayUnion k, ℝ)} (hf : f ∉ starGraphSubmodule k)
    {t₀ : ℝ} (ht₀ : 1 < t₀) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦
        walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      posZeroFilter (Set.Ioo t₀⁻¹ t₀) ∧
    ¬ Tendsto
        (fun t : ℝ ↦
          walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f)
        (𝓝[>] 0) (𝓝 f) :=
  ⟨tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ioo hk hc f ht₀,
    fun hlim ↦ hf ((tendsto_walshExtendedSemigroupOnRay_nhdsGT_zero_iff (by omega : 1 ≤ k)
      (fun i ↦ (walshWeights_pos hc i).le) (sum_walshWeights (by omega) hc) f).mp hlim)⟩

/-- Pointwise convergence of `nonStickySnappingOutFkSemigroup` to `walshExtendedOp` for all
`t > 0`. -/
theorem tendsto_nonStickySnappingOutFkSemigroup_of_pos (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : FkSpace k) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      posZeroFilter
      (𝓝 (walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
        (sum_walshWeights (by omega) hc) t f)) :=
  (tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Icc hk hc f ht t).tendsto_at ⟨le_rfl, le_rfl⟩

/-- Pointwise convergence of `nonStickySnappingOutSemigroup` to `walshExtendedSemigroupOnRay` for
all `t > 0`. -/
theorem tendsto_nonStickySnappingOutSemigroup_of_pos (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : C(RayUnion k, ℝ)) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        (nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t f)
      posZeroFilter
      (𝓝 (walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
        (sum_walshWeights (by omega) hc) t f)) :=
  (tendstoUniformlyOn_nonStickySnappingOutSemigroup_Icc hk hc f ht t).tendsto_at ⟨le_rfl, le_rfl⟩

end IrregularConvergence

/-! ### 3. Contraction, positivity, Laplace transform, and Lerch uniqueness -/

section LaplaceAndUniqueness

variable {k : ℕ}

private lemma posZeroFilter_isCountablyGenerated : posZeroFilter.IsCountablyGenerated :=
  inferInstance

/-- Sharp contraction bound `‖walshExtendedOp‖ ≤ 1` for arbitrary strictly positive weights `α`. -/
theorem norm_walshExtendedOp_le_one (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin k, α i = 1) (t : ℝ) :
    ‖walshExtendedOp hk (fun i ↦ (hα i).le) hsum t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  rcases le_or_gt t 0 with ht | ht
  · rw [walshExtendedOp_of_nonpos hk (fun i ↦ (hα i).le) hsum ht, ContinuousLinearMap.id_apply]
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hf : f ∈ F0Submodule 1 := fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]
      rw [walshExtendedOp_coe_F0Submodule hk _ hsum t ⟨f, hf⟩]
      exact (((walshF0Semigroup hk le_rfl (fun i ↦ (hα i).le) (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t).le_opNorm ⟨f, hf⟩).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((walshF0Semigroup hk _ _ _).contracting_real t))
    · obtain ⟨c, hc, hc_eq⟩ := exists_permeability_walshWeights_eq hα hsum
      have hconv : walshExtendedOp hk (fun i ↦ (hα i).le) hsum t f =
          walshExtendedOp hk (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f := by
        subst hc_eq; rfl
      rw [hconv]
      have : posZeroFilter.NeBot := posZeroFilter_neBot
      have hlim := (tendsto_nonStickySnappingOutFkSemigroup_of_pos hk2 hc f ht).norm
      refine le_of_tendsto hlim (Eventually.of_forall fun ε ↦ ?_)
      have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
      let S := nonStickySnappingOutFkSemigroup hk2 (scaledPermeability_pos hc hεpos)
      exact ((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm f).trans
        (mul_le_of_le_one_left (norm_nonneg f) (S.contracting_real t))

/-- Positivity of `walshExtendedSemigroupOnRay`: `0 ≤ f → 0 ≤ walshExtendedSemigroupOnRay ... t f`
for all strictly positive weights `α` and all `t : ℝ`. -/
theorem walshExtendedSemigroupOnRay_nonneg (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin k, α i = 1) (t : ℝ) {f : C(RayUnion k, ℝ)} (hf : 0 ≤ f) :
    0 ≤ walshExtendedSemigroupOnRay hk (fun i ↦ (hα i).le) hsum t f := by
  rcases le_or_gt t 0 with ht | ht
  · intro p
    have h0 : walshExtendedOp hk (fun i ↦ (hα i).le) hsum t =
        ContinuousLinearMap.id ℝ (FkSpace k) :=
      walshExtendedOp_of_nonpos hk (fun i ↦ (hα i).le) hsum ht
    have heq : walshExtendedSemigroupOnRay hk (fun i ↦ (hα i).le) hsum t f = f := by
      apply (rayContinuousEquivFk k).injective
      rw [rayContinuousEquivFk_walshExtendedSemigroupOnRay, h0, ContinuousLinearMap.id_apply]
    rw [heq]; exact hf p
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · intro p
      have hf0 : f ∈ starGraphSubmodule 1 := fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]
      let f0 : F0Submodule 1 :=
        ⟨rayContinuousEquivFk 1 f, (rayContinuousEquivFk_mem_F0Submodule_iff f).mpr hf0⟩
      let fstar : C(StarGraph 1, ℝ) := (starGraphContinuousEquivF0 le_rfl).symm f0
      have hf_eq : starGraphToRayContinuous le_rfl fstar = f := by
        apply (rayContinuousEquivFk 1).injective
        ext i x
        simp only [rayContinuousEquivFk_apply, starGraphToRayContinuous_apply]
        change fstar (WedgeSum.incl _ i x) = rayContinuousEquivFk 1 f i x
        dsimp only [fstar]
        rw [starGraphContinuousEquivF0_symm_incl]
      have hfstar_nn : ∀ w : StarGraph 1, 0 ≤ fstar w := fun w ↦ by
        obtain ⟨q, rfl⟩ := rayToStarGraph_surjective le_rfl w
        have hq : fstar (rayToStarGraph 1 q) = starGraphToRayContinuous le_rfl fstar q := rfl
        rw [hq, hf_eq]
        exact hf q
      have hw := isPositiveSemigroup_iff_realOperator.mp
        (walshSemigroup_isPositive le_rfl le_rfl (fun i ↦ (hα i).le) (by simpa using hsum))
        t fstar hfstar_nn (rayToStarGraph 1 p)
      rw [← hf_eq, walshExtendedSemigroupOnRay_starGraphToRayContinuous le_rfl (fun i ↦ (hα i).le)
        hsum t fstar]
      exact hw
    · obtain ⟨c, hc, hc_eq⟩ := exists_permeability_walshWeights_eq hα hsum
      have hconv : walshExtendedSemigroupOnRay hk (fun i ↦ (hα i).le) hsum t f =
          walshExtendedSemigroupOnRay hk (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f := by
        subst hc_eq; rfl
      rw [hconv]
      intro p
      have : posZeroFilter.NeBot := posZeroFilter_neBot
      have hlim := ((continuous_eval_const p).continuousAt.tendsto).comp
        (tendsto_nonStickySnappingOutSemigroup_of_pos hk2 hc f ht)
      refine ge_of_tendsto hlim (Eventually.of_forall fun ε ↦ ?_)
      have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
      exact isPositiveSemigroup_iff_realOperator.mp
        (snappingOutSemigroup_isPositive hk2 (fun _ ↦ le_rfl) (fun _ ↦ one_pos)
          (fun i ↦ (scaledPermeability_pos hc hεpos i).le))
        t f (fun q ↦ hf q) p

/-- Positivity of `walshExtendedOp` on `FkSpace k` for strictly positive weights `α`. -/
theorem walshExtendedOp_nonneg (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin k, α i = 1) (t : ℝ) {f : FkSpace k} (hf : 0 ≤ f) :
    0 ≤ walshExtendedOp hk (fun i ↦ (hα i).le) hsum t f := by
  let g : C(RayUnion k, ℝ) := (rayContinuousEquivFk k).symm f
  have hg : 0 ≤ g := fun ⟨i, x⟩ ↦ hf i x
  have hpos := walshExtendedSemigroupOnRay_nonneg hk hα hsum t hg
  intro i x
  have h1 := hpos (i, x)
  change (rayContinuousEquivFk k (walshExtendedSemigroupOnRay hk (fun i ↦ (hα i).le) hsum t g))
      i x ≥ 0 at h1
  rwa [rayContinuousEquivFk_walshExtendedSemigroupOnRay,
    (rayContinuousEquivFk k).apply_symm_apply] at h1

/-- Sharp contraction bound `‖walshExtendedSemigroupOnRay‖ ≤ 1` for strictly positive weights `α`.
-/
theorem norm_walshExtendedSemigroupOnRay_le_one (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin k, α i = 1) (t : ℝ) :
    ‖walshExtendedSemigroupOnRay hk (fun i ↦ (hα i).le) hsum t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← (rayContinuousEquivFk k).norm_map,
    rayContinuousEquivFk_walshExtendedSemigroupOnRay]
  exact ((norm_walshExtendedOp_le_one hk hα hsum t).trans_eq rfl |> fun h ↦
    ((walshExtendedOp hk (fun i ↦ (hα i).le) hsum t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h)).trans_eq
    ((rayContinuousEquivFk k).norm_map f)

private lemma integrableOn_exp_neg_mul_const {lam C : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * C) (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  exact (h0.mul_const C).congr (ae_of_all _ fun t ↦ by dsimp only; rw [← neg_mul])

private lemma integrableOn_exp_neg_mul_walshExtendedOp (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin k, α i = 1) {lam : ℝ} (hlam : 0 < lam)
    (f : FkSpace k) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) • walshExtendedOp hk hα hsum t f)
      (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-(lam * t)) • walshExtendedOp hk hα hsum t f) (Set.Ioi 0) :=
    (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_const.mul continuous_id))).continuousOn.smul
      (continuousOn_walshExtendedOp hk hα hsum f)
  refine (integrableOn_exp_neg_mul_const hlam (C := 3 * ‖f‖)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (((walshExtendedOp hk hα hsum t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_walshExtendedOp_le hk hα hsum t) (norm_nonneg f)))
    (Real.exp_pos _).le

private lemma integrableOn_exp_neg_mul_walshExtendedSemigroupOnRay (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin k, α i = 1) {lam : ℝ} (hlam : 0 < lam)
    (f : C(RayUnion k, ℝ)) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam * t)) • walshExtendedSemigroupOnRay hk hα hsum t f)
      (Set.Ioi 0) := by
  have hF := integrableOn_exp_neg_mul_walshExtendedOp hk hα hsum hlam (rayContinuousEquivFk k f)
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • walshExtendedSemigroupOnRay hk hα hsum t f) =
      fun t : ℝ ↦ ((rayContinuousEquivFk k).symm.toContinuousLinearEquiv :
        FkSpace k →L[ℝ] C(RayUnion k, ℝ))
        (Real.exp (-(lam * t)) • walshExtendedOp hk hα hsum t (rayContinuousEquivFk k f)) :=
    funext fun t ↦ by
      apply (rayContinuousEquivFk k).injective
      rw [map_smul, map_smul, rayContinuousEquivFk_walshExtendedSemigroupOnRay]
      simp
  rw [heq]
  exact ContinuousLinearMap.integrable_comp _ hF

/-- **Laplace transform identity for `walshExtendedOp` (Section 4.1, line 592)**: for every
`lam > 0` and every `f ∈ FkSpace k`,
`∫ t in Ioi 0, exp(-(lam * t)) • walshExtendedOp ... t f = limitResolventFk 0 (fun _ ↦ 1) c hlam f`.
-/
theorem laplace_walshExtendedOp_eq_limitResolventFk (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {lam : ℝ} (hlam : 0 < lam) (f : FkSpace k) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) •
          walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f =
      limitResolventFk 0 (fun _ ↦ 1) c hlam f := by
  have : posZeroFilter.NeBot := posZeroFilter_neBot
  have : posZeroFilter.IsCountablyGenerated := posZeroFilter_isCountablyGenerated
  have hk1 : 1 ≤ k := by omega
  have hα : ∀ i, 0 ≤ walshWeights c i := fun i ↦ (walshWeights_pos hc i).le
  have hsum : ∑ i : Fin k, walshWeights c i = 1 := sum_walshWeights (by omega) hc
  have hres_lim : Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) •
          (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
            ).toStronglyContinuousSemigroup.realOperator t f)
      posZeroFilter (𝓝 (limitResolventFk 0 (fun _ ↦ 1) c hlam f)) := by
    refine (tendsto_resolvent_snappingOutGenerator hk (a := 0) (b := fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ one_pos) hc hlam f).congr fun ε ↦ ?_
    have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
    let Sε := nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc hεpos)
    have hgen : Sε.toStronglyContinuousSemigroup.generator =
        snappingOutGenerator k 0 (fun _ ↦ 1) ((ε : ℝ)⁻¹ • c) := by
      dsimp only [Sε]
      rw [nonStickySnappingOutFkSemigroup_generator_eq, nonStickySnappingOutGenerator_def]
    rw [← hgen, Sε.generator_resolvent_eq hlam]
    exact Sε.resolvent_apply lam hlam f
  have hint_lim : Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) •
          (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
            ).toStronglyContinuousSemigroup.realOperator t f)
      posZeroFilter
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) • walshExtendedOp hk1 hα hsum t f)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * ‖f‖) ?_ ?_
      (integrableOn_exp_neg_mul_const hlam) ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
      let Sε := nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc hεpos)
      exact Continuous.aestronglyMeasurable
        ((Real.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul continuous_id))).smul
          (Sε.toStronglyContinuousSemigroup.continuous_realOperator_apply f))
    · refine Eventually.of_forall fun ε ↦ ae_of_all _ fun t ↦ ?_
      have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
      let Sε := nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc hεpos)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (((Sε.toStronglyContinuousSemigroup.realOperator t).le_opNorm f).trans
          (mul_le_of_le_one_left (norm_nonneg f) (Sε.contracting_real t)))
        (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tendsto_const_nhds.smul (tendsto_nonStickySnappingOutFkSemigroup_of_pos hk hc f ht)
  exact tendsto_nhds_unique hint_lim hres_lim

/-- **Laplace transform identity for `walshExtendedSemigroupOnRay` (Section 4.1, line 592)**: for
every `lam > 0` and `f ∈ C(RayUnion k, ℝ)`,
`∫ t in Ioi 0, exp(-(lam * t)) • walshExtendedSemigroupOnRay ... t f =`
`limitResolventOnRay 0 (fun _ ↦ 1) c hlam f`. -/
theorem laplace_walshExtendedSemigroupOnRay_eq_limitResolventOnRay (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {lam : ℝ} (hlam : 0 < lam) (f : C(RayUnion k, ℝ)) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) •
          walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f =
      limitResolventOnRay 0 (fun _ ↦ 1) c hlam f := by
  have hk1 : 1 ≤ k := by omega
  have hα : ∀ i, 0 ≤ walshWeights c i := fun i ↦ (walshWeights_pos hc i).le
  have hsum : ∑ i : Fin k, walshWeights c i = 1 := sum_walshWeights (by omega) hc
  let L : FkSpace k →L[ℝ] C(RayUnion k, ℝ) := (rayContinuousEquivFk k).symm.toContinuousLinearEquiv
  have hcomm := (L.integral_comp_comm
    (integrableOn_exp_neg_mul_walshExtendedOp hk1 hα hsum hlam (rayContinuousEquivFk k f))).symm
  have hlap := congrArg L (laplace_walshExtendedOp_eq_limitResolventFk hk hc hlam
    (rayContinuousEquivFk k f))
  rw [hcomm] at hlap
  have heq : (fun t : ℝ ↦ L (Real.exp (-(lam * t)) •
        walshExtendedOp hk1 hα hsum t (rayContinuousEquivFk k f))) =
      fun t : ℝ ↦ Real.exp (-(lam * t)) •
        walshExtendedSemigroupOnRay hk1 hα hsum t f := funext fun t ↦ by
    rw [map_smul]
    rfl
  rw [heq] at hlap
  exact hlap

/-- **Lerch uniqueness on `FkSpace k`**: any trajectory `U : ℝ → FkSpace k` continuous on `(0, ∞)`
with `t ↦ exp(-(s₀ * t)) • U t` integrable on `(0, ∞)` whose Laplace transform equals
`limitResolventFk 0 (fun _ ↦ 1) c s f` for all `s ≥ s₀` (`s₀ > 0`) agrees with
`t ↦ walshExtendedOp ... t f` on all of `(0, ∞)`. -/
theorem eqOn_walshExtendedOp_of_laplace_eq_limitResolventFk (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {s₀ : ℝ} (hs₀ : 0 < s₀) (f : FkSpace k) (U : ℝ → FkSpace k)
    (hU_cont : ContinuousOn U (Set.Ioi 0))
    (hU_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) • U t) (Set.Ioi 0))
    (hU_lap : ∀ (s : ℝ) (hs : s₀ ≤ s),
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) • U t =
        limitResolventFk 0 (fun _ ↦ 1) c (hs₀.trans_le hs) f) :
    Set.EqOn U
      (fun t : ℝ ↦
        walshExtendedOp (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      (Set.Ioi 0) := by
  have hk1 : 1 ≤ k := by omega
  have hα : ∀ i, 0 ≤ walshWeights c i := fun i ↦ (walshWeights_pos hc i).le
  have hsum : ∑ i : Fin k, walshWeights c i = 1 := sum_walshWeights (by omega) hc
  intro t ht
  ext i x
  let L := fkEvalCLM' k i x
  have hU_int_s : ∀ (s : ℝ), s₀ ≤ s →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) • U u) (Set.Ioi 0) := fun s hs ↦ by
    have heq : (fun u : ℝ ↦ Real.exp (-(s * u)) • U u) =
        fun u : ℝ ↦ Real.exp (-((s - s₀) * u)) • (Real.exp (-(s₀ * u)) • U u) := funext fun u ↦ by
      rw [smul_smul, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    refine hU_int.norm.mono' ((Real.continuous_exp.comp
      (continuous_neg.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.smul
        hU_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs) (le_of_lt hu))))
  have h_eq : Set.EqOn (fun u ↦ L (U u))
      (fun u ↦ L (walshExtendedOp hk1 hα hsum u f)) (Set.Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn (s₀ := s₀)
      ((L.continuous.comp_continuousOn hU_cont))
      (L.continuous.comp_continuousOn (continuousOn_walshExtendedOp hk1 hα hsum f)) ?_ ?_ ?_
    · exact (L.integrable_comp hU_int).congr
        (ae_of_all _ fun u ↦ by dsimp only; rw [map_smul, smul_eq_mul])
    · exact (L.integrable_comp
        (integrableOn_exp_neg_mul_walshExtendedOp hk1 hα hsum hs₀ f)).congr
        (ae_of_all _ fun u ↦ by dsimp only; rw [map_smul, smul_eq_mul])
    · intro s hs
      have hcomm1 := L.integral_comp_comm (hU_int_s s hs)
      have hW_s := integrableOn_exp_neg_mul_walshExtendedOp hk1 hα hsum (hs₀.trans_le hs) f
      have hcomm2 := (L.integral_comp_comm hW_s).symm
      have hL_eq : L (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • U u) =
          L (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • walshExtendedOp hk1 hα hsum u f) := by
        rw [hU_lap s hs, laplace_walshExtendedOp_eq_limitResolventFk hk hc (hs₀.trans_le hs) f]
      have heq1 : (fun u : ℝ ↦ Real.exp (-(s * u)) * L (U u)) =
          fun u : ℝ ↦ L (Real.exp (-(s * u)) • U u) :=
        funext fun u ↦ by rw [map_smul, smul_eq_mul]
      have heq2 : (fun u : ℝ ↦ Real.exp (-(s * u)) * L (walshExtendedOp hk1 hα hsum u f)) =
          fun u : ℝ ↦ L (Real.exp (-(s * u)) • walshExtendedOp hk1 hα hsum u f) :=
        funext fun u ↦ by rw [map_smul, smul_eq_mul]
      rw [heq1, heq2]
      exact hcomm1.trans (hL_eq.trans hcomm2)
  exact h_eq ht

/-- **Lerch uniqueness on $C(S_k)$**: any trajectory `U : ℝ → C(RayUnion k, ℝ)` continuous on
`(0, ∞)` with `t ↦ exp(-(s₀ * t)) • U t` integrable on `(0, ∞)` whose Laplace transform equals
`limitResolventOnRay 0 (fun _ ↦ 1) c s f` for all `s ≥ s₀` (`s₀ > 0`) agrees with
`t ↦ walshExtendedSemigroupOnRay ... t f` on all of `(0, ∞)`. -/
theorem eqOn_walshExtendedSemigroupOnRay_of_laplace_eq_limitResolventOnRay (hk : 2 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {s₀ : ℝ} (hs₀ : 0 < s₀) (f : C(RayUnion k, ℝ))
    (U : ℝ → C(RayUnion k, ℝ)) (hU_cont : ContinuousOn U (Set.Ioi 0))
    (hU_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) • U t) (Set.Ioi 0))
    (hU_lap : ∀ (s : ℝ) (hs : s₀ ≤ s),
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) • U t =
        limitResolventOnRay 0 (fun _ ↦ 1) c (hs₀.trans_le hs) f) :
    Set.EqOn U
      (fun t : ℝ ↦
        walshExtendedSemigroupOnRay (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f)
      (Set.Ioi 0) := by
  let L : C(RayUnion k, ℝ) →L[ℝ] FkSpace k := (rayContinuousEquivFk k).toContinuousLinearEquiv
  have hU_fk_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) • L (U t)) (Set.Ioi 0) :=
    (L.integrable_comp hU_int).congr (ae_of_all _ fun t ↦ (map_smul L _ _).symm)
  have hU_fk_lap : ∀ (s : ℝ) (hs : s₀ ≤ s),
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) • L (U t) =
        limitResolventFk 0 (fun _ ↦ 1) c (hs₀.trans_le hs) (rayContinuousEquivFk k f) := by
    intro s hs
    have hU_int_s : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) • U u) (Set.Ioi 0) := by
      have heq : (fun u : ℝ ↦ Real.exp (-(s * u)) • U u) =
          fun u : ℝ ↦ Real.exp (-((s - s₀) * u)) • (Real.exp (-(s₀ * u)) • U u) :=
        funext fun u ↦ by rw [smul_smul, ← Real.exp_add]; congr 2; ring
      rw [heq]
      refine hU_int.norm.mono' ((Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.smul
          hU_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs) (le_of_lt hu))))
    have hcomm := (L.integral_comp_comm hU_int_s).symm
    have heq_f : (fun u : ℝ ↦ Real.exp (-(s * u)) • L (U u)) =
        fun u ↦ L (Real.exp (-(s * u)) • U u) := funext fun u ↦ (map_smul L _ _).symm
    rw [heq_f, ← hcomm, hU_lap s hs]
    exact rayContinuousEquivFk_limitResolventOnRay 0 (fun _ ↦ 1) c (hs₀.trans_le hs) f
  have hfk := eqOn_walshExtendedOp_of_laplace_eq_limitResolventFk hk hc hs₀
    (rayContinuousEquivFk k f) (fun t ↦ L (U t)) (L.continuous.comp_continuousOn hU_cont)
    hU_fk_int hU_fk_lap
  intro t ht
  apply (rayContinuousEquivFk k).injective
  rw [rayContinuousEquivFk_walshExtendedSemigroupOnRay]
  exact hfk ht

end LaplaceAndUniqueness

/-! ### 4. Concrete non-vacuity witness on $k = 3$ rays -/

section Witness

/-- Concrete asymmetric $k = 3$ witness (`c = ![1, 2, 3]`, `t₀ = 2`) for Theorem 4.1(b) on
`g₀ ∈ C(RayUnion 3, ℝ) \ starGraphSubmodule 3`:
1. `nonStickySnappingOutSemigroup` converges uniformly on `(1/2, 2)` to
   `walshExtendedSemigroupOnRay`.
2. Right-continuity at `0⁺` fails for the limit orbit at `g₀`.
3. `walshExtendedSemigroupOnRay` is a positive contraction whose Laplace transform equals
   `limitResolventOnRay` on `(0, ∞)`. -/
theorem exists_irregularConvergence_witness_fin_three :
    ∃ (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (g₀ : C(RayUnion 3, ℝ)),
      g₀ ∉ starGraphSubmodule 3 ∧
      TendstoUniformlyOn
        (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
          (nonStickySnappingOutSemigroup (by omega : 2 ≤ 3)
              (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
            ).toStronglyContinuousSemigroup.realOperator t g₀)
        (fun t : ℝ ↦
          walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t g₀)
        posZeroFilter (Set.Ioo (2 : ℝ)⁻¹ 2) ∧
      ¬ Tendsto
          (fun t : ℝ ↦
            walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) (fun i ↦ (walshWeights_pos hc i).le)
              (sum_walshWeights (by omega) hc) t g₀)
          (𝓝[>] 0) (𝓝 g₀) ∧
      (∀ t : ℝ, ‖walshExtendedSemigroupOnRay (by omega : 1 ≤ 3)
          (fun i ↦ (walshWeights_pos hc i).le) (sum_walshWeights (by omega) hc) t‖ ≤ 1) ∧
      (∀ {lam : ℝ} (hlam : 0 < lam),
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(lam * t)) •
            walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) (fun i ↦ (walshWeights_pos hc i).le)
              (sum_walshWeights (by omega) hc) t g₀ =
        limitResolventOnRay 0 (fun _ ↦ 1) c hlam g₀) := by
  let c : Fin 3 → ℝ := ![1, 2, 3]
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  let g₀ : C(RayUnion 3, ℝ) :=
    (rayContinuousEquivFk 3).symm (fun i ↦ ContinuousMap.const ℝ≥0∞ (i : ℝ))
  have hg₀ : g₀ ∉ starGraphSubmodule 3 := fun hmem ↦ by
    have h01 := (mem_starGraphSubmodule_iff g₀).mp hmem 0 1
    simp [g₀] at h01
  have hthm := tendstoUniformlyOn_nonStickySnappingOutSemigroup_of_not_mem (by omega) hc hg₀
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨c, hc, g₀, hg₀, hthm.1, hthm.2,
    fun t ↦ norm_walshExtendedSemigroupOnRay_le_one (by omega) (walshWeights_pos hc)
      (sum_walshWeights (by omega) hc) t,
    fun hlam ↦ laplace_walshExtendedSemigroupOnRay_eq_limitResolventOnRay (by omega) hc hlam g₀⟩

end Witness

end Papers.arxiv_2406_16800

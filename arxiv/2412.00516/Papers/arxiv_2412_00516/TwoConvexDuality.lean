module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import Papers.arxiv_2412_00516.Defs

import PaperLib.Probability.ConvexOrder.MultidimStrassen
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Basic

/-!
# Minimal-Variance Duality, Equilibrium Three-Plans, and $C^{1,1}$ Semiconcavity Envelopes

Section 3.1–3.3 intermediate duality theory, convex-order characterizations, $W^{2,\infty}$ Hessian
bounds, and Moreau–Fenchel semiconcavity envelopes for *Kantorovich-Rubinstein duality theory for
the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under standard
Lean axioms:

1. **Minimal-variance bounds and two-convex duality**: convolution dominance in
   `ConvexDominantSet`, two-sided variance bounds, primal attainment of `minVarValue`, zero-gap
   duality `minVarValue μ ν = dualTwoConvexValue μ ν`, and joint primal-dual optimality criteria.
2. **Martingale and convex-order characterization of equilibrium three-plans**: equivalence of
   `MeasureTheory.IsEquilibriumThreePlan` with pairs of one-step martingale couplings and
   identification of `ConvexDominantSet` as third marginals of equilibrium three-plans.
3. **Four-way $C^{1,1}$ Hessian characterization, $\mathcal{L}$-transform, and two-convex bridge**:
   equivalence of $1$-Lipschitz-gradient $C^{1,1}$ regularity, $W^{2,\infty}_{\mathrm{loc}}$
   Loewner Hessian bounds $-\mathrm{Id} \le \nabla^2 u \le \mathrm{Id}$, two-sided quadratic
   convexity, and Le Gruyer's three-point inequality with unique jet field $U = \nabla u$; the
   minorant class `MemMinorantClassG` and Fenchel-biconjugate operator `transformL`; and the
   identity `hessianKRValue (FirstOrderLoad.ofMeasure μ ν) + (measureVariance μ +
   measureVariance ν) / 2 = dualTwoConvexValue μ ν`.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 3.1, Eq. (3.2) `\label{Vbounds}` and Proposition 3.1 `\label{duality-2convex}`
  (lines 935–1000): `conv_sub_measureMean_mem_convexDominantSet`,
  `conv_mem_convexDominantSet_of_measureMean_eq_zero`, `ConvexDominantSet_nonempty`,
  `max_measureVariance_le_minVarValue_and_le_add`, `exists_minimizer_minVarValue`,
  `minVarValue_eq_dualTwoConvexValue`, `isOptimal_minVar_and_twoConvex_iff`.
* Subsection 3.2, Lemma 3.2 `\label{Sigmamunu=Amunu}` (lines 1005–1043):
  `isEquilibriumThreePlan_iff_martingale_marginals`, `convexDominantSet_eq_thirdMarginal_image`.
* Subsection 3.3, Lemma 3.3 `\label{lipConv}`, Lemma 3.4 `\label{fundamental}` / `\label{lem:LL}`,
  and Proposition 3.5 `\label{LCP=2convex}` (lines 1046–1169): `eq_gradient_of_threePoint_le`,
  `hasOneLipGrad_tfae`, `hasOneLipGrad_iff_hasWeakHessian_mem_Icc`,
  `hasOneLipGrad_iff_exists_continuous_threePoint_le`, `MemMinorantClassG`,
  `memMinorantClassG_iff_quad_bound`, `transformL`, `MemMinorantClassG.transformL`,
  `le_transformL`, `transformL_eq_self_iff`, `transformL_idem`,
  `isConvexC11_transformL_and_hasOneLipGrad`,
  `hessianKRValue_add_half_variance_eq_dualTwoConvexValue`,
  `twoConvexFeasible_and_optimal_of_hasOneLipGrad`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Minimal-Variance Bounds, $C^{1,1}$ Growth, and Two-Convex Duality -/

section TwoConvexHelpers

private lemma hasOneLipGrad_inv_add_one_mul_of_isConvexC11 {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsConvexC11 φ) :
    ∃ M : ℝ, 0 < M ∧ MeasureTheory.HasOneLipGrad (fun x ↦ M⁻¹ * φ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, hφ_c1, L, hL⟩ := isConvexC11_iff.mp hφ
  let M : ℝ := (L : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, MeasureTheory.hasOneLipGrad_iff_fderiv.mpr ?_⟩
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  have hfd : ∀ x : E, HasFDerivAt (fun z ↦ M⁻¹ * φ z) (M⁻¹ • fderiv ℝ φ x) x :=
    fun x ↦ (hφ_diff x).hasFDerivAt.const_mul M⁻¹
  have hL_fd : LipschitzWith L (fderiv ℝ φ) := by
    rwa [← toDual_comp_gradient, (toDual ℝ E).isometry.lipschitzWith_iff L]
  refine ⟨fun x ↦ (hfd x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(hfd x).fderiv, (hfd y).fderiv, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), NNReal.coe_one, one_mul]
  have hle := hL_fd.dist_le_mul x y
  rw [dist_eq_norm] at hle
  calc M⁻¹ * ‖fderiv ℝ φ x - fderiv ℝ φ y‖
      ≤ M⁻¹ * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM_pos.le)
    _ ≤ 1 * ‖x - y‖ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_mul_le_iff₀ hM_pos, mul_one]
        dsimp [M]; linarith
    _ = dist x y := by rw [one_mul, dist_eq_norm]

/-- Every convex $C^{1,1}$ function belongs to the quadratic-growth space `MemXp 2`. -/
theorem IsConvexC11.memXp {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsConvexC11 φ) :
    MemXp 2 φ := by
  obtain ⟨M, hM_pos, hv⟩ := hasOneLipGrad_inv_add_one_mul_of_isConvexC11 hφ
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ M⁻¹ * φ x
  refine memXp_iff.mpr ⟨(isConvexC11_iff.mp hφ).2.1.continuous,
    M * (|v 0| + ‖gradient v 0‖ + 1), fun x ↦ ?_⟩
  have hφx : φ x = M * v x := by dsimp [v]; field_simp [hM_pos.ne']
  have h1 := hv.abs_sub_taylor_le x
  have ha1 : |v x| ≤ |v 0 + ⟪gradient v 0, x⟫| + |v x - v 0 - ⟪gradient v 0, x⟫| := by
    have htr : v x = (v 0 + ⟪gradient v 0, x⟫) + (v x - v 0 - ⟪gradient v 0, x⟫) := by ring
    conv_lhs => rw [htr]
    exact abs_add_le (v 0 + ⟪gradient v 0, x⟫) (v x - v 0 - ⟪gradient v 0, x⟫)
  have ha2 : |v 0 + ⟪gradient v 0, x⟫| ≤ |v 0| + ‖gradient v 0‖ * ‖x‖ :=
    (abs_add_le (v 0) ⟪gradient v 0, x⟫).trans
      (add_le_add le_rfl (abs_real_inner_le_norm (gradient v 0) x))
  have h2 : |v x| ≤ |v 0| + ‖gradient v 0‖ * ‖x‖ + ‖x‖ ^ 2 / 2 := by linarith
  rw [Real.norm_eq_abs, hφx, abs_mul, abs_of_pos hM_pos, Real.rpow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
  nlinarith [h2, sq_nonneg (‖x‖ - 1), norm_nonneg x, norm_nonneg (gradient v 0), abs_nonneg (v 0)]

/-- Every convex $C^{1,1}$ function is integrable against any finite Borel measure with finite
second moment (`MemLp id 2`). -/
theorem IsConvexC11.integrable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsConvexC11 φ)
    {η : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure η]
    (hη : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 η) :
    Integrable φ η := by
  obtain ⟨M, hM_pos, hv⟩ := hasOneLipGrad_inv_add_one_mul_of_isConvexC11 hφ
  exact ((hv.integrable hη).const_mul M).congr
    (ae_of_all η fun x ↦ by dsimp only; field_simp [hM_pos.ne'])

private lemma isConvexC11_half_norm_sub_sq_sub {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MeasureTheory.HasOneLipGrad u) :
    IsConvexC11 (fun z ↦ ‖z - z₀‖ ^ 2 / 2 - u z) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hconv_sub, _⟩ := MeasureTheory.hasOneLipGrad_iff_convexOn.mp hu
  obtain ⟨hu_c1, hu_lip⟩ := MeasureTheory.hasOneLipGrad_iff.mp hu
  have haff_conv : ConvexOn ℝ Set.univ (fun z : E ↦ ⟪-z₀, z⟫ + ‖z₀‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination (-(‖z₀‖ ^ 2 / 2)) * hab
  have heq : (fun z : E ↦ ‖z - z₀‖ ^ 2 / 2 - u z) =
      fun z ↦ (‖z‖ ^ 2 / 2 - u z) + (⟪-z₀, z⟫ + ‖z₀‖ ^ 2 / 2) := by
    funext z; rw [norm_sub_sq_real, inner_neg_left, real_inner_comm z₀ z]; ring
  refine isConvexC11_iff.mpr ⟨by rw [heq]; exact hconv_sub.add haff_conv, ?_, 2, ?_⟩
  · exact (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const 2).sub hu_c1
  · have hgrad : ∀ z : E,
        gradient (fun w : E ↦ ‖w - z₀‖ ^ 2 / 2 - u w) z = (z - z₀) - gradient u z := fun z ↦ by
      have hq : HasFDerivAt (fun w : E ↦ ‖w - z₀‖ ^ 2 / 2) (toDual ℝ E (z - z₀)) z := by
        have heq_q : (fun w : E ↦ ‖w - z₀‖ ^ 2 / 2) = fun w ↦ (2 : ℝ)⁻¹ * ‖w - z₀‖ ^ 2 := by
          funext w; ring
        rw [heq_q]
        convert (TauCeti.hasGradientAt_norm_sq_sub z₀ z).hasFDerivAt.const_mul (2 : ℝ)⁻¹ using 1
        rw [map_smul, inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
      convert hq.sub (hu_c1.differentiable one_ne_zero z).hasGradientAt.hasFDerivAt using 1
      exact map_sub (toDual ℝ E) (z - z₀) (gradient u z)
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad x, hgrad y, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm,
      show (x - z₀ - gradient u x) - (y - z₀ - gradient u y) =
        (x - y) - (gradient u x - gradient u y) by abel]
    have h1 := norm_sub_le (x - y) (gradient u x - gradient u y)
    have h2 := hu.norm_gradient_sub_le x y
    linarith

private lemma twoConvexFeasible_of_hasOneLipGrad {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MeasureTheory.HasOneLipGrad u) :
    TwoConvexFeasible z₀ (fun z ↦ ‖z - z₀‖ ^ 2 / 2 - u z)
      (fun z ↦ ‖z - z₀‖ ^ 2 / 2 + u z) := by
  refine twoConvexFeasible_iff.mpr ⟨isConvexC11_half_norm_sub_sq_sub z₀ hu, ?_,
    fun z ↦ by linarith⟩
  simpa only [sub_neg_eq_add] using isConvexC11_half_norm_sub_sq_sub z₀ hu.neg

private lemma convexDominantSet_eq_setOf_memLp_convexOrder {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ConvexDominantSet μ ν =
      { ρ | MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ ∧
        ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ } := by
  ext ρ
  rw [mem_convexDominantSet_iff]
  exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2.hasFiniteFirstMoment_right.isProbabilityMeasure, h1, h2, h3⟩⟩

end TwoConvexHelpers

section Subsection31

/-- **Shifted convolution dominance**: for equal-barycentre probability measures
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$, the convolution $\mu \ast (\mathrm{id} - [\mu])_\# \nu$
belongs to `ConvexDominantSet μ ν` and has variance $\mathrm{Var}(\mu) + \mathrm{Var}(\nu)$. -/
theorem conv_sub_measureMean_mem_convexDominantSet {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    μ ∗ (ν.map fun y ↦ y - measureMean μ) ∈ ConvexDominantSet μ ν ∧
      measureVariance (μ ∗ (ν.map fun y ↦ y - measureMean μ)) =
        measureVariance μ + measureVariance ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let m : E := measureMean μ
  let T : E × E → E × E × E := fun q ↦ (q.1, q.2, q.1 + (q.2 - m))
  have hT_cont : Continuous T := by fun_prop
  have hT_meas : Measurable T := hT_cont.measurable
  let π₀ : Measure (E × E × E) := (μ.prod ν).map T
  have : IsProbabilityMeasure π₀ :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hfst_lp : MemLp (Prod.fst : E × E → E) 2 (μ.prod ν) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by change MemLp id 2 (μ.prod ν).fst; rw [Measure.fst_prod]; exact hμ)
  have hsnd_lp : MemLp (Prod.snd : E × E → E) 2 (μ.prod ν) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by change MemLp id 2 (μ.prod ν).snd; rw [Measure.snd_prod]; exact hν)
  have hπ₀_lp : MemLp (id : E × E × E → E × E × E) 2 π₀ := by
    refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable hT_meas.aemeasurable).mpr ?_
    rw [Function.id_comp]
    refine ((hfst_lp.norm.add hsnd_lp.norm).add
      (hfst_lp.add (hsnd_lp.sub (memLp_const m))).norm).mono' hT_cont.aestronglyMeasurable
      (ae_of_all (μ.prod ν) fun q ↦ ?_)
    simp only [T, Pi.add_apply, Pi.sub_apply, Prod.norm_def]
    rcases le_total ‖q.1‖ (max ‖q.2‖ ‖q.1 + (q.2 - m)‖) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total ‖q.2‖ ‖q.1 + (q.2 - m)‖ with h2 | h2
      · rw [max_eq_right h2]; linarith [norm_nonneg q.1, norm_nonneg q.2]
      · rw [max_eq_left h2]; linarith [norm_nonneg q.1, norm_nonneg (q.1 + (q.2 - m))]
    · rw [max_eq_left h1]; linarith [norm_nonneg q.2, norm_nonneg (q.1 + (q.2 - m))]
  have hμ_int : Integrable (fun x : E ↦ x) μ := hμ.integrable one_le_two
  have hν_int : Integrable (fun y : E ↦ y) ν := hν.integrable one_le_two
  have hzero_mean : ∀ {η : Measure E}, [IsProbabilityMeasure η] → Integrable (fun y : E ↦ y) η →
      measureMean η = m → ∀ v : E, ∫ y : E, ⟪y - m, v⟫ ∂η = 0 := fun {η} _ hη hm v ↦ by
    have hcomm := (innerSL ℝ v).integral_comp_comm (hη.sub (integrable_const m))
    change ∫ y : E, ⟪v, y - m⟫ ∂η = ⟪v, ∫ y : E, (y - m) ∂η⟫ at hcomm
    rw [show (fun y : E ↦ ⟪y - m, v⟫) = fun y ↦ ⟪v, y - m⟫ by ext y; exact real_inner_comm _ _,
      hcomm, integral_sub hη (integrable_const m), ← measureMean_def, hm, integral_const,
      probReal_univ, one_smul, sub_self, inner_zero_right]
  have hπ₀_eq : MeasureTheory.IsEquilibriumThreePlan π₀ μ ν := by
    refine MeasureTheory.isEquilibriumThreePlan_iff.mpr ⟨inferInstance, hπ₀_lp,
      by rw [Measure.map_map measurable_fst hT_meas]; exact Measure.fst_prod,
      by rw [Measure.map_map (by fun_prop) hT_meas]; exact Measure.snd_prod,
      fun Φ hΦ_cd hΦ_cs ↦ ?_, fun Ψ hΨ_cd hΨ_cs ↦ ?_⟩
    · have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.1, Φ p.1⟫ :=
        ((continuous_snd.comp continuous_snd).sub continuous_fst).inner
          (hΦ_cd.continuous.comp continuous_fst)
      obtain ⟨MΦ, hMΦ⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cd.continuous
      have hint : Integrable (fun q : E × E ↦ ⟪q.2 - m, Φ q.1⟫) (μ.prod ν) := by
        refine (((hsnd_lp.sub (memLp_const m)).integrable one_le_two).norm.const_mul
          (max MΦ 0)).mono'
          ((continuous_snd.sub continuous_const).inner
            (hΦ_cd.continuous.comp continuous_fst)).aestronglyMeasurable
          (ae_of_all _ fun q ↦ ?_)
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hMΦ q.1).trans (le_max_left _ _)) (norm_nonneg _))
      rw [integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable,
        show (fun q : E × E ↦ ⟪(T q).2.2 - (T q).1, Φ (T q).1⟫) = fun q ↦ ⟪q.2 - m, Φ q.1⟫ by
          ext q; simp only [T, add_sub_cancel_left],
        integral_prod _ hint]
      exact integral_eq_zero_of_ae (ae_of_all μ fun x ↦ hzero_mean hν_int hmean.symm (Φ x))
    · have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ :=
        ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).inner
          (hΨ_cd.continuous.comp (continuous_fst.comp continuous_snd))
      obtain ⟨MΨ, hMΨ⟩ := hΨ_cs.exists_bound_of_continuous hΨ_cd.continuous
      have hint : Integrable (fun q : E × E ↦ ⟪q.1 - m, Ψ q.2⟫) (μ.prod ν) := by
        refine (((hfst_lp.sub (memLp_const m)).integrable one_le_two).norm.const_mul
          (max MΨ 0)).mono'
          ((continuous_fst.sub continuous_const).inner
            (hΨ_cd.continuous.comp continuous_snd)).aestronglyMeasurable
          (ae_of_all _ fun q ↦ ?_)
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hMΨ q.2).trans (le_max_left _ _)) (norm_nonneg _))
      rw [integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable,
        show (fun q : E × E ↦ ⟪(T q).2.2 - (T q).2.1, Ψ (T q).2.1⟫) = fun q ↦ ⟪q.1 - m, Ψ q.2⟫ by
          ext q; simp only [T]; congr 1; abel,
        integral_prod_symm _ hint]
      exact integral_eq_zero_of_ae (ae_of_all ν fun y ↦ hzero_mean hμ_int rfl (Ψ y))
  have htrd_eq : π₀.map (fun p : E × E × E ↦ p.2.2) = μ ∗ (ν.map fun y ↦ y - m) := by
    have hsub_meas : Measurable (fun y : E ↦ y - m) := measurable_sub_const m
    have : IsProbabilityMeasure (ν.map fun y ↦ y - m) :=
      (Measure.isProbabilityMeasure_map_iff hsub_meas.aemeasurable).mpr inferInstance
    rw [Measure.conv, ← Measure.map_id (μ := μ),
      Measure.map_prod_map μ ν measurable_id hsub_meas,
      Measure.map_map (by fun_prop) (measurable_id.prodMap hsub_meas),
      Measure.map_map (by fun_prop) hT_meas]
    rfl
  have hmem : μ ∗ (ν.map fun y ↦ y - m) ∈ ConvexDominantSet μ ν := by
    rw [← htrd_eq, mem_convexDominantSet_iff]
    exact ⟨hπ₀_eq.isProbabilityMeasure_third, hπ₀_eq.memLp_third,
      hπ₀_eq.convexOrder_left, hπ₀_eq.convexOrder_right⟩
  refine ⟨hmem, ?_⟩
  have hcost_var := MeasureTheory.threePointCost_eq_variance_sub hπ₀_eq
  rw [htrd_eq] at hcost_var
  have hcost_val :
      MeasureTheory.threePointCost π₀ = (measureVariance μ + measureVariance ν) / 2 := by
    have h1_int : Integrable (fun q : E × E ↦ ‖q.1 - m‖ ^ 2) (μ.prod ν) :=
      (hfst_lp.sub (memLp_const m)).integrable_norm_pow two_ne_zero
    have h2_int : Integrable (fun q : E × E ↦ ‖q.2 - m‖ ^ 2) (μ.prod ν) :=
      (hsnd_lp.sub (memLp_const m)).integrable_norm_pow two_ne_zero
    rw [MeasureTheory.threePointCost_def,
      integral_map hT_meas.aemeasurable (by fun_prop : Continuous fun p : E × E × E ↦
        (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2).aestronglyMeasurable,
      show (fun q : E × E ↦ (‖(T q).2.2 - (T q).1‖ ^ 2 + ‖(T q).2.2 - (T q).2.1‖ ^ 2) / 2) =
        fun q ↦ (‖q.2 - m‖ ^ 2 + ‖q.1 - m‖ ^ 2) / 2 by
          ext q; simp only [T, add_sub_cancel_left]
          rw [show q.1 + (q.2 - m) - q.2 = q.1 - m by abel],
      integral_div, integral_add h2_int h1_int, integral_prod_symm _ h1_int,
      integral_prod _ h2_int]
    simp only [integral_const, probReal_univ, one_smul, measureVariance_def, m, hmean]
    ring
  linarith

/-- Centered convolution dominance: for centered probability measures $\mu, \nu \in
\mathcal{P}_2(\mathbb{R}^d)$ (`measureMean μ = 0`, `measureMean ν = 0`), $\mu \ast \nu$ belongs to
`ConvexDominantSet μ ν` with variance $\mathrm{Var}(\mu) + \mathrm{Var}(\nu)$. -/
theorem conv_mem_convexDominantSet_of_measureMean_eq_zero {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hμ0 : measureMean μ = 0) (hν0 : measureMean ν = 0) :
    μ ∗ ν ∈ ConvexDominantSet μ ν ∧
      measureVariance (μ ∗ ν) = measureVariance μ + measureVariance ν := by
  have h := conv_sub_measureMean_mem_convexDominantSet hμ hν (hμ0.trans hν0.symm)
  simpa only [hμ0, sub_zero, Measure.map_id'] using h

/-- Nonemptiness of `ConvexDominantSet μ ν` for equal-barycentre probability measures in
$\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem ConvexDominantSet_nonempty {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (ConvexDominantSet μ ν).Nonempty :=
  ⟨μ ∗ (ν.map fun y ↦ y - measureMean μ),
    (conv_sub_measureMean_mem_convexDominantSet hμ hν hmean).1⟩

/-- **Two-sided variance bounds**: for equal-barycentre probability measures
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\max(\mathrm{Var}(\mu), \mathrm{Var}(\nu)) \le \mathcal{V}(\mu, \nu) \le
\mathrm{Var}(\mu) + \mathrm{Var}(\nu)$. -/
theorem max_measureVariance_le_minVarValue_and_le_add {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    max (measureVariance μ) (measureVariance ν) ≤ minVarValue μ ν ∧
      minVarValue μ ν ≤ measureVariance μ + measureVariance ν := by
  obtain ⟨hconv_mem, hconv_var⟩ := conv_sub_measureMean_mem_convexDominantSet hμ hν hmean
  rw [minVarValue_def]
  refine ⟨le_csInf ⟨_, _, hconv_mem, rfl⟩ ?_, ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨_, hρ_lp, hμρ, hνρ⟩ := mem_convexDominantSet_iff.mp hρ
    exact max_le (ProbabilityTheory.measureVariance_le_of_convexOrder hμρ hμ hρ_lp)
      (ProbabilityTheory.measureVariance_le_of_convexOrder hνρ hν hρ_lp)
  · rw [← hconv_var]
    exact csInf_le ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact measureVariance_nonneg ρ⟩
      ⟨_, hconv_mem, rfl⟩

/-- **Attainment of minimal variance**: for equal-barycentre probability measures
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$, there exists $\rho \in \mathcal{A}(\mu, \nu)$ attaining
`minVarValue μ ν`. -/
theorem exists_minimizer_minVarValue {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ ρ ∈ ConvexDominantSet μ ν, measureVariance ρ = minVarValue μ ν := by
  obtain ⟨ρ₀, hρ₀_lp, hμρ₀, hνρ₀, hmin, _⟩ :=
    MeasureTheory.exists_convexOrder_measureVariance_eq hμ hν hmean
  have hmem : ρ₀ ∈ ConvexDominantSet μ ν := by
    rw [convexDominantSet_eq_setOf_memLp_convexOrder]
    exact ⟨hρ₀_lp, hμρ₀, hνρ₀⟩
  refine ⟨ρ₀, hmem, le_antisymm ?_ ?_⟩
  · rw [minVarValue_def, convexDominantSet_eq_setOf_memLp_convexOrder]
    exact le_csInf ⟨measureVariance ρ₀, ρ₀, ⟨hρ₀_lp, hμρ₀, hνρ₀⟩, rfl⟩
      (by rintro _ ⟨η, hη, rfl⟩; exact hmin hη)
  · rw [minVarValue_def]
    exact csInf_le ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact measureVariance_nonneg ρ⟩ ⟨ρ₀, hmem, rfl⟩

private lemma twoConvex_weak_duality_chain {d : ℕ}
    {μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hρ : ρ ∈ ConvexDominantSet μ ν)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfeas : TwoConvexFeasible (measureMean μ) φ ψ) :
    (∫ x, φ x ∂μ ≤ ∫ z, φ z ∂ρ) ∧
      (∫ y, ψ y ∂ν ≤ ∫ z, ψ z ∂ρ) ∧
      (∫ z, φ z ∂ρ) + (∫ z, ψ z ∂ρ) ≤ measureVariance ρ := by
  obtain ⟨hρ_prob, hρ_lp, hμρ, hνρ⟩ := mem_convexDominantSet_iff.mp hρ
  have : IsProbabilityMeasure μ := hμρ.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hνρ.hasFiniteFirstMoment_left.isProbabilityMeasure
  obtain ⟨hφ, hψ, hsum⟩ := twoConvexFeasible_iff.mp hfeas
  have hφ_μ := hφ.integrable hμ
  have hφ_ρ := hφ.integrable hρ_lp
  have hψ_ν := hψ.integrable hν
  have hψ_ρ := hψ.integrable hρ_lp
  have hm_μρ : measureMean μ = measureMean ρ := by
    rw [measureMean_def, measureMean_def]; exact hμρ.integral_id_eq
  have hsq_ρ : Integrable (fun z ↦ ‖z - measureMean ρ‖ ^ 2) ρ :=
    (hρ_lp.sub (memLp_const _)).integrable_norm_pow two_ne_zero
  refine ⟨hμρ.integral_le (isConvexC11_iff.mp hφ).1 (isConvexC11_iff.mp hφ).2.1.continuous
      hφ_μ hφ_ρ,
    hνρ.integral_le (isConvexC11_iff.mp hψ).1 (isConvexC11_iff.mp hψ).2.1.continuous hψ_ν hψ_ρ,
    ?_⟩
  have hφψ_ρ : Integrable (fun z ↦ φ z + ψ z) ρ := hφ_ρ.add hψ_ρ
  rw [← integral_add hφ_ρ hψ_ρ, measureVariance_def, ← hm_μρ]
  exact integral_mono hφψ_ρ (by rwa [hm_μρ]) hsum

/-- **Two-convex strong duality**: for equal-barycentre probability measures
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$, the minimal variance `minVarValue μ ν` coincides with
the two-convex dual supremum `dualTwoConvexValue μ ν`. -/
theorem minVarValue_eq_dualTwoConvexValue {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    minVarValue μ ν = dualTwoConvexValue μ ν := by
  let z₀ := measureMean μ
  obtain ⟨u₀, hu₀, hu₀_val⟩ := MeasureTheory.exists_hasOneLipGrad_zolotarev2Dist_eq hμ hν hmean
  have hvar_eq := MeasureTheory.zolotarev2Dist_eq_sInf_measureVariance_sub hμ hν hmean
  rw [← convexDominantSet_eq_setOf_memLp_convexOrder, ← minVarValue_def] at hvar_eq
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 / 2 - u₀ z
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 / 2 + u₀ z
  have hfeas₀ : TwoConvexFeasible z₀ φ₀ ψ₀ := twoConvexFeasible_of_hasOneLipGrad z₀ hu₀
  have hval₀ : (∫ x, φ₀ x ∂μ) + (∫ y, ψ₀ y ∂ν) = minVarValue μ ν := by
    have hsq_μ : Integrable (fun x ↦ ‖x - z₀‖ ^ 2) μ :=
      (hμ.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
    have hsq_ν : Integrable (fun y ↦ ‖y - z₀‖ ^ 2) ν :=
      (hν.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
    have hu₀_μ := hu₀.integrable hμ
    have hu₀_ν := hu₀.integrable hν
    dsimp only [φ₀, ψ₀]
    rw [integral_sub (hsq_μ.div_const 2) hu₀_μ, integral_add (hsq_ν.div_const 2) hu₀_ν,
      integral_div, integral_div]
    have hv_μ : ∫ x, ‖x - z₀‖ ^ 2 ∂μ = measureVariance μ := by rw [measureVariance_def]
    have hv_ν : ∫ y, ‖y - z₀‖ ^ 2 ∂ν = measureVariance ν := by
      dsimp [z₀]; rw [hmean, ← measureVariance_def]
    linarith
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_var⟩ := exists_minimizer_minVarValue hμ hν hmean
  have hbdd : BddAbove { r : ℝ | ∃ φ ψ, TwoConvexFeasible z₀ φ ψ ∧
      r = (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν } := by
    refine ⟨minVarValue μ ν, ?_⟩
    rintro _ ⟨φ, ψ, hfeas, rfl⟩
    obtain ⟨h1, h2, h3⟩ := twoConvex_weak_duality_chain hμ hν hρ₀_mem hfeas
    linarith
  rw [dualTwoConvexValue_def]
  refine le_antisymm ?_ ?_
  · rw [← hval₀]
    exact le_csSup hbdd ⟨φ₀, ψ₀, hfeas₀, rfl⟩
  · refine csSup_le ⟨_, φ₀, ψ₀, hfeas₀, rfl⟩ ?_
    rintro _ ⟨φ, ψ, hfeas, rfl⟩
    obtain ⟨h1, h2, h3⟩ := twoConvex_weak_duality_chain hμ hν hρ₀_mem hfeas
    linarith

/-- **Joint optimality conditions for minimal variance and two-convex duality**: for
$\rho \in \mathcal{A}(\mu, \nu)$ and $(\varphi, \psi) \in \mathcal{F}_{[\mu]}$, both solve their
respective optimization problems if and only if $\varphi(z) + \psi(z) = \|z - [\mu]\|^2$ holds
$\rho$-almost everywhere and $\int \varphi\,\mathrm{d}\rho = \int \varphi\,\mathrm{d}\mu$,
$\int \psi\,\mathrm{d}\rho = \int \psi\,\mathrm{d}\nu$. -/
theorem isOptimal_minVar_and_twoConvex_iff {d : ℕ}
    {μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    (hρ : ρ ∈ ConvexDominantSet μ ν)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfeas : TwoConvexFeasible (measureMean μ) φ ψ) :
    (measureVariance ρ = minVarValue μ ν ∧
        (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) = dualTwoConvexValue μ ν) ↔
      (∀ᵐ z ∂ρ, φ z + ψ z = ‖z - measureMean μ‖ ^ 2) ∧
        (∫ z, φ z ∂ρ = ∫ x, φ x ∂μ) ∧
        (∫ z, ψ z ∂ρ = ∫ y, ψ y ∂ν) := by
  let z₀ := measureMean μ
  have hnogap := minVarValue_eq_dualTwoConvexValue hμ hν hmean
  obtain ⟨hρ_prob, hρ_lp, hμρ, _⟩ := mem_convexDominantSet_iff.mp hρ
  obtain ⟨hφ, hψ, hsum⟩ := twoConvexFeasible_iff.mp hfeas
  obtain ⟨h1, h2, h3⟩ := twoConvex_weak_duality_chain hμ hν hρ hfeas
  have hm_μρ : z₀ = measureMean ρ := by
    dsimp [z₀]; rw [measureMean_def, measureMean_def]; exact hμρ.integral_id_eq
  have hφ_ρ := hφ.integrable hρ_lp
  have hψ_ρ := hψ.integrable hρ_lp
  have hφψ_ρ : Integrable (fun z ↦ φ z + ψ z) ρ := hφ_ρ.add hψ_ρ
  have hsq_ρ : Integrable (fun z ↦ ‖z - z₀‖ ^ 2) ρ :=
    (hρ_lp.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
  have hvar_ρ : measureVariance ρ = ∫ z, ‖z - z₀‖ ^ 2 ∂ρ := by
    rw [measureVariance_def, ← hm_μρ]
  have hdiff_nn : 0 ≤ fun z ↦ ‖z - z₀‖ ^ 2 - (φ z + ψ z) := fun z ↦ sub_nonneg.mpr (hsum z)
  have hdiff_int : Integrable (fun z ↦ ‖z - z₀‖ ^ 2 - (φ z + ψ z)) ρ := hsq_ρ.sub hφψ_ρ
  have hae_iff : (∀ᵐ z ∂ρ, φ z + ψ z = ‖z - z₀‖ ^ 2) ↔
      measureVariance ρ = (∫ z, φ z ∂ρ) + (∫ z, ψ z ∂ρ) := by
    have h0_iff := integral_eq_zero_iff_of_nonneg hdiff_nn hdiff_int
    rw [integral_sub hsq_ρ hφψ_ρ, integral_add hφ_ρ hψ_ρ, ← hvar_ρ, sub_eq_zero] at h0_iff
    refine ⟨fun hae ↦ h0_iff.mpr (hae.mono fun z hz ↦ ?_),
      fun heq ↦ (h0_iff.mp heq).mono fun z hz ↦ ?_⟩
    · dsimp only [Pi.zero_apply]; exact sub_eq_zero.mpr hz.symm
    · dsimp only [Pi.zero_apply] at hz; exact (sub_eq_zero.mp hz).symm
  rw [hae_iff]
  constructor
  · rintro ⟨hmin, hmax⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨heq_var, heq_φ, heq_ψ⟩
    have hmin_le : minVarValue μ ν ≤ measureVariance ρ := by
      rw [minVarValue_def]
      exact csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact measureVariance_nonneg η⟩ ⟨ρ, hρ, rfl⟩
    obtain ⟨ρ₀, hρ₀_mem, hρ₀_var⟩ := exists_minimizer_minVarValue hμ hν hmean
    obtain ⟨ha, hb, hc⟩ := twoConvex_weak_duality_chain hμ hν hρ₀_mem hfeas
    exact ⟨by linarith, by linarith⟩

end Subsection31

/-! ### 2. Martingale and Convex-Order Characterization of $\Sigma(\mu, \nu)$ -/

section Subsection32

/-- **Martingale-marginal characterization of equilibrium three-plans**: a second-moment
probability measure $\pi \in \mathcal{P}_2((\mathbb{R}^d)^3)$ with third marginal $\rho$ belongs to
$\Sigma(\mu, \nu)$ if and only if its $(1,3)$- and $(2,3)$-marginals are one-step martingale
couplings from $\mu$ and $\nu$ to $\rho$. -/
theorem isEquilibriumThreePlan_iff_martingale_marginals {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π]
    (hπ : MemLp (id : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) → _) 2 π)
    (hρ : π.map (fun p ↦ p.2.2) = ρ) :
    MeasureTheory.IsEquilibriumThreePlan π μ ν ↔
      ProbabilityTheory.IsMartingaleCouplingMeasure (π.map fun p ↦ (p.1, p.2.2)) μ ρ ∧
        ProbabilityTheory.IsMartingaleCouplingMeasure (π.map fun p ↦ (p.2.1, p.2.2)) ν ρ := by
  subst hρ
  exact MeasureTheory.isEquilibriumThreePlan_iff_isMartingaleCouplingMeasure hπ

/-- **Third-marginal characterization of `ConvexDominantSet`**: for second-moment Borel measures
$\mu, \nu$ on $\mathbb{R}^d$, `ConvexDominantSet μ ν` equals the set of third marginals of
equilibrium three-plans in $\Sigma(\mu, \nu)$. -/
theorem convexDominantSet_eq_thirdMarginal_image {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    ConvexDominantSet μ ν =
      { ρ | ∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧ π.map (fun p ↦ p.2.2) = ρ } := by
  ext ρ
  rw [convexDominantSet_eq_setOf_memLp_convexOrder]
  change (MemLp id 2 ρ ∧ ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ) ↔
    ∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧ π.map (fun p ↦ p.2.2) = ρ
  rw [MeasureTheory.exists_isEquilibriumThreePlan_third_eq_iff]
  exact ⟨fun ⟨hρ, hμρ, hνρ⟩ ↦ ⟨hμ, hν, hρ, hμρ, hνρ⟩,
    fun ⟨_, _, hρ, hμρ, hνρ⟩ ↦ ⟨hρ, hμρ, hνρ⟩⟩

end Subsection32

/-! ### 3. Hessian Bounds, Three-Point Jet, $\mathcal{L}$-Transform, and Two-Convex Bridge -/

section Subsection33

private lemma threePoint_subgradient_bounds {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h3 : ∀ x y z, (u y + ⟪U y, z - y⟫) - (u x + ⟪U x, z - x⟫) ≤ cost3 x y z) :
    (∀ x z, (‖x‖ ^ 2 / 2 - u x) + ⟪x - U x, z - x⟫ ≤ ‖z‖ ^ 2 / 2 - u z) ∧
      (∀ y z, (‖y‖ ^ 2 / 2 + u y) + ⟪y + U y, z - y⟫ ≤ ‖z‖ ^ 2 / 2 + u z) := by
  have hid : ∀ a z : EuclideanSpace ℝ (Fin d),
      ‖a‖ ^ 2 / 2 + ⟪a, z - a⟫ = ‖z‖ ^ 2 / 2 - ‖z - a‖ ^ 2 / 2 := fun a z ↦ by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm a z]; ring
  refine ⟨fun x z ↦ ?_, fun y z ↦ ?_⟩
  · have h := h3 x z z
    simp only [cost3_apply, sub_self, inner_zero_right, add_zero, norm_zero,
      zero_pow two_ne_zero] at h
    rw [inner_sub_left]
    linarith [hid x z]
  · have h := h3 z y z
    simp only [cost3_apply, sub_self, inner_zero_right, add_zero, norm_zero,
      zero_pow two_ne_zero] at h
    rw [inner_add_left]
    linarith [hid y z]

private lemma convexOn_of_subgradient {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ x z, φ x + ⟪Φ x, z - x⟫ ≤ φ z) :
    ConvexOn ℝ Set.univ φ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let w := a • x + b • y
  have hzero : a • (x - w) + b • (y - w) = 0 := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    exact sub_self w
  have hcomb : a * ⟪Φ w, x - w⟫ + b * ⟪Φ w, y - w⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
      inner_zero_right]
  have hx := mul_le_mul_of_nonneg_left (hsub w x) ha
  have hy := mul_le_mul_of_nonneg_left (hsub w y) hb
  have hw : (a + b) * φ w = φ w := by rw [hab, one_mul]
  rw [smul_eq_mul, smul_eq_mul]
  linarith

/-- **Uniqueness of the three-point jet field**: whenever $u : \mathbb{R}^d \to \mathbb{R}$ and
$U : \mathbb{R}^d \to \mathbb{R}^d$ satisfy Le Gruyer's three-point inequality against `cost3` for
all $x, y, z \in \mathbb{R}^d$, $u$ is differentiable everywhere and $U = \nabla u$. -/
theorem eq_gradient_of_threePoint_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h3 : ∀ x y z, (u y + ⟪U y, z - y⟫) - (u x + ⟪U x, z - x⟫) ≤ cost3 x y z) :
    U = gradient u := by
  obtain ⟨hsub_φ, hsub_ψ⟩ := threePoint_subgradient_bounds h3
  funext x
  refine (HasGradientAt.gradient ?_).symm
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have habs : ∀ h : EuclideanSpace ℝ (Fin d),
      |u (x + h) - u x - ⟪U x, h⟫| ≤ ‖h‖ ^ 2 / 2 := fun h ↦ by
    have hq : ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - ⟪x, h⟫ = ‖h‖ ^ 2 / 2 := by
      rw [norm_add_sq_real]; ring
    have h1 := hsub_φ x (x + h)
    have h2 := hsub_ψ x (x + h)
    rw [add_sub_cancel_left, inner_sub_left] at h1
    rw [add_sub_cancel_left, inner_add_left] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds 0 (mul_pos two_pos hc)] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_eq_abs]
  nlinarith [habs h, norm_nonneg h]

/-- **Four-way characterization of $1$-Lipschitz-gradient $C^{1,1}$ potentials**: for any
continuous function $u : \mathbb{R}^d \to \mathbb{R}$, the following are equivalent:
1. `MeasureTheory.HasOneLipGrad u` ($u \in C^{1,1}(\mathbb{R}^d)$ with $\mathrm{Lip}(\nabla u)
   \le 1$);
2. $u \in W^{2,\infty}_{\mathrm{loc}}(\mathbb{R}^d)$ with weak Hessian satisfying
   $-\mathrm{Id} \le \nabla^2 u \le \mathrm{Id}$ almost everywhere;
3. both $\frac{1}{2}\|\cdot\|^2 + u$ and $\frac{1}{2}\|\cdot\|^2 - u$ are convex on $\mathbb{R}^d$;
4. there exists a continuous vector field $U : \mathbb{R}^d \to \mathbb{R}^d$ satisfying
   $(u(y) + \langle U(y), z - y \rangle) - (u(x) + \langle U(x), z - x \rangle) \le c(x, y, z)$
   for all $x, y, z \in \mathbb{R}^d$. -/
theorem hasOneLipGrad_tfae {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) :
    List.TFAE
      [MeasureTheory.HasOneLipGrad u,
        ∃ V H, HasWeakHessian u V H ∧
          ∀ᵐ x ∂volume, H x ∈ Set.Icc (-1 : Matrix (Fin d) (Fin d) ℝ) 1,
        ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 + u x) ∧
          ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 - u x),
        ∃ U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), Continuous U ∧
          ∀ x y z, (u y + ⟪U y, z - y⟫) - (u x + ⟪U x, z - x⟫) ≤ cost3 x y z] := by
  let E := EuclideanSpace ℝ (Fin d)
  tfae_have 1 → 2 := fun h1 ↦ by
    have hwh := hasWeakHessian_of_hasOneLipGrad h1
    have hbnd := (hasBoundedHessianNorm_iff.mp
      (hasBoundedHessianNorm_spectralSymmNorm_iff.mpr h1)).2.2
    refine ⟨gradient u, hessianMatrix u, hwh, ?_⟩
    filter_upwards [(hasWeakHessian_iff.mp hwh).2.2.2, hbnd] with x hsym hle
    exact isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mp ⟨hsym, hle⟩
  tfae_have 2 → 3 := by
    rintro ⟨V, H, hwh, hH_Icc⟩
    obtain ⟨hK_lp, hw_u, hw_V, _⟩ := hasWeakHessian_iff.mp hwh
    have hu_loc : LocallyIntegrable u (volume : Measure E) := hu.locallyIntegrable
    have hVd_loc : LocallyIntegrable (fun x ↦ toDual ℝ E (V x)) (volume : Measure E) :=
      locallyIntegrableOn_univ.mp hw_u.locallyIntegrableOn_deriv
    have hV_loc : LocallyIntegrable V (volume : Measure E) :=
      locallyIntegrable_iff.mpr fun K hK ↦ by
        have : Fact ((volume : Measure E) K < (∞ : ℝ≥0∞)) := ⟨hK.measure_lt_top⟩
        exact (hK_lp K hK).2.1.integrable le_top
    have hHc_loc : LocallyIntegrable
        (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H x)) (volume : Measure E) :=
      locallyIntegrableOn_univ.mp hw_V.locallyIntegrableOn_deriv
    have hae_op : ∀ᵐ t ∂(volume : Measure E),
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H t)‖ ≤ 1 :=
      hH_Icc.mono fun t ht ↦
        spectralSymmNorm_apply (H t) ▸ (isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mpr ht).2
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
    let φ : ℕ → ContDiffBump (0 : E) :=
      fun n ↦ ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
    let ρ : ℕ → E → ℝ := fun n ↦ (φ n).normed volume
    let un : ℕ → E → ℝ := fun n ↦ u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n)
    let Vn : ℕ → E → E := fun n ↦ V ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n)
    have hun_lip : ∀ n, MeasureTheory.HasOneLipGrad (un n) := fun n ↦ by
      have hρ_smooth : ContDiff ℝ ∞ (ρ n) :=
        contDiff_infty.mpr fun m ↦ (φ n).contDiff_normed (n := m)
      have hρ_cpt : HasCompactSupport (ρ n) := (φ n).hasCompactSupport_normed
      have hgrad_un : ∀ x : E, HasGradientAt (un n) (Vn n x) x := fun x ↦ by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (hw_u.hasFDerivAt_convolution_right hu_loc hVd_loc (ρ n) hρ_smooth hρ_cpt x
          fun _ _ ↦ trivial).congr_fderiv ?_
        have hInt := (hρ_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
          hV_loc hρ_smooth.continuous x).integrable
        let L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toLinearIsometry.toContinuousLinearMap
        have hcomm := L.integral_comp_comm hInt
        simpa only [L, Vn, convolution_def, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.lsmul_apply, map_smul, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry] using hcomm
      have hfd_Vn : ∀ x : E, HasFDerivAt (Vn n)
          (((fun y ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H y))
            ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n)) x) x :=
        fun x ↦ hw_V.hasFDerivAt_convolution_right hV_loc hHc_loc (ρ n) hρ_smooth hρ_cpt x
          fun _ _ ↦ trivial
      have hVn_lip : LipschitzWith 1 (Vn n) := by
        refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hfd_Vn x).differentiableAt) fun x ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hfd_Vn x).fderiv, convolution_def]
        have hρ_sub_int : Integrable (fun t : E ↦ ρ n (x - t)) volume :=
          (hρ_smooth.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
            (hρ_cpt.comp_homeomorph (Homeomorph.subLeft x))
        calc ‖∫ t : E, ((ContinuousLinearMap.lsmul ℝ ℝ).flip
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H t))) (ρ n (x - t)) ∂volume‖
            ≤ ∫ t : E, ‖ρ n (x - t) • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H t)‖
                ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ t : E, ρ n (x - t) ∂volume := by
              refine integral_mono_ae
                ((hρ_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
                  hHc_loc hρ_smooth.continuous x).integrable.norm)
                hρ_sub_int (hae_op.mono fun t ht ↦ ?_)
              dsimp only; rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed _)]
              exact mul_le_of_le_one_right ((φ n).nonneg_normed _) ht
          _ = 1 := by rw [integral_sub_left_eq_self (ρ n) volume x]; exact (φ n).integral_normed
      have hgrad_eq : gradient (un n) = Vn n := funext fun x ↦ (hgrad_un x).gradient
      rw [MeasureTheory.hasOneLipGrad_iff_fderiv]
      refine ⟨fun x ↦ (hgrad_un x).differentiableAt, ?_⟩
      rwa [← toDual_comp_gradient, (toDual ℝ E).isometry.lipschitzWith_iff 1, hgrad_eq]
    have hr_tend : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hun_tend : ∀ x : E, Tendsto (fun n ↦ un n x) atTop (𝓝 (u x)) := fun x ↦ by
      have heq : (fun n ↦ un n x) =
          fun n ↦ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x :=
        funext fun n ↦ by simp only [un, ρ, convolution_flip]
      rw [heq]
      exact ContDiffBump.convolution_tendsto_right_of_continuous hr_tend hu x
    have hconv_lim : ∀ (s : ℝ),
        (∀ n, ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2 + s * un n x)) →
          ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2 + s * u x) := fun s hn ↦
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        rw [smul_eq_mul, smul_eq_mul]
        exact le_of_tendsto_of_tendsto
          (tendsto_const_nhds.add ((hun_tend (a • x + b • y)).const_mul s))
          (((tendsto_const_nhds.add ((hun_tend x).const_mul s)).const_mul a).add
            ((tendsto_const_nhds.add ((hun_tend y).const_mul s)).const_mul b))
          (Eventually.of_forall fun n ↦ by
            simpa only [smul_eq_mul] using (hn n).2 (mem_univ x) (mem_univ y) ha hb hab)⟩
    refine ⟨?_, ?_⟩
    · simpa only [one_mul] using hconv_lim 1 fun n ↦ by
        simpa only [one_mul] using (MeasureTheory.hasOneLipGrad_iff_convexOn.mp (hun_lip n)).2
    · simpa only [neg_one_mul, ← sub_eq_add_neg] using hconv_lim (-1) fun n ↦ by
        simpa only [neg_one_mul, ← sub_eq_add_neg] using
          (MeasureTheory.hasOneLipGrad_iff_convexOn.mp (hun_lip n)).1
  tfae_have 3 → 4 := fun ⟨hadd, hsub⟩ ↦ by
    have h1 : MeasureTheory.HasOneLipGrad u :=
      MeasureTheory.hasOneLipGrad_iff_convexOn.mpr ⟨hsub, hadd⟩
    obtain ⟨hu_c1, hu_lip⟩ := MeasureTheory.hasOneLipGrad_iff.mp h1
    refine ⟨gradient u, hu_lip.continuous, fun x y z ↦ ?_⟩
    rw [cost3_apply]
    exact (MeasureTheory.hasOneLipGrad_iff_threePoint
      (hu_c1.differentiable one_ne_zero)).mp h1 x y z
  tfae_have 4 → 1 := by
    rintro ⟨U, _, h3⟩
    obtain ⟨hsub_φ, hsub_ψ⟩ := threePoint_subgradient_bounds h3
    exact MeasureTheory.hasOneLipGrad_iff_convexOn.mpr
      ⟨convexOn_of_subgradient hsub_φ, convexOn_of_subgradient hsub_ψ⟩
  tfae_finish

/-- Equivalence of `MeasureTheory.HasOneLipGrad u` and the $W^{2,\infty}_{\mathrm{loc}}$ Loewner
Hessian bound $-\mathrm{Id} \le \nabla^2 u \le \mathrm{Id}$ a.e. for continuous $u$. -/
theorem hasOneLipGrad_iff_hasWeakHessian_mem_Icc {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Continuous u) :
    MeasureTheory.HasOneLipGrad u ↔
      ∃ V H, HasWeakHessian u V H ∧
        ∀ᵐ x ∂volume, H x ∈ Set.Icc (-1 : Matrix (Fin d) (Fin d) ℝ) 1 :=
  (hasOneLipGrad_tfae hu).out 1 2

/-- Equivalence of `MeasureTheory.HasOneLipGrad u` and existence of a continuous three-point jet
field $U$ against `cost3`. -/
theorem hasOneLipGrad_iff_exists_continuous_threePoint_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    MeasureTheory.HasOneLipGrad u ↔
      ∃ U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), Continuous U ∧
        ∀ x y z, (u y + ⟪U y, z - y⟫) - (u x + ⟪U x, z - x⟫) ≤ cost3 x y z := by
  refine ⟨fun h ↦ ?_, fun ⟨U, _, h3⟩ ↦ ?_⟩
  · exact ((hasOneLipGrad_tfae (MeasureTheory.hasOneLipGrad_iff.mp h).1.continuous).out 1 4).mp h
  · obtain ⟨hsub_φ, hsub_ψ⟩ := threePoint_subgradient_bounds h3
    exact MeasureTheory.hasOneLipGrad_iff_convexOn.mpr
      ⟨convexOn_of_subgradient hsub_φ, convexOn_of_subgradient hsub_ψ⟩

/-- Subclass $\mathcal{G} \subset C^0(\mathbb{R}^d)$ of continuous functions $\varphi$ such that
$x \mapsto \|x\|^2 - \varphi(x)$ admits a global affine minorant. -/
def MemMinorantClassG {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous φ ∧ ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), ∀ x, ⟪a, x⟫ + c ≤ ‖x‖ ^ 2 - φ x

/-- Definitional unfolding of `MemMinorantClassG`. -/
lemma memMinorantClassG_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemMinorantClassG φ =
      (Continuous φ ∧
        ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), ∀ x, ⟪a, x⟫ + c ≤ ‖x‖ ^ 2 - φ x) := by rfl

/-- Logical characterization of `MemMinorantClassG`. -/
@[simp, grind =]
lemma memMinorantClassG_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemMinorantClassG φ ↔
      Continuous φ ∧
        ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), ∀ x, ⟪a, x⟫ + c ≤ ‖x‖ ^ 2 - φ x := by rfl

/-- Quadratic upper-bound characterization of `MemMinorantClassG`: $\varphi \in \mathcal{G}$ iff
$\varphi$ is continuous and $\varphi(x) \le \|x - x_0\|^2 + b$ for some $x_0 \in \mathbb{R}^d$ and
$b \ge 0$. -/
theorem memMinorantClassG_iff_quad_bound {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemMinorantClassG φ ↔
      Continuous φ ∧
        ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (b : ℝ), 0 ≤ b ∧ ∀ x, φ x ≤ ‖x - x₀‖ ^ 2 + b := by
  rw [memMinorantClassG_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, c, hac⟩
    let x₀ : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • a
    refine ⟨x₀, max 0 (-‖x₀‖ ^ 2 - c), le_max_left _ _, fun x ↦ ?_⟩
    have hid : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - ⟪a, x⟫ + ‖x₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm x₀ x]
      dsimp [x₀]; rw [real_inner_smul_left]; ring
    linarith [hac x, le_max_right 0 (-‖x₀‖ ^ 2 - c)]
  · rintro ⟨x₀, b, _, hbd⟩
    refine ⟨(2 : ℝ) • x₀, -(‖x₀‖ ^ 2 + b), fun x ↦ ?_⟩
    have hid : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - ⟪(2 : ℝ) • x₀, x⟫ + ‖x₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm x₀ x]
    linarith [hbd x]

/-- Semiconcave convexification transform $\mathcal{L}\varphi(x) = \|x\|^2 -
(\|\cdot\|^2 - \varphi)^{**}(x)$ defined via `TauCeti.fenchelConjugate`. -/
noncomputable def transformL {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 - (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d)))
    (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d))).flip
      (fun z ↦ ((‖z‖ ^ 2 - φ z : ℝ) : EReal))) x).toReal

/-- Definitional unfolding of `transformL`. -/
lemma transformL_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    transformL φ = fun x ↦
      ‖x‖ ^ 2 - (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d)))
        (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d))).flip
          (fun z ↦ ((‖z‖ ^ 2 - φ z : ℝ) : EReal))) x).toReal := by rfl

/-- Pointwise evaluation of `transformL`. -/
@[simp, grind =]
lemma transformL_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    transformL φ x =
      ‖x‖ ^ 2 - (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d)))
        (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d))).flip
          (fun z ↦ ((‖z‖ ^ 2 - φ z : ℝ) : EReal))) x).toReal := by rfl

private lemma exists_affine_minorant_of_convexOn_univ {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), (∀ z, ⟪a, z⟫ + c ≤ g z) ∧ ⟪a, x₀⟫ + c = g x₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_cont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  let U : Set (E × ℝ) := { p | g p.1 < p.2 }
  have hU_conv : Convex ℝ U := by simpa only [U, true_and, mem_univ] using hg.convex_strict_epigraph
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hU_conv
    (isOpen_lt (hg_cont.comp continuous_fst) continuous_snd)
    (show (x₀, g x₀) ∉ U from lt_irrefl (g x₀))
  have h01_lt : L (0, 1) < 0 := by
    have hlt := hL (x₀, g x₀ + 1) (lt_add_one (g x₀))
    rw [show (x₀, g x₀ + 1) = (x₀, g x₀) + (0, 1) by ext <;> simp, map_add] at hlt
    linarith
  have hc_pos : 0 < -L (0, 1) := neg_pos.mpr h01_lt
  let l : E →L[ℝ] ℝ := (-L (0, 1))⁻¹ • L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hl : ∀ z : E, g x₀ + l (z - x₀) ≤ g z := fun z ↦ by
    have hle : L (z, g z) ≤ L (x₀, g x₀) := le_of_forall_pos_lt_add fun δ hδ ↦ by
      have hlt := hL (z, g z + δ / (-L (0, 1))) (lt_add_of_pos_right (g z) (div_pos hδ hc_pos))
      rw [show (z, g z + δ / (-L (0, 1))) = (z, g z) + (δ / (-L (0, 1))) • ((0 : E), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, smul_eq_mul] at hlt
      have hmul : δ / (-L (0, 1)) * L (0, 1) = -δ := by field_simp [h01_lt.ne]
      linarith
    have hsub : L ((z - x₀, (0 : ℝ)) + (g z - g x₀) • ((0 : E), (1 : ℝ))) ≤ 0 := by
      rw [show (z - x₀, (0 : ℝ)) + (g z - g x₀) • ((0 : E), (1 : ℝ)) = (z, g z) - (x₀, g x₀) by
        ext <;> simp, map_sub]
      linarith
    rw [map_add, map_smul, smul_eq_mul] at hsub
    have hmul : (-L (0, 1))⁻¹ * L (z - x₀, 0) ≤ g z - g x₀ := by
      rw [inv_mul_le_iff₀ hc_pos]; linarith
    simpa only [l, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul] using add_le_of_le_sub_left hmul
  let a : E := (toDual ℝ E).symm l
  refine ⟨a, g x₀ - ⟪a, x₀⟫, fun z ↦ ?_, by ring⟩
  have h1 := hl z
  have h2 : l (z - x₀) = ⟪a, z⟫ - ⟪a, x₀⟫ := by
    rw [← (toDual ℝ E).apply_symm_apply l, toDual_apply_apply, inner_sub_right]
  linarith

private lemma biconj_quadSub_eq_sSup_affine {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmin : ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), ∀ z, ⟪a, z⟫ + c ≤ ‖z‖ ^ 2 - φ z)
    (x : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d)))
      (TauCeti.fenchelConjugate (topDualPairing ℝ (EuclideanSpace ℝ (Fin d))).flip
        (fun z ↦ ((‖z‖ ^ 2 - φ z : ℝ) : EReal))) x).toReal =
      sSup { r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        (∀ z, ⟪a, z⟫ + c ≤ ‖z‖ ^ 2 - φ z) ∧ r = ⟪a, x⟫ + c } := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := (topDualPairing ℝ E).flip
  let g : E → ℝ := fun z ↦ ‖z‖ ^ 2 - φ z
  let gE : E → EReal := fun z ↦ (g z : EReal)
  let S : Set ℝ := { r : ℝ | ∃ (a : E) (c : ℝ), (∀ z, ⟪a, z⟫ + c ≤ g z) ∧ r = ⟪a, x⟫ + c }
  obtain ⟨a₀, c₀, ha₀⟩ := hmin
  have hS_ne : S.Nonempty := ⟨⟪a₀, x⟫ + c₀, a₀, c₀, ha₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨g x, by rintro _ ⟨a, c, hac, rfl⟩; exact hac x⟩
  have hle_biconj : ∀ (a : E) (c : ℝ), (∀ z, ⟪a, z⟫ + c ≤ g z) →
      ((⟪a, x⟫ + c : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (topDualPairing ℝ E) (TauCeti.fenchelConjugate B gE) x :=
    fun a c hac ↦ by
    let xstar : StrongDual ℝ E := toDual ℝ E a
    have hconj_le : TauCeti.fenchelConjugate B gE xstar ≤ (-c : ℝ) := by
      rw [TauCeti.fenchelConjugate_apply]
      refine iSup_le fun z ↦ ?_
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, LinearMap.flip_apply, topDualPairing_apply,
        toDual_apply_apply]
      linarith [hac z]
    rw [TauCeti.fenchelConjugate_apply]
    refine le_trans ?_ (le_iSup (fun xs : StrongDual ℝ E ↦
      ((topDualPairing ℝ E xs x : ℝ) : EReal) - TauCeti.fenchelConjugate B gE xs) xstar)
    have hsub : ((xstar x - (-c) : ℝ) : EReal) ≤
        ((topDualPairing ℝ E xstar x : ℝ) : EReal) - TauCeti.fenchelConjugate B gE xstar := by
      rw [EReal.coe_sub]; exact EReal.sub_le_sub le_rfl hconj_le
    simpa only [xstar, toDual_apply_apply, sub_neg_eq_add] using hsub
  have hbiconj_le :
      TauCeti.fenchelConjugate (topDualPairing ℝ E) (TauCeti.fenchelConjugate B gE) x ≤
        ((sSup S : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine iSup_le fun xstar ↦ ?_
    rcases eq_or_ne (TauCeti.fenchelConjugate B gE xstar) ⊤ with htop | hntop
    · simp only [htop, EReal.sub_top, bot_le]
    · have hnbot : TauCeti.fenchelConjugate B gE xstar ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot B (x := 0) (by simp [gE]) xstar
      let w : ℝ := (TauCeti.fenchelConjugate B gE xstar).toReal
      have hw : TauCeti.fenchelConjugate B gE xstar = (w : EReal) :=
        (EReal.coe_toReal hntop hnbot).symm
      let a : E := (toDual ℝ E).symm xstar
      have hinner_eq : ∀ z : E, ⟪a, z⟫ = xstar z := fun z ↦ by
        simpa only [toDual_apply_apply] using
          congrFun (congrArg DFunLike.coe ((toDual ℝ E).apply_symm_apply xstar)) z
      have hminor : ∀ z : E, ⟪a, z⟫ + (-w) ≤ g z := fun z ↦ by
        have hz : ((xstar z - g z : ℝ) : EReal) ≤ (w : EReal) := by
          rw [EReal.coe_sub, ← hw, TauCeti.fenchelConjugate_apply]
          exact le_iSup (fun y : E ↦ ((B y xstar : ℝ) : EReal) - gE y) z
        linarith [EReal.coe_le_coe_iff.mp hz, hinner_eq z]
      have hmem : ⟪a, x⟫ + (-w) ∈ S := ⟨a, -w, hminor, rfl⟩
      rw [hw, topDualPairing_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, ← hinner_eq x,
        sub_eq_add_neg]
      exact le_csSup hS_bdd hmem
  have hsup_le :
      ((sSup S : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (topDualPairing ℝ E) (TauCeti.fenchelConjugate B gE) x := by
    rcases eq_or_ne
        (TauCeti.fenchelConjugate (topDualPairing ℝ E) (TauCeti.fenchelConjugate B gE) x) ⊤ with
        htop | hntop
    · rw [htop]; exact le_top
    · have hnbot :
          TauCeti.fenchelConjugate (topDualPairing ℝ E) (TauCeti.fenchelConjugate B gE) x ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle_biconj a₀ c₀ ha₀)
      rw [← EReal.coe_toReal hntop hnbot, EReal.coe_le_coe_iff]
      refine csSup_le hS_ne ?_
      rintro _ ⟨a, c, hac, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((hle_biconj a c hac).trans_eq
        (EReal.coe_toReal hntop hnbot).symm)
  have heq :
      TauCeti.fenchelConjugate (topDualPairing ℝ E) (TauCeti.fenchelConjugate B gE) x =
        ((sSup S : ℝ) : EReal) :=
    le_antisymm hbiconj_le hsup_le
  rw [heq, EReal.toReal_coe]

private lemma convexOn_norm_sq_sub_transformL {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmin : ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), ∀ z, ⟪a, z⟫ + c ≤ ‖z‖ ^ 2 - φ z) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 - transformL φ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Sx : E → Set ℝ := fun x ↦
    { r : ℝ | ∃ (a : E) (c : ℝ), (∀ z, ⟪a, z⟫ + c ≤ ‖z‖ ^ 2 - φ z) ∧ r = ⟪a, x⟫ + c }
  obtain ⟨a₀, c₀, ha₀⟩ := hmin
  have heq : (fun x : E ↦ ‖x‖ ^ 2 - transformL φ x) = fun x ↦ sSup (Sx x) := by
    funext x; rw [transformL_apply, sub_sub_cancel, biconj_quadSub_eq_sSup_affine ⟨a₀, c₀, ha₀⟩]
  rw [heq]
  refine ⟨convex_univ, fun x₁ _ x₂ _ α β hα hβ hαβ ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  have hbdd₁ : BddAbove (Sx x₁) := ⟨‖x₁‖ ^ 2 - φ x₁, by rintro _ ⟨a, c, hac, rfl⟩; exact hac x₁⟩
  have hbdd₂ : BddAbove (Sx x₂) := ⟨‖x₂‖ ^ 2 - φ x₂, by rintro _ ⟨a, c, hac, rfl⟩; exact hac x₂⟩
  refine csSup_le ⟨⟪a₀, α • x₁ + β • x₂⟫ + c₀, a₀, c₀, ha₀, rfl⟩ ?_
  rintro _ ⟨a, c, hac, rfl⟩
  have hlin : ⟪a, α • x₁ + β • x₂⟫ + c = α * (⟪a, x₁⟫ + c) + β * (⟪a, x₂⟫ + c) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination (-c) * hαβ
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup hbdd₁ ⟨a, c, hac, rfl⟩) hα)
    (mul_le_mul_of_nonneg_left (le_csSup hbdd₂ ⟨a, c, hac, rfl⟩) hβ)

/-- `transformL` maps `MemMinorantClassG` into itself. -/
theorem MemMinorantClassG.transformL {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : MemMinorantClassG φ) : MemMinorantClassG (Papers.arxiv_2412_00516.transformL φ) := by
  obtain ⟨_, a₀, c₀, ha₀⟩ := memMinorantClassG_iff.mp hφ
  have hconv := convexOn_norm_sq_sub_transformL ⟨a₀, c₀, ha₀⟩
  have hcont_sub : Continuous (fun x ↦ ‖x‖ ^ 2 - Papers.arxiv_2412_00516.transformL φ x) :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  refine memMinorantClassG_iff.mpr ⟨?_, a₀, c₀, fun x ↦ ?_⟩
  · have heq : Papers.arxiv_2412_00516.transformL φ =
        fun x ↦ ‖x‖ ^ 2 - (‖x‖ ^ 2 - Papers.arxiv_2412_00516.transformL φ x) := by
      funext x; ring
    rw [heq]; exact (continuous_norm.pow 2).sub hcont_sub
  · rw [transformL_apply, sub_sub_cancel, biconj_quadSub_eq_sSup_affine ⟨a₀, c₀, ha₀⟩]
    exact le_csSup ⟨‖x‖ ^ 2 - φ x, by rintro _ ⟨a, c, hac, rfl⟩; exact hac x⟩ ⟨a₀, c₀, ha₀, rfl⟩

/-- **Dominance of `transformL`**: for every $\varphi \in \mathcal{G}$,
$\varphi \le \mathcal{L}\varphi$ pointwise. -/
theorem le_transformL {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : MemMinorantClassG φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    φ x ≤ transformL φ x := by
  obtain ⟨_, a₀, c₀, ha₀⟩ := memMinorantClassG_iff.mp hφ
  rw [transformL_apply, biconj_quadSub_eq_sSup_affine ⟨a₀, c₀, ha₀⟩]
  have hle : sSup { r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      (∀ z, ⟪a, z⟫ + c ≤ ‖z‖ ^ 2 - φ z) ∧ r = ⟪a, x⟫ + c } ≤ ‖x‖ ^ 2 - φ x :=
    csSup_le ⟨⟪a₀, x⟫ + c₀, a₀, c₀, ha₀, rfl⟩ (by rintro _ ⟨a, c, hac, rfl⟩; exact hac x)
  linarith

/-- **Fixed-point characterization of `transformL`**: for $\varphi \in \mathcal{G}$,
$\mathcal{L}\varphi = \varphi$ if and only if $x \mapsto \|x\|^2 - \varphi(x)$ is convex on
$\mathbb{R}^d$. -/
theorem transformL_eq_self_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : MemMinorantClassG φ) :
    transformL φ = φ ↔ ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 - φ x) := by
  obtain ⟨_, a₀, c₀, ha₀⟩ := memMinorantClassG_iff.mp hφ
  constructor
  · intro heq
    rw [← heq]
    exact convexOn_norm_sq_sub_transformL ⟨a₀, c₀, ha₀⟩
  · intro hconv
    funext x
    apply le_antisymm _ (le_transformL hφ x)
    obtain ⟨a, c, hac, hax⟩ := exists_affine_minorant_of_convexOn_univ hconv x
    rw [transformL_apply, biconj_quadSub_eq_sSup_affine ⟨a₀, c₀, ha₀⟩]
    have hge : ‖x‖ ^ 2 - φ x ≤ sSup { r : ℝ | ∃ (a' : EuclideanSpace ℝ (Fin d)) (c' : ℝ),
        (∀ z, ⟪a', z⟫ + c' ≤ ‖z‖ ^ 2 - φ z) ∧ r = ⟪a', x⟫ + c' } := by
      rw [← hax]
      exact le_csSup ⟨‖x‖ ^ 2 - φ x, by rintro _ ⟨a', c', hac', rfl⟩; exact hac' x⟩
        ⟨a, c, hac, rfl⟩
    linarith

/-- **Idempotence of `transformL`**: for every $\varphi \in \mathcal{G}$,
$\mathcal{L}(\mathcal{L}\varphi) = \mathcal{L}\varphi$. -/
theorem transformL_idem {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : MemMinorantClassG φ) :
    transformL (transformL φ) = transformL φ := by
  obtain ⟨_, a₀, c₀, ha₀⟩ := memMinorantClassG_iff.mp hφ
  exact (transformL_eq_self_iff hφ.transformL).mpr (convexOn_norm_sq_sub_transformL ⟨a₀, c₀, ha₀⟩)

/-- **Convexity preservation and $C^{1,1}$ regularization of `transformL`**: if $\varphi \in
\mathcal{G}$ is convex on $\mathbb{R}^d$, then $\mathcal{L}\varphi(x) = \|x\|^2 -
`MeasureTheory.convexHullQuadSub` $\varphi(x)$, $\mathcal{L}\varphi$ belongs to `IsConvexC11`, and
$u(x) = \frac{1}{2}\|x\|^2 - \mathcal{L}\varphi(x)$ satisfies `MeasureTheory.HasOneLipGrad u`. -/
theorem isConvexC11_transformL_and_hasOneLipGrad {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : MemMinorantClassG φ) (hφ_conv : ConvexOn ℝ Set.univ φ) :
    (∀ x, transformL φ x = ‖x‖ ^ 2 - MeasureTheory.convexHullQuadSub φ x) ∧
      IsConvexC11 (transformL φ) ∧
      MeasureTheory.HasOneLipGrad (fun x ↦ ‖x‖ ^ 2 / 2 - transformL φ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, a₀, c₀, ha₀⟩ := memMinorantClassG_iff.mp hφ
  let ψ_aff : E → ℝ := fun z ↦ ⟪a₀, z⟫ + c₀
  have hψ_aff_conv : ConvexOn ℝ Set.univ ψ_aff := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [ψ_aff, inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination (-c₀) * hab
  have hle_aff : ∀ z : E, φ z + ψ_aff z ≤ ‖z‖ ^ 2 := fun z ↦ by dsimp [ψ_aff]; linarith [ha₀ z]
  have hch_conv : ConvexOn ℝ Set.univ (MeasureTheory.convexHullQuadSub φ) :=
    MeasureTheory.convexOn_convexHullQuadSub hψ_aff_conv hle_aff
  have hbiconj_eq : ∀ x : E,
      (TauCeti.fenchelConjugate (topDualPairing ℝ E)
        (TauCeti.fenchelConjugate (topDualPairing ℝ E).flip
          (fun z ↦ ((‖z‖ ^ 2 - φ z : ℝ) : EReal))) x).toReal =
        MeasureTheory.convexHullQuadSub φ x := fun x ↦ by
    rw [biconj_quadSub_eq_sSup_affine ⟨a₀, c₀, ha₀⟩]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨⟪a₀, x⟫ + c₀, a₀, c₀, ha₀, rfl⟩ ?_
      rintro _ ⟨a, c, hac, rfl⟩
      have haff_c : ConvexOn ℝ Set.univ (fun z : E ↦ ⟪a, z⟫ + c) := by
        refine ⟨convex_univ, fun z₁ _ z₂ _ α β _ _ hαβ ↦ ?_⟩
        simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
        linear_combination (-c) * hαβ
      exact MeasureTheory.le_convexHullQuadSub haff_c (fun z ↦ by linarith [hac z]) x
    · obtain ⟨a, c, hac, hax⟩ := exists_affine_minorant_of_convexOn_univ hch_conv x
      have hac' : ∀ z : E, ⟪a, z⟫ + c ≤ ‖z‖ ^ 2 - φ z := fun z ↦
        (hac z).trans (MeasureTheory.convexHullQuadSub_le hψ_aff_conv hle_aff z)
      rw [← hax]
      exact le_csSup ⟨‖x‖ ^ 2 - φ x, by rintro _ ⟨a', c', hac'', rfl⟩; exact hac'' x⟩
        ⟨a, c, hac', rfl⟩
  have hL_eq : ∀ x : E, transformL φ x = ‖x‖ ^ 2 - MeasureTheory.convexHullQuadSub φ x :=
    fun x ↦ by rw [transformL_apply, hbiconj_eq]
  have hu_eq : (fun x : E ↦ ‖x‖ ^ 2 / 2 - transformL φ x) =
      fun x ↦ MeasureTheory.convexHullQuadSub φ x - ‖x‖ ^ 2 / 2 := by
    funext x; rw [hL_eq]; ring
  have hu_lip : MeasureTheory.HasOneLipGrad (fun x ↦ ‖x‖ ^ 2 / 2 - transformL φ x) := by
    rw [hu_eq]
    exact MeasureTheory.hasOneLipGrad_convexHullQuadSub_sub_half_norm_sq hφ_conv hψ_aff_conv hle_aff
  have hL_c11 : IsConvexC11 (transformL φ) := by
    have hrew : transformL φ =
        fun z : E ↦ ‖z - 0‖ ^ 2 / 2 - (‖z‖ ^ 2 / 2 - transformL φ z) := by
      funext z; simp only [sub_zero]; ring
    rw [hrew]
    exact isConvexC11_half_norm_sub_sq_sub 0 hu_lip
  exact ⟨hL_eq, hL_c11, hu_lip⟩

/-- **Bridge between second-order Kantorovich–Rubinstein value and two-convex duality**: for
equal-barycentre probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{I}(\nu - \mu) + \frac{1}{2}(\mathrm{Var}(\mu) + \mathrm{Var}(\nu)) =
\mathcal{V}'(\mu, \nu)$. -/
theorem hessianKRValue_add_half_variance_eq_dualTwoConvexValue {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    hessianKRValue (FirstOrderLoad.ofMeasure μ ν) +
        (measureVariance μ + measureVariance ν) / 2 = dualTwoConvexValue μ ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let z₀ : E := measureMean μ
  have hsq_μ : Integrable (fun x : E ↦ ‖x - z₀‖ ^ 2) μ :=
    (hμ.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
  have hsq_ν : Integrable (fun y : E ↦ ‖y - z₀‖ ^ 2) ν :=
    (hν.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
  have hv_μ : ∫ x, ‖x - z₀‖ ^ 2 ∂μ = measureVariance μ := by rw [measureVariance_def]
  have hv_ν : ∫ y, ‖y - z₀‖ ^ 2 ∂ν = measureVariance ν := by
    dsimp [z₀]; rw [hmean, ← measureVariance_def]
  obtain ⟨u₀, hu₀, hu₀_val⟩ := MeasureTheory.exists_hasOneLipGrad_zolotarev2Dist_eq hμ hν hmean
  have hkr_z2 := hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ hν hmean
  have hfin := MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean
  let φ₀ : E → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 / 2 - u₀ z
  let ψ₀ : E → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 / 2 + u₀ z
  have hfeas₀ : TwoConvexFeasible z₀ φ₀ ψ₀ := twoConvexFeasible_of_hasOneLipGrad z₀ hu₀
  have h_upper : ∀ {φ ψ : E → ℝ}, TwoConvexFeasible z₀ φ ψ →
      (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) ≤
        hessianKRValue (FirstOrderLoad.ofMeasure μ ν) +
          (measureVariance μ + measureVariance ν) / 2 := fun {φ ψ} hfeas ↦ by
    obtain ⟨hφ, hψ, hsum⟩ := twoConvexFeasible_iff.mp hfeas
    let φs : E → ℝ := fun w ↦ φ (w + z₀)
    let ψs : E → ℝ := fun w ↦ ψ (w + z₀)
    have hφs_conv : ConvexOn ℝ Set.univ φs :=
      (isConvexC11_iff.mp hφ).1.translate_left z₀
    have hψs_conv : ConvexOn ℝ Set.univ ψs :=
      (isConvexC11_iff.mp hψ).1.translate_left z₀
    obtain ⟨a, c, hac, _⟩ := exists_affine_minorant_of_convexOn_univ hψs_conv 0
    have hsum_s : ∀ w : E, φs w + ψs w ≤ ‖w‖ ^ 2 := fun w ↦ by
      simpa only [φs, ψs, add_sub_cancel_right] using hsum (w + z₀)
    have hφs_G : MemMinorantClassG φs := memMinorantClassG_iff.mpr
      ⟨(isConvexC11_iff.mp hφ).2.1.continuous.comp (continuous_add_const z₀),
        a, c, fun w ↦ (hac w).trans (by linarith [hsum_s w])⟩
    obtain ⟨hL_eq, _, hu_s_lip⟩ := isConvexC11_transformL_and_hasOneLipGrad hφs_G hφs_conv
    let u : E → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 / 2 - transformL φs (z - z₀)
    have hu_lip : MeasureTheory.HasOneLipGrad u := hu_s_lip.comp_add_const (-z₀)
    have hφ_le : ∀ x : E, φ x ≤ ‖x - z₀‖ ^ 2 / 2 - u x := fun x ↦ by
      have h := le_transformL hφs_G (x - z₀)
      simp only [φs, sub_add_cancel, u] at h ⊢; linarith
    have hψ_le : ∀ y : E, ψ y ≤ ‖y - z₀‖ ^ 2 / 2 + u y := fun y ↦ by
      have h := MeasureTheory.le_convexHullQuadSub hψs_conv hsum_s (y - z₀)
      have hL := hL_eq (y - z₀)
      simp only [ψs, sub_add_cancel, u] at h hL ⊢; linarith
    have hu_μ := hu_lip.integrable hμ
    have hu_ν := hu_lip.integrable hν
    have hsub_int : Integrable (fun x : E ↦ ‖x - z₀‖ ^ 2 / 2 - u x) μ :=
      (hsq_μ.div_const 2).sub hu_μ
    have hadd_int : Integrable (fun y : E ↦ ‖y - z₀‖ ^ 2 / 2 + u y) ν :=
      (hsq_ν.div_const 2).add hu_ν
    have hi_φ := integral_mono (hφ.integrable hμ) hsub_int hφ_le
    have hi_ψ := integral_mono (hψ.integrable hν) hadd_int hψ_le
    rw [integral_sub (hsq_μ.div_const 2) hu_μ, integral_div, hv_μ] at hi_φ
    rw [integral_add (hsq_ν.div_const 2) hu_ν, integral_div, hv_ν] at hi_ψ
    have hu_le :
        (∫ y, u y ∂ν) - (∫ x, u x ∂μ) ≤ hessianKRValue (FirstOrderLoad.ofMeasure μ ν) := by
      rw [hkr_z2]; exact MeasureTheory.integral_sub_le_zolotarev2Dist hu_lip hfin
    linarith
  have hbdd : BddAbove { r : ℝ | ∃ φ ψ, TwoConvexFeasible z₀ φ ψ ∧
      r = (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν } :=
    ⟨_, by rintro _ ⟨φ, ψ, hfeas, rfl⟩; exact h_upper hfeas⟩
  rw [dualTwoConvexValue_def]
  refine le_antisymm ?_ ?_
  · have hval₀ : (∫ x, φ₀ x ∂μ) + (∫ y, ψ₀ y ∂ν) =
        hessianKRValue (FirstOrderLoad.ofMeasure μ ν) +
          (measureVariance μ + measureVariance ν) / 2 := by
      have hu₀_μ := hu₀.integrable hμ
      have hu₀_ν := hu₀.integrable hν
      dsimp only [φ₀, ψ₀]
      rw [integral_sub (hsq_μ.div_const 2) hu₀_μ, integral_add (hsq_ν.div_const 2) hu₀_ν,
        integral_div, integral_div, hv_μ, hv_ν, hkr_z2]
      linarith
    rw [← hval₀]
    exact le_csSup hbdd ⟨φ₀, ψ₀, hfeas₀, rfl⟩
  · refine csSup_le ⟨_, φ₀, ψ₀, hfeas₀, rfl⟩ ?_
    rintro _ ⟨φ, ψ, hfeas, rfl⟩; exact h_upper hfeas

/-- **Optimality transfer from second-order Kantorovich–Rubinstein to two-convex duality**: if
$\bar{u}$ solves `hessianKRValue (FirstOrderLoad.ofMeasure μ ν)` for equal-barycentre
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$, then
$\bar{\varphi}(z) = \frac{1}{2}\|z - [\mu]\|^2 - \bar{u}(z)$ and
$\bar{\psi}(z) = \frac{1}{2}\|z - [\mu]\|^2 + \bar{u}(z)$ form an optimal pair for
`dualTwoConvexValue μ ν`. -/
theorem twoConvexFeasible_and_optimal_of_hasOneLipGrad {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MeasureTheory.HasOneLipGrad u)
    (hopt : (FirstOrderLoad.ofMeasure μ ν).eval u =
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν)) :
    TwoConvexFeasible (measureMean μ)
        (fun z ↦ ‖z - measureMean μ‖ ^ 2 / 2 - u z)
        (fun z ↦ ‖z - measureMean μ‖ ^ 2 / 2 + u z) ∧
      (∫ x, (‖x - measureMean μ‖ ^ 2 / 2 - u x) ∂μ) +
        (∫ y, (‖y - measureMean μ‖ ^ 2 / 2 + u y) ∂ν) = dualTwoConvexValue μ ν := by
  let z₀ := measureMean μ
  refine ⟨twoConvexFeasible_of_hasOneLipGrad z₀ hu, ?_⟩
  have hsq_μ : Integrable (fun x ↦ ‖x - z₀‖ ^ 2) μ :=
    (hμ.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
  have hsq_ν : Integrable (fun y ↦ ‖y - z₀‖ ^ 2) ν :=
    (hν.sub (memLp_const z₀)).integrable_norm_pow two_ne_zero
  have hu_μ := hu.integrable hμ
  have hu_ν := hu.integrable hν
  have heval := FirstOrderLoad.eval_ofMeasure hu_μ hu_ν
  have hv_μ : ∫ x, ‖x - z₀‖ ^ 2 ∂μ = measureVariance μ := by rw [measureVariance_def]
  have hv_ν : ∫ y, ‖y - z₀‖ ^ 2 ∂ν = measureVariance ν := by
    dsimp [z₀]; rw [hmean, ← measureVariance_def]
  rw [← hessianKRValue_add_half_variance_eq_dualTwoConvexValue hμ hν hmean, ← hopt, heval,
    integral_sub (hsq_μ.div_const 2) hu_μ, integral_add (hsq_ν.div_const 2) hu_ν,
    integral_div, integral_div, hv_μ, hv_ν]
  ring

end Subsection33

end Papers.arxiv_2412_00516

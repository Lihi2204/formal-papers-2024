module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.HeatEquation
public import Papers.arxiv_2402_15311.IntegralEquation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Convergence of the Nonlocal Kuramoto Integral Equation to the Heat Equation

Formalizes Section 2.3 of `arXiv:2402.15311`:
1. Pointwise-to-Laplacian convergence (`lem:integraltoheat`): for $d \ge 1$, an admissible
   interaction kernel $K$, $\alpha \in (0, 1)$, and a pseudo-periodic $C^{2,\alpha}$ function $v$,
   $$\left|\mathcal{N}_\varepsilon(v)(x) - \frac{\kappa_2}{2d}\Delta v(x)\right|
     \le \tilde{C}\,\varepsilon^\alpha$$
   uniformly in $x \in \mathbb{R}^d$ and $\varepsilon \in (0, 1)$, with explicit dependence on the
   $C^1$ and $C^{2,\alpha}$ bounds so the constant is uniform along trajectories of `heatSol`.
2. Convergence of `integralSol` to `heatSol` (`prop.convergence`): for pseudo-periodic initial
   datum $u_0 \in C^{2,\alpha}_{\mathrm{loc}}(\mathbb{R}^d)$ with $\alpha \in (0, 1)$ and any
   horizon $T > 0$, there exist $C > 0$ and $\varepsilon_0 \in (0, 1)$ such that
   $$|u^{I,\varepsilon}(t, x) - u(t, x)| \le C\,\varepsilon^\alpha$$
   for all $\varepsilon \in (0, \varepsilon_0)$, $t \in [0, T]$, and $x \in \mathbb{R}^d$, proved
   via the nonlocal comparison principle `nonlocal_comparison_principle_on_Icc` without relying on
   the uniform spatial Lipschitz bound of `integralSol`.

## Main declarations

- `norm_nonlocalSinOp_sub_laplacian_le`: explicit-bound $O(\varepsilon^\alpha)$ approximation of
  $\frac{\kappa_2}{2d}\Delta v$ by `nonlocalSinOp d K ε v` (`lem:integraltoheat`).
- `exists_norm_nonlocalSinOp_sub_laplacian_le`: convenience form of `lem:integraltoheat` for
  pseudo-periodic functions satisfying `IsC2HolderLoc α v`.
- `integralSol_sub_heatSol_le`: $O(\varepsilon^\alpha)$ convergence on $[0, T] \times \mathbb{R}^d$
  of `integralSol d K ε u₀` to `heatSol (kernelMoment K 2) u₀` (`prop.convergence`).

## Source correspondence (`main_black.tex`)

- Lines 838--844, 903--950: `integralSol_sub_heatSol_le`.
- Lines 847--898: `norm_nonlocalSinOp_sub_laplacian_le`,
  `exists_norm_nonlocalSinOp_sub_laplacian_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2402_15311

/-! ### Second-order Taylor remainder under Hölder second derivative -/

section TaylorRemainder

variable {d : ℕ}

private lemma integral_one_sub_eq_half : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
  have hderiv : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun r : ℝ ↦ r - r ^ 2 / 2) (1 - s) s := by
    intro s _
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) ((2 * s) / 2) s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    exact ((hasDerivAt_id s).sub h2).congr_deriv (by ring)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  rw [heq]
  norm_num

private lemma taylor_two_remainder_le {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cd : ContDiff ℝ 2 v) {H α : ℝ} (hH : 0 ≤ H) (hα0 : 0 < α)
    (hD2v : HolderWith ⟨H, hH⟩ α.toNNReal (iteratedFDeriv ℝ 2 v))
    (x y : EuclideanSpace ℝ (Fin d)) :
    |v y - v x - fderiv ℝ v x (y - x) -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 v x ![y - x, y - x]| ≤
      (H / 2) * ‖y - x‖ ^ (2 + α) := by
  set h : EuclideanSpace ℝ (Fin d) := y - x
  have hxy : x + h = y := add_sub_cancel x y
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := v) (x := x) (y := h)
    (fun _ _ ↦ hv_cd.contDiffAt)
  rw [hxy, Finset.sum_range_succ, Finset.sum_range_one] at htaylor
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    Nat.factorial_one, iteratedFDeriv_one_apply, pow_one, smul_eq_mul] at htaylor
  have hvec : (fun _ : Fin 2 ↦ h) = ![h, h] := by
    ext i; fin_cases i <;> rfl
  have hhalf_eq : (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 v x ![h, h] =
      ∫ s in (0 : ℝ)..1, (1 - s) * iteratedFDeriv ℝ 2 v x ![h, h] := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_eq_half]
  have hcont_rem : Continuous (fun s : ℝ ↦
      (1 - s) * iteratedFDeriv ℝ 2 v (x + s • h) ![h, h]) :=
    (continuous_const.sub continuous_id).mul
      (((hv_cd.continuous_iteratedFDeriv le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const))).eval_const _)
  have hcont_lin : Continuous (fun s : ℝ ↦
      (1 - s) * iteratedFDeriv ℝ 2 v x ![h, h]) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hrem_eq : v y - v x - fderiv ℝ v x h - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 v x ![h, h] =
      ∫ s in (0 : ℝ)..1, (1 - s) *
        (iteratedFDeriv ℝ 2 v (x + s • h) ![h, h] - iteratedFDeriv ℝ 2 v x ![h, h]) := by
    have hsub : v y - v x - fderiv ℝ v x h - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 v x ![h, h] =
        (∫ s in (0 : ℝ)..1, (1 - s) * iteratedFDeriv ℝ 2 v (x + s • h) ![h, h]) -
          ∫ s in (0 : ℝ)..1, (1 - s) * iteratedFDeriv ℝ 2 v x ![h, h] := by
      rw [← hhalf_eq, htaylor, hvec]
      ring
    rw [hsub, ← intervalIntegral.integral_sub (hcont_rem.intervalIntegrable 0 1)
      (hcont_lin.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hrem_eq, ← Real.norm_eq_abs]
  have hcont_dom : Continuous (fun s : ℝ ↦ (1 - s) * (H * ‖h‖ ^ (2 + α))) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume)
    (f := fun s : ℝ ↦
      (1 - s) * (iteratedFDeriv ℝ 2 v (x + s • h) ![h, h] - iteratedFDeriv ℝ 2 v x ![h, h]))
    zero_le_one (Eventually.of_forall fun s hs ↦ ?_) (hcont_dom.intervalIntegrable 0 1)
  · have hint_eval : (∫ s in (0 : ℝ)..1, (1 - s) * (H * ‖h‖ ^ (2 + α))) =
        (H / 2) * ‖h‖ ^ (2 + α) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_eq_half]
      ring
    exact hint_le.trans_eq hint_eval
  · have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs1)
    have hdiff_apply : iteratedFDeriv ℝ 2 v (x + s • h) ![h, h] - iteratedFDeriv ℝ 2 v x ![h, h] =
        (iteratedFDeriv ℝ 2 v (x + s • h) - iteratedFDeriv ℝ 2 v x) ![h, h] := rfl
    rw [hdiff_apply]
    have hprod_norm : (∏ i : Fin 2, ‖(![h, h] : Fin 2 → EuclideanSpace ℝ (Fin d)) i‖) =
        ‖h‖ ^ 2 := by
      simp [Fin.prod_univ_two, sq]
    have hop :=
      ((iteratedFDeriv ℝ 2 v (x + s • h) - iteratedFDeriv ℝ 2 v x).le_opNorm ![h, h]).trans_eq
        (by rw [hprod_norm])
    have hholder := hD2v.dist_le (x + s • h) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0,
      Real.coe_toNNReal α hα0.le] at hholder
    have hdist_rpow : (s * ‖h‖) ^ α ≤ ‖h‖ ^ α := by
      have hs_le : s * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg h)
      rw [one_mul] at hs_le
      exact Real.rpow_le_rpow (mul_nonneg hs0 (norm_nonneg h)) hs_le hα0.le
    have hmul_rpow : ‖h‖ ^ α * ‖h‖ ^ 2 = ‖h‖ ^ (2 + α) := by
      rcases (norm_nonneg h).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne', zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_add hpos, Nat.cast_ofNat, add_comm]
    calc
      |(iteratedFDeriv ℝ 2 v (x + s • h) - iteratedFDeriv ℝ 2 v x) ![h, h]|
        ≤ ‖iteratedFDeriv ℝ 2 v (x + s • h) - iteratedFDeriv ℝ 2 v x‖ * ‖h‖ ^ 2 := hop
      _ ≤ (H * (s * ‖h‖) ^ α) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hholder (sq_nonneg _)
      _ ≤ (H * ‖h‖ ^ α) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_rpow hH) (sq_nonneg _)
      _ = H * (‖h‖ ^ α * ‖h‖ ^ 2) := by ring
      _ = H * ‖h‖ ^ (2 + α) := by rw [hmul_rpow]

private lemma abs_sub_le_mul_norm_of_norm_fderiv_le {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cd : ContDiff ℝ 2 v) {M₁ : ℝ}
    (hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁) (x y : EuclideanSpace ℝ (Fin d)) :
    |v y - v x| ≤ M₁ * ‖y - x‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hv_cd.differentiable (by norm_num) z)
    (fun z _ ↦ hDv z) (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs, mul_comm] using h

end TaylorRemainder

/-! ### Pointwise-to-Laplacian convergence (`lem:integraltoheat`) -/

section PointwiseLaplacian

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma laplacian_eq_sum_curryFin2 (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ v x = ∑ i : Fin d,
      TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (iteratedFDeriv ℝ 2 v x) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin d) ℝ i = EuclideanSpace.single i 1 := by
    ext j; simp [EuclideanSpace.basisFun_apply]
  rw [hb, TauCeti.continuousMultilinearCurryFin2_apply]

private lemma norm_nonlocalSinOp_sub_laplacian_le_explicit (hd : 1 ≤ d)
    (hK : IsInteractionKernel K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ 2 v)
    {M₁ H : ℝ} (hM₁ : 0 ≤ M₁) (hH : 0 ≤ H)
    (hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁)
    (hD2v : HolderWith ⟨H, hH⟩ α.toNNReal (iteratedFDeriv ℝ 2 v))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin d)) :
    |nonlocalSinOp d K ε v x - (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x| ≤
      ((H / 2) * kernelMoment K (2 + α) + M₁ ^ 3 * kernelMoment K 3) * ε ^ α := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (by omega)
  let cε : ℝ := (unitBallVolume d * ε ^ (d + 2))⁻¹
  have hcε_pos : 0 < cε := inv_pos.mpr (mul_pos (unitBallVolume_pos d) (pow_pos hε0 (d + 2)))
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ (iteratedFDeriv ℝ 2 v x)
  let T₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ v x (y - x) * K (ε⁻¹ • (y - x))
  let T₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (1 / 2 : ℝ) * B (y - x) (y - x) * K (ε⁻¹ • (y - x))
  let R_tay : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (v y - v x - fderiv ℝ v x (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x)) * K (ε⁻¹ • (y - x))
  let R_sin : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (Real.sin (v y - v x) - (v y - v x)) * K (ε⁻¹ • (y - x))
  have hB_apply : ∀ y, B (y - x) (y - x) = iteratedFDeriv ℝ 2 v x ![y - x, y - x] := fun y ↦
    TauCeti.continuousMultilinearCurryFin2_apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
  have hsplit : ∀ y, Real.sin (v y - v x) * K (ε⁻¹ • (y - x)) =
      T₁ y + T₂ y + R_tay y + R_sin y := fun y ↦ by
    dsimp only [T₁, T₂, R_tay, R_sin]; ring
  have hInt_T₁ : Integrable T₁ volume := hK.integrable_linear_mul_rescaled x hε0 (fderiv ℝ v x)
  have hInt_T₂ : Integrable T₂ volume := hK.integrable_bilinear_rescaled x hε0 B
  have hmeas_K : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ K (ε⁻¹ • (y - x))) :=
    hK.measurable.comp ((measurable_id.sub measurable_const).const_smul ε⁻¹)
  have hInt_tay : Integrable R_tay volume := by
    have hdom :=
      (hK.integrable_norm_rpow_rescaled x hε0 (p := 2 + α) (by linarith)).const_mul (H / 2)
    refine hdom.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          v y - v x - fderiv ℝ v x (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x)) :=
        (((hv_cd.continuous.sub continuous_const).sub
          ((fderiv ℝ v x).continuous.comp (continuous_id.sub continuous_const))).sub
          (continuous_const.mul (isBoundedBilinearMap_apply.continuous.comp
            ((B.continuous.comp (continuous_id.sub continuous_const)).prodMk
              (continuous_id.sub continuous_const)))))
      exact (hcont.measurable.mul hmeas_K).aestronglyMeasurable
    · dsimp only [R_tay]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), hB_apply y]
      calc
        |v y - v x - fderiv ℝ v x (y - x) -
            1 / 2 * iteratedFDeriv ℝ 2 v x ![y - x, y - x]| * K (ε⁻¹ • (y - x))
          ≤ ((H / 2) * ‖y - x‖ ^ (2 + α)) * K (ε⁻¹ • (y - x)) :=
            mul_le_mul_of_nonneg_right (taylor_two_remainder_le hv_cd hH hα0 hD2v x y)
              (hK.nonneg _)
        _ = (H / 2) * (‖y - x‖ ^ (2 + α) * K (ε⁻¹ • (y - x))) := by ring
  have hInt_sin : Integrable R_sin volume := by
    refine ((hK.integrable_norm_pow_rescaled x hε0 3).const_mul (M₁ ^ 3)).mono' ?_
      (Eventually.of_forall fun y ↦ ?_)
    · have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.sin (v y - v x) - (v y - v x)) :=
        (Real.continuous_sin.comp (hv_cd.continuous.sub continuous_const)).sub
          (hv_cd.continuous.sub continuous_const)
      exact (hcont.measurable.mul hmeas_K).aestronglyMeasurable
    · dsimp only [R_sin]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), ← mul_assoc]
      have hcube : |Real.sin (v y - v x) - (v y - v x)| ≤ M₁ ^ 3 * ‖y - x‖ ^ 3 := by
        calc
          |Real.sin (v y - v x) - (v y - v x)|
            ≤ |v y - v x| ^ 3 := abs_sin_sub_le_cube (v y - v x)
          _ ≤ (M₁ * ‖y - x‖) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _)
                (abs_sub_le_mul_norm_of_norm_fderiv_le hv_cd hDv x y) 3
          _ = M₁ ^ 3 * ‖y - x‖ ^ 3 := mul_pow M₁ ‖y - x‖ 3
      exact mul_le_mul_of_nonneg_right hcube (hK.nonneg _)
  have hInt_12 : Integrable (fun y ↦ T₁ y + T₂ y) volume := hInt_T₁.add hInt_T₂
  have hInt_123 : Integrable (fun y ↦ T₁ y + T₂ y + R_tay y) volume := hInt_12.add hInt_tay
  have hint_sum : (∫ y, Real.sin (v y - v x) * K (ε⁻¹ • (y - x))) =
      (∫ y, T₁ y) + (∫ y, T₂ y) + (∫ y, R_tay y) + (∫ y, R_sin y) := by
    simp_rw [hsplit]
    rw [integral_add hInt_123 hInt_sin, integral_add hInt_12 hInt_tay, integral_add hInt_T₁ hInt_T₂]
  have hT₁_zero : cε * ∫ y, T₁ y = 0 := by
    rw [hK.integral_linear_mul_rescaled x ε (fderiv ℝ v x), mul_zero]
  have hT₂_lap : cε * ∫ y, T₂ y = (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x := by
    rw [laplacian_eq_sum_curryFin2 v x]
    exact hK.integral_bilinear_rescaled hd_pos x hε0 B
  have hdiff_eq : nonlocalSinOp d K ε v x - (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x =
      (cε * ∫ y, R_tay y) + (cε * ∫ y, R_sin y) := by
    have hmul : cε * (((∫ y, T₁ y) + ∫ y, T₂ y) + (∫ y, R_tay y) + ∫ y, R_sin y) =
        (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x +
          ((cε * ∫ y, R_tay y) + (cε * ∫ y, R_sin y)) := by
      rw [mul_add, mul_add, mul_add, hT₁_zero, hT₂_lap]
      ring
    rw [nonlocalSinOp_apply]
    change cε * (∫ y, Real.sin (v y - v x) * K (ε⁻¹ • (y - x))) -
      (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x = _
    rw [hint_sum, hmul]
    ring
  have hvol : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
  have hε_ne : ε ≠ 0 := hε0.ne'
  have hbound_tay : |cε * ∫ y, R_tay y| ≤ ((H / 2) * kernelMoment K (2 + α)) * ε ^ α := by
    rw [abs_mul, abs_of_pos hcε_pos, ← Real.norm_eq_abs]
    have h1 : ‖∫ y, R_tay y‖ ≤
        ∫ y, (H / 2) * (‖y - x‖ ^ (2 + α) * K (ε⁻¹ • (y - x))) := by
      have hdom :=
        (hK.integrable_norm_rpow_rescaled x hε0 (p := 2 + α) (by linarith)).const_mul (H / 2)
      refine (norm_integral_le_integral_norm _).trans (integral_mono hInt_tay.norm hdom fun y ↦ ?_)
      dsimp only [R_tay]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), hB_apply y]
      calc
        |v y - v x - fderiv ℝ v x (y - x) -
            1 / 2 * iteratedFDeriv ℝ 2 v x ![y - x, y - x]| * K (ε⁻¹ • (y - x))
          ≤ ((H / 2) * ‖y - x‖ ^ (2 + α)) * K (ε⁻¹ • (y - x)) :=
            mul_le_mul_of_nonneg_right (taylor_two_remainder_le hv_cd hH hα0 hD2v x y)
              (hK.nonneg _)
        _ = (H / 2) * (‖y - x‖ ^ (2 + α) * K (ε⁻¹ • (y - x))) := by ring
    rw [integral_const_mul, integral_norm_rpow_rescaled K x hε0 (2 + α)] at h1
    have hsimp : cε * ((H / 2) *
        (ε ^ d * ε ^ (2 + α) * unitBallVolume d * kernelMoment K (2 + α))) =
        ((H / 2) * kernelMoment K (2 + α)) * ε ^ α := by
      dsimp only [cε]
      have hε2 : ε ^ (2 + α) = ε ^ (2 : ℕ) * ε ^ α := by
        rw [Real.rpow_add hε0]
        norm_cast
      rw [pow_add, hε2]
      field_simp [hvol, hε_ne]
    exact (mul_le_mul_of_nonneg_left h1 hcε_pos.le).trans_eq hsimp
  have hbound_sin : |cε * ∫ y, R_sin y| ≤ (M₁ ^ 3 * kernelMoment K 3) * ε ^ α := by
    rw [abs_mul, abs_of_pos hcε_pos, ← Real.norm_eq_abs]
    have h1 : ‖∫ y, R_sin y‖ ≤
        ∫ y, M₁ ^ 3 * (‖y - x‖ ^ 3 * K (ε⁻¹ • (y - x))) := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hInt_sin.norm
          ((hK.integrable_norm_pow_rescaled x hε0 3).const_mul (M₁ ^ 3)) fun y ↦ ?_)
      dsimp only [R_sin]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), ← mul_assoc]
      have hcube : |Real.sin (v y - v x) - (v y - v x)| ≤ M₁ ^ 3 * ‖y - x‖ ^ 3 := by
        calc
          |Real.sin (v y - v x) - (v y - v x)|
            ≤ |v y - v x| ^ 3 := abs_sin_sub_le_cube (v y - v x)
          _ ≤ (M₁ * ‖y - x‖) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _)
                (abs_sub_le_mul_norm_of_norm_fderiv_le hv_cd hDv x y) 3
          _ = M₁ ^ 3 * ‖y - x‖ ^ 3 := mul_pow M₁ ‖y - x‖ 3
      exact mul_le_mul_of_nonneg_right hcube (hK.nonneg _)
    rw [integral_const_mul, integral_norm_pow_rescaled K x hε0 3] at h1
    have hsimp : cε * (M₁ ^ 3 * (ε ^ (d + 3) * unitBallVolume d * kernelMoment K 3)) =
        (M₁ ^ 3 * kernelMoment K 3) * ε := by
      dsimp only [cε]
      rw [pow_add, pow_add]
      field_simp [hvol, hε_ne]
    have hε_rpow : ε ≤ ε ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hα1.le
    calc
      cε * ‖∫ y, R_sin y‖
        ≤ cε * (M₁ ^ 3 * (ε ^ (d + 3) * unitBallVolume d * kernelMoment K 3)) :=
          mul_le_mul_of_nonneg_left h1 hcε_pos.le
      _ = (M₁ ^ 3 * kernelMoment K 3) * ε := hsimp
      _ ≤ (M₁ ^ 3 * kernelMoment K 3) * ε ^ α :=
          mul_le_mul_of_nonneg_left hε_rpow
            (mul_nonneg (pow_nonneg hM₁ 3) (hK.kernelMoment_nonneg 3))
  rw [hdiff_eq]
  calc
    |(cε * ∫ y, R_tay y) + (cε * ∫ y, R_sin y)|
      ≤ |cε * ∫ y, R_tay y| + |cε * ∫ y, R_sin y| :=
        abs_add_le (cε * ∫ y, R_tay y) (cε * ∫ y, R_sin y)
    _ ≤ ((H / 2) * kernelMoment K (2 + α)) * ε ^ α + (M₁ ^ 3 * kernelMoment K 3) * ε ^ α :=
        add_le_add hbound_tay hbound_sin
    _ = ((H / 2) * kernelMoment K (2 + α) + M₁ ^ 3 * kernelMoment K 3) * ε ^ α := by ring

/-- Pointwise-to-Laplacian $O(\varepsilon^\alpha)$ error bound (`lem:integraltoheat`) stated with
explicit global $C^1$ and $C^{2,\alpha}$ bounds `M₁` and `H` so the constant $\tilde{C}$ applies
uniformly along time slices of `heatSol`. -/
theorem norm_nonlocalSinOp_sub_laplacian_le (hd : 1 ≤ d) (hK : IsInteractionKernel K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ 2 v)
    {M₁ H : ℝ} (hM₁ : 0 ≤ M₁) (hH : 0 ≤ H)
    (hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁)
    (hD2v : HolderWith ⟨H, hH⟩ α.toNNReal (iteratedFDeriv ℝ 2 v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
      |nonlocalSinOp d K ε v x - (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x| ≤ C * ε ^ α := by
  refine ⟨(H / 2) * kernelMoment K (2 + α) + M₁ ^ 3 * kernelMoment K 3, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by positivity) (hK.kernelMoment_nonneg _))
      (mul_nonneg (pow_nonneg hM₁ 3) (hK.kernelMoment_nonneg 3))
  · intro ε hε x
    exact norm_nonlocalSinOp_sub_laplacian_le_explicit hd hK hα0 hα1 hv_cd hM₁ hH hDv hD2v
      hε.1 hε.2 x

/-- Convenience form of `lem:integraltoheat` for pseudo-periodic functions belonging to
`IsC2HolderLoc α v` ($\alpha \in (0, 1)$). -/
theorem exists_norm_nonlocalSinOp_sub_laplacian_le (hd : 1 ≤ d) (hK : IsInteractionKernel K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hv_per : IsPseudoPeriodicWith v k) (hv_reg : IsC2HolderLoc α v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
      |nonlocalSinOp d K ε v x - (kernelMoment K 2 / (2 * (d : ℝ))) * Δ v x| ≤ C * ε ^ α := by
  rcases hv_per.exists_norm_fderiv_le (hv_reg.contDiff.of_le one_le_two) with ⟨M₁, hM₁_nn, hM₁⟩
  rcases (hv_per.isC2HolderLoc_iff_holderWith hv_reg.nonneg).mp hv_reg with ⟨hv_cd, H, hH⟩
  exact norm_nonlocalSinOp_sub_laplacian_le hd hK hα0 hα1 hv_cd hM₁_nn H.coe_nonneg hM₁ hH

end PointwiseLaplacian

/-! ### Convergence of `integralSol` to `heatSol` (`prop.convergence`) -/

section ConvergenceToHeat

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma sin_sub_sin_eq_integral_cos_mul (A B : ℝ) :
    Real.sin A - Real.sin B =
      (∫ s in (0 : ℝ)..1, Real.cos (s * A + (1 - s) * B)) * (A - B) := by
  let g : ℝ → ℝ := fun s ↦ Real.sin (s * A + (1 - s) * B)
  have hderiv : ∀ s ∈ [[(0 : ℝ), 1]],
      HasDerivAt g (Real.cos (s * A + (1 - s) * B) * (A - B)) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ r * A + (1 - r) * B) (A - B) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * A) (1 * A) s := (hasDerivAt_id s).mul_const A
      have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) * B) (-1 * B) s := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id s).neg.const_add (1 : ℝ)).mul_const B
      exact (h1.add h2).congr_deriv (by ring)
    exact (Real.hasDerivAt_sin (s * A + (1 - s) * B)).comp s hlin
  have hcont : Continuous (fun s : ℝ ↦ Real.cos (s * A + (1 - s) * B) * (A - B)) :=
    (Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))).mul continuous_const
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [← intervalIntegral.integral_mul_const, heq]
  dsimp only [g]
  simp

private lemma lipschitzWith_dist_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : ℝ≥0} {f : α → β} (hf : LipschitzWith K f) (x y : α) :
    dist (f x) (f y) ≤ K * dist x y := by
  have h := hf x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)).mp h

private lemma continuous_integral_cos_seg {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..1, Real.cos (s * (f y - f x) + (1 - s) * (g y - g x))) := by
  rw [Metric.continuous_iff]
  intro y δ hδ
  have hf_cont := Metric.continuous_iff.mp hf y (δ / 2) (half_pos hδ)
  have hg_cont := Metric.continuous_iff.mp hg y (δ / 2) (half_pos hδ)
  rcases hf_cont with ⟨r₁, hr₁_pos, hr₁⟩
  rcases hg_cont with ⟨r₂, hr₂_pos, hr₂⟩
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun y' hy' ↦ ?_⟩
  have hf_le : |f y' - f y| < δ / 2 := by
    simpa [Real.dist_eq] using hr₁ (a := y') (lt_of_lt_of_le hy' (min_le_left r₁ r₂))
  have hg_le : |g y' - g y| < δ / 2 := by
    simpa [Real.dist_eq] using hr₂ (a := y') (lt_of_lt_of_le hy' (min_le_right r₁ r₂))
  let F : ℝ → ℝ := fun s ↦ Real.cos (s * (f y' - f x) + (1 - s) * (g y' - g x))
  let G : ℝ → ℝ := fun s ↦ Real.cos (s * (f y - f x) + (1 - s) * (g y - g x))
  have hF_cont : Continuous F := Real.continuous_cos.comp
    ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const))
  have hG_cont : Continuous G := Real.continuous_cos.comp
    ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const))
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hF_cont.intervalIntegrable 0 1)
    (hG_cont.intervalIntegrable 0 1), ← Real.norm_eq_abs]
  have hint_bnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |f y' - f y| + |g y' - g y|) (f := fun s ↦ F s - G s) fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      rw [Real.norm_eq_abs]
      have hcos_lip := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun _ _ ↦ Real.differentiableAt_cos)
        (fun z _ ↦ by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one z)
        (Set.mem_univ (s * (f y - f x) + (1 - s) * (g y - g x)))
        (Set.mem_univ (s * (f y' - f x) + (1 - s) * (g y' - g x)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hcos_lip
      have harg : (s * (f y' - f x) + (1 - s) * (g y' - g x)) -
          (s * (f y - f x) + (1 - s) * (g y - g x)) =
          s * (f y' - f y) + (1 - s) * (g y' - g y) := by ring
      rw [harg] at hcos_lip
      have hcos_lip' : |F s - G s| ≤ |s * (f y' - f y) + (1 - s) * (g y' - g y)| := by
        simpa [F, G, harg] using hcos_lip
      calc
        |F s - G s| ≤ |s * (f y' - f y) + (1 - s) * (g y' - g y)| := hcos_lip'
        _ ≤ |s * (f y' - f y)| + |(1 - s) * (g y' - g y)| := abs_add_le _ _
        _ = s * |f y' - f y| + (1 - s) * |g y' - g y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sub_nonneg.mpr hs1)]
        _ ≤ 1 * |f y' - f y| + 1 * |g y' - g y| := by
            gcongr
            linarith
        _ = |f y' - f y| + |g y' - g y| := by ring
  rw [sub_zero, abs_one, mul_one] at hint_bnd
  linarith

private lemma abs_integral_cos_seg_le_one (A B : ℝ) :
    |∫ s in (0 : ℝ)..1, Real.cos (s * A + (1 - s) * B)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s : ℝ ↦ Real.cos (s * A + (1 - s) * B)) fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  simpa using h

private lemma integral_cos_seg_pos_of_abs_le {A B : ℝ}
    (hA : |A| ≤ 3 * Real.pi / 8) (hB : |B| ≤ Real.pi / 8) :
    0 < ∫ s in (0 : ℝ)..1, Real.cos (s * A + (1 - s) * B) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.cos (s * A + (1 - s) * B)) :=
    Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))
  have hc_pos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hle : (∫ _ in (0 : ℝ)..1, Real.cos (3 * Real.pi / 8)) ≤
      ∫ s in (0 : ℝ)..1, Real.cos (s * A + (1 - s) * B) := by
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont.intervalIntegrable 0 1) fun s hs ↦ ?_
    have hθ_abs : |s * A + (1 - s) * B| ≤ 3 * Real.pi / 8 := by
      calc
        |s * A + (1 - s) * B|
          ≤ |s * A| + |(1 - s) * B| := abs_add_le _ _
        _ = s * |A| + (1 - s) * |B| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        _ ≤ s * (3 * Real.pi / 8) + (1 - s) * (3 * Real.pi / 8) := by
            gcongr
            · exact hs.1
            · exact sub_nonneg.mpr hs.2
            · linarith [Real.pi_pos]
        _ = 3 * Real.pi / 8 := by ring
    rw [← Real.cos_abs (s * A + (1 - s) * B)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ_abs
  have hconst_int :
      (∫ _ in (0 : ℝ)..1, Real.cos (3 * Real.pi / 8)) = Real.cos (3 * Real.pi / 8) := by
    simp
  linarith

private lemma uniform_time_equicont_periodic {T : ℝ} (_hT : 0 ≤ T)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (w t))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, |s₁ - s₂| < δ →
      ∀ z : EuclideanSpace ℝ (Fin d), |w s₁ z - w s₂ z| < η := by
  let Kset : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ torusBox d
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_torusBox d)
  have : CompactSpace Kset := isCompact_iff_compactSpace.mp hK_comp
  have hw_sub : Continuous (fun p : Kset ↦ Function.uncurry w p.1) :=
    (hw_cont.mono (Set.prod_mono_right (Set.subset_univ _))).domRestrict
  have hunif := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hw_sub) η hη
  rcases hunif with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun s₁ hs₁ s₂ hs₂ hs_dist z ↦ ?_⟩
  let p₁ : Kset := ⟨(s₁, torusMod z), ⟨hs₁, torusMod_mem_torusBox z⟩⟩
  let p₂ : Kset := ⟨(s₂, torusMod z), ⟨hs₂, torusMod_mem_torusBox z⟩⟩
  have hp_dist : dist p₁ p₂ < δ := by
    change max (dist s₁ s₂) (dist (torusMod z) (torusMod z)) < δ
    simpa [Real.dist_eq, hδ_pos] using hs_dist
  have hval := hδ hp_dist
  change dist (w s₁ (torusMod z)) (w s₂ (torusMod z)) < η at hval
  rw [Real.dist_eq, (hw_per s₁ hs₁).apply_torusMod z, (hw_per s₂ hs₂).apply_torusMod z] at hval
  exact hval

/-- Convergence of the nonlocal Kuramoto integral equation solution `integralSol` to the
pseudo-periodic heat equation solution `heatSol (kernelMoment K 2)` on $[0, T] \times \mathbb{R}^d$
with rate $O(\varepsilon^\alpha)$ (`prop.convergence`). -/
theorem integralSol_sub_heatSol_le (hd : 1 ≤ d) (hK : IsInteractionKernel K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_reg : IsC2HolderLoc α u₀)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        |integralSol d K ε u₀ t x - heatSol (kernelMoment K 2) u₀ t x| ≤ C * ε ^ α := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (by omega)
  let κ₂ : ℝ := kernelMoment K 2
  have hκ₂ : 0 < κ₂ := hK.kernelMoment_pos hd_pos (by norm_num)
  have hu₀_cd : ContDiff ℝ 2 u₀ := hu₀_reg.contDiff
  have hu₀_c1 : ContDiff ℝ 1 u₀ := hu₀_cd.of_le one_le_two
  rcases exists_norm_fderiv_heatSol_le κ₂ hu₀_per hu₀_c1 with ⟨M₁, hM₁_nn, hM₁⟩
  rcases exists_holderWith_iteratedFDeriv_two_heatSol κ₂ hu₀_per hu₀_reg with ⟨H, hH⟩
  rcases exists_lipschitzWith_heatSol κ₂ hu₀_per hu₀_c1 with ⟨L_u, hLu⟩
  let C_err : ℝ := ((H : ℝ) / 2) * kernelMoment K (2 + α) + M₁ ^ 3 * kernelMoment K 3
  have hC_err_nn : 0 ≤ C_err :=
    add_nonneg (mul_nonneg (by positivity) (hK.kernelMoment_nonneg _))
      (mul_nonneg (pow_nonneg hM₁_nn 3) (hK.kernelMoment_nonneg 3))
  let B_bar : ℝ := (C_err + 1) * T + 1
  have hB_bar_pos : 0 < B_bar := by positivity
  let ε₀ : ℝ := min (1 / 2)
    (min ((Real.pi / (16 * B_bar)) ^ α⁻¹) (Real.pi / (8 * ((L_u : ℝ) + 1))))
  have hε₀_pos : 0 < ε₀ := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
    · exact div_pos Real.pi_pos (by positivity)
  have hε₀_lt_one : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨B_bar, hB_bar_pos, ε₀, ⟨hε₀_pos, hε₀_lt_one⟩, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := hε.2.trans hε₀_lt_one
  have hε_rpow_le : B_bar * ε ^ α ≤ Real.pi / 16 := by
    have h1 : ε ≤ (Real.pi / (16 * B_bar)) ^ α⁻¹ :=
      hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε ^ α ≤ ((Real.pi / (16 * B_bar)) ^ α⁻¹) ^ α :=
      Real.rpow_le_rpow hε_pos.le h1 hα0.le
    rw [Real.rpow_inv_rpow (div_pos Real.pi_pos (by positivity)).le hα0.ne'] at h2
    calc
      B_bar * ε ^ α ≤ B_bar * (Real.pi / (16 * B_bar)) :=
        mul_le_mul_of_nonneg_left h2 hB_bar_pos.le
      _ = Real.pi / 16 := by field_simp [hB_bar_pos.ne']
  have hLu_eps : (L_u : ℝ) * ε ≤ Real.pi / 8 := by
    have h1 : ε ≤ Real.pi / (8 * ((L_u : ℝ) + 1)) :=
      hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < (L_u : ℝ) + 1 := by positivity
    calc
      (L_u : ℝ) * ε ≤ ((L_u : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ ≤ ((L_u : ℝ) + 1) * (Real.pi / (8 * ((L_u : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hden.le
      _ = Real.pi / 8 := by field_simp [hden.ne']
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := heatSol κ₂ u₀
  let uI : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := integralSol d K ε u₀
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ uI t x - u t x
  let vbar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ ↦ (C_err + 1) * t * ε ^ α + ε
  have hw0 : ∀ x, w 0 x = 0 := fun x ↦ by simp [w, uI, u]
  have hvbar_le_B : ∀ t ∈ Set.Icc 0 T, ∀ x, vbar t x ≤ B_bar * ε ^ α := by
    intro t ht _
    have hε_rpow : ε ≤ ε ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le hα1.le
    dsimp only [vbar, B_bar]
    have ht_mul : (C_err + 1) * t * ε ^ α ≤ (C_err + 1) * T * ε ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity))
        (Real.rpow_nonneg hε_pos.le _)
    linarith
  have hvbar_le_pi : ∀ t ∈ Set.Icc 0 T, ∀ x, vbar t x ≤ Real.pi / 16 := fun t ht x ↦
    (hvbar_le_B t ht x).trans hε_rpow_le
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((continuous_uncurry_integralSol hK hε_pos hu₀_per hu₀_c1).mono
      (Set.prod_mono_left Set.Icc_subset_Ici_self)).sub
      (continuous_uncurry_heatSol hu₀_per hu₀_cd.continuous).continuousOn
  have hw_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (w t) := fun t ht ↦
    (isPseudoPeriodicWith_integralSol hK hε_pos hu₀_per hu₀_c1 ht.1).sub_isPeriodicTorus
      (isPseudoPeriodicWith_heatSol hu₀_per t)
  have hvbar_cont : ContinuousOn (Function.uncurry vbar) (Set.Icc 0 T ×ˢ Set.univ) :=
    (((continuous_const.mul continuous_fst).mul continuous_const).add continuous_const).continuousOn
  have hvbar_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (vbar t) := fun _ _ _ _ ↦ by
    simp [vbar]
  let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun s x y ↦
    if ‖y - x‖ ≤ ε then
      ∫ r in (0 : ℝ)..1, Real.cos (r * (uI s y - uI s x) + (1 - r) * (u s y - u s x))
    else 1
  have hΨ_int : ∀ s ∈ Set.Icc 0 T, ∀ x (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous f → IsPeriodicTorus f →
      Integrable (fun y ↦ Ψ s x y * (f y - f x) * K (ε⁻¹ • (y - x))) volume := by
    intro s hs x f hf_cont hf_per
    rcases hf_per.bdd_of_continuous hf_cont with ⟨Mf, hMf⟩
    have hMf_nn : 0 ≤ Mf := (abs_nonneg (f 0)).trans (hMf 0)
    have hΨ_meas : Measurable (Ψ s x) := by
      have hus_cont : Continuous (u s) := continuous_heatSol hu₀_per hu₀_cd.continuous s
      have huIs_cont : Continuous (uI s) := by
        have h1 : ContinuousOn (Function.uncurry uI) (Set.Icc 0 T ×ˢ Set.univ) :=
          (continuous_uncurry_integralSol hK hε_pos hu₀_per hu₀_c1).mono
            (Set.prod_mono_left Set.Icc_subset_Ici_self)
        exact h1.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, trivial⟩
      exact Measurable.ite
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
        (continuous_integral_cos_seg huIs_cont hus_cont x).measurable measurable_const
    have hmeas_K : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ K (ε⁻¹ • (y - x))) :=
      hK.measurable.comp ((measurable_id.sub measurable_const).const_smul ε⁻¹)
    refine ((hK.integrable_rescaled x hε_pos).const_mul (2 * Mf)).mono'
      ((hΨ_meas.mul (hf_cont.measurable.sub measurable_const)).mul hmeas_K).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg _)]
    have hΨ1 : |Ψ s x y| ≤ 1 := by
      dsimp only [Ψ]
      split_ifs
      · exact abs_integral_cos_seg_le_one _ _
      · norm_num
    have hf2 : |f y - f x| ≤ 2 * Mf := by
      calc
        |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
        _ ≤ Mf + Mf := add_le_add (hMf y) (hMf x)
        _ = 2 * Mf := by ring
    calc
      |Ψ s x y| * |f y - f x| * K (ε⁻¹ • (y - x))
        ≤ (1 * (2 * Mf)) * K (ε⁻¹ • (y - x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hΨ1 hf2 (abs_nonneg _) zero_le_one) (hK.nonneg _)
      _ = 2 * Mf * K (ε⁻¹ • (y - x)) := by ring
  have hlin_w : ∀ s ∈ Set.Icc 0 T, ∀ x,
      nonlocalLinearOp d K ε (Ψ s) (w s) x =
        nonlocalSinOp d K ε (uI s) x - nonlocalSinOp d K ε (u s) x := by
    intro s hs x
    have hus_cont : Continuous (u s) := continuous_heatSol hu₀_per hu₀_cd.continuous s
    have huIs_cont : Continuous (uI s) := by
      have h1 : ContinuousOn (Function.uncurry uI) (Set.Icc 0 T ×ˢ Set.univ) :=
        (continuous_uncurry_integralSol hK hε_pos hu₀_per hu₀_c1).mono
          (Set.prod_mono_left Set.Icc_subset_Ici_self)
      exact h1.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, trivial⟩
    rw [nonlocalLinearOp_apply, nonlocalSinOp_apply, nonlocalSinOp_apply, ← mul_sub,
      ← integral_sub (integrable_sin_sub_mul_rescaled hK hε_pos huIs_cont x)
        (integrable_sin_sub_mul_rescaled hK hε_pos hus_cont x)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hyx : ‖y - x‖ ≤ ε
    · have hΨ_eq : Ψ s x y =
          ∫ r in (0 : ℝ)..1, Real.cos (r * (uI s y - uI s x) + (1 - r) * (u s y - u s x)) := by
        dsimp only [Ψ]; simp only [hyx, ↓reduceIte]
      have hdiff : (uI s y - uI s x) - (u s y - u s x) = w s y - w s x := by
        dsimp only [w]; ring
      dsimp only
      rw [hΨ_eq, ← hdiff, ← sin_sub_sin_eq_integral_cos_mul, sub_mul]
    · have hnorm_gt : 1 < ‖ε⁻¹ • (y - x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_eq_div,
          one_lt_div hε_pos]
        exact lt_of_not_ge hyx
      have hK0 : K (ε⁻¹ • (y - x)) = 0 := hK.eq_zero_of_one_lt_norm hnorm_gt
      simp [hK0]
  have hlin_vbar : ∀ s x, nonlocalLinearOp d K ε (Ψ s) (vbar s) x = 0 := fun s x ↦ by
    simp [nonlocalLinearOp_apply, vbar]
  have hE_err : ∀ s ∈ Set.Icc 0 T, ∀ x,
      |nonlocalSinOp d K ε (u s) x - (κ₂ / (2 * (d : ℝ))) * Δ (u s) x| ≤ C_err * ε ^ α :=
    fun s _ x ↦ norm_nonlocalSinOp_sub_laplacian_le_explicit hd hK hα0 hα1
      (contDiff_heatSol hu₀_per hu₀_cd s) hM₁_nn H.coe_nonneg (hM₁ s) (hH s) hε_pos hε_lt_one x
  have hstep : ∀ {T' : ℝ}, T' ∈ Set.Icc 0 T →
      (∀ s ∈ Set.Icc 0 T', ∀ z, |w s z| ≤ Real.pi / 8) →
      ∀ s ∈ Set.Icc 0 T', ∀ z, |w s z| ≤ vbar s z := by
    intro T' hT' hw_small
    have hsub : Set.Icc 0 T' ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hT'.2
    have hΨ_pos : ∀ s ∈ Set.Icc 0 T', ∀ x y, 0 < Ψ s x y := by
      intro s hs x y
      dsimp only [Ψ]
      split_ifs with hyx
      · refine integral_cos_seg_pos_of_abs_le ?_ ?_
        · have hu_lip : |u s y - u s x| ≤ Real.pi / 8 := by
            calc
              |u s y - u s x| = dist (u s y) (u s x) := (Real.dist_eq _ _).symm
              _ ≤ (L_u : ℝ) * dist y x := lipschitzWith_dist_le (hLu s) y x
              _ = (L_u : ℝ) * ‖y - x‖ := by rw [dist_eq_norm]
              _ ≤ (L_u : ℝ) * ε := mul_le_mul_of_nonneg_left hyx (NNReal.coe_nonneg L_u)
              _ ≤ Real.pi / 8 := hLu_eps
          have hdecomp : uI s y - uI s x = (w s y - w s x) + (u s y - u s x) := by
            dsimp only [w]; ring
          rw [hdecomp]
          calc
            |(w s y - w s x) + (u s y - u s x)|
              ≤ |w s y - w s x| + |u s y - u s x| := abs_add_le _ _
            _ ≤ (|w s y| + |w s x|) + |u s y - u s x| := add_le_add (abs_sub _ _) le_rfl
            _ ≤ (Real.pi / 8 + Real.pi / 8) + Real.pi / 8 :=
                add_le_add (add_le_add (hw_small s hs y) (hw_small s hs x)) hu_lip
            _ = 3 * Real.pi / 8 := by ring
        · calc
            |u s y - u s x| = dist (u s y) (u s x) := (Real.dist_eq _ _).symm
            _ ≤ (L_u : ℝ) * dist y x := lipschitzWith_dist_le (hLu s) y x
            _ = (L_u : ℝ) * ‖y - x‖ := by rw [dist_eq_norm]
            _ ≤ (L_u : ℝ) * ε := mul_le_mul_of_nonneg_left hyx (NNReal.coe_nonneg L_u)
            _ ≤ Real.pi / 8 := hLu_eps
      · exact zero_lt_one
    let wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
      nonlocalSinOp d K ε (uI s) x - (κ₂ / (2 * (d : ℝ))) * Δ (u s) x
    let vt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ (C_err + 1) * ε ^ α
    have hw_deriv : ∀ s ∈ Set.Ioc 0 T', ∀ x,
        HasDerivWithinAt (fun r ↦ w r x) (wt s x) (Set.Icc 0 T') s := by
      intro s hs x
      have hd1 := (hasDerivAt_integralSol hK hε_pos hu₀_per hu₀_c1 hs.1 x).hasDerivWithinAt
        (s := Set.Icc 0 T')
      have hd2 := (hasDerivAt_heatSol hd hκ₂ hu₀_per hu₀_cd hs.1 x).hasDerivWithinAt
        (s := Set.Icc 0 T')
      exact hd1.sub hd2
    have hvbar_deriv : ∀ s ∈ Set.Ioc 0 T', ∀ x,
        HasDerivWithinAt (fun r ↦ vbar r x) (vt s x) (Set.Icc 0 T') s := by
      intro s _ x
      have h1 : HasDerivAt (fun r : ℝ ↦ (C_err + 1) * r * ε ^ α + ε) ((C_err + 1) * ε ^ α) s := by
        simpa [mul_comm, mul_left_comm] using
          (((hasDerivAt_id s).const_mul (C_err + 1)).mul_const (ε ^ α)).add_const ε
      exact h1.hasDerivWithinAt
    have hupper := nonlocal_comparison_principle_on_Icc hK hε_pos hT'.1 Ψ hΨ_pos
      (fun s hs x f hf_c hf_p ↦ hΨ_int s (hsub hs) x f hf_c hf_p)
      (hvbar_cont.mono (Set.prod_mono_left hsub)) (hw_cont.mono (Set.prod_mono_left hsub))
      (fun s hs ↦ hvbar_per s (hsub hs)) (fun s hs ↦ hw_per s (hsub hs))
      (fun x ↦ by rw [hw0 x]; dsimp only [vbar]; linarith)
      vt wt hvbar_deriv hw_deriv (fun s hs x ↦ by
        have hsT : s ∈ Set.Icc 0 T := hsub ⟨hs.1.le, hs.2⟩
        dsimp only [wt, vt]
        rw [hlin_w s hsT x, hlin_vbar s x, sub_zero]
        have herr := (abs_le.mp (hE_err s hsT x)).2
        have hpos_pow : 0 < ε ^ α := Real.rpow_pos_of_pos hε_pos α
        linarith)
    let negw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s z ↦ -w s z
    have hnegw_cont : ContinuousOn (Function.uncurry negw) (Set.Icc 0 T' ×ˢ Set.univ) :=
      (hw_cont.mono (Set.prod_mono_left hsub)).neg
    have hlower := nonlocal_comparison_principle_on_Icc (w := negw) hK hε_pos hT'.1 Ψ hΨ_pos
      (fun s hs x f hf_c hf_p ↦ hΨ_int s (hsub hs) x f hf_c hf_p)
      (hvbar_cont.mono (Set.prod_mono_left hsub)) hnegw_cont
      (fun s hs ↦ hvbar_per s (hsub hs))
      (fun s hs ↦ by
        intro x ℓ
        have hp := hw_per s (hsub hs) x ℓ
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at hp
        dsimp only [negw]
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, hp])
      (fun x ↦ by dsimp only [negw, vbar]; rw [hw0 x]; linarith)
      vt (fun s x ↦ -wt s x) hvbar_deriv (fun s hs x ↦ (hw_deriv s hs x).neg) (fun s hs x ↦ by
        have hsT : s ∈ Set.Icc 0 T := hsub ⟨hs.1.le, hs.2⟩
        have hlin_neg : nonlocalLinearOp d K ε (Ψ s) (negw s) x =
            -nonlocalLinearOp d K ε (Ψ s) (w s) x := by
          simp only [nonlocalLinearOp_apply, negw, ← integral_neg, ← mul_neg]
          congr 2; ext y; ring
        dsimp only [wt, vt]
        rw [hlin_neg, hlin_w s hsT x, hlin_vbar s x, sub_zero]
        have herr := (abs_le.mp (hE_err s hsT x)).1
        have hpos_pow : 0 < ε ^ α := Real.rpow_pos_of_pos hε_pos α
        linarith)
    intro s hs z
    have hlo : -w s z ≤ vbar s z := hlower s hs z
    exact abs_le.mpr ⟨by linarith, hupper s hs z⟩
  let S : Set ℝ := {τ ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 τ, ∀ x, |w s x| ≤ vbar s x}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT.le⟩, fun s hs x ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hw0 x, abs_zero]
    dsimp only [vbar]
    linarith
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ hτ ↦ hτ.1.2⟩
  let Tstar : ℝ := sSup S
  have hTstar_nonneg : 0 ≤ Tstar := le_csSup hS_bdd h0S
  have hTstar_le : Tstar ≤ T := csSup_le hS_ne fun _ hτ ↦ hτ.1.2
  have hTstar_mem : Tstar ∈ S := by
    refine ⟨⟨hTstar_nonneg, hTstar_le⟩, fun s hs x ↦ ?_⟩
    rcases hs.2.eq_or_lt with rfl | hlt
    · rcases hTstar_nonneg.eq_or_lt with h0 | hpos
      · rw [← h0]; exact h0S.2 0 ⟨le_rfl, le_rfl⟩ x
      · have hne_bot : (𝓝[Set.Ico 0 Tstar] Tstar).NeBot := by
          rw [nhdsWithin_neBot]
          intro U hU
          rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
          let r : ℝ := max 0 (Tstar - δ / 2)
          refine ⟨r, hball ?_, le_max_left 0 _, max_lt hpos (by linarith)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have := le_max_right (0 : ℝ) (Tstar - δ / 2); linarith,
            by have : r < Tstar := max_lt hpos (by linarith); linarith⟩
        have hsub_ico : Set.Ico 0 Tstar ⊆ Set.Icc 0 T :=
          fun r hr ↦ ⟨hr.1, hr.2.le.trans hTstar_le⟩
        have hw_cwa : ContinuousWithinAt (fun r ↦ |w r x|) (Set.Ico 0 Tstar) Tstar := by
          have hpair : ContinuousWithinAt (fun r : ℝ ↦ (r, x)) (Set.Ico 0 Tstar) Tstar :=
            (continuous_id.prodMk continuous_const).continuousWithinAt
          have hw_pair : ContinuousWithinAt (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ)
              (Tstar, x) := hw_cont (Tstar, x) ⟨⟨hTstar_nonneg, hTstar_le⟩, trivial⟩
          exact (ContinuousWithinAt.comp (f := fun r : ℝ ↦ (r, x)) hw_pair hpair
            fun r (hr : r ∈ Set.Ico 0 Tstar) ↦ ⟨hsub_ico hr, trivial⟩).abs
        have hv_cwa : ContinuousWithinAt (fun r ↦ vbar r x) (Set.Ico 0 Tstar) Tstar :=
          (((continuous_const.mul continuous_id).mul continuous_const).add
            continuous_const).continuousWithinAt
        refine le_of_tendsto_of_tendsto hw_cwa hv_cwa ?_
        rw [Filter.EventuallyLE, Filter.eventually_iff_exists_mem]
        refine ⟨Set.Ico 0 Tstar, self_mem_nhdsWithin, fun r hr ↦ ?_⟩
        rcases exists_lt_of_lt_csSup hS_ne hr.2 with ⟨τ, hτS, hrτ⟩
        exact hτS.2 r ⟨hr.1, hrτ.le⟩ x
    · rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨τ, hτS, hsτ⟩
      exact hτS.2 s ⟨hs.1, hsτ.le⟩ x
  have hTstar_eq : Tstar = T := by
    by_contra hne
    have hTstar_lt : Tstar < T := lt_of_le_of_ne hTstar_le hne
    rcases uniform_time_equicont_periodic hT.le hw_cont hw_per
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 16)) with ⟨δ, hδ_pos, hδ⟩
    let T' : ℝ := min T (Tstar + δ / 2)
    have hTstar_lt' : Tstar < T' := lt_min hTstar_lt (by linarith)
    have hT'_mem : T' ∈ Set.Icc 0 T := ⟨hTstar_nonneg.trans hTstar_lt'.le, min_le_left _ _⟩
    have hT'S : T' ∈ S := by
      refine ⟨hT'_mem, hstep hT'_mem fun s hs z ↦ ?_⟩
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hT'_mem.2⟩
      by_cases hs_le : s ≤ Tstar
      · exact (hTstar_mem.2 s ⟨hs.1, hs_le⟩ z).trans
          ((hvbar_le_pi s hsT z).trans (by linarith [Real.pi_pos]))
      · push Not at hs_le
        have hs_Tstar : |s - Tstar| < δ := by
          rw [abs_of_pos (sub_pos.mpr hs_le)]
          have : s ≤ Tstar + δ / 2 := hs.2.trans (min_le_right _ _)
          linarith
        have hstep_z := hδ s hsT Tstar ⟨hTstar_nonneg, hTstar_le⟩ hs_Tstar z
        have hbase_z := (hTstar_mem.2 Tstar ⟨hTstar_nonneg, le_rfl⟩ z).trans
          (hvbar_le_pi Tstar ⟨hTstar_nonneg, hTstar_le⟩ z)
        have htri : |w s z| ≤ |w Tstar z| + |w s z - w Tstar z| := by
          simpa [sub_add_cancel] using abs_add_le (w Tstar z) (w s z - w Tstar z)
        linarith [Real.pi_pos]
    exact not_lt_of_ge (le_csSup hS_bdd hT'S) hTstar_lt'
  intro t ht x
  rw [← hTstar_eq] at ht
  exact (hTstar_mem.2 t ht x).trans (hvbar_le_B t (hTstar_eq ▸ ht) x)

end ConvergenceToHeat

end Papers.arxiv_2402_15311

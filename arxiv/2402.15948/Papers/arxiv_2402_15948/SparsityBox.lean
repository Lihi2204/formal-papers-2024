module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danlin Li, Johannes Milz, "Criticality
   measure-based error estimates for infinite dimensional optimization", arXiv:2402.15948,
   https://arxiv.org/abs/2402.15948, DOI: https://doi.org/10.1137/24M1647023. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Danlin Li and Johannes Milz,
"Criticality measure-based error estimates for infinite dimensional optimization",
arXiv:2402.15948 (v1, February 23, 2024), https://arxiv.org/abs/2402.15948
(published in SIAM Journal on Numerical Analysis, https://doi.org/10.1137/24m1647023).
Original paper copyright (c) 2024 Danlin Li and Johannes Milz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv-2402.15948/README.md for full attribution details.
-/

public import Papers.arxiv_2402_15948.PiecewiseConstantMesh
public import Papers.arxiv_2402_15948.Preliminaries

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sparsity-Promoting Regularizers, Box Constraints, and Clamped Soft-Thresholding

This module formalizes continuous and piecewise-constant ($P_0$) discretized $L^1(\Omega)$
sparsity-promoting regularizers with bilateral $L^2(\Omega)$ box constraints, their proper closed
convexity and effective-domain structure, the exact image identity for cellwise-average projections
of $L^2(\Omega)$ order intervals, explicit lattice formulas for metric projections and proximity
operators via clamped soft-thresholding, and $O(h)$ $L^2(\Omega)$ discretization error estimates for
metric projections and proximity operators under $H^1(\Omega)$ regularity of the box bounds.

Working over any finite-dimensional real inner product space `E` and open domain `Omega : Opens E`
with control space $L^2(\Omega)$, we establish:

1. **Scaled $L^1(\Omega)$ sparsity penalty**: `l1Penalty`, its convexity on
   $L^2(\Omega)$, global Cauchy--Schwarz Lipschitz continuity with constant
   $\beta |\Omega|^{1/2}$, continuity, and contractivity under the cellwise-average projection onto
   `p0Submodule`.
2. **Continuous and discrete sparsity-box regularizers**: `sparsityBoxReg` on
   $L^2(\Omega)$ and `discSparsityBoxReg` on `p0Submodule`, together with
   their subspace restriction compatibility.
3. **Order-interval geometry, proper closed convexity, and projection surjectivity**:
   boundedness, closedness, convexity, and nonemptiness of $L^2(\Omega)$ order intervals
   $[\underline{u}, \overline{u}]$, proper closed convexity and effective domains of both
   regularizers, exact equality $\Pi_h([\underline{u}, \overline{u}]) = U_h \cap
   [\Pi_h \underline{u}, \Pi_h \overline{u}]$ on shape-regular convex-cell meshes, and exact
   agreement of discrete and continuous regularizers for constant box bounds.
4. **Pointwise lattice projections and clamped soft-thresholding**: explicit supremum-infimum
   formulas for `projHilbert` on $[\underline{u}, \overline{u}]$ and on
   $U_h \cap [\underline{u}_h, \overline{u}_h]$, the $L^2(\Omega)$ soft-thresholding operator
   `softThresholdLp`, and closed-form clamped soft-thresholding representations of
   `proxHilbert` for both continuous and discretized scaled regularizers.
5. **Discretization error bounds for projections and proximity operators**: global $1$-Lipschitz
   dependence of pointwise clamping on the lower and upper bounds in $L^2(\Omega)$ and the
   resulting $c_\Pi h (\|\nabla \underline{u}\|_{L^2(\Omega)} +
   \|\nabla \overline{u}\|_{L^2(\Omega)})$ error estimates on $U_h$.

## Main declarations

* `l1Penalty`, `abs_l1Penalty_sub_le`,
  `lipschitzWith_l1Penalty`, `continuous_l1Penalty`,
  `convexOn_univ_l1Penalty`, `eLpNorm_one_starProjection_p0Submodule_le`,
  `l1Penalty_starProjection_p0Submodule_le`: scaled $L^1(\Omega)$ penalty
  $\beta \|u\|_{L^1(\Omega)}$ on $L^2(\Omega)$ and its analytic and projection-contractivity
  properties.
* `sparsityBoxReg`, `discSparsityBoxReg`,
  `discSparsityBoxReg_eq_sparsityBoxReg`: continuous and $P_0$-subspace
  sparsity-box regularizers $\psi$ and $\psi_h$.
* `isBounded_Icc_lp`, `boxSet_nonempty_isClosed_convex_isBounded`,
  `effectiveDom_sparsityBoxReg`, `isProperClosedConvex_sparsityBoxReg`:
  geometry of $[\underline{u}, \overline{u}] \subset L^2(\Omega)$ and proper closed convexity of
  $\psi$.
* `image_starProjection_p0Submodule_Icc`,
  `effectiveDom_discSparsityBoxReg`,
  `image_coe_effectiveDom_discSparsityBoxReg`,
  `isProperClosedConvex_discSparsityBoxReg`,
  `isProperClosedConvex_discSparsityBoxReg_starProjection`,
  `effectiveDom_discSparsityBoxReg_const_subset`,
  `discSparsityBoxReg_const_eq_sparsityBoxReg`,
  `isProperClosedConvex_and_discSparsityBoxReg_const`: exact projection image
  identity $\Pi_h([\underline{u}, \overline{u}]) = U_h \cap [\underline{u}_h, \overline{u}_h]$,
  proper closed convexity of $\psi_h$, and constant-bound compatibility.
* `projHilbert_Icc_eq_sup_inf`,
  `projHilbert_p0Submodule_inter_Icc_eq_sup_inf`,
  `coe_projHilbert_p0Submodule_Icc_eq_sup_inf`,
  `softThresholdLp`, `softThresholdLp_mem_p0Submodule`,
  `proxHilbert_erealScaleInv_sparsityBoxReg`,
  `coe_proxHilbert_erealScaleInv_discSparsityBoxReg`: explicit lattice formulas for
  metric projections and clamped soft-thresholding formulas for proximity operators.
* `norm_sup_inf_sub_sq_le`, `norm_sup_inf_sub_le`,
  `norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le`,
  `norm_projHilbert_Icc_sub_coe_projHilbert_p0Submodule_le`,
  `norm_projHilbert_Icc_sub_projHilbert_image_starProjection_le`,
  `norm_proxHilbert_sparsityBoxReg_sub_discSparsityBoxReg_le`: $L^2(\Omega)$ stability
  and $O(h)$ projection and proximal discretization error estimates.

## Source correspondence

Read against `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`),
Section 4.3 (lines 1287--1289) and Section 5.2 (`\label{subsect:sparsity}`, lines 1377--1598):

* `\label{eq:psis}` (lines 1394--1409):
  `l1Penalty`, `sparsityBoxReg`, `discSparsityBoxReg`,
  `discSparsityBoxReg_eq_sparsityBoxReg`.
* `\label{lem:canonicalpsih}` part (a) and `\label{eq:projprox}` (lines 1504--1514, 1533--1575):
  `projHilbert_Icc_eq_sup_inf`,
  `projHilbert_p0Submodule_inter_Icc_eq_sup_inf`,
  `coe_projHilbert_p0Submodule_Icc_eq_sup_inf`,
  `coe_projHilbert_p0Submodule_Icc_eq_projHilbert`,
  `softThresholdLp`, `softThresholdLp_mem_p0Submodule`,
  `proxHilbert_erealScaleInv_sparsityBoxReg`,
  `proxHilbert_erealScaleInv_sparsityBoxReg_eq_sup_inf`,
  `coe_proxHilbert_erealScaleInv_discSparsityBoxReg`,
  `coe_proxHilbert_erealScaleInv_discSparsityBoxReg_eq_sup_inf`,
  `norm_sup_inf_sub_sq_le`, `norm_sup_inf_sub_le`,
  `norm_projHilbert_Icc_sub_sq_le`, `norm_projHilbert_Icc_sub_le`,
  `norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le`,
  `norm_projHilbert_Icc_sub_coe_projHilbert_p0Submodule_le`,
  `norm_projHilbert_Icc_sub_projHilbert_image_starProjection_le`,
  `norm_proxHilbert_sparsityBoxReg_sub_discSparsityBoxReg_le`.
* `\label{lem:canonicalpsih}` part (b) (lines 1515--1516, 1577--1583):
  `isBounded_Icc_lp`, `boxSet_nonempty_isClosed_convex_isBounded`,
  `abs_l1Penalty_sub_le`, `lipschitzWith_l1Penalty`,
  `continuous_l1Penalty`, `convexOn_univ_l1Penalty`,
  `effectiveDom_sparsityBoxReg`, `isProperClosedConvex_sparsityBoxReg`.
* `\label{lem:canonicalpsih}` part (c) (lines 1517--1518, 1584--1586):
  `starProjection_p0Submodule_mem_inter_Icc` (in `PiecewiseConstantMesh`),
  `image_starProjection_p0Submodule_Icc`.
* `\label{lem:canonicalpsih}` part (d) (lines 1519--1521, 1587--1589):
  `effectiveDom_discSparsityBoxReg`,
  `image_coe_effectiveDom_discSparsityBoxReg`,
  `isProperClosedConvex_discSparsityBoxReg`,
  `isProperClosedConvex_discSparsityBoxReg_starProjection`.
* `\label{lem:canonicalpsih}` part (e) (lines 1522--1525, 1590--1593):
  `effectiveDom_discSparsityBoxReg_const_subset`,
  `discSparsityBoxReg_const_eq_sparsityBoxReg`,
  `isProperClosedConvex_and_discSparsityBoxReg_const`.
* `\label{lem:canonicalpsih}` part (f) and Section 4.3 remark (lines 1287--1289, 1526--1529,
  1594--1596):
  `setIntegral_abs_starProjection_p0Submodule_le` (in `PiecewiseConstantMesh`),
  `eLpNorm_one_starProjection_p0Submodule_le`,
  `l1Penalty_starProjection_p0Submodule_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15948

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Real Topology

/-! ### 1. Scaled $L^1(\Omega)$ Penalty and Sparsity-Box Regularizers -/

section L1PenaltyAndRegularizers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Scaled $L^1(\Omega)$ sparsity penalty $\phi(u) = \beta \int_\Omega |u(x)|\,\mathrm{d}x$ on
$L^2(\Omega)$. -/
def l1Penalty (Omega : Opens E) (β : ℝ) (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) : ℝ :=
  β * ∫ x in (Omega : Set E), |u x|

/-- Definitional unfolding of `l1Penalty`. -/
theorem l1Penalty_def (Omega : Opens E) (β : ℝ) (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    l1Penalty Omega β u = β * ∫ x in (Omega : Set E), |u x| := by rfl

@[simp, grind =]
theorem l1Penalty_apply (Omega : Opens E) (β : ℝ) (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    l1Penalty Omega β u = β * ∫ x in (Omega : Set E), |u x| := by rfl

/-- For $\beta = 0$, `l1Penalty` vanishes identically. -/
theorem l1Penalty_zero_left (Omega : Opens E) (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    l1Penalty Omega 0 u = 0 := by simp [l1Penalty_apply]

/-- At the zero function in $L^2(\Omega)$, `l1Penalty` vanishes. -/
theorem l1Penalty_zero_right (Omega : Opens E) (β : ℝ) : l1Penalty Omega β 0 = 0 := by
  rw [l1Penalty_apply]
  have hzero : (fun x : E ↦ |(0 : Lp ℝ 2 (volume.restrict (Omega : Set E))) x|)
      =ᵐ[volume.restrict (Omega : Set E)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set E))] with x hx
    rw [hx, Pi.zero_apply, abs_zero]
  rw [integral_congr_ae hzero, integral_const, smul_zero, mul_zero]

/-- For $\beta \ge 0$, `l1Penalty Omega β` is everywhere nonnegative on $L^2(\Omega)$. -/
theorem l1Penalty_nonneg {Omega : Opens E} {β : ℝ} (hβ : 0 ≤ β)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) : 0 ≤ l1Penalty Omega β u :=
  mul_nonneg hβ (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Cauchy--Schwarz $L^1$-by-$L^2$ embedding bound on a bounded open set `Omega`: for every
$w \in L^2(\Omega)$, $\int_\Omega |w(x)|\,\mathrm{d}x \le |\Omega|^{1/2} \|w\|_{L^2(\Omega)}$. -/
theorem setIntegral_abs_le_sqrt_volume_mul_norm {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E))
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ∫ x in (Omega : Set E), |w x| ≤ Real.sqrt (volume.real (Omega : Set E)) * ‖w‖ := by
  let μ := volume.restrict (Omega : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded Omega hBounded
  set oneL2 : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hinner : ⟪oneL2, |w|⟫_ℝ = ∫ x in (Omega : Set E), |w x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), Lp.coeFn_abs w] with x h1 hw
    dsimp only [oneL2]
    rw [h1, hw, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
  have hone_sq : ‖oneL2‖ ^ 2 = volume.real (Omega : Set E) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq oneL2]
    have hae : (fun x : E ↦ ‖oneL2 x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
      dsimp only [oneL2]; rw [hx, Function.const_apply, norm_one, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ]
  have habs_sq : ‖|w|‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq |w|, ← Lp.integral_norm_sq_eq_norm_sq w]
    exact integral_congr_ae ((Lp.coeFn_abs w).mono fun _ hx ↦ by simp [hx])
  have hone_norm : ‖oneL2‖ = Real.sqrt (volume.real (Omega : Set E)) := by
    rw [← hone_sq, Real.sqrt_sq (norm_nonneg oneL2)]
  have habs_norm : ‖|w|‖ = ‖w‖ := by nlinarith [norm_nonneg |w|, norm_nonneg w, habs_sq]
  linarith [real_inner_le_norm oneL2 |w|, show ‖oneL2‖ * ‖|w|‖ =
    Real.sqrt (volume.real (Omega : Set E)) * ‖w‖ by rw [hone_norm, habs_norm]]

/-- Global Lipschitz bound for `l1Penalty` on $L^2(\Omega)$ over a bounded open set `Omega`: for
$\beta \ge 0$ and $u, v \in L^2(\Omega)$,
$|\beta \|u\|_{L^1(\Omega)} - \beta \|v\|_{L^1(\Omega)}| \le \beta |\Omega|^{1/2}
\|u - v\|_{L^2(\Omega)}$. -/
theorem abs_l1Penalty_sub_le {Omega : Opens E} (hBounded : Bornology.IsBounded (Omega : Set E))
    {β : ℝ} (hβ : 0 ≤ β) (u v : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    |l1Penalty Omega β u - l1Penalty Omega β v| ≤
      (β * Real.sqrt (volume.real (Omega : Set E))) * ‖u - v‖ := by
  let μ := volume.restrict (Omega : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded Omega hBounded
  have hint_u : Integrable (fun x ↦ |u x|) μ := ((Lp.memLp u).integrable one_le_two).abs
  have hint_v : Integrable (fun x ↦ |v x|) μ := ((Lp.memLp v).integrable one_le_two).abs
  have hint_uv : Integrable (fun x ↦ |(u - v) x|) μ :=
    ((Lp.memLp (u - v)).integrable one_le_two).abs
  have hdiff_le : |(∫ x in (Omega : Set E), |u x|) - (∫ x in (Omega : Set E), |v x|)| ≤
      ∫ x in (Omega : Set E), |(u - v) x| := by
    rw [← integral_sub hint_u hint_v]
    have hnorm : |∫ x in (Omega : Set E), (|u x| - |v x|)| ≤
        ∫ x in (Omega : Set E), |(|u x| - |v x|)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ |u x| - |v x|) (μ := μ)
    refine hnorm.trans (integral_mono_ae (hint_u.sub hint_v).abs hint_uv ?_)
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx, Pi.sub_apply]; exact abs_abs_sub_abs_le_abs_sub (u x) (v x)
  rw [l1Penalty_apply, l1Penalty_apply, ← mul_sub, abs_mul, abs_of_nonneg hβ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hdiff_le.trans (setIntegral_abs_le_sqrt_volume_mul_norm hBounded (u - v))) hβ

/-- On a bounded open set `Omega` and for $\beta \ge 0$, `l1Penalty Omega β` is globally Lipschitz
on $L^2(\Omega)$ with constant `Real.toNNReal (β * Real.sqrt (volume.real Omega))`. -/
theorem lipschitzWith_l1Penalty {Omega : Opens E} (hBounded : Bornology.IsBounded (Omega : Set E))
    {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith (Real.toNNReal (β * Real.sqrt (volume.real (Omega : Set E))))
      (l1Penalty Omega β) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hβ (Real.sqrt_nonneg _)), Real.dist_eq, dist_eq_norm]
  exact abs_l1Penalty_sub_le hBounded hβ u v

/-- On a bounded open set `Omega`, `l1Penalty Omega β` is continuous on $L^2(\Omega)$ for every
$\beta \in \mathbb{R}$. -/
theorem continuous_l1Penalty {Omega : Opens E} (hBounded : Bornology.IsBounded (Omega : Set E))
    (β : ℝ) : Continuous (l1Penalty Omega β) := by
  rw [show l1Penalty Omega β = fun u ↦ β * l1Penalty Omega 1 u by ext u; simp [l1Penalty_apply]]
  exact continuous_const.mul (lipschitzWith_l1Penalty hBounded zero_le_one).continuous

/-- On a bounded open set `Omega` and for $\beta \ge 0$, `l1Penalty Omega β` is convex on
$L^2(\Omega)$. -/
theorem convexOn_univ_l1Penalty {Omega : Opens E} (hBounded : Bornology.IsBounded (Omega : Set E))
    {β : ℝ} (hβ : 0 ≤ β) : ConvexOn ℝ Set.univ (l1Penalty Omega β) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded Omega hBounded
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  have hint_u : IntegrableOn (fun x ↦ |u x|) (Omega : Set E) volume :=
    ((Lp.memLp u).integrable one_le_two).abs
  have hint_v : IntegrableOn (fun x ↦ |v x|) (Omega : Set E) volume :=
    ((Lp.memLp v).integrable one_le_two).abs
  have hint_comb : IntegrableOn (fun x ↦ |(a • u + b • v) x|) (Omega : Set E) volume :=
    ((Lp.memLp (a • u + b • v)).integrable one_le_two).abs
  have hle_int : ∫ x in (Omega : Set E), |(a • u + b • v) x| ≤
      a * (∫ x in (Omega : Set E), |u x|) + b * ∫ x in (Omega : Set E), |v x| := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_u.const_mul a) (hint_v.const_mul b)]
    refine integral_mono_ae hint_comb ((hint_u.const_mul a).add (hint_v.const_mul b)) ?_
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
      with x hadd hau hbv
    rw [hadd, Pi.add_apply, hau, hbv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  rw [l1Penalty_apply, l1Penalty_apply, l1Penalty_apply, smul_eq_mul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hle_int hβ]

/-- **$L^1(\Omega)$-seminorm contractivity of the cellwise-average projection**: on any
convex-cell mesh of `Omega`, for every $u \in L^2(\Omega)$,
$\|\Pi_h u\|_{L^1(\Omega)} \le \|u\|_{L^1(\Omega)}$ in `MeasureTheory.eLpNorm`. -/
theorem eLpNorm_one_starProjection_p0Submodule_le {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    eLpNorm ((p0Submodule Omega hBounded cells).starProjection u) 1
        (volume.restrict (Omega : Set E)) ≤
      eLpNorm u 1 (volume.restrict (Omega : Set E)) := by
  let μ := volume.restrict (Omega : Set E)
  have : IsFiniteMeasure μ := hMesh.isFiniteMeasure_restrict
  set pu := (p0Submodule Omega hBounded cells).starProjection u
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable pu),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
    ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp pu).integrable one_le_two),
    ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp u).integrable one_le_two)]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (setIntegral_abs_starProjection_p0Submodule_le hBounded hMesh u)

/-- **Sparsity-penalty contractivity of the cellwise-average projection**: on any convex-cell mesh
of `Omega`, for $\beta \ge 0$ and $u \in L^2(\Omega)$,
`l1Penalty Omega β (Π_h u) ≤ l1Penalty Omega β u`. -/
theorem l1Penalty_starProjection_p0Submodule_le {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {β : ℝ} (hβ : 0 ≤ β)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    l1Penalty Omega β ((p0Submodule Omega hBounded cells).starProjection u) ≤
      l1Penalty Omega β u := by
  rw [l1Penalty_apply, l1Penalty_apply]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_abs_starProjection_p0Submodule_le hBounded hMesh u) hβ

/-- Continuous sparsity-promoting box regularizer
$\psi(w) = \beta \|w\|_{L^1(\Omega)} + I_{[l, u]}(w)$ on $L^2(\Omega)$. -/
def sparsityBoxReg (Omega : Opens E) (β : ℝ)
    (l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))) : EReal :=
  (l1Penalty Omega β w : EReal) + VariationalAnalysis.charIndicator (Set.Icc l u) w

/-- Definitional unfolding of `sparsityBoxReg`. -/
theorem sparsityBoxReg_def (Omega : Opens E) (β : ℝ)
    (l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    sparsityBoxReg Omega β l u w =
      (l1Penalty Omega β w : EReal) + VariationalAnalysis.charIndicator (Set.Icc l u) w := by rfl

@[simp, grind =]
theorem sparsityBoxReg_apply (Omega : Opens E) (β : ℝ)
    (l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    sparsityBoxReg Omega β l u w =
      (l1Penalty Omega β w : EReal) + VariationalAnalysis.charIndicator (Set.Icc l u) w := by rfl

/-- On $[l, u]$, `sparsityBoxReg` evaluates to `(l1Penalty Omega β w : EReal)`. -/
theorem sparsityBoxReg_of_mem {Omega : Opens E} {β : ℝ}
    {l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hw : w ∈ Set.Icc l u) :
    sparsityBoxReg Omega β l u w = (l1Penalty Omega β w : EReal) := by
  rw [sparsityBoxReg_apply, VariationalAnalysis.charIndicator_of_mem hw, add_zero]

/-- Outside $[l, u]$, `sparsityBoxReg` evaluates to `⊤`. -/
theorem sparsityBoxReg_of_notMem {Omega : Opens E} {β : ℝ}
    {l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hw : w ∉ Set.Icc l u) :
    sparsityBoxReg Omega β l u w = ⊤ := by
  rw [sparsityBoxReg_apply, VariationalAnalysis.charIndicator_of_notMem hw, EReal.coe_add_top]

/-- `sparsityBoxReg` never takes the value `⊥ = -∞`. -/
theorem sparsityBoxReg_ne_bot (Omega : Opens E) (β : ℝ)
    (l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    sparsityBoxReg Omega β l u w ≠ ⊥ := by
  by_cases hw : w ∈ Set.Icc l u
  · rw [sparsityBoxReg_of_mem hw]; exact EReal.coe_ne_bot _
  · rw [sparsityBoxReg_of_notMem hw]; exact top_ne_bot

/-- For $\beta \ge 0$, `sparsityBoxReg` takes values in $[0, \infty]$. -/
theorem sparsityBoxReg_nonneg {Omega : Opens E} {β : ℝ} (hβ : 0 ≤ β)
    (l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    0 ≤ sparsityBoxReg Omega β l u w :=
  add_nonneg (EReal.coe_nonneg.mpr (l1Penalty_nonneg hβ w))
    (VariationalAnalysis.charIndicator_nonneg _ _)

/-- On $[l, u]$, `(sparsityBoxReg Omega β l u w).toReal` equals `l1Penalty Omega β w`. -/
theorem toReal_sparsityBoxReg_of_mem {Omega : Opens E} {β : ℝ}
    {l u w : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hw : w ∈ Set.Icc l u) :
    (sparsityBoxReg Omega β l u w).toReal = l1Penalty Omega β w := by
  rw [sparsityBoxReg_of_mem hw, EReal.toReal_coe]

/-- Discretized sparsity-promoting box regularizer
$\psi_h(w_h) = \beta \|w_h\|_{L^1(\Omega)} + I_{U_h \cap [l_h, u_h]}(w_h)$ on the $P_0$ finite
element subspace `p0Submodule Omega hBounded cells`. -/
def discSparsityBoxReg (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) (β : ℝ) (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
    (w_h : p0Submodule Omega hBounded cells) : EReal :=
  (l1Penalty Omega β (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) : EReal) +
    VariationalAnalysis.charIndicator
      {z_h : p0Submodule Omega hBounded cells |
        (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} w_h

/-- Definitional unfolding of `discSparsityBoxReg`. -/
theorem discSparsityBoxReg_def (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) (β : ℝ) (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
    (w_h : p0Submodule Omega hBounded cells) :
    discSparsityBoxReg Omega hBounded cells β l_h u_h w_h =
      (l1Penalty Omega β (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) : EReal) +
        VariationalAnalysis.charIndicator
          {z_h : p0Submodule Omega hBounded cells |
            (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} w_h := by rfl

@[simp, grind =]
theorem discSparsityBoxReg_apply (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) (β : ℝ) (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
    (w_h : p0Submodule Omega hBounded cells) :
    discSparsityBoxReg Omega hBounded cells β l_h u_h w_h =
      (l1Penalty Omega β (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) : EReal) +
        VariationalAnalysis.charIndicator
          {z_h : p0Submodule Omega hBounded cells |
            (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} w_h := by rfl

/-- Evaluating `discSparsityBoxReg` with bounds `l_h, u_h` at `w_h ∈ U_h` agrees with evaluating
`sparsityBoxReg Omega β l_h u_h` at the ambient $L^2(\Omega)$ element `(w_h : Lp ...)`. -/
theorem discSparsityBoxReg_eq_sparsityBoxReg (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) (β : ℝ)
    (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
    (w_h : p0Submodule Omega hBounded cells) :
    discSparsityBoxReg Omega hBounded cells β l_h u_h w_h =
      sparsityBoxReg Omega β l_h u_h (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) := by
  rw [discSparsityBoxReg_apply, sparsityBoxReg_apply]
  congr 1
  by_cases hw : (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h
  · rw [VariationalAnalysis.charIndicator_of_mem (show w_h ∈ {z_h : p0Submodule Omega hBounded
        cells | (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} from hw),
      VariationalAnalysis.charIndicator_of_mem hw]
  · rw [VariationalAnalysis.charIndicator_of_notMem (show w_h ∉ {z_h : p0Submodule Omega hBounded
        cells | (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} from hw),
      VariationalAnalysis.charIndicator_of_notMem hw]

/-- `discSparsityBoxReg` never takes the value `⊥ = -∞`. -/
theorem discSparsityBoxReg_ne_bot (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) (β : ℝ)
    (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
    (w_h : p0Submodule Omega hBounded cells) :
    discSparsityBoxReg Omega hBounded cells β l_h u_h w_h ≠ ⊥ := by
  rw [discSparsityBoxReg_eq_sparsityBoxReg]; exact sparsityBoxReg_ne_bot Omega β l_h u_h _

end L1PenaltyAndRegularizers

/-! ### 2. Geometry of $L^2(\Omega)$ Box Sets, Proper Closed Convexity, and Projection Image -/

section BoxGeometryAndRegularity

private lemma isProperClosedConvex_coe_add_charIndicator {H : Type*} [AddCommMonoid H]
    [Module ℝ H] [TopologicalSpace H] {φ : H → ℝ} {S : Set H}
    (hcont : Continuous φ) (hconv_φ : ConvexOn ℝ Set.univ φ)
    (hne : S.Nonempty) (hclosed : IsClosed S) (hconv_S : Convex ℝ S) :
    IsProperClosedConvex (fun x ↦ (φ x : EReal) + VariationalAnalysis.charIndicator S x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hproper : TauCeti.IsProper
      (fun x ↦ (φ x : EReal) + VariationalAnalysis.charIndicator S x) := by
    refine TauCeti.isProper_iff.mpr ⟨fun x ↦ ?_, ⟨x₀, ?_⟩⟩
    · by_cases hx : x ∈ S
      · rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero]; exact EReal.coe_ne_bot _
      · rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]; exact top_ne_bot
    · rw [VariationalAnalysis.charIndicator_of_mem hx₀, add_zero]; exact EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous
      (fun x ↦ (φ x : EReal) + VariationalAnalysis.charIndicator S x) :=
    (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous.add'
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hclosed)
      fun _ ↦ EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hite : (fun x ↦ (φ x : EReal) + VariationalAnalysis.charIndicator S x) =
      fun x ↦ if x ∈ S then (φ x : EReal) else ⊤ := by
    ext x
    by_cases hx : x ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero]; simp only [hx, ↓reduceIte]
    · rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]
      simp only [hx, ↓reduceIte]
  have hepi : Convex ℝ {p : H × ℝ |
      (φ p.1 : EReal) + VariationalAnalysis.charIndicator S p.1 ≤ p.2} := by
    change Convex ℝ {p : H × ℝ |
      (fun x ↦ (φ x : EReal) + VariationalAnalysis.charIndicator S x) p.1 ≤ p.2}
    rw [hite]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (hconv_φ.subset (Set.subset_univ S) hconv_S)
  exact isProperClosedConvex_iff.mpr ⟨hproper, hlsc, hepi⟩

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Every order interval $[l, u]$ in $L^2(\Omega)$ is norm-bounded. -/
theorem isBounded_Icc_lp (Omega : Opens E) (l u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    Bornology.IsBounded (Set.Icc l u) := by
  refine (Metric.isBounded_closedBall (x := l) (r := ‖u - l‖)).subset fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  have hmono : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖(w - l) x‖ ≤ ‖(u - l) x‖ := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr hw.1),
      (Lp.coeFn_le _ _).mpr (sub_le_sub_right hw.2 l)] with x hx1 hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx1, abs_of_nonneg (hx1.trans hx2)]
    exact hx2
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hmono)

/-- For $l \le u$ in $L^2(\Omega)$, the box constraint set $[l, u]$ is nonempty, topologically
closed, convex, and norm-bounded. -/
theorem boxSet_nonempty_isClosed_convex_isBounded {Omega : Opens E}
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u) :
    (Set.Icc l u).Nonempty ∧ IsClosed (Set.Icc l u) ∧
      Convex ℝ (Set.Icc l u) ∧ Bornology.IsBounded (Set.Icc l u) :=
  ⟨Set.nonempty_Icc.mpr hl_le_u, isClosed_Icc, convex_Icc l u, isBounded_Icc_lp Omega l u⟩

/-- The effective domain of `sparsityBoxReg Omega β l u` is $[l, u]$. -/
@[simp]
theorem effectiveDom_sparsityBoxReg (Omega : Opens E) (β : ℝ)
    (l u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    effectiveDom (sparsityBoxReg Omega β l u) = Set.Icc l u := by
  ext w; rw [mem_effectiveDom_iff]
  by_cases hw : w ∈ Set.Icc l u
  · rw [sparsityBoxReg_of_mem hw]; exact ⟨fun _ ↦ hw, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [sparsityBoxReg_of_notMem hw]; simp [hw]

/-- For bounded `Omega`, $\beta \ge 0$, and $l \le u$ in $L^2(\Omega)$, the continuous
sparsity-box regularizer `sparsityBoxReg Omega β l u` is proper, closed (lower semicontinuous),
and convex. -/
theorem isProperClosedConvex_sparsityBoxReg {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {β : ℝ} (hβ : 0 ≤ β)
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u) :
    IsProperClosedConvex (sparsityBoxReg Omega β l u) :=
  isProperClosedConvex_coe_add_charIndicator
    (continuous_l1Penalty hBounded β) (convexOn_univ_l1Penalty hBounded hβ)
    (Set.nonempty_Icc.mpr hl_le_u) isClosed_Icc (convex_Icc l u)

private def cellRestrictL2 (Omega : Opens E) (K : Set E)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) : Lp ℝ 2 (volume.restrict (Omega : Set E)) :=
  (MemLp.indicator isOpen_interior.measurableSet.nullMeasurableSet (Lp.memLp w)).toLp
    ((interior K).indicator w)

private lemma cellRestrictL2_ae_eq_self {Omega : Opens E} {K : Set E}
    (hK : interior K ⊆ (Omega : Set E)) (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    (cellRestrictL2 Omega K w : E → ℝ) =ᵐ[volume.restrict (interior K)] w := by
  have hm : MemLp ((interior K).indicator w) 2 (volume.restrict (Omega : Set E)) :=
    MemLp.indicator (isOpen_interior (s := K)).measurableSet.nullMeasurableSet (Lp.memLp w)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hK hm.coeFn_toLp,
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hxK
  rw [cellRestrictL2, hx, Set.indicator_of_mem hxK]

private lemma cellRestrictL2_ae_eq_zero_of_disjoint {Omega : Opens E} {J K : Set E}
    (hK : interior K ⊆ (Omega : Set E)) (hd : Disjoint (interior J) (interior K))
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    (cellRestrictL2 Omega J w : E → ℝ) =ᵐ[volume.restrict (interior K)] fun _ ↦ (0 : ℝ) := by
  have hm : MemLp ((interior J).indicator w) 2 (volume.restrict (Omega : Set E)) :=
    MemLp.indicator (isOpen_interior (s := J)).measurableSet.nullMeasurableSet (Lp.memLp w)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hK hm.coeFn_toLp,
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hxK
  rw [cellRestrictL2, hx, Set.indicator_of_notMem (Set.disjoint_right.mp hd hxK)]

private lemma const_le_of_ae_restrict {S : Set E} (hpos : 0 < volume S) {a b : ℝ}
    (hae : (fun _ : E ↦ a) ≤ᵐ[volume.restrict S] fun _ ↦ b) : a ≤ b := by
  have : (ae (volume.restrict S)).NeBot :=
    ae_neBot.mpr fun h0 ↦ hpos.ne' (Measure.restrict_eq_zero.mp h0)
  exact hae.exists.choose_spec

/-- **Exact cellwise-average projection image of an $L^2(\Omega)$ box**: on a convex-cell mesh of
`Omega`, for any $l, u \in L^2(\Omega)$ with $l \le u$, the image of $[l, u]$ under the
$L^2(\Omega)$-orthogonal projection onto `p0Submodule` equals $U_h \cap [\Pi_h l, \Pi_h u]$. -/
theorem image_starProjection_p0Submodule_Icc {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u) :
    (p0Submodule Omega hBounded cells).starProjection '' Set.Icc l u =
      (p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
        Set.Icc ((p0Submodule Omega hBounded cells).starProjection l)
          ((p0Submodule Omega hBounded cells).starProjection u) := by
  let μ := volume.restrict (Omega : Set E)
  have : IsFiniteMeasure μ := hMesh.isFiniteMeasure_restrict
  refine Subset.antisymm
    (fun _ h ↦ by
      rcases h with ⟨v, hv, rfl⟩
      exact starProjection_p0Submodule_mem_inter_Icc hMesh hv) ?_
  rintro w_h ⟨hw_mem, hl_w, hw_u⟩
  let a : Set E → ℝ := fun K ↦ ⨍ x in interior K, l x ∂volume
  let b : Set E → ℝ := fun K ↦ ⨍ x in interior K, u x ∂volume
  let c : Set E → ℝ := fun K ↦ ⨍ x in interior K, w_h x ∂volume
  let t : Set E → ℝ := fun K ↦ if b K = a K then 0 else (c K - a K) / (b K - a K)
  have hw_proj : (p0Submodule Omega hBounded cells).starProjection w_h = w_h :=
    Submodule.starProjection_eq_self_iff.mpr hw_mem
  have hc_cell : ∀ K ∈ cells, (w_h : E → ℝ) =ᵐ[volume.restrict (interior K)] fun _ ↦ c K := by
    intro K hK
    have h := starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh w_h hK
    rwa [hw_proj] at h
  have habc : ∀ K ∈ cells, a K ≤ c K ∧ c K ≤ b K := fun K hK ↦ by
    have hsub := hMesh.interior_subset_omega hK
    have h1 : (fun _ : E ↦ a K) ≤ᵐ[volume.restrict (interior K)] fun _ ↦ c K := by
      filter_upwards [starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh l hK,
        hc_cell K hK, ae_restrict_of_ae_restrict_of_subset hsub ((Lp.coeFn_le _ _).mpr hl_w)]
        with x ha hx hle
      dsimp only [a, c]; linarith
    have h2 : (fun _ : E ↦ c K) ≤ᵐ[volume.restrict (interior K)] fun _ ↦ b K := by
      filter_upwards [hc_cell K hK,
        starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh u hK,
        ae_restrict_of_ae_restrict_of_subset hsub ((Lp.coeFn_le _ _).mpr hw_u)]
        with x hx hb hle
      dsimp only [b, c]; linarith
    exact ⟨const_le_of_ae_restrict (hMesh.volume_interior_pos hK) h1,
      const_le_of_ae_restrict (hMesh.volume_interior_pos hK) h2⟩
  have ht_props : ∀ K ∈ cells,
      0 ≤ t K ∧ t K ≤ 1 ∧ (1 - t K) * a K + t K * b K = c K := fun K hK ↦ by
    obtain ⟨hac, hcb⟩ := habc K hK
    dsimp only [t]
    by_cases hba : b K = a K
    · have hca : c K = a K := le_antisymm (hba ▸ hcb) hac
      simp [hba, hca]
    · simp only [hba, ↓reduceIte]
      have hpos : 0 < b K - a K := sub_pos.mpr (lt_of_le_of_ne (hac.trans hcb) (Ne.symm hba))
      refine ⟨div_nonneg (sub_nonneg.mpr hac) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hcb (a K)), ?_⟩
      field_simp [hpos.ne']; ring
  let term : Set E → Lp ℝ 2 μ := fun J ↦
    (1 - t J) • cellRestrictL2 Omega J l + t J • cellRestrictL2 Omega J u
  let v : Lp ℝ 2 μ := ∑ J ∈ cells, term J
  have hv_cell : ∀ K ∈ cells, (v : E → ℝ) =ᵐ[volume.restrict (interior K)]
      fun x ↦ (1 - t K) * l x + t K * u x := fun K hK ↦ by
    have hsub := hMesh.interior_subset_omega hK
    have hsum := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_fun_finsetSum cells term)
    have hJ : ∀ J ∈ cells, (term J : E → ℝ) =ᵐ[volume.restrict (interior K)]
        fun x ↦ if J = K then (1 - t K) * l x + t K * u x else 0 := fun J hJ_mem ↦ by
      have hadd := ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_add ((1 - t J) • cellRestrictL2 Omega J l) (t J • cellRestrictL2 Omega J u))
      have hsmul₁ := ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_smul (1 - t J) (cellRestrictL2 Omega J l))
      have hsmul₂ := ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_smul (t J) (cellRestrictL2 Omega J u))
      by_cases hJK : J = K
      · subst hJK
        filter_upwards [hadd, hsmul₁, hsmul₂, cellRestrictL2_ae_eq_self hsub l,
          cellRestrictL2_ae_eq_self hsub u] with x h₁ h₂ h₃ hlx hux
        dsimp only [term]
        rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          hlx, hux]
        simp only [↓reduceIte]
      · have hd : Disjoint (interior J) (interior K) :=
          hMesh.pairwiseDisjoint_interior (Finset.mem_coe.mpr hJ_mem) (Finset.mem_coe.mpr hK) hJK
        filter_upwards [hadd, hsmul₁, hsmul₂, cellRestrictL2_ae_eq_zero_of_disjoint hsub hd l,
          cellRestrictL2_ae_eq_zero_of_disjoint hsub hd u] with x h₁ h₂ h₃ hlx hux
        dsimp only [term]
        rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          hlx, hux, mul_zero, mul_zero, add_zero]
        simp only [hJK, ↓reduceIte]
    have hall : ∀ᵐ x ∂volume.restrict (interior K), ∀ J ∈ cells,
        term J x = if J = K then (1 - t K) * l x + t K * u x else 0 :=
      (ae_ball_iff cells.countable_toSet).mpr fun J hJc ↦ hJ J (Finset.mem_coe.mp hJc)
    filter_upwards [hsum, hall] with x hxsum hxall
    rw [hxsum, Finset.sum_congr rfl fun J hJc ↦ hxall J hJc]; simp [hK]
  have hv_Icc : v ∈ Set.Icc l u := by
    refine ⟨(Lp.coeFn_le _ _).mp (hMesh.ae_restrict_omega_iff.mpr fun K hK ↦ ?_),
      (Lp.coeFn_le _ _).mp (hMesh.ae_restrict_omega_iff.mpr fun K hK ↦ ?_)⟩ <;>
    · obtain ⟨ht0, ht1, _⟩ := ht_props K hK
      filter_upwards [hv_cell K hK, ae_restrict_of_ae_restrict_of_subset
        (hMesh.interior_subset_omega hK) ((Lp.coeFn_le _ _).mpr hl_le_u)] with x hvx hlu
      rw [hvx]; nlinarith
  refine ⟨v, hv_Icc, Lp.ext (hMesh.ae_restrict_omega_iff.mpr fun K hK ↦ ?_)⟩
  obtain ⟨_, _, hcomb⟩ := ht_props K hK
  have hsub := hMesh.interior_subset_omega hK
  have hint_l : IntegrableOn l (interior K) volume :=
    ((Lp.memLp l).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hint_u : IntegrableOn u (interior K) volume :=
    ((Lp.memLp u).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
  have havg_v : (⨍ x in interior K, v x ∂volume) = c K := by
    rw [average_congr (hv_cell K hK), setAverage_eq,
      integral_add (hint_l.const_mul (1 - t K)) (hint_u.const_mul (t K)),
      integral_const_mul, integral_const_mul, ← hcomb]
    dsimp only [a, b]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  exact (starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh v hK).trans
    (havg_v ▸ (hc_cell K hK).symm)

/-- The effective domain of `discSparsityBoxReg Omega hBounded cells β l_h u_h` is the subtype box
`{z_h : p0Submodule Omega hBounded cells | (z_h : Lp ...) ∈ Set.Icc l_h u_h}`. -/
@[simp]
theorem effectiveDom_discSparsityBoxReg (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) (β : ℝ)
    (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    effectiveDom (discSparsityBoxReg Omega hBounded cells β l_h u_h) =
      {z_h : p0Submodule Omega hBounded cells |
        (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} := by
  ext z_h
  rw [mem_effectiveDom_iff, discSparsityBoxReg_eq_sparsityBoxReg, ← mem_effectiveDom_iff,
    effectiveDom_sparsityBoxReg]
  rfl

/-- Coercing the effective domain of `discSparsityBoxReg` to $L^2(\Omega)$ yields
$U_h \cap [l_h, u_h]$. -/
theorem image_coe_effectiveDom_discSparsityBoxReg (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) (β : ℝ)
    (l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    Subtype.val '' effectiveDom (discSparsityBoxReg Omega hBounded cells β l_h u_h) =
      (p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
        Set.Icc l_h u_h := by
  rw [effectiveDom_discSparsityBoxReg]; ext w
  exact ⟨fun ⟨z_h, hz_h, hval⟩ ↦ hval ▸ ⟨z_h.2, hz_h⟩,
    fun ⟨hw_mem, hw_Icc⟩ ↦ ⟨⟨w, hw_mem⟩, hw_Icc, rfl⟩⟩

/-- For bounded `Omega`, $\beta \ge 0$, and $l_h, u_h \in U_h$ with $l_h \le u_h$, the discrete
sparsity-box regularizer `discSparsityBoxReg Omega hBounded cells β l_h u_h` is proper, closed,
and convex on $U_h$. -/
theorem isProperClosedConvex_discSparsityBoxReg {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) {β : ℝ} (hβ : 0 ≤ β)
    {l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hl_h_mem : l_h ∈ p0Submodule Omega hBounded cells) (hl_h_le : l_h ≤ u_h) :
    IsProperClosedConvex (discSparsityBoxReg Omega hBounded cells β l_h u_h) :=
  isProperClosedConvex_coe_add_charIndicator
    ((continuous_l1Penalty hBounded β).comp continuous_subtype_val)
    ((convexOn_univ_l1Penalty hBounded hβ).comp_linearMap
      (p0Submodule Omega hBounded cells).subtype)
    ⟨⟨l_h, hl_h_mem⟩, le_rfl, hl_h_le⟩
    (isClosed_Icc.preimage continuous_subtype_val)
    ((convex_Icc l_h u_h).linear_preimage (p0Submodule Omega hBounded cells).subtype)

/-- On a convex-cell mesh of `Omega`, for $\beta \ge 0$ and $l \le u$ in $L^2(\Omega)$ with
$l_h = \Pi_h l$ and $u_h = \Pi_h u$, `discSparsityBoxReg Omega hBounded cells β l_h u_h` is
proper, closed, and convex on `p0Submodule Omega hBounded cells`. -/
theorem isProperClosedConvex_discSparsityBoxReg_starProjection {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {β : ℝ} (hβ : 0 ≤ β)
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u) :
    IsProperClosedConvex
      (discSparsityBoxReg Omega hBounded cells β
        ((p0Submodule Omega hBounded cells).starProjection l)
        ((p0Submodule Omega hBounded cells).starProjection u)) :=
  isProperClosedConvex_discSparsityBoxReg hBounded cells hβ
    (Submodule.starProjection_apply_mem _ l) (starProjection_p0Submodule_mono hMesh hl_le_u)

/-- For constant box bounds $l = c_l$ and $u = c_u$ on a convex-cell mesh of `Omega` with
$l_h = \Pi_h l$ and $u_h = \Pi_h u$, every element of $\mathrm{dom}(\psi_h)$ belongs to
$\mathrm{dom}(\psi)$ in $L^2(\Omega)$. -/
theorem effectiveDom_discSparsityBoxReg_const_subset {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] (β c_l c_u : ℝ)
    {w_h : p0Submodule Omega hBounded cells}
    (hw_h : w_h ∈ effectiveDom
      (discSparsityBoxReg Omega hBounded cells β
        ((p0Submodule Omega hBounded cells).starProjection
          (Lp.const 2 (volume.restrict (Omega : Set E)) c_l))
        ((p0Submodule Omega hBounded cells).starProjection
          (Lp.const 2 (volume.restrict (Omega : Set E)) c_u)))) :
    (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈
      effectiveDom
        (sparsityBoxReg Omega β
          (Lp.const 2 (volume.restrict (Omega : Set E)) c_l)
          (Lp.const 2 (volume.restrict (Omega : Set E)) c_u)) := by
  rw [starProjection_p0Submodule_const hMesh c_l,
    starProjection_p0Submodule_const hMesh c_u, effectiveDom_discSparsityBoxReg] at hw_h
  rwa [effectiveDom_sparsityBoxReg]

/-- For constant box bounds $l = c_l$ and $u = c_u$ on a convex-cell mesh of `Omega` with
$l_h = \Pi_h l$ and $u_h = \Pi_h u$, $\psi_h(w_h) = \psi(w_h)$ for every $w_h \in U_h$. -/
theorem discSparsityBoxReg_const_eq_sparsityBoxReg {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] (β c_l c_u : ℝ)
    (w_h : p0Submodule Omega hBounded cells) :
    discSparsityBoxReg Omega hBounded cells β
        ((p0Submodule Omega hBounded cells).starProjection
          (Lp.const 2 (volume.restrict (Omega : Set E)) c_l))
        ((p0Submodule Omega hBounded cells).starProjection
          (Lp.const 2 (volume.restrict (Omega : Set E)) c_u)) w_h =
      sparsityBoxReg Omega β
        (Lp.const 2 (volume.restrict (Omega : Set E)) c_l)
        (Lp.const 2 (volume.restrict (Omega : Set E)) c_u)
        (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) := by
  rw [starProjection_p0Submodule_const hMesh c_l,
    starProjection_p0Submodule_const hMesh c_u, discSparsityBoxReg_eq_sparsityBoxReg]

/-- Combined constant-bound properties on a convex-cell mesh of `Omega`: for $\beta \ge 0$ and
$c_l \le c_u$ with $l = c_l$, $u = c_u$, $l_h = \Pi_h l$, and $u_h = \Pi_h u$, one has
`IsProperClosedConvex ψ_h`, $l_h = l$, $u_h = u$, $\mathrm{dom}(\psi_h) \subseteq
\mathrm{dom}(\psi)$, and $\psi_h = \psi$ on $U_h$. -/
theorem isProperClosedConvex_and_discSparsityBoxReg_const {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    [IsFiniteMeasure (volume.restrict (Omega : Set E))]
    {β c_l c_u : ℝ} (hβ : 0 ≤ β) (hc : c_l ≤ c_u) :
    let l := Lp.const 2 (volume.restrict (Omega : Set E)) c_l
    let u := Lp.const 2 (volume.restrict (Omega : Set E)) c_u
    let l_h := (p0Submodule Omega hBounded cells).starProjection l
    let u_h := (p0Submodule Omega hBounded cells).starProjection u
    IsProperClosedConvex (discSparsityBoxReg Omega hBounded cells β l_h u_h) ∧
      l_h = l ∧ u_h = u ∧
      (∀ w_h ∈ effectiveDom (discSparsityBoxReg Omega hBounded cells β l_h u_h),
        (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈
          effectiveDom (sparsityBoxReg Omega β l u)) ∧
      ∀ w_h : p0Submodule Omega hBounded cells,
        discSparsityBoxReg Omega hBounded cells β l_h u_h w_h =
          sparsityBoxReg Omega β l u (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) := by
  have hl_le_u : Lp.const 2 (volume.restrict (Omega : Set E)) c_l ≤
      Lp.const 2 (volume.restrict (Omega : Set E)) c_u := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Omega : Set E)) c_l,
      Lp.coeFn_const 2 (volume.restrict (Omega : Set E)) c_u] with x h1 h2
    rw [h1, h2, Function.const_apply, Function.const_apply]; exact hc
  exact ⟨isProperClosedConvex_discSparsityBoxReg_starProjection hBounded hMesh hβ hl_le_u,
    starProjection_p0Submodule_const hMesh c_l, starProjection_p0Submodule_const hMesh c_u,
    fun _ hw_h ↦ effectiveDom_discSparsityBoxReg_const_subset hMesh β c_l c_u hw_h,
    discSparsityBoxReg_const_eq_sparsityBoxReg hMesh β c_l c_u⟩

end BoxGeometryAndRegularity

/-! ### 3. Explicit Lattice Formulas for Metric Projections and Clamped Soft-Thresholding -/

section LatticeProjectionsAndSoftThresholding

private lemma clamp_sub_mul_sub_le_zero {a b x z : ℝ} (hab : a ≤ b) (haz : a ≤ z) (hzb : z ≤ b) :
    (x - (a ⊔ (x ⊓ b))) * (z - (a ⊔ (x ⊓ b))) ≤ 0 := by
  rcases lt_or_ge x a with hxa | hax
  · rw [min_eq_left (hxa.le.trans hab), max_eq_left hxa.le]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa.le) (sub_nonneg.mpr haz)
  · rcases lt_or_ge b x with hbx | hxb
    · rw [min_eq_right hbx.le, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbx.le) (sub_nonpos.mpr hzb)
    · rw [min_eq_left hxb, max_eq_right hax, sub_self, zero_mul]

private lemma softThreshold_eq_add_of_neg {γ x : ℝ} (hγ : 0 ≤ γ)
    (hs : x - ((-γ) ⊔ (x ⊓ γ)) < 0) : x - ((-γ) ⊔ (x ⊓ γ)) = x + γ := by
  have hx_lt : x < -γ := by
    by_contra hnx
    linarith [show (-γ) ⊔ (x ⊓ γ) ≤ x from sup_le (not_lt.mp hnx) inf_le_left]
  rw [min_eq_left (hx_lt.le.trans (by linarith)), max_eq_left hx_lt.le]; ring

private lemma softThreshold_eq_sub_of_pos {γ x : ℝ} (hγ : 0 ≤ γ)
    (hs : 0 < x - ((-γ) ⊔ (x ⊓ γ))) : x - ((-γ) ⊔ (x ⊓ γ)) = x - γ := by
  have hx_gt : γ < x := by
    by_contra hnx
    linarith [show x ≤ (-γ) ⊔ (x ⊓ γ) from (min_eq_left (not_lt.mp hnx)).symm ▸ le_sup_right]
  rw [min_eq_right hx_gt.le, max_eq_right (by linarith)]

private lemma sup_inf_eq_left_of_lt {a b s : ℝ} (hsp : s < a ⊔ (s ⊓ b)) : a ⊔ (s ⊓ b) = a := by
  refine max_eq_left (by_contra fun hlt ↦ ?_)
  linarith [max_eq_right (b := s ⊓ b) (not_le.mp hlt).le, inf_le_left (a := s) (b := b)]

private lemma sup_inf_eq_right_of_gt {a b s : ℝ} (hab : a ≤ b) (hps : a ⊔ (s ⊓ b) < s) :
    a ⊔ (s ⊓ b) = b := by
  have hsb : b < s := by_contra fun hnb ↦ by
    linarith [show s ≤ a ⊔ (s ⊓ b) from (min_eq_left (not_lt.mp hnb)).symm ▸ le_sup_right]
  rw [min_eq_right hsb.le, max_eq_right hab]

private lemma clamped_softThreshold_subgradient_nonneg {a b γ x z : ℝ}
    (hγ : 0 ≤ γ) (hab : a ≤ b) (haz : a ≤ z) (hzb : z ≤ b) :
    let s := x - ((-γ) ⊔ (x ⊓ γ))
    let p := a ⊔ (s ⊓ b)
    0 ≤ (p - x) * (z - p) + γ * (|z| - |p|) := by
  intro s p
  have hs_lo : x - γ ≤ s := by
    dsimp only [s]; linarith [show (-γ) ⊔ (x ⊓ γ) ≤ γ from sup_le (by linarith) inf_le_right]
  have hs_hi : s ≤ x + γ := by dsimp only [s]; linarith [le_sup_left (a := -γ) (b := x ⊓ γ)]
  rcases lt_trichotomy p 0 with hp_neg | hp_zero | hp_pos
  · rw [show (p - x) * (z - p) + γ * (|z| - |p|) = (p - x - γ) * (z - p) + γ * (|z| + z) by
      rw [abs_of_neg hp_neg]; ring]
    refine add_nonneg ?_ (mul_nonneg hγ (by linarith [neg_le_abs z]))
    rcases lt_trichotomy p s with hps | hps | hsp
    · have hpb : p = b := sup_inf_eq_right_of_gt hab hps
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hs_eq : s = x + γ := softThreshold_eq_add_of_neg hγ (by dsimp only [s] at hps; linarith)
      rw [show p - x - γ = 0 by linarith, zero_mul]
    · have hpa : p = a := sup_inf_eq_left_of_lt hsp
      have hs_eq : s = x + γ := softThreshold_eq_add_of_neg hγ (hsp.trans hp_neg)
      exact mul_nonneg (by linarith) (by linarith)
  · rw [hp_zero]; simp only [sub_zero, zero_sub, abs_zero]
    have ha_nonpos : a ≤ 0 := by linarith [show a ≤ p from le_sup_left]
    rcases lt_or_ge x (-γ) with hx_lt | hx_ge
    · have ha_zero : a = 0 := by
        by_contra hne
        have hlt : a ⊔ (s ⊓ b) < 0 := max_lt (lt_of_le_of_ne ha_nonpos hne)
          (lt_of_le_of_lt inf_le_left (show s < 0 by linarith))
        linarith
      linarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ z by linarith),
        mul_nonneg hγ (abs_nonneg z)]
    · rcases lt_or_ge γ x with hx_gt | hx_le
      · have hb_nonpos : b ≤ 0 := by
          by_contra hnb
          have hpos : 0 < a ⊔ (s ⊓ b) :=
            lt_of_lt_of_le (lt_min (show 0 < s by linarith) (not_le.mp hnb)) le_sup_right
          linarith
        linarith [mul_nonneg_of_nonpos_of_nonpos (show -x ≤ 0 by linarith) (hzb.trans hb_nonpos),
          mul_nonneg hγ (abs_nonneg z)]
      · have hprod : x * z ≤ γ * |z| := by
          calc x * z ≤ |x * z| := le_abs_self (x * z)
            _ = |x| * |z| := abs_mul x z
            _ ≤ γ * |z| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hx_ge, hx_le⟩) (abs_nonneg z)
        linarith
  · rw [show (p - x) * (z - p) + γ * (|z| - |p|) = (p - x + γ) * (z - p) + γ * (|z| - z) by
      rw [abs_of_pos hp_pos]; ring]
    refine add_nonneg ?_ (mul_nonneg hγ (by linarith [le_abs_self z]))
    rcases lt_trichotomy p s with hps | hps | hsp
    · have hpb : p = b := sup_inf_eq_right_of_gt hab hps
      have hs_eq : s = x - γ := softThreshold_eq_sub_of_pos hγ (hp_pos.trans hps)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hs_eq : s = x - γ := softThreshold_eq_sub_of_pos hγ (by dsimp only [s] at hps; linarith)
      rw [show p - x + γ = 0 by linarith, zero_mul]
    · have hpa : p = a := sup_inf_eq_left_of_lt hsp
      exact mul_nonneg (by linarith) (by linarith)

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Explicit lattice formula for the Hilbert metric projection onto $[l, u] \subset
L^2(\Omega)$**: for $l \le u$ and any $v \in L^2(\Omega)$,
$\mathrm{proj}_{[l, u]}(v) = l \sqcup (v \sqcap u)$. -/
theorem projHilbert_Icc_eq_sup_inf {Omega : Opens E}
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u)
    (v : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    projHilbert (Set.Icc l u) v = l ⊔ (v ⊓ u) := by
  have hne : (Set.Icc l u).Nonempty := Set.nonempty_Icc.mpr hl_le_u
  rw [projHilbert_eq_hilbertProjection hne isClosed_Icc (convex_Icc l u) v]
  symm
  refine (GameTheory.eq_hilbertProjection_iff hne isClosed_Icc.isComplete (convex_Icc l u)).mpr
    ⟨⟨le_sup_left, sup_le hl_le_u inf_le_right⟩, fun z hz ↦ ?_⟩
  set p := l ⊔ (v ⊓ u)
  rw [show ⟪v - p, z - p⟫_ℝ = -⟪p - v, z - p⟫_ℝ by rw [← inner_neg_left, neg_sub],
    Left.neg_nonpos_iff, L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub p v, Lp.coeFn_sub z p, Lp.coeFn_sup l (v ⊓ u), Lp.coeFn_inf v u,
    (Lp.coeFn_le _ _).mpr hl_le_u, (Lp.coeFn_le _ _).mpr hz.1, (Lp.coeFn_le _ _).mpr hz.2]
    with x hpv hzp hsup hinf hlu hzl hzu
  have hp_eq : p x = l x ⊔ (v x ⊓ u x) := by rw [hsup, Pi.sup_apply, hinf, Pi.inf_apply]
  have hle := clamp_sub_mul_sub_le_zero hlu hzl hzu (x := v x)
  rw [← hp_eq] at hle
  simp only [Pi.zero_apply, hpv, hzp, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; linarith

/-- **Explicit lattice formula for the Hilbert metric projection onto $U_h \cap [l_h, u_h]$**: on a
convex-cell mesh of `Omega`, for $l_h, u_h, v_h \in U_h$ with $l_h \le u_h$,
$\mathrm{proj}_{U_h \cap [l_h, u_h]}(v_h) = l_h \sqcup (v_h \sqcap u_h)$. -/
theorem projHilbert_p0Submodule_inter_Icc_eq_sup_inf {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {l_h u_h v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hl_h_mem : l_h ∈ p0Submodule Omega hBounded cells)
    (hu_h_mem : u_h ∈ p0Submodule Omega hBounded cells)
    (hl_h_le : l_h ≤ u_h) (hv_h_mem : v_h ∈ p0Submodule Omega hBounded cells) :
    projHilbert
        ((p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
          Set.Icc l_h u_h) v_h =
      l_h ⊔ (v_h ⊓ u_h) := by
  set K_h := (p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
    Set.Icc l_h u_h
  set p := l_h ⊔ (v_h ⊓ u_h)
  have hp_mem : p ∈ K_h :=
    ⟨sup_mem_p0Submodule hMesh hl_h_mem (inf_mem_p0Submodule hMesh hv_h_mem hu_h_mem),
      le_sup_left, sup_le hl_h_le inf_le_right⟩
  have hclosed : IsClosed K_h := (isClosed_p0Submodule Omega hBounded cells).inter isClosed_Icc
  have hconv : Convex ℝ K_h := (p0Submodule Omega hBounded cells).convex.inter (convex_Icc l_h u_h)
  rw [projHilbert_eq_hilbertProjection ⟨p, hp_mem⟩ hclosed hconv v_h]
  symm
  refine (GameTheory.eq_hilbertProjection_iff ⟨p, hp_mem⟩ hclosed.isComplete hconv).mpr
    ⟨hp_mem, fun z hz ↦ ?_⟩
  rw [show p = GameTheory.hilbertProjection (Set.Icc l_h u_h) (Set.nonempty_Icc.mpr hl_h_le)
      isClosed_Icc.isComplete (convex_Icc l_h u_h) v_h by
    rw [← projHilbert_eq_hilbertProjection (Set.nonempty_Icc.mpr hl_h_le) isClosed_Icc
      (convex_Icc l_h u_h) v_h, projHilbert_Icc_eq_sup_inf hl_h_le v_h]]
  exact GameTheory.inner_hilbertProjection_le_zero (Set.nonempty_Icc.mpr hl_h_le)
    isClosed_Icc.isComplete (convex_Icc l_h u_h) v_h hz.2

/-- **Explicit lattice formula for the Hilbert metric projection on the subtype `p0Submodule`**:
on a convex-cell mesh of `Omega`, for $l_h, u_h \in U_h$ with $l_h \le u_h$ and $v_h \in U_h$,
coercing the subspace projection onto $\{z_h \in U_h \mid z_h \in [l_h, u_h]\}$ to $L^2(\Omega)$
yields $l_h \sqcup (v_h \sqcap u_h)$. -/
theorem coe_projHilbert_p0Submodule_Icc_eq_sup_inf {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hl_h_mem : l_h ∈ p0Submodule Omega hBounded cells)
    (hu_h_mem : u_h ∈ p0Submodule Omega hBounded cells)
    (hl_h_le : l_h ≤ u_h) (v_h : p0Submodule Omega hBounded cells) :
    ((projHilbert
        {z_h : p0Submodule Omega hBounded cells |
          (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} v_h :
        p0Submodule Omega hBounded cells) : Lp ℝ 2 (volume.restrict (Omega : Set E))) =
      l_h ⊔ ((v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ⊓ u_h) := by
  let S_h : Set (p0Submodule Omega hBounded cells) := {z_h |
    (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h}
  let p_sub : p0Submodule Omega hBounded cells :=
    ⟨l_h ⊔ ((v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ⊓ u_h),
      sup_mem_p0Submodule hMesh hl_h_mem (inf_mem_p0Submodule hMesh v_h.2 hu_h_mem)⟩
  have hp_mem : p_sub ∈ S_h := ⟨le_sup_left, sup_le hl_h_le inf_le_right⟩
  have hclosed : IsClosed S_h := isClosed_Icc.preimage continuous_subtype_val
  have hconv : Convex ℝ S_h :=
    (convex_Icc l_h u_h).linear_preimage (p0Submodule Omega hBounded cells).subtype
  suffices projHilbert S_h v_h = p_sub from congrArg Subtype.val this
  rw [projHilbert_eq_hilbertProjection ⟨p_sub, hp_mem⟩ hclosed hconv v_h]
  symm
  refine (GameTheory.eq_hilbertProjection_iff ⟨p_sub, hp_mem⟩ hclosed.isComplete hconv).mpr
    ⟨hp_mem, fun z_h hz_h ↦ ?_⟩
  rw [Submodule.coe_inner, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub,
    show (p_sub : Lp ℝ 2 (volume.restrict (Omega : Set E))) =
      GameTheory.hilbertProjection (Set.Icc l_h u_h) (Set.nonempty_Icc.mpr hl_h_le)
        isClosed_Icc.isComplete (convex_Icc l_h u_h) (v_h : Lp ℝ 2 _) by
      rw [← projHilbert_eq_hilbertProjection (Set.nonempty_Icc.mpr hl_h_le) isClosed_Icc
        (convex_Icc l_h u_h) _, projHilbert_Icc_eq_sup_inf hl_h_le _]]
  exact GameTheory.inner_hilbertProjection_le_zero (Set.nonempty_Icc.mpr hl_h_le)
    isClosed_Icc.isComplete (convex_Icc l_h u_h) _ hz_h

/-- Compatibility between subtype `projHilbert` on `p0Submodule` and ambient `projHilbert` on
$U_h \cap [l_h, u_h]$. -/
theorem coe_projHilbert_p0Submodule_Icc_eq_projHilbert {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hl_h_mem : l_h ∈ p0Submodule Omega hBounded cells)
    (hu_h_mem : u_h ∈ p0Submodule Omega hBounded cells)
    (hl_h_le : l_h ≤ u_h) (v_h : p0Submodule Omega hBounded cells) :
    ((projHilbert
        {z_h : p0Submodule Omega hBounded cells |
          (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈ Set.Icc l_h u_h} v_h :
        p0Submodule Omega hBounded cells) : Lp ℝ 2 (volume.restrict (Omega : Set E))) =
      projHilbert
        ((p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
          Set.Icc l_h u_h)
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) := by
  rw [coe_projHilbert_p0Submodule_Icc_eq_sup_inf hMesh hl_h_mem hu_h_mem hl_h_le v_h,
    projHilbert_p0Submodule_inter_Icc_eq_sup_inf hMesh hl_h_mem hu_h_mem hl_h_le v_h.2]

/-- Soft-thresholding operator $w \mapsto w - \mathrm{proj}_{[-\gamma, \gamma]}(w)$ on
$L^2(\Omega)$ for a bounded open domain `Omega`. -/
def softThresholdLp (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (γ : ℝ) (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    Lp ℝ 2 (volume.restrict (Omega : Set E)) :=
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded Omega hBounded
  w - projHilbert
    (Set.Icc (Lp.const 2 (volume.restrict (Omega : Set E)) (-γ))
      (Lp.const 2 (volume.restrict (Omega : Set E)) γ)) w

/-- Definitional unfolding of `softThresholdLp`. -/
theorem softThresholdLp_def (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (γ : ℝ) (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    softThresholdLp Omega hBounded γ w =
      (have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
        isFiniteMeasure_restrict_of_isBounded Omega hBounded
      w - projHilbert
        (Set.Icc (Lp.const 2 (volume.restrict (Omega : Set E)) (-γ))
          (Lp.const 2 (volume.restrict (Omega : Set E)) γ)) w) := by rfl

@[simp, grind =]
theorem softThresholdLp_apply (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] (γ : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    softThresholdLp Omega hBounded γ w =
      w - projHilbert
        (Set.Icc (Lp.const 2 (volume.restrict (Omega : Set E)) (-γ))
          (Lp.const 2 (volume.restrict (Omega : Set E)) γ)) w := by rfl

/-- Explicit lattice representation of `softThresholdLp` for $\gamma \ge 0$:
`softThresholdLp Omega hBounded γ w = w - (Lp.const 2 _ (-γ) ⊔ (w ⊓ Lp.const 2 _ γ))`. -/
theorem softThresholdLp_eq_sub_sup_inf {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E))
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] {γ : ℝ} (hγ : 0 ≤ γ)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    softThresholdLp Omega hBounded γ w =
      w - (Lp.const 2 (volume.restrict (Omega : Set E)) (-γ) ⊔
        (w ⊓ Lp.const 2 (volume.restrict (Omega : Set E)) γ)) := by
  have hle : Lp.const 2 (volume.restrict (Omega : Set E)) (-γ) ≤
      Lp.const 2 (volume.restrict (Omega : Set E)) γ := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Omega : Set E)) (-γ),
      Lp.coeFn_const 2 (volume.restrict (Omega : Set E)) γ] with x h1 h2
    rw [h1, h2, Function.const_apply, Function.const_apply]; linarith
  rw [softThresholdLp_apply, projHilbert_Icc_eq_sup_inf hle]

/-- Almost everywhere on `Omega`, for $\gamma \ge 0$, `softThresholdLp Omega hBounded γ w`
evaluates pointwise to $w(x) - \max(-\gamma, \min(w(x), \gamma))$. -/
theorem softThresholdLp_coeFn_ae {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {γ : ℝ} (hγ : 0 ≤ γ)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    (softThresholdLp Omega hBounded γ w : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)]
      fun x ↦ w x - ((-γ) ⊔ (w x ⊓ γ)) := by
  let μ := volume.restrict (Omega : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded Omega hBounded
  rw [softThresholdLp_eq_sub_sup_inf hBounded hγ w]
  set c_lo := Lp.const 2 μ (-γ); set c_hi := Lp.const 2 μ γ
  filter_upwards [Lp.coeFn_sub w (c_lo ⊔ (w ⊓ c_hi)), Lp.coeFn_sup c_lo (w ⊓ c_hi),
    Lp.coeFn_inf w c_hi, Lp.coeFn_const 2 μ (-γ), Lp.coeFn_const 2 μ γ]
    with x hsub hsup hinf hlo hhi
  rw [hsub, Pi.sub_apply, hsup, Pi.sup_apply, hinf, Pi.inf_apply, hlo, hhi,
    Function.const_apply, Function.const_apply]

/-- On a convex-cell mesh of `Omega`, for $\gamma \ge 0$, `p0Submodule` is invariant under
`softThresholdLp Omega hBounded γ`. -/
theorem softThresholdLp_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {γ : ℝ} (hγ : 0 ≤ γ)
    {w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hw_h : w_h ∈ p0Submodule Omega hBounded cells) :
    softThresholdLp Omega hBounded γ w_h ∈ p0Submodule Omega hBounded cells := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := hMesh.isFiniteMeasure_restrict
  rw [softThresholdLp_eq_sub_sup_inf hBounded hγ w_h]
  exact Submodule.sub_mem _ hw_h
    (sup_mem_p0Submodule hMesh (const_mem_p0Submodule hMesh (-γ))
      (inf_mem_p0Submodule hMesh hw_h (const_mem_p0Submodule hMesh γ)))

/-- **Clamped soft-thresholding formula for $\mathrm{prox}_{\psi / \tau}$ on $L^2(\Omega)$**:
for bounded `Omega`, $\beta \ge 0$, $\tau > 0$, $l \le u$ in $L^2(\Omega)$, and any
$w \in L^2(\Omega)$,
$\mathrm{prox}_{\psi / \tau}(w) = \mathrm{proj}_{[l, u]}(w - \mathrm{proj}_{[-\beta/\tau,
\beta/\tau]}(w))$. -/
theorem proxHilbert_erealScaleInv_sparsityBoxReg {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    proxHilbert (erealScaleInv (sparsityBoxReg Omega β l u) τ) w =
      projHilbert (Set.Icc l u) (softThresholdLp Omega hBounded (β / τ) w) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded Omega hBounded
  set ψ := sparsityBoxReg Omega β l u
  have hψ : IsProperClosedConvex ψ := isProperClosedConvex_sparsityBoxReg hBounded hβ hl_le_u
  have hγ : 0 ≤ β / τ := div_nonneg hβ hτ.le
  set s := softThresholdLp Omega hBounded (β / τ) w
  set p := projHilbert (Set.Icc l u) s
  have hp_sup : p = l ⊔ (s ⊓ u) := projHilbert_Icc_eq_sup_inf hl_le_u s
  have hp_mem : p ∈ Set.Icc l u := hp_sup ▸ ⟨le_sup_left, sup_le hl_le_u inf_le_right⟩
  have hp_top : ψ p ≠ ⊤ := by
    rw [← mem_effectiveDom_iff, effectiveDom_sparsityBoxReg]; exact hp_mem
  symm
  rw [eq_proxHilbert_erealScaleInv_iff_mem_subdifferential hψ hτ,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ _) hψ.ne_bot hp_top]
  intro z hz_top
  have hz_mem : z ∈ Set.Icc l u := by
    rwa [← effectiveDom_sparsityBoxReg Omega β l u, mem_effectiveDom_iff]
  rw [toReal_sparsityBoxReg_of_mem hp_mem, toReal_sparsityBoxReg_of_mem hz_mem,
    innerₗ_apply_apply, real_inner_smul_right]
  suffices 0 ≤ l1Penalty Omega β z - l1Penalty Omega β p - τ * ⟪z - p, w - p⟫_ℝ by linarith
  have hinner_eq : ⟪z - p, w - p⟫_ℝ = -∫ x in (Omega : Set E), (p x - w x) * (z x - p x) := by
    rw [show ⟪z - p, w - p⟫_ℝ = -⟪p - w, z - p⟫_ℝ by
        rw [← inner_neg_left, neg_sub, real_inner_comm], neg_inj, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub p w, Lp.coeFn_sub z p] with x hpw hzp
    simp only [hpw, hzp, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  have hint_prod : IntegrableOn (fun x ↦ (p x - w x) * (z x - p x)) (Omega : Set E) volume := by
    refine (L2.integrable_inner (p - w) (z - p)).congr ?_
    filter_upwards [Lp.coeFn_sub p w, Lp.coeFn_sub z p] with x hpw hzp
    simp only [hpw, hzp, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  have hint_z : IntegrableOn (fun x ↦ |z x|) (Omega : Set E) volume :=
    ((Lp.memLp z).integrable one_le_two).abs
  have hint_p : IntegrableOn (fun x ↦ |p x|) (Omega : Set E) volume :=
    ((Lp.memLp p).integrable one_le_two).abs
  have hint_zp : IntegrableOn (fun x ↦ |z x| - |p x|) (Omega : Set E) volume := hint_z.sub hint_p
  have hrew : l1Penalty Omega β z - l1Penalty Omega β p - τ * ⟪z - p, w - p⟫_ℝ =
      τ * ∫ x in (Omega : Set E), ((p x - w x) * (z x - p x) + (β / τ) * (|z x| - |p x|)) := by
    rw [l1Penalty_apply, l1Penalty_apply, hinner_eq,
      integral_add hint_prod (hint_zp.const_mul (β / τ)),
      integral_const_mul, integral_sub hint_z hint_p]
    field_simp [hτ.ne']; ring
  rw [hrew]
  refine mul_nonneg hτ.le (integral_nonneg_of_ae ?_)
  filter_upwards [softThresholdLp_coeFn_ae hBounded hγ w, Lp.coeFn_sup l (s ⊓ u),
    Lp.coeFn_inf s u, (Lp.coeFn_le _ _).mpr hl_le_u, (Lp.coeFn_le _ _).mpr hz_mem.1,
    (Lp.coeFn_le _ _).mpr hz_mem.2] with x hs hsup hinf hlu hzl hzu
  rw [show p x = l x ⊔ ((w x - (-(β / τ) ⊔ (w x ⊓ (β / τ)))) ⊓ u x) by
    rw [hp_sup, hsup, Pi.sup_apply, hinf, Pi.inf_apply, hs]]
  exact clamped_softThreshold_subgradient_nonneg hγ hlu hzl hzu

/-- Lattice form of `proxHilbert_erealScaleInv_sparsityBoxReg`:
$\mathrm{prox}_{\psi / \tau}(w) = l \sqcup (\mathrm{soft}_{\beta/\tau}(w) \sqcap u)$. -/
theorem proxHilbert_erealScaleInv_sparsityBoxReg_eq_sup_inf {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    {l u : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl_le_u : l ≤ u)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    proxHilbert (erealScaleInv (sparsityBoxReg Omega β l u) τ) w =
      l ⊔ (softThresholdLp Omega hBounded (β / τ) w ⊓ u) := by
  rw [proxHilbert_erealScaleInv_sparsityBoxReg hBounded hβ hτ hl_le_u w,
    projHilbert_Icc_eq_sup_inf hl_le_u]

/-- **Clamped soft-thresholding formula for $\mathrm{prox}_{\psi_h / \tau}$ on `p0Submodule`**:
on a convex-cell mesh of `Omega`, for $\beta \ge 0$, $\tau > 0$, $l_h, u_h \in U_h$ with
$l_h \le u_h$, and $w_h \in U_h$,
$\mathrm{prox}_{\psi_h / \tau}(w_h) = \mathrm{proj}_{U_h \cap [l_h, u_h]}(w_h -
\mathrm{proj}_{[-\beta/\tau, \beta/\tau]}(w_h))$ in $L^2(\Omega)$. -/
theorem coe_proxHilbert_erealScaleInv_discSparsityBoxReg {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    {l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hl_h_mem : l_h ∈ p0Submodule Omega hBounded cells)
    (hu_h_mem : u_h ∈ p0Submodule Omega hBounded cells)
    (hl_h_le : l_h ≤ u_h) (w_h : p0Submodule Omega hBounded cells) :
    ((proxHilbert (erealScaleInv (discSparsityBoxReg Omega hBounded cells β l_h u_h) τ) w_h :
        p0Submodule Omega hBounded cells) : Lp ℝ 2 (volume.restrict (Omega : Set E))) =
      projHilbert
        ((p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
          Set.Icc l_h u_h)
        (softThresholdLp Omega hBounded (β / τ)
          (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))) := by
  set ψ := sparsityBoxReg Omega β l_h u_h
  set ψ_h := discSparsityBoxReg Omega hBounded cells β l_h u_h
  have hψ : IsProperClosedConvex ψ := isProperClosedConvex_sparsityBoxReg hBounded hβ hl_h_le
  have hψ_h : IsProperClosedConvex ψ_h :=
    isProperClosedConvex_discSparsityBoxReg hBounded cells hβ hl_h_mem hl_h_le
  set s := softThresholdLp Omega hBounded (β / τ) (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
  have hs_mem : s ∈ p0Submodule Omega hBounded cells :=
    softThresholdLp_mem_p0Submodule hMesh (div_nonneg hβ hτ.le) w_h.2
  set p_lp := proxHilbert (erealScaleInv ψ τ) (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
  have hp_eq : p_lp = l_h ⊔ (s ⊓ u_h) :=
    proxHilbert_erealScaleInv_sparsityBoxReg_eq_sup_inf hBounded hβ hτ hl_h_le _
  have hp_mem : p_lp ∈ p0Submodule Omega hBounded cells :=
    hp_eq ▸ sup_mem_p0Submodule hMesh hl_h_mem (inf_mem_p0Submodule hMesh hs_mem hu_h_mem)
  let p_h : p0Submodule Omega hBounded cells := ⟨p_lp, hp_mem⟩
  have hsub_cont := smul_sub_proxHilbert_erealScaleInv_mem_subdifferential hψ hτ
    (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
  rw [TauCeti.mem_subdifferential_iff] at hsub_cont
  have hsub_disc : τ • (w_h - p_h) ∈
      TauCeti.subdifferential (innerₗ (p0Submodule Omega hBounded cells)) ψ_h p_h := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨discSparsityBoxReg_ne_bot _ _ _ _ _ _ _, ?_, fun z_h ↦ ?_⟩
    · dsimp only [ψ_h]; rw [discSparsityBoxReg_eq_sparsityBoxReg]; exact hsub_cont.2.1
    · dsimp only [ψ_h]
      rw [discSparsityBoxReg_eq_sparsityBoxReg, discSparsityBoxReg_eq_sparsityBoxReg,
        innerₗ_apply_apply, Submodule.coe_inner, AddSubgroupClass.coe_sub, Submodule.coe_smul,
        AddSubgroupClass.coe_sub]
      simpa only [innerₗ_apply_apply] using
        hsub_cont.2.2 (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))
  have hp_prox : p_h = proxHilbert (erealScaleInv ψ_h τ) w_h :=
    (eq_proxHilbert_erealScaleInv_iff_mem_subdifferential hψ_h hτ).mpr hsub_disc
  rw [← hp_prox, projHilbert_p0Submodule_inter_Icc_eq_sup_inf hMesh hl_h_mem hu_h_mem hl_h_le
    hs_mem]
  exact hp_eq

/-- Lattice form of `coe_proxHilbert_erealScaleInv_discSparsityBoxReg`:
$\mathrm{prox}_{\psi_h / \tau}(w_h) = l_h \sqcup (\mathrm{soft}_{\beta/\tau}(w_h) \sqcap u_h)$ in
$L^2(\Omega)$. -/
theorem coe_proxHilbert_erealScaleInv_discSparsityBoxReg_eq_sup_inf {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    {l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hl_h_mem : l_h ∈ p0Submodule Omega hBounded cells)
    (hu_h_mem : u_h ∈ p0Submodule Omega hBounded cells)
    (hl_h_le : l_h ≤ u_h) (w_h : p0Submodule Omega hBounded cells) :
    ((proxHilbert (erealScaleInv (discSparsityBoxReg Omega hBounded cells β l_h u_h) τ) w_h :
        p0Submodule Omega hBounded cells) : Lp ℝ 2 (volume.restrict (Omega : Set E))) =
      l_h ⊔
        (softThresholdLp Omega hBounded (β / τ)
            (w_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ⊓ u_h) := by
  rw [coe_proxHilbert_erealScaleInv_discSparsityBoxReg hBounded hMesh hβ hτ hl_h_mem hu_h_mem
    hl_h_le w_h,
    projHilbert_p0Submodule_inter_Icc_eq_sup_inf hMesh hl_h_mem hu_h_mem hl_h_le
      (softThresholdLp_mem_p0Submodule hMesh (div_nonneg hβ hτ.le) w_h.2)]

end LatticeProjectionsAndSoftThresholding

/-! ### 4. $L^2(\Omega)$ Clamp Stability and $O(h)$ Projection and Proximal Error Bounds -/

section DiscretizationErrorBounds

private lemma clamp_sub_sq_le_add_sq (a b a' b' x : ℝ) :
    ((a ⊔ (x ⊓ b)) - (a' ⊔ (x ⊓ b'))) ^ 2 ≤ (a - a') ^ 2 + (b - b') ^ 2 := by
  let M : ℝ := |a - a'| ⊔ |b - b'|
  have haM : |a - a'| ≤ M := le_sup_left
  have hbM : |b - b'| ≤ M := le_sup_right
  have hmin1 : x ⊓ b ≤ (x ⊓ b') + M := by
    rcases le_total x b' with hxb' | hb'x
    · rw [inf_eq_left.mpr hxb']; exact inf_le_left.trans (by linarith [abs_nonneg (a - a')])
    · rw [inf_eq_right.mpr hb'x]; exact inf_le_right.trans (by linarith [le_abs_self (b - b')])
  have hmin2 : x ⊓ b' ≤ (x ⊓ b) + M := by
    rcases le_total x b with hxb | hbx
    · rw [inf_eq_left.mpr hxb]; exact inf_le_left.trans (by linarith [abs_nonneg (a - a')])
    · rw [inf_eq_right.mpr hbx]; exact inf_le_right.trans (by linarith [neg_le_abs (b - b')])
  have hmax1 : a ⊔ (x ⊓ b) ≤ (a' ⊔ (x ⊓ b')) + M :=
    sup_le (by linarith [le_abs_self (a - a'), le_max_left a' (x ⊓ b')])
      (by linarith [le_max_right a' (x ⊓ b')])
  have hmax2 : a' ⊔ (x ⊓ b') ≤ (a ⊔ (x ⊓ b)) + M :=
    sup_le (by linarith [neg_le_abs (a - a'), le_max_left a (x ⊓ b)])
      (by linarith [le_max_right a (x ⊓ b)])
  have habs_le : |(a ⊔ (x ⊓ b)) - (a' ⊔ (x ⊓ b'))| ≤ M :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsq_M : ((a ⊔ (x ⊓ b)) - (a' ⊔ (x ⊓ b'))) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  refine hsq_M.trans ?_
  rcases le_total |a - a'| |b - b'| with hle | hle
  · rw [show M = |b - b'| from sup_eq_right.mpr hle, sq_abs]; linarith [sq_nonneg (a - a')]
  · rw [show M = |a - a'| from sup_eq_left.mpr hle, sq_abs]; linarith [sq_nonneg (b - b')]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Squared $L^2(\Omega)$ stability of pointwise clamping with respect to box bounds**: for any
$l, u, l_h, u_h, w \in L^2(\Omega)$,
$\|(l \sqcup (w \sqcap u)) - (l_h \sqcup (w \sqcap u_h))\|_{L^2(\Omega)}^2 \le
\|l - l_h\|_{L^2(\Omega)}^2 + \|u - u_h\|_{L^2(\Omega)}^2$. -/
theorem norm_sup_inf_sub_sq_le {Omega : Opens E}
    (l u l_h u_h w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ‖(l ⊔ (w ⊓ u)) - (l_h ⊔ (w ⊓ u_h))‖ ^ 2 ≤ ‖l - l_h‖ ^ 2 + ‖u - u_h‖ ^ 2 := by
  let μ := volume.restrict (Omega : Set E)
  set d := (l ⊔ (w ⊓ u)) - (l_h ⊔ (w ⊓ u_h))
  rw [← Lp.integral_norm_sq_eq_norm_sq d, ← Lp.integral_norm_sq_eq_norm_sq (l - l_h),
    ← Lp.integral_norm_sq_eq_norm_sq (u - u_h)]
  have hint_d : Integrable (fun x ↦ ‖d x‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp d).integrable_sq
  have hint_l : Integrable (fun x ↦ ‖(l - l_h) x‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (l - l_h)).integrable_sq
  have hint_u : Integrable (fun x ↦ ‖(u - u_h) x‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (u - u_h)).integrable_sq
  rw [← integral_add hint_l hint_u]
  refine integral_mono_ae hint_d (hint_l.add hint_u) ?_
  filter_upwards [Lp.coeFn_sub (l ⊔ (w ⊓ u)) (l_h ⊔ (w ⊓ u_h)), Lp.coeFn_sup l (w ⊓ u),
    Lp.coeFn_inf w u, Lp.coeFn_sup l_h (w ⊓ u_h), Lp.coeFn_inf w u_h, Lp.coeFn_sub l l_h,
    Lp.coeFn_sub u u_h] with x hd hsup1 hinf1 hsup2 hinf2 hll huu
  simp only [d, hd, hsup1, hinf1, hsup2, hinf2, hll, huu, Pi.sub_apply, Pi.sup_apply,
    Pi.inf_apply, Real.norm_eq_abs, sq_abs]
  exact clamp_sub_sq_le_add_sq (l x) (u x) (l_h x) (u_h x) (w x)

/-- **$L^2(\Omega)$ stability of pointwise clamping with respect to box bounds**: for any
$l, u, l_h, u_h, w \in L^2(\Omega)$,
$\|(l \sqcup (w \sqcap u)) - (l_h \sqcup (w \sqcap u_h))\|_{L^2(\Omega)} \le
\|l - l_h\|_{L^2(\Omega)} + \|u - u_h\|_{L^2(\Omega)}$. -/
theorem norm_sup_inf_sub_le {Omega : Opens E}
    (l u l_h u_h w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ‖(l ⊔ (w ⊓ u)) - (l_h ⊔ (w ⊓ u_h))‖ ≤ ‖l - l_h‖ + ‖u - u_h‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  exact (norm_sup_inf_sub_sq_le l u l_h u_h w).trans
    (by nlinarith [norm_nonneg (l - l_h), norm_nonneg (u - u_h)])

/-- Squared $L^2(\Omega)$ stability of box projections `projHilbert (Set.Icc _ _)` with respect to
the lower and upper bounds. -/
theorem norm_projHilbert_Icc_sub_sq_le {Omega : Opens E}
    {l u l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl : l ≤ u) (hl_h : l_h ≤ u_h)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ‖projHilbert (Set.Icc l u) w - projHilbert (Set.Icc l_h u_h) w‖ ^ 2 ≤
      ‖l - l_h‖ ^ 2 + ‖u - u_h‖ ^ 2 := by
  rw [projHilbert_Icc_eq_sup_inf hl w, projHilbert_Icc_eq_sup_inf hl_h w]
  exact norm_sup_inf_sub_sq_le l u l_h u_h w

/-- $L^2(\Omega)$ stability of box projections `projHilbert (Set.Icc _ _)` with respect to the
lower and upper bounds. -/
theorem norm_projHilbert_Icc_sub_le {Omega : Opens E}
    {l u l_h u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hl : l ≤ u) (hl_h : l_h ≤ u_h)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ‖projHilbert (Set.Icc l u) w - projHilbert (Set.Icc l_h u_h) w‖ ≤
      ‖l - l_h‖ + ‖u - u_h‖ := by
  rw [projHilbert_Icc_eq_sup_inf hl w, projHilbert_Icc_eq_sup_inf hl_h w]
  exact norm_sup_inf_sub_le l u l_h u_h w

/-- **$O(h)$ $L^2(\Omega)$ error bound for discretized box projections on `p0Submodule`**:
under a convex-cell mesh of `Omega` and `HasP0PoincareBound Omega hBounded cells h c_Pi`, for
$l_{H^1}, u_{H^1} \in H^1(\Omega)$ with $l \le u$ and $l_h = \Pi_h l$, $u_h = \Pi_h u$, every
$v_h \in U_h$ satisfies
$\|\mathrm{proj}_{[l, u]}(v_h) - \mathrm{proj}_{U_h \cap [l_h, u_h]}(v_h)\|_{L^2(\Omega)} \le
c_\Pi h (\|\nabla l_{H^1}\|_{L^2(\Omega)} + \|\nabla u_{H^1}\|_{L^2(\Omega)})$. -/
theorem norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ c_Pi : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    {l_H1 u_H1 : TauCeti.W1p volume Omega 2}
    (hl_le_u : TauCeti.W1p.value l_H1 ≤ TauCeti.W1p.value u_H1)
    (v_h : p0Submodule Omega hBounded cells) :
    ‖projHilbert (Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) -
      projHilbert
        ((p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
          Set.Icc ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value l_H1))
            ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value u_H1)))
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))‖ ≤
      c_Pi * h * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) := by
  set l := TauCeti.W1p.value l_H1; set u := TauCeti.W1p.value u_H1
  set l_h := (p0Submodule Omega hBounded cells).starProjection l
  set u_h := (p0Submodule Omega hBounded cells).starProjection u
  rw [projHilbert_Icc_eq_sup_inf hl_le_u _,
    projHilbert_p0Submodule_inter_Icc_eq_sup_inf hMesh (Submodule.starProjection_apply_mem _ l)
      (Submodule.starProjection_apply_mem _ u) (starProjection_p0Submodule_mono hMesh hl_le_u)
      v_h.2]
  linarith [norm_sup_inf_sub_le l u l_h u_h (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))),
    hP.norm_sub_starProjection_le l_H1, hP.norm_sub_starProjection_le u_H1]

/-- Subtype-projection form of `norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le`. -/
theorem norm_projHilbert_Icc_sub_coe_projHilbert_p0Submodule_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ c_Pi : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    {l_H1 u_H1 : TauCeti.W1p volume Omega 2}
    (hl_le_u : TauCeti.W1p.value l_H1 ≤ TauCeti.W1p.value u_H1)
    (v_h : p0Submodule Omega hBounded cells) :
    ‖projHilbert (Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) -
      ((projHilbert
        {z_h : p0Submodule Omega hBounded cells |
          (z_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) ∈
            Set.Icc ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value l_H1))
              ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value u_H1))}
        v_h : p0Submodule Omega hBounded cells) :
        Lp ℝ 2 (volume.restrict (Omega : Set E)))‖ ≤
      c_Pi * h * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) := by
  rw [coe_projHilbert_p0Submodule_Icc_eq_projHilbert hMesh
    (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
    (starProjection_p0Submodule_mono hMesh hl_le_u) v_h]
  exact norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le hMesh hP hl_le_u v_h

/-- **$O(h)$ $L^2(\Omega)$ error bound for projection onto the projected box image
$\Pi_h([l, u])$**: under a convex-cell mesh of `Omega` and `HasP0PoincareBound`, for
$l_{H^1}, u_{H^1} \in H^1(\Omega)$ with $l \le u$, every $v_h \in U_h$ satisfies
$\|\mathrm{proj}_{[l, u]}(v_h) - \mathrm{proj}_{\Pi_h([l, u])}(v_h)\|_{L^2(\Omega)} \le
c_\Pi h (\|\nabla l_{H^1}\|_{L^2(\Omega)} + \|\nabla u_{H^1}\|_{L^2(\Omega)})$. -/
theorem norm_projHilbert_Icc_sub_projHilbert_image_starProjection_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ c_Pi : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    {l_H1 u_H1 : TauCeti.W1p volume Omega 2}
    (hl_le_u : TauCeti.W1p.value l_H1 ≤ TauCeti.W1p.value u_H1)
    (v_h : p0Submodule Omega hBounded cells) :
    ‖projHilbert (Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) -
      projHilbert
        ((p0Submodule Omega hBounded cells).starProjection ''
          Set.Icc (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1))
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E)))‖ ≤
      c_Pi * h * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) := by
  rw [image_starProjection_p0Submodule_Icc hMesh hl_le_u]
  exact norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le hMesh hP hl_le_u v_h

/-- **$O(h)$ $L^2(\Omega)$ error bound for discretized sparsity-box proximity operators on
`p0Submodule`**: under a convex-cell mesh of `Omega` and
`HasP0PoincareBound Omega hBounded cells h c_Pi`, for $\beta \ge 0$, $\tau > 0$, and
$l_{H^1}, u_{H^1} \in H^1(\Omega)$ with $l \le u$ and $l_h = \Pi_h l$, $u_h = \Pi_h u$, every
$v_h \in U_h$ satisfies
$\|\mathrm{prox}_{\psi / \tau}(v_h) - \mathrm{prox}_{\psi_h / \tau}(v_h)\|_{L^2(\Omega)} \le
c_\Pi h (\|\nabla l_{H^1}\|_{L^2(\Omega)} + \|\nabla u_{H^1}\|_{L^2(\Omega)})$. -/
theorem norm_proxHilbert_sparsityBoxReg_sub_discSparsityBoxReg_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ c_Pi : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    {l_H1 u_H1 : TauCeti.W1p volume Omega 2}
    (hl_le_u : TauCeti.W1p.value l_H1 ≤ TauCeti.W1p.value u_H1)
    {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    (v_h : p0Submodule Omega hBounded cells) :
    ‖proxHilbert
        (erealScaleInv
          (sparsityBoxReg Omega β (TauCeti.W1p.value l_H1) (TauCeti.W1p.value u_H1)) τ)
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))) -
      ((proxHilbert
        (erealScaleInv
          (discSparsityBoxReg Omega hBounded cells β
            ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value l_H1))
            ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value u_H1))) τ)
        v_h : p0Submodule Omega hBounded cells) :
        Lp ℝ 2 (volume.restrict (Omega : Set E)))‖ ≤
      c_Pi * h * (‖TauCeti.W1p.gradient l_H1‖ + ‖TauCeti.W1p.gradient u_H1‖) := by
  let s_h : p0Submodule Omega hBounded cells :=
    ⟨softThresholdLp Omega hBounded (β / τ)
        (v_h : Lp ℝ 2 (volume.restrict (Omega : Set E))),
      softThresholdLp_mem_p0Submodule hMesh (div_nonneg hβ hτ.le) v_h.2⟩
  rw [proxHilbert_erealScaleInv_sparsityBoxReg hBounded hβ hτ hl_le_u _,
    coe_proxHilbert_erealScaleInv_discSparsityBoxReg hBounded hMesh hβ hτ
      (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
      (starProjection_p0Submodule_mono hMesh hl_le_u) v_h]
  exact norm_projHilbert_Icc_sub_projHilbert_p0Submodule_le hMesh hP hl_le_u s_h

end DiscretizationErrorBounds

end Papers.arxiv_2402_15948

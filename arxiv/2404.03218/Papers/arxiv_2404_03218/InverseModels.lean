/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Qin Huang, "An adaptive heavy
   ball method for ill-posed inverse problems", arXiv:2404.03218,
   https://arxiv.org/abs/2404.03218. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2404_03218.Algorithms
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Concrete Inverse Problem Models and Regularization Functionals

Instantiations and joint non-vacuity / parameter-feasibility verifications for the standing
assumptions (`IsRegPotential`, `InverseProblemAssumptions`) and step-size/discrepancy parameter
conditions across the model problems of Section 4 in `arXiv:2404.03218`:

1. **Example 4.1 (Section 4, L1222–1365)**: the linear Fredholm integral
   operator $(F x)(s) = \int_0^1 \kappa(s, t) x(t)\,dt$ on $L^2[0, 1]$ with continuous Green's
   kernel $\kappa(s, t) = 40 \min(s, t)(1 - \max(s, t))$, quadratic regularizer
   $\mathcal{R}(x) = \frac{1}{2}\|x\|_{L^2[0,1]}^2$, sought solution
   $x^\dagger(t) = 4t(1 - t) + \sin(2\pi t)$, and parameter choice $\tau = 1.01$,
   $\mu_0 = 0.99(2 - 2/\tau)$, $\mu_1 = 1$.
2. **Strictly nonlinear infinite-dimensional operator on $\ell^2(\mathbb{N})$**: a concrete
   nonlinear operator $F(x) = (x - \langle x, e_1 \rangle e_1) + \frac{1}{16}\langle x, e_0
   \rangle^2 e_0$ on $\ell^2(\mathbb{N})$ satisfying `WeaklyClosedOn` everywhere,
   `TangentialConeOn` on $B_{2\rho}(0)$ with $\eta = 1/4$, $L_{\max} = 2$, nontrivial
   $\ker(L(x^\dagger)) = \mathrm{span}\{e_1\} \subseteq \ker(L(x))$ for all $x \in B_{2\rho}(0)$,
   `InverseProblemAssumptions`, and joint parameter feasibility $0 < 1 - (1 + \eta)/\tau - \eta -
   \mu_0/(4\sigma)$ and $0 < \beta < 1$.
3. **Example 4.2 (Section 4, L1413–1447)**: the discrete isotropic total variation plus
   Frobenius-norm regularizer $\mathcal{R}(x) = \frac{1}{2\kappa}\|x\|_F^2 + |x|_{TV}$ on
   $\mathbb{R}^{I \times J}$ with periodic forward differences $(\nabla_1 x, \nabla_2 x)$ and
   parameters $\tau = 1.05$, $\mu_0 = 0.99(2 - 2/\tau)/\kappa$, $\mu_1 = 100$.
4. **Example 4.3 (Section 4, L1550–1560)**: the continuous isotropic total
   variation plus $L^2(\Omega)$ regularizer $\mathcal{R}(c) = \frac{1}{2\kappa}\|c\|_{L^2(\Omega)}^2
   + |c|_{TV}$ on $L^2(\Omega)$ for any bounded open domain $\Omega \subset E$ with $\kappa > 0$.

## Main declarations

- Example 4.1: `unitIntervalMeasure`, `example1Kernel`, `example1Op`, `example1xDag`,
  `example1ExactY`, `example1_inverseProblemAssumptions`, `example1_joint_feasible`.
- Strictly nonlinear $\ell^2(\mathbb{N})$ model: `seqE0`, `seqE1`, `nonlinProjA`, `nonlinOp`,
  `nonlinDeriv`, `nonlinExactY`, `nonlin_inverseProblemAssumptions`, `nonlin_joint_feasible`.
- Example 4.2: `discreteGrad1`, `discreteGrad2`, `discreteTV`, `example2Reg`,
  `isRegPotential_example2Reg`, `example2_param_feasible`.
- Example 4.3: `example3Reg`, `isRegPotential_example3Reg`, `example3_param_feasible`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - Step-size/discrepancy parameter condition: `example1_joint_feasible`,
    `nonlin_joint_feasible`, `example2_param_feasible`, `example3_param_feasible`.
  - Example 4.1 (Section 4, L1222–1365): `example1Kernel`, `example1Op`,
    `example1xDag`, `example1_inverseProblemAssumptions`, `example1_joint_feasible`.
  - Example 4.2 (Section 4, L1413–1447): `discreteGrad1`, `discreteGrad2`, `discreteTV`,
    `example2Reg`, `isRegPotential_example2Reg`, `example2_param_feasible`.
  - Example 4.3 (Section 4, L1550–1560): `example3Reg`,
    `isRegPotential_example3Reg`, `example3_param_feasible`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2404_03218

/-! ### General quadratic-plus-convex regularizer helpers -/

section RegularizerHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma isRegPotential_half_norm_sq_add_real {κ : ℝ} (hκ : 0 < κ)
    {G : X → ℝ} (hG_cont : Continuous G) (hG_conv : ConvexOn ℝ Set.univ G) :
    IsRegPotential (fun x : X ↦ (((1 / (2 * κ)) * ‖x‖ ^ 2 + G x : ℝ) : EReal))
      (1 / (2 * κ)) := by
  refine ⟨by positivity, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous, ?_⟩
  rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
  have heq : (fun x : X ↦ (1 / (2 * κ)) * ‖x‖ ^ 2 + G x -
      ((2 * (1 / (2 * κ))) / 2) * ‖x‖ ^ 2) = G := by
    ext x
    ring
  rw [heq]
  exact hG_conv

private lemma isRegPotential_half_norm_sq :
    IsRegPotential (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) (1 / 2) := by
  have h := isRegPotential_half_norm_sq_add_real (X := X) (κ := 1) zero_lt_one
    continuous_const (convexOn_const 0 convex_univ)
  simpa using h

private lemma zero_mem_subdiff_half_norm_sq :
    (0 : X) ∈ subdiff (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) 0 := by
  rw [mem_subdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  intro x'
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, map_zero, add_zero]
  positivity

private lemma bregmanDist_half_norm_sq_zero (x : X) :
    bregmanDist (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) 0 x 0 =
      (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  simp

private lemma isRegPotential_half_norm_sq_add_ereal {κ : ℝ} (hκ : 0 < κ)
    {g : X → EReal} (hg_bot : ∀ x, g x ≠ ⊥) (hg0 : g 0 ≠ ⊤)
    (hg_lsc : LowerSemicontinuous g)
    (hg_conv : ∀ ⦃xbar x : X⦄, g xbar ≠ ⊤ → g x ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      g (t • xbar + (1 - t) • x) ≤
        ((t * (g xbar).toReal + (1 - t) * (g x).toReal : ℝ) : EReal)) :
    IsRegPotential (fun x : X ↦ (((1 / (2 * κ)) * ‖x‖ ^ 2 : ℝ) : EReal) + g x)
      (1 / (2 * κ)) := by
  set R : X → EReal := fun x ↦ (((1 / (2 * κ)) * ‖x‖ ^ 2 : ℝ) : EReal) + g x
  have hprop : VariationalAnalysis.IsProperPotential R := by
    refine ⟨fun x ↦ ?_, ⟨0, EReal.add_ne_top (EReal.coe_ne_top _) hg0⟩⟩
    dsimp only [R]
    rw [ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨EReal.coe_ne_bot _, hg_bot x⟩
  have hlsc : LowerSemicontinuous R := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    rcases eq_bot_or_bot_lt c with rfl | hbot_lt
    · have hemp : R ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x
        simp [hprop.ne_bot x]
      rw [hemp]
      exact isClosed_empty
    · rcases eq_top_or_lt_top c with rfl | hlt_top
      · simp
      · lift c to ℝ using ⟨hlt_top.ne, hbot_lt.ne'⟩
        have hpre : R ⁻¹' Set.Iic (c : EReal) =
            (fun x : X ↦ (x, ((c - (1 / (2 * κ)) * ‖x‖ ^ 2 : ℝ) : EReal))) ⁻¹'
              {p : X × EReal | g p.1 ≤ p.2} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, R]
          induction hgx : g x with
          | bot => exact absurd hgx (hg_bot x)
          | top =>
            rw [EReal.coe_add_top]
            exact iff_of_false (not_le_of_gt (EReal.coe_lt_top _))
              (not_le_of_gt (EReal.coe_lt_top _))
          | coe r =>
            rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
            constructor <;> intro h <;> linarith
        rw [hpre]
        exact hg_lsc.isClosed_epigraph.preimage
          (continuous_id.prodMk (continuous_coe_real_ereal.comp
            (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2)))))
  rw [isRegPotential_iff_comb]
  refine ⟨by positivity, hprop, hlsc, ?_⟩
  intro xbar x hxbar hx t ht0 ht1
  have hgxbar : g xbar ≠ ⊤ := fun ht ↦ hxbar (by dsimp only [R]; rw [ht, EReal.coe_add_top])
  have hgx : g x ≠ ⊤ := fun ht ↦ hx (by dsimp only [R]; rw [ht, EReal.coe_add_top])
  have hq_sc := ((VariationalAnalysis.isStronglyConvexWith_iff_forall_comb
    (fun _ ↦ EReal.coe_ne_bot _)).mp
    (VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := X) (1 / κ)))
    (x := xbar) (y := x)
    (EReal.coe_ne_top _) (EReal.coe_ne_top _) ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simp only [EReal.toReal_coe] at hq_sc
  have hcoeff1 : (1 / κ) / 2 = 1 / (2 * κ) := by ring
  rw [hcoeff1] at hq_sc
  have hcoeff2 : t * (1 - t) * (1 / (2 * κ)) * ‖xbar - x‖ ^ 2 =
      1 / (2 * κ) * t * (1 - t) * ‖xbar - x‖ ^ 2 := by ring
  rw [hcoeff2] at hq_sc
  have hg_c := hg_conv hgxbar hgx ht0 ht1
  have hRxbar : (R xbar).toReal = (1 / (2 * κ)) * ‖xbar‖ ^ 2 + (g xbar).toReal := by
    dsimp only [R]
    conv_lhs => rw [← EReal.coe_toReal hgxbar (hg_bot xbar), ← EReal.coe_add, EReal.toReal_coe]
  have hRx : (R x).toReal = (1 / (2 * κ)) * ‖x‖ ^ 2 + (g x).toReal := by
    dsimp only [R]
    conv_lhs => rw [← EReal.coe_toReal hgx (hg_bot x), ← EReal.coe_add, EReal.toReal_coe]
  have hrhs : ((t * (R xbar).toReal + (1 - t) * (R x).toReal : ℝ) : EReal) =
      ((t * ((1 / (2 * κ)) * ‖xbar‖ ^ 2) + (1 - t) * ((1 / (2 * κ)) * ‖x‖ ^ 2) : ℝ) : EReal) +
        ((t * (g xbar).toReal + (1 - t) * (g x).toReal : ℝ) : EReal) := by
    rw [hRxbar, hRx, ← EReal.coe_add]
    congr 1
    ring
  rw [hrhs]
  dsimp only [R]
  calc (((1 / (2 * κ)) * ‖t • xbar + (1 - t) • x‖ ^ 2 : ℝ) : EReal) +
          g (t • xbar + (1 - t) • x) +
          (((1 / (2 * κ)) * t * (1 - t) * ‖xbar - x‖ ^ 2 : ℝ) : EReal)
      = ((((1 / (2 * κ)) * ‖t • xbar + (1 - t) • x‖ ^ 2 : ℝ) : EReal) +
          (((1 / (2 * κ)) * t * (1 - t) * ‖xbar - x‖ ^ 2 : ℝ) : EReal)) +
          g (t • xbar + (1 - t) • x) := by
        ac_rfl
    _ ≤ ((t * ((1 / (2 * κ)) * ‖xbar‖ ^ 2) +
            (1 - t) * ((1 / (2 * κ)) * ‖x‖ ^ 2) : ℝ) : EReal) +
          ((t * (g xbar).toReal + (1 - t) * (g x).toReal : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        exact add_le_add hq_sc hg_c

end RegularizerHelpers

/-! ### Example 4.1: Fredholm integral equation of the first kind on $L^2[0, 1]$ -/

section Example1

/-- Lebesgue measure restricted to the unit interval $[0, 1]$. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : SFinite unitIntervalMeasure := by
  unfold unitIntervalMeasure
  infer_instance

/-- Green's kernel $\kappa(s, t) = 40 s(1 - t)$ for $s \le t$ and $40 t(1 - s)$ for $t < s$
in Example 4.1 (Section 4, L1313–1318). -/
@[expose] noncomputable def example1Kernel (s t : ℝ) : ℝ :=
  if s ≤ t then 40 * s * (1 - t) else 40 * t * (1 - s)

/-- Unfolding of `example1Kernel`. -/
theorem example1Kernel_def (s t : ℝ) :
    example1Kernel s t = if s ≤ t then 40 * s * (1 - t) else 40 * t * (1 - s) := rfl

/-- Symmetric `min`/`max` representation $\kappa(s, t) = 40 \min(s, t)(1 - \max(s, t))$. -/
theorem example1Kernel_eq_min_max (s t : ℝ) :
    example1Kernel s t = 40 * min s t * (1 - max s t) := by
  rw [example1Kernel_def]
  split_ifs with hst
  · rw [min_eq_left hst, max_eq_right hst]
  · have hts : t ≤ s := le_of_not_ge hst
    rw [min_eq_right hts, max_eq_left hts]

/-- Global continuity of `example1Kernel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_example1Kernel : Continuous (Function.uncurry example1Kernel) := by
  have heq : Function.uncurry example1Kernel =
      fun p : ℝ × ℝ ↦ 40 * min p.1 p.2 * (1 - max p.1 p.2) := by
    ext ⟨s, t⟩
    exact example1Kernel_eq_min_max s t
  rw [heq]
  fun_prop

/-- Uniform bound $|\kappa(s, t)| \le 40$ on $[0, 1] \times [0, 1]$. -/
theorem abs_example1Kernel_le {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |example1Kernel s t| ≤ 40 := by
  rw [example1Kernel_eq_min_max]
  have hmin0 : 0 ≤ min s t := le_min hs.1 ht.1
  have hmin1 : min s t ≤ 1 := (min_le_left s t).trans hs.2
  have hmax0 : 0 ≤ max s t := le_max_of_le_left hs.1
  have hmax1 : max s t ≤ 1 := max_le hs.2 ht.2
  have hnonneg : 0 ≤ 40 * min s t * (1 - max s t) := by nlinarith
  rw [abs_of_nonneg hnonneg]
  nlinarith

private noncomputable def example1OpKernel (s t : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (example1Kernel s t)

private lemma norm_example1OpKernel_enorm_le {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖example1OpKernel s t‖ₑ ≤ (40 : ℝ≥0) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  dsimp only [example1OpKernel]
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖(1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖example1Kernel s t‖ ≤ 40 := by
    simpa [Real.norm_eq_abs] using abs_example1Kernel_le hs ht
  calc ‖(1 : ℝ →L[ℝ] ℝ)‖ * ‖example1Kernel s t‖ ≤ 1 * 40 := by gcongr
    _ = 40 := one_mul 40

private lemma aestronglyMeasurable_example1OpKernel :
    AEStronglyMeasurable (Function.uncurry example1OpKernel)
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
  have hcont : Continuous (Function.uncurry example1OpKernel) := by
    have heq : Function.uncurry example1OpKernel =
        fun p : ℝ × ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Function.uncurry example1Kernel p) := rfl
    rw [heq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      continuous_example1Kernel
  exact hcont.aestronglyMeasurable

private lemma row_bound_example1OpKernel :
    ∀ᵐ s ∂unitIntervalMeasure, ∫⁻ t, ‖example1OpKernel s t‖ₑ ∂unitIntervalMeasure ≤ (40 : ℝ≥0) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ∫⁻ t, ‖example1OpKernel s t‖ₑ ∂unitIntervalMeasure
      ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ((40 : ℝ≥0) : ℝ≥0∞) ∂volume :=
        setLIntegral_mono' measurableSet_Icc fun t ht ↦ norm_example1OpKernel_enorm_le hs ht
    _ = ((40 : ℝ≥0) : ℝ≥0∞) * volume (Set.Icc (0 : ℝ) 1) := setLIntegral_const _ _
    _ = (40 : ℝ≥0) := by simp [Real.volume_Icc]

private lemma col_bound_example1OpKernel :
    ∀ᵐ t ∂unitIntervalMeasure, ∫⁻ s, ‖example1OpKernel s t‖ₑ ∂unitIntervalMeasure ≤ (40 : ℝ≥0) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc ∫⁻ s, ‖example1OpKernel s t‖ₑ ∂unitIntervalMeasure
      ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ((40 : ℝ≥0) : ℝ≥0∞) ∂volume :=
        setLIntegral_mono' measurableSet_Icc fun s hs ↦ norm_example1OpKernel_enorm_le hs ht
    _ = ((40 : ℝ≥0) : ℝ≥0∞) * volume (Set.Icc (0 : ℝ) 1) := setLIntegral_const _ _
    _ = (40 : ℝ≥0) := by simp [Real.volume_Icc]

/-- Bounded linear Fredholm integral operator $F : L^2[0, 1] \to L^2[0, 1]$ from Example 4.1. -/
noncomputable def example1Op : Lp ℝ 2 unitIntervalMeasure →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  TauCeti.integralOperatorLp example1OpKernel 2 aestronglyMeasurable_example1OpKernel
    row_bound_example1OpKernel col_bound_example1OpKernel

/-- Operator norm bound $\|F\|_{L^2[0,1] \to L^2[0,1]} \le 40$ via Schur's test. -/
theorem norm_example1Op_le : ‖example1Op‖ ≤ 40 :=
  (TauCeti.norm_integralOperatorLp_le_max
    (K := example1OpKernel) (p := 2) (hK := aestronglyMeasurable_example1OpKernel)
    (hA := row_bound_example1OpKernel) (hB := col_bound_example1OpKernel)).trans_eq (by simp)

private noncomputable def example1xDagFun (t : ℝ) : ℝ :=
  4 * t * (1 - t) + Real.sin (2 * Real.pi * t)

private lemma memLp_example1xDagFun : MemLp example1xDagFun 2 unitIntervalMeasure := by
  have hfin : IsFiniteMeasure unitIntervalMeasure := by
    rw [isFiniteMeasure_iff, unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hcont : Continuous example1xDagFun := by
    unfold example1xDagFun
    fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 5 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  dsimp only [example1xDagFun]
  have hquad : |4 * t * (1 - t)| ≤ 4 := by
    rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]
    nlinarith [ht.1, ht.2]
  have hsin : |Real.sin (2 * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  calc |4 * t * (1 - t) + Real.sin (2 * Real.pi * t)|
      ≤ |4 * t * (1 - t)| + |Real.sin (2 * Real.pi * t)| := abs_add_le _ _
    _ ≤ 4 + 1 := add_le_add hquad hsin
    _ = 5 := by norm_num

/-- Sought solution $x^\dagger(t) = 4t(1 - t) + \sin(2\pi t)$ in $L^2[0, 1]$ (L1319). -/
noncomputable def example1xDag : Lp ℝ 2 unitIntervalMeasure :=
  memLp_example1xDagFun.toLp example1xDagFun

/-- Exact right-hand side $y := F x^\dagger \in L^2[0, 1]$ (L1320). -/
noncomputable def example1ExactY : Lp ℝ 2 unitIntervalMeasure :=
  example1Op example1xDag

/-- `InverseProblemAssumptions` holds for Example 4.1 with $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$,
$\sigma = 1/2$, $x_0 = 0$, $\xi_0 = 0$, $\rho = \max(\|x^\dagger\|, 1)$, $L(x) = F$, $\eta = 0$,
and $L_{\max} = \max(\|F\|, 1)$. -/
theorem example1_inverseProblemAssumptions :
    InverseProblemAssumptions
      (fun x : Lp ℝ 2 unitIntervalMeasure ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
      (1 / 2) example1Op Set.univ example1ExactY 0 0
      (max ‖example1xDag‖ 1) (fun _ ↦ example1Op) 0 (max ‖example1Op‖ 1) := by
  refine ⟨isRegPotential_half_norm_sq, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    zero_mem_subdiff_half_norm_sq, Set.subset_univ _,
    ⟨example1xDag, Set.mem_univ _, rfl, ?_⟩,
    ContinuousLinearMap.weaklyClosedOn_univ example1Op,
    ContinuousLinearMap.tangentialConeOn example1Op _⟩
  rw [bregmanDist_half_norm_sq_zero, EReal.coe_le_coe_iff]
  have hle : ‖example1xDag‖ ≤ max ‖example1xDag‖ 1 := le_max_left _ _
  nlinarith [norm_nonneg example1xDag]

/-- Joint non-vacuity of `InverseProblemAssumptions`, the step-size/discrepancy parameter
condition for $\tau = 1.01$, $\mu_0 = 0.99(2 - 2/\tau)$, $\mu_1 = 1$, and
the kernel inclusion $\ker(L(x^\dagger)) \subseteq \ker(L(x))$ in Example 4.1. -/
theorem example1_joint_feasible :
    let R : Lp ℝ 2 unitIntervalMeasure → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let σ : ℝ := 1 / 2
    let ρ : ℝ := max ‖example1xDag‖ 1
    let L : Lp ℝ 2 unitIntervalMeasure →
        (Lp ℝ 2 unitIntervalMeasure →L[ℝ] Lp ℝ 2 unitIntervalMeasure) := fun _ ↦ example1Op
    let η : ℝ := 0
    let Lmax : ℝ := max ‖example1Op‖ 1
    let τ : ℝ := 1.01
    let μ₀ : ℝ := 0.99 * (2 - 2 / τ)
    let μ₁ : ℝ := 1
    InverseProblemAssumptions R σ example1Op Set.univ example1ExactY 0 0 ρ L η Lmax ∧
      1 < τ ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < 1 - (1 + η) / τ - η - μ₀ / (4 * σ) ∧
      ∀ x ∈ Metric.closedBall (0 : Lp ℝ 2 unitIntervalMeasure) (2 * ρ),
        LinearMap.ker (L (rMinimizer R σ example1Op Set.univ example1ExactY 0 0 ρ L η Lmax) :
            Lp ℝ 2 unitIntervalMeasure →ₗ[ℝ] Lp ℝ 2 unitIntervalMeasure) ≤
          LinearMap.ker (L x : Lp ℝ 2 unitIntervalMeasure →ₗ[ℝ] Lp ℝ 2 unitIntervalMeasure) := by
  refine ⟨example1_inverseProblemAssumptions, ?_, ?_, ?_, ?_, fun _ _ ↦ le_rfl⟩ <;> norm_num

end Example1

/-! ### Strictly nonlinear infinite-dimensional operator on $\ell^2(\mathbb{N})$ -/

section NonlinearL2

private abbrev SeqL2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- First standard basis vector $e_0 \in \ell^2(\mathbb{N})$. -/
noncomputable def seqE0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1

/-- Second standard basis vector $e_1 \in \ell^2(\mathbb{N})$. -/
noncomputable def seqE1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1

private lemma norm_seqE0 : ‖seqE0‖ = 1 := by
  simp [seqE0, lp.norm_single]

private lemma norm_seqE1 : ‖seqE1‖ = 1 := by
  simp [seqE1, lp.norm_single]

private lemma inner_seqE0_self : ⟪seqE0, seqE0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_seqE0, one_pow]

private lemma inner_seqE1_self : ⟪seqE1, seqE1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_seqE1, one_pow]

private lemma inner_seqE0_seqE1 : ⟪seqE0, seqE1⟫_ℝ = 0 := by
  simp [seqE0, seqE1, lp.inner_single_left]

private lemma inner_seqE1_seqE0 : ⟪seqE1, seqE0⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_seqE0_seqE1]

/-- Orthogonal projection onto $\{e_1\}^\perp$ in $\ell^2(\mathbb{N})$,
$A h = h - \langle h, e_1 \rangle e_1$. -/
noncomputable def nonlinProjA : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearMap.id ℝ SeqL2 - (innerSL ℝ seqE1).smulRight seqE1

private lemma nonlinProjA_apply (h : SeqL2) :
    nonlinProjA h = h - ⟪h, seqE1⟫_ℝ • seqE1 := by
  simp [nonlinProjA, real_inner_comm]

private lemma norm_nonlinProjA_apply_le (h : SeqL2) : ‖nonlinProjA h‖ ≤ ‖h‖ := by
  have hsq : ‖nonlinProjA h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [nonlinProjA_apply, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, norm_seqE1, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ⟪h, seqE1⟫_ℝ]
  nlinarith [norm_nonneg (nonlinProjA h), norm_nonneg h]

private lemma inner_nonlinProjA_seqE0 (h : SeqL2) : ⟪nonlinProjA h, seqE0⟫_ℝ = ⟪h, seqE0⟫_ℝ := by
  rw [nonlinProjA_apply, inner_sub_left, real_inner_smul_left, inner_seqE1_seqE0, mul_zero,
    sub_zero]

/-- Concrete strictly nonlinear forward operator on $\ell^2(\mathbb{N})$:
$F(x) = (x - \langle x, e_1 \rangle e_1) + \frac{1}{16} \langle x, e_0 \rangle^2 e_0$. -/
noncomputable def nonlinOp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  nonlinProjA x + ((1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ ^ 2) • seqE0

/-- Fréchet derivative family $L(x) h = (h - \langle h, e_1 \rangle e_1) +
\frac{1}{8} \langle x, e_0 \rangle \langle h, e_0 \rangle e_0$ on $\ell^2(\mathbb{N})$. -/
noncomputable def nonlinDeriv (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  nonlinProjA + ((2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ) • (innerSL ℝ seqE0)).smulRight seqE0

private lemma nonlinDeriv_apply (x h : SeqL2) :
    nonlinDeriv x h = nonlinProjA h + (2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ * ⟪h, seqE0⟫_ℝ) • seqE0 := by
  simp only [nonlinDeriv, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  congr 2
  rw [real_inner_comm seqE0 h]

/-- `nonlinOp` is genuinely nonlinear (`F(2 e₀) ≠ 2 F(e₀)`). -/
theorem nonlinOp_not_homogeneous :
    nonlinOp ((2 : ℝ) • seqE0) ≠ (2 : ℝ) • nonlinOp seqE0 := by
  intro heq
  have hinner := congrArg (fun z : SeqL2 ↦ ⟪z, seqE0⟫_ℝ) heq
  simp only [nonlinOp, inner_add_left, inner_nonlinProjA_seqE0, real_inner_smul_left,
    inner_seqE0_self] at hinner
  norm_num at hinner

/-- `nonlinDeriv` is non-constant (`L(e₀) ≠ L(0)`). -/
theorem nonlinDeriv_not_constant : nonlinDeriv seqE0 ≠ nonlinDeriv 0 := by
  intro heq
  have hinner := congrArg (fun T : SeqL2 →L[ℝ] SeqL2 ↦ ⟪T seqE0, seqE0⟫_ℝ) heq
  simp only [nonlinDeriv_apply, inner_add_left, inner_nonlinProjA_seqE0, real_inner_smul_left,
    inner_seqE0_self, inner_zero_left] at hinner
  norm_num at hinner

private lemma weaklyClosedOn_nonlinOp : WeaklyClosedOn nonlinOp Set.univ := by
  intro u x v _ hu hv
  refine ⟨Set.mem_univ x, ?_⟩
  have hA : Tendsto (fun n ↦ toWeakSpace ℝ SeqL2 (nonlinProjA (u n))) atTop
      (𝓝 (toWeakSpace ℝ SeqL2 (nonlinProjA x))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
    intro g
    exact hu (g.comp nonlinProjA)
  have hinner : Tendsto (fun n ↦ ⟪u n, seqE0⟫_ℝ) atTop (𝓝 ⟪x, seqE0⟫_ℝ) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu
    have he := hu (innerSL ℝ seqE0)
    simpa [innerSL_apply_apply, real_inner_comm] using he
  have hquad_strong : Tendsto (fun n ↦ ((1 / 16 : ℝ) * ⟪u n, seqE0⟫_ℝ ^ 2) • seqE0) atTop
      (𝓝 (((1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ ^ 2) • seqE0)) :=
    ((continuous_const.mul (continuous_pow 2)).smul continuous_const).continuousAt.tendsto.comp
      hinner
  have hquad_weak : Tendsto
      (fun n ↦ toWeakSpace ℝ SeqL2 (((1 / 16 : ℝ) * ⟪u n, seqE0⟫_ℝ ^ 2) • seqE0)) atTop
      (𝓝 (toWeakSpace ℝ SeqL2 (((1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ ^ 2) • seqE0))) :=
    (toWeakSpaceCLM ℝ SeqL2).continuous.tendsto _ |>.comp hquad_strong
  have hsum : Tendsto (fun n ↦ toWeakSpace ℝ SeqL2 (nonlinOp (u n))) atTop
      (𝓝 (toWeakSpace ℝ SeqL2 (nonlinOp x))) := by
    simpa [nonlinOp, map_add] using hA.add hquad_weak
  have hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ SeqL2 (nonlinOp (u n))) atTop
      (𝓝 (toWeakSpace ℝ SeqL2 v)) :=
    (toWeakSpaceCLM ℝ SeqL2).continuous.tendsto v |>.comp hv
  exact (toWeakSpace ℝ SeqL2).injective (tendsto_nhds_unique hsum hv_weak)

private lemma tangentialConeOn_nonlinOp :
    TangentialConeOn nonlinOp nonlinDeriv (Metric.closedBall 0 2) (1 / 4) 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hcont : Continuous nonlinDeriv := by
      have hinner_cont : Continuous fun x : SeqL2 ↦ ⟪x, seqE0⟫_ℝ := by
        simpa [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ seqE0).continuous
      have hsc : Continuous fun x : SeqL2 ↦ (2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ) • (innerSL ℝ seqE0) :=
        (continuous_const.mul hinner_cont).smul continuous_const
      exact continuous_const.add
        (((ContinuousLinearMap.smulRightL ℝ SeqL2 SeqL2).flip seqE0).continuous.comp hsc)
    exact hcont.continuousOn
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx0 : |⟪x, seqE0⟫_ℝ| ≤ 2 := by
      calc |⟪x, seqE0⟫_ℝ| ≤ ‖x‖ * ‖seqE0‖ := abs_real_inner_le_norm x seqE0
        _ ≤ 2 * 1 := by rw [norm_seqE0]; exact mul_le_mul_of_nonneg_right hx zero_le_one
        _ = 2 := mul_one 2
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
    have hh0 : |⟪h, seqE0⟫_ℝ| ≤ ‖h‖ := by
      simpa [norm_seqE0] using abs_real_inner_le_norm h seqE0
    rw [nonlinDeriv_apply]
    calc ‖nonlinProjA h + (2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ * ⟪h, seqE0⟫_ℝ) • seqE0‖
        ≤ ‖nonlinProjA h‖ + ‖(2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ * ⟪h, seqE0⟫_ℝ) • seqE0‖ :=
          norm_add_le _ _
      _ ≤ ‖h‖ + |2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ * ⟪h, seqE0⟫_ℝ| * 1 := by
          rw [norm_smul, norm_seqE0, Real.norm_eq_abs]
          exact add_le_add (norm_nonlinProjA_apply_le h) le_rfl
      _ = ‖h‖ + 2 * (1 / 16 : ℝ) * |⟪x, seqE0⟫_ℝ| * |⟪h, seqE0⟫_ℝ| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), mul_one]
      _ ≤ ‖h‖ + 2 * (1 / 16 : ℝ) * 2 * ‖h‖ := by
          gcongr
      _ ≤ 2 * ‖h‖ := by linarith [norm_nonneg h]
  · intro x hx xbar hxbar
    rw [Metric.mem_closedBall, dist_zero_right] at hx hxbar
    set s : ℝ := ⟪x, seqE0⟫_ℝ
    set sbar : ℝ := ⟪xbar, seqE0⟫_ℝ
    have hs_abs : |s| ≤ 2 := by
      simpa [s, norm_seqE0] using (abs_real_inner_le_norm x seqE0).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg seqE0))
    have hsbar_abs : |sbar| ≤ 2 := by
      simpa [sbar, norm_seqE0] using (abs_real_inner_le_norm xbar seqE0).trans
        (mul_le_mul_of_nonneg_right hxbar (norm_nonneg seqE0))
    have hs_bounds : -2 ≤ s ∧ s ≤ 2 := abs_le.mp hs_abs
    have hsbar_bounds : -2 ≤ sbar ∧ sbar ≤ 2 := abs_le.mp hsbar_abs
    have hrem : nonlinOp x - nonlinOp xbar - nonlinDeriv xbar (x - xbar) =
        ((1 / 16 : ℝ) * (s - sbar) ^ 2) • seqE0 := by
      dsimp only [nonlinOp]
      rw [nonlinDeriv_apply, map_sub, inner_sub_left]
      have hvec : nonlinProjA x + ((1 / 16 : ℝ) * s ^ 2) • seqE0 -
          (nonlinProjA xbar + ((1 / 16 : ℝ) * sbar ^ 2) • seqE0) -
          (nonlinProjA x - nonlinProjA xbar +
            (2 * (1 / 16 : ℝ) * sbar * (s - sbar)) • seqE0) =
          ((1 / 16 : ℝ) * s ^ 2 - (1 / 16 : ℝ) * sbar ^ 2 -
            2 * (1 / 16 : ℝ) * sbar * (s - sbar)) • seqE0 := by
        module
      rw [hvec]
      congr 1
      ring
    have hinner_diff : ⟪nonlinOp x - nonlinOp xbar, seqE0⟫_ℝ =
        (1 + (1 / 16 : ℝ) * (s + sbar)) * (s - sbar) := by
      simp only [nonlinOp, inner_sub_left, inner_add_left, inner_nonlinProjA_seqE0,
        real_inner_smul_left, inner_seqE0_self, mul_one]
      dsimp only [s, sbar]
      ring
    have hfac_pos : 0 < 1 + (1 / 16 : ℝ) * (s + sbar) := by linarith
    have habs_lin : |s - sbar| ≤ 4 * (1 + (1 / 16 : ℝ) * (s + sbar)) := by
      rcases le_total sbar s with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
    have hnorm_inner : |⟪nonlinOp x - nonlinOp xbar, seqE0⟫_ℝ| ≤ ‖nonlinOp x - nonlinOp xbar‖ := by
      simpa [norm_seqE0] using abs_real_inner_le_norm (nonlinOp x - nonlinOp xbar) seqE0
    rw [hrem, norm_smul, norm_seqE0, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    have hsq_abs : (s - sbar) ^ 2 = |s - sbar| * |s - sbar| := by rw [← sq, sq_abs]
    rw [hsq_abs]
    have h1 : (1 / 16 : ℝ) * (|s - sbar| * |s - sbar|) ≤
        (1 / 4) * ((1 + (1 / 16 : ℝ) * (s + sbar)) * |s - sbar|) := by
      nlinarith [abs_nonneg (s - sbar)]
    have h2 : (1 + (1 / 16 : ℝ) * (s + sbar)) * |s - sbar| =
        |⟪nonlinOp x - nonlinOp xbar, seqE0⟫_ℝ| := by
      rw [hinner_diff, abs_mul, abs_of_pos hfac_pos]
    linarith

private lemma ker_nonlinDeriv_eq_span {x : SeqL2} (hx : x ∈ Metric.closedBall 0 2) :
    LinearMap.ker (nonlinDeriv x : SeqL2 →ₗ[ℝ] SeqL2) = Submodule.span ℝ {seqE1} := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx0 : |⟪x, seqE0⟫_ℝ| ≤ 2 := by
    simpa [norm_seqE0] using (abs_real_inner_le_norm x seqE0).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg seqE0))
  have hx0_bounds : -2 ≤ ⟪x, seqE0⟫_ℝ ∧ ⟪x, seqE0⟫_ℝ ≤ 2 := abs_le.mp hx0
  ext h
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  constructor
  · intro hker
    have h0 := congrArg (fun z : SeqL2 ↦ ⟪z, seqE0⟫_ℝ) hker
    simp only [nonlinDeriv_apply, inner_add_left, inner_nonlinProjA_seqE0, real_inner_smul_left,
      inner_seqE0_self, mul_one, inner_zero_left] at h0
    have hfac : 1 + 2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ ≠ 0 := by linarith
    have hh0 : ⟪h, seqE0⟫_ℝ = 0 := by
      have hmul : ⟪h, seqE0⟫_ℝ * (1 + 2 * (1 / 16 : ℝ) * ⟪x, seqE0⟫_ℝ) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hfac
    rw [nonlinDeriv_apply, hh0, mul_zero, zero_smul, add_zero, nonlinProjA_apply,
      sub_eq_zero] at hker
    exact ⟨⟪h, seqE1⟫_ℝ, hker.symm⟩
  · rintro ⟨t, rfl⟩
    rw [nonlinDeriv_apply, nonlinProjA_apply, real_inner_smul_left, inner_seqE1_self, mul_one,
      sub_self, zero_add, real_inner_smul_left, inner_seqE1_seqE0, mul_zero, mul_zero,
      zero_smul]

/-- Exact data $y := F(\frac{1}{2} e_0)$ for the nonlinear $\ell^2(\mathbb{N})$ model. -/
noncomputable def nonlinExactY : lp (fun _ : ℕ ↦ ℝ) 2 :=
  nonlinOp ((1 / 2 : ℝ) • seqE0)

/-- `InverseProblemAssumptions` holds for the strictly nonlinear $\ell^2(\mathbb{N})$ model
with $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$, $\sigma = 1/2$, $x_0 = 0$, $\xi_0 = 0$, $\rho = 1$,
$\eta = 1/4$, and $L_{\max} = 2$. -/
theorem nonlin_inverseProblemAssumptions :
    InverseProblemAssumptions
      (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
      (1 / 2) nonlinOp Set.univ nonlinExactY 0 0 1 nonlinDeriv (1 / 4) 2 := by
  refine ⟨isRegPotential_half_norm_sq, zero_lt_one, zero_mem_subdiff_half_norm_sq,
    Set.subset_univ _, ⟨(1 / 2 : ℝ) • seqE0, Set.mem_univ _, rfl, ?_⟩,
    weaklyClosedOn_nonlinOp, ?_⟩
  · rw [bregmanDist_half_norm_sq_zero, EReal.coe_le_coe_iff, norm_smul, norm_seqE0, mul_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  · simpa [mul_one] using tangentialConeOn_nonlinOp

/-- Joint non-vacuity of `InverseProblemAssumptions`, parameter feasibility
with $0 < \beta < 1$, nontrivial kernel $e_1 \in \ker(L(x^\dagger))$, and kernel inclusion
$\ker(L(x^\dagger)) \subseteq \ker(L(x))$ across $B_{2\rho}(0)$ for the strictly nonlinear
$\ell^2(\mathbb{N})$ model. -/
theorem nonlin_joint_feasible :
    let R : lp (fun _ : ℕ ↦ ℝ) 2 → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let σ : ℝ := 1 / 2
    let ρ : ℝ := 1
    let η : ℝ := 1 / 4
    let Lmax : ℝ := 2
    let τ : ℝ := 3
    let μ₀ : ℝ := 1 / 2
    let μ₁ : ℝ := 1
    let β : ℝ := 1 / 2
    let xDag := rMinimizer R σ nonlinOp Set.univ nonlinExactY 0 0 ρ nonlinDeriv η Lmax
    InverseProblemAssumptions R σ nonlinOp Set.univ nonlinExactY 0 0 ρ nonlinDeriv η Lmax ∧
      1 < τ ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < 1 - (1 + η) / τ - η - μ₀ / (4 * σ) ∧
      0 < β ∧ β < 1 ∧
      seqE1 ∈ LinearMap.ker (nonlinDeriv xDag :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∀ x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (2 * ρ),
        LinearMap.ker (nonlinDeriv xDag :
            lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ≤
          LinearMap.ker (nonlinDeriv x :
            lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hA := nonlin_inverseProblemAssumptions
  have hxDagB : rMinimizer (fun x : SeqL2 ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
      (1 / 2) nonlinOp Set.univ nonlinExactY 0 0 1 nonlinDeriv (1 / 4) 2 ∈
      Metric.closedBall (0 : SeqL2) 2 := by
    simpa [mul_one] using rMinimizer_mem_closedBall_two_rho hA
  refine ⟨hA, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, fun x hx ↦ ?_⟩
  · rw [ker_nonlinDeriv_eq_span hxDagB]
    exact Submodule.mem_span_singleton_self seqE1
  · have hx' : x ∈ Metric.closedBall (0 : SeqL2) 2 := by simpa [mul_one] using hx
    rw [ker_nonlinDeriv_eq_span hxDagB, ker_nonlinDeriv_eq_span hx']

end NonlinearL2

/-! ### Example 4.2: Discrete isotropic total variation regularizer on $\mathbb{R}^{I \times J}$ -/

section Example2

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- Periodic vertical forward difference $(\nabla_1 x)_{i,j} = x_{i+1,j} - x_{i,j}$ on an
$I \times J$ pixel grid (L1419–1425). -/
def discreteGrad1 (x : EuclideanSpace ℝ (Fin I × Fin J)) (p : Fin I × Fin J) : ℝ :=
  x (p.1 + 1, p.2) - x p

/-- Periodic horizontal forward difference $(\nabla_2 x)_{i,j} = x_{i,j+1} - x_{i,j}$ on an
$I \times J$ pixel grid (L1426–1432). -/
def discreteGrad2 (x : EuclideanSpace ℝ (Fin I × Fin J)) (p : Fin I × Fin J) : ℝ :=
  x (p.1, p.2 + 1) - x p

/-- Discrete isotropic total variation $|x|_{TV} = \sum_{i,j} \sqrt{(\nabla_1 x)_{i,j}^2 +
(\nabla_2 x)_{i,j}^2}$ (L1435–1438). -/
noncomputable def discreteTV (x : EuclideanSpace ℝ (Fin I × Fin J)) : ℝ :=
  ∑ p : Fin I × Fin J, Real.sqrt (discreteGrad1 x p ^ 2 + discreteGrad2 x p ^ 2)

/-- Regularization functional $\mathcal{R}(x) = \frac{1}{2\kappa}\|x\|_F^2 + |x|_{TV}$ in
Example 4.2 (Section 4, L1413). -/
noncomputable def example2Reg (κ : ℝ) (x : EuclideanSpace ℝ (Fin I × Fin J)) : EReal :=
  (((1 / (2 * κ)) * ‖x‖ ^ 2 + discreteTV x : ℝ) : EReal)

private lemma sqrt_sum_sq_add_le (u₁ v₁ u₂ v₂ : ℝ) :
    Real.sqrt ((u₁ + u₂) ^ 2 + (v₁ + v₂) ^ 2) ≤
      Real.sqrt (u₁ ^ 2 + v₁ ^ 2) + Real.sqrt (u₂ ^ 2 + v₂ ^ 2) := by
  have hs1 : 0 ≤ u₁ ^ 2 + v₁ ^ 2 := by positivity
  have hs2 : 0 ≤ u₂ ^ 2 + v₂ ^ 2 := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : u₁ * u₂ + v₁ * v₂ ≤ Real.sqrt (u₁ ^ 2 + v₁ ^ 2) * Real.sqrt (u₂ ^ 2 + v₂ ^ 2) := by
    have hsq : (u₁ * u₂ + v₁ * v₂) ^ 2 ≤
        (Real.sqrt (u₁ ^ 2 + v₁ ^ 2) * Real.sqrt (u₂ ^ 2 + v₂ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs1, Real.sq_sqrt hs2]
      nlinarith [sq_nonneg (u₁ * v₂ - v₁ * u₂)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hsq1 := Real.sq_sqrt hs1
  have hsq2 := Real.sq_sqrt hs2
  nlinarith

private lemma sqrt_sum_sq_mul_nonneg {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    Real.sqrt ((a * u) ^ 2 + (a * v) ^ 2) = a * Real.sqrt (u ^ 2 + v ^ 2) := by
  have hfac : (a * u) ^ 2 + (a * v) ^ 2 = a ^ 2 * (u ^ 2 + v ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma convexOn_discreteTV :
    ConvexOn ℝ Set.univ (discreteTV (I := I) (J := J)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [discreteTV, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hg1 : discreteGrad1 (a • x + b • y) p = a * discreteGrad1 x p + b * discreteGrad1 y p := by
    simp only [discreteGrad1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hg2 : discreteGrad2 (a • x + b • y) p = a * discreteGrad2 x p + b * discreteGrad2 y p := by
    simp only [discreteGrad2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hg1, hg2]
  calc Real.sqrt ((a * discreteGrad1 x p + b * discreteGrad1 y p) ^ 2 +
          (a * discreteGrad2 x p + b * discreteGrad2 y p) ^ 2)
      ≤ Real.sqrt ((a * discreteGrad1 x p) ^ 2 + (a * discreteGrad2 x p) ^ 2) +
          Real.sqrt ((b * discreteGrad1 y p) ^ 2 + (b * discreteGrad2 y p) ^ 2) :=
        sqrt_sum_sq_add_le _ _ _ _
    _ = a * Real.sqrt (discreteGrad1 x p ^ 2 + discreteGrad2 x p ^ 2) +
          b * Real.sqrt (discreteGrad1 y p ^ 2 + discreteGrad2 y p ^ 2) := by
        rw [sqrt_sum_sq_mul_nonneg ha, sqrt_sum_sq_mul_nonneg hb]

/-- `example2Reg κ` satisfies `IsRegPotential` with modulus $\sigma = 1 / (2\kappa)$ for every
$\kappa > 0$ (L1440). -/
theorem isRegPotential_example2Reg {κ : ℝ} (hκ : 0 < κ) :
    IsRegPotential (example2Reg (I := I) (J := J) κ) (1 / (2 * κ)) := by
  have hcont : Continuous (discreteTV (I := I) (J := J)) := by
    unfold discreteTV discreteGrad1 discreteGrad2
    have hp1 : ∀ p : Fin I × Fin J,
        Continuous fun x : EuclideanSpace ℝ (Fin I × Fin J) ↦ x (p.1 + 1, p.2) := fun p ↦
      PiLp.continuous_apply 2 (fun _ : Fin I × Fin J ↦ ℝ) (p.1 + 1, p.2)
    have hp2 : ∀ p : Fin I × Fin J,
        Continuous fun x : EuclideanSpace ℝ (Fin I × Fin J) ↦ x (p.1, p.2 + 1) := fun p ↦
      PiLp.continuous_apply 2 (fun _ : Fin I × Fin J ↦ ℝ) (p.1, p.2 + 1)
    have hp0 : ∀ p : Fin I × Fin J,
        Continuous fun x : EuclideanSpace ℝ (Fin I × Fin J) ↦ x p := fun p ↦
      PiLp.continuous_apply 2 (fun _ : Fin I × Fin J ↦ ℝ) p
    fun_prop
  exact isRegPotential_half_norm_sq_add_real hκ hcont convexOn_discreteTV

/-- Parameter condition for Example 4.2 with $\eta = 0$,
$\sigma = 1 / (2\kappa)$, $\tau = 1.05$, $\mu_0 = 0.99(2 - 2/\tau)/\kappa$, and $\mu_1 = 100$
(L1445–1446). -/
theorem example2_param_feasible {κ : ℝ} (hκ : 0 < κ) :
    let σ : ℝ := 1 / (2 * κ)
    let η : ℝ := 0
    let τ : ℝ := 1.05
    let μ₀ : ℝ := 0.99 * (2 - 2 / τ) / κ
    let μ₁ : ℝ := 100
    1 < τ ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < 1 - (1 + η) / τ - η - μ₀ / (4 * σ) := by
  dsimp only
  refine ⟨by norm_num, by positivity, by norm_num, ?_⟩
  have hdiv : 0.99 * (2 - 2 / 1.05) / κ / (4 * (1 / (2 * κ))) =
      0.99 * (2 - 2 / 1.05) / 2 := by
    field_simp [hκ.ne']
    ring
  rw [hdiv]
  norm_num

end Example2

/-! ### Example 4.3: Continuous isotropic total variation regularizer on $L^2(\Omega)$ -/

section Example3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [OpensMeasurableSpace E]

/-- Continuous isotropic total variation plus $L^2(\Omega)$ regularizer
$\mathcal{R}(c) = \frac{1}{2\kappa}\|c\|_{L^2(\Omega)}^2 + |c|_{TV}$ in Example 4.3
(Section 4, L1550–1558). -/
noncomputable def example3Reg (Ω : TopologicalSpace.Opens E) (κ : ℝ)
    (c : Lp ℝ 2 (volume.restrict (Ω : Set E))) : EReal :=
  (((1 / (2 * κ)) * ‖c‖ ^ 2 : ℝ) : EReal) +
    (TauCeti.totalVariationOn volume Ω (c : E → ℝ) : EReal)

private lemma toEReal_eq_top_iff (x : ℝ≥0∞) : (x : EReal) = ⊤ ↔ x = ⊤ := by
  cases x <;> simp

private lemma toEReal_le_iff (x y : ℝ≥0∞) : (x : EReal) ≤ (y : EReal) ↔ x ≤ y := by
  cases x <;> cases y <;> simp

private lemma lowerSemicontinuous_totalVariationOn_lp (Ω : TopologicalSpace.Opens E)
    (hΩ : volume (Ω : Set E) < ⊤) :
    LowerSemicontinuous
      (fun c : Lp ℝ 2 (volume.restrict (Ω : Set E)) ↦
        (TauCeti.totalVariationOn volume Ω (c : E → ℝ) : EReal)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply_univ]
    exact hΩ
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_bot_or_bot_lt c with rfl | hbot_lt
  · have hemp :
        (fun u : Lp ℝ 2 (volume.restrict (Ω : Set E)) ↦
          (TauCeti.totalVariationOn volume Ω (u : E → ℝ) : EReal)) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext u
      simp [EReal.coe_ennreal_ne_bot]
    rw [hemp]
    exact isClosed_empty
  · rcases eq_top_or_lt_top c with rfl | hlt_top
    · simp
    · lift c to ℝ using ⟨hlt_top.ne, hbot_lt.ne'⟩
      refine isSeqClosed_iff_isClosed.mp fun u v hu hlim ↦ ?_
      simp only [Set.mem_preimage, Set.mem_Iic] at hu ⊢
      rcases lt_or_ge c 0 with hc | hc
      · have h0 := hu 0
        have hneg : (c : EReal) < 0 := EReal.coe_neg'.mpr hc
        exact absurd (lt_of_le_of_lt h0 hneg) (not_lt.mpr (EReal.coe_ennreal_nonneg _))
      · let w : ℕ → E →₁[volume.restrict (Ω : Set E)] ℝ := fun n ↦
          ((Lp.memLp (u n)).mono_exponent one_le_two).toLp (u n)
        let w₀ : E →₁[volume.restrict (Ω : Set E)] ℝ :=
          ((Lp.memLp v).mono_exponent one_le_two).toLp v
        have hw_ae : ∀ n, (w n : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u n := fun n ↦
          MemLp.coeFn_toLp _
        have hw₀_ae : (w₀ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v := MemLp.coeFn_toLp _
        have hw_bound : ∀ n, TauCeti.totalVariationOn volume Ω (w n) ≤ ENNReal.ofReal c := by
          intro n
          rw [TauCeti.totalVariationOn_congr_ae (hw_ae n), ← toEReal_le_iff,
            EReal.coe_ennreal_ofReal, max_eq_left hc]
          exact hu n
        have hw_tendsto : Tendsto w atTop (𝓝 w₀) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hdom : ∀ n, ‖w n - w₀‖ ≤
              (volume (Ω : Set E)).toReal ^ (1 - (2 : ℝ)⁻¹) * ‖u n - v‖ := by
            intro n
            have hae_sub :
                (w n - w₀ : E →₁[volume.restrict (Ω : Set E)] ℝ) =ᵐ[volume.restrict (Ω : Set E)]
                  (u n - v : Lp ℝ 2 (volume.restrict (Ω : Set E))) := by
              filter_upwards [Lp.coeFn_sub (w n) w₀, hw_ae n, hw₀_ae, Lp.coeFn_sub (u n) v] with
                x h1 h2 h3 h4
              simp only [Pi.sub_apply] at h1 h4 ⊢
              rw [h1, h2, h3, ← h4]
            have heLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
              (μ := volume.restrict (Ω : Set E)) (f := fun x ↦ (u n - v : Lp ℝ 2 _) x)
              one_le_two (Lp.memLp (u n - v)).aestronglyMeasurable
            rw [eLpNorm_congr_ae hae_sub.symm, Measure.restrict_apply_univ] at heLp
            have h1norm : ‖w n - w₀‖ =
                (eLpNorm (w n - w₀) 1 (volume.restrict (Ω : Set E))).toReal := Lp.norm_def _
            have h2norm : ‖u n - v‖ =
                (eLpNorm (u n - v) 2 (volume.restrict (Ω : Set E))).toReal := Lp.norm_def _
            rw [h1norm, h2norm]
            have hmul_ne : eLpNorm (u n - v) 2 (volume.restrict (Ω : Set E)) *
                volume (Ω : Set E) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
              ENNReal.mul_ne_top (Lp.memLp (u n - v)).eLpNorm_ne_top
                (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ.ne)
            refine (ENNReal.toReal_mono hmul_ne heLp).trans_eq ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm]
            norm_num
          have hlim_rhs : Tendsto
              (fun n ↦ (volume (Ω : Set E)).toReal ^ (1 - (2 : ℝ)⁻¹) * ‖u n - v‖) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
            (fun _ ↦ norm_nonneg _) hdom
        have htv := TauCeti.totalVariationOn_le_of_tendsto_L1 hw_tendsto
          (Eventually.of_forall hw_bound).frequently
        rw [TauCeti.totalVariationOn_congr_ae hw₀_ae] at htv
        rw [← max_eq_left hc, ← EReal.coe_ennreal_ofReal, toEReal_le_iff]
        exact htv

/-- `example3Reg Ω κ` satisfies `IsRegPotential` with modulus $\sigma = 1 / (2\kappa)$ for any
bounded open domain $\Omega \subset E$ and $\kappa > 0$ (L1559). -/
theorem isRegPotential_example3Reg (Ω : TopologicalSpace.Opens E) (hΩ : volume (Ω : Set E) < ⊤)
    {κ : ℝ} (hκ : 0 < κ) :
    IsRegPotential (example3Reg Ω κ) (1 / (2 * κ)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply_univ]
    exact hΩ
  refine isRegPotential_half_norm_sq_add_ereal hκ
    (fun _ ↦ EReal.coe_ennreal_ne_bot _) ?_ (lowerSemicontinuous_totalVariationOn_lp Ω hΩ) ?_
  · rw [ne_eq, toEReal_eq_top_iff,
      TauCeti.totalVariationOn_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))),
      TauCeti.totalVariationOn_zero]
    exact ENNReal.zero_ne_top
  · intro xbar x hxbar hx t ht0 ht1
    rw [ne_eq, toEReal_eq_top_iff] at hxbar hx
    have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hae : ((t • xbar + (1 - t) • x : Lp ℝ 2 (volume.restrict (Ω : Set E))) : E → ℝ) =ᵐ[
        volume.restrict (Ω : Set E)]
        t • (xbar : E → ℝ) + (1 - t) • (x : E → ℝ) := by
      filter_upwards [Lp.coeFn_add (t • xbar) ((1 - t) • x), Lp.coeFn_smul t xbar,
        Lp.coeFn_smul (1 - t) x] with z h1 h2 h3
      simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    have hloc : LocallyIntegrableOn (t • (xbar : E → ℝ)) Ω volume :=
      IntegrableOn.locallyIntegrableOn (((Lp.memLp xbar).integrable one_le_two).smul t)
    have htv_le : TauCeti.totalVariationOn volume Ω
        ((t • xbar + (1 - t) • x : Lp ℝ 2 (volume.restrict (Ω : Set E))) : E → ℝ) ≤
        ENNReal.ofReal t * TauCeti.totalVariationOn volume Ω (xbar : E → ℝ) +
          ENNReal.ofReal (1 - t) * TauCeti.totalVariationOn volume Ω (x : E → ℝ) := by
      rw [TauCeti.totalVariationOn_congr_ae hae]
      calc TauCeti.totalVariationOn volume Ω (t • (xbar : E → ℝ) + (1 - t) • (x : E → ℝ))
          ≤ TauCeti.totalVariationOn volume Ω (t • (xbar : E → ℝ)) +
              TauCeti.totalVariationOn volume Ω ((1 - t) • (x : E → ℝ)) :=
            TauCeti.totalVariationOn_add_le hloc
        _ = ENNReal.ofReal t * TauCeti.totalVariationOn volume Ω (xbar : E → ℝ) +
              ENNReal.ofReal (1 - t) * TauCeti.totalVariationOn volume Ω (x : E → ℝ) := by
            rw [TauCeti.totalVariationOn_smul_of_nonneg ht0,
              TauCeti.totalVariationOn_smul_of_nonneg hs0]
    have hrhs_eq :
        ((t * ((TauCeti.totalVariationOn volume Ω (xbar : E → ℝ) : ℝ≥0∞) : EReal).toReal +
          (1 - t) * ((TauCeti.totalVariationOn volume Ω (x : E → ℝ) : ℝ≥0∞) : EReal).toReal :
            ℝ) : EReal) =
        ((ENNReal.ofReal t * TauCeti.totalVariationOn volume Ω (xbar : E → ℝ) +
          ENNReal.ofReal (1 - t) * TauCeti.totalVariationOn volume Ω (x : E → ℝ) :
            ℝ≥0∞) : EReal) := by
      rw [EReal.toReal_coe_ennreal, EReal.toReal_coe_ennreal, EReal.coe_ennreal_add,
        EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
        EReal.coe_ennreal_ofReal, max_eq_left ht0, max_eq_left hs0, EReal.coe_add, EReal.coe_mul,
        EReal.coe_mul, EReal.coe_ennreal_toReal hxbar, EReal.coe_ennreal_toReal hx]
    rw [hrhs_eq, toEReal_le_iff]
    exact htv_le

/-- Parameter condition for Example 4.3 with $\kappa = 10$, $\eta = 0.01$,
$\tau = 1.05$, $\mu_0 = 1.96(1 - \eta - (1 + \eta)/\tau)/\kappa$, and $\mu_1 = 80$
(L1553, L1575–1576). -/
theorem example3_param_feasible :
    let κ : ℝ := 10
    let σ : ℝ := 1 / (2 * κ)
    let η : ℝ := 0.01
    let τ : ℝ := 1.05
    let μ₀ : ℝ := 1.96 * (1 - η - (1 + η) / τ) / κ
    let μ₁ : ℝ := 80
    1 < τ ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < 1 - (1 + η) / τ - η - μ₀ / (4 * σ) := by
  dsimp only
  norm_num

end Example3

attribute [nolint defsWithUnderscore]
  unitIntervalMeasure example1Kernel example1Op example1xDag example1ExactY
  seqE0 seqE1 nonlinProjA nonlinOp nonlinDeriv nonlinExactY
  discreteGrad1 discreteGrad2 discreteTV example2Reg example3Reg

end Papers.arxiv_2404_03218

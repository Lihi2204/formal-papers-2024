module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.L2Bounds
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularity, Time Differentiability, Lipschitz Bounds, and Inverse Backstepping Kernels

This module formalizes the analytical properties of the exact Volterra backstepping kernel operator
`exactKernelOp`, its time-derivative operator `kernelDerivOp`, and the inverse approximate kernel
operator `invApproxKernelOp` on $[0, 1]$ from Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`):

1. **Existence, uniqueness, exponential bounds, joint continuity, and time differentiability**:
   Volterra Neumann iterates `kernelNeumannTerm` and differentiated iterates
   `kernelNeumannDerivTerm`, simplex factorial bounds, pointwise and uniform exponential bounds
   $|k(x)| \le B e^{B x} \le B e^B$, joint space-time continuity on $[0, 1] \times [t_1, t_2]$ and
   $[0, 1] \times [0, \infty)$, termwise time differentiation without assuming continuity of
   $\hat{\beta}_t$ in $t$ (for both continuous and measurable spatial slices), identification of
   the time derivative with `kernelDerivOp` via the differentiated Volterra equation, and pointwise
   and $L^2([0, 1])$ bounds on `kernelDerivOp`.
2. **Lipschitz continuity on bounded subsets of $C^0([0, 1])$**:
   explicit supremum-norm Lipschitz bounds `abs_exactKernelOp_sub_le` and
   `abs_kernelDerivOp_sub_le` for $(\mathcal{K}, \mathcal{K}_1)$.
3. **Inverse approximate backstepping kernel**:
   definition `invApproxKernelOp`, Volterra integral equation, exponential supremum bound under
   kernel approximation error $\varepsilon$, backstepping inversion equivalence
   `approxBackstepping_iff`, and $L^2([0, 1])$ operator bounds for `backsteppingOp`.

## Main declarations

- `Papers.arxiv_2401_07862.kernelNeumannTerm`,
  `Papers.arxiv_2401_07862.abs_kernelNeumannTerm_le`,
  `Papers.arxiv_2401_07862.abs_exactKernelOp_le`,
  `Papers.arxiv_2401_07862.abs_exactKernelOp_le_exp`,
  `Papers.arxiv_2401_07862.abs_exactKernelOp_le_of_continuousOn`,
  `Papers.arxiv_2401_07862.continuousOn_exactKernelOp_prod`,
  `Papers.arxiv_2401_07862.continuousOn_exactKernelOp_prod_Ici`,
  `Papers.arxiv_2401_07862.existsUnique_exactKernelOp_spaceTime`.
- `Papers.arxiv_2401_07862.kernelNeumannDerivTerm`,
  `Papers.arxiv_2401_07862.abs_kernelNeumannDerivTerm_le`,
  `Papers.arxiv_2401_07862.hasDerivWithinAt_exactKernelOp_time`,
  `Papers.arxiv_2401_07862.hasDerivAt_exactKernelOp_time`,
  `Papers.arxiv_2401_07862.abs_kernelDerivOp_le`,
  `Papers.arxiv_2401_07862.l2Norm01_kernelDerivOp_le`,
  `Papers.arxiv_2401_07862.l2Norm01_exactKernelOp_deriv_le`.
- `Papers.arxiv_2401_07862.abs_exactKernelOp_sub_le`,
  `Papers.arxiv_2401_07862.abs_kernelDerivOp_sub_le`.
- `Papers.arxiv_2401_07862.invApproxKernelOp`,
  `Papers.arxiv_2401_07862.invApproxKernelOp_eq`,
  `Papers.arxiv_2401_07862.invApproxKernelOp_abs_le`,
  `Papers.arxiv_2401_07862.approxBackstepping_iff`,
  `Papers.arxiv_2401_07862.l2Norm01_backsteppingOp_le_of_bdd`.

## Source correspondence

- `\label{lemma_k_existence_and_bound}` (`\label{eq:kernel_lemma_def}`,
  `\label{eq:k_l2_bound}` in `Adaptive-DeepONet-Automatica.tex`, `arXiv:2401.07862v1`):
  `kernelNeumannTerm`, `abs_kernelNeumannTerm_le`, `abs_exactKernelOp_le`,
  `abs_exactKernelOp_le_exp`, `abs_exactKernelOp_le_of_continuousOn`,
  `continuousOn_exactKernelOp_prod`, `continuousOn_exactKernelOp_prod_Ici`,
  `existsUnique_exactKernelOp_spaceTime`, `kernelNeumannDerivTerm`,
  `abs_kernelNeumannDerivTerm_le`, `hasDerivWithinAt_exactKernelOp_time`,
  `hasDerivAt_exactKernelOp_time`, `abs_kernelDerivOp_le`, `l2Norm01_kernelDerivOp_le`,
  `l2Norm01_exactKernelOp_deriv_le`.
- Section 3 Lipschitz property of $\mathcal{M} = (\mathcal{K}, \mathcal{K}_1)$ (line 395):
  `abs_exactKernelOp_sub_le`, `abs_kernelDerivOp_sub_le`.
- `\label{lemma_inverse_kernel_properties}`:
  `invApproxKernelOp`, `invApproxKernelOp_eq`, `invApproxKernelOp_abs_le`,
  `approxBackstepping_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter intervalIntegral
open scoped Nat Topology

/-! ### 1. Internal Clamping and Dominated Differentiation Helpers -/

section InternalHelpers

private noncomputable def clamp01 (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one t)

private lemma continuous_clamp01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Continuous (clamp01 f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

private lemma clamp01_eqOn {f : ℝ → ℝ} : EqOn (clamp01 f) f (Icc (0 : ℝ) 1) := fun t ht ↦ by
  simp [clamp01, Set.projIcc_of_mem zero_le_one ht]

private lemma continuousOn_convKernelCLM_clamp01 {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    ContinuousOn (convKernelCLM (clamp01 η)).uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hmul : Continuous (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.continuous _
  rw [convKernelCLM_def]
  exact (hmul.comp ((continuous_clamp01 hη).comp (continuous_fst.sub continuous_snd))).continuousOn

private lemma opNorm_convKernelCLM_clamp01_le {η : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, |η y| ≤ M) (t s : ℝ) :
    ‖convKernelCLM (clamp01 η) t s‖ ≤ M := by
  rw [convKernelCLM_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hη _ (Set.projIcc (0 : ℝ) 1 zero_le_one (t - s)).2)
    (abs_nonneg v)

private lemma abs_halfLineConv_le_of_bdd {f g : ℝ → ℝ} {Cf Cg : ℝ} (hCf : 0 ≤ Cf)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf) (hg : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |halfLineConv f g x| ≤ Cf * Cg := by
  have hCg : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  rw [halfLineConv_eq_intervalIntegral f g hx.1, ← Real.norm_eq_abs]
  have h1 : ‖∫ y in (0 : ℝ)..x, f y * g (x - y)‖ ≤ (Cf * Cg) * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      rw [uIoc_of_le hx.1] at hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf y ⟨hy.1.le, hy.2.trans hx.2⟩)
        (hg (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩)
        (abs_nonneg _) hCf
  rw [sub_zero, abs_of_nonneg hx.1] at h1
  exact h1.trans (mul_le_of_le_one_right (mul_nonneg hCf hCg) hx.2)

private lemma nat_succ_le_two_pow : ∀ n : ℕ, (n + 1 : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := nat_succ_le_two_pow n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n from pow_succ' 2 n]

private lemma hasDerivWithinAt_setIntegral_Icc_of_dominated {F Ft : ℝ → ℝ → ℝ}
    {x t₁ t₂ t₀ M : ℝ} (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hF_int : ∀ t ∈ Icc t₁ t₂, IntegrableOn (F t) (Icc (0 : ℝ) x))
    (hderiv : ∀ y ∈ Icc (0 : ℝ) x, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F τ y) (Ft t y) (Icc t₁ t₂) t)
    (hbound : ∀ y ∈ Icc (0 : ℝ) x, ∀ t ∈ Icc t₁ t₂, |Ft t y| ≤ M) :
    HasDerivWithinAt (fun t ↦ ∫ y in Icc (0 : ℝ) x, F t y)
      (∫ y in Icc (0 : ℝ) x, Ft t₀ y) (Icc t₁ t₂) t₀ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) x)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ t in 𝓝[Icc t₁ t₂ \ {t₀}] t₀,
      slope (fun s ↦ ∫ y in Icc (0 : ℝ) x, F s y) t₀ t =
        ∫ y, slope (fun s ↦ F s y) t₀ t ∂μ := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    rw [← integral_sub (hF_int t ht.1) (hF_int t₀ ht₀), ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ ↦ max M 0) ?_ ?_ ?_ ?_).congr' (hslope_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (((hF_int t ht.1).sub (hF_int t₀ ht₀)).aestronglyMeasurable).const_smul (t - t₀)⁻¹
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ F τ y) (f' := fun τ ↦ Ft τ y) (s := Icc t₁ t₂) (C := max M 0)
      (fun τ hτ ↦ hderiv y hy τ hτ)
      (fun τ hτ ↦ (Real.norm_eq_abs _).trans_le ((hbound y hy τ hτ).trans (le_max_left _ _)))
      (convex_Icc t₁ t₂) ht₀ ht.1
    have hne : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht.2)
    simp only [slope, vsub_eq_sub, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [inv_mul_le_iff₀ hne]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (mul_comm _ _)
  · exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      hasDerivWithinAt_iff_tendsto_slope.mp (hderiv y hy t₀ ht₀)

private lemma hasDerivWithinAt_tsum_Icc {g g' : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {t₁ t₂ t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hu : Summable u)
    (hsum : ∀ t ∈ Icc t₁ t₂, Summable fun n ↦ g n t)
    (hg : ∀ n, ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt (g n) (g' n t) (Icc t₁ t₂) t)
    (hg' : ∀ n, ∀ t ∈ Icc t₁ t₂, |g' n t| ≤ u n) :
    HasDerivWithinAt (fun t ↦ ∑' n, g n t) (∑' n, g' n t₀) (Icc t₁ t₂) t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ t in 𝓝[Icc t₁ t₂ \ {t₀}] t₀,
      slope (fun s ↦ ∑' n, g n s) t₀ t = ∑' n, slope (g n) t₀ t := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    rw [← (hsum t ht.1).tsum_sub (hsum t₀ ht₀), ← tsum_mul_left]
  refine (tendsto_tsum_of_dominated_convergence hu
    (fun n ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hg n t₀ ht₀)) ?_).congr'
    (hslope_eq.mono fun _ h ↦ h.symm)
  filter_upwards [eventually_mem_nhdsWithin] with t ht n
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g n) (f' := g' n) (s := Icc t₁ t₂) (C := u n)
    (fun τ hτ ↦ hg n τ hτ) (fun τ hτ ↦ (Real.norm_eq_abs _).trans_le (hg' n τ hτ))
    (convex_Icc t₁ t₂) ht₀ ht.1
  have hne : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht.2)
  simp only [slope, vsub_eq_sub, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  rw [inv_mul_le_iff₀ hne]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (mul_comm _ _)

private lemma halfLineConv_tsum_right {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {Cf : ℝ} {u : ℕ → ℝ}
    (hCf : 0 ≤ Cf) (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_b : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf)
    (hg_m : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_b : ∀ n, ∀ y ∈ Icc (0 : ℝ) 1, |g n y| ≤ u n) (hu : Summable u)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Summable (fun n ↦ halfLineConv f (g n) z) ∧
      halfLineConv f (fun y ↦ ∑' n, g n y) z = ∑' n, halfLineConv f (g n) z := by
  refine ⟨Summable.of_norm_bounded (hu.mul_left Cf) fun n ↦
    (Real.norm_eq_abs _).trans_le (abs_halfLineConv_le_of_bdd hCf hf_b (hg_b n) hz), ?_⟩
  simp_rw [halfLineConv_eq_intervalIntegral _ _ hz.1]
  rw [intervalIntegral.integral_congr fun y _ ↦ tsum_mul_left.symm]
  exact (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ Cf * u n)
    (fun n ↦ ((integrableOn_mul_sub_of_aestronglyMeasurable_bdd hf_m (hg_m n) hf_b (hg_b n)
      hz).aestronglyMeasurable).mono_set (uIoc_of_le hz.1 ▸ Ioc_subset_Icc_self))
    (fun n ↦ ae_of_all _ fun y hy ↦ by
      rw [uIoc_of_le hz.1] at hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_b y ⟨hy.1.le, hy.2.trans hz.2⟩)
        (hg_b n (z - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self z hy.1.le).trans hz.2⟩)
        (abs_nonneg _) hCf)
    (ae_of_all _ fun _ _ ↦ hu.mul_left Cf) intervalIntegrable_const
    (ae_of_all _ fun y hy ↦ by
      rw [uIoc_of_le hz.1] at hy
      exact ((Summable.of_norm_bounded hu fun n ↦ (Real.norm_eq_abs _).trans_le
        (hg_b n (z - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self z hy.1.le).trans hz.2⟩)).mul_left
        (f y)).hasSum)).tsum_eq.symm

private lemma eq_zero_of_volterra_hom_bdd {β d : ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) (hd : ∀ x ∈ Icc (0 : ℝ) 1, |d x| ≤ C)
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, d x = halfLineConv β d x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : d x = 0 := by
  have hiter : ∀ m : ℕ, ∀ z ∈ Icc (0 : ℝ) 1, |d z| ≤ C * ((B * z) ^ m / (m ! : ℝ)) := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hd z hz
    | succ m ih =>
      intro z hz
      rw [heq z hz, halfLineConv_comm, halfLineConv_eq_intervalIntegral d β hz.1]
      set K : ℝ := C * B ^ (m + 1) / (m ! : ℝ)
      have hpt : ∀ y ∈ Ioc (0 : ℝ) z, ‖d y * β (z - y)‖ ≤ K * y ^ m := fun y hy ↦ by
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans hz.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc |d y| * |β (z - y)|
            ≤ (C * ((B * y) ^ m / (m ! : ℝ))) * B :=
              mul_le_mul (ih y hy01)
                (hβ (z - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self z hy.1.le).trans hz.2⟩)
                (abs_nonneg _) (mul_nonneg hC (div_nonneg (pow_nonneg (mul_nonneg hB hy01.1) m)
                  (Nat.cast_nonneg _)))
          _ = K * y ^ m := by simp only [K, mul_pow, pow_succ']; ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le hz.1 (Eventually.of_forall hpt)
        ((continuous_const.mul (continuous_pow m)).intervalIntegrable (μ := volume) 0 z)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero m), sub_zero] at hint
      refine hint.trans_eq ?_
      simp only [K, mul_pow, Nat.factorial_succ]; push_cast; field_simp
  have hlim : Tendsto (fun m : ℕ ↦ C * ((B * x) ^ m / (m ! : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.summable_pow_div_factorial (B * x)).tendsto_atTop_zero.const_mul C
  exact abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun m ↦ hiter m x hx)

private noncomputable def rectNeumannTerm (βc : ℝ → ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0, p => -βc p.1 p.2
  | n + 1, p => ∫ y in (0 : ℝ)..p.1, βc y p.2 * rectNeumannTerm βc n (p.1 - y, p.2)

private lemma continuous_rectNeumannTerm {βc : ℝ → ℝ → ℝ} (hβc : Continuous (Function.uncurry βc)) :
    ∀ n : ℕ, Continuous (rectNeumannTerm βc n)
  | 0 => hβc.comp (continuous_fst.prodMk continuous_snd) |>.neg
  | n + 1 => by
    have ih := continuous_rectNeumannTerm hβc n
    let H : (ℝ × ℝ) → ℝ → ℝ := fun p y ↦ βc y p.2 * rectNeumannTerm βc n (p.1 - y, p.2)
    have hH : Continuous H.uncurry :=
      (hβc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
        (ih.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hH continuous_fst

end InternalHelpers

/-! ### 2. Neumann Iterates, Exponential Bounds, Joint Continuity, and Time Differentiability -/

section KernelExistenceAndRegularity

/-- The `n`-th Volterra Neumann iterate `Δk^n` associated with the exact backstepping kernel
operator `exactKernelOp β`. -/
noncomputable def kernelNeumannTerm (β : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  MeasureTheory.iteratedVolterraOp (convKernelCLM β) 0 n (-β)

/-- Function-level definitional equation for `kernelNeumannTerm`. -/
theorem kernelNeumannTerm_def (β : ℝ → ℝ) (n : ℕ) :
    kernelNeumannTerm β n = MeasureTheory.iteratedVolterraOp (convKernelCLM β) 0 n (-β) := by rfl

@[simp]
theorem kernelNeumannTerm_apply (β : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    kernelNeumannTerm β n x =
      MeasureTheory.iteratedVolterraOp (convKernelCLM β) 0 n (-β) x := by rfl

/-- Initial Volterra Neumann iterate `kernelNeumannTerm β 0 x = -β x`. -/
theorem kernelNeumannTerm_zero_apply (β : ℝ → ℝ) (x : ℝ) :
    kernelNeumannTerm β 0 x = -β x := by rfl

/-- Step recursion `kernelNeumannTerm β (n + 1) x = halfLineConv β (kernelNeumannTerm β n) x`
for `0 ≤ x`. -/
theorem kernelNeumannTerm_succ_eq_halfLineConv (β : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    kernelNeumannTerm β (n + 1) x = MeasureTheory.halfLineConv β (kernelNeumannTerm β n) x := by
  rw [kernelNeumannTerm_apply, iteratedVolterraOp_succ,
    volterraOp_convKernelCLM_eq_halfLineConv β _ hx, kernelNeumannTerm_def]

/-- Series representation `exactKernelOp β x = ∑' n, kernelNeumannTerm β n x`. -/
theorem exactKernelOp_eq_tsum_kernelNeumannTerm (β : ℝ → ℝ) (x : ℝ) :
    exactKernelOp β x = ∑' n : ℕ, kernelNeumannTerm β n x := by
  rw [exactKernelOp_apply, volterraNeumannSolution_apply]; rfl

/-- Congruence of `kernelNeumannTerm` on `[0, 1]`. -/
theorem kernelNeumannTerm_congr_Icc {β₁ β₂ : ℝ → ℝ}
    (hβ : EqOn β₁ β₂ (Icc (0 : ℝ) 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelNeumannTerm β₁ n x = kernelNeumannTerm β₂ n x := by
  induction n generalizing x with
  | zero => simp [hβ hx]
  | succ n ih =>
    rw [kernelNeumannTerm_succ_eq_halfLineConv β₁ n hx.1,
      kernelNeumannTerm_succ_eq_halfLineConv β₂ n hx.1]
    exact halfLineConv_congr_Icc hβ (fun _ hy ↦ ih hy) hx

/-- Continuity of `kernelNeumannTerm β n` on `[0, 1]` when `β` is continuous on `[0, 1]`. -/
theorem continuousOn_kernelNeumannTerm {β : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1)) (n : ℕ) :
    ContinuousOn (kernelNeumannTerm β n) (Icc (0 : ℝ) 1) := by
  induction n with
  | zero => exact hβ.neg
  | succ n ih =>
    exact (continuousOn_halfLineConv hβ ih).congr fun _ hx ↦
      kernelNeumannTerm_succ_eq_halfLineConv β n hx.1

/-- Simplex factorial bound on the Volterra Neumann iterates: if `0 ≤ B` and `|β x| ≤ B` on
`[0, 1]`, then `|kernelNeumannTerm β n x| ≤ B ^ (n + 1) * x ^ n / n!` for all `x ∈ [0, 1]`. -/
theorem abs_kernelNeumannTerm_le {β : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelNeumannTerm β n x| ≤ B ^ (n + 1) * x ^ n / (n ! : ℝ) := by
  induction n generalizing x with
  | zero => simpa using hβ x hx
  | succ n ih =>
    rw [kernelNeumannTerm_succ_eq_halfLineConv β n hx.1, halfLineConv_comm,
      halfLineConv_eq_intervalIntegral _ β hx.1]
    set C : ℝ := B ^ (n + 2) / (n ! : ℝ)
    have hpt : ∀ y ∈ Ioc (0 : ℝ) x, ‖kernelNeumannTerm β n y * β (x - y)‖ ≤ C * y ^ n :=
      fun y hy ↦ by
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans hx.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc |kernelNeumannTerm β n y| * |β (x - y)|
            ≤ (B ^ (n + 1) * y ^ n / (n ! : ℝ)) * B :=
              mul_le_mul (ih hy01)
                (hβ (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩)
                (abs_nonneg _) (div_nonneg (mul_nonneg (pow_nonneg hB _) (pow_nonneg hy01.1 _))
                  (Nat.cast_nonneg _))
          _ = C * y ^ n := by simp only [C, pow_succ']; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le hx.1 (Eventually.of_forall hpt)
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 x)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero] at hint
    refine hint.trans_eq ?_
    simp only [C, Nat.factorial_succ]; push_cast; field_simp

private lemma abs_kernelNeumannTerm_le_const {β : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelNeumannTerm β n x| ≤ B * (B ^ n / (n ! : ℝ)) := by
  calc |kernelNeumannTerm β n x|
      ≤ B ^ (n + 1) * x ^ n / (n ! : ℝ) := abs_kernelNeumannTerm_le hB hβ n hx
    _ ≤ B ^ (n + 1) * 1 ^ n / (n ! : ℝ) := by have := hx.1; have := hx.2; gcongr
    _ = B * (B ^ n / (n ! : ℝ)) := by rw [one_pow, pow_succ']; ring

/-- Summability of `n ↦ kernelNeumannTerm β n x` for bounded `β` on `[0, 1]`. -/
theorem summable_kernelNeumannTerm {β : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ y ∈ Icc (0 : ℝ) 1, |β y| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Summable fun n ↦ kernelNeumannTerm β n x := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (B * x)).mul_left B) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_kernelNeumannTerm_le hB hβ n hx).trans_eq ?_
  rw [mul_pow, pow_succ']; ring

/-- Pointwise exponential bound `|exactKernelOp β x| ≤ B * exp (B * x)` on `[0, 1]` when `0 ≤ B`
and `|β| ≤ B` on `[0, 1]`. -/
theorem abs_exactKernelOp_le {β : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |exactKernelOp β x| ≤ B * Real.exp (B * x) := by
  have hmaj : Summable fun n : ℕ ↦ B * ((B * x) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (B * x)).mul_left B
  have hbd : ∀ n : ℕ, ‖kernelNeumannTerm β n x‖ ≤ B * ((B * x) ^ n / (n ! : ℝ)) := fun n ↦
    (Real.norm_eq_abs _).trans_le ((abs_kernelNeumannTerm_le hB hβ n hx).trans_eq
      (by rw [mul_pow, pow_succ']; ring))
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
  rw [exactKernelOp_eq_tsum_kernelNeumannTerm, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, kernelNeumannTerm β n x‖
      ≤ ∑' n : ℕ, ‖kernelNeumannTerm β n x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, B * ((B * x) ^ n / (n ! : ℝ)) := hnorm.tsum_le_tsum hbd hmaj
    _ = B * Real.exp (B * x) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Uniform exponential bound `|exactKernelOp β x| ≤ B * exp B` on `[0, 1]`. -/
theorem abs_exactKernelOp_le_exp {β : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |exactKernelOp β x| ≤ B * Real.exp B :=
  (abs_exactKernelOp_le hB hβ hx).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) hB)

/-- Grönwall–Volterra derivation of `|exactKernelOp β x| ≤ B * exp (B * x)` on `[0, 1]` for
continuous `β` via `MeasureTheory.IsVolterraSecondKindSolutionOn.norm_le_exp`. -/
theorem abs_exactKernelOp_le_of_continuousOn {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1)) {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |exactKernelOp β x| ≤ B * Real.exp (B * x) := by
  have hsol : IsVolterraSecondKindSolutionOn (convKernelCLM (clamp01 β)) 0 1
      (-β) (exactKernelOp β) := by
    rw [isVolterraSecondKindSolutionOn_convKernelCLM_iff]
    refine ⟨continuousOn_exactKernelOp hβ_cont, fun y hy ↦ ?_⟩
    rw [halfLineConv_congr_Icc clamp01_eqOn (fun _ _ ↦ rfl) hy]
    simp only [Pi.neg_apply]; linarith [exactKernelOp_eq hβ_cont hy]
  simpa [Real.norm_eq_abs, sub_zero] using
    hsol.norm_le_exp (continuousOn_convKernelCLM_clamp01 hβ_cont)
      (fun t _ s _ ↦ opNorm_convKernelCLM_clamp01_le hB hβ t s) hβ_cont.neg hx
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hβ s ⟨hs.1, hs.2.trans hx.2⟩)

/-- Joint continuity of `(x, t) ↦ exactKernelOp (fun y ↦ β y t) x` on `[0, 1] × [t₁, t₂]`. -/
theorem continuousOn_exactKernelOp_prod {β : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ exactKernelOp (fun x ↦ β x p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  by_cases ht : t₁ ≤ t₂
  · let βc : ℝ → ℝ → ℝ := fun x t ↦
      β (Set.projIcc (0 : ℝ) 1 zero_le_one x) (Set.projIcc t₁ t₂ ht t)
    have hmap : Continuous (fun p : ℝ × ℝ ↦
        ((Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), (Set.projIcc t₁ t₂ ht p.2 : ℝ))) :=
      (continuous_subtype_val.comp continuous_projIcc).prodMap
        (continuous_subtype_val.comp continuous_projIcc)
    have hβc_cont : Continuous (Function.uncurry βc) :=
      hβ.comp_continuous hmap fun p ↦
        ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one p.1).2, (Set.projIcc t₁ t₂ ht p.2).2⟩
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hβ
    set B : ℝ := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    have hβc_bdd : ∀ x t, |βc x t| ≤ B := fun x t ↦ by
      have h0 := hB₀ (Set.projIcc (0 : ℝ) 1 zero_le_one x, Set.projIcc t₁ t₂ ht t)
        ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one x).2, (Set.projIcc t₁ t₂ ht t).2⟩
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left B₀ 0)
    have hG_eq : ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        rectNeumannTerm βc n (x, t) = kernelNeumannTerm (fun y ↦ βc y t) n x := by
      intro n
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro x hx t
        rw [rectNeumannTerm, kernelNeumannTerm_succ_eq_halfLineConv _ n hx.1,
          halfLineConv_eq_intervalIntegral _ _ hx.1]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hx.1] at hy
        dsimp only
        rw [ih (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩ t]
    have hunif : TendstoUniformlyOn
        (fun N p ↦ ∑ n ∈ Finset.range N, rectNeumannTerm βc n p)
        (fun p ↦ ∑' n : ℕ, rectNeumannTerm βc n p) atTop (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
      tendstoUniformlyOn_tsum_nat ((Real.summable_pow_div_factorial B).mul_left B) fun n p hp ↦ by
        rw [Real.norm_eq_abs, hG_eq n p.1 hp.1 p.2]
        exact abs_kernelNeumannTerm_le_const hB (fun y _ ↦ hβc_bdd y p.2) n hp.1
    refine (hunif.continuousOn (Frequently.of_forall fun _ ↦
      continuousOn_finsetSum _ fun n _ ↦
        (continuous_rectNeumannTerm hβc_cont n).continuousOn)).congr fun p hp ↦ ?_
    rw [exactKernelOp_eq_tsum_kernelNeumannTerm]
    refine tsum_congr fun n ↦ ?_
    rw [hG_eq n p.1 hp.1 p.2]
    exact kernelNeumannTerm_congr_Icc
      (fun y hy ↦ by simp [βc, Set.projIcc_of_mem zero_le_one hy, Set.projIcc_of_mem ht hp.2])
      n hp.1
  · rw [Icc_eq_empty ht, prod_empty]
    exact continuousOn_empty _

/-- Joint continuity of `(x, t) ↦ exactKernelOp (fun y ↦ β y t) x` on `[0, 1] × [0, ∞)`. -/
theorem continuousOn_exactKernelOp_prod_Ici {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ exactKernelOp (fun x ↦ β x p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  intro p hp
  have hp2 : 0 ≤ p.2 := hp.2
  set T : ℝ := p.2 + 1
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    Set.prod_mono Subset.rfl Icc_subset_Ici_self
  have hc := continuousOn_exactKernelOp_prod (hβ.mono hsub) p ⟨hp.1, hp2, by dsimp [T]; linarith⟩
  refine hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Set.univ ×ˢ Iio T,
    isOpen_univ.prod isOpen_Iio, ⟨trivial, by change p.2 < T; dsimp [T]; linarith⟩, ?_⟩)
  rintro ⟨x, t⟩ ⟨⟨_, ht_lt⟩, ⟨hx, ht_ge⟩⟩
  exact ⟨hx, ht_ge, le_of_lt ht_lt⟩

/-- Existence, uniqueness, joint continuity, and uniform exponential bound for the space-time
Volterra kernel equation `k(x, t) - (β(·, t) * k(·, t))(x) + β(x, t) = 0` on
`[0, 1] × [0, ∞)`. -/
theorem existsUnique_exactKernelOp_spaceTime {β : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ exactKernelOp (fun y ↦ β y p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      exactKernelOp (fun y ↦ β y t) x -
        halfLineConv (fun y ↦ β y t) (exactKernelOp (fun y ↦ β y t)) x + β x t = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |exactKernelOp (fun y ↦ β y t) x| ≤ B * Real.exp B) ∧
    (∀ k : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        k x t - halfLineConv (fun y ↦ β y t) (fun y ↦ k y t) x + β x t = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, k x t = exactKernelOp (fun y ↦ β y t) x) :=
  ⟨continuousOn_exactKernelOp_prod_Ici hβ_cont,
    fun _ hx _ ht ↦ exactKernelOp_eq (intervalIntegral.continuousOn_slice_left hβ_cont ht) hx,
    fun _ hx t ht ↦ abs_exactKernelOp_le_exp hB (fun y hy ↦ hβ_bdd y hy t ht) hx,
    fun _ hk_cont hk_eq _ hx t ht ↦ eqOn_exactKernelOp_of_eq
      (intervalIntegral.continuousOn_slice_left hβ_cont ht)
      (intervalIntegral.continuousOn_slice_left hk_cont ht)
      (fun y hy ↦ hk_eq y hy t ht) hx⟩

/-- Formal time-derivative iterate `Δk_t^n` of the Volterra Neumann series, defined recursively
by `Δk_t^0 = -β₁` and `Δk_t^{n+1} = β₁ * Δk^n + β₀ * Δk_t^n`. -/
noncomputable def kernelNeumannDerivTerm (β₀ β₁ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => -β₁
  | n + 1 => fun x ↦
      MeasureTheory.halfLineConv β₁ (kernelNeumannTerm β₀ n) x +
        MeasureTheory.halfLineConv β₀ (kernelNeumannDerivTerm β₀ β₁ n) x

/-- Recursive definitional characterization of `kernelNeumannDerivTerm`. -/
theorem kernelNeumannDerivTerm_def (β₀ β₁ : ℝ → ℝ) (n : ℕ) :
    kernelNeumannDerivTerm β₀ β₁ n = Nat.rec (-β₁)
      (fun m ih x ↦ MeasureTheory.halfLineConv β₁ (kernelNeumannTerm β₀ m) x +
        MeasureTheory.halfLineConv β₀ ih x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [kernelNeumannDerivTerm, ih]

@[simp]
theorem kernelNeumannDerivTerm_zero (β₀ β₁ : ℝ → ℝ) (x : ℝ) :
    kernelNeumannDerivTerm β₀ β₁ 0 x = -β₁ x := by rfl

@[simp]
theorem kernelNeumannDerivTerm_succ (β₀ β₁ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    kernelNeumannDerivTerm β₀ β₁ (n + 1) x =
      MeasureTheory.halfLineConv β₁ (kernelNeumannTerm β₀ n) x +
        MeasureTheory.halfLineConv β₀ (kernelNeumannDerivTerm β₀ β₁ n) x := by rfl

private lemma aestronglyMeasurable_kernelNeumannDerivTerm {β₀ β₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict (Icc (0 : ℝ) 1))) (n : ℕ) :
    AEStronglyMeasurable (kernelNeumannDerivTerm β₀ β₁ n)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  induction n with
  | zero => exact hβ₁.neg
  | succ n ih =>
    exact (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβ₁
      ((continuousOn_kernelNeumannTerm hβ₀ n).aestronglyMeasurable measurableSet_Icc)).add
      (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable
        (hβ₀.aestronglyMeasurable measurableSet_Icc) ih)

/-- Continuity of `kernelNeumannDerivTerm β₀ β₁ n` on `[0, 1]` when `β₀, β₁` are continuous on
`[0, 1]`. -/
theorem continuousOn_kernelNeumannDerivTerm {β₀ β₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1)) (n : ℕ) :
    ContinuousOn (kernelNeumannDerivTerm β₀ β₁ n) (Icc (0 : ℝ) 1) := by
  induction n with
  | zero => exact hβ₁.neg
  | succ n ih =>
    exact (continuousOn_halfLineConv hβ₁ (continuousOn_kernelNeumannTerm hβ₀ n)).add
      (continuousOn_halfLineConv hβ₀ ih)

/-- Simplex factorial bound on the differentiated Volterra Neumann iterates: if `0 ≤ B`,
`|β₀ x| ≤ B`, and `|β₁ x| ≤ Bt` on `[0, 1]`, then
`|kernelNeumannDerivTerm β₀ β₁ n x| ≤ (n + 1) * B ^ n * Bt * x ^ n / n!` on `[0, 1]`. -/
theorem abs_kernelNeumannDerivTerm_le {β₀ β₁ : ℝ → ℝ} {B Bt : ℝ} (hB : 0 ≤ B)
    (hβ₀ : ∀ x ∈ Icc (0 : ℝ) 1, |β₀ x| ≤ B) (hβ₁ : ∀ x ∈ Icc (0 : ℝ) 1, |β₁ x| ≤ Bt)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelNeumannDerivTerm β₀ β₁ n x| ≤ (n + 1 : ℝ) * B ^ n * Bt * x ^ n / (n ! : ℝ) := by
  have hBt : 0 ≤ Bt := (abs_nonneg (β₁ 0)).trans (hβ₁ 0 ⟨le_rfl, zero_le_one⟩)
  induction n generalizing x with
  | zero => simpa using hβ₁ x hx
  | succ n ih =>
    rw [kernelNeumannDerivTerm_succ]
    set C₁ : ℝ := B ^ (n + 1) * Bt / (n ! : ℝ)
    set C₂ : ℝ := (n + 1 : ℝ) * B ^ (n + 1) * Bt / (n ! : ℝ)
    have hb₁ : |halfLineConv β₁ (kernelNeumannTerm β₀ n) x| ≤
        C₁ * (x ^ (n + 1) / (n + 1 : ℝ)) := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ β₁ hx.1]
      have hpt : ∀ y ∈ Ioc (0 : ℝ) x, ‖kernelNeumannTerm β₀ n y * β₁ (x - y)‖ ≤ C₁ * y ^ n :=
        fun y hy ↦ by
          have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans hx.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          calc |kernelNeumannTerm β₀ n y| * |β₁ (x - y)|
              ≤ (B ^ (n + 1) * y ^ n / (n ! : ℝ)) * Bt :=
                mul_le_mul (abs_kernelNeumannTerm_le hB hβ₀ n hy01)
                  (hβ₁ (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩)
                  (abs_nonneg _) (div_nonneg (mul_nonneg (pow_nonneg hB _) (pow_nonneg hy01.1 _))
                    (Nat.cast_nonneg _))
            _ = C₁ * y ^ n := by simp only [C₁]; ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le hx.1 (Eventually.of_forall hpt)
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 x)
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero] at hint
    have hb₂ : |halfLineConv β₀ (kernelNeumannDerivTerm β₀ β₁ n) x| ≤
        C₂ * (x ^ (n + 1) / (n + 1 : ℝ)) := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ β₀ hx.1]
      have hpt : ∀ y ∈ Ioc (0 : ℝ) x,
          ‖kernelNeumannDerivTerm β₀ β₁ n y * β₀ (x - y)‖ ≤ C₂ * y ^ n := fun y hy ↦ by
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans hx.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc |kernelNeumannDerivTerm β₀ β₁ n y| * |β₀ (x - y)|
            ≤ ((n + 1 : ℝ) * B ^ n * Bt * y ^ n / (n ! : ℝ)) * B :=
              mul_le_mul (ih hy01)
                (hβ₀ (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩)
                (abs_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg
                  (mul_nonneg (by positivity) (pow_nonneg hB _)) hBt) (pow_nonneg hy01.1 _))
                  (Nat.cast_nonneg _))
          _ = C₂ * y ^ n := by simp only [C₂, pow_succ']; ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le hx.1 (Eventually.of_forall hpt)
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 x)
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero] at hint
    refine (abs_add_le _ _).trans ((add_le_add hb₁ hb₂).trans_eq ?_)
    simp only [C₁, C₂, Nat.factorial_succ]; push_cast; field_simp; ring

private lemma abs_kernelNeumannDerivTerm_le_majorant {β₀ β₁ : ℝ → ℝ} {B Bt : ℝ} (hB : 0 ≤ B)
    (hβ₀ : ∀ x ∈ Icc (0 : ℝ) 1, |β₀ x| ≤ B) (hβ₁ : ∀ x ∈ Icc (0 : ℝ) 1, |β₁ x| ≤ Bt)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelNeumannDerivTerm β₀ β₁ n x| ≤ Bt * ((2 * B) ^ n / (n ! : ℝ)) := by
  have hBt : 0 ≤ Bt := (abs_nonneg (β₁ 0)).trans (hβ₁ 0 ⟨le_rfl, zero_le_one⟩)
  calc |kernelNeumannDerivTerm β₀ β₁ n x|
      ≤ (n + 1 : ℝ) * B ^ n * Bt * x ^ n / (n ! : ℝ) :=
        abs_kernelNeumannDerivTerm_le hB hβ₀ hβ₁ n hx
    _ ≤ (2 : ℝ) ^ n * B ^ n * Bt * 1 ^ n / (n ! : ℝ) := by
        have := nat_succ_le_two_pow n; have := hx.1; have := hx.2; gcongr
    _ = Bt * ((2 * B) ^ n / (n ! : ℝ)) := by rw [one_pow, mul_pow]; ring

private lemma tsum_kernelNeumannDerivTerm_eq_kernelDerivOp_of_aestronglyMeasurable
    {β₀ β₁ : ℝ → ℝ} {B Bt : ℝ} (hB : 0 ≤ B)
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₁_meas : AEStronglyMeasurable β₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hβ₀ : ∀ x ∈ Icc (0 : ℝ) 1, |β₀ x| ≤ B) (hβ₁ : ∀ x ∈ Icc (0 : ℝ) 1, |β₁ x| ≤ Bt)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑' n : ℕ, kernelNeumannDerivTerm β₀ β₁ n x) = kernelDerivOp β₀ β₁ x := by
  let μ01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hBt : 0 ≤ Bt := (abs_nonneg (β₁ 0)).trans (hβ₁ 0 ⟨le_rfl, zero_le_one⟩)
  let kt : ℝ → ℝ := fun z ↦ ∑' n : ℕ, kernelNeumannDerivTerm β₀ β₁ n z
  have hmaj : Summable fun n : ℕ ↦ Bt * ((2 * B) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * B)).mul_left Bt
  have hsum_kt : ∀ z ∈ Icc (0 : ℝ) 1, Summable fun n ↦ kernelNeumannDerivTerm β₀ β₁ n z :=
    fun z hz ↦ Summable.of_norm_bounded hmaj fun n ↦
      (Real.norm_eq_abs _).trans_le (abs_kernelNeumannDerivTerm_le_majorant hB hβ₀ hβ₁ n hz)
  have hkt_bdd : ∀ z ∈ Icc (0 : ℝ) 1, |kt z| ≤ Bt * Real.exp (2 * B) := fun z hz ↦ by
    have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (Real.norm_eq_abs _).trans_le
        (abs_kernelNeumannDerivTerm_le_majorant hB hβ₀ hβ₁ n hz)) hmaj
    calc |kt z| ≤ ∑' n : ℕ, ‖kernelNeumannDerivTerm β₀ β₁ n z‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hn)
      _ ≤ ∑' n : ℕ, Bt * ((2 * B) ^ n / (n ! : ℝ)) :=
          hn.tsum_le_tsum (fun n ↦ (Real.norm_eq_abs _).trans_le
            (abs_kernelNeumannDerivTerm_le_majorant hB hβ₀ hβ₁ n hz)) hmaj
      _ = Bt * Real.exp (2 * B) := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hβ₀_m : AEStronglyMeasurable β₀ μ01 := hβ₀_cont.aestronglyMeasurable measurableSet_Icc
  have hkt_eq : ∀ z ∈ Icc (0 : ℝ) 1,
      kt z - halfLineConv β₀ kt z + β₁ z - halfLineConv β₁ (exactKernelOp β₀) z = 0 := fun z hz ↦ by
    obtain ⟨hs₁, hconv₁⟩ := halfLineConv_tsum_right hBt hβ₁_meas hβ₁
      (fun n ↦ (continuousOn_kernelNeumannTerm hβ₀_cont n).aestronglyMeasurable measurableSet_Icc)
      (fun n w hw ↦ abs_kernelNeumannTerm_le_const hB hβ₀ n hw)
      ((Real.summable_pow_div_factorial B).mul_left B) hz
    obtain ⟨hs₂, hconv₂⟩ := halfLineConv_tsum_right hB hβ₀_m hβ₀
      (aestronglyMeasurable_kernelNeumannDerivTerm hβ₀_cont hβ₁_meas)
      (fun n w hw ↦ abs_kernelNeumannDerivTerm_le_majorant hB hβ₀ hβ₁ n hw) hmaj hz
    rw [← funext (exactKernelOp_eq_tsum_kernelNeumannTerm β₀)] at hconv₁
    have hsplit : kt z = -β₁ z + (halfLineConv β₁ (exactKernelOp β₀) z + halfLineConv β₀ kt z) := by
      change (∑' n : ℕ, kernelNeumannDerivTerm β₀ β₁ n z) = _
      rw [(hsum_kt z hz).tsum_eq_zero_add, kernelNeumannDerivTerm_zero]
      simp_rw [kernelNeumannDerivTerm_succ]
      rw [hs₁.tsum_add hs₂, ← hconv₁, ← hconv₂]
    linarith
  have hk₀_cont := continuousOn_exactKernelOp hβ₀_cont
  have hk₀_m : AEStronglyMeasurable (exactKernelOp β₀) μ01 :=
    hk₀_cont.aestronglyMeasurable measurableSet_Icc
  set Kbar : ℝ := B * Real.exp B
  have hk₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp β₀ y| ≤ Kbar :=
    fun y hy ↦ abs_exactKernelOp_le_exp hB hβ₀ hy
  have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβ₁_meas hk₀_m
  have hc_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |halfLineConv β₁ (exactKernelOp β₀) y| ≤ Bt * Kbar :=
    fun y hy ↦ abs_halfLineConv_le_of_bdd hBt hβ₁ hk₀_bdd hy
  have hcc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hc_m hk₀_m
  have hcc_bdd : ∀ y ∈ Icc (0 : ℝ) 1,
      |halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) y| ≤
        (Bt * Kbar) * Kbar :=
    fun y hy ↦ abs_halfLineConv_le_of_bdd (mul_nonneg hBt (by positivity)) hc_bdd hk₀_bdd hy
  have hk₁_m : AEStronglyMeasurable (kernelDerivOp β₀ β₁) μ01 := by
    rw [kernelDerivOp_def, show (fun x ↦ -β₁ x + 2 * halfLineConv β₁ (exactKernelOp β₀) x -
          halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x) =
        (-β₁ + fun x ↦ 2 * halfLineConv β₁ (exactKernelOp β₀) x) -
          halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) from rfl]
    exact (hβ₁_meas.neg.add (hc_m.const_mul 2)).sub hcc_m
  have hk₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1,
      |kernelDerivOp β₀ β₁ y| ≤ Bt + 2 * (Bt * Kbar) + (Bt * Kbar) * Kbar := fun y hy ↦ by
    rw [kernelDerivOp_apply]
    have htri₁ := abs_sub (-β₁ y + 2 * halfLineConv β₁ (exactKernelOp β₀) y)
      (halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) y)
    have htri₂ := abs_add_le (-β₁ y) (2 * halfLineConv β₁ (exactKernelOp β₀) y)
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri₂
    linarith [hβ₁ y hy, hc_bdd y hy, hcc_bdd y hy]
  have hk₁_eq : ∀ z ∈ Icc (0 : ℝ) 1,
      kernelDerivOp β₀ β₁ z - halfLineConv β₀ (kernelDerivOp β₀ β₁) z + β₁ z -
        halfLineConv β₁ (exactKernelOp β₀) z = 0 := fun z hz ↦ by
    have hc2_bdd : ∀ y ∈ Icc (0 : ℝ) 1,
        |2 * halfLineConv β₁ (exactKernelOp β₀) y| ≤ 2 * (Bt * Kbar) := fun y hy ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hc_bdd y hy) (by norm_num)
    have hsum2_bdd : ∀ y ∈ Icc (0 : ℝ) 1,
        |(-β₁ + fun x ↦ 2 * halfLineConv β₁ (exactKernelOp β₀) x) y| ≤
          Bt + 2 * (Bt * Kbar) := fun y hy ↦
      (abs_add_le (-β₁ y) _).trans (add_le_add (by simpa using hβ₁ y hy) (hc2_bdd y hy))
    have ha := halfLineConv_add_right_of_bdd hβ₀_m hβ₁_meas.neg (hc_m.const_mul 2) hβ₀
      (fun y hy ↦ by simpa using hβ₁ y hy) hc2_bdd hz
    have h2 : halfLineConv β₀ (kernelDerivOp β₀ β₁) z =
        -halfLineConv β₀ β₁ z + 2 * halfLineConv β₀ (halfLineConv β₁ (exactKernelOp β₀)) z -
          halfLineConv β₀ (halfLineConv (halfLineConv β₁ (exactKernelOp β₀))
            (exactKernelOp β₀)) z := by
      rw [kernelDerivOp_def, show (fun x ↦ -β₁ x + 2 * halfLineConv β₁ (exactKernelOp β₀) x -
            halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x) =
          (-β₁ + fun x ↦ 2 * halfLineConv β₁ (exactKernelOp β₀) x) -
            halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) from rfl,
        halfLineConv_sub_right_of_bdd hβ₀_m (hβ₁_meas.neg.add (hc_m.const_mul 2)) hcc_m hβ₀
          hsum2_bdd hcc_bdd hz,
        ha, halfLineConv_neg_right, halfLineConv_mul_const]
    have hassoc₁ : halfLineConv β₀ (halfLineConv β₁ (exactKernelOp β₀)) z =
        halfLineConv β₁ (halfLineConv β₀ (exactKernelOp β₀)) z := by
      rw [← halfLineConv_assoc_of_aestronglyMeasurable_bdd hβ₀_m hβ₁_meas hk₀_m hβ₀ hβ₁ hk₀_bdd hz,
        funext (halfLineConv_comm β₀ β₁),
        halfLineConv_assoc_of_aestronglyMeasurable_bdd hβ₁_meas hβ₀_m hk₀_m hβ₁ hβ₀ hk₀_bdd hz]
    have hassoc₂ : halfLineConv β₀
        (halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀)) z =
        halfLineConv (halfLineConv β₁ (exactKernelOp β₀))
          (halfLineConv β₀ (exactKernelOp β₀)) z := by
      rw [← halfLineConv_assoc_of_aestronglyMeasurable_bdd hβ₀_m hc_m hk₀_m hβ₀ hc_bdd hk₀_bdd hz,
        funext (halfLineConv_comm β₀ (halfLineConv β₁ (exactKernelOp β₀))),
        halfLineConv_assoc_of_aestronglyMeasurable_bdd hc_m hβ₀_m hk₀_m hc_bdd hβ₀ hk₀_bdd hz]
    have hker : EqOn (halfLineConv β₀ (exactKernelOp β₀)) (exactKernelOp β₀ + β₀) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ by simp only [Pi.add_apply]; linarith [exactKernelOp_eq hβ₀_cont hy]
    rw [h2, hassoc₂, halfLineConv_congr_Icc (fun _ _ ↦ rfl) hker hz,
      halfLineConv_add_right_of_bdd hc_m hk₀_m hβ₀_m hc_bdd hk₀_bdd hβ₀ hz,
      halfLineConv_comm (halfLineConv β₁ (exactKernelOp β₀)) β₀, hassoc₁,
      halfLineConv_congr_Icc (fun _ _ ↦ rfl) hker hz,
      halfLineConv_add_right_of_bdd hβ₁_meas hk₀_m hβ₀_m hβ₁ hk₀_bdd hβ₀ hz,
      halfLineConv_comm β₁ β₀, kernelDerivOp_apply]
    ring
  exact sub_eq_zero.mp <| eq_zero_of_volterra_hom_bdd (d := kt - kernelDerivOp β₀ β₁)
    hB (by positivity : 0 ≤ Bt * Real.exp (2 * B) + (Bt + 2 * (Bt * Kbar) + (Bt * Kbar) * Kbar))
    hβ₀ (fun z hz ↦ (abs_sub _ _).trans (add_le_add (hkt_bdd z hz) (hk₁_bdd z hz)))
    (fun z hz ↦ by
      have hsub := halfLineConv_sub_right_of_bdd hβ₀_m
        (aestronglyMeasurable_of_tendsto_ae atTop
          (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ ↦
            aestronglyMeasurable_kernelNeumannDerivTerm hβ₀_cont hβ₁_meas n)
          (ae_restrict_of_forall_mem measurableSet_Icc fun w hw ↦ by
            simpa only [Finset.sum_apply] using (hsum_kt w hw).hasSum.tendsto_sum_nat))
        hk₁_m hβ₀ hkt_bdd hk₁_bdd hz
      simp only [Pi.sub_apply] at hsub ⊢
      linarith [hkt_eq z hz, hk₁_eq z hz]) hx

private lemma hasDerivWithinAt_kernelNeumannTerm_time_Icc {β βt : ℝ → ℝ → ℝ} {B Bt T : ℝ}
    (hB : 0 ≤ B)
    (hβ_cont : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun x ↦ β x t) (Icc (0 : ℝ) 1))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s ↦ β x s) (βt x t) (Icc (0 : ℝ) T) t)
    (hβt_meas : ∀ t ∈ Icc (0 : ℝ) T,
      AEStronglyMeasurable (fun x ↦ βt x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβt_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    (n : ℕ) {x t₀ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht₀ : t₀ ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ kernelNeumannTerm (fun y ↦ β y s) n x)
      (kernelNeumannDerivTerm (fun y ↦ β y t₀) (fun y ↦ βt y t₀) n x) (Icc (0 : ℝ) T) t₀ := by
  have hBt : 0 ≤ Bt := (abs_nonneg (βt 0 t₀)).trans (hβt_bdd 0 ⟨le_rfl, zero_le_one⟩ t₀ ht₀)
  induction n generalizing x t₀ with
  | zero => exact (hβ_deriv x hx t₀ ht₀).neg
  | succ n ih =>
    let F : ℝ → ℝ → ℝ := fun s y ↦ β y s * kernelNeumannTerm (fun z ↦ β z s) n (x - y)
    let Ft : ℝ → ℝ → ℝ := fun s y ↦
      βt y s * kernelNeumannTerm (fun z ↦ β z s) n (x - y) +
        β y s * kernelNeumannDerivTerm (fun z ↦ β z s) (fun z ↦ βt z s) n (x - y)
    have hFt_int₁ : IntegrableOn
        (fun y ↦ βt y t₀ * kernelNeumannTerm (fun z ↦ β z t₀) n (x - y)) (Icc (0 : ℝ) x) :=
      integrableOn_mul_sub_of_aestronglyMeasurable_bdd (hβt_meas t₀ ht₀)
        ((continuousOn_kernelNeumannTerm (hβ_cont t₀ ht₀) n).aestronglyMeasurable measurableSet_Icc)
        (fun y hy ↦ hβt_bdd y hy t₀ ht₀)
        (fun y hy ↦ abs_kernelNeumannTerm_le_const hB (fun z hz ↦ hβ_bdd z hz t₀ ht₀) n hy) hx
    have hFt_int₂ : IntegrableOn
        (fun y ↦ β y t₀ * kernelNeumannDerivTerm (fun z ↦ β z t₀) (fun z ↦ βt z t₀) n (x - y))
        (Icc (0 : ℝ) x) :=
      integrableOn_mul_sub_of_aestronglyMeasurable_bdd
        ((hβ_cont t₀ ht₀).aestronglyMeasurable measurableSet_Icc)
        (aestronglyMeasurable_kernelNeumannDerivTerm (hβ_cont t₀ ht₀) (hβt_meas t₀ ht₀) n)
        (fun y hy ↦ hβ_bdd y hy t₀ ht₀)
        (fun y hy ↦ abs_kernelNeumannDerivTerm_le_majorant hB
          (fun z hz ↦ hβ_bdd z hz t₀ ht₀) (fun z hz ↦ hβt_bdd z hz t₀ ht₀) n hy) hx
    have hdom := hasDerivWithinAt_setIntegral_Icc_of_dominated (F := F) (Ft := Ft)
      (M := Bt * (B * (B ^ n / (n ! : ℝ))) + B * (Bt * ((2 * B) ^ n / (n ! : ℝ))))
      ht₀ (fun s hs ↦ integrableOn_mul_sub_of_continuousOn (hβ_cont s hs)
        (continuousOn_kernelNeumannTerm (hβ_cont s hs) n) hx)
      (fun y hy s hs ↦ (hβ_deriv y ⟨hy.1, hy.2.trans hx.2⟩ s hs).mul
        (ih ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩ hs))
      (fun y hy s hs ↦ by
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
        have hxy01 : x - y ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hβt_bdd y hy01 s hs)
            (abs_kernelNeumannTerm_le_const hB (fun z hz ↦ hβ_bdd z hz s hs) n hxy01)
            (abs_nonneg _) hBt
        · rw [abs_mul]
          exact mul_le_mul (hβ_bdd y hy01 s hs)
            (abs_kernelNeumannDerivTerm_le_majorant hB
              (fun z hz ↦ hβ_bdd z hz s hs) (fun z hz ↦ hβt_bdd z hz s hs) n hxy01)
            (abs_nonneg _) hB)
    have hfun_eq : (fun s ↦ kernelNeumannTerm (fun y ↦ β y s) (n + 1) x) =
        fun s ↦ ∫ y in Icc (0 : ℝ) x, F s y := funext fun s ↦ by
      rw [kernelNeumannTerm_succ_eq_halfLineConv _ n hx.1, halfLineConv_apply]
    have hval_eq : ∫ y in Icc (0 : ℝ) x, Ft t₀ y =
        kernelNeumannDerivTerm (fun y ↦ β y t₀) (fun y ↦ βt y t₀) (n + 1) x := by
      dsimp only [Ft]
      rw [integral_add hFt_int₁ hFt_int₂, ← halfLineConv_apply, ← halfLineConv_apply,
        kernelNeumannDerivTerm_succ]
    rw [hfun_eq, ← hval_eq]
    exact hdom

/-- Relative time differentiability of `s ↦ exactKernelOp (fun y ↦ β y s) x` within `[0, ∞)`
for `AEStronglyMeasurable` spatial slices of `βt` (requiring zero continuity of `βt` in `t`). -/
theorem hasDerivWithinAt_exactKernelOp_time_of_aestronglyMeasurable {β βt : ℝ → ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ β x s) (βt x t) (Ici (0 : ℝ)) t)
    (hβt_meas : ∀ t ≥ 0, AEStronglyMeasurable (fun x ↦ βt x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ exactKernelOp (fun y ↦ β y s) x)
      (kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t) x) (Ici (0 : ℝ)) t := by
  set T : ℝ := t + 1
  obtain ⟨Bt, hBt⟩ := hβt_bdd T (by dsimp [T]; linarith)
  have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨ht, by dsimp [T]; linarith⟩
  have hslice_cont : ∀ s ∈ Icc (0 : ℝ) T, ContinuousOn (fun y ↦ β y s) (Icc (0 : ℝ) 1) :=
    fun s hs ↦ intervalIntegral.continuousOn_slice_left hβ_cont hs.1
  have hd_tsum := hasDerivWithinAt_tsum_Icc (u := fun n ↦ Bt * ((2 * B) ^ n / (n ! : ℝ)))
    ht_mem ((Real.summable_pow_div_factorial (2 * B)).mul_left Bt)
    (fun s hs ↦ summable_kernelNeumannTerm hB (fun y hy ↦ hβ_bdd y hy s hs.1) hx)
    (fun n s hs ↦ hasDerivWithinAt_kernelNeumannTerm_time_Icc hB hslice_cont
      (fun y hy τ hτ ↦ hβ_bdd y hy τ hτ.1)
      (fun y hy τ hτ ↦ (hβ_deriv y hy τ hτ.1).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ hβt_meas τ hτ.1) hBt n hx hs)
    (fun n s hs ↦ abs_kernelNeumannDerivTerm_le_majorant hB
      (fun y hy ↦ hβ_bdd y hy s hs.1) (fun y hy ↦ hBt y hy s hs) n hx)
  simp_rw [← exactKernelOp_eq_tsum_kernelNeumannTerm] at hd_tsum
  rw [tsum_kernelNeumannDerivTerm_eq_kernelDerivOp_of_aestronglyMeasurable hB
    (hslice_cont t ht_mem) (hβt_meas t ht) (fun y hy ↦ hβ_bdd y hy t ht)
    (fun y hy ↦ hBt y hy t ht_mem) hx] at hd_tsum
  exact hd_tsum.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio,
    by change t < T; dsimp [T]; linarith, fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩⟩)

/-- Two-sided time differentiability of `s ↦ exactKernelOp (fun y ↦ β y s) x` at `t > 0` for
`AEStronglyMeasurable` spatial slices of `βt`. -/
theorem hasDerivAt_exactKernelOp_time_of_aestronglyMeasurable {β βt : ℝ → ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ β x s) (βt x t) (Ici (0 : ℝ)) t)
    (hβt_meas : ∀ t ≥ 0, AEStronglyMeasurable (fun x ↦ βt x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ exactKernelOp (fun y ↦ β y s) x)
      (kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t) x) t :=
  (hasDerivWithinAt_exactKernelOp_time_of_aestronglyMeasurable hB hβ_cont hβ_bdd hβ_deriv
    hβt_meas hβt_bdd hx ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Relative time differentiability of `s ↦ exactKernelOp (fun y ↦ β y s) x` within `[0, ∞)`
for `t ≥ 0`, identifying the derivative with `kernelDerivOp`. -/
theorem hasDerivWithinAt_exactKernelOp_time {β βt : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivAt (fun s ↦ β x s) (βt x t) t)
    (hβt_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ βt x t) (Icc (0 : ℝ) 1))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ exactKernelOp (fun y ↦ β y s) x)
      (kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t) x) (Ici (0 : ℝ)) t :=
  hasDerivWithinAt_exactKernelOp_time_of_aestronglyMeasurable hB hβ_cont hβ_bdd
    (fun y hy s hs ↦ (hβ_deriv y hy s hs).hasDerivWithinAt)
    (fun s hs ↦ (hβt_cont s hs).aestronglyMeasurable measurableSet_Icc) hβt_bdd hx ht

/-- Two-sided time differentiability of `s ↦ exactKernelOp (fun y ↦ β y s) x` at `t > 0`,
identifying the time derivative with `kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t) x`. -/
theorem hasDerivAt_exactKernelOp_time {β βt : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivAt (fun s ↦ β x s) (βt x t) t)
    (hβt_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ βt x t) (Icc (0 : ℝ) 1))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ exactKernelOp (fun y ↦ β y s) x)
      (kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t) x) t :=
  (hasDerivWithinAt_exactKernelOp_time hB hβ_cont hβ_bdd hβ_deriv hβt_cont hβt_bdd
    hx ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma abs_kernelDerivRem_le_of_sq {β₀ β₁ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ B)
    (hβ₁_m : AEStronglyMeasurable β₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hβ₁_sq : IntervalIntegrable (fun y ↦ (β₁ y) ^ 2) volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |2 * halfLineConv β₁ (exactKernelOp β₀) x -
        halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x| ≤
      B * Real.exp B * (2 + B * Real.exp B) * l2Norm01 β₁ := by
  have hk₀_cont := continuousOn_exactKernelOp hβ₀_cont
  have hk₀_m : AEStronglyMeasurable (exactKernelOp β₀) (volume.restrict (Icc (0 : ℝ) 1)) :=
    hk₀_cont.aestronglyMeasurable measurableSet_Icc
  have hk₀_sq := (hk₀_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hk₀_l2 : l2Norm01 (exactKernelOp β₀) ≤ B * Real.exp B :=
    l2Norm01_le_of_bdd (mul_nonneg hB (Real.exp_pos B).le) hk₀_m
      fun y hy ↦ abs_exactKernelOp_le_exp hB hβ₀_bdd hy
  have hc_abs : |halfLineConv β₁ (exactKernelOp β₀) x| ≤ B * Real.exp B * l2Norm01 β₁ :=
    (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hβ₁_m hk₀_m hβ₁_sq hk₀_sq hx).trans
      ((mul_le_mul_of_nonneg_left hk₀_l2 (l2Norm01_nonneg β₁)).trans_eq (mul_comm _ _))
  have hc_l2 : l2Norm01 (halfLineConv β₁ (exactKernelOp β₀)) ≤ B * Real.exp B * l2Norm01 β₁ :=
    (l2Norm01_halfLineConv_le_l2Norm01_mul_l2Norm01 hβ₁_m hk₀_m hβ₁_sq hk₀_sq).trans
      ((mul_le_mul_of_nonneg_left hk₀_l2 (l2Norm01_nonneg β₁)).trans_eq (mul_comm _ _))
  have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβ₁_m hk₀_m
  have hc_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd hc_m
    fun y hy ↦ abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hβ₁_m hk₀_m hβ₁_sq hk₀_sq hy
  have hcc_abs : |halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x| ≤
      (B * Real.exp B) ^ 2 * l2Norm01 β₁ :=
    (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hc_m hk₀_m hc_sq hk₀_sq hx).trans
      ((mul_le_mul hc_l2 hk₀_l2 (l2Norm01_nonneg _)
        (mul_nonneg (mul_nonneg hB (Real.exp_pos B).le) (l2Norm01_nonneg β₁))).trans_eq (by ring))
  have htri := abs_sub (2 * halfLineConv β₁ (exactKernelOp β₀) x)
    (halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  linarith

/-- Pointwise bound on `kernelDerivOp β₀ β₁ x` for square-integrable `AEStronglyMeasurable` `β₁`
and continuous `β₀` bounded by `B` on `[0, 1]`. -/
theorem abs_kernelDerivOp_le_of_sq {β₀ β₁ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ B)
    (hβ₁_m : AEStronglyMeasurable β₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hβ₁_sq : IntervalIntegrable (fun y ↦ (β₁ y) ^ 2) volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelDerivOp β₀ β₁ x| ≤
      |β₁ x| + B * Real.exp B * (2 + B * Real.exp B) * l2Norm01 β₁ := by
  have hrem := abs_kernelDerivRem_le_of_sq hB hβ₀_cont hβ₀_bdd hβ₁_m hβ₁_sq hx
  have hrew : kernelDerivOp β₀ β₁ x = -β₁ x +
      (2 * halfLineConv β₁ (exactKernelOp β₀) x -
        halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x) := by
    rw [kernelDerivOp_apply]; ring
  rw [hrew]
  have htri := abs_add_le (-β₁ x)
    (2 * halfLineConv β₁ (exactKernelOp β₀) x -
      halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x)
  rw [abs_neg] at htri
  linarith

/-- Pointwise bound on `kernelDerivOp β₀ β₁ x` for continuous `β₀, β₁` on `[0, 1]`. -/
theorem abs_kernelDerivOp_le {β₀ β₁ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₁_cont : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelDerivOp β₀ β₁ x| ≤
      |β₁ x| + B * Real.exp B * (2 + B * Real.exp B) * l2Norm01 β₁ :=
  abs_kernelDerivOp_le_of_sq hB hβ₀_cont hβ₀_bdd
    (hβ₁_cont.aestronglyMeasurable measurableSet_Icc)
    ((hβ₁_cont.pow 2).intervalIntegrable_of_Icc zero_le_one) hx

/-- Spatial $L^2([0, 1])$ bound on `kernelDerivOp β₀ β₁` for square-integrable
`AEStronglyMeasurable` `β₁` and continuous `β₀` bounded by `B` on `[0, 1]`. -/
theorem l2Norm01_kernelDerivOp_le_of_sq {β₀ β₁ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ B)
    (hβ₁_m : AEStronglyMeasurable β₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hβ₁_sq : IntervalIntegrable (fun y ↦ (β₁ y) ^ 2) volume 0 1) :
    l2Norm01 (kernelDerivOp β₀ β₁) ≤
      l2Norm01 β₁ * (1 + B * Real.exp B * (2 + B * Real.exp B)) := by
  have hk₀_m : AEStronglyMeasurable (exactKernelOp β₀) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (continuousOn_exactKernelOp hβ₀_cont).aestronglyMeasurable measurableSet_Icc
  let rem : ℝ → ℝ := fun x ↦ 2 * halfLineConv β₁ (exactKernelOp β₀) x -
    halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x
  have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβ₁_m hk₀_m
  have hrem_m : AEStronglyMeasurable rem (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hc_m.const_mul 2).sub (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hc_m hk₀_m)
  have hrem_bdd : ∀ x ∈ Icc (0 : ℝ) 1,
      |rem x| ≤ B * Real.exp B * (2 + B * Real.exp B) * l2Norm01 β₁ :=
    fun _ hx ↦ abs_kernelDerivRem_le_of_sq hB hβ₀_cont hβ₀_bdd hβ₁_m hβ₁_sq hx
  have hsplit : kernelDerivOp β₀ β₁ = (-β₁) + rem := funext fun x ↦ by
    rw [kernelDerivOp_apply]; dsimp [rem]; ring
  have hM_nn : 0 ≤ B * Real.exp B * (2 + B * Real.exp B) * l2Norm01 β₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg hB (Real.exp_pos B).le)
      (add_nonneg (by norm_num) (mul_nonneg hB (Real.exp_pos B).le))) (l2Norm01_nonneg β₁)
  have hle₁ := l2Norm01_add_le_of_sq hβ₁_m.neg hrem_m (by simpa [neg_sq] using hβ₁_sq)
    (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hrem_m hrem_bdd)
  have hle₂ := l2Norm01_le_of_bdd hM_nn hrem_m hrem_bdd
  have hneg_l2 : l2Norm01 (-β₁) = l2Norm01 β₁ := by simp [l2Norm01_apply]
  rw [hsplit]
  linarith

/-- Spatial $L^2([0, 1])$ bound on `kernelDerivOp β₀ β₁` for continuous `β₀, β₁` on `[0, 1]`. -/
theorem l2Norm01_kernelDerivOp_le {β₀ β₁ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₁_cont : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ B) :
    l2Norm01 (kernelDerivOp β₀ β₁) ≤
      l2Norm01 β₁ * (1 + B * Real.exp B * (2 + B * Real.exp B)) :=
  l2Norm01_kernelDerivOp_le_of_sq hB hβ₀_cont hβ₀_bdd
    (hβ₁_cont.aestronglyMeasurable measurableSet_Icc)
    ((hβ₁_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)

/-- Spatial $L^2([0, 1])$ bound on the relative time derivative `derivWithin ... (Ici 0) t` of
`s ↦ exactKernelOp (fun y ↦ β y s) x` for all `t ≥ 0`. -/
theorem l2Norm01_exactKernelOp_derivWithin_le {β βt : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivAt (fun s ↦ β x s) (βt x t) t)
    (hβt_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ βt x t) (Icc (0 : ℝ) 1))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    {t : ℝ} (ht : 0 ≤ t) :
    l2Norm01 (fun x ↦ derivWithin (fun s ↦ exactKernelOp (fun y ↦ β y s) x) (Ici (0 : ℝ)) t) ≤
      l2Norm01 (fun y ↦ βt y t) * (1 + B * Real.exp B * (2 + B * Real.exp B)) := by
  have heq : EqOn
      (fun x ↦ derivWithin (fun s ↦ exactKernelOp (fun y ↦ β y s) x) (Ici (0 : ℝ)) t)
      (kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t)) (Icc (0 : ℝ) 1) := fun x hx ↦
    (hasDerivWithinAt_exactKernelOp_time hB hβ_cont hβ_bdd hβ_deriv hβt_cont hβt_bdd
      hx ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  rw [l2Norm01_congr_Icc heq]
  exact l2Norm01_kernelDerivOp_le hB
    (intervalIntegral.continuousOn_slice_left hβ_cont ht) (hβt_cont t ht)
    fun y hy ↦ hβ_bdd y hy t ht

/-- Spatial $L^2([0, 1])$ bound on the time derivative `deriv (fun s ↦ exactKernelOp ... x) t`
for `t > 0`. -/
theorem l2Norm01_exactKernelOp_deriv_le {β βt : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |β x t| ≤ B)
    (hβ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivAt (fun s ↦ β x s) (βt x t) t)
    (hβt_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ βt x t) (Icc (0 : ℝ) 1))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βt x t| ≤ Bt)
    {t : ℝ} (ht : 0 < t) :
    l2Norm01 (fun x ↦ deriv (fun s ↦ exactKernelOp (fun y ↦ β y s) x) t) ≤
      l2Norm01 (fun y ↦ βt y t) * (1 + B * Real.exp B * (2 + B * Real.exp B)) := by
  have heq : EqOn
      (fun x ↦ deriv (fun s ↦ exactKernelOp (fun y ↦ β y s) x) t)
      (kernelDerivOp (fun y ↦ β y t) (fun y ↦ βt y t)) (Icc (0 : ℝ) 1) := fun x hx ↦
    (hasDerivAt_exactKernelOp_time hB hβ_cont hβ_bdd hβ_deriv hβt_cont hβt_bdd hx ht).deriv
  rw [l2Norm01_congr_Icc heq]
  exact l2Norm01_kernelDerivOp_le hB
    (intervalIntegral.continuousOn_slice_left hβ_cont ht.le) (hβt_cont t ht.le)
    fun y hy ↦ hβ_bdd y hy t ht.le

end KernelExistenceAndRegularity

/-! ### 3. Lipschitz Continuity of `exactKernelOp` and `kernelDerivOp` on Bounded Sets -/

section KernelLipschitzBounds

/-- Supremum-norm Lipschitz bound for `exactKernelOp` on bounded subsets of $C^0([0, 1])$:
if `β₁, β₂` are continuous and bounded by `M ≥ 0` on `[0, 1]` with `|β₁ - β₂| ≤ δ` on `[0, 1]`,
then `|exactKernelOp β₁ x - exactKernelOp β₂ x| ≤ δ * (1 + M * exp M) * exp M` on `[0, 1]`. -/
theorem abs_exactKernelOp_sub_le {β₁ β₂ : ℝ → ℝ} {M δ : ℝ}
    (hβ₁_cont : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hβ₂_cont : ContinuousOn β₂ (Icc (0 : ℝ) 1))
    (hM : 0 ≤ M)
    (hβ₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₁ y| ≤ M)
    (hβ₂_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₂ y| ≤ M)
    (hδ : ∀ y ∈ Icc (0 : ℝ) 1, |β₁ y - β₂ y| ≤ δ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |exactKernelOp β₁ x - exactKernelOp β₂ x| ≤ δ * (1 + M * Real.exp M) * Real.exp M := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 ⟨le_rfl, zero_le_one⟩)
  have hk₁_cont := continuousOn_exactKernelOp hβ₁_cont
  have hk₂_cont := continuousOn_exactKernelOp hβ₂_cont
  let d : ℝ → ℝ := exactKernelOp β₁ - exactKernelOp β₂
  let f : ℝ → ℝ := fun y ↦ -(β₁ y - β₂ y) + halfLineConv (β₁ - β₂) (exactKernelOp β₂) y
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (hβ₁_cont.sub hβ₂_cont).neg.add
      (continuousOn_halfLineConv (hβ₁_cont.sub hβ₂_cont) hk₂_cont)
  have hsol : IsVolterraSecondKindSolutionOn (convKernelCLM (clamp01 β₁)) 0 1 f d := by
    rw [isVolterraSecondKindSolutionOn_convKernelCLM_iff]
    refine ⟨hk₁_cont.sub hk₂_cont, fun y hy ↦ ?_⟩
    rw [halfLineConv_congr_Icc clamp01_eqOn (fun _ _ ↦ rfl) hy]
    have hsub₁ := halfLineConv_sub_right_of_continuousOn hβ₁_cont hk₁_cont hk₂_cont hy
    have hsub₂ := halfLineConv_sub_left_of_continuousOn hβ₁_cont hβ₂_cont hk₂_cont hy
    dsimp [d, f]; rw [hsub₁, hsub₂]
    linarith [exactKernelOp_eq hβ₁_cont hy, exactKernelOp_eq hβ₂_cont hy]
  have hf_bdd : ∀ s ∈ Icc (0 : ℝ) x, ‖f s‖ ≤ δ * (1 + M * Real.exp M) := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    rw [Real.norm_eq_abs]; dsimp [f]
    have hc_le : |halfLineConv (β₁ - β₂) (exactKernelOp β₂) s| ≤ δ * (M * Real.exp M) :=
      abs_halfLineConv_le_of_bdd hδ0 (fun y hy ↦ hδ y hy)
        (fun y hy ↦ abs_exactKernelOp_le_exp hM hβ₂_bdd hy) hs01
    have htri := abs_add_le (-(β₁ s - β₂ s)) (halfLineConv (β₁ - β₂) (exactKernelOp β₂) s)
    rw [abs_neg] at htri
    linarith [hδ s hs01]
  have hle := hsol.norm_le_exp (continuousOn_convKernelCLM_clamp01 hβ₁_cont)
    (fun t _ s _ ↦ opNorm_convKernelCLM_clamp01_le hM hβ₁_bdd t s) hf_cont hx hf_bdd
  rw [Real.norm_eq_abs, sub_zero] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2]))
    (mul_nonneg hδ0 (add_nonneg zero_le_one (mul_nonneg hM (Real.exp_pos M).le))))

/-- Supremum-norm Lipschitz bound for `kernelDerivOp` on bounded subsets of $C^0([0, 1])^2$:
if `β₁, β₂, γ₁, γ₂` are continuous and bounded by `M ≥ 0` on `[0, 1]` with `|β₁ - β₂| ≤ δβ`
and `|γ₁ - γ₂| ≤ δγ` on `[0, 1]`, then
`|kernelDerivOp β₁ γ₁ x - kernelDerivOp β₂ γ₂ x| ≤
  (1 + M * exp M) ^ 2 * (δγ + 2 * M * exp M * δβ)` on `[0, 1]`. -/
theorem abs_kernelDerivOp_sub_le {β₁ β₂ γ₁ γ₂ : ℝ → ℝ} {M δβ δγ : ℝ}
    (hβ₁_cont : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hβ₂_cont : ContinuousOn β₂ (Icc (0 : ℝ) 1))
    (hγ₁_cont : ContinuousOn γ₁ (Icc (0 : ℝ) 1))
    (hγ₂_cont : ContinuousOn γ₂ (Icc (0 : ℝ) 1))
    (hM : 0 ≤ M)
    (hβ₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₁ y| ≤ M)
    (hβ₂_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₂ y| ≤ M)
    (hγ₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |γ₁ y| ≤ M)
    (hγ₂_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |γ₂ y| ≤ M)
    (hδβ : ∀ y ∈ Icc (0 : ℝ) 1, |β₁ y - β₂ y| ≤ δβ)
    (hδγ : ∀ y ∈ Icc (0 : ℝ) 1, |γ₁ y - γ₂ y| ≤ δγ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelDerivOp β₁ γ₁ x - kernelDerivOp β₂ γ₂ x| ≤
      (1 + M * Real.exp M) ^ 2 * (δγ + 2 * M * Real.exp M * δβ) := by
  have hδβ0 : 0 ≤ δβ := (abs_nonneg _).trans (hδβ 0 ⟨le_rfl, zero_le_one⟩)
  have hδγ0 : 0 ≤ δγ := (abs_nonneg _).trans (hδγ 0 ⟨le_rfl, zero_le_one⟩)
  set Kbar : ℝ := M * Real.exp M
  set LK : ℝ := (1 + Kbar) * Real.exp M
  have hKbar0 : 0 ≤ Kbar := mul_nonneg hM (Real.exp_pos M).le
  have hLK0 : 0 ≤ LK := mul_nonneg (by linarith) (Real.exp_pos M).le
  have hk₁_cont := continuousOn_exactKernelOp hβ₁_cont
  have hk₂_cont := continuousOn_exactKernelOp hβ₂_cont
  have hk₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp β₁ y| ≤ Kbar :=
    fun y hy ↦ abs_exactKernelOp_le_exp hM hβ₁_bdd hy
  have hk₂_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp β₂ y| ≤ Kbar :=
    fun y hy ↦ abs_exactKernelOp_le_exp hM hβ₂_bdd hy
  have hk_sub : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp β₁ y - exactKernelOp β₂ y| ≤ δβ * LK :=
    fun y hy ↦ (abs_exactKernelOp_sub_le hβ₁_cont hβ₂_cont hM hβ₁_bdd hβ₂_bdd hδβ hy).trans_eq
      (mul_assoc _ _ _)
  let c₁ : ℝ → ℝ := halfLineConv γ₁ (exactKernelOp β₁)
  let c₂ : ℝ → ℝ := halfLineConv γ₂ (exactKernelOp β₂)
  have hc₁_cont := continuousOn_halfLineConv hγ₁_cont hk₁_cont
  have hc₂_cont := continuousOn_halfLineConv hγ₂_cont hk₂_cont
  have hc₂_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |c₂ y| ≤ M * Kbar :=
    fun y hy ↦ abs_halfLineConv_le_of_bdd hM hγ₂_bdd hk₂_bdd hy
  have hc_sub : ∀ y ∈ Icc (0 : ℝ) 1, |c₁ y - c₂ y| ≤ M * (δβ * LK) + δγ * Kbar := fun y hy ↦ by
    have hsplit : c₁ y - c₂ y = halfLineConv γ₁ (exactKernelOp β₁ - exactKernelOp β₂) y +
        halfLineConv (γ₁ - γ₂) (exactKernelOp β₂) y := by
      dsimp [c₁, c₂]
      rw [halfLineConv_sub_right_of_continuousOn hγ₁_cont hk₁_cont hk₂_cont hy,
        halfLineConv_sub_left_of_continuousOn hγ₁_cont hγ₂_cont hk₂_cont hy]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_halfLineConv_le_of_bdd hM hγ₁_bdd hk_sub hy)
      (abs_halfLineConv_le_of_bdd hδγ0 hδγ hk₂_bdd hy))
  have hcc_sub : |halfLineConv c₁ (exactKernelOp β₁) x - halfLineConv c₂ (exactKernelOp β₂) x| ≤
      (M * (δβ * LK) + δγ * Kbar) * Kbar + (M * Kbar) * (δβ * LK) := by
    have hsplit : halfLineConv c₁ (exactKernelOp β₁) x - halfLineConv c₂ (exactKernelOp β₂) x =
        halfLineConv (c₁ - c₂) (exactKernelOp β₁) x +
          halfLineConv c₂ (exactKernelOp β₁ - exactKernelOp β₂) x := by
      rw [halfLineConv_sub_left_of_continuousOn hc₁_cont hc₂_cont hk₁_cont hx,
        halfLineConv_sub_right_of_continuousOn hc₂_cont hk₁_cont hk₂_cont hx]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_halfLineConv_le_of_bdd (by positivity) hc_sub hk₁_bdd hx)
      (abs_halfLineConv_le_of_bdd (mul_nonneg hM hKbar0) hc₂_bdd hk_sub hx))
  have hrew : kernelDerivOp β₁ γ₁ x - kernelDerivOp β₂ γ₂ x =
      -(γ₁ x - γ₂ x) + 2 * (c₁ x - c₂ x) -
        (halfLineConv c₁ (exactKernelOp β₁) x - halfLineConv c₂ (exactKernelOp β₂) x) := by
    rw [kernelDerivOp_apply, kernelDerivOp_apply]; dsimp [c₁, c₂]; ring
  rw [hrew]
  have htri₁ := abs_sub (-(γ₁ x - γ₂ x) + 2 * (c₁ x - c₂ x))
    (halfLineConv c₁ (exactKernelOp β₁) x - halfLineConv c₂ (exactKernelOp β₂) x)
  have htri₂ := abs_add_le (-(γ₁ x - γ₂ x)) (2 * (c₁ x - c₂ x))
  rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri₂
  have hid : δγ + 2 * (M * (δβ * LK) + δγ * Kbar) +
      ((M * (δβ * LK) + δγ * Kbar) * Kbar + M * Kbar * (δβ * LK)) =
      (1 + M * Real.exp M) ^ 2 * (δγ + 2 * M * Real.exp M * δβ) := by
    dsimp [LK, Kbar]; ring
  linarith [hc_sub x hx, hδγ x hx]

end KernelLipschitzBounds

/-! ### 4. Inverse Approximate Backstepping Kernel Properties -/

section InverseApproxKernel

/-- Inverse approximate backstepping kernel operator `invApproxKernelOp khat := exactKernelOp khat`,
solving `lhat = -khat + khat * lhat` on `[0, 1]`. -/
noncomputable def invApproxKernelOp (khat : ℝ → ℝ) : ℝ → ℝ :=
  exactKernelOp khat

/-- Function-level definitional equation for `invApproxKernelOp`. -/
theorem invApproxKernelOp_def (khat : ℝ → ℝ) :
    invApproxKernelOp khat = exactKernelOp khat := by rfl

@[simp]
theorem invApproxKernelOp_apply (khat : ℝ → ℝ) (x : ℝ) :
    invApproxKernelOp khat x = exactKernelOp khat x := by rfl

/-- Continuity of `invApproxKernelOp khat` on `[0, 1]` when `khat` is continuous on `[0, 1]`. -/
theorem continuousOn_invApproxKernelOp {khat : ℝ → ℝ}
    (hkhat : ContinuousOn khat (Icc (0 : ℝ) 1)) :
    ContinuousOn (invApproxKernelOp khat) (Icc (0 : ℝ) 1) :=
  continuousOn_exactKernelOp hkhat

/-- Volterra integral equation satisfied by `invApproxKernelOp khat` on `[0, 1]`:
`invApproxKernelOp khat x = -khat x + halfLineConv khat (invApproxKernelOp khat) x`. -/
theorem invApproxKernelOp_eq {khat : ℝ → ℝ} (hkhat : ContinuousOn khat (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    invApproxKernelOp khat x =
      -khat x + MeasureTheory.halfLineConv khat (invApproxKernelOp khat) x := by
  have h := exactKernelOp_eq hkhat hx
  rw [invApproxKernelOp_def]
  linarith

/-- Exponential supremum bound on `invApproxKernelOp khat` when `|βhat| ≤ B` and
`|khat - exactKernelOp βhat| ≤ ε` on `[0, 1]`:
`|invApproxKernelOp khat x| ≤ (B * exp B + ε) * exp (B * exp B + ε)`. -/
theorem invApproxKernelOp_abs_le {βhat khat : ℝ → ℝ} {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hβhat : ∀ y ∈ Icc (0 : ℝ) 1, |βhat y| ≤ B)
    (hkhat : ∀ y ∈ Icc (0 : ℝ) 1, |khat y - exactKernelOp βhat y| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |invApproxKernelOp khat x| ≤ (B * Real.exp B + ε) * Real.exp (B * Real.exp B + ε) := by
  have hkbar : 0 ≤ B * Real.exp B + ε := add_nonneg (mul_nonneg hB (Real.exp_pos B).le) hε
  have hk_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |khat y| ≤ B * Real.exp B + ε := fun y hy ↦ by
    have htri := abs_add_le (khat y - exactKernelOp βhat y) (exactKernelOp βhat y)
    rw [sub_add_cancel] at htri
    linarith [hkhat y hy, abs_exactKernelOp_le_exp hB hβhat hy]
  rw [invApproxKernelOp_apply]
  exact abs_exactKernelOp_le_exp hkbar hk_bdd hx

/-- Backstepping inversion equivalence for an approximate kernel `khat` on `[0, 1]`:
`w = u - khat * u` on `[0, 1]` if and only if `u = w - invApproxKernelOp khat * w` on `[0, 1]`. -/
theorem approxBackstepping_iff {u w khat : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hkhat : ContinuousOn khat (Icc (0 : ℝ) 1)) :
    EqOn w (backsteppingOp u khat) (Icc (0 : ℝ) 1) ↔
      EqOn u (backsteppingOp w (invApproxKernelOp khat)) (Icc (0 : ℝ) 1) :=
  ⟨fun h ↦ (backsteppingOp_eq_iff hu hw hkhat).mp h.symm,
    fun h ↦ ((backsteppingOp_eq_iff hu hw hkhat).mpr h).symm⟩

/-- Spatial $L^2([0, 1])$ operator bound `l2Norm01 (backsteppingOp ξ η) ≤ (1 + K) * l2Norm01 ξ`
when `|η| ≤ K` on `[0, 1]`. -/
theorem l2Norm01_backsteppingOp_le_of_bdd {ξ η : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hξ_m : AEStronglyMeasurable ξ (volume.restrict (Icc (0 : ℝ) 1)))
    (hξ_sq : IntervalIntegrable (fun y ↦ (ξ y) ^ 2) volume 0 1)
    (hη_m : AEStronglyMeasurable η (volume.restrict (Icc (0 : ℝ) 1)))
    (hη_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |η y| ≤ K) :
    l2Norm01 (backsteppingOp ξ η) ≤ (1 + K) * l2Norm01 ξ := by
  have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hη_m hξ_m
  have hη_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd hη_m hη_bdd
  have hc_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd hc_m
    fun y hy ↦ abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hη_m hξ_m hη_sq hξ_sq hy
  have hsplit : backsteppingOp ξ η = ξ + (-halfLineConv η ξ) := funext fun x ↦ by
    rw [backsteppingOp_apply]; simp [sub_eq_add_neg]
  have hneg_l2 : l2Norm01 (-halfLineConv η ξ) = l2Norm01 (halfLineConv η ξ) := by
    simp [l2Norm01_apply]
  have hle₁ := l2Norm01_add_le_of_sq hξ_m hc_m.neg hξ_sq (by simpa [neg_sq] using hc_sq)
  have hle₂ := l2Norm01_halfLineConv_le_mul_l2Norm01_of_bdd hK hη_m hη_bdd hξ_m hξ_sq
  rw [hsplit]
  linarith

/-- Continuous specialization of `l2Norm01_backsteppingOp_le_of_bdd`. -/
theorem l2Norm01_backsteppingOp_le_of_continuousOn {ξ η : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    (hη_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |η y| ≤ K) :
    l2Norm01 (backsteppingOp ξ η) ≤ (1 + K) * l2Norm01 ξ :=
  l2Norm01_backsteppingOp_le_of_bdd hK (hξ.aestronglyMeasurable measurableSet_Icc)
    ((hξ.pow 2).intervalIntegrable_of_Icc zero_le_one)
    (hη.aestronglyMeasurable measurableSet_Icc) hη_bdd

end InverseApproxKernel

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Closed-form evaluation of `exactKernelOp` on any constant spatial profile `fun _ ↦ c`:
`exactKernelOp (fun _ ↦ c) x = -c * exp (c * x)` for `x ∈ [0, 1]`. -/
theorem exactKernelOp_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exactKernelOp (fun _ ↦ c) x = -c * Real.exp (c * x) := by
  have heq : ∀ y ∈ Icc (0 : ℝ) 1,
      (-c * Real.exp (c * y)) -
        halfLineConv (fun _ ↦ c) (fun z ↦ -c * Real.exp (c * z)) y + c = 0 := by
    intro y hy
    rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hy.1]
    have hderiv : ∀ z : ℝ, HasDerivAt (fun w ↦ -c * Real.exp (c * w))
        ((-c * Real.exp (c * z)) * c) z := fun z ↦ by
      have hd : HasDerivAt (fun w ↦ Real.exp (c * w)) (Real.exp (c * z) * c) z := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_exp (c * z)).comp z ((hasDerivAt_id z).const_mul c)
      exact (hd.const_mul (-c)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z)
      ((by fun_prop : Continuous fun z ↦ (-c * Real.exp (c * z)) * c).intervalIntegrable
        (μ := volume) 0 y)]
    simp [mul_zero, Real.exp_zero]
  exact (eqOn_exactKernelOp_of_eq continuousOn_const
    (by fun_prop : Continuous fun z ↦ -c * Real.exp (c * z)).continuousOn heq hx).symm

/-- Non-vacuity witness for `hasDerivAt_exactKernelOp_time` and `l2Norm01_exactKernelOp_deriv_le`
on the time-varying profile `β(x, t) = sin t`: for every `t > 0` and `x ∈ [0, 1]`,
`s ↦ exactKernelOp (fun _ ↦ sin s) x` is differentiable at `t` with derivative
`-cos t * (1 + x * sin t) * exp (x * sin t)` and satisfies the $L^2([0, 1])$ kernel-derivative
bound with `B = 1`. -/
theorem hasDerivAt_exactKernelOp_sin_witness {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ exactKernelOp (fun _ ↦ Real.sin s) x)
      (kernelDerivOp (fun _ ↦ Real.sin t) (fun _ ↦ Real.cos t) x) t ∧
    kernelDerivOp (fun _ ↦ Real.sin t) (fun _ ↦ Real.cos t) x =
      -Real.cos t * (1 + x * Real.sin t) * Real.exp (x * Real.sin t) ∧
    l2Norm01 (fun y ↦ deriv (fun s ↦ exactKernelOp (fun _ ↦ Real.sin s) y) t) ≤
      |Real.cos t| * (1 + Real.exp 1 * (2 + Real.exp 1)) := by
  have hβ_cont : ContinuousOn (Function.uncurry fun _ : ℝ ↦ Real.sin)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hβ_bdd : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ≥ 0, |Real.sin s| ≤ (1 : ℝ) :=
    fun _ _ s _ ↦ Real.abs_sin_le_one s
  have hβ_deriv : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ≥ 0,
      HasDerivAt (fun τ ↦ Real.sin τ) (Real.cos s) s :=
    fun _ _ s _ ↦ Real.hasDerivAt_sin s
  have hβt_cont : ∀ s ≥ 0, ContinuousOn (fun _ : ℝ ↦ Real.cos s) (Icc (0 : ℝ) 1) :=
    fun _ _ ↦ continuousOn_const
  have hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
      |Real.cos s| ≤ Bt := fun _ _ ↦ ⟨1, fun _ _ s _ ↦ Real.abs_cos_le_one s⟩
  have hd₁ := hasDerivAt_exactKernelOp_time zero_le_one hβ_cont hβ_bdd hβ_deriv hβt_cont
    hβt_bdd hx ht
  have hd₂ : HasDerivAt (fun s ↦ -Real.sin s * Real.exp (Real.sin s * x))
      (-Real.cos t * (1 + x * Real.sin t) * Real.exp (x * Real.sin t)) t := by
    have h1 : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
    have h2 : HasDerivAt (fun s ↦ Real.exp (Real.sin s * x))
        (Real.exp (Real.sin t * x) * (Real.cos t * x)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (Real.sin t * x)).comp t ((Real.hasDerivAt_sin t).mul_const x)
    exact (h1.mul h2).congr_deriv (by rw [mul_comm x (Real.sin t)]; ring)
  have hd₂' : HasDerivAt (fun s ↦ exactKernelOp (fun _ ↦ Real.sin s) x)
      (-Real.cos t * (1 + x * Real.sin t) * Real.exp (x * Real.sin t)) t :=
    hd₂.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ exactKernelOp_const (Real.sin s) hx)
  have hl2 := l2Norm01_exactKernelOp_deriv_le zero_le_one hβ_cont hβ_bdd hβ_deriv hβt_cont
    hβt_bdd ht
  have hcos_l2 : l2Norm01 (fun _ : ℝ ↦ Real.cos t) = |Real.cos t| := by
    simp [l2Norm01_apply, Real.sqrt_sq_eq_abs]
  rw [hcos_l2, one_mul] at hl2
  exact ⟨hd₁, hd₁.unique hd₂', hl2⟩

end ConcreteWitnesses

end Papers.arxiv_2401_07862

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.Defs
public import PaperLib.Optimization.VariationalAnalysis.UnboundedKL
public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Lemmas for Homogeneous Networks, Grönwall, NCF Flows, and PGD

Formalization of the general analytical, variational, and ODE auxiliary lemmas (Lemmas 11–18,
22, and 23) from Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep
Homogeneous Neural Networks for Small Initializations"*, `arXiv:2403.08121v1` (2025), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unbounded o-minimal Kurdyka–Łojasiewicz inequality (Lemma 11)**: `lemma_desing_func`.
2. **Euler's theorem for positively homogeneous functions (Lemma 12)**: `lemma_euler_gen_inner`,
   `lemma_euler_gen_grad_smul`, `lemma_euler_gen`.
3. **Grönwall's integral inequality (Lemma 13)**: `lemma_gronwall_integral` (`EReal` form assuming
   only `IntervalIntegrable (fun s ↦ min (α s) 0)`), `lemma_gronwall_integral_real` (with
   interval-integrability totalization guard), `lemma_gronwall_integral_of_integrable`,
   `gronwall_zero_lower_limit_counterexample`, and `lemma_gronwall_monotone`.
4. **NCF & network Jacobian regularity and Euler identities (Lemma 14)**: `differentiable_ncf`,
   `gradient_ncf_eq_sum`, `locallyLipschitz_ncf`, `locallyLipschitz_grad_ncf`,
   `differentiable_netOutputVec`, `continuous_netJacobian`,
   `netJacobian_adjoint_eq_gradient_ncf`, `sphereOutputSup_nonneg`, `sphereJacobianSup_nonneg`,
   `norm_netOutputVec_le`, `norm_netJacobian_le`, `lemma_euler`.
5. **Normalized NCF gradient and boundedness (Lemma 15)**: `hasGradientAt_normalizedNCF`,
   `gradient_normalizedNCF`, `gradient_normalizedNCF_eq_sub`, `lemma_N_tilde_def`,
   `radialGrad_normalizedNCF_eq_zero`, `abs_normalizedNCF_le`.
6. **Sphere KKT characterization of NCF (Lemma 16)**: `isSphereKKTPoint_ncf_iff`, `lemma_kkt_ncf`,
   `isNonnegSphereKKTPoint_ncf_nonneg`.
7. **NCF gradient-flow energy ascent & positive-initialization monotonicity (Lemmas 17–18)**:
   `hasDerivWithinAt_ncf_flow`, `lemma_descent_lemma`, `ncf_flow_sub_eq_integral`,
   `hasDerivWithinAt_norm_sq_ncf_flow`, `hasDerivAt_norm_sq_ncf_flow`,
   `norm_sq_ncf_flow_sub_eq_integral`, `lemma_pos_init`, `lemma_pos_init_Ici`,
   `lemma_pos_init_Ico`.
8. **Finite-time norm bound & global existence for 2-homogeneous NCF flows (Lemma 22)**:
   `lemma_ncf_two_bound`, `lemma_ncf_two_global`, `ncf_two_add_bound_counterexample`,
   `ncf_two_add_bound_counterexample_unconditional`.
9. **Equivalence of projected gradient ascent and adaptive gradient ascent (Lemma 23)**:
   `lemma_gd_pgd`, `gd_pgd_lemma_L_vs_q_counterexample`.

## Source correspondence

- Appendix A (`main.tex`, lines 494–538): `\label{desing_func}`
  (`lemma_desing_func`), `\label{euler_gen}` (`lemma_euler_gen`), `\label{gronwall}`
  (`lemma_gronwall_integral`, `lemma_gronwall_integral_real`, `lemma_gronwall_monotone`).
- Appendix B.1 (`main.tex`, lines 559–637): `\label{euler}` (`lemma_euler`), `\label{N_tilde_def}`
  (`lemma_N_tilde_def`), `\label{kkt_ncf}` (`lemma_kkt_ncf`), `\label{descent_lemma}`
  (`lemma_descent_lemma`), `\label{pos_init}` (`lemma_pos_init`).
- Appendix E (`main.tex`, lines 1959–2009): `\label{ncf_two}` (`lemma_ncf_two_bound`,
  `lemma_ncf_two_global`), `\label{gd_pgd_lemma}` (`lemma_gd_pgd`).

## Formalization Notes

1. **Lemma 13 (`\label{gronwall}`, `main.tex:530`)**: Bullet 1 writes the outer lower integration
   limit as `0` instead of `a` (`gronwall_zero_lower_limit_counterexample` refutes the `0` lower
   limit on `[1, 2]`, while `lemma_gronwall_integral` proves the repaired `a` lower limit).
2. **Lemma 22 (`\label{ncf_two}`, `main.tex:1971`)**: The proof states the additive bound
   `‖u(T)‖_2^2 ≤ ‖u_0‖_2^2 + exp(4 T β ‖z‖_2)` instead of the multiplicative bound
   `‖u(T)‖_2^2 ≤ ‖u_0‖_2^2 exp(4 T β ‖z‖_2)` (`ncf_two_add_bound_counterexample` refutes the
   additive form; `lemma_ncf_two_bound` proves the multiplicative form).
3. **Lemma 23 (`\label{gd_pgd_lemma}`, `main.tex:1982`)**: The adaptive step-size exponent is
   written as `L - 2` instead of `q - 2` (`gd_pgd_lemma_L_vs_q_counterexample` refutes `L - 2`
   for `q = 3, L = 2`; `lemma_gd_pgd` proves the identity with `q - 2`).
-/

public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix Interval

namespace Papers.arxiv_2403_08121

/-! ### 1. Lemma 11: Unbounded O-Minimal Kurdyka–Łojasiewicz Inequality -/

/-- **Unbounded o-minimal Kurdyka–Łojasiewicz inequality (Lemma 11)**: on any open exterior
domain `Ω ⊆ EuclideanSpace ℝ (Fin k)` (`∀ x ∈ Ω, 1 < ‖x‖`), any `D`-definable function `f`
admits `ν > 0` and a `D`-definable smooth desingularizing function `Ψ` on `[0, ν)` satisfying
`1 ≤ deriv Ψ (f x) * ‖x‖ * ‖gradient f x‖` wherever `f` is differentiable, `f x ∈ (0, ν)`, and
`c * ‖x‖ ^ η * ‖radialGrad f x‖ ≤ ‖sphericalGrad f x‖`. -/
theorem lemma_desing_func (D : Real.OMinimalStructure) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsOpen Ω) (hΩ_norm : ∀ x ∈ Ω, 1 < ‖x‖)
    {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf_def : D.IsDefinableFun (WithLp.ofLp '' Ω) (fun x : Fin k → ℝ ↦ f (WithLp.toLp 2 x)))
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ ν > (0 : ℝ), ∃ Ψ : ℝ → ℝ,
      VariationalAnalysis.IsSmoothDesingularizingOn ν Ψ ∧
      D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Ico 0 ν} (fun t ↦ Ψ (t 0)) ∧
      ∀ x ∈ Ω, DifferentiableAt ℝ f x → f x ∈ Set.Ioo 0 ν →
        c * ‖x‖ ^ η * ‖VariationalAnalysis.radialGrad f x‖ ≤
          ‖VariationalAnalysis.sphericalGrad f x‖ →
        1 ≤ deriv Ψ (f x) * ‖x‖ * ‖gradient f x‖ :=
  VariationalAnalysis.exists_unbounded_oMinimal_kl D hΩ hΩ_norm hf_def hc hη

/-! ### 2. Lemma 12: Euler's Theorem for Positively Homogeneous Functions -/

section EulerGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_comp_smul_line {F : E → ℝ} (hF : Differentiable ℝ F) (w : E) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (t • w)) ⟪gradient F (t₀ • w), w⟫_ℝ t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • w) w t₀ := by
    simpa using (hasDerivAt_id' t₀).smul_const w
  have hf := (hF (t₀ • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t₀ hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hf

omit [CompleteSpace E] in
private lemma hom_map_zero {F : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) : F 0 = 0 := by
  have h2 := hF_hom 2 two_pos 0
  rw [smul_zero] at h2
  have h2L : (1 : ℝ) < (2 : ℝ) ^ L := Real.one_lt_rpow one_lt_two hL
  exact (mul_eq_zero.mp (show ((2 : ℝ) ^ L - 1) * F 0 = 0 by rw [sub_mul, one_mul]; linarith)
    ).resolve_left (by linarith)

private lemma tendsto_slope_hom_zero {F : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) (v : E) :
    Tendsto (fun t : ℝ ↦ t ^ (L - 1) * F v) (𝓝[>] 0) (𝓝 ⟪gradient F 0, v⟫_ℝ) := by
  have hF0 : F 0 = 0 := hom_map_zero hL hF_hom
  have hd := hasDerivAt_comp_smul_line hF_diff v 0
  rw [zero_smul] at hd
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (t • v) - F 0)) (𝓝[>] 0)
      (𝓝 ⟪gradient F 0, v⟫_ℝ) := by
    simpa only [zero_add, zero_smul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
  refine hslope.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  rw [hF0, sub_zero, hF_hom t ht v, smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add ht]; ring_nf

private lemma hom_eq_zero_of_lt_one {F : E → ℝ} {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) (x : E) : F x = 0 := by
  by_contra hx
  have htend : Tendsto (fun t : ℝ ↦ |t ^ (L - 1) * F x|) (𝓝[>] 0) (𝓝 |⟪gradient F 0, x⟫_ℝ|) :=
    (continuous_abs.tendsto _).comp (tendsto_slope_hom_zero hL0 hF_diff hF_hom x)
  let B : ℝ := |⟪gradient F 0, x⟫_ℝ| + 1
  have hx_pos : 0 < |F x| := abs_pos.mpr hx
  have h1L : 0 < 1 - L := sub_pos.mpr hL1
  let t : ℝ := ((B / |F x|) + 1) ^ (-(1 - L)⁻¹)
  obtain ⟨s, hs_lt, hs_pos⟩ := ((htend.eventually (Iio_mem_nhds (lt_add_one _))).and
    (Ioo_mem_nhdsGT (Real.rpow_pos_of_pos (by positivity) _ : 0 < t))).exists
  have hpow_gt : (B / |F x|) + 1 < s ^ (L - 1) := by
    have hlt := Real.rpow_lt_rpow_of_neg hs_pos.1 hs_pos.2 (sub_neg.mpr hL1)
    rwa [(show t ^ (L - 1) = (B / |F x|) + 1 from by
      dsimp only [t]; rw [← Real.rpow_mul (by positivity),
        show -(1 - L)⁻¹ * (L - 1) = (1 - L)⁻¹ * (1 - L) by ring,
        inv_mul_cancel₀ h1L.ne', Real.rpow_one])] at hlt
  have h1 := mul_lt_mul_of_pos_right hpow_gt hx_pos
  rw [add_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul] at h1
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos.1 _)] at hs_lt
  linarith

private lemma gradient_zero_of_one_lt {F : E → ℝ} {L : ℝ} (hL1 : 1 < L)
    (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) : gradient F 0 = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (L - 1) * F v) 0 :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hL1.le)).mul continuous_const).continuousAt
  exact tendsto_nhds_unique (tendsto_slope_hom_zero (zero_lt_one.trans hL1) hF_diff hF_hom v)
    (by simpa [Real.zero_rpow (sub_pos.mpr hL1).ne'] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

/-- **Euler's homogeneous function identity (Lemma 12, part 2)**: for any differentiable
positively `L`-homogeneous function `F : E → ℝ` (`L > 0`), `⟪w, ∇F(w)⟫ = L F(w)`. -/
theorem lemma_euler_gen_inner {F : E → ℝ} {L : ℝ} (_hL : 0 < L) (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) (w : E) :
    ⟪w, gradient F w⟫_ℝ = L * F w := by
  have hd1 := hasDerivAt_comp_smul_line hF_diff w 1
  rw [one_smul] at hd1
  have hev : (fun t : ℝ ↦ F (t • w)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ L * F w :=
    Filter.Eventually.mono (Ioi_mem_nhds zero_lt_one) fun t ht ↦ hF_hom t ht w
  rw [real_inner_comm]
  exact (hd1.congr_of_eventuallyEq hev.symm).unique
    (by simpa using (Real.hasDerivAt_rpow_const (p := L) (Or.inl one_ne_zero)).mul_const (F w))

/-- **Euler's gradient scaling identity (Lemma 12, part 1)**: for any differentiable
positively `L`-homogeneous function `F : E → ℝ` (`L > 0`), `∇F(c w) = c^(L - 1) ∇F(w)` for all
`c ≥ 0` (covering `0 < L < 1`, `L = 1`, and `1 < L` at `c = 0`). -/
theorem lemma_euler_gen_grad_smul {F : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) (w : E) (c : ℝ) (hc : 0 ≤ c) :
    gradient F (c • w) = c ^ (L - 1) • gradient F w := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]
    rcases lt_trichotomy L 1 with hL1 | rfl | hL1
    · rw [show F = fun _ ↦ 0 from funext (hom_eq_zero_of_lt_one hL hL1 hF_diff hF_hom),
        gradient_fun_const', smul_zero]
    · have hFeq : F = innerSL ℝ (gradient F 0) := funext fun x ↦ by
        have htend := tendsto_slope_hom_zero hL hF_diff hF_hom x
        simp only [sub_self, Real.rpow_zero, one_mul] at htend
        exact tendsto_nhds_unique tendsto_const_nhds htend
      have hgrad_inner : ∀ y : E, gradient (innerSL ℝ (gradient F 0)) y = gradient F 0 := fun y ↦
        HasGradientAt.gradient (by
          rw [hasGradientAt_iff_hasFDerivAt]
          convert (innerSL ℝ (gradient F 0)).hasFDerivAt; ext v; simp)
      rw [hFeq, hgrad_inner w, hgrad_inner 0, sub_self, Real.rpow_zero, one_smul]
    · rw [gradient_zero_of_one_lt hL1 hF_diff hF_hom, Real.zero_rpow (sub_pos.mpr hL1).ne',
        zero_smul]
  · have hfd1 : HasFDerivAt (fun y : E ↦ c ^ L * F y)
        (c ^ L • InnerProductSpace.toDual ℝ E (gradient F w)) w :=
      (hF_diff w).hasGradientAt.hasFDerivAt.const_mul (c ^ L)
    have hfd2 : HasFDerivAt (fun y : E ↦ F (c • y))
        ((InnerProductSpace.toDual ℝ E (gradient F (c • w))).comp
          (c • ContinuousLinearMap.id ℝ E)) w :=
      (hF_diff (c • w)).hasGradientAt.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul c)
    rw [show (fun y : E ↦ F (c • y)) = fun y : E ↦ c ^ L * F y from
      funext fun y ↦ hF_hom c hc_pos y] at hfd2
    have huniq := hfd2.unique hfd1
    have hsmul : c • gradient F (c • w) = c ^ L • gradient F w := ext_inner_right ℝ fun v ↦ by
      have hv := DFunLike.congr_fun huniq v
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply] at hv
      rw [inner_smul_right] at hv
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      exact hv
    calc gradient F (c • w) = c⁻¹ • (c • gradient F (c • w)) := (inv_smul_smul₀ hc_pos.ne' _).symm
      _ = (c⁻¹ * c ^ L) • gradient F w := by rw [hsmul, smul_smul]
      _ = c ^ (L - 1) • gradient F w := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hc_pos]; ring_nf

/-- **Euler's theorem for positively homogeneous functions (Lemma 12)**: combined gradient scaling
and inner-product identities. -/
theorem lemma_euler_gen {F : E → ℝ} {L : ℝ} (hL : 0 < L) (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ c : ℝ, 0 < c → ∀ w : E, F (c • w) = c ^ L * F w) :
    (∀ w : E, ∀ c : ℝ, 0 ≤ c → gradient F (c • w) = c ^ (L - 1) • gradient F w) ∧
      (∀ w : E, ⟪w, gradient F w⟫_ℝ = L * F w) :=
  ⟨lemma_euler_gen_grad_smul hL hF_diff hF_hom, lemma_euler_gen_inner hL hF_diff hF_hom⟩

end EulerGeneral

/-! ### 3. Lemma 13: Grönwall's Integral Inequality and Lower-Limit Counterexample -/

section Gronwall

private lemma continuousOn_intervalIntegral_right {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun s ↦ ∫ r in a..s, g r) (Icc a b) := by
  have hint : IntegrableOn g (uIcc a b) volume := by
    rw [uIcc_of_le hab]; exact hg.integrableOn_Icc
  exact (intervalIntegral.continuousOn_primitive_interval hint).mono (by rw [uIcc_of_le hab])

private lemma hasDerivAt_intervalIntegral_of_mem_Ioo {g : ℝ → ℝ} {a b s : ℝ} (_hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hs : s ∈ Ioo a b) :
    HasDerivAt (fun r ↦ ∫ τ in a..r, g τ) (g s) s := by
  have hsub : uIcc a s ⊆ Icc a b := by
    rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
  have hint : IntervalIntegrable g volume a s := (hg.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g (𝓝 s) :=
    ⟨Ioo a b, Ioo_mem_nhds hs.1 hs.2,
      (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    ((hg s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2))

private lemma integral_split_sub {g : ℝ → ℝ} {a t s : ℝ} (_hat : a ≤ t)
    (hg : ContinuousOn g (Icc a t)) (hs : s ∈ Icc a t) :
    ∫ r in s..t, g r = (∫ r in a..t, g r) - ∫ r in a..s, g r := by
  have hsplit : (∫ r in a..s, g r) + ∫ r in s..t, g r = ∫ r in a..t, g r :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hg.mono (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2)).intervalIntegrable)
      ((hg.mono (uIcc_of_le hs.2 ▸ Icc_subset_Icc_left hs.1)).intervalIntegrable)
  linarith

private lemma min_mul_nonneg_right {a c : ℝ} (hc : 0 ≤ c) : min (a * c) 0 = min a 0 * c := by
  rcases le_total a 0 with ha | ha
  · rw [min_eq_left ha, min_eq_left (mul_nonpos_of_nonpos_of_nonneg ha hc)]
  · rw [min_eq_right ha, min_eq_right (mul_nonneg ha hc), zero_mul]

private lemma intervalIntegrable_max_min_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ max (f s) 0) volume a b ∧
      IntervalIntegrable (fun s ↦ min (f s) 0) volume a b := by
  refine ⟨((hf.add hf.abs).div_const 2).congr fun s _ ↦ ?_,
    ((hf.sub hf.abs).div_const 2).congr fun s _ ↦ ?_⟩
  all_goals rcases le_total (f s) 0 with hs | hs
  · rw [abs_of_nonpos hs, max_eq_right hs]; ring
  · rw [abs_of_nonneg hs, max_eq_left hs]; ring
  · rw [abs_of_nonpos hs, min_eq_left hs]; ring
  · rw [abs_of_nonneg hs, min_eq_right hs]; ring

private lemma continuousOn_exp_kernel {β : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hβ_t : ContinuousOn β (Icc a t)) :
    ContinuousOn (fun s ↦ β s * Real.exp (∫ r in s..t, β r)) (Icc a t) :=
  (hβ_t.mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := ∫ r in a..t, β r)).sub
    (continuousOn_intervalIntegral_right hat hβ_t)))).congr fun s hs ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, integral_split_sub hat hβ_t hs]

/-- **Grönwall's integral inequality (Lemma 13, Bullet 1, repaired lower limit `a`, extended-real
form)**: under the exact hypotheses of `main.tex:522` (`β` and `u` continuous on `[a, b]`,
`0 ≤ β`, and `min (α ·) 0` interval-integrable on `[a, b]`), for every `t ∈ [a, b]`,
`(u t : EReal) ≤ (α t : EReal) + ∫⁻ max(ψ_t, 0) + ∫ min(ψ_t, 0)`. -/
theorem lemma_gronwall_integral {a b : ℝ} (hab : a ≤ b) (α β u : ℝ → ℝ)
    (hβ : ContinuousOn β (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hβ_nn : ∀ s ∈ Icc a b, 0 ≤ β s)
    (hα_min : IntervalIntegrable (fun s ↦ min (α s) 0) volume a b)
    (hineq : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b,
      (u t : EReal) ≤ (α t : EReal) +
        ((∫⁻ s in Ioc a t,
          ENNReal.ofReal (max (α s * β s * Real.exp (∫ r in s..t, β r)) 0)) : EReal) +
        ((∫ s in a..t, min (α s * β s * Real.exp (∫ r in s..t, β r)) 0 : ℝ) : EReal) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · have ha : u a ≤ α a := by simpa using hineq a ⟨le_rfl, hab⟩
    simpa only [Ioc_self, Measure.restrict_empty, lintegral_zero_measure, EReal.coe_ennreal_zero,
      intervalIntegral.integral_same, EReal.coe_zero, add_zero] using EReal.coe_le_coe_iff.mpr ha
  · have hsub_t : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hβ_t : ContinuousOn β (Icc a t) := hβ.mono hsub_t
    have hu_t : ContinuousOn u (Icc a t) := hu.mono hsub_t
    let B : ℝ → ℝ := fun s ↦ ∫ r in a..s, β r
    let v : ℝ → ℝ := fun s ↦ ∫ r in a..s, β r * u r
    let w : ℝ → ℝ := fun s ↦ v s * Real.exp (-B s)
    have hB_cont : ContinuousOn B (Icc a t) := continuousOn_intervalIntegral_right hat.le hβ_t
    have hv_cont : ContinuousOn v (Icc a t) :=
      continuousOn_intervalIntegral_right hat.le (hβ_t.mul hu_t)
    let g' : ℝ → ℝ := fun s ↦ β s * (u s - v s) * Real.exp (-B s)
    have hw_deriv : ∀ s ∈ Ioo a t, HasDerivAt w (g' s) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-B r)) (-β s * Real.exp (-B s)) s := by
        simpa [mul_comm] using (hasDerivAt_intervalIntegral_of_mem_Ioo hat.le hβ_t hs).neg.exp
      exact ((hasDerivAt_intervalIntegral_of_mem_Ioo hat.le (hβ_t.mul hu_t) hs).mul
        hexp).congr_deriv (by dsimp only [g', v, Pi.mul_apply]; ring)
    have hg'_int : IntervalIntegrable g' volume a t :=
      (uIcc_of_le hat.le ▸ ((hβ_t.mul (hu_t.sub hv_cont)).mul
        (Real.continuous_exp.comp_continuousOn hB_cont.neg))).intervalIntegrable
    let c : ℝ → ℝ := fun s ↦ β s * Real.exp (∫ r in s..t, β r)
    let ψ : ℝ → ℝ := fun s ↦ α s * β s * Real.exp (∫ r in s..t, β r)
    have hmin_int : IntervalIntegrable (fun s ↦ min (ψ s) 0) volume a t := by
      refine ((hα_min.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht))).mul_continuousOn
        (uIcc_of_le hat.le ▸ continuousOn_exp_kernel hat.le hβ_t)).congr fun s hs ↦ ?_
      rw [uIoc_of_le hat.le] at hs
      dsimp only [ψ, c]
      rw [mul_assoc, min_mul_nonneg_right
        (mul_nonneg (hβ_nn s (hsub_t (Ioc_subset_Icc_self hs))) (Real.exp_pos _).le)]
    let h : ℝ → ℝ := fun s ↦ Real.exp (B t) * g' s - min (ψ s) 0
    have hh_int : IntervalIntegrable h volume a t :=
      (hg'_int.const_mul (Real.exp (B t))).sub hmin_int
    have hftc : ∫ s in a..t, g' s = w t - w a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
        (hv_cont.mul (Real.continuous_exp.comp_continuousOn hB_cont.neg)) hw_deriv hg'_int
    have hv_eq : v t = (∫ s in a..t, h s) + ∫ s in a..t, min (ψ s) 0 := by
      have hmul : Real.exp (B t) * ∫ s in a..t, g' s = v t := by
        rw [hftc, show w a = 0 from by simp [w, v], sub_zero]
        dsimp only [w]
        rw [mul_comm (v t), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [← hmul, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hg'_int.const_mul (Real.exp (B t))) hmin_int]
      ring
    have hh_max_int := (intervalIntegrable_max_min_zero hh_int).1
    have hofReal : ENNReal.ofReal (∫ s in a..t, max (h s) 0) =
        ∫⁻ s in Ioc a t, ENNReal.ofReal (max (h s) 0) := by
      rw [intervalIntegral.integral_of_le hat.le]
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mp hh_max_int)
        (ae_of_all _ fun s ↦ le_max_right _ _)
    have hlint_le : ∫⁻ s in Ioc a t, ENNReal.ofReal (max (h s) 0) ≤
        ∫⁻ s in Ioc a t, ENNReal.ofReal (max (ψ s) 0) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp) : ∀ᵐ s ∂volume, s ≠ t)] with
        s hs_ioc hst
      have hs : s ∈ Ioo a t := ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hst⟩
      have hs_ab : s ∈ Icc a b := hsub_t (Ioo_subset_Icc_self hs)
      have hexp_eq : Real.exp (B t) * Real.exp (-B s) = Real.exp (∫ r in s..t, β r) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [B]; linarith [integral_split_sub hat.le hβ_t (Ioo_subset_Icc_self hs)]
      have hterm : Real.exp (B t) * g' s ≤ ψ s := by
        calc Real.exp (B t) * g' s = (u s - v s) * (β s * (Real.exp (B t) * Real.exp (-B s))) := by
              dsimp only [g']; ring
          _ = (u s - v s) * c s := by rw [hexp_eq]
          _ ≤ α s * c s := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (hineq s hs_ab))
              (mul_nonneg (hβ_nn s hs_ab) (Real.exp_pos _).le)
          _ = ψ s := by dsimp only [ψ, c]; ring
      have hh_ψ : h s ≤ max (ψ s) 0 := by
        have hdecomp : ψ s = max (ψ s) 0 + min (ψ s) 0 := by
          simpa only [add_zero] using (max_add_min (ψ s) 0).symm
        dsimp only [h]; linarith
      exact ENNReal.ofReal_le_ofReal (max_le hh_ψ (le_max_right _ _))
    have hmax_nn : 0 ≤ ∫ s in a..t, max (h s) 0 :=
      intervalIntegral.integral_nonneg hat.le fun _ _ ↦ le_max_right _ _
    have hE_max : ((∫ s in a..t, h s : ℝ) : EReal) ≤
        ((∫⁻ s in Ioc a t, ENNReal.ofReal (max (ψ s) 0)) : EReal) := by
      have h1 : ((∫ s in a..t, h s : ℝ) : EReal) ≤ ((∫ s in a..t, max (h s) 0 : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (intervalIntegral.integral_mono hat.le hh_int hh_max_int
          fun _ ↦ le_max_left _ _)
      have h2 : ((∫ s in a..t, max (h s) 0 : ℝ) : EReal) =
          ((ENNReal.ofReal (∫ s in a..t, max (h s) 0) : ENNReal) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hmax_nn]
      exact h1.trans (h2 ▸ (hofReal ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_le))
    have hut_le : (u t : EReal) ≤
        ((α t + (∫ s in a..t, h s) + (∫ s in a..t, min (ψ s) 0) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by dsimp only [v] at hv_eq; linarith [hineq t ht, hv_eq])
    refine hut_le.trans ?_; simp only [EReal.coe_add]
    exact add_le_add (add_le_add le_rfl hE_max) le_rfl

/-- **Grönwall's integral inequality (Lemma 13, Bullet 1, real-valued specialization)**: under the
hypotheses of `lemma_gronwall_integral`, at any `t ∈ [a, b]` where the Bochner integrand
`s ↦ α s * β s * Real.exp (∫ r in s..t, β r)` is interval-integrable on `a..t`, the real-valued
bound `u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r)` holds. -/
theorem lemma_gronwall_integral_real {a b : ℝ} (hab : a ≤ b) (α β u : ℝ → ℝ)
    (hβ : ContinuousOn β (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hβ_nn : ∀ s ∈ Icc a b, 0 ≤ β s)
    (hα_min : IntervalIntegrable (fun s ↦ min (α s) 0) volume a b)
    (hineq : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b,
      IntervalIntegrable (fun s ↦ α s * β s * Real.exp (∫ r in s..t, β r)) volume a t →
      u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := by
  intro t ht hψ_int
  have hE := lemma_gronwall_integral hab α β u hβ hu hβ_nn hα_min hineq t ht
  let ψ : ℝ → ℝ := fun s ↦ α s * β s * Real.exp (∫ r in s..t, β r)
  obtain ⟨hmax_int, hmin_int⟩ := intervalIntegrable_max_min_zero hψ_int
  have hofReal : ((∫⁻ s in Ioc a t, ENNReal.ofReal (max (ψ s) 0)) : EReal) =
      ((∫ s in a..t, max (ψ s) 0 : ℝ) : EReal) := by
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hmax_int)
      (ae_of_all _ fun s ↦ le_max_right _ _)
    rw [← intervalIntegral.integral_of_le ht.1] at h1
    rw [← h1, EReal.coe_ennreal_ofReal,
      max_eq_left (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ le_max_right _ _)]
  have hsum : (∫ s in a..t, max (ψ s) 0) + ∫ s in a..t, min (ψ s) 0 = ∫ s in a..t, ψ s := by
    rw [← intervalIntegral.integral_add hmax_int hmin_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simpa only [add_zero] using max_add_min (ψ s) 0
  rw [hofReal, add_assoc, ← EReal.coe_add, hsum, ← EReal.coe_add, EReal.coe_le_coe_iff] at hE
  exact hE

/-- Specialization of `lemma_gronwall_integral_real` when `α` itself is interval-integrable on
`[a, b]`. -/
theorem lemma_gronwall_integral_of_integrable {a b : ℝ} (hab : a ≤ b) (α β u : ℝ → ℝ)
    (hβ : ContinuousOn β (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hβ_nn : ∀ s ∈ Icc a b, 0 ≤ β s) (hα_int : IntervalIntegrable α volume a b)
    (hineq : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := fun t ht ↦
  lemma_gronwall_integral_real hab α β u hβ hu hβ_nn (intervalIntegrable_max_min_zero hα_int).2
    hineq t ht (by
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · exact IntervalIntegrable.refl
      · exact ((hα_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht))).mul_continuousOn
          (uIcc_of_le hat.le ▸ continuousOn_exp_kernel hat.le
            (hβ.mono (Icc_subset_Icc_right ht.2)))).congr fun _ _ ↦ (mul_assoc _ _ _).symm)

/-- **Counterexample to the `0` lower-limit formula (`main.tex:530`)**: on `[1, 2]` with
`α t = 10 * t - 9`, `β t = 1`, and `u t = 1`, all hypotheses of Lemma 13 hold, yet at `t = 1`
the `0`-lower-limit formula evaluates to `Real.exp 1 - 10 < 1 = u 1`. -/
theorem gronwall_zero_lower_limit_counterexample :
    ∃ (a b : ℝ) (α β u : ℝ → ℝ),
      a ≤ b ∧ ContinuousOn β (Icc a b) ∧ ContinuousOn u (Icc a b) ∧
      (∀ s ∈ Icc a b, 0 ≤ β s) ∧ IntervalIntegrable α volume a b ∧
      MonotoneOn α (Icc a b) ∧
      (∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) ∧
      ¬ (∀ t ∈ Icc a b,
        u t ≤ α t + ∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r)) := by
  refine ⟨1, 2, fun t ↦ 10 * t - 9, fun _ ↦ 1, fun _ ↦ 1, by norm_num,
    continuousOn_const, continuousOn_const, fun _ _ ↦ zero_le_one,
    ((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable 1 2,
    fun x _ y _ hxy ↦ by linarith, fun t ht ↦ ?_, fun hbad ↦ ?_⟩
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith [ht.1]
  · have h1 := hbad 1 ⟨le_rfl, by norm_num⟩
    let F : ℝ → ℝ := fun s ↦ -(10 * s + 1) * Real.exp (1 - s)
    have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F ((10 * s - 9) * 1 * Real.exp (∫ r in s..1, (1 : ℝ))) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ -(10 * r + 1)) (-10) s :=
        (((hasDerivAt_id' s).const_mul 10).add_const 1).neg.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (1 - r)) (-Real.exp (1 - s)) s := by
        simpa using ((hasDerivAt_id' s).const_sub 1).exp
      refine (hd1.mul hd2).congr_deriv ?_
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    have hint_F : IntervalIntegrable
        (fun s ↦ (10 * s - 9) * 1 * Real.exp (∫ r in s..1, (1 : ℝ))) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; fun_prop
    have hftc : (∫ s in (0 : ℝ)..1, (10 * s - 9) * 1 * Real.exp (∫ r in s..1, (1 : ℝ))) =
        F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_F
    rw [hftc, show F 1 - F 0 = Real.exp 1 - 11 from by dsimp only [F]; norm_num; ring] at h1
    linarith [Real.exp_one_lt_three]

/-- **Grönwall's exponential inequality for monotone `α` (Lemma 13, Bullet 2)**:
if `α` is monotone on `[a, b]` and `u t ≤ α t + ∫ s in a..t, β s * u s` with `β ≥ 0` continuous
and `u` continuous, then `u t ≤ α t * Real.exp (∫ s in a..t, β s)` for all `t ∈ [a, b]`. -/
theorem lemma_gronwall_monotone {a b : ℝ} (hab : a ≤ b) (α β u : ℝ → ℝ)
    (hα : MonotoneOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hβ_nn : ∀ s ∈ Icc a b, 0 ≤ β s)
    (hineq : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ α t * Real.exp (∫ s in a..t, β s) := by
  have hα_int : IntervalIntegrable α volume a b := (uIcc_of_le hab ▸ hα).intervalIntegrable
  have hgron := lemma_gronwall_integral_of_integrable hab α β u hβ hu hβ_nn hα_int hineq
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simpa using hineq a ⟨le_rfl, hab⟩
  · have hsub_t : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hβ_t : ContinuousOn β (Icc a t) := hβ.mono hsub_t
    let B : ℝ → ℝ := fun s ↦ ∫ r in a..s, β r
    let ψ : ℝ → ℝ := fun s ↦ β s * Real.exp (∫ r in s..t, β r)
    have hψ_cont := continuousOn_exp_kernel hat.le hβ_t
    have hψ_int : IntervalIntegrable ψ volume a t :=
      (uIcc_of_le hat.le ▸ hψ_cont).intervalIntegrable
    have hαψ_int : IntervalIntegrable (fun s ↦ α s * ψ s) volume a t :=
      (hα_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht))).mul_continuousOn
        (uIcc_of_le hat.le ▸ hψ_cont)
    have hmono_int : ∫ s in a..t, α s * ψ s ≤ ∫ s in a..t, α t * ψ s :=
      intervalIntegral.integral_mono_on hat.le hαψ_int (hψ_int.const_mul (α t)) fun s hs ↦
        mul_le_mul_of_nonneg_right (hα (hsub_t hs) ht hs.2)
          (mul_nonneg (hβ_nn s (hsub_t hs)) (Real.exp_pos _).le)
    have hftc_exp : ∫ s in a..t, ψ s = Real.exp (B t) - 1 := by
      let G : ℝ → ℝ := fun s ↦ -Real.exp (B t - B s)
      have hG_cont : ContinuousOn G (Icc a t) := (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.sub (continuousOn_intervalIntegral_right hat.le hβ_t))).neg
      have hG_deriv : ∀ s ∈ Ioo a t, HasDerivAt G (ψ s) s := fun s hs ↦ by
        refine (((hasDerivAt_intervalIntegral_of_mem_Ioo hat.le hβ_t hs).const_sub
          (B t)).exp).neg.congr_deriv ?_
        dsimp only [ψ, B]; rw [integral_split_sub hat.le hβ_t (Ioo_subset_Icc_self hs)]; ring
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le hG_cont hG_deriv hψ_int
      have hBa : B a = 0 := intervalIntegral.integral_same
      rw [hftc]; dsimp only [G]; rw [sub_self, Real.exp_zero, hBa, sub_zero]; ring
    have hbound := hgron t ht
    rw [intervalIntegral.integral_const_mul, hftc_exp] at hmono_int
    have h1 :
        ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) ≤ α t * (Real.exp (B t) - 1) :=
      (intervalIntegral.integral_congr fun s _ ↦ by dsimp only [ψ]; ring).trans_le hmono_int
    dsimp only [B] at h1
    linarith

end Gronwall

/-! ### 4. NCF & Network Jacobian Regularity and Lemma 14 (Euler Identities) -/

section NCFRegularityAndEuler

private lemma locallyLipschitz_const_smul {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {f : E → F} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x ↦ c • f x) := by
  intro x
  obtain ⟨K, t, ht, hK⟩ := hf x
  refine ⟨‖c‖₊ * K, t, ht, fun y hy z hz ↦ ?_⟩
  have h1 := hK hy hz
  simp only [edist_dist, dist_eq_norm, ← smul_sub, norm_smul] at h1 ⊢
  rw [ENNReal.ofReal_mul (norm_nonneg c), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_mul, mul_assoc]
  gcongr

private lemma locallyLipschitz_finset_sum {E F ι : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : F)).locallyLipschitz
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_ncf {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (ncf z X H) (∑ i : Fin n, z.ofLp i • gradient (H (X i)) w) w := by
  have hsum : ∀ s : Finset (Fin n), HasFDerivAt (fun u ↦ ∑ i ∈ s, z.ofLp i * H (X i) u)
      (∑ i ∈ s, z.ofLp i • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        (gradient (H (X i)) w)) w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) w
    | insert a s ha ih =>
        have ha_f := (hH.differentiable (X a) w).hasGradientAt.hasFDerivAt.const_mul (z.ofLp a)
        simpa [Finset.sum_insert ha] using ha_f.fun_add ih
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum Finset.univ using 1
  · ext u; exact ncf_apply z X H u
  · ext v; simp

/-- `ncf z X H` is Fréchet differentiable everywhere when `H` is a smooth homogeneous network. -/
theorem differentiable_ncf {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Differentiable ℝ (ncf z X H) :=
  fun w ↦ (hasGradientAt_ncf hH z X w).differentiableAt

/-- Explicit sum representation of `gradient (ncf z X H) w`. -/
theorem gradient_ncf_eq_sum {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin k)) :
    gradient (ncf z X H) w = ∑ i : Fin n, z.ofLp i • gradient (H (X i)) w :=
  (hasGradientAt_ncf hH z X w).gradient

/-- `ncf z X H` is locally Lipschitz everywhere. -/
theorem locallyLipschitz_ncf {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : LocallyLipschitz (ncf z X H) := by
  have heq : ncf z X H = fun w ↦ ∑ i : Fin n, z.ofLp i • H (X i) w :=
    funext fun w ↦ ncf_apply z X H w
  rw [heq]
  exact locallyLipschitz_finset_sum Finset.univ fun i _ ↦
    locallyLipschitz_const_smul (z.ofLp i) (hH.locallyLipschitz (X i))

/-- `gradient (ncf z X H)` is locally Lipschitz everywhere. -/
theorem locallyLipschitz_grad_ncf {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : LocallyLipschitz (gradient (ncf z X H)) := by
  have heq : gradient (ncf z X H) = fun w ↦ ∑ i : Fin n, z.ofLp i • gradient (H (X i)) w :=
    funext fun w ↦ gradient_ncf_eq_sum hH z X w
  rw [heq]
  exact locallyLipschitz_finset_sum Finset.univ fun i _ ↦
    locallyLipschitz_const_smul (z.ofLp i) (hH.locallyLipschitz_grad (X i))

/-- `netOutputVec X H` is Fréchet differentiable everywhere. -/
theorem differentiable_netOutputVec {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (netOutputVec X H) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  have heq : netOutputVec X H = fun w ↦ e (fun i ↦ H (X i) w) := by
    ext w i; rw [netOutputVec_ofLp]; rfl
  rw [heq]
  exact e.differentiable.comp (differentiable_pi.mpr fun i ↦ hH.differentiable (X i))

private lemma netJacobian_apply_ofLp {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (w v : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (netJacobian X H w v).ofLp i = ⟪gradient (H (X i)) w, v⟫_ℝ := by
  let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i
  have hcomp : HasFDerivAt (fun u ↦ pi (netOutputVec X H u))
      (pi.comp (fderiv ℝ (netOutputVec X H) w)) w :=
    pi.hasFDerivAt.comp w (differentiable_netOutputVec hH X w).hasFDerivAt
  have heq : (fun u ↦ pi (netOutputVec X H u)) = H (X i) := by
    ext u; simp [pi, netOutputVec_ofLp]
  rw [heq] at hcomp
  have huniq := hcomp.unique (hH.differentiable (X i) w).hasGradientAt.hasFDerivAt
  have hv := DFunLike.congr_fun huniq v
  rw [netJacobian_apply]
  simpa [pi] using hv

/-- `netJacobian X H` is continuous everywhere in operator norm. -/
theorem continuous_netJacobian {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (netJacobian X H) := by
  have hbound : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin k),
      ‖netJacobian X H w₁ - netJacobian X H w₂‖ ≤
        ∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ := fun w₁ w₂ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun v ↦ le_of_sq_le_sq ?_
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg v))
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin n,
        ‖((netJacobian X H w₁ - netJacobian X H w₂) v).ofLp i‖ ^ 2 ≤
          (‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ * ‖v‖) ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, (show ((netJacobian X H w₁ - netJacobian X H w₂) v).ofLp i =
          ⟪gradient (H (X i)) w₁ - gradient (H (X i)) w₂, v⟫_ℝ by
        simp only [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply,
          netJacobian_apply_ofLp hH, inner_sub_left])]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _)
    calc ∑ i : Fin n, ‖((netJacobian X H w₁ - netJacobian X H w₂) v).ofLp i‖ ^ 2
        ≤ ∑ i : Fin n, (‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ ≤ (∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ * ‖v‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ = ((∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖) * ‖v‖) ^ 2 := by
          rw [← Finset.sum_mul]
  rw [continuous_iff_continuousAt]
  intro w₀
  have hcont_sum : Continuous (fun w ↦
      ∑ i : Fin n, ‖gradient (H (X i)) w - gradient (H (X i)) w₀‖) := by
    have h : ∀ s : Finset (Fin n), Continuous (fun w ↦
        ∑ i ∈ s, ‖gradient (H (X i)) w - gradient (H (X i)) w₀‖) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simpa [Finset.sum_insert ha] using
            ((hH.locallyLipschitz_grad (X a)).continuous.sub continuous_const).norm.fun_add ih
    exact h Finset.univ
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ hbound w w₀) ?_
  simpa using hcont_sum.tendsto w₀

/-- Adjoint identity $\mathcal{J}(\mathbf{X}; \mathbf{w})^\top \mathbf{z} =
\nabla \mathcal{N}_{\mathbf{z}, \mathcal{H}}(\mathbf{w})$. -/
theorem netJacobian_adjoint_eq_gradient_ncf {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin k)) :
    (netJacobian X H w).adjoint z = gradient (ncf z X H) w := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, gradient_ncf_eq_sum hH z X w, sum_inner,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_trivial, inner_smul_left, RCLike.conj_to_real, netJacobian_apply_ofLp hH, mul_comm]

/-- Nonnegativity of `sphereOutputSup X H`. -/
theorem sphereOutputSup_nonneg {d k n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    0 ≤ sphereOutputSup X H := by
  rw [sphereOutputSup_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- Nonnegativity of `sphereJacobianSup X H`. -/
theorem sphereJacobianSup_nonneg {d k n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    0 ≤ sphereJacobianSup X H := by
  rw [sphereJacobianSup_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

private lemma unit_dir_decomp {k : ℕ} {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin k),
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ u = ‖u‖ • w :=
  let hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  ⟨‖u‖⁻¹ • u, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'],
    by rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]⟩

/-- Sphere norm bound $\|\mathcal{H}(\mathbf{X}; \mathbf{u})\|_2 \le \beta \|\mathbf{u}\|_2^L$. -/
theorem norm_netOutputVec_le {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖netOutputVec X H u‖ ≤ sphereOutputSup X H * ‖u‖ ^ L := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : netOutputVec X H 0 = 0 := by
      ext i; rw [netOutputVec_ofLp, PiLp.zero_apply]
      exact hom_map_zero hH.deg_pos (hH.homogeneous (X i))
    rw [h0, norm_zero, norm_zero, Real.zero_rpow hH.deg_pos.ne', mul_zero]
  · obtain ⟨w, hw_sph, hu_eq⟩ := unit_dir_decomp hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnet : netOutputVec X H u = ‖u‖ ^ L • netOutputVec X H w := by
      ext i; rw [netOutputVec_ofLp, PiLp.smul_apply, netOutputVec_ofLp, smul_eq_mul]
      conv_lhs => rw [hu_eq]
      exact hH.homogeneous (X i) ‖u‖ hu_pos w
    have hbdd : BddAbove ((fun y : EuclideanSpace ℝ (Fin k) ↦ ‖netOutputVec X H y‖) ''
        Metric.sphere 0 1) :=
      ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).image
        (differentiable_netOutputVec hH X).continuous.norm).bddAbove
    have hsup : ‖netOutputVec X H w‖ ≤ sphereOutputSup X H := by
      rw [sphereOutputSup_def]; exact le_csSup hbdd ⟨w, hw_sph, rfl⟩
    rw [hnet, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le L), mul_comm]
    exact mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg hu_pos.le L)

private lemma ncf_hom {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (y : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (w : EuclideanSpace ℝ (Fin k)) :
    ncf y X H (c • w) = c ^ L * ncf y X H w := by
  simp only [ncf_apply, hH.homogeneous _ c hc w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Euler homogeneity identities for NCF and network Jacobian (Lemma 14)**:
all four identities for `ncf z X H` and `netJacobian X H`. -/
theorem lemma_euler {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ⟪gradient (ncf z X H) u, u⟫_ℝ = L * ncf z X H u ∧
      (∀ c : ℝ, 0 ≤ c → gradient (ncf z X H) (c • u) = c ^ (L - 1) • gradient (ncf z X H) u) ∧
      netJacobian X H u u = L • netOutputVec X H u ∧
      (∀ c : ℝ, 0 ≤ c → netJacobian X H (c • u) = c ^ (L - 1) • netJacobian X H u) := by
  refine ⟨?_, lemma_euler_gen_grad_smul hH.deg_pos (differentiable_ncf hH z X) (ncf_hom hH z X) u,
    ?_, fun c hc ↦ ?_⟩
  · rw [real_inner_comm]
    exact lemma_euler_gen_inner hH.deg_pos (differentiable_ncf hH z X) (ncf_hom hH z X) u
  · refine ext_inner_left ℝ fun y ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, netJacobian_adjoint_eq_gradient_ncf hH y X u,
      real_inner_comm,
      lemma_euler_gen_inner hH.deg_pos (differentiable_ncf hH y X) (ncf_hom hH y X) u,
      inner_smul_right, ncf_def]
  · ext v : 1
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      netJacobian_adjoint_eq_gradient_ncf hH y X (c • u),
      netJacobian_adjoint_eq_gradient_ncf hH y X u,
      lemma_euler_gen_grad_smul hH.deg_pos (differentiable_ncf hH y X) (ncf_hom hH y X) u c hc,
      inner_smul_left, RCLike.conj_to_real]

/-- Sphere Jacobian norm bound
$\|\mathcal{J}(\mathbf{X}; \mathbf{u})\|_2 \le \alpha \|\mathbf{u}\|_2^{L - 1}$. -/
theorem norm_netJacobian_le {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖netJacobian X H u‖ ≤ sphereJacobianSup X H * ‖u‖ ^ (L - 1) := by
  have hbdd : BddAbove ((fun y : EuclideanSpace ℝ (Fin k) ↦ ‖netJacobian X H y‖) ''
      Metric.sphere 0 1) :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).image
      (continuous_netJacobian hH X).norm).bddAbove
  rcases eq_or_ne u 0 with rfl | hu
  · rcases lt_trichotomy L 1 with hL1 | rfl | hL1
    · have hJ0 : netJacobian X H 0 = 0 := by
        ext v i
        have hHi : H (X i) = fun _ ↦ 0 := funext
          (hom_eq_zero_of_lt_one hH.deg_pos hL1 (hH.differentiable (X i)) (hH.homogeneous (X i)))
        rw [netJacobian_apply_ofLp hH, hHi, gradient_fun_const', inner_zero_left,
          zero_apply, PiLp.zero_apply]
      rw [hJ0, norm_zero]
      exact mul_nonneg (sphereJacobianSup_nonneg X H) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hk : k = 0
      · subst hk
        have hJ0 : netJacobian X H 0 = 0 := by
          ext v : 1; rw [Subsingleton.elim v 0, map_zero, map_zero]
        rw [hJ0, norm_zero, norm_zero, sub_self, Real.rpow_zero, mul_one]
        exact sphereJacobianSup_nonneg X H
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
        let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single ⟨0, hk_pos⟩ 1)
        have hw_sph : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hk_pos⟩]
          · simp [w]
          · intro b _ hb; simp [w, Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hJ_eq : netJacobian X H 0 = netJacobian X H w := by
          simpa using (lemma_euler hH (0 : EuclideanSpace ℝ (Fin n)) X w).2.2.2 0 le_rfl
        rw [hJ_eq, norm_zero, sub_self, Real.rpow_zero, mul_one, sphereJacobianSup_def]
        exact le_csSup hbdd ⟨w, hw_sph, rfl⟩
    · have hJ0 : netJacobian X H 0 = 0 := by
        have h := (lemma_euler hH (0 : EuclideanSpace ℝ (Fin n)) X 0).2.2.2 0 le_rfl
        rw [smul_zero, Real.zero_rpow (sub_pos.mpr hL1).ne'] at h
        exact h.trans (zero_smul ℝ (netJacobian X H 0))
      rw [hJ0, norm_zero, norm_zero, Real.zero_rpow (sub_pos.mpr hL1).ne', mul_zero]
  · obtain ⟨w, hw_sph, hu_eq⟩ := unit_dir_decomp hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hJ : netJacobian X H u = ‖u‖ ^ (L - 1) • netJacobian X H w := by
      conv_lhs => rw [hu_eq]
      exact (lemma_euler hH (0 : EuclideanSpace ℝ (Fin n)) X w).2.2.2 ‖u‖ hu_pos.le
    have hsup : ‖netJacobian X H w‖ ≤ sphereJacobianSup X H := by
      rw [sphereJacobianSup_def]; exact le_csSup hbdd ⟨w, hw_sph, rfl⟩
    rw [hJ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg hu_pos.le _)

end NCFRegularityAndEuler

/-! ### 5. Lemma 15: Normalized NCF Gradient and Boundedness -/

section NormalizedNCF

private lemma hasGradientAt_normSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (w : E) : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) (InnerProductSpace.toDual ℝ E ((2 : ℝ) • w)) w :=
    ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).congr_fderiv (by
      ext v; simp [two_smul, real_inner_comm])
  simpa only [real_inner_self_eq_norm_sq] using hid

/-- Gradient of the normalized NCF $\tilde{\mathcal{N}}(\mathbf{u}) =
\mathcal{N}(\mathbf{u}) / \|\mathbf{u}\|_2^L$ at $\mathbf{u} \ne \mathbf{0}$ in spherical-gradient
form. -/
theorem hasGradientAt_normalizedNCF {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    HasGradientAt (normalizedNCF L z X H)
      ((1 / ‖u‖ ^ L) • VariationalAnalysis.sphericalGrad (ncf z X H) u) u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu2_pos : 0 < ‖u‖ ^ 2 := pow_pos hu_pos 2
  have huL_pos : 0 < ‖u‖ ^ L := Real.rpow_pos_of_pos hu_pos L
  have hrpow : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ ‖w‖ ^ L)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((L * ‖u‖ ^ (L - 2)) • u)) u := by
    have hd := (Real.hasDerivAt_rpow_const (p := L / 2) (Or.inl hu2_pos.ne')).comp_hasFDerivAt
      u (hasGradientAt_normSq u).hasFDerivAt
    change HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ (‖w‖ ^ 2) ^ (L / 2)) _ u at hd
    have heq_fn : (fun w : EuclideanSpace ℝ (Fin k) ↦ (‖w‖ ^ 2) ^ (L / 2)) =
        fun w ↦ ‖w‖ ^ L := by
      ext w; rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]; ring_nf
    rw [heq_fn] at hd
    refine hd.congr_fderiv (by
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      have hsc : L / 2 * (‖u‖ ^ 2) ^ (L / 2 - 1) * 2 = L * ‖u‖ ^ (L - 2) := by
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu_pos.le]; ring_nf
      rw [← mul_assoc, hsc])
  have hdiv := (differentiable_ncf hH z X u).hasGradientAt.hasFDerivAt.fun_mul
    ((hasDerivAt_inv huL_pos.ne').comp_hasFDerivAt u hrpow)
  rw [(show (fun w ↦ ncf z X H w * ((fun y ↦ y⁻¹) ∘ fun w ↦ ‖w‖ ^ L) w) =
      normalizedNCF L z X H from funext fun w ↦ by
        dsimp only [Function.comp_def]; rw [normalizedNCF_apply, div_eq_mul_inv])] at hdiv
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hdiv.congr_fderiv (by
    ext v; simp only [Function.comp_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul]
    rw [VariationalAnalysis.sphericalGrad_apply, VariationalAnalysis.radialGrad_apply,
      (lemma_euler hH z X u).1, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      (show ((‖u‖ ^ L) ^ 2)⁻¹ = (‖u‖ ^ L)⁻¹ * (‖u‖ ^ L)⁻¹ from by rw [sq, mul_inv]),
      (show ‖u‖ ^ (L - 2) = ‖u‖ ^ L / ‖u‖ ^ 2 from by rw [Real.rpow_sub hu_pos, Real.rpow_two])]
    field_simp; ring)

/-- Pointwise gradient formula $\nabla \tilde{\mathcal{N}}(\mathbf{u}) =
\|\mathbf{u}\|_2^{-L} \nabla_{\perp} \mathcal{N}(\mathbf{u})$ for $\mathbf{u} \ne \mathbf{0}$. -/
theorem gradient_normalizedNCF {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    gradient (normalizedNCF L z X H) u =
      (1 / ‖u‖ ^ L) • VariationalAnalysis.sphericalGrad (ncf z X H) u :=
  (hasGradientAt_normalizedNCF hH z X hu).gradient

/-- Explicit difference formula for $\nabla \tilde{\mathcal{N}}(\mathbf{u})$ matching the first
equality of Lemma 15 (`main.tex:566`). -/
theorem gradient_normalizedNCF_eq_sub {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    gradient (normalizedNCF L z X H) u =
      ‖u‖ ^ (-L) • gradient (ncf z X H) u - (L * ncf z X H u / ‖u‖ ^ (L + 2)) • u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [gradient_normalizedNCF hH z X hu, VariationalAnalysis.sphericalGrad_apply,
    VariationalAnalysis.radialGrad_apply, (lemma_euler hH z X u).1, smul_sub, smul_smul,
    one_div, Real.rpow_neg hu_pos.le, Real.rpow_add hu_pos, Real.rpow_two]
  congr 2; rw [inv_mul_eq_div, div_div]; ring

/-- **Gradient of the normalized NCF (Lemma 15)**: both forms in `main.tex:566` for
$\mathbf{u} \ne \mathbf{0}$. -/
theorem lemma_N_tilde_def {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    gradient (normalizedNCF L z X H) u =
        ‖u‖ ^ (-L) • gradient (ncf z X H) u - (L * ncf z X H u / ‖u‖ ^ (L + 2)) • u ∧
      gradient (normalizedNCF L z X H) u =
        (1 / ‖u‖ ^ L) • VariationalAnalysis.sphericalGrad (ncf z X H) u :=
  ⟨gradient_normalizedNCF_eq_sub hH z X hu, gradient_normalizedNCF hH z X hu⟩

/-- The radial gradient of $\tilde{\mathcal{N}}$ vanishes identically for
$\mathbf{u} \ne \mathbf{0}$. -/
theorem radialGrad_normalizedNCF_eq_zero {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    VariationalAnalysis.radialGrad (normalizedNCF L z X H) u = 0 := by
  rw [VariationalAnalysis.radialGrad_apply, gradient_normalizedNCF hH z X hu, inner_smul_left,
    RCLike.conj_to_real, VariationalAnalysis.inner_sphericalGrad_self_eq_zero, mul_zero,
    zero_div, zero_smul]

/-- Uniform sphere bound $|\tilde{\mathcal{N}}(\mathbf{u})| \le \|\mathbf{z}\|_2 \beta$ for all
$\mathbf{u} \in \mathbb{R}^k$. -/
theorem abs_normalizedNCF_le {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    |normalizedNCF L z X H u| ≤ ‖z‖ * sphereOutputSup X H := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [normalizedNCF_apply, norm_zero, Real.zero_rpow hH.deg_pos.ne', div_zero, abs_zero]
    exact mul_nonneg (norm_nonneg z) (sphereOutputSup_nonneg X H)
  · have huL_pos : 0 < ‖u‖ ^ L := Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) L
    rw [normalizedNCF_apply, abs_div, abs_of_pos huL_pos, div_le_iff₀ huL_pos, ncf_def]
    calc |⟪z, netOutputVec X H u⟫_ℝ|
        ≤ ‖z‖ * ‖netOutputVec X H u‖ := abs_real_inner_le_norm z _
      _ ≤ ‖z‖ * (sphereOutputSup X H * ‖u‖ ^ L) :=
          mul_le_mul_of_nonneg_left (norm_netOutputVec_le hH X u) (norm_nonneg z)
      _ = ‖z‖ * sphereOutputSup X H * ‖u‖ ^ L := by ring

end NormalizedNCF

/-! ### 6. Lemma 16: First-Order KKT Characterization of Constrained NCF -/

section KKTNCF

/-- Compact characterization of sphere KKT points of `ncf z X H`:
`‖u_star‖ ^ 2 = 1` and `∇N(u_star) = (L * N(u_star)) • u_star`. -/
theorem isSphereKKTPoint_ncf_iff {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u_star : EuclideanSpace ℝ (Fin k)) :
    IsSphereKKTPoint 1 (ncf z X H) u_star ↔
      ‖u_star‖ ^ 2 = 1 ∧ gradient (ncf z X H) u_star = (L * ncf z X H u_star) • u_star := by
  rw [isSphereKKTPoint_iff_gradient (differentiable_ncf hH z X u_star)]
  refine and_congr_right fun hu ↦ ⟨fun ⟨lam, hgrad⟩ ↦ ?_, fun hgrad ↦ ⟨_, hgrad⟩⟩
  have hin := (lemma_euler hH z X u_star).1
  rw [hgrad, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, mul_one] at hin
  rwa [hin] at hgrad

/-- **First-order KKT characterization of constrained NCF (Lemma 16)**:
characterizes `IsSphereKKTPoint 1 (ncf z X H) u_star` via
`∇N(u_star) = J(X; u_star)ᵀ z = λ* u_star`, `‖u_star‖² = 1`, and `λ* = L N(u_star)`. -/
theorem lemma_kkt_ncf {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u_star : EuclideanSpace ℝ (Fin k)) :
    IsSphereKKTPoint 1 (ncf z X H) u_star ↔
      ‖u_star‖ ^ 2 = 1 ∧ ∃ lam_star : ℝ,
        gradient (ncf z X H) u_star = lam_star • u_star ∧
        (netJacobian X H u_star).adjoint z = lam_star • u_star ∧
        lam_star = L * ncf z X H u_star := by
  rw [isSphereKKTPoint_ncf_iff hH z X u_star]
  refine and_congr_right fun _ ↦ ⟨fun hgrad ↦ ⟨L * ncf z X H u_star, hgrad,
    by rw [netJacobian_adjoint_eq_gradient_ncf hH z X u_star, hgrad], rfl⟩,
    fun ⟨_, hgrad, _, hlam⟩ ↦ hlam ▸ hgrad⟩

/-- Non-negativity of the Lagrange multiplier `L * ncf z X H u_star` at any non-negative KKT
point of the constrained NCF. -/
theorem isNonnegSphereKKTPoint_ncf_nonneg {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u_star : EuclideanSpace ℝ (Fin k)}
    (hkkt : IsNonnegSphereKKTPoint 1 (ncf z X H) u_star) :
    0 ≤ L * ncf z X H u_star :=
  mul_nonneg hH.deg_pos.le (isNonnegSphereKKTPoint_iff.mp hkkt).2

end KKTNCF

/-! ### 7. Lemmas 17 & 18: NCF Gradient-Flow Energy Ascent and Positive Initialization -/

section DescentAndPosInit

/-- Within-set derivative of `ncf z X H ∘ u` along the NCF gradient flow. -/
theorem hasDerivWithinAt_ncf_flow {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u (gradient (ncf z X H) (u t)) s t) :
    HasDerivWithinAt (fun r ↦ ncf z X H (u r)) (‖gradient (ncf z X H) (u t)‖ ^ 2) s t := by
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq] using
    (differentiable_ncf hH z X (u t)).hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hu

/-- **NCF energy ascent identity (Lemma 17)**: along
$\dot{\mathbf{u}} = \nabla\mathcal{N}(\mathbf{u})$,
$\frac{d}{dt}\mathcal{N}(\mathbf{u}(t)) = \|\nabla\mathcal{N}(\mathbf{u}(t))\|_2^2$. -/
theorem lemma_descent_lemma {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hu : HasDerivAt u (gradient (ncf z X H) (u t)) t) :
    HasDerivAt (fun r ↦ ncf z X H (u r)) (‖gradient (ncf z X H) (u t)‖ ^ 2) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢; exact hasDerivWithinAt_ncf_flow hH z X hu

/-- Integral form of Lemma 17 on `[t₀, t₁]`:
$\mathcal{N}(\mathbf{u}(t_1)) - \mathcal{N}(\mathbf{u}(t_0)) =
\int_{t_0}^{t_1} \|\nabla\mathcal{N}(\mathbf{u}(s))\|_2^2 \, ds$. -/
theorem ncf_flow_sub_eq_integral {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt u (gradient (ncf z X H) (u s)) (Icc t₀ t₁) s) :
    ncf z X H (u t₁) - ncf z X H (u t₀) = ∫ s in t₀..t₁, ‖gradient (ncf z X H) (u s)‖ ^ 2 := by
  have hu_cont : ContinuousOn u (Icc t₀ t₁) := fun s hs ↦ (hu s hs).continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((differentiable_ncf hH z X).continuous.comp_continuousOn hu_cont)
    (fun s hs ↦ lemma_descent_lemma hH z X
      ((hu s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)))
    ((uIcc_of_le ht ▸ ((locallyLipschitz_grad_ncf hH z X).continuous.comp_continuousOn
      hu_cont).norm.pow 2).intervalIntegrable)).symm

/-- Within-set derivative of squared norm `‖u r‖ ^ 2` along the NCF gradient flow. -/
theorem hasDerivWithinAt_norm_sq_ncf_flow {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u (gradient (ncf z X H) (u t)) s t) :
    HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (2 * L * ncf z X H (u t)) s t := by
  have hd : HasDerivWithinAt (fun r ↦ ⟪u r, u r⟫_ℝ)
      (⟪u t, gradient (ncf z X H) (u t)⟫_ℝ + ⟪gradient (ncf z X H) (u t), u t⟫_ℝ) s t :=
    HasDerivWithinAt.inner ℝ hu hu
  simp only [real_inner_self_eq_norm_sq] at hd
  refine hd.congr_deriv ?_
  rw [← real_inner_comm (u t) (gradient (ncf z X H) (u t)), (lemma_euler hH z X (u t)).1]; ring

/-- Derivative of squared norm $\frac{d}{dt}\|\mathbf{u}(t)\|_2^2 = 2L\mathcal{N}(\mathbf{u}(t))$
along the NCF gradient flow. -/
theorem hasDerivAt_norm_sq_ncf_flow {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hu : HasDerivAt u (gradient (ncf z X H) (u t)) t) :
    HasDerivAt (fun r ↦ ‖u r‖ ^ 2) (2 * L * ncf z X H (u t)) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢; exact hasDerivWithinAt_norm_sq_ncf_flow hH z X hu

/-- Integral formula $\|\mathbf{u}(t_1)\|_2^2 - \|\mathbf{u}(t_0)\|_2^2 =
2L \int_{t_0}^{t_1} \mathcal{N}(\mathbf{u}(s)) \, ds$ along the NCF gradient flow. -/
theorem norm_sq_ncf_flow_sub_eq_integral {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt u (gradient (ncf z X H) (u s)) (Icc t₀ t₁) s) :
    ‖u t₁‖ ^ 2 - ‖u t₀‖ ^ 2 = 2 * L * ∫ s in t₀..t₁, ncf z X H (u s) := by
  have hu_cont : ContinuousOn u (Icc t₀ t₁) := fun s hs ↦ (hu s hs).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hu_cont.norm.pow 2)
    (fun s hs ↦ hasDerivAt_norm_sq_ncf_flow hH z X
      ((hu s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)))
    ((uIcc_of_le ht ▸ (continuousOn_const.mul
      ((differentiable_ncf hH z X).continuous.comp_continuousOn hu_cont))).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hftc; exact hftc.symm

/-- **Positive initialization monotonicity (Lemma 18, interval `[t₀, t₁]` form)**:
if $\mathcal{N}(\mathbf{u}(t_0)) > 0$ and $t_0 \le t_1$, then
$\mathcal{N}(\mathbf{u}(t_1)) \ge \mathcal{N}(\mathbf{u}(t_0)) > 0$ and
$\|\mathbf{u}(t_1)\|_2 \ge \|\mathbf{u}(t_0)\|_2$. -/
theorem lemma_pos_init {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt u (gradient (ncf z X H) (u s)) (Icc t₀ t₁) s)
    (hpos : 0 < ncf z X H (u t₀)) :
    ncf z X H (u t₀) ≤ ncf z X H (u t₁) ∧ 0 < ncf z X H (u t₁) ∧ ‖u t₀‖ ≤ ‖u t₁‖ := by
  have hncf_le : ∀ s ∈ Icc t₀ t₁, ncf z X H (u t₀) ≤ ncf z X H (u s) := fun s hs ↦ by
    have hdiff := ncf_flow_sub_eq_integral hH z X hs.1
      fun r hr ↦ (hu r ⟨hr.1, hr.2.trans hs.2⟩).mono (Icc_subset_Icc_right hs.2)
    have hnn : 0 ≤ ∫ r in t₀..s, ‖gradient (ncf z X H) (u r)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
    linarith
  have h1 := hncf_le t₁ ⟨ht, le_rfl⟩
  have hnorm_sub := norm_sq_ncf_flow_sub_eq_integral hH z X ht hu
  have hint_pos : 0 ≤ ∫ s in t₀..t₁, ncf z X H (u s) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ (hpos.trans_le (hncf_le s hs)).le
  exact ⟨h1, hpos.trans_le h1, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith [hH.deg_pos])⟩

/-- **Positive initialization monotonicity (Lemma 18, `Ici t₀` form)** for global forward
solutions on `[t₀, ∞)`. -/
theorem lemma_pos_init_Ici {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ s ∈ Ici t₀, HasDerivWithinAt u (gradient (ncf z X H) (u s)) (Ici t₀) s)
    (hpos : 0 < ncf z X H (u t₀)) :
    ncf z X H (u t₀) ≤ ncf z X H (u t₁) ∧ 0 < ncf z X H (u t₁) ∧ ‖u t₀‖ ≤ ‖u t₁‖ :=
  lemma_pos_init hH z X ht (fun s hs ↦ (hu s hs.1).mono Icc_subset_Ici_self) hpos

/-- **Positive initialization monotonicity (Lemma 18, `Ico 0 T` form)** for maximal forward
solutions on `[0, T)`. -/
theorem lemma_pos_init_Ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {T t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hu : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (gradient (ncf z X H) (u s)) (Ici 0) s)
    (hpos : 0 < ncf z X H (u t₀)) :
    ncf z X H (u t₀) ≤ ncf z X H (u t₁) ∧ 0 < ncf z X H (u t₁) ∧ ‖u t₀‖ ≤ ‖u t₁‖ :=
  lemma_pos_init hH z X ht
    (fun s hs ↦ (hu s ⟨ht₀.trans hs.1, hs.2.trans_lt ht₁⟩).mono (fun _ hr ↦ ht₀.trans hr.1)) hpos

end DescentAndPosInit

/-! ### 8. Lemma 22: Finite-Time Norm Bound and Global Existence for 2-Homogeneous NCF Flows -/

section NCFTwo

/-- **Finite-time exponential norm bound for 2-homogeneous NCF flows (Lemma 22, repaired bound)**:
for any 2-homogeneous smooth network `IsSmoothHomogeneousNet 2 H` and solution `u` on `[0, T]`
(`0 ≤ T`), $\|\mathbf{u}(T)\|_2^2 \le \|\mathbf{u}(0)\|_2^2 \exp(4 T \beta \|\mathbf{z}\|_2)$. -/
theorem lemma_ncf_two_bound {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet 2 H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (gradient (ncf z X H) (u t)) (Icc 0 T) t) :
    ‖u T‖ ^ 2 ≤ ‖u 0‖ ^ 2 * Real.exp (4 * T * sphereOutputSup X H * ‖z‖) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · let C : ℝ := 4 * sphereOutputSup X H * ‖z‖
    let g : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2 * Real.exp (-C * t)
    have hu_cont : ContinuousOn u (Icc 0 T) := fun t ht ↦ (hu t ht).continuousWithinAt
    have hg_cont : ContinuousOn g (Icc 0 T) := (hu_cont.norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g
        ((4 * ncf z X H (u t) - C * ‖u t‖ ^ 2) * Real.exp (-C * t)) t := fun t ht ↦ by
      have hut := (hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-C)).exp
      exact ((hasDerivAt_norm_sq_ncf_flow hH z X hut).mul hexp).congr_deriv (by ring)
    have hg_le : g T ≤ g 0 := by
      by_contra hnot
      obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope g hT_pos hg_cont
        (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c hc).deriv] at hderiv_c
      have hncf_bd : ncf z X H (u c) ≤ sphereOutputSup X H * ‖z‖ * ‖u c‖ ^ 2 := by
        rw [ncf_def]
        calc ⟪z, netOutputVec X H (u c)⟫_ℝ
            ≤ ‖z‖ * ‖netOutputVec X H (u c)‖ := real_inner_le_norm z _
          _ ≤ ‖z‖ * (sphereOutputSup X H * ‖u c‖ ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (norm_netOutputVec_le hH X (u c)) (norm_nonneg z)
          _ = sphereOutputSup X H * ‖z‖ * ‖u c‖ ^ 2 := by rw [Real.rpow_two]; ring
      have hd_nonpos := mul_nonpos_of_nonpos_of_nonneg (show 4 * ncf z X H (u c) - C * ‖u c‖ ^ 2 ≤ 0
        from by dsimp only [C]; linarith) (Real.exp_pos (-C * c)).le
      have hsl_pos : 0 < (g T - g 0) / (T - 0) :=
        div_pos (sub_pos.mpr (lt_of_not_ge hnot)) (sub_pos.mpr hT_pos)
      linarith
    simp only [g, mul_zero, Real.exp_zero, mul_one] at hg_le
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (C * T)).le
    have hcancel : ‖u T‖ ^ 2 * Real.exp (-C * T) * Real.exp (C * T) = ‖u T‖ ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hcancel] at hmul
    convert hmul using 3; dsimp only [C]; ring

/-- **Global unique existence for 2-homogeneous NCF gradient flows (Lemma 22)**:
for any 2-homogeneous smooth network `IsSmoothHomogeneousNet 2 H` and initial condition `u₀`,
there exists a unique global forward solution `u` on `[0, ∞)` satisfying `u 0 = u₀`,
`HasDerivAt u (gradient (ncf z X H) (u t)) t` for `t > 0`, and the finite-time norm bound
`‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (4 * t * sphereOutputSup X H * ‖z‖)` for all `t ≥ 0`. -/
theorem lemma_ncf_two_global {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet 2 H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u₀ : EuclideanSpace ℝ (Fin k)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin k),
      u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (gradient (ncf z X H) (u t)) (Ici 0) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt u (gradient (ncf z X H) (u t)) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (4 * t * sphereOutputSup X H * ‖z‖)) ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
        w 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (gradient (ncf z X H) (w t)) (Ici 0) t) →
        EqOn w u (Ici 0) := by
  have hv_lip : LocallyLipschitzOn univ (gradient (ncf z X H)) :=
    (locallyLipschitz_grad_ncf hH z X).locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ u₀) with
    ⟨u, hu, huniq⟩ | ⟨T_max, _, u, _, hu_ico, _, hexit⟩
  · refine ⟨u, hu.apply_zero, fun t ht ↦ hu.hasDerivWithinAt ht, fun t ht ↦ hu.hasDerivAt ht,
      fun t ht ↦ by simpa only [hu.apply_zero] using
        lemma_ncf_two_bound hH z X ht fun s hs ↦ (hu.restrict_Icc ht).hasDerivWithinAt hs,
      fun w hw0 hw ↦ huniq w ⟨hw0, fun _ _ ↦ mem_univ _, hw⟩⟩
  · exfalso
    let R : ℝ := ‖u₀‖ * Real.exp (2 * T_max * sphereOutputSup X H * ‖z‖)
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _)
    have hbd := lemma_ncf_two_bound hH z X ht₀.1 fun s hs ↦
      (hu_ico.restrict_Icc ht₀.1 ht₀.2).hasDerivWithinAt hs
    rw [hu_ico.apply_zero] at hbd
    have hfac : 0 ≤ 4 * sphereOutputSup X H * ‖z‖ := by
      have := sphereOutputSup_nonneg X H; positivity
    have hexp_le : Real.exp (4 * t₀ * sphereOutputSup X H * ‖z‖) ≤
        Real.exp (4 * T_max * sphereOutputSup X H * ‖z‖) :=
      Real.exp_le_exp.mpr (by nlinarith [ht₀.2])
    have hR_sq : R ^ 2 = ‖u₀‖ ^ 2 * Real.exp (4 * T_max * sphereOutputSup X H * ‖z‖) := by
      dsimp only [R]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; norm_num; ring
    refine hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_zero_iff.mpr ?_)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u₀) (Real.exp_pos _).le)).mp ?_
    rw [hR_sq]; exact hbd.trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))

/-- Unconditional form of `ncf_two_add_bound_counterexample` requiring no ambient o-minimal
structure parameter (`H` is polynomial and hence definable in every `Real.OMinimalStructure`). -/
theorem ncf_two_add_bound_counterexample_unconditional :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ x, LocallyLipschitz (H x)) ∧
      (∀ x (c : ℝ), 0 < c → ∀ w, H x (c • w) = c ^ (2 : ℝ) * H x w) ∧
      (∀ x, Differentiable ℝ (H x)) ∧
      (∀ x, LocallyLipschitz (fun w ↦ gradient (H x) w)) ∧
      (∀ D : Real.OMinimalStructure, ∀ x,
        D.IsDefinableFun Set.univ (fun w : Fin 1 → ℝ ↦ H x (WithLp.toLp 2 w))) ∧
      u 0 = WithLp.toLp 2 ![2] ∧
      (∀ t : ℝ, HasDerivAt u (gradient (ncf z X H) (u t)) t) ∧
      ‖u 0‖ ^ 2 + Real.exp (4 * 1 * sphereOutputSup X H * ‖z‖) < ‖u 1‖ ^ 2 := by
  let H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ ‖w‖ ^ 2
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (2 * t) • w₀
  have hcd : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) :=
    (show (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) = fun w ↦ ⟪w, w⟫_ℝ from
      funext fun w ↦ (real_inner_self_eq_norm_sq w).symm) ▸ (contDiff_id.inner ℝ contDiff_id)
  have hncf_eq : ncf z X H = fun w ↦ ‖w‖ ^ 2 := by
    ext w; rw [ncf_apply, Fin.sum_univ_one]; simp [z, H]
  have hz_norm : ‖z‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [z]
  have hw₀_norm : ‖w₀‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [w₀, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hbeta : sphereOutputSup X H = 1 := by
    have hunit : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ = 1 → ‖netOutputVec X H w‖ = 1 := fun w hw ↦ by
      have h1 : ‖netOutputVec X H w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [H, hw]
      exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg (netOutputVec X H w)])
    rw [sphereOutputSup_def, show ((fun w : EuclideanSpace ℝ (Fin 1) ↦
        ‖netOutputVec X H w‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = {1} from by
      ext r; simp only [mem_image, mem_sphere_zero_iff_norm, mem_singleton_iff]
      exact ⟨fun ⟨w, hw, hr⟩ ↦ hr ▸ hunit w hw, fun hr ↦ ⟨z, hz_norm, hr ▸ hunit z hz_norm⟩⟩,
      csSup_singleton]
  refine ⟨H, X, z, u, fun _ ↦ (hcd.of_le (by simp)).locallyLipschitz,
    fun _ c hc w ↦ by dsimp only [H]; rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
      Real.rpow_two],
    fun _ ↦ hcd.differentiable (by simp), fun _ ↦ ?_, fun D _ ↦ ?_,
    by simp [u, w₀], fun t ↦ ?_, ?_⟩
  · rw [show (fun w : EuclideanSpace ℝ (Fin 1) ↦ gradient (H 0) w) = fun w ↦ (2 : ℝ) • id w from
      funext fun w ↦ (hasGradientAt_normSq w).gradient]
    exact locallyLipschitz_const_smul (2 : ℝ) LipschitzWith.id.locallyLipschitz
  · have hproj := Real.OMinimalStructure.IsDefinableFun.proj
      (Real.OMinimalStructure.IsDefinable.univ D 1) 0
    refine (hproj.mul hproj).congr fun w _ ↦ ?_
    dsimp only [H]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq]
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul 2).exp
    refine (hexp.smul_const w₀).congr_deriv ?_
    rw [show gradient (ncf z X H) (u t) = (2 : ℝ) • u t from by
      rw [hncf_eq]; exact (hasGradientAt_normSq _).gradient]
    dsimp only [u]; rw [smul_smul]
  · have hu0_sq : ‖u 0‖ ^ 2 = 4 := by simp [u, hw₀_norm]; norm_num
    have hu1_sq : ‖u 1‖ ^ 2 = 4 * Real.exp 4 := by
      dsimp only [u]; rw [mul_one, norm_smul, Real.norm_of_nonneg (Real.exp_pos 2).le, hw₀_norm,
        mul_pow, ← Real.exp_nat_mul]; norm_num; ring
    rw [hu0_sq, hu1_sq, hbeta, hz_norm]; norm_num; linarith [Real.add_one_le_exp (4 : ℝ)]

/-- **Counterexample to the additive intermediate bound (`main.tex:1971`)**: for the 1-dimensional
2-homogeneous network $H(x; w) = \|w\|_2^2$ with $X = [0]$, $z = [1]$, $u(0) = [2]$, and $T = 1$,
the exact solution $u(t) = [2 e^{2t}]$ satisfies $\|u(1)\|_2^2 = 4 e^4 > 4 + e^4 =
\|u(0)\|_2^2 + \exp(4 T \beta \|z\|_2)$. -/
theorem ncf_two_add_bound_counterexample (D : Real.OMinimalStructure)
    (hD_exp : D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ Real.exp (t 0))) :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsSmoothHomogeneousNet 2 H ∧
      u 0 = WithLp.toLp 2 ![2] ∧
      (∀ t : ℝ, HasDerivAt u (gradient (ncf z X H) (u t)) t) ∧
      ‖u 0‖ ^ 2 + Real.exp (4 * 1 * sphereOutputSup X H * ‖z‖) < ‖u 1‖ ^ 2 := by
  obtain ⟨H, X, z, u, hlip, hhom, hdiff, hgrad_lip, hdef, hu0, hud, hlt⟩ :=
    ncf_two_add_bound_counterexample_unconditional
  exact ⟨H, X, z, u, ⟨by norm_num, hlip, ⟨D, hD_exp, hdef D⟩, hhom, hdiff, hgrad_lip⟩,
    hu0, hud, hlt⟩

end NCFTwo

/-! ### 9. Lemma 23: Projected Gradient Ascent vs. Adaptive Gradient Ascent -/

section GDPGD

/-- **Equivalence of projected gradient ascent and adaptive gradient ascent (Lemma 23, repaired
exponent `q - 2`)**: for any differentiable positively `q`-homogeneous objective `F` (`q > 0`),
positive scalings `c t > 0`, and sequences `v(t+1) = c_t (v(t) + η ∇F(v(t)))` and
`u(t+1) = u(t) + η_t ∇F(u(t))` with `η_t = η (∏_{m=0}^{t-1} c_m)^{q - 2}`, we have
`v(T) = (∏_{m=0}^{T-1} c_m) u(T)` for all `T : ℕ`. -/
theorem lemma_gd_pgd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {q : ℝ} (hq : 0 < q) (hF_diff : Differentiable ℝ F)
    (hF_hom : ∀ a : ℝ, 0 < a → ∀ w : E, F (a • w) = a ^ q * F w)
    (w₀ : E) (η : ℝ) (c : ℕ → ℝ) (hc : ∀ t : ℕ, 0 < c t)
    (v u : ℕ → E)
    (hv0 : v 0 = w₀) (hv_step : ∀ t : ℕ, v (t + 1) = c t • (v t + η • gradient F (v t)))
    (hu0 : u 0 = w₀)
    (hu_step : ∀ t : ℕ,
      u (t + 1) = u t + (η * (∏ m ∈ Finset.range t, c m) ^ (q - 2)) • gradient F (u t)) :
    ∀ T : ℕ, v T = (∏ m ∈ Finset.range T, c m) • u T := by
  intro T
  induction T with
  | zero => simp [hv0, hu0]
  | succ t ih =>
      let P : ℝ := ∏ m ∈ Finset.range t, c m
      have hP : 0 < P := Finset.prod_pos fun m _ ↦ hc m
      have hgrad : gradient F (v t) = P ^ (q - 1) • gradient F (u t) := by
        rw [ih]; exact lemma_euler_gen_grad_smul hq hF_diff hF_hom (u t) P hP.le
      have hexp : η * P ^ (q - 1) = P * (η * P ^ (q - 2)) := by
        have hP_pow : P * P ^ (q - 2) = P ^ (q - 1) := by
          nth_rw 1 [← Real.rpow_one P]; rw [← Real.rpow_add hP]; congr 1; ring
        rw [← hP_pow]; ring
      rw [hv_step t, hu_step t, hgrad, ih, smul_smul, hexp, mul_smul, ← smul_add, smul_smul,
        Finset.prod_range_succ, mul_comm P (c t)]

private noncomputable def maxCube (x : ℝ) : ℝ := (max x 0) ^ 3

private lemma hasDerivAt_maxCube (x : ℝ) : HasDerivAt maxCube (3 * (max x 0) ^ 2) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simpa [max_eq_right hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ by simp [maxCube, max_eq_right hy.le])
  · rw [show (3 : ℝ) * (max (0 : ℝ) 0) ^ 2 = 0 by simp, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ ‖t‖ ^ 2) (fun t ↦ ?_) ?_
    · simp only [maxCube, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, norm_mul, norm_inv]
      rcases le_or_gt t 0 with ht | ht
      · rw [zero_add, max_eq_right ht]; simp [sq_nonneg t]
      · rw [zero_add, max_eq_left ht.le, norm_pow, show ‖t‖ ^ 3 = ‖t‖ * ‖t‖ ^ 2 by ring,
          ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht.ne'), one_mul]
    · simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        ((continuous_norm.tendsto (0 : ℝ)).pow 2).mono_left nhdsWithin_le_nhds
  · simpa [max_eq_left hx.le] using ((hasDerivAt_id' x).pow 3).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by simp [maxCube, max_eq_left hy.le])

/-- **Counterexample to the `L - 2` exponent in Lemma 23 (`main.tex:1982`)**: for the
1-dimensional differentiable positively `3`-homogeneous function $F(w) = \max(w, 0)^3$ (`q = 3`,
`L = 2`), with $w_0 = [1]$, $\eta = 1$, $c_0 = 2$, and $c_1 = 1$, using `L - 2` instead of `q - 2`
yields $v(2) = [200] \ne [104] = (c_0 c_1) u(2)$. -/
theorem gd_pgd_lemma_L_vs_q_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (q L : ℝ)
      (w₀ : EuclideanSpace ℝ (Fin 1)) (η : ℝ) (c : ℕ → ℝ)
      (v u_bad : ℕ → EuclideanSpace ℝ (Fin 1)),
      0 < q ∧ 2 ≤ q ∧ Differentiable ℝ F ∧
      (∀ a : ℝ, 0 < a → ∀ w, F (a • w) = a ^ q * F w) ∧
      (∀ t : ℕ, 0 < c t) ∧
      v 0 = w₀ ∧ (∀ t : ℕ, v (t + 1) = c t • (v t + η • gradient F (v t))) ∧
      u_bad 0 = w₀ ∧
      (∀ t : ℕ, u_bad (t + 1) =
        u_bad t + (η * (∏ m ∈ Finset.range t, c m) ^ (L - 2)) • gradient F (u_bad t)) ∧
      v 2 ≠ (∏ m ∈ Finset.range 2, c m) • u_bad 2 := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let pi₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ maxCube (w.ofLp 0)
  have hF_grad_at : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasGradientAt F ((3 * (max (w.ofLp 0) 0) ^ 2) • e₁) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasDerivAt_maxCube (w.ofLp 0)).comp_hasFDerivAt w pi₀.hasFDerivAt).congr_fderiv ?_
    ext y
    simp [pi₀, e₁, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hF_grad : ∀ w : EuclideanSpace ℝ (Fin 1),
      gradient F w = (3 * (max (w.ofLp 0) 0) ^ 2) • e₁ := fun w ↦ (hF_grad_at w).gradient
  have hF_hom : ∀ a : ℝ, 0 < a → ∀ w : EuclideanSpace ℝ (Fin 1),
      F (a • w) = a ^ (3 : ℝ) * F w := fun a ha w ↦ by
    have hmax : max (a * w.ofLp 0) 0 = a * max (w.ofLp 0) 0 := by
      rcases le_or_gt (w.ofLp 0) 0 with hw | hw
      · rw [max_eq_right hw, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.le hw), mul_zero]
      · rw [max_eq_left hw.le, max_eq_left (mul_nonneg ha.le hw.le)]
    dsimp only [F, maxCube]; rw [PiLp.smul_apply, smul_eq_mul, hmax, mul_pow,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1
  let v : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec e₁ fun t prev ↦ c t • (prev + (1 : ℝ) • gradient F prev)
  let u_bad : ℕ → EuclideanSpace ℝ (Fin 1) := Nat.rec e₁ fun t prev ↦
    prev + ((1 : ℝ) * (∏ m ∈ Finset.range t, c m) ^ ((2 : ℝ) - 2)) • gradient F prev
  have hv_coord : ∀ t : ℕ,
      (v (t + 1)).ofLp 0 = c t * ((v t).ofLp 0 + 3 * (max ((v t).ofLp 0) 0) ^ 2) := fun t ↦ by
    change (c t • (v t + (1 : ℝ) • gradient F (v t))).ofLp 0 = _
    rw [hF_grad (v t), PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp [e₁]
  have hu_coord : ∀ t : ℕ,
      (u_bad (t + 1)).ofLp 0 = (u_bad t).ofLp 0 + 3 * (max ((u_bad t).ofLp 0) 0) ^ 2 := fun t ↦ by
    change (u_bad t + ((1 : ℝ) * (∏ m ∈ Finset.range t, c m) ^ ((2 : ℝ) - 2)) •
      gradient F (u_bad t)).ofLp 0 = _
    rw [hF_grad (u_bad t), sub_self, Real.rpow_zero, mul_one, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply]; simp [e₁]
  have hv0 : (v 0).ofLp 0 = 1 := by simp [v, e₁]
  have hv1 : (v 1).ofLp 0 = 8 := by
    rw [show v 1 = v (0 + 1) from rfl, hv_coord 0, hv0]; simp [c]; norm_num
  have hv2 : (v 2).ofLp 0 = 200 := by
    rw [show v 2 = v (1 + 1) from rfl, hv_coord 1, hv1]; simp [c]; norm_num
  have hu0 : (u_bad 0).ofLp 0 = 1 := by simp [u_bad, e₁]
  have hu1 : (u_bad 1).ofLp 0 = 4 := by
    rw [show u_bad 1 = u_bad (0 + 1) from rfl, hu_coord 0, hu0]; norm_num
  have hu2 : (u_bad 2).ofLp 0 = 52 := by
    rw [show u_bad 2 = u_bad (1 + 1) from rfl, hu_coord 1, hu1]; norm_num
  refine ⟨F, 3, 2, e₁, 1, c, v, u_bad, by norm_num, by norm_num,
    fun w ↦ (hF_grad_at w).differentiableAt, hF_hom,
    fun t ↦ by dsimp only [c]; split_ifs <;> norm_num, rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl,
    fun heq ↦ ?_⟩
  have hcoord := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) heq
  rw [hv2, PiLp.smul_apply, hu2, Finset.prod_range_succ, Finset.prod_range_one] at hcoord
  simp [c] at hcoord; norm_num at hcoord

end GDPGD

end Papers.arxiv_2403_08121

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v3, https://arxiv.org/abs/2407.11228v3,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.LinearizedStep
public import Papers.arxiv_2407_11228.NonlinearStep
public import Papers.arxiv_2407_11228.WeakSolution

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import PaperLib.Topology.FixedPoint.FanGlicksberg
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Schauder Fixed Point, $H^1(\Omega)$ Regularity, Initial Regularization, and Strict Bounds

Formalizes the Schauder fixed-point step, $H^1(\Omega)$ lifting and discrete ECM gradient estimate,
initial data clamping, recursive implicit Euler sequence, strict interior box bounds, and discrete
weak-solution step/sequence verification for Crossley, Pietschmann, and Schmidtchen
(`arXiv:2407.11228`), under standard Lean axioms.

## Main declarations

* Schauder fixed-point existence and $H^1(\Omega)$ step regularity:
  `Papers.«arxiv-2407.11228».exists_schauder_fixedPoint_euler`,
  `Papers.«arxiv-2407.11228».grad_m_step_le_of_fixedPoint`,
  `Papers.«arxiv-2407.11228».exists_eulerFixedPoint_H1`,
  `Papers.«arxiv-2407.11228».eulerFixedPointStep`,
  `Papers.«arxiv-2407.11228».eulerFixedPointStep_spec`.
* Initial data regularization:
  `Papers.«arxiv-2407.11228».regularizeInitialM`,
  `Papers.«arxiv-2407.11228».value_regularizeInitialM_ae`,
  `Papers.«arxiv-2407.11228».regularizeInitialM_bounds_ae`,
  `Papers.«arxiv-2407.11228».norm_gradient_regularizeInitialM_le`,
  `Papers.«arxiv-2407.11228».norm_value_regularizeInitialM_sub_le`,
  `Papers.«arxiv-2407.11228».regularizeInitialU`,
  `Papers.«arxiv-2407.11228».regularizeInitialU_apply_ae`,
  `Papers.«arxiv-2407.11228».inAdmissibleBox_regularizeInitial`,
  `Papers.«arxiv-2407.11228».norm_regularizeInitialU_sub_le`.
* Recursive implicit Euler sequence and strict interior bounds:
  `Papers.«arxiv-2407.11228».eulerStepSeq`, `Papers.«arxiv-2407.11228».eulerStepU`,
  `Papers.«arxiv-2407.11228».eulerStepM`, `Papers.«arxiv-2407.11228».eulerStepW`,
  `Papers.«arxiv-2407.11228».eulerStepM_zero`,
  `Papers.«arxiv-2407.11228».eulerStep_strict_bounds`,
  `Papers.«arxiv-2407.11228».eulerStep_inStrictAdmissibleBox`,
  `Papers.«arxiv-2407.11228».eulerStep_isDiscreteEulerStep`,
  `Papers.«arxiv-2407.11228».eulerStep_isImplicitEulerSeq`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Initial regularization (`arxiv-update.tex:203-206`): `regularizeInitialM`, `regularizeInitialU`,
    `inAdmissibleBox_regularizeInitial`, `norm_value_regularizeInitialM_sub_le`,
    `norm_regularizeInitialU_sub_le`.
  * `\label{thm:fixed-point}` and `\label{eq:regularity-m}`: `exists_schauder_fixedPoint_euler`,
    `grad_m_step_le_of_fixedPoint`, `exists_eulerFixedPoint_H1`, `eulerFixedPointStep`.
  * `\label{thm:strict_bounds}` (`\label{thm:stability}`): `eulerStep_strict_bounds`,
    `eulerStep_inStrictAdmissibleBox`.
  * Corollary (`arxiv-update.tex:410-415`, `\label{eq:implicit-euler}`):
    `eulerStep_isDiscreteEulerStep`, `eulerStep_isImplicitEulerSeq`.

## Formalization notes

* Clamping $m_0 := \max(\tau, \min(m_{\mathrm{in}}, 1 - \tau))$ with $u_0 = u_{\mathrm{in}}$ can
  violate $u_0 + m_0 \le 1$; setting $u_0 := \max(0, \min(u_{\mathrm{in}}, 1 - m_0))$
  (`regularizeInitialU`) preserves $0 \le u_0, m_0$ and $u_0 + m_0 \le 1$ with
  $\|u_0 - u_{\mathrm{in}}\|_{L^2} \le \tau \sqrt{|\Omega|}$ (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section MazurSchauder

private lemma isCompact_closure_convexHull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K₀ : Set X} (hK₀ : IsCompact K₀) :
    IsCompact (closure (convexHull ℝ K₀)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_closure.mpr ?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hK₀.totallyBounded (ε / 2) (half_pos hε)
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp
    (ht_fin.isCompact_convexHull ℝ).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨s, hs_fin, fun x hx ↦ ?_⟩
  rw [convexHull_eq] at hx; rcases hx with ⟨ι, u, w, z, hw₀, hw₁, hz, rfl⟩
  have hex : ∀ i ∈ u, ∃ y, y ∈ t ∧ dist (z i) y < ε / 2 := fun i hi ↦ by
    obtain ⟨y, hy_t, hy_d⟩ := Set.mem_iUnion₂.mp (ht_cov (hz i hi))
    exact ⟨y, hy_t, Metric.mem_ball.mp hy_d⟩
  classical
  let y : ι → X := fun i ↦ if hi : i ∈ u then (hex i hi).choose else 0
  have hy_mem : ∀ i ∈ u, y i ∈ t := fun i hi ↦ by
    dsimp only [y]; rw [dite_eq_left hi]; exact (hex i hi).choose_spec.1
  have hy_dist : ∀ i ∈ u, ‖z i - y i‖ < ε / 2 := fun i hi ↦ by
    dsimp only [y]; rw [dite_eq_left hi, ← dist_eq_norm]; exact (hex i hi).choose_spec.2
  obtain ⟨c, hc_s, hc_ball⟩ := Set.mem_iUnion₂.mp
    (hs_cov (u.centerMass_mem_convexHull hw₀ (hw₁.symm ▸ zero_lt_one) hy_mem))
  refine Set.mem_iUnion₂.mpr ⟨c, hc_s, Metric.mem_ball.mpr ?_⟩
  have hdiff : dist (u.centerMass w z) (u.centerMass w y) ≤ ε / 2 := by
    rw [u.centerMass_eq_of_sum_1 _ hw₁, u.centerMass_eq_of_sum_1 _ hw₁, dist_eq_norm,
      ← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ u, (w i • z i - w i • y i)‖
        ≤ ∑ i ∈ u, w i * (ε / 2) := (norm_sum_le u _).trans (Finset.sum_le_sum fun i hi ↦ by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw₀ i hi)]
          exact mul_le_mul_of_nonneg_left (hy_dist i hi).le (hw₀ i hi))
      _ = ε / 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
  exact (dist_triangle _ (u.centerMass w y) c).trans_lt (by linarith [Metric.mem_ball.mp hc_ball])

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Schauder fixed-point existence in `admissibleSet Ω` for `S₂ ∘ S₁` when `τ * lam < 1`. -/
theorem exists_schauder_fixedPoint_euler [Nontrivial E] {E₀ : Type*} [MeasurableSpace E₀]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀]
    (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hm_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ m_prev x ∧ m_prev x ≤ 1) :
    ∃ p ∈ admissibleSet Ω, operatorS2 τ lam m_prev (operatorS1 Ω hτ u_prev p) = p := by
  let K₀ := operatorS2 τ lam m_prev '' closure (operatorS1 Ω hτ u_prev '' admissibleSet Ω)
  let K := closure (convexHull ℝ K₀)
  have hK_comp : IsCompact K := isCompact_closure_convexHull
    ((isCompact_closure_image_operatorS1 Ω hLip hBounded hτ u_prev).image
      (continuous_operatorS2 hτ hlam hτlam m_prev))
  have hK₀_sub : K₀ ⊆ admissibleSet Ω := by
    rintro _ ⟨w, _, rfl⟩; exact operatorS2_inAdmissibleBox Ω hτ hlam hm_prev w
  have hK_sub : K ⊆ admissibleSet Ω :=
    closure_minimal (convexHull_min hK₀_sub (convex_admissibleSet Ω)) (isClosed_admissibleSet Ω)
  have hK_ne : K.Nonempty := by
    rcases nonempty_admissibleSet Ω with ⟨p₀, hp₀⟩
    exact ⟨_, subset_closure (subset_convexHull ℝ K₀ ⟨_, subset_closure ⟨p₀, hp₀, rfl⟩, rfl⟩)⟩
  let f := fun p ↦ operatorS2 τ lam m_prev (operatorS1 Ω hτ u_prev p)
  have hf_cont : ContinuousOn f K := (continuous_operatorS2 hτ hlam hτlam m_prev).comp_continuousOn
    ((continuousOn_operatorS1 Ω hτ u_prev).mono hK_sub)
  have hf_maps : Set.MapsTo f K K := fun p hp ↦
    subset_closure (subset_convexHull ℝ K₀ ⟨_, subset_closure ⟨p, hK_sub hp, rfl⟩, rfl⟩)
  obtain ⟨p, hpK, hfp⟩ := exists_isFixedPt_of_locallyConvexSpace hK_ne hK_comp
    (convex_convexHull ℝ K₀).closure hf_cont hf_maps
  exact ⟨p, hK_sub hpK, hfp⟩

end MazurSchauder

section FixedPointH1

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private def sigmoidShift (s : ℝ) : ℝ := sigmoid s - sigmoid 0
private lemma contDiff_sigmoidShift : ContDiff ℝ 1 sigmoidShift :=
  contDiff_sigmoid.sub contDiff_const
private lemma sigmoidShift_zero : sigmoidShift 0 = 0 := sub_self _
private lemma deriv_sigmoidShift (s : ℝ) : deriv sigmoidShift s = deriv sigmoid s :=
  deriv_sub_const (f := sigmoid) (x := s) (sigmoid 0)
private lemma nnnorm_deriv_sigmoidShift_le (s : ℝ) : ‖deriv sigmoidShift s‖₊ ≤ (1 / 4 : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, deriv_sigmoidShift, Real.norm_eq_abs]
  simpa using abs_deriv_sigmoid_le s

private def w1pSigmoid {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (w : W1p volume Ω 2) : W1p volume Ω 2 :=
  W1p.contDiffComp (p := 2) ENNReal.ofNat_ne_top contDiff_sigmoidShift
    nnnorm_deriv_sigmoidShift_le sigmoidShift_zero w + W1p.const (sigmoid 0)

private lemma value_w1pSigmoid_ae {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (w : W1p volume Ω 2) : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value (w1pSigmoid w) x = sigmoid (W1p.value w x) := by
  let comp := W1p.contDiffComp (p := 2) ENNReal.ofNat_ne_top contDiff_sigmoidShift
    nnnorm_deriv_sigmoidShift_le sigmoidShift_zero w
  filter_upwards [W1p.value_add_const_ae comp (sigmoid 0),
    W1p.value_contDiffComp_ae (p := 2) ENNReal.ofNat_ne_top contDiff_sigmoidShift
      nnnorm_deriv_sigmoidShift_le sigmoidShift_zero w] with x hadd hcomp
  change W1p.value (comp + W1p.const (sigmoid 0)) x = _
  rw [hadd, hcomp, sigmoidShift, sub_add_cancel]

private lemma gradient_w1pSigmoid_ae {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (w : W1p volume Ω 2) : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.gradient (w1pSigmoid w) x = deriv sigmoid (W1p.value w x) • W1p.gradient w x := by
  rw [w1pSigmoid, W1p.gradient_add_const]
  filter_upwards [W1p.gradient_contDiffComp_ae (p := 2) ENNReal.ofNat_ne_top contDiff_sigmoidShift
    nnnorm_deriv_sigmoidShift_le sigmoidShift_zero w] with x hg
  rw [hg, deriv_sigmoidShift]

private lemma box_m_of_admissible {Ω : Opens E} {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : InAdmissibleBox Ω u m) : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ m x ∧ m x ≤ 1 :=
  ((inAdmissibleBox_def Ω u m).mp h).mono fun _ hx ↦ ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩

private lemma box_u_of_admissible {Ω : Opens E} {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : InAdmissibleBox Ω u m) : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u x ∧ u x ≤ 1 :=
  ((inAdmissibleBox_def Ω u m).mp h).mono fun _ hx ↦ ⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩

private lemma one_sub_w1p_spec {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (m : W1p volume Ω 2)
    (hm : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value m x ∧ W1p.value m x ≤ 1) :
    let v : W1p volume Ω 2 := -m + W1p.const 1
    (∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value v x = 1 - W1p.value m x) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.gradient v x = -W1p.gradient m x) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v x| ≤ 1) := by
  dsimp only; let v : W1p volume Ω 2 := -m + W1p.const 1
  have hv : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value v x = 1 - W1p.value m x := by
    filter_upwards [W1p.value_add_const_ae (-m) 1, W1p.value_neg_ae m] with x hadd hneg
    change W1p.value (-m + W1p.const 1) x = _; rw [hadd, hneg, Pi.neg_apply]; ring
  have hg : W1p.gradient v = -W1p.gradient m := by
    dsimp only [v]; rw [W1p.gradient_add_const, W1p.gradient_neg]
  refine ⟨hv, hg ▸ Lp.coeFn_neg (W1p.gradient m), ?_⟩
  filter_upwards [hv, hm] with x hvx hmx
  rw [hvx, abs_of_nonneg (by linarith [hmx.2])]; linarith [hmx.1]

private lemma exists_w1p_lift_operatorS2 (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (m_prev w : W1p volume Ω 2)
    (hm_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value m_prev x ∧ W1p.value m_prev x ≤ 1) :
    ∃ u_k m_k : W1p volume Ω 2,
      W1p.value u_k = (operatorS2 τ lam (W1p.value m_prev) (W1p.value w)).1 ∧
      W1p.value m_k = (operatorS2 τ lam (W1p.value m_prev) (W1p.value w)).2 := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have htl_pos : 0 < τ * lam := mul_pos hτ hlam
  let a_w : W1p volume Ω 2 := w1pSigmoid w; let c_k : W1p volume Ω 2 := (τ * lam) • a_w
  have hc_val : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value c_k x = τ * lam * sigmoid (W1p.value w x) := by
    filter_upwards [W1p.value_smul_ae (τ * lam) a_w, value_w1pSigmoid_ae w] with x hs ha
    change W1p.value ((τ * lam) • a_w) x = _; rw [hs, Pi.smul_apply, smul_eq_mul, ha]
  have hc_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value c_k x ∧ W1p.value c_k x ≤ τ * lam :=
    hc_val.mono fun x hcx ↦ hcx ▸ ⟨mul_nonneg htl_pos.le (sigmoid_pos _).le,
      mul_le_of_le_one_right htl_pos.le (sigmoid_lt_one _).le⟩
  let oneAddC : W1p volume Ω 2 := c_k + W1p.const 1
  have h1c_val : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value oneAddC x = 1 + W1p.value c_k x :=
    (W1p.value_add_const_ae c_k 1).mono fun _ hx ↦ by
      change W1p.value (c_k + W1p.const 1) _ = _; linarith [hx]
  have h1c_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value oneAddC x| ≤ 2 := by
    filter_upwards [h1c_val, hc_bounds] with x hv hc
    rw [hv, abs_of_nonneg (by linarith [hc.1])]; linarith [hc.2]
  obtain ⟨sq1c, hsq_val, _⟩ := exists_w1p_mul_of_ae_abs_le Ω (M := 2) (by norm_num) h1c_abs h1c_abs
  obtain ⟨cmProd, hcm_val, _⟩ := exists_w1p_mul_of_ae_abs_le Ω zero_le_one
    (hc_bounds.mono fun _ hc ↦ by rw [abs_of_nonneg hc.1]; linarith [hc.2])
    (hm_prev.mono fun _ hm ↦ by rw [abs_of_nonneg hm.1]; exact hm.2)
  let discW : W1p volume Ω 2 := sq1c - (4 : ℝ) • cmProd
  have hdisc_val : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value discW x = (1 + W1p.value c_k x) ^ 2 - 4 * W1p.value c_k x * W1p.value m_prev x := by
    filter_upwards [W1p.value_sub_ae sq1c ((4 : ℝ) • cmProd),
      W1p.value_smul_ae (4 : ℝ) cmProd, hsq_val, h1c_val, hcm_val] with x hs hsm hsq h1c hcm
    change W1p.value (sq1c - (4 : ℝ) • cmProd) x = _
    rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hsq, h1c, hcm]; ring
  have hdisc_ge : ∀ᵐ x ∂volume.restrict (Ω : Set E), (1 - τ * lam) ^ 2 ≤ W1p.value discW x := by
    filter_upwards [hdisc_val, hc_bounds, hm_prev] with x hdv hc hm
    rw [hdv, show (1 + W1p.value c_k x) ^ 2 - 4 * W1p.value c_k x * W1p.value m_prev x =
      (1 - W1p.value c_k x) ^ 2 + 4 * W1p.value c_k x * (1 - W1p.value m_prev x) by ring]
    have h1 := sq_le_sq' (by linarith [hc.2])
      (by linarith [hc.2] : 1 - τ * lam ≤ 1 - W1p.value c_k x)
    nlinarith [hc.1, hm.2]
  obtain ⟨sqrtD, hsqrt_val, _⟩ := W1p.exists_value_gradient_ae_eq_rpow hp2
    (sq_pos_of_pos (sub_pos.mpr hτlam)) (r := 1 / 2) (by norm_num) hdisc_ge
  let denomW : W1p volume Ω 2 := oneAddC + sqrtD
  have hdenom_val : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value denomW x = (1 + W1p.value c_k x) +
      Real.sqrt ((1 + W1p.value c_k x) ^ 2 - 4 * W1p.value c_k x * W1p.value m_prev x) := by
    filter_upwards [W1p.value_add_ae oneAddC sqrtD, h1c_val, hsqrt_val, hdisc_val]
      with x hadd h1c hs hd
    change W1p.value (oneAddC + sqrtD) x = _
    rw [hadd, Pi.add_apply, h1c, hs, ← Real.sqrt_eq_rpow, hd]
  have hdenom_ge : ∀ᵐ x ∂volume.restrict (Ω : Set E), 2 ≤ W1p.value denomW x := by
    filter_upwards [hdenom_val, hc_bounds, hm_prev] with x hdv hc hm
    rw [hdv]
    have hsq : |1 - W1p.value c_k x| ^ 2 ≤
        (1 + W1p.value c_k x) ^ 2 - 4 * W1p.value c_k x * W1p.value m_prev x := by
      rw [sq_abs]; nlinarith [hc.1, hm.2]
    linarith [Real.le_sqrt_of_sq_le hsq, le_abs_self (1 - W1p.value c_k x)]
  obtain ⟨invDenom, hinv_val, _⟩ := W1p.exists_value_gradient_ae_eq_rpow hp2 (ε := 2) (by norm_num)
    (r := -1) (by norm_num) hdenom_ge
  have h2m_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value ((2 : ℝ) • m_prev) x| ≤ 2 := by
    filter_upwards [W1p.value_smul_ae (2 : ℝ) m_prev, hm_prev] with x hs hm
    rw [hs, Pi.smul_apply, smul_eq_mul, abs_of_nonneg (by linarith [hm.1])]; linarith [hm.2]
  have hinv_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value invDenom x| ≤ 2 := by
    filter_upwards [hinv_val, hdenom_ge] with x hiv hdg
    rw [hiv, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr (by linarith))]
    exact (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num)
  obtain ⟨m_k, hmk_val, _⟩ := exists_w1p_mul_of_ae_abs_le Ω (M := 2) (by norm_num) h2m_abs hinv_abs
  have hmk_eq : W1p.value m_k = (operatorS2 τ lam (W1p.value m_prev) (W1p.value w)).2 := by
    refine Lp.ext ?_
    filter_upwards [hmk_val, W1p.value_smul_ae (2 : ℝ) m_prev, hinv_val, hdenom_val, hc_val,
      operatorS2M_apply_ae hτ.le hlam.le hm_prev (W1p.value w)] with x hmv hs hiv hdv hcv hs2m
    rw [operatorS2_snd, hs2m, ecmFromEntropy_def, solveECMPointwise_def, hmv, hs, Pi.smul_apply,
      smul_eq_mul, hiv, Real.rpow_neg_one, hdv, hcv, div_eq_mul_inv]
  have ha_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value a_w x| ≤ 1 :=
    (value_w1pSigmoid_ae w).mono fun x ha ↦ by
      change |W1p.value (w1pSigmoid w) x| ≤ 1
      rw [ha, abs_of_pos (sigmoid_pos _)]; exact (sigmoid_lt_one _).le
  have hmk_box : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value m_k x ∧ W1p.value m_k x ≤ 1 := by
    rw [hmk_eq]
    exact (operatorS2_mem_box hτ hlam hm_prev (W1p.value w)).mono fun _ hx ↦
      ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩
  obtain ⟨h1m_val, _, h1m_abs⟩ := one_sub_w1p_spec m_k hmk_box
  obtain ⟨u_k, huk_val, _⟩ := exists_w1p_mul_of_ae_abs_le Ω zero_le_one ha_abs h1m_abs
  refine ⟨u_k, m_k, Lp.ext ?_, hmk_eq⟩
  filter_upwards [huk_val, value_w1pSigmoid_ae w, h1m_val,
    operatorS2U_apply_ae hτ.le hlam.le hm_prev (W1p.value w)] with x huv ha h1m hs2u
  rw [operatorS2_fst, hs2u, huv, h1m, hmk_eq, operatorS2_snd]
  change W1p.value (w1pSigmoid w) x * _ = _; rw [ha]

/-- Discrete ECM `H¹(Ω)` gradient estimate across a single nonlinear implicit Euler step: when
`0 < τ * lam < 1` and `0 ≤ m_k ≤ 1` a.e. satisfies `(m_k - m_prev) / τ = -lam * sigmoid w_k * m_k *
(1 - m_k)`, `‖∇m_k‖` is controlled by `(1 / (1 - τ * lam)) * (τ * lam * ‖∇w_k‖ + ‖∇m_prev‖)`. -/
theorem grad_m_step_le_of_fixedPoint (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (m_prev m_k w_k : W1p volume Ω 2)
    (hm_k_box : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value m_k x ∧ W1p.value m_k x ≤ 1)
    (hm_eq : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (W1p.value m_k x - W1p.value m_prev x) / τ =
        -lam * sigmoid (W1p.value w_k x) * W1p.value m_k x * (1 - W1p.value m_k x)) :
    ‖W1p.gradient m_k‖ ≤
      (1 / (1 - τ * lam)) * (τ * lam * ‖W1p.gradient w_k‖ + ‖W1p.gradient m_prev‖) := by
  have htl_pos : 0 < τ * lam := mul_pos hτ hlam
  have h1tl : 0 < 1 - τ * lam := sub_pos.mpr hτlam
  have hm_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value m_k x| ≤ 1 :=
    hm_k_box.mono fun _ hm ↦ by rw [abs_of_nonneg hm.1]; exact hm.2
  obtain ⟨h1m_val, h1m_grad, h1m_abs⟩ := one_sub_w1p_spec m_k hm_k_box
  obtain ⟨m1m, hm1m_val, hm1m_grad⟩ := exists_w1p_mul_of_ae_abs_le Ω zero_le_one hm_abs h1m_abs
  have hm1m_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value m1m x| ≤ 1 := by
    filter_upwards [hm1m_val, h1m_val, hm_k_box] with x hv h1v hm
    rw [hv, h1v, abs_of_nonneg (mul_nonneg hm.1 (by linarith [hm.2]))]; nlinarith [hm.1, hm.2]
  have ha_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value (w1pSigmoid w_k) x| ≤ 1 :=
    (value_w1pSigmoid_ae w_k).mono fun _ ha ↦ by
      rw [ha, abs_of_pos (sigmoid_pos _)]; exact (sigmoid_lt_one _).le
  obtain ⟨rhsProd, hrhs_val, hrhs_grad⟩ := exists_w1p_mul_of_ae_abs_le Ω zero_le_one ha_abs hm1m_abs
  have hW_eq : m_k - m_prev = -(τ * lam) • rhsProd := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_sub_ae m_k m_prev, W1p.value_smul_ae (-(τ * lam)) rhsProd,
      hrhs_val, value_w1pSigmoid_ae w_k, hm1m_val, h1m_val, hm_eq]
      with x hsub hsmul hrv hav hm1v h1v hmeq
    have hdiff := (div_eq_iff hτ.ne').mp hmeq
    change W1p.value (m_k - m_prev) x = W1p.value (-(τ * lam) • rhsProd) x
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrv, hm1v, h1v, hav]; linarith
  have hgrad_eq : W1p.gradient m_k - W1p.gradient m_prev = -(τ * lam) • W1p.gradient rhsProd := by
    rw [← W1p.gradient_sub, hW_eq, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  have hae_bound : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖W1p.gradient m_k x‖ ≤
      ((τ * lam) / (1 - τ * lam)) * ‖W1p.gradient w_k x‖ +
        (1 / (1 - τ * lam)) * ‖W1p.gradient m_prev x‖ := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient m_k) (W1p.gradient m_prev),
      hgrad_eq ▸ Lp.coeFn_smul (-(τ * lam)) (W1p.gradient rhsProd), hrhs_grad,
      value_w1pSigmoid_ae w_k, gradient_w1pSigmoid_ae w_k, hm1m_val, hm1m_grad, h1m_val, h1m_grad,
      hm_k_box] with x hgsub hgsmul hrg hav hga hm1v hm1g h1v h1g hmb
    set α := 1 + τ * lam * sigmoid (W1p.value w_k x) * (1 - 2 * W1p.value m_k x)
    set β := τ * lam * (W1p.value m_k x * (1 - W1p.value m_k x)) * deriv sigmoid (W1p.value w_k x)
    have hrel : α • W1p.gradient m_k x = W1p.gradient m_prev x - β • W1p.gradient w_k x := by
      have h1 : W1p.gradient m_k x - W1p.gradient m_prev x =
          (-(τ * lam)) • W1p.gradient rhsProd x := by
        simpa only [Pi.sub_apply, Pi.smul_apply] using hgsub.symm.trans hgsmul
      rw [hrg, hm1v, hm1g, h1v, h1g, hav, hga] at h1
      have hmk_eq' := congrArg (· + W1p.gradient m_prev x) h1; rw [sub_add_cancel] at hmk_eq'
      calc α • W1p.gradient m_k x
          = W1p.gradient m_k x + (τ * lam * sigmoid (W1p.value w_k x)) •
              ((1 - W1p.value m_k x) • W1p.gradient m_k x +
                W1p.value m_k x • -W1p.gradient m_k x) := by dsimp only [α]; module
        _ = W1p.gradient m_prev x - β • W1p.gradient w_k x := by
            nth_rw 1 [hmk_eq']; dsimp only [β]; module
    have hα_ge : 1 - τ * lam ≤ α := by
      have hsig_le := mul_le_of_le_one_right htl_pos.le (sigmoid_lt_one (W1p.value w_k x)).le
      have hsig_nn := mul_nonneg htl_pos.le (sigmoid_pos (W1p.value w_k x)).le
      dsimp only [α]; nlinarith [hmb.2]
    have hβ_abs : |β| ≤ τ * lam := by
      dsimp only [β]
      rw [abs_mul, abs_mul, abs_of_pos htl_pos,
        abs_of_nonneg (mul_nonneg hmb.1 (by linarith [hmb.2]))]
      have h1 : τ * lam * (W1p.value m_k x * (1 - W1p.value m_k x)) ≤ τ * lam :=
        mul_le_of_le_one_right htl_pos.le (by nlinarith [hmb.1, hmb.2])
      exact (mul_le_mul h1 ((abs_deriv_sigmoid_le _).trans (by norm_num))
        (abs_nonneg _) htl_pos.le).trans_eq (mul_one _)
    have hnorm_rel : (1 - τ * lam) * ‖W1p.gradient m_k x‖ ≤
        ‖W1p.gradient m_prev x‖ + (τ * lam) * ‖W1p.gradient w_k x‖ := by
      calc (1 - τ * lam) * ‖W1p.gradient m_k x‖
          ≤ α * ‖W1p.gradient m_k x‖ := mul_le_mul_of_nonneg_right hα_ge (norm_nonneg _)
        _ = ‖W1p.gradient m_prev x - β • W1p.gradient w_k x‖ := by
            rw [← hrel, norm_smul, Real.norm_of_nonneg (h1tl.trans_le hα_ge).le]
        _ ≤ ‖W1p.gradient m_prev x‖ + |β| * ‖W1p.gradient w_k x‖ := by
            simpa only [norm_smul, Real.norm_eq_abs] using
              norm_sub_le (W1p.gradient m_prev x) (β • W1p.gradient w_k x)
        _ ≤ ‖W1p.gradient m_prev x‖ + (τ * lam) * ‖W1p.gradient w_k x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ_abs (norm_nonneg _))
    rw [div_mul_eq_mul_div, one_div_mul_eq_div, ← add_div, le_div_iff₀ h1tl]; linarith
  have hLp := Lp.norm_le_add_of_ae_norm_le
    (f := W1p.gradient m_k) (g := W1p.gradient w_k) (h := W1p.gradient m_prev)
    (div_nonneg htl_pos.le h1tl.le) (div_nonneg zero_le_one h1tl.le) hae_bound
  linarith [show ((τ * lam) / (1 - τ * lam)) * ‖W1p.gradient w_k‖ +
      (1 / (1 - τ * lam)) * ‖W1p.gradient m_prev‖ =
    (1 / (1 - τ * lam)) * (τ * lam * ‖W1p.gradient w_k‖ + ‖W1p.gradient m_prev‖) by ring]

/-- Existence of an `H¹(Ω)` fixed-point step `(u_k, m_k, w_k)` for the regularized implicit Euler
scheme on a bounded Lipschitz domain `Ω` when `0 < τ * lam < 1`, together with the discrete ECM
`H¹(Ω)` gradient bound. -/
theorem exists_eulerFixedPoint_H1 [Nontrivial E] {E₀ : Type*} [MeasurableSpace E₀]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀]
    (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m_prev : W1p volume Ω 2)
    (hm_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value m_prev x ∧ W1p.value m_prev x ≤ 1) :
    ∃ u_k m_k w_k : W1p volume Ω 2,
      InAdmissibleBox Ω (W1p.value u_k) (W1p.value m_k) ∧
      w_k = operatorS1H1 Ω hτ u_prev (W1p.value u_k, W1p.value m_k) ∧
      (W1p.value u_k, W1p.value m_k) = operatorS2 τ lam (W1p.value m_prev) (W1p.value w_k) ∧
      ‖W1p.gradient m_k‖ ≤
        (1 / (1 - τ * lam)) * (τ * lam * ‖W1p.gradient w_k‖ + ‖W1p.gradient m_prev‖) := by
  obtain ⟨p, hp_adm, hfp⟩ :=
    exists_schauder_fixedPoint_euler Ω hLip hBounded hτ hlam hτlam u_prev (W1p.value m_prev) hm_prev
  let w_k : W1p volume Ω 2 := operatorS1H1 Ω hτ u_prev p
  have hw_val : W1p.value w_k = operatorS1 Ω hτ u_prev p := (operatorS1_apply Ω hτ u_prev p).symm
  obtain ⟨u_k, m_k, huk, hmk⟩ := exists_w1p_lift_operatorS2 Ω hτ hlam hτlam m_prev w_k hm_prev
  have hp_eq : (W1p.value u_k, W1p.value m_k) = p := by
    ext1 <;> [rw [huk, hw_val, hfp]; rw [hmk, hw_val, hfp]]
  have hadm_uk_mk : InAdmissibleBox Ω (W1p.value u_k) (W1p.value m_k) :=
    (mem_admissibleSet_iff Ω (W1p.value u_k, W1p.value m_k)).mp (hp_eq.symm ▸ hp_adm)
  have hs2_eq : (W1p.value u_k, W1p.value m_k) =
      operatorS2 τ lam (W1p.value m_prev) (W1p.value w_k) := by rw [hp_eq, ← hfp, hw_val]
  have hm_ode := hs2_eq.symm ▸ (operatorS2_eq_nonlinear hτ hlam hm_prev (W1p.value w_k)).1
  exact ⟨u_k, m_k, w_k, hadm_uk_mk, by rw [hp_eq], hs2_eq,
    grad_m_step_le_of_fixedPoint Ω hτ hlam hτlam m_prev m_k w_k
      (box_m_of_admissible hadm_uk_mk) hm_ode⟩

/-- Choice-selected `H¹(Ω)` triple `(u_k, m_k, w_k)` for one implicit Euler step. -/
def eulerFixedPointStep [Nontrivial E] {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀] (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] (hLip : (Ω : Set E).IsLipschitzDomain E₀)
    (hBounded : Bornology.IsBounded (Ω : Set E)) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (m_prev : W1p volume Ω 2)
    (hm_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value m_prev x ∧ W1p.value m_prev x ≤ 1) :
    W1p volume Ω 2 × W1p volume Ω 2 × W1p volume Ω 2 :=
  let h := exists_eulerFixedPoint_H1 Ω hLip hBounded hτ hlam hτlam u_prev m_prev hm_prev
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

/-- Defining specification of `eulerFixedPointStep`. -/
theorem eulerFixedPointStep_spec [Nontrivial E] {E₀ : Type*} [MeasurableSpace E₀]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀]
    (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m_prev : W1p volume Ω 2)
    (hm_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value m_prev x ∧ W1p.value m_prev x ≤ 1) :
    let step := eulerFixedPointStep Ω hLip hBounded hτ hlam hτlam u_prev m_prev hm_prev
    InAdmissibleBox Ω (W1p.value step.1) (W1p.value step.2.1) ∧
    step.2.2 = operatorS1H1 Ω hτ u_prev (W1p.value step.1, W1p.value step.2.1) ∧
    (W1p.value step.1, W1p.value step.2.1) =
      operatorS2 τ lam (W1p.value m_prev) (W1p.value step.2.2) ∧
    ‖W1p.gradient step.2.1‖ ≤
      (1 / (1 - τ * lam)) * (τ * lam * ‖W1p.gradient step.2.2‖ + ‖W1p.gradient m_prev‖) :=
  (exists_eulerFixedPoint_H1 Ω hLip hBounded hτ hlam hτlam u_prev m_prev
    hm_prev).choose_spec.choose_spec.choose_spec

end FixedPointH1

section InitialRegularization

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (Ω : Opens E)
  [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}

/-- Initial ECM Stampacchia clamping `m₀ := max(τ, min(m_in, 1 - τ)) ∈ H¹(Ω)` for `τ ≤ 1 / 2`. -/
def regularizeInitialM (hτ_le : τ ≤ 1 / 2) (m_in : W1p volume Ω 2) : W1p volume Ω 2 :=
  W1p.clamp (p := 2) ENNReal.ofNat_ne_top (a := τ - 1 / 2) (b := 1 / 2 - τ)
    (by linarith) (by linarith) (m_in - W1p.const (1 / 2)) + W1p.const (1 / 2)

/-- Almost-everywhere evaluation formula for `regularizeInitialM`. -/
theorem value_regularizeInitialM_ae (hτ_le : τ ≤ 1 / 2) (m_in : W1p volume Ω 2) :
    W1p.value (regularizeInitialM Ω hτ_le m_in) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max τ (min (W1p.value m_in x) (1 - τ)) := by
  have ha : τ - 1 / 2 ≤ 0 := by linarith
  have hb : 0 ≤ 1 / 2 - τ := by linarith
  let cl := W1p.clamp (p := 2) ENNReal.ofNat_ne_top ha hb (m_in - W1p.const (1 / 2))
  filter_upwards [W1p.value_add_const_ae cl (1 / 2),
    W1p.value_clamp_ae (p := 2) ENNReal.ofNat_ne_top ha hb (m_in - W1p.const (1 / 2)),
    W1p.value_sub_ae m_in (W1p.const (1 / 2) : W1p volume Ω 2),
    Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) (1 / 2 : ℝ)] with x hadd hcl hsub hc
  change W1p.value (cl + W1p.const (1 / 2)) x = _
  rw [hadd, hcl, hsub, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]
  rcases lt_or_ge (W1p.value m_in x) τ with hlt | hge
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left hlt.le]; ring
  · rcases le_or_gt (W1p.value m_in x) (1 - τ) with hle | hgt
    · rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left hle,
        max_eq_right hge]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right hgt.le,
        max_eq_right (by linarith)]; ring

/-- Almost-everywhere bounds `τ ≤ m₀ x ≤ 1 - τ` for `regularizeInitialM`. -/
theorem regularizeInitialM_bounds_ae (hτ_le : τ ≤ 1 / 2) (m_in : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value (regularizeInitialM Ω hτ_le m_in) x ∧
        W1p.value (regularizeInitialM Ω hτ_le m_in) x ≤ 1 - τ :=
  (value_regularizeInitialM_ae Ω hτ_le m_in).mono fun _ hx ↦
    hx ▸ ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Stampacchia gradient contraction `‖∇(regularizeInitialM Ω hτ_le m_in)‖ ≤ ‖∇m_in‖`. -/
theorem norm_gradient_regularizeInitialM_le (hτ_le : τ ≤ 1 / 2) (m_in : W1p volume Ω 2) :
    ‖W1p.gradient (regularizeInitialM Ω hτ_le m_in)‖ ≤ ‖W1p.gradient m_in‖ := by
  have ha : τ - 1 / 2 ≤ 0 := by linarith
  have hb : 0 ≤ 1 / 2 - τ := by linarith
  rw [regularizeInitialM, W1p.gradient_add_const]; refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [W1p.gradient_clamp_ae (p := 2) ENNReal.ofNat_ne_top ha hb
    (m_in - W1p.const (1 / 2))] with x hg
  rw [hg, W1p.gradient_sub, W1p.gradient_const, sub_zero]; exact norm_indicator_le_norm_self _ _

private lemma norm_lp_le_mul_sqrt_vol {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), |f x| ≤ C) :
    ‖f‖ ≤ C * Real.sqrt (volume.real (Ω : Set E)) := by
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]; refine Real.le_sqrt_of_sq_le ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  have hsq : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖f x‖ ^ 2 ≤ C ^ 2 :=
    hf.mono fun x hx ↦ by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (f x)]
  exact (integral_mono_ae (Lp.memLp f).norm.integrable_sq (integrable_const (C ^ 2)) hsq).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm])

/-- Quantitative `L²(Ω)` convergence rate `‖m₀ - m_in‖_{L²(Ω)} ≤ τ * √|Ω|` (`0 ≤ τ ≤ 1 / 2`). -/
theorem norm_value_regularizeInitialM_sub_le (hτ_nn : 0 ≤ τ) (hτ_le : τ ≤ 1 / 2)
    (m_in : W1p volume Ω 2)
    (hm_in : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value m_in x ∧ W1p.value m_in x ≤ 1) :
    ‖W1p.value (regularizeInitialM Ω hτ_le m_in) - W1p.value m_in‖ ≤
      τ * Real.sqrt (volume.real (Ω : Set E)) := by
  refine norm_lp_le_mul_sqrt_vol Ω hτ_nn ?_
  filter_upwards [Lp.coeFn_sub (W1p.value (regularizeInitialM Ω hτ_le m_in)) (W1p.value m_in),
    value_regularizeInitialM_ae Ω hτ_le m_in, hm_in] with x hsub hv hm
  rw [hsub, Pi.sub_apply, hv]
  rcases lt_or_ge (W1p.value m_in x) τ with hlt | hge
  · rw [min_eq_left (by linarith), max_eq_left hlt.le, abs_le]
    exact ⟨by linarith [hm.1], by linarith [hm.1]⟩
  · rcases le_or_gt (W1p.value m_in x) (1 - τ) with hle | hgt
    · rw [min_eq_left hle, max_eq_right hge, sub_self, abs_zero]; exact hτ_nn
    · rw [min_eq_right hgt.le, max_eq_right (by linarith), abs_le]
      exact ⟨by linarith [hm.2], by linarith [hm.2]⟩

end InitialRegularization

section InitialRegularizationU

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (Ω : Opens E)

private lemma memLp_regularizeInitialU (m₀ : W1p volume Ω 2)
    (u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    MemLp (fun x ↦ max 0 (min (u_in x) (1 - W1p.value m₀ x))) 2 (volume.restrict (Ω : Set E)) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ max (0 : ℝ) (min p.1 (1 - p.2))) :=
    continuous_const.max (continuous_fst.min (continuous_const.sub continuous_snd))
  have hmeas := hcont.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable u_in).prodMk (Lp.aestronglyMeasurable (W1p.value m₀)))
  refine (Lp.memLp u_in).norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  change ‖max 0 (min (u_in x) (1 - W1p.value m₀ x))‖ ≤ ‖u_in x‖
  rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
  exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))

/-- Initial cell-density clamping `u₀ := max(0, min(u_in, 1 - m₀)) ∈ L²(Ω)`. -/
def regularizeInitialU (m₀ : W1p volume Ω 2) (u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (memLp_regularizeInitialU Ω m₀ u_in).toLp _

/-- Almost-everywhere evaluation formula for `regularizeInitialU`. -/
theorem regularizeInitialU_apply_ae (m₀ : W1p volume Ω 2)
    (u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      regularizeInitialU Ω m₀ u_in x = max 0 (min (u_in x) (1 - W1p.value m₀ x)) :=
  (memLp_regularizeInitialU Ω m₀ u_in).coeFn_toLp

end InitialRegularizationU

section InitialRegularizationBox

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (Ω : Opens E)
  [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}

/-- `(regularizeInitialU Ω m₀ u_in, W1p.value m₀)` belongs to `InAdmissibleBox Ω`. -/
theorem inAdmissibleBox_regularizeInitial (hτ_nn : 0 ≤ τ) (hτ_le : τ ≤ 1 / 2)
    (u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m_in : W1p volume Ω 2) :
    let m₀ := regularizeInitialM Ω hτ_le m_in
    InAdmissibleBox Ω (regularizeInitialU Ω m₀ u_in) (W1p.value m₀) := by
  dsimp only; rw [inAdmissibleBox_def]; let m₀ := regularizeInitialM Ω hτ_le m_in
  filter_upwards [regularizeInitialU_apply_ae Ω m₀ u_in,
    regularizeInitialM_bounds_ae Ω hτ_le m_in] with x hu hm
  rw [hu]
  have hmax_le : max 0 (min (u_in x) (1 - W1p.value m₀ x)) ≤ 1 - W1p.value m₀ x :=
    max_le (by linarith [hm.2]) (min_le_right _ _)
  exact ⟨le_max_left 0 _, hτ_nn.trans hm.1, by linarith⟩

/-- Quantitative `L²(Ω)` convergence rate `‖u₀ - u_in‖_{L²(Ω)} ≤ τ * √|Ω|`. -/
theorem norm_regularizeInitialU_sub_le (hτ_nn : 0 ≤ τ) (hτ_le : τ ≤ 1 / 2)
    {u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m_in : W1p volume Ω 2}
    (hin : InAdmissibleBox Ω u_in (W1p.value m_in)) :
    let m₀ := regularizeInitialM Ω hτ_le m_in
    ‖regularizeInitialU Ω m₀ u_in - u_in‖ ≤ τ * Real.sqrt (volume.real (Ω : Set E)) := by
  dsimp only; let m₀ := regularizeInitialM Ω hτ_le m_in
  refine norm_lp_le_mul_sqrt_vol Ω hτ_nn ?_
  filter_upwards [Lp.coeFn_sub (regularizeInitialU Ω m₀ u_in) u_in,
    regularizeInitialU_apply_ae Ω m₀ u_in, value_regularizeInitialM_ae Ω hτ_le m_in,
    (inAdmissibleBox_def Ω _ _).mp hin] with x hsub hu hm hbox
  rw [hsub, Pi.sub_apply, hu]
  have hm_hi : W1p.value m₀ x ≤ max (W1p.value m_in x) τ := by
    rw [hm, max_comm]; exact max_le_max (min_le_left _ _) le_rfl
  have hm0_le_one : W1p.value m₀ x ≤ 1 := by
    rw [hm]; exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
  rw [max_eq_right (le_min hbox.1 (by linarith))]
  rcases le_or_gt (u_in x) (1 - W1p.value m₀ x) with hle | hgt
  · rw [min_eq_left hle, sub_self, abs_zero]; exact hτ_nn
  · rw [min_eq_right hgt.le, abs_le]
    have h1 : 1 - max (W1p.value m_in x) τ ≤ 1 - W1p.value m₀ x := by linarith
    rcases le_or_gt (W1p.value m_in x) τ with hm_lt | hm_gt
    · rw [max_eq_right hm_lt] at h1; exact ⟨by linarith [hbox.2.1, hbox.2.2], by linarith⟩
    · rw [max_eq_left hm_gt.le] at h1; exact ⟨by linarith [hbox.2.2], by linarith⟩

end InitialRegularizationBox

section EulerSequenceAndStrictBounds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [BorelSpace E₀]

private structure EulerIterState (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] where
  u : W1p volume Ω 2
  m : W1p volume Ω 2
  w : W1p volume Ω 2
  uVal : Lp ℝ 2 (volume.restrict (Ω : Set E))
  hadm : InAdmissibleBox Ω uVal (W1p.value m)

private def eulerIterStateSeq (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) : ℕ → EulerIterState Ω
  | 0 => ⟨0, m₀, 0, u₀, h0_box⟩
  | k + 1 =>
      let prev := eulerIterStateSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k
      let step := eulerFixedPointStep Ω hLip hBounded hτ hlam hτlam prev.uVal prev.m
        (box_m_of_admissible prev.hadm)
      ⟨step.1, step.2.1, step.2.2, W1p.value step.1,
        (eulerFixedPointStep_spec Ω hLip hBounded hτ hlam hτlam prev.uVal prev.m
          (box_m_of_admissible prev.hadm)).1⟩

/-- Recursive sequence of `(u_k, m_k, w_k) ∈ (H¹(Ω))³` generated by iterating
`eulerFixedPointStep`. -/
def eulerStepSeq (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) (k : ℕ) :
    W1p volume Ω 2 × W1p volume Ω 2 × W1p volume Ω 2 :=
  let s := eulerIterStateSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k; (s.u, s.m, s.w)

/-- Cell-density `H¹(Ω)` iterate sequence `u_k` of the regularized implicit Euler scheme. -/
def eulerStepU (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) (k : ℕ) : W1p volume Ω 2 :=
  (eulerStepSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k).1

/-- ECM-density `H¹(Ω)` iterate sequence `m_k` of the regularized implicit Euler scheme
(`m_0 = m₀`). -/
def eulerStepM (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) (k : ℕ) : W1p volume Ω 2 :=
  (eulerStepSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k).2.1

/-- Entropy-variable `H¹(Ω)` iterate sequence `w_k` of the regularized implicit Euler scheme. -/
def eulerStepW (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) (k : ℕ) : W1p volume Ω 2 :=
  (eulerStepSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k).2.2

section EulerStepLemmas

variable (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
  (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
  {τ lam : ℝ} (hτ : 0 < τ)

@[simp] theorem eulerStepM_zero (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) :
    eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box 0 = m₀ := by rfl

private lemma uVal_eq_uValSeq (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) (k : ℕ) :
    (eulerIterStateSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k).uVal =
      uValSeq Ω u₀ (eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box) k := by
  cases k <;> [rw [uValSeq_zero]; rw [uValSeq_succ]] <;> rfl

private lemma eulerStep_succ_spec (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) (k : ℕ) :
    let uSeq := eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
    let mSeq := eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
    let wSeq := eulerStepW Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
    InAdmissibleBox Ω (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k)) ∧
    InAdmissibleBox Ω (W1p.value (uSeq (k + 1))) (W1p.value (mSeq (k + 1))) ∧
    wSeq (k + 1) = operatorS1H1 Ω hτ (uValSeq Ω u₀ uSeq k)
      (W1p.value (uSeq (k + 1)), W1p.value (mSeq (k + 1))) ∧
    (W1p.value (uSeq (k + 1)), W1p.value (mSeq (k + 1))) =
      operatorS2 τ lam (W1p.value (mSeq k)) (W1p.value (wSeq (k + 1))) := by
  dsimp only; let st := eulerIterStateSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k
  have hspec := eulerFixedPointStep_spec Ω hLip hBounded hτ hlam hτlam st.uVal st.m
    (box_m_of_admissible st.hadm)
  have huVal := uVal_eq_uValSeq Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k
  exact ⟨huVal ▸ st.hadm, hspec.1, huVal ▸ hspec.2.1, hspec.2.2.1⟩

/-- Explicit quantitative strict interior bounds almost everywhere on `Ω` at every positive step
`k + 1` of the regularized implicit Euler sequence. -/
theorem eulerStep_strict_bounds (hτ_half : τ < 1 / 2) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hm0_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value m₀ x ∧ W1p.value m₀ x ≤ 1 - τ) (k : ℕ) :
    let u_next := W1p.value (eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box (k + 1))
    let m_next := W1p.value (eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box (k + 1))
    let C_τ := (1 + 1 / τ) / τ
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (τ / (1 + τ * lam)) ^ (k + 1) ≤ m_next x ∧ m_next x ≤ 1 - τ ∧
      (1 / (1 + Real.exp C_τ)) * τ ≤ u_next x ∧ u_next x ≤ 1 - (τ / (1 + τ * lam)) ^ (k + 1) ∧
      1 / (1 + Real.exp C_τ) ≤ u_next x + m_next x ∧
      u_next x + m_next x ≤ 1 - τ * (1 - 1 / (1 + Real.exp (-C_τ))) := by
  dsimp only
  set uSeq := eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
  set mSeq := eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
  set wSeq := eulerStepW Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
  have hτ1 : τ < 1 := by linarith
  have hm_bounds_all : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (τ / (1 + τ * lam)) ^ j * τ ≤ W1p.value (mSeq j) x ∧ W1p.value (mSeq j) x ≤ 1 - τ := by
    intro j; induction j with
    | zero =>
        have h0 : mSeq 0 = m₀ := eulerStepM_zero Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
        rw [h0]; simpa only [pow_zero, one_mul] using hm0_bounds
    | succ j ih =>
        obtain ⟨hadm_j, _, _, hs2⟩ :=
          eulerStep_succ_spec Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box j
        have hlo_pos : 0 < (τ / (1 + τ * lam)) ^ j * τ := by positivity
        have hm_eq : W1p.value (mSeq (j + 1)) =
            operatorS2M τ lam (W1p.value (mSeq j)) (W1p.value (wSeq (j + 1))) :=
          congrArg Prod.snd hs2
        filter_upwards [ih, hm_eq ▸ operatorS2M_apply_ae hτ.le hlam.le
          (box_m_of_admissible hadm_j) (W1p.value (wSeq (j + 1)))] with x hih hmx
        rw [hmx]
        have hpow_le_j : (τ / (1 + τ * lam)) ^ (j + 1) * τ ≤
            ((τ / (1 + τ * lam)) ^ j * τ) / (1 + τ * lam) := by
          rw [show (τ / (1 + τ * lam)) ^ (j + 1) * τ =
            ((τ / (1 + τ * lam)) ^ j * τ) / (1 + τ * lam) * τ by rw [pow_succ]; ring]
          exact mul_le_of_le_one_right (by positivity) hτ1.le
        exact ⟨hpow_le_j.trans (ecmFromEntropy_ge_div hτ hτ1 hlam hlo_pos hih.1 hih.2),
          ecmFromEntropy_le_one_sub hτ hlam (hlo_pos.le.trans hih.1) hih.2⟩
  obtain ⟨hadm_k, hadm_succ, hw_eq, hs2⟩ :=
    eulerStep_succ_spec Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k
  have hp_mem :=
    (mem_admissibleSet_iff Ω (W1p.value (uSeq (k + 1)), W1p.value (mSeq (k + 1)))).mpr hadm_succ
  have hw_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |W1p.value (wSeq (k + 1)) x| ≤ (1 + 1 / τ) / τ := by
    have hw_eq' : wSeq (k + 1) = operatorS1H1 Ω hτ (uValSeq Ω u₀ uSeq k)
        (W1p.value (uSeq (k + 1)), W1p.value (mSeq (k + 1))) := hw_eq
    rw [hw_eq']; exact abs_operatorS1H1_ae_le Ω hτ (box_u_of_admissible hadm_k) hp_mem
  have hm_lo_pos : 0 < (τ / (1 + τ * lam)) ^ k * τ := by positivity
  have hu_eq : W1p.value (uSeq (k + 1)) =
      operatorS2U τ lam (W1p.value (mSeq k)) (W1p.value (wSeq (k + 1))) := congrArg Prod.fst hs2
  have hm_eq : W1p.value (mSeq (k + 1)) =
      operatorS2M τ lam (W1p.value (mSeq k)) (W1p.value (wSeq (k + 1))) := congrArg Prod.snd hs2
  have hm_prev_box := box_m_of_admissible hadm_k
  filter_upwards [hm_bounds_all k, hw_abs,
    hu_eq ▸ operatorS2U_apply_ae hτ.le hlam.le hm_prev_box (W1p.value (wSeq (k + 1))),
    operatorS2M_apply_ae hτ.le hlam.le hm_prev_box (W1p.value (wSeq (k + 1)))]
    with x hmk hwx hux hmx
  have hm_val : W1p.value (mSeq (k + 1)) x =
      ecmFromEntropy τ lam (W1p.value (mSeq k) x) (W1p.value (wSeq (k + 1)) x) := by
    rw [hm_eq, hmx]
  have hcell : W1p.value (uSeq (k + 1)) x =
      cellFromEntropy τ lam (W1p.value (mSeq k) x) (W1p.value (wSeq (k + 1)) x) := by
    rw [hux, hmx, cellFromEntropy_def]
  rw [hm_val, hcell]
  have hsb := strict_bounds_fromEntropy hτ hτ1 hlam hwx hm_lo_pos hmk.1 hmk.2
  have hpow_eq : (τ / (1 + τ * lam)) ^ (k + 1) =
      ((τ / (1 + τ * lam)) ^ k * τ) / (1 + τ * lam) := by rw [pow_succ, mul_div_assoc]
  exact ⟨hpow_eq.le.trans hsb.1, hsb.2.1, hsb.2.2.1,
    hsb.2.2.2.1.trans (by linarith [hpow_eq]), hsb.2.2.2.2.1, hsb.2.2.2.2.2⟩

/-- Strict interior box membership `0 < u_{k+1}, m_{k+1} < 1` and `0 < u_{k+1} + m_{k+1} < 1`
almost everywhere on `Ω` for all `k : ℕ`. -/
theorem eulerStep_inStrictAdmissibleBox (hτ_half : τ < 1 / 2) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hm0_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value m₀ x ∧ W1p.value m₀ x ≤ 1 - τ) (k : ℕ) :
    InStrictAdmissibleBox Ω
      (W1p.value (eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box (k + 1)))
      (W1p.value (eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box (k + 1))) := by
  rw [inStrictAdmissibleBox_def]; let C_τ := (1 + 1 / τ) / τ
  have h1_sub_pos : 0 < τ * (1 - 1 / (1 + Real.exp (-C_τ))) :=
    mul_pos hτ (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-C_τ)])))
  filter_upwards [eulerStep_strict_bounds Ω hLip hBounded hτ hτ_half hlam hτlam u₀ m₀ h0_box
    hm0_bounds k] with x hx
  exact ⟨(by positivity : 0 < (1 / (1 + Real.exp C_τ)) * τ).trans_le hx.2.2.1,
    (by positivity : 0 < (τ / (1 + τ * lam)) ^ (k + 1)).trans_le hx.1,
    hx.2.2.2.2.2.trans_lt (by linarith)⟩

/-- Each positive step `(u_{k+1}, m_{k+1}, w_{k+1})` of the regularized implicit Euler sequence
satisfies the discrete weak PDE-ODE formulation `IsDiscreteEulerStep`. -/
theorem eulerStep_isDiscreteEulerStep (hτ_half : τ < 1 / 2) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hm0_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value m₀ x ∧ W1p.value m₀ x ≤ 1 - τ) (k : ℕ) :
    let uSeq := eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
    let mSeq := eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
    let wSeq := eulerStepW Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
    IsDiscreteEulerStep Ω τ lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
      (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1)) := by
  dsimp only
  set uSeq := eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
  set mSeq := eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
  set wSeq := eulerStepW Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box
  obtain ⟨hadm_k, hadm_succ, hw_eq, hs2⟩ :=
    eulerStep_succ_spec Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box k
  rw [isDiscreteEulerStep_iff]; let C_τ := (1 + 1 / τ) / τ
  let ε₁ := (1 / (1 + Real.exp C_τ)) * τ; let ε₂ := (τ / (1 + τ * lam)) ^ (k + 1)
  let ε₃ := τ * (1 - 1 / (1 + Real.exp (-C_τ))); let ε := min ε₁ (min ε₂ ε₃)
  have hε₃ : 0 < ε₃ :=
    mul_pos hτ (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-C_τ)])))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) hε₃)
  have hε_le₃ : ε ≤ ε₃ := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_right ε₂ ε₃)
  have hsb := eulerStep_strict_bounds Ω hLip hBounded hτ hτ_half hlam hτlam u₀ m₀ h0_box
    hm0_bounds k
  have hm_prev_box := box_m_of_admissible hadm_k
  have hu_eq : W1p.value (uSeq (k + 1)) =
      operatorS2U τ lam (W1p.value (mSeq k)) (W1p.value (wSeq (k + 1))) := congrArg Prod.fst hs2
  have hm_eq : W1p.value (mSeq (k + 1)) =
      operatorS2M τ lam (W1p.value (mSeq k)) (W1p.value (wSeq (k + 1))) := congrArg Prod.snd hs2
  refine ⟨⟨ε, hε, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [hsb] with x hx
    exact ⟨(min_le_left _ _).trans hx.2.2.1,
      ((min_le_right _ _).trans (min_le_left _ _)).trans hx.1,
      hx.2.2.2.2.2.trans (by linarith [hε_le₃])⟩
  · filter_upwards [hsb,
      hu_eq ▸ operatorS2U_apply_ae hτ.le hlam.le hm_prev_box (W1p.value (wSeq (k + 1)))]
      with x hx hux
    rw [← hm_eq] at hux; rw [hux, entropyVar_sigmoid_mul (by linarith [hx.2.1])]
  · intro φ
    have hw_eq' : wSeq (k + 1) = operatorS1H1 Ω hτ (uValSeq Ω u₀ uSeq k)
        (W1p.value (uSeq (k + 1)), W1p.value (mSeq (k + 1))) := hw_eq
    rw [hw_eq']
    exact operatorS1H1_spec Ω hτ (uValSeq Ω u₀ uSeq k)
      ((mem_admissibleSet_iff Ω (W1p.value (uSeq (k + 1)), W1p.value (mSeq (k + 1)))).mpr hadm_succ)
      φ
  · have hnonlin := (operatorS2_eq_nonlinear hτ hlam hm_prev_box (W1p.value (wSeq (k + 1)))).2.1
    rwa [← hs2] at hnonlin

/-- The iterate triple `(eulerStepU, eulerStepM, eulerStepW)` satisfies `IsImplicitEulerSeq` on
`Ω`. -/
theorem eulerStep_isImplicitEulerSeq (hτ_half : τ < 1 / 2) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hm0_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value m₀ x ∧ W1p.value m₀ x ≤ 1 - τ) :
    IsImplicitEulerSeq Ω τ lam u₀ m₀
      (eulerStepU Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box)
      (eulerStepM Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box)
      (eulerStepW Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box) :=
  (isImplicitEulerSeq_iff _ _ _ _ _ _ _ _).mpr ⟨h0_box,
    eulerStepM_zero Ω hLip hBounded hτ hlam hτlam u₀ m₀ h0_box,
    eulerStep_isDiscreteEulerStep Ω hLip hBounded hτ hτ_half hlam hτlam u₀ m₀ h0_box hm0_bounds⟩

end EulerStepLemmas

end EulerSequenceAndStrictBounds

end Papers.arxiv_2407_11228

end

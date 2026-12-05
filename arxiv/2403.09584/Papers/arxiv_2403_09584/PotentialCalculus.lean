module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2403_09584.Defs

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Potentials, Coordinate Slices, and Parametric Integral Smoothness

Shared potential definitions, coordinate norm bounds, closed/bounded slice lemmas, and
differentiation under the integral sign on compact sets supporting Lemmas `example`
(`\label{example}`) and `examples2` (`\label{examples2}`) of Tristram de Piro,
*Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`).

## Main declarations

* `Papers.«arxiv-2403.09584».pointPotential2D`,
  `Papers.«arxiv-2403.09584».newtonianPotential2D`: 2D point-charge and Newtonian potentials.
* `Papers.«arxiv-2403.09584».pointPotential3D`,
  `Papers.«arxiv-2403.09584».newtonianPotential3D`: 3D point-charge and Newtonian potentials.
* `Papers.«arxiv-2403.09584».contDiffOn_integral_of_continuousOn_iteratedFDeriv`: $C^\infty$
  smoothness of parametric integrals over compact sets.
* `Papers.«arxiv-2403.09584».partialDeriv3_integral_of_continuousOn_iteratedFDeriv`: iterated
  partial differentiation under the integral sign on compact sets.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Potential Definitions and Coordinate Norm Inequalities -/

/-- Two-dimensional point-charge potential $p \mapsto \|p - a\|^{-1}$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def pointPotential2D (a : Euclid2) (p : Euclid2) : ℝ :=
  ‖p - a‖⁻¹

/-- Two-dimensional Newtonian potential $p \mapsto \int_{\mathbb{R}^2} \rho(q) \|p - q\|^{-1}\,dq$
with density $\rho : \mathbb{R}^2 \to \mathbb{R}$. -/
@[expose] noncomputable def newtonianPotential2D (ρ : Euclid2 → ℝ) (p : Euclid2) : ℝ :=
  ∫ q : Euclid2, ρ q * ‖p - q‖⁻¹

/-- Three-dimensional point-charge potential $p \mapsto \|p - a\|^{-1}$ on $\mathbb{R}^3$. -/
@[expose] noncomputable def pointPotential3D (a : Euclid3) (p : Euclid3) : ℝ :=
  ‖p - a‖⁻¹

/-- Three-dimensional Newtonian potential $p \mapsto \int_{\mathbb{R}^3} \rho(q) \|p - q\|^{-1}\,dq$
with density $\rho : \mathbb{R}^3 \to \mathbb{R}$. -/
@[expose] noncomputable def newtonianPotential3D (ρ : Euclid3 → ℝ) (p : Euclid3) : ℝ :=
  ∫ q : Euclid3, ρ q * ‖p - q‖⁻¹

/-- Defining formula for `pointPotential2D`. -/
theorem pointPotential2D_def (a p : Euclid2) :
    pointPotential2D a p = ‖p - a‖⁻¹ :=
  rfl

/-- Defining formula for `newtonianPotential2D`. -/
theorem newtonianPotential2D_def (ρ : Euclid2 → ℝ) (p : Euclid2) :
    newtonianPotential2D ρ p = ∫ q : Euclid2, ρ q * ‖p - q‖⁻¹ :=
  rfl

/-- Defining formula for `pointPotential3D`. -/
theorem pointPotential3D_def (a p : Euclid3) :
    pointPotential3D a p = ‖p - a‖⁻¹ :=
  rfl

/-- Defining formula for `newtonianPotential3D`. -/
theorem newtonianPotential3D_def (ρ : Euclid3 → ℝ) (p : Euclid3) :
    newtonianPotential3D ρ p = ∫ q : Euclid3, ρ q * ‖p - q‖⁻¹ :=
  rfl

/-- Every coordinate of a vector in $\mathbb{R}^2$ is bounded by its Euclidean norm. -/
lemma abs_coord2_le_norm (p : Euclid2) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← vec2_eta p, norm_vec2_sq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- Every coordinate of a vector in $\mathbb{R}^3$ is bounded by its Euclidean norm. -/
lemma abs_coord3_le_norm (p : Euclid3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← vec3_eta p, norm_vec3_sq]
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

/-- Norm of `(x, y)` in $\mathbb{R}^2$ is bounded by the norm of `(x, y, z)` in $\mathbb{R}^3$. -/
lemma norm_vec2_le_norm_vec3_xy (x y z : ℝ) : ‖vec2 x y‖ ≤ ‖vec3 x y z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sq, norm_vec3_sq]
  linarith [sq_nonneg z]

/-- Norm of `(x, z)` in $\mathbb{R}^2$ is bounded by the norm of `(x, y, z)` in $\mathbb{R}^3$. -/
lemma norm_vec2_le_norm_vec3_xz (x y z : ℝ) : ‖vec2 x z‖ ≤ ‖vec3 x y z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sq, norm_vec3_sq]
  linarith [sq_nonneg y]

/-- Norm of `(y, z)` in $\mathbb{R}^2$ is bounded by the norm of `(x, y, z)` in $\mathbb{R}^3$. -/
lemma norm_vec2_le_norm_vec3_yz (x y z : ℝ) : ‖vec2 y z‖ ≤ ‖vec3 x y z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sq, norm_vec3_sq]
  linarith [sq_nonneg x]

/-- Exterior decay bound $\|p - a\|^{-1} \le C / \|p\|$ outside a closed ball `closedBall a s`
for $\|p\| > 1$. -/
lemma inv_norm_sub_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    {a p : E} {s : ℝ} (hs : 0 < s) (hp : p ∈ (Metric.closedBall a s)ᶜ) (hp1 : 1 < ‖p‖) :
    ‖p - a‖⁻¹ ≤ max 2 (2 * ‖a‖ / s) / ‖p‖ := by
  have hpa_gt : s < ‖p - a‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hp
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
  by_cases h2 : 2 * ‖a‖ ≤ ‖p‖
  · have hhalf : ‖p‖ / 2 ≤ ‖p - a‖ := by
      have htri : ‖p‖ - ‖a‖ ≤ ‖p - a‖ := norm_sub_norm_le p a
      linarith
    have hhalf_pos : 0 < ‖p‖ / 2 := half_pos hp_pos
    calc ‖p - a‖⁻¹ ≤ (‖p‖ / 2)⁻¹ := inv_anti₀ hhalf_pos hhalf
      _ = 2 / ‖p‖ := by field_simp
      _ ≤ max 2 (2 * ‖a‖ / s) / ‖p‖ := by
          gcongr
          exact le_max_left _ _
  · push Not at h2
    calc ‖p - a‖⁻¹ ≤ s⁻¹ := inv_anti₀ hs hpa_gt.le
      _ ≤ (2 * ‖a‖ / s) / ‖p‖ := by
          rw [div_div, le_div_iff₀ (mul_pos hs hp_pos)]
          calc s⁻¹ * (s * ‖p‖) = ‖p‖ := inv_mul_cancel_left₀ hs.ne' _
            _ ≤ 2 * ‖a‖ := h2.le
      _ ≤ max 2 (2 * ‖a‖ / s) / ‖p‖ := by
          gcongr
          exact le_max_right _ _

/-- Exterior power decay bound $\|p - a\|^{-d} \le C^d / \|p\|^d$ outside `closedBall a s`
for $\|p\| > 1$. -/
lemma inv_norm_sub_pow_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    {a p : E} {s : ℝ} (hs : 0 < s) (hp : p ∈ (Metric.closedBall a s)ᶜ) (hp1 : 1 < ‖p‖) (d : ℕ) :
    (‖p - a‖ ^ d)⁻¹ ≤ (max 2 (2 * ‖a‖ / s)) ^ d / ‖p‖ ^ d := by
  have h1 := inv_norm_sub_le_of_closedBall hs hp hp1
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h1 d
  simpa [inv_pow, div_pow] using hpow

/-- Continuity of `y ↦ vec2 x y`. -/
lemma continuous_vec2_right (x : ℝ) : Continuous (fun y : ℝ ↦ vec2 x y) := by
  have h : (fun y : ℝ ↦ vec2 x y) = (WithLp.toLp 2 : (Fin 2 → ℝ) → Euclid2) ∘
      fun y ↦ ![x, y] := rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])

/-- Continuity of `x ↦ vec2 x y`. -/
lemma continuous_vec2_left (y : ℝ) : Continuous (fun x : ℝ ↦ vec2 x y) := by
  have h : (fun x : ℝ ↦ vec2 x y) = (WithLp.toLp 2 : (Fin 2 → ℝ) → Euclid2) ∘
      fun x ↦ ![x, y] := rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])

/-- Continuity of `q ↦ vec3 x (q 0) (q 1)` on $\mathbb{R}^2$. -/
lemma continuous_vec3_x (x : ℝ) : Continuous (fun q : Euclid2 ↦ vec3 x (q 0) (q 1)) := by
  have h : (fun q : Euclid2 ↦ vec3 x (q 0) (q 1)) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Euclid3) ∘ fun q : Euclid2 ↦ ![x, q 0, q 1] := rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const
  · exact PiLp.continuous_apply 2 _ 0
  · exact PiLp.continuous_apply 2 _ 1

/-- Continuity of `q ↦ vec3 (q 0) y (q 1)` on $\mathbb{R}^2$. -/
lemma continuous_vec3_y (y : ℝ) : Continuous (fun q : Euclid2 ↦ vec3 (q 0) y (q 1)) := by
  have h : (fun q : Euclid2 ↦ vec3 (q 0) y (q 1)) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Euclid3) ∘ fun q : Euclid2 ↦ ![q 0, y, q 1] := rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact continuous_const
  · exact PiLp.continuous_apply 2 _ 1

/-- Continuity of `q ↦ vec3 (q 0) (q 1) z` on $\mathbb{R}^2$. -/
lemma continuous_vec3_z (z : ℝ) : Continuous (fun q : Euclid2 ↦ vec3 (q 0) (q 1) z) := by
  have h : (fun q : Euclid2 ↦ vec3 (q 0) (q 1) z) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Euclid3) ∘ fun q : Euclid2 ↦ ![q 0, q 1, z] := rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact PiLp.continuous_apply 2 _ 1
  · exact continuous_const

/-- Horizontal slice of a closed bounded 2D set is closed and bounded. -/
lemma isClosed_isBounded_sliceSetX2 {W : Set Euclid2} (hWc : IsClosed W)
    (hWb : Bornology.IsBounded W) (x : ℝ) :
    IsClosed (sliceSetX2 W x) ∧ Bornology.IsBounded (sliceSetX2 W x) := by
  refine ⟨hWc.preimage (continuous_vec2_right x), ?_⟩
  obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun y hy ↦ ?_⟩
  have h1 : ‖vec2 x y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
  have h2 : ‖y‖ ≤ ‖vec2 x y‖ := by
    simpa [Real.norm_eq_abs] using abs_coord2_le_norm (vec2 x y) 1
  exact h2.trans h1

/-- Vertical slice of a closed bounded 2D set is closed and bounded. -/
lemma isClosed_isBounded_sliceSetY2 {W : Set Euclid2} (hWc : IsClosed W)
    (hWb : Bornology.IsBounded W) (y : ℝ) :
    IsClosed (sliceSetY2 W y) ∧ Bornology.IsBounded (sliceSetY2 W y) := by
  refine ⟨hWc.preimage (continuous_vec2_left y), ?_⟩
  obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
  have h1 : ‖vec2 x y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have h2 : ‖x‖ ≤ ‖vec2 x y‖ := by
    simpa [Real.norm_eq_abs] using abs_coord2_le_norm (vec2 x y) 0
  exact h2.trans h1

/-- Slice along $x$ of a closed bounded 3D set is closed and bounded in $\mathbb{R}^2$. -/
lemma isClosed_isBounded_sliceSetX3 {W : Set Euclid3} (hWc : IsClosed W)
    (hWb : Bornology.IsBounded W) (x : ℝ) :
    IsClosed (sliceSetX3 W x) ∧ Bornology.IsBounded (sliceSetX3 W x) := by
  refine ⟨hWc.preimage (continuous_vec3_x x), ?_⟩
  obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun q hq ↦ ?_⟩
  have h1 : ‖vec3 x (q 0) (q 1)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hq
  have h2 : ‖q‖ ≤ ‖vec3 x (q 0) (q 1)‖ := by
    simpa [vec2_eta] using norm_vec2_le_norm_vec3_yz x (q 0) (q 1)
  exact h2.trans h1

/-- Slice along $y$ of a closed bounded 3D set is closed and bounded in $\mathbb{R}^2$. -/
lemma isClosed_isBounded_sliceSetY3 {W : Set Euclid3} (hWc : IsClosed W)
    (hWb : Bornology.IsBounded W) (y : ℝ) :
    IsClosed (sliceSetY3 W y) ∧ Bornology.IsBounded (sliceSetY3 W y) := by
  refine ⟨hWc.preimage (continuous_vec3_y y), ?_⟩
  obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun q hq ↦ ?_⟩
  have h1 : ‖vec3 (q 0) y (q 1)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hq
  have h2 : ‖q‖ ≤ ‖vec3 (q 0) y (q 1)‖ := by
    simpa [vec2_eta] using norm_vec2_le_norm_vec3_xz (q 0) y (q 1)
  exact h2.trans h1

/-- Slice along $z$ of a closed bounded 3D set is closed and bounded in $\mathbb{R}^2$. -/
lemma isClosed_isBounded_sliceSetZ3 {W : Set Euclid3} (hWc : IsClosed W)
    (hWb : Bornology.IsBounded W) (z : ℝ) :
    IsClosed (sliceSetZ3 W z) ∧ Bornology.IsBounded (sliceSetZ3 W z) := by
  refine ⟨hWc.preimage (continuous_vec3_z z), ?_⟩
  obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun q hq ↦ ?_⟩
  have h1 : ‖vec3 (q 0) (q 1) z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hq
  have h2 : ‖q‖ ≤ ‖vec3 (q 0) (q 1) z‖ := by
    simpa [vec2_eta] using norm_vec2_le_norm_vec3_xy (q 0) (q 1) z
  exact h2.trans h1

/-! ### 2. Smoothness of Parametric Integrals over Compact Sets -/

private lemma contDiffOn_fderiv_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {u : Set E} (hu : IsOpen u)
    (hf : ContDiffOn ℝ ∞ f u) : ContDiffOn ℝ ∞ (fderiv ℝ f) u :=
  fun x hx ↦ ((hf x hx).contDiffAt (hu.mem_nhds hx)).fderiv_right (by simp) |>.contDiffWithinAt

/-- First Fréchet derivative under the integral sign on a compact set for smooth kernels. -/
lemma hasFDerivAt_integral_of_continuousOn_iteratedFDeriv
    {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {u : Set H} (hu : IsOpen u) {K : Set α} (hK : IsCompact K) (hμK : μ K ≠ ⊤)
    {F : H → α → ℝ}
    (hF_cont : ContinuousOn F.uncurry (u ×ˢ K))
    (hF_smooth : ∀ a ∈ K, ContDiffOn ℝ ∞ (fun x ↦ F x a) u)
    (hF_iter : ContinuousOn
      (fun p : H × α ↦ iteratedFDeriv ℝ 1 (fun x ↦ F x p.2) p.1) (u ×ˢ K))
    {x₀ : H} (hx₀ : x₀ ∈ u) :
    HasFDerivAt (fun x ↦ ∫ a in K, F x a ∂μ)
      (∫ a in K, fderiv ℝ (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  refine hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ)
    (hu.mem_nhds hx₀) hK hK.measurableSet hμK Subset.rfl hF_cont
    (fun a ha ↦ (hF_smooth a ha).differentiableOn (by simp)) ?_
  have h_eq : EqOn (fun p : H × α ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      (fun p : H × α ↦ (continuousMultilinearCurryFin1 ℝ H ℝ)
        (iteratedFDeriv ℝ 1 (fun y ↦ F y p.2) p.1)) (u ×ˢ K) := by
    intro p _
    ext v
    simp [iteratedFDeriv_one_apply]
  exact ((continuousMultilinearCurryFin1 ℝ H ℝ).continuous.comp_continuousOn hF_iter).congr h_eq

private noncomputable def snocEvalCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k : ℕ) (v : H) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ H) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ H) ℝ :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ H) (H →L[ℝ] ℝ) ℝ
    (ContinuousLinearMap.apply ℝ ℝ v)).comp
    (continuousMultilinearCurryRightEquiv' ℝ k H ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma iteratedFDeriv_fderiv_apply_continuousOn
    {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace α] {u : Set H} (hu : IsOpen u) {K : Set α} {F : H → α → ℝ}
    (hF_smooth : ∀ a ∈ K, ContDiffOn ℝ ∞ (fun x ↦ F x a) u)
    (hF_iter : ∀ m : ℕ, ContinuousOn
      (fun p : H × α ↦ iteratedFDeriv ℝ m (fun x ↦ F x p.2) p.1) (u ×ˢ K))
    (v : H) (k : ℕ) :
    ContinuousOn
      (fun p : H × α ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (fun y ↦ F y p.2) x v) p.1)
      (u ×ˢ K) := by
  have h_eq : EqOn
      (fun p : H × α ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (fun y ↦ F y p.2) x v) p.1)
      (fun p : H × α ↦ snocEvalCLM k v (iteratedFDeriv ℝ (k + 1) (fun y ↦ F y p.2) p.1))
      (u ×ˢ K) := by
    intro p hp
    have hg_smooth : ContDiffAt ℝ (k + 1) (fun y ↦ F y p.2) p.1 :=
      ((hF_smooth p.2 hp.2 p.1 hp.1).contDiffAt (hu.mem_nhds hp.1)).of_le (by simp)
    have hderiv_smooth : ContDiffAt ℝ k (fderiv ℝ (fun y ↦ F y p.2)) p.1 :=
      hg_smooth.fderiv_right le_rfl
    have h_comp : iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (fun y ↦ F y p.2) x v) p.1 =
        (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fderiv ℝ (fun y ↦ F y p.2)) p.1) :=
      (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hderiv_smooth le_rfl
    have hsucc : iteratedFDeriv ℝ (k + 1) (fun y ↦ F y p.2) p.1 =
        (continuousMultilinearCurryRightEquiv' ℝ k H ℝ).symm
          (iteratedFDeriv ℝ k (fderiv ℝ (fun y ↦ F y p.2)) p.1) :=
      iteratedFDeriv_succ_eq_comp_right
    dsimp only
    rw [h_comp, hsucc]
    simp [snocEvalCLM]
  exact ((snocEvalCLM k v).continuous.comp_continuousOn (hF_iter (k + 1))).congr h_eq

/-- Smoothness ($C^\infty$) of a parametric integral over a compact set `K` when the kernel and
all its spatial `iteratedFDeriv`s are jointly continuous on `u ×ˢ K`. -/
theorem contDiffOn_integral_of_continuousOn_iteratedFDeriv
    {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {u : Set H} (hu : IsOpen u) {K : Set α} (hK : IsCompact K) (hμK : μ K ≠ ⊤)
    {F : H → α → ℝ}
    (hF_cont : ContinuousOn F.uncurry (u ×ˢ K))
    (hF_smooth : ∀ a ∈ K, ContDiffOn ℝ ∞ (fun x ↦ F x a) u)
    (hF_iter : ∀ m : ℕ, ContinuousOn
      (fun p : H × α ↦ iteratedFDeriv ℝ m (fun x ↦ F x p.2) p.1) (u ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ a in K, F x a ∂μ) u := by
  have h_nat : ∀ n : ℕ, ContDiffOn ℝ n (fun x ↦ ∫ a in K, F x a ∂μ) u := by
    intro n
    induction n generalizing F with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      intro x₀ hx₀
      have h1 := hasFDerivAt_integral_of_continuousOn_iteratedFDeriv hu hK hμK hF_cont
        hF_smooth (hF_iter 1) hx₀
      exact h1.continuousAt.continuousWithinAt
    | succ n ih =>
      have h_cont1 : ContinuousOn (fun p : H × α ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (u ×ˢ K) := by
        have h_eq : EqOn (fun p : H × α ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
            (fun p : H × α ↦ (continuousMultilinearCurryFin1 ℝ H ℝ)
              (iteratedFDeriv ℝ 1 (fun y ↦ F y p.2) p.1)) (u ×ˢ K) := by
          intro p _; ext w; simp [iteratedFDeriv_one_apply]
        exact ((continuousMultilinearCurryFin1 ℝ H ℝ).continuous.comp_continuousOn
          (hF_iter 1)).congr h_eq
      have h_fderiv_eq : ∀ x₀ ∈ u, HasFDerivAt (fun x ↦ ∫ a in K, F x a ∂μ)
          (∫ a in K, fderiv ℝ (fun x ↦ F x a) x₀ ∂μ) x₀ :=
        fun x₀ hx₀ ↦ hasFDerivAt_integral_of_continuousOn_iteratedFDeriv hu hK hμK hF_cont
          hF_smooth (hF_iter 1) hx₀
      rw [Nat.cast_succ]
      refine contDiffOn_succ_of_fderiv_apply
        (fun x₀ hx₀ ↦ (h_fderiv_eq x₀ hx₀).differentiableAt.differentiableWithinAt)
        (fun hω ↦ by simp at hω) fun v ↦ ?_
      have h_eval : EqOn (fun x ↦ fderivWithin ℝ (fun y ↦ ∫ a in K, F y a ∂μ) u x v)
          (fun x ↦ ∫ a in K, fderiv ℝ (fun y ↦ F y a) x v ∂μ) u := by
        intro x₀ hx₀
        dsimp only
        rw [fderivWithin_of_isOpen hu hx₀]
        rw [(h_fderiv_eq x₀ hx₀).fderiv]
        have h_int : Integrable (fun a ↦ fderiv ℝ (fun y ↦ F y a) x₀) (μ.restrict K) :=
          (h_cont1.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ ha ↦ ⟨hx₀, ha⟩)).integrableOn_of_subset_isCompact
              hK hK.measurableSet Subset.rfl hμK
        exact ContinuousLinearMap.integral_apply h_int v
      rw [contDiffOn_congr h_eval]
      exact ih ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn h_cont1)
        (fun a ha ↦ (contDiffOn_fderiv_of_isOpen hu (hF_smooth a ha)).clm_apply contDiffOn_const)
        (fun k ↦ iteratedFDeriv_fderiv_apply_continuousOn hu hF_smooth hF_iter v k)
  intro x hx
  rw [contDiffWithinAt_iff_forall_nat_le]
  intro n _
  exact h_nat n x hx

/-- Partial derivatives `partialDeriv3 i j k` agree on any open set `u` where the functions
agree on `u`. -/
lemma partialDeriv3_congr_of_isOpen {u : Set Euclid3} (hu : IsOpen u)
    {f g : Euclid3 → ℝ} (hfg : EqOn f g u) :
    ∀ i j k : ℕ, EqOn (partialDeriv3 i j k f) (partialDeriv3 i j k g) u
  | 0, 0, 0 => by
    simp only [partialDeriv3_zero_eq]
    exact hfg
  | i + 1, j, k => by
    simp only [partialDeriv3_succ_x_eq]
    refine partialDeriv3_congr_of_isOpen hu (fun x hx ↦ ?_) i j k
    have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hu.mem_nhds hx) hfg
    rw [hev.fderiv_eq]
  | 0, j + 1, k => by
    simp only [partialDeriv3_zero_succ_y_eq]
    refine partialDeriv3_congr_of_isOpen hu (fun x hx ↦ ?_) 0 j k
    have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hu.mem_nhds hx) hfg
    rw [hev.fderiv_eq]
  | 0, 0, k + 1 => by
    simp only [partialDeriv3_zero_zero_succ_z_eq]
    refine partialDeriv3_congr_of_isOpen hu (fun x hx ↦ ?_) 0 0 k
    have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hu.mem_nhds hx) hfg
    rw [hev.fderiv_eq]
termination_by i j k => i + j + k

/-- Every `partialDeriv3 i j k f` is smooth on an open set `u` whenever `f` is smooth on `u`. -/
lemma contDiffOn_partialDeriv3 {u : Set Euclid3} (hu : IsOpen u)
    {f : Euclid3 → ℝ} (hf : ContDiffOn ℝ ∞ f u) :
    ∀ i j k : ℕ, ContDiffOn ℝ ∞ (partialDeriv3 i j k f) u
  | 0, 0, 0 => by
    simp only [partialDeriv3_zero_eq]
    exact hf
  | i + 1, j, k => by
    simp only [partialDeriv3_succ_x_eq]
    exact contDiffOn_partialDeriv3 hu
      ((contDiffOn_fderiv_of_isOpen hu hf).clm_apply contDiffOn_const) i j k
  | 0, j + 1, k => by
    simp only [partialDeriv3_zero_succ_y_eq]
    exact contDiffOn_partialDeriv3 hu
      ((contDiffOn_fderiv_of_isOpen hu hf).clm_apply contDiffOn_const) 0 j k
  | 0, 0, k + 1 => by
    simp only [partialDeriv3_zero_zero_succ_z_eq]
    exact contDiffOn_partialDeriv3 hu
      ((contDiffOn_fderiv_of_isOpen hu hf).clm_apply contDiffOn_const) 0 0 k
termination_by i j k => i + j + k

/-- Differentiation under the integral sign for `partialDeriv3 i j k` on a compact set `K`. -/
theorem partialDeriv3_integral_of_continuousOn_iteratedFDeriv
    {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {u : Set Euclid3} (hu : IsOpen u) {K : Set α} (hK : IsCompact K)
    (hμK : μ K ≠ ⊤) {F : Euclid3 → α → ℝ}
    (hF_cont : ContinuousOn F.uncurry (u ×ˢ K))
    (hF_smooth : ∀ a ∈ K, ContDiffOn ℝ ∞ (fun x ↦ F x a) u)
    (hF_iter : ∀ m : ℕ, ContinuousOn
      (fun p : Euclid3 × α ↦ iteratedFDeriv ℝ m (fun x ↦ F x p.2) p.1) (u ×ˢ K))
    (i j k : ℕ) {p : Euclid3} (hp : p ∈ u) :
    partialDeriv3 i j k (fun x ↦ ∫ a in K, F x a ∂μ) p =
      ∫ a in K, partialDeriv3 i j k (fun x ↦ F x a) p ∂μ := by
  have hstep : ∀ v : Euclid3,
      EqOn (fun x ↦ fderiv ℝ (fun y ↦ ∫ a in K, F y a ∂μ) x v)
        (fun x ↦ ∫ a in K, fderiv ℝ (fun y ↦ F y a) x v ∂μ) u ∧
      ContinuousOn (Function.uncurry (fun x a ↦ fderiv ℝ (fun y ↦ F y a) x v)) (u ×ˢ K) ∧
      (∀ a ∈ K, ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (fun y ↦ F y a) x v) u) ∧
      (∀ m : ℕ, ContinuousOn
        (fun q : Euclid3 × α ↦
          iteratedFDeriv ℝ m (fun x ↦ fderiv ℝ (fun y ↦ F y q.2) x v) q.1) (u ×ˢ K)) := by
    intro v
    have h_cont1 : ContinuousOn (fun q : Euclid3 × α ↦ fderiv ℝ (fun y ↦ F y q.2) q.1) (u ×ˢ K) :=
      by
      have h_eq : EqOn (fun q : Euclid3 × α ↦ fderiv ℝ (fun y ↦ F y q.2) q.1)
          (fun q : Euclid3 × α ↦ (continuousMultilinearCurryFin1 ℝ Euclid3 ℝ)
            (iteratedFDeriv ℝ 1 (fun y ↦ F y q.2) q.1)) (u ×ˢ K) := by
        intro q _; ext w; simp [iteratedFDeriv_one_apply]
      exact ((continuousMultilinearCurryFin1 ℝ Euclid3 ℝ).continuous.comp_continuousOn
        (hF_iter 1)).congr h_eq
    refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_, ?_⟩
    · have hf := hasFDerivAt_integral_of_continuousOn_iteratedFDeriv hu hK hμK hF_cont
        hF_smooth (hF_iter 1) hx₀
      change (fderiv ℝ (fun y ↦ ∫ a in K, F y a ∂μ) x₀) v = _
      rw [hf.fderiv]
      have h_int : Integrable (fun a ↦ fderiv ℝ (fun y ↦ F y a) x₀) (μ.restrict K) :=
        (h_cont1.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ ha ↦ ⟨hx₀, ha⟩)).integrableOn_of_subset_isCompact
            hK hK.measurableSet Subset.rfl hμK
      exact ContinuousLinearMap.integral_apply h_int v
    · exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn h_cont1
    · intro a ha
      exact (contDiffOn_fderiv_of_isOpen hu (hF_smooth a ha)).clm_apply contDiffOn_const
    · intro m
      exact iteratedFDeriv_fderiv_apply_continuousOn hu hF_smooth hF_iter v m
  match i, j, k with
  | 0, 0, 0 =>
    simp only [partialDeriv3_zero_eq]
  | i + 1, j, k =>
    obtain ⟨heq, hc, hs, hi⟩ := hstep e30
    rw [partialDeriv3_succ_x_eq, partialDeriv3_congr_of_isOpen hu heq i j k hp]
    simp_rw [partialDeriv3_succ_x_eq]
    exact partialDeriv3_integral_of_continuousOn_iteratedFDeriv hu hK hμK hc hs hi i j k hp
  | 0, j + 1, k =>
    obtain ⟨heq, hc, hs, hi⟩ := hstep e31
    rw [partialDeriv3_zero_succ_y_eq, partialDeriv3_congr_of_isOpen hu heq 0 j k hp]
    simp_rw [partialDeriv3_zero_succ_y_eq]
    exact partialDeriv3_integral_of_continuousOn_iteratedFDeriv hu hK hμK hc hs hi 0 j k hp
  | 0, 0, k + 1 =>
    obtain ⟨heq, hc, hs, hi⟩ := hstep e32
    rw [partialDeriv3_zero_zero_succ_z_eq, partialDeriv3_congr_of_isOpen hu heq 0 0 k hp]
    simp_rw [partialDeriv3_zero_zero_succ_z_eq]
    exact partialDeriv3_integral_of_continuousOn_iteratedFDeriv hu hK hμK hc hs hi 0 0 k hp
termination_by i + j + k

end Papers.arxiv_2403_09584

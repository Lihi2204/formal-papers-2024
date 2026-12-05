module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03072.LinearAttentionLandscape
public import Papers.arxiv_2406_03072.GradientFlowLinearAttention

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Monotone

/-!
# Small-Variance Gaussian Initialization for 3D Linear-Attention Gradient Flow

This module proves, under standard Lean axioms and without informal product-neglect
approximations, the small-variance Gaussian initialization theorem for the 3D linear-attention
gradient flow in the high-switching regime `1 < p + q` (`p, q ∈ (0, 1)`, `1 ≤ N`). Starting from
any initialization `θ₀` in the open near-origin cube `initOriginCube3D = (-1/4, 1/4)³`, coupled
Lyapunov comparison functions trap every forward trajectory inside the compact region
`trappingBoxOrigin3D = [-1/4, 1/4] × [-1/2, 1/4] × [-1/2, 1/4]`, yielding global `[0, ∞)`
existence and uniqueness, uniform exponential decay of `θ t 0`, and convergence to a suboptimal
local minimum in `attnThetaLocalMinSet p q`. Combining this deterministic basin guarantee with
small-variance concentration of `isotropicGaussian 3 σ` establishes that the probability of global
existence, uniqueness, and convergence to a suboptimal local minimum tends to `1` as `σ → 0⁺`.

## Main declarations

- `initOriginCube3D`, `initOriginCube3D_def`, `mem_initOriginCube3D_iff`,
  `isOpen_initOriginCube3D`, `zero_mem_initOriginCube3D`, `initOriginCube3D_mem_nhds_zero`,
  `measurableSet_initOriginCube3D`: open near-origin initialization cube `(-1/4, 1/4)³`.
- `trappingBoxOrigin3D`, `trappingBoxOrigin3D_def`, `mem_trappingBoxOrigin3D_iff`,
  `isClosed_trappingBoxOrigin3D`, `isCompact_trappingBoxOrigin3D`,
  `initOriginCube3D_subset_trappingBoxOrigin3D`: compact trapping box
  `[-1/4, 1/4] × [-1/2, 1/4] × [-1/2, 1/4]`.
- `local_trapping_of_mem_initOriginCube3D`, `mem_trappingBoxOrigin3D_of_isGradientFlow3D`,
  `existsUnique_gradientFlow3D_of_mem_initOriginCube3D`: forward trapping and global `[0, ∞)`
  existence and uniqueness for every initialization in `initOriginCube3D` when `1 < p + q`.
- `coord0_sq_le_exp_of_mem_initOriginCube3D`, `abs_coord0_le_exp_of_mem_initOriginCube3D`,
  `converges_localMin_of_mem_initOriginCube3D`: quantitative exponential decay of `e_t` and
  convergence to a suboptimal local minimum in `attnThetaLocalMinSet p q`.
- `linearized_origin_rate_pos_of_highswitch`,
  `hasDerivAt_gradient_linearAttnLoss3D_coord0_origin`,
  `tendsto_isotropicGaussian_initOriginCube3D`, `lin_attn_initialization_highswitch`,
  `lin_attn_initialization_nonvacuity_witness`: exact origin linearization rate, Gaussian
  concentration on `initOriginCube3D`, high-probability local-minimum convergence as `σ → 0⁺`,
  and a concrete non-vacuity witness at `p = 3 / 4, q = 3 / 4, N = 1`.

## Source correspondence

- `arXiv:2406.03072v1`, `gf_analysis_linear_attn.tex` (`\label{thm:lin_attn_initialization}`,
  lines 285-315).
- `arXiv:2406.03072v1`, `conserved_quantities.tex` (`\label{app:informal_proof}`, lines 97-158).

## Formalization Notes

- None in the theorem statement, which was stated
  informally as a conjecture in `gf_analysis_linear_attn.tex` and is proved rigorously here. Note
  that in the heuristic linearization of `\label{app:informal_proof}` (`conserved_quantities.tex`,
  line 152), the factor of `2` from line 144 is omitted when writing
  `-(p + q - 1)(\pi_1 - \pi_1^2) e`: since `(p + q - 1)(\pi_1 - \pi_1^2) = deriv (phi p q) 0`,
  the exact origin derivative of `e ↦ ∂L/∂e(e, 0, 0)` is
  `2 * (p + q - 1) * (piOne p q - piOne p q ^ 2)`
  (`hasDerivAt_gradient_linearAttnLoss3D_coord0_origin`).
-/

public section

namespace Papers.arxiv_2406_03072

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Section 1: Near-origin initialization cube and compact trapping box -/

section NearOriginRegions

/-- Open near-origin cube `(-1/4, 1/4)³` in 3D canonical linear-attention parameter space. -/
def initOriginCube3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | |θ 0| < 1 / 4 ∧ |θ 1| < 1 / 4 ∧ |θ 2| < 1 / 4}

/-- Unfolding identity for `initOriginCube3D`. -/
theorem initOriginCube3D_def :
    initOriginCube3D =
      {θ : EuclideanSpace ℝ (Fin 3) | |θ 0| < 1 / 4 ∧ |θ 1| < 1 / 4 ∧ |θ 2| < 1 / 4} := by
  ext; rfl

/-- Membership characterization for `initOriginCube3D`. -/
@[simp, grind =]
theorem mem_initOriginCube3D_iff (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ initOriginCube3D ↔ |θ 0| < 1 / 4 ∧ |θ 1| < 1 / 4 ∧ |θ 2| < 1 / 4 := by
  rfl

/-- `initOriginCube3D` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_initOriginCube3D : IsOpen initOriginCube3D := by
  have h0 : IsOpen {θ : EuclideanSpace ℝ (Fin 3) | |θ 0| < 1 / 4} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const
  have h1 : IsOpen {θ : EuclideanSpace ℝ (Fin 3) | |θ 1| < 1 / 4} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const
  have h2 : IsOpen {θ : EuclideanSpace ℝ (Fin 3) | |θ 2| < 1 / 4} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 2).abs continuous_const
  exact h0.inter (h1.inter h2)

/-- The origin `0` belongs to `initOriginCube3D`. -/
theorem zero_mem_initOriginCube3D : (0 : EuclideanSpace ℝ (Fin 3)) ∈ initOriginCube3D := by
  simp only [mem_initOriginCube3D_iff, PiLp.zero_apply, abs_zero]
  norm_num

/-- `initOriginCube3D` is a neighborhood of `0` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem initOriginCube3D_mem_nhds_zero :
    initOriginCube3D ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
  isOpen_initOriginCube3D.mem_nhds zero_mem_initOriginCube3D

/-- `initOriginCube3D` is Borel measurable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_initOriginCube3D : MeasurableSet initOriginCube3D :=
  isOpen_initOriginCube3D.measurableSet

/-- Compact forward-trapping box `[-1/4, 1/4] × [-1/2, 1/4] × [-1/2, 1/4]` for near-origin 3D
linear-attention gradient-flow trajectories when `1 < p + q`. -/
def trappingBoxOrigin3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | |θ 0| ≤ 1 / 4 ∧ θ 1 ∈ Set.Icc (-1 / 2) (1 / 4) ∧ θ 2 ∈ Set.Icc (-1 / 2) (1 / 4)}

/-- Unfolding identity for `trappingBoxOrigin3D`. -/
theorem trappingBoxOrigin3D_def :
    trappingBoxOrigin3D =
      {θ : EuclideanSpace ℝ (Fin 3) |
        |θ 0| ≤ 1 / 4 ∧ θ 1 ∈ Set.Icc (-1 / 2) (1 / 4) ∧ θ 2 ∈ Set.Icc (-1 / 2) (1 / 4)} := by
  ext; rfl

/-- Membership characterization for `trappingBoxOrigin3D`. -/
@[simp, grind =]
theorem mem_trappingBoxOrigin3D_iff (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ trappingBoxOrigin3D ↔
      |θ 0| ≤ 1 / 4 ∧ θ 1 ∈ Set.Icc (-1 / 2) (1 / 4) ∧ θ 2 ∈ Set.Icc (-1 / 2) (1 / 4) := by
  rfl

/-- `trappingBoxOrigin3D` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_trappingBoxOrigin3D : IsClosed trappingBoxOrigin3D := by
  have h0 : IsClosed {θ : EuclideanSpace ℝ (Fin 3) | |θ 0| ≤ 1 / 4} :=
    isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const
  have h1 : IsClosed {θ : EuclideanSpace ℝ (Fin 3) | θ 1 ∈ Set.Icc (-1 / 2) (1 / 4)} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)
  have h2 : IsClosed {θ : EuclideanSpace ℝ (Fin 3) | θ 2 ∈ Set.Icc (-1 / 2) (1 / 4)} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2)
  exact h0.inter (h1.inter h2)

/-- `trappingBoxOrigin3D` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_trappingBoxOrigin3D : IsCompact trappingBoxOrigin3D := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset
    isClosed_trappingBoxOrigin3D fun θ hθ ↦ ?_
  rw [mem_trappingBoxOrigin3D_iff] at hθ
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 := abs_le.mp hθ.1
  have hsq : ‖θ‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
    nlinarith [h0.1, h0.2, hθ.2.1.1, hθ.2.1.2, hθ.2.2.1, hθ.2.2.2]
  nlinarith [norm_nonneg θ]

/-- `initOriginCube3D` is contained in `trappingBoxOrigin3D`. -/
theorem initOriginCube3D_subset_trappingBoxOrigin3D :
    initOriginCube3D ⊆ trappingBoxOrigin3D := by
  intro θ hθ
  rw [mem_initOriginCube3D_iff] at hθ
  rw [mem_trappingBoxOrigin3D_iff]
  have h1 := abs_lt.mp hθ.2.1
  have h2 := abs_lt.mp hθ.2.2
  exact ⟨hθ.1.le, ⟨by linarith, h1.2.le⟩, ⟨by linarith, h2.2.le⟩⟩

end NearOriginRegions

/-! ### Section 2: Differential inequalities and forward trapping inside `trappingBoxOrigin3D` -/

section TrappingInequalities

private def openTrappingBox3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | |θ 0| < 1 / 4 ∧ θ 1 ∈ Set.Ioo (-1 / 2) (1 / 4) ∧ θ 2 ∈ Set.Ioo (-1 / 2) (1 / 4)}

private lemma isOpen_openTrappingBox3D : IsOpen openTrappingBox3D := by
  have h0 : IsOpen {θ : EuclideanSpace ℝ (Fin 3) | |θ 0| < 1 / 4} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const
  have h1 : IsOpen {θ : EuclideanSpace ℝ (Fin 3) | θ 1 ∈ Set.Ioo (-1 / 2) (1 / 4)} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)
  have h2 : IsOpen {θ : EuclideanSpace ℝ (Fin 3) | θ 2 ∈ Set.Ioo (-1 / 2) (1 / 4)} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)
  exact h0.inter (h1.inter h2)

private lemma initOriginCube3D_subset_openTrappingBox3D :
    initOriginCube3D ⊆ openTrappingBox3D := by
  intro θ hθ
  rw [mem_initOriginCube3D_iff] at hθ
  have h1 := abs_lt.mp hθ.2.1
  have h2 := abs_lt.mp hθ.2.2
  exact ⟨hθ.1, ⟨by linarith, h1.2⟩, ⟨by linarith, h2.2⟩⟩

private lemma openTrappingBox3D_subset_trappingBoxOrigin3D :
    openTrappingBox3D ⊆ trappingBoxOrigin3D := fun _ hθ ↦
  ⟨hθ.1.le, ⟨hθ.2.1.1.le, hθ.2.1.2.le⟩, ⟨hθ.2.2.1.le, hθ.2.2.2.le⟩⟩

private lemma trappingBoxOrigin3D_factor_bounds {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ trappingBoxOrigin3D) :
    θ 0 ^ 2 ≤ 1 / 16 ∧
      |θ 1| ≤ 1 / 2 ∧
      1 / 2 ≤ 1 + 2 * θ 1 * |θ 1| ∧
      1 + 2 * θ 1 * |θ 1| ≤ 9 / 8 ∧
      15 / 16 ≤ 1 + 2 * θ 2 * θ 0 ^ 2 ∧
      1 + 2 * θ 2 * θ 0 ^ 2 ≤ 33 / 32 ∧
      31 / 32 ≤ 1 + θ 2 * θ 0 ^ 2 ∧
      1 + θ 2 * θ 0 ^ 2 ≤ 65 / 64 ∧
      0 ≤ linearAttnEnergy (θ 0) (θ 1) (θ 2) := by
  rw [mem_trappingBoxOrigin3D_iff] at hθ
  have he := abs_le.mp hθ.1
  have he2 : θ 0 ^ 2 ≤ 1 / 16 := by nlinarith [he.1, he.2]
  have hw_abs : |θ 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hθ.2.1.1], by linarith [hθ.2.1.2]⟩
  have hw_fac : 1 / 2 ≤ 1 + 2 * θ 1 * |θ 1| ∧ 1 + 2 * θ 1 * |θ 1| ≤ 9 / 8 := by
    rcases le_or_gt (θ 1) 0 with hw | hw
    · rw [abs_of_nonpos hw]
      exact ⟨by nlinarith [hθ.2.1.1], by nlinarith [sq_nonneg (θ 1)]⟩
    · rw [abs_of_pos hw]
      exact ⟨by nlinarith [sq_nonneg (θ 1)], by nlinarith [hθ.2.1.2]⟩
  have hae2_low : -(1 / 32 : ℝ) ≤ θ 2 * θ 0 ^ 2 := by
    nlinarith [hθ.2.2.1, sq_nonneg (θ 0), he2]
  have hae2_high : θ 2 * θ 0 ^ 2 ≤ 1 / 64 := by
    nlinarith [hθ.2.2.2, sq_nonneg (θ 0), he2]
  have h1_2a : 15 / 16 ≤ 1 + 2 * θ 2 * θ 0 ^ 2 ∧ 1 + 2 * θ 2 * θ 0 ^ 2 ≤ 33 / 32 :=
    ⟨by linarith, by linarith⟩
  have h1_a : 31 / 32 ≤ 1 + θ 2 * θ 0 ^ 2 ∧ 1 + θ 2 * θ 0 ^ 2 ≤ 65 / 64 :=
    ⟨by linarith, by linarith⟩
  have hE_nn : 0 ≤ linearAttnEnergy (θ 0) (θ 1) (θ 2) := by
    rw [linearAttnEnergy_def]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [h1_a.1])) (by linarith [hw_fac.1])
  exact ⟨he2, hw_abs, hw_fac.1, hw_fac.2, h1_2a.1, h1_2a.2, h1_a.1, h1_a.2, hE_nn⟩

private lemma deriv_phi_ge_zero_on_trappingBox {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ trappingBoxOrigin3D) :
    0 < deriv (phi p q) 0 ∧
      deriv (phi p q) 0 ≤ deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) := by
  have hEstar_neg : eStar p q < 0 := by
    rw [eStar_def]
    have hnum : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
    have hden : 0 < p * q := mul_pos hp.1 hq.1
    exact Real.log_neg (div_pos hnum hden) ((div_lt_one hden).mpr (by nlinarith))
  have hd0 : 0 < deriv (phi p q) 0 := (deriv_phi_pos_iff hp hq 0).mpr hEstar_neg
  have hE_nn := (trappingBoxOrigin3D_factor_bounds hθ).2.2.2.2.2.2.2.2
  exact ⟨hd0, (strictMono_deriv_phi hp hq).monotone hE_nn⟩

private lemma le_of_hasDerivWithinAt_nonpos_Icc {f f' : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt f (f' s) (Set.Icc 0 τ) s)
    (hnonpos : ∀ s ∈ Set.Icc 0 τ, f' s ≤ 0) :
    f τ ≤ f 0 := by
  have hanti : AntitoneOn f (Set.Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun s hs ↦ (hf s hs).continuousWithinAt)
      (fun s hs ↦ (hf s (Ioo_subset_Icc_self (interior_Icc.subset hs))).mono interior_subset)
      fun s hs ↦ hnonpos s (Ioo_subset_Icc_self (interior_Icc.subset hs))
  exact hanti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ

private lemma ge_of_hasDerivWithinAt_nonneg_Icc {f f' : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt f (f' s) (Set.Icc 0 τ) s)
    (hnonneg : ∀ s ∈ Set.Icc 0 τ, 0 ≤ f' s) :
    f 0 ≤ f τ := by
  have hle := le_of_hasDerivWithinAt_nonpos_Icc (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) hτ
    (fun s hs ↦ (hf s hs).neg) (fun s hs ↦ neg_nonpos.mpr (hnonneg s hs))
  linarith

private lemma local_coord_derivs {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {I : Set ℝ} {s : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) I s) :
    let d := deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2))
    HasDerivWithinAt (fun r ↦ γ r 0)
      (-d * (2 * γ s 0 * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|))) I s ∧
    HasDerivWithinAt (fun r ↦ γ r 0 ^ 2)
      (-4 * d * γ s 0 ^ 2 * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|)) I s ∧
    HasDerivWithinAt (fun r ↦ γ r 1)
      (-4 * d * |γ s 1| * γ s 0 ^ 2 * (1 + γ s 2 * γ s 0 ^ 2)) I s ∧
    HasDerivWithinAt (fun r ↦ γ r 2)
      (-d * γ s 0 ^ 4 * (1 + 2 * γ s 1 * |γ s 1|)) I s := by
  intro d
  have hd0 : HasDerivWithinAt (fun r ↦ γ r 0)
      (-d * (2 * γ s 0 * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|))) I s := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt s hγ).congr_deriv ?_
    change (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) 0 = _
    rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_phi hp hq hN (γ s)).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
    change -(d * (2 * γ s 0 * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|))) = _
    ring
  have hd0_sq : HasDerivWithinAt (fun r ↦ γ r 0 ^ 2)
      (-4 * d * γ s 0 ^ 2 * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|)) I s :=
    ((hd0.pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
  have hd1 : HasDerivWithinAt (fun r ↦ γ r 1)
      (-4 * d * |γ s 1| * γ s 0 ^ 2 * (1 + γ s 2 * γ s 0 ^ 2)) I s := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt s hγ).congr_deriv ?_
    change (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) 1 = _
    rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_phi hp hq hN (γ s)).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
    change -(d * (4 * γ s 0 ^ 2 * (1 + γ s 2 * γ s 0 ^ 2) * |γ s 1|)) = _
    ring
  have hd2 : HasDerivWithinAt (fun r ↦ γ r 2)
      (-d * γ s 0 ^ 4 * (1 + 2 * γ s 1 * |γ s 1|)) I s := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivWithinAt s hγ).congr_deriv ?_
    change (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) 2 = _
    rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_phi hp hq hN (γ s)).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
    change -(d * (γ s 0 ^ 4 * (1 + 2 * γ s 1 * |γ s 1|))) = _
    ring
  exact ⟨hd0, hd0_sq, hd1, hd2⟩

private lemma local_openTrapping_of_mem_initOriginCube3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D)
    {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ0 : γ 0 = θ₀)
    (hγ : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ico 0 T, γ t ∈ openTrappingBox3D := by
  intro t₁ ht₁
  by_contra hnot_t₁
  have h0_mem : γ 0 ∈ openTrappingBox3D := hγ0 ▸ initOriginCube3D_subset_openTrappingBox3D hθ₀
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 ↦ hnot_t₁ (h0 ▸ h0_mem)
  have hsub_t₁ : Set.Icc 0 t₁ ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  have hγ_cont : ContinuousOn γ (Set.Icc 0 t₁) := fun s hs ↦
    (hγ s (hsub_t₁ hs)).continuousWithinAt.mono Set.Icc_subset_Ici_self
  let badSet : Set ℝ := {s ∈ Set.Icc 0 t₁ | γ s ∉ openTrappingBox3D}
  have hbad_closed : IsClosed badSet :=
    hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_openTrappingBox3D.isClosed_compl
  have hbad_ne : badSet.Nonempty := ⟨t₁, ⟨ht₁.1, le_rfl⟩, hnot_t₁⟩
  have hbad_bdd : BddBelow badSet := ⟨0, fun _ hs ↦ hs.1.1⟩
  let τ : ℝ := sInf badSet
  have hτ_mem : τ ∈ badSet := hbad_closed.csInf_mem hbad_ne hbad_bdd
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ hτ_mem.2 (h0 ▸ h0_mem)
  have hsub_τ : Set.Icc 0 τ ⊆ Set.Ico 0 T := fun s hs ↦
    ⟨hs.1, (hs.2.trans hτ_mem.1.2).trans_lt ht₁.2⟩
  have hbox_on_τ : ∀ s ∈ Set.Icc 0 τ, γ s ∈ trappingBoxOrigin3D := by
    have hIco_sub : Set.Ico 0 τ ⊆ {s ∈ Set.Icc 0 τ | γ s ∈ trappingBoxOrigin3D} := by
      intro s hs
      have hs_not_bad : s ∉ badSet := notMem_of_lt_csInf hs.2 hbad_bdd
      have hs_open : γ s ∈ openTrappingBox3D := by
        by_contra hns
        exact hs_not_bad ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hns⟩
      exact ⟨⟨hs.1, hs.2.le⟩, openTrappingBox3D_subset_trappingBoxOrigin3D hs_open⟩
    have hS_closed : IsClosed {s ∈ Set.Icc 0 τ | γ s ∈ trappingBoxOrigin3D} :=
      (hγ_cont.mono (Set.Icc_subset_Icc_right hτ_mem.1.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_trappingBoxOrigin3D
    have hclos := closure_minimal hIco_sub hS_closed
    rw [closure_Ico hτ_pos.ne] at hclos
    exact fun s hs ↦ (hclos hs).2
  have hderiv_τ : ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) (Set.Icc 0 τ) s :=
    fun s hs ↦ (hγ s (hsub_τ hs)).mono Set.Icc_subset_Ici_self
  rw [mem_initOriginCube3D_iff] at hθ₀
  have he0_sq_lt : θ₀ 0 ^ 2 < 1 / 16 := by
    have he0 := abs_lt.mp hθ₀.1
    nlinarith [he0.1, he0.2]
  -- 1. (γ s 0)^2 is nonincreasing on [0, τ], so |γ τ 0| < 1 / 4
  have he_τ_sq_le : γ τ 0 ^ 2 ≤ θ₀ 0 ^ 2 := by
    have hle := le_of_hasDerivWithinAt_nonpos_Icc hτ_pos.le
      (fun s hs ↦ (local_coord_derivs hp hq hN (hderiv_τ s hs)).2.1) fun s hs ↦ by
        obtain ⟨_, _, hw_lo, _, h2a_lo, _, _, _, _⟩ :=
          trappingBoxOrigin3D_factor_bounds (hbox_on_τ s hs)
        obtain ⟨hd0, hd_ge⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq (hbox_on_τ s hs)
        have hd_nn : 0 ≤ deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2)) :=
          hd0.le.trans hd_ge
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by linarith))
          (by linarith)
    simpa only [hγ0] using hle
  have he_τ_abs : |γ τ 0| < 1 / 4 := by
    have hlt : |γ τ 0| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      linarith
    nlinarith [abs_nonneg (γ τ 0)]
  -- 2. γ s 2 is nonincreasing on [0, τ], so γ τ 2 < 1 / 4
  have ha_τ_le : γ τ 2 ≤ θ₀ 2 := by
    have hle := le_of_hasDerivWithinAt_nonpos_Icc hτ_pos.le
      (fun s hs ↦ (local_coord_derivs hp hq hN (hderiv_τ s hs)).2.2.2) fun s hs ↦ by
        obtain ⟨_, _, hw_lo, _, _, _, _, _, _⟩ :=
          trappingBoxOrigin3D_factor_bounds (hbox_on_τ s hs)
        obtain ⟨hd0, hd_ge⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq (hbox_on_τ s hs)
        have hd_nn : 0 ≤ deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2)) :=
          hd0.le.trans hd_ge
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by linarith)
    simpa only [hγ0] using hle
  have ha_τ_ub : γ τ 2 < 1 / 4 := lt_of_le_of_lt ha_τ_le (abs_lt.mp hθ₀.2.2).2
  -- 3. γ s 2 - (1 / 60) * (γ s 0)^2 is nondecreasing on [0, τ], so -1 / 2 < γ τ 2
  have ha_τ_lb : -1 / 2 < γ τ 2 := by
    have hge := ge_of_hasDerivWithinAt_nonneg_Icc (f := fun s ↦ γ s 2 - (1 / 60) * γ s 0 ^ 2)
      hτ_pos.le
      (fun s hs ↦ by
        obtain ⟨_, hd0_sq, _, hd2⟩ := local_coord_derivs hp hq hN (hderiv_τ s hs)
        exact hd2.sub (hd0_sq.const_mul (1 / 60)))
      fun s hs ↦ by
        obtain ⟨he2, _, hw_lo, _, h2a_lo, _, _, _, _⟩ :=
          trappingBoxOrigin3D_factor_bounds (hbox_on_τ s hs)
        obtain ⟨hd0, hd_ge⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq (hbox_on_τ s hs)
        set d := deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2))
        have hd_nn : 0 ≤ d := hd0.le.trans hd_ge
        have hrew : -d * γ s 0 ^ 4 * (1 + 2 * γ s 1 * |γ s 1|) -
            1 / 60 * (-4 * d * γ s 0 ^ 2 * (1 + 2 * γ s 2 * γ s 0 ^ 2) *
              (1 + 2 * γ s 1 * |γ s 1|)) =
            d * γ s 0 ^ 2 * (1 + 2 * γ s 1 * |γ s 1|) *
              ((1 / 15) * (1 + 2 * γ s 2 * γ s 0 ^ 2) - γ s 0 ^ 2) := by ring
        rw [hrew]
        exact mul_nonneg (mul_nonneg (mul_nonneg hd_nn (sq_nonneg _)) (by linarith)) (by linarith)
    simp only [hγ0] at hge
    have ha0_lb : -1 / 4 < θ₀ 2 := by
      have h := (abs_lt.mp hθ₀.2.2).1
      linarith
    nlinarith [sq_nonneg (γ τ 0)]
  -- 4. γ s 1 is nonincreasing on [0, τ], so γ τ 1 < 1 / 4
  have hw_τ_le : γ τ 1 ≤ θ₀ 1 := by
    have hle := le_of_hasDerivWithinAt_nonpos_Icc hτ_pos.le
      (fun s hs ↦ (local_coord_derivs hp hq hN (hderiv_τ s hs)).2.2.1) fun s hs ↦ by
        obtain ⟨_, _, _, _, _, _, ha_lo, _, _⟩ :=
          trappingBoxOrigin3D_factor_bounds (hbox_on_τ s hs)
        obtain ⟨hd0, hd_ge⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq (hbox_on_τ s hs)
        have hd_nn : 0 ≤ deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2)) :=
          hd0.le.trans hd_ge
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)) (sq_nonneg _))
          (by linarith)
    simpa only [hγ0] using hle
  have hw_τ_ub : γ τ 1 < 1 / 4 := lt_of_le_of_lt hw_τ_le (abs_lt.mp hθ₀.2.1).2
  -- 5. γ s 1 - (11 / 10) * (γ s 0)^2 is nondecreasing on [0, τ], so -1 / 2 < γ τ 1
  have hw_τ_lb : -1 / 2 < γ τ 1 := by
    have hge := ge_of_hasDerivWithinAt_nonneg_Icc (f := fun s ↦ γ s 1 - (11 / 10) * γ s 0 ^ 2)
      hτ_pos.le
      (fun s hs ↦ by
        obtain ⟨_, hd0_sq, hd1, _⟩ := local_coord_derivs hp hq hN (hderiv_τ s hs)
        exact hd1.sub (hd0_sq.const_mul (11 / 10)))
      fun s hs ↦ by
        obtain ⟨_, hw_abs, hw_lo, _, h2a_lo, _, ha_lo, ha_hi, _⟩ :=
          trappingBoxOrigin3D_factor_bounds (hbox_on_τ s hs)
        obtain ⟨hd0, hd_ge⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq (hbox_on_τ s hs)
        set d := deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2))
        have hd_nn : 0 ≤ d := hd0.le.trans hd_ge
        have hrew : -4 * d * |γ s 1| * γ s 0 ^ 2 * (1 + γ s 2 * γ s 0 ^ 2) -
            11 / 10 * (-4 * d * γ s 0 ^ 2 * (1 + 2 * γ s 2 * γ s 0 ^ 2) *
              (1 + 2 * γ s 1 * |γ s 1|)) =
            4 * d * γ s 0 ^ 2 *
              ((11 / 10) * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|) -
                |γ s 1| * (1 + γ s 2 * γ s 0 ^ 2)) := by ring
        rw [hrew]
        have hterm1 : 33 / 64 ≤
            (11 / 10) * (1 + 2 * γ s 2 * γ s 0 ^ 2) * (1 + 2 * γ s 1 * |γ s 1|) := by
          nlinarith [h2a_lo, hw_lo]
        have hterm2 : |γ s 1| * (1 + γ s 2 * γ s 0 ^ 2) ≤ 65 / 128 := by
          nlinarith [hw_abs, ha_lo, ha_hi, abs_nonneg (γ s 1)]
        exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    simp only [hγ0] at hge
    have hw0_lb : -1 / 4 < θ₀ 1 := by
      have h := (abs_lt.mp hθ₀.2.1).1
      linarith
    nlinarith [sq_nonneg (γ τ 0)]
  exact hτ_mem.2 ⟨he_τ_abs, ⟨hw_τ_lb, hw_τ_ub⟩, ⟨ha_τ_lb, ha_τ_ub⟩⟩

/-- Forward trapping on `[0, T)`: every local 3D linear-attention gradient-flow curve starting in
`initOriginCube3D` remains inside `trappingBoxOrigin3D` throughout `[0, T)` when `1 < p + q` and
`1 ≤ N`. -/
theorem local_trapping_of_mem_initOriginCube3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D)
    {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ0 : γ 0 = θ₀)
    (hγ : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ico 0 T, γ t ∈ trappingBoxOrigin3D := fun t ht ↦
  openTrappingBox3D_subset_trappingBoxOrigin3D
    (local_openTrapping_of_mem_initOriginCube3D hp hq hpq hN hθ₀ hγ0 hγ t ht)

/-- Global forward trapping on `[0, ∞)`: every `IsGradientFlow3D` trajectory starting in
`initOriginCube3D` remains inside `trappingBoxOrigin3D` for all `t ≥ 0` when `1 < p + q` and
`1 ≤ N`. -/
theorem mem_trappingBoxOrigin3D_of_isGradientFlow3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D)
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    θ t ∈ trappingBoxOrigin3D :=
  local_trapping_of_mem_initOriginCube3D hp hq hpq hN hθ₀ (T := t + 1) hθ.1
    (fun s hs ↦ hθ.2 s hs.1) t ⟨ht, by linarith⟩

end TrappingInequalities

/-! ### Section 3: Global `[0, ∞)` existence and uniqueness on `initOriginCube3D` -/

section GlobalExistenceUniqueness

private noncomputable def embedEAInit :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.isometryOfInner
    { toFun := fun y ↦ !₂[y 0, 0, y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp }
    fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_three, Fin.sum_univ_two]
      change y 0 * x 0 + 0 * 0 + y 1 * x 1 = y 0 * x 0 + y 1 * x 1
      ring

private noncomputable def projEAInit :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma flowEnergy3D_eq_init_on_Ico {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ0 : γ 0 = θ₀)
    (hγ : ∀ s ∈ Set.Ico 0 T,
      γ s ∈ eaPlane3Dᶜ ∧
        HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ico 0 T,
      flowEnergy3D (γ t 0) (γ t 1) (γ t 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2) := by
  intro t ht
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun r ↦ flowEnergy3D (γ r 0) (γ r 1) (γ r 2)) 0 (Set.Icc 0 t) s := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hw_ne : γ s 1 ≠ 0 := (hγ s hs_Ico).1
    have hγs := (hγ s hs_Ico).2.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
    obtain ⟨_, hd0_sq, hd1, hd2⟩ := local_coord_derivs hp hq hN hγs
    have hw_term : HasDerivWithinAt
        (fun r ↦ γ r 1 ^ 2 + Real.sign (γ r 1) * Real.log |γ r 1|)
        (((1 + 2 * γ s 1 * |γ s 1|) / |γ s 1|) *
          (-4 * deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2)) *
            |γ s 1| * γ s 0 ^ 2 * (1 + γ s 2 * γ s 0 ^ 2)))
        (Set.Icc 0 t) s := by
      simpa only [Function.comp_def] using
        (hasDerivAt_sq_add_sign_mul_log_abs hw_ne).comp_hasDerivWithinAt s hd1
    have ha2 : HasDerivWithinAt (fun r ↦ 2 * γ r 2 ^ 2)
        (2 * (2 * γ s 2 *
          (-deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2)) *
            γ s 0 ^ 4 * (1 + 2 * γ s 1 * |γ s 1|))))
        (Set.Icc 0 t) s := by
      have hsq : HasDerivWithinAt (fun r ↦ γ r 2 ^ 2)
          (2 * γ s 2 *
            (-deriv (phi p q) (linearAttnEnergy (γ s 0) (γ s 1) (γ s 2)) *
              γ s 0 ^ 4 * (1 + 2 * γ s 1 * |γ s 1|))) (Set.Icc 0 t) s :=
        ((hd2.pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
      exact hsq.const_mul 2
    have habs_ne : |γ s 1| ≠ 0 := abs_ne_zero.mpr hw_ne
    refine ((hd0_sq.sub hw_term).sub ha2).congr_deriv ?_
    field_simp [habs_ne]
    ring
  have hle := le_of_hasDerivWithinAt_nonpos_Icc ht.1 hderiv fun _ _ ↦ le_rfl
  have hge := ge_of_hasDerivWithinAt_nonneg_Icc ht.1 hderiv fun _ _ ↦ le_rfl
  have heq : flowEnergy3D (γ t 0) (γ t 1) (γ t 2) = flowEnergy3D (γ 0 0) (γ 0 1) (γ 0 2) :=
    le_antisymm hle hge
  simpa only [hγ0] using heq

/-- Global `[0, ∞)` existence and uniqueness on `initOriginCube3D` (`1 < p + q`, `1 ≤ N`): for
every initialization `θ₀ ∈ initOriginCube3D`, there exists a global forward trajectory `θ`
satisfying `IsGradientFlow3D p q hp hq N θ₀ θ` and staying in `trappingBoxOrigin3D` on `[0, ∞)`,
and any two `IsGradientFlow3D` trajectories starting at `θ₀` agree on `Set.Ici 0`. -/
theorem existsUnique_gradientFlow3D_of_mem_initOriginCube3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D) :
    ∃ θ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGradientFlow3D p q hp hq N θ₀ θ ∧
      (∀ t ≥ (0 : ℝ), θ t ∈ trappingBoxOrigin3D) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGradientFlow3D p q hp hq N θ₀ δ → Set.EqOn δ θ (Set.Ici 0) := by
  by_cases hplane : θ₀ ∈ eaPlane3D
  · let f2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]
    have hv2D_c1 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -gradient f2D y) Set.univ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp_contDiffOn
        (analyticOnNhd_linearAttnLoss3D_eaPlane hp hq N).fderiv.contDiffOn_of_completeSpace).neg
    let y₀ : EuclideanSpace ℝ (Fin 2) := projEAInit θ₀
    have hy₀_embed : embedEAInit y₀ = θ₀ := by
      ext i
      fin_cases i
      · rfl
      · exact (mem_eaPlane3D_iff θ₀ |>.mp hplane).symm
      · rfl
    have htrap2 : ∀ (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → u 0 = y₀ →
        (∀ t ∈ Set.Ico 0 T,
          u t ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
            HasDerivWithinAt u (-gradient f2D (u t)) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ico 0 T, u t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro T u _ hu0 hu t ht
      let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ embedEAInit (u s)
      have hγ0 : γ 0 = θ₀ := by dsimp [γ]; rw [hu0, hy₀_embed]
      have hγ_sol : ∀ s ∈ Set.Ico 0 T,
          HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ s)) (Set.Ici 0) s := by
        intro s hs
        refine (embedEAInit.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
          (hu s hs).2).congr_deriv ?_
        have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (u s 0) (u s 1)
        have hueq : (!₂[u s 0, u s 1] : EuclideanSpace ℝ (Fin 2)) = u s := by
          ext i; fin_cases i <;> rfl
        change embedEAInit (-gradient f2D (u s)) =
          -gradient (linearAttnLoss3D p q hp hq N) !₂[u s 0, 0, u s 1]
        rw [hgrad, hueq]
        ext i; fin_cases i <;> simp [embedEAInit, f2D]
      have hbox := local_trapping_of_mem_initOriginCube3D hp hq hpq hN hθ₀ hγ0 hγ_sol t ht
      rw [mem_trappingBoxOrigin3D_iff] at hbox
      have he : |u t 0| ≤ 1 / 4 := hbox.1
      have ha : u t 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4) := hbox.2.2
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖u t‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
        have he' := abs_le.mp he
        nlinarith [he'.1, he'.2, ha.1, ha.2]
      nlinarith [norm_nonneg (u t)]
    obtain ⟨u, hu0, hu_sol, hu_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
      isOpen_univ hv2D_c1 (mem_univ y₀)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (subset_univ _) htrap2
    let θ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ embedEAInit (u t)
    have hθ_gf : IsGradientFlow3D p q hp hq N θ₀ θ := by
      refine ⟨by dsimp [θ]; rw [hu0, hy₀_embed], fun t ht ↦ ?_⟩
      refine (embedEAInit.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hu_sol t ht).2.2).hasDerivWithinAt.congr_deriv ?_
      have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (u t 0) (u t 1)
      have hueq : (!₂[u t 0, u t 1] : EuclideanSpace ℝ (Fin 2)) = u t := by
        ext i; fin_cases i <;> rfl
      change embedEAInit (-gradient f2D (u t)) =
        -gradient (linearAttnLoss3D p q hp hq N) !₂[u t 0, 0, u t 1]
      rw [hgrad, hueq]
      ext i; fin_cases i <;> simp [embedEAInit, f2D]
    refine ⟨θ, hθ_gf,
      fun t ht ↦ mem_trappingBoxOrigin3D_of_isGradientFlow3D hp hq hpq hN hθ₀ hθ_gf ht,
      fun δ hδ t ht ↦ ?_⟩
    let uδ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ projEAInit (δ s)
    have huδ0 : uδ 0 = y₀ := by dsimp [uδ, y₀]; rw [hδ.1]
    have huδ_sol : ∀ s ∈ Set.Ici (0 : ℝ),
        uδ s ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
          HasDerivWithinAt uδ (-gradient f2D (uδ s)) (Set.Ici 0) s := by
      intro s hs
      refine ⟨mem_univ _, ?_⟩
      have hd := projEAInit.hasFDerivAt.comp_hasDerivWithinAt s (hδ.2 s hs)
      refine hd.congr_deriv ?_
      have hmem := mem_eaPlane3D_of_isGradientFlow3D hp hq hN hδ hplane hs
      have hδs : δ s = !₂[δ s 0, 0, δ s 2] := by
        ext i
        fin_cases i
        · rfl
        · exact mem_eaPlane3D_iff (δ s) |>.mp hmem
        · rfl
      have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (δ s 0) (δ s 2)
      have huδs : uδ s = !₂[δ s 0, δ s 2] := rfl
      rw [hδs, hgrad, huδs]
      ext i; fin_cases i <;> rfl
    have heq_u : uδ t = u t := hu_uniq uδ huδ0 huδ_sol ht
    have hmem_t := mem_eaPlane3D_of_isGradientFlow3D hp hq hN hδ hplane ht
    have hδt : δ t = embedEAInit (uδ t) := by
      ext i
      fin_cases i
      · rfl
      · exact mem_eaPlane3D_iff (δ t) |>.mp hmem_t
      · rfl
    rw [hδt, heq_u]
  · have hv3D_c1 : ContDiffOn ℝ 1
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ -gradient (linearAttnLoss3D p q hp hq N) x)
        eaPlane3Dᶜ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp_contDiffOn
        (analyticOnNhd_linearAttnLoss3D_off_w_zero hp hq N).fderiv.contDiffOn_of_completeSpace).neg
    let E₀ : ℝ := flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2)
    let δ₀ : ℝ := Real.exp (-(|E₀| + 3))
    have hδ₀_pos : 0 < δ₀ := Real.exp_pos _
    let K₃ : Set (EuclideanSpace ℝ (Fin 3)) := trappingBoxOrigin3D ∩ {x | δ₀ ≤ |x 1|}
    have hK₃_compact : IsCompact K₃ :=
      isCompact_trappingBoxOrigin3D.inter_right
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1).abs)
    have hK₃_sub : K₃ ⊆ eaPlane3Dᶜ := fun x hx h0 ↦ by
      rw [mem_eaPlane3D_iff] at h0
      have hle : δ₀ ≤ |x 1| := hx.2
      rw [h0, abs_zero] at hle
      exact not_lt_of_ge hle hδ₀_pos
    have htrap3 : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → γ 0 = θ₀ →
        (∀ t ∈ Set.Ico 0 T,
          γ t ∈ eaPlane3Dᶜ ∧
            HasDerivWithinAt γ (-gradient (linearAttnLoss3D p q hp hq N) (γ t)) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ico 0 T, γ t ∈ K₃ := by
      intro T γ _ hγ0 hγ t ht
      have hbox := local_trapping_of_mem_initOriginCube3D hp hq hpq hN hθ₀ hγ0
        (fun s hs ↦ (hγ s hs).2) t ht
      refine ⟨hbox, ?_⟩
      have henergy : flowEnergy3D (γ t 0) (γ t 1) (γ t 2) = E₀ :=
        flowEnergy3D_eq_init_on_Ico hp hq hN hγ0 hγ t ht
      obtain ⟨he2, hw_abs, _, _, _, _, _, _, _⟩ := trappingBoxOrigin3D_factor_bounds hbox
      rw [mem_trappingBoxOrigin3D_iff] at hbox
      have hw2 : γ t 1 ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (γ t 1), hw_abs]
      have ha2 : γ t 2 ^ 2 ≤ 1 / 4 := by nlinarith [hbox.2.2.1, hbox.2.2.2]
      have hw_ne : γ t 1 ≠ 0 := (hγ t ht).1
      rcases lt_or_gt_of_ne hw_ne with hneg | hpos
      · have hfe : E₀ = γ t 0 ^ 2 - γ t 1 ^ 2 + Real.log (-γ t 1) - 2 * γ t 2 ^ 2 := by
          rw [← henergy, flowEnergy3D_eq_flowEnergy2D_sub, flowEnergy2D_of_neg hneg]
        have hlog : -(|E₀| + 3) ≤ Real.log (-γ t 1) := by
          nlinarith [neg_abs_le E₀, sq_nonneg (γ t 1), sq_nonneg (γ t 2)]
        have hexp := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log (neg_pos.mpr hneg)] at hexp
        change δ₀ ≤ |γ t 1|
        rwa [abs_of_neg hneg]
      · have hfe : E₀ = γ t 0 ^ 2 - γ t 1 ^ 2 - Real.log (γ t 1) - 2 * γ t 2 ^ 2 := by
          rw [← henergy, flowEnergy3D_eq_flowEnergy2D_sub, flowEnergy2D_of_pos hpos]
        have hlog : -(|E₀| + 3) ≤ Real.log (γ t 1) := by
          nlinarith [le_abs_self E₀, sq_nonneg (γ t 0)]
        have hexp := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log hpos] at hexp
        change δ₀ ≤ |γ t 1|
        rwa [abs_of_pos hpos]
    obtain ⟨θ, hθ0, hθ_sol, hθ_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
      isOpen_compl_eaPlane3D hv3D_c1 hplane hK₃_compact hK₃_sub htrap3
    have hθ_gf : IsGradientFlow3D p q hp hq N θ₀ θ :=
      ⟨hθ0, fun t ht ↦ (hθ_sol t ht).2.2.hasDerivWithinAt⟩
    refine ⟨θ, hθ_gf, fun t ht ↦ (hθ_sol t ht).2.1.1, fun δ hδ ↦ hθ_uniq δ hδ.1 fun t ht ↦ ?_⟩
    exact ⟨not_mem_eaPlane3D_of_isGradientFlow3D hp hq hN hδ hplane ht, hδ.2 t ht⟩

end GlobalExistenceUniqueness

/-! ### Section 4: Exponential decay of `e_t` and convergence to `attnThetaLocalMinSet p q` -/

section ExponentialDecayAndConvergence

/-- Quantitative exponential decay of `θ t 0 ^ 2` for every `IsGradientFlow3D` trajectory starting
in `initOriginCube3D` when `1 < p + q` and `1 ≤ N`. -/
theorem coord0_sq_le_exp_of_mem_initOriginCube3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D)
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    θ t 0 ^ 2 ≤ θ₀ 0 ^ 2 * Real.exp (-(15 / 8 * deriv (phi p q) 0) * t) := by
  let c : ℝ := 15 / 8 * deriv (phi p q) 0
  let g : ℝ → ℝ := fun s ↦ θ s 0 ^ 2 * Real.exp (c * s)
  have hg_le : g t ≤ g 0 := by
    refine le_of_hasDerivWithinAt_nonpos_Icc ht (f' := fun s ↦
      ((-4 * deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
          (1 + 2 * θ s 2 * θ s 0 ^ 2) * (1 + 2 * θ s 1 * |θ s 1|) + c) * θ s 0 ^ 2) *
        Real.exp (c * s)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hθs := (hθ.2 s hs.1).mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
      have hd0_sq := (local_coord_derivs hp hq hN hθs).2.1
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s))
          (Set.Icc 0 t) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ c * r) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        exact (((Real.hasDerivAt_exp (c * s)).comp s hlin).congr_deriv (by ring)).hasDerivWithinAt
      exact (hd0_sq.mul hexp).congr_deriv (by ring)
    · have hbox := mem_trappingBoxOrigin3D_of_isGradientFlow3D hp hq hpq hN hθ₀ hθ hs.1
      obtain ⟨_, _, hw_lo, _, h2a_lo, _, _, _, _⟩ := trappingBoxOrigin3D_factor_bounds hbox
      obtain ⟨hd0, hd_ge⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq hbox
      set d := deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2))
      have hprod_ge : 15 / 8 * deriv (phi p q) 0 ≤
          4 * d * (1 + 2 * θ s 2 * θ s 0 ^ 2) * (1 + 2 * θ s 1 * |θ s 1|) := by
        have hfac : 15 / 32 ≤ (1 + 2 * θ s 2 * θ s 0 ^ 2) * (1 + 2 * θ s 1 * |θ s 1|) := by
          nlinarith [h2a_lo, hw_lo]
        have hm := mul_le_mul hd_ge hfac (by norm_num) (hd0.le.trans hd_ge)
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by dsimp [c]; linarith) (sq_nonneg _))
        (Real.exp_pos _).le
  dsimp [g] at hg_le
  rw [hθ.1, mul_zero, Real.exp_zero, mul_one] at hg_le
  have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (-c * t)).le
  have hexp_cancel : θ t 0 ^ 2 * Real.exp (c * t) * Real.exp (-c * t) = θ t 0 ^ 2 := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [hexp_cancel] at hmul
  simpa only [c, neg_mul] using hmul

/-- Quantitative exponential decay of `|θ t 0|` for every `IsGradientFlow3D` trajectory starting
in `initOriginCube3D` when `1 < p + q` and `1 ≤ N`. -/
theorem abs_coord0_le_exp_of_mem_initOriginCube3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D)
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    |θ t 0| ≤ |θ₀ 0| * Real.exp (-(15 / 16 * deriv (phi p q) 0) * t) := by
  have hsq := coord0_sq_le_exp_of_mem_initOriginCube3D hp hq hpq hN hθ₀ hθ ht
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hexp_sq : (|θ₀ 0| * Real.exp (-(15 / 16 * deriv (phi p q) 0) * t)) ^ 2 =
      θ₀ 0 ^ 2 * Real.exp (-(15 / 8 * deriv (phi p q) 0) * t) := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    congr 1
    congr 1
    push_cast
    ring
  rw [Real.sqrt_sq_eq_abs, ← hexp_sq, Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- Deterministic local-minimum convergence on `initOriginCube3D` (`1 < p + q`, `1 ≤ N`): every
`IsGradientFlow3D` trajectory starting at `θ₀ ∈ initOriginCube3D` converges as `t → ∞` to a
critical point `θ_lim ∈ attnThetaLocalMinSet p q ∩ trappingBoxOrigin3D`, which is a suboptimal
local minimum of `linearAttnLoss3D` achieving `marginalEntropy p q`. -/
theorem converges_localMin_of_mem_initOriginCube3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : θ₀ ∈ initOriginCube3D)
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) :
    ∃ θ_lim ∈ attnThetaLocalMinSet p q,
      θ_lim ∈ trappingBoxOrigin3D ∧
      Tendsto θ atTop (𝓝 θ_lim) ∧
      HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ_lim ∧
      IsLocalMin (linearAttnLoss3D p q hp hq N) θ_lim ∧
      entropyRate p q < linearAttnLoss3D p q hp hq N θ_lim ∧
      linearAttnLoss3D p q hp hq N θ_lim = marginalEntropy p q := by
  have himg_sub : θ '' Set.Ici 0 ⊆ trappingBoxOrigin3D := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_trappingBoxOrigin3D_of_isGradientFlow3D hp hq hpq hN hθ₀ hθ ht
  have hbdd : Bornology.IsBounded (θ '' Set.Ici 0) :=
    isCompact_trappingBoxOrigin3D.isBounded.subset himg_sub
  obtain ⟨θ_lim, hlim, _, _, hhasGrad, _⟩ :=
    gradientFlow3D_convergence_of_isBounded hp hq hN hθ hbdd
  have hlim_box : θ_lim ∈ trappingBoxOrigin3D :=
    isClosed_trappingBoxOrigin3D.mem_of_tendsto hlim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        mem_trappingBoxOrigin3D_of_isGradientFlow3D hp hq hpq hN hθ₀ hθ ht)
  obtain ⟨hd0_pos, _⟩ := deriv_phi_ge_zero_on_trappingBox hp hq hpq hlim_box
  let c : ℝ := 15 / 8 * deriv (phi p q) 0
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hexp_zero : Tendsto (fun t : ℝ ↦ θ₀ 0 ^ 2 * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ -(c * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc_pos)
      exact h1.congr fun t ↦ by ring
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul (θ₀ 0 ^ 2)
  have hsq_tendsto0 : Tendsto (fun t : ℝ ↦ θ t 0 ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun t ↦ sq_nonneg (θ t 0))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        simpa only [c, neg_mul] using
          coord0_sq_le_exp_of_mem_initOriginCube3D hp hq hpq hN hθ₀ hθ ht)
  have hsq_tendsto_lim : Tendsto (fun t : ℝ ↦ θ t 0 ^ 2) atTop (𝓝 (θ_lim 0 ^ 2)) :=
    (((PiLp.continuous_apply 2 _ 0).pow 2).tendsto θ_lim).comp hlim
  have he_lim0 : θ_lim 0 = 0 :=
    sq_eq_zero_iff.mp (tendsto_nhds_unique hsq_tendsto_lim hsq_tendsto0)
  have hw_lo : 1 / 2 ≤ 1 + 2 * θ_lim 1 * |θ_lim 1| :=
    (trappingBoxOrigin3D_factor_bounds hlim_box).2.2.1
  have hmem_min : θ_lim ∈ attnThetaLocalMinSet p q := by
    rw [mem_attnThetaLocalMinSet_iff]
    exact ⟨he_lim0, mul_pos (by linarith) (by linarith)⟩
  have hlocMin : IsLocalMin (linearAttnLoss3D p q hp hq N) θ_lim :=
    isLocalMin_of_mem_attnThetaLocalMinSet hp hq hN hmem_min
  have hloss_eq : linearAttnLoss3D p q hp hq N θ_lim = marginalEntropy p q := by
    rw [linearAttnLoss3D_eq_phi hp hq hN, he_lim0, linearAttnEnergy_zero_e,
      phi_zero_eq_marginalEntropy hp hq]
  have hloss_gt : entropyRate p q < linearAttnLoss3D p q hp hq N θ_lim := by
    rw [hloss_eq]
    exact entropyRate_lt_marginalEntropy hp hq (by linarith)
  exact ⟨θ_lim, hmem_min, hlim_box, hlim, hhasGrad, hlocMin, hloss_gt, hloss_eq⟩

end ExponentialDecayAndConvergence

/-! ### Section 5: Origin linearization and small-variance Gaussian initialization -/

section GaussianInitialization

/-- Exact positivity and potential-derivative identity for the origin linearization rate
`(p + q - 1) * (piOne p q - piOne p q ^ 2)` in the high-switching regime `1 < p + q`. -/
theorem linearized_origin_rate_pos_of_highswitch {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) :
    0 < (p + q - 1) * (piOne p q - piOne p q ^ 2) ∧
      (p + q - 1) * (piOne p q - piOne p q ^ 2) = deriv (phi p q) 0 := by
  have hpq_ne : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hsum : piZero p q + piOne p q = 1 := piZero_add_piOne hpq_ne
  have hid : (p + q - 1) * (piOne p q - piOne p q ^ 2) = deriv (phi p q) 0 := by
    rw [deriv_phi_zero hp hq]
    linear_combination -(p + q - 1) * piOne p q * hsum
  refine ⟨?_, hid⟩
  rw [hid, deriv_phi_zero hp hq]
  exact mul_pos (mul_pos (piZero_pos hp hq) (piOne_pos hp hq)) (by linarith)

/-- Exact linearized derivative at `e = 0` of the 0th coordinate of
`gradient (linearAttnLoss3D p q hp hq N)` along `e ↦ !₂[e, 0, 0]` (`1 ≤ N`). -/
theorem hasDerivAt_gradient_linearAttnLoss3D_coord0_origin {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt
      (fun e : ℝ ↦ gradient (linearAttnLoss3D p q hp hq N) !₂[e, 0, 0] 0)
      (2 * (p + q - 1) * (piOne p q - piOne p q ^ 2)) 0 := by
  have hpq_ne : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hsum : piZero p q + piOne p q = 1 := piZero_add_piOne hpq_ne
  have hfn : (fun e : ℝ ↦ gradient (linearAttnLoss3D p q hp hq N) !₂[e, 0, 0] 0) =
      fun e : ℝ ↦ deriv (phi p q) (e ^ 2) * (2 * e) := by
    ext e
    rw [(hasGradientAt_linearAttnLoss3D_phi hp hq hN !₂[e, 0, 0]).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def, linearAttnEnergy_def]
    change deriv (phi p q) (e ^ 2 * (1 + 0 * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) *
        (2 * e * (1 + 2 * 0 * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) =
      deriv (phi p q) (e ^ 2) * (2 * e)
    simp
  rw [hfn]
  have hd_comp : HasDerivAt (fun e : ℝ ↦ deriv (phi p q) (e ^ 2)) 0 0 := by
    have hsq : HasDerivAt (fun e : ℝ ↦ e ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h2 := (hasDerivAt_deriv_phi hp hq ((0 : ℝ) ^ 2)).comp (0 : ℝ) hsq
    simpa only [Function.comp_def, sq, mul_zero] using h2
  have hlin : HasDerivAt (fun e : ℝ ↦ 2 * e) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  refine (hd_comp.mul hlin).congr_deriv ?_
  simp only [sq, mul_zero, zero_add, deriv_phi_zero hp hq]
  linear_combination 2 * (p + q - 1) * piOne p q * hsum

/-- Under small-variance isotropic Gaussian initialization `N(0, σ ^ 2 I_3)`, the probability of
landing in `initOriginCube3D` converges to `1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_initOriginCube3D :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian 3 σ initOriginCube3D) (𝓝[>] 0) (𝓝 1) :=
  tendsto_isotropicGaussian_of_mem_nhds_zero initOriginCube3D_mem_nhds_zero

/-- Small-variance Gaussian initialization theorem for 3D linear attention in the high-switching
regime `1 < p + q` (`p, q ∈ (0, 1)`, `1 ≤ N`): under `θ₀ ~ isotropicGaussian 3 σ` (`N(0, σ² I₃)`),
as `σ → 0⁺` the probability tends to `1` that there exists a global `[0, ∞)` `IsGradientFlow3D`
trajectory starting at `θ₀` (unique on `[0, ∞)`), and every such trajectory converges as `t → ∞`
to a suboptimal local minimum `θ_lim ∈ attnThetaLocalMinSet p q` of `linearAttnLoss3D`. -/
theorem lin_attn_initialization_highswitch {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto
      (fun σ : ℝ ↦ isotropicGaussian 3 σ
        {θ₀ : EuclideanSpace ℝ (Fin 3) |
          (∃ θ, IsGradientFlow3D p q hp hq N θ₀ θ ∧
            ∀ δ, IsGradientFlow3D p q hp hq N θ₀ δ → Set.EqOn δ θ (Set.Ici 0)) ∧
          ∀ θ, IsGradientFlow3D p q hp hq N θ₀ θ →
            ∃ θ_lim ∈ attnThetaLocalMinSet p q,
              Tendsto θ atTop (𝓝 θ_lim) ∧
              IsLocalMin (linearAttnLoss3D p q hp hq N) θ_lim ∧
              entropyRate p q < linearAttnLoss3D p q hp hq N θ_lim ∧
              linearAttnLoss3D p q hp hq N θ_lim = marginalEntropy p q})
      (𝓝[>] 0) (𝓝 1) := by
  have hsub : initOriginCube3D ⊆
      {θ₀ : EuclideanSpace ℝ (Fin 3) |
        (∃ θ, IsGradientFlow3D p q hp hq N θ₀ θ ∧
          ∀ δ, IsGradientFlow3D p q hp hq N θ₀ δ → Set.EqOn δ θ (Set.Ici 0)) ∧
        ∀ θ, IsGradientFlow3D p q hp hq N θ₀ θ →
          ∃ θ_lim ∈ attnThetaLocalMinSet p q,
            Tendsto θ atTop (𝓝 θ_lim) ∧
            IsLocalMin (linearAttnLoss3D p q hp hq N) θ_lim ∧
            entropyRate p q < linearAttnLoss3D p q hp hq N θ_lim ∧
            linearAttnLoss3D p q hp hq N θ_lim = marginalEntropy p q} := by
    intro θ₀ hθ₀
    obtain ⟨θ_ex, hθ_ex, _, huniq⟩ :=
      existsUnique_gradientFlow3D_of_mem_initOriginCube3D hp hq hpq hN hθ₀
    refine ⟨⟨θ_ex, hθ_ex, huniq⟩, fun θ hθ ↦ ?_⟩
    obtain ⟨θ_lim, hmem, _, hlim, _, hlocMin, hgt, heq⟩ :=
      converges_localMin_of_mem_initOriginCube3D hp hq hpq hN hθ₀ hθ
    exact ⟨θ_lim, hmem, hlim, hlocMin, hgt, heq⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_isotropicGaussian_initOriginCube3D tendsto_const_nhds
    (fun σ ↦ measure_mono hsub) (fun _ ↦ prob_le_one)

/-- Concrete non-vacuity witness at `p = 3 / 4`, `q = 3 / 4`, `N = 1`: verifies positivity of the
origin linearization rate, global existence/uniqueness and suboptimal local-minimum convergence
from the concrete off-plane initialization `!₂[1 / 8, 1 / 8, -1 / 8] ∈ initOriginCube3D`, and
high-probability convergence under `isotropicGaussian 3 σ` as `σ → 0⁺`. -/
theorem lin_attn_initialization_nonvacuity_witness :
    let hp : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let θ₀ : EuclideanSpace ℝ (Fin 3) := !₂[(1 / 8 : ℝ), 1 / 8, -1 / 8]
    0 < ((3 / 4 : ℝ) + 3 / 4 - 1) * (piOne (3 / 4) (3 / 4) - piOne (3 / 4) (3 / 4) ^ 2) ∧
      θ₀ ∈ initOriginCube3D ∧
      θ₀ ∉ eaPlane3D ∧
      (∃ θ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGradientFlow3D (3 / 4) (3 / 4) hp hp 1 θ₀ θ ∧
        (∀ δ, IsGradientFlow3D (3 / 4) (3 / 4) hp hp 1 θ₀ δ → Set.EqOn δ θ (Set.Ici 0)) ∧
        ∃ θ_lim ∈ attnThetaLocalMinSet (3 / 4) (3 / 4),
          θ_lim ∉ eaPlane3D ∧
          Tendsto θ atTop (𝓝 θ_lim) ∧
          IsLocalMin (linearAttnLoss3D (3 / 4) (3 / 4) hp hp 1) θ_lim ∧
          entropyRate (3 / 4) (3 / 4) < linearAttnLoss3D (3 / 4) (3 / 4) hp hp 1 θ_lim) ∧
      Tendsto
        (fun σ : ℝ ↦ isotropicGaussian 3 σ
          {x : EuclideanSpace ℝ (Fin 3) |
            (∃ θ, IsGradientFlow3D (3 / 4) (3 / 4) hp hp 1 x θ ∧
              ∀ δ, IsGradientFlow3D (3 / 4) (3 / 4) hp hp 1 x δ → Set.EqOn δ θ (Set.Ici 0)) ∧
            ∀ θ, IsGradientFlow3D (3 / 4) (3 / 4) hp hp 1 x θ →
              ∃ θ_lim ∈ attnThetaLocalMinSet (3 / 4) (3 / 4),
                Tendsto θ atTop (𝓝 θ_lim) ∧
                IsLocalMin (linearAttnLoss3D (3 / 4) (3 / 4) hp hp 1) θ_lim ∧
                entropyRate (3 / 4) (3 / 4) < linearAttnLoss3D (3 / 4) (3 / 4) hp hp 1 θ_lim ∧
                linearAttnLoss3D (3 / 4) (3 / 4) hp hp 1 θ_lim = marginalEntropy (3 / 4) (3 / 4)})
        (𝓝[>] 0) (𝓝 1) := by
  intro hp θ₀
  have hpq : (1 : ℝ) < 3 / 4 + 3 / 4 := by norm_num
  have hθ₀ : θ₀ ∈ initOriginCube3D := by
    rw [mem_initOriginCube3D_iff]
    change |(1 / 8 : ℝ)| < 1 / 4 ∧ |(1 / 8 : ℝ)| < 1 / 4 ∧ |(-1 / 8 : ℝ)| < 1 / 4
    norm_num
  have hnot_plane : θ₀ ∉ eaPlane3D := by
    rw [mem_eaPlane3D_iff]
    change (1 / 8 : ℝ) ≠ 0
    norm_num
  obtain ⟨θ, hθ, hbox, huniq⟩ :=
    existsUnique_gradientFlow3D_of_mem_initOriginCube3D hp hp hpq le_rfl hθ₀
  obtain ⟨θ_lim, hmem, _, hlim, _, hlocMin, hgt, _⟩ :=
    converges_localMin_of_mem_initOriginCube3D hp hp hpq le_rfl hθ₀ hθ
  have himg_sub : θ '' Set.Ici 0 ⊆ trappingBoxOrigin3D := by
    rintro _ ⟨t, ht, rfl⟩
    exact hbox t ht
  have hbdd : Bornology.IsBounded (θ '' Set.Ici 0) :=
    isCompact_trappingBoxOrigin3D.isBounded.subset himg_sub
  have hlim_not_plane : θ_lim ∉ eaPlane3D :=
    ((flowEnergy3D_lim_and_eaPlane3D_of_isBounded hp hp le_rfl hθ hbdd hlim).1 hnot_plane).1
  exact ⟨(linearized_origin_rate_pos_of_highswitch hp hp hpq).1, hθ₀, hnot_plane,
    ⟨θ, hθ, huniq, θ_lim, hmem, hlim_not_plane, hlim, hlocMin, hgt⟩,
    lin_attn_initialization_highswitch hp hp hpq le_rfl⟩

end GaussianInitialization

end Papers.arxiv_2406_03072

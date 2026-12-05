module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Changxiao Nigel Shen, Antoine Cerfon,
Sriramkrishnan Muralikrishnan, "A particle-in-Fourier method with semi-discrete energy
conservation for non-periodic boundary conditions", arXiv:2403.13911 (v3),
https://arxiv.org/abs/2403.13911. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

import PaperLib.Analysis.Fourier.RadialBessel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Vico–Greengard–Ferrando Truncated Green's Kernels and Free-Space PIF Support

This module formalizes the Vico–Greengard–Ferrando spatially truncated free-space Poisson kernels
in dimensions `d = 2` and `d = 3`, their exact physical-space agreement with the Euclidean and
planar Newtonian potentials on the unit hypercube `Ω = [-1/2, 1/2]^d`, their closed-form Lebesgue
Fourier transforms on the entire frequency space (including removable-singularity limits at the
origin), the gridless free-space particle-in-Fourier (FSPIF) mollified support geometry,
electrostatic force invariance, and Fourier convolution multipliers, and the alias-free evaluation
of the precomputed 2D grid convolution via doubly extended `(2 * Ng) × (2 * Ng)` zero-padding.

## Main declarations

* **Unit-interval cutoff and unit hypercube**:
  `Papers.arxiv_2403_13911.unitRect`, `Papers.arxiv_2403_13911.unitBox`,
  `Papers.arxiv_2403_13911.zero_mem_unitBox`,
  `Papers.arxiv_2403_13911.neg_mem_unitBox_iff`, `Papers.arxiv_2403_13911.isCompact_unitBox`,
  `Papers.arxiv_2403_13911.norm_sub_le_sqrt_of_mem_unitBox`,
  `Papers.arxiv_2403_13911.exists_mem_unitBox_norm_sub_eq_sqrt`.
* **Free-space and spatially truncated Green's kernels**:
  `Papers.arxiv_2403_13911.newtonianKernel_three_eq`, `Papers.arxiv_2403_13911.planarIsometry`,
  `Papers.arxiv_2403_13911.planarNewtonianKernel_planarIsometry`,
  `Papers.arxiv_2403_13911.vicoGreen3D`,
  `Papers.arxiv_2403_13911.vicoGreen2D`,
  `Papers.arxiv_2403_13911.setIntegral_vicoGreen3D_eq_newtonianKernel_convolution`,
  `Papers.arxiv_2403_13911.neg_laplacian_newtonianKernel_convolution_of_support_unitBox`,
  `Papers.arxiv_2403_13911.neg_laplacian_vicoGreen3D_potential_of_mem_unitBox`,
  `Papers.arxiv_2403_13911.setIntegral_vicoGreen2D_eq_planarNewtonianKernel_convolution`,
  `Papers.arxiv_2403_13911.neg_laplacian_planarNewtonianKernel_convolution`,
  `Papers.arxiv_2403_13911.neg_laplacian_vicoGreen2D_potential_of_mem_unitBox`.
* **Sign-convention analysis and smooth bump witnesses**:
  `Papers.arxiv_2403_13911.laplacian_neg_newtonianKernel_convolution`,
  `Papers.arxiv_2403_13911.laplacian_neg_planarNewtonianKernel_convolution`,
  `Papers.arxiv_2403_13911.vicoBump3D`, `Papers.arxiv_2403_13911.vicoBump2D`,
  `Papers.arxiv_2403_13911.laplacian_neg_newtonianKernel_convolution_vicoBump3D_ne`,
  `Papers.arxiv_2403_13911.laplacian_neg_planarNewtonianKernel_convolution_vicoBump2D_ne`.
* **Analytical Lebesgue Fourier transforms of `vicoGreen3D` and `vicoGreen2D`**:
  `Papers.arxiv_2403_13911.vicoFourier3D`, `Papers.arxiv_2403_13911.vicoFourier2D`,
  `Papers.arxiv_2403_13911.integrable_vicoGreen3D`,
  `Papers.arxiv_2403_13911.fourierIntegral_vicoGreen3D`,
  `Papers.arxiv_2403_13911.integrable_vicoGreen2D`,
  `Papers.arxiv_2403_13911.fourierIntegral_vicoGreen2D`,
  `Papers.arxiv_2403_13911.continuous_vicoFourier3D`,
  `Papers.arxiv_2403_13911.tendsto_vicoFourier3D_zero`,
  `Papers.arxiv_2403_13911.continuous_vicoFourier2D`,
  `Papers.arxiv_2403_13911.tendsto_vicoFourier2D_zero`.
* **Gridless FSPIF mollified support geometry, gradient invariance, and Fourier multipliers**:
  `Papers.arxiv_2403_13911.expandedUnitBox`,
  `Papers.arxiv_2403_13911.expandedUnitBox_subset_ball`,
  `Papers.arxiv_2403_13911.support_convolution_self_subset_ball`,
  `Papers.arxiv_2403_13911.support_sum_mollified_subset_expandedUnitBox`,
  `Papers.arxiv_2403_13911.integral_vicoGreen3D_mollified_eq_newtonianKernel`,
  `Papers.arxiv_2403_13911.fderiv_vicoGreen3D_mollified_eq_on_interior`,
  `Papers.arxiv_2403_13911.fderiv_vicoGreen3D_mollified_eq_of_mem_unitBox`,
  `Papers.arxiv_2403_13911.integral_vicoGreen2D_mollified_eq_planarNewtonianKernel`,
  `Papers.arxiv_2403_13911.fderiv_vicoGreen2D_mollified_eq_on_interior`,
  `Papers.arxiv_2403_13911.fderiv_vicoGreen2D_mollified_eq_of_mem_unitBox`,
  `Papers.arxiv_2403_13911.support_vicoGreen3D_conv_subset_ball`,
  `Papers.arxiv_2403_13911.support_vicoGreen3D_conv_conv_subset_ball`,
  `Papers.arxiv_2403_13911.fspif_vicoGreen3D_support_bounds`,
  `Papers.arxiv_2403_13911.support_vicoGreen2D_conv_subset_ball`,
  `Papers.arxiv_2403_13911.support_vicoGreen2D_conv_conv_subset_ball`,
  `Papers.arxiv_2403_13911.fspif_vicoGreen2D_support_bounds`,
  `Papers.arxiv_2403_13911.fourierIntegral_vicoGreen3D_conv`,
  `Papers.arxiv_2403_13911.fourierIntegral_vicoGreen3D_conv_conv`,
  `Papers.arxiv_2403_13911.fourierIntegral_vicoGreen2D_conv`,
  `Papers.arxiv_2403_13911.fourierIntegral_vicoGreen2D_conv_conv`.
* **Precomputation alias-free discrete 2D grid convolution**:
  `Papers.arxiv_2403_13911.precompAperiodicConv2D`, `Papers.arxiv_2403_13911.precompZeroPad2D`,
  `Papers.arxiv_2403_13911.precompWrapKernel2D`,
  `Papers.arxiv_2403_13911.precompCircularConv2D`,
  `Papers.arxiv_2403_13911.precompCircularConv2D_eq_aperiodicConv2D`.

## Source correspondence

* `arXiv:2403.13911v3`, §2.3 (`\label{sec:vico}`, Eq. (15), `\label{eq:green_convolution}` Eq. (16),
  Eqs. (17)–(20)): Poisson equation `Δφ = -ρ` (Eq. (15)), free-space convolution (Eq. (16)),
  truncated Green's kernels `vicoGreen3D` and `vicoGreen2D` (Eq. (17)), unit-interval cutoff
  `unitRect` (Eq. (18)) and computational box `unitBox` with diameter bound `√d`, physical-space
  truncated Poisson integral for `L > √d` (Eq. (19)), and analytical Fourier multipliers
  `vicoFourier3D` and `vicoFourier2D` (Eq. (20)).
* `arXiv:2403.13911v3`, §3.1 (`\label{eq:density_convol}` Eq. (21), `\label{eq:potential_convol}`
  Eq. (22), `\label{eq:acc}` Eq. (29), `\label{eq:phi}` Eq. (30), `\label{fig:domain}`, Eq. (31)):
  mollified particle convolutions `g^L * S` and `g^L * S * S` and their Fourier convolution
  multipliers `ĝ^L(k) Ŝ(k)` and `ĝ^L(k) Ŝ(k)^2` (`fourierIntegral_vicoGreen3D_conv`,
  `fourierIntegral_vicoGreen3D_conv_conv`, `fourierIntegral_vicoGreen2D_conv`,
  `fourierIntegral_vicoGreen2D_conv_conv`), expanded support `expandedUnitBox d (2 * R)`, domain
  inclusion criterion `expandedUnitBox d (2 * R) ⊆ Metric.ball x₀ L` (Eq. (31)) when
  `√d + 2 * R ≤ L`, exact invariance of the mollified potential `ψ` and its spatial gradient `∇ψ`
  (hence the mollified electric field `ℰ = -∇ψ` at particle locations), and support-radius bounds
  `L + R ≥ √d + 3 * R` and `L + 2 * R ≥ √d + 4 * R`.
* `arXiv:2403.13911v3`, §3.2 (`\label{sec:precomp}`, `\label{eq:mollified_convolution}` Eq. (32)):
  2D aperiodic grid convolution `precompAperiodicConv2D` with precomputed real-space kernel `T`,
  doubly extended `(2 * Ng) × (2 * Ng)` zero-padded source `precompZeroPad2D` and periodized kernel
  `precompWrapKernel2D`, circular convolution `precompCircularConv2D`, and exact alias-free
  agreement `precompCircularConv2D_eq_aperiodicConv2D` on the `Ng × Ng` physical grid.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution ENNReal Real RealInnerProductSpace ContDiff

namespace Papers.arxiv_2403_13911

/-! ### Part 1: Unit-Interval Cutoff `unitRect` and Unit Hypercube `unitBox` -/

/-- Characteristic function of the open unit interval `(-1 / 2, 1 / 2)` on `ℝ`:
`1` when `|x| < 1 / 2` and `0` otherwise. -/
def unitRect (x : ℝ) : ℝ := if |x| < 1 / 2 then 1 else 0

/-- Unfolds `unitRect` to its `if`-expression. -/
theorem unitRect_def (x : ℝ) : unitRect x = if |x| < 1 / 2 then 1 else 0 := by rfl

/-- Inside `(-1 / 2, 1 / 2)`, `unitRect` takes the value `1`. -/
theorem unitRect_of_abs_lt {x : ℝ} (hx : |x| < 1 / 2) : unitRect x = 1 := by
  rw [unitRect_def, ite_eq_left hx]

/-- Outside `(-1 / 2, 1 / 2)`, `unitRect` takes the value `0`. -/
theorem unitRect_of_le_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) : unitRect x = 0 := by
  rw [unitRect_def, ite_eq_right (not_lt.mpr hx)]

@[simp, grind =]
theorem unitRect_neg (x : ℝ) : unitRect (-x) = unitRect x := by simp [unitRect_def]

@[simp, grind =]
theorem unitRect_zero : unitRect 0 = 1 := by norm_num [unitRect_def]

private lemma unitRect_nonneg (x : ℝ) : 0 ≤ unitRect x := by
  rw [unitRect_def]; split_ifs <;> norm_num

/-- Rescaled cutoff evaluation: for `0 ≤ r < L`, `unitRect (r / (2 * L)) = 1`. -/
theorem unitRect_div_two_mul_of_lt {r L : ℝ} (hr : 0 ≤ r) (hrL : r < L) :
    unitRect (r / (2 * L)) = 1 := by
  have h2L : 0 < 2 * L := by linarith
  apply unitRect_of_abs_lt
  rw [abs_of_nonneg (div_nonneg hr h2L.le), div_lt_iff₀ h2L]; linarith

/-- Rescaled cutoff evaluation: for `0 < L ≤ r`, `unitRect (r / (2 * L)) = 0`. -/
theorem unitRect_div_two_mul_of_le {r L : ℝ} (hL : 0 < L) (hLr : L ≤ r) :
    unitRect (r / (2 * L)) = 0 := by
  have h2L : 0 < 2 * L := by positivity
  apply unitRect_of_le_abs
  rw [abs_of_nonneg (div_nonneg (hL.le.trans hLr) h2L.le), le_div_iff₀ h2L]; linarith

/-- The `d`-dimensional unit hypercube `[-1 / 2, 1 / 2]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 / 2) (1 / 2)}

/-- Unfolds `unitBox d` to its coordinatewise interval membership predicate. -/
theorem unitBox_def (d : ℕ) : unitBox d = {x | ∀ i, x i ∈ Set.Icc (-1 / 2) (1 / 2)} := by rfl

@[simp, grind =]
theorem mem_unitBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitBox d ↔ ∀ i, x i ∈ Set.Icc (-1 / 2) (1 / 2) := by rfl

/-- The origin belongs to `unitBox d` in every dimension `d`. -/
theorem zero_mem_unitBox (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitBox d := fun _ ↦ by
  simp only [PiLp.zero_apply, mem_Icc]; constructor <;> norm_num

/-- `unitBox d` is symmetric with respect to negation. -/
theorem neg_mem_unitBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    -x ∈ unitBox d ↔ x ∈ unitBox d := by
  simp only [mem_unitBox_iff, PiLp.neg_apply, mem_Icc]
  exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
    fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩

private lemma isClosed_unitBox (d : ℕ) : IsClosed (unitBox d) := by
  have heq : unitBox d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Icc (-1 / 2) (1 / 2) := by ext x; simp [mem_unitBox_iff]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `unitBox d` is a Borel measurable set. -/
theorem measurableSet_unitBox (d : ℕ) : MeasurableSet (unitBox d) :=
  (isClosed_unitBox d).measurableSet

private lemma unitBox_subset_closedBall (d : ℕ) :
    unitBox d ⊆ Metric.closedBall 0 (Real.sqrt d / 2) := by
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have hcoord : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs]
    have habs : |x i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩
    nlinarith [abs_nonneg (x i)]
  calc √(∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ √(∑ _i : Fin d, (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = Real.sqrt d / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring

/-- `unitBox d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitBox (d : ℕ) : IsCompact (unitBox d) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d / 2)).of_isClosed_subset
    (isClosed_unitBox d) (unitBox_subset_closedBall d)

/-- Any two points in `unitBox d` have Euclidean distance `‖x - y‖ ≤ √d`. -/
theorem norm_sub_le_sqrt_of_mem_unitBox {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitBox d) (hy : y ∈ unitBox d) : ‖x - y‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq
    (by simp))
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  have habs : |x i - y i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
  nlinarith [abs_nonneg (x i - y i)]

/-- Opposite corners of `unitBox d` attain the maximal Euclidean distance `√d`. -/
theorem exists_mem_unitBox_norm_sub_eq_sqrt (d : ℕ) :
    ∃ x y : EuclideanSpace ℝ (Fin d),
      x ∈ unitBox d ∧ y ∈ unitBox d ∧ ‖x - y‖ = Real.sqrt d := by
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (-1 / 2 : ℝ))
  refine ⟨x, y, fun _ ↦ ⟨by norm_num [x], by norm_num [x]⟩,
    fun _ ↦ ⟨by norm_num [y], by norm_num [y]⟩, ?_⟩
  rw [EuclideanSpace.norm_eq,
    show (∑ i : Fin d, ‖(x - y) i‖ ^ 2) = (d : ℝ) by simp [x, y]; norm_num]

/-! ### Part 2: Free-Space and Truncated Green's Kernels, Poisson Agreement, and Sign Witness -/

/-- In dimension `3`, `TauCeti.newtonianKernel 3 r` agrees with `1 / (4 * π * ‖r‖)` for every `r`
(including `r = 0`, where both sides evaluate to `0`). -/
theorem newtonianKernel_three_eq (r : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.newtonianKernel 3 r = 1 / (4 * Real.pi * ‖r‖) := by
  rw [TauCeti.newtonianKernel_three, one_div]

/-- Canonical `ℝ`-linear isometric equivalence `(x₀, x₁) ↦ x₀ + x₁ i` between
`EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
def planarIsometry : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Unfolds `planarIsometry` to `Complex.orthonormalBasisOneI.repr.symm`. -/
theorem planarIsometry_def : planarIsometry = Complex.orthonormalBasisOneI.repr.symm := by rfl

@[simp, grind =]
theorem planarIsometry_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarIsometry x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem planarIsometry_symm_apply_zero (z : ℂ) : planarIsometry.symm z 0 = z.re := by rfl

@[simp, grind =]
theorem planarIsometry_symm_apply_one (z : ℂ) : planarIsometry.symm z 1 = z.im := by rfl

/-- `TauCeti.planarNewtonianKernel` composed with `planarIsometry` reproduces the 2D logarithmic
Green's kernel `-1 / (2 * π) * log ‖r‖` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarNewtonianKernel_planarIsometry (r : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.planarNewtonianKernel (planarIsometry r) = -1 / (2 * Real.pi) * Real.log ‖r‖ := by
  rw [TauCeti.planarNewtonianKernel_def, planarIsometry.norm_map]; ring

/-- Spatially truncated 3D free-space Poisson Green's kernel
`g^L(r) = (1 / (4π ‖r‖)) * unitRect(‖r‖ / (2L))` on `EuclideanSpace ℝ (Fin 3)`. -/
def vicoGreen3D (L : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (4 * Real.pi * ‖r‖)) * unitRect (‖r‖ / (2 * L))

/-- Unfolds `vicoGreen3D` to its defining product formula. -/
theorem vicoGreen3D_def (L : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vicoGreen3D L r = (1 / (4 * Real.pi * ‖r‖)) * unitRect (‖r‖ / (2 * L)) := by rfl

@[simp, grind =]
theorem vicoGreen3D_zero (L : ℝ) : vicoGreen3D L 0 = 0 := by simp [vicoGreen3D_def]

@[simp, grind =]
theorem vicoGreen3D_neg (L : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vicoGreen3D L (-r) = vicoGreen3D L r := by simp [vicoGreen3D_def]

/-- `vicoGreen3D L` is everywhere nonnegative. -/
theorem vicoGreen3D_nonneg (L : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : 0 ≤ vicoGreen3D L r := by
  rw [vicoGreen3D_def]; exact mul_nonneg (by positivity) (unitRect_nonneg _)

/-- Inside `Metric.ball 0 L`, `vicoGreen3D L` agrees pointwise with `TauCeti.newtonianKernel 3`. -/
theorem vicoGreen3D_eq_newtonianKernel_of_norm_lt {L : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : ‖r‖ < L) : vicoGreen3D L r = TauCeti.newtonianKernel 3 r := by
  rw [vicoGreen3D_def, unitRect_div_two_mul_of_lt (norm_nonneg r) hr, mul_one,
    newtonianKernel_three_eq]

/-- Outside `Metric.ball 0 L` (`0 < L`), `vicoGreen3D L` vanishes identically. -/
theorem vicoGreen3D_eq_zero_of_le_norm {L : ℝ} (hL : 0 < L) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : L ≤ ‖r‖) : vicoGreen3D L r = 0 := by
  rw [vicoGreen3D_def, unitRect_div_two_mul_of_le hL hr, mul_zero]

private lemma vicoGreen3D_eq_indicator {L : ℝ} (hL : 0 < L) :
    vicoGreen3D L = (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) L).indicator
      (TauCeti.newtonianKernel 3) := by
  ext r; by_cases hr : ‖r‖ < L
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr hr), vicoGreen3D_eq_newtonianKernel_of_norm_lt hr]
  · rw [indicator_of_notMem (by simpa [mem_ball_zero_iff] using hr),
      vicoGreen3D_eq_zero_of_le_norm hL (not_lt.mp hr)]

/-- For `0 < L`, the support of `vicoGreen3D L` is contained in `Metric.ball 0 L`. -/
theorem support_vicoGreen3D_subset_ball {L : ℝ} (hL : 0 < L) :
    Function.support (vicoGreen3D L) ⊆ Metric.ball 0 L := fun _ hr ↦ by
  by_contra hnot
  exact hr (vicoGreen3D_eq_zero_of_le_norm hL (not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)))

private lemma integrable_vicoGreen3D_real {L : ℝ} (hL : 0 < L) :
    Integrable (vicoGreen3D L) volume := by
  rw [vicoGreen3D_eq_indicator hL]
  exact (((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
    (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall).integrable_indicator
    measurableSet_ball

/-- Spatially truncated 2D free-space Poisson Green's kernel
`g^L(r) = (-1 / (2π) * log ‖r‖) * unitRect(‖r‖ / (2L))` on `EuclideanSpace ℝ (Fin 2)`. -/
def vicoGreen2D (L : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-1 / (2 * Real.pi) * Real.log ‖r‖) * unitRect (‖r‖ / (2 * L))

/-- Unfolds `vicoGreen2D` to its defining product formula. -/
theorem vicoGreen2D_def (L : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    vicoGreen2D L r = (-1 / (2 * Real.pi) * Real.log ‖r‖) * unitRect (‖r‖ / (2 * L)) := by rfl

@[simp, grind =]
theorem vicoGreen2D_zero (L : ℝ) : vicoGreen2D L 0 = 0 := by simp [vicoGreen2D_def]

@[simp, grind =]
theorem vicoGreen2D_neg (L : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    vicoGreen2D L (-r) = vicoGreen2D L r := by simp [vicoGreen2D_def]

/-- Inside `Metric.ball 0 L`, `vicoGreen2D L` agrees pointwise with
`TauCeti.planarNewtonianKernel ∘ planarIsometry`. -/
theorem vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt {L : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hr : ‖r‖ < L) : vicoGreen2D L r = TauCeti.planarNewtonianKernel (planarIsometry r) := by
  rw [vicoGreen2D_def, unitRect_div_two_mul_of_lt (norm_nonneg r) hr, mul_one,
    planarNewtonianKernel_planarIsometry]

/-- Outside `Metric.ball 0 L` (`0 < L`), `vicoGreen2D L` vanishes identically. -/
theorem vicoGreen2D_eq_zero_of_le_norm {L : ℝ} (hL : 0 < L) {r : EuclideanSpace ℝ (Fin 2)}
    (hr : L ≤ ‖r‖) : vicoGreen2D L r = 0 := by
  rw [vicoGreen2D_def, unitRect_div_two_mul_of_le hL hr, mul_zero]

private lemma vicoGreen2D_eq_indicator {L : ℝ} (hL : 0 < L) :
    vicoGreen2D L = (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L).indicator
      (fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) := by
  ext r; by_cases hr : ‖r‖ < L
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr hr),
      vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt hr]
  · rw [indicator_of_notMem (by simpa [mem_ball_zero_iff] using hr),
      vicoGreen2D_eq_zero_of_le_norm hL (not_lt.mp hr)]

/-- For `0 < L`, the support of `vicoGreen2D L` is contained in `Metric.ball 0 L`. -/
theorem support_vicoGreen2D_subset_ball {L : ℝ} (hL : 0 < L) :
    Function.support (vicoGreen2D L) ⊆ Metric.ball 0 L := fun _ hr ↦ by
  by_contra hnot
  exact hr (vicoGreen2D_eq_zero_of_le_norm hL (not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)))

private lemma locallyIntegrable_planarKernel_finTwo :
    LocallyIntegrable (fun r : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.planarNewtonianKernel (planarIsometry r)) volume := by
  have heq : (fun r : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.planarNewtonianKernel (planarIsometry r)) =
      fun r : EuclideanSpace ℝ (Fin 2) ↦ (-1 / (2 * Real.pi)) • Real.log ‖r‖ := by
    ext r; simpa [smul_eq_mul] using planarNewtonianKernel_planarIsometry r
  rw [heq]; exact TauCeti.locallyIntegrable_log_norm.smul (-1 / (2 * Real.pi))

private lemma integrable_vicoGreen2D_real {L : ℝ} (hL : 0 < L) :
    Integrable (vicoGreen2D L) volume := by
  rw [vicoGreen2D_eq_indicator hL]
  exact ((locallyIntegrable_planarKernel_finTwo.integrableOn_isCompact
    (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall).integrable_indicator
    measurableSet_ball

private lemma setIntegral_unitBox_eventuallyEq_convolution {d : ℕ} {L : ℝ} (hL : Real.sqrt d < L)
    {K_L K_free ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ {r}, ‖r‖ < L → K_L r = K_free r) (hsupp : Function.support ρ ⊆ unitBox d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitBox d) :
    (fun z ↦ ∫ y in unitBox d, K_L (z - y) * ρ y) =ᶠ[𝓝 x] (K_free ⋆ ρ) := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hL)] with z hz
  rw [← integral_indicator (measurableSet_unitBox d), convolution_lsmul_swap]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ unitBox d
  · have hdist : ‖z - y‖ < L := by
      have hzx : ‖z - x‖ < L - Real.sqrt d := mem_ball_iff_norm.mp hz
      have hxy : ‖x - y‖ ≤ Real.sqrt d := norm_sub_le_sqrt_of_mem_unitBox hx hy
      calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
        _ < L := by linarith
    rw [indicator_of_mem hy, smul_eq_mul, hK hdist]
  · simp [indicator_of_notMem hy, Function.notMem_support.mp fun hm ↦ hy (hsupp hm)]

/-- **3D physical-space Vico–Greengard–Ferrando agreement**: when `√3 < L`, `ρ` is supported in
`unitBox 3`, and `x ∈ unitBox 3`, integrating `vicoGreen3D L (x - y) * ρ y` over `unitBox 3`
equals the global free-space Newtonian potential `(TauCeti.newtonianKernel 3 ⋆ ρ) x`. -/
theorem setIntegral_vicoGreen3D_eq_newtonianKernel_convolution {L : ℝ} (hL : Real.sqrt 3 < L)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsupp : Function.support ρ ⊆ unitBox 3)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitBox 3) :
    ∫ y in unitBox 3, vicoGreen3D L (x - y) * ρ y = (TauCeti.newtonianKernel 3 ⋆ ρ) x :=
  (setIntegral_unitBox_eventuallyEq_convolution hL
    (fun hr ↦ vicoGreen3D_eq_newtonianKernel_of_norm_lt hr) hsupp hx).self_of_nhds

/-- For `C²` sources supported in `unitBox 3`, `TauCeti.newtonianKernel 3 ⋆ ρ` solves
`-Δ(G₃ ⋆ ρ) = ρ` on `ℝ³`, and its restriction to `unitBox 3` is given by an integrable integral
against `vicoGreen3D L` whenever `√3 < L`. -/
theorem neg_laplacian_newtonianKernel_convolution_of_support_unitBox {L : ℝ}
    (hL : Real.sqrt 3 < L) {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hsupp : Function.support ρ ⊆ unitBox 3) :
    (-Δ (TauCeti.newtonianKernel 3 ⋆ ρ) = ρ) ∧
      ∀ x ∈ unitBox 3, IntegrableOn (fun y ↦ vicoGreen3D L (x - y) * ρ y) (unitBox 3) volume ∧
        ∫ y in unitBox 3, vicoGreen3D L (x - y) * ρ y = (TauCeti.newtonianKernel 3 ⋆ ρ) x := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_unitBox 3) hsupp
  have hL_pos : 0 < L := (Real.sqrt_pos.mpr (by norm_num)).trans hL
  refine ⟨by rw [TauCeti.laplacian_newtonianKernel_convolution (by norm_num) (by norm_num) hρ hc,
      neg_neg],
    fun x hx ↦ ⟨?_, setIntegral_vicoGreen3D_eq_newtonianKernel_convolution hL hsupp hx⟩⟩
  have hconv : Integrable (fun y ↦ vicoGreen3D L (x - y) * ρ y) volume := by
    simpa only [lsmul_apply, smul_eq_mul] using (hc.convolutionExists_right (lsmul ℝ ℝ)
      (integrable_vicoGreen3D_real hL_pos).locallyIntegrable hρ.continuous x).integrable_swap
  exact hconv.integrableOn

/-- When `√3 < L` and `ρ` is `C²` with support in `unitBox 3`, the truncated potential
`x ↦ ∫ y in unitBox 3, vicoGreen3D L (x - y) * ρ y` satisfies `-Δ φ_L x = ρ x` at every
`x ∈ unitBox 3` (including boundary points). -/
theorem neg_laplacian_vicoGreen3D_potential_of_mem_unitBox {L : ℝ} (hL : Real.sqrt 3 < L)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hsupp : Function.support ρ ⊆ unitBox 3) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ unitBox 3) :
    -Δ (fun z ↦ ∫ y in unitBox 3, vicoGreen3D L (z - y) * ρ y) x = ρ x := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_unitBox 3) hsupp
  have hev := setIntegral_unitBox_eventuallyEq_convolution hL
    (fun hr ↦ vicoGreen3D_eq_newtonianKernel_of_norm_lt hr) hsupp hx
  rw [(laplacian_congr_nhds hev).self_of_nhds,
    TauCeti.laplacian_newtonianKernel_convolution (by norm_num) (by norm_num) hρ hc,
    Pi.neg_apply, neg_neg]

private lemma planarKernel_finTwo_conv_eq (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆ ρ) z =
      (TauCeti.planarNewtonianKernel ⋆ (ρ ∘ planarIsometry.symm)) (planarIsometry z) := by
  rw [convolution_lsmul_swap, convolution_lsmul_swap,
    ← planarIsometry.measurePreserving.integral_comp
      planarIsometry.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]; rw [planarIsometry.symm_apply_apply, ← map_sub]

/-- **2D physical-space Vico–Greengard–Ferrando agreement**: when `√2 < L`, `ρ` is supported in
`unitBox 2`, and `x ∈ unitBox 2`, integrating `vicoGreen2D L (x - y) * ρ y` over `unitBox 2`
equals `(TauCeti.planarNewtonianKernel ⋆ (ρ ∘ planarIsometry.symm)) (planarIsometry x)`. -/
theorem setIntegral_vicoGreen2D_eq_planarNewtonianKernel_convolution {L : ℝ}
    (hL : Real.sqrt 2 < L) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : Function.support ρ ⊆ unitBox 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitBox 2) :
    ∫ y in unitBox 2, vicoGreen2D L (x - y) * ρ y =
      (TauCeti.planarNewtonianKernel ⋆ (ρ ∘ planarIsometry.symm)) (planarIsometry x) := by
  rw [← planarKernel_finTwo_conv_eq]
  exact (setIntegral_unitBox_eventuallyEq_convolution hL
    (fun hr ↦ vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt hr) hsupp hx).self_of_nhds

/-- For `C²` planar sources `ρℂ : ℂ → ℝ` with compact support, `TauCeti.planarNewtonianKernel ⋆ ρℂ`
solves `-Δ(G₂ ⋆ ρℂ) = ρℂ` on `ℂ`. -/
theorem neg_laplacian_planarNewtonianKernel_convolution {ρℂ : ℂ → ℝ}
    (hρ : ContDiff ℝ 2 ρℂ) (hc : HasCompactSupport ρℂ) :
    -Δ (TauCeti.planarNewtonianKernel ⋆ ρℂ) = ρℂ := by
  rw [TauCeti.laplacian_planarNewtonianKernel_convolution hρ hc, neg_neg]

/-- When `√2 < L` and `ρ` is `C²` with support in `unitBox 2`, the 2D truncated potential
`x ↦ ∫ y in unitBox 2, vicoGreen2D L (x - y) * ρ y` satisfies `-Δ φ_L x = ρ x` at every point
`x ∈ unitBox 2` (including boundary points). -/
theorem neg_laplacian_vicoGreen2D_potential_of_mem_unitBox {L : ℝ} (hL : Real.sqrt 2 < L)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hsupp : Function.support ρ ⊆ unitBox 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitBox 2) :
    -Δ (fun z ↦ ∫ y in unitBox 2, vicoGreen2D L (z - y) * ρ y) x = ρ x := by
  let ρℂ : ℂ → ℝ := ρ ∘ planarIsometry.symm
  have hρℂ : ContDiff ℝ 2 ρℂ := hρ.comp planarIsometry.symm.contDiff
  have hcℂ : HasCompactSupport ρℂ :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_unitBox 2) hsupp).comp_homeomorph
      planarIsometry.symm.toHomeomorph
  have hev : (fun z ↦ ∫ y in unitBox 2, vicoGreen2D L (z - y) * ρ y) =ᶠ[𝓝 x]
      ((TauCeti.planarNewtonianKernel ⋆ ρℂ) ∘ planarIsometry) :=
    (setIntegral_unitBox_eventuallyEq_convolution hL
      (fun hr ↦ vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt hr) hsupp hx).trans
      (Eventually.of_forall (planarKernel_finTwo_conv_eq ρ))
  rw [(laplacian_congr_nhds hev).self_of_nhds,
    TauCeti.laplacian_comp_linearIsometryEquiv_right planarIsometry
      (TauCeti.planarNewtonianKernel ⋆ ρℂ),
    Function.comp_apply, TauCeti.laplacian_planarNewtonianKernel_convolution hρℂ hcℂ,
    Pi.neg_apply, neg_neg]
  dsimp only [ρℂ, Function.comp_apply]; rw [planarIsometry.symm_apply_apply]

/-- **3D sign-convention identity**: for any `C²` compactly supported source `ρ` on `ℝ³`,
`φ_neg = -(TauCeti.newtonianKernel 3 ⋆ ρ)` satisfies `Δ φ_neg = +ρ` rather than `-ρ`. -/
theorem laplacian_neg_newtonianKernel_convolution {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ) :
    Δ (-(TauCeti.newtonianKernel 3 ⋆ ρ)) = ρ := by
  rw [laplacian_neg,
    TauCeti.laplacian_newtonianKernel_convolution (by norm_num) (by norm_num) hρ hc,
    neg_neg]

/-- **2D sign-convention identity**: for any `C²` compactly supported source `ρℂ` on `ℂ`,
`φ_neg = -(TauCeti.planarNewtonianKernel ⋆ ρℂ)` satisfies `Δ φ_neg = +ρℂ` rather than `-ρℂ`. -/
theorem laplacian_neg_planarNewtonianKernel_convolution {ρℂ : ℂ → ℝ}
    (hρ : ContDiff ℝ 2 ρℂ) (hc : HasCompactSupport ρℂ) :
    Δ (-(TauCeti.planarNewtonianKernel ⋆ ρℂ)) = ρℂ := by
  rw [laplacian_neg, TauCeti.laplacian_planarNewtonianKernel_convolution hρ hc, neg_neg]

private def radialBump (E : Type*) [Zero E] : ContDiffBump (0 : E) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth radial bump source `ρ₀ : EuclideanSpace ℝ (Fin 3) → ℝ` (`rIn = 1/8`, `rOut = 1/4`)
supported strictly inside `unitBox 3` with `ρ₀ 0 = 1`. -/
def vicoBump3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ := radialBump (EuclideanSpace ℝ (Fin 3)) x

/-- Concrete 3D witness for the Poisson sign convention: `vicoBump3D` is `C^∞` with
`tsupport vicoBump3D ⊆ unitBox 3` and `0 < vicoBump3D 0`, so
`Δ (-(TauCeti.newtonianKernel 3 ⋆ vicoBump3D)) 0 ≠ -vicoBump3D 0`. -/
theorem laplacian_neg_newtonianKernel_convolution_vicoBump3D_ne :
    ContDiff ℝ ∞ vicoBump3D ∧ tsupport vicoBump3D ⊆ unitBox 3 ∧ 0 < vicoBump3D 0 ∧
      Δ (-(TauCeti.newtonianKernel 3 ⋆ vicoBump3D)) 0 ≠ -vicoBump3D 0 := by
  have hcd : ContDiff ℝ ∞ vicoBump3D := (radialBump (EuclideanSpace ℝ (Fin 3))).contDiff
  have hts : tsupport vicoBump3D ⊆ unitBox 3 := by
    have heq : tsupport vicoBump3D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) :=
      (radialBump (EuclideanSpace ℝ (Fin 3))).tsupport_eq
    rw [heq]; intro x hx i
    have hxi : |x i| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx)
    exact ⟨by linarith [(abs_le.mp hxi).1], by linarith [(abs_le.mp hxi).2]⟩
  have hpos : 0 < vicoBump3D 0 := by
    have h1 : vicoBump3D 0 = 1 := (radialBump (EuclideanSpace ℝ (Fin 3))).one_of_mem_closedBall
      (mem_closedBall_self (by
        rw [show (radialBump (EuclideanSpace ℝ (Fin 3))).rIn = 1 / 8 from rfl]; norm_num))
    linarith
  refine ⟨hcd, hts, hpos, ?_⟩
  have hlap := congrFun (laplacian_neg_newtonianKernel_convolution
    (hcd.of_le (by norm_num)) (radialBump (EuclideanSpace ℝ (Fin 3))).hasCompactSupport) 0
  rw [hlap]; linarith

/-- Smooth radial bump source `ρ₀ : ℂ → ℝ` (`rIn = 1/8`, `rOut = 1/4`) compactly supported inside
`planarIsometry '' unitBox 2` with `ρ₀ 0 = 1`. -/
def vicoBump2D (z : ℂ) : ℝ := radialBump ℂ z

/-- Concrete 2D witness on `ℂ` for the Poisson sign convention: `vicoBump2D` is `C^∞` with compact
support inside `planarIsometry '' unitBox 2` and `0 < vicoBump2D 0`, so
`Δ (-(TauCeti.planarNewtonianKernel ⋆ vicoBump2D)) 0 ≠ -vicoBump2D 0`. -/
theorem laplacian_neg_planarNewtonianKernel_convolution_vicoBump2D_ne :
    ContDiff ℝ ∞ vicoBump2D ∧ tsupport (vicoBump2D ∘ planarIsometry) ⊆ unitBox 2 ∧
      0 < vicoBump2D 0 ∧ Δ (-(TauCeti.planarNewtonianKernel ⋆ vicoBump2D)) 0 ≠ -vicoBump2D 0 := by
  have hcd : ContDiff ℝ ∞ vicoBump2D := (radialBump ℂ).contDiff
  have hts : tsupport (vicoBump2D ∘ planarIsometry) ⊆ unitBox 2 := by
    intro x hx i
    have hx_mem : planarIsometry x ∈ tsupport vicoBump2D := by
      by_contra hnot
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      exact notMem_tsupport_iff_eventuallyEq.mpr
        ((planarIsometry.continuous.tendsto x).eventually hnot) hx
    have heq : tsupport vicoBump2D = Metric.closedBall (0 : ℂ) (1 / 4) :=
      (radialBump ℂ).tsupport_eq
    rw [heq, mem_closedBall_zero_iff, planarIsometry.norm_map] at hx_mem
    have hxi : |x i| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x i).trans hx_mem
    exact ⟨by linarith [(abs_le.mp hxi).1], by linarith [(abs_le.mp hxi).2]⟩
  have hpos : 0 < vicoBump2D 0 := by
    have h1 : vicoBump2D 0 = 1 := (radialBump ℂ).one_of_mem_closedBall
      (mem_closedBall_self (by rw [show (radialBump ℂ).rIn = 1 / 8 from rfl]; norm_num))
    linarith
  refine ⟨hcd, hts, hpos, ?_⟩
  have hlap := congrFun (laplacian_neg_planarNewtonianKernel_convolution
    (hcd.of_le (by norm_num)) (radialBump ℂ).hasCompactSupport) 0
  rw [hlap]; linarith

/-! ### Part 3: Analytical Fourier Transforms of `vicoGreen3D` and `vicoGreen2D` -/

/-- Analytical Fourier multiplier `ĝ^L(k)` of `vicoGreen3D L`:
`L^2 / 2` at `k = 0` and `2 * (sin(L * ‖k‖ / 2) / ‖k‖)^2` for `k ≠ 0`. -/
def vicoFourier3D (L : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if k = 0 then L ^ 2 / 2 else 2 * (Real.sin (L * ‖k‖ / 2) / ‖k‖) ^ 2

/-- Unfolds `vicoFourier3D` to its defining conditional expression. -/
theorem vicoFourier3D_def (L : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    vicoFourier3D L k = if k = 0 then L ^ 2 / 2 else 2 * (Real.sin (L * ‖k‖ / 2) / ‖k‖) ^ 2 := by
  rfl

@[simp, grind =]
theorem vicoFourier3D_zero (L : ℝ) : vicoFourier3D L 0 = L ^ 2 / 2 := by
  rw [vicoFourier3D_def, ite_eq_left rfl]

/-- Nonzero-frequency formula for `vicoFourier3D L`. -/
theorem vicoFourier3D_of_ne_zero (L : ℝ) {k : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) :
    vicoFourier3D L k = 2 * (Real.sin (L * ‖k‖ / 2) / ‖k‖) ^ 2 := by
  rw [vicoFourier3D_def, ite_eq_right hk]

@[simp, grind =]
theorem vicoFourier3D_neg (L : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    vicoFourier3D L (-k) = vicoFourier3D L k := by simp [vicoFourier3D_def]

/-- `vicoFourier3D L` is everywhere nonnegative on frequency space. -/
theorem vicoFourier3D_nonneg (L : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : 0 ≤ vicoFourier3D L k := by
  rw [vicoFourier3D_def]; split_ifs <;> positivity

/-- Analytical Fourier multiplier `ĝ^L(k)` of `vicoGreen2D L`:
`L^2 / 4 * (1 - 2 * log L)` at `k = 0` and
`(1 - J_0(L * ‖k‖)) / ‖k‖^2 - L * log L * J_1(L * ‖k‖) / ‖k‖` for `k ≠ 0`. -/
def vicoFourier2D (L : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then L ^ 2 / 4 * (1 - 2 * Real.log L)
  else (1 - Real.besselJ 0 (L * ‖k‖)) / ‖k‖ ^ 2 -
    L * Real.log L * Real.besselJ 1 (L * ‖k‖) / ‖k‖

/-- Unfolds `vicoFourier2D` to its defining conditional expression. -/
theorem vicoFourier2D_def (L : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    vicoFourier2D L k =
      if k = 0 then L ^ 2 / 4 * (1 - 2 * Real.log L)
      else (1 - Real.besselJ 0 (L * ‖k‖)) / ‖k‖ ^ 2 -
        L * Real.log L * Real.besselJ 1 (L * ‖k‖) / ‖k‖ := by rfl

@[simp, grind =]
theorem vicoFourier2D_zero (L : ℝ) : vicoFourier2D L 0 = L ^ 2 / 4 * (1 - 2 * Real.log L) := by
  rw [vicoFourier2D_def, ite_eq_left rfl]

/-- Nonzero-frequency formula for `vicoFourier2D L`. -/
theorem vicoFourier2D_of_ne_zero (L : ℝ) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    vicoFourier2D L k = (1 - Real.besselJ 0 (L * ‖k‖)) / ‖k‖ ^ 2 -
      L * Real.log L * Real.besselJ 1 (L * ‖k‖) / ‖k‖ := by
  rw [vicoFourier2D_def, ite_eq_right hk]

@[simp, grind =]
theorem vicoFourier2D_neg (L : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    vicoFourier2D L (-k) = vicoFourier2D L k := by simp [vicoFourier2D_def]

/-- Complex Lebesgue integrability of `vicoGreen3D L` on `ℝ³` for `0 < L`. -/
theorem integrable_vicoGreen3D {L : ℝ} (hL : 0 < L) :
    Integrable (fun r ↦ (vicoGreen3D L r : ℂ)) volume :=
  (integrable_vicoGreen3D_real hL).ofReal

private lemma integral_vicoGreen3D_eq {L : ℝ} (hL : 0 < L) :
    ∫ r : EuclideanSpace ℝ (Fin 3), vicoGreen3D L r = L ^ 2 / 2 := by
  have hint_ball : IntegrableOn (TauCeti.newtonianKernel 3)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) L) volume :=
    ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
      (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall
  have hsphere : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ =
      4 * Real.pi := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real_def,
      EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  rw [vicoGreen3D_eq_indicator hL, integral_indicator measurableSet_ball,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hcongr : ∫ s in Ioo 0 L, s ^ (3 - 1) •
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          TauCeti.newtonianKernel 3 (s • (θ : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere =
      ∫ s in Ioo 0 L, s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hθ_eq : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        TauCeti.newtonianKernel 3 (s • (θ : EuclideanSpace ℝ (Fin 3))) =
          (4 * Real.pi * s)⁻¹ := fun θ ↦ by
      rw [TauCeti.newtonianKernel_three, norm_smul, Real.norm_of_nonneg hs.1.le,
        norm_eq_of_mem_sphere θ, mul_one]
    simp_rw [hθ_eq, integral_const, hsphere, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hs.1.ne']
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le, integral_id]
  ring

/-- **Exact 3D Fourier transform of `vicoGreen3D L`**: for `0 < L` and every wavevector
`k : EuclideanSpace ℝ (Fin 3)`, the Lebesgue Fourier integral of `vicoGreen3D L` evaluates to
`vicoFourier3D L k`. -/
theorem fourierIntegral_vicoGreen3D {L : ℝ} (hL : 0 < L) (k : EuclideanSpace ℝ (Fin 3)) :
    ∫ r : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (vicoGreen3D L r : ℂ) =
      (vicoFourier3D L k : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      vicoFourier3D_zero]
    have hofReal : ∫ r : EuclideanSpace ℝ (Fin 3), (vicoGreen3D L r : ℂ) =
        ((∫ r : EuclideanSpace ℝ (Fin 3), vicoGreen3D L r : ℝ) : ℂ) := integral_ofReal
    rw [hofReal, integral_vicoGreen3D_eq hL]
  · have hs : 0 < ‖k‖ := norm_pos_iff.mpr hk
    let g : ℝ → ℂ := fun t ↦ (((1 / (4 * Real.pi * t)) * unitRect (t / (2 * L)) : ℝ) : ℂ)
    have hg_int : Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ g ‖r‖) volume := by
      simpa only [g, vicoGreen3D_def] using integrable_vicoGreen3D hL
    have hint_eq : (∫ r : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (vicoGreen3D L r : ℂ)) =
        ∫ r : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * g ‖r‖ := by
      simp only [g, vicoGreen3D_def]
    rw [hint_eq, MeasureTheory.fourierPhys_radial_finThree hg_int hk, vicoFourier3D_of_ne_zero L hk]
    have hrestrict : ∫ t in Ioi (0 : ℝ), g t * (Real.sin (t * ‖k‖) : ℂ) * (t : ℂ) =
        ∫ t in Ioo (0 : ℝ) L, ((Real.sin (t * ‖k‖) / (4 * Real.pi) : ℝ) : ℂ) := by
      have hind : ∀ t ∈ Ioi (0 : ℝ), g t * (Real.sin (t * ‖k‖) : ℂ) * (t : ℂ) =
          (Iio L).indicator (fun u ↦ ((Real.sin (u * ‖k‖) / (4 * Real.pi) : ℝ) : ℂ)) t := by
        intro t ht; have ht0 : 0 < t := ht
        by_cases htL : t < L
        · rw [indicator_of_mem (mem_Iio.mpr htL)]; dsimp only [g]
          rw [unitRect_div_two_mul_of_lt ht0.le htL, mul_one]
          push_cast; field_simp [Real.pi_ne_zero, ht0.ne']
        · rw [indicator_of_notMem htL]; dsimp only [g]
          rw [unitRect_div_two_mul_of_le hL (not_lt.mp htL), mul_zero, Complex.ofReal_zero,
            zero_mul, zero_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Iio,
        Ioi_inter_Iio]
    rw [hrestrict, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hftc : ∫ t in (0 : ℝ)..L, Real.sin (t * ‖k‖) / (4 * Real.pi) =
        (-Real.cos (L * ‖k‖) / (4 * Real.pi * ‖k‖)) -
          (-Real.cos (0 * ‖k‖) / (4 * Real.pi * ‖k‖)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -Real.cos (t * ‖k‖) / (4 * Real.pi * ‖k‖))
        (fun t _ ↦ ?_) ((by fun_prop : Continuous fun t : ℝ ↦
          Real.sin (t * ‖k‖) / (4 * Real.pi)).intervalIntegrable 0 L)
      refine ((((hasDerivAt_id' t).mul_const ‖k‖).cos.neg).div_const
        (4 * Real.pi * ‖k‖)).congr_deriv ?_
      field_simp [Real.pi_ne_zero, hs.ne']
    rw [hftc, zero_mul, Real.cos_zero]
    have htrig : 1 - Real.cos (L * ‖k‖) = 2 * Real.sin (L * ‖k‖ / 2) ^ 2 := by
      conv_lhs => rw [show L * ‖k‖ = 2 * (L * ‖k‖ / 2) by ring, Real.cos_two_mul]
      linear_combination -2 * Real.sin_sq_add_cos_sq (L * ‖k‖ / 2)
    have hsub : -Real.cos (L * ‖k‖) / (4 * Real.pi * ‖k‖) - -1 / (4 * Real.pi * ‖k‖) =
        (1 - Real.cos (L * ‖k‖)) / (4 * Real.pi * ‖k‖) := by ring
    rw [hsub, htrig]; field_simp [Real.pi_ne_zero, hs.ne']

/-- Complex Lebesgue integrability of `vicoGreen2D L` on `ℝ²` for `0 < L`. -/
theorem integrable_vicoGreen2D {L : ℝ} (hL : 0 < L) :
    Integrable (fun r ↦ (vicoGreen2D L r : ℂ)) volume :=
  (integrable_vicoGreen2D_real hL).ofReal

private lemma integral_Ioo_neg_mul_log {L : ℝ} (hL : 0 < L) :
    ∫ t in Ioo (0 : ℝ) L, (-t * Real.log t) = L ^ 2 / 4 * (1 - 2 * Real.log L) := by
  let F₀ : ℝ → ℝ := fun t ↦ t ^ 2 / 4 - t / 2 * (t * Real.log t)
  have hF₀_cont : Continuous F₀ :=
    ((continuous_pow 2).div_const 4).sub ((continuous_id.div_const 2).mul Real.continuous_mul_log)
  have hf_cont : Continuous (fun t : ℝ ↦ -(t * Real.log t)) := Real.continuous_mul_log.neg
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) L, HasDerivAt F₀ (-(t * Real.log t)) t := fun t ht ↦
    ((((hasDerivAt_pow 2 t).div_const 4).sub (((hasDerivAt_id' t).div_const 2).mul
      (Real.hasDerivAt_mul_log ht.1.ne'))).congr_deriv (by ring))
  have hcongr : ∫ t in Ioo (0 : ℝ) L, (-t * Real.log t) = ∫ t in (0 : ℝ)..L, -(t * Real.log t) := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ neg_mul t (Real.log t)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
    hF₀_cont.continuousOn hderiv (hf_cont.intervalIntegrable 0 L)]
  dsimp only [F₀]; ring

private lemma integral_vicoGreen2D_eq {L : ℝ} (hL : 0 < L) :
    ∫ r : EuclideanSpace ℝ (Fin 2), vicoGreen2D L r = L ^ 2 / 4 * (1 - 2 * Real.log L) := by
  have hint_ball : IntegrableOn
      (fun r : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.planarNewtonianKernel (planarIsometry r))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L) volume :=
    (locallyIntegrable_planarKernel_finTwo.integrableOn_isCompact
      (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall
  have hsphere : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ =
      2 * Real.pi := by
    rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num [Real.Gamma_one]
  rw [vicoGreen2D_eq_indicator hL, integral_indicator measurableSet_ball,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hcongr : ∫ t in Ioo 0 L, t ^ (2 - 1) •
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          TauCeti.planarNewtonianKernel (planarIsometry (t • (θ : EuclideanSpace ℝ (Fin 2))))
          ∂volume.toSphere = ∫ t in Ioo 0 L, (-t * Real.log t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hθ_eq : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        TauCeti.planarNewtonianKernel (planarIsometry (t • (θ : EuclideanSpace ℝ (Fin 2)))) =
          -1 / (2 * Real.pi) * Real.log t := fun θ ↦ by
      rw [planarNewtonianKernel_planarIsometry, norm_smul, Real.norm_of_nonneg ht.1.le,
        norm_eq_of_mem_sphere θ, mul_one]
    simp_rw [hθ_eq, integral_const, hsphere, smul_eq_mul]
    field_simp [Real.pi_ne_zero]; ring
  rw [hcongr, integral_Ioo_neg_mul_log hL]

private lemma integral_Ioo_neg_mul_log_mul_besselJ_zero {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    ∫ t in Ioo (0 : ℝ) L, (-t * Real.log t * Real.besselJ 0 (t * s)) =
      (1 - Real.besselJ 0 (L * s)) / s ^ 2 - L * Real.log L * Real.besselJ 1 (L * s) / s := by
  let F : ℝ → ℝ := fun t ↦
    -(t * Real.log t) * Real.besselJ 1 (t * s) / s - Real.besselJ 0 (t * s) / s ^ 2
  have hJ0_c : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hJ1_c : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
  have hJ0_cont := hJ0_c.comp (continuous_id'.mul (continuous_const (y := s)))
  have hJ1_cont := hJ1_c.comp (continuous_id'.mul (continuous_const (y := s)))
  have hF_cont : Continuous F :=
    ((Real.continuous_mul_log.neg.mul hJ1_cont).div_const s).sub (hJ0_cont.div_const (s ^ 2))
  have hf_cont : Continuous (fun t : ℝ ↦ -(t * Real.log t) * Real.besselJ 0 (t * s)) :=
    Real.continuous_mul_log.neg.mul hJ0_cont
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) L,
      HasDerivAt F (-(t * Real.log t) * Real.besselJ 0 (t * s)) t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    let G : ℝ → ℝ := fun u ↦
      -(Real.log u * ((u * s) * Real.besselJ 1 (u * s))) / s ^ 2 - Real.besselJ 0 (u * s) / s ^ 2
    have hev : G =ᶠ[𝓝 t] F := by
      filter_upwards [eventually_gt_nhds ht0] with u _; dsimp only [G, F]; field_simp [hs.ne']
    have hlin : HasDerivAt (fun u : ℝ ↦ u * s) s t :=
      ((hasDerivAt_id' t).mul_const s).congr_deriv (one_mul s)
    have hd_uJ1 := HasDerivAt.comp t (Real.hasDerivAt_mul_besselJ_one (t * s)) hlin
    have hd_prod := (Real.hasDerivAt_log ht0.ne').mul hd_uJ1
    have hd_J0 := HasDerivAt.comp t (Real.hasDerivAt_besselJ_zero (t * s)) hlin
    have hd_G : HasDerivAt G (-(t * Real.log t) * Real.besselJ 0 (t * s)) t := by
      change HasDerivAt
        (fun u : ℝ ↦ -(Real.log u * (((fun y : ℝ ↦ y * Real.besselJ 1 y) ∘ fun u : ℝ ↦ u * s) u)) /
            s ^ 2 - (Real.besselJ 0 ∘ fun u : ℝ ↦ u * s) u / s ^ 2)
        (-(t * Real.log t) * Real.besselJ 0 (t * s)) t
      refine ((hd_prod.neg.div_const (s ^ 2)).sub (hd_J0.div_const (s ^ 2))).congr_deriv ?_
      dsimp only [Function.comp_apply]; field_simp [ht0.ne', hs.ne']; ring
    exact hd_G.congr_of_eventuallyEq hev.symm
  have hcongr : ∫ t in Ioo (0 : ℝ) L, (-t * Real.log t * Real.besselJ 0 (t * s)) =
      ∫ t in (0 : ℝ)..L, -(t * Real.log t) * Real.besselJ 0 (t * s) := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
      congrArg (· * Real.besselJ 0 (t * s)) (neg_mul t (Real.log t))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
    hF_cont.continuousOn hderiv (hf_cont.intervalIntegrable 0 L)]
  dsimp only [F]
  simp only [zero_mul, neg_zero, zero_div, Real.besselJ_zero_zero, zero_sub]; ring

/-- **Exact 2D Fourier transform of `vicoGreen2D L`**: for `0 < L` and every wavevector
`k : EuclideanSpace ℝ (Fin 2)`, the Lebesgue Fourier integral of `vicoGreen2D L` evaluates to
`vicoFourier2D L k`. -/
theorem fourierIntegral_vicoGreen2D {L : ℝ} (hL : 0 < L) (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ r : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (vicoGreen2D L r : ℂ) =
      (vicoFourier2D L k : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      vicoFourier2D_zero]
    have hofReal : ∫ r : EuclideanSpace ℝ (Fin 2), (vicoGreen2D L r : ℂ) =
        ((∫ r : EuclideanSpace ℝ (Fin 2), vicoGreen2D L r : ℝ) : ℂ) := integral_ofReal
    rw [hofReal, integral_vicoGreen2D_eq hL]
  · have hs : 0 < ‖k‖ := norm_pos_iff.mpr hk
    let g : ℝ → ℂ := fun t ↦ (((-1 / (2 * Real.pi) * Real.log t) * unitRect (t / (2 * L)) : ℝ) : ℂ)
    have hg_int : Integrable (fun r : EuclideanSpace ℝ (Fin 2) ↦ g ‖r‖) volume := by
      simpa only [g, vicoGreen2D_def] using integrable_vicoGreen2D hL
    have hint_eq : (∫ r : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (vicoGreen2D L r : ℂ)) =
        ∫ r : EuclideanSpace ℝ (Fin 2), Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * g ‖r‖ := by
      simp only [g, vicoGreen2D_def]
    rw [hint_eq, MeasureTheory.fourierPhys_radial (n := 2) le_rfl hg_int hk,
      vicoFourier2D_of_ne_zero L hk]
    have hpref : (2 * Real.pi) ^ ((2 : ℝ) / 2) * ‖k‖ ^ (-(((2 : ℝ) - 2) / 2)) = 2 * Real.pi := by
      norm_num
    simp only [Nat.cast_ofNat]
    rw [hpref, ← integral_const_mul]
    have hrestrict : ∫ t in Ioi (0 : ℝ), ((2 * Real.pi : ℝ) : ℂ) *
          (g t * (Real.besselJ ((2 - 2) / 2) (t * ‖k‖) : ℂ) * ((t ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
        ∫ t in Ioo (0 : ℝ) L, ((-t * Real.log t * Real.besselJ 0 (t * ‖k‖) : ℝ) : ℂ) := by
      have hind : ∀ t ∈ Ioi (0 : ℝ), ((2 * Real.pi : ℝ) : ℂ) *
          (g t * (Real.besselJ ((2 - 2) / 2) (t * ‖k‖) : ℂ) * ((t ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
          (Iio L).indicator
            (fun u ↦ ((-u * Real.log u * Real.besselJ 0 (u * ‖k‖) : ℝ) : ℂ)) t := by
        intro t ht; have ht0 : 0 < t := ht
        rw [show ((2 : ℝ) - 2) / 2 = 0 by norm_num, show t ^ ((2 : ℝ) / 2) = t by norm_num]
        by_cases htL : t < L
        · rw [indicator_of_mem (mem_Iio.mpr htL)]; dsimp only [g]
          rw [unitRect_div_two_mul_of_lt ht0.le htL, mul_one]
          push_cast; field_simp [Real.pi_ne_zero]
        · rw [indicator_of_notMem htL]; dsimp only [g]
          rw [unitRect_div_two_mul_of_le hL (not_lt.mp htL), mul_zero, Complex.ofReal_zero,
            zero_mul, zero_mul, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Iio,
        Ioi_inter_Iio]
    have hofReal : ∫ t in Ioo (0 : ℝ) L, ((-t * Real.log t * Real.besselJ 0 (t * ‖k‖) : ℝ) : ℂ) =
        ((∫ t in Ioo (0 : ℝ) L, (-t * Real.log t * Real.besselJ 0 (t * ‖k‖)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hrestrict, hofReal, integral_Ioo_neg_mul_log_mul_besselJ_zero hL hs, mul_comm L ‖k‖]

private lemma continuous_re_fourierPhys {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) :
    Continuous (fun k : EuclideanSpace ℝ (Fin d) ↦
      (∫ r : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (f r : ℂ)).re) := by
  refine Complex.continuous_re.comp (MeasureTheory.continuous_of_dominated
    (bound := fun r ↦ ‖f r‖)
    (fun k ↦ ((by fun_prop : Continuous fun r : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ))).aestronglyMeasurable).mul
      hf.ofReal.aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun r ↦ ?_) hf.norm
    (Eventually.of_forall fun r ↦ by fun_prop))
  rw [norm_mul, show -Complex.I * (⟪r, k⟫_ℝ : ℂ) = ((-⟪r, k⟫_ℝ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- For `0 < L`, `vicoFourier3D L` is continuous on all of `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_vicoFourier3D {L : ℝ} (hL : 0 < L) : Continuous (vicoFourier3D L) := by
  have heq : vicoFourier3D L = fun k ↦ (∫ r : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (vicoGreen3D L r : ℂ)).re := by
    ext k; rw [fourierIntegral_vicoGreen3D hL k, Complex.ofReal_re]
  rw [heq]; exact continuous_re_fourierPhys (integrable_vicoGreen3D_real hL)

/-- Removable-singularity continuity of `vicoFourier3D L` at `k = 0` for `0 < L`. -/
theorem tendsto_vicoFourier3D_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (vicoFourier3D L) (𝓝 0) (𝓝 (vicoFourier3D L 0)) :=
  (continuous_vicoFourier3D hL).tendsto 0

/-- For `0 < L`, `vicoFourier2D L` is continuous on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_vicoFourier2D {L : ℝ} (hL : 0 < L) : Continuous (vicoFourier2D L) := by
  have heq : vicoFourier2D L = fun k ↦ (∫ r : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (vicoGreen2D L r : ℂ)).re := by
    ext k; rw [fourierIntegral_vicoGreen2D hL k, Complex.ofReal_re]
  rw [heq]; exact continuous_re_fourierPhys (integrable_vicoGreen2D_real hL)

/-- Removable-singularity continuity of `vicoFourier2D L` at `k = 0` for `0 < L`. -/
theorem tendsto_vicoFourier2D_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (vicoFourier2D L) (𝓝 0) (𝓝 (vicoFourier2D L 0)) :=
  (continuous_vicoFourier2D hL).tendsto 0

/-! ### Part 4: Gridless FSPIF Support Geometry, Force Invariance, and Fourier Multipliers -/

/-- The `r`-expanded unit hypercube `Ω_r = ⋃ x ∈ unitBox d, Metric.ball x r` in
`EuclideanSpace ℝ (Fin d)`. -/
def expandedUnitBox (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x ∈ unitBox d, Metric.ball x r

/-- Unfolds `expandedUnitBox d r` to its indexed union of open balls. -/
theorem expandedUnitBox_def (d : ℕ) (r : ℝ) :
    expandedUnitBox d r = ⋃ x ∈ unitBox d, Metric.ball x r := by rfl

@[simp, grind =]
theorem mem_expandedUnitBox_iff {d : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ expandedUnitBox d r ↔ ∃ x ∈ unitBox d, y ∈ Metric.ball x r := by
  rw [expandedUnitBox_def, Set.mem_iUnion₂]; simp only [exists_prop]

/-- **FSPIF domain inclusion criterion**: if `√d + 2 * R ≤ L`, then for every target location
`x₀ ∈ unitBox d`, `expandedUnitBox d (2 * R) ⊆ Metric.ball x₀ L`. -/
theorem expandedUnitBox_subset_ball {d : ℕ} {R L : ℝ} (hL : Real.sqrt d + 2 * R ≤ L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitBox d) :
    expandedUnitBox d (2 * R) ⊆ Metric.ball x₀ L := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_expandedUnitBox_iff.mp hy
  rw [mem_ball] at hyx ⊢
  have hxx₀ : dist x x₀ ≤ Real.sqrt d := by
    rw [dist_eq_norm]; exact norm_sub_le_sqrt_of_mem_unitBox hx hx₀
  exact (dist_triangle y x x₀).trans_lt ((add_lt_add_of_lt_of_le hyx hxx₀).trans_le (by linarith))

private lemma support_convolution_subset_ball_add {d : ℕ} {r₁ r₂ : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Function.support f ⊆ Metric.ball 0 r₁) (hg : Function.support g ⊆ Metric.ball 0 r₂) :
    Function.support (f ⋆ g) ⊆ Metric.ball 0 (r₁ + r₂) := by
  refine (support_convolution_subset (lsmul ℝ ℝ)).trans ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  rw [mem_ball_zero_iff]
  exact (norm_add_le u v).trans_lt
    (add_lt_add (mem_ball_zero_iff.mp (hf hu)) (mem_ball_zero_iff.mp (hg hv)))

/-- Self-convolution `S ⋆ S` of a shape function supported in `Metric.ball 0 R` has support
contained in `Metric.ball 0 (2 * R)`. -/
theorem support_convolution_self_subset_ball {d : ℕ} {R : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (S ⋆ S) ⊆ Metric.ball 0 (2 * R) := by
  simpa [two_mul] using support_convolution_subset_ball_add hS hS

/-- For particle positions `X : Fin Np → EuclideanSpace ℝ (Fin d)` inside `unitBox d` and `S`
supported in `Metric.ball 0 R`, `y ↦ ∑ j, q * (S ⋆ S) (y - X j)` has support contained in
`expandedUnitBox d (2 * R)`. -/
theorem support_sum_mollified_subset_expandedUnitBox {d Np : ℕ} {R : ℝ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin d)} (hX : ∀ j, X j ∈ unitBox d) :
    Function.support (fun y ↦ ∑ j, q * (S ⋆ S) (y - X j)) ⊆ expandedUnitBox d (2 * R) := by
  intro y hy
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.mp hy)
  have hball := support_convolution_self_subset_ball hS
    (Function.mem_support.mpr (right_ne_zero_of_mul hj))
  exact mem_expandedUnitBox_iff.mpr ⟨X j, hX j, by rwa [mem_ball_iff_norm, ← mem_ball_zero_iff]⟩

private lemma contDiff_and_compactSupport_mollifiedSum {d Np : ℕ} {R : ℝ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS_reg : ContDiff ℝ 1 S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun y ↦ ∑ j, q * (S ⋆ S) (y - X j)) ∧
      HasCompactSupport (fun y ↦ ∑ j, q * (S ⋆ S) (y - X j)) := by
  have hcS := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    (hS_supp.trans Metric.ball_subset_closedBall)
  have hSS_reg : ContDiff ℝ 1 (S ⋆ S) :=
    hcS.contDiff_convolution_right (lsmul ℝ ℝ) hS_reg.continuous.locallyIntegrable hS_reg
  refine ⟨ContDiff.sum fun j _ ↦ contDiff_const.mul
    (hSS_reg.comp (contDiff_id.sub contDiff_const)),
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun j : Fin Np ↦ isCompact_closedBall (X j) (2 * R)) fun y hy ↦ ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.mp hy)
  have hball := support_convolution_self_subset_ball hS_supp
    (Function.mem_support.mpr (right_ne_zero_of_mul hj))
  exact Set.mem_iUnion.mpr ⟨j, Metric.ball_subset_closedBall
    (by rwa [mem_ball_iff_norm, ← mem_ball_zero_iff])⟩

private lemma integral_mollified_eq_of_eq_on_ball {d Np : ℕ} {R L : ℝ} (q : ℝ)
    (hL : Real.sqrt d + 2 * R ≤ L) {K_L K_free S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hKL_loc : LocallyIntegrable K_L volume) (hKf_loc : LocallyIntegrable K_free volume)
    (hK_eq : ∀ {r}, ‖r‖ < L → K_L r = K_free r)
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin d)} (hX : ∀ j, X j ∈ unitBox d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitBox d) :
    Integrable (fun y ↦ K_L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j))) volume ∧
      Integrable (fun y ↦ K_free (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j))) volume ∧
      ∫ y, K_L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j)) =
        ∫ y, K_free (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j)) := by
  obtain ⟨hm_reg, hm_cs⟩ := contDiff_and_compactSupport_mollifiedSum q hS_reg hS_supp X
  have hintL : Integrable (fun y ↦ K_L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j))) volume := by
    simpa only [lsmul_apply, smul_eq_mul] using
      (hm_cs.convolutionExists_right (lsmul ℝ ℝ) hKL_loc hm_reg.continuous x₀).integrable_swap
  have hintF : Integrable (fun y ↦ K_free (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j))) volume := by
    simpa only [lsmul_apply, smul_eq_mul] using
      (hm_cs.convolutionExists_right (lsmul ℝ ℝ) hKf_loc hm_reg.continuous x₀).integrable_swap
  refine ⟨hintL, hintF, integral_congr_ae (Eventually.of_forall fun y ↦ ?_)⟩
  dsimp only
  by_cases hy : y ∈ expandedUnitBox d (2 * R)
  · have hdist : ‖x₀ - y‖ < L := by
      rw [← dist_eq_norm, dist_comm, ← mem_ball]; exact expandedUnitBox_subset_ball hL hx₀ hy
    rw [hK_eq hdist]
  · rw [Function.notMem_support.mp fun hm ↦
      hy (support_sum_mollified_subset_expandedUnitBox q hS_supp hX hm), mul_zero, mul_zero]

private lemma fderiv_mollified_eq_of_eventually_lt {d Np : ℕ} {R L : ℝ} (q : ℝ)
    {K_L K_free S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hKL_loc : LocallyIntegrable K_L volume) (hKf_loc : LocallyIntegrable K_free volume)
    (hK_eq : ∀ {r}, ‖r‖ < L → K_L r = K_free r)
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin d)} (hX : ∀ j, X j ∈ unitBox d)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hnhd : ∀ᶠ z in 𝓝 x₀, ∀ y ∈ expandedUnitBox d (2 * R), ‖z - y‖ < L) :
    DifferentiableAt ℝ (fun z ↦ ∫ y, K_L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y, K_free (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      fderiv ℝ (fun z ↦ ∫ y, K_L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ =
        fderiv ℝ (fun z ↦ ∫ y, K_free (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ := by
  obtain ⟨hm_reg, hm_cs⟩ := contDiff_and_compactSupport_mollifiedSum q hS_reg hS_supp X
  have hdiff : ∀ {K : EuclideanSpace ℝ (Fin d) → ℝ}, LocallyIntegrable K volume →
      DifferentiableAt ℝ (fun z ↦ ∫ y, K (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ := by
    intro K hK
    have hconv : (fun z ↦ ∫ y, K (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) =
        K ⋆ fun y ↦ ∑ j, q * (S ⋆ S) (y - X j) := by
      ext z; simp only [convolution_lsmul_swap, smul_eq_mul]
    rw [hconv]
    exact (hm_cs.contDiff_convolution_right (lsmul ℝ ℝ) hK hm_reg).differentiable one_ne_zero x₀
  have hev : (fun z ↦ ∫ y, K_L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) =ᶠ[𝓝 x₀]
      fun z ↦ ∫ y, K_free (z - y) * (∑ j, q * (S ⋆ S) (y - X j)) := by
    filter_upwards [hnhd] with z hz
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ expandedUnitBox d (2 * R)
    · rw [hK_eq (hz y hy)]
    · rw [Function.notMem_support.mp fun hm ↦
        hy (support_sum_mollified_subset_expandedUnitBox q hS_supp hX hm), mul_zero, mul_zero]
  exact ⟨hdiff hKL_loc, hdiff hKf_loc, hev.fderiv_eq⟩

private lemma eventually_lt_of_mem_interior {d : ℕ} {R L : ℝ} (hL : Real.sqrt d + 2 * R ≤ L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior (unitBox d)) :
    ∀ᶠ z in 𝓝 x₀, ∀ y ∈ expandedUnitBox d (2 * R), ‖z - y‖ < L := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hx₀] with z hz y hy
  rw [← dist_eq_norm, dist_comm, ← mem_ball]
  exact expandedUnitBox_subset_ball hL hz hy

private lemma eventually_lt_of_strict_padding {d : ℕ} {R L : ℝ} (hL : Real.sqrt d + 2 * R < L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitBox d) :
    ∀ᶠ z in 𝓝 x₀, ∀ y ∈ expandedUnitBox d (2 * R), ‖z - y‖ < L := by
  filter_upwards [ball_mem_nhds x₀ (sub_pos.mpr hL)] with z hz y hy
  obtain ⟨x, hx, hyx⟩ := mem_expandedUnitBox_iff.mp hy
  have hzx₀ : dist z x₀ < L - (Real.sqrt d + 2 * R) := mem_ball.mp hz
  have hx₀x : dist x₀ x ≤ Real.sqrt d := by
    rw [dist_eq_norm]; exact norm_sub_le_sqrt_of_mem_unitBox hx₀ hx
  have hxy : dist x y < 2 * R := by rwa [dist_comm, ← mem_ball]
  rw [← dist_eq_norm]
  exact (dist_triangle4 z x₀ x y).trans_lt (by linarith)

/-- **Exact 3D FSPIF mollified potential invariance**: for `0 < R`, `√3 + 2 * R ≤ L`, `C¹` shape
function `S` supported in `Metric.ball 0 R`, and particle positions `X j ∈ unitBox 3`, both
mollified potential integrands are integrable and agree in integral on `unitBox 3`. -/
theorem integral_vicoGreen3D_mollified_eq_newtonianKernel {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 3 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 3)} (hX : ∀ j, X j ∈ unitBox 3)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ unitBox 3) :
    Integrable (fun y ↦ vicoGreen3D L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j))) volume ∧
      Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x₀ - y) *
        (∑ j, q * (S ⋆ S) (y - X j))) volume ∧
      ∫ y, vicoGreen3D L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j)) =
        ∫ y, TauCeti.newtonianKernel 3 (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j)) :=
  integral_mollified_eq_of_eq_on_ball q hL
    (integrable_vicoGreen3D_real (by linarith [Real.sqrt_nonneg 3])).locallyIntegrable
    (TauCeti.locallyIntegrable_newtonianKernel 3)
    (fun hr ↦ vicoGreen3D_eq_newtonianKernel_of_norm_lt hr) hS_reg hS_supp hX hx₀

/-- **3D FSPIF mollified gradient invariance on `interior (unitBox 3)`**: under `0 < R` and
`√3 + 2 * R ≤ L`, the truncated and free-space mollified potentials are differentiable and have
identical Fréchet derivatives (`fderiv ℝ`) at every `x₀ ∈ interior (unitBox 3)`. -/
theorem fderiv_vicoGreen3D_mollified_eq_on_interior {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 3 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 3)} (hX : ∀ j, X j ∈ unitBox 3)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ interior (unitBox 3)) :
    DifferentiableAt ℝ (fun z ↦ ∫ y, vicoGreen3D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y, TauCeti.newtonianKernel 3 (z - y) *
        (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      fderiv ℝ (fun z ↦ ∫ y, vicoGreen3D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ =
        fderiv ℝ (fun z ↦ ∫ y, TauCeti.newtonianKernel 3 (z - y) *
          (∑ j, q * (S ⋆ S) (y - X j))) x₀ :=
  fderiv_mollified_eq_of_eventually_lt q
    (integrable_vicoGreen3D_real (by linarith [Real.sqrt_nonneg 3])).locallyIntegrable
    (TauCeti.locallyIntegrable_newtonianKernel 3)
    (fun hr ↦ vicoGreen3D_eq_newtonianKernel_of_norm_lt hr) hS_reg hS_supp hX
    (eventually_lt_of_mem_interior hL hx₀)

/-- **3D FSPIF mollified gradient invariance on all of `unitBox 3` (including boundary points)**:
under `0 < R` and strict padding `√3 + 2 * R < L`, the truncated and free-space mollified
potentials are differentiable and have identical Fréchet derivatives (`fderiv ℝ`) at every
`x₀ ∈ unitBox 3`. -/
theorem fderiv_vicoGreen3D_mollified_eq_of_mem_unitBox {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 3 + 2 * R < L) {S : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 3)} (hX : ∀ j, X j ∈ unitBox 3)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ unitBox 3) :
    DifferentiableAt ℝ (fun z ↦ ∫ y, vicoGreen3D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y, TauCeti.newtonianKernel 3 (z - y) *
        (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      fderiv ℝ (fun z ↦ ∫ y, vicoGreen3D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ =
        fderiv ℝ (fun z ↦ ∫ y, TauCeti.newtonianKernel 3 (z - y) *
          (∑ j, q * (S ⋆ S) (y - X j))) x₀ :=
  fderiv_mollified_eq_of_eventually_lt q
    (integrable_vicoGreen3D_real (by linarith [Real.sqrt_nonneg 3])).locallyIntegrable
    (TauCeti.locallyIntegrable_newtonianKernel 3)
    (fun hr ↦ vicoGreen3D_eq_newtonianKernel_of_norm_lt hr) hS_reg hS_supp hX
    (eventually_lt_of_strict_padding hL hx₀)

/-- **Exact 2D FSPIF mollified potential invariance**: for `0 < R`, `√2 + 2 * R ≤ L`, `C¹` shape
function `S` supported in `Metric.ball 0 R`, and particle positions `X j ∈ unitBox 2`, both
mollified potential integrands are integrable and agree in integral on `unitBox 2`. -/
theorem integral_vicoGreen2D_mollified_eq_planarNewtonianKernel {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 2 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ∈ unitBox 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ unitBox 2) :
    Integrable (fun y ↦ vicoGreen2D L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j))) volume ∧
      Integrable (fun y ↦ TauCeti.planarNewtonianKernel (planarIsometry (x₀ - y)) *
        (∑ j, q * (S ⋆ S) (y - X j))) volume ∧
      ∫ y, vicoGreen2D L (x₀ - y) * (∑ j, q * (S ⋆ S) (y - X j)) =
        ∫ y, TauCeti.planarNewtonianKernel (planarIsometry (x₀ - y)) *
          (∑ j, q * (S ⋆ S) (y - X j)) :=
  integral_mollified_eq_of_eq_on_ball q hL
    (integrable_vicoGreen2D_real (by linarith [Real.sqrt_nonneg 2])).locallyIntegrable
    locallyIntegrable_planarKernel_finTwo
    (fun hr ↦ vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt hr) hS_reg hS_supp hX hx₀

/-- **2D FSPIF mollified gradient invariance on `interior (unitBox 2)`**: under `0 < R` and
`√2 + 2 * R ≤ L`, the truncated and free-space 2D mollified potentials are differentiable and have
identical Fréchet derivatives (`fderiv ℝ`) at every `x₀ ∈ interior (unitBox 2)`. -/
theorem fderiv_vicoGreen2D_mollified_eq_on_interior {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 2 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ∈ unitBox 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ interior (unitBox 2)) :
    DifferentiableAt ℝ (fun z ↦ ∫ y, vicoGreen2D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y, TauCeti.planarNewtonianKernel (planarIsometry (z - y)) *
        (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      fderiv ℝ (fun z ↦ ∫ y, vicoGreen2D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ =
        fderiv ℝ (fun z ↦ ∫ y, TauCeti.planarNewtonianKernel (planarIsometry (z - y)) *
          (∑ j, q * (S ⋆ S) (y - X j))) x₀ :=
  fderiv_mollified_eq_of_eventually_lt q
    (integrable_vicoGreen2D_real (by linarith [Real.sqrt_nonneg 2])).locallyIntegrable
    locallyIntegrable_planarKernel_finTwo
    (fun hr ↦ vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt hr) hS_reg hS_supp hX
    (eventually_lt_of_mem_interior hL hx₀)

/-- **2D FSPIF mollified gradient invariance on all of `unitBox 2` (including boundary points)**:
under `0 < R` and strict padding `√2 + 2 * R < L`, the truncated and free-space 2D mollified
potentials are differentiable and have identical Fréchet derivatives (`fderiv ℝ`) at every
`x₀ ∈ unitBox 2`. -/
theorem fderiv_vicoGreen2D_mollified_eq_of_mem_unitBox {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 2 + 2 * R < L) {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ∈ unitBox 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ unitBox 2) :
    DifferentiableAt ℝ (fun z ↦ ∫ y, vicoGreen2D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y, TauCeti.planarNewtonianKernel (planarIsometry (z - y)) *
        (∑ j, q * (S ⋆ S) (y - X j))) x₀ ∧
      fderiv ℝ (fun z ↦ ∫ y, vicoGreen2D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) x₀ =
        fderiv ℝ (fun z ↦ ∫ y, TauCeti.planarNewtonianKernel (planarIsometry (z - y)) *
          (∑ j, q * (S ⋆ S) (y - X j))) x₀ :=
  fderiv_mollified_eq_of_eventually_lt q
    (integrable_vicoGreen2D_real (by linarith [Real.sqrt_nonneg 2])).locallyIntegrable
    locallyIntegrable_planarKernel_finTwo
    (fun hr ↦ vicoGreen2D_eq_planarNewtonianKernel_of_norm_lt hr) hS_reg hS_supp hX
    (eventually_lt_of_strict_padding hL hx₀)

/-- For `0 < L` and `S` supported in `Metric.ball 0 R`, `vicoGreen3D L ⋆ S` has support inside
`Metric.ball 0 (L + R)`. -/
theorem support_vicoGreen3D_conv_subset_ball {L R : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (vicoGreen3D L ⋆ S) ⊆ Metric.ball 0 (L + R) :=
  support_convolution_subset_ball_add (support_vicoGreen3D_subset_ball hL) hS

/-- For `0 < L` and `S` supported in `Metric.ball 0 R`, `vicoGreen3D L ⋆ S ⋆ S` has support inside
`Metric.ball 0 (L + 2 * R)`. -/
theorem support_vicoGreen3D_conv_conv_subset_ball {L R : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (vicoGreen3D L ⋆ S ⋆ S) ⊆ Metric.ball 0 (L + 2 * R) :=
  support_convolution_subset_ball_add (support_vicoGreen3D_subset_ball hL)
    (support_convolution_self_subset_ball hS)

/-- **3D FSPIF mollified kernel support bounds**: when `0 ≤ R`, `√3 + 2 * R ≤ L`, and `S` is
supported in `Metric.ball 0 R`, `vicoGreen3D L ⋆ S` and `vicoGreen3D L ⋆ S ⋆ S` have supports
inside `Metric.ball 0 (L + R)` and `Metric.ball 0 (L + 2 * R)`, with radii at least `√3 + 3 * R`
and `√3 + 4 * R` respectively. -/
theorem fspif_vicoGreen3D_support_bounds {L R : ℝ} (hR : 0 ≤ R) (hL : Real.sqrt 3 + 2 * R ≤ L)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (vicoGreen3D L ⋆ S) ⊆ Metric.ball 0 (L + R) ∧
      Function.support (vicoGreen3D L ⋆ S ⋆ S) ⊆ Metric.ball 0 (L + 2 * R) ∧
      Real.sqrt 3 + 3 * R ≤ L + R ∧ Real.sqrt 3 + 4 * R ≤ L + 2 * R := by
  have hL_pos : 0 < L := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  exact ⟨support_vicoGreen3D_conv_subset_ball hL_pos hS,
    support_vicoGreen3D_conv_conv_subset_ball hL_pos hS, by linarith, by linarith⟩

/-- For `0 < L` and `S` supported in `Metric.ball 0 R`, `vicoGreen2D L ⋆ S` has support inside
`Metric.ball 0 (L + R)`. -/
theorem support_vicoGreen2D_conv_subset_ball {L R : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (vicoGreen2D L ⋆ S) ⊆ Metric.ball 0 (L + R) :=
  support_convolution_subset_ball_add (support_vicoGreen2D_subset_ball hL) hS

/-- For `0 < L` and `S` supported in `Metric.ball 0 R`, `vicoGreen2D L ⋆ S ⋆ S` has support inside
`Metric.ball 0 (L + 2 * R)`. -/
theorem support_vicoGreen2D_conv_conv_subset_ball {L R : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (vicoGreen2D L ⋆ S ⋆ S) ⊆ Metric.ball 0 (L + 2 * R) :=
  support_convolution_subset_ball_add (support_vicoGreen2D_subset_ball hL)
    (support_convolution_self_subset_ball hS)

/-- **2D FSPIF mollified kernel support bounds**: when `0 ≤ R`, `√2 + 2 * R ≤ L`, and `S` is
supported in `Metric.ball 0 R`, `vicoGreen2D L ⋆ S` and `vicoGreen2D L ⋆ S ⋆ S` have supports
inside `Metric.ball 0 (L + R)` and `Metric.ball 0 (L + 2 * R)`, with radii at least `√2 + 3 * R`
and `√2 + 4 * R` respectively. -/
theorem fspif_vicoGreen2D_support_bounds {L R : ℝ} (hR : 0 ≤ R) (hL : Real.sqrt 2 + 2 * R ≤ L)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS : Function.support S ⊆ Metric.ball 0 R) :
    Function.support (vicoGreen2D L ⋆ S) ⊆ Metric.ball 0 (L + R) ∧
      Function.support (vicoGreen2D L ⋆ S ⋆ S) ⊆ Metric.ball 0 (L + 2 * R) ∧
      Real.sqrt 2 + 3 * R ≤ L + R ∧ Real.sqrt 2 + 4 * R ≤ L + 2 * R := by
  have hL_pos : 0 < L := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨support_vicoGreen2D_conv_subset_ball hL_pos hS,
    support_vicoGreen2D_conv_conv_subset_ball hL_pos hS, by linarith, by linarith⟩

private lemma fourierPhys_convolution {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : EuclideanSpace ℝ (Fin d)) :
    ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * ((f ⋆ g) r : ℂ) =
      (∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (f r : ℂ)) *
        ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (g r : ℂ) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun r ↦ Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ))
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_norm (r : EuclideanSpace ℝ (Fin d)) : ‖ψ r‖ ≤ 1 := by
    dsimp only [ψ]; rw [show -Complex.I * (⟪r, k⟫_ℝ : ℂ) = ((-⟪r, k⟫_ℝ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ p.1 * ((f p.2 : ℂ) * (g (p.1 - p.2) : ℂ))) (volume.prod volume) :=
    Integrable.bdd_mul (c := 1)
      (by simpa only [Function.comp_def, Complex.ofRealCLM_apply, lsmul_apply, smul_eq_mul,
        Complex.ofReal_mul] using
        Complex.ofRealCLM.integrable_comp (hf.convolution_integrand (lsmul ℝ ℝ) hg))
      (hψ_cont.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p ↦ hψ_norm p.1)
  have hstep (r : EuclideanSpace ℝ (Fin d)) :
      ψ r * ((f ⋆ g) r : ℂ) = ∫ y, ψ r * ((f y : ℂ) * (g (r - y) : ℂ)) := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    have hofReal : ∫ y : EuclideanSpace ℝ (Fin d), ((f y * g (r - y) : ℝ) : ℂ) =
        ((∫ y : EuclideanSpace ℝ (Fin d), f y * g (r - y) : ℝ) : ℂ) := integral_ofReal
    rw [← hofReal, ← integral_const_mul]; simp_rw [Complex.ofReal_mul]
  change (∫ r, ψ r * ((f ⋆ g) r : ℂ)) = (∫ y, ψ y * (f y : ℂ)) * ∫ r, ψ r * (g r : ℂ)
  simp_rw [hstep]; rw [integral_integral_swap hprod, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [← integral_add_right_eq_self (fun r ↦ ψ r * ((f y : ℂ) * (g (r - y) : ℂ))) y,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only [ψ]
  rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

/-- **3D Fourier convolution formula for `vicoGreen3D L ⋆ S`**: for `0 < L` and an integrable shape
function `S` on `EuclideanSpace ℝ (Fin 3)`, the Lebesgue Fourier integral of `vicoGreen3D L ⋆ S` at
wavevector `k` equals `vicoFourier3D L k` times the Fourier integral of `S`. -/
theorem fourierIntegral_vicoGreen3D_conv {L : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Integrable S volume) (k : EuclideanSpace ℝ (Fin 3)) :
    ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * ((vicoGreen3D L ⋆ S) r : ℂ) =
      (vicoFourier3D L k : ℂ) * ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (S r : ℂ) := by
  rw [fourierPhys_convolution (integrable_vicoGreen3D_real hL) hS k, fourierIntegral_vicoGreen3D hL]

/-- **3D Fourier convolution formula for `vicoGreen3D L ⋆ S ⋆ S`**: for `0 < L` and an integrable
shape function `S` on `EuclideanSpace ℝ (Fin 3)`, the Lebesgue Fourier integral of
`vicoGreen3D L ⋆ S ⋆ S` equals `vicoFourier3D L k` times the squared Fourier integral of `S`. -/
theorem fourierIntegral_vicoGreen3D_conv_conv {L : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Integrable S volume) (k : EuclideanSpace ℝ (Fin 3)) :
    ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * ((vicoGreen3D L ⋆ S ⋆ S) r : ℂ) =
      (vicoFourier3D L k : ℂ) *
        (∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (S r : ℂ)) ^ 2 := by
  rw [fourierPhys_convolution (integrable_vicoGreen3D_real hL)
      (hS.integrable_convolution (lsmul ℝ ℝ) hS) k,
    fourierIntegral_vicoGreen3D hL k, fourierPhys_convolution hS hS k, sq]

/-- **2D Fourier convolution formula for `vicoGreen2D L ⋆ S`**: for `0 < L` and an integrable shape
function `S` on `EuclideanSpace ℝ (Fin 2)`, the Lebesgue Fourier integral of `vicoGreen2D L ⋆ S` at
wavevector `k` equals `vicoFourier2D L k` times the Fourier integral of `S`. -/
theorem fourierIntegral_vicoGreen2D_conv {L : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS : Integrable S volume) (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * ((vicoGreen2D L ⋆ S) r : ℂ) =
      (vicoFourier2D L k : ℂ) * ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (S r : ℂ) := by
  rw [fourierPhys_convolution (integrable_vicoGreen2D_real hL) hS k, fourierIntegral_vicoGreen2D hL]

/-- **2D Fourier convolution formula for `vicoGreen2D L ⋆ S ⋆ S`**: for `0 < L` and an integrable
shape function `S` on `EuclideanSpace ℝ (Fin 2)`, the Lebesgue Fourier integral of
`vicoGreen2D L ⋆ S ⋆ S` equals `vicoFourier2D L k` times the squared Fourier integral of `S`. -/
theorem fourierIntegral_vicoGreen2D_conv_conv {L : ℝ} (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS : Integrable S volume) (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * ((vicoGreen2D L ⋆ S ⋆ S) r : ℂ) =
      (vicoFourier2D L k : ℂ) *
        (∫ r, Complex.exp (-Complex.I * (⟪r, k⟫_ℝ : ℂ)) * (S r : ℂ)) ^ 2 := by
  rw [fourierPhys_convolution (integrable_vicoGreen2D_real hL)
      (hS.integrable_convolution (lsmul ℝ ℝ) hS) k,
    fourierIntegral_vicoGreen2D hL k, fourierPhys_convolution hS hS k, sq]

/-! ### Part 5: Precomputation Alias-Free Discrete Convolution via Double Zero-Padding -/

/-- Two-dimensional aperiodic grid convolution on `{0, ..., Ng - 1}²` with precomputed kernel
`T : ℤ → ℤ → ℝ` and grid source `ρ : ℕ → ℕ → ℝ`. -/
def precompAperiodicConv2D (Ng : ℕ) (T : ℤ → ℤ → ℝ) (ρ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ i' ∈ Finset.range Ng, ∑ j' ∈ Finset.range Ng,
    T ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ)) * ρ i' j'

/-- Unfolds `precompAperiodicConv2D` to its double sum over `Finset.range Ng`. -/
theorem precompAperiodicConv2D_def (Ng : ℕ) (T : ℤ → ℤ → ℝ) (ρ : ℕ → ℕ → ℝ) (i j : ℕ) :
    precompAperiodicConv2D Ng T ρ i j = ∑ i' ∈ Finset.range Ng, ∑ j' ∈ Finset.range Ng,
      T ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ)) * ρ i' j' := by rfl

/-- Zero-padded source on the doubly extended `(2 * Ng) × (2 * Ng)` grid: agrees with `ρ` on
`{0, ..., Ng - 1}²` and vanishes on the padding region. -/
def precompZeroPad2D (Ng : ℕ) (ρ : ℕ → ℕ → ℝ) (i j : Fin (2 * Ng)) : ℝ :=
  if i.val < Ng ∧ j.val < Ng then ρ i.val j.val else 0

/-- Unfolds `precompZeroPad2D` to its conditional zero-padding formula. -/
theorem precompZeroPad2D_def (Ng : ℕ) (ρ : ℕ → ℕ → ℝ) (i j : Fin (2 * Ng)) :
    precompZeroPad2D Ng ρ i j = if i.val < Ng ∧ j.val < Ng then ρ i.val j.val else 0 := by rfl

/-- Periodized precomputed kernel on `Fin (2 * Ng) × Fin (2 * Ng)`, mapping each modular lag
`m : Fin (2 * Ng)` to `(m.val : ℤ)` when `m.val < Ng` and `(m.val : ℤ) - 2 * (Ng : ℤ)` otherwise. -/
def precompWrapKernel2D (Ng : ℕ) (T : ℤ → ℤ → ℝ) (m n : Fin (2 * Ng)) : ℝ :=
  T (if m.val < Ng then (m.val : ℤ) else (m.val : ℤ) - 2 * (Ng : ℤ))
    (if n.val < Ng then (n.val : ℤ) else (n.val : ℤ) - 2 * (Ng : ℤ))

/-- Unfolds `precompWrapKernel2D` to `T` at the centered modular lags in `{-Ng, ..., Ng - 1}`. -/
theorem precompWrapKernel2D_def (Ng : ℕ) (T : ℤ → ℤ → ℝ) (m n : Fin (2 * Ng)) :
    precompWrapKernel2D Ng T m n =
      T (if m.val < Ng then (m.val : ℤ) else (m.val : ℤ) - 2 * (Ng : ℤ))
        (if n.val < Ng then (n.val : ℤ) else (n.val : ℤ) - 2 * (Ng : ℤ)) := by rfl

/-- Doubly zero-padded circular convolution on `Fin (2 * Ng) × Fin (2 * Ng)` of
`precompWrapKernel2D Ng T` against `precompZeroPad2D Ng ρ`. -/
def precompCircularConv2D (Ng : ℕ) (T : ℤ → ℤ → ℝ) (ρ : ℕ → ℕ → ℝ) (i j : Fin (2 * Ng)) : ℝ :=
  ∑ i' : Fin (2 * Ng), ∑ j' : Fin (2 * Ng),
    precompWrapKernel2D Ng T (i - i') (j - j') * precompZeroPad2D Ng ρ i' j'

/-- Unfolds `precompCircularConv2D` to its cyclic sum on `Fin (2 * Ng) × Fin (2 * Ng)`. -/
theorem precompCircularConv2D_def (Ng : ℕ) (T : ℤ → ℤ → ℝ) (ρ : ℕ → ℕ → ℝ) (i j : Fin (2 * Ng)) :
    precompCircularConv2D Ng T ρ i j = ∑ i' : Fin (2 * Ng), ∑ j' : Fin (2 * Ng),
      precompWrapKernel2D Ng T (i - i') (j - j') * precompZeroPad2D Ng ρ i' j' := by rfl

private lemma precompWrapLag_sub_eq {Ng : ℕ} {i i' : Fin (2 * Ng)}
    (hi : i.val < Ng) (hi' : i'.val < Ng) :
    (if (i - i').val < Ng then ((i - i').val : ℤ) else ((i - i').val : ℤ) - 2 * (Ng : ℤ)) =
      (i.val : ℤ) - (i'.val : ℤ) := by
  by_cases hle : i' ≤ i
  · have hsub : (i - i').val = i.val - i'.val := Fin.sub_val_of_le hle
    rw [ite_eq_left (by rw [hsub]; omega), hsub]; have hle_val : i'.val ≤ i.val := hle; omega
  · have hlt_fin : i.val < i'.val := Nat.lt_of_not_ge hle
    have hsub : (i - i').val = 2 * Ng - i'.val + i.val := by
      rw [Fin.sub_def]; exact Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_right (by rw [hsub]; omega), hsub]; omega

/-- **Exact alias-free evaluation of 2D precomputed grid convolution via `2 × Ng` zero-padding**:
for `1 ≤ Ng` and any target grid point `(i, j)` with `i.val < Ng` and `j.val < Ng`,
`precompCircularConv2D Ng T ρ i j` equals `precompAperiodicConv2D Ng T ρ i.val j.val`. -/
theorem precompCircularConv2D_eq_aperiodicConv2D {Ng : ℕ} (hNg : 1 ≤ Ng)
    (T : ℤ → ℤ → ℝ) (ρ : ℕ → ℕ → ℝ) {i j : Fin (2 * Ng)} (hi : i.val < Ng) (hj : j.val < Ng) :
    precompCircularConv2D Ng T ρ i j = precompAperiodicConv2D Ng T ρ i.val j.val := by
  have h1D : ∀ (f : Fin (2 * Ng) → ℝ) (g : ℕ → ℝ),
      (∀ k : Fin (2 * Ng), k.val < Ng → f k = g k.val) →
      (∑ k : Fin (2 * Ng), if k.val < Ng then f k else 0) = ∑ k ∈ Finset.range Ng, g k := by
    intro f g hfg; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Nat.lt_trans (Finset.mem_range.mp hm)
        (by rw [two_mul]; exact Nat.lt_add_of_pos_right hNg)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun k hk ↦ hfg k (Finset.mem_filter.mp hk).2)
  rw [precompCircularConv2D_def, precompAperiodicConv2D_def]
  have hrew : (∑ i' : Fin (2 * Ng), ∑ j' : Fin (2 * Ng),
        precompWrapKernel2D Ng T (i - i') (j - j') * precompZeroPad2D Ng ρ i' j') =
      ∑ i' : Fin (2 * Ng), if i'.val < Ng then (∑ j' : Fin (2 * Ng), if j'.val < Ng then
        precompWrapKernel2D Ng T (i - i') (j - j') * ρ i'.val j'.val else 0) else 0 := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hi' : i'.val < Ng
    · rw [ite_eq_left hi']; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [precompZeroPad2D_def]; by_cases hj' : j'.val < Ng <;> simp [hi', hj']
    · rw [ite_eq_right hi']; refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [precompZeroPad2D_def, ite_eq_right (fun h ↦ hi' h.1), mul_zero]
  rw [hrew]
  refine h1D _ _ fun i' hi' ↦ h1D _ _ fun j' hj' ↦ ?_
  rw [precompWrapKernel2D_def, precompWrapLag_sub_eq hi hi', precompWrapLag_sub_eq hj hj']

end Papers.arxiv_2403_13911

end

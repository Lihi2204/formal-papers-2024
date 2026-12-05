module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. J. van Wijk, Samuel Coogan, Tamas
   G. Molnar, Manoranjan Majji, Kerianne L. Hobbs, "Disturbance-Robust Backup Control Barrier
   Functions: Safety Under Uncertain Dynamics", arXiv:2409.07700 (v1),
   https://arxiv.org/abs/2409.07700v1, DOI: https://doi.org/10.1109/LCSYS.2024.3514998. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07700.Defs
public import Papers.arxiv_2409_07700.Preliminaries
public import Papers.arxiv_2409_07700.DisturbanceRobustness
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Double Integrator Numerical Example

Formalization of Section V-A (`sections/05_NumericalExamples.tex`, Double Integrator) of
`arXiv:2409.07700v1`:

* **System, admissible inputs, and barriers**: the 2-state, 1-input double integrator
  $\dot{x} = [x_2, u]^\top + d_x$ on `EuclideanSpace ℝ (Fin 2)` with input polytope
  $\mathcal{U} = [-1, 1]$, primary law $u_{\mathrm{p}} = 1$, backup law $u_{\mathrm{b}}(x) = -1$,
  safe barrier $h(x) = -x_1$, and robust backup barrier
  $h_{\mathrm{b},\xi}(x) = \min(-x_1, -x_2 - \xi)$.
* **Lipschitz bounds, closed-form backup flow, and sensitivity matrix**: global Lipschitz constant
  $L_{\mathrm{cl}} = 1$ for $f_{\mathrm{cl}}$ and $1$ for $h$ and $h_{\mathrm{b},\xi}$, exact
  closed-form nominal backup flow $\phi^n_{\mathrm{b}}(\tau, x)$ matching `ODE.nonautFlow`, and
  exact state-transition matrix $\Phi^n_{\mathrm{b}}(\tau, x) = \begin{bmatrix} 1 & \tau \\ 0 & 1
  \end{bmatrix}$.
* **Robust forward invariance and non-vacuous $\mathcal{C}_{\mathrm{I}}$ safety witness**:
  robust forward invariance of $\mathcal{C}_{\mathrm{B}}^{\mathrm{rob}}$ for all $0 \le \xi < 1$,
  norm verification $\lVert d_x \rVert = \xi$ for the simulation disturbance
  $d_x = (\xi / \sqrt{2}) [1, 1]^\top$, explicit membership of $x_0 = [-1.6, 0]^\top$ in the
  Grönwall-tightened set $\mathcal{C}_{\mathrm{I}}$ at $\xi = 0.08, T = 1.25$, and guaranteed
  forward safety of all disturbed backup trajectories from $x_0$.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_07700

/-! ## 1. Double Integrator Dynamics, Input Polytope, and Barrier Functions -/

section SystemDefinitions

/-- Drift vector field `x ↦ [x 1, 0]` of the double integrator on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def diDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, 0]

/-- Definitional equality for `diDrift`. -/
theorem diDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    diDrift x = WithLp.toLp 2 ![x 1, 0] := rfl

/-- Zero-th coordinate of `diDrift x`. -/
@[simp, grind =]
theorem diDrift_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : diDrift x 0 = x 1 := rfl

/-- First coordinate of `diDrift x`. -/
@[simp, grind =]
theorem diDrift_apply_one (x : EuclideanSpace ℝ (Fin 2)) : diDrift x 1 = 0 := rfl

/-- Input matrix `!![0; 1]` of the double integrator. -/
@[expose] def diControlMat : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Definitional equality for `diControlMat`. -/
theorem diControlMat_def : diControlMat = !![0; 1] := rfl

/-- Admissible control input set `[-1, 1]` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def diInputSet : Set (EuclideanSpace ℝ (Fin 1)) := {u | -1 ≤ u 0 ∧ u 0 ≤ 1}

/-- Definitional equality for `diInputSet`. -/
theorem diInputSet_def : diInputSet = {u | -1 ≤ u 0 ∧ u 0 ≤ 1} := rfl

/-- Membership characterization for `diInputSet`. -/
@[simp, grind =]
theorem mem_diInputSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ diInputSet ↔ -1 ≤ u 0 ∧ u 0 ≤ 1 := Iff.rfl

/-- Primary control law `u_p(x) = 1` driving the system toward the unsafe half-plane. -/
@[expose] noncomputable def diPrimaryCtrl (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional equality for `diPrimaryCtrl`. -/
theorem diPrimaryCtrl_def (x : EuclideanSpace ℝ (Fin 2)) :
    diPrimaryCtrl x = WithLp.toLp 2 ![1] := rfl

/-- Coordinate value of `diPrimaryCtrl x`. -/
@[simp, grind =]
theorem diPrimaryCtrl_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : diPrimaryCtrl x 0 = 1 := rfl

/-- The primary control law `diPrimaryCtrl x` belongs to `diInputSet`. -/
theorem diPrimaryCtrl_mem_diInputSet (x : EuclideanSpace ℝ (Fin 2)) :
    diPrimaryCtrl x ∈ diInputSet := by
  simp

/-- Backup control law `u_b(x) = -1` braking the double integrator. -/
@[expose] noncomputable def diBackupCtrl (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-1]

/-- Definitional equality for `diBackupCtrl`. -/
theorem diBackupCtrl_def (x : EuclideanSpace ℝ (Fin 2)) :
    diBackupCtrl x = WithLp.toLp 2 ![-1] := rfl

/-- Coordinate value of `diBackupCtrl x`. -/
@[simp, grind =]
theorem diBackupCtrl_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : diBackupCtrl x 0 = -1 := rfl

/-- The backup control law `diBackupCtrl x` belongs to `diInputSet`. -/
theorem diBackupCtrl_mem_diInputSet (x : EuclideanSpace ℝ (Fin 2)) :
    diBackupCtrl x ∈ diInputSet := by
  simp

/-- Closed-loop vector field `f_cl(x) = [x 1, -1]` under the backup control law `diBackupCtrl`. -/
@[expose] noncomputable def diClosedLoopField :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  closedLoopField diDrift (fun _ ↦ diControlMat) diBackupCtrl

/-- Definitional equality for `diClosedLoopField`. -/
theorem diClosedLoopField_def :
    diClosedLoopField = closedLoopField diDrift (fun _ ↦ diControlMat) diBackupCtrl := rfl

/-- Zero-th coordinate of `diClosedLoopField x`. -/
@[simp, grind =]
theorem diClosedLoopField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    diClosedLoopField x 0 = x 1 := by
  simp [diClosedLoopField, diDrift, diControlMat, diBackupCtrl, Matrix.toLpLin_apply]

/-- First coordinate of `diClosedLoopField x`. -/
@[simp, grind =]
theorem diClosedLoopField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    diClosedLoopField x 1 = -1 := by
  simp [diClosedLoopField, diDrift, diControlMat, diBackupCtrl, Matrix.toLpLin_apply]

/-- Safe barrier function `h(x) = -x 0` defining $\mathcal{C}_{\mathrm{S}} = \{x \mid -x_1 \ge 0\}$.
-/
@[expose] def diSafeBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x 0

/-- Definitional equality for `diSafeBarrier`. -/
theorem diSafeBarrier_def (x : EuclideanSpace ℝ (Fin 2)) : diSafeBarrier x = -x 0 := rfl

/-- Evaluation of `diSafeBarrier`. -/
@[simp, grind =]
theorem diSafeBarrier_apply (x : EuclideanSpace ℝ (Fin 2)) : diSafeBarrier x = -x 0 := rfl

/-- Robust backup barrier function `h_{b,ξ}(x) = min (-x 0) (-x 1 - ξ)` defining
$\mathcal{C}_{\mathrm{B}}^{\mathrm{rob}}$. -/
@[expose] def diRobustBackupBarrier (ξ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (-x 0) (-x 1 - ξ)

/-- Definitional equality for `diRobustBackupBarrier`. -/
theorem diRobustBackupBarrier_def (ξ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diRobustBackupBarrier ξ x = min (-x 0) (-x 1 - ξ) := rfl

/-- Evaluation of `diRobustBackupBarrier`. -/
@[simp, grind =]
theorem diRobustBackupBarrier_apply (ξ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diRobustBackupBarrier ξ x = min (-x 0) (-x 1 - ξ) := rfl

/-- Membership characterization for `superlevelSet univ (diRobustBackupBarrier ξ)`. -/
theorem mem_superlevelSet_diRobustBackupBarrier_iff {ξ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ superlevelSet univ (diRobustBackupBarrier ξ) ↔ 0 ≤ -x 0 ∧ ξ ≤ -x 1 := by
  simp only [mem_superlevelSet_iff, mem_univ, true_and, diRobustBackupBarrier_apply, le_min_iff]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith⟩

/-- Nominal backup flow `φ_n(τ, x) = [x 0 + x 1 * τ - τ ^ 2 / 2, x 1 - τ]`. -/
@[expose] noncomputable def diNominalFlow (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 1 * τ - τ ^ 2 / 2, x 1 - τ]

/-- Definitional equality for `diNominalFlow`. -/
theorem diNominalFlow_def (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diNominalFlow τ x = WithLp.toLp 2 ![x 0 + x 1 * τ - τ ^ 2 / 2, x 1 - τ] := rfl

/-- Zero-th coordinate of `diNominalFlow τ x`. -/
@[simp, grind =]
theorem diNominalFlow_apply_zero (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diNominalFlow τ x 0 = x 0 + x 1 * τ - τ ^ 2 / 2 := rfl

/-- First coordinate of `diNominalFlow τ x`. -/
@[simp, grind =]
theorem diNominalFlow_apply_one (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diNominalFlow τ x 1 = x 1 - τ := rfl

/-- Initial condition `diNominalFlow 0 x = x`. -/
@[simp, grind =]
theorem diNominalFlow_zero (x : EuclideanSpace ℝ (Fin 2)) : diNominalFlow 0 x = x := by
  ext i; fin_cases i <;> simp

/-- Closed-form state-transition matrix `!![1, τ; 0, 1]` of the double integrator backup flow. -/
@[expose] def diSTM (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, τ; 0, 1]

/-- Definitional equality for `diSTM`. -/
theorem diSTM_def (τ : ℝ) : diSTM τ = !![1, τ; 0, 1] := rfl

/-- Action of `Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ)` on the zero-th coordinate.
-/
theorem diSTM_toEuclideanCLM_apply_zero (τ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ) v 0 = v 0 + τ * v 1 := by
  simp [diSTM, Matrix.ofLp_toEuclideanCLM]; rfl

/-- Action of `Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ)` on the first coordinate. -/
theorem diSTM_toEuclideanCLM_apply_one (τ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ) v 1 = v 1 := by
  simp [diSTM, Matrix.ofLp_toEuclideanCLM]; rfl

/-- Constant-disturbance backup flow for `d_x = [d₀, d₁]ᵀ`. -/
@[expose] noncomputable def diDisturbedFlow (d₀ d₁ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (x 1 + d₀) * τ + (d₁ - 1) * τ ^ 2 / 2, x 1 + (d₁ - 1) * τ]

/-- Definitional equality for `diDisturbedFlow`. -/
theorem diDisturbedFlow_def (d₀ d₁ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diDisturbedFlow d₀ d₁ τ x =
      WithLp.toLp 2 ![x 0 + (x 1 + d₀) * τ + (d₁ - 1) * τ ^ 2 / 2, x 1 + (d₁ - 1) * τ] := rfl

/-- Zero-th coordinate of `diDisturbedFlow d₀ d₁ τ x`. -/
@[simp, grind =]
theorem diDisturbedFlow_apply_zero (d₀ d₁ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diDisturbedFlow d₀ d₁ τ x 0 = x 0 + (x 1 + d₀) * τ + (d₁ - 1) * τ ^ 2 / 2 := rfl

/-- First coordinate of `diDisturbedFlow d₀ d₁ τ x`. -/
@[simp, grind =]
theorem diDisturbedFlow_apply_one (d₀ d₁ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diDisturbedFlow d₀ d₁ τ x 1 = x 1 + (d₁ - 1) * τ := rfl

/-- Initial condition `diDisturbedFlow d₀ d₁ 0 x = x`. -/
@[simp, grind =]
theorem diDisturbedFlow_zero (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diDisturbedFlow d₀ d₁ 0 x = x := by
  ext i; fin_cases i <;> simp

end SystemDefinitions

/-! ## 2. Polytopality of the Input Set and Global Lipschitz Bounds -/

section PolytopeAndLipschitz

/-- `diInputSet` coincides with the closed line segment between `-1` and `1` in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem diInputSet_eq_segment :
    diInputSet = segment ℝ (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1]) := by
  ext u
  rw [mem_diInputSet_iff, segment_eq_image]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨(u 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (1 - (u 0 + 1) / 2) * (-1) + ((u 0 + 1) / 2) * 1 = u 0
    ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change -1 ≤ (1 - t) * (-1) + t * 1 ∧ (1 - t) * (-1) + t * 1 ≤ 1
    exact ⟨by linarith, by linarith⟩

/-- The admissible input set `diInputSet` is a convex polytope. -/
theorem isPolytope_diInputSet : Convex.IsPolytope diInputSet :=
  diInputSet_eq_segment ▸ Convex.isPolytope_segment _ _

/-- The admissible input set `diInputSet` is convex. -/
theorem convex_diInputSet : Convex ℝ diInputSet :=
  isPolytope_diInputSet.convex

/-- The admissible input set `diInputSet` is compact. -/
theorem isCompact_diInputSet : IsCompact diInputSet :=
  isPolytope_diInputSet.isCompact

/-- The admissible input set `diInputSet` is closed. -/
theorem isClosed_diInputSet : IsClosed diInputSet :=
  isCompact_diInputSet.isClosed

/-- `diSafeBarrier` is globally `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_diSafeBarrier : LipschitzWith 1 diSafeBarrier := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, diSafeBarrier_apply,
    diSafeBarrier_apply, show -x 0 - -y 0 = -(x - y) 0 by simp; ring, abs_neg]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0

/-- `diRobustBackupBarrier ξ` is globally `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_diRobustBackupBarrier (ξ : ℝ) :
    LipschitzWith 1 (diRobustBackupBarrier ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hmin : |min (-x 0) (-x 1 - ξ) - min (-y 0) (-y 1 - ξ)| ≤
      max |(-x 0) - (-y 0)| |(-x 1 - ξ) - (-y 1 - ξ)| := by
    rw [abs_le]
    constructor
    · simp only [neg_le_sub_iff_le_add]
      rcases le_total (-x 0) (-x 1 - ξ) with hx | hx
      · rw [min_eq_left hx]
        linarith [min_le_left (-y 0) (-y 1 - ξ), neg_abs_le (-x 0 - -y 0),
          le_max_left |(-x 0) - (-y 0)| |(-x 1 - ξ) - (-y 1 - ξ)|]
      · rw [min_eq_right hx]
        linarith [min_le_right (-y 0) (-y 1 - ξ), neg_abs_le ((-x 1 - ξ) - (-y 1 - ξ)),
          le_max_right |(-x 0) - (-y 0)| |(-x 1 - ξ) - (-y 1 - ξ)|]
    · simp only [sub_le_iff_le_add]
      rcases le_total (-y 0) (-y 1 - ξ) with hy | hy
      · rw [min_eq_left hy]
        linarith [min_le_left (-x 0) (-x 1 - ξ), le_abs_self (-x 0 - -y 0),
          le_max_left |(-x 0) - (-y 0)| |(-x 1 - ξ) - (-y 1 - ξ)|]
      · rw [min_eq_right hy]
        linarith [min_le_right (-x 0) (-x 1 - ξ), le_abs_self ((-x 1 - ξ) - (-y 1 - ξ)),
          le_max_right |(-x 0) - (-y 0)| |(-x 1 - ξ) - (-y 1 - ξ)|]
  have h0 : |(-x 0) - (-y 0)| ≤ ‖x - y‖ := by
    rw [show (-x 0) - (-y 0) = -(x - y) 0 by simp; ring, abs_neg]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have h1 : |(-x 1 - ξ) - (-y 1 - ξ)| ≤ ‖x - y‖ := by
    rw [show (-x 1 - ξ) - (-y 1 - ξ) = -(x - y) 1 by simp; ring, abs_neg]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  exact hmin.trans (max_le h0 h1)

/-- The closed-loop vector field `diClosedLoopField` is globally `1`-Lipschitz (`L_cl = 1`). -/
theorem lipschitzWith_diClosedLoopField : LipschitzWith 1 diClosedLoopField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖diClosedLoopField x - diClosedLoopField y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      diClosedLoopField_apply_zero, diClosedLoopField_apply_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 - y 0)]
  nlinarith [norm_nonneg (diClosedLoopField x - diClosedLoopField y), norm_nonneg (x - y)]

end PolytopeAndLipschitz

/-! ## 3. Closed-Form Nominal/Disturbed Backup Flows and Sensitivity Matrix -/

section ClosedFormFlowAndSTM

/-- `diNominalFlow` solves the closed-loop backup ODE $\dot{x} = f_{\mathrm{cl}}(x)$
everywhere on `ℝ`. -/
theorem hasDerivAt_diNominalFlow (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ diNominalFlow s x) (diClosedLoopField (diNominalFlow τ x)) τ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 : HasDerivAt (fun s : ℝ ↦ x 0 + x 1 * s - s ^ 2 / 2)
      (diClosedLoopField (diNominalFlow τ x) 0) τ := by
    have hd := (((hasDerivAt_id τ).const_mul (x 1)).const_add (x 0)).sub
      ((hasDerivAt_pow 2 τ).div_const 2)
    refine hd.congr_deriv ?_
    simp only [mul_one, Nat.cast_ofNat, diClosedLoopField_apply_zero, diNominalFlow_apply_one]
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ x 1 - s) (diClosedLoopField (diNominalFlow τ x) 1) τ := by
    have hd := (hasDerivAt_id τ).const_sub (x 1)
    refine hd.congr_deriv ?_
    simp only [diClosedLoopField_apply_one]
  have heq_fn : (fun s ↦ diNominalFlow s x) =
      fun s ↦ (x 0 + x 1 * s - s ^ 2 / 2) • e₀ + (x 1 - s) • e₁ := by
    ext s i; fin_cases i <;> simp [e₀, e₁]
  have heq_val : diClosedLoopField (diNominalFlow τ x) =
      diClosedLoopField (diNominalFlow τ x) 0 • e₀ +
        diClosedLoopField (diNominalFlow τ x) 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  rw [heq_fn, heq_val]
  exact (h0.smul_const e₀).add (h1.smul_const e₁)

/-- `diNominalFlow` is a zero-disturbance piecewise ODE solution on `[0, T]`. -/
theorem isPiecewiseODESolOn_diNominalFlow {T : ℝ} (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin 2)) :
    IsPiecewiseODESolOn diClosedLoopField (fun _ ↦ 0) univ x 0 T
      (fun s ↦ diNominalFlow s x) :=
  ⟨hT, diNominalFlow_zero x,
    fun s _ ↦ (hasDerivAt_diNominalFlow s x).continuousAt.continuousWithinAt,
    fun _ _ ↦ mem_univ _, ∅,
    fun s _ _ ↦ by simpa only [add_zero] using hasDerivAt_diNominalFlow s x⟩

/-- `diNominalFlow` agrees identically with `ODE.nonautFlow (fun _ ↦ diClosedLoopField) 0 T 0`
on `[0, T]`. -/
theorem diNominalFlow_eq_nonautFlow {T : ℝ} (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin 2))
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    diNominalFlow τ x = ODE.nonautFlow (fun _ ↦ diClosedLoopField) 0 T 0 x τ :=
  ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩
    (show ContinuousOn (Function.uncurry fun _ : ℝ ↦ diClosedLoopField) (Icc 0 T ×ˢ univ) from
      (lipschitzWith_diClosedLoopField.continuous.comp continuous_snd).continuousOn)
    (fun _ _ a b ↦ by
      simpa only [dist_eq_norm] using lipschitzWith_diClosedLoopField.dist_le_mul a b)
    (fun s _ ↦ (hasDerivAt_diNominalFlow s x).continuousAt.continuousWithinAt)
    (diNominalFlow_zero x)
    (fun s _ ↦ hasDerivAt_diNominalFlow s x) hτ

/-- The sensitivity map `sensitivityMap diNominalFlow τ x` equals
`Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ)`. -/
theorem sensitivityMap_diNominalFlow (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sensitivityMap diNominalFlow τ x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ) := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(τ ^ 2 / 2), -τ]
  have haff : (fun y ↦ diNominalFlow τ y) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ) y + c := by
    ext y i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
    · rw [diNominalFlow_apply_zero, PiLp.add_apply, diSTM_toEuclideanCLM_apply_zero]
      change y 0 + y 1 * τ - τ ^ 2 / 2 = (y 0 + τ * y 1) + -(τ ^ 2 / 2)
      ring
    · change (diNominalFlow τ y) 1 =
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ) y + c) 1
      rw [diNominalFlow_apply_one, PiLp.add_apply, diSTM_toEuclideanCLM_apply_one]
      change y 1 - τ = y 1 + -τ
      ring
  rw [sensitivityMap_def, haff]
  exact (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diSTM τ)).hasFDerivAt).add_const c).fderiv

/-- `diDisturbedFlow d₀ d₁` solves the disturbed closed-loop ODE with constant disturbance
`WithLp.toLp 2 ![d₀, d₁]`. -/
theorem hasDerivAt_diDisturbedFlow (d₀ d₁ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ diDisturbedFlow d₀ d₁ s x)
      (diClosedLoopField (diDisturbedFlow d₀ d₁ τ x) + WithLp.toLp 2 ![d₀, d₁]) τ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 : HasDerivAt (fun s : ℝ ↦ x 0 + (x 1 + d₀) * s + (d₁ - 1) * s ^ 2 / 2)
      ((diClosedLoopField (diDisturbedFlow d₀ d₁ τ x) + WithLp.toLp 2 ![d₀, d₁]) 0) τ := by
    have hd := (((hasDerivAt_id τ).const_mul (x 1 + d₀)).const_add (x 0)).add
      (((hasDerivAt_pow 2 τ).const_mul (d₁ - 1)).div_const 2)
    refine hd.congr_deriv ?_
    simp only [mul_one, Nat.cast_ofNat, PiLp.add_apply, diClosedLoopField_apply_zero,
      diDisturbedFlow_apply_one, Matrix.cons_val_zero]
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ x 1 + (d₁ - 1) * s)
      ((diClosedLoopField (diDisturbedFlow d₀ d₁ τ x) + WithLp.toLp 2 ![d₀, d₁]) 1) τ := by
    have hd := ((hasDerivAt_id τ).const_mul (d₁ - 1)).const_add (x 1)
    refine hd.congr_deriv ?_
    simp only [mul_one, PiLp.add_apply, diClosedLoopField_apply_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have heq_fn : (fun s ↦ diDisturbedFlow d₀ d₁ s x) =
      fun s ↦ (x 0 + (x 1 + d₀) * s + (d₁ - 1) * s ^ 2 / 2) • e₀ +
        (x 1 + (d₁ - 1) * s) • e₁ := by
    ext s i; fin_cases i <;> simp [e₀, e₁]
  have heq_val : diClosedLoopField (diDisturbedFlow d₀ d₁ τ x) + WithLp.toLp 2 ![d₀, d₁] =
      (diClosedLoopField (diDisturbedFlow d₀ d₁ τ x) + WithLp.toLp 2 ![d₀, d₁]) 0 • e₀ +
        (diClosedLoopField (diDisturbedFlow d₀ d₁ τ x) + WithLp.toLp 2 ![d₀, d₁]) 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  rw [heq_fn, heq_val]
  exact (h0.smul_const e₀).add (h1.smul_const e₁)

end ClosedFormFlowAndSTM

/-! ## 4. Robust Forward Invariance of $\mathcal{C}_{\mathrm{B}}^{\mathrm{rob}}$ -/

section RobustBackupInvariance

private lemma hasDerivAt_coord_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {γ' : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (i : Fin 2) :
    HasDerivAt (fun s ↦ γ s i) (γ' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

private lemma nonneg_of_piecewise_deriv_nonneg :
    ∀ (n : ℕ) {a b : ℝ}, a ≤ b → ∀ {g g' : ℝ → ℝ}, ContinuousOn g (Icc a b) →
      0 ≤ g a → ∀ s : Finset ℝ, (s.filter (· ∈ Ioo a b)).card ≤ n →
      (∀ t ∈ Ioo a b, t ∉ s → HasDerivAt g (g' t) t) →
      (∀ t ∈ Ioo a b, t ∉ s → 0 ≤ g' t) → ∀ t ∈ Icc a b, 0 ≤ g t := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b hab g g' hg_cont hga s hs_card hderiv hnonneg t ht
    have hno : ∀ r ∈ Ioo a b, r ∉ s := fun r hr hrs ↦
      (Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrs, hr⟩⟩).not_ge hs_card
    have hmono : MonotoneOn g (Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont
        (fun r hr ↦ (hderiv r (interior_Icc (a := a) (b := b) ▸ hr)
          (hno r (interior_Icc (a := a) (b := b) ▸ hr))).hasDerivWithinAt)
        (fun r hr ↦ hnonneg r (interior_Icc (a := a) (b := b) ▸ hr)
          (hno r (interior_Icc (a := a) (b := b) ▸ hr)))
    exact hga.trans (hmono ⟨le_rfl, hab⟩ ht ht.1)
  | succ n ih =>
    intro a b hab g g' hg_cont hga s hs_card hderiv hnonneg t ht
    by_cases hemp : (s.filter (· ∈ Ioo a b)).Nonempty
    · obtain ⟨c, hc⟩ := hemp
      have hmem_f := hc; rw [Finset.mem_filter] at hc
      have hcard_sub : ∀ {u w : ℝ}, a ≤ u → w ≤ b → (w ≤ c ∨ c ≤ u) →
          (s.filter (· ∈ Ioo u w)).card ≤ n := fun {u w} hau hwb hor ↦ by
        have h1 := Finset.card_le_card (s := s.filter (· ∈ Ioo u w))
          (t := (s.filter (· ∈ Ioo a b)).erase c) fun r hr ↦ by
            rw [Finset.mem_filter] at hr
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
              ⟨hr.1, hau.trans_lt hr.2.1, hr.2.2.trans_le hwb⟩⟩
            rcases hor with hwc | hcu
            · exact (hr.2.2.trans_le hwc).ne
            · exact (hcu.trans_lt hr.2.1).ne'
        rw [Finset.card_erase_of_mem hmem_f] at h1; omega
      have hleft := ih hc.2.1.le (hg_cont.mono (Icc_subset_Icc_right hc.2.2.le)) hga s
        (hcard_sub le_rfl hc.2.2.le (Or.inl le_rfl))
        (fun r hr hrs ↦ hderiv r ⟨hr.1, hr.2.trans hc.2.2⟩ hrs)
        (fun r hr hrs ↦ hnonneg r ⟨hr.1, hr.2.trans hc.2.2⟩ hrs)
      rcases le_total t c with htc | hct
      · exact hleft t ⟨ht.1, htc⟩
      · exact ih hc.2.2.le (hg_cont.mono (Icc_subset_Icc_left hc.2.1.le))
          (hleft c ⟨hc.2.1.le, le_rfl⟩) s (hcard_sub hc.2.1.le le_rfl (Or.inr le_rfl))
          (fun r hr hrs ↦ hderiv r ⟨hc.2.1.trans hr.1, hr.2⟩ hrs)
          (fun r hr hrs ↦ hnonneg r ⟨hc.2.1.trans hr.1, hr.2⟩ hrs) t ⟨hct, ht.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ih hab hg_cont hga s (by rw [hemp]; simp) hderiv hnonneg t ht

/-- Every state in $\mathcal{C}_{\mathrm{B}}^{\mathrm{rob}}(\xi)$ (`0 ≤ ξ`) lies in the safe set
$\mathcal{C}_{\mathrm{S}}$. -/
theorem superlevelSet_diRobustBackupBarrier_subset_safe {ξ : ℝ} (_hξ : 0 ≤ ξ) :
    superlevelSet univ (diRobustBackupBarrier ξ) ⊆ superlevelSet univ diSafeBarrier := by
  intro x hx
  rw [mem_superlevelSet_diRobustBackupBarrier_iff] at hx
  exact ⟨mem_univ x, hx.1⟩

/-- **Robust Forward Invariance of $\mathcal{C}_{\mathrm{B}}^{\mathrm{rob}}$**: for `0 ≤ ξ` and
`ξ < 1`, the backup control law $u_{\mathrm{b}}(x) = -1$ renders
$\mathcal{C}_{\mathrm{B}}^{\mathrm{rob}}(\xi) = \{x \mid -x_1 \ge 0 \wedge -x_2 \ge \xi\}$
robustly forward invariant under every piecewise-continuous disturbance bounded by `ξ`. -/
theorem isRobustBackupInvariant_diRobustBackupBarrier {ξ : ℝ} (_hξ_nn : 0 ≤ ξ) (hξ_lt : ξ < 1) :
    IsRobustBackupInvariant diClosedLoopField univ
      (superlevelSet univ (diRobustBackupBarrier ξ)) ξ := by
  intro x₀ hx₀ d _ hd_bd T _ γ hγ
  rcases hγ with ⟨hT, hinit, hcont, _, s, hderiv⟩
  have hx₀' := mem_superlevelSet_diRobustBackupBarrier_iff.mp hx₀
  have hd_coord : ∀ t (i : Fin 2), |d t i| ≤ ξ := fun t i ↦
    le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (d t) i) (hd_bd t)
  have h1_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ -γ t 1 - ξ :=
    nonneg_of_piecewise_deriv_nonneg (s.filter (· ∈ Ioo 0 T)).card hT
      (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hcont).neg.sub
        continuousOn_const)
      (by rw [hinit]; linarith [hx₀'.2]) s le_rfl
      (fun t ht hts ↦ ((hasDerivAt_coord_apply (hderiv t ht hts) 1).neg).sub_const ξ)
      (fun t _ _ ↦ by
        have hd1 : d t 1 ≤ ξ := (le_abs_self _).trans (hd_coord t 1)
        simp only [PiLp.add_apply, diClosedLoopField_apply_one]
        linarith)
  have h0_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ -γ t 0 :=
    nonneg_of_piecewise_deriv_nonneg (s.filter (· ∈ Ioo 0 T)).card hT
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hcont).neg
      (by rw [hinit]; exact hx₀'.1) s le_rfl
      (fun t ht hts ↦ (hasDerivAt_coord_apply (hderiv t ht hts) 0).neg)
      (fun t ht _ ↦ by
        have ht1 : 0 ≤ -γ t 1 - ξ := h1_nonneg t (Ioo_subset_Icc_self ht)
        have hd0 : d t 0 ≤ ξ := (le_abs_self _).trans (hd_coord t 0)
        simp only [PiLp.add_apply, diClosedLoopField_apply_zero]
        linarith)
  intro t ht
  rw [mem_superlevelSet_diRobustBackupBarrier_iff]
  have ht1 := h1_nonneg t ht
  exact ⟨h0_nonneg t ht, by linarith⟩

end RobustBackupInvariance

/-! ## 5. Simulation Parameters and Non-Vacuous $\mathcal{C}_{\mathrm{I}}$ Safety Witness -/

section SimulationWitness

/-- Simulation disturbance vector `d_x = (ξ / √2) • [1, 1]ᵀ` from Section V-A. -/
@[expose] noncomputable def diSimDisturbance (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (ξ / Real.sqrt 2) • WithLp.toLp 2 ![1, 1]

/-- Definitional equality for `diSimDisturbance`. -/
theorem diSimDisturbance_def (ξ : ℝ) :
    diSimDisturbance ξ = (ξ / Real.sqrt 2) • WithLp.toLp 2 ![1, 1] := rfl

/-- The Euclidean norm of `diSimDisturbance ξ` equals `|ξ|`. -/
theorem norm_diSimDisturbance (ξ : ℝ) : ‖diSimDisturbance ξ‖ = |ξ| := by
  have hunit : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, abs_one, one_pow]
    norm_num
  rw [diSimDisturbance_def, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), hunit, div_mul_cancel₀ _ (by positivity)]

/-- At `ξ = 0.08`, the simulation disturbance satisfies `‖diSimDisturbance 0.08‖ = 0.08`. -/
theorem norm_diSimDisturbance_sim : ‖diSimDisturbance 0.08‖ = 0.08 := by
  rw [norm_diSimDisturbance]
  norm_num

/-- Discretization time step `Δ = 0.02` used in the double integrator simulation. -/
@[expose] def diSimStep : ℝ := 0.02

/-- Backup integration horizon `T = 1.25` used in the double integrator simulation. -/
@[expose] def diSimHorizon : ℝ := 1.25

/-- Disturbance bound `ξ = 0.08` used in the double integrator simulation. -/
@[expose] def diSimXi : ℝ := 0.08

/-- Concrete initial state `x₀ = [-1.6, 0]ᵀ` in the tightened invariant set
$\mathcal{C}_{\mathrm{I}}$. -/
@[expose] noncomputable def diSimInitState : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1.6, 0]

private lemma exp_simHorizon_lt : Real.exp 1.25 < 7.2 := by
  have hneg : (3 : ℝ) / 8 ≤ Real.exp (-0.625) := by
    linarith [Real.add_one_le_exp (-0.625 : ℝ)]
  have hhalf : Real.exp 0.625 ≤ 8 / 3 := by
    have hinv : (Real.exp (-0.625))⁻¹ ≤ ((3 : ℝ) / 8)⁻¹ :=
      inv_anti₀ (by norm_num) hneg
    rw [← Real.exp_neg] at hinv
    have h2 : (0.625 : ℝ) = - -0.625 := by norm_num
    rw [h2]
    exact hinv.trans_eq (by norm_num)
  have hsq : Real.exp 1.25 = Real.exp 0.625 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  have hpow2 : Real.exp 0.625 ^ 2 ≤ (8 / 3 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
  linarith [show ((8 / 3 : ℝ) ^ 2) < 7.2 by norm_num]

private lemma gronwallDeviationBound_sim_le {τ : ℝ} (hτ : τ ∈ Icc 0 1.25) :
    gronwallDeviationBound 0.08 1 τ ≤ 0.5 := by
  rw [gronwallDeviationBound_def, ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h),
    one_mul, div_one]
  have hexp : Real.exp τ ≤ Real.exp 1.25 := Real.exp_le_exp.mpr hτ.2
  linarith [exp_simHorizon_lt]

/-- **Non-Vacuous $\mathcal{C}_{\mathrm{I}}$ Membership**: at `ξ = 0.08`, `T = 1.25`, `L_cl = 1`,
and Grönwall tightening `ε τ = gronwallDeviationBound 0.08 1 τ`,
`ε_b = gronwallDeviationBound 0.08 1 1.25`, the state `diSimInitState = [-1.6, 0]ᵀ` belongs to
`tightenedBackupSet`. -/
theorem diSimInitState_mem_tightenedBackupSet :
    diSimInitState ∈
      tightenedBackupSet univ diSafeBarrier (diRobustBackupBarrier 0.08) 1.25 diNominalFlow
        (fun τ ↦ gronwallDeviationBound 0.08 1 τ)
        (gronwallDeviationBound 0.08 1 1.25) := by
  rw [mem_tightenedBackupSet_iff]
  refine ⟨mem_univ _, fun τ hτ ↦ ?_, ?_⟩
  · have hδ := gronwallDeviationBound_sim_le hτ
    have hsq : 0 ≤ τ ^ 2 := sq_nonneg τ
    simp only [diSafeBarrier_apply, diNominalFlow_apply_zero, diSimInitState,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · have hδ := gronwallDeviationBound_sim_le ⟨by norm_num, le_rfl⟩
    simp only [diRobustBackupBarrier_apply, diNominalFlow_apply_zero, diNominalFlow_apply_one,
      diSimInitState, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      le_min_iff]
    constructor <;> linarith

/-- **Guaranteed Disturbed Backup Safety from `diSimInitState`**: every piecewise-continuous
disturbance `d` with `‖d t‖ ≤ 0.08` and every piecewise ODE solution `γ` of
`diClosedLoopField + d` starting at `diSimInitState = [-1.6, 0]ᵀ` remains inside both
`robustDisturbedBackupSet` and the safe set `superlevelSet univ diSafeBarrier` for all
`ϑ ∈ Icc 0 T_sim`. -/
theorem diSimInitState_trajectory_safe {T_sim : ℝ} {d : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd : IsPiecewiseContinuousVec d) (hd_bd : ∀ t, ‖d t‖ ≤ 0.08)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPiecewiseODESolOn diClosedLoopField d univ diSimInitState 0 T_sim γ) :
    ∀ ϑ ∈ Icc 0 T_sim,
      γ ϑ ∈ robustDisturbedBackupSet univ diSafeBarrier (diRobustBackupBarrier 0.08) 1.25 0.08
          diClosedLoopField ∧
        γ ϑ ∈ superlevelSet univ diSafeBarrier := by
  refine robustDisturbedBackupSet_invariant_from_tightenedBackupSet
    (by norm_num : (0 : ℝ) ≤ 1.25) (by norm_num : (0 : ℝ) ≤ 0.08) Subset.rfl
    (superlevelSet_diRobustBackupBarrier_subset_safe (by norm_num : (0 : ℝ) ≤ 0.08))
    lipschitzWith_diSafeBarrier.lipschitzOnWith
    (lipschitzWith_diRobustBackupBarrier 0.08).lipschitzOnWith
    (fun _ _ _ _ ↦ mem_univ _)
    (fun x _ d' _ hd'_bd γ' hγ' τ hτ ↦ ⟨mem_univ _, by
      simpa only [NNReal.coe_one] using norm_sub_le_gronwallDeviationBound
        lipschitzWith_diClosedLoopField (fun t _ ↦ hd'_bd t)
        (isPiecewiseODESolOn_diNominalFlow (by norm_num : (0 : ℝ) ≤ 1.25) x) hγ' τ hτ⟩)
    (fun τ _ ↦ by simp) (by simp)
    (isRobustBackupInvariant_diRobustBackupBarrier (by norm_num) (by norm_num))
    (fun y _ ↦ ⟨fun s ↦ diNominalFlow s y,
      isPiecewiseODESolOn_diNominalFlow (by norm_num : (0 : ℝ) ≤ 1.25) y⟩)
    diSimInitState_mem_tightenedBackupSet hd hd_bd hγ

end SimulationWitness

end Papers.arxiv_2409_07700

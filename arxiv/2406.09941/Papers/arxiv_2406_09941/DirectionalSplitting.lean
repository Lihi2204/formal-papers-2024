module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2406_09941.PhysicalSplitting

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Physical-Frame 1-D Directional Splitting and Gyro-Shear Phase Error (`arXiv:2406.09941`)

Formalizes the physical-frame 1-D directional spatial shifts and velocity Lorentz shears, exact
density invariance under 1-D velocity shears, spatial commutativity and reduction of the 12-stage
directional Strang propagator to 9 stages, non-commutativity of $v_x, v_y$ shears, and the
angular-velocity excess of the symmetric gyro-shear matrix `physGyroShearMatrix`.

## Main declarations

- `physPosShiftCoeff`, `physVelShiftCoeff`, `physBacktracing_const_integral`,
  `physBacktracing_const_char`, `physPosShiftStep`, `physVelShearStep`,
  `physVelShearStep_integral_eq`, `physPosShiftStep_comm`.
- `physDirectionalStrang12`, `physDirectionalStrang9`,
  `physDirectionalStrang12_eq_physDirectionalStrang9`, `physVelShearStep_zero_one_noncomm`.
- `physGyroShearMatrix`, `physGyroShearLin`, `det_physGyroShearMatrix`,
  `trace_physGyroShearMatrix`, `trace_physGyroShearMatrix_lt_cyclotronRotMatrix`,
  `trace_physGyroShearMatrix_ne_cyclotronRotMatrix`, `physGyroShear_effectiveAngle_gt`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Abstract (lines 155–158),
  Section 1 (lines 220–228), and Section 3.2 (`\label{num:equ:IntegratorVlasovEquation}`,
  `\label{num:equ:BacktracingTrajectory}`, lines 625–664).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

private noncomputable def physEuclidCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
private noncomputable def physBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  PiLp.single 2 i (1 : ℝ)
private lemma physSingle_eq_smul_basis (i : Fin 3) (c : ℝ) :
    (PiLp.single 2 i c : EuclideanSpace ℝ (Fin 3)) = c • physBasisVec i := by
  ext k; by_cases hk : k = i <;> simp [physBasisVec, hk]

/-! ### 3. 1-D Directional Shifts, Spatial Commutativity, 12-to-9 Reduction, and Gyro-Shear -/
/-- Directional 1-D spatial advection shift coefficient `c_{x_i}(v) = v_i`. -/
def physPosShiftCoeff (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ := v i
theorem physPosShiftCoeff_def (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    physPosShiftCoeff v i = v i := rfl
@[simp, grind =] theorem physPosShiftCoeff_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    physPosShiftCoeff v i = v i := rfl
/-- Directional 1-D velocity Lorentz advection shift coefficients:
`c_{v_x} = qm E_x(x) + qm v_y B₀`, `c_{v_y} = qm E_y(x) - qm v_x B₀`, `c_{v_z} = qm E_z(x)`. -/
def physVelShiftCoeff (qm B₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : ℝ :=
  match j with
  | 0 => qm * E x 0 + qm * v 1 * B₀
  | 1 => qm * E x 1 - qm * v 0 * B₀
  | 2 => qm * E x 2
theorem physVelShiftCoeff_def (qm B₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    physVelShiftCoeff qm B₀ E x v j = match j with
      | 0 => qm * E x 0 + qm * v 1 * B₀ | 1 => qm * E x 1 - qm * v 0 * B₀ | 2 => qm * E x 2 := rfl
@[simp, grind =] theorem physVelShiftCoeff_zero (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShiftCoeff qm B₀ E x v 0 = qm * E x 0 + qm * v 1 * B₀ := rfl
@[simp, grind =] theorem physVelShiftCoeff_one (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShiftCoeff qm B₀ E x v 1 = qm * E x 1 - qm * v 0 * B₀ := rfl
@[simp, grind =] theorem physVelShiftCoeff_two (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShiftCoeff qm B₀ E x v 2 = qm * E x 2 := rfl
/-- Exact agreement of `physVelShiftCoeff` with `(qm • (E(x) + v × (B₀ e_z)))_j`. -/
theorem physVelShiftCoeff_eq_lorentz (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    physVelShiftCoeff qm B₀ E x v j = (qm • (E x + euclidCross v (zAxisVec B₀))) j := by
  fin_cases j <;> simp <;> ring
@[simp] theorem physVelShiftCoeff_add_single_self (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (a s : ℝ) :
    physVelShiftCoeff qm B₀ E x (v + a • PiLp.single 2 j s) j =
      physVelShiftCoeff qm B₀ E x v j := by fin_cases j <;> simp
@[simp] theorem physVelShiftCoeff_sub_single_self (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (a s : ℝ) :
    physVelShiftCoeff qm B₀ E x (v - a • PiLp.single 2 j s) j =
      physVelShiftCoeff qm B₀ E x v j := by
  rw [sub_eq_add_neg, ← neg_smul, physVelShiftCoeff_add_single_self]
/-- Constant-coefficient 1-D backtracing integral identity
`y + ∫_{t₀ + h}^{t₀} c dt = y - h * c`. -/
theorem physBacktracing_const_integral (y t₀ h c : ℝ) :
    y + ∫ _ in (t₀ + h)..t₀, c = y - h * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring
/-- Characteristic ODE version of `physBacktracing_const_integral`: `Y t₀ = y - h * c`. -/
theorem physBacktracing_const_char {Y : ℝ → ℝ} {y t₀ h c : ℝ}
    (hY : ∀ t ∈ uIcc (t₀ + h) t₀, HasDerivAt Y c t) (hy : Y (t₀ + h) = y) :
    Y t₀ = y - h * c := by
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hY continuousOn_const.intervalIntegrable
  rw [intervalIntegral.integral_const, smul_eq_mul, hy] at hftc; linarith
/-- 1-D directional spatial autonomous vector field along coordinate `i`. -/
noncomputable def physPosDirAutoField (i : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (PiLp.single 2 i (physPosShiftCoeff z.2 i), 0)
theorem physPosDirAutoField_def (i : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physPosDirAutoField i z = (PiLp.single 2 i (physPosShiftCoeff z.2 i), 0) := rfl
/-- 1-D directional velocity autonomous vector field along coordinate `j`. -/
noncomputable def physVelDirAutoField (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (0, PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j))
theorem physVelDirAutoField_def (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelDirAutoField qm B₀ E j z =
      (0, PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j)) := rfl
/-- Sum of the three 1-D spatial directional fields recovers `physSpatialAutoField`. -/
theorem sum_physPosDirAutoField :
    ∑ i : Fin 3, physPosDirAutoField i = physSpatialAutoField := by
  ext z : 1
  rw [Finset.sum_apply, Fin.sum_univ_three]
  refine Prod.ext ?_ ?_
  · ext k; fin_cases k <;> simp [physPosDirAutoField_def]
  · simp [physPosDirAutoField_def]
/-- Sum of the three 1-D velocity directional fields recovers
`physVelocityAutoField qm (qm * B₀) E`. -/
theorem sum_physVelDirAutoField (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, physVelDirAutoField qm B₀ E j = physVelocityAutoField qm (qm * B₀) E := by
  ext z : 1
  rw [Finset.sum_apply, Fin.sum_univ_three]
  refine Prod.ext ?_ ?_
  · simp [physVelDirAutoField_def]
  · ext k; fin_cases k <;> simp [physVelDirAutoField_def] <;> ring
/-- Exact 1-D forward spatial directional flow `(t, (x, v)) ↦ (x + t v_i e_i, v)`. -/
noncomputable def physPosDirFlow (i : Fin 3) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun t z := (z.1 + t • PiLp.single 2 i (physPosShiftCoeff z.2 i), z.2)
  cont' := by
    let P := ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    have hc : Continuous (fun p : P ↦ p.1 * p.2.2 i) :=
      continuous_fst.mul ((physEuclidCoord i).continuous.comp (continuous_snd.comp continuous_snd))
    have hshift : Continuous (fun p : P ↦
        p.1 • (PiLp.single 2 i (physPosShiftCoeff p.2.2 i) : EuclideanSpace ℝ (Fin 3))) := by
      have heq : (fun p : P ↦
          p.1 • (PiLp.single 2 i (physPosShiftCoeff p.2.2 i) : EuclideanSpace ℝ (Fin 3))) =
          fun p : P ↦ (p.1 * p.2.2 i) • physBasisVec i := by
        funext p; rw [physSingle_eq_smul_basis, smul_smul]; rfl
      rw [heq]; exact hc.smul continuous_const
    exact ((continuous_fst.comp continuous_snd).add hshift).prodMk
      (continuous_snd.comp continuous_snd)
  map_add' t₁ t₂ z := by
    refine Prod.ext ?_ rfl
    rw [add_smul, add_assoc]; simp only [add_right_inj]
    rw [add_comm (t₂ • _), ← add_smul, add_comm t₁ t₂]
  map_zero' z := by ext <;> simp
@[simp, grind =] theorem physPosDirFlow_apply (i : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physPosDirFlow i t z = (z.1 + t • PiLp.single 2 i (physPosShiftCoeff z.2 i), z.2) := rfl
/-- Exact 1-D forward velocity directional propagator
`(t, (x, v)) ↦ (x, v + t c_{v_j}(x, v) e_j)`. -/
noncomputable def physVelDirProp (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, z.2 + t • PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j))
@[simp, grind =] theorem physVelDirProp_apply (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelDirProp qm B₀ E j t z =
      (z.1, z.2 + t • PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j)) := rfl
/-- Zero-step evaluation of `physVelDirProp`. -/
theorem physVelDirProp_zero (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelDirProp qm B₀ E j 0 z = z := by ext <;> simp
/-- Exact additive group law for `physVelDirProp` along each velocity coordinate `j`. -/
theorem physVelDirProp_add (qm B₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (t₁ t₂ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelDirProp qm B₀ E j (t₁ + t₂) z =
      physVelDirProp qm B₀ E j t₁ (physVelDirProp qm B₀ E j t₂ z) := by
  refine Prod.ext rfl ?_
  simp only [physVelDirProp_apply, physVelShiftCoeff_add_single_self]
  rw [add_smul, add_assoc]; simp only [add_right_inj]
  rw [add_comm (t₂ • _), ← add_smul, add_comm t₁ t₂]
/-- Every trajectory of `physVelDirProp` solves the 1-D directional velocity ODE exactly. -/
theorem hasDerivAt_physVelDirProp (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ physVelDirProp qm B₀ E j s z)
      (physVelDirAutoField qm B₀ E j (physVelDirProp qm B₀ E j t z)) t := by
  have hv : HasDerivAt
      (fun s : ℝ ↦ z.2 + s • PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j))
      (PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j)) t := by
    simpa using ((hasDerivAt_id t).smul_const
      (PiLp.single 2 j (physVelShiftCoeff qm B₀ E z.1 z.2 j))).const_add z.2
  refine ((hasDerivAt_const t z.1).prodMk hv).congr_deriv ?_; simp [physVelDirAutoField_def]
/-- 1-D semi-Lagrangian spatial shift step `f(x, v) ↦ f(x - τ c_{x_i}(v) e_i, v)`. -/
noncomputable def physPosShiftStep (i : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (x - τ • PiLp.single 2 i (physPosShiftCoeff v i)) v
theorem physPosShiftStep_def (i : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physPosShiftStep i τ f x v = f (x - τ • PiLp.single 2 i (physPosShiftCoeff v i)) v := rfl
@[simp, grind =] theorem physPosShiftStep_apply (i : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physPosShiftStep i τ f x v = f (x - τ • PiLp.single 2 i (physPosShiftCoeff v i)) v := rfl
/-- 1-D semi-Lagrangian velocity shear step `f(x, v) ↦ f(x, v - τ c_{v_j}(x, v) e_j)`. -/
noncomputable def physVelShearStep (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (τ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f x (v - τ • PiLp.single 2 j (physVelShiftCoeff qm B₀ E x v j))
theorem physVelShearStep_def (qm B₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (τ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShearStep qm B₀ E j τ f x v =
      f x (v - τ • PiLp.single 2 j (physVelShiftCoeff qm B₀ E x v j)) := rfl
@[simp, grind =] theorem physVelShearStep_apply (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShearStep qm B₀ E j τ f x v =
      f x (v - τ • PiLp.single 2 j (physVelShiftCoeff qm B₀ E x v j)) := rfl
/-- Bridge between `physPosShiftStep i h` and `flowPullback (physPosDirFlow i) (-h)`. -/
theorem physPosShiftStep_eq_flowPullback (i : Fin 3) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physPosShiftStep i h f x v =
      flowPullback (physPosDirFlow i) (-h) (Function.uncurry f) (x, v) := by
  rw [physPosShiftStep_apply, flowPullback_apply, physPosDirFlow_apply,
    Function.uncurry_apply_pair, neg_smul, sub_eq_add_neg]
/-- Bridge between `physVelShearStep qm B₀ E j h` and
`flowPullback (physVelDirProp qm B₀ E j) (-h)`. -/
theorem physVelShearStep_eq_flowPullback (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShearStep qm B₀ E j h f x v =
      flowPullback (physVelDirProp qm B₀ E j) (-h) (Function.uncurry f) (x, v) := by
  rw [physVelShearStep_apply, flowPullback_apply, physVelDirProp_apply,
    Function.uncurry_apply_pair, neg_smul, sub_eq_add_neg]
/-- Coordinate velocity shear map `v ↦ v - τ c_{v_j}(x, v) e_j` at fixed position `x`. -/
noncomputable def physVelShearMap (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (τ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v - τ • PiLp.single 2 j (physVelShiftCoeff qm B₀ E x v j)
theorem physVelShearMap_def (qm B₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (τ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShearMap qm B₀ E j τ x v =
      v - τ • PiLp.single 2 j (physVelShiftCoeff qm B₀ E x v j) := rfl
@[simp] theorem physVelShearMap_neg_comp (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelShearMap qm B₀ E j (-τ) x (physVelShearMap qm B₀ E j τ x v) = v := by
  simp [physVelShearMap_def, neg_smul]
private lemma continuous_physVelShearMap (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Continuous (physVelShearMap qm B₀ E j τ x) := by
  have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
      τ * physVelShiftCoeff qm B₀ E x v j) := by
    fin_cases j
    · exact continuous_const.mul (continuous_const.add
        ((continuous_const.mul (physEuclidCoord 1).continuous).mul continuous_const))
    · exact continuous_const.mul (continuous_const.sub
        ((continuous_const.mul (physEuclidCoord 0).continuous).mul continuous_const))
    · exact continuous_const.mul continuous_const
  have heq : physVelShearMap qm B₀ E j τ x =
      fun v ↦ v - (τ * physVelShiftCoeff qm B₀ E x v j) • physBasisVec j := by
    funext v; rw [physVelShearMap_def, physSingle_eq_smul_basis, smul_smul]
  rw [heq]; exact continuous_id.sub (hc.smul continuous_const)
private noncomputable def physVelShearMeasurableEquiv (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) where
  toFun := physVelShearMap qm B₀ E j τ x
  invFun := physVelShearMap qm B₀ E j (-τ) x
  left_inv v := physVelShearMap_neg_comp qm B₀ E j τ x v
  right_inv v := by simpa using physVelShearMap_neg_comp qm B₀ E j (-τ) x v
  measurable_toFun := (continuous_physVelShearMap qm B₀ E j τ x).measurable
  measurable_invFun := (continuous_physVelShearMap qm B₀ E j (-τ) x).measurable
/-- Every 1-D directional velocity shear `physVelShearMap` preserves 3-D Lebesgue measure `volume`
as an affine transvection along coordinate `j`. -/
theorem measurePreserving_physVelShearMap (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (physVelShearMap qm B₀ E j τ x) volume volume := by
  let toE := PiLp.volume_preserving_toLp (Fin 3); let ofE := PiLp.volume_preserving_ofLp (Fin 3)
  fin_cases j
  · let tr : Matrix.TransvectionStruct (Fin 3) ℝ := ⟨0, 1, by decide, -τ * qm * B₀⟩
    let c₀ : Fin 3 → ℝ := Pi.single 0 (-τ * qm * E x 0)
    let sh : (Fin 3 → ℝ) → (Fin 3 → ℝ) := (fun w ↦ w + c₀) ∘ Matrix.toLin' tr.toMatrix
    have hsh : MeasurePreserving sh volume volume :=
      (measurePreserving_add_right volume c₀).comp (Real.volume_preserving_transvectionStruct tr)
    have heq : physVelShearMap qm B₀ E (0 : Fin 3) τ x =
        (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘ sh ∘ (@WithLp.ofLp 2 (Fin 3 → ℝ)) := by
      ext v k; fin_cases k <;>
        simp [physVelShearMap_def, sh, c₀, tr, Matrix.transvection, Matrix.single_mulVec]
      ring
    change MeasurePreserving (physVelShearMap qm B₀ E (0 : Fin 3) τ x) volume volume
    rw [heq]; exact toE.comp (hsh.comp ofE)
  · let tr : Matrix.TransvectionStruct (Fin 3) ℝ := ⟨1, 0, by decide, τ * qm * B₀⟩
    let c₁ : Fin 3 → ℝ := Pi.single 1 (-τ * qm * E x 1)
    let sh : (Fin 3 → ℝ) → (Fin 3 → ℝ) := (fun w ↦ w + c₁) ∘ Matrix.toLin' tr.toMatrix
    have hsh : MeasurePreserving sh volume volume :=
      (measurePreserving_add_right volume c₁).comp (Real.volume_preserving_transvectionStruct tr)
    have heq : physVelShearMap qm B₀ E (1 : Fin 3) τ x =
        (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘ sh ∘ (@WithLp.ofLp 2 (Fin 3 → ℝ)) := by
      ext v k; fin_cases k <;>
        simp [physVelShearMap_def, sh, c₁, tr, Matrix.transvection, Matrix.single_mulVec]
      ring
    change MeasurePreserving (physVelShearMap qm B₀ E (1 : Fin 3) τ x) volume volume
    rw [heq]; exact toE.comp (hsh.comp ofE)
  · have heq : physVelShearMap qm B₀ E (2 : Fin 3) τ x =
        fun v ↦ v + (-τ) • PiLp.single 2 (2 : Fin 3) (qm * E x 2) := by
      ext v k; simp [physVelShearMap_def, sub_eq_add_neg, neg_smul]
    change MeasurePreserving (physVelShearMap qm B₀ E (2 : Fin 3) τ x) volume volume
    rw [heq]; exact measurePreserving_add_right volume _
/-- Velocity integrability is preserved identically by every 1-D velocity shear step. -/
theorem integrable_physVelShearStep_iff (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v ↦ physVelShearStep qm B₀ E j τ f x v) ↔ Integrable (f x) := by
  have heq : (fun v ↦ physVelShearStep qm B₀ E j τ f x v) =
      (f x) ∘ ⇑(physVelShearMeasurableEquiv qm B₀ E j τ x) := rfl
  rw [heq]
  have hmp : MeasurePreserving (physVelShearMeasurableEquiv qm B₀ E j τ x) volume volume :=
    measurePreserving_physVelShearMap qm B₀ E j τ x
  exact hmp.integrable_comp_emb (physVelShearMeasurableEquiv qm B₀ E j τ x).measurableEmbedding
/-- Exact velocity-integral (`particleDensity`) invariance for every 1-D velocity shear step. -/
theorem physVelShearStep_integral_eq (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, physVelShearStep qm B₀ E j τ f x v) = ∫ v, f x v := by
  have hmp : MeasurePreserving (physVelShearMeasurableEquiv qm B₀ E j τ x) volume volume :=
    measurePreserving_physVelShearMap qm B₀ E j τ x
  exact hmp.integral_comp' (f x)
@[simp] theorem physPosShiftStep_zero (i : Fin 3)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physPosShiftStep i 0 f = f := by ext x v; simp
/-- Additivity of 1-D spatial shift steps along the same axis `i`. -/
theorem physPosShiftStep_add (i : Fin 3) (τ₁ τ₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physPosShiftStep i τ₁ (physPosShiftStep i τ₂ f) = physPosShiftStep i (τ₁ + τ₂) f := by
  ext x v; simp only [physPosShiftStep_apply]; congr 1
  rw [sub_sub, ← add_smul, add_comm τ₁ τ₂]
/-- Pairwise commutativity of 1-D directional spatial shift operators `physPosShiftStep`. -/
theorem physPosShiftStep_comm (i₁ i₂ : Fin 3) (τ₁ τ₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physPosShiftStep i₁ τ₁ (physPosShiftStep i₂ τ₂ f) =
      physPosShiftStep i₂ τ₂ (physPosShiftStep i₁ τ₁ f) := by
  ext x v; simp only [physPosShiftStep_apply]; congr 1; rw [sub_right_comm]
/-- Composing the three 1-D spatial shifts along `0, 1, 2` (in either order) equals the full 3-D
spatial free-streaming backtrace `f (x - h • v) v`. -/
theorem physPosShiftStep_comp_three (h : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physPosShiftStep 0 h (physPosShiftStep 1 h (physPosShiftStep 2 h f)) x v = f (x - h • v) v ∧
      physPosShiftStep 2 h (physPosShiftStep 1 h (physPosShiftStep 0 h f)) x v =
        f (x - h • v) v := by
  have hvec1 : x - h • PiLp.single 2 (0 : Fin 3) (v 0) - h • PiLp.single 2 (1 : Fin 3) (v 1) -
      h • PiLp.single 2 (2 : Fin 3) (v 2) = x - h • v := by
    ext k; fin_cases k <;> simp [sub_eq_add_neg]
  have hvec2 : x - h • PiLp.single 2 (2 : Fin 3) (v 2) - h • PiLp.single 2 (1 : Fin 3) (v 1) -
      h • PiLp.single 2 (0 : Fin 3) (v 0) = x - h • v := by
    ext k; fin_cases k <;> simp [sub_eq_add_neg]
  exact ⟨by simp only [physPosShiftStep_apply, physPosShiftCoeff_apply, hvec1],
    by simp only [physPosShiftStep_apply, physPosShiftCoeff_apply, hvec2]⟩
@[simp] theorem physVelShearStep_zero (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physVelShearStep qm B₀ E j 0 f = f := by ext x v; simp
/-- Additivity of 1-D velocity shear steps along the same axis `j`. -/
theorem physVelShearStep_add (qm B₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (τ₁ τ₂ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physVelShearStep qm B₀ E j τ₁ (physVelShearStep qm B₀ E j τ₂ f) =
      physVelShearStep qm B₀ E j (τ₁ + τ₂) f := by
  ext x v; simp only [physVelShearStep_apply, physVelShiftCoeff_sub_single_self]
  congr 1; rw [sub_sub, ← add_smul, add_comm τ₁ τ₂]
/-- Differential operator commutator vanishing
`[A_{x_{i₁}} ∂_{x_{i₁}}, A_{x_{i₂}} ∂_{x_{i₂}}] g = 0` on `C^2` observables (`line 637`). -/
theorem advectionOp_physPosDirAutoField_comm (i₁ i₂ : Fin 3)
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 2 g)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    advectionOp (physPosDirAutoField i₁) (advectionOp (physPosDirAutoField i₂) g) z -
      advectionOp (physPosDirAutoField i₂) (advectionOp (physPosDirAutoField i₁) g) z = 0 := by
  have hAi (i : Fin 3) : ContDiff ℝ 2 (physPosDirAutoField i) := by
    have hsing : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (p.2 i) • physBasisVec i) :=
      ((physEuclidCoord i).contDiff.comp contDiff_snd).smul contDiff_const
    have heq : physPosDirAutoField i = fun p ↦ ((p.2 i) • physBasisVec i, 0) := by
      funext p; rw [physPosDirAutoField_def, physSingle_eq_smul_basis]; rfl
    rw [heq]; exact hsing.prodMk contDiff_const
  have hdA_van (a b : Fin 3) :
      fderiv ℝ (physPosDirAutoField b) z (physPosDirAutoField a z) = 0 := by
    have hconst : (fun x ↦ physPosDirAutoField b (x, z.2)) =
        fun _ ↦ physPosDirAutoField b z := rfl
    have hcomp := (((hAi b).differentiable (by decide) z).hasFDerivAt).comp z.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    have h0 : HasFDerivAt (fun x ↦ physPosDirAutoField b (x, z.2))
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) z.1 := by
      rw [hconst]; exact hasFDerivAt_const _ _
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _ ↦
      L (PiLp.single 2 a (physPosShiftCoeff z.2 a))) (hcomp.unique h0)
    simpa [physPosDirAutoField_def] using happ
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h12 : advectionOp (physPosDirAutoField i₁) (advectionOp (physPosDirAutoField i₂) g) z =
      fderiv ℝ (fderiv ℝ g) z (physPosDirAutoField i₁ z) (physPosDirAutoField i₂ z) := by
    rw [advectionOp_apply, advectionOp_def,
      (hdg.hasFDerivAt.clm_apply ((hAi i₂).differentiable (by decide) z).hasFDerivAt).fderiv]
    simp [hdA_van]
  have h21 : advectionOp (physPosDirAutoField i₂) (advectionOp (physPosDirAutoField i₁) g) z =
      fderiv ℝ (fderiv ℝ g) z (physPosDirAutoField i₂ z) (physPosDirAutoField i₁ z) := by
    rw [advectionOp_apply, advectionOp_def,
      (hdg.hasFDerivAt.clm_apply ((hAi i₁).differentiable (by decide) z).hasFDerivAt).fderiv]
    simp [hdA_van]
  have hsymm := second_derivative_symmetric
    (fun w ↦ (hg.differentiable (by decide) w).hasFDerivAt) hdg.hasFDerivAt
    (physPosDirAutoField i₁ z) (physPosDirAutoField i₂ z)
  rw [h12, h21, hsymm, sub_self]
/-- Unmerged 12-stage directional physical-frame Strang splitting propagator. -/
noncomputable def physDirectionalStrang12 (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  physVelShearStep qm B₀ E 0 (h / 2) (physVelShearStep qm B₀ E 1 (h / 2)
    (physVelShearStep qm B₀ E 2 (h / 2) (physPosShiftStep 0 (h / 2) (physPosShiftStep 1 (h / 2)
      (physPosShiftStep 2 (h / 2) (physPosShiftStep 2 (h / 2) (physPosShiftStep 1 (h / 2)
        (physPosShiftStep 0 (h / 2) (physVelShearStep qm B₀ E 2 (h / 2)
          (physVelShearStep qm B₀ E 1 (h / 2) (physVelShearStep qm B₀ E 0 (h / 2) f₀)))))))))))
theorem physDirectionalStrang12_def (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physDirectionalStrang12 qm B₀ E h f₀ =
      physVelShearStep qm B₀ E 0 (h / 2) (physVelShearStep qm B₀ E 1 (h / 2)
        (physVelShearStep qm B₀ E 2 (h / 2) (physPosShiftStep 0 (h / 2) (physPosShiftStep 1 (h / 2)
          (physPosShiftStep 2 (h / 2) (physPosShiftStep 2 (h / 2) (physPosShiftStep 1 (h / 2)
            (physPosShiftStep 0 (h / 2) (physVelShearStep qm B₀ E 2 (h / 2)
              (physVelShearStep qm B₀ E 1 (h / 2)
                (physVelShearStep qm B₀ E 0 (h / 2) f₀))))))))))) := rfl
/-- Merged 9-stage directional physical-frame Strang splitting propagator combining adjacent
spatial half-steps along each coordinate axis. -/
noncomputable def physDirectionalStrang9 (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  physVelShearStep qm B₀ E 0 (h / 2) (physVelShearStep qm B₀ E 1 (h / 2)
    (physVelShearStep qm B₀ E 2 (h / 2) (physPosShiftStep 2 h (physPosShiftStep 1 h
      (physPosShiftStep 0 h (physVelShearStep qm B₀ E 2 (h / 2)
        (physVelShearStep qm B₀ E 1 (h / 2) (physVelShearStep qm B₀ E 0 (h / 2) f₀))))))))
theorem physDirectionalStrang9_def (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physDirectionalStrang9 qm B₀ E h f₀ =
      physVelShearStep qm B₀ E 0 (h / 2) (physVelShearStep qm B₀ E 1 (h / 2)
        (physVelShearStep qm B₀ E 2 (h / 2) (physPosShiftStep 2 h (physPosShiftStep 1 h
          (physPosShiftStep 0 h (physVelShearStep qm B₀ E 2 (h / 2)
            (physVelShearStep qm B₀ E 1 (h / 2)
              (physVelShearStep qm B₀ E 0 (h / 2) f₀)))))))) := rfl
/-- Commuting and merging the six half-step spatial shifts in `physDirectionalStrang12` yields
`physDirectionalStrang9` identically in both `(x, y, z)` and `(z, y, x)` spatial orderings. -/
theorem physDirectionalStrang12_eq_physDirectionalStrang9 (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    physDirectionalStrang12 qm B₀ E h f₀ = physDirectionalStrang9 qm B₀ E h f₀ ∧
      physDirectionalStrang9 qm B₀ E h f₀ =
        physVelShearStep qm B₀ E 0 (h / 2) (physVelShearStep qm B₀ E 1 (h / 2)
          (physVelShearStep qm B₀ E 2 (h / 2) (physPosShiftStep 0 h (physPosShiftStep 1 h
            (physPosShiftStep 2 h (physVelShearStep qm B₀ E 2 (h / 2)
              (physVelShearStep qm B₀ E 1 (h / 2)
                (physVelShearStep qm B₀ E 0 (h / 2) f₀)))))))) := by
  let g := physVelShearStep qm B₀ E 2 (h / 2)
    (physVelShearStep qm B₀ E 1 (h / 2) (physVelShearStep qm B₀ E 0 (h / 2) f₀))
  have hmerge : physPosShiftStep 0 (h / 2) (physPosShiftStep 1 (h / 2)
      (physPosShiftStep 2 (h / 2) (physPosShiftStep 2 (h / 2)
        (physPosShiftStep 1 (h / 2) (physPosShiftStep 0 (h / 2) g))))) =
      physPosShiftStep 2 h (physPosShiftStep 1 h (physPosShiftStep 0 h g)) := by
    rw [physPosShiftStep_add 2 (h / 2) (h / 2), add_halves,
      physPosShiftStep_comm 1 2 (h / 2) h, physPosShiftStep_add 1 (h / 2) (h / 2), add_halves,
      physPosShiftStep_comm 0 2 (h / 2) h, physPosShiftStep_comm 0 1 (h / 2) h,
      physPosShiftStep_add 0 (h / 2) (h / 2), add_halves]
  have hord : physPosShiftStep 2 h (physPosShiftStep 1 h (physPosShiftStep 0 h g)) =
      physPosShiftStep 0 h (physPosShiftStep 1 h (physPosShiftStep 2 h g)) := by
    ext x v; rw [(physPosShiftStep_comp_three h g x v).1, (physPosShiftStep_comp_three h g x v).2]
  constructor
  · rw [physDirectionalStrang12_def, physDirectionalStrang9_def]; dsimp only [g] at hmerge
    rw [hmerge]
  · rw [physDirectionalStrang9_def]; dsimp only [g] at hord; rw [hord]
/-- Physical directional velocity shears along `v_x` (`j = 0`) and `v_y` (`j = 1`) fail to commute
for every `E` whenever `qm * B₀ ≠ 0` and `τ ≠ 0`. -/
theorem physVelShearStep_zero_one_noncomm {qm B₀ τ : ℝ} (hω : qm * B₀ ≠ 0) (hτ : τ ≠ 0)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    physVelShearStep qm B₀ E 0 τ ∘ physVelShearStep qm B₀ E 1 τ ≠
      physVelShearStep qm B₀ E 1 τ ∘ physVelShearStep qm B₀ E 0 τ := by
  intro hcomm
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ v ↦ v 0
  let v₀ : EuclideanSpace ℝ (Fin 3) := euclidVec3 ((qm * E 0 1 + 1) / (qm * B₀)) 0 0
  have heval := congrFun (congrFun (congrFun hcomm f) 0) v₀
  simp only [Function.comp_apply, physVelShearStep_apply, physVelShiftCoeff_zero,
    physVelShiftCoeff_one, f] at heval
  have hv₀1 : v₀ 1 = 0 := rfl
  let u₁ := v₀ - τ • PiLp.single 2 (0 : Fin 3) (qm * E 0 0 + qm * v₀ 1 * B₀)
  let u₂ := u₁ - τ • PiLp.single 2 (1 : Fin 3) (qm * E 0 1 - qm * u₁ 0 * B₀)
  let w₁ := v₀ - τ • PiLp.single 2 (1 : Fin 3) (qm * E 0 1 - qm * v₀ 0 * B₀)
  let w₂ := w₁ - τ • PiLp.single 2 (0 : Fin 3) (qm * E 0 0 + qm * w₁ 1 * B₀)
  have heq : u₂ 0 = w₂ 0 := heval
  have hu₂ : u₂ 0 = v₀ 0 - τ * (qm * E 0 0 + qm * v₀ 1 * B₀) := by simp [u₂, u₁]
  have hw₁_0 : w₁ 0 = v₀ 0 := by simp [w₁]
  have hw₁_1 : w₁ 1 = v₀ 1 - τ * (qm * E 0 1 - qm * v₀ 0 * B₀) := by simp [w₁]
  have hw₂ : w₂ 0 = w₁ 0 - τ * (qm * E 0 0 + qm * w₁ 1 * B₀) := by simp [w₂]
  have hv₀_0 : qm * E 0 1 - qm * v₀ 0 * B₀ = -1 := by
    simp only [v₀, euclidVec3_apply_zero]
    have hmul : qm * ((qm * E 0 1 + 1) / (qm * B₀)) * B₀ =
        (qm * B₀) * ((qm * E 0 1 + 1) / (qm * B₀)) := by ring
    rw [hmul, mul_div_cancel₀ _ hω]; ring
  rw [hu₂, hw₂, hw₁_0, hw₁_1, hv₀1, hv₀_0] at heq
  exact mul_ne_zero (pow_ne_zero 2 hτ) hω (by linarith)
/-- Matrix of one symmetric directional gyro-shear step on `(v_x, v_y, v_z)` for `E = 0` and
cyclotron frequency `ω = qm * B₀` (`v_x (h/2) → v_y (h) → v_x (h/2)`). -/
noncomputable def physGyroShearMatrix (ω h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - (ω * h) ^ 2 / 2, -(ω * h) * (1 - (ω * h) ^ 2 / 4), 0],
      ![ω * h, 1 - (ω * h) ^ 2 / 2, 0], ![0, 0, 1]]
theorem physGyroShearMatrix_def (ω h : ℝ) :
    physGyroShearMatrix ω h = Matrix.of
      ![![1 - (ω * h) ^ 2 / 2, -(ω * h) * (1 - (ω * h) ^ 2 / 4), 0],
        ![ω * h, 1 - (ω * h) ^ 2 / 2, 0], ![0, 0, 1]] := rfl
/-- Linear map on `EuclideanSpace ℝ (Fin 3)` realizing the 1-step symmetric directional gyro-shear
(`vx ↦ vx - (h/2) ω vy`, `vy ↦ vy + h ω vx'`, `vx' ↦ vx' - (h/2) ω vy'`). -/
noncomputable def physGyroShearLin (ω h : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v :=
    let vx1 := v 0 - (h / 2) * ω * v 1; let vy1 := v 1 + h * ω * vx1
    euclidVec3 (vx1 - (h / 2) * ω * vy1) vy1 (v 2)
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
theorem physGyroShearLin_apply (ω h : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    physGyroShearLin ω h v = euclidVec3
      ((v 0 - (h / 2) * ω * v 1) - (h / 2) * ω * (v 1 + h * ω * (v 0 - (h / 2) * ω * v 1)))
      (v 1 + h * ω * (v 0 - (h / 2) * ω * v 1)) (v 2) := rfl
/-- Bridge between `physGyroShearLin` and `physGyroShearMatrix`. -/
theorem ofLp_physGyroShearLin (ω h : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (physGyroShearLin ω h v).ofLp = (physGyroShearMatrix ω h).mulVec v.ofLp := by
  ext i; fin_cases i <;>
    simp [physGyroShearLin_apply, physGyroShearMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring
/-- For `E = 0` and any spatially uniform `f₀`, one step of `physDirectionalStrang9` evaluates
`f₀` at `physGyroShearLin (qm * B₀) h v`. -/
theorem physDirectionalStrang9_zero_field_spatially_uniform (qm B₀ h : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hunif : ∀ x₁ x₂ v, f₀ x₁ v = f₀ x₂ v) (x v : EuclideanSpace ℝ (Fin 3)) :
    physDirectionalStrang9 qm B₀ 0 h f₀ x v = f₀ x (physGyroShearLin (qm * B₀) h v) := by
  have hpos (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
      (hg : ∀ x₁ x₂ w, g x₁ w = g x₂ w) :
      physPosShiftStep 2 h (physPosShiftStep 1 h (physPosShiftStep 0 h g)) = g := by
    ext y w; rw [(physPosShiftStep_comp_three h g y w).2]; exact hg _ _ _
  let g₃ := physVelShearStep qm B₀ 0 2 (h / 2)
    (physVelShearStep qm B₀ 0 1 (h / 2) (physVelShearStep qm B₀ 0 0 (h / 2) f₀))
  have hg₃_unif : ∀ x₁ x₂ w, g₃ x₁ w = g₃ x₂ w := fun x₁ x₂ w ↦ by
    simp only [g₃, physVelShearStep_apply, physVelShiftCoeff_two, physVelShiftCoeff_one,
      physVelShiftCoeff_zero, Pi.zero_apply]
    exact hunif x₁ x₂ _
  have hvz (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
      physVelShearStep qm B₀ 0 2 (h / 2) g = g := by ext y w; simp [PiLp.single]
  rw [physDirectionalStrang9_def]
  change physVelShearStep qm B₀ 0 0 (h / 2) (physVelShearStep qm B₀ 0 1 (h / 2)
    (physVelShearStep qm B₀ 0 2 (h / 2)
      (physPosShiftStep 2 h (physPosShiftStep 1 h (physPosShiftStep 0 h g₃))))) x v = _
  rw [hpos g₃ hg₃_unif, hvz]; dsimp only [g₃]
  rw [hvz, physVelShearStep_add qm B₀ 0 1 (h / 2) (h / 2), add_halves]
  simp only [physVelShearStep_apply, physVelShiftCoeff_zero, physVelShiftCoeff_one, Pi.zero_apply]
  congr 1; ext i; fin_cases i <;> simp [physGyroShearLin_apply] <;> ring
/-- Exact determinant `det (physGyroShearMatrix ω h) = 1`. -/
@[simp] theorem det_physGyroShearMatrix (ω h : ℝ) : (physGyroShearMatrix ω h).det = 1 := by
  rw [Matrix.det_fin_three]; simp [physGyroShearMatrix_def]; ring
/-- Exact trace `trace (physGyroShearMatrix ω h) = 3 - (ω * h) ^ 2`. -/
@[simp] theorem trace_physGyroShearMatrix (ω h : ℝ) :
    (physGyroShearMatrix ω h).trace = 3 - (ω * h) ^ 2 := by
  simp [Matrix.trace, Fin.sum_univ_three, physGyroShearMatrix_def]; ring
/-- Strict trace defect of physical directional velocity splitting: for every `ω * h ≠ 0`,
`trace (physGyroShearMatrix ω h) = 3 - (ω * h) ^ 2 < 1 + 2 cos(ω h) = trace D_ω(±h)`. -/
theorem trace_physGyroShearMatrix_lt_cyclotronRotMatrix {ω h : ℝ} (hωh : ω * h ≠ 0) :
    (cyclotronRotMatrix ω (-h)).trace = 1 + 2 * Real.cos (ω * h) ∧
      (cyclotronRotMatrix ω h).trace = 1 + 2 * Real.cos (ω * h) ∧
      (physGyroShearMatrix ω h).trace < (cyclotronRotMatrix ω (-h)).trace ∧
      (physGyroShearMatrix ω h).trace < (cyclotronRotMatrix ω h).trace := by
  have htr_neg : (cyclotronRotMatrix ω (-h)).trace = 1 + 2 * Real.cos (ω * h) := by
    simp [Matrix.trace, Fin.sum_univ_three, cyclotronRotMatrix_def]; ring
  have htr_pos : (cyclotronRotMatrix ω h).trace = 1 + 2 * Real.cos (ω * h) := by
    simp [Matrix.trace, Fin.sum_univ_three, cyclotronRotMatrix_def]; ring
  have hcos := Real.one_sub_sq_div_two_lt_cos hωh
  refine ⟨htr_neg, htr_pos, ?_, ?_⟩
  · rw [trace_physGyroShearMatrix, htr_neg]; linarith
  · rw [trace_physGyroShearMatrix, htr_pos]; linarith
/-- Angular-velocity trace mismatch (`3 - (ω * h)^2 ≠ trace (cyclotronRotMatrix ω (-h))`) on the
elliptic gyro-shear stability window `0 < |ω * h| ≤ 2` (`-1 ≤ 3 - (ω * h)^2 < 3`), proving
directional splitting yields the wrong angular velocity. -/
theorem trace_physGyroShearMatrix_ne_cyclotronRotMatrix {ω h : ℝ} (hpos : 0 < |ω * h|)
    (hle : |ω * h| ≤ 2) :
    -1 ≤ 3 - (ω * h) ^ 2 ∧
      3 - (ω * h) ^ 2 ≠ (cyclotronRotMatrix ω (-h)).trace ∧
      physGyroShearMatrix ω h ≠ cyclotronRotMatrix ω (-h) ∧
      physGyroShearMatrix ω h ≠ cyclotronRotMatrix ω h := by
  have hsq_le : (ω * h) ^ 2 ≤ 4 := by
    have h1 : |ω * h| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at h1; linarith
  obtain ⟨_, _, hlt_neg, hlt_pos⟩ :=
    trace_physGyroShearMatrix_lt_cyclotronRotMatrix (abs_pos.mp hpos)
  exact ⟨by linarith, fun hEq ↦ hlt_neg.ne ((trace_physGyroShearMatrix ω h).trans hEq),
    fun hM ↦ hlt_neg.ne (congrArg Matrix.trace hM),
    fun hM ↦ hlt_pos.ne (congrArg Matrix.trace hM)⟩
/-- Effective discrete rotation angle defect on `0 < |ω * h| ≤ 2`:
`1 - (ω * h)^2 / 2 ∈ [-1, 1)` and `|ω * h| < arccos(1 - (ω * h)^2 / 2)`. -/
theorem physGyroShear_effectiveAngle_gt {ω h : ℝ} (hpos : 0 < |ω * h|) (hle : |ω * h| ≤ 2) :
    -1 ≤ 1 - (ω * h) ^ 2 / 2 ∧ 1 - (ω * h) ^ 2 / 2 < 1 ∧
      |ω * h| < Real.arccos (1 - (ω * h) ^ 2 / 2) := by
  have hsq_le : (ω * h) ^ 2 ≤ 4 := by
    have h1 : |ω * h| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at h1; linarith
  have hsq_pos : 0 < (ω * h) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hpos)
  refine ⟨by linarith, by linarith, ?_⟩
  have hcos_lt : 1 - |ω * h| ^ 2 / 2 < Real.cos |ω * h| := Real.one_sub_sq_div_two_lt_cos hpos.ne'
  rw [sq_abs] at hcos_lt
  have harc := Real.arccos_lt_arccos (by linarith) hcos_lt (Real.cos_le_one |ω * h|)
  rwa [Real.arccos_cos (abs_nonneg _) (hle.trans Real.two_le_pi)] at harc

end Papers.arxiv_2406_09941

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyue Wang, Anthony Bloch, "Learning
   Nonholonomic Dynamics with Constraint Discovery", arXiv:2410.15201 (v1),
   https://arxiv.org/abs/2410.15201. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15201.EhresmannAndConstraints
public import Papers.arxiv_2410_15201.HamelFormalism
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Rolling Disk Dynamics on `ℝ × SE(2)` and Appendix C Momentum Equations

This module formalizes Section 5 (`sec:rolling-penny`, `sec:RxSE2`) and Appendix C
(`app:rolling-penny`) of Baiyue Wang and Anthony Bloch, *Learning Nonholonomic Dynamics with
Constraint Discovery* (`arXiv:2410.15201v1`), under standard Lean axioms:

* The Lie group structure `LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ SE2Cover` on the universal cover
  `\widetilde{SE}(2) ≅ ℝ³` (`main.tex:280`) and its homogeneous `3 × 3` matrix representation
  `se2HomMatrix`.
* The left-invariant `SE(2)` vector fields `u₂, u₃, u₄`, the parameterized horizontal vector
  field `\tilde{u}₁` (`main.tex:281-293`), body velocities `ξ`, quasi-velocities `Ω`, the
  velocity decompositions (`appendices.tex:107-118`), and the exact Lie brackets
  (`[u₂, u₃] = -u₄`, `[u₂, u₄] = u₃`, `[u₃, u₄] = 0`, `[u_a, u₁] = 0`, `main.tex:310-311`,
  `appendices.tex:126-132`).
* The rolling disk full and reduced Lagrangians, canonical momenta `p₁, p₂, p₃, p₄` as partial
  derivatives of the reduced Lagrangian (`main.tex:273, 296-305`), the Appendix C momentum
  evolution equations (`appendices.tex:135-139`), an explicit closed-form trajectory family
  (both straight-line `ω_φ = 0` and circular-arc `ω_φ ≠ 0` rolling motions), and pointwise
  identifiability of the ground-truth connection `𝒜` from its horizontal lift (`main.tex:334-337`).

## Source correspondence

* `main.tex:273, 280-313, 334-337`: rolling disk on `ℝ × SE(2)`, Lie algebra frame, reduced
  Lagrangian, momenta, Lie brackets, ground-truth connection, and identifiability.
* `appendices.tex:102-140` (`app:rolling-penny`): horizontal lift `u₁`, quasi-velocity splitting,
  Lie brackets with `u₁`, and Hamel momentum ODEs.

## Source notes

In `main.tex:334`, the third component of the ground-truth connection is printed with a plus sign
`R \sin \varphi`, whereas `appendices.tex:117` has the sign `-R \sin \varphi` consistent with
`\tilde{u}₁ = ∂_θ - \tilde{𝒜}^a u_{1+a}` (`main.tex:290`), `\Omega^a = \xi^a + \tilde{𝒜}^a \dot{θ}`
(`main.tex:292`), and `u₁ = ∂_θ + R \cos \varphi ∂_x + R \sin \varphi ∂_y` (`appendices.tex:103`).
Similarly, in `main.tex:301`, `p₂` prints `mx(x\xi^2 + \xi^3)` for the partial derivative
`∂l/∂ξ¹ = J\xi^1 - my(-y\xi^1 + \xi^2) + mx(x\xi^1 + \xi^3)`. Both formulas are formalized with
their mathematically consistent signs and indices.
-/

@[expose] public section

namespace Papers.arxiv_2410_15201

open Manifold Matrix Set VectorField
open scoped ContDiff Manifold Topology

/-! ### Lie Group Structure on `\widetilde{SE}(2) ≅ ℝ³` (`sec:RxSE2`) -/

section SE2LieGroup

/-- The universal cover `\widetilde{SE}(2) ≅ ℝ × ℝ × ℝ` parameterized by heading angle and
planar translation `(φ, x, y)`. -/
def SE2Cover : Type :=
  ℝ × ℝ × ℝ

instance : TopologicalSpace SE2Cover :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))

instance : ChartedSpace (ℝ × ℝ × ℝ) SE2Cover :=
  chartedSpaceSelf (ℝ × ℝ × ℝ)

instance : One SE2Cover where
  one := (0, 0, 0)

noncomputable instance : Mul SE2Cover where
  mul g₁ g₂ :=
    (g₁.1 + g₂.1,
      g₁.2.1 + Real.cos g₁.1 * g₂.2.1 - Real.sin g₁.1 * g₂.2.2,
      g₁.2.2 + Real.sin g₁.1 * g₂.2.1 + Real.cos g₁.1 * g₂.2.2)

noncomputable instance : Inv SE2Cover where
  inv g :=
    (-g.1,
      -Real.cos g.1 * g.2.1 - Real.sin g.1 * g.2.2,
      Real.sin g.1 * g.2.1 - Real.cos g.1 * g.2.2)

@[simp]
theorem SE2Cover.one_def : (1 : SE2Cover) = (0, 0, 0) :=
  rfl

@[simp]
theorem SE2Cover.mul_def (g₁ g₂ : SE2Cover) :
    g₁ * g₂ =
      (g₁.1 + g₂.1,
        g₁.2.1 + Real.cos g₁.1 * g₂.2.1 - Real.sin g₁.1 * g₂.2.2,
        g₁.2.2 + Real.sin g₁.1 * g₂.2.1 + Real.cos g₁.1 * g₂.2.2) :=
  rfl

@[simp]
theorem SE2Cover.inv_def (g : SE2Cover) :
    g⁻¹ =
      (-g.1,
        -Real.cos g.1 * g.2.1 - Real.sin g.1 * g.2.2,
        Real.sin g.1 * g.2.1 - Real.cos g.1 * g.2.2) :=
  rfl

noncomputable instance : Group SE2Cover where
  mul_assoc g₁ g₂ g₃ := by
    rw [SE2Cover.mul_def, SE2Cover.mul_def, SE2Cover.mul_def, SE2Cover.mul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact add_assoc g₁.1 g₂.1 g₃.1
    · simp only [Real.cos_add, Real.sin_add]
      ring
    · simp only [Real.cos_add, Real.sin_add]
      ring
  one_mul g := by
    rw [SE2Cover.mul_def, SE2Cover.one_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  mul_one g := by
    rw [SE2Cover.mul_def, SE2Cover.one_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  inv_mul_cancel g := by
    rw [SE2Cover.mul_def, SE2Cover.inv_def, SE2Cover.one_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact neg_add_cancel g.1
    · simp only [Real.cos_neg, Real.sin_neg]
      ring
    · simp only [Real.cos_neg, Real.sin_neg]
      ring
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  div a b := a * b⁻¹
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl

private theorem contDiff_se2Mul :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      (p.1.1 + p.2.1,
        p.1.2.1 + Real.cos p.1.1 * p.2.2.1 - Real.sin p.1.1 * p.2.2.2,
        p.1.2.2 + Real.sin p.1.1 * p.2.2.1 + Real.cos p.1.1 * p.2.2.2)) := by
  have hφ₁ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hx₁ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hy₁ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hφ₂ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hx₂ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hy₂ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hcos : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ Real.cos p.1.1) :=
    Real.contDiff_cos.comp hφ₁
  have hsin : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ Real.sin p.1.1) :=
    Real.contDiff_sin.comp hφ₁
  refine (hφ₁.add hφ₂).prodMk ?_
  refine ((hx₁.add (hcos.mul hx₂)).sub (hsin.mul hy₂)).prodMk ?_
  exact (hy₁.add (hsin.mul hx₂)).add (hcos.mul hy₂)

private theorem contDiff_se2Inv :
    ContDiff ℝ ∞ (fun g : ℝ × ℝ × ℝ ↦
      (-g.1,
        -Real.cos g.1 * g.2.1 - Real.sin g.1 * g.2.2,
        Real.sin g.1 * g.2.1 - Real.cos g.1 * g.2.2)) := by
  have hφ : ContDiff ℝ ∞ (fun g : ℝ × ℝ × ℝ ↦ g.1) := contDiff_fst
  have hx : ContDiff ℝ ∞ (fun g : ℝ × ℝ × ℝ ↦ g.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun g : ℝ × ℝ × ℝ ↦ g.2.2) := contDiff_snd.comp contDiff_snd
  have hcos : ContDiff ℝ ∞ (fun g : ℝ × ℝ × ℝ ↦ Real.cos g.1) := Real.contDiff_cos.comp hφ
  have hsin : ContDiff ℝ ∞ (fun g : ℝ × ℝ × ℝ ↦ Real.sin g.1) := Real.contDiff_sin.comp hφ
  refine hφ.neg.prodMk ?_
  refine (((hcos.neg.mul hx).sub (hsin.mul hy))).prodMk ?_
  exact (hsin.mul hx).sub (hcos.mul hy)

instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ SE2Cover :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ))

noncomputable instance : ContMDiffMul 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ SE2Cover where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨contDiff_se2Mul.continuous, fun _ _ ↦ contDiff_se2Mul.contDiffOn⟩

noncomputable instance : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ SE2Cover where
  contMDiff_inv := contDiff_se2Inv.contMDiff

/-- Homogeneous `3 × 3` matrix representation of `g = (φ, x, y) : SE2Cover`. -/
noncomputable def se2HomMatrix (g : SE2Cover) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos g.1
    | 0, 1 => -Real.sin g.1
    | 0, 2 => g.2.1
    | 1, 0 => Real.sin g.1
    | 1, 1 => Real.cos g.1
    | 1, 2 => g.2.2
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

theorem se2HomMatrix_one : se2HomMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [se2HomMatrix]

theorem se2HomMatrix_mul (g₁ g₂ : SE2Cover) :
    se2HomMatrix (g₁ * g₂) = se2HomMatrix g₁ * se2HomMatrix g₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [se2HomMatrix, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

@[simp]
theorem det_se2HomMatrix (g : SE2Cover) : (se2HomMatrix g).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [se2HomMatrix, Matrix.of_apply, mul_zero, sub_zero, add_zero, mul_one]
  nlinarith [Real.cos_sq_add_sin_sq g.1]

/-- Group homomorphism embedding `\widetilde{SE}(2)` into `GL(3, ℝ)` via `se2HomMatrix`. -/
noncomputable def se2HomMatrixHom : SE2Cover →* Matrix.GeneralLinearGroup (Fin 3) ℝ where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero (se2HomMatrix g) (by simp)
  map_one' := by
    apply Units.ext
    rw [Units.val_one]
    exact se2HomMatrix_one
  map_mul' g₁ g₂ := by
    apply Units.ext
    rw [Units.val_mul]
    exact se2HomMatrix_mul g₁ g₂

end SE2LieGroup

/-! ### Left-Invariant `SE(2)` Vector Fields, Velocities, and Lie Brackets -/

section VectorFieldsAndBrackets

/-- Left-invariant rotational vector field `u₂(q) = ∂_φ - y ∂_x + x ∂_y` on
`q = (θ, φ, x, y) : Fin 4 → ℝ`. -/
def se2VecU2 (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 1, -q 3, q 2]

/-- Left-invariant translational vector field `u₃(q) = ∂_x` on `q = (θ, φ, x, y)`. -/
def se2VecU3 (_q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, 1, 0]

/-- Left-invariant translational vector field `u₄(q) = ∂_y` on `q = (θ, φ, x, y)`. -/
def se2VecU4 (_q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, 0, 1]

/-- Parameterized horizontal lift vector field `\tilde{u}₁(q) = ∂_θ - \tilde{𝒜}^a(q) u_{1+a}(q)`
associated with a local connection `𝒜 : (Fin 4 → ℝ) → Fin 3 → ℝ`. -/
def rollingDiskParamHorizontalVec (𝒜 : (Fin 4 → ℝ) → Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![1, -𝒜 q 0, -𝒜 q 1 + q 3 * 𝒜 q 0, -𝒜 q 2 - q 2 * 𝒜 q 0]

/-- Ground-truth local connection `𝒜(θ, φ, x, y) = (0, -R cos φ, -R sin φ)` for a rolling disk of
radius `R`. -/
noncomputable def rollingDiskGroundTruthConnection (R : ℝ) (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![0, -R * Real.cos (q 1), -R * Real.sin (q 1)]

/-- Substituting the ground-truth connection `𝒜` into `\tilde{u}₁` recovers the rolling disk
horizontal vector field `u₁ = ∂_θ + R cos φ ∂_x + R sin φ ∂_y`. -/
@[simp]
theorem rollingDiskParamHorizontalVec_groundTruth (R : ℝ) (q : Fin 4 → ℝ) :
    rollingDiskParamHorizontalVec (rollingDiskGroundTruthConnection R) q =
      rollingDiskHorizontalVec R q := by
  rw [rollingDiskHorizontalVec_def]
  ext i
  fin_cases i <;>
    simp [rollingDiskParamHorizontalVec, rollingDiskGroundTruthConnection]

/-- Left-trivialized `SE(2)` body velocity `(ξ¹, ξ², ξ³) = (φ̇, ẋ + y φ̇, ẏ - x φ̇)` at
`(q, v)`. -/
def se2BodyVelocity (q v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![v 1, v 2 + q 3 * v 1, v 3 - q 2 * v 1]

theorem se2BodyVelocity_def (q v : Fin 4 → ℝ) :
    se2BodyVelocity q v = ![v 1, v 2 + q 3 * v 1, v 3 - q 2 * v 1] :=
  rfl

/-- Parameterized quasi-velocity `Ω^a = ξ^a + 𝒜^a(q) θ̇` at `(q, v)`. -/
def se2QuasiVelocity (𝒜 : (Fin 4 → ℝ) → Fin 3 → ℝ) (q v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ se2BodyVelocity q v a + 𝒜 q a * v 0

theorem se2QuasiVelocity_def (𝒜 : (Fin 4 → ℝ) → Fin 3 → ℝ) (q v : Fin 4 → ℝ) (a : Fin 3) :
    se2QuasiVelocity 𝒜 q v a = se2BodyVelocity q v a + 𝒜 q a * v 0 :=
  rfl

/-- Decomposition of any configuration velocity `v` into `θ̇ ∂_θ + ξ¹ u₂ + ξ² u₃ + ξ³ u₄`. -/
theorem velocity_eq_sum_se2Vec (q v : Fin 4 → ℝ) :
    v =
      v 0 • ![1, 0, 0, 0] +
        se2BodyVelocity q v 0 • se2VecU2 q +
        se2BodyVelocity q v 1 • se2VecU3 q +
        se2BodyVelocity q v 2 • se2VecU4 q := by
  ext i
  fin_cases i <;>
    simp [se2BodyVelocity, se2VecU2, se2VecU3, se2VecU4] <;>
    ring

/-- Decomposition of any configuration velocity `v` into `θ̇ \tilde{u}₁ + Ω¹ u₂ + Ω² u₃ + Ω³ u₄`. -/
theorem velocity_eq_sum_quasiVelocity (𝒜 : (Fin 4 → ℝ) → Fin 3 → ℝ) (q v : Fin 4 → ℝ) :
    v =
      v 0 • rollingDiskParamHorizontalVec 𝒜 q +
        se2QuasiVelocity 𝒜 q v 0 • se2VecU2 q +
        se2QuasiVelocity 𝒜 q v 1 • se2VecU3 q +
        se2QuasiVelocity 𝒜 q v 2 • se2VecU4 q := by
  ext i
  fin_cases i <;>
    simp [rollingDiskParamHorizontalVec, se2QuasiVelocity, se2BodyVelocity, se2VecU2, se2VecU3,
      se2VecU4] <;>
    ring

/-- On the rolling disk constraint distribution `a(q) v = 0`, the ground-truth quasi-velocities
simplify to `(Ω¹, Ω², Ω³) = (φ̇, y φ̇, -x φ̇)`. -/
theorem se2QuasiVelocity_groundTruth_of_constraint {R : ℝ} {q v : Fin 4 → ℝ}
    (hv : rollingDiskConstraint R q *ᵥ v = 0) :
    se2QuasiVelocity (rollingDiskGroundTruthConnection R) q v =
      ![v 1, q 3 * v 1, -q 2 * v 1] := by
  obtain ⟨hv2, hv3⟩ := (rollingDiskConstraint_mulVec_eq_zero_iff R q v).mp hv
  ext a
  fin_cases a <;>
    simp [se2QuasiVelocity, se2BodyVelocity, rollingDiskGroundTruthConnection, hv2, hv3]
  ring

private theorem fderiv_se2VecU2 (q w : Fin 4 → ℝ) :
    fderiv ℝ se2VecU2 q w = ![0, 0, -w 3, w 2] := by
  let proj2 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)
  let proj3 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
  let rowDeriv : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ
    | 0 => 0
    | 1 => 0
    | 2 => -proj3
    | 3 => proj2
  have hcomp : ∀ i : Fin 4, HasFDerivAt (fun x : Fin 4 → ℝ ↦ se2VecU2 x i) (rowDeriv i) q := by
    intro i
    fin_cases i
    · exact hasFDerivAt_const _ q
    · exact hasFDerivAt_const _ q
    · exact proj3.hasFDerivAt.neg
    · exact proj2.hasFDerivAt
  have hpi : HasFDerivAt se2VecU2 (ContinuousLinearMap.pi rowDeriv) q :=
    hasFDerivAt_pi.mpr hcomp
  rw [hpi.fderiv]
  ext i
  fin_cases i <;> simp [rowDeriv, proj2, proj3]

private theorem fderiv_rollingDiskHorizontalVec (R : ℝ) (q w : Fin 4 → ℝ) :
    fderiv ℝ (rollingDiskHorizontalVec R) q w =
      ![0, 0, -R * Real.sin (q 1) * w 1, R * Real.cos (q 1) * w 1] := by
  let proj1 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
  let rowDeriv : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ
    | 0 => 0
    | 1 => 0
    | 2 => (-R * Real.sin (q 1)) • proj1
    | 3 => (R * Real.cos (q 1)) • proj1
  have hcomp : ∀ i : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ rollingDiskHorizontalVec R x i) (rowDeriv i) q := by
    intro i
    fin_cases i
    · exact hasFDerivAt_const _ q
    · exact hasFDerivAt_const _ q
    · have hcos := (Real.hasDerivAt_cos (q 1)).comp_hasFDerivAt q proj1.hasFDerivAt
      exact (hcos.const_mul R).congr_fderiv (by ext v; simp [rowDeriv, proj1]; ring)
    · have hsin := (Real.hasDerivAt_sin (q 1)).comp_hasFDerivAt q proj1.hasFDerivAt
      exact (hsin.const_mul R).congr_fderiv (by ext v; simp [rowDeriv, proj1]; ring)
  have hpi : HasFDerivAt (rollingDiskHorizontalVec R) (ContinuousLinearMap.pi rowDeriv) q :=
    hasFDerivAt_pi.mpr hcomp
  rw [hpi.fderiv]
  ext i
  fin_cases i <;> simp [rowDeriv, proj1]

private theorem fderiv_se2VecU3 (q : Fin 4 → ℝ) : fderiv ℝ se2VecU3 q = 0 :=
  fderiv_const_apply _

private theorem fderiv_se2VecU4 (q : Fin 4 → ℝ) : fderiv ℝ se2VecU4 q = 0 :=
  fderiv_const_apply _

/-- Lie bracket `[u₂, u₃] = -u₄` (`c₂₃⁴ = -1`). -/
@[simp]
theorem lieBracket_se2VecU2_se2VecU3 (q : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ se2VecU2 se2VecU3 q = -se2VecU4 q := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_se2VecU3, fderiv_se2VecU2]
  ext i
  fin_cases i <;> simp [se2VecU3, se2VecU4]

/-- Lie bracket `[u₂, u₄] = u₃` (`c₂₄³ = 1`). -/
@[simp]
theorem lieBracket_se2VecU2_se2VecU4 (q : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ se2VecU2 se2VecU4 q = se2VecU3 q := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_se2VecU4, fderiv_se2VecU2]
  ext i
  fin_cases i <;> simp [se2VecU3, se2VecU4]

/-- Lie bracket `[u₃, u₄] = 0`. -/
@[simp]
theorem lieBracket_se2VecU3_se2VecU4 (q : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ se2VecU3 se2VecU4 q = 0 := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_se2VecU4, fderiv_se2VecU3]
  simp

/-- Lie bracket `[u₂, u₁] = 0` for the ground-truth rolling disk horizontal field `u₁`. -/
@[simp]
theorem lieBracket_se2VecU2_rollingDiskHorizontalVec (R : ℝ) (q : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ se2VecU2 (rollingDiskHorizontalVec R) q = 0 := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_rollingDiskHorizontalVec, fderiv_se2VecU2]
  rw [rollingDiskHorizontalVec_def]
  ext i
  fin_cases i <;> simp [se2VecU2]

/-- Lie bracket `[u₃, u₁] = 0`. -/
@[simp]
theorem lieBracket_se2VecU3_rollingDiskHorizontalVec (R : ℝ) (q : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ se2VecU3 (rollingDiskHorizontalVec R) q = 0 := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_rollingDiskHorizontalVec, fderiv_se2VecU3]
  ext i
  fin_cases i <;> simp [se2VecU3]

/-- Lie bracket `[u₄, u₁] = 0`. -/
@[simp]
theorem lieBracket_se2VecU4_rollingDiskHorizontalVec (R : ℝ) (q : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ se2VecU4 (rollingDiskHorizontalVec R) q = 0 := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_rollingDiskHorizontalVec, fderiv_se2VecU4]
  ext i
  fin_cases i <;> simp [se2VecU4]

end VectorFieldsAndBrackets

/-! ### Rolling Disk Lagrangian, Momenta, Appendix C ODEs, and Exact Trajectory -/

section RollingDiskDynamics

/-- Full kinetic-energy Lagrangian `L(q, q̇) = (1/2) I θ̇² + (1/2) J φ̇² + (1/2) m (ẋ² + ẏ²)` of
the rolling disk. -/
noncomputable def rollingDiskFullLagrangian (I J m : ℝ) (_q v : Fin 4 → ℝ) : ℝ :=
  (1 / 2) * I * (v 0) ^ 2 + (1 / 2) * J * (v 1) ^ 2 + (1 / 2) * m * ((v 2) ^ 2 + (v 3) ^ 2)

/-- Reduced Lagrangian `l(q, θ̇, ξ) = (1/2) I θ̇² + (1/2) J (ξ¹)² + (1/2) m ((-y ξ¹ + ξ²)² +
(x ξ¹ + ξ³)²)` expressed in left-trivialized `SE(2)` body velocities. -/
noncomputable def rollingDiskReducedLagrangian
    (I J m : ℝ) (q : Fin 4 → ℝ) (dθ : ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * I * dθ ^ 2 + (1 / 2) * J * (ξ 0) ^ 2 +
    (1 / 2) * m * ((-q 3 * ξ 0 + ξ 1) ^ 2 + (q 2 * ξ 0 + ξ 2) ^ 2)

/-- Evaluating `rollingDiskReducedLagrangian` at `ξ = se2BodyVelocity q v` recovers
`rollingDiskFullLagrangian`. -/
@[simp]
theorem rollingDiskReducedLagrangian_se2BodyVelocity (I J m : ℝ) (q v : Fin 4 → ℝ) :
    rollingDiskReducedLagrangian I J m q (v 0) (se2BodyVelocity q v) =
      rollingDiskFullLagrangian I J m q v := by
  simp only [rollingDiskReducedLagrangian, rollingDiskFullLagrangian, se2BodyVelocity,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Canonical momenta `(p₁, p₂, p₃, p₄) = (∂l/∂θ̇, ∂l/∂ξ¹, ∂l/∂ξ², ∂l/∂ξ³)` of the rolling disk. -/
def rollingDiskMomenta (I J m : ℝ) (q : Fin 4 → ℝ) (dθ : ℝ) (ξ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![I * dθ,
    J * ξ 0 - m * q 3 * (-q 3 * ξ 0 + ξ 1) + m * q 2 * (q 2 * ξ 0 + ξ 2),
    m * (-q 3 * ξ 0 + ξ 1),
    m * (q 2 * ξ 0 + ξ 2)]

/-- `p₁ = ∂l / ∂θ̇`. -/
theorem hasDerivAt_rollingDiskReducedLagrangian_dθ (I J m : ℝ) (q : Fin 4 → ℝ) (dθ : ℝ)
    (ξ : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ rollingDiskReducedLagrangian I J m q s ξ)
      (rollingDiskMomenta I J m q dθ ξ 0) dθ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * I * s ^ 2) (I * dθ) dθ := by
    have hp := ((hasDerivAt_id dθ).pow 2).const_mul ((1 / 2) * I)
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
    ring
  have h2 := h1.add_const
    ((1 / 2) * J * (ξ 0) ^ 2 + (1 / 2) * m * ((-q 3 * ξ 0 + ξ 1) ^ 2 + (q 2 * ξ 0 + ξ 2) ^ 2))
  simpa [rollingDiskReducedLagrangian, rollingDiskMomenta] using h2

/-- `p₂ = ∂l / ∂ξ¹`. -/
theorem hasDerivAt_rollingDiskReducedLagrangian_xi0 (I J m : ℝ) (q : Fin 4 → ℝ) (dθ : ℝ)
    (ξ : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ rollingDiskReducedLagrangian I J m q dθ (Function.update ξ 0 s))
      (rollingDiskMomenta I J m q dθ ξ 1) (ξ 0) := by
  have hJ : HasDerivAt (fun s : ℝ ↦ (1 / 2) * J * s ^ 2) (J * ξ 0) (ξ 0) := by
    have hp := ((hasDerivAt_id (ξ 0)).pow 2).const_mul ((1 / 2) * J)
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
    ring
  have hL1 : HasDerivAt (fun s : ℝ ↦ -q 3 * s + ξ 1) (-q 3) (ξ 0) := by
    simpa using ((hasDerivAt_id (ξ 0)).const_mul (-q 3)).add_const (ξ 1)
  have hSq1 : HasDerivAt (fun s : ℝ ↦ (-q 3 * s + ξ 1) ^ 2)
      (2 * (-q 3 * ξ 0 + ξ 1) * (-q 3)) (ξ 0) := by
    refine (hL1.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hL2 : HasDerivAt (fun s : ℝ ↦ q 2 * s + ξ 2) (q 2) (ξ 0) := by
    simpa using ((hasDerivAt_id (ξ 0)).const_mul (q 2)).add_const (ξ 2)
  have hSq2 : HasDerivAt (fun s : ℝ ↦ (q 2 * s + ξ 2) ^ 2)
      (2 * (q 2 * ξ 0 + ξ 2) * q 2) (ξ 0) := by
    refine (hL2.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hm := (hSq1.add hSq2).const_mul ((1 / 2) * m)
  have htot := ((hasDerivAt_const (ξ 0) ((1 / 2) * I * dθ ^ 2)).add hJ).add hm
  refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [rollingDiskReducedLagrangian]
  · simp only [rollingDiskMomenta, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- `p₃ = ∂l / ∂ξ²`. -/
theorem hasDerivAt_rollingDiskReducedLagrangian_xi1 (I J m : ℝ) (q : Fin 4 → ℝ) (dθ : ℝ)
    (ξ : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ rollingDiskReducedLagrangian I J m q dθ (Function.update ξ 1 s))
      (rollingDiskMomenta I J m q dθ ξ 2) (ξ 1) := by
  have hL1 : HasDerivAt (fun s : ℝ ↦ -q 3 * ξ 0 + s) 1 (ξ 1) := by
    simpa using (hasDerivAt_id (ξ 1)).const_add (-q 3 * ξ 0)
  have hSq1 : HasDerivAt (fun s : ℝ ↦ (-q 3 * ξ 0 + s) ^ 2)
      (2 * (-q 3 * ξ 0 + ξ 1) * 1) (ξ 1) := by
    refine (hL1.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hm := (hSq1.add_const ((q 2 * ξ 0 + ξ 2) ^ 2)).const_mul ((1 / 2) * m)
  have htot := hm.const_add ((1 / 2) * I * dθ ^ 2 + (1 / 2) * J * (ξ 0) ^ 2)
  refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [rollingDiskReducedLagrangian]
  · simp only [rollingDiskMomenta, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- `p₄ = ∂l / ∂ξ³`. -/
theorem hasDerivAt_rollingDiskReducedLagrangian_xi2 (I J m : ℝ) (q : Fin 4 → ℝ) (dθ : ℝ)
    (ξ : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ rollingDiskReducedLagrangian I J m q dθ (Function.update ξ 2 s))
      (rollingDiskMomenta I J m q dθ ξ 3) (ξ 2) := by
  have hL2 : HasDerivAt (fun s : ℝ ↦ q 2 * ξ 0 + s) 1 (ξ 2) := by
    simpa using (hasDerivAt_id (ξ 2)).const_add (q 2 * ξ 0)
  have hSq2 : HasDerivAt (fun s : ℝ ↦ (q 2 * ξ 0 + s) ^ 2)
      (2 * (q 2 * ξ 0 + ξ 2) * 1) (ξ 2) := by
    refine (hL2.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hm := (hSq2.const_add ((-q 3 * ξ 0 + ξ 1) ^ 2)).const_mul ((1 / 2) * m)
  have htot := hm.const_add ((1 / 2) * I * dθ ^ 2 + (1 / 2) * J * (ξ 0) ^ 2)
  refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [rollingDiskReducedLagrangian]
  · simp only [rollingDiskMomenta, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

private theorem rollingDiskMomenta_se2BodyVelocity (I J m : ℝ) (q v : Fin 4 → ℝ) :
    rollingDiskMomenta I J m q (v 0) (se2BodyVelocity q v) =
      ![I * v 0, J * v 1 - m * q 3 * v 2 + m * q 2 * v 3, m * v 2, m * v 3] := by
  ext i
  fin_cases i <;>
    simp [rollingDiskMomenta, se2BodyVelocity]

/-- **Appendix C momentum evolution equations (`app:rolling-penny`)**: along any rolling disk
motion `q` with velocity `v` and acceleration `a` satisfying `θ̈ = 0`, `φ̈ = 0`, `ẋ = R cos φ θ̇`,
`ẏ = R sin φ θ̇`, `ẍ = -R sin φ φ̇ θ̇`, and `ÿ = R cos φ φ̇ θ̇`, the canonical momenta satisfy
`dp₁/dt = 0`, `dp₂/dt = y φ̇ p₄ + x φ̇ p₃`, `dp₃/dt = -φ̇ p₄`, and `dp₄/dt = φ̇ p₃`. -/
theorem rollingDiskMomenta_hasDerivAt {R I J m : ℝ} {q v a : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (a t) t)
    (ha0 : a t 0 = 0)
    (ha1 : a t 1 = 0)
    (hv2 : v t 2 = R * Real.cos (q t 1) * v t 0)
    (hv3 : v t 3 = R * Real.sin (q t 1) * v t 0)
    (ha2 : a t 2 = -R * Real.sin (q t 1) * v t 1 * v t 0)
    (ha3 : a t 3 = R * Real.cos (q t 1) * v t 1 * v t 0) :
    let p := fun s ↦ rollingDiskMomenta I J m (q s) (v s 0) (se2BodyVelocity (q s) (v s))
    HasDerivAt (fun s ↦ p s 0) 0 t ∧
      HasDerivAt (fun s ↦ p s 1) (q t 3 * v t 1 * p t 3 + q t 2 * v t 1 * p t 2) t ∧
      HasDerivAt (fun s ↦ p s 2) (-v t 1 * p t 3) t ∧
      HasDerivAt (fun s ↦ p s 3) (v t 1 * p t 2) t := by
  intro p
  have hq_comp : ∀ i : Fin 4, HasDerivAt (fun s ↦ q s i) (v t i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hq
  have hv_comp : ∀ i : Fin 4, HasDerivAt (fun s ↦ v s i) (a t i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hv
  have hp_eq : ∀ s : ℝ, p s =
      ![I * v s 0, J * v s 1 - m * q s 3 * v s 2 + m * q s 2 * v s 3, m * v s 2, m * v s 3] :=
    fun s ↦ rollingDiskMomenta_se2BodyVelocity I J m (q s) (v s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd0 := (hv_comp 0).const_mul I
    refine hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [hp_eq]
    · simp [ha0]
  · have hd1a := (hv_comp 1).const_mul J
    have hd1b := ((hq_comp 3).mul (hv_comp 2)).const_mul m
    have hd1c := ((hq_comp 2).mul (hv_comp 3)).const_mul m
    have hd1 := (hd1a.sub hd1b).add hd1c
    refine hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [hp_eq, Pi.mul_apply]
      ring
    · simp only [hp_eq, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, ha1, ha2, ha3, hv2, hv3]
      ring
  · have hd2 := (hv_comp 2).const_mul m
    refine hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [hp_eq]
    · simp only [hp_eq, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, ha2, hv3]
      ring
  · have hd3 := (hv_comp 3).const_mul m
    refine hd3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [hp_eq]
    · simp only [hp_eq, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ha3, hv2]
      ring

/-- Closed-form rolling disk trajectory `(θ(t), φ(t), x(t), y(t))` with constant spin `ωθ` and
heading rate `ωφ` starting from `(θ₀, φ₀, x₀, y₀)`: straight-line rolling when `ωφ = 0` and
circular-arc rolling when `ωφ ≠ 0`. -/
noncomputable def rollingDiskTrajectory (R θ₀ φ₀ x₀ y₀ ωθ ωφ t : ℝ) : Fin 4 → ℝ :=
  if ωφ = 0 then
    ![θ₀ + ωθ * t, φ₀, x₀ + R * Real.cos φ₀ * ωθ * t, y₀ + R * Real.sin φ₀ * ωθ * t]
  else
    ![θ₀ + ωθ * t,
      φ₀ + ωφ * t,
      x₀ + (R * ωθ / ωφ) * (Real.sin (φ₀ + ωφ * t) - Real.sin φ₀),
      y₀ - (R * ωθ / ωφ) * (Real.cos (φ₀ + ωφ * t) - Real.cos φ₀)]

/-- Velocity `q̇(t)` along `rollingDiskTrajectory`. -/
noncomputable def rollingDiskTrajectoryVel (R φ₀ ωθ ωφ t : ℝ) : Fin 4 → ℝ :=
  ![ωθ, ωφ, R * Real.cos (φ₀ + ωφ * t) * ωθ, R * Real.sin (φ₀ + ωφ * t) * ωθ]

/-- Acceleration `q̈(t)` along `rollingDiskTrajectory`. -/
noncomputable def rollingDiskTrajectoryAccel (R φ₀ ωθ ωφ t : ℝ) : Fin 4 → ℝ :=
  ![0, 0, -R * Real.sin (φ₀ + ωφ * t) * ωφ * ωθ, R * Real.cos (φ₀ + ωφ * t) * ωφ * ωθ]

@[simp]
theorem rollingDiskTrajectory_zero (R θ₀ φ₀ x₀ y₀ ωθ ωφ : ℝ) :
    rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ 0 = ![θ₀, φ₀, x₀, y₀] := by
  by_cases h : ωφ = 0 <;> simp [rollingDiskTrajectory, h]

theorem hasDerivAt_rollingDiskTrajectory (R θ₀ φ₀ x₀ y₀ ωθ ωφ t : ℝ) :
    HasDerivAt (rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ)
      (rollingDiskTrajectoryVel R φ₀ ωθ ωφ t) t := by
  have hcoord : ∀ i : Fin 4,
      HasDerivAt (fun s : ℝ ↦ rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ s i)
        (rollingDiskTrajectoryVel R φ₀ ωθ ωφ t i) t := by
    intro i
    by_cases hω : ωφ = 0
    · subst hω
      have heq : (fun s : ℝ ↦ rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ 0 s i) =
          fun s : ℝ ↦ (![θ₀ + ωθ * s, φ₀, x₀ + R * Real.cos φ₀ * ωθ * s,
            y₀ + R * Real.sin φ₀ * ωθ * s] : Fin 4 → ℝ) i := by
        funext s
        simp [rollingDiskTrajectory]
      rw [heq]
      fin_cases i
      · simpa [rollingDiskTrajectoryVel] using ((hasDerivAt_id t).const_mul ωθ).const_add θ₀
      · simpa [rollingDiskTrajectoryVel] using hasDerivAt_const t φ₀
      · simpa [rollingDiskTrajectoryVel] using
          ((hasDerivAt_id t).const_mul (R * Real.cos φ₀ * ωθ)).const_add x₀
      · simpa [rollingDiskTrajectoryVel] using
          ((hasDerivAt_id t).const_mul (R * Real.sin φ₀ * ωθ)).const_add y₀
    · have heq : (fun s : ℝ ↦ rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ s i) =
          fun s : ℝ ↦ (![θ₀ + ωθ * s,
            φ₀ + ωφ * s,
            x₀ + (R * ωθ / ωφ) * (Real.sin (φ₀ + ωφ * s) - Real.sin φ₀),
            y₀ - (R * ωθ / ωφ) * (Real.cos (φ₀ + ωφ * s) - Real.cos φ₀)] : Fin 4 → ℝ) i := by
        funext s
        simp [rollingDiskTrajectory, hω]
      rw [heq]
      have hφ : HasDerivAt (fun s : ℝ ↦ φ₀ + ωφ * s) ωφ t := by
        simpa using ((hasDerivAt_id t).const_mul ωφ).const_add φ₀
      fin_cases i
      · simpa [rollingDiskTrajectoryVel] using ((hasDerivAt_id t).const_mul ωθ).const_add θ₀
      · simpa [rollingDiskTrajectoryVel] using hφ
      · have hsin := ((Real.hasDerivAt_sin (φ₀ + ωφ * t)).comp t hφ).sub_const (Real.sin φ₀)
        have hmul := (hsin.const_mul (R * ωθ / ωφ)).const_add x₀
        refine hmul.congr_deriv ?_
        simp only [rollingDiskTrajectoryVel]
        have hdiv : R * ωθ / ωφ * (Real.cos (φ₀ + ωφ * t) * ωφ) =
            R * Real.cos (φ₀ + ωφ * t) * ωθ := by
          calc
            R * ωθ / ωφ * (Real.cos (φ₀ + ωφ * t) * ωφ)
              = (R * ωθ / ωφ * ωφ) * Real.cos (φ₀ + ωφ * t) := by ring
            _ = (R * ωθ) * Real.cos (φ₀ + ωφ * t) := by rw [div_mul_cancel₀ _ hω]
            _ = R * Real.cos (φ₀ + ωφ * t) * ωθ := by ring
        exact hdiv
      · have hcos := ((Real.hasDerivAt_cos (φ₀ + ωφ * t)).comp t hφ).sub_const (Real.cos φ₀)
        have hmul := (hasDerivAt_const t y₀).sub (hcos.const_mul (R * ωθ / ωφ))
        refine hmul.congr_deriv ?_
        simp only [rollingDiskTrajectoryVel]
        have hdiv : 0 - R * ωθ / ωφ * (-Real.sin (φ₀ + ωφ * t) * ωφ) =
            R * Real.sin (φ₀ + ωφ * t) * ωθ := by
          calc
            0 - R * ωθ / ωφ * (-Real.sin (φ₀ + ωφ * t) * ωφ)
              = (R * ωθ / ωφ * ωφ) * Real.sin (φ₀ + ωφ * t) := by ring
            _ = (R * ωθ) * Real.sin (φ₀ + ωφ * t) := by rw [div_mul_cancel₀ _ hω]
            _ = R * Real.sin (φ₀ + ωφ * t) * ωθ := by ring
        exact hdiv
  refine (hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt.congr_deriv ?_
  ext i
  simp

theorem hasDerivAt_rollingDiskTrajectoryVel (R φ₀ ωθ ωφ t : ℝ) :
    HasDerivAt (rollingDiskTrajectoryVel R φ₀ ωθ ωφ)
      (rollingDiskTrajectoryAccel R φ₀ ωθ ωφ t) t := by
  have hcoord : ∀ i : Fin 4,
      HasDerivAt (fun s : ℝ ↦ rollingDiskTrajectoryVel R φ₀ ωθ ωφ s i)
        (rollingDiskTrajectoryAccel R φ₀ ωθ ωφ t i) t := by
    intro i
    have hφ : HasDerivAt (fun s : ℝ ↦ φ₀ + ωφ * s) ωφ t := by
      simpa using ((hasDerivAt_id t).const_mul ωφ).const_add φ₀
    fin_cases i
    · simpa [rollingDiskTrajectoryVel, rollingDiskTrajectoryAccel] using hasDerivAt_const t ωθ
    · simpa [rollingDiskTrajectoryVel, rollingDiskTrajectoryAccel] using hasDerivAt_const t ωφ
    · have hcos := (((Real.hasDerivAt_cos (φ₀ + ωφ * t)).comp t hφ).const_mul R).mul_const ωθ
      refine hcos.congr_deriv ?_
      dsimp [rollingDiskTrajectoryAccel]
      ring
    · have hsin := (((Real.hasDerivAt_sin (φ₀ + ωφ * t)).comp t hφ).const_mul R).mul_const ωθ
      refine hsin.congr_deriv ?_
      dsimp [rollingDiskTrajectoryAccel]
      ring
  refine (hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt.congr_deriv ?_
  ext i
  simp

/-- The closed-form trajectory `rollingDiskTrajectory` satisfies the nonholonomic rolling disk
constraint `a(q(t)) q̇(t) = 0` at every time `t`. -/
theorem rollingDiskTrajectory_satisfies_constraint (R θ₀ φ₀ x₀ y₀ ωθ ωφ t : ℝ) :
    rollingDiskConstraint R (rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ t) *ᵥ
      rollingDiskTrajectoryVel R φ₀ ωθ ωφ t = 0 := by
  rw [rollingDiskConstraint_mulVec_eq_zero_iff]
  by_cases hω : ωφ = 0
  · subst hω
    simp [rollingDiskTrajectory, rollingDiskTrajectoryVel]
  · simp [rollingDiskTrajectory, rollingDiskTrajectoryVel, hω]

/-- The closed-form trajectory `rollingDiskTrajectory` satisfies all four Appendix C Hamel
momentum evolution equations at every time `t`. -/
theorem rollingDiskTrajectory_satisfies_momenta_ode (R I J m θ₀ φ₀ x₀ y₀ ωθ ωφ t : ℝ) :
    let q := rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ
    let v := rollingDiskTrajectoryVel R φ₀ ωθ ωφ
    let p := fun s ↦ rollingDiskMomenta I J m (q s) (v s 0) (se2BodyVelocity (q s) (v s))
    HasDerivAt (fun s ↦ p s 0) 0 t ∧
      HasDerivAt (fun s ↦ p s 1) (q t 3 * v t 1 * p t 3 + q t 2 * v t 1 * p t 2) t ∧
      HasDerivAt (fun s ↦ p s 2) (-v t 1 * p t 3) t ∧
      HasDerivAt (fun s ↦ p s 3) (v t 1 * p t 2) t := by
  have hq1 : rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ t 1 = φ₀ + ωφ * t := by
    by_cases hω : ωφ = 0 <;> simp [rollingDiskTrajectory, hω]
  refine rollingDiskMomenta_hasDerivAt (R := R)
    (hasDerivAt_rollingDiskTrajectory R θ₀ φ₀ x₀ y₀ ωθ ωφ t)
    (hasDerivAt_rollingDiskTrajectoryVel R φ₀ ωθ ωφ t)
    rfl rfl ?_ ?_ ?_ ?_ <;>
    simp [rollingDiskTrajectoryVel, rollingDiskTrajectoryAccel, hq1]

/-- **Rolling disk connection identifiability**: if a parameterized connection `𝒜` produces the
ground-truth rolling disk horizontal lift vector field `u₁` at `q`, then `𝒜 q` equals the
ground-truth connection `(0, -R cos φ, -R sin φ)` at `q`. -/
theorem rollingDiskGroundTruthConnection_unique {R : ℝ} {𝒜 : (Fin 4 → ℝ) → Fin 3 → ℝ}
    {q : Fin 4 → ℝ}
    (h : rollingDiskParamHorizontalVec 𝒜 q = rollingDiskHorizontalVec R q) :
    𝒜 q = rollingDiskGroundTruthConnection R q := by
  rw [rollingDiskHorizontalVec_def] at h
  have h1 : -𝒜 q 0 = 0 := by
    simpa [rollingDiskParamHorizontalVec] using congr_fun h 1
  have h0 : 𝒜 q 0 = 0 := neg_eq_zero.mp h1
  have h2 : -𝒜 q 1 + q 3 * 𝒜 q 0 = R * Real.cos (q 1) := by
    simpa [rollingDiskParamHorizontalVec] using congr_fun h 2
  have h3 : -𝒜 q 2 - q 2 * 𝒜 q 0 = R * Real.sin (q 1) := by
    simpa [rollingDiskParamHorizontalVec] using congr_fun h 3
  rw [h0, mul_zero, add_zero] at h2
  rw [h0, mul_zero, sub_zero] at h3
  ext a
  fin_cases a
  · exact h0
  · simp [rollingDiskGroundTruthConnection]
    linarith
  · simp [rollingDiskGroundTruthConnection]
    linarith

end RollingDiskDynamics

end Papers.arxiv_2410_15201

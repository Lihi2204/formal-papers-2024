module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v1,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Definitions for Linear Volterra Difference Equations with Infinite Delay

Weighted phase spaces `VolterraPhaseSpace` (`ℬ_γ`) and `AdjointPhaseSpace` (`ℬ_{γ̃}^♯`),
solution operators `volterraOp` (`T`), impulse injection `volterraGamma` (`Γ`), characteristic
matrix `charMatrix` (`Δ(λ)`), and shadowing (`IsVolterraShadowable`) for linear Volterra
difference equations with infinite delay (Section 3 of Backes, Dragičević, and Pituk,
`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».HasExponentialKernelDecay`: summability condition `\eqref{gammacond}`.
* `Papers.«arxiv-2401.10767».VolterraPhaseSpace`: Banach space `ℬ_γ` of exponentially weighted
  histories on `ℤ⁻₀`.
* `Papers.«arxiv-2401.10767».AdjointPhaseSpace`: Banach space `ℬ_{γ̃}^♯` for the formal adjoint.
* `Papers.«arxiv-2401.10767».volterraFunctional`, `Papers.«arxiv-2401.10767».volterraOp`,
  `Papers.«arxiv-2401.10767».volterraGamma`: functional `L`, shift-evolution operator `T`,
  and impulse operator `Γ`.
* `Papers.«arxiv-2401.10767».charMatrix`: characteristic matrix `Δ(λ)` (`\eqref{charfunc}`).
* `Papers.«arxiv-2401.10767».IsVolterraShadowable`: positive shadowing property on `ℤ⁺₀`
  (`Definition \ref{voltshad}`).

## Source correspondence

* `main.tex` (Section 3, `\label{veid}`):
  - Eq. `\eqref{vde}`, `\eqref{gammacond}`, `\eqref{chareq}`, `\eqref{charfunc}`:
    `HasExponentialKernelDecay`, `charMatrix`.
  - Definition `\ref{voltshad}`: `IsVolterraShadowable`.
  - Eq. `\eqref{tdef}`, `\eqref{Gdef}`, `\eqref{Gamisom}`: `volterraOp`, `volterraGamma`,
    `norm_volterraGamma_apply`.
-/

public section

open Filter Set BoundedContinuousFunction
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2401_10767

/-- Complex `d`-dimensional Euclidean space `ℂ^d`. -/
abbrev VolterraVec (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Operator norm of a complex `d × d` matrix acting on `ℂ^d`. -/
noncomputable def matOpNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

lemma matOpNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    matOpNorm M = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ := by
  unfold matOpNorm
  rfl

lemma matOpNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ matOpNorm M :=
  norm_nonneg _

lemma matOpNorm_conjTranspose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    matOpNorm Mᴴ = matOpNorm M := by
  rw [matOpNorm_def, matOpNorm_def]
  have hadj : (Matrix.toEuclideanLin Mᴴ).toContinuousLinearMap =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanLin M).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.adjoint_inner_left]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact LinearMap.adjoint_inner_left _ y x
  rw [hadj, LinearIsometryEquiv.norm_map]

lemma norm_toEuclideanLin_apply_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : VolterraVec d) :
    ‖Matrix.toEuclideanLin M x‖ ≤ matOpNorm M * ‖x‖ :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm x

/-- Exponential kernel decay condition `∑_{j=0}^∞ |A(j)| e^{γ j} < ∞` for `γ > 0`. -/
def HasExponentialKernelDecay {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ) : Prop :=
  0 < γ ∧ Summable (fun j : ℕ => matOpNorm (A j) * Real.exp (γ * (j : ℝ)))

lemma hasExponentialKernelDecay_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ) :
    HasExponentialKernelDecay A γ =
      (0 < γ ∧ Summable (fun j : ℕ => matOpNorm (A j) * Real.exp (γ * (j : ℝ)))) := by
  unfold HasExponentialKernelDecay
  rfl

lemma hasExponentialKernelDecay_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {γ : ℝ} :
    HasExponentialKernelDecay A γ ↔
      0 < γ ∧ Summable (fun j : ℕ => matOpNorm (A j) * Real.exp (γ * (j : ℝ))) :=
  Iff.rfl

lemma HasExponentialKernelDecay.pos {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {γ : ℝ} (hA : HasExponentialKernelDecay A γ) : 0 < γ :=
  hA.1

lemma HasExponentialKernelDecay.summable {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {γ : ℝ} (hA : HasExponentialKernelDecay A γ) :
    Summable (fun j : ℕ => matOpNorm (A j) * Real.exp (γ * (j : ℝ))) :=
  hA.2

lemma HasExponentialKernelDecay.summable_matOpNorm {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {γ : ℝ} (hA : HasExponentialKernelDecay A γ) :
    Summable (fun j : ℕ => matOpNorm (A j)) := by
  refine hA.2.of_nonneg_of_le (fun j => matOpNorm_nonneg _) fun j => ?_
  have hexp : 1 ≤ Real.exp (γ * (j : ℝ)) := Real.one_le_exp (by positivity [hA.1])
  nlinarith [matOpNorm_nonneg (A j)]

/-- Helper constructing a bounded continuous function on `ℕ` from a uniform norm bound. -/
noncomputable def mkDiscreteBounded {d : ℕ} (f : ℕ → VolterraVec d) (C : ℝ)
    (h : ∀ k : ℕ, ‖f k‖ ≤ C) : ℕ →ᵇ VolterraVec d :=
  BoundedContinuousFunction.mkOfDiscrete f (C + C) fun x y =>
    (dist_le_norm_add_norm (f x) (f y)).trans (add_le_add (h x) (h y))

@[simp]
lemma mkDiscreteBounded_apply {d : ℕ} (f : ℕ → VolterraVec d) (C : ℝ)
    (h : ∀ k : ℕ, ‖f k‖ ≤ C) (k : ℕ) :
    mkDiscreteBounded f C h k = f k := by
  unfold mkDiscreteBounded
  rfl

/-- Phase space `ℬ_γ` of functions `φ : ℤ⁻₀ → ℂ^d` with `sup_{k ≥ 0} |φ(-k)| e^{-γ k} < ∞`,
isometrically identified with `ℓ^∞(ℕ; ℂ^d)` via `f(k) = e^{-γ k} φ(-k)`. -/
abbrev VolterraPhaseSpace (d : ℕ) (_γ : ℝ) : Type := ℕ →ᵇ VolterraVec d

namespace VolterraPhaseSpace

variable {d : ℕ} (γ : ℝ)

/-- Value `φ(-k) = e^{γ k} f(k)` at nonpositive time `-k ∈ ℤ⁻₀`. -/
noncomputable def evalNeg (φ : VolterraPhaseSpace d γ) (k : ℕ) : VolterraVec d :=
  Real.exp (γ * (k : ℝ)) • φ k

lemma evalNeg_def (φ : VolterraPhaseSpace d γ) (k : ℕ) :
    evalNeg γ φ k = Real.exp (γ * (k : ℝ)) • φ k := by
  unfold evalNeg
  rfl

@[simp]
lemma evalNeg_zero (φ : VolterraPhaseSpace d γ) :
    evalNeg γ φ 0 = φ 0 := by
  simp [evalNeg]

@[simp]
lemma evalNeg_zero_vec (k : ℕ) :
    evalNeg γ (0 : VolterraPhaseSpace d γ) k = 0 := by
  simp [evalNeg]

@[simp]
lemma evalNeg_add (φ ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    evalNeg γ (φ + ψ) k = evalNeg γ φ k + evalNeg γ ψ k := by
  simp [evalNeg, smul_add]

@[simp]
lemma evalNeg_sub (φ ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    evalNeg γ (φ - ψ) k = evalNeg γ φ k - evalNeg γ ψ k := by
  simp [evalNeg, smul_sub]

@[simp]
lemma evalNeg_smul (c : ℂ) (φ : VolterraPhaseSpace d γ) (k : ℕ) :
    evalNeg γ (c • φ) k = c • evalNeg γ φ k := by
  simp only [evalNeg, FunLike.coe_smul, Pi.smul_apply]
  change (Real.exp (γ * (k : ℝ)) : ℂ) • (c • φ k) =
    c • ((Real.exp (γ * (k : ℝ)) : ℂ) • φ k)
  rw [smul_smul, mul_comm, ← smul_smul]

theorem ext_evalNeg {φ ψ : VolterraPhaseSpace d γ}
    (h : ∀ k : ℕ, evalNeg γ φ k = evalNeg γ ψ k) : φ = ψ := by
  ext k : 1
  have hk := congr_arg (fun v : VolterraVec d => Real.exp (-γ * (k : ℝ)) • v) (h k)
  simp only [evalNeg, smul_smul, ← Real.exp_add] at hk
  have h0 : -γ * (k : ℝ) + γ * (k : ℝ) = 0 := by ring
  simpa [h0] using hk

lemma norm_evalNeg_mul_exp_eq (φ : VolterraPhaseSpace d γ) (k : ℕ) :
    ‖evalNeg γ φ k‖ * Real.exp (-γ * (k : ℝ)) = ‖φ k‖ := by
  rw [evalNeg, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_right_comm, ← Real.exp_add]
  have h0 : γ * (k : ℝ) + -γ * (k : ℝ) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

lemma norm_evalNeg_le (φ : VolterraPhaseSpace d γ) (k : ℕ) :
    ‖evalNeg γ φ k‖ ≤ ‖φ‖ * Real.exp (γ * (k : ℝ)) := by
  rw [evalNeg, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm φ k)
    (Real.exp_nonneg _)

/-- Construct `φ ∈ ℬ_γ` from an unweighted sequence `g : ℕ → ℂ^d` satisfying
`sup_{k ≥ 0} |g(k)| e^{-γ k} < ∞`. -/
noncomputable def ofSeq (g : ℕ → VolterraVec d)
    (hg : BddAbove (Set.range fun k : ℕ => ‖g k‖ * Real.exp (-γ * (k : ℝ)))) :
    VolterraPhaseSpace d γ :=
  let C := max (sSup (Set.range fun k : ℕ => ‖g k‖ * Real.exp (-γ * (k : ℝ)))) 0
  mkDiscreteBounded (fun k : ℕ => Real.exp (-γ * (k : ℝ)) • g k) C fun k => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    exact (le_csSup hg ⟨k, rfl⟩).trans (le_max_left _ _)

@[simp]
lemma evalNeg_ofSeq (g : ℕ → VolterraVec d)
    (hg : BddAbove (Set.range fun k : ℕ => ‖g k‖ * Real.exp (-γ * (k : ℝ)))) (k : ℕ) :
    evalNeg γ (ofSeq γ g hg) k = g k := by
  simp only [evalNeg, ofSeq, mkDiscreteBounded_apply]
  rw [smul_smul, ← Real.exp_add]
  have h0 : γ * (k : ℝ) + -γ * (k : ℝ) = 0 := by ring
  rw [h0, Real.exp_zero, one_smul]

lemma norm_le_of_forall {φ : VolterraPhaseSpace d γ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, ‖evalNeg γ φ k‖ * Real.exp (-γ * (k : ℝ)) ≤ C) :
    ‖φ‖ ≤ C := by
  rw [BoundedContinuousFunction.norm_le hC]
  intro k
  rw [← norm_evalNeg_mul_exp_eq]
  exact h k

end VolterraPhaseSpace

/-- Formal adjoint phase space `ℬ_{γ̃}^♯` of functions `ψ : ℤ⁺₀ → ℂ^d` with
`sup_{ζ ≥ 0} |ψ(ζ)| e^{-γ̃ ζ} < ∞` (`0 < γ̃ < γ`), representing row vectors via `⟪ψ(ζ), ·⟫_ℂ`. -/
abbrev AdjointPhaseSpace (d : ℕ) (_γt : ℝ) : Type := ℕ →ᵇ VolterraVec d

namespace AdjointPhaseSpace

variable {d : ℕ} (γt : ℝ)

/-- Value `ψ(ζ) = e^{γ̃ ζ} g(ζ)` at `ζ ∈ ℤ⁺₀`. -/
noncomputable def evalPos (ψ : AdjointPhaseSpace d γt) (ζ : ℕ) : VolterraVec d :=
  Real.exp (γt * (ζ : ℝ)) • ψ ζ

lemma evalPos_def (ψ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    evalPos γt ψ ζ = Real.exp (γt * (ζ : ℝ)) • ψ ζ := by
  unfold evalPos
  rfl

@[simp]
lemma evalPos_zero (ψ : AdjointPhaseSpace d γt) :
    evalPos γt ψ 0 = ψ 0 := by
  simp [evalPos]

@[simp]
lemma evalPos_zero_vec (ζ : ℕ) :
    evalPos γt (0 : AdjointPhaseSpace d γt) ζ = 0 := by
  simp [evalPos]

@[simp]
lemma evalPos_add (ψ₁ ψ₂ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    evalPos γt (ψ₁ + ψ₂) ζ = evalPos γt ψ₁ ζ + evalPos γt ψ₂ ζ := by
  simp [evalPos, smul_add]

@[simp]
lemma evalPos_sub (ψ₁ ψ₂ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    evalPos γt (ψ₁ - ψ₂) ζ = evalPos γt ψ₁ ζ - evalPos γt ψ₂ ζ := by
  simp [evalPos, smul_sub]

@[simp]
lemma evalPos_smul (c : ℂ) (ψ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    evalPos γt (c • ψ) ζ = c • evalPos γt ψ ζ := by
  simp only [evalPos, FunLike.coe_smul, Pi.smul_apply]
  change (Real.exp (γt * (ζ : ℝ)) : ℂ) • (c • ψ ζ) =
    c • ((Real.exp (γt * (ζ : ℝ)) : ℂ) • ψ ζ)
  rw [smul_smul, mul_comm, ← smul_smul]

theorem ext_evalPos {ψ₁ ψ₂ : AdjointPhaseSpace d γt}
    (h : ∀ ζ : ℕ, evalPos γt ψ₁ ζ = evalPos γt ψ₂ ζ) : ψ₁ = ψ₂ := by
  ext ζ : 1
  have hζ := congr_arg (fun v : VolterraVec d => Real.exp (-γt * (ζ : ℝ)) • v) (h ζ)
  simp only [evalPos, smul_smul, ← Real.exp_add] at hζ
  have h0 : -γt * (ζ : ℝ) + γt * (ζ : ℝ) = 0 := by ring
  simpa [h0] using hζ

lemma norm_evalPos_mul_exp_eq (ψ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    ‖evalPos γt ψ ζ‖ * Real.exp (-γt * (ζ : ℝ)) = ‖ψ ζ‖ := by
  rw [evalPos, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_right_comm, ← Real.exp_add]
  have h0 : γt * (ζ : ℝ) + -γt * (ζ : ℝ) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

lemma norm_evalPos_le (ψ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    ‖evalPos γt ψ ζ‖ ≤ ‖ψ‖ * Real.exp (γt * (ζ : ℝ)) := by
  rw [evalPos, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm ψ ζ)
    (Real.exp_nonneg _)

lemma norm_le_of_forall {ψ : AdjointPhaseSpace d γt} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ζ : ℕ, ‖evalPos γt ψ ζ‖ * Real.exp (-γt * (ζ : ℝ)) ≤ C) :
    ‖ψ‖ ≤ C := by
  rw [BoundedContinuousFunction.norm_le hC]
  intro ζ
  rw [← norm_evalPos_mul_exp_eq]
  exact h ζ

/-- Construct `ψ ∈ ℬ_{γ̃}^♯` from an unweighted sequence `g : ℕ → ℂ^d`. -/
noncomputable def ofSeq (g : ℕ → VolterraVec d)
    (hg : BddAbove (Set.range fun ζ : ℕ => ‖g ζ‖ * Real.exp (-γt * (ζ : ℝ)))) :
    AdjointPhaseSpace d γt :=
  let C := max (sSup (Set.range fun ζ : ℕ => ‖g ζ‖ * Real.exp (-γt * (ζ : ℝ)))) 0
  mkDiscreteBounded (fun ζ : ℕ => Real.exp (-γt * (ζ : ℝ)) • g ζ) C fun ζ => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    exact (le_csSup hg ⟨ζ, rfl⟩).trans (le_max_left _ _)

@[simp]
lemma evalPos_ofSeq (g : ℕ → VolterraVec d)
    (hg : BddAbove (Set.range fun ζ : ℕ => ‖g ζ‖ * Real.exp (-γt * (ζ : ℝ)))) (ζ : ℕ) :
    evalPos γt (ofSeq γt g hg) ζ = g ζ := by
  simp only [evalPos, ofSeq, mkDiscreteBounded_apply]
  rw [smul_smul, ← Real.exp_add]
  have h0 : γt * (ζ : ℝ) + -γt * (ζ : ℝ) = 0 := by ring
  rw [h0, Real.exp_zero, one_smul]

end AdjointPhaseSpace

/-- History segment `x_n ∈ ℬ_γ` for `x : ℤ → ℂ^d` at `n : ℕ`, defined by `x_n(-k) = x(n - k)`. -/
def volterraHistory {d : ℕ} (x : ℤ → VolterraVec d) (n : ℕ) (k : ℕ) : VolterraVec d :=
  x ((n : ℤ) - (k : ℤ))

lemma volterraHistory_def {d : ℕ} (x : ℤ → VolterraVec d) (n k : ℕ) :
    volterraHistory x n k = x ((n : ℤ) - (k : ℤ)) := by
  unfold volterraHistory
  rfl

/-- Continuous linear functional `L(φ) = ∑_{j=0}^∞ A(j) φ(-j)` on `ℬ_γ`. -/
noncomputable def volterraFunctional {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) : VolterraPhaseSpace d γ →L[ℂ] VolterraVec d :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∑' j : ℕ, Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)
      map_add' := fun φ ψ => by
        have hsum : ∀ η : VolterraPhaseSpace d γ,
            Summable (fun j : ℕ =>
              Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ η j)) := by
          intro η
          refine Summable.of_norm_bounded (hA.2.mul_left ‖η‖) fun j => ?_
          calc ‖Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ η j)‖
              ≤ matOpNorm (A j) * ‖VolterraPhaseSpace.evalNeg γ η j‖ :=
                norm_toEuclideanLin_apply_le _ _
            _ ≤ matOpNorm (A j) * (‖η‖ * Real.exp (γ * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left (VolterraPhaseSpace.norm_evalNeg_le γ η j)
                  (matOpNorm_nonneg _)
            _ = ‖η‖ * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) := by ring
        have hpt : (fun j : ℕ =>
            Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ (φ + ψ) j)) =
            (fun j : ℕ =>
              Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j) +
              Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ ψ j)) := by
          ext j : 1
          simp only [VolterraPhaseSpace.evalNeg, FunLike.coe_add, Pi.add_apply,
            smul_add, map_add]
        rw [hpt]
        exact (hsum φ).tsum_add (hsum ψ)
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply]
        have hsum : Summable (fun j : ℕ =>
            Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)) := by
          refine Summable.of_norm_bounded (hA.2.mul_left ‖φ‖) fun j => ?_
          calc ‖Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)‖
              ≤ matOpNorm (A j) * ‖VolterraPhaseSpace.evalNeg γ φ j‖ :=
                norm_toEuclideanLin_apply_le _ _
            _ ≤ matOpNorm (A j) * (‖φ‖ * Real.exp (γ * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left (VolterraPhaseSpace.norm_evalNeg_le γ φ j)
                  (matOpNorm_nonneg _)
            _ = ‖φ‖ * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) := by ring
        have hpt : (fun j : ℕ =>
            Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ (c • φ) j)) =
            (fun j : ℕ =>
              c • Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)) := by
          ext j : 1
          simp only [VolterraPhaseSpace.evalNeg, FunLike.coe_smul, Pi.smul_apply]
          have hcomm : (Real.exp (γ * (j : ℝ)) : ℂ) • (c • φ j) =
              c • ((Real.exp (γ * (j : ℝ)) : ℂ) • φ j) := by
            rw [smul_smul, mul_comm, ← smul_smul]
          change Matrix.toEuclideanLin (A j) ((Real.exp (γ * (j : ℝ)) : ℂ) • (c • φ j)) =
            c • Matrix.toEuclideanLin (A j) ((Real.exp (γ * (j : ℝ)) : ℂ) • φ j)
          rw [hcomm, map_smul]
        rw [hpt]
        exact hsum.tsum_const_smul c }
    (∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ)))
    (fun φ => by
      have hterm : ∀ j : ℕ,
          ‖Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)‖ ≤
          (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖φ‖ := by
        intro j
        calc ‖Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)‖
            ≤ matOpNorm (A j) * ‖VolterraPhaseSpace.evalNeg γ φ j‖ :=
              norm_toEuclideanLin_apply_le _ _
          _ ≤ matOpNorm (A j) * (‖φ‖ * Real.exp (γ * (j : ℝ))) :=
              mul_le_mul_of_nonneg_left (VolterraPhaseSpace.norm_evalNeg_le γ φ j)
                (matOpNorm_nonneg _)
          _ = (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖φ‖ := by ring
      calc ‖∑' j : ℕ, Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)‖
          ≤ ∑' j : ℕ, ‖Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
              (hA.2.mul_right ‖φ‖))
        _ ≤ ∑' j : ℕ, (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖φ‖ :=
            Summable.tsum_le_tsum hterm
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hA.2.mul_right ‖φ‖))
              (hA.2.mul_right ‖φ‖)
        _ = (∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖φ‖ := tsum_mul_right)

lemma volterraFunctional_apply {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) (φ : VolterraPhaseSpace d γ) :
    volterraFunctional A γ hA φ =
      ∑' j : ℕ, Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j) := by
  unfold volterraFunctional
  rfl

/-- Solution operator `T = T(1) : ℬ_γ →L[ℂ] ℬ_γ` for the autonomous linear Volterra equation. -/
noncomputable def volterraOp {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) :
    VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ :=
  LinearMap.mkContinuous
    { toFun := fun φ => mkDiscreteBounded
        (fun k : ℕ => match k with
          | 0 => volterraFunctional A γ hA φ
          | k + 1 => Real.exp (-γ) • φ k)
        (max ‖volterraFunctional A γ hA φ‖ (Real.exp (-γ) * ‖φ‖))
        (fun k => by
          cases k with
          | zero => exact le_max_left _ _
          | succ k =>
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact (mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.norm_coe_le_norm φ k)
              (Real.exp_nonneg _)).trans (le_max_right _ _))
      map_add' := fun φ ψ => by
        ext k : 1
        cases k <;> simp [map_add, smul_add]
      map_smul' := fun c φ => by
        ext k : 1
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, mkDiscreteBounded_apply]
        cases k with
        | zero => simp [map_smul]
        | succ k =>
          change (Real.exp (-γ) : ℂ) • (c • φ k) = c • ((Real.exp (-γ) : ℂ) • φ k)
          rw [smul_smul, mul_comm, ← smul_smul] }
    (max ‖volterraFunctional A γ hA‖ (Real.exp (-γ)))
    (fun φ => by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro k
      cases k with
      | zero =>
        exact (ContinuousLinearMap.le_opNorm _ φ).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg φ))
      | succ k =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mkDiscreteBounded_apply]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-γ) * ‖φ k‖
            ≤ Real.exp (-γ) * ‖φ‖ :=
              mul_le_mul_of_nonneg_left
                (BoundedContinuousFunction.norm_coe_le_norm φ k) (Real.exp_nonneg _)
          _ ≤ max ‖volterraFunctional A γ hA‖ (Real.exp (-γ)) * ‖φ‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg φ))

lemma volterraOp_evalNeg_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) (φ : VolterraPhaseSpace d γ) :
    VolterraPhaseSpace.evalNeg γ (volterraOp A γ hA φ) 0 = volterraFunctional A γ hA φ := by
  simp [VolterraPhaseSpace.evalNeg, volterraOp]

@[simp]
lemma volterraOp_evalNeg_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) (φ : VolterraPhaseSpace d γ) (k : ℕ) :
    VolterraPhaseSpace.evalNeg γ (volterraOp A γ hA φ) (k + 1) =
      VolterraPhaseSpace.evalNeg γ φ k := by
  simp only [VolterraPhaseSpace.evalNeg, volterraOp,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, mkDiscreteBounded_apply]
  change (Real.exp (γ * ((k + 1 : ℕ) : ℝ)) : ℂ) •
      ((Real.exp (-γ) : ℂ) • φ k) =
    (Real.exp (γ * (k : ℝ)) : ℂ) • φ k
  rw [smul_smul]
  congr 1
  exact_mod_cast (by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring : Real.exp (γ * ((k + 1 : ℕ) : ℝ)) * Real.exp (-γ) = Real.exp (γ * (k : ℝ)))

/-- Impulse injection `Γ : ℂ^d →L[ℂ] ℬ_γ` placing `x` at index `0` and `0` on `k ≥ 1`. -/
noncomputable def volterraGamma (d : ℕ) (γ : ℝ) : VolterraVec d →L[ℂ] VolterraPhaseSpace d γ :=
  LinearMap.mkContinuous
    { toFun := fun x => mkDiscreteBounded
        (fun k : ℕ => match k with | 0 => x | _ + 1 => 0)
        ‖x‖ (fun k => by cases k <;> simp)
      map_add' := fun x y => by ext k : 1; cases k <;> simp
      map_smul' := fun c x => by ext k : 1; cases k <;> simp }
    1
    (fun x => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg x)]
      intro k
      cases k <;> simp)

lemma volterraGamma_evalNeg_zero (d : ℕ) (γ : ℝ) (x : VolterraVec d) :
    VolterraPhaseSpace.evalNeg γ (volterraGamma d γ x) 0 = x := by
  unfold VolterraPhaseSpace.evalNeg volterraGamma
  simp

@[simp]
lemma volterraGamma_evalNeg_succ (d : ℕ) (γ : ℝ) (x : VolterraVec d) (k : ℕ) :
    VolterraPhaseSpace.evalNeg γ (volterraGamma d γ x) (k + 1) = 0 := by
  unfold VolterraPhaseSpace.evalNeg volterraGamma
  simp

/-- Isometric property `‖Γ x‖ = |x|` of the impulse injection. -/
@[simp]
theorem norm_volterraGamma_apply (d : ℕ) (γ : ℝ) (x : VolterraVec d) :
    ‖volterraGamma d γ x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  · calc ‖x‖ = ‖(volterraGamma d γ x) 0‖ := by unfold volterraGamma; simp
      _ ≤ ‖volterraGamma d γ x‖ := BoundedContinuousFunction.norm_coe_le_norm _ 0

/-- Characteristic matrix `Δ(λ) = λ E - ∑_{j=0}^∞ λ^{-j} A(j)`. -/
noncomputable def charMatrix {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  z • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑' j : ℕ, z ^ (-(j : ℤ)) • A j

lemma charMatrix_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    charMatrix A z = z • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑' j : ℕ, z ^ (-(j : ℤ)) • A j := by
  unfold charMatrix
  rfl

/-- Positive shadowing property on `ℤ⁺₀` for the linear Volterra difference equation with
infinite delay. -/
def IsVolterraShadowable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (y : ℤ → VolterraVec d)
      (hyn : ∀ n : ℕ,
        BddAbove (Set.range fun k : ℕ => ‖volterraHistory y n k‖ * Real.exp (-γ * (k : ℝ)))),
      (∀ n : ℕ, ‖y ((n : ℤ) + 1) -
        volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n))‖ ≤ δ) →
      ∃ (φ : VolterraPhaseSpace d γ) (x : ℤ → VolterraVec d)
        (hxn : ∀ n : ℕ,
          BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ)))),
        (∀ k : ℕ, x (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k) ∧
        (∀ n : ℕ, x ((n : ℤ) + 1) =
          volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n))) ∧
        (∀ n : ℕ,
          ‖VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) -
            VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n)‖ ≤ ε)

lemma isVolterraShadowable_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) :
    IsVolterraShadowable A γ hA =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (y : ℤ → VolterraVec d)
          (hyn : ∀ n : ℕ,
            BddAbove (Set.range fun k : ℕ => ‖volterraHistory y n k‖ * Real.exp (-γ * (k : ℝ)))),
          (∀ n : ℕ, ‖y ((n : ℤ) + 1) - volterraFunctional A γ hA
            (VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n))‖ ≤ δ) →
          ∃ (φ : VolterraPhaseSpace d γ) (x : ℤ → VolterraVec d)
            (hxn : ∀ n : ℕ, BddAbove (Set.range fun k : ℕ =>
              ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ)))),
            (∀ k : ℕ, x (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k) ∧
            (∀ n : ℕ, x ((n : ℤ) + 1) = volterraFunctional A γ hA
              (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n))) ∧
            (∀ n : ℕ, ‖VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) -
              VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n)‖ ≤ ε)) := by
  unfold IsVolterraShadowable
  rfl

lemma isVolterraShadowable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {γ : ℝ}
    {hA : HasExponentialKernelDecay A γ} :
    IsVolterraShadowable A γ hA ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (y : ℤ → VolterraVec d)
          (hyn : ∀ n : ℕ,
            BddAbove (Set.range fun k : ℕ => ‖volterraHistory y n k‖ * Real.exp (-γ * (k : ℝ)))),
          (∀ n : ℕ, ‖y ((n : ℤ) + 1) - volterraFunctional A γ hA
            (VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n))‖ ≤ δ) →
          ∃ (φ : VolterraPhaseSpace d γ) (x : ℤ → VolterraVec d)
            (hxn : ∀ n : ℕ, BddAbove (Set.range fun k : ℕ =>
              ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ)))),
            (∀ k : ℕ, x (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k) ∧
            (∀ n : ℕ, x ((n : ℤ) + 1) = volterraFunctional A γ hA
              (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n))) ∧
            (∀ n : ℕ, ‖VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) -
              VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n)‖ ≤ ε) :=
  Iff.rfl

end Papers.arxiv_2401_10767

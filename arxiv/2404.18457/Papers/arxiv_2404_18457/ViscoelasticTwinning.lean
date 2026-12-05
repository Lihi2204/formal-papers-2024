module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_18457.ViscoelasticTwinningWeak
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Twinning Solutions and Violation of Rank-One Convexity

Formalization of Sections 3.1.1–3.1.2 and Lemma 3.1 of `arXiv:2404.18457` (Tzavaras):
- universal uniform-shear solutions (`usmd`) and steady Ball–James twinning solutions,
- dynamic single-interface twinning solutions (`basicsol`) under equilibrium condition `(C)` and
  interlaced periodic oscillating weak solutions (Figure 1),
- Lemma 3.1 in both the paper's strict differential rank-one convexity `(ROC)` form and the
  canonical `Matrix.IsRankOneConvex` form, together with a global `C²` non-vacuity witness.
-/

public section

namespace Papers.arxiv_2404_18457

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### 4. Universal Uniform Shear (`usmd`) and Steady Twinning (Section 3.1.1) -/

/-- Universal uniform-shear motion `y(t, x) = (t F_0 + F_1) x` (`usmd`). -/
def uniformShearY {d : ℕ} (F_0 F_1 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  (p.1 • F_0 + F_1).mulVec p.2.ofLp

/-- Velocity field `v(t, x) = F_0 x` of uniform shear. -/
def uniformShearV {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  F_0.mulVec p.2.ofLp

/-- Deformation gradient `F(t, x) = t F_0 + F_1` of uniform shear. -/
def uniformShearF {d : ℕ} (F_0 F_1 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  p.1 • F_0 + F_1

/-- Strain rate `G(t, x) = F_0` of uniform shear. -/
def uniformShearG {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (_ : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  F_0

@[simp] theorem uniformShearY_apply {d : ℕ} (F_0 F_1 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    uniformShearY F_0 F_1 p = (p.1 • F_0 + F_1).mulVec p.2.ofLp := by rfl

@[simp] theorem uniformShearV_apply {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    uniformShearV F_0 p = F_0.mulVec p.2.ofLp := by rfl

@[simp] theorem uniformShearF_apply {d : ℕ} (F_0 F_1 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    uniformShearF F_0 F_1 p = p.1 • F_0 + F_1 := by rfl

@[simp] theorem uniformShearG_apply {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    uniformShearG F_0 p = F_0 := by rfl

/-- **Universal Uniform Shear (`usmd`)**: `y(t, x) = (t F_0 + F_1) x` solves the Kelvin–Voigt
system for every stored energy gradient `DW` continuous along `t ↦ t F_0 + F_1` on `[1, 2]`. -/
theorem isKelvinVoigtWeakSol_uniformShear {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (F_0 F_1 : Matrix (Fin d) (Fin d) ℝ)
    (hDW : ContinuousOn (fun t : ℝ ↦ DW (t • F_0 + F_1)) (Icc 1 2)) :
    IsKelvinVoigtWeakSol DW (uniformShearF F_0 F_1) (uniformShearV F_0) (uniformShearG F_0) := by
  have h := isKelvinVoigtWeakSol_twoState (DW := DW) F_0 F_1 0 0 0
    (P := fun _ ↦ 0) (h := fun _ ↦ 0) continuous_const measurable_const (fun _ ↦ Or.inl rfl)
    (Or.inl rfl) (fun t _ ↦ by simp) hDW (by simpa using hDW)
  simpa [uniformShearF, uniformShearV, uniformShearG] using h

/-- Steady Ball–James twinning deformation across `x · ν = 0`. -/
noncomputable def steadyTwinningY {d : ℕ} (F_minus F_plus : Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  if inner ℝ p.2 ν < 0 then F_minus.mulVec p.2.ofLp else F_plus.mulVec p.2.ofLp

/-- Steady Ball–James twinning deformation gradient across `x · ν = 0`. -/
noncomputable def steadyTwinningF {d : ℕ} (F_minus F_plus : Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  if inner ℝ p.2 ν < 0 then F_minus else F_plus

@[simp] theorem steadyTwinningY_apply {d : ℕ} (F_minus F_plus : Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    steadyTwinningY F_minus F_plus ν p =
      if inner ℝ p.2 ν < 0 then F_minus.mulVec p.2.ofLp else F_plus.mulVec p.2.ofLp := by rfl

@[simp] theorem steadyTwinningF_apply {d : ℕ} (F_minus F_plus : Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    steadyTwinningF F_minus F_plus ν p =
      if inner ℝ p.2 ν < 0 then F_minus else F_plus := by rfl

/-- Steady twinning deformation is globally continuous when `F_plus - F_minus = a ⊗ ν`. -/
theorem continuous_steadyTwinningY {d : ℕ} {F_minus F_plus : Matrix (Fin d) (Fin d) ℝ}
    {a : Fin d → ℝ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (hjump : F_plus - F_minus = Matrix.vecMulVec a ν.ofLp) :
    Continuous (steadyTwinningY F_minus F_plus ν) :=
  ((continuous_piecewise_linear_iff_hadamard F_minus F_plus hν).mpr ⟨a, hjump⟩).comp continuous_snd

/-- **Steady Twinning Weak Solution (Section 3.1.1)**: under `F_plus - F_minus = a ⊗ ν` and
`(DW(F_plus) - DW(F_minus)) ν = 0`, the steady piecewise-constant deformation gradient with zero
velocity is a weak solution of both elasticity and Kelvin–Voigt viscoelasticity. -/
theorem isKelvinVoigtWeakSol_steadyTwinning {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_minus F_plus : Matrix (Fin d) (Fin d) ℝ}
    {a : Fin d → ℝ} {ν : EuclideanSpace ℝ (Fin d)}
    (hjump : F_plus - F_minus = Matrix.vecMulVec a ν.ofLp)
    (heq : (DW F_plus - DW F_minus).mulVec ν.ofLp = 0) :
    IsKelvinVoigtWeakSol DW (steadyTwinningF F_minus F_plus ν) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hFp : F_minus + Matrix.vecMulVec a ν.ofLp = F_plus := by rw [← hjump]; abel
  have h := isKelvinVoigtWeakSol_twoState (DW := DW) 0 F_minus 0 a ν
    (P := fun _ ↦ 0) (h := fun s ↦ if s < 0 then 0 else 1) continuous_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    (fun s ↦ by split_ifs <;> simp) (Or.inl rfl)
    (fun t _ ↦ by simpa [hFp] using heq)
    (by simpa using continuousOn_const) (by simpa [hFp] using continuousOn_const)
  have hF_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 • (0 + (if inner ℝ p.2 ν < 0 then (0 : ℝ) else 1) •
          Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp) +
        (F_minus + (if inner ℝ p.2 ν < 0 then (0 : ℝ) else 1) • Matrix.vecMulVec a ν.ofLp)) =
      steadyTwinningF F_minus F_plus ν := by
    ext p i j
    simp only [steadyTwinningF_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Matrix.vecMulVec_apply, Pi.zero_apply]
    split_ifs <;> [simp; (rw [← hFp]; simp [Matrix.add_apply, Matrix.vecMulVec_apply])]
  have hv_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦
      (0 : Matrix (Fin d) (Fin d) ℝ).mulVec p.2.ofLp i + (0 : ℝ) * (0 : Fin d → ℝ) i) =
      fun _ ↦ 0 := by ext p i; simp
  have hG_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (0 : Matrix (Fin d) (Fin d) ℝ) +
        (if inner ℝ p.2 ν < 0 then (0 : ℝ) else 1) • Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp) =
      fun _ ↦ 0 := by ext p i j; simp
  rwa [hF_eq, hv_eq, hG_eq] at h

/-- Interchanging `F_minus` and `F_plus` in steady twinning yields a second weak solution. -/
theorem isKelvinVoigtWeakSol_steadyTwinning_swap {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_minus F_plus : Matrix (Fin d) (Fin d) ℝ}
    {a : Fin d → ℝ} {ν : EuclideanSpace ℝ (Fin d)}
    (hjump : F_plus - F_minus = Matrix.vecMulVec a ν.ofLp)
    (heq : (DW F_plus - DW F_minus).mulVec ν.ofLp = 0) :
    IsKelvinVoigtWeakSol DW (steadyTwinningF F_plus F_minus ν) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine isKelvinVoigtWeakSol_steadyTwinning (a := -a) ?_ ?_
  · rw [← neg_sub, hjump]; ext i j; simp [Matrix.vecMulVec_apply]
  · rw [← neg_sub, Matrix.neg_mulVec, heq, neg_zero]

/-! ### 5. Dynamic Twinning (`basicsol`) and Interlaced Periodic Oscillations (Figure 1) -/

/-- Dynamic twinning equilibrium condition `(C)` on `[1, 2]`. -/
def TwinningEquilibriumCond {d : ℕ}
    (DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (F_minus : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ Icc (1 : ℝ) 2,
    (DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) - DW (t • F_minus) +
      Matrix.vecMulVec (b - a) ν.ofLp).mulVec ν.ofLp = 0

@[simp] theorem twinningEquilibriumCond_iff {d : ℕ}
    (DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (F_minus : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) :
    TwinningEquilibriumCond DW F_minus a b ν ↔
      ∀ t ∈ Icc (1 : ℝ) 2,
        (DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) - DW (t • F_minus) +
          Matrix.vecMulVec (b - a) ν.ofLp).mulVec ν.ofLp = 0 := by rfl

/-- Interchange symmetry of condition `(C)`. -/
theorem twinningEquilibriumCond_swap {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_minus : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ}
    {ν : EuclideanSpace ℝ (Fin d)}
    (hC : TwinningEquilibriumCond DW F_minus a b ν) :
    TwinningEquilibriumCond DW (F_minus + Matrix.vecMulVec (b - a) ν.ofLp) b a ν := fun t ht ↦ by
  have h1 : t • (F_minus + Matrix.vecMulVec (b - a) ν.ofLp) +
      t • Matrix.vecMulVec (a - b) ν.ofLp = t • F_minus := by
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have h3 : DW (t • F_minus) - DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) +
      Matrix.vecMulVec (a - b) ν.ofLp =
      -(DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) - DW (t • F_minus) +
        Matrix.vecMulVec (b - a) ν.ofLp) := by
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [h1, smul_add, h3, Matrix.neg_mulVec, hC t ht, neg_zero]

private lemma twoState_jump_of_twinningCond {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_0 : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ} {ν : EuclideanSpace ℝ (Fin d)}
    (hC : TwinningEquilibriumCond DW (F_0 + Matrix.vecMulVec a ν.ofLp) a b ν)
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    ((DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp + Matrix.vecMulVec (b - a) ν.ofLp) +
          (0 + Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp)) +
        (F_0 + Matrix.vecMulVec a ν.ofLp + Matrix.vecMulVec (b - a) ν.ofLp)) -
      (DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp) + 0) +
        (F_0 + Matrix.vecMulVec a ν.ofLp))).mulVec ν.ofLp = 0 := by
  have hCt := hC t ht
  have harg : t • (F_0 + Matrix.vecMulVec a ν.ofLp + Matrix.vecMulVec (b - a) ν.ofLp) +
      (0 + Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp) =
      t • (F_0 + Matrix.vecMulVec a ν.ofLp) + t • Matrix.vecMulVec (b - a) ν.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply]
  have hM : (DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp + Matrix.vecMulVec (b - a) ν.ofLp) +
        (0 + Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp)) +
      (F_0 + Matrix.vecMulVec a ν.ofLp + Matrix.vecMulVec (b - a) ν.ofLp)) -
    (DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp) + 0) + (F_0 + Matrix.vecMulVec a ν.ofLp)) =
    DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp) + t • Matrix.vecMulVec (b - a) ν.ofLp) -
      DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp)) + Matrix.vecMulVec (b - a) ν.ofLp := by
    rw [harg, add_zero]; abel
  rwa [hM]

/-- Single-interface dynamic twinning displacement `y(t, x)` (`basicsol`). -/
noncomputable def dynamicTwinningY {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  if inner ℝ p.2 ν < 0 then (p.1 • (F_0 + Matrix.vecMulVec a ν.ofLp)).mulVec p.2.ofLp
  else (p.1 • (F_0 + Matrix.vecMulVec b ν.ofLp)).mulVec p.2.ofLp

/-- Single-interface dynamic twinning velocity `v(t, x)` (`basicsol`). -/
noncomputable def dynamicTwinningV {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  if inner ℝ p.2 ν < 0 then (F_0 + Matrix.vecMulVec a ν.ofLp).mulVec p.2.ofLp
  else (F_0 + Matrix.vecMulVec b ν.ofLp).mulVec p.2.ofLp

/-- Single-interface dynamic twinning deformation gradient `F(t, x)` (`basicsol`). -/
noncomputable def dynamicTwinningF {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  if inner ℝ p.2 ν < 0 then p.1 • (F_0 + Matrix.vecMulVec a ν.ofLp)
  else p.1 • (F_0 + Matrix.vecMulVec b ν.ofLp)

/-- Single-interface dynamic twinning stretch tensor `G(t, x) = ∇v(t, x)` (`basicsol`). -/
noncomputable def dynamicTwinningG {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  if inner ℝ p.2 ν < 0 then F_0 + Matrix.vecMulVec a ν.ofLp
  else F_0 + Matrix.vecMulVec b ν.ofLp

@[simp] theorem dynamicTwinningY_apply {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dynamicTwinningY F_0 a b ν p = p.1 • dynamicTwinningV F_0 a b ν p := by
  simp only [dynamicTwinningY, dynamicTwinningV]; split_ifs <;> rw [Matrix.smul_mulVec]

@[simp] theorem dynamicTwinningV_apply {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dynamicTwinningV F_0 a b ν p =
      if inner ℝ p.2 ν < 0 then (F_0 + Matrix.vecMulVec a ν.ofLp).mulVec p.2.ofLp
      else (F_0 + Matrix.vecMulVec b ν.ofLp).mulVec p.2.ofLp := by rfl

@[simp] theorem dynamicTwinningF_apply {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dynamicTwinningF F_0 a b ν p = p.1 • dynamicTwinningG F_0 a b ν p := by
  simp only [dynamicTwinningF, dynamicTwinningG]; split_ifs <;> rfl

@[simp] theorem dynamicTwinningG_apply {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dynamicTwinningG F_0 a b ν p =
      if inner ℝ p.2 ν < 0 then F_0 + Matrix.vecMulVec a ν.ofLp
      else F_0 + Matrix.vecMulVec b ν.ofLp := by rfl

/-- Velocity `v` of (`basicsol`) is globally continuous across `x · ν = 0`. -/
theorem continuous_dynamicTwinningV {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    Continuous (dynamicTwinningV F_0 a b ν) := by
  have hjump : (F_0 + Matrix.vecMulVec b ν.ofLp) - (F_0 + Matrix.vecMulVec a ν.ofLp) =
      Matrix.vecMulVec (b - a) ν.ofLp := by ext i j; simp [Matrix.vecMulVec_apply]; ring
  exact ((continuous_piecewise_linear_iff_hadamard _ _ hν).mpr ⟨b - a, hjump⟩).comp continuous_snd

/-- Displacement `y` of (`basicsol`) is globally continuous across `x · ν = 0`. -/
theorem continuous_dynamicTwinningY {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    Continuous (dynamicTwinningY F_0 a b ν) := by
  have h : dynamicTwinningY F_0 a b ν = fun p ↦ p.1 • dynamicTwinningV F_0 a b ν p := by
    ext p i; simp
  rw [h]; exact continuous_fst.smul (continuous_dynamicTwinningV F_0 a b hν)

/-- **Dynamic Single-Interface Twinning Weak Solution (`basicsol`)**: under condition `(C)`,
`(dynamicTwinningF, dynamicTwinningV, dynamicTwinningG)` satisfies `IsKelvinVoigtWeakSol`. -/
theorem isKelvinVoigtWeakSol_dynamicTwinning {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_0 : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (hC : TwinningEquilibriumCond DW (F_0 + Matrix.vecMulVec a ν.ofLp) a b ν)
    (hDW_m : ContinuousOn (fun t : ℝ ↦ DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp))) (Icc 1 2))
    (hDW_p : ContinuousOn (fun t : ℝ ↦ DW (t • (F_0 + Matrix.vecMulVec b ν.ofLp))) (Icc 1 2)) :
    IsKelvinVoigtWeakSol DW (dynamicTwinningF F_0 a b ν) (dynamicTwinningV F_0 a b ν)
      (dynamicTwinningG F_0 a b ν) := by
  have hFp : (F_0 + Matrix.vecMulVec a ν.ofLp) + Matrix.vecMulVec (b - a) ν.ofLp =
      F_0 + Matrix.vecMulVec b ν.ofLp := by ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hP_cont : Continuous (fun s : ℝ ↦ if s < 0 then (0 : ℝ) else s) := by
    rw [show (fun s : ℝ ↦ if s < 0 then (0 : ℝ) else s) = fun s ↦ max s 0 from funext fun s ↦ by
      split_ifs with hs
      · exact (max_eq_right (le_of_lt hs)).symm
      · exact (max_eq_left (not_lt.mp hs)).symm]
    exact continuous_id.max continuous_const
  have hmain := isKelvinVoigtWeakSol_twoState (DW := DW) (F_0 + Matrix.vecMulVec a ν.ofLp) 0
    (b - a) 0 ν hP_cont (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    (fun s ↦ by split_ifs <;> simp) (Or.inr ⟨hν, fun h1 h2 ↦ ibp_1d_posPart h1 h2⟩)
    (fun _ ht ↦ twoState_jump_of_twinningCond hC ht)
    (by simpa using hDW_m) (by simpa [hFp] using hDW_p)
  have hF_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 • (F_0 + Matrix.vecMulVec a ν.ofLp +
        (if inner ℝ p.2 ν < 0 then (0 : ℝ) else 1) • Matrix.vecMulVec (b - a) ν.ofLp) +
      (0 + (if inner ℝ p.2 ν < 0 then (0 : ℝ) else 1) •
        Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp)) = dynamicTwinningF F_0 a b ν := by
    ext p i j
    simp only [dynamicTwinningF, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.zero_apply, Matrix.zero_apply, smul_eq_mul]
    split_ifs <;> simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      smul_eq_mul] <;> ring
  have hG_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      F_0 + Matrix.vecMulVec a ν.ofLp +
        (if inner ℝ p.2 ν < 0 then (0 : ℝ) else 1) • Matrix.vecMulVec (b - a) ν.ofLp) =
      dynamicTwinningG F_0 a b ν := by
    ext p i j
    simp only [dynamicTwinningG, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, smul_eq_mul]
    split_ifs <;> simp only [Matrix.add_apply, Matrix.vecMulVec_apply] <;> ring
  have hV_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun i ↦
      (F_0 + Matrix.vecMulVec a ν.ofLp).mulVec p.2.ofLp i +
        (if inner ℝ p.2 ν < 0 then (0 : ℝ) else inner ℝ p.2 ν) * (b - a) i) =
      dynamicTwinningV F_0 a b ν := by
    ext p i; simp only [dynamicTwinningV, Pi.sub_apply]
    split_ifs with hx
    · simp
    · conv_rhs => rw [← hFp, Matrix.add_mulVec, Pi.add_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.sub_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [hF_eq, hV_eq, hG_eq] at hmain

/-- Interlaced periodic oscillating stretch tensor `∇v(t, x)` (Figure 1). -/
noncomputable def periodicTwinningG {d : ℕ} (θ : ℝ) (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  F_0 + Matrix.vecMulVec a ν.ofLp +
    periodicStep θ 0 1 (inner ℝ p.2 ν) • Matrix.vecMulVec (b - a) ν.ofLp

/-- Interlaced periodic oscillating deformation gradient `∇y(t, x) = t ∇v(t, x)` (Figure 1). -/
noncomputable def periodicTwinningF {d : ℕ} (θ : ℝ) (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  p.1 • periodicTwinningG θ F_0 a b ν p

/-- Interlaced periodic oscillating velocity `v(t, x)` (Figure 1). -/
noncomputable def periodicTwinningV {d : ℕ} (θ : ℝ) (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ (F_0 + Matrix.vecMulVec a ν.ofLp).mulVec p.2.ofLp i +
    periodicPrimitive θ 0 1 (inner ℝ p.2 ν) * (b i - a i)

/-- Interlaced periodic oscillating displacement `y(t, x) = t v(t, x)` (Figure 1). -/
noncomputable def periodicTwinningY {d : ℕ} (θ : ℝ) (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  p.1 • periodicTwinningV θ F_0 a b ν p

@[simp] theorem periodicTwinningF_apply {d : ℕ} (θ : ℝ) (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    periodicTwinningF θ F_0 a b ν p = p.1 • periodicTwinningG θ F_0 a b ν p := by rfl

@[simp] theorem periodicTwinningY_apply {d : ℕ} (θ : ℝ) (F_0 : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    periodicTwinningY θ F_0 a b ν p = p.1 • periodicTwinningV θ F_0 a b ν p := by rfl

/-- On every strip `k < x · ν < k + θ`, `periodicTwinningF` equals `t (F_0 + a ⊗ ν)`. -/
theorem periodicTwinningF_eq_left {d : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (F_0 : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    {p : ℝ × EuclideanSpace ℝ (Fin d)} {k : ℤ}
    (h1 : (k : ℝ) < inner ℝ p.2 ν) (h2 : inner ℝ p.2 ν < k + θ) :
    periodicTwinningF θ F_0 a b ν p = p.1 • (F_0 + Matrix.vecMulVec a ν.ofLp) := by
  rw [periodicTwinningF, periodicTwinningG, periodicStep_eq_left hθ h1 h2, zero_smul, add_zero]

/-- On every strip `k + θ < x · ν < k + 1`, `periodicTwinningF` equals `t (F_0 + b ⊗ ν)`. -/
theorem periodicTwinningF_eq_right {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (F_0 : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d))
    {p : ℝ × EuclideanSpace ℝ (Fin d)} {k : ℤ}
    (h1 : (k : ℝ) + θ < inner ℝ p.2 ν) (h2 : inner ℝ p.2 ν < k + 1) :
    periodicTwinningF θ F_0 a b ν p = p.1 • (F_0 + Matrix.vecMulVec b ν.ofLp) := by
  rw [periodicTwinningF, periodicTwinningG, periodicStep_eq_right hθ h1 h2, one_smul]
  congr 1; ext i j; simp [Matrix.vecMulVec_apply]; ring

/-- Velocity `v` of the interlaced periodic twinning solution is globally continuous. -/
theorem continuous_periodicTwinningV {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (F_0 : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    Continuous (periodicTwinningV θ F_0 a b ν) :=
  continuous_pi fun i ↦
    (((continuous_apply i).comp (continuous_mulVec_ofLp _)).comp continuous_snd).add
      (((continuous_periodicPrimitive hθ0 hθ1 0 1).comp
        ((continuous_id.inner continuous_const).comp continuous_snd)).mul continuous_const)

/-- Displacement `y` of the interlaced periodic twinning solution is globally continuous. -/
theorem continuous_periodicTwinningY {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (F_0 : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    Continuous (periodicTwinningY θ F_0 a b ν) :=
  continuous_fst.smul (continuous_periodicTwinningV hθ0 hθ1 F_0 a b ν)

/-- **Interlaced Periodic Oscillating Weak Solution (Figure 1)**: under condition `(C)`,
for any volume fraction `θ ∈ (0, 1)`, the periodic twinning fields solve the Kelvin–Voigt system
weakly on `(1, 2) × ℝ^d`. -/
theorem isKelvinVoigtWeakSol_periodicTwinning {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_0 : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (hC : TwinningEquilibriumCond DW (F_0 + Matrix.vecMulVec a ν.ofLp) a b ν)
    (hDW_m : ContinuousOn (fun t : ℝ ↦ DW (t • (F_0 + Matrix.vecMulVec a ν.ofLp))) (Icc 1 2))
    (hDW_p : ContinuousOn (fun t : ℝ ↦ DW (t • (F_0 + Matrix.vecMulVec b ν.ofLp))) (Icc 1 2)) :
    IsKelvinVoigtWeakSol DW (periodicTwinningF θ F_0 a b ν)
      (periodicTwinningV θ F_0 a b ν) (periodicTwinningG θ F_0 a b ν) := by
  have hFp : (F_0 + Matrix.vecMulVec a ν.ofLp) + Matrix.vecMulVec (b - a) ν.ofLp =
      F_0 + Matrix.vecMulVec b ν.ofLp := by ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hmain := isKelvinVoigtWeakSol_twoState (DW := DW) (F_0 + Matrix.vecMulVec a ν.ofLp) 0
    (b - a) 0 ν (continuous_periodicPrimitive (le_of_lt hθ0) (le_of_lt hθ1) 0 1)
    (measurable_periodicStep θ 0 1) (fun s ↦ by rw [periodicStep_apply]; split_ifs <;> simp)
    (Or.inr ⟨hν, fun h1 h2 ↦ by
      simpa using integral_periodicPrimitive_mul_deriv hθ0 hθ1 one_pos 0 1 h1 h2⟩)
    (fun _ ht ↦ twoState_jump_of_twinningCond hC ht)
    (by simpa using hDW_m) (by simpa [hFp] using hDW_p)
  have hF_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 • (F_0 + Matrix.vecMulVec a ν.ofLp +
        periodicStep θ 0 1 (inner ℝ p.2 ν) • Matrix.vecMulVec (b - a) ν.ofLp) +
      (0 + periodicStep θ 0 1 (inner ℝ p.2 ν) •
        Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp)) = periodicTwinningF θ F_0 a b ν := by
    ext p i j
    simp only [periodicTwinningF, periodicTwinningG, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, Matrix.vecMulVec_apply, Pi.zero_apply, smul_eq_mul]; ring
  have hV_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun i ↦
      (F_0 + Matrix.vecMulVec a ν.ofLp).mulVec p.2.ofLp i +
        periodicPrimitive θ 0 1 (inner ℝ p.2 ν) * (b - a) i) =
      periodicTwinningV θ F_0 a b ν := by ext p i; rfl
  have hG_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      F_0 + Matrix.vecMulVec a ν.ofLp +
        periodicStep θ 0 1 (inner ℝ p.2 ν) • Matrix.vecMulVec (b - a) ν.ofLp) =
      periodicTwinningG θ F_0 a b ν := rfl
  rwa [hF_eq, hV_eq, hG_eq] at hmain

/-! ### 6. Lemma 3.1: Violation of Rank-One Convexity (`ROC` and `Matrix.IsRankOneConvex`) -/

/-- Strict differential rank-one convexity `(ROC)` on a domain `D`. -/
def StrictRankOneConvexOn {d : ℕ} (D : Set (Matrix (Fin d) (Fin d) ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ → ℝ) : Prop :=
  ∀ F ∈ D, ∀ (ξ : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)),
    ξ ≠ 0 → ‖ν‖ = 1 →
    0 < deriv (deriv (fun s : ℝ ↦ W (F + s • Matrix.vecMulVec ξ ν.ofLp))) 0

@[simp] theorem strictRankOneConvexOn_iff {d : ℕ} (D : Set (Matrix (Fin d) (Fin d) ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    StrictRankOneConvexOn D W ↔
      ∀ F ∈ D, ∀ (ξ : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)),
        ξ ≠ 0 → ‖ν‖ = 1 →
        0 < deriv (deriv (fun s : ℝ ↦ W (F + s • Matrix.vecMulVec ξ ν.ofLp))) 0 := by rfl

/-- For a `C²` energy `W`, the second directional derivative along `ξ ⊗ ν` equals the coordinate
Legendre–Hadamard Hessian sum `∑ i j α β, (∂²W / ∂F_{iα} ∂F_{jβ})(F) ν_α ν_β ξ_i ξ_j`. -/
theorem deriv2_rankOneLine_eq_hessian_sum {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (F : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    deriv (deriv (fun s : ℝ ↦ W (F + s • Matrix.vecMulVec ξ ν.ofLp))) 0 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ α : Fin d, ∑ β : Fin d,
        fderiv ℝ (fderiv ℝ W) F (Matrix.single i α 1) (Matrix.single j β 1) *
          ν.ofLp α * ν.ofLp β * ξ i * ξ j := by
  set X : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec ξ ν.ofLp
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ F + r • X) X s := fun s ↦ by
    have h := ((hasDerivAt_id s).smul_const X).const_add F
    rwa [one_smul] at h
  have hd1 : deriv (fun s : ℝ ↦ W (F + s • X)) = fun s ↦ fderiv ℝ W (F + s • X) X := funext fun s ↦
    ((hW.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ W (F + s • X))) 0 = fderiv ℝ (fderiv ℝ W) F X X := by
    rw [hd1]
    have hfW := hW.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hcomp := (hfW.differentiable one_ne_zero (F + (0 : ℝ) • X)).hasFDerivAt.comp_hasDerivAt 0
      (hline 0)
    have hclm := (hcomp.clm_apply (hasDerivAt_const 0 X)).deriv
    rw [zero_smul, add_zero, Function.comp_apply, map_zero, add_zero] at hclm
    exact hclm
  rw [hd2]
  have hX_expand : X = ∑ i : Fin d, ∑ α : Fin d, (ξ i * ν.ofLp α) • Matrix.single i α (1 : ℝ) := by
    ext i α
    simp only [X, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i
        (fun b _ hb ↦ Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hb)
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single α (fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hc)
        (fun hα ↦ absurd (Finset.mem_univ α) hα)]
    simp
  conv_lhs => rw [hX_expand]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin d, ∑ β : Fin d, ξ j * ν.ofLp β *
          ∑ i : Fin d, ∑ α : Fin d, ξ i * ν.ofLp α *
            fderiv ℝ (fderiv ℝ W) F (Matrix.single i α 1) (Matrix.single j β 1)
      = ∑ j : Fin d, ∑ β : Fin d, ∑ i : Fin d, ∑ α : Fin d,
          fderiv ℝ (fderiv ℝ W) F (Matrix.single i α 1) (Matrix.single j β 1) *
            ν.ofLp α * ν.ofLp β * ξ i * ξ j := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ j : Fin d, ∑ i : Fin d, ∑ β : Fin d, ∑ α : Fin d,
          fderiv ℝ (fderiv ℝ W) F (Matrix.single i α 1) (Matrix.single j β 1) *
            ν.ofLp α * ν.ofLp β * ξ i * ξ j :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ β : Fin d, ∑ α : Fin d,
          fderiv ℝ (fderiv ℝ W) F (Matrix.single i α 1) (Matrix.single j β 1) *
            ν.ofLp α * ν.ofLp β * ξ i * ξ j := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ α : Fin d, ∑ β : Fin d,
          fderiv ℝ (fderiv ℝ W) F (Matrix.single i α 1) (Matrix.single j β 1) *
            ν.ofLp α * ν.ofLp β * ξ i * ξ j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private lemma sum_sq_sub_pos {d : ℕ} {a b : Fin d → ℝ} (hab : b ≠ a) :
    0 < ∑ i : Fin d, (b i - a i) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, b i ≠ a i := by
    by_contra hall; push Not at hall; exact hab (funext hall)
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
    sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩

private lemma deriv_sub_eq_neg_norm_sq_of_condC {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_minus : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {t : ℝ}
    (hgrad : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp))
        (Matrix.frobInner (DW (t • F_minus + s • Matrix.vecMulVec (b - a) ν.ofLp))
          (Matrix.vecMulVec (b - a) ν.ofLp)) s)
    (ht0 : 0 ≤ t)
    (hCt : (DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) - DW (t • F_minus) +
      Matrix.vecMulVec (b - a) ν.ofLp).mulVec ν.ofLp = 0) :
    deriv (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp)) t -
      deriv (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp)) 0 =
      -∑ i : Fin d, (b i - a i) ^ 2 := by
  set X : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec (b - a) ν.ofLp
  rw [(hgrad t ⟨ht0, le_rfl⟩).deriv, (hgrad 0 ⟨le_rfl, ht0⟩).deriv]
  simp only [zero_smul, add_zero, Matrix.frobInner_eq_sum, X, Matrix.vecMulVec_apply, Pi.sub_apply]
  have hν_sq : ∑ α : Fin d, ν.ofLp α * ν.ofLp α = 1 := by
    have h := real_inner_self_eq_norm_sq ν
    rw [hν, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, star_trivial] using h
  have hdot : ∑ i : Fin d, (b i - a i) *
      ((DW (t • F_minus + t • X) - DW (t • F_minus) + X).mulVec ν.ofLp i) = 0 := by simp [hCt]
  have hexp : ∑ i : Fin d, (b i - a i) *
      ((DW (t • F_minus + t • X) - DW (t • F_minus) + X).mulVec ν.ofLp i) =
      (∑ i : Fin d, ∑ α : Fin d, DW (t • F_minus + t • X) i α * ((b i - a i) * ν.ofLp α)) -
        (∑ i : Fin d, ∑ α : Fin d, DW (t • F_minus) i α * ((b i - a i) * ν.ofLp α)) +
        ∑ i : Fin d, (b i - a i) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sub_apply, X,
      Matrix.vecMulVec_apply, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : (b i - a i) ^ 2 = ∑ α : Fin d, (b i - a i) * ((b i - a i) * ν.ofLp α * ν.ofLp α) := by
      calc (b i - a i) ^ 2 = (b i - a i) ^ 2 * (∑ α, ν.ofLp α * ν.ofLp α) := by rw [hν_sq, mul_one]
        _ = ∑ α, (b i - a i) * ((b i - a i) * ν.ofLp α * ν.ofLp α) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [h1, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hexp] at hdot; linarith

/-- **Lemma 3.1 (Strict Differential `(ROC)` Form)**: if condition `(C)` holds at `t > 0` with
`b ≠ a`, `‖ν‖ = 1`, and the rank-one segment `{t F_- + s (b - a) ⊗ ν | s ∈ [0, t]}` lies in `D`
on which `W` is `C²` along the line with gradient `DW`, then `(ROC)` is violated on `D`. -/
theorem not_strictRankOneConvexOn_of_twinningCond {d : ℕ}
    {D : Set (Matrix (Fin d) (Fin d) ℝ)}
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_minus : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (hab : b ≠ a)
    {t : ℝ} (ht : 0 < t)
    (hseg : ∀ s ∈ Icc (0 : ℝ) t, t • F_minus + s • Matrix.vecMulVec (b - a) ν.ofLp ∈ D)
    (hgrad : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp))
        (Matrix.frobInner (DW (t • F_minus + s • Matrix.vecMulVec (b - a) ν.ofLp))
          (Matrix.vecMulVec (b - a) ν.ofLp)) s)
    (hC2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp))
      (Icc 0 t))
    (hCt : (DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) - DW (t • F_minus) +
      Matrix.vecMulVec (b - a) ν.ofLp).mulVec ν.ofLp = 0) :
    ¬ StrictRankOneConvexOn D W := by
  intro hROC
  set X : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec (b - a) ν.ofLp
  set φ : ℝ → ℝ := fun r ↦ W (t • F_minus + r • X)
  have hjump := deriv_sub_eq_neg_norm_sq_of_condC hν hgrad (le_of_lt ht) hCt
  have hpos_sum := sum_sq_sub_pos hab
  have hderiv2_pos : ∀ s ∈ Ioo (0 : ℝ) t, 0 < deriv (deriv φ) s := fun s hs ↦ by
    have hshift : (fun r : ℝ ↦ W ((t • F_minus + s • X) + r • X)) = fun r ↦ φ (r + s) := by
      ext r; dsimp only [φ]; rw [add_comm r s, add_smul, ← add_assoc]
    have hd2 : deriv (deriv (fun r : ℝ ↦ φ (r + s))) 0 = deriv (deriv φ) s := by
      rw [show deriv (fun r : ℝ ↦ φ (r + s)) = fun r ↦ deriv φ (r + s) from
        funext fun r ↦ deriv_comp_add_const φ s r, deriv_comp_add_const (deriv φ) s 0, zero_add]
    have h := hROC (t • F_minus + s • X) (hseg s (Ioo_subset_Icc_self hs)) (b - a) ν
      (sub_ne_zero.mpr hab) hν
    rwa [hshift, hd2] at h
  have hC1_dφ : ContDiffOn ℝ 1 (deriv φ) (Icc 0 t) := by
    have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) t) := uniqueDiffOn_Icc ht
    refine (hC2.derivWithin huniq (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr fun s hs ↦ ?_
    rw [(hgrad s hs).deriv, (hgrad s hs).hasDerivWithinAt.derivWithin (huniq s hs)]
  have hdiff1 : ∀ s ∈ interior (Icc (0 : ℝ) t),
      DifferentiableWithinAt ℝ (deriv φ) (interior (Icc 0 t)) s := fun s hs ↦ by
    have hs' : s ∈ Ioo (0 : ℝ) t := by simpa [interior_Icc] using hs
    exact ((hC1_dφ.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hs'.1 hs'.2)).differentiableWithinAt
  have hmono : deriv φ 0 ≤ deriv φ t :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hC1_dφ.continuousOn hdiff1
      (fun s hs ↦ le_of_lt (hderiv2_pos s (by simpa [interior_Icc] using hs)))
      ⟨le_rfl, le_of_lt ht⟩ ⟨le_of_lt ht, le_rfl⟩ (le_of_lt ht)
  linarith

/-- **Lemma 3.1 (Canonical `Matrix.IsRankOneConvex` Form)**: if condition `(C)` holds at `t > 0`
with `b ≠ a`, `‖ν‖ = 1`, and `W` is differentiable along the rank-one line with derivative `DW`,
then `¬ Matrix.IsRankOneConvex W`. -/
theorem not_isRankOneConvex_of_twinningCond {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {F_minus : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (hab : b ≠ a)
    {t : ℝ} (ht : 0 < t)
    (hgrad : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp))
        (Matrix.frobInner (DW (t • F_minus + s • Matrix.vecMulVec (b - a) ν.ofLp))
          (Matrix.vecMulVec (b - a) ν.ofLp)) s)
    (hCt : (DW (t • F_minus + t • Matrix.vecMulVec (b - a) ν.ofLp) - DW (t • F_minus) +
      Matrix.vecMulVec (b - a) ν.ofLp).mulVec ν.ofLp = 0) :
    ¬ Matrix.IsRankOneConvex W := by
  intro hROC
  have hconv := hROC.convexOn_vecMulVec (t • F_minus) (b - a) ν.ofLp
  have hjump := deriv_sub_eq_neg_norm_sq_of_condC hν hgrad (le_of_lt ht) hCt
  have hpos_sum := sum_sq_sub_pos hab
  have hle : deriv (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp)) 0 ≤
      deriv (fun r : ℝ ↦ W (t • F_minus + r • Matrix.vecMulVec (b - a) ν.ofLp)) t :=
    le_trans
      (hconv.deriv_le_slope (Set.mem_univ 0) (Set.mem_univ t) ht
        (hgrad 0 ⟨le_rfl, le_of_lt ht⟩).differentiableAt)
      (hconv.slope_le_deriv (Set.mem_univ 0) (Set.mem_univ t) ht
        (hgrad t ⟨le_of_lt ht, le_rfl⟩).differentiableAt)
  linarith

/-! ### 7. Smooth Global `C²` Non-Vacuity Witness -/

/-- Explicit global `C²` scalar spline `g(s) = -s - (max (1 - s) 0)⁴ / 4` satisfying `g'(0) = 0`
and `g'(s) = -1` for all `s ≥ 1`. -/
noncomputable def twinningWitnessSpline (s : ℝ) : ℝ :=
  -s - max (1 - s) 0 ^ 4 / 4

/-- First derivative `g'(s) = -1 + (max (1 - s) 0)³` of `twinningWitnessSpline`. -/
def twinningWitnessSplineDeriv (s : ℝ) : ℝ :=
  -1 + max (1 - s) 0 ^ 3

/-- Second derivative `g''(s) = -3 (max (1 - s) 0)²` of `twinningWitnessSpline`. -/
def twinningWitnessSplineDeriv2 (s : ℝ) : ℝ :=
  -3 * max (1 - s) 0 ^ 2

/-- Concrete `C²` stored energy `W(F) = g(F_{00})` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def twinningWitnessEnergy (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  twinningWitnessSpline (F 0 0)

/-- Matrix gradient `DW(F)` of `twinningWitnessEnergy`. -/
def twinningWitnessDW (F : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single 0 0 (twinningWitnessSplineDeriv (F 0 0))

private lemma hasDerivAt_posPart_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * max u 0 ^ (n + 1)) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ max x 0 ^ (n + 2)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx; simp [max_eq_right (le_of_lt hx)]
    simpa [max_eq_right (le_of_lt hlt)] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [max_self, zero_pow (Nat.succ_ne_zero n),
      mul_zero, zero_add, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (n + 1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
        abs_of_nonneg (le_max_right t 0)]
      have hle : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
      have hpow : max t 0 ^ (n + 2) ≤ |t| ^ (n + 2) := pow_le_pow_left₀ (le_max_right t 0) hle _
      have hpos : (0 : ℝ) < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht)
      calc |t|⁻¹ * max t 0 ^ (n + 2) ≤ |t|⁻¹ * |t| ^ (n + 2) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| ^ (n + 1) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    · have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (n + 1)) (𝓝 (0 : ℝ)) (𝓝 (|0| ^ (n + 1))) :=
        (continuous_abs.pow (n + 1)).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
  · have hev : (fun x : ℝ ↦ max x 0 ^ (n + 2)) =ᶠ[𝓝 u] fun x ↦ x ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx; simp [max_eq_left (le_of_lt hx)]
    simpa [max_eq_left (le_of_lt hgt)] using
      ((hasDerivAt_id u).pow (n + 2)).congr_of_eventuallyEq hev

private lemma hasDerivAt_twinningWitnessSpline (s : ℝ) :
    HasDerivAt twinningWitnessSpline (twinningWitnessSplineDeriv s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have h2 := ((hasDerivAt_posPart_pow 2 (1 - s)).comp s h1).div_const 4
  have h3 := (hasDerivAt_id s).neg.sub h2
  have hder : -1 - ((2 + 2 : ℕ) : ℝ) * max (1 - s) 0 ^ (2 + 1) * (-1) / 4 =
      twinningWitnessSplineDeriv s := by
    dsimp [twinningWitnessSplineDeriv]; ring
  exact (h3.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv hder

private lemma hasDerivAt_twinningWitnessSplineDeriv (s : ℝ) :
    HasDerivAt twinningWitnessSplineDeriv (twinningWitnessSplineDeriv2 s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have h2 := (hasDerivAt_posPart_pow 1 (1 - s)).comp s h1
  have h3 := (hasDerivAt_const s (-1 : ℝ)).add h2
  have hder : 0 + ((1 + 2 : ℕ) : ℝ) * max (1 - s) 0 ^ (1 + 1) * (-1) =
      twinningWitnessSplineDeriv2 s := by
    dsimp [twinningWitnessSplineDeriv2]; ring
  exact (h3.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv hder

/-- The scalar witness spline is globally `C²` on `ℝ`. -/
theorem contDiff_twinningWitnessSpline : ContDiff ℝ 2 twinningWitnessSpline := by
  change ContDiff ℝ ((1 : ℕ) + 1) twinningWitnessSpline
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_twinningWitnessSpline s).differentiableAt, by simp, ?_⟩
  rw [show deriv twinningWitnessSpline = twinningWitnessSplineDeriv from
    funext fun s ↦ (hasDerivAt_twinningWitnessSpline s).deriv]
  change ContDiff ℝ 1 twinningWitnessSplineDeriv
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_twinningWitnessSplineDeriv s).differentiableAt, ?_⟩
  rw [show deriv twinningWitnessSplineDeriv = twinningWitnessSplineDeriv2 from
    funext fun s ↦ (hasDerivAt_twinningWitnessSplineDeriv s).deriv]
  exact continuous_const.mul (((continuous_const.sub continuous_id).max continuous_const).pow 2)

/-- **Non-Vacuity Witness for Section 3.1**: `twinningWitnessEnergy` is globally `C²` on
`Matrix (Fin 2) (Fin 2) ℝ`, satisfies condition `(C)` identically for `t ∈ [1, 2]` with
`F_0 = 0`, `a = 0`, `b = ![1, 0]`, `ν = e_0`, violates both `(ROC)` and canonical
`Matrix.IsRankOneConvex`, and admits interlaced periodic twinning weak solutions. -/
theorem exists_smooth_twinning_witness :
    ContDiff ℝ 2 twinningWitnessEnergy ∧
    TwinningEquilibriumCond twinningWitnessDW
      (0 + Matrix.vecMulVec (0 : Fin 2 → ℝ) (EuclideanSpace.single 0 1).ofLp)
      0 ![1, 0] (EuclideanSpace.single 0 1) ∧
    ¬ StrictRankOneConvexOn Set.univ twinningWitnessEnergy ∧
    ¬ Matrix.IsRankOneConvex twinningWitnessEnergy ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      IsKelvinVoigtWeakSol twinningWitnessDW
        (periodicTwinningF θ 0 0 ![1, 0] (EuclideanSpace.single 0 1))
        (periodicTwinningV θ 0 0 ![1, 0] (EuclideanSpace.single 0 1))
        (periodicTwinningG θ 0 0 ![1, 0] (EuclideanSpace.single 0 1))) := by
  set a : Fin 2 → ℝ := 0
  set b : Fin 2 → ℝ := ![1, 0]
  set ν : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  have hν0 : ν.ofLp 0 = 1 := by simp [ν, EuclideanSpace.single]
  have hν1 : ν.ofLp 1 = 0 := by simp [ν, EuclideanSpace.single]
  have hab : b ≠ a := fun h ↦ by have h0 := congr_fun h 0; norm_num [a, b] at h0
  have hC2 : ContDiff ℝ 2 twinningWitnessEnergy := by
    let proj : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun F ↦ F 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply 0).comp (continuous_apply 0) }
    exact contDiff_twinningWitnessSpline.comp proj.contDiff
  have h00_line : ∀ c r : ℝ,
      (c • ((0 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec a ν.ofLp) +
        r • Matrix.vecMulVec (b - a) ν.ofLp) 0 0 = r := fun c r ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.zero_apply, smul_eq_mul, a, b, hν0, Matrix.cons_val_zero]; ring
  have hC : TwinningEquilibriumCond twinningWitnessDW
      (0 + Matrix.vecMulVec a ν.ofLp) a b ν := fun t ht ↦ by
    ext i
    have h00_m : (t • ((0 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec a ν.ofLp)) 0 0 = 0 := by
      simp [a]
    have hd_m : twinningWitnessSplineDeriv 0 = 0 := by
      dsimp [twinningWitnessSplineDeriv]; norm_num
    have hd_p : twinningWitnessSplineDeriv t = -1 := by
      dsimp [twinningWitnessSplineDeriv]
      rw [max_eq_right (by linarith [ht.1])]; norm_num
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply,
      twinningWitnessDW, h00_m, h00_line t t, hd_m, hd_p, hν0, hν1, mul_one, mul_zero, add_zero,
      Pi.zero_apply]
    fin_cases i
    · simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.zero_apply, a, b,
        hν0]; norm_num
    · simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.zero_apply, a, b,
        hν0]; norm_num
  have harg : (fun r : ℝ ↦ twinningWitnessEnergy
      ((1 : ℝ) • (0 + Matrix.vecMulVec a ν.ofLp) + r • Matrix.vecMulVec (b - a) ν.ofLp)) =
      twinningWitnessSpline := funext fun r ↦ by
    simp only [twinningWitnessEnergy, h00_line 1 r]
  have hgrad : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ twinningWitnessEnergy
          ((1 : ℝ) • (0 + Matrix.vecMulVec a ν.ofLp) + r • Matrix.vecMulVec (b - a) ν.ofLp))
        (Matrix.frobInner
          (twinningWitnessDW ((1 : ℝ) • (0 + Matrix.vecMulVec a ν.ofLp) +
            s • Matrix.vecMulVec (b - a) ν.ofLp))
          (Matrix.vecMulVec (b - a) ν.ofLp)) s := fun s _ ↦ by
    have hval : Matrix.frobInner
        (twinningWitnessDW ((1 : ℝ) • (0 + Matrix.vecMulVec a ν.ofLp) +
          s • Matrix.vecMulVec (b - a) ν.ofLp))
        (Matrix.vecMulVec (b - a) ν.ofLp) = twinningWitnessSplineDeriv s := by
      simp only [Matrix.frobInner_eq_sum, Fin.sum_univ_two, twinningWitnessDW, h00_line 1 s,
        Matrix.single_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.zero_apply, a, b, hν0, hν1,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [harg, hval]; exact hasDerivAt_twinningWitnessSpline s
  have hC2_line : ContDiffOn ℝ 2
      (fun r : ℝ ↦ twinningWitnessEnergy
        ((1 : ℝ) • (0 + Matrix.vecMulVec a ν.ofLp) + r • Matrix.vecMulVec (b - a) ν.ofLp))
      (Icc 0 1) := by rw [harg]; exact contDiff_twinningWitnessSpline.contDiffOn
  have hCt1 := hC 1 ⟨le_rfl, by norm_num⟩
  have hDW_cont : Continuous twinningWitnessDW := by
    have hder_cont : Continuous twinningWitnessSplineDeriv :=
      continuous_const.add (((continuous_const.sub continuous_id).max continuous_const).pow 3)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      rw [show (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ twinningWitnessDW F 0 0) =
          fun F ↦ twinningWitnessSplineDeriv (F 0 0) from
        funext fun F ↦ by simp [twinningWitnessDW]]
      exact hder_cont.comp ((continuous_apply 0).comp (continuous_apply 0))
    · rw [show (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ twinningWitnessDW F i j) = fun _ ↦ 0 from
        funext fun F ↦ by
          simp only [twinningWitnessDW, Matrix.single_apply]
          exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ absurd ⟨hi.symm, hj.symm⟩ h]
      exact continuous_const
  refine ⟨hC2, hC,
    not_strictRankOneConvexOn_of_twinningCond hν hab one_pos (fun _ _ ↦ trivial) hgrad
      hC2_line hCt1,
    not_isRankOneConvex_of_twinningCond hν hab one_pos hgrad hCt1,
    fun θ hθ0 hθ1 ↦ isKelvinVoigtWeakSol_periodicTwinning hθ0 hθ1 hν hC
      (hDW_cont.comp (continuous_id.smul continuous_const)).continuousOn
      (hDW_cont.comp (continuous_id.smul continuous_const)).continuousOn⟩

end Papers.arxiv_2404_18457

end

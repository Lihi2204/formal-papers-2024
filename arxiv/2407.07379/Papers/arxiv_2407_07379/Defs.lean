module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Left-Invariant Lorentzian Geometry on the Heisenberg Group: Frames, Metrics, and Length

Foundational definitions and structural lemmas for the three left-invariant Lorentzian optimal
control problems on the three-dimensional Heisenberg group `ℝ × ℝ × ℝ` equipped with symmetric
coordinates `(x, y, z) · (x', y', z') = (x + x', y + y', z + z' + (x y' - x' y) / 2)`:

* Left-invariant frames `(X₁, X₂, X₃)` (`vecX`, `vecY`, `vecT`) and `(Y₁, Y₂, Y₃)` (`vecY1`,
  `vecY2`, `vecY3`), their Lie brackets `[X₁, X₂] = X₃` and `[X₁, X₃] = [X₂, X₃] = 0`, and the
  invertible linear frame equivalences `frameEquiv12` and `frameEquiv3`.
* Lie-algebra Lorentzian bilinear and quadratic forms (`lorentzBilin1`, `lorentzQuad1`,
  `lorentzBilin23`, `lorentzQuad23`), causal predicates on the Lie algebra, and three smooth
  left-invariant Lorentzian metrics `lorentzMetric1`, `lorentzMetric2`, `lorentzMetric3` of
  signature `(2, 1)` together with their global time orientations `timeOrientation1`,
  `timeOrientation2`, `timeOrientation3`.
* Future nonspacelike control cones `controlSet1`, `controlSet2`, `controlSet3`, Lipschitz
  admissible trajectories `IsAdmissibleTraj` / `IsPastAdmissibleTraj` (`IsAdmissible1`,
  `IsAdmissible2`, `IsAdmissible3`), Rademacher/FTC calculus along Lipschitz curves, trajectory
  concatenation, Lorentzian length `lorentzianLength`, causal future and past `causalFuture` /
  `causalPast`, Lorentzian distance `lorentzianDist`, and length maximizers
  `IsLorentzianMaximizer`.

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `vecY1`, `vecY2`, `vecY3`, `frameEquiv12`, `frameEquiv3`, `lieBracket_derivX_derivY`.
* `lorentzBilin1`, `lorentzQuad1`, `lorentzBilin23`, `lorentzQuad23`, `IsTimelikeAlg`,
  `IsSpacelikeAlg`, `IsLightlikeAlg`, `IsNonspacelikeAlg`.
* `lorentzMetric1`, `lorentzMetric2`, `lorentzMetric3`, `isLorentzianMetric_lorentzMetric1`,
  `isLorentzianMetric_lorentzMetric2`, `isLorentzianMetric_lorentzMetric3`, `timeOrientation1`,
  `timeOrientation2`, `timeOrientation3`.
* `controlSet1`, `controlSet2`, `controlSet3`, `IsAdmissibleTraj`, `IsPastAdmissibleTraj`,
  `IsAdmissible1`, `IsAdmissible2`, `IsAdmissible3`, `concatTraj`.
* `lorentzianLength`, `lorentzianLength1`, `lorentzianLength2`, `lorentzianLength3`,
  `causalFuture`, `causalPast`, `lorentzianDist`, `IsLorentzianMaximizer`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`):
  - Section 1 (lines 78–110): Lie-algebra causal character, Lorentzian length, causal future
    and past, Lorentzian distance `\label{eq:dlinna}`, Lorentzian length maximizers, and the
    left-invariant frame `(X₁, X₂, X₃)`.
  - Section 2 (`\label{pr1}`–`\label{pr4}`): first Lorentzian metric, control cone `controlSet1`,
    and admissible trajectories `IsAdmissible1`.
  - Section 3 (`\label{pr21}`–`\label{pr24}`): second Lorentzian metric, control cone
    `controlSet2`, and admissible trajectories `IsAdmissible2`.
  - Section 4 (`\label{pr31}`–`\label{pr34}`, lines 615–629): third left-invariant frame
    `(Y₁, Y₂, Y₃)`, third Lorentzian metric, control cone `controlSet3`, and `IsAdmissible3`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_07379

open Bundle Filter MeasureTheory Set Topology Heisenberg
open scoped ContDiff ENNReal Manifold NNReal

/-! ### 1. Left-Invariant Frames, Coframes, and Lie Brackets -/

section LeftInvariantFrames

/-- First left-invariant vector field `Y₁ = ∂_x + ∂_y + ((x - y) / 2) ∂_z` of the third frame. -/
def vecY1 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (1, 1, (p.1 - p.2.1) / 2)
/-- Second left-invariant vector field `Y₂ = ∂_x - ∂_y - ((x + y) / 2) ∂_z` of the third frame. -/
def vecY2 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (1, -1, -(p.1 + p.2.1) / 2)
/-- Third left-invariant vector field `Y₃ = -∂_x - ∂_y + ((2 - x + y) / 2) ∂_z` of the third
frame. -/
def vecY3 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-1, -1, (2 - p.1 + p.2.1) / 2)
lemma vecY1_def (p : ℝ × ℝ × ℝ) : vecY1 p = (1, 1, (p.1 - p.2.1) / 2) := rfl
lemma vecY2_def (p : ℝ × ℝ × ℝ) : vecY2 p = (1, -1, -(p.1 + p.2.1) / 2) := rfl
lemma vecY3_def (p : ℝ × ℝ × ℝ) : vecY3 p = (-1, -1, (2 - p.1 + p.2.1) / 2) := rfl
@[simp, grind =] lemma vecY1_fst (p : ℝ × ℝ × ℝ) : (vecY1 p).1 = 1 := rfl
@[simp, grind =] lemma vecY1_snd_fst (p : ℝ × ℝ × ℝ) : (vecY1 p).2.1 = 1 := rfl
@[simp, grind =] lemma vecY1_snd_snd (p : ℝ × ℝ × ℝ) : (vecY1 p).2.2 = (p.1 - p.2.1) / 2 := rfl
@[simp, grind =] lemma vecY2_fst (p : ℝ × ℝ × ℝ) : (vecY2 p).1 = 1 := rfl
@[simp, grind =] lemma vecY2_snd_fst (p : ℝ × ℝ × ℝ) : (vecY2 p).2.1 = -1 := rfl
@[simp, grind =] lemma vecY2_snd_snd (p : ℝ × ℝ × ℝ) : (vecY2 p).2.2 = -(p.1 + p.2.1) / 2 := rfl
@[simp, grind =] lemma vecY3_fst (p : ℝ × ℝ × ℝ) : (vecY3 p).1 = -1 := rfl
@[simp, grind =] lemma vecY3_snd_fst (p : ℝ × ℝ × ℝ) : (vecY3 p).2.1 = -1 := rfl
@[simp, grind =] lemma vecY3_snd_snd (p : ℝ × ℝ × ℝ) : (vecY3 p).2.2 = (2 - p.1 + p.2.1) / 2 := rfl
/-- Basis expansion `Y₁ = X₁ + X₂`. -/
theorem vecY1_eq (p : ℝ × ℝ × ℝ) : vecY1 p = vecX p + vecY p := by
  ext <;> simp [vecY1_def, vecX_def, vecY_def]; ring
/-- Basis expansion `Y₂ = X₁ - X₂`. -/
theorem vecY2_eq (p : ℝ × ℝ × ℝ) : vecY2 p = vecX p - vecY p := by
  ext <;> simp [vecY2_def, vecX_def, vecY_def]; ring
/-- Basis expansion `Y₃ = -X₁ - X₂ + X₃`. -/
theorem vecY3_eq (p : ℝ × ℝ × ℝ) : vecY3 p = -vecX p - vecY p + vecT p := by
  ext <;> simp [vecY3_def, vecX_def, vecY_def, vecT_def]; ring
private def projX : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def projY : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def projZ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def leftMulCLM (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  projX.prod (projY.prod (projZ + (q.1 / 2) • projY - (q.2.1 / 2) • projX))
private lemma hasFDerivAt_symmLeftMul (q p : ℝ × ℝ × ℝ) :
    HasFDerivAt (symmLeftMul q) (leftMulCLM q) p := by
  have hfun : symmLeftMul q = fun r ↦ leftMulCLM q r + q := by
    funext r; ext <;> simp [symmLeftMul_def, leftMulCLM, projX, projY, projZ] <;> ring
  rw [hfun]; exact (leftMulCLM q).hasFDerivAt.add_const q
/-- Explicit formula for the Fréchet derivative of left translation `symmLeftMul q`. -/
theorem fderiv_symmLeftMul_apply (q p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p v =
      (v.1, v.2.1, v.2.2 + (q.1 * v.2.1 - v.1 * q.2.1) / 2) := by
  rw [(hasFDerivAt_symmLeftMul q p).fderiv]; ext <;> simp [leftMulCLM, projX, projY, projZ]; ring
/-- Left-invariance of `vecX` under left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_vecX (q p : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (vecX p) = vecX (symmLeftMul q p) := by
  rw [fderiv_symmLeftMul_apply]; ext <;> simp [vecX_def, symmLeftMul_def]; ring
/-- Left-invariance of `vecY` under left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_vecY (q p : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (vecY p) = vecY (symmLeftMul q p) := by
  rw [fderiv_symmLeftMul_apply]; ext <;> simp [vecY_def, symmLeftMul_def]; ring
/-- Left-invariance of `vecT` under left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_vecT (q p : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (vecT p) = vecT (symmLeftMul q p) := by
  rw [fderiv_symmLeftMul_apply]; ext <;> simp [vecT_def, symmLeftMul_def]
/-- Left-invariance of `vecY1` under left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_vecY1 (q p : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (vecY1 p) = vecY1 (symmLeftMul q p) := by
  rw [vecY1_eq, map_add, fderiv_symmLeftMul_vecX, fderiv_symmLeftMul_vecY, vecY1_eq]
/-- Left-invariance of `vecY2` under left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_vecY2 (q p : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (vecY2 p) = vecY2 (symmLeftMul q p) := by
  rw [vecY2_eq, map_sub, fderiv_symmLeftMul_vecX, fderiv_symmLeftMul_vecY, vecY2_eq]
/-- Left-invariance of `vecY3` under left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_vecY3 (q p : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (vecY3 p) = vecY3 (symmLeftMul q p) := by
  rw [vecY3_eq, map_add, map_sub, map_neg, fderiv_symmLeftMul_vecX, fderiv_symmLeftMul_vecY,
    fderiv_symmLeftMul_vecT, vecY3_eq]
private lemma hasFDerivAt_vecX (p : ℝ × ℝ × ℝ) :
    HasFDerivAt vecX ((-(1 / 2 : ℝ) • projY).smulRight ((0, 0, 1) : ℝ × ℝ × ℝ)) p := by
  have hfun : vecX = fun r ↦ ((1, 0, 0) : ℝ × ℝ × ℝ) +
      ((-(1 / 2 : ℝ) • projY) r) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    funext r; ext <;> simp [vecX_def, projY]; ring
  rw [hfun]; exact (ContinuousLinearMap.smulRight (-(1 / 2 : ℝ) • projY) _).hasFDerivAt.const_add _
private lemma hasFDerivAt_vecY (p : ℝ × ℝ × ℝ) :
    HasFDerivAt vecY (((1 / 2 : ℝ) • projX).smulRight ((0, 0, 1) : ℝ × ℝ × ℝ)) p := by
  have hfun : vecY = fun r ↦ ((0, 1, 0) : ℝ × ℝ × ℝ) +
      (((1 / 2 : ℝ) • projX) r) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    funext r; ext <;> simp [vecY_def, projX]; ring
  rw [hfun]; exact (ContinuousLinearMap.smulRight ((1 / 2 : ℝ) • projX) _).hasFDerivAt.const_add _
private lemma hasFDerivAt_vecT (p : ℝ × ℝ × ℝ) :
    HasFDerivAt vecT (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := hasFDerivAt_const _ p
private lemma fderiv_eval_fderiv {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hV : HasFDerivAt V V' p) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q (V q)) p w =
      fderiv ℝ (fderiv ℝ f) p w (V p) + fderiv ℝ f p (V' w) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hbilin := ContinuousLinearMap.hasFDerivAt_of_bilinear
    (ContinuousLinearMap.id ℝ ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) hf'.hasFDerivAt hV
  have hfun : (fun q ↦ fderiv ℝ f q (V q)) =
      fun y ↦ (ContinuousLinearMap.id ℝ ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) (fderiv ℝ f y) (V y) := rfl
  rw [hfun, hbilin.fderiv]
  simp [ContinuousLinearMap.precompL, ContinuousLinearMap.precompR, add_comm]
/-- Lie bracket `[X₁, X₂] = X₃` on `C²` scalar functions:
`X₁(X₂ f)(p) - X₂(X₁ f)(p) = X₃ f(p)`. -/
theorem lieBracket_derivX_derivY {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ × ℝ) :
    derivX (derivY f) p - derivY (derivX f) p = derivT f p := by
  have hYfun : derivY f = fun q ↦ fderiv ℝ f q (vecY q) := funext fun q ↦ derivY_def f q
  have hXfun : derivX f = fun q ↦ fderiv ℝ f q (vecX q) := funext fun q ↦ derivX_def f q
  rw [derivX_def, derivY_def, derivT_def, hYfun, hXfun,
    fderiv_eval_fderiv hf (hasFDerivAt_vecY p) (vecX p),
    fderiv_eval_fderiv hf (hasFDerivAt_vecX p) (vecY p),
    hf.contDiffAt.isSymmSndFDerivAt (by simp) (vecX p) (vecY p)]
  have h1 : (((1 / 2 : ℝ) • projX).smulRight ((0, 0, 1) : ℝ × ℝ × ℝ)) (vecX p) =
      (1 / 2 : ℝ) • vecT p := by ext <;> simp [projX, vecX_def, vecT_def]
  have h2 : ((-(1 / 2 : ℝ) • projY).smulRight ((0, 0, 1) : ℝ × ℝ × ℝ)) (vecY p) =
      (-(1 / 2 : ℝ)) • vecT p := by ext <;> simp [projY, vecY_def, vecT_def]
  rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
/-- Lie bracket `[X₁, X₃] = 0` on `C²` scalar functions. -/
theorem lieBracket_derivX_derivT {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ × ℝ) :
    derivX (derivT f) p - derivT (derivX f) p = 0 := by
  have hTfun : derivT f = fun q ↦ fderiv ℝ f q (vecT q) := funext fun q ↦ derivT_def f q
  have hXfun : derivX f = fun q ↦ fderiv ℝ f q (vecX q) := funext fun q ↦ derivX_def f q
  rw [derivX_def, derivT_def, hTfun, hXfun,
    fderiv_eval_fderiv hf (hasFDerivAt_vecT p) (vecX p),
    fderiv_eval_fderiv hf (hasFDerivAt_vecX p) (vecT p),
    hf.contDiffAt.isSymmSndFDerivAt (by simp) (vecX p) (vecT p)]
  simp [projY, vecT_def]
/-- Lie bracket `[X₂, X₃] = 0` on `C²` scalar functions. -/
theorem lieBracket_derivY_derivT {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ × ℝ) :
    derivY (derivT f) p - derivT (derivY f) p = 0 := by
  have hTfun : derivT f = fun q ↦ fderiv ℝ f q (vecT q) := funext fun q ↦ derivT_def f q
  have hYfun : derivY f = fun q ↦ fderiv ℝ f q (vecY q) := funext fun q ↦ derivY_def f q
  rw [derivY_def, derivT_def, hTfun, hYfun,
    fderiv_eval_fderiv hf (hasFDerivAt_vecT p) (vecY p),
    fderiv_eval_fderiv hf (hasFDerivAt_vecY p) (vecT p),
    hf.contDiffAt.isSymmSndFDerivAt (by simp) (vecY p) (vecT p)]
  simp [projX, vecT_def]
/-- Linear equivalence mapping control coordinates `(u₁, u₂, u₃)` to tangent vectors
`u₁ X₁(p) + u₂ X₂(p) + u₃ X₃(p)` at `p : ℝ × ℝ × ℝ`. -/
def frameEquiv12 (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun u := (u.1, u.2.1, -p.2.1 * u.1 / 2 + p.1 * u.2.1 / 2 + u.2.2)
  invFun v := (v.1, v.2.1, v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2)
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
  left_inv _ := by ext <;> simp; ring
  right_inv _ := by ext <;> simp; ring
lemma frameEquiv12_def (p u : ℝ × ℝ × ℝ) :
    frameEquiv12 p u = (u.1, u.2.1, -p.2.1 * u.1 / 2 + p.1 * u.2.1 / 2 + u.2.2) := rfl
lemma frameEquiv12_symm_def (p v : ℝ × ℝ × ℝ) :
    (frameEquiv12 p).symm v = (v.1, v.2.1, v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2) := rfl
@[simp, grind =] lemma frameEquiv12_fst (p u : ℝ × ℝ × ℝ) : (frameEquiv12 p u).1 = u.1 := rfl
@[simp, grind =] lemma frameEquiv12_snd_fst (p u : ℝ × ℝ × ℝ) :
    (frameEquiv12 p u).2.1 = u.2.1 := rfl
@[simp, grind =] lemma frameEquiv12_snd_snd (p u : ℝ × ℝ × ℝ) :
    (frameEquiv12 p u).2.2 = -p.2.1 * u.1 / 2 + p.1 * u.2.1 / 2 + u.2.2 := rfl
@[simp, grind =] lemma frameEquiv12_symm_fst (p v : ℝ × ℝ × ℝ) :
    ((frameEquiv12 p).symm v).1 = v.1 := rfl
@[simp, grind =] lemma frameEquiv12_symm_snd_fst (p v : ℝ × ℝ × ℝ) :
    ((frameEquiv12 p).symm v).2.1 = v.2.1 := rfl
@[simp, grind =] lemma frameEquiv12_symm_snd_snd (p v : ℝ × ℝ × ℝ) :
    ((frameEquiv12 p).symm v).2.2 = v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2 := rfl
/-- Frame expansion `frameEquiv12 p u = u₁ X₁(p) + u₂ X₂(p) + u₃ X₃(p)`. -/
theorem frameEquiv12_eq (p u : ℝ × ℝ × ℝ) :
    frameEquiv12 p u = u.1 • vecX p + u.2.1 • vecY p + u.2.2 • vecT p := by
  ext <;> simp [vecX_def, vecY_def, vecT_def]; ring
/-- Linear equivalence mapping control coordinates `(u₁, u₂, u₃)` to tangent vectors
`u₁ Y₁(p) + u₂ Y₂(p) + u₃ Y₃(p)` at `p : ℝ × ℝ × ℝ`. -/
def frameEquiv3 (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun u := (u.1 + u.2.1 - u.2.2, u.1 - u.2.1 - u.2.2,
    (p.1 - p.2.1) * u.1 / 2 - (p.1 + p.2.1) * u.2.1 / 2 + (2 - p.1 + p.2.1) * u.2.2 / 2)
  invFun v := ((v.1 + v.2.1) / 2 + (v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2),
    (v.1 - v.2.1) / 2, v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  left_inv _ := by ext <;> simp <;> ring
  right_inv _ := by ext <;> simp <;> ring
lemma frameEquiv3_def (p u : ℝ × ℝ × ℝ) :
    frameEquiv3 p u = (u.1 + u.2.1 - u.2.2, u.1 - u.2.1 - u.2.2,
      (p.1 - p.2.1) * u.1 / 2 - (p.1 + p.2.1) * u.2.1 / 2 + (2 - p.1 + p.2.1) * u.2.2 / 2) := rfl
lemma frameEquiv3_symm_def (p v : ℝ × ℝ × ℝ) :
    (frameEquiv3 p).symm v = ((v.1 + v.2.1) / 2 + (v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2),
      (v.1 - v.2.1) / 2, v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2) := rfl
@[simp, grind =] lemma frameEquiv3_fst (p u : ℝ × ℝ × ℝ) :
    (frameEquiv3 p u).1 = u.1 + u.2.1 - u.2.2 := rfl
@[simp, grind =] lemma frameEquiv3_snd_fst (p u : ℝ × ℝ × ℝ) :
    (frameEquiv3 p u).2.1 = u.1 - u.2.1 - u.2.2 := rfl
@[simp, grind =] lemma frameEquiv3_snd_snd (p u : ℝ × ℝ × ℝ) :
    (frameEquiv3 p u).2.2 =
      (p.1 - p.2.1) * u.1 / 2 - (p.1 + p.2.1) * u.2.1 / 2 + (2 - p.1 + p.2.1) * u.2.2 / 2 := rfl
@[simp, grind =] lemma frameEquiv3_symm_fst (p v : ℝ × ℝ × ℝ) :
    ((frameEquiv3 p).symm v).1 =
      (v.1 + v.2.1) / 2 + (v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2) := rfl
@[simp, grind =] lemma frameEquiv3_symm_snd_fst (p v : ℝ × ℝ × ℝ) :
    ((frameEquiv3 p).symm v).2.1 = (v.1 - v.2.1) / 2 := rfl
@[simp, grind =] lemma frameEquiv3_symm_snd_snd (p v : ℝ × ℝ × ℝ) :
    ((frameEquiv3 p).symm v).2.2 = v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2 := rfl
/-- Frame expansion `frameEquiv3 p u = u₁ Y₁(p) + u₂ Y₂(p) + u₃ Y₃(p)`. -/
theorem frameEquiv3_eq (p u : ℝ × ℝ × ℝ) :
    frameEquiv3 p u = u.1 • vecY1 p + u.2.1 • vecY2 p + u.2.2 • vecY3 p := by
  ext <;> simp [vecY1_def, vecY2_def, vecY3_def] <;> ring
/-- Pushforward of `frameEquiv12` by left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_frameEquiv12 (q p u : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (frameEquiv12 p u) = frameEquiv12 (symmLeftMul q p) u := by
  rw [frameEquiv12_eq, map_add, map_add, map_smul, map_smul, map_smul,
    fderiv_symmLeftMul_vecX, fderiv_symmLeftMul_vecY, fderiv_symmLeftMul_vecT, ← frameEquiv12_eq]
/-- Left-invariance of the coframe `(frameEquiv12 p).symm`. -/
@[simp] theorem frameEquiv12_symm_fderiv_symmLeftMul (q p v : ℝ × ℝ × ℝ) :
    (frameEquiv12 (symmLeftMul q p)).symm (fderiv ℝ (symmLeftMul q) p v) =
      (frameEquiv12 p).symm v := by
  simpa using congrArg (frameEquiv12 (symmLeftMul q p)).symm
    (fderiv_symmLeftMul_frameEquiv12 q p ((frameEquiv12 p).symm v))
/-- Pushforward of `frameEquiv3` by left translation `symmLeftMul q`. -/
@[simp] theorem fderiv_symmLeftMul_frameEquiv3 (q p u : ℝ × ℝ × ℝ) :
    fderiv ℝ (symmLeftMul q) p (frameEquiv3 p u) = frameEquiv3 (symmLeftMul q p) u := by
  rw [frameEquiv3_eq, map_add, map_add, map_smul, map_smul, map_smul,
    fderiv_symmLeftMul_vecY1, fderiv_symmLeftMul_vecY2, fderiv_symmLeftMul_vecY3, ← frameEquiv3_eq]
/-- Left-invariance of the coframe `(frameEquiv3 p).symm`. -/
@[simp] theorem frameEquiv3_symm_fderiv_symmLeftMul (q p v : ℝ × ℝ × ℝ) :
    (frameEquiv3 (symmLeftMul q p)).symm (fderiv ℝ (symmLeftMul q) p v) =
      (frameEquiv3 p).symm v := by
  simpa using congrArg (frameEquiv3 (symmLeftMul q p)).symm
    (fderiv_symmLeftMul_frameEquiv3 q p ((frameEquiv3 p).symm v))
/-- Continuity of `(p, u) ↦ frameEquiv12 p u`. -/
theorem continuous_frameEquiv12 : Continuous (fun pu : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    frameEquiv12 pu.1 pu.2) := by
  change Continuous (fun pu : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (pu.2.1, pu.2.2.1, -pu.1.2.1 * pu.2.1 / 2 + pu.1.1 * pu.2.2.1 / 2 + pu.2.2.2)); fun_prop
/-- Continuity of `(p, v) ↦ (frameEquiv12 p).symm v`. -/
theorem continuous_frameEquiv12_symm : Continuous (fun pv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (frameEquiv12 pv.1).symm pv.2) := by
  change Continuous (fun pv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (pv.2.1, pv.2.2.1, pv.2.2.2 + pv.1.2.1 * pv.2.1 / 2 - pv.1.1 * pv.2.2.1 / 2)); fun_prop
/-- Continuity of `(p, u) ↦ frameEquiv3 p u`. -/
theorem continuous_frameEquiv3 : Continuous (fun pu : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    frameEquiv3 pu.1 pu.2) := by
  change Continuous (fun pu : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (pu.2.1 + pu.2.2.1 - pu.2.2.2, pu.2.1 - pu.2.2.1 - pu.2.2.2,
      (pu.1.1 - pu.1.2.1) * pu.2.1 / 2 - (pu.1.1 + pu.1.2.1) * pu.2.2.1 / 2 +
        (2 - pu.1.1 + pu.1.2.1) * pu.2.2.2 / 2)); fun_prop
/-- Continuity of `(p, v) ↦ (frameEquiv3 p).symm v`. -/
theorem continuous_frameEquiv3_symm : Continuous (fun pv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (frameEquiv3 pv.1).symm pv.2) := by
  change Continuous (fun pv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    ((pv.2.1 + pv.2.2.1) / 2 + (pv.2.2.2 + pv.1.2.1 * pv.2.1 / 2 - pv.1.1 * pv.2.2.1 / 2),
      (pv.2.1 - pv.2.2.1) / 2, pv.2.2.2 + pv.1.2.1 * pv.2.1 / 2 - pv.1.1 * pv.2.2.1 / 2)); fun_prop

end LeftInvariantFrames

/-! ### 2. Lie-Algebra Lorentzian Forms and Smooth Left-Invariant Lorentzian Metrics -/

section LorentzianMetrics

/-- Lie-algebra Lorentzian bilinear form `u₁ w₁ + u₂ w₂ - u₃ w₃` for the first problem. -/
def lorentzBilin1 (u w : ℝ × ℝ × ℝ) : ℝ := u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 * w.2.2
/-- Lie-algebra Lorentzian quadratic form `u₁² + u₂² - u₃²` for the first problem. -/
def lorentzQuad1 (u : ℝ × ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2
/-- Lie-algebra Lorentzian bilinear form `-u₁ w₁ + u₂ w₂ + u₃ w₃` for the second and third
problems. -/
def lorentzBilin23 (u w : ℝ × ℝ × ℝ) : ℝ := -u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2
/-- Lie-algebra Lorentzian quadratic form `-u₁² + u₂² + u₃²` for the second and third problems. -/
def lorentzQuad23 (u : ℝ × ℝ × ℝ) : ℝ := -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2
lemma lorentzBilin1_def (u w : ℝ × ℝ × ℝ) :
    lorentzBilin1 u w = u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 * w.2.2 := rfl
lemma lorentzQuad1_def (u : ℝ × ℝ × ℝ) :
    lorentzQuad1 u = u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2 := rfl
lemma lorentzBilin23_def (u w : ℝ × ℝ × ℝ) :
    lorentzBilin23 u w = -u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2 := rfl
lemma lorentzQuad23_def (u : ℝ × ℝ × ℝ) :
    lorentzQuad23 u = -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 := rfl
@[simp, grind =] lemma lorentzBilin1_self (u : ℝ × ℝ × ℝ) :
    lorentzBilin1 u u = lorentzQuad1 u := by
  simp only [lorentzBilin1_def, lorentzQuad1_def]; ring
@[simp, grind =] lemma lorentzBilin23_self (u : ℝ × ℝ × ℝ) :
    lorentzBilin23 u u = lorentzQuad23 u := by
  simp only [lorentzBilin23_def, lorentzQuad23_def]; ring
lemma lorentzBilin1_comm (u w : ℝ × ℝ × ℝ) : lorentzBilin1 u w = lorentzBilin1 w u := by
  simp only [lorentzBilin1_def]; ring
lemma lorentzBilin23_comm (u w : ℝ × ℝ × ℝ) : lorentzBilin23 u w = lorentzBilin23 w u := by
  simp only [lorentzBilin23_def]; ring
/-- A Lie-algebra element `X` is **timelike** for a quadratic form `g` if `g X < 0`. -/
def IsTimelikeAlg (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) : Prop := g X < 0
/-- A Lie-algebra element `X` is **spacelike** for a quadratic form `g` if `0 < g X`. -/
def IsSpacelikeAlg (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) : Prop := 0 < g X
/-- A Lie-algebra element `X` is **lightlike** (null) for a quadratic form `g` if `g X = 0`. -/
def IsLightlikeAlg (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) : Prop := g X = 0
/-- A Lie-algebra element `X` is **nonspacelike** for a quadratic form `g` if `g X ≤ 0`. -/
def IsNonspacelikeAlg (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) : Prop := g X ≤ 0
lemma isTimelikeAlg_def (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsTimelikeAlg g X ↔ g X < 0 := Iff.rfl
lemma isSpacelikeAlg_def (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsSpacelikeAlg g X ↔ 0 < g X := Iff.rfl
lemma isLightlikeAlg_def (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsLightlikeAlg g X ↔ g X = 0 := Iff.rfl
lemma isNonspacelikeAlg_def (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsNonspacelikeAlg g X ↔ g X ≤ 0 := Iff.rfl
@[simp, grind =] lemma isTimelikeAlg_iff (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsTimelikeAlg g X ↔ g X < 0 := Iff.rfl
@[simp, grind =] lemma isSpacelikeAlg_iff (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsSpacelikeAlg g X ↔ 0 < g X := Iff.rfl
@[simp, grind =] lemma isLightlikeAlg_iff (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsLightlikeAlg g X ↔ g X = 0 := Iff.rfl
@[simp, grind =] lemma isNonspacelikeAlg_iff (g : (ℝ × ℝ × ℝ) → ℝ) (X : ℝ × ℝ × ℝ) :
    IsNonspacelikeAlg g X ↔ g X ≤ 0 := Iff.rfl
private lemma trivializationAt_prod3_symm (p₀ p u : ℝ × ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).symm p u = u := by
  have h := (trivializationAt (ℝ × ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).symm_apply_apply_mk
    (by simp : p ∈ (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).baseSet)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)
  rwa [trivializationAt_model_space_apply] at h
private def mkMetricOnProd3
    (B : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hB_smooth : ContDiff ℝ ∞ B) (hB_symm : ∀ p v w, B p v w = B p w v)
    (hB_nd : ∀ p v, (∀ w, B p v w = 0) → v = 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ) where
  toContMDiffSection :=
    { toFun := fun p : ℝ × ℝ × ℝ ↦
        (B p : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ] ℝ)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (hB_smooth.contMDiff p₀).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun p ↦ ContinuousLinearMap.ext fun v ↦
            ContinuousLinearMap.ext fun w ↦ by
              let b : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ]
                  TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ] ℝ := B p
              change ((trivializationAt ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
                (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y →L[ℝ]
                  TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y →L[ℝ] ℝ) p₀) ⟨p, b⟩).2 v w = B p v w
              simp only [hom_trivializationAt_apply]
              rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
              simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
                LinearMap.id_apply, trivializationAt_prod3_symm]
              rfl }
  symm p := ⟨fun v w ↦ hB_symm p v w⟩
  nondegenerate p := ⟨fun v hv ↦ hB_nd p v fun w ↦ hv w,
    fun v hv ↦ hB_nd p v fun w ↦ by rw [hB_symm p v w]; exact hv w⟩
private def coframe3Form (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  projZ + (p.2.1 / 2) • projX - (p.1 / 2) • projY
private lemma coframe3Form_apply (p v : ℝ × ℝ × ℝ) :
    coframe3Form p v = v.2.2 + p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2 := by
  simp [coframe3Form, projX, projY, projZ]; ring
private lemma contDiff_coframe3Form : ContDiff ℝ ∞ coframe3Form :=
  (contDiff_const.add ((projY.contDiff.div_const 2).smul contDiff_const)).sub
    ((projX.contDiff.div_const 2).smul contDiff_const)
private def metricForm1 (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  projX.smulRight projX + projY.smulRight projY - (coframe3Form p).smulRight (coframe3Form p)
private def metricForm2 (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  -(projX.smulRight projX) + projY.smulRight projY + (coframe3Form p).smulRight (coframe3Form p)
private def coframeY1Form (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • projX + (1 / 2 : ℝ) • projY + coframe3Form p
private def coframeY2Form : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • projX - (1 / 2 : ℝ) • projY
private def metricForm3 (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  -((coframeY1Form p).smulRight (coframeY1Form p)) +
    coframeY2Form.smulRight coframeY2Form + (coframe3Form p).smulRight (coframe3Form p)
private lemma metricForm1_apply (p v w : ℝ × ℝ × ℝ) :
    metricForm1 p v w = lorentzBilin1 ((frameEquiv12 p).symm v) ((frameEquiv12 p).symm w) := by
  simp only [metricForm1, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, coframe3Form_apply, projX, projY, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', lorentzBilin1_def,
    frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst, frameEquiv12_symm_snd_snd]
private lemma metricForm2_apply (p v w : ℝ × ℝ × ℝ) :
    metricForm2 p v w = lorentzBilin23 ((frameEquiv12 p).symm v) ((frameEquiv12 p).symm w) := by
  simp only [metricForm2, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, coframe3Form_apply, projX, projY, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', lorentzBilin23_def,
    frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst, frameEquiv12_symm_snd_snd]
  ring
private lemma metricForm3_apply (p v w : ℝ × ℝ × ℝ) :
    metricForm3 p v w = lorentzBilin23 ((frameEquiv3 p).symm v) ((frameEquiv3 p).symm w) := by
  simp only [metricForm3, coframeY1Form, coframeY2Form, add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, coframe3Form_apply, projX, projY,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    lorentzBilin23_def, frameEquiv3_symm_fst, frameEquiv3_symm_snd_fst, frameEquiv3_symm_snd_snd]
  ring
private lemma nondegenerate_of_frame_diag (F : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ)
    (B : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (s₁ s₂ s₃ : ℝ)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0)
    (hB : ∀ v w, B v w = s₁ * (F.symm v).1 * (F.symm w).1 +
      s₂ * (F.symm v).2.1 * (F.symm w).2.1 + s₃ * (F.symm v).2.2 * (F.symm w).2.2)
    (v : ℝ × ℝ × ℝ) (hv : ∀ w, B v w = 0) : v = 0 := by
  have hu : F.symm v = 0 := by
    have h1 : (F.symm v).1 = 0 := by
      have h := hv (F (1, 0, 0)); rw [hB, LinearEquiv.symm_apply_apply] at h
      simp only [mul_one, mul_zero, add_zero] at h; exact (mul_eq_zero.mp h).resolve_left hs₁
    have h2 : (F.symm v).2.1 = 0 := by
      have h := hv (F (0, 1, 0)); rw [hB, LinearEquiv.symm_apply_apply] at h
      simp only [mul_one, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hs₂
    have h3 : (F.symm v).2.2 = 0 := by
      have h := hv (F (0, 0, 1)); rw [hB, LinearEquiv.symm_apply_apply] at h
      simp only [mul_one, mul_zero, zero_add] at h; exact (mul_eq_zero.mp h).resolve_left hs₃
    exact Prod.ext h1 (Prod.ext h2 h3)
  simpa using congrArg F hu
/-- The first left-invariant Lorentzian metric on the Heisenberg group, given in the frame
`(X₁, X₂, X₃)` by `u₁² + u₂² - u₃²`. -/
@[no_expose] def lorentzMetric1 :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ) :=
  mkMetricOnProd3 metricForm1
    (contDiff_const.sub (contDiff_coframe3Form.smulRight contDiff_coframe3Form))
    (fun p v w ↦ by rw [metricForm1_apply, metricForm1_apply, lorentzBilin1_comm])
    (fun p ↦ nondegenerate_of_frame_diag (frameEquiv12 p) (metricForm1 p) 1 1 (-1)
      one_ne_zero one_ne_zero (by norm_num)
      fun v w ↦ by rw [metricForm1_apply, lorentzBilin1_def]; ring)
/-- The second left-invariant Lorentzian metric on the Heisenberg group, given in the frame
`(X₁, X₂, X₃)` by `-u₁² + u₂² + u₃²`. -/
@[no_expose] def lorentzMetric2 :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ) :=
  mkMetricOnProd3 metricForm2
    (contDiff_const.add (contDiff_coframe3Form.smulRight contDiff_coframe3Form))
    (fun p v w ↦ by rw [metricForm2_apply, metricForm2_apply, lorentzBilin23_comm])
    (fun p ↦ nondegenerate_of_frame_diag (frameEquiv12 p) (metricForm2 p) (-1) 1 1
      (by norm_num) one_ne_zero one_ne_zero
      fun v w ↦ by rw [metricForm2_apply, lorentzBilin23_def]; ring)
/-- The third left-invariant Lorentzian metric on the Heisenberg group, given in the frame
`(Y₁, Y₂, Y₃)` by `-u₁² + u₂² + u₃²`. -/
@[no_expose] def lorentzMetric3 :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ) :=
  mkMetricOnProd3 metricForm3
    (by
      have hY1 : ContDiff ℝ ∞ coframeY1Form := contDiff_const.add contDiff_coframe3Form
      exact ((hY1.smulRight hY1).neg.add contDiff_const).add
        (contDiff_coframe3Form.smulRight contDiff_coframe3Form))
    (fun p v w ↦ by rw [metricForm3_apply, metricForm3_apply, lorentzBilin23_comm])
    (fun p ↦ nondegenerate_of_frame_diag (frameEquiv3 p) (metricForm3 p) (-1) 1 1
      (by norm_num) one_ne_zero one_ne_zero
      fun v w ↦ by rw [metricForm3_apply, lorentzBilin23_def]; ring)
/-- Evaluation of `lorentzMetric1` in the coframe `(frameEquiv12 p).symm`. -/
@[simp] theorem lorentzMetric1_apply (p : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    lorentzMetric1 p v w = lorentzBilin1 ((frameEquiv12 p).symm v) ((frameEquiv12 p).symm w) :=
  metricForm1_apply p v w
/-- Evaluation of `lorentzMetric2` in the coframe `(frameEquiv12 p).symm`. -/
@[simp] theorem lorentzMetric2_apply (p : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    lorentzMetric2 p v w = lorentzBilin23 ((frameEquiv12 p).symm v) ((frameEquiv12 p).symm w) :=
  metricForm2_apply p v w
/-- Evaluation of `lorentzMetric3` in the coframe `(frameEquiv3 p).symm`. -/
@[simp] theorem lorentzMetric3_apply (p : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    lorentzMetric3 p v w = lorentzBilin23 ((frameEquiv3 p).symm v) ((frameEquiv3 p).symm w) :=
  metricForm3_apply p v w
private lemma sigPos_sigNeg_sq :
    sigPos (QuadraticMap.sq (R := ℝ)) = 1 ∧ sigNeg (QuadraticMap.sq (R := ℝ)) = 0 := by
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
  rw [hneg, Module.finrank_self] at hsum; exact ⟨by omega, hneg⟩
private lemma isLorentzianMetric_two_of_isometry_diag
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
    (Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ)) (hQ₀ : sigPos Q₀ = 2 ∧ sigNeg Q₀ = 1)
    (e : (g (0, 0, 0)).toBilinForm.toQuadraticMap.IsometryEquiv Q₀) :
    TauCeti.Manifold.IsLorentzianMetric 2 g := by
  refine TauCeti.Manifold.isLorentzianMetric_of_signature_eq (x₀ := (0, 0, 0)) (Prod.ext ?_ ?_)
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, hQ₀.1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, hQ₀.2]
private lemma sig_diag_pos_pos_neg :
    let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ) :=
      (QuadraticMap.sq (R := ℝ)).prod
        ((QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ))))
    sigPos Q₀ = 2 ∧ sigNeg Q₀ = 1 := by
  obtain ⟨hpos1, hneg1⟩ := sigPos_sigNeg_sq
  exact ⟨by rw [QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1],
    by rw [QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]⟩
private lemma sig_diag_neg_pos_pos :
    let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ) :=
      (-(QuadraticMap.sq (R := ℝ))).prod
        ((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ)))
    sigPos Q₀ = 2 ∧ sigNeg Q₀ = 1 := by
  obtain ⟨hpos1, hneg1⟩ := sigPos_sigNeg_sq
  exact ⟨by rw [QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1],
    by rw [QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]⟩
/-- `lorentzMetric1` has Lorentzian signature `(2, 1)` everywhere on `ℝ × ℝ × ℝ`. -/
theorem isLorentzianMetric_lorentzMetric1 :
    TauCeti.Manifold.IsLorentzianMetric 2 lorentzMetric1 := by
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ) := (QuadraticMap.sq (R := ℝ)).prod
    ((QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ))))
  refine isLorentzianMetric_two_of_isometry_diag lorentzMetric1 Q₀ sig_diag_pos_pos_neg
    { toLinearEquiv := (frameEquiv12 (0, 0, 0)).symm, map_app' := fun v ↦ ?_ }
  change ((frameEquiv12 (0, 0, 0)).symm v).1 * ((frameEquiv12 (0, 0, 0)).symm v).1 +
    (((frameEquiv12 (0, 0, 0)).symm v).2.1 * ((frameEquiv12 (0, 0, 0)).symm v).2.1 +
    -(((frameEquiv12 (0, 0, 0)).symm v).2.2 * ((frameEquiv12 (0, 0, 0)).symm v).2.2)) =
    lorentzMetric1 (0, 0, 0) v v
  rw [lorentzMetric1_apply, lorentzBilin1_def]; ring
/-- `lorentzMetric2` has Lorentzian signature `(2, 1)` everywhere on `ℝ × ℝ × ℝ`. -/
theorem isLorentzianMetric_lorentzMetric2 :
    TauCeti.Manifold.IsLorentzianMetric 2 lorentzMetric2 := by
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ) := (-(QuadraticMap.sq (R := ℝ))).prod
    ((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ)))
  refine isLorentzianMetric_two_of_isometry_diag lorentzMetric2 Q₀ sig_diag_neg_pos_pos
    { toLinearEquiv := (frameEquiv12 (0, 0, 0)).symm, map_app' := fun v ↦ ?_ }
  change -(((frameEquiv12 (0, 0, 0)).symm v).1 * ((frameEquiv12 (0, 0, 0)).symm v).1) +
    (((frameEquiv12 (0, 0, 0)).symm v).2.1 * ((frameEquiv12 (0, 0, 0)).symm v).2.1 +
    ((frameEquiv12 (0, 0, 0)).symm v).2.2 * ((frameEquiv12 (0, 0, 0)).symm v).2.2) =
    lorentzMetric2 (0, 0, 0) v v
  rw [lorentzMetric2_apply, lorentzBilin23_def]; ring
/-- `lorentzMetric3` has Lorentzian signature `(2, 1)` everywhere on `ℝ × ℝ × ℝ`. -/
theorem isLorentzianMetric_lorentzMetric3 :
    TauCeti.Manifold.IsLorentzianMetric 2 lorentzMetric3 := by
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ) := (-(QuadraticMap.sq (R := ℝ))).prod
    ((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ)))
  refine isLorentzianMetric_two_of_isometry_diag lorentzMetric3 Q₀ sig_diag_neg_pos_pos
    { toLinearEquiv := (frameEquiv3 (0, 0, 0)).symm, map_app' := fun v ↦ ?_ }
  change -(((frameEquiv3 (0, 0, 0)).symm v).1 * ((frameEquiv3 (0, 0, 0)).symm v).1) +
    (((frameEquiv3 (0, 0, 0)).symm v).2.1 * ((frameEquiv3 (0, 0, 0)).symm v).2.1 +
    ((frameEquiv3 (0, 0, 0)).symm v).2.2 * ((frameEquiv3 (0, 0, 0)).symm v).2.2) =
    lorentzMetric3 (0, 0, 0) v v
  rw [lorentzMetric3_apply, lorentzBilin23_def]; ring
private def mkVectorFieldOnProd3 (V : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) (hV : ContDiff ℝ ∞ V) :
    Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ); ℝ × ℝ × ℝ, fun p : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p⟯ where
  toFun p := (V p : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)
  contMDiff_toFun p₀ := (contMDiffAt_section_iff p₀).2 <|
    (hV.contMDiff p₀).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun p ↦ by
        change ((trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀)
          ⟨p, (V p : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)⟩).2 = V p
        rw [trivializationAt_model_space_apply]
/-- Global time orientation `X₃ = ∂_z` for `lorentzMetric1`. -/
@[no_expose] def timeOrientation1 : TauCeti.Manifold.TimeOrientation lorentzMetric1 where
  timeField := mkVectorFieldOnProd3 vecT contDiff_const
  timelike p := by
    rw [lorentzMetric1_apply]
    change lorentzBilin1 ((frameEquiv12 p).symm (vecT p)) ((frameEquiv12 p).symm (vecT p)) < 0
    simp [lorentzQuad1_def, vecT_def]
/-- Global time orientation `X₁ = ∂_x - (y / 2) ∂_z` for `lorentzMetric2`. -/
@[no_expose] def timeOrientation2 : TauCeti.Manifold.TimeOrientation lorentzMetric2 where
  timeField := mkVectorFieldOnProd3 vecX (by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ), -p.2.1 / 2)); fun_prop)
  timelike p := by
    rw [lorentzMetric2_apply]
    change lorentzBilin23 ((frameEquiv12 p).symm (vecX p)) ((frameEquiv12 p).symm (vecX p)) < 0
    simp only [lorentzBilin23_self, lorentzQuad23_def, frameEquiv12_symm_fst,
      frameEquiv12_symm_snd_fst, frameEquiv12_symm_snd_snd, vecX_def]
    ring_nf; norm_num
/-- Global time orientation `Y₁ = ∂_x + ∂_y + ((x - y) / 2) ∂_z` for `lorentzMetric3`. -/
@[no_expose] def timeOrientation3 : TauCeti.Manifold.TimeOrientation lorentzMetric3 where
  timeField := mkVectorFieldOnProd3 vecY1 (by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (1 : ℝ), (p.1 - p.2.1) / 2)); fun_prop)
  timelike p := by
    rw [lorentzMetric3_apply]
    change lorentzBilin23 ((frameEquiv3 p).symm (vecY1 p)) ((frameEquiv3 p).symm (vecY1 p)) < 0
    simp only [lorentzBilin23_def, frameEquiv3_symm_fst, frameEquiv3_symm_snd_fst,
      frameEquiv3_symm_snd_snd, vecY1_fst, vecY1_snd_fst, vecY1_snd_snd]
    ring_nf; norm_num
@[simp] theorem timeOrientation1_apply (p : ℝ × ℝ × ℝ) :
    (timeOrientation1 p : ℝ × ℝ × ℝ) = vecT p := by rfl
@[simp] theorem timeOrientation2_apply (p : ℝ × ℝ × ℝ) :
    (timeOrientation2 p : ℝ × ℝ × ℝ) = vecX p := by rfl
@[simp] theorem timeOrientation3_apply (p : ℝ × ℝ × ℝ) :
    (timeOrientation3 p : ℝ × ℝ × ℝ) = vecY1 p := by rfl
/-- Left-invariance of `lorentzMetric1` under left translation `symmLeftMul q`. -/
@[simp] theorem lorentzMetric1_symmLeftMul (q p v w : ℝ × ℝ × ℝ) :
    lorentzMetric1 (symmLeftMul q p) (fderiv ℝ (symmLeftMul q) p v)
      (fderiv ℝ (symmLeftMul q) p w) = lorentzMetric1 p v w := by
  have h1 := lorentzMetric1_apply (symmLeftMul q p) (fderiv ℝ (symmLeftMul q) p v)
    (fderiv ℝ (symmLeftMul q) p w)
  have h2 := lorentzMetric1_apply p v w
  rw [h1, h2, frameEquiv12_symm_fderiv_symmLeftMul, frameEquiv12_symm_fderiv_symmLeftMul]
/-- Left-invariance of `lorentzMetric2` under left translation `symmLeftMul q`. -/
@[simp] theorem lorentzMetric2_symmLeftMul (q p v w : ℝ × ℝ × ℝ) :
    lorentzMetric2 (symmLeftMul q p) (fderiv ℝ (symmLeftMul q) p v)
      (fderiv ℝ (symmLeftMul q) p w) = lorentzMetric2 p v w := by
  have h1 := lorentzMetric2_apply (symmLeftMul q p) (fderiv ℝ (symmLeftMul q) p v)
    (fderiv ℝ (symmLeftMul q) p w)
  have h2 := lorentzMetric2_apply p v w
  rw [h1, h2, frameEquiv12_symm_fderiv_symmLeftMul, frameEquiv12_symm_fderiv_symmLeftMul]
/-- Left-invariance of `lorentzMetric3` under left translation `symmLeftMul q`. -/
@[simp] theorem lorentzMetric3_symmLeftMul (q p v w : ℝ × ℝ × ℝ) :
    lorentzMetric3 (symmLeftMul q p) (fderiv ℝ (symmLeftMul q) p v)
      (fderiv ℝ (symmLeftMul q) p w) = lorentzMetric3 p v w := by
  have h1 := lorentzMetric3_apply (symmLeftMul q p) (fderiv ℝ (symmLeftMul q) p v)
    (fderiv ℝ (symmLeftMul q) p w)
  have h2 := lorentzMetric3_apply p v w
  rw [h1, h2, frameEquiv3_symm_fderiv_symmLeftMul, frameEquiv3_symm_fderiv_symmLeftMul]

end LorentzianMetrics

/-! ### 3. Control Cones, Admissible Curves, and Lipschitz Calculus -/

section ControlConesAndTrajectories

/-- Future nonspacelike control cone `{u | u₁² + u₂² - u₃² ≤ 0 ∧ 0 ≤ u₃}` of the first problem. -/
def controlSet1 : Set (ℝ × ℝ × ℝ) := {u | u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2 ≤ 0 ∧ 0 ≤ u.2.2}
/-- Future nonspacelike control cone `{u | -u₁² + u₂² + u₃² ≤ 0 ∧ 0 ≤ u₁}` of the second
problem. -/
def controlSet2 : Set (ℝ × ℝ × ℝ) := {u | -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 0 ∧ 0 ≤ u.1}
/-- Future nonspacelike control cone `{u | 0 ≤ u₁² - u₂² - u₃² ∧ 0 ≤ u₁}` of the third problem. -/
def controlSet3 : Set (ℝ × ℝ × ℝ) := {u | 0 ≤ u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 ∧ 0 ≤ u.1}
lemma controlSet1_def :
    controlSet1 = {u : ℝ × ℝ × ℝ | u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2 ≤ 0 ∧ 0 ≤ u.2.2} := rfl
lemma controlSet2_def :
    controlSet2 = {u : ℝ × ℝ × ℝ | -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 0 ∧ 0 ≤ u.1} := rfl
lemma controlSet3_def :
    controlSet3 = {u : ℝ × ℝ × ℝ | 0 ≤ u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 ∧ 0 ≤ u.1} := rfl
@[simp, grind =] lemma mem_controlSet1_iff {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet1 ↔ u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2 ≤ 0 ∧ 0 ≤ u.2.2 := Iff.rfl
@[simp, grind =] lemma mem_controlSet2_iff {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet2 ↔ -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 0 ∧ 0 ≤ u.1 := Iff.rfl
@[simp, grind =] lemma mem_controlSet3_iff {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet3 ↔ 0 ≤ u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 ∧ 0 ≤ u.1 := Iff.rfl
/-- Square-root characterization of `controlSet1`. -/
theorem mem_controlSet1_iff_sqrt {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet1 ↔ √(u.1 ^ 2 + u.2.1 ^ 2) ≤ u.2.2 := by
  rw [mem_controlSet1_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ Real.sqrt_le_iff.mpr ⟨h2, by linarith⟩, fun h ↦
    ⟨by linarith [(Real.sqrt_le_iff.mp h).2], (Real.sqrt_nonneg _).trans h⟩⟩
/-- Square-root characterization of `controlSet2`. -/
theorem mem_controlSet2_iff_sqrt {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet2 ↔ √(u.2.1 ^ 2 + u.2.2 ^ 2) ≤ u.1 := by
  rw [mem_controlSet2_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ Real.sqrt_le_iff.mpr ⟨h2, by linarith⟩, fun h ↦
    ⟨by linarith [(Real.sqrt_le_iff.mp h).2], (Real.sqrt_nonneg _).trans h⟩⟩
/-- Square-root characterization of `controlSet3`. -/
theorem mem_controlSet3_iff_sqrt {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet3 ↔ √(u.2.1 ^ 2 + u.2.2 ^ 2) ≤ u.1 := by
  rw [mem_controlSet3_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ Real.sqrt_le_iff.mpr ⟨h2, by linarith⟩, fun h ↦
    ⟨by linarith [(Real.sqrt_le_iff.mp h).2], (Real.sqrt_nonneg _).trans h⟩⟩
/-- The control cones of the second and third problems coincide as subsets of `ℝ × ℝ × ℝ`. -/
theorem controlSet2_eq_controlSet3 : controlSet2 = controlSet3 := by
  ext u; simp only [mem_controlSet2_iff, mem_controlSet3_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
/-- The zero control belongs to `controlSet1`. -/
theorem zero_mem_controlSet1 : (0 : ℝ × ℝ × ℝ) ∈ controlSet1 := by simp
/-- The zero control belongs to `controlSet2`. -/
theorem zero_mem_controlSet2 : (0 : ℝ × ℝ × ℝ) ∈ controlSet2 := by simp
/-- The zero control belongs to `controlSet3`. -/
theorem zero_mem_controlSet3 : (0 : ℝ × ℝ × ℝ) ∈ controlSet3 := by simp
/-- A Lipschitz curve `γ : ℝ → ℝ × ℝ × ℝ` on `[0, t₁]` is **future admissible** for frame `F` and
control cone `U` from `q₀` to `q₁` if `0 ≤ t₁`, `γ` is Lipschitz on `[0, t₁]`, `γ 0 = q₀`,
`γ t₁ = q₁`, and its coframe velocity `(F (γ t)).symm (deriv γ t)` lies in `U` a.e. on `[0, t₁]`. -/
def IsAdmissibleTraj (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ))
    (U : Set (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ (∃ K : NNReal, LipschitzOnWith K γ (Icc 0 t₁)) ∧ γ 0 = q₀ ∧ γ t₁ = q₁ ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), (F (γ t)).symm (deriv γ t) ∈ U
lemma isAdmissibleTraj_def (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ))
    (U : Set (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) :
    IsAdmissibleTraj F U γ q₀ q₁ t₁ ↔
      0 ≤ t₁ ∧ (∃ K : NNReal, LipschitzOnWith K γ (Icc 0 t₁)) ∧ γ 0 = q₀ ∧ γ t₁ = q₁ ∧
        ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), (F (γ t)).symm (deriv γ t) ∈ U := Iff.rfl
/-- A Lipschitz curve `γ : ℝ → ℝ × ℝ × ℝ` on `[0, t₁]` is **past admissible** for frame `F` and
control cone `U` from `q₀` to `q₁` if `-(F (γ t)).symm (deriv γ t) ∈ U` a.e. on `[0, t₁]`. -/
def IsPastAdmissibleTraj (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ))
    (U : Set (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ (∃ K : NNReal, LipschitzOnWith K γ (Icc 0 t₁)) ∧ γ 0 = q₀ ∧ γ t₁ = q₁ ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), -((F (γ t)).symm (deriv γ t)) ∈ U
lemma isPastAdmissibleTraj_def (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ))
    (U : Set (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) :
    IsPastAdmissibleTraj F U γ q₀ q₁ t₁ ↔
      0 ≤ t₁ ∧ (∃ K : NNReal, LipschitzOnWith K γ (Icc 0 t₁)) ∧ γ 0 = q₀ ∧ γ t₁ = q₁ ∧
        ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), -((F (γ t)).symm (deriv γ t)) ∈ U := Iff.rfl
/-- Future admissible trajectory for the first Lorentzian problem. -/
abbrev IsAdmissible1 := IsAdmissibleTraj frameEquiv12 controlSet1
/-- Future admissible trajectory for the second Lorentzian problem. -/
abbrev IsAdmissible2 := IsAdmissibleTraj frameEquiv12 controlSet2
/-- Future admissible trajectory for the third Lorentzian problem. -/
abbrev IsAdmissible3 := IsAdmissibleTraj frameEquiv3 controlSet3
/-- A curve `γ : ℝ → ℝ × ℝ × ℝ` that is Lipschitz on `[0, t₁]` (`0 ≤ t₁`) is differentiable at
almost every `t ∈ [0, t₁]`, with derivative given componentwise by its three coordinate
derivatives. -/
theorem ae_differentiableAt_of_lipschitzOnWith_Icc {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), DifferentiableAt ℝ γ t ∧
      deriv γ t = (deriv (fun s ↦ (γ s).1) t, deriv (fun s ↦ (γ s).2.1) t,
        deriv (fun s ↦ (γ s).2.2) t) := by
  have hac : AbsolutelyContinuousOnInterval γ 0 t₁ := by
    rw [← uIcc_of_le ht₁] at hLip; exact hLip.absolutelyContinuousOnInterval
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht htmem
  rw [uIcc_of_le ht₁] at ht
  have hd : DifferentiableAt ℝ γ t := ht htmem
  refine ⟨hd, Prod.ext (projX.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm
    (Prod.ext (projY.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm
      (projZ.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm)⟩
/-- Composition of a `C¹` function on an open set containing the trace of a Lipschitz curve
`γ : [0, t₁] → ℝ × ℝ × ℝ` is Lipschitz, absolutely continuous, satisfies the fundamental theorem
of calculus, and obeys the chain rule almost everywhere on `[0, t₁]`. -/
theorem lipschitzOnWith_comp_contDiffOn {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁))
    {f : ℝ × ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f V) (hmap : ∀ t ∈ Icc 0 t₁, γ t ∈ V) :
    (∃ K' : NNReal, LipschitzOnWith K' (f ∘ γ) (Icc 0 t₁)) ∧
      AbsolutelyContinuousOnInterval (f ∘ γ) 0 t₁ ∧
      IntervalIntegrable (deriv (f ∘ γ)) volume 0 t₁ ∧
      (∫ t in (0 : ℝ)..t₁, deriv (f ∘ γ) t) = f (γ t₁) - f (γ 0) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)),
        HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (deriv γ t)) t := by
  have hloc : LocallyLipschitzOn (γ '' Icc 0 t₁) f := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨L, U, hU, hLipU⟩ :=
      ((hf (γ t) (hmap t ht)).contDiffAt (hV.mem_nhds (hmap t ht))).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hLipU⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hLip.continuousOn)
  have hLipComp : LipschitzOnWith (L * K) (f ∘ γ) (Icc 0 t₁) :=
    hL.comp hLip (mapsTo_image γ (Icc 0 t₁))
  have hac : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t₁ :=
    (show LipschitzOnWith (L * K) (f ∘ γ) (uIcc 0 t₁) by rwa [uIcc_of_le ht₁])
      |>.absolutelyContinuousOnInterval
  refine ⟨⟨L * K, hLipComp⟩, hac, hac.intervalIntegrable_deriv, hac.integral_deriv_eq_sub, ?_⟩
  have hae := ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [hae] with t ht htmem
  have hfat : ContDiffAt ℝ 1 f (γ t) :=
    (hf (γ t) (hmap t htmem)).contDiffAt (hV.mem_nhds (hmap t htmem))
  exact (hfat.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (ht htmem).1.hasDerivAt
/-- Specialization of `lipschitzOnWith_comp_contDiffOn` to globally `C¹` functions
`f : ℝ × ℝ × ℝ → ℝ`. -/
theorem lipschitzOnWith_comp_contDiff {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁))
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∃ K' : NNReal, LipschitzOnWith K' (f ∘ γ) (Icc 0 t₁)) ∧
      AbsolutelyContinuousOnInterval (f ∘ γ) 0 t₁ ∧
      IntervalIntegrable (deriv (f ∘ γ)) volume 0 t₁ ∧
      (∫ t in (0 : ℝ)..t₁, deriv (f ∘ γ) t) = f (γ t₁) - f (γ 0) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)),
        HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (deriv γ t)) t :=
  lipschitzOnWith_comp_contDiffOn ht₁ hLip isOpen_univ hf.contDiffOn (fun _ _ ↦ trivial)
/-- Smooth trajectory constructor: a curve with continuous control `u` on `[0, t₁]` satisfying
`γ'(t) = F(γ(t))(u(t))` and `u(t) ∈ U` on `[0, t₁]` is Lipschitz admissible with coframe velocity
equal to `u` everywhere on `[0, t₁]`. -/
theorem isAdmissibleTraj_of_hasDerivAt
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)}
    (hF : Continuous (fun pu : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ F pu.1 pu.2))
    {U : Set (ℝ × ℝ × ℝ)} {γ u : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (h0 : γ 0 = q₀) (h1 : γ t₁ = q₁)
    (hu_cont : ContinuousOn u (Icc 0 t₁)) (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ U)
    (hderiv : ∀ t ∈ Icc 0 t₁, HasDerivAt γ (F (γ t) (u t)) t) :
    IsAdmissibleTraj F U γ q₀ q₁ t₁ ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), (F (γ t)).symm (deriv γ t) = u t := by
  have hγ_cont : ContinuousOn γ (Icc 0 t₁) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.comp_continuousOn (hγ_cont.prodMk hu_cont))
  let K : NNReal := Real.toNNReal (max C 0)
  have hLip : LipschitzOnWith K γ (Icc 0 t₁) :=
    (convex_Icc 0 t₁).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦ by
        change ‖F (γ t) (u t)‖ ≤ (K : ℝ)
        rw [Real.coe_toNNReal _ (le_max_right C 0)]; exact (hC t ht).trans (le_max_left C 0)
  have hvel_eq : ∀ t ∈ Icc 0 t₁, (F (γ t)).symm (deriv γ t) = u t := fun t ht ↦ by
    rw [(hderiv t ht).deriv, LinearEquiv.symm_apply_apply]
  refine ⟨⟨ht₁, ⟨K, hLip⟩, h0, h1, ?_⟩, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ by rw [hvel_eq t ht]; exact hu_mem t ht
  · rw [ae_restrict_iff' measurableSet_Icc]; exact Eventually.of_forall hvel_eq
/-- Constant zero-time admissible trajectory when `0 ∈ U`. -/
theorem isAdmissibleTraj_zero (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ))
    {U : Set (ℝ × ℝ × ℝ)} (h0 : (0 : ℝ × ℝ × ℝ) ∈ U) (q₀ : ℝ × ℝ × ℝ) :
    IsAdmissibleTraj F U (fun _ ↦ q₀) q₀ q₀ 0 := by
  refine ⟨le_rfl, ⟨0, (LipschitzWith.const q₀).lipschitzOnWith⟩, rfl, rfl, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t _ ↦ by simp [deriv_const, h0]
/-- Left-translation invariance of admissibility for any left-invariant frame family `F`. -/
theorem IsAdmissibleTraj.symmLeftMul
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)}
    {U : Set (ℝ × ℝ × ℝ)} {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissibleTraj F U γ q₀ q₁ t₁)
    (hF : ∀ p q v, (F (Heisenberg.symmLeftMul p q)).symm
      (fderiv ℝ (Heisenberg.symmLeftMul p) q v) = (F q).symm v)
    (p : ℝ × ℝ × ℝ) :
    IsAdmissibleTraj F U (fun t ↦ Heisenberg.symmLeftMul p (γ t))
      (Heisenberg.symmLeftMul p q₀) (Heisenberg.symmLeftMul p q₁) t₁ := by
  rcases hγ with ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  have hLipL : LipschitzWith ‖leftMulCLM p‖₊ (Heisenberg.symmLeftMul p) := by
    have hfun : Heisenberg.symmLeftMul p = fun r ↦ leftMulCLM p r + p := by
      funext r; ext <;> simp [symmLeftMul_def, leftMulCLM, projX, projY, projZ] <;> ring
    rw [hfun]; intro x y; simpa [edist_add_right] using (leftMulCLM p).lipschitzWith x y
  refine ⟨ht₁, ⟨‖leftMulCLM p‖₊ * K, hLipL.lipschitzOnWith.comp hLip (mapsTo_univ _ _)⟩,
    by simp [h0], by simp [h1], ?_⟩
  filter_upwards [hae, ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip] with t hU hd
  have hcomp : HasDerivAt (fun s ↦ Heisenberg.symmLeftMul p (γ s))
      (fderiv ℝ (Heisenberg.symmLeftMul p) (γ t) (deriv γ t)) t := by
    have hL := hasFDerivAt_symmLeftMul p (γ t)
    have hcomp' := hL.comp_hasDerivAt t hd.1.hasDerivAt
    rwa [← hL.fderiv] at hcomp'
  rw [hcomp.deriv, hF p (γ t) (deriv γ t)]; exact hU
/-- Left-translation equivalence for admissibility for any left-invariant frame family `F`. -/
theorem isAdmissibleTraj_symmLeftMul_iff
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)}
    (hF : ∀ p q v, (F (symmLeftMul p q)).symm (fderiv ℝ (symmLeftMul p) q v) = (F q).symm v)
    {U : Set (ℝ × ℝ × ℝ)} {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (p : ℝ × ℝ × ℝ) :
    IsAdmissibleTraj F U (fun t ↦ symmLeftMul p (γ t))
        (symmLeftMul p q₀) (symmLeftMul p q₁) t₁ ↔
      IsAdmissibleTraj F U γ q₀ q₁ t₁ :=
  ⟨fun h ↦ by simpa only [symmLeftMul_inv_cancel] using h.symmLeftMul hF (symmInv p),
    fun h ↦ h.symmLeftMul hF p⟩
/-- Concatenation of two trajectories `γ₁` on `[0, t₁]` and `γ₂` on `[0, t₂]`. -/
def concatTraj (γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ) (t₁ : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ t₁ then γ₁ t else γ₂ (t - t₁)
lemma concatTraj_def (γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ) (t₁ t : ℝ) :
    concatTraj γ₁ γ₂ t₁ t = if t ≤ t₁ then γ₁ t else γ₂ (t - t₁) := rfl
lemma concatTraj_of_le {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {t₁ t : ℝ} (ht : t ≤ t₁) :
    concatTraj γ₁ γ₂ t₁ t = γ₁ t := ite_eq_left_iff.mpr fun h ↦ absurd ht h
lemma concatTraj_of_gt {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {t₁ t : ℝ} (ht : t₁ < t) :
    concatTraj γ₁ γ₂ t₁ t = γ₂ (t - t₁) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
private lemma lipschitzOnWith_concatTraj {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {K₁ K₂ : NNReal} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hmid : γ₁ t₁ = γ₂ 0)
    (hLip₁ : LipschitzOnWith K₁ γ₁ (Icc 0 t₁)) (hLip₂ : LipschitzOnWith K₂ γ₂ (Icc 0 t₂)) :
    LipschitzOnWith (max K₁ K₂) (concatTraj γ₁ γ₂ t₁) (Icc 0 (t₁ + t₂)) := by
  have hLip₁' := hLip₁.weaken (le_max_left K₁ K₂)
  have hLip₂' := hLip₂.weaken (le_max_right K₁ K₂)
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  by_cases hy1 : y ≤ t₁
  · have hx1 : x ≤ t₁ := hxy.trans hy1
    rw [concatTraj_of_le hx1, concatTraj_of_le hy1]
    exact hLip₁'.dist_le_mul x ⟨hx.1, hx1⟩ y ⟨hy.1, hy1⟩
  · push Not at hy1
    by_cases hx1 : x ≤ t₁
    · rw [concatTraj_of_le hx1, concatTraj_of_gt hy1]
      have h1 := hLip₁'.dist_le_mul x ⟨hx.1, hx1⟩ t₁ ⟨ht₁, le_rfl⟩
      have h2 := hLip₂'.dist_le_mul 0 ⟨le_rfl, ht₂⟩ (y - t₁) ⟨by linarith, by linarith [hy.2]⟩
      calc dist (γ₁ x) (γ₂ (y - t₁))
          ≤ dist (γ₁ x) (γ₁ t₁) + dist (γ₁ t₁) (γ₂ (y - t₁)) := dist_triangle _ _ _
        _ = dist (γ₁ x) (γ₁ t₁) + dist (γ₂ 0) (γ₂ (y - t₁)) := by rw [hmid]
        _ ≤ ↑(max K₁ K₂) * dist x t₁ + ↑(max K₁ K₂) * dist 0 (y - t₁) := add_le_add h1 h2
        _ = ↑(max K₁ K₂) * dist x y := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_nonpos (by linarith),
              abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · push Not at hx1
      rw [concatTraj_of_gt hx1, concatTraj_of_gt hy1]
      simpa [Real.dist_eq] using hLip₂'.dist_le_mul (x - t₁) ⟨by linarith, by linarith [hx.2]⟩
        (y - t₁) ⟨by linarith, by linarith [hy.2]⟩
private lemma ae_concatTraj_eq_left (γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ) (t₁ : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)),
      concatTraj γ₁ γ₂ t₁ t = γ₁ t ∧ deriv (concatTraj γ₁ γ₂ t₁) t = deriv γ₁ t := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ⟨concatTraj_of_le ht.2.le, Filter.EventuallyEq.deriv_eq ?_⟩
  filter_upwards [Iio_mem_nhds ht.2] with s hs; exact concatTraj_of_le (le_of_lt hs)
private lemma ae_concatTraj_eq_right (γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc t₁ (t₁ + t₂))),
      concatTraj γ₁ γ₂ t₁ t = γ₂ (t - t₁) ∧
        deriv (concatTraj γ₁ γ₂ t₁) t = deriv γ₂ (t - t₁) := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ⟨concatTraj_of_gt ht.1, ?_⟩
  have heq : concatTraj γ₁ γ₂ t₁ =ᶠ[𝓝 t] fun s ↦ γ₂ (s - t₁) := by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs; exact concatTraj_of_gt hs
  rw [heq.deriv_eq, deriv_comp_sub_const]
/-- Concatenation of two admissible trajectories matching at the junction is admissible. -/
theorem IsAdmissibleTraj.concat
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
    {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ q₂ : ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hγ₁ : IsAdmissibleTraj F U γ₁ q₀ q₁ t₁) (hγ₂ : IsAdmissibleTraj F U γ₂ q₁ q₂ t₂) :
    IsAdmissibleTraj F U (concatTraj γ₁ γ₂ t₁) q₀ q₂ (t₁ + t₂) := by
  rcases hγ₁ with ⟨ht₁, ⟨K₁, hLip₁⟩, h0₁, h1₁, hae₁⟩
  rcases hγ₂ with ⟨ht₂, ⟨K₂, hLip₂⟩, h0₂, h1₂, hae₂⟩
  refine ⟨add_nonneg ht₁ ht₂,
    ⟨max K₁ K₂, lipschitzOnWith_concatTraj ht₁ ht₂ (h1₁.trans h0₂.symm) hLip₁ hLip₂⟩,
    by rw [concatTraj_of_le ht₁, h0₁], ?_, ?_⟩
  · by_cases ht₂0 : t₂ = 0
    · subst ht₂0; simp [concatTraj_of_le le_rfl, h1₁, ← h0₂, h1₂]
    · have hpos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm ht₂0)
      rw [concatTraj_of_gt (by linarith), add_sub_cancel_left, h1₂]
  · rw [← Icc_union_Icc_eq_Icc ht₁ (by linarith), ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae₁, ae_concatTraj_eq_left γ₁ γ₂ t₁] with t htU hcd; rwa [hcd.1, hcd.2]
    · have hshift : ∀ᵐ t ∂(volume.restrict (Icc t₁ (t₁ + t₂))),
          (F (γ₂ (t - t₁))).symm (deriv γ₂ (t - t₁)) ∈ U := by
        rw [ae_restrict_iff' measurableSet_Icc] at hae₂ ⊢
        filter_upwards [(measurePreserving_sub_right volume t₁).quasiMeasurePreserving.ae hae₂]
          with t ht hmem
        exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      filter_upwards [hshift, ae_concatTraj_eq_right γ₁ γ₂ t₁ t₂] with t htU hcd; rwa [hcd.1, hcd.2]

end ControlConesAndTrajectories

/-! ### 4. Lorentzian Length, Causal Future/Past, Lorentzian Distance, and Maximizers -/

section LengthDistanceMaximizers

section LengthBase

variable (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
private lemma metric_congr_apply {p₁ p₂ v₁ v₂ : ℝ × ℝ × ℝ} (hp : p₁ = p₂) (hv : v₁ = v₂) :
    g p₁ v₁ v₁ = g p₂ v₂ v₂ := by subst hp; subst hv; rfl
/-- Lorentzian length `∫₀^{t₁} √|g(γ(t))(γ'(t), γ'(t))| dt` of a curve `γ` on `[0, t₁]`. -/
def lorentzianLength (γ : ℝ → ℝ × ℝ × ℝ) (t₁ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t₁, √|g (γ t) (deriv γ t) (deriv γ t)|
lemma lorentzianLength_def (γ : ℝ → ℝ × ℝ × ℝ) (t₁ : ℝ) :
    lorentzianLength g γ t₁ = ∫ t in (0 : ℝ)..t₁, √|g (γ t) (deriv γ t) (deriv γ t)| := rfl
private lemma continuous_inCoordinates_self :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ g.inCoordinates p p) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  refine (TauCeti.Manifold.continuousAt_tangentBilinFormInCoordinates
    (g.contMDiff.continuous.continuousAt (x := p₀))).congr
    (Filter.Eventually.of_forall fun p ↦ ContinuousLinearMap.ext fun v ↦
      ContinuousLinearMap.ext fun w ↦ ?_)
  change TauCeti.Manifold.tangentBilinFormInCoordinates p₀ p (g p) v w =
    g.inCoordinates p p v w
  rw [TauCeti.Manifold.tangentBilinFormInCoordinates_apply p₀ (by simp),
    g.inCoordinates_apply p (by simp), trivializationAt_prod3_symm, trivializationAt_prod3_symm,
    trivializationAt_prod3_symm, trivializationAt_prod3_symm]
private lemma prod3_abs_bilin_le (B : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (v : ℝ × ℝ × ℝ) {K M : ℝ} (hK : ‖v‖ ≤ K)
    (hB : ∀ a b : Fin 3,
      |B (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] a) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] b)| ≤ M) :
    |B v v| ≤ 9 * M * K ^ 2 := by
  let e : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let c : Fin 3 → ℝ := ![v.1, v.2.1, v.2.2]
  have hc : ∀ i : Fin 3, |c i| ≤ K := by
    intro i; fin_cases i
    · exact (norm_fst_le v).trans hK
    · exact ((norm_fst_le v.2).trans (norm_snd_le v)).trans hK
    · exact ((norm_snd_le v.2).trans (norm_snd_le v)).trans hK
  have hv : v = ∑ i : Fin 3, c i • e i := by ext <;> simp [Fin.sum_univ_three, c, e]
  have hexp : B v v = ∑ i : Fin 3, ∑ j : Fin 3, (c i * c j) * B (e i) (e j) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hexp]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin 3, |∑ j : Fin 3, (c i * c j) * B (e i) (e j)|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(c i * c j) * B (e i) (e j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (M * K ^ 2) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          calc |c i| * |c j| * |B (e i) (e j)|
              ≤ (K * K) * M := mul_le_mul
                  (mul_le_mul (hc i) (hc j) (abs_nonneg _) ((abs_nonneg _).trans (hc i)))
                  (hB i j) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hc i))
                    ((abs_nonneg _).trans (hc j)))
            _ = M * K ^ 2 := by ring
    _ = 9 * M * K ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]; ring
/-- The Lorentzian arc-length integrand `√|g(γ(t))(γ'(t), γ'(t))|` is interval integrable on
`[0, t₁]` for every Lipschitz curve `γ` on `[0, t₁]` (`0 ≤ t₁`). -/
theorem intervalIntegrable_sqrt_abs_metric {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) :
    IntervalIntegrable (fun t ↦ √|g (γ t) (deriv γ t) (deriv γ t)|) volume 0 t₁ := by
  have hac : AbsolutelyContinuousOnInterval γ 0 t₁ := by
    rw [← uIcc_of_le ht₁] at hLip; exact hLip.absolutelyContinuousOnInterval
  have hderiv_meas : AEStronglyMeasurable (deriv γ) (volume.restrict (Icc 0 t₁)) := by
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional
    rw [← restrict_Ioc_eq_restrict_Icc]; exact hIoc.aestronglyMeasurable
  let gB : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fun p ↦ g.inCoordinates p p
  have hgB_eq (p v w : ℝ × ℝ × ℝ) : gB p v w = g p v w := by
    change g.inCoordinates p p v w = g p v w
    rw [g.inCoordinates_apply p (by simp), trivializationAt_prod3_symm, trivializationAt_prod3_symm]
  have hg_cont : Continuous gB := continuous_inCoordinates_self g
  have hgγ_cont : ContinuousOn (fun t ↦ gB (γ t)) (Icc 0 t₁) :=
    hg_cont.comp_continuousOn hLip.continuousOn
  have hF_cont : Continuous (fun z : ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ) × (ℝ × ℝ × ℝ) ↦
      √|z.1 z.2 z.2|) :=
    Real.continuous_sqrt.comp (continuous_abs.comp (isBoundedBilinearMap_apply.continuous.comp
      (isBoundedBilinearMap_apply.continuous.prodMk continuous_snd)))
  have hmeas : AEStronglyMeasurable (fun t ↦ √|gB (γ t) (deriv γ t) (deriv γ t)|)
      (volume.restrict (Icc 0 t₁)) :=
    hF_cont.comp_aestronglyMeasurable
      ((hgγ_cont.aestronglyMeasurable measurableSet_Icc).prodMk hderiv_meas)
  let e : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  have hpair_cont : ∀ a b : Fin 3, ContinuousOn (fun t ↦ |gB (γ t) (e a) (e b)|) (Icc 0 t₁) :=
    fun a b ↦ (continuous_abs.comp ((ContinuousLinearMap.apply ℝ ℝ (e b)).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) (e a)).continuous.comp
        hg_cont))).comp_continuousOn hLip.continuousOn
  choose M_ab hM_ab using fun p : Fin 3 × Fin 3 ↦
    isCompact_Icc.exists_bound_of_continuousOn (hpair_cont p.1 p.2)
  let M : ℝ := ∑ p : Fin 3 × Fin 3, max (M_ab p) 0
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)),
      ‖√|gB (γ t) (deriv γ t) (deriv γ t)|‖ ≤ √(9 * M * (K : ℝ) ^ 2) := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hdn : ‖deriv γ t‖ ≤ K := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hLip
    have hbilin := prod3_abs_bilin_le (gB (γ t)) (deriv γ t) hdn fun a b ↦ by
      have h1 : |gB (γ t) (e a) (e b)| ≤ M_ab (a, b) := by
        simpa [Real.norm_eq_abs] using hM_ab (a, b) t (Ioo_subset_Icc_self ht)
      exact h1.trans (le_trans (le_max_left _ 0) (Finset.single_le_sum
        (f := fun p : Fin 3 × Fin 3 ↦ max (M_ab p) 0) (fun _ _ ↦ le_max_right _ 0)
        (Finset.mem_univ (a, b))))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hbilin
  have hfun_eq : (fun t ↦ √|g (γ t) (deriv γ t) (deriv γ t)|) =
      fun t ↦ √|gB (γ t) (deriv γ t) (deriv γ t)| :=
    funext fun t ↦ congrArg (fun r ↦ √|r|) (hgB_eq (γ t) (deriv γ t) (deriv γ t)).symm
  rw [hfun_eq, intervalIntegrable_iff_integrableOn_Icc_of_le ht₁]
  exact Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := √(9 * M * (K : ℝ) ^ 2))) hmeas hbound
/-- Lorentzian length is nonnegative for `0 ≤ t₁`. -/
theorem lorentzianLength_nonneg (γ : ℝ → ℝ × ℝ × ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    0 ≤ lorentzianLength g γ t₁ :=
  intervalIntegral.integral_nonneg ht₁ fun _ _ ↦ Real.sqrt_nonneg _
private lemma lorentzianLength_eq_control_of_ae
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
    {φ : (ℝ × ℝ × ℝ) → ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissibleTraj F U γ q₀ q₁ t₁)
    (hpt : ∀ p v, (F p).symm v ∈ U → √|g p v v| = φ ((F p).symm v)) :
    lorentzianLength g γ t₁ = ∫ t in (0 : ℝ)..t₁, φ ((F (γ t)).symm (deriv γ t)) := by
  rcases hγ with ⟨ht₁, _, _, _, hae⟩
  rw [lorentzianLength_def]; refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with t ht hmem
  rw [uIoc_of_le ht₁] at hmem; exact hpt (γ t) (deriv γ t) (ht (Ioc_subset_Icc_self hmem))
/-- Explicit evaluation of `lorentzianLength` along a `HasDerivAt` trajectory. -/
theorem lorentzianLength_of_hasDerivAt {γ v : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hderiv : ∀ t ∈ Icc 0 t₁, HasDerivAt γ (v t) t) :
    lorentzianLength g γ t₁ = ∫ t in (0 : ℝ)..t₁, √|g (γ t) (v t) (v t)| := by
  rw [lorentzianLength_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le ht₁] at ht
  exact congrArg (fun r ↦ √|r|) (metric_congr_apply g rfl (hderiv t ht).deriv)
private lemma lorentzianLength_eq_const_mul_of_ae {γ : ℝ → ℝ × ℝ × ℝ} {t₁ c : ℝ} (ht₁ : 0 ≤ t₁)
    (hae : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), g (γ t) (deriv γ t) (deriv γ t) = c) :
    lorentzianLength g γ t₁ = t₁ * √|c| := by
  rw [lorentzianLength_def]
  have hcongr : ∫ t in (0 : ℝ)..t₁, √|g (γ t) (deriv γ t) (deriv γ t)| =
      ∫ _ in (0 : ℝ)..t₁, √|c| := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le ht₁] at hmem; rw [ht (Ioc_subset_Icc_self hmem)]
  rw [hcongr]; simp [smul_eq_mul]
/-- A timelike curve parametrized by arc length (`g(γ'(t), γ'(t)) = -1` a.e. on `[0, t₁]`) has
Lorentzian length equal to `t₁`. -/
theorem lorentzianLength_eq_of_arcLength {γ : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (harc : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), g (γ t) (deriv γ t) (deriv γ t) = -1) :
    lorentzianLength g γ t₁ = t₁ := by
  simpa using lorentzianLength_eq_const_mul_of_ae g ht₁ harc
/-- A lightlike curve (`g(γ'(t), γ'(t)) = 0` a.e. on `[0, t₁]`) has zero Lorentzian length. -/
theorem lorentzianLength_eq_zero_of_lightlike {γ : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hnull : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), g (γ t) (deriv γ t) (deriv γ t) = 0) :
    lorentzianLength g γ t₁ = 0 := by
  simpa using lorentzianLength_eq_const_mul_of_ae g ht₁ hnull
private lemma lorentzianLength_symmLeftMul_of_invariant
    (hg : ∀ p q v w, g (symmLeftMul p q) (fderiv ℝ (symmLeftMul p) q v)
      (fderiv ℝ (symmLeftMul p) q w) = g q v w)
    {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hLip : LipschitzOnWith K γ (Icc 0 t₁)) (p : ℝ × ℝ × ℝ) :
    lorentzianLength g (fun t ↦ symmLeftMul p (γ t)) t₁ = lorentzianLength g γ t₁ := by
  rw [lorentzianLength_def, lorentzianLength_def]; refine intervalIntegral.integral_congr_ae ?_
  have hdiff := ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip
  rw [ae_restrict_iff' measurableSet_Icc] at hdiff
  filter_upwards [hdiff] with t hd hmem
  rw [uIoc_of_le ht₁] at hmem
  have hcomp : HasDerivAt (fun s ↦ symmLeftMul p (γ s))
      (fderiv ℝ (symmLeftMul p) (γ t) (deriv γ t)) t := by
    have hL := hasFDerivAt_symmLeftMul p (γ t)
    have hcomp' := hL.comp_hasDerivAt t (hd (Ioc_subset_Icc_self hmem)).1.hasDerivAt
    rwa [← hL.fderiv] at hcomp'
  exact congrArg (fun r ↦ √|r|)
    ((metric_congr_apply g rfl hcomp.deriv).trans (hg p (γ t) (deriv γ t) (deriv γ t)))
/-- Additivity of `lorentzianLength` under curve concatenation `concatTraj`. -/
theorem lorentzianLength_concatTraj
    {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {K₁ K₂ : NNReal} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hmid : γ₁ t₁ = γ₂ 0)
    (hLip₁ : LipschitzOnWith K₁ γ₁ (Icc 0 t₁)) (hLip₂ : LipschitzOnWith K₂ γ₂ (Icc 0 t₂)) :
    lorentzianLength g (concatTraj γ₁ γ₂ t₁) (t₁ + t₂) =
      lorentzianLength g γ₁ t₁ + lorentzianLength g γ₂ t₂ := by
  have hintC := intervalIntegrable_sqrt_abs_metric g (add_nonneg ht₁ ht₂)
    (lipschitzOnWith_concatTraj ht₁ ht₂ hmid hLip₁ hLip₂)
  have hint1 := hintC.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le (add_nonneg ht₁ ht₂)]; exact ⟨ht₁, by linarith⟩))
  have hint2 := hintC.mono_set (uIcc_subset_uIcc
    (by rw [uIcc_of_le (add_nonneg ht₁ ht₂)]; exact ⟨ht₁, by linarith⟩) right_mem_uIcc)
  rw [lorentzianLength_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    have hae := ae_concatTraj_eq_left γ₁ γ₂ t₁; rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le ht₁] at hmem; rcases ht (Ioc_subset_Icc_self hmem) with ⟨heq, hder⟩
    exact congrArg (fun r ↦ √|r|) (metric_congr_apply g heq hder)
  · have hcongr : ∫ t in t₁..(t₁ + t₂),
        √|g (concatTraj γ₁ γ₂ t₁ t) (deriv (concatTraj γ₁ γ₂ t₁) t)
          (deriv (concatTraj γ₁ γ₂ t₁) t)| =
        ∫ t in t₁..(t₁ + t₂), √|g (γ₂ (t - t₁)) (deriv γ₂ (t - t₁)) (deriv γ₂ (t - t₁))| := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := ae_concatTraj_eq_right γ₁ γ₂ t₁ t₂; rw [ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with t ht hmem
      rw [uIoc_of_le (by linarith : t₁ ≤ t₁ + t₂)] at hmem
      rcases ht (Ioc_subset_Icc_self hmem) with ⟨heq, hder⟩
      exact congrArg (fun r ↦ √|r|) (metric_congr_apply g heq hder)
    rw [hcongr, intervalIntegral.integral_comp_sub_right
      (fun s ↦ √|g (γ₂ s) (deriv γ₂ s) (deriv γ₂ s)|) t₁]
    simp [lorentzianLength_def]

end LengthBase

/-- Lorentzian length for the first metric `lorentzMetric1`. -/
abbrev lorentzianLength1 := lorentzianLength lorentzMetric1
/-- Lorentzian length for the second metric `lorentzMetric2`. -/
abbrev lorentzianLength2 := lorentzianLength lorentzMetric2
/-- Lorentzian length for the third metric `lorentzMetric3`. -/
abbrev lorentzianLength3 := lorentzianLength lorentzMetric3
/-- Evaluation of `lorentzianLength1` in control coordinates for admissible trajectories. -/
theorem lorentzianLength1_eq_control {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible1 γ q₀ q₁ t₁) :
    lorentzianLength1 γ t₁ = ∫ t in (0 : ℝ)..t₁,
      √(((frameEquiv12 (γ t)).symm (deriv γ t)).2.2 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.1 ^ 2) :=
  lorentzianLength_eq_control_of_ae lorentzMetric1
    (φ := fun u ↦ √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)) hγ fun p v hv ↦ by
      have hm := lorentzMetric1_apply p v v
      rw [hm, lorentzBilin1_self, lorentzQuad1_def, abs_of_nonpos (mem_controlSet1_iff.mp hv).1]
      congr 1; ring
/-- Evaluation of `lorentzianLength2` in control coordinates for admissible trajectories. -/
theorem lorentzianLength2_eq_control {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible2 γ q₀ q₁ t₁) :
    lorentzianLength2 γ t₁ = ∫ t in (0 : ℝ)..t₁,
      √(((frameEquiv12 (γ t)).symm (deriv γ t)).1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.2 ^ 2) :=
  lorentzianLength_eq_control_of_ae lorentzMetric2
    (φ := fun u ↦ √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) hγ fun p v hv ↦ by
      have hm := lorentzMetric2_apply p v v
      rw [hm, lorentzBilin23_self, lorentzQuad23_def, abs_of_nonpos (mem_controlSet2_iff.mp hv).1]
      congr 1; ring
/-- Evaluation of `lorentzianLength3` in control coordinates for admissible trajectories. -/
theorem lorentzianLength3_eq_control {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible3 γ q₀ q₁ t₁) :
    lorentzianLength3 γ t₁ = ∫ t in (0 : ℝ)..t₁,
      √(((frameEquiv3 (γ t)).symm (deriv γ t)).1 ^ 2 -
        ((frameEquiv3 (γ t)).symm (deriv γ t)).2.1 ^ 2 -
        ((frameEquiv3 (γ t)).symm (deriv γ t)).2.2 ^ 2) :=
  lorentzianLength_eq_control_of_ae lorentzMetric3
    (φ := fun u ↦ √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) hγ fun p v hv ↦ by
      have hm := lorentzMetric3_apply p v v
      have hle : lorentzQuad23 ((frameEquiv3 p).symm v) ≤ 0 := by
        rw [lorentzQuad23_def]; linarith [(mem_controlSet3_iff.mp hv).1]
      rw [hm, lorentzBilin23_self, abs_of_nonpos hle, lorentzQuad23_def]; congr 1; ring
/-- Left-translation invariance of `lorentzianLength1`. -/
theorem lorentzianLength1_symmLeftMul {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) (p : ℝ × ℝ × ℝ) :
    lorentzianLength1 (fun t ↦ symmLeftMul p (γ t)) t₁ = lorentzianLength1 γ t₁ :=
  lorentzianLength_symmLeftMul_of_invariant lorentzMetric1 lorentzMetric1_symmLeftMul ht₁ hLip p
/-- Left-translation invariance of `lorentzianLength2`. -/
theorem lorentzianLength2_symmLeftMul {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) (p : ℝ × ℝ × ℝ) :
    lorentzianLength2 (fun t ↦ symmLeftMul p (γ t)) t₁ = lorentzianLength2 γ t₁ :=
  lorentzianLength_symmLeftMul_of_invariant lorentzMetric2 lorentzMetric2_symmLeftMul ht₁ hLip p
/-- Left-translation invariance of `lorentzianLength3`. -/
theorem lorentzianLength3_symmLeftMul {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) (p : ℝ × ℝ × ℝ) :
    lorentzianLength3 (fun t ↦ symmLeftMul p (γ t)) t₁ = lorentzianLength3 γ t₁ :=
  lorentzianLength_symmLeftMul_of_invariant lorentzMetric3 lorentzMetric3_symmLeftMul ht₁ hLip p

section DistAndMaximizerDefs

variable (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (U : Set (ℝ × ℝ × ℝ))
/-- Causal future `J⁺(q₀)` (equivalently reachable set `𝒜_{q₀}`) for frame `F` and cone `U`. -/
def causalFuture (q₀ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q₁ | ∃ t₁ γ, IsAdmissibleTraj F U γ q₀ q₁ t₁}
lemma causalFuture_def (q₀ : ℝ × ℝ × ℝ) :
    causalFuture F U q₀ = {q₁ | ∃ t₁ γ, IsAdmissibleTraj F U γ q₀ q₁ t₁} := rfl
@[simp, grind =] lemma mem_causalFuture_iff {F} {U} {q₀ q₁ : ℝ × ℝ × ℝ} :
    q₁ ∈ causalFuture F U q₀ ↔ ∃ t₁ γ, IsAdmissibleTraj F U γ q₀ q₁ t₁ := Iff.rfl
/-- Causal past `J⁻(q₀)` for frame `F` and cone `U`. -/
def causalPast (q₀ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q₁ | ∃ t₁ γ, IsPastAdmissibleTraj F U γ q₀ q₁ t₁}
lemma causalPast_def (q₀ : ℝ × ℝ × ℝ) :
    causalPast F U q₀ = {q₁ | ∃ t₁ γ, IsPastAdmissibleTraj F U γ q₀ q₁ t₁} := rfl
@[simp, grind =] lemma mem_causalPast_iff {F} {U} {q₀ q₁ : ℝ × ℝ × ℝ} :
    q₁ ∈ causalPast F U q₀ ↔ ∃ t₁ γ, IsPastAdmissibleTraj F U γ q₀ q₁ t₁ := Iff.rfl

variable (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
/-- Lorentzian distance (time separation function) `d(q₀, q₁) = sup {l(γ) | γ ∈ Ω_{q₀,q₁}}`
taking values in `ℝ≥0∞`, with value `0` when no admissible curve connects `q₀` to `q₁`. -/
def lorentzianDist (q₀ q₁ : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ (p : {p : ℝ × (ℝ → ℝ × ℝ × ℝ) // IsAdmissibleTraj F U p.2 q₀ q₁ p.1}),
    ENNReal.ofReal (lorentzianLength g p.1.2 p.1.1)
lemma lorentzianDist_def (q₀ q₁ : ℝ × ℝ × ℝ) :
    lorentzianDist F U g q₀ q₁ =
      ⨆ (p : {p : ℝ × (ℝ → ℝ × ℝ × ℝ) // IsAdmissibleTraj F U p.2 q₀ q₁ p.1}),
        ENNReal.ofReal (lorentzianLength g p.1.2 p.1.1) := rfl
/-- An admissible trajectory `γ` from `q₀` to `q₁` on `[0, t₁]` is a **Lorentzian length
maximizer** if its Lorentzian length equals the Lorentzian distance `lorentzianDist F U g q₀ q₁`. -/
def IsLorentzianMaximizer (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) : Prop :=
  IsAdmissibleTraj F U γ q₀ q₁ t₁ ∧
    ENNReal.ofReal (lorentzianLength g γ t₁) = lorentzianDist F U g q₀ q₁
lemma isLorentzianMaximizer_def (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) :
    IsLorentzianMaximizer F U g γ q₀ q₁ t₁ ↔
      IsAdmissibleTraj F U γ q₀ q₁ t₁ ∧
        ENNReal.ofReal (lorentzianLength g γ t₁) = lorentzianDist F U g q₀ q₁ := Iff.rfl

end DistAndMaximizerDefs

/-- Causal future (reachable set) for the first problem. -/
abbrev causalFuture1 := causalFuture frameEquiv12 controlSet1
/-- Causal future (reachable set) for the second problem. -/
abbrev causalFuture2 := causalFuture frameEquiv12 controlSet2
/-- Causal future (reachable set) for the third problem. -/
abbrev causalFuture3 := causalFuture frameEquiv3 controlSet3
/-- Reachable set `𝒜_{q₀} = J⁺(q₀)` for the first problem. -/
abbrev reachableSet1 := causalFuture1
/-- Reachable set `𝒜_{q₀} = J⁺(q₀)` for the second problem. -/
abbrev reachableSet2 := causalFuture2
/-- Reachable set `𝒜_{q₀} = J⁺(q₀)` for the third problem. -/
abbrev reachableSet3 := causalFuture3
/-- Lorentzian distance for the first problem. -/
abbrev lorentzianDist1 := lorentzianDist frameEquiv12 controlSet1 lorentzMetric1
/-- Lorentzian distance for the second problem. -/
abbrev lorentzianDist2 := lorentzianDist frameEquiv12 controlSet2 lorentzMetric2
/-- Lorentzian distance for the third problem. -/
abbrev lorentzianDist3 := lorentzianDist frameEquiv3 controlSet3 lorentzMetric3
/-- Lorentzian length maximizer for the first problem. -/
abbrev IsLorentzianMaximizer1 := IsLorentzianMaximizer frameEquiv12 controlSet1 lorentzMetric1
/-- Lorentzian length maximizer for the second problem. -/
abbrev IsLorentzianMaximizer2 := IsLorentzianMaximizer frameEquiv12 controlSet2 lorentzMetric2
/-- Lorentzian length maximizer for the third problem. -/
abbrev IsLorentzianMaximizer3 := IsLorentzianMaximizer frameEquiv3 controlSet3 lorentzMetric3

section DistAndMaximizerLemmas

variable {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
/-- Left-translation equivariance of `causalFuture` for any left-invariant frame family `F`. -/
theorem mem_causalFuture_symmLeftMul_iff
    (hF : ∀ p q v, (F (symmLeftMul p q)).symm (fderiv ℝ (symmLeftMul p) q v) = (F q).symm v)
    (p q₀ q₁ : ℝ × ℝ × ℝ) :
    symmLeftMul p q₁ ∈ causalFuture F U (symmLeftMul p q₀) ↔ q₁ ∈ causalFuture F U q₀ := by
  constructor
  · rintro ⟨t₁, γ, hγ⟩
    exact ⟨t₁, fun t ↦ symmLeftMul (symmInv p) (γ t),
      by simpa only [symmLeftMul_inv_cancel] using hγ.symmLeftMul hF (symmInv p)⟩
  · rintro ⟨t₁, γ, hγ⟩; exact ⟨t₁, fun t ↦ symmLeftMul p (γ t), hγ.symmLeftMul hF p⟩
/-- If `q₁ ∉ causalFuture F U q₀`, then `lorentzianDist F U g q₀ q₁ = 0`. -/
theorem lorentzianDist_eq_zero_of_notMem_causalFuture
    {q₀ q₁ : ℝ × ℝ × ℝ} (h : q₁ ∉ causalFuture F U q₀) :
    lorentzianDist F U g q₀ q₁ = 0 := by
  have : IsEmpty {p : ℝ × (ℝ → ℝ × ℝ × ℝ) // IsAdmissibleTraj F U p.2 q₀ q₁ p.1} :=
    ⟨fun ⟨⟨t₁, γ⟩, hγ⟩ ↦ h ⟨t₁, γ, hγ⟩⟩
  rw [lorentzianDist_def]; exact iSup_of_empty _
/-- Every admissible trajectory's Lorentzian length bounds `lorentzianDist` from below. -/
theorem le_lorentzianDist_of_isAdmissibleTraj
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} (hγ : IsAdmissibleTraj F U γ q₀ q₁ t₁) :
    ENNReal.ofReal (lorentzianLength g γ t₁) ≤ lorentzianDist F U g q₀ q₁ := by
  rw [lorentzianDist_def]
  exact le_iSup (fun p : {p : ℝ × (ℝ → ℝ × ℝ × ℝ) // IsAdmissibleTraj F U p.2 q₀ q₁ p.1} ↦
    ENNReal.ofReal (lorentzianLength g p.1.2 p.1.1)) ⟨(t₁, γ), hγ⟩
private lemma lorentzianDist_symmLeftMul_of_invariant
    (hF : ∀ p q v, (F (symmLeftMul p q)).symm (fderiv ℝ (symmLeftMul p) q v) = (F q).symm v)
    (hg : ∀ p q v w, g (symmLeftMul p q) (fderiv ℝ (symmLeftMul p) q v)
      (fderiv ℝ (symmLeftMul p) q w) = g q v w) (p q₀ q₁ : ℝ × ℝ × ℝ) :
    lorentzianDist F U g (symmLeftMul p q₀) (symmLeftMul p q₁) = lorentzianDist F U g q₀ q₁ := by
  refine le_antisymm ?_ ?_
  · rw [lorentzianDist_def]; refine iSup_le fun ⟨⟨t₁, γ⟩, hγ⟩ ↦ ?_
    have hγ' : IsAdmissibleTraj F U (fun t ↦ symmLeftMul (symmInv p) (γ t)) q₀ q₁ t₁ := by
      simpa only [symmLeftMul_inv_cancel] using hγ.symmLeftMul hF (symmInv p)
    rcases hγ with ⟨ht₁, ⟨K, hLip⟩, _, _, _⟩
    rw [← lorentzianLength_symmLeftMul_of_invariant g hg ht₁ hLip (symmInv p)]
    exact le_lorentzianDist_of_isAdmissibleTraj hγ'
  · rw [lorentzianDist_def]; refine iSup_le fun ⟨⟨t₁, γ⟩, hγ⟩ ↦ ?_
    have hγ' := hγ.symmLeftMul hF p
    rcases hγ with ⟨ht₁, ⟨K, hLip⟩, _, _, _⟩
    rw [← lorentzianLength_symmLeftMul_of_invariant g hg ht₁ hLip p]
    exact le_lorentzianDist_of_isAdmissibleTraj hγ'
/-- Reverse triangle inequality for the Lorentzian distance on causally ordered triples. -/
theorem lorentzianDist_reverse_triangle
    {q₀ q₁ q₂ : ℝ × ℝ × ℝ} (h01 : q₁ ∈ causalFuture F U q₀) (h12 : q₂ ∈ causalFuture F U q₁) :
    lorentzianDist F U g q₀ q₁ + lorentzianDist F U g q₁ q₂ ≤ lorentzianDist F U g q₀ q₂ := by
  have : Nonempty {p : ℝ × (ℝ → ℝ × ℝ × ℝ) // IsAdmissibleTraj F U p.2 q₀ q₁ p.1} := by
    rcases h01 with ⟨t₁, γ₁, hγ₁⟩; exact ⟨⟨(t₁, γ₁), hγ₁⟩⟩
  have : Nonempty {p : ℝ × (ℝ → ℝ × ℝ × ℝ) // IsAdmissibleTraj F U p.2 q₁ q₂ p.1} := by
    rcases h12 with ⟨t₂, γ₂, hγ₂⟩; exact ⟨⟨(t₂, γ₂), hγ₂⟩⟩
  rw [lorentzianDist_def, lorentzianDist_def, ENNReal.iSup_add]
  refine iSup_le fun ⟨⟨t₁, γ₁⟩, hγ₁⟩ ↦ ?_
  rw [ENNReal.add_iSup]; refine iSup_le fun ⟨⟨t₂, γ₂⟩, hγ₂⟩ ↦ ?_
  have hcat := hγ₁.concat hγ₂
  rcases hγ₁ with ⟨ht₁, ⟨K₁, hLip₁⟩, _, h1₁, _⟩
  rcases hγ₂ with ⟨ht₂, ⟨K₂, hLip₂⟩, h0₂, _, _⟩
  rw [← ENNReal.ofReal_add (lorentzianLength_nonneg g γ₁ ht₁) (lorentzianLength_nonneg g γ₂ ht₂),
    ← lorentzianLength_concatTraj g ht₁ ht₂ (h1₁.trans h0₂.symm) hLip₁ hLip₂]
  exact le_lorentzianDist_of_isAdmissibleTraj hcat
/-- Characterization of Lorentzian length maximizers by universal comparison against all
admissible trajectories connecting `q₀` to `q₁`. -/
theorem isLorentzianMaximizer_iff_forall_le
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsLorentzianMaximizer F U g γ q₀ q₁ t₁ ↔
      IsAdmissibleTraj F U γ q₀ q₁ t₁ ∧
        ∀ t₁' γ', IsAdmissibleTraj F U γ' q₀ q₁ t₁' →
          lorentzianLength g γ' t₁' ≤ lorentzianLength g γ t₁ := by
  constructor
  · rintro ⟨hγ, heq⟩; refine ⟨hγ, fun t₁' γ' hγ' ↦ ?_⟩
    have hle : ENNReal.ofReal (lorentzianLength g γ' t₁') ≤
        ENNReal.ofReal (lorentzianLength g γ t₁) := by
      rw [heq]; exact le_lorentzianDist_of_isAdmissibleTraj hγ'
    exact (ENNReal.ofReal_le_ofReal_iff (lorentzianLength_nonneg g γ hγ.1)).mp hle
  · rintro ⟨hγ, hmax⟩; refine ⟨hγ, le_antisymm (le_lorentzianDist_of_isAdmissibleTraj hγ) ?_⟩
    rw [lorentzianDist_def]
    exact iSup_le fun ⟨⟨t₁', γ'⟩, hγ'⟩ ↦ ENNReal.ofReal_le_ofReal (hmax t₁' γ' hγ')
/-- If the Lorentzian distance between `q₀` and `q₁` is `⊤`, no Lorentzian length maximizer
connects `q₀` to `q₁`. -/
theorem not_exists_isLorentzianMaximizer_of_lorentzianDist_eq_top
    {q₀ q₁ : ℝ × ℝ × ℝ} (htop : lorentzianDist F U g q₀ q₁ = ⊤) :
    ¬ ∃ t₁ γ, IsLorentzianMaximizer F U g γ q₀ q₁ t₁ := by
  rintro ⟨t₁, γ, _, heq⟩; rw [htop] at heq; exact ENNReal.ofReal_ne_top heq
private lemma isLorentzianMaximizer_symmLeftMul_iff_of_invariant
    (hF : ∀ p q v, (F (symmLeftMul p q)).symm (fderiv ℝ (symmLeftMul p) q v) = (F q).symm v)
    (hg : ∀ p q v w, g (symmLeftMul p q) (fderiv ℝ (symmLeftMul p) q v)
      (fderiv ℝ (symmLeftMul p) q w) = g q v w)
    (p : ℝ × ℝ × ℝ) {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsLorentzianMaximizer F U g (fun t ↦ symmLeftMul p (γ t))
        (symmLeftMul p q₀) (symmLeftMul p q₁) t₁ ↔
      IsLorentzianMaximizer F U g γ q₀ q₁ t₁ := by
  rw [isLorentzianMaximizer_def, isLorentzianMaximizer_def,
    isAdmissibleTraj_symmLeftMul_iff hF p,
    lorentzianDist_symmLeftMul_of_invariant hF hg p q₀ q₁]
  refine and_congr_right fun hγ ↦ ?_
  rcases hγ with ⟨ht₁, ⟨K, hLip⟩, _, _, _⟩
  rw [lorentzianLength_symmLeftMul_of_invariant g hg ht₁ hLip p]

end DistAndMaximizerLemmas

/-- Left-translation invariance of `lorentzianDist1`. -/
theorem lorentzianDist1_symmLeftMul (p q₀ q₁ : ℝ × ℝ × ℝ) :
    lorentzianDist1 (symmLeftMul p q₀) (symmLeftMul p q₁) = lorentzianDist1 q₀ q₁ :=
  lorentzianDist_symmLeftMul_of_invariant frameEquiv12_symm_fderiv_symmLeftMul
    lorentzMetric1_symmLeftMul p q₀ q₁
/-- Left-translation invariance of `lorentzianDist2`. -/
@[simp] theorem lorentzianDist2_symmLeftMul (p q₀ q₁ : ℝ × ℝ × ℝ) :
    lorentzianDist2 (symmLeftMul p q₀) (symmLeftMul p q₁) = lorentzianDist2 q₀ q₁ :=
  lorentzianDist_symmLeftMul_of_invariant frameEquiv12_symm_fderiv_symmLeftMul
    lorentzMetric2_symmLeftMul p q₀ q₁
/-- Left-translation invariance of `lorentzianDist3`. -/
@[simp] theorem lorentzianDist3_symmLeftMul (p q₀ q₁ : ℝ × ℝ × ℝ) :
    lorentzianDist3 (symmLeftMul p q₀) (symmLeftMul p q₁) = lorentzianDist3 q₀ q₁ :=
  lorentzianDist_symmLeftMul_of_invariant frameEquiv3_symm_fderiv_symmLeftMul
    lorentzMetric3_symmLeftMul p q₀ q₁
/-- Left-translation invariance of `IsLorentzianMaximizer1`. -/
@[simp] theorem isLorentzianMaximizer1_symmLeftMul_iff (p : ℝ × ℝ × ℝ)
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsLorentzianMaximizer1 (fun t ↦ symmLeftMul p (γ t)) (symmLeftMul p q₀) (symmLeftMul p q₁)
      t₁ ↔ IsLorentzianMaximizer1 γ q₀ q₁ t₁ :=
  isLorentzianMaximizer_symmLeftMul_iff_of_invariant frameEquiv12_symm_fderiv_symmLeftMul
    lorentzMetric1_symmLeftMul p
/-- Left-translation invariance of `IsLorentzianMaximizer2`. -/
@[simp] theorem isLorentzianMaximizer2_symmLeftMul_iff (p : ℝ × ℝ × ℝ)
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsLorentzianMaximizer2 (fun t ↦ symmLeftMul p (γ t)) (symmLeftMul p q₀) (symmLeftMul p q₁)
      t₁ ↔ IsLorentzianMaximizer2 γ q₀ q₁ t₁ :=
  isLorentzianMaximizer_symmLeftMul_iff_of_invariant frameEquiv12_symm_fderiv_symmLeftMul
    lorentzMetric2_symmLeftMul p
/-- Left-translation invariance of `IsLorentzianMaximizer3`. -/
@[simp] theorem isLorentzianMaximizer3_symmLeftMul_iff (p : ℝ × ℝ × ℝ)
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsLorentzianMaximizer3 (fun t ↦ symmLeftMul p (γ t)) (symmLeftMul p q₀) (symmLeftMul p q₁)
      t₁ ↔ IsLorentzianMaximizer3 γ q₀ q₁ t₁ :=
  isLorentzianMaximizer_symmLeftMul_iff_of_invariant frameEquiv3_symm_fderiv_symmLeftMul
    lorentzMetric3_symmLeftMul p

end LengthDistanceMaximizers
end Papers.arxiv_2407_07379
end

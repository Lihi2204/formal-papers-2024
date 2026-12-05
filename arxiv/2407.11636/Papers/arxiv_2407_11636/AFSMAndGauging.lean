module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bielli, Christian Ferko, Liam
   Smith, Gabriele Tartaglino-Mazzucchelli, "T-Duality and $T \overline{T}$-like Deformations of
   Sigma Models", arXiv:2407.11636 (v2), https://arxiv.org/abs/2407.11636. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MaurerCartan
public import PaperLib.Geometry.Lie.SpecialOrthogonalThree
public import Papers.arxiv_2407_11636.LightconeAFSM
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Exponential.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse

/-!
# Non-Abelian T-Duality Gauging, Master Action, and Witnesses

Formalization of the second half of Section III of Bielli, Ferko, Smith, and
Tartaglino-Mazzucchelli (`arXiv:2407.11636v2`, `arxiv_v2.tex`),
verified under standard Lean axioms:

1. **Gauging, Master & T-dual AFSM**: `gaugedCurrent`, global `G_R` & local `H_loc` invariance,
   `multiplierLagrangian_eq_conj`, `masterLagrangian_ibp`, gauge EOM, and T-dual elimination.
2. **Non-abelian witnesses**: `IsInvariantTrace` and witnesses on `GL(2, ℝ)` and `SO(3)`.

Source: `arxiv_v2.tex:862-908` (`\label{secIII}`, Eqs. (10)--(17): `\label{gauged-action}`).
-/

public section
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff GroupLieAlgebra Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_11636

private def lieToModel' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    [TopologicalSpace G] [ChartedSpace H G] [Group G] : GroupLieAlgebra I G ≃L[ℝ] E where
  toFun v := v; invFun v := v; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

/-! ### 3. Gauging, Symmetries, Master Lagrangian, and T-Dual AFSM -/

section GaugingMasterTDual

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ
local notation "Form1" => TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (GroupLieAlgebra I G) 1

/-- Minimal gauge coupling `j^ω = g^* θ_G + Ad_{g⁻¹} ω`. -/
def gaugedCurrent (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1) : Form1 :=
  GroupLieAlgebra.gaugeCouple g hg ω₀
/-- Definitional formula for `gaugedCurrent`. -/
theorem gaugedCurrent_def (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1) :
    gaugedCurrent g hg ω₀ = GroupLieAlgebra.gaugeCouple g hg ω₀ := by rw [gaugedCurrent]
/-- Gauged AFSM Lagrangian `L_ω` obtained by minimal coupling `j ↦ j^ω`. -/
def gaugedAFSMLagrangian (trBilin : TrB) (Efn : ℝ → ℝ) (g : ℝ × ℝ → G)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1) (vp vm : ℝ × ℝ → gAlg) (x : ℝ × ℝ) : ℝ :=
  afsmLagrangian trBilin Efn (vp x) (vm x)
    (lcPlusComp (gaugedCurrent g hg ω₀) x) (lcMinusComp (gaugedCurrent g hg ω₀) x)
/-- Definitional formula for `gaugedAFSMLagrangian`. -/
theorem gaugedAFSMLagrangian_def (trBilin : TrB) (Efn : ℝ → ℝ) (g : ℝ × ℝ → G)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1) (vp vm : ℝ × ℝ → gAlg) (x : ℝ × ℝ) :
    gaugedAFSMLagrangian trBilin Efn g hg ω₀ vp vm x = afsmLagrangian trBilin Efn (vp x) (vm x)
      (lcPlusComp (gaugedCurrent g hg ω₀) x) (lcMinusComp (gaugedCurrent g hg ω₀) x) := by
  rw [gaugedAFSMLagrangian]

/-- Right multiplication `g ↦ g * gR` transforms `j^ω` by `Ad_{gR⁻¹}`. -/
theorem gaugedCurrent_mul_right (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (ω₀ : Form1) (gR : G) :
    gaugedCurrent (fun x ↦ g x * gR) (hg.mul contMDiff_const) ω₀ =
      TauCeti.SmoothForm.mapCoeff (TauCeti.Lie.adjointContinuousLinearMap (I := I) gR⁻¹)
        (gaugedCurrent g hg ω₀) := by
  rw [← GroupLieAlgebra.adjointMapForm_const, gaugedCurrent_def, GroupLieAlgebra.gaugeCouple_def,
    GroupLieAlgebra.pullbackMaurerCartan_mul_right_const g hg gR,
    ← GroupLieAlgebra.adjointMapForm_const]
  ext x v; simp only [gaugedCurrent_def, GroupLieAlgebra.gaugeCouple_def, Submodule.coe_add,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, GroupLieAlgebra.adjointMapForm_apply,
    mul_inv_rev, map_add, ← ContinuousLinearMap.comp_apply,
    ← TauCeti.Lie.adjointContinuousLinearMap_mul]

/-- Global `G_R` invariance of `gaugedAFSMLagrangian`. -/
theorem gaugedAFSMLagrangian_mul_right {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1)
    (vp vm : ℝ × ℝ → gAlg) (gR : G) (x : ℝ × ℝ) :
    gaugedAFSMLagrangian trBilin Efn (fun y ↦ g y * gR) (hg.mul contMDiff_const) ω₀
        (fun y ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) gR⁻¹ (vp y))
        (fun y ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) gR⁻¹ (vm y)) x =
      gaugedAFSMLagrangian trBilin Efn g hg ω₀ vp vm x := by
  have hcomp (u : ℝ × ℝ) : (gaugedCurrent (fun y ↦ g y * gR) (hg.mul contMDiff_const) ω₀).1 x
      ![u] = TauCeti.Lie.adjointContinuousLinearMap (I := I) gR⁻¹
      ((gaugedCurrent g hg ω₀).1 x ![u]) := by
    rw [gaugedCurrent_mul_right, ← GroupLieAlgebra.adjointMapForm_const,
      GroupLieAlgebra.adjointMapForm_apply]
  rw [gaugedAFSMLagrangian_def, gaugedAFSMLagrangian_def, afsmLagrangian_def, afsmLagrangian_def,
    afsmNu_def, afsmNu_def, lcPlusComp_def, lcPlusComp_def, lcMinusComp_def, lcMinusComp_def,
    hcomp lcPlusVec, hcomp lcMinusVec, ← map_smul]; simp only [trBilin_adjoint]

/-- Local left gauge invariance of `j^ω` under `(g, ω) ↦ (h⁻¹ g, ω^h)`. -/
theorem gaugedCurrent_left_mul (h g : ℝ × ℝ → G) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ h)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1) :
    gaugedCurrent (fun x ↦ (h x)⁻¹ * g x) (((contMDiff_inv I ∞).comp hh).mul hg)
        (GroupLieAlgebra.leftGaugeTransform h hh ω₀) = gaugedCurrent g hg ω₀ :=
  GroupLieAlgebra.gaugeCouple_left_mul h g hh hg ω₀
/-- Local left gauge invariance of `gaugedAFSMLagrangian`. -/
theorem gaugedAFSMLagrangian_left_mul (trBilin : TrB) (Efn : ℝ → ℝ) (h g : ℝ × ℝ → G)
    (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ h) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1)
    (vp vm : ℝ × ℝ → gAlg) (x : ℝ × ℝ) :
    gaugedAFSMLagrangian trBilin Efn (fun y ↦ (h y)⁻¹ * g y)
        (((contMDiff_inv I ∞).comp hh).mul hg) (GroupLieAlgebra.leftGaugeTransform h hh ω₀)
        vp vm x = gaugedAFSMLagrangian trBilin Efn g hg ω₀ vp vm x := by
  rw [gaugedAFSMLagrangian_def, gaugedAFSMLagrangian_def, gaugedCurrent_left_mul]

/-- Lagrange multiplier term `L_Λ = (1/2) tr(Λ F_ω)`. -/
def multiplierLagrangian (trBilin : TrB) (Λ : ℝ × ℝ → gAlg) (ω₀ : Form1) (x : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * trBilin (Λ x)
    ((GroupLieAlgebra.maurerCartanCurvature I G ω₀).1 x ![lcPlusVec, lcMinusVec])
/-- Definitional formula for `multiplierLagrangian`. -/
theorem multiplierLagrangian_def (trBilin : TrB) (Λ : ℝ × ℝ → gAlg) (ω₀ : Form1) (x : ℝ × ℝ) :
    multiplierLagrangian trBilin Λ ω₀ x = (1 / 2 : ℝ) * trBilin (Λ x)
      ((GroupLieAlgebra.maurerCartanCurvature I G ω₀).1 x ![lcPlusVec, lcMinusVec]) := by
  rw [multiplierLagrangian]

/-- Equivalence `L_Λ = (1/2) tr(X F_{j_ω})` with `X = Ad_{g⁻¹} Λ`. -/
theorem multiplierLagrangian_eq_conj {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Λ : ℝ × ℝ → gAlg) (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1)
    (x : ℝ × ℝ) :
    let X := fun y ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (g y)⁻¹ (Λ y)
    multiplierLagrangian trBilin Λ ω₀ x = (1 / 2 : ℝ) * trBilin (X x)
      ((GroupLieAlgebra.maurerCartanCurvature I G (gaugedCurrent g hg ω₀)).1 x
        ![lcPlusVec, lcMinusVec]) := by
  dsimp only; rw [multiplierLagrangian_def, gaugedCurrent_def,
    GroupLieAlgebra.maurerCartanCurvature_gaugeCouple, GroupLieAlgebra.adjointMapForm_apply,
    trBilin_adjoint]

/-- Local gauge invariance of `L_Λ` under `(Λ, ω) ↦ (Ad_{h⁻¹} Λ, ω^h)`. -/
theorem multiplierLagrangian_left_mul {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (h : ℝ × ℝ → G) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ h) (Λ : ℝ × ℝ → gAlg) (ω₀ : Form1)
    (x : ℝ × ℝ) :
    multiplierLagrangian trBilin (fun y ↦ TauCeti.Lie.adjointContinuousLinearMap
        (I := I) (h y)⁻¹ (Λ y)) (GroupLieAlgebra.leftGaugeTransform h hh ω₀) x =
      multiplierLagrangian trBilin Λ ω₀ x := by
  have hlg : GroupLieAlgebra.leftGaugeTransform h hh ω₀ =
      GroupLieAlgebra.gaugeCouple h hh ω₀ := by
    rw [GroupLieAlgebra.leftGaugeTransform_def, GroupLieAlgebra.gaugeCouple_def, add_comm]
  rw [multiplierLagrangian_def, multiplierLagrangian_def, hlg,
    GroupLieAlgebra.maurerCartanCurvature_gaugeCouple, GroupLieAlgebra.adjointMapForm_apply,
    trBilin_adjoint]

/-- Lightcone expansion of the multiplier Lagrangian. -/
theorem multiplierLagrangian_eq_lightcone {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Λ : ℝ × ℝ → gAlg) (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (ω₀ : Form1)
    (x : ℝ × ℝ) :
    let jω := gaugedCurrent g hg ω₀
    let X := fun y ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (g y)⁻¹ (Λ y)
    multiplierLagrangian trBilin Λ ω₀ x = (1 / 2 : ℝ) * trBilin (X x)
      (lcDerivPlus (lcMinusComp jω) x - lcDerivMinus (lcPlusComp jω) x +
        ⁅lcPlusComp jω x, lcMinusComp jω x⁆) := by
  dsimp only; rw [multiplierLagrangian_eq_conj Λ g hg ω₀ x, maurerCartanCurvature_lcPlus_lcMinus]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Algebraic Master Lagrangian as a function of `(j^ω_+, j^ω_-)`. -/
def masterAlgebraicLagrangian (trBilin : TrB) (Efn : ℝ → ℝ)
    (X dXp dXm vp vm jwp jwm : gAlg) : ℝ :=
  afsmLagrangian trBilin Efn vp vm jwp jwm +
    (1 / 2 : ℝ) * (-trBilin dXp jwm + trBilin dXm jwp + trBilin X ⁅jwp, jwm⁆)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `masterAlgebraicLagrangian`. -/
theorem masterAlgebraicLagrangian_def (trBilin : TrB) (Efn : ℝ → ℝ)
    (X dXp dXm vp vm jwp jwm : gAlg) :
    masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm jwp jwm =
      afsmLagrangian trBilin Efn vp vm jwp jwm +
        (1 / 2 : ℝ) * (-trBilin dXp jwm + trBilin dXm jwp + trBilin X ⁅jwp, jwm⁆) := by
  rw [masterAlgebraicLagrangian]

/-- Integration-by-parts decomposition of `L_Master = L_ω + L_Λ`. -/
theorem masterLagrangian_ibp {trBilin : TrB} [IsInvariantTrace I G trBilin] (Efn : ℝ → ℝ)
    (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (Λ : ℝ × ℝ → gAlg) (ω₀ : Form1)
    (vp vm : ℝ × ℝ → gAlg) (x : ℝ × ℝ) (hΛ : DifferentiableAt ℝ Λ x) :
    let jω := gaugedCurrent g hg ω₀
    let X := fun y ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (g y)⁻¹ (Λ y)
    gaugedAFSMLagrangian trBilin Efn g hg ω₀ vp vm x + multiplierLagrangian trBilin Λ ω₀ x =
      (1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (X y) (lcMinusComp jω y)) x -
          lcDerivMinus (fun y ↦ trBilin (X y) (lcPlusComp jω y)) x) +
        masterAlgebraicLagrangian trBilin Efn (X x) (lcDerivPlus X x) (lcDerivMinus X x)
          (vp x) (vm x) (lcPlusComp jω x) (lcMinusComp jω x) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  dsimp only; let jω := gaugedCurrent g hg ω₀; let toE := lieToModel' I G
  let X := fun y ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (g y)⁻¹ (Λ y)
  have hXd : DifferentiableAt ℝ X x := toE.symm.differentiableAt.comp x
    ((((TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).comp
      ((contMDiff_inv I ∞).comp hg)).contDiff.differentiable (by simp) x).clm_apply
      (toE.differentiableAt.comp x hΛ))
  have hP := lcDerivPlus_bilin trBilin hXd ((contDiff_lcMinusComp jω).differentiable (by simp) x)
  have hM := lcDerivMinus_bilin trBilin hXd ((contDiff_lcPlusComp jω).differentiable (by simp) x)
  rw [gaugedAFSMLagrangian_def, multiplierLagrangian_eq_lightcone Λ g hg ω₀ x,
    masterAlgebraicLagrangian_def]
  simp only [map_add, map_sub]; dsimp only [X, jω] at hP hM ⊢; linarith

/-- Adjoint linear operator `ad_X(Y) = [X, Y]` on `GroupLieAlgebra I G`. -/
def adOp (X : gAlg) : gAlg →L[ℝ] gAlg := GroupLieAlgebra.lieContinuousBilin I G X
/-- Definitional formula for `adOp`. -/
theorem adOp_def (X : gAlg) : adOp X = GroupLieAlgebra.lieContinuousBilin I G X := by rw [adOp]
/-- Pointwise evaluation of `adOp`. -/
@[simp, grind =] theorem adOp_apply (X Y : gAlg) : adOp X Y = ⁅X, Y⁆ := by
  rw [adOp_def, GroupLieAlgebra.lieContinuousBilin_apply]
/-- Linear operator `1 + ad_X` appearing in the `+` gauge-field EOM. -/
def opPlus (X : gAlg) : gAlg →L[ℝ] gAlg := ContinuousLinearMap.id ℝ gAlg + adOp X
/-- Linear operator `1 - ad_X` appearing in the `-` gauge-field EOM. -/
def opMinus (X : gAlg) : gAlg →L[ℝ] gAlg := ContinuousLinearMap.id ℝ gAlg - adOp X
/-- Definitional formula for `opPlus`. -/
theorem opPlus_def (X : gAlg) :
    opPlus X = ContinuousLinearMap.id ℝ gAlg + adOp X := by rw [opPlus]
/-- Definitional formula for `opMinus`. -/
theorem opMinus_def (X : gAlg) :
    opMinus X = ContinuousLinearMap.id ℝ gAlg - adOp X := by rw [opMinus]
/-- Pointwise evaluation of `opPlus`. -/
@[simp, grind =] theorem opPlus_apply (X Y : gAlg) :
    opPlus X Y = Y + ⁅X, Y⁆ := by simp [opPlus_def]
/-- Pointwise evaluation of `opMinus`. -/
@[simp, grind =] theorem opMinus_apply (X Y : gAlg) :
    opMinus X Y = Y - ⁅X, Y⁆ := by simp [opMinus_def]

/-- Adjoint identity `tr((1 + ad_X) Y, Z) = tr(Y, (1 - ad_X) Z)`. -/
theorem trBilin_opPlus_left {trBilin : TrB} [IsInvariantTrace I G trBilin] (X Y Z : gAlg) :
    trBilin (opPlus X Y) Z = trBilin Y (opMinus X Z) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  simp only [opPlus_apply, opMinus_apply, map_add, map_sub, add_apply]
  rw [← lie_skew X Y, map_neg, neg_apply, trBilin_lie_assoc]; ring
/-- Adjoint identity `tr((1 - ad_X) Y, Z) = tr(Y, (1 + ad_X) Z)`. -/
theorem trBilin_opMinus_left {trBilin : TrB} [IsInvariantTrace I G trBilin] (X Y Z : gAlg) :
    trBilin (opMinus X Y) Z = trBilin Y (opPlus X Z) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  simp only [opPlus_apply, opMinus_apply, map_add, map_sub, sub_apply]
  rw [← lie_skew X Y, map_neg, neg_apply, trBilin_lie_assoc]; ring

/-- Exact Fréchet derivative of `masterAlgebraicLagrangian` with respect to `(j^ω_+, j^ω_-)`. -/
theorem hasFDerivAt_masterAlgebraicLagrangian_gauge {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (X dXp dXm vp vm jwp jwm : gAlg) :
    HasFDerivAt
      (fun p : gAlg × gAlg ↦ masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2)
      ((1 / 2 : ℝ) • ((trBilin.flip (opMinus X jwm + dXm + (2 : ℝ) • vm)).comp
          (ContinuousLinearMap.fst ℝ gAlg gAlg) +
        (trBilin.flip (opPlus X jwp - dXp + (2 : ℝ) • vp)).comp
          (ContinuousLinearMap.snd ℝ gAlg gAlg))) (jwp, jwm) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg
  let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  have hL := (((((trBilin.isBoundedBilinearMap.hasFDerivAt (jwp, jwm)).const_mul (1 / 2 : ℝ)).add
    (hasFDerivAt_const (𝕜 := ℝ) (trBilin vp vm) (jwp, jwm))).add
    ((trBilin.flip vm).hasFDerivAt.comp (jwp, jwm) fst.hasFDerivAt)).add
    ((trBilin.flip vp).hasFDerivAt.comp (jwp, jwm) snd.hasFDerivAt)).add
    (hasFDerivAt_const (𝕜 := ℝ) (Efn (afsmNu trBilin vp vm)) (jwp, jwm))
  have hT := (((((trBilin dXp).hasFDerivAt.comp (jwp, jwm) snd.hasFDerivAt).neg).add
    ((trBilin dXm).hasFDerivAt.comp (jwp, jwm) fst.hasFDerivAt)).add
    ((trBilin X).hasFDerivAt.comp (jwp, jwm)
      ((GroupLieAlgebra.lieContinuousBilin I G).isBoundedBilinearMap.hasFDerivAt
        (jwp, jwm)))).const_mul (1 / 2 : ℝ)
  refine ((hL.add hT).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    simp only [masterAlgebraicLagrangian_def, afsmLagrangian_def, Pi.add_apply, Pi.neg_apply,
      Function.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', GroupLieAlgebra.lieContinuousBilin_apply, map_smul,
      smul_apply, smul_eq_mul, fst, snd])).congr_fderiv (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
  simp only [add_apply, neg_apply, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    sub_apply, smul_apply, smul_eq_mul, IsBoundedBilinearMap.deriv_apply,
    GroupLieAlgebra.lieContinuousBilin_apply, map_add, map_sub, map_smul, opMinus_apply,
    opPlus_apply, fst, snd]
  have h1 : trBilin X ⁅jwp, δ₂⁆ = trBilin δ₂ ⁅X, jwp⁆ := by rw [← trBilin_lie_assoc, trBilin_symm]
  have h2 : trBilin X ⁅δ₁, jwm⁆ = -trBilin δ₁ ⁅X, jwm⁆ := by
    rw [← lie_skew δ₁ jwm, map_neg, ← trBilin_lie_assoc, trBilin_symm]
  rw [trBilin_symm jwp δ₂, trBilin_symm dXp δ₂, trBilin_symm dXm δ₁, h1, h2]; ring

private lemma pair_flip_add_eq_zero_iff {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (a b : gAlg) :
    (trBilin.flip a).comp (ContinuousLinearMap.fst ℝ gAlg gAlg) +
      (trBilin.flip b).comp (ContinuousLinearMap.snd ℝ gAlg gAlg) = 0 ↔
      a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦
    ?_, trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ha, hb]⟩
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, add_zero, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (δ, 0)) h
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, zero_add, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (0, δ)) h

/-- Gauge-field equations of motion: `(1 ± ad_X) j^ω_± = ±(∂_± X ∓ 2 v_±)`. -/
theorem fderiv_masterAlgebraicLagrangian_eq_zero_iff {trBilin : TrB}
    [IsInvariantTrace I G trBilin] (Efn : ℝ → ℝ) (X dXp dXm vp vm jwp jwm : gAlg) :
    fderiv ℝ (fun p : gAlg × gAlg ↦
        masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2) (jwp, jwm) = 0 ↔
      opPlus X jwp = dXp - (2 : ℝ) • vp ∧ opMinus X jwm = -(dXm + (2 : ℝ) • vm) := by
  rw [(hasFDerivAt_masterAlgebraicLagrangian_gauge Efn X dXp dXm vp vm jwp jwm).fderiv,
    smul_eq_zero_iff_right (by norm_num), pair_flip_add_eq_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eq_of_sub_eq_zero (by rw [← h2]; abel),
      eq_of_sub_eq_zero (by rw [← h1]; abel)⟩,
    fun ⟨hp, hm⟩ ↦ ⟨by rw [hm]; abel, by rw [hp]; abel⟩⟩

/-- Unique solution of the gauge-field EOM when `1 ± ad_X` are invertible. -/
theorem masterAlgebraicLagrangian_eom_unique_sol {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (X dXp dXm vp vm jwp jwm : gAlg)
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    fderiv ℝ (fun p : gAlg × gAlg ↦
        masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2) (jwp, jwm) = 0 ↔
      jwp = (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (dXp - (2 : ℝ) • vp) ∧
      jwm = -((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) (dXm + (2 : ℝ) • vm)) := by
  rw [fderiv_masterAlgebraicLagrangian_eq_zero_iff]
  exact and_congr
    ⟨fun h ↦ by rw [← h]; exact (DFunLike.congr_fun hp.unit.inv_mul jwp).symm,
      fun h ↦ by rw [h]; exact DFunLike.congr_fun hp.unit.mul_inv _⟩
    ⟨fun h ↦ by
        have h1 : (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) (opMinus X jwm) = jwm :=
          DFunLike.congr_fun hm.unit.inv_mul jwm
        rw [h, map_neg] at h1; exact h1.symm,
      fun h ↦ by rw [h, map_neg]; exact congrArg Neg.neg (DFunLike.congr_fun hm.unit.mul_inv _)⟩

omit [LieGroup I ∞ G] in
private lemma isUnit_of_trBilin_pos {trBilin : TrB}
    (hpos : ∀ Y : gAlg, Y ≠ 0 → 0 < trBilin Y Y) (T : gAlg →L[ℝ] gAlg)
    (hT : ∀ Y : gAlg, trBilin Y (T Y) = trBilin Y Y) : IsUnit T := by
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun Y hY ↦ by
    by_contra hne; have h0 := congrArg (trBilin Y) hY
    rw [hT Y, map_zero] at h0; exact (hpos Y hne).ne' h0
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Positive-definiteness of `trBilin` guarantees `1 + ad_X` is a unit. -/
theorem isUnit_opPlus_of_posDef {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (hpos : ∀ Y : gAlg, Y ≠ 0 → 0 < trBilin Y Y) (X : gAlg) : IsUnit (opPlus X) :=
  isUnit_of_trBilin_pos hpos (opPlus X) fun Y ↦ by
    rw [opPlus_apply, map_add, trBilin_lie_self_right, add_zero]
/-- Positive-definiteness of `trBilin` guarantees `1 - ad_X` is a unit. -/
theorem isUnit_opMinus_of_posDef {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (hpos : ∀ Y : gAlg, Y ≠ 0 → 0 < trBilin Y Y) (X : gAlg) : IsUnit (opMinus X) :=
  isUnit_of_trBilin_pos hpos (opMinus X) fun Y ↦ by
    rw [opMinus_apply, map_sub, trBilin_lie_self_right, sub_zero]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The non-Abelian T-dual AFSM Lagrangian `L̃`. -/
def tdualAFSMLagrangian (trBilin : TrB) (Efn : ℝ → ℝ) (opMinusInv : gAlg →L[ℝ] gAlg)
    (dXp dXm vp vm : gAlg) : ℝ :=
  (1 / 2 : ℝ) * trBilin (dXp - (2 : ℝ) • vp) (opMinusInv (dXm + (2 : ℝ) • vm)) +
    trBilin vp vm + Efn (afsmNu trBilin vp vm)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `tdualAFSMLagrangian`. -/
theorem tdualAFSMLagrangian_def (trBilin : TrB) (Efn : ℝ → ℝ) (opMinusInv : gAlg →L[ℝ] gAlg)
    (dXp dXm vp vm : gAlg) :
    tdualAFSMLagrangian trBilin Efn opMinusInv dXp dXm vp vm =
      (1 / 2 : ℝ) * trBilin (dXp - (2 : ℝ) • vp) (opMinusInv (dXm + (2 : ℝ) • vm)) +
        trBilin vp vm + Efn (afsmNu trBilin vp vm) := by rw [tdualAFSMLagrangian]

/-- Substituting the gauge-field solution into `masterAlgebraicLagrangian` yields `L̃`. -/
theorem masterAlgebraicLagrangian_subst_eq_tdualAFSMLagrangian {trBilin : TrB}
    [IsInvariantTrace I G trBilin] (Efn : ℝ → ℝ) (opMinusInv : gAlg →L[ℝ] gAlg)
    (X dXp dXm vp vm jwp jwm : gAlg) (hp : opPlus X jwp = dXp - (2 : ℝ) • vp)
    (hinv : opMinus X (opMinusInv (dXm + (2 : ℝ) • vm)) = dXm + (2 : ℝ) • vm) :
    masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm jwp jwm =
      tdualAFSMLagrangian trBilin Efn opMinusInv dXp dXm vp vm := by
  rw [masterAlgebraicLagrangian_def, afsmLagrangian_def, tdualAFSMLagrangian_def]
  have h1 : trBilin ((1 / 2 : ℝ) • jwp) jwm + (1 / 2 : ℝ) * trBilin X ⁅jwp, jwm⁆ =
      (1 / 2 : ℝ) * trBilin (opPlus X jwp) jwm := by
    rw [opPlus_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      ← trBilin_lie_assoc]; ring
  have h2 : (1 / 2 : ℝ) * trBilin (opPlus X jwp) jwm + trBilin jwm vp -
      (1 / 2 : ℝ) * trBilin dXp jwm = 0 := by
    rw [hp, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, trBilin_symm jwm vp]; ring
  have hs : trBilin jwp (dXm + (2 : ℝ) • vm) =
      trBilin (dXp - (2 : ℝ) • vp) (opMinusInv (dXm + (2 : ℝ) • vm)) := by
    conv_lhs => rw [← hinv]; rw [← trBilin_opPlus_left, hp]
  rw [map_add, map_smul, smul_eq_mul, trBilin_symm jwp dXm] at hs; linarith

/-- On-shell gauge-field EOM elimination in `masterAlgebraicLagrangian` when `1 - ad_X` is a unit.
-/
theorem masterAlgebraicLagrangian_eomSol_eq_tdualAFSMLagrangian {trBilin : TrB}
    [IsInvariantTrace I G trBilin] (Efn : ℝ → ℝ) (X dXp dXm vp vm jwp jwm : gAlg)
    (hm : IsUnit (opMinus X))
    (heom : fderiv ℝ (fun p : gAlg × gAlg ↦
        masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2) (jwp, jwm) = 0) :
    masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm jwp jwm =
      tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXp dXm vp vm :=
  masterAlgebraicLagrangian_subst_eq_tdualAFSMLagrangian Efn _ X dXp dXm vp vm jwp jwm
    ((fderiv_masterAlgebraicLagrangian_eq_zero_iff Efn X dXp dXm vp vm jwp jwm).mp heom).1
    (DFunLike.congr_fun hm.unit.mul_inv _)

end GaugingMasterTDual

/-! ### 4. Non-Abelian Witnesses on `GL(2, ℝ)` and `SO(3)` -/

section GLTwoWitness

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "gl2" => GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ

/-- Linear identification of the Lie algebra of `GL(2, ℝ)` with `2 × 2` real matrices. -/
def glTwoToMatrix : gl2 ≃ₗ[ℝ] M2 := LinearEquiv.refl ℝ _
/-- Definitional formula for `glTwoToMatrix`. -/
theorem glTwoToMatrix_def : glTwoToMatrix = LinearEquiv.refl ℝ _ := by rw [glTwoToMatrix]
/-- Pointwise evaluation of `glTwoToMatrix`. -/
@[simp, grind =] theorem glTwoToMatrix_apply (X : gl2) :
    glTwoToMatrix X = (X : M2) := by rw [glTwoToMatrix_def]; rfl

/-- Bilinear `ℝ`-linear trace pairing `(X, Y) ↦ tr(X Y)` on the Lie algebra of `GL(2, ℝ)`. -/
def glTwoTraceLinear : gl2 →ₗ[ℝ] gl2 →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y ↦ Matrix.trace (glTwoToMatrix X * glTwoToMatrix Y)
      map_add' := fun _ _ ↦ by rw [map_add, mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]; rfl }
  map_add' X₁ X₂ := by
    ext Y; change Matrix.trace (glTwoToMatrix (X₁ + X₂) * glTwoToMatrix Y) =
      Matrix.trace (glTwoToMatrix X₁ * glTwoToMatrix Y) +
        Matrix.trace (glTwoToMatrix X₂ * glTwoToMatrix Y)
    rw [map_add, add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext Y; change Matrix.trace (glTwoToMatrix (c • X) * glTwoToMatrix Y) =
      c * Matrix.trace (glTwoToMatrix X * glTwoToMatrix Y)
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Invariant matrix trace pairing `(X, Y) ↦ tr(X Y)` on the Lie algebra of `GL(2, ℝ)`. -/
def glTwoTrace : gl2 →L[ℝ] gl2 →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap glTwoTraceLinear
/-- Definitional formula for `glTwoTrace`. -/
theorem glTwoTrace_def :
    glTwoTrace = LinearMap.toContinuousBilinearMap glTwoTraceLinear := by rw [glTwoTrace]
/-- Pointwise evaluation of `glTwoTrace`. -/
@[simp, grind =] theorem glTwoTrace_apply (X Y : gl2) :
    glTwoTrace X Y = Matrix.trace (glTwoToMatrix X * glTwoToMatrix Y) := by
  rw [glTwoTrace_def, LinearMap.toContinuousBilinearMap_apply]; rfl

/-- `glTwoTrace` is a symmetric, adjoint-invariant, nondegenerate trace on `𝔤𝔩(2, ℝ)`. -/
instance isInvariantTrace_glTwoTrace : IsInvariantTrace 𝓘(ℝ, M2) GL2 glTwoTrace where
  symm _ _ := by simp only [glTwoTrace_apply]; exact Matrix.trace_mul_comm _ _
  adjoint_invariant g X Y := by
    let _ := FiniteDimensional.completeSpace ℝ M2
    let _ : LieGroup 𝓘(ℝ, M2) (minSmoothness ℝ 3) GL2 :=
      LieGroup.minSmoothness_of_isRCLikeNormedField
    have hadj (Z : gl2) : glTwoToMatrix (TauCeti.Lie.adjointContinuousLinearMap
        (I := 𝓘(ℝ, M2)) g Z) = (↑g : M2) * glTwoToMatrix Z * ((g⁻¹ : GL2) : M2) := by
      have h := (TauCeti.Lie.tangentAd_apply (I := 𝓘(ℝ, M2)) (G := GL2) g Z).symm.trans
        (TauCeti.Lie.tangentAd_units (R := M2) g Z)
      rw [glTwoToMatrix_apply, glTwoToMatrix_apply]; exact h
    have hgi : ((g⁻¹ : GL2) : M2) * (↑g : M2) = 1 := Units.inv_mul g
    rw [glTwoTrace_apply, glTwoTrace_apply, hadj X, hadj Y]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ((g⁻¹ : GL2) : M2), hgi, Matrix.one_mul]
    rw [Matrix.trace_mul_comm (↑g : M2)]
    simp only [Matrix.mul_assoc, hgi, Matrix.mul_one]
  nondegenerate := by
    have hL : ∀ X, (∀ Y, glTwoTrace.toBilinForm X Y = 0) → X = 0 := fun X hX ↦
      glTwoToMatrix.injective (by
        rw [map_zero]; ext i j; have hij := hX (glTwoToMatrix.symm (Matrix.single j i (1 : ℝ)))
        simp only [ContinuousLinearMap.toBilinForm_apply, glTwoTrace_apply,
          LinearEquiv.apply_symm_apply] at hij
        rw [Matrix.trace, Fin.sum_univ_two] at hij
        simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
          Matrix.of_apply] at hij
        fin_cases i <;> fin_cases j <;> simp_all)
    exact ⟨hL, fun Y hY ↦ hL Y fun X ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, glTwoTrace_apply, Matrix.trace_mul_comm,
        ← glTwoTrace_apply, ← ContinuousLinearMap.toBilinForm_apply]; exact hY X⟩

private lemma alt_lcPlus_lcMinus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] F) :
    A ![lcPlusVec, lcMinusVec] = -(2 : ℝ) • A ![(1, 0), (0, 1)] := by
  let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have hu0 (a b c : ℝ × ℝ) : A ![a + b, c] = A ![a, c] + A ![b, c] := by
    have hup (x) : Function.update ![a, c] 0 x = ![x, c] := funext fun i ↦ by fin_cases i <;> rfl
    rw [← hup (a + b), A.map_update_add, hup a, hup b]
  have hu1 (a b c : ℝ × ℝ) : A ![a, b - c] = A ![a, b] - A ![a, c] := by
    have hup (x) : Function.update ![a, b] 1 x = ![a, x] := funext fun i ↦ by fin_cases i <;> rfl
    rw [← hup (b - c), A.map_update_sub, hup b, hup c]
  have hz (v : ℝ × ℝ) : A ![v, v] = 0 :=
    A.map_eq_zero_of_eq (i := 0) (j := 1) ![v, v] rfl (by decide)
  have hsw : A ![e₂, e₁] = -A ![e₁, e₂] := by
    have h := A.toAlternatingMap.map_swap ![e₁, e₂] (by decide : (0 : Fin 2) ≠ 1)
    rwa [show ![e₁, e₂] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![e₂, e₁] from
      funext fun i ↦ by fin_cases i <;> rfl] at h
  rw [show lcPlusVec = e₁ + e₂ by ext <;> norm_num [e₁, e₂],
    show lcMinusVec = e₁ - e₂ by ext <;> norm_num [e₁, e₂], hu0, hu1, hu1, hz, hz, hsw]
  rw [zero_sub, sub_zero, ← neg_add, ← two_smul ℝ, neg_smul]

/-- Non-abelian AFSM gauging and Lagrange multiplier witness on `GL(2, ℝ)`:
non-commuting generators, non-constant `g`, non-flat `j^ω`, and non-vanishing `L_Λ`. -/
theorem exists_nonabelian_glTwo_afsm_witness :
    ∃ (X Y : gl2) (g : ℝ × ℝ → GL2) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, M2) ∞ g)
      (ω₀ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) gl2 1) (Λ : ℝ × ℝ → gl2),
      ⁅X, Y⁆ ≠ 0 ∧ g (0, 0) ≠ g (1, 0) ∧
      (GroupLieAlgebra.maurerCartanCurvature 𝓘(ℝ, M2) GL2
        (gaugedCurrent g hg ω₀)).1 (0, 0) ![lcPlusVec, lcMinusVec] ≠ 0 ∧
      multiplierLagrangian glTwoTrace Λ ω₀ (0, 0) ≠ 0 := by
  obtain ⟨X, Y, hXY⟩ := GroupLieAlgebra.glTwo_groupLieAlgebra_bracket_ne_zero
  obtain ⟨g, hg, ω₀, hgne, _, hF0, _⟩ :=
    GroupLieAlgebra.exists_nonabelian_gaugeCouple_curvature_witness
  let Fω := (GroupLieAlgebra.maurerCartanCurvature 𝓘(ℝ, M2) GL2 ω₀).1 (0, 0)
  have hF0_lc : Fω ![lcPlusVec, lcMinusVec] ≠ 0 :=
    (alt_lcPlus_lcMinus Fω).symm ▸ smul_ne_zero (by norm_num) hF0
  have hFj_lc : (GroupLieAlgebra.maurerCartanCurvature 𝓘(ℝ, M2) GL2
      (gaugedCurrent g hg ω₀)).1 (0, 0) ![lcPlusVec, lcMinusVec] ≠ 0 := by
    rw [gaugedCurrent_def, GroupLieAlgebra.maurerCartanCurvature_gaugeCouple,
      GroupLieAlgebra.adjointMapForm_apply]
    intro hz
    have hz' := congrArg (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, M2)) (g (0, 0))) hz
    rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
      mul_inv_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply,
      map_zero] at hz'
    exact hF0_lc hz'
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, glTwoTrace Λ₀ (Fω ![lcPlusVec, lcMinusVec]) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF0_lc (trBilin_eq_zero_of_forall_left (trBilin := glTwoTrace) hall)
  exact ⟨X, Y, g, hg, ω₀, fun _ ↦ Λ₀, hXY, hgne, hFj_lc, by
    rw [multiplierLagrangian_def]; exact mul_ne_zero (by norm_num) hΛ₀⟩

end GLTwoWitness

section SOThreeWitness

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "so3" => GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- Existence of a symmetric, positive-definite, adjoint-invariant trace on `𝔰𝔬(3)`. -/
theorem exists_isInvariantTrace_posDef_soThree :
    ∃ (trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ),
      IsInvariantTrace (𝓡 3) SO3 trBilin ∧ ∀ Y : so3, Y ≠ 0 → 0 < trBilin Y Y := by
  obtain ⟨b, hsymm, hpos, hAd⟩ :=
    TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant
      (I := 𝓡 3) (G := SO3)
  exact ⟨b, ⟨hsymm, hAd, ⟨fun a ha ↦ by by_contra h; exact (hpos a h).ne' (ha a),
    fun a ha ↦ by by_contra h; exact (hpos a h).ne' (ha a)⟩⟩, hpos⟩

private def rotZMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]
private def rotXMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

private lemma rotZMat_mem (θ : ℝ) : rotZMat θ ∈ SO3 := by
  have h := Real.sin_sq_add_cos_sq θ
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith),
    by rw [Matrix.det_fin_three]; simp [rotZMat]; linarith⟩

private lemma rotXMat_mem (θ : ℝ) : rotXMat θ ∈ SO3 := by
  have h := Real.sin_sq_add_cos_sq θ
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith),
    by rw [Matrix.det_fin_three]; simp [rotXMat]; linarith⟩

/-- The Lie algebra `GroupLieAlgebra (𝓡 3) SO(3)` is non-abelian. -/
theorem soThree_groupLieAlgebra_bracket_ne_zero : ∃ X Y : so3, ⁅X, Y⁆ ≠ 0 := by
  by_contra hcomm; push Not at hcomm
  let _ : LieGroup (𝓡 3) (minSmoothness ℝ 3) SO3 := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hexp_comm (X Y : so3) : mulInvariantExp (I := 𝓡 3) X * mulInvariantExp (I := 𝓡 3) Y =
      mulInvariantExp (I := 𝓡 3) Y * mulInvariantExp (I := 𝓡 3) X := by
    have h1 := TauCeti.Lie.tangentAd_mulInvariantExp_smul_apply_eq_self_of_lie_eq_zero
      (I := 𝓡 3) (G := SO3) (hcomm X Y) 1
    rw [one_smul] at h1
    have hconj := TauCeti.Lie.conj_mulInvariantExp (I := 𝓡 3)
      (mulInvariantExp (I := 𝓡 3) (G := SO3) X) Y
    rw [h1] at hconj; exact eq_mul_of_mul_inv_eq hconj
  let gZ : ℝ → SO3 := fun θ ↦ ⟨rotZMat θ, rotZMat_mem θ⟩
  let gX : ℝ → SO3 := fun θ ↦ ⟨rotXMat θ, rotXMat_mem θ⟩
  have hcont {f : ℝ → SO3} (hf : ∀ i j : Fin 3, Continuous fun θ ↦ (f θ).1 i j) :
      Continuous f :=
    continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j)
  have hgZ_c : Continuous gZ := hcont fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [gZ, rotZMat] <;>
      simp only [Fin.reduceFinMk, Matrix.of_apply, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      first | exact continuous_const | fun_prop
  have hgX_c : Continuous gX := hcont fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [gX, rotXMat] <;>
      simp only [Fin.reduceFinMk, Matrix.of_apply, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      first | exact continuous_const | fun_prop
  have hgZ0 : gZ 0 = 1 :=
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [gZ, rotZMat])
  have hgX0 : gX 0 = 1 :=
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [gX, rotXMat])
  have hev := eventually_mulInvariantExp_log (I := 𝓡 3) (G := SO3)
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp
    (((hgZ0 ▸ hgZ_c.continuousAt.tendsto).eventually hev).and
      ((hgX0 ▸ hgX_c.continuousAt.tendsto).eventually hev))
  let θ := min (δ / 2) 1
  have hθ : 0 < θ := lt_min (half_pos hδ) one_pos
  obtain ⟨hZ, hX⟩ := hBall (show dist θ 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have hcomm_θ : gZ θ * gX θ = gX θ * gZ θ := by rw [← hZ, ← hX]; exact hexp_comm _ _
  have h02 : Real.sin θ * Real.sin θ = 0 := by
    simpa [gZ, gX, rotZMat, rotXMat, Matrix.mul_apply, Fin.sum_univ_three] using
      congrArg (fun M : SO3 ↦ M.1 0 2) hcomm_θ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    ((min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]))
  nlinarith

/-- Non-abelian T-dual AFSM witness on the compact Lie group `SO(3)`:
produces a positive-definite invariant trace, non-commuting elements `[X, Y] ≠ 0`, invertible
`1 ± ad_X`, and explicit elimination of `(j^ω_+, j^ω_-)` into `tdualAFSMLagrangian`. -/
theorem exists_nonabelian_soThree_tdual_witness :
    ∃ (trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ) (_ : IsInvariantTrace (𝓡 3) SO3 trBilin)
      (X Y : so3) (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)),
      ⁅X, Y⁆ ≠ 0 ∧ ∀ (Efn : ℝ → ℝ) (dXp dXm vp vm : so3),
        let jwp := (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (dXp - (2 : ℝ) • vp)
        let jwm := -((↑hm.unit⁻¹ : so3 →L[ℝ] so3) (dXm + (2 : ℝ) • vm))
        fderiv ℝ (fun p : so3 × so3 ↦
          masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2) (jwp, jwm) = 0 ∧
        masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm jwp jwm =
          tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : so3 →L[ℝ] so3) dXp dXm vp vm := by
  obtain ⟨trBilin, htr, hpos⟩ := exists_isInvariantTrace_posDef_soThree
  obtain ⟨X, Y, hXY⟩ := soThree_groupLieAlgebra_bracket_ne_zero
  let _ : IsInvariantTrace (𝓡 3) SO3 trBilin := htr
  have hp := isUnit_opPlus_of_posDef hpos X; have hm := isUnit_opMinus_of_posDef hpos X
  refine ⟨trBilin, htr, X, Y, hp, hm, hXY, fun Efn dXp dXm vp vm ↦ ?_⟩
  have heom : fderiv ℝ (fun p : so3 × so3 ↦
      masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2)
      ((↑hp.unit⁻¹ : so3 →L[ℝ] so3) (dXp - (2 : ℝ) • vp),
        -((↑hm.unit⁻¹ : so3 →L[ℝ] so3) (dXm + (2 : ℝ) • vm))) = 0 :=
    (masterAlgebraicLagrangian_eom_unique_sol Efn X dXp dXm vp vm _ _ hp hm).mpr ⟨rfl, rfl⟩
  exact ⟨heom, masterAlgebraicLagrangian_eomSol_eq_tdualAFSMLagrangian
    Efn X dXp dXm vp vm _ _ hm heom⟩

end SOThreeWitness

end Papers.arxiv_2407_11636

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14827.Hyperreduction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Averaged Residual Jacobians and HDM/EQP Regularity Assumptions

Formalization of Appendix B lines 1–118 (`appendix_B.tex`) of Wen & Zahr (`arXiv:2405.14827v1`):
segment-averaged residual Jacobians `hdmJacobianAvg` and `eqpJacobianAvg`, the HDM regularity and
Lipschitz assumptions `(AH1)-(AH11)`, the EQP regularity assumptions `(AR1)-(AR11)`, boundedness
conditions on the parameter-derivatives `∂_μ r` and `∂_μ r̃_Φ`, the positive part of the unit-weight
transfer remark (`(AR1)-(AR9)` from `(AH1)-(AH9)`), ROM adjoint invertibility, and Implicit Function
Theorem differentiability of the primal solution maps `uStar` and `yTildeStar`.

## Main declarations

- **Jacobian averages**: `Papers.arxiv_2405_14827.hdmJacobianAvg`, `eqpJacobianAvg`,
  `hdmJacobianAvg_self`, `eqpJacobianAvg_self`.
- **Regularity structures**: `HdmCoreRegularity`, `HdmRegularity`, `EqpCoreRegularityAt`,
  `EqpRegularityAt`, `EqpRegularity`, `HdmParamDerivBounded`, `EqpParamDerivBounded`.
- **Unit-weight transfer & adjoint invertibility**: `eqp_regularity_one_to_nine_of_hdm`,
  `eqpParamDerivBounded_allOnes_of_hdm`, `romAdjoint_isInvertible_of_eqpRegularity`.
- **Primal solution differentiability (IFT)**: `differentiableOn_uStar_of_hdm`,
  `HdmRegularity.differentiableOn_uStar`, `differentiableOn_yTildeStar_of_eqp`,
  `EqpRegularityAt.differentiableOn_yTildeStar`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Finset Set
open ContinuousLinearMap (fst snd)
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Private calculus and definitional bridge helpers -/

private lemma romAugLag_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAugLag P Phi y μ θ τ = augLag P (matToCLM Phi y) μ θ τ := by rw [romAugLag_def]

private lemma isInvertible_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    (A.adjoint).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := A.inverse.adjoint) ?_ ?_
  · rw [← ContinuousLinearMap.adjoint_comp, hA.inverse_comp_self]
    exact ContinuousLinearMap.adjoint_id
  · rw [← ContinuousLinearMap.adjoint_comp, hA.self_comp_inverse]
    exact ContinuousLinearMap.adjoint_id

private lemma contDiffOn_prod_partial {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E × F → G} {U : Set E} {D : Set F} (hU : IsOpen U) (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ 1 Φ (U ×ˢ D)) {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ D) :
    DifferentiableAt ℝ (fun v ↦ Φ (v, y)) x ∧ DifferentiableAt ℝ (fun ν ↦ Φ (x, ν)) y ∧
      HasFDerivAt Φ
        ((fderiv ℝ (fun v ↦ Φ (v, y)) x).comp (fst ℝ E F) +
          (fderiv ℝ (fun ν ↦ Φ (x, ν)) y).comp (snd ℝ E F)) (x, y) := by
  have hAt : ContDiffAt ℝ 1 Φ (x, y) :=
    (hΦ (x, y) ⟨hx, hy⟩).contDiffAt ((hU.prod hD).mem_nhds ⟨hx, hy⟩)
  have hDiff : DifferentiableAt ℝ Φ (x, y) := hAt.differentiableAt one_ne_zero
  set DF := fderiv ℝ Φ (x, y)
  have hDF : HasFDerivAt Φ DF (x, y) := hDiff.hasFDerivAt
  have hxF : HasFDerivAt (fun v ↦ Φ (v, y)) (DF.comp ((ContinuousLinearMap.id ℝ E).prod 0)) x :=
    hDF.comp (f := fun v ↦ (v, y)) x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hyF : HasFDerivAt (fun ν ↦ Φ (x, ν)) (DF.comp ((0 : F →L[ℝ] E).prod (.id ℝ F))) y :=
    hDF.comp (f := fun ν ↦ (x, ν)) y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  refine ⟨hxF.differentiableAt, hyF.differentiableAt, hDF.congr_fderiv ?_⟩
  rw [hxF.fderiv, hyF.fderiv]
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hdec : h = ((h.1, (0 : F)) + ((0 : E), h.2)) := by ext <;> simp
  conv_lhs => rw [hdec, map_add]
  simp

private lemma contDiffOn_comp_matToCLM {Nu n Nμ : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Phi : Matrix (Fin Nu) (Fin n) ℝ)
    {F : E(Nu) → E(Nμ) → G} {Ucal : Set E(Nu)} {Ycal : Set E(n)} {Dcal : Set E(Nμ)}
    (hsub : matToCLM Phi '' Ycal ⊆ Ucal)
    (hF : ContDiffOn ℝ 1 (fun p : E(Nu) × E(Nμ) ↦ F p.1 p.2) (Ucal ×ˢ Dcal)) :
    ContDiffOn ℝ 1 (fun p : E(n) × E(Nμ) ↦ F (matToCLM Phi p.1) p.2) (Ycal ×ˢ Dcal) := by
  let L : E(n) × E(Nμ) →L[ℝ] E(Nu) × E(Nμ) :=
    (matToCLM Phi).prodMap (ContinuousLinearMap.id ℝ E(Nμ))
  have hg : ContDiffOn ℝ 1 L (Ycal ×ˢ Dcal) := L.contDiff.contDiffOn
  have hcomp : ContDiffOn ℝ 1 ((fun p : E(Nu) × E(Nμ) ↦ F p.1 p.2) ∘ L) (Ycal ×ˢ Dcal) :=
    hF.comp hg fun p hp ↦ ⟨hsub ⟨p.1, hp.1, rfl⟩, hp.2⟩
  simpa [L, Function.comp_def] using hcomp

/-! ### Averaged Jacobians and regularity assumptions `(AH1)-(AH11)`, `(AR1)-(AR11)` -/

/-- Segment-averaged HDM residual Jacobian `D(u₁, u₂, μ) = ∫₀¹ ∂_u r(u₂ + t(u₁ - u₂), μ) dt`. -/
def hdmJacobianAvg (P : ParametricHDM) (u₁ u₂ : E(P.Nu)) (μ : E(P.Nμ)) :
    E(P.Nu) →L[ℝ] E(P.Nu) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ residual P v μ) (u₂ + t • (u₁ - u₂))

/-- Definitional unfolding of `hdmJacobianAvg`. -/
lemma hdmJacobianAvg_def (P : ParametricHDM) (u₁ u₂ : E(P.Nu)) (μ : E(P.Nμ)) :
    hdmJacobianAvg P u₁ u₂ μ =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ residual P v μ) (u₂ + t • (u₁ - u₂)) := by rfl

/-- On the diagonal `u₁ = u₂ = u`, `hdmJacobianAvg P u u μ` equals the residual Jacobian
`∂_u r(u, μ)`. -/
@[simp] theorem hdmJacobianAvg_self (P : ParametricHDM) (u : E(P.Nu)) (μ : E(P.Nμ)) :
    hdmJacobianAvg P u u μ = fderiv ℝ (fun v ↦ residual P v μ) u := by
  simp [hdmJacobianAvg_def P]

/-- Segment-averaged EQP residual Jacobian
`D̃_Φ(y₁, y₂, μ; ρ) = ∫₀¹ ∂_y r̃_Φ(y₂ + t(y₁ - y₂), μ; ρ) dt`. -/
def eqpJacobianAvg (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y₁ y₂ : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) : E(n) →L[ℝ] E(n) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) (y₂ + t • (y₁ - y₂))

/-- Definitional unfolding of `eqpJacobianAvg`. -/
lemma eqpJacobianAvg_def (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y₁ y₂ : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpJacobianAvg P Phi y₁ y₂ μ ρ =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) (y₂ + t • (y₁ - y₂)) := by rfl

/-- On the diagonal `y₁ = y₂ = y`, `eqpJacobianAvg P Phi y y μ ρ` equals the EQP residual
Jacobian `∂_y r̃_Φ(y, μ; ρ)`. -/
@[simp] theorem eqpJacobianAvg_self (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpJacobianAvg P Phi y y μ ρ = fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y := by
  simp [eqpJacobianAvg_def P]

/-- Regularity and Lipschitz hypotheses `(AH1)-(AH9)` for the HDM on `Ucal × P.Dcal`. -/
structure HdmCoreRegularity (P : ParametricHDM) (Ucal : Set E(P.Nu)) (θ : E(P.Nc))
    (τ : ℝ) : Prop where
  /-- `(AH1)`: `r` is `C¹` on `Ucal × P.Dcal`. -/
  r_contDiff : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal)
  /-- `(AH2)`: `ℓ(·, ·; θ, τ)` is `C¹` on `Ucal × P.Dcal`. -/
  l_contDiff : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ augLag P p.1 p.2 θ τ)
    (Ucal ×ˢ P.Dcal)
  /-- `(AH3)`: `ℓ(·, μ; θ, τ)` is uniformly Lipschitz in state on `Ucal` over `μ ∈ P.Dcal`. -/
  l_lip : ∃ Lℓ : NNReal, ∀ μ ∈ P.Dcal, LipschitzOnWith Lℓ (fun u ↦ augLag P u μ θ τ) Ucal
  /-- `(AH4)`: `c` is `C¹` on `Ucal × P.Dcal`. -/
  c_contDiff : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ sideConstraint P p.1 p.2)
    (Ucal ×ˢ P.Dcal)
  /-- `(AH5)`: `c` and its partial derivatives `∂_u c`, `∂_μ c` are bounded on `Ucal × P.Dcal`. -/
  c_bounded : ∃ ζ1 ζ2 ζ3 : ℝ, 0 ≤ ζ1 ∧ 0 ≤ ζ2 ∧ 0 ≤ ζ3 ∧ ∀ u ∈ Ucal, ∀ μ ∈ P.Dcal,
    ‖sideConstraint P u μ‖ ≤ ζ1 ∧ ‖fderiv ℝ (fun v ↦ sideConstraint P v μ) u‖ ≤ ζ2 ∧
      ‖fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ‖ ≤ ζ3
  /-- `(AH6)`: `∂_u r` is uniformly Lipschitz in state on `Ucal` over `μ ∈ P.Dcal`. -/
  r_du_lip : ∃ Lru : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Lru (fun u ↦ fderiv ℝ (fun v ↦ residual P v μ) u) Ucal
  /-- `(AH7)`: `∂_u ℓ` is uniformly Lipschitz in state on `Ucal` over `μ ∈ P.Dcal`. -/
  l_du_lip : ∃ Llu : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Llu (fun u ↦ fderiv ℝ (fun v ↦ augLag P v μ θ τ) u) Ucal
  /-- `(AH8)`: `∂_μ r` is uniformly Lipschitz in state on `Ucal` over `μ ∈ P.Dcal`. -/
  r_dmu_lip : ∃ Lrmu : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Lrmu (fun u ↦ fderiv ℝ (fun ν ↦ residual P u ν) μ) Ucal
  /-- `(AH9)`: `∂_μ ℓ` is uniformly Lipschitz in state on `Ucal` over `μ ∈ P.Dcal`. -/
  l_dmu_lip : ∃ Llmu : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Llmu (fun u ↦ fderiv ℝ (fun ν ↦ augLag P u ν θ τ) μ) Ucal

/-- Complete HDM regularity hypotheses `(AH1)-(AH11)` on `Ucal × P.Dcal`. -/
structure HdmRegularity (P : ParametricHDM) (Ucal : Set E(P.Nu)) (θ : E(P.Nc))
    (τ : ℝ) (uStar : E(P.Nμ) → E(P.Nu)) : Prop extends HdmCoreRegularity P Ucal θ τ where
  /-- `(AH10)`: `hdmJacobianAvg` is invertible with uniformly bounded inverse on
  `Ucal × Ucal × P.Dcal`. -/
  D_inv_bounded : ∃ MD : ℝ, 0 ≤ MD ∧ ∀ u₁ ∈ Ucal, ∀ u₂ ∈ Ucal, ∀ μ ∈ P.Dcal,
    (hdmJacobianAvg P u₁ u₂ μ).IsInvertible ∧ ‖(hdmJacobianAvg P u₁ u₂ μ).inverse‖ ≤ MD
  /-- `(AH11)`: unique primal solution map `uStar` with bounded solution set on `P.Dcal`. -/
  unique_sol_bounded : IsUniquePrimalSol P uStar ∧ Bornology.IsBounded (uStar '' P.Dcal)

/-- Regularity and Lipschitz hypotheses `(AR1)-(AR9)` for the EQP model at fixed weight vector `ρ`
on `Ycal × P.Dcal`. -/
structure EqpCoreRegularityAt (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (ρ : E(P.Ne)) (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ) : Prop where
  /-- `(AR1)`: `r̃_Φ(·, ·; ρ)` is `C¹` on `Ycal × P.Dcal`. -/
  r_contDiff : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ)
    (Ycal ×ˢ P.Dcal)
  /-- `(AR2)`: `ℓ̃_Φ(·, ·; ρ, θ, τ)` is `C¹` on `Ycal × P.Dcal`. -/
  l_contDiff : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 ρ θ τ)
    (Ycal ×ˢ P.Dcal)
  /-- `(AR3)`: `ℓ̃_Φ(·, μ; ρ, θ, τ)` is uniformly Lipschitz in reduced state on `Ycal`. -/
  l_lip : ∃ Lℓ : NNReal, ∀ μ ∈ P.Dcal, LipschitzOnWith Lℓ (fun y ↦ eqpAugLag P Phi y μ ρ θ τ) Ycal
  /-- `(AR4)`: `c̃_Φ(·, ·; ρ)` is `C¹` on `Ycal × P.Dcal`. -/
  c_contDiff : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpSideConstraint P Phi p.1 p.2 ρ)
    (Ycal ×ˢ P.Dcal)
  /-- `(AR5)`: `c̃_Φ(·, ·; ρ)` and its partial derivatives are bounded on `Ycal × P.Dcal`. -/
  c_bounded : ∃ ζ1 ζ2 ζ3 : ℝ, 0 ≤ ζ1 ∧ 0 ≤ ζ2 ∧ 0 ≤ ζ3 ∧ ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal,
    ‖eqpSideConstraint P Phi y μ ρ‖ ≤ ζ1 ∧
      ‖fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) y‖ ≤ ζ2 ∧
      ‖fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ‖ ≤ ζ3
  /-- `(AR6)`: `∂_y r̃_Φ(·, ·; ρ)` is uniformly Lipschitz in reduced state on `Ycal`. -/
  r_dy_lip : ∃ Lry : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Lry (fun y ↦ fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y) Ycal
  /-- `(AR7)`: `∂_y ℓ̃_Φ(·, ·; ρ, θ, τ)` is uniformly Lipschitz in reduced state on `Ycal`. -/
  l_dy_lip : ∃ Lly : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Lly (fun y ↦ fderiv ℝ (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y) Ycal
  /-- `(AR8)`: `∂_μ r̃_Φ(·, ·; ρ)` is uniformly Lipschitz in reduced state on `Ycal`. -/
  r_dmu_lip : ∃ Lrmu : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Lrmu (fun y ↦ fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) Ycal
  /-- `(AR9)`: `∂_μ ℓ̃_Φ(·, ·; ρ, θ, τ)` is uniformly Lipschitz in reduced state on `Ycal`. -/
  l_dmu_lip : ∃ Llmu : NNReal, ∀ μ ∈ P.Dcal,
    LipschitzOnWith Llmu (fun y ↦ fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ) Ycal

/-- Complete EQP regularity hypotheses `(AR1)-(AR11)` at fixed weight vector `ρ` on
`Ycal × P.Dcal`. -/
structure EqpRegularityAt (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (ρ : E(P.Ne)) (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ)
    (yTildeStar : E(P.Nμ) → E(n)) : Prop extends EqpCoreRegularityAt P Phi ρ Ycal θ τ where
  /-- `(AR10)`: `eqpJacobianAvg` is invertible with uniformly bounded inverse on
  `Ycal × Ycal × P.Dcal`. -/
  D_inv_bounded : ∃ MD : ℝ, 0 ≤ MD ∧ ∀ y₁ ∈ Ycal, ∀ y₂ ∈ Ycal, ∀ μ ∈ P.Dcal,
    (eqpJacobianAvg P Phi y₁ y₂ μ ρ).IsInvertible ∧
      ‖(eqpJacobianAvg P Phi y₁ y₂ μ ρ).inverse‖ ≤ MD
  /-- `(AR11)`: unique EQP primal solution map `yTildeStar` with bounded solution set. -/
  unique_sol_bounded :
    IsUniqueEqpPrimalSol P Phi ρ yTildeStar ∧ Bornology.IsBounded (yTildeStar '' P.Dcal)

/-- Complete EQP regularity hypotheses `(AR1)-(AR11)` quantified over all admissible weights
`ρ ∈ Rcal`. -/
def EqpRegularity (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (Rcal : Set E(P.Ne)) (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ)
    (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)) : Prop :=
  ∀ ρ ∈ Rcal, EqpRegularityAt P Phi ρ Ycal θ τ (yTildeStar ρ)

/-- Definitional unfolding of `EqpRegularity`. -/
lemma eqpRegularity_def (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Rcal : Set E(P.Ne)) (Ycal : Set E(n))
    (θ : E(P.Nc)) (τ : ℝ) (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)) :
    EqpRegularity P Phi Rcal Ycal θ τ yTildeStar =
      ∀ ρ ∈ Rcal, EqpRegularityAt P Phi ρ Ycal θ τ (yTildeStar ρ) := by rfl

/-- Definitional characterization of `EqpRegularity`. -/
@[grind =] theorem eqpRegularity_iff (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Rcal : Set E(P.Ne)) (Ycal : Set E(n))
    (θ : E(P.Nc)) (τ : ℝ) (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)) :
    EqpRegularity P Phi Rcal Ycal θ τ yTildeStar ↔
      ∀ ρ ∈ Rcal, EqpRegularityAt P Phi ρ Ycal θ τ (yTildeStar ρ) := Iff.rfl

/-- Repaired boundedness hypothesis on the HDM residual parameter derivative `∂_μ r` over
`Ucal × P.Dcal`, required for Theorem 1 part 2 (`the_qoi_grad_errbnd_repaired`). -/
def HdmParamDerivBounded (P : ParametricHDM) (Ucal : Set E(P.Nu)) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ucal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ residual P u ν) μ‖ ≤ M

/-- Definitional unfolding of `HdmParamDerivBounded`. -/
lemma hdmParamDerivBounded_def (P : ParametricHDM) (Ucal : Set E(P.Nu)) :
    HdmParamDerivBounded P Ucal =
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ u ∈ Ucal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ residual P u ν) μ‖ ≤ M := by rfl

/-- Definitional characterization of `HdmParamDerivBounded`. -/
@[grind =] theorem hdmParamDerivBounded_iff (P : ParametricHDM) (Ucal : Set E(P.Nu)) :
    HdmParamDerivBounded P Ucal ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ucal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ residual P u ν) μ‖ ≤ M :=
  Iff.rfl

/-- Repaired boundedness hypothesis on the EQP residual parameter derivative `∂_μ r̃_Φ` over
`Ycal × P.Dcal` at weights `ρ`. -/
def EqpParamDerivBounded (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (Ycal : Set E(n)) (ρ : E(P.Ne)) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ‖ ≤ M

/-- Definitional unfolding of `EqpParamDerivBounded`. -/
lemma eqpParamDerivBounded_def (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Ycal : Set E(n)) (ρ : E(P.Ne)) :
    EqpParamDerivBounded P Phi Ycal ρ =
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ‖ ≤ M := by rfl

/-- Definitional characterization of `EqpParamDerivBounded`. -/
@[grind =] theorem eqpParamDerivBounded_iff (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Ycal : Set E(n)) (ρ : E(P.Ne)) :
    EqpParamDerivBounded P Phi Ycal ρ ↔
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ‖ ≤ M := Iff.rfl

private lemma eqp_allOnes_r_contDiff (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)}
    (hsub : matToCLM Phi '' Ycal ⊆ Ucal)
    (hrc : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal)) :
    ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 (allOnesWeights P.Ne))
      (Ycal ×ˢ P.Dcal) := by
  have h1 := contDiffOn_comp_matToCLM Phi hsub hrc
  rw [show (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 (allOnesWeights P.Ne)) =
      fun p ↦ matToCLM Phiᵀ (residual P (matToCLM Phi p.1) p.2) from
    funext fun p ↦ by rw [eqpResidual_allOnes, romResidual_def]]
  exact (matToCLM Phiᵀ).contDiff.comp_contDiffOn h1

private lemma eqp_allOnes_fderiv_y_r (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)}
    (hUcal : IsOpen Ucal) (hDcal : IsOpen P.Dcal) (hsub : matToCLM Phi '' Ycal ⊆ Ucal)
    (hrc : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    {μ : E(P.Nμ)} (hμ : μ ∈ P.Dcal) {y : E(n)} (hy : y ∈ Ycal) :
    fderiv ℝ (fun w ↦ eqpResidual P Phi w μ (allOnesWeights P.Ne)) y =
      (matToCLM Phiᵀ).comp ((fderiv ℝ (fun v ↦ residual P v μ)
        (matToCLM Phi y)).comp (matToCLM Phi)) := by
  have hd := (contDiffOn_prod_partial hUcal hDcal hrc (hsub ⟨y, hy, rfl⟩) hμ).1
  have hcomp := (matToCLM Phiᵀ).hasFDerivAt.comp y
    (hd.hasFDerivAt.comp y (matToCLM Phi).hasFDerivAt)
  rw [show (fun w ↦ eqpResidual P Phi w μ (allOnesWeights P.Ne)) =
      fun w ↦ matToCLM Phiᵀ (residual P (matToCLM Phi w) μ) from
    funext fun w ↦ by rw [eqpResidual_allOnes, romResidual_def]]
  exact hcomp.fderiv

private lemma eqp_allOnes_fderiv_mu_r (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)}
    (hUcal : IsOpen Ucal) (hDcal : IsOpen P.Dcal) (hsub : matToCLM Phi '' Ycal ⊆ Ucal)
    (hrc : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    {μ : E(P.Nμ)} (hμ : μ ∈ P.Dcal) {y : E(n)} (hy : y ∈ Ycal) :
    fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν (allOnesWeights P.Ne)) μ =
      (matToCLM Phiᵀ).comp (fderiv ℝ (fun ν ↦ residual P (matToCLM Phi y) ν) μ) := by
  have hd := (contDiffOn_prod_partial hUcal hDcal hrc (hsub ⟨y, hy, rfl⟩) hμ).2.1
  have hcomp := (matToCLM Phiᵀ).hasFDerivAt.comp μ hd.hasFDerivAt
  rw [show (fun ν ↦ eqpResidual P Phi y ν (allOnesWeights P.Ne)) =
      fun ν ↦ matToCLM Phiᵀ (residual P (matToCLM Phi y) ν) from
    funext fun ν ↦ by rw [eqpResidual_allOnes, romResidual_def]]
  exact hcomp.fderiv

private lemma eqp_allOnes_fderiv_y_scalar {Nu n Nμ : ℕ} (Phi : Matrix (Fin Nu) (Fin n) ℝ)
    {Ucal : Set E(Nu)} {Dcal : Set E(Nμ)} {Ycal : Set E(n)} {F : E(Nu) → E(Nμ) → ℝ}
    (hUcal : IsOpen Ucal) (hDcal : IsOpen Dcal) (hsub : matToCLM Phi '' Ycal ⊆ Ucal)
    (hF : ContDiffOn ℝ 1 (fun p : E(Nu) × E(Nμ) ↦ F p.1 p.2) (Ucal ×ˢ Dcal))
    {μ : E(Nμ)} (hμ : μ ∈ Dcal) {y : E(n)} (hy : y ∈ Ycal) :
    fderiv ℝ (fun w ↦ F (matToCLM Phi w) μ) y =
      (fderiv ℝ (fun v ↦ F v μ) (matToCLM Phi y)).comp (matToCLM Phi) := by
  have hd := (contDiffOn_prod_partial hUcal hDcal hF (hsub ⟨y, hy, rfl⟩) hμ).1
  exact (hd.hasFDerivAt.comp y (matToCLM Phi).hasFDerivAt).fderiv

/-- **Remark (Appendix B)**: at unit weights `ρ = allOnesWeights P.Ne`, properties `(AR1)-(AR9)`
follow directly from `(AH1)-(AH9)` whenever `matToCLM Phi '' Ycal ⊆ Ucal` on open domains
`Ucal` and `P.Dcal`. -/
theorem eqp_regularity_one_to_nine_of_hdm (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)}
    {θ : E(P.Nc)} {τ : ℝ} (hUcal : IsOpen Ucal) (hDcal : IsOpen P.Dcal)
    (hsub : matToCLM Phi '' Ycal ⊆ Ucal) (hAH : HdmCoreRegularity P Ucal θ τ) :
    EqpCoreRegularityAt P Phi (allOnesWeights P.Ne) Ycal θ τ := by
  have hmem : ∀ y ∈ Ycal, matToCLM Phi y ∈ Ucal := fun y hy ↦ hsub ⟨y, hy, rfl⟩
  have hΦ_lip : ∀ y₁ y₂ : E(n), ‖matToCLM Phi y₁ - matToCLM Phi y₂‖ ≤ ‖matToCLM Phi‖ * ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ by rw [← map_sub]; exact (matToCLM Phi).le_opNorm _
  have hl_cd : ContDiffOn ℝ 1
      (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 (allOnesWeights P.Ne) θ τ)
      (Ycal ×ˢ P.Dcal) := by
    rw [show (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 (allOnesWeights P.Ne) θ τ) =
        fun p ↦ augLag P (matToCLM Phi p.1) p.2 θ τ from
      funext fun p ↦ by rw [eqpAugLag_allOnes, romAugLag_eq]]
    exact contDiffOn_comp_matToCLM Phi (F := fun u ν ↦ augLag P u ν θ τ) hsub hAH.l_contDiff
  have hc_cd : ContDiffOn ℝ 1
      (fun p : E(n) × E(P.Nμ) ↦ eqpSideConstraint P Phi p.1 p.2 (allOnesWeights P.Ne))
      (Ycal ×ˢ P.Dcal) := by
    rw [show (fun p : E(n) × E(P.Nμ) ↦ eqpSideConstraint P Phi p.1 p.2 (allOnesWeights P.Ne)) =
        fun p ↦ sideConstraint P (matToCLM Phi p.1) p.2 from
      funext fun p ↦ by rw [eqpSideConstraint_allOnes, romSideConstraint_def]]
    exact contDiffOn_comp_matToCLM Phi (F := fun u ν ↦ sideConstraint P u ν) hsub hAH.c_contDiff
  refine {
    r_contDiff := eqp_allOnes_r_contDiff P Phi hsub hAH.r_contDiff
    l_contDiff := hl_cd
    l_lip := ?_
    c_contDiff := hc_cd
    c_bounded := ?_
    r_dy_lip := ?_
    l_dy_lip := ?_
    r_dmu_lip := ?_
    l_dmu_lip := ?_ }
  · obtain ⟨Lℓ, hLℓ⟩ := hAH.l_lip
    refine ⟨Lℓ * ‖matToCLM Phi‖₊, fun μ hμ ↦
      lipschitzOnWith_iff_norm_sub_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    simp only [eqpAugLag_allOnes, romAugLag_eq]
    have h1 := (hLℓ μ hμ).norm_sub_le (hmem y₁ hy₁) (hmem y₂ hy₂)
    exact (h1.trans (mul_le_mul_of_nonneg_left (hΦ_lip y₁ y₂) Lℓ.coe_nonneg)).trans_eq
      (by simp [NNReal.coe_mul, coe_nnNorm, mul_assoc])
  · obtain ⟨ζ1, ζ2, ζ3, h1, h2, h3, hcb⟩ := hAH.c_bounded
    refine ⟨ζ1, ζ2 * ‖matToCLM Phi‖, ζ3, h1, mul_nonneg h2 (norm_nonneg _), h3, fun y hy μ hμ ↦ ?_⟩
    obtain ⟨hb1, hb2, hb3⟩ := hcb (matToCLM Phi y) (hmem y hy) μ hμ
    have hce : (fun ν ↦ eqpSideConstraint P Phi y ν (allOnesWeights P.Ne)) =
        fun ν ↦ sideConstraint P (matToCLM Phi y) ν :=
      funext fun ν ↦ by rw [eqpSideConstraint_allOnes, romSideConstraint_def]
    have hcy : (fun w ↦ eqpSideConstraint P Phi w μ (allOnesWeights P.Ne)) =
        fun w ↦ sideConstraint P (matToCLM Phi w) μ :=
      funext fun w ↦ by rw [eqpSideConstraint_allOnes, romSideConstraint_def]
    refine ⟨by simpa only [eqpSideConstraint_allOnes, romSideConstraint_def] using hb1, ?_,
      by simpa only [hce] using hb3⟩
    rw [hcy, show fderiv ℝ (fun w ↦ sideConstraint P (matToCLM Phi w) μ) y =
        (fderiv ℝ (fun v ↦ sideConstraint P v μ) (matToCLM Phi y)).comp (matToCLM Phi) from
      ((contDiffOn_prod_partial hUcal hDcal hAH.c_contDiff (hmem y hy) hμ).1.hasFDerivAt.comp
        y (matToCLM Phi).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
  · obtain ⟨Lru, hLru⟩ := hAH.r_du_lip
    refine ⟨‖matToCLM Phiᵀ‖₊ * Lru * ‖matToCLM Phi‖₊ * ‖matToCLM Phi‖₊, fun μ hμ ↦
      lipschitzOnWith_iff_norm_sub_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [eqp_allOnes_fderiv_y_r P Phi hUcal hDcal hsub hAH.r_contDiff hμ hy₁,
      eqp_allOnes_fderiv_y_r P Phi hUcal hDcal hsub hAH.r_contDiff hμ hy₂,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    have hL := ((hLru μ hμ).norm_sub_le (hmem y₁ hy₁) (hmem y₂ hy₂)).trans
      (mul_le_mul_of_nonneg_left (hΦ_lip y₁ y₂) Lru.coe_nonneg)
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _))).trans_eq ?_
    simp [NNReal.coe_mul, coe_nnNorm]; ring
  · obtain ⟨Llu, hLlu⟩ := hAH.l_du_lip
    refine ⟨Llu * ‖matToCLM Phi‖₊ * ‖matToCLM Phi‖₊, fun μ hμ ↦
      lipschitzOnWith_iff_norm_sub_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hfun : (fun w ↦ eqpAugLag P Phi w μ (allOnesWeights P.Ne) θ τ) =
        fun w ↦ augLag P (matToCLM Phi w) μ θ τ :=
      funext fun w ↦ by rw [eqpAugLag_allOnes, romAugLag_eq]
    rw [hfun, eqp_allOnes_fderiv_y_scalar Phi (F := fun u ν ↦ augLag P u ν θ τ)
        hUcal hDcal hsub hAH.l_contDiff hμ hy₁,
      eqp_allOnes_fderiv_y_scalar Phi (F := fun u ν ↦ augLag P u ν θ τ)
        hUcal hDcal hsub hAH.l_contDiff hμ hy₂,
      ← ContinuousLinearMap.sub_comp]
    have hL := ((hLlu μ hμ).norm_sub_le (hmem y₁ hy₁) (hmem y₂ hy₂)).trans
      (mul_le_mul_of_nonneg_left (hΦ_lip y₁ y₂) Llu.coe_nonneg)
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))).trans_eq ?_
    simp [NNReal.coe_mul, coe_nnNorm]; ring
  · obtain ⟨Lrmu, hLrmu⟩ := hAH.r_dmu_lip
    refine ⟨‖matToCLM Phiᵀ‖₊ * Lrmu * ‖matToCLM Phi‖₊, fun μ hμ ↦
      lipschitzOnWith_iff_norm_sub_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [eqp_allOnes_fderiv_mu_r P Phi hUcal hDcal hsub hAH.r_contDiff hμ hy₁,
      eqp_allOnes_fderiv_mu_r P Phi hUcal hDcal hsub hAH.r_contDiff hμ hy₂,
      ← ContinuousLinearMap.comp_sub]
    have hL := ((hLrmu μ hμ).norm_sub_le (hmem y₁ hy₁) (hmem y₂ hy₂)).trans
      (mul_le_mul_of_nonneg_left (hΦ_lip y₁ y₂) Lrmu.coe_nonneg)
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hL (norm_nonneg _))).trans_eq ?_
    simp [NNReal.coe_mul, coe_nnNorm]; ring
  · obtain ⟨Llmu, hLlmu⟩ := hAH.l_dmu_lip
    refine ⟨Llmu * ‖matToCLM Phi‖₊, fun μ hμ ↦
      lipschitzOnWith_iff_norm_sub_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hfun : ∀ y, (fun ν ↦ eqpAugLag P Phi y ν (allOnesWeights P.Ne) θ τ) =
        fun ν ↦ augLag P (matToCLM Phi y) ν θ τ := fun y ↦
      funext fun ν ↦ by rw [eqpAugLag_allOnes, romAugLag_eq]
    rw [hfun y₁, hfun y₂]
    have hL := ((hLlmu μ hμ).norm_sub_le (hmem y₁ hy₁) (hmem y₂ hy₂)).trans
      (mul_le_mul_of_nonneg_left (hΦ_lip y₁ y₂) Llmu.coe_nonneg)
    exact hL.trans_eq (by simp [NNReal.coe_mul, coe_nnNorm, mul_assoc])

/-- At unit weights `ρ = allOnesWeights P.Ne`, boundedness of `∂_μ r` transfers to `∂_μ r̃_Φ`
whenever `matToCLM Phi '' Ycal ⊆ Ucal` and `∂_μ r` exists at `matToCLM Phi y` (e.g. from
`(AH1)` on open `Ucal, P.Dcal`). -/
theorem eqpParamDerivBounded_allOnes_of_hdm (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)}
    (hUcal : IsOpen Ucal) (hDcal : IsOpen P.Dcal) (hsub : matToCLM Phi '' Ycal ⊆ Ucal)
    (hr_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    (hB : HdmParamDerivBounded P Ucal) :
    EqpParamDerivBounded P Phi Ycal (allOnesWeights P.Ne) := by
  obtain ⟨M, hM, hb⟩ := hB
  refine ⟨‖matToCLM Phiᵀ‖ * M, mul_nonneg (norm_nonneg _) hM, fun y hy μ hμ ↦ ?_⟩
  rw [eqp_allOnes_fderiv_mu_r P Phi hUcal hDcal hsub hr_cd hμ hy]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (hb _ (hsub ⟨y, hy, rfl⟩) μ hμ) (norm_nonneg _))

/-- Under `EqpRegularity` with `allOnesWeights P.Ne ∈ Rcal`, the ROM adjoint operator
`(∂_y r̂_Φ(y, μ))ᵀ` is invertible at every `(y, μ) ∈ Ycal × P.Dcal`. -/
theorem romAdjoint_isInvertible_of_eqpRegularity (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) {Rcal : Set E(P.Ne)} {Ycal : Set E(n)}
    {θ : E(P.Nc)} {τ : ℝ} {yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)}
    (hAR : EqpRegularity P Phi Rcal Ycal θ τ yTildeStar)
    (hones : allOnesWeights P.Ne ∈ Rcal) {y : E(n)} (hy : y ∈ Ycal)
    {μ : E(P.Nμ)} (hμ : μ ∈ P.Dcal) :
    ((fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint).IsInvertible := by
  obtain ⟨_, _, hD⟩ := (hAR (allOnesWeights P.Ne) hones).D_inv_bounded
  have hinv := (hD y hy y hy μ hμ).1
  rw [eqpJacobianAvg_self, show (fun w ↦ eqpResidual P Phi w μ (allOnesWeights P.Ne)) =
    fun w ↦ romResidual P Phi w μ from funext fun w ↦ eqpResidual_allOnes P Phi w μ] at hinv
  exact isInvertible_adjoint hinv

/-! ### Implicit Function Theorem differentiability of primal solution maps -/

private lemma differentiableOn_implicit_sol {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {R : E₂ → E₁ → E₂} {U : Set E₂} {D : Set E₁} {uStar : E₁ → E₂}
    (hU : IsOpen U) (hD : IsOpen D)
    (hR : ContDiffOn ℝ 1 (fun p : E₂ × E₁ ↦ R p.1 p.2) (U ×ˢ D))
    (hu_mem : ∀ μ ∈ D, uStar μ ∈ U)
    (hu_sol : ∀ μ ∈ D, R (uStar μ) μ = 0 ∧ ∀ u, R u μ = 0 → u = uStar μ)
    (hinv : ∀ μ ∈ D, (fderiv ℝ (fun u ↦ R u μ) (uStar μ)).IsInvertible) :
    DifferentiableOn ℝ uStar D := by
  intro μ hμ
  have hpart := contDiffOn_prod_partial hU hD hR (hu_mem μ hμ) hμ
  let swapL : E₁ × E₂ →L[ℝ] E₂ × E₁ := (snd ℝ E₁ E₂).prod (fst ℝ E₁ E₂)
  have hR_at : ContDiffAt ℝ 1 (fun p : E₂ × E₁ ↦ R p.1 p.2) (uStar μ, μ) :=
    (hR (uStar μ, μ) ⟨hu_mem μ hμ, hμ⟩).contDiffAt ((hU.prod hD).mem_nhds ⟨hu_mem μ hμ, hμ⟩)
  have hg_at : ContDiffAt ℝ 1 (fun p : E₁ × E₂ ↦ R p.2 p.1) (μ, uStar μ) :=
    hR_at.comp (μ, uStar μ) swapL.contDiff.contDiffAt
  have hg_fderiv : HasFDerivAt (fun p : E₁ × E₂ ↦ R p.2 p.1)
      (((fderiv ℝ (fun v ↦ R v μ) (uStar μ)).comp (fst ℝ E₂ E₁) +
        (fderiv ℝ (fun ν ↦ R (uStar μ) ν) μ).comp (snd ℝ E₂ E₁)).comp swapL) (μ, uStar μ) := by
    simpa [swapL, Function.comp_def] using
      hpart.2.2.comp (μ, uStar μ) (swapL.hasFDerivAt (x := (μ, uStar μ)))
  have dfu : HasStrictFDerivAt (fun p : E₁ × E₂ ↦ R p.2 p.1)
      (((fderiv ℝ (fun v ↦ R v μ) (uStar μ)).comp (fst ℝ E₂ E₁) +
        (fderiv ℝ (fun ν ↦ R (uStar μ) ν) μ).comp (snd ℝ E₂ E₁)).comp swapL) (μ, uStar μ) :=
    hg_at.hasStrictFDerivAt hg_fderiv one_ne_zero
  have hinr : ((((fderiv ℝ (fun v ↦ R v μ) (uStar μ)).comp (fst ℝ E₂ E₁) +
      (fderiv ℝ (fun ν ↦ R (uStar μ) ν) μ).comp (snd ℝ E₂ E₁)).comp swapL) ∘L
        ContinuousLinearMap.inr ℝ E₁ E₂) = fderiv ℝ (fun v ↦ R v μ) (uStar μ) := by
    ext v; simp [swapL]
  have if₂u : ((((fderiv ℝ (fun v ↦ R v μ) (uStar μ)).comp (fst ℝ E₂ E₁) +
      (fderiv ℝ (fun ν ↦ R (uStar μ) ν) μ).comp (snd ℝ E₂ E₁)).comp swapL) ∘L
        ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible := by
    rw [hinr]; exact hinv μ hμ
  let ψ := dfu.implicitFunctionOfProdDomain if₂u
  have hev := dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
  have hD_nhd : ∀ᶠ ν in 𝓝 μ, ν ∈ D := hD.mem_nhds hμ
  have hzero : R (uStar μ) μ = 0 := (hu_sol μ hμ).1
  have heq : ψ =ᶠ[𝓝 μ] uStar := by
    filter_upwards [hev, hD_nhd] with ν hν hνD
    exact (hu_sol ν hνD).2 (ψ ν) (hν.trans hzero)
  have hdiff_ψ : DifferentiableAt ℝ ψ μ :=
    (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).differentiableAt
  exact (hdiff_ψ.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- Differentiability of the HDM primal solution map `uStar` on open `P.Dcal` derived via the
Implicit Function Theorem from `(AH1)`, `(AH10)` on the diagonal, `(AH11)`, and `uStar '' P.Dcal
⊆ Ucal`. -/
theorem differentiableOn_uStar_of_hdm (P : ParametricHDM) {Ucal : Set E(P.Nu)}
    {uStar : E(P.Nμ) → E(P.Nu)} (hUcal_open : IsOpen Ucal) (hDcal_open : IsOpen P.Dcal)
    (hr_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    (hD_diag : ∀ μ ∈ P.Dcal, (hdmJacobianAvg P (uStar μ) (uStar μ) μ).IsInvertible)
    (huStar_sol : IsUniquePrimalSol P uStar) (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal) :
    DifferentiableOn ℝ uStar P.Dcal :=
  differentiableOn_implicit_sol (R := fun u μ ↦ residual P u μ)
    hUcal_open hDcal_open hr_cd huStar_mem ((isUniquePrimalSol_iff P).mp huStar_sol) fun μ hμ ↦ by
      simpa [hdmJacobianAvg_self] using hD_diag μ hμ

/-- Differentiability of the HDM primal solution map `uStar` on open `P.Dcal` derived directly
from `HdmRegularity` via the Implicit Function Theorem. -/
theorem HdmRegularity.differentiableOn_uStar {P : ParametricHDM} {Ucal : Set E(P.Nu)}
    {θ : E(P.Nc)} {τ : ℝ} {uStar : E(P.Nμ) → E(P.Nu)}
    (hAH : HdmRegularity P Ucal θ τ uStar) (hUcal_open : IsOpen Ucal)
    (hDcal_open : IsOpen P.Dcal) (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal) :
    DifferentiableOn ℝ uStar P.Dcal :=
  let ⟨_, _, hD⟩ := hAH.D_inv_bounded
  differentiableOn_uStar_of_hdm P hUcal_open hDcal_open hAH.r_contDiff
    (fun μ hμ ↦ (hD _ (huStar_mem μ hμ) _ (huStar_mem μ hμ) μ hμ).1)
    hAH.unique_sol_bounded.1 huStar_mem

/-- Differentiability of the EQP primal solution map `yTildeStar` on open `P.Dcal` derived via
the Implicit Function Theorem from `(AR1)`, `(AR10)` on the diagonal, `(AR11)`, and
`yTildeStar '' P.Dcal ⊆ Ycal`. -/
theorem differentiableOn_yTildeStar_of_eqp (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) {Ycal : Set E(n)}
    {yTildeStar : E(P.Nμ) → E(n)} (hYcal_open : IsOpen Ycal) (hDcal_open : IsOpen P.Dcal)
    (hrT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ)
      (Ycal ×ˢ P.Dcal))
    (hDT_diag : ∀ μ ∈ P.Dcal,
      (eqpJacobianAvg P Phi (yTildeStar μ) (yTildeStar μ) μ ρ).IsInvertible)
    (hyTilde_sol : IsUniqueEqpPrimalSol P Phi ρ yTildeStar)
    (hyTilde_mem : ∀ μ ∈ P.Dcal, yTildeStar μ ∈ Ycal) :
    DifferentiableOn ℝ yTildeStar P.Dcal :=
  differentiableOn_implicit_sol (R := fun y μ ↦ eqpResidual P Phi y μ ρ)
    hYcal_open hDcal_open hrT_cd hyTilde_mem
    ((isUniqueEqpPrimalSol_iff P Phi ρ yTildeStar).mp hyTilde_sol) fun μ hμ ↦ by
      simpa [eqpJacobianAvg_self] using hDT_diag μ hμ

/-- Differentiability of the EQP primal solution map `yTildeStar` on open `P.Dcal` derived
directly from `EqpRegularityAt` via the Implicit Function Theorem. -/
theorem EqpRegularityAt.differentiableOn_yTildeStar {P : ParametricHDM} {n : ℕ}
    {Phi : Matrix (Fin P.Nu) (Fin n) ℝ} {ρ : E(P.Ne)} {Ycal : Set E(n)}
    {θ : E(P.Nc)} {τ : ℝ} {yTildeStar : E(P.Nμ) → E(n)}
    (hAR : EqpRegularityAt P Phi ρ Ycal θ τ yTildeStar) (hYcal_open : IsOpen Ycal)
    (hDcal_open : IsOpen P.Dcal) (hyTilde_mem : ∀ μ ∈ P.Dcal, yTildeStar μ ∈ Ycal) :
    DifferentiableOn ℝ yTildeStar P.Dcal :=
  let ⟨_, _, hDT⟩ := hAR.D_inv_bounded
  differentiableOn_yTildeStar_of_eqp P Phi ρ hYcal_open hDcal_open hAR.r_contDiff
    (fun μ hμ ↦ (hDT _ (hyTilde_mem μ hμ) _ (hyTilde_mem μ hμ) μ hμ).1)
    hAR.unique_sol_bounded.1 hyTilde_mem

end

end Papers.arxiv_2405_14827

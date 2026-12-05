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

public import Papers.arxiv_2405_14827.ErrorCorollaries
public import Papers.arxiv_2405_14827.InexactTrustRegion

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples Witnessing Compiled-Source Discrepancies in `arXiv:2405.14827v1`

Concrete counterexamples in `Papers.arxiv_2405_14827` witnessing the five compiled-source
discrepancies
in Wen & Zahr (`arXiv:2405.14827v1`): `counterexample_the_qoi_errbnd_unif_tau`,
`counterexample_the_qoi_grad_errbnd_unbounded_dmu`, `counterexample_cor_qoi_grad_errbnd_unit_lga`,
`counterexample_appendixB_remark_AR10`, and `counterexample_thm_globconv_pointwise_AR`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
namespace Papers.arxiv_2405_14827
noncomputable section
open Filter Finset Set
open ContinuousLinearMap (fst snd)
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Private definitional bridges (avoiding cross-file unfolding) -/

private lemma eqpResidual_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) : eqpResidual P Phi y μ ρ = ∑ e : Fin P.Ne,
      ρ e • matToCLM (romElemBasis P Phi e)ᵀ (P.re e (matToCLM (romElemBasis P Phi e) y)
        (matToCLM (romNeighborBasis P Phi e) y) μ) := rfl
private lemma eqpQoi_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) : eqpQoi P Phi y μ ρ =
      ∑ e : Fin P.Ne, ρ e * P.je e (matToCLM (romElemBasis P Phi e) y) μ := rfl
private lemma eqpSideConstraint_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpSideConstraint P Phi y μ ρ =
      ∑ e : Fin P.Ne, ρ e • P.ce e (matToCLM (romElemBasis P Phi e) y) μ := rfl
private lemma eqpAugLagLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) : eqpAugLagLagrangian P Phi y μ ρ θ =
      eqpQoi P Phi y μ ρ - ⟪θ, eqpSideConstraint P Phi y μ ρ⟫_ℝ := rfl
private lemma eqpAugLag_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) : eqpAugLag P Phi y μ ρ θ τ =
      eqpAugLagLagrangian P Phi y μ ρ θ + (τ / 2) * ‖eqpSideConstraint P Phi y μ ρ‖ ^ 2 := rfl
private lemma eqpReducedAugLag_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yStar : E(P.Nμ) → E(n)) (μ : E(P.Nμ))
    (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpReducedAugLag P Phi yStar μ ρ θ τ = eqpAugLag P Phi (yStar μ) μ ρ θ τ := rfl
private lemma eqpAdjointResidual_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) (τ : ℝ) : eqpAdjointResidual P Phi z y μ ρ θ τ =
      (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint z -
        gradient (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y := rfl
private lemma eqpAdjointLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) : eqpAdjointLagrangian P Phi z y μ ρ θ =
      (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint z -
        gradient (fun w ↦ eqpQoi P Phi w μ ρ) y +
        (fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) y).adjoint θ := rfl
private lemma eqpGradReconstruct_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) (τ : ℝ) : eqpGradReconstruct P Phi z y μ ρ θ τ =
      fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) := rfl
private lemma eqpGradReconstructLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) : eqpGradReconstructLagrangian P Phi z y μ ρ θ =
      fderiv ℝ (fun ν ↦ eqpQoi P Phi y ν ρ) μ -
        (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ) -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) := rfl
private lemma eqpSensResidual_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n))
    (μ : E(P.Nμ)) (ρ : E(P.Ne)) : eqpSensResidual P Phi w y μ ρ =
      (fderiv ℝ (fun v ↦ eqpResidual P Phi v μ ρ) y).comp w +
        fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ := rfl
private lemma isUniqueEqpPrimalSol_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) (yStar : E(P.Nμ) → E(n)) :
    IsUniqueEqpPrimalSol P Phi ρ yStar = ∀ μ ∈ P.Dcal,
      eqpResidual P Phi (yStar μ) μ ρ = 0 ∧ ∀ y, eqpResidual P Phi y μ ρ = 0 → y = yStar μ := rfl
private lemma romAugLagLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    romAugLagLagrangian P Phi y μ θ = augLagLagrangian P (matToCLM Phi y) μ θ := rfl
private lemma romAugLag_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAugLag P Phi y μ θ τ = augLag P (matToCLM Phi y) μ θ τ := rfl
private lemma romAdjointResidual_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAdjointResidual P Phi z y μ θ τ =
      (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint z -
        gradient (fun w ↦ romAugLag P Phi w μ θ τ) y := rfl
private lemma romAdjointLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    romAdjointLagrangian P Phi z y μ θ =
      (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint z -
        gradient (fun w ↦ romQoi P Phi w μ) y +
        (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) y).adjoint θ := rfl
private lemma romGradReconstruct_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romGradReconstruct P Phi z y μ θ τ =
      fderiv ℝ (fun ν ↦ romAugLag P Phi y ν θ τ) μ -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ) := rfl
private lemma romGradReconstructLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    romGradReconstructLagrangian P Phi z y μ θ =
      fderiv ℝ (fun ν ↦ romQoi P Phi y ν) μ -
        (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ romSideConstraint P Phi y ν) μ) -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ) := rfl
private lemma romSensResidual_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ)) :
    romSensResidual P Phi w y μ = (fderiv ℝ (fun v ↦ romResidual P Phi v μ) y).comp w +
      fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ := rfl
private lemma romElemBasis_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (e : Fin P.Ne) :
    romElemBasis P Phi e = (P.Pe e)ᵀ * Phi := rfl
private lemma adjointSolOfInvertible_eq (P : ParametricHDM) (u : E(P.Nu))
    (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : adjointSolOfInvertible P u μ θ τ =
      (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint.inverse
        (gradient (fun v ↦ augLag P v μ θ τ) u) := rfl
private lemma mem_eqpConstraintIntersection_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Xi : Set E(P.Nμ)) (yStar lamStar : E(P.Nμ) → E(n))
    (dyStar : E(P.Nμ) → (E(P.Nμ) →L[ℝ] E(n))) (θ : E(P.Nc)) (τ domainVol : ℝ)
    (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances) (ρ : E(P.Ne)) :
    (ρ ∈ eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ) =
      (ρ ∈ eqpDomainVolSet domainVol elemVol δ.δdv ∩ eqpPrimalResSet P Phi Xi yStar δ.δrp ∩
        eqpLagAdjResSet P Phi Xi yStar lamStar θ δ.δlra ∩
        eqpLagGradSet P Phi Xi yStar lamStar θ δ.δlga ∩
        eqpConstraintSet P Phi Xi yStar τ δ.δc ∩ eqpDcdmuSet P Phi Xi yStar τ δ.δdcμ ∩
        eqpDcdySet P Phi Xi yStar τ δ.δdcy ∩ eqpSensResSet P Phi Xi yStar dyStar δ.δrs ∩
        eqpLagQoiSet P Phi Xi yStar θ δ.δlq) := rfl
private lemma eqpFeasibleWeights_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Xi : Set E(P.Nμ)) (yStar lamStar : E(P.Nμ) → E(n))
    (dyStar : E(P.Nμ) → (E(P.Nμ) →L[ℝ] E(n))) (θ : E(P.Nc)) (τ domainVol : ℝ)
    (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances) :
    eqpFeasibleWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ =
      eqpNonnegSet P.Ne ∩
        eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ := rfl
private lemma isEqpOptimalWeights_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Xi : Set E(P.Nμ)) (yStar lamStar : E(P.Nμ) → E(n))
    (dyStar : E(P.Nμ) → (E(P.Nμ) →L[ℝ] E(n))) (θ : E(P.Nc)) (τ domainVol : ℝ)
    (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances) (ρStar : E(P.Ne)) :
    IsEqpOptimalWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ ρStar =
      (let S := eqpFeasibleWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ
      ρStar ∈ S ∧ IsMinOn (fun ρ ↦ ∑ e : Fin P.Ne, ρ e) S ρStar) := rfl

/-! ### Private Euclidean, calculus, invertibility, and regularity helpers -/

private lemma fin1_ext {x y : E(1)} (h : x 0 = y 0) : x = y := by ext i; fin_cases i; exact h
private lemma inner_fin1 (x y : E(1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
private lemma norm_fin1 (x : E(1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Real.sqrt_sq_eq_abs]
private lemma inner_fin2 (x y : E(2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_fin2 (x : E(2)) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma matToCLM_one (d : ℕ) :
    matToCLM (1 : Matrix (Fin d) (Fin d) ℝ) = ContinuousLinearMap.id ℝ E(d) := by
  ext x i; simp [matToCLM_apply, Matrix.one_apply]
private lemma isInvertible_smul_id (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E(d)).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (g := c⁻¹ • ContinuousLinearMap.id ℝ E(d)) (by ext x i; simp [hc]) (by ext x i; simp [hc])
private lemma inverse_smul_id (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E(d)).inverse = c⁻¹ • ContinuousLinearMap.id ℝ E(d) :=
  ContinuousLinearMap.inverse_eq (by ext x i; simp [hc]) (by ext x i; simp [hc])
private lemma norm_smul_id_le (d : ℕ) (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ E(d)‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le
private lemma isInvertible_not_zero (d : ℕ) (hd : 0 < d) :
    ¬ (0 : E(d) →L[ℝ] E(d)).IsInvertible := fun hinv ↦ by
  have h1 : (0 : ℝ) = 1 := by
    have := congrArg (fun x : E(d) ↦ x ⟨0, hd⟩)
      (hinv.inverse_apply_self (WithLp.toLp 2 (fun _ ↦ 1)))
    simp at this
  norm_num at h1
private def coordCLM {d : ℕ} (i : Fin d) : E(d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.toContinuousLinearMap
private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : E(d)) : coordCLM i x = x i := rfl
private lemma norm_coordCLM_le {d : ℕ} (i : Fin d) : ‖coordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [coordCLM_apply, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le x i
private lemma unique_smul_sub {d : ℕ} (a : ℝ) (ha : a ≠ 0) (b x : E(d)) :
    a • x + (-b) = 0 ↔ x = a⁻¹ • b := by
  rw [add_eq_zero_iff_eq_neg, neg_neg]
  exact ⟨fun h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ ha, one_smul],
    fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ ha, one_smul]⟩
private lemma hasDerivAt_const_mul_fn {f : ℝ → ℝ} {d x : ℝ} (c : ℝ) (hf : HasDerivAt f d x) :
    HasDerivAt (fun t ↦ c * f t) (c * d) x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.const_mul c).congr_fderiv ?_; ext; simp [mul_comm]
private lemma hasGradientAt_fin1_of_hasDerivAt {f : E(1) → ℝ} {g : ℝ → ℝ} {x : E(1)} {d : ℝ}
    (hfg : ∀ ν, f ν = g (ν 0)) (hd : HasDerivAt g d (x 0)) :
    HasGradientAt f (WithLp.toLp 2 (fun _ ↦ d)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show f = g ∘ coordCLM 0 from funext hfg]
  refine (hd.hasFDerivAt.comp x (coordCLM 0).hasFDerivAt).congr_fderiv ?_
  ext v; simp [coordCLM_apply, inner_fin1, mul_comm]
private lemma gradient_fin1_of_hasDerivAt {f : E(1) → ℝ} {g : ℝ → ℝ} {x : E(1)} {d : ℝ}
    (hfg : ∀ ν, f ν = g (ν 0)) (hd : HasDerivAt g d (x 0)) :
    gradient f x = WithLp.toLp 2 (fun _ ↦ d) := (hasGradientAt_fin1_of_hasDerivAt hfg hd).gradient
private lemma fderiv_clm_add_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (b : F) (x : E) :
    fderiv ℝ (fun v ↦ A v + b) x = A := (A.hasFDerivAt.add_const b).fderiv
private lemma fderiv_const_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : E) :
    fderiv ℝ (fun _ : E ↦ c) x = 0 := (hasFDerivAt_const c x).fderiv
private lemma lipschitzOnWith_const_zero {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (c : F) (S : Set E) : LipschitzOnWith 0 (fun _ : E ↦ c) S :=
  fun _ _ _ _ ↦ by simp
private lemma hasFDerivAt_quad {d : ℕ} (α β : ℝ) (w u : E(d)) :
    HasFDerivAt (fun v : E(d) ↦ α * ⟪w, v⟫_ℝ + β * ‖v‖ ^ 2)
      (α • innerSL ℝ w + (2 * β) • innerSL ℝ u) u := by
  have h1 : HasFDerivAt (fun v : E(d) ↦ α * ⟪w, v⟫_ℝ) (α • innerSL ℝ w) u := by
    simpa using (innerSL ℝ w).hasFDerivAt.const_mul α
  have h2 : HasFDerivAt (fun v : E(d) ↦ β * ‖v‖ ^ 2) ((2 * β) • innerSL ℝ u) u := by
    refine (((hasFDerivAt_id u).norm_sq).const_mul β).congr_fderiv ?_
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, id_eq]; ring
  exact h1.add h2
private lemma contDiffOn_quad {d Nμ : ℕ} (α β : ℝ) (w : E(d)) (S : Set (E(d) × E(Nμ))) :
    ContDiffOn ℝ 1 (fun p : E(d) × E(Nμ) ↦ α * ⟪w, p.1⟫_ℝ + β * ‖p.1‖ ^ 2) S := by
  have hfst : ContDiffOn ℝ 1 (fun p : E(d) × E(Nμ) ↦ p.1) S :=
    (fst ℝ E(d) E(Nμ)).contDiff.contDiffOn
  have h1 := (contDiffOn_const (c := α)).mul ((contDiffOn_const (c := w)).inner ℝ hfst)
  have h2 : ContDiffOn ℝ 1 (fun p : E(d) × E(Nμ) ↦ β * ‖p.1‖ ^ 2) S := by
    simpa only [real_inner_self_eq_norm_sq] using
      (contDiffOn_const (c := β)).mul (hfst.inner ℝ hfst)
  exact h1.add h2
private lemma lipschitzOnWith_quad_ball {d : ℕ} (α β : ℝ) (w : E(d)) :
    LipschitzOnWith (‖α‖₊ * ‖w‖₊ + 4 * ‖β‖₊)
      (fun u : E(d) ↦ α * ⟪w, u⟫_ℝ + β * ‖u‖ ^ 2) (Metric.ball 0 2) := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hu hv
  have h1 : |α * ⟪w, u - v⟫_ℝ| ≤ |α| * ‖w‖ * ‖u - v‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w _) (abs_nonneg α)).trans_eq (by ring)
  have h2 : |β * (‖u‖ ^ 2 - ‖v‖ ^ 2)| ≤ 4 * |β| * ‖u - v‖ := by
    rw [abs_mul, show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    calc |β| * (|‖u‖ - ‖v‖| * (‖u‖ + ‖v‖)) ≤ |β| * (‖u - v‖ * 4) := by
          gcongr
          · exact abs_norm_sub_norm_le u v
          · linarith
      _ = 4 * |β| * ‖u - v‖ := by ring
  rw [Real.norm_eq_abs, show (α * ⟪w, u⟫_ℝ + β * ‖u‖ ^ 2) - (α * ⟪w, v⟫_ℝ + β * ‖v‖ ^ 2) =
    α * ⟪w, u - v⟫_ℝ + β * (‖u‖ ^ 2 - ‖v‖ ^ 2) by rw [inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ?_
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
  linarith
private lemma lipschitzOnWith_fderiv_quad {d : ℕ} (α β : ℝ) (w : E(d)) (S : Set E(d)) (c : ℝ) :
    LipschitzOnWith (2 * ‖β‖₊)
      (fun u : E(d) ↦ fderiv ℝ (fun v : E(d) ↦ α * ⟪w, v⟫_ℝ + β * ‖v‖ ^ 2 + c) u) S := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun u _ v _ ↦ ?_
  rw [((hasFDerivAt_quad α β w u).add_const c).fderiv,
    ((hasFDerivAt_quad α β w v).add_const c).fderiv]
  have hsub : (α • innerSL ℝ w + (2 * β) • innerSL ℝ u) -
      (α • innerSL ℝ w + (2 * β) • innerSL ℝ v) = (2 * β) • innerSL ℝ (u - v) := by
    ext h; simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
      smul_eq_mul]; ring
  rw [hsub, norm_smul, Real.norm_eq_abs,
    show ‖innerSL ℝ (u - v)‖ = ‖u - v‖ from
      LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E(d)) (u - v)]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_two,
    le_refl]
private lemma coreProps_of_clm_quad {d Nμ Nc : ℕ} {D : Set E(Nμ)}
    (R : E(d) → E(Nμ) → E(d)) (L : E(d) → E(Nμ) → ℝ) (C : E(d) → E(Nμ) → E(Nc))
    (A : E(d) →L[ℝ] E(d)) (b : E(Nμ) → E(d)) (C₀ : E(d) →L[ℝ] E(Nc))
    (w : E(d)) (α β : ℝ) (γ : E(Nμ) → ℝ)
    (hb : ContDiffOn ℝ 1 b D) (hγ : ContDiffOn ℝ 1 γ D)
    (hr : ∀ x μ, R x μ = A x + b μ) (hc : ∀ x μ, C x μ = C₀ x)
    (hℓ : ∀ x μ, L x μ = α * ⟪w, x⟫_ℝ + β * ‖x‖ ^ 2 + γ μ) :
    ContDiffOn ℝ 1 (fun p : E(d) × E(Nμ) ↦ R p.1 p.2) (Metric.ball 0 2 ×ˢ D) ∧
    ContDiffOn ℝ 1 (fun p : E(d) × E(Nμ) ↦ L p.1 p.2) (Metric.ball 0 2 ×ˢ D) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ L x μ) (Metric.ball 0 2)) ∧
    ContDiffOn ℝ 1 (fun p : E(d) × E(Nμ) ↦ C p.1 p.2) (Metric.ball 0 2 ×ˢ D) ∧
    (∃ ζ₁ ζ₂ ζ₃ : ℝ, 0 ≤ ζ₁ ∧ 0 ≤ ζ₂ ∧ 0 ≤ ζ₃ ∧ ∀ x ∈ Metric.ball (0 : E(d)) 2, ∀ μ ∈ D,
      ‖C x μ‖ ≤ ζ₁ ∧ ‖fderiv ℝ (fun v ↦ C v μ) x‖ ≤ ζ₂ ∧
        ‖fderiv ℝ (fun ν ↦ C x ν) μ‖ ≤ ζ₃) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ fderiv ℝ (fun v ↦ R v μ) x)
      (Metric.ball 0 2)) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ fderiv ℝ (fun v ↦ L v μ) x)
      (Metric.ball 0 2)) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ fderiv ℝ (fun ν ↦ R x ν) μ)
      (Metric.ball 0 2)) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ fderiv ℝ (fun ν ↦ L x ν) μ)
      (Metric.ball 0 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun p : E(d) × E(Nμ) ↦ R p.1 p.2) = fun p ↦ A (fst ℝ E(d) E(Nμ) p) + b p.2 from
      funext fun p ↦ hr p.1 p.2]
    exact (A.comp (fst ℝ E(d) E(Nμ))).contDiff.contDiffOn.add
      (hb.comp (snd ℝ E(d) E(Nμ)).contDiff.contDiffOn fun _ hp ↦ hp.2)
  · rw [show (fun p : E(d) × E(Nμ) ↦ L p.1 p.2) =
        fun p ↦ (α * ⟪w, p.1⟫_ℝ + β * ‖p.1‖ ^ 2) + γ p.2 from funext fun p ↦ hℓ p.1 p.2]
    exact (contDiffOn_quad α β w _).add
      (hγ.comp (snd ℝ E(d) E(Nμ)).contDiff.contDiffOn fun _ hp ↦ hp.2)
  · refine ⟨‖α‖₊ * ‖w‖₊ + 4 * ‖β‖₊, fun μ _ ↦
      lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy ↦ ?_⟩
    rw [Real.norm_eq_abs, hℓ x μ, hℓ y μ, add_sub_add_right_eq_sub]
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      (lipschitzOnWith_quad_ball α β w).dist_le_mul x hx y hy
  · rw [show (fun p : E(d) × E(Nμ) ↦ C p.1 p.2) = fun p ↦ C₀ (fst ℝ E(d) E(Nμ) p) from
      funext fun p ↦ hc p.1 p.2]
    exact (C₀.comp (fst ℝ E(d) E(Nμ))).contDiff.contDiffOn
  · refine ⟨‖C₀‖ * 2, ‖C₀‖, 0, by positivity, norm_nonneg _, le_rfl, fun x hx μ _ ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact ⟨by
        rw [hc]
        exact (C₀.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)),
      by rw [show (fun v ↦ C v μ) = C₀ from funext fun v ↦ hc v μ, C₀.hasFDerivAt.fderiv],
      by rw [show (fun ν ↦ C x ν) = fun _ ↦ C₀ x from funext fun ν ↦ hc x ν,
        fderiv_const_zero, norm_zero]⟩
  · refine ⟨0, fun μ _ ↦ ?_⟩
    simp_rw [show ∀ x, fderiv ℝ (fun v ↦ R v μ) x = A from fun x ↦ by
      rw [show (fun v ↦ R v μ) = fun v ↦ A v + b μ from funext fun v ↦ hr v μ,
        fderiv_clm_add_const]]
    exact lipschitzOnWith_const_zero A _
  · refine ⟨2 * ‖β‖₊, fun μ _ ↦ ?_⟩
    simpa only [funext fun v ↦ hℓ v μ] using
      lipschitzOnWith_fderiv_quad α β w (Metric.ball 0 2) (γ μ)
  · refine ⟨0, fun μ _ ↦ ?_⟩
    simp_rw [show ∀ x, fderiv ℝ (fun ν ↦ R x ν) μ = fderiv ℝ b μ from fun x ↦ by
      rw [show (fun ν ↦ R x ν) = fun ν ↦ A x + b ν from funext fun ν ↦ hr x ν,
        fderiv_const_add]]
    exact lipschitzOnWith_const_zero _ _
  · refine ⟨0, fun μ _ ↦ ?_⟩
    simp_rw [show ∀ x, fderiv ℝ (fun ν ↦ L x ν) μ = fderiv ℝ γ μ from fun x ↦ by
      rw [show (fun ν ↦ L x ν) = fun ν ↦ (α * ⟪w, x⟫_ℝ + β * ‖x‖ ^ 2) + γ ν from
        funext fun ν ↦ hℓ x ν, fderiv_const_add]]
    exact lipschitzOnWith_const_zero _ _
private lemma hdmCore_of_clm_quad {P : ParametricHDM}
    (A : E(P.Nu) →L[ℝ] E(P.Nu)) (b : E(P.Nμ) → E(P.Nu)) (C₀ : E(P.Nu) →L[ℝ] E(P.Nc))
    (θ : E(P.Nc)) (τ : ℝ) (w : E(P.Nu)) (α β : ℝ) (γ : E(P.Nμ) → ℝ)
    (hb : ContDiffOn ℝ 1 b P.Dcal) (hγ : ContDiffOn ℝ 1 γ P.Dcal)
    (hr : ∀ u μ, residual P u μ = A u + b μ) (hc : ∀ u μ, sideConstraint P u μ = C₀ u)
    (hℓ : ∀ u μ, augLag P u μ θ τ = α * ⟪w, u⟫_ℝ + β * ‖u‖ ^ 2 + γ μ) :
    HdmCoreRegularity P (Metric.ball 0 2) θ τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := coreProps_of_clm_quad (residual P)
    (fun u μ ↦ augLag P u μ θ τ) (sideConstraint P) A b C₀ w α β γ hb hγ hr hc hℓ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
private lemma eqpCore_of_clm_quad {P : ParametricHDM} {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne))
    (A : E(n) →L[ℝ] E(n)) (b : E(P.Nμ) → E(n)) (C₀ : E(n) →L[ℝ] E(P.Nc))
    (θ : E(P.Nc)) (τ : ℝ) (w : E(n)) (α β : ℝ) (γ : E(P.Nμ) → ℝ)
    (hb : ContDiffOn ℝ 1 b P.Dcal) (hγ : ContDiffOn ℝ 1 γ P.Dcal)
    (hr : ∀ y μ, eqpResidual P Phi y μ ρ = A y + b μ)
    (hc : ∀ y μ, eqpSideConstraint P Phi y μ ρ = C₀ y)
    (hℓ : ∀ y μ, eqpAugLag P Phi y μ ρ θ τ = α * ⟪w, y⟫_ℝ + β * ‖y‖ ^ 2 + γ μ) :
    EqpCoreRegularityAt P Phi ρ (Metric.ball 0 2) θ τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := coreProps_of_clm_quad
    (fun y μ ↦ eqpResidual P Phi y μ ρ) (fun y μ ↦ eqpAugLag P Phi y μ ρ θ τ)
    (fun y μ ↦ eqpSideConstraint P Phi y μ ρ) A b C₀ w α β γ hb hγ hr hc hℓ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
private lemma hdmJacobianAvg_of_linear {P : ParametricHDM}
    (A : E(P.Nu) →L[ℝ] E(P.Nu)) (b : E(P.Nμ) → E(P.Nu))
    (hr : ∀ u μ, residual P u μ = A u + b μ) (u₁ u₂ : E(P.Nu)) (μ : E(P.Nμ)) :
    hdmJacobianAvg P u₁ u₂ μ = A := by
  rw [hdmJacobianAvg_def]; simp_rw [show ∀ v, fderiv ℝ (fun w ↦ residual P w μ) v = A from
    fun v ↦ by rw [show (fun w ↦ residual P w μ) = fun w ↦ A w + b μ from funext fun w ↦ hr w μ,
      fderiv_clm_add_const]]; simp
private lemma eqpJacobianAvg_of_linear {P : ParametricHDM} {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne))
    (A : E(n) →L[ℝ] E(n)) (b : E(P.Nμ) → E(n))
    (hr : ∀ y μ, eqpResidual P Phi y μ ρ = A y + b μ) (y₁ y₂ : E(n)) (μ : E(P.Nμ)) :
    eqpJacobianAvg P Phi y₁ y₂ μ ρ = A := by
  rw [eqpJacobianAvg_def]; simp_rw [show ∀ w, fderiv ℝ (fun v ↦ eqpResidual P Phi v μ ρ) w = A from
    fun w ↦ by rw [show (fun v ↦ eqpResidual P Phi v μ ρ) = fun v ↦ A v + b μ from
      funext fun v ↦ hr v μ, fderiv_clm_add_const]]; simp
private lemma D_inv_smul_id (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E(d)).IsInvertible ∧
      ‖(c • ContinuousLinearMap.id ℝ E(d)).inverse‖ ≤ |c⁻¹| :=
  ⟨isInvertible_smul_id d hc, by rw [inverse_smul_id d hc]; exact norm_smul_id_le d c⁻¹⟩
private lemma paramDeriv_const_zero {d Nμ : ℕ} (D : Set E(Nμ)) (S : Set E(d))
    (R : E(d) → E(Nμ) → E(d)) (hR : ∀ x, ∃ c, ∀ ν, R x ν = c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ μ ∈ D, ‖fderiv ℝ (fun ν ↦ R x ν) μ‖ ≤ M :=
  ⟨0, le_rfl, fun x _ μ _ ↦ by
    obtain ⟨c, hc⟩ := hR x
    rw [show (fun ν ↦ R x ν) = fun _ ↦ c from funext hc, fderiv_const_zero, norm_zero]⟩

/-! ### Counterexample 1: Non-uniformity in `τ` in `the:qoi_grad_errbnd` -/

/-- **Erratum 1 counterexample (`hyperreduction.tex:453`)**: disproves the claim in Theorem 1
part 1 (`the:qoi_grad_errbnd`) that constants `c₁, c₂ > 0` exist uniformly over `θ` and `τ > 0`.
With `Nu = Nμ = Nc = n = 1`, `Ne = 2`, `r_0(u) = u`, `r_1(u) = u - 1`, `c_0(u) = u`, `c_1 = 0`,
`j = 0`, and `ρ₀ = (1, 2)`, both `(AH1)-(AH11)` and `(AR1)-(AR11)` hold for all `θ, τ`, yet at
`μ = 0`, `θ = 0`, `τ = 72 * c₂ + 72`, the objective error is `(7/72) τ = 7 c₂ + 7 > c₂ / 2`. -/
theorem counterexample_the_qoi_errbnd_unif_tau :
    ∃ (P : ParametricHDM) (n : ℕ) (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
      (Ucal : Set E(P.Nu)) (Ycal : Set E(n)) (Rcal : Set E(P.Ne))
      (uStar : E(P.Nμ) → E(P.Nu)) (yHatStar : E(P.Nμ) → E(n))
      (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)),
      0 < P.Nu ∧ 0 < P.Nμ ∧ 0 < P.Nc ∧ 0 < P.Ne ∧ 0 < n ∧
      IsOpen Ucal ∧ Convex ℝ Ucal ∧ Bornology.IsBounded Ucal ∧
      IsOpen Ycal ∧ Convex ℝ Ycal ∧ Bornology.IsBounded Ycal ∧
      IsOpen P.Dcal ∧ Function.Injective (matToCLM Phi) ∧
      allOnesWeights P.Ne ∈ Rcal ∧
      (∀ θ τ, HdmRegularity P Ucal θ τ uStar ∧
        EqpRegularity P Phi Rcal Ycal θ τ yTildeStar) ∧
      HdmParamDerivBounded P Ucal ∧
      (∀ ρ ∈ Rcal, EqpParamDerivBounded P Phi Ycal ρ) ∧
      IsUniqueRomPrimalSol P Phi yHatStar ∧
      (∀ μ ∈ P.Dcal, uStar μ ∈ Ucal ∧ matToCLM Phi (yHatStar μ) ∈ Ucal ∧
        yHatStar μ ∈ Ycal ∧ ∀ ρ ∈ Rcal, yTildeStar ρ μ ∈ Ycal) ∧
      ¬ ∃ c₁ > 0, ∃ c₂ > 0, ∀ μ ∈ P.Dcal, ∀ ρ ∈ Rcal, ∀ θ : E(P.Nc), ∀ τ > 0,
        |reducedAugLag P uStar μ θ τ - eqpReducedAugLag P Phi (yTildeStar ρ) μ ρ θ τ| ≤
          c₁ * ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
            c₂ * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
            |romAugLag P Phi (yHatStar μ) μ θ τ - eqpAugLag P Phi (yHatStar μ) μ ρ θ τ| := by
  let oneVec : E(1) := WithLp.toLp 2 (fun _ ↦ 1)
  let halfVec : E(1) := (1 / 2 : ℝ) • oneVec
  let twoThirdVec : E(1) := (2 / 3 : ℝ) • oneVec
  let P : ParametricHDM := {
    Nu := 1, Nμ := 1, Nc := 1, Ne := 2, Nue := fun _ ↦ 1, Nue' := fun _ ↦ 1,
    Dcal := Metric.ball (0 : E(1)) 1, μl := fun _ ↦ -1 / 2, μu := fun _ ↦ 1 / 2,
    Pe := fun _ ↦ 1, Pe' := fun _ ↦ 1, re := fun e u _ _ ↦ if e = 0 then u else u - oneVec,
    je := fun _ _ _ ↦ 0, ce := fun e u _ ↦ if e = 0 then u else 0 }
  let Phi : Matrix (Fin P.Nu) (Fin 1) ℝ := 1
  let Ucal : Set E(P.Nu) := Metric.ball (0 : E(1)) 2
  let Ycal : Set E(1) := Metric.ball (0 : E(1)) 2
  let ρ₀ : E(P.Ne) := WithLp.toLp 2 ![1, 2]
  let Rcal : Set E(P.Ne) := {allOnesWeights 2, ρ₀}
  let uStar : E(P.Nμ) → E(P.Nu) := fun _ ↦ halfVec
  let yHatStar : E(P.Nμ) → E(1) := uStar
  let yTildeStar : E(P.Ne) → E(P.Nμ) → E(1) := fun ρ _ ↦ if ρ = ρ₀ then twoThirdVec else halfVec
  have hΦ : matToCLM Phi = ContinuousLinearMap.id ℝ E(1) := matToCLM_one 1
  have hres : ∀ u μ, residual P u μ =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ E(1)) u + (-oneVec) := fun u μ ↦ by
    rw [residual_def, Fin.sum_univ_two]
    simp [P, elemState_def, matToCLM_one, two_smul, sub_eq_add_neg]; abel
  have hside : ∀ u μ, sideConstraint P u μ = ContinuousLinearMap.id ℝ E(1) u := fun u μ ↦ by
    rw [sideConstraint_def, Fin.sum_univ_two]; simp [P, elemState_def, matToCLM_one]
  have hal : ∀ (θ : E(P.Nc)) (τ : ℝ) u μ, augLag P u μ θ τ =
      (-1) * ⟪θ, u⟫_ℝ + (τ / 2) * ‖u‖ ^ 2 + 0 := fun θ τ u μ ↦ by
    rw [augLag_def, augLagLagrangian_def, qoi_def, hside u μ]; simp [P]
  have heqp_res : ∀ ρ y μ, eqpResidual P Phi y μ ρ =
      ((ρ 0 + ρ 1) • ContinuousLinearMap.id ℝ E(1)) y + (-(ρ 1 • oneVec)) := fun ρ y μ ↦ by
    rw [eqpResidual_eq, Fin.sum_univ_two]
    simp [P, Phi, romElemBasis_eq, matToCLM_one, add_smul, sub_eq_add_neg]; abel
  have heqp_side : ∀ ρ y μ, eqpSideConstraint P Phi y μ ρ =
      (ρ 0 • ContinuousLinearMap.id ℝ E(1)) y := fun ρ y μ ↦ by
    rw [eqpSideConstraint_eq, Fin.sum_univ_two]; simp [P, Phi, romElemBasis_eq, matToCLM_one]
  have heqp_al : ∀ ρ (θ : E(P.Nc)) (τ : ℝ) y μ, eqpAugLag P Phi y μ ρ θ τ =
      (-ρ 0) * ⟪θ, y⟫_ℝ + ((ρ 0 ^ 2 * τ) / 2) * ‖y‖ ^ 2 + 0 := fun ρ θ τ y μ ↦ by
    rw [eqpAugLag_eq, eqpAugLagLagrangian_eq, eqpQoi_eq, heqp_side ρ y μ]
    simp [P, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow]; ring
  have heqp_allOnes : ∀ y μ, eqpResidual P Phi y μ (allOnesWeights 2) =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ E(1)) y + (-oneVec) := fun y μ ↦ by
    rw [heqp_res, allOnesWeights_apply, allOnesWeights_apply]
    simp [show (1 : ℝ) + 1 = 2 by norm_num]
  have heqp_ρ₀ : ∀ y μ, eqpResidual P Phi y μ ρ₀ =
      ((3 : ℝ) • ContinuousLinearMap.id ℝ E(1)) y + (-(2 : ℝ) • oneVec) := fun y μ ↦ by
    rw [heqp_res]; have h0 : ρ₀ 0 = 1 := rfl; have h1 : ρ₀ 1 = 2 := rfl
    rw [h0, h1, show (1 : ℝ) + 2 = 3 by norm_num, neg_smul]
  have hu_sol : IsUniquePrimalSol P uStar := by
    rw [isUniquePrimalSol_iff]; refine fun μ _ ↦ ⟨?_, fun u hu ↦ ?_⟩
    · rw [hres]
      exact (unique_smul_sub 2 (by norm_num) oneVec (uStar μ)).mpr (by norm_num [uStar, halfVec])
    · rw [hres] at hu
      simpa [uStar, halfVec, one_div] using (unique_smul_sub 2 (by norm_num) oneVec u).mp hu
  have hy_allOnes_sol : IsUniqueEqpPrimalSol P Phi (allOnesWeights 2) (fun _ ↦ halfVec) := by
    rw [isUniqueEqpPrimalSol_eq]; refine fun μ _ ↦ ⟨?_, fun y hy ↦ ?_⟩
    · rw [heqp_allOnes]
      exact (unique_smul_sub 2 (by norm_num) oneVec halfVec).mpr (by norm_num [halfVec])
    · rw [heqp_allOnes] at hy
      simpa [halfVec, one_div] using (unique_smul_sub 2 (by norm_num) oneVec y).mp hy
  have hy_ρ₀_sol : IsUniqueEqpPrimalSol P Phi ρ₀ (fun _ ↦ twoThirdVec) := by
    rw [isUniqueEqpPrimalSol_eq]; refine fun μ _ ↦ ⟨?_, fun y hy ↦ ?_⟩
    · rw [heqp_ρ₀, smul_apply, ContinuousLinearMap.id_apply, neg_smul]
      exact (unique_smul_sub 3 (by norm_num) ((2 : ℝ) • oneVec) twoThirdVec).mpr
        (by simp [twoThirdVec, smul_smul]; norm_num)
    · rw [heqp_ρ₀, smul_apply, ContinuousLinearMap.id_apply, neg_smul] at hy
      simpa [twoThirdVec, smul_smul, show (3 : ℝ)⁻¹ * 2 = 2 / 3 by norm_num] using
        (unique_smul_sub 3 (by norm_num) ((2 : ℝ) • oneVec) y).mp hy
  have hreg : ∀ θ τ, HdmRegularity P Ucal θ τ uStar ∧
      EqpRegularity P Phi Rcal Ycal θ τ yTildeStar := fun θ τ ↦ by
    refine ⟨⟨hdmCore_of_clm_quad ((2 : ℝ) • ContinuousLinearMap.id ℝ E(1)) (fun _ ↦ -oneVec)
        (ContinuousLinearMap.id ℝ E(1)) θ τ θ (-1) (τ / 2) (fun _ ↦ 0)
        contDiffOn_const contDiffOn_const hres hside (hal θ τ),
      ⟨|(2 : ℝ)⁻¹|, by positivity, fun u₁ _ u₂ _ μ _ ↦ by
        rw [hdmJacobianAvg_of_linear _ _ hres]; exact D_inv_smul_id 1 2 (by norm_num)⟩,
      ⟨hu_sol, (Bornology.isBounded_singleton (x := halfVec)).subset fun x ⟨μ, _, hμ⟩ ↦ by
        simp [← hμ, uStar]⟩⟩, fun ρ hρ ↦ ?_⟩
    rcases hρ with rfl | rfl
    · have hne : allOnesWeights 2 ≠ ρ₀ := fun h ↦ by
        have h1 := congrArg (fun v : E(2) ↦ v 1) h; simp [ρ₀] at h1
      have hyt : yTildeStar (allOnesWeights 2) = fun _ ↦ halfVec :=
        funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)
      exact ⟨eqpCore_of_clm_quad Phi (allOnesWeights 2)
          ((2 : ℝ) • ContinuousLinearMap.id ℝ E(1)) (fun _ ↦ -oneVec)
          ((allOnesWeights 2 0) • ContinuousLinearMap.id ℝ E(1)) θ τ θ
          (-(allOnesWeights 2 0)) ((allOnesWeights 2 0 ^ 2 * τ) / 2) (fun _ ↦ 0)
          contDiffOn_const contDiffOn_const heqp_allOnes (heqp_side _) (heqp_al _ θ τ),
        ⟨|(2 : ℝ)⁻¹|, by positivity, fun y₁ _ y₂ _ μ _ ↦ by
          rw [eqpJacobianAvg_of_linear _ _ _ _ heqp_allOnes]
          exact D_inv_smul_id 1 2 (by norm_num)⟩,
        ⟨by rw [hyt]; exact hy_allOnes_sol,
          (Bornology.isBounded_singleton (x := halfVec)).subset fun x ⟨μ, _, hμ⟩ ↦ by
            simp [← hμ, hyt]⟩⟩
    · have hyt : yTildeStar ρ₀ = fun _ ↦ twoThirdVec :=
        funext fun _ ↦ ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
      exact ⟨eqpCore_of_clm_quad Phi ρ₀
          ((3 : ℝ) • ContinuousLinearMap.id ℝ E(1)) (fun _ ↦ -(2 : ℝ) • oneVec)
          ((ρ₀ 0) • ContinuousLinearMap.id ℝ E(1)) θ τ θ
          (-(ρ₀ 0)) ((ρ₀ 0 ^ 2 * τ) / 2) (fun _ ↦ 0)
          contDiffOn_const contDiffOn_const heqp_ρ₀ (heqp_side ρ₀) (heqp_al ρ₀ θ τ),
        ⟨|(3 : ℝ)⁻¹|, by positivity, fun y₁ _ y₂ _ μ _ ↦ by
          rw [eqpJacobianAvg_of_linear _ _ _ _ heqp_ρ₀]; exact D_inv_smul_id 1 3 (by norm_num)⟩,
        ⟨by rw [hyt]; exact hy_ρ₀_sol,
          (Bornology.isBounded_singleton (x := twoThirdVec)).subset fun x ⟨μ, _, hμ⟩ ↦ by
            simp [← hμ, hyt]⟩⟩
  refine ⟨P, 1, Phi, Ucal, Ycal, Rcal, uStar, yHatStar, yTildeStar,
    by decide, by decide, by decide, by decide, by decide,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, by rw [hΦ]; exact Function.injective_id,
    Or.inl rfl, hreg, paramDeriv_const_zero _ _ _ (fun u ↦ ⟨_, hres u⟩),
    fun ρ _ ↦ paramDeriv_const_zero _ _ _ (fun y ↦ ⟨_, heqp_res ρ y⟩), ?_, ?_, ?_⟩
  · rw [isUniqueRomPrimalSol_iff]; intro μ hμ
    have hr_eq : ∀ y, romResidual P Phi y μ = residual P y μ := fun y ↦ by
      rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
        matToCLM_one, ContinuousLinearMap.id_apply]
    simp_rw [hr_eq]; exact hu_sol μ hμ
  · have hhalf : halfVec ∈ Metric.ball (0 : E(1)) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_fin1]; norm_num [halfVec, oneVec]
    have htwoThird : twoThirdVec ∈ Metric.ball (0 : E(1)) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_fin1]; norm_num [twoThirdVec, oneVec]
    refine fun μ _ ↦ ⟨hhalf, by rw [hΦ]; exact hhalf, hhalf, fun ρ _ ↦ ?_⟩
    by_cases hρ : ρ = ρ₀ <;> simp only [yTildeStar, hρ, ↓reduceIte] <;> assumption
  · rintro ⟨c₁, _, c₂, hc₂, hbound⟩
    let τ : ℝ := 72 * c₂ + 72
    have hτ : 0 < τ := by positivity
    have hμ0 : (0 : E(1)) ∈ P.Dcal := by simp [P]
    have h := hbound 0 hμ0 ρ₀ (Or.inr rfl) 0 τ hτ
    have hρ₀0 : ρ₀ 0 = 1 := rfl
    have h_hdm : reducedAugLag P uStar 0 0 τ = τ / 8 := by
      rw [reducedAugLag_def, hal, norm_fin1]; simp [uStar, halfVec, oneVec]; ring
    have h_eqp : eqpReducedAugLag P Phi (yTildeStar ρ₀) 0 ρ₀ 0 τ = (2 / 9 : ℝ) * τ := by
      rw [eqpReducedAugLag_eq, heqp_al, norm_fin1]
      simp [yTildeStar, twoThirdVec, oneVec, hρ₀0]; ring
    have hr_zero : residual P (matToCLM Phi (yHatStar 0)) 0 = 0 := by
      rw [hΦ]; exact (hu_sol 0 hμ0).1
    have hr_eqp : ‖eqpResidual P Phi (yHatStar 0) 0 ρ₀‖ = 1 / 2 := by
      rw [heqp_ρ₀, norm_fin1]; simp [yHatStar, uStar, halfVec, oneVec]; norm_num
    have hrom_eqp : |romAugLag P Phi (yHatStar 0) 0 0 τ -
        eqpAugLag P Phi (yHatStar 0) 0 ρ₀ 0 τ| = 0 := by
      rw [romAugLag_eq, hΦ, hal, heqp_al]; simp [hρ₀0]
    rw [h_hdm, h_eqp, hr_zero, norm_zero, mul_zero, zero_add, hr_eqp, hrom_eqp, add_zero] at h
    rw [show τ / 8 - (2 / 9 : ℝ) * τ = -((7 / 72 : ℝ) * τ) by ring, abs_neg,
      abs_of_pos (mul_pos (by norm_num) hτ)] at h
    dsimp only [τ] at h; linarith

/-! ### Counterexample 2: Missing `HdmParamDerivBounded` / `EqpParamDerivBounded` -/

/-- **Erratum 2 counterexample (`hyperreduction.tex:461-471`)**: shows Theorem 1 part 2
(`eqn:eqp:qoi_grad_errbnd`) fails under `(AH1)-(AH11)` and `(AR1)-(AR11)` alone when
`HdmParamDerivBounded` and `EqpParamDerivBounded` are omitted. On `Dcal = (0, 1)` with
`r₀(u, μ) = u - √μ`, `r₁ = 0`, `j₀ = j₁ = u`, `c = 0`, `ρ₀ = (1, 2)`, `(AH8)` holds with
Lipschitz constant `0` because `∂_μ r` does not depend on `u`, yet `‖∂_μ r‖ = 1 / (2 √μ)`
blows up as `μ → 0⁺`, causing the gradient error `1 / (2 √μ)` to exceed any `c₄' * 1`. -/
theorem counterexample_the_qoi_grad_errbnd_unbounded_dmu :
    ∃ (P : ParametricHDM) (n : ℕ) (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
      (Ucal : Set E(P.Nu)) (Ycal : Set E(n)) (Rcal : Set E(P.Ne))
      (θ : E(P.Nc)) (τ : ℝ) (uStar : E(P.Nμ) → E(P.Nu))
      (yHatStar lamHatStar : E(P.Nμ) → E(n)) (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)),
      0 < P.Nu ∧ 0 < P.Nμ ∧ 0 < P.Nc ∧ 0 < P.Ne ∧ 0 < n ∧ 0 < τ ∧
      IsOpen Ucal ∧ Convex ℝ Ucal ∧ Bornology.IsBounded Ucal ∧
      IsOpen Ycal ∧ Convex ℝ Ycal ∧ Bornology.IsBounded Ycal ∧
      IsOpen P.Dcal ∧ Function.Injective (matToCLM Phi) ∧
      allOnesWeights P.Ne ∈ Rcal ∧
      HdmRegularity P Ucal θ τ uStar ∧
      EqpRegularity P Phi Rcal Ycal θ τ yTildeStar ∧
      IsUniqueRomPrimalSol P Phi yHatStar ∧
      DifferentiableOn ℝ uStar P.Dcal ∧
      (∀ ρ ∈ Rcal, DifferentiableOn ℝ (yTildeStar ρ) P.Dcal) ∧
      (∀ μ ∈ P.Dcal, uStar μ ∈ Ucal ∧ matToCLM Phi (yHatStar μ) ∈ Ucal ∧
        yHatStar μ ∈ Ycal ∧ ∀ ρ ∈ Rcal, yTildeStar ρ μ ∈ Ycal) ∧
      ¬ HdmParamDerivBounded P Ucal ∧
      ¬ ∃ c₁' > 0, ∃ c₂' > 0, ∃ c₃' > 0, ∃ c₄' > 0, ∀ μ ∈ P.Dcal, ∀ ρ ∈ Rcal,
        ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
            gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ) ν ρ θ τ) μ‖ ≤
          c₁' * ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
            c₂' * ‖adjointResidual P (matToCLM Phi (lamHatStar μ))
              (matToCLM Phi (yHatStar μ)) μ θ τ‖ +
            c₃' * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
            c₄' * ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ +
            ‖romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
              eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ := by
  let oneVec : E(1) := WithLp.toLp 2 (fun _ ↦ 1)
  let P : ParametricHDM := {
    Nu := 1, Nμ := 1, Nc := 1, Ne := 2, Nue := fun _ ↦ 1, Nue' := fun _ ↦ 1,
    Dcal := {μ : E(1) | 0 < μ 0 ∧ μ 0 < 1}, μl := fun _ ↦ 1 / 4, μu := fun _ ↦ 3 / 4,
    Pe := fun _ ↦ 1, Pe' := fun _ ↦ 1,
    re := fun e u _ μ ↦ if e = 0 then u - Real.sqrt (μ 0) • oneVec else 0,
    je := fun _ u _ ↦ u 0, ce := fun _ _ _ ↦ 0 }
  let Phi : Matrix (Fin P.Nu) (Fin 1) ℝ := 1
  let Ucal : Set E(P.Nu) := Metric.ball (0 : E(1)) 2
  let Ycal : Set E(1) := Metric.ball (0 : E(1)) 2
  let ρ₀ : E(P.Ne) := WithLp.toLp 2 ![1, 2]
  let Rcal : Set E(P.Ne) := {allOnesWeights 2, ρ₀}
  let θ : E(P.Nc) := 0; let τ : ℝ := 1
  let uStar : E(P.Nμ) → E(P.Nu) := fun μ ↦ Real.sqrt (μ 0) • oneVec
  let yHatStar : E(P.Nμ) → E(1) := uStar; let yTildeStar : E(P.Ne) → E(P.Nμ) → E(1) := fun _ ↦ uStar
  let lamHatStar : E(P.Nμ) → E(1) := fun _ ↦ (2 : ℝ) • oneVec
  let b : E(P.Nμ) → E(1) := fun μ ↦ -(Real.sqrt (μ 0) • oneVec)
  have hΦ : matToCLM Phi = ContinuousLinearMap.id ℝ E(1) := matToCLM_one 1
  have hDcal_open : IsOpen P.Dcal :=
    isOpen_Ioo.preimage (coordCLM 0).continuous
  have hb_cd : ContDiffOn ℝ 1 b P.Dcal :=
    (((coordCLM 0).contDiff.contDiffOn.sqrt fun μ (hμ : 0 < μ 0 ∧ μ 0 < 1) ↦ hμ.1.ne').smul_const
      oneVec).neg
  have hres : ∀ u μ, residual P u μ = ContinuousLinearMap.id ℝ E(1) u + b μ := fun u μ ↦ by
    rw [residual_def, Fin.sum_univ_two]; simp [P, elemState_def, matToCLM_one, b, sub_eq_add_neg]
  have hside : ∀ u μ, sideConstraint P u μ = (0 : E(P.Nu) →L[ℝ] E(P.Nc)) u := fun u μ ↦ by
    rw [sideConstraint_def, Fin.sum_univ_two]; simp [P]
  have hal : ∀ u μ, augLag P u μ θ τ = (2 : ℝ) * ⟪oneVec, u⟫_ℝ + 0 * ‖u‖ ^ 2 + 0 := fun u μ ↦ by
    rw [augLag_def, augLagLagrangian_def, qoi_def, hside u μ, Fin.sum_univ_two]
    simp [P, elemState_def, matToCLM_one, inner_fin1, oneVec]; ring
  have heqp_res_all : ∀ ρ y μ, ρ 0 = 1 →
      eqpResidual P Phi y μ ρ = ContinuousLinearMap.id ℝ E(1) y + b μ := fun ρ y μ hρ0 ↦ by
    rw [eqpResidual_eq, Fin.sum_univ_two]
    simp [P, Phi, romElemBasis_eq, matToCLM_one, hρ0, b, sub_eq_add_neg]
  have heqp_side : ∀ ρ y μ,
      eqpSideConstraint P Phi y μ ρ = (0 : E(1) →L[ℝ] E(P.Nc)) y := fun ρ y μ ↦ by
    rw [eqpSideConstraint_eq, Fin.sum_univ_two]; simp [P]
  have heqp_al : ∀ ρ y μ, eqpAugLag P Phi y μ ρ θ τ =
      (ρ 0 + ρ 1) * ⟪oneVec, y⟫_ℝ + 0 * ‖y‖ ^ 2 + 0 := fun ρ y μ ↦ by
    rw [eqpAugLag_eq, eqpAugLagLagrangian_eq, eqpQoi_eq, heqp_side ρ y μ, Fin.sum_univ_two]
    simp [P, Phi, romElemBasis_eq, matToCLM_one, inner_fin1, oneVec]; ring
  have hu_sol : IsUniquePrimalSol P uStar := by
    rw [isUniquePrimalSol_iff]; refine fun μ _ ↦ ⟨?_, fun u hu ↦ ?_⟩
    · rw [hres]; simp [uStar, b]
    · rw [hres] at hu; simpa [b, uStar, add_eq_zero_iff_eq_neg] using hu
  have hu_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal := fun μ hμ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_fin1]
    have hlt : Real.sqrt (μ 0) < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hμ.2)
    change |Real.sqrt (μ 0) * 1| < 2; rw [mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
  have hu_diff : DifferentiableOn ℝ uStar P.Dcal := fun μ hμ ↦
    ((((Real.hasDerivAt_sqrt hμ.1.ne').hasFDerivAt.comp μ
      (coordCLM 0).hasFDerivAt).smul_const oneVec).differentiableAt).differentiableWithinAt
  have heqp_reg : ∀ ρ ∈ Rcal, EqpRegularityAt P Phi ρ Ycal θ τ uStar := fun ρ hρ ↦ by
    have hρ0 : ρ 0 = 1 := by rcases hρ with rfl | rfl <;> rfl
    exact ⟨eqpCore_of_clm_quad Phi ρ (ContinuousLinearMap.id ℝ E(1)) b 0 θ τ oneVec
        (ρ 0 + ρ 1) 0 (fun _ ↦ 0) hb_cd contDiffOn_const (fun y μ ↦ heqp_res_all ρ y μ hρ0)
        (heqp_side ρ) (heqp_al ρ),
      ⟨1, zero_le_one, fun y₁ _ y₂ _ μ _ ↦ by
        rw [eqpJacobianAvg_of_linear _ _ _ _ (fun y μ ↦ heqp_res_all ρ y μ hρ0)]
        simpa only [one_smul, inv_one, abs_one] using D_inv_smul_id 1 1 one_ne_zero⟩,
      ⟨by rw [isUniqueEqpPrimalSol_eq]; intro μ hμ
          simp_rw [heqp_res_all ρ _ μ hρ0, ← hres]; exact hu_sol μ hμ,
        Metric.isBounded_ball.subset fun x ⟨μ, hμ, h⟩ ↦ h ▸ hu_mem μ hμ⟩⟩
  refine ⟨P, 1, Phi, Ucal, Ycal, Rcal, θ, τ, uStar, yHatStar, lamHatStar, yTildeStar,
    by decide, by decide, by decide, by decide, by decide, one_pos,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    hDcal_open, by rw [hΦ]; exact Function.injective_id, Or.inl rfl,
    ⟨hdmCore_of_clm_quad (ContinuousLinearMap.id ℝ E(1)) b 0 θ τ oneVec 2 0 (fun _ ↦ 0)
        hb_cd contDiffOn_const hres hside hal,
      ⟨1, zero_le_one, fun u₁ _ u₂ _ μ _ ↦ by
        rw [hdmJacobianAvg_of_linear _ _ hres]
        simpa only [one_smul, inv_one, abs_one] using D_inv_smul_id 1 1 one_ne_zero⟩,
      ⟨hu_sol, Metric.isBounded_ball.subset fun x ⟨μ, hμ, h⟩ ↦ h ▸ hu_mem μ hμ⟩⟩,
    fun ρ hρ ↦ heqp_reg ρ hρ, ?_, hu_diff, fun ρ _ ↦ hu_diff,
    fun μ hμ ↦ ⟨hu_mem μ hμ, by rw [hΦ]; exact hu_mem μ hμ, hu_mem μ hμ,
      fun ρ _ ↦ hu_mem μ hμ⟩, ?_, ?_⟩
  · rw [isUniqueRomPrimalSol_iff]; intro μ hμ
    have hr_eq : ∀ y, romResidual P Phi y μ = residual P y μ := fun y ↦ by
      rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
        matToCLM_one, ContinuousLinearMap.id_apply]
    simp_rw [hr_eq]; exact hu_sol μ hμ
  · rintro ⟨M, hM, hbnd⟩
    let μ₀ : ℝ := 1 / ((2 * (M + 1)) ^ 2 + 4); have hμ₀_pos : 0 < μ₀ := by positivity
    have hμ₀_lt : μ₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith [sq_nonneg (2 * (M + 1))])
    let μ : E(1) := μ₀ • oneVec
    have hμ : μ ∈ P.Dcal := ⟨by simpa [μ, oneVec] using hμ₀_pos, by simpa [μ, oneVec] using hμ₀_lt⟩
    have h0 : (0 : E(1)) ∈ Ucal := by simp [Ucal]
    have hfd : HasFDerivAt (fun ν ↦ residual P 0 ν)
        (-(((1 / (2 * Real.sqrt (μ 0))) • coordCLM 0).smulRight oneVec)) μ := by
      have heq : (fun ν ↦ residual P 0 ν) = fun ν ↦ -(Real.sqrt (ν 0) • oneVec) :=
        funext fun ν ↦ by rw [hres]; simp [b]
      rw [heq]; refine (((Real.hasDerivAt_sqrt hμ.1.ne').hasFDerivAt.comp μ
        (coordCLM 0).hasFDerivAt).smul_const oneVec).neg.congr_fderiv ?_
      ext v i; fin_cases i
      simp only [Fin.isValue, one_div, mul_inv_rev, neg_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        Fin.zero_eta, PiLp.neg_apply, PiLp.smul_apply, smul_apply, neg_inj,
        mul_eq_mul_right_iff, coordCLM_apply]
      exact Or.inl (by ring)
    have hnorm := hbnd 0 h0 μ hμ; rw [hfd.fderiv] at hnorm
    have happ := (ContinuousLinearMap.le_opNorm _ oneVec).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg oneVec))
    have hone_norm : ‖oneVec‖ = 1 := by rw [norm_fin1]; norm_num [oneVec]
    have hval : ‖((-(((1 / (2 * Real.sqrt (μ 0))) • coordCLM 0).smulRight oneVec)) oneVec)‖ =
        1 / (2 * Real.sqrt (μ 0)) := by
      rw [neg_apply, norm_neg, ContinuousLinearMap.smulRight_apply, smul_apply, coordCLM_apply,
        norm_smul, Real.norm_eq_abs, hone_norm, mul_one, show oneVec 0 = 1 from rfl, smul_eq_mul,
        mul_one, abs_of_pos (one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hμ.1)))]
    rw [hone_norm, mul_one, hval] at happ
    have hsqrt_lt : Real.sqrt μ₀ < 1 / (2 * (M + 1)) := by
      have hden : 0 < (2 * (M + 1)) ^ 2 + 4 := by linarith [sq_nonneg (2 * (M + 1))]
      rw [Real.sqrt_div' 1 hden.le, Real.sqrt_one,
        one_div_lt_one_div (Real.sqrt_pos.mpr hden) (by linarith : (0 : ℝ) < 2 * (M + 1))]
      calc 2 * (M + 1) = Real.sqrt ((2 * (M + 1)) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt ((2 * (M + 1)) ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hμ0_eq : μ 0 = μ₀ := by simp [μ, oneVec]
    rw [hμ0_eq] at happ
    have hinv_gt : M + 1 < 1 / (2 * Real.sqrt μ₀) := by
      have h2 := mul_lt_mul_of_pos_left hsqrt_lt two_pos
      rw [show 2 * (1 / (2 * (M + 1))) = 1 / (M + 1) by field_simp] at h2
      exact (lt_one_div (mul_pos two_pos (Real.sqrt_pos.mpr hμ₀_pos))
        (by linarith : (0 : ℝ) < M + 1)).mp h2
    linarith
  · rintro ⟨c₁', _, c₂', _, c₃', _, c₄', hc₄', hbound⟩
    let μ₀ : ℝ := 1 / ((2 * (c₄' + 1)) ^ 2 + 4); have hμ₀_pos : 0 < μ₀ := by positivity
    have hμ₀_lt : μ₀ < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [sq_nonneg (2 * (c₄' + 1))])
    let μ : E(1) := μ₀ • oneVec
    have hμ : μ ∈ P.Dcal := ⟨by simpa [μ, oneVec] using hμ₀_pos, by simpa [μ, oneVec] using hμ₀_lt⟩
    have hρ₀0 : ρ₀ 0 = 1 := rfl; have hρ₀1 : ρ₀ 1 = 2 := rfl
    have h := hbound μ hμ ρ₀ (Or.inr rfl)
    have hgrad_hdm : gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ =
        (1 / Real.sqrt (μ 0)) • oneVec := by
      have hne : Real.sqrt (μ 0) ≠ 0 := (Real.sqrt_pos.mpr hμ.1).ne'
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt x) (1 / Real.sqrt (μ 0)) (μ 0) :=
        (hasDerivAt_const_mul_fn 2 (Real.hasDerivAt_sqrt hμ.1.ne')).congr_deriv
          (by field_simp [hne])
      rw [gradient_fin1_of_hasDerivAt (fun ν ↦ by
        rw [reducedAugLag_def, hal]; simp [uStar, inner_fin1, oneVec]) hd]
      ext i; fin_cases i; simp [oneVec]
    have hgrad_eqp : gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ₀) ν ρ₀ θ τ) μ =
        (3 / (2 * Real.sqrt (μ 0))) • oneVec := by
      have hne : Real.sqrt (μ 0) ≠ 0 := (Real.sqrt_pos.mpr hμ.1).ne'
      have hd : HasDerivAt (fun x : ℝ ↦ 3 * Real.sqrt x) (3 / (2 * Real.sqrt (μ 0))) (μ 0) :=
        (hasDerivAt_const_mul_fn 3 (Real.hasDerivAt_sqrt hμ.1.ne')).congr_deriv
          (by field_simp [hne])
      rw [gradient_fin1_of_hasDerivAt (fun ν ↦ by
        rw [eqpReducedAugLag_eq, heqp_al]
        simp [yTildeStar, uStar, inner_fin1, oneVec, hρ₀0, hρ₀1]; norm_num) hd]
      ext i; fin_cases i; simp [oneVec]
    have hr_hdm : residual P (matToCLM Phi (yHatStar μ)) μ = 0 := by rw [hΦ]; exact (hu_sol μ hμ).1
    have hr_eqp : eqpResidual P Phi (yHatStar μ) μ ρ₀ = 0 := by
      rw [heqp_res_all ρ₀ _ μ hρ₀0, ← hres]; exact (hu_sol μ hμ).1
    have hadj_hdm : adjointResidual P (matToCLM Phi (lamHatStar μ))
        (matToCLM Phi (yHatStar μ)) μ θ τ = 0 := by
      rw [adjointResidual_def, hΦ, ContinuousLinearMap.id_apply,
        show (fun v ↦ residual P v μ) = fun v ↦ ContinuousLinearMap.id ℝ E(1) v + b μ from
          funext fun v ↦ hres v μ, fderiv_clm_add_const, ContinuousLinearMap.adjoint_id,
        gradient_fin1_of_hasDerivAt (g := fun x ↦ 2 * x) (fun v ↦ by
          rw [hal]; simp [inner_fin1, oneVec])
          (by simpa using hasDerivAt_const_mul_fn 2 (hasDerivAt_id _))]
      ext i; fin_cases i; simp [lamHatStar, oneVec]
    have hadj_eqp : ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ₀ θ τ‖ = 1 := by
      rw [eqpAdjointResidual_eq,
        show (fun w ↦ eqpResidual P Phi w μ ρ₀) =
          fun w ↦ ContinuousLinearMap.id ℝ E(1) w + b μ from
          funext fun w ↦ heqp_res_all ρ₀ w μ hρ₀0, fderiv_clm_add_const,
        ContinuousLinearMap.adjoint_id, gradient_fin1_of_hasDerivAt (g := fun x ↦ 3 * x)
          (fun w ↦ by rw [heqp_al]; simp [inner_fin1, oneVec, hρ₀0, hρ₀1]; norm_num)
          (by simpa using hasDerivAt_const_mul_fn 3 (hasDerivAt_id _)), norm_fin1]
      simp [lamHatStar, oneVec]; norm_num
    have hgrad_rec : romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
        eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ₀ θ τ = 0 := by
      rw [romGradReconstruct_eq, eqpGradReconstruct_eq,
        show (fun ν ↦ romAugLag P Phi (yHatStar μ) ν θ τ) =
          fun _ ↦ 2 * ⟪oneVec, yHatStar μ⟫_ℝ from
          funext fun ν ↦ by rw [romAugLag_eq, hΦ, hal]; simp,
        show (fun ν ↦ eqpAugLag P Phi (yHatStar μ) ν ρ₀ θ τ) =
          fun _ ↦ 3 * ⟪oneVec, yHatStar μ⟫_ℝ from
          funext fun ν ↦ by
            rw [eqpAugLag_eq, eqpAugLagLagrangian_eq, eqpQoi_eq, heqp_side]
            simp [P, Phi, hρ₀0, hρ₀1, romElemBasis_eq, matToCLM_one, inner_fin1, oneVec]; ring,
        fderiv_const_zero, fderiv_const_zero,
        show (fun ν ↦ romResidual P Phi (yHatStar μ) ν) =
          fun ν ↦ eqpResidual P Phi (yHatStar μ) ν ρ₀ from
          funext fun ν ↦ by
            rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
              matToCLM_one, ContinuousLinearMap.id_apply, hres, heqp_res_all _ _ _ hρ₀0]]
      simp
    rw [hgrad_hdm, hgrad_eqp, hr_hdm, hadj_hdm, hr_eqp, hadj_eqp, hgrad_rec, norm_zero,
      mul_zero, mul_zero, mul_zero, add_zero, zero_add, zero_add, mul_one, norm_zero,
      add_zero] at h
    rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      show ‖oneVec‖ = 1 by rw [norm_fin1]; norm_num [oneVec], mul_one,
      show 1 / Real.sqrt (μ 0) - 3 / (2 * Real.sqrt (μ 0)) =
        -(1 / (2 * Real.sqrt (μ 0))) by field_simp; ring, abs_neg,
      abs_of_pos (div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr hμ.1)))] at h
    have hsqrt_lt : Real.sqrt μ₀ < 1 / (2 * (c₄' + 1)) := by
      have hden : 0 < (2 * (c₄' + 1)) ^ 2 + 4 := by linarith [sq_nonneg (2 * (c₄' + 1))]
      rw [Real.sqrt_div' 1 hden.le, Real.sqrt_one,
        one_div_lt_one_div (Real.sqrt_pos.mpr hden) (by linarith : (0 : ℝ) < 2 * (c₄' + 1))]
      calc 2 * (c₄' + 1) = Real.sqrt ((2 * (c₄' + 1)) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt ((2 * (c₄' + 1)) ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hμ0_eq : μ 0 = μ₀ := by simp [μ, oneVec]
    rw [hμ0_eq] at h
    have hinv_gt : c₄' + 1 < 1 / (2 * Real.sqrt μ₀) := by
      have h2 := mul_lt_mul_of_pos_left hsqrt_lt two_pos
      rw [show 2 * (1 / (2 * (c₄' + 1))) = 1 / (c₄' + 1) by field_simp] at h2
      exact (lt_one_div (mul_pos two_pos (Real.sqrt_pos.mpr hμ₀_pos))
        (by linarith : (0 : ℝ) < c₄' + 1)).mp h2
    linarith

/-! ### Counterexample 3: Unit coefficient on `δ.δlga` in Corollaries 1.2 & 1.3 -/

/-- **Erratum 3 counterexample (`hyperreduction.tex:527, 548`)**: disproves the unit coefficient
`1` on `δ.δlga` in Corollaries 1.2 and 1.3 when `P.Nμ = 2` (showing `Real.sqrt P.Nμ` is sharp).
With `Nu = Nc = n = 1`, `Nμ = Ne = 2`, `r₀ = u`, `r₁ = 0`, `j₀ = j₁ = μ₀ + μ₁`, `c = 0`,
`ρ₀ = (1, 0)`, and `δ = (0, 0, 0, 1, 0, 0, 0, 0, 0)`, all hypotheses of Corollaries 1.2 and 1.3
(including LP optimality `IsEqpOptimalWeights`) hold, yet the gradient error is `√2 > 1`. -/
theorem counterexample_cor_qoi_grad_errbnd_unit_lga :
    ∃ (P : ParametricHDM) (n : ℕ) (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
      (Rcal : Set E(P.Ne)) (Ucal : Set E(P.Nu)) (Ycal : Set E(n))
      (θ : E(P.Nc)) (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ)
      (Xi : Set E(P.Nμ)) (uStar : E(P.Nμ) → E(P.Nu))
      (yHatStar lamHatStar : E(P.Nμ) → E(n)) (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n))
      (δ : EqpTolerances) (ρ₀ : E(P.Ne)),
      0 < P.Nu ∧ 0 < P.Nμ ∧ 0 < P.Nc ∧ 0 < P.Ne ∧ 0 < n ∧ 0 < τ ∧
      Xi ⊆ P.Dcal ∧ (0 : E(P.Nμ)) ∈ Xi ∧
      IsOpen Ucal ∧ Convex ℝ Ucal ∧ Bornology.IsBounded Ucal ∧
      IsOpen Ycal ∧ Convex ℝ Ycal ∧ Bornology.IsBounded Ycal ∧
      IsOpen P.Dcal ∧ Function.Injective (matToCLM Phi) ∧
      allOnesWeights P.Ne ∈ Rcal ∧ ρ₀ ∈ Rcal ∧
      HdmRegularity P Ucal θ τ uStar ∧ HdmParamDerivBounded P Ucal ∧
      EqpRegularity P Phi Rcal Ycal θ τ yTildeStar ∧
      (∀ ρ ∈ Rcal, EqpParamDerivBounded P Phi Ycal ρ) ∧
      IsUniqueRomPrimalSol P Phi yHatStar ∧
      (∀ μ ∈ Xi, romAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ θ τ = 0) ∧
      DifferentiableOn ℝ uStar P.Dcal ∧
      (∀ ρ ∈ Rcal, DifferentiableOn ℝ (yTildeStar ρ) P.Dcal) ∧
      (∀ μ ∈ P.Dcal, uStar μ ∈ Ucal ∧ matToCLM Phi (yHatStar μ) ∈ Ucal ∧
        yHatStar μ ∈ Ycal ∧ ∀ ρ ∈ Rcal, yTildeStar ρ μ ∈ Ycal) ∧
      uStar 0 ∈ romBasisRange Phi ∧
      adjointSolOfInvertible P (uStar 0) 0 θ τ ∈ romBasisRange Phi ∧
      δ.Nonneg ∧
      IsEqpOptimalWeights P Phi Xi yHatStar lamHatStar (fun _ ↦ 0) θ τ domainVol elemVol δ ρ₀ ∧
      ρ₀ ∈ eqpPrimalResSet P Phi Xi yHatStar δ.δrp ∩
        eqpLagAdjResSet P Phi Xi yHatStar lamHatStar θ δ.δlra ∩
        eqpLagGradSet P Phi Xi yHatStar lamHatStar θ δ.δlga ∩
        eqpConstraintSet P Phi Xi yHatStar τ δ.δc ∩
        eqpDcdmuSet P Phi Xi yHatStar τ δ.δdcμ ∩
        eqpDcdySet P Phi Xi yHatStar τ δ.δdcy ∩
        eqpLagQoiSet P Phi Xi yHatStar θ δ.δlq ∧
      ¬ ∃ c₃' > 0, ∃ c₄' > 0, ∃ c₅' > 0, ∃ c₆' > 0, ∃ c₇' > 0,
        ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) 0 -
            gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ₀) ν ρ₀ θ τ) 0‖ ≤
          c₃' * δ.δrp + c₄' * δ.δlra + δ.δlga +
            c₅' * τ * δ.δc + c₆' * τ * δ.δdcy + c₇' * τ * δ.δdcμ := by
  let P : ParametricHDM := {
    Nu := 1, Nμ := 2, Nc := 1, Ne := 2, Nue := fun _ ↦ 1, Nue' := fun _ ↦ 1,
    Dcal := Metric.ball (0 : E(2)) 2, μl := fun _ ↦ -1 / 2, μu := fun _ ↦ 1 / 2,
    Pe := fun _ ↦ 1, Pe' := fun _ ↦ 1,
    re := fun e u _ _ ↦ if e = 0 then u else 0,
    je := fun _ _ μ ↦ μ 0 + μ 1, ce := fun _ _ _ ↦ 0 }
  let Phi : Matrix (Fin P.Nu) (Fin 1) ℝ := 1
  let Ucal : Set E(P.Nu) := Metric.ball (0 : E(1)) 2
  let Ycal : Set E(1) := Metric.ball (0 : E(1)) 2
  let ρ₀ : E(P.Ne) := WithLp.toLp 2 ![1, 0]
  let Rcal : Set E(P.Ne) := {allOnesWeights 2, ρ₀}
  let θ : E(P.Nc) := 0; let τ : ℝ := 1; let domainVol : ℝ := 1; let Xi : Set E(P.Nμ) := {0}
  let elemVol : Fin P.Ne → ℝ := fun e ↦ if e = 0 then 1 else 0
  let uStar : E(P.Nμ) → E(P.Nu) := fun _ ↦ 0; let yHatStar : E(P.Nμ) → E(1) := fun _ ↦ 0
  let lamHatStar : E(P.Nμ) → E(1) := fun _ ↦ 0; let yTildeStar : E(P.Ne) → E(P.Nμ) → E(1) := 0
  let δ : EqpTolerances := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  let g₁ : E(2) := WithLp.toLp 2 ![1, 1]
  have hg₁ : coordCLM 0 + coordCLM 1 = innerSL ℝ g₁ := by
    ext v; simp [coordCLM_apply, inner_fin2, g₁]
  have hΦ : matToCLM Phi = ContinuousLinearMap.id ℝ E(1) := matToCLM_one 1
  have hres : ∀ u μ, residual P u μ = ContinuousLinearMap.id ℝ E(1) u + 0 := fun u μ ↦ by
    rw [residual_def, Fin.sum_univ_two]; simp [P, elemState_def, matToCLM_one]
  have hside : ∀ u μ, sideConstraint P u μ = (0 : E(P.Nu) →L[ℝ] E(P.Nc)) u := fun u μ ↦ by
    rw [sideConstraint_def, Fin.sum_univ_two]; simp [P]
  have hrom_side : ∀ y μ, romSideConstraint P Phi y μ = 0 := fun y μ ↦ by
    rw [romSideConstraint_def, hside]; simp
  have heqp_side0 : ∀ y μ ρ, eqpSideConstraint P Phi y μ ρ = 0 := fun y μ ρ ↦ by
    rw [eqpSideConstraint_eq, Fin.sum_univ_two]; simp [P]
  have hqoi : ∀ u μ, qoi P u μ = 2 * (μ 0 + μ 1) := fun u μ ↦ by
    rw [qoi_def, Fin.sum_univ_two]; simp [P]; ring
  have hal : ∀ u μ, augLag P u μ θ τ = 0 * ⟪(0 : E(1)), u⟫_ℝ + 0 * ‖u‖ ^ 2 + 2 * (μ 0 + μ 1) :=
    fun u μ ↦ by rw [augLag_def, augLagLagrangian_def, hqoi, hside]; simp
  have heqp_res : ∀ ρ ∈ Rcal, ∀ y μ,
      eqpResidual P Phi y μ ρ = ContinuousLinearMap.id ℝ E(1) y + 0 := fun ρ hρ y μ ↦ by
    have hρ0 : ρ 0 = 1 := by rcases hρ with rfl | rfl <;> rfl
    rw [eqpResidual_eq, Fin.sum_univ_two]
    simp [P, Phi, romElemBasis_eq, matToCLM_one, hρ0]
  have heqp_side : ∀ ρ y μ,
      eqpSideConstraint P Phi y μ ρ = (0 : E(1) →L[ℝ] E(P.Nc)) y := fun ρ y μ ↦ by
    rw [eqpSideConstraint_eq, Fin.sum_univ_two]; simp [P]
  have heqp_qoi : ∀ ρ y μ, eqpQoi P Phi y μ ρ = (ρ 0 + ρ 1) * (μ 0 + μ 1) := fun ρ y μ ↦ by
    rw [eqpQoi_eq, Fin.sum_univ_two]; simp [P]; ring
  have heqp_al : ∀ ρ y μ, eqpAugLag P Phi y μ ρ θ τ =
      0 * ⟪(0 : E(1)), y⟫_ℝ + 0 * ‖y‖ ^ 2 + (ρ 0 + ρ 1) * (μ 0 + μ 1) := fun ρ y μ ↦ by
    rw [eqpAugLag_eq, eqpAugLagLagrangian_eq, heqp_qoi, heqp_side]; simp
  have hcd_lin : ∀ a : ℝ, ContDiffOn ℝ 1 (fun μ : E(2) ↦ a * (μ 0 + μ 1)) P.Dcal := fun a ↦
    ((a • (coordCLM 0 + coordCLM 1)).contDiff).contDiffOn
  have hu_sol : IsUniquePrimalSol P uStar := by
    rw [isUniquePrimalSol_iff]
    refine fun μ _ ↦ ⟨by rw [hres]; simp [uStar], fun u hu ↦ ?_⟩
    rw [hres] at hu; simpa [uStar] using hu
  have hrom_res_eq : ∀ y μ, romResidual P Phi y μ = y := fun y μ ↦ by
    rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
      matToCLM_one, ContinuousLinearMap.id_apply, hres]
    simp
  have hmem0 : (0 : E(1)) ∈ Metric.ball (0 : E(1)) 2 := by simp
  have hfeas : ρ₀ ∈ eqpFeasibleWeights P Phi Xi yHatStar lamHatStar (fun _ ↦ 0)
      θ τ domainVol elemVol δ := by
    rw [eqpFeasibleWeights_eq, mem_inter_iff, mem_eqpNonnegSet_iff,
      mem_eqpConstraintIntersection_eq]
    refine ⟨fun e ↦ by fin_cases e <;> norm_num [ρ₀],
      ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [mem_eqpDomainVolSet_iff, Fin.sum_univ_two]
      have h0 : ρ₀ 0 = 1 := rfl; have h1 : ρ₀ 1 = 0 := rfl
      simp [elemVol, domainVol, h0, h1, δ]
    · rw [mem_eqpPrimalResSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      rw [hrom_res_eq, heqp_res ρ₀ (Or.inr rfl)]; simp [yHatStar, δ]
    · rw [mem_eqpLagAdjResSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      rw [romAdjointLagrangian_eq, eqpAdjointLagrangian_eq]
      simp_rw [show (fun w ↦ romQoi P Phi w 0) = fun _ ↦ 0 from funext fun w ↦ by
          rw [romQoi_def, hqoi]; simp,
        show (fun w ↦ eqpQoi P Phi w 0 ρ₀) = fun _ ↦ 0 from funext fun w ↦ by
          rw [heqp_qoi]; simp, hrom_side, heqp_side0]
      simp [lamHatStar, δ]
    · rw [mem_eqpLagGradSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      rw [romGradReconstructLagrangian_eq, eqpGradReconstructLagrangian_eq]
      simp_rw [show (fun ν ↦ romQoi P Phi (yHatStar 0) ν) =
            ⇑((2 : ℝ) • (coordCLM 0 + coordCLM 1) : E(2) →L[ℝ] ℝ) from
          funext fun ν ↦ by rw [romQoi_def, hqoi]; simp [coordCLM_apply]; ring,
        show (fun ν ↦ eqpQoi P Phi (yHatStar 0) ν ρ₀) =
            ⇑((1 : ℝ) • (coordCLM 0 + coordCLM 1) : E(2) →L[ℝ] ℝ) from
          funext fun ν ↦ by
            rw [heqp_qoi]; have h0 : ρ₀ 0 = 1 := rfl; have h1 : ρ₀ 1 = 0 := rfl
            simp [h0, h1, coordCLM_apply],
        hrom_side, heqp_side0,
        show (fun ν ↦ romResidual P Phi (yHatStar 0) ν) = fun _ ↦ 0 from funext fun ν ↦ by
          rw [hrom_res_eq],
        show (fun ν ↦ eqpResidual P Phi (yHatStar 0) ν ρ₀) = fun _ ↦ 0 from funext fun ν ↦ by
          rw [heqp_res ρ₀ (Or.inr rfl)]; simp [yHatStar],
        ContinuousLinearMap.fderiv, fderiv_const_zero, ContinuousLinearMap.comp_zero, sub_zero]
      rw [two_smul, one_smul, add_sub_cancel_right, hg₁,
        show innerSL ℝ g₁ = InnerProductSpace.toDual ℝ E(2) g₁ from rfl,
        LinearIsometryEquiv.symm_apply_apply]
      rw [linfVecNorm_le_iff zero_le_one]; intro i; fin_cases i <;> norm_num [g₁]
    · rw [mem_eqpConstraintSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      rw [hrom_side, heqp_side0]; simp [δ]
    · rw [mem_eqpDcdmuSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      simp_rw [hrom_side, heqp_side0]; simp [δ]
    · rw [mem_eqpDcdySet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      simp_rw [hrom_side, heqp_side0]; simp [δ]
    · rw [mem_eqpSensResSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      rw [romSensResidual_eq, eqpSensResidual_eq,
        show (fun ν ↦ romResidual P Phi (yHatStar 0) ν) = fun _ ↦ 0 from funext fun ν ↦ by
          rw [hrom_res_eq],
        show (fun ν ↦ eqpResidual P Phi (yHatStar 0) ν ρ₀) = fun _ ↦ 0 from funext fun ν ↦ by
          rw [heqp_res ρ₀ (Or.inr rfl)]; simp [yHatStar], fderiv_const_zero]
      simp [δ]
    · rw [mem_eqpLagQoiSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
      rw [romAugLagLagrangian_eq, eqpAugLagLagrangian_eq, augLagLagrangian_def,
        hqoi, heqp_qoi, hside, heqp_side]
      simp [δ]
  have hopt : IsEqpOptimalWeights P Phi Xi yHatStar lamHatStar (fun _ ↦ 0)
      θ τ domainVol elemVol δ ρ₀ := by
    rw [isEqpOptimalWeights_eq]; refine ⟨hfeas, fun ρ hρ ↦ ?_⟩
    rw [eqpFeasibleWeights_eq, mem_inter_iff, mem_eqpNonnegSet_iff,
      mem_eqpConstraintIntersection_eq] at hρ
    have hdv := hρ.2.1.1.1.1.1.1.1.1
    rw [mem_eqpDomainVolSet_iff, Fin.sum_univ_two] at hdv
    simp only [domainVol, elemVol, ↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide,
      mul_zero, add_zero, δ] at hdv
    have hρ0_eq : ρ 0 = 1 := by linarith [abs_nonpos_iff.mp hdv]
    change ∑ e : Fin P.Ne, ρ₀ e ≤ ∑ e : Fin P.Ne, ρ e
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hρ0_eq]
    have h0 : ρ₀ 0 = 1 := rfl; have h1 : ρ₀ 1 = 0 := rfl
    rw [h0, h1]; linarith [hρ.1 1]
  have hfeas_sub := hfeas.2
  rw [mem_eqpConstraintIntersection_eq] at hfeas_sub
  rcases hfeas_sub with ⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, h9⟩
  refine ⟨P, 1, Phi, Rcal, Ucal, Ycal, θ, τ, domainVol, elemVol, Xi,
    uStar, yHatStar, lamHatStar, yTildeStar, δ, ρ₀,
    by decide, by decide, by decide, by decide, by decide, one_pos,
    fun μ hμ ↦ by rw [mem_singleton_iff.mp hμ]; simp [P], rfl,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, by rw [hΦ]; exact Function.injective_id, Or.inl rfl, Or.inr rfl,
    ⟨hdmCore_of_clm_quad (ContinuousLinearMap.id ℝ E(1)) (fun _ ↦ 0) 0 θ τ 0 0 0
        (fun μ ↦ 2 * (μ 0 + μ 1)) contDiffOn_const (hcd_lin 2) hres hside hal,
      ⟨1, zero_le_one, fun u₁ _ u₂ _ μ _ ↦ by
        rw [hdmJacobianAvg_of_linear _ _ hres]
        simpa only [one_smul, inv_one, abs_one] using D_inv_smul_id 1 1 one_ne_zero⟩,
      ⟨hu_sol, (Bornology.isBounded_singleton (x := (0 : E(1)))).subset fun x ⟨μ, _, hμ⟩ ↦ by
        simp [← hμ, uStar]⟩⟩,
    paramDeriv_const_zero _ _ _ (fun u ↦ ⟨_, hres u⟩),
    fun ρ hρ ↦ ⟨eqpCore_of_clm_quad Phi ρ (ContinuousLinearMap.id ℝ E(1)) (fun _ ↦ 0) 0 θ τ 0 0 0
        (fun μ ↦ (ρ 0 + ρ 1) * (μ 0 + μ 1)) contDiffOn_const (hcd_lin (ρ 0 + ρ 1))
        (heqp_res ρ hρ) (heqp_side ρ) (heqp_al ρ),
      ⟨1, zero_le_one, fun y₁ _ y₂ _ μ _ ↦ by
        rw [eqpJacobianAvg_of_linear _ _ _ _ (heqp_res ρ hρ)]
        simpa only [one_smul, inv_one, abs_one] using D_inv_smul_id 1 1 one_ne_zero⟩,
      ⟨by rw [isUniqueEqpPrimalSol_eq]; refine fun μ _ ↦ ⟨?_, fun y hy ↦ ?_⟩
          · rw [heqp_res ρ hρ]; simp [yTildeStar]
          · rw [heqp_res ρ hρ] at hy; simpa [yTildeStar] using hy,
        (Bornology.isBounded_singleton (x := (0 : E(1)))).subset fun x ⟨μ, _, hμ⟩ ↦ by
          simp [← hμ, yTildeStar]⟩⟩,
    fun ρ hρ ↦ paramDeriv_const_zero _ _ _ (fun y ↦ ⟨_, heqp_res ρ hρ y⟩),
    by
      rw [isUniqueRomPrimalSol_iff]; intro μ hμ; simp_rw [hrom_res_eq]
      have hsol := hu_sol μ hμ
      simp only [hres, ContinuousLinearMap.id_apply, add_zero] at hsol
      dsimp [uStar, yHatStar] at hsol ⊢; exact hsol,
    fun μ hμ ↦ by
      rw [mem_singleton_iff.mp hμ, romAdjointResidual_eq,
        show (fun w ↦ romAugLag P Phi w 0 θ τ) = fun _ ↦ 0 from funext fun w ↦ by
          rw [romAugLag_eq, hal]; simp]
      simp [lamHatStar],
    differentiableOn_const _, fun ρ _ ↦ differentiableOn_const _,
    fun μ _ ↦ ⟨hmem0, by rw [hΦ]; exact hmem0, hmem0, fun ρ _ ↦ hmem0⟩, ⟨0, by simp [uStar]⟩, ?_,
    by repeat' refine ⟨by norm_num [δ], ?_⟩; norm_num [δ],
    hopt, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h9⟩, ?_⟩
  · refine ⟨0, ?_⟩
    rw [adjointSolOfInvertible_eq,
      show (fun v ↦ augLag P v 0 θ τ) = fun _ ↦ 0 from funext fun v ↦ by rw [hal]; simp,
      (hasGradientAt_const (uStar 0) (0 : ℝ)).gradient, map_zero, map_zero]
  · rintro ⟨c₃', _, c₄', _, c₅', _, c₆', _, c₇', hbound⟩
    have hg_hdm : gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) 0 = (2 : ℝ) • g₁ := by
      have hf : (fun ν ↦ reducedAugLag P uStar ν θ τ) = fun ν ↦ ⟪(2 : ℝ) • g₁, ν⟫_ℝ :=
        funext fun ν ↦ by rw [reducedAugLag_def, hal]; simp [inner_smul_left, inner_fin2, g₁]
      rw [hf]; exact (hasGradientAt_iff_hasFDerivAt.mpr
        (innerSL ℝ ((2 : ℝ) • g₁)).hasFDerivAt).gradient
    have hg_eqp : gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ₀) ν ρ₀ θ τ) 0 = g₁ := by
      have h0 : ρ₀ 0 = 1 := rfl; have h1 : ρ₀ 1 = 0 := rfl
      have hf : (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ₀) ν ρ₀ θ τ) = fun ν ↦ ⟪g₁, ν⟫_ℝ :=
        funext fun ν ↦ by rw [eqpReducedAugLag_eq, heqp_al]; simp [h0, h1, inner_fin2, g₁]
      rw [hf]; exact (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ g₁).hasFDerivAt).gradient
    rw [hg_hdm, hg_eqp, two_smul, add_sub_cancel_right] at hbound
    have hnorm_g : ‖g₁‖ = Real.sqrt 2 := by rw [norm_fin2]; norm_num [g₁]
    rw [hnorm_g] at hbound; simp [δ] at hbound

/-! ### Counterexample 4: Failure of `(AR10)` in the Appendix B remark -/

/-- **Erratum 4 counterexample (`appendix_B.tex:115-118`)**: disproves the Appendix B remark
claiming `(AR1)-(AR10)` follow from `(AH1)-(AH11)` at unit weights `ρ = 1`. With `Nu = 2`,
`n = 1`, `r(u, μ) = (u₁, -u₀)` (invertible 90° rotation) and `Φ = (1, 0)ᵀ` (injective), both
`HdmRegularity` and `EqpCoreRegularityAt` (`(AR1)-(AR9)`, via `eqp_regularity_one_to_nine_of_hdm`)
hold, yet `eqpResidual(y, μ; 1) = Φᵀ r(Φ y, μ) = 0`, so `eqpJacobianAvg` vanishes and is not
invertible. -/
theorem counterexample_appendixB_remark_AR10 :
    ∃ (P : ParametricHDM) (n : ℕ) (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
      (Ucal : Set E(P.Nu)) (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ)
      (uStar : E(P.Nμ) → E(P.Nu)),
      0 < P.Nu ∧ 0 < P.Nμ ∧ 0 < P.Nc ∧ 0 < P.Ne ∧ 0 < n ∧
      IsOpen Ucal ∧ Convex ℝ Ucal ∧ Bornology.IsBounded Ucal ∧
      IsOpen Ycal ∧ Convex ℝ Ycal ∧ Bornology.IsBounded Ycal ∧
      IsOpen P.Dcal ∧ Function.Injective (matToCLM Phi) ∧ matToCLM Phi '' Ycal ⊆ Ucal ∧
      HdmRegularity P Ucal θ τ uStar ∧
      EqpCoreRegularityAt P Phi (allOnesWeights P.Ne) Ycal θ τ ∧
      (∀ μ ∈ P.Dcal, uStar μ ∈ Ucal) ∧
      ¬ (eqpJacobianAvg P Phi 0 0 0 (allOnesWeights P.Ne)).IsInvertible := by
  let J : E(2) →L[ℝ] E(2) := LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ WithLp.toLp 2 ![u 1, -u 0],
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm],
    map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  have hJ_apply : ∀ u : E(2), J u = WithLp.toLp 2 ![u 1, -u 0] := fun _ ↦ rfl
  have hJ_inv : J.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse (g := -J)
    (by ext u i; fin_cases i <;> simp [hJ_apply]) (by ext u i; fin_cases i <;> simp [hJ_apply])
  have hJ_inv_norm : ‖J.inverse‖ ≤ 1 := by
    rw [ContinuousLinearMap.inverse_eq (f := J) (g := -J)
      (by ext u i; fin_cases i <;> simp [hJ_apply])
      (by ext u i; fin_cases i <;> simp [hJ_apply]), norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul, norm_fin2, norm_fin2]
    exact le_of_eq (congrArg Real.sqrt (by simp [hJ_apply]; ring))
  let P : ParametricHDM := {
    Nu := 2, Nμ := 1, Nc := 1, Ne := 1, Nue := fun _ ↦ 2, Nue' := fun _ ↦ 2,
    Dcal := Metric.ball (0 : E(1)) 1, μl := fun _ ↦ -1 / 2, μu := fun _ ↦ 1 / 2,
    Pe := fun _ ↦ 1, Pe' := fun _ ↦ 1, re := fun _ u _ _ ↦ J u, je := fun _ _ _ ↦ 0,
    ce := fun _ _ _ ↦ 0 }
  let Phi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Ucal : Set E(P.Nu) := Metric.ball (0 : E(2)) 2
  let Ycal : Set E(1) := Metric.ball (0 : E(1)) 2
  let θ : E(P.Nc) := 0; let τ : ℝ := 1; let uStar : E(P.Nμ) → E(P.Nu) := fun _ ↦ 0
  have hres : ∀ u μ, residual P u μ = J u + 0 := fun u μ ↦ by
    rw [residual_def, Fin.sum_univ_one]; simp [P, elemState_def, matToCLM_one]
  have hside : ∀ u μ, sideConstraint P u μ = (0 : E(P.Nu) →L[ℝ] E(P.Nc)) u := fun u μ ↦ by
    rw [sideConstraint_def, Fin.sum_univ_one]; simp [P]
  have hal : ∀ u μ, augLag P u μ θ τ = 0 * ⟪(0 : E(2)), u⟫_ℝ + 0 * ‖u‖ ^ 2 + 0 := fun u μ ↦ by
    rw [augLag_def, augLagLagrangian_def, qoi_def, hside]; simp [P]
  have hPhi_apply : ∀ y : E(1), matToCLM Phi y = WithLp.toLp 2 ![y 0, 0] := fun y ↦ by
    ext i; fin_cases i <;> simp [matToCLM_apply, Phi]
  have hPhi_inj : Function.Injective (matToCLM Phi) := fun y₁ y₂ hy ↦ fin1_ext <| by
    have h0 := congrArg (fun v : E(2) ↦ v 0) hy; simpa [hPhi_apply] using h0
  have hsub : matToCLM Phi '' Ycal ⊆ Ucal := by
    rintro x ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_fin1] at hy
    rw [Metric.mem_ball, dist_zero_right, hPhi_apply, norm_fin2]
    simpa [Real.sqrt_sq_eq_abs] using hy
  have hAH : HdmRegularity P Ucal θ τ uStar :=
    ⟨hdmCore_of_clm_quad J (fun _ ↦ 0) 0 θ τ 0 0 0 (fun _ ↦ 0)
        contDiffOn_const contDiffOn_const hres hside hal,
      ⟨1, zero_le_one, fun u₁ _ u₂ _ μ _ ↦ by
        rw [hdmJacobianAvg_of_linear _ _ hres]; exact ⟨hJ_inv, hJ_inv_norm⟩⟩,
      ⟨by rw [isUniquePrimalSol_iff]; refine fun μ _ ↦ ⟨?_, fun u hu ↦ ?_⟩
          · rw [hres]; simp [uStar]
          · rw [hres, add_zero] at hu
            calc u = J.inverse (J u) := (hJ_inv.inverse_apply_self u).symm
              _ = 0 := by rw [hu, map_zero],
        (Bornology.isBounded_singleton (x := (0 : E(2)))).subset fun x ⟨μ, _, hμ⟩ ↦ by
          simp [← hμ, uStar]⟩⟩
  have heqp_zero : ∀ y μ, eqpResidual P Phi y μ (allOnesWeights 1) = (0 : E(1) →L[ℝ] E(1)) y + 0 :=
    fun y μ ↦ by
      rw [eqpResidual_allOnes, romResidual_def, hres, add_zero]; apply fin1_ext
      simp [matToCLM_apply, hPhi_apply, Phi, hJ_apply]
  refine ⟨P, 1, Phi, Ucal, Ycal, θ, τ, uStar,
    by decide, by decide, by decide, by decide, by decide,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, hPhi_inj, hsub, hAH,
    eqp_regularity_one_to_nine_of_hdm P Phi Metric.isOpen_ball Metric.isOpen_ball hsub
      hAH.toHdmCoreRegularity,
    fun μ _ ↦ by simp [Ucal, uStar], ?_⟩
  rw [eqpJacobianAvg_of_linear _ _ _ _ heqp_zero]
  exact isInvertible_not_zero 1 Nat.one_pos

/-! ### Counterexample 5: Pointwise `(AR)` breaks `thm:globconv` -/

/-- **Erratum 5 counterexample (`trammo.tex:334-355`)**: shows `thm:globconv` fails when `(AR)`
(`EqpRegularity`, `EqpParamDerivBounded`) holds only pointwise across `ρ ∈ Rcal` without
uniform-in-`k` EQP bounds. At `μ_k = 0`, `Δ_k = 1`, `ρ_k = (1/(k+1), 1/(k+1)^2, 1)`, the EQP
models satisfy all pointwise `(AH)`/`(AR)` hypotheses, `InexactTRBaseAssumptions`, and the
`eqn:eqp_tol_cond` tolerance condition at `Ξ_k = {0}`, and `liminf ‖χ_m(μ_k)‖ = 0`, yet
`(AT4)` fails and `liminf ‖χ(μ_k)‖ = 1 / 2 ≠ 0`. -/
theorem counterexample_thm_globconv_pointwise_AR :
    ∃ (P : ParametricHDM) (n : ℕ) (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
      (Ucal : Set E(P.Nu)) (Ycal : Set E(n)) (Rcal : Set E(P.Ne))
      (θ : E(P.Nc)) (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ)
      (uStar : E(P.Nμ) → E(P.Nu)) (yHatStar lamHatStar : E(P.Nμ) → E(n))
      (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n)) (ρSeq : ℕ → E(P.Ne))
      (μSeq : ℕ → E(P.Nμ)) (ΔSeq : ℕ → ℝ) (δSeq : ℕ → EqpTolerances),
      0 < P.Nu ∧ 0 < P.Nμ ∧ 0 < P.Nc ∧ 0 < P.Ne ∧ 0 < n ∧ 0 < τ ∧
      (∀ i, P.μl i ≤ P.μu i) ∧ Optimization.euclideanBox P.μl P.μu ⊆ P.Dcal ∧
      IsOpen Ucal ∧ Convex ℝ Ucal ∧ Bornology.IsBounded Ucal ∧
      IsOpen Ycal ∧ Convex ℝ Ycal ∧ Bornology.IsBounded Ycal ∧
      IsOpen P.Dcal ∧ Function.Injective (matToCLM Phi) ∧
      HdmRegularity P Ucal θ τ uStar ∧ HdmParamDerivBounded P Ucal ∧
      EqpRegularity P Phi Rcal Ycal θ τ yTildeStar ∧
      (∀ ρ ∈ Rcal, EqpParamDerivBounded P Phi Ycal ρ) ∧ allOnesWeights P.Ne ∈ Rcal ∧
      IsUniqueRomPrimalSol P Phi yHatStar ∧
      DifferentiableOn ℝ uStar P.Dcal ∧
      (∀ ρ ∈ Rcal, DifferentiableOn ℝ (yTildeStar ρ) P.Dcal) ∧
      (∀ μ ∈ P.Dcal, uStar μ ∈ Ucal ∧ matToCLM Phi (yHatStar μ) ∈ Ucal ∧
        yHatStar μ ∈ Ycal ∧ ∀ ρ ∈ Rcal, yTildeStar ρ μ ∈ Ycal) ∧
      let F := fun ν ↦ reducedAugLag P uStar ν θ τ
      let m := fun k ν ↦ eqpReducedAugLag P Phi (yTildeStar (ρSeq k)) ν (ρSeq k) θ τ
      InexactTRBaseAssumptions F m (Optimization.euclideanBox P.μl P.μu) P.Dcal μSeq ΔSeq ∧
      (∀ k, (δSeq k).Nonneg ∧ ρSeq k ∈ Rcal ∧
        ρSeq k ∈ eqpConstraintIntersection P Phi {μSeq k} yHatStar lamHatStar (fun _ ↦ 0)
          θ τ domainVol elemVol (δSeq k) ∧
        (δSeq k).δrp ≤ (6 / (6 * 1)) * min ‖critMeasure (m k) P.μl P.μu (μSeq k)‖ (ΔSeq k) ∧
        (δSeq k).δlra = 0 ∧ (δSeq k).δlga = 0 ∧ (δSeq k).δc = 0 ∧
        (δSeq k).δdcy = 0 ∧ (δSeq k).δdcμ = 0) ∧
      (¬ ∃ ξ > 0, ∀ k, ‖gradient (m k) (μSeq k) - gradient F (μSeq k)‖ ≤
        ξ * min ‖critMeasure (m k) P.μl P.μu (μSeq k)‖ (ΔSeq k)) ∧
      Filter.liminf (fun k ↦ ‖critMeasure (m k) P.μl P.μu (μSeq k)‖) Filter.atTop = 0 ∧
      Filter.liminf (fun k ↦ ‖critMeasure F P.μl P.μu (μSeq k)‖) Filter.atTop ≠ 0 := by
  let oneVec : E(1) := WithLp.toLp 2 (fun _ ↦ 1)
  let P : ParametricHDM := {
    Nu := 1, Nμ := 1, Nc := 1, Ne := 3, Nue := fun _ ↦ 1, Nue' := fun _ ↦ 1,
    Dcal := Metric.ball (0 : E(1)) 2, μl := fun _ ↦ -1 / 2, μu := fun _ ↦ 1 / 2,
    Pe := fun _ ↦ 1, Pe' := fun _ ↦ 1,
    re := fun e u _ _ ↦ if e = 0 then u else if e = 1 then -oneVec else 0,
    je := fun e u μ ↦ if e = 2 then u 0 * μ 0 else 0, ce := fun _ _ _ ↦ 0 }
  let Phi : Matrix (Fin P.Nu) (Fin 1) ℝ := 1
  let Ucal : Set E(P.Nu) := Metric.ball (0 : E(1)) 2
  let Ycal : Set E(1) := Metric.ball (0 : E(1)) 2
  let θ : E(P.Nc) := 0; let τ : ℝ := 1; let domainVol : ℝ := 1
  let elemVol : Fin P.Ne → ℝ := fun e ↦ if e = 2 then 1 else 0
  let ρSeq : ℕ → E(P.Ne) := fun k ↦ WithLp.toLp 2 ![1 / (k + 1 : ℝ), 1 / ((k + 1 : ℝ) ^ 2), 1]
  let Rcal : Set E(P.Ne) := {allOnesWeights 3} ∪ Set.range ρSeq
  let uStar : E(P.Nμ) → E(P.Nu) := fun _ ↦ oneVec; let yHatStar : E(P.Nμ) → E(1) := uStar
  let lamHatStar : E(P.Nμ) → E(1) := fun μ ↦ μ; let μSeq : ℕ → E(P.Nμ) := fun _ ↦ 0
  let yTildeStar : E(P.Ne) → E(P.Nμ) → E(1) := fun ρ _ ↦ (ρ 1 / ρ 0) • oneVec
  let ΔSeq : ℕ → ℝ := fun _ ↦ 1
  let δSeq : ℕ → EqpTolerances := fun k ↦ ⟨0, (k : ℝ) / ((k + 1 : ℝ) ^ 2), 0, 0, 0, 0, 0, 0, 0⟩
  have hΦ : matToCLM Phi = ContinuousLinearMap.id ℝ E(1) := matToCLM_one 1
  have hres : ∀ u μ, residual P u μ = ContinuousLinearMap.id ℝ E(1) u + (-oneVec) := fun u μ ↦ by
    rw [residual_def, Fin.sum_univ_three]; simp [P, elemState_def, matToCLM_one]
  have hside : ∀ u μ, sideConstraint P u μ = (0 : E(P.Nu) →L[ℝ] E(P.Nc)) u := fun u μ ↦ by
    rw [sideConstraint_def, Fin.sum_univ_three]; simp [P]
  have hrom_side : ∀ y μ, romSideConstraint P Phi y μ = 0 := fun y μ ↦ by
    rw [romSideConstraint_def, hside]; simp
  have heqp_side0 : ∀ y μ ρ, eqpSideConstraint P Phi y μ ρ = 0 := fun y μ ρ ↦ by
    rw [eqpSideConstraint_eq, Fin.sum_univ_three]; simp [P]
  have hal : ∀ u μ, augLag P u μ θ τ = u 0 * μ 0 := fun u μ ↦ by
    rw [augLag_def, augLagLagrangian_def, qoi_def, hside, Fin.sum_univ_three]
    simp [P, elemState_def, matToCLM_one]
  have hρ_prop : ∀ ρ ∈ Rcal, ρ 0 ≠ 0 ∧ 0 < ρ 0 ∧ ρ 2 = 1 ∧ |ρ 1 / ρ 0| ≤ 1 := by
    intro ρ hρ
    rcases hρ with rfl | ⟨k, rfl⟩
    · simp
    · have hk1 : (0 : ℝ) < k + 1 := by positivity
      have h0 : ρSeq k 0 = 1 / (k + 1 : ℝ) := rfl; have h2 : ρSeq k 2 = 1 := rfl
      have h1 : ρSeq k 1 = 1 / ((k + 1 : ℝ) ^ 2) := rfl
      rw [h0, h1, h2]
      have hq : (1 / ((k + 1 : ℝ) ^ 2)) / (1 / (k + 1 : ℝ)) = 1 / (k + 1 : ℝ) := by
        field_simp [hk1.ne']
      rw [hq, abs_of_pos (one_div_pos.mpr hk1)]
      exact ⟨(one_div_pos.mpr hk1).ne', one_div_pos.mpr hk1, rfl,
        div_le_one_of_le₀ (by linarith) hk1.le⟩
  have heqp_res : ∀ ρ y μ, eqpResidual P Phi y μ ρ =
      (ρ 0 • ContinuousLinearMap.id ℝ E(1)) y + (-(ρ 1 • oneVec)) := fun ρ y μ ↦ by
    rw [eqpResidual_eq, Fin.sum_univ_three]; simp [P, Phi, romElemBasis_eq, matToCLM_one]
  have heqp_side : ∀ ρ y μ,
      eqpSideConstraint P Phi y μ ρ = (0 : E(1) →L[ℝ] E(P.Nc)) y := fun ρ y μ ↦ by
    rw [eqpSideConstraint_eq, Fin.sum_univ_three]; simp [P]
  have heqp_al : ∀ ρ ∈ Rcal, ∀ y μ, eqpAugLag P Phi y μ ρ θ τ = y 0 * μ 0 := fun ρ hρ y μ ↦ by
    rw [eqpAugLag_eq, eqpAugLagLagrangian_eq, eqpQoi_eq, heqp_side, Fin.sum_univ_three]
    simp [P, Phi, romElemBasis_eq, matToCLM_one, (hρ_prop ρ hρ).2.2.1]
  have mul0_core : ∀ (R : E(1) → E(1) → E(1)) (L : E(1) → E(1) → ℝ) (C : E(1) → E(1) → E(1))
      (a : ℝ) (b : E(1)), (∀ x μ, R x μ = (a • ContinuousLinearMap.id ℝ E(1)) x + b) →
      (∀ x μ, C x μ = (0 : E(1) →L[ℝ] E(1)) x) → (∀ x μ, L x μ = x 0 * μ 0) →
      ContDiffOn ℝ 1 (fun p : E(1) × E(1) ↦ L p.1 p.2) (Metric.ball 0 2 ×ˢ Metric.ball 0 2) ∧
      (∃ K : NNReal, ∀ μ ∈ Metric.ball (0 : E(1)) 2,
        LipschitzOnWith K (fun x ↦ L x μ) (Metric.ball 0 2)) ∧
      (∃ K : NNReal, ∀ μ ∈ Metric.ball (0 : E(1)) 2,
        LipschitzOnWith K (fun x ↦ fderiv ℝ (fun v ↦ L v μ) x) (Metric.ball 0 2)) ∧
      (∃ K : NNReal, ∀ μ ∈ Metric.ball (0 : E(1)) 2,
        LipschitzOnWith K (fun x ↦ fderiv ℝ (fun ν ↦ L x ν) μ) (Metric.ball 0 2)) := by
    intro R L C a b _ _ hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (fun p : E(1) × E(1) ↦ L p.1 p.2) = fun p ↦ p.1 0 * p.2 0 from
        funext fun p ↦ hL p.1 p.2]
      exact (((coordCLM 0).comp (fst ℝ E(1) E(1))).contDiff.contDiffOn).mul
        (((coordCLM 0).comp (snd ℝ E(1) E(1))).contDiff.contDiffOn)
    · refine ⟨2, fun μ hμ ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun x _ y _ ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_fin1] at hμ
      rw [Real.norm_eq_abs, hL x μ, hL y μ, show x 0 * μ 0 - y 0 * μ 0 = (x - y) 0 * μ 0 by
        simp; ring, abs_mul, ← norm_fin1]
      exact (mul_le_mul_of_nonneg_left hμ.le (norm_nonneg _)).trans_eq (by norm_num; ring)
    · refine ⟨0, fun μ _ ↦ ?_⟩
      simp_rw [show ∀ x, fderiv ℝ (fun v ↦ L v μ) x = μ 0 • coordCLM 0 from fun x ↦ by
        rw [show (fun v ↦ L v μ) = ⇑(μ 0 • coordCLM 0) from funext fun v ↦ by
          rw [hL]; simp [coordCLM_apply, mul_comm]]
        exact ContinuousLinearMap.fderiv _]
      exact lipschitzOnWith_const_zero _ _
    · refine ⟨1, fun μ _ ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun x _ y _ ↦ ?_⟩
      simp_rw [show ∀ x, fderiv ℝ (fun ν ↦ L x ν) μ = x 0 • coordCLM 0 from fun x ↦ by
        rw [show (fun ν ↦ L x ν) = ⇑(x 0 • coordCLM 0) from funext fun ν ↦ by
          rw [hL]; simp [coordCLM_apply]]
        exact ContinuousLinearMap.fderiv _]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, show |(x 0 - y 0)| = ‖x - y‖ from by
        rw [norm_fin1]; rfl]
      simpa using mul_le_mul_of_nonneg_left (norm_coordCLM_le 0) (norm_nonneg (x - y))
  have hu_sol : IsUniquePrimalSol P uStar := by
    rw [isUniquePrimalSol_iff]; refine fun μ _ ↦ ⟨?_, fun u hu ↦ ?_⟩
    · rw [hres]; simp [uStar]
    · rw [hres] at hu; simpa [uStar, add_eq_zero_iff_eq_neg] using hu
  obtain ⟨h1, _, _, h4, h5, h6, _, h8, _⟩ := coreProps_of_clm_quad (residual P)
    (fun _ _ ↦ (0 : ℝ)) (sideConstraint P) (ContinuousLinearMap.id ℝ E(1))
    (fun _ ↦ -oneVec) 0 0 0 0 (fun _ ↦ 0) contDiffOn_const contDiffOn_const
    hres hside (fun _ _ ↦ by simp)
  obtain ⟨hl1, hl2, hl3, hl4⟩ := mul0_core (residual P) (fun u μ ↦ augLag P u μ θ τ)
    (sideConstraint P) 1 (-oneVec) (by simpa using hres) hside hal
  have hAH : HdmRegularity P Ucal θ τ uStar :=
    ⟨⟨h1, hl1, hl2, h4, h5, h6, hl3, h8, hl4⟩,
      ⟨1, zero_le_one, fun u₁ _ u₂ _ μ _ ↦ by
        rw [hdmJacobianAvg_of_linear _ _ hres]
        simpa only [one_smul, inv_one, abs_one] using D_inv_smul_id 1 1 one_ne_zero⟩,
      ⟨hu_sol, (Bornology.isBounded_singleton (x := oneVec)).subset fun x ⟨μ, _, hμ⟩ ↦ by
        simp [← hμ, uStar]⟩⟩
  have hAR : EqpRegularity P Phi Rcal Ycal θ τ yTildeStar := fun ρ hρ ↦ by
    obtain ⟨hρne, _, _, _⟩ := hρ_prop ρ hρ
    obtain ⟨g1, _, _, g4, g5, g6, _, g8, _⟩ := coreProps_of_clm_quad
      (fun y μ ↦ eqpResidual P Phi y μ ρ) (fun _ _ ↦ (0 : ℝ))
      (fun y μ ↦ eqpSideConstraint P Phi y μ ρ) (ρ 0 • ContinuousLinearMap.id ℝ E(1))
      (fun _ ↦ -(ρ 1 • oneVec)) 0 0 0 0 (fun _ ↦ 0) contDiffOn_const contDiffOn_const
      (heqp_res ρ) (heqp_side ρ) (fun _ _ ↦ by simp)
    obtain ⟨gl1, gl2, gl3, gl4⟩ := mul0_core (fun y μ ↦ eqpResidual P Phi y μ ρ)
      (fun y μ ↦ eqpAugLag P Phi y μ ρ θ τ) (fun y μ ↦ eqpSideConstraint P Phi y μ ρ)
      (ρ 0) (-(ρ 1 • oneVec)) (heqp_res ρ) (heqp_side ρ) (heqp_al ρ hρ)
    refine ⟨⟨g1, gl1, gl2, g4, g5, g6, gl3, g8, gl4⟩,
      ⟨|(ρ 0)⁻¹|, by positivity, fun y₁ _ y₂ _ μ _ ↦ by
        rw [eqpJacobianAvg_of_linear _ _ _ _ (heqp_res ρ)]; exact D_inv_smul_id 1 (ρ 0) hρne⟩,
      ⟨by rw [isUniqueEqpPrimalSol_eq]; refine fun μ _ ↦ ⟨?_, fun y hy ↦ ?_⟩
          · rw [heqp_res]
            exact (unique_smul_sub (ρ 0) hρne (ρ 1 • oneVec) (yTildeStar ρ μ)).mpr
              (by simp [yTildeStar, smul_smul, div_eq_inv_mul])
          · rw [heqp_res] at hy
            simpa [yTildeStar, smul_smul, div_eq_inv_mul] using
              (unique_smul_sub (ρ 0) hρne (ρ 1 • oneVec) y).mp hy,
        (Bornology.isBounded_singleton (x := (ρ 1 / ρ 0) • oneVec)).subset
          fun x ⟨μ, _, hμ⟩ ↦ by simp [← hμ, yTildeStar]⟩⟩
  have hmem1 : oneVec ∈ Metric.ball (0 : E(1)) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_fin1]; norm_num [oneVec]
  let F := fun ν ↦ reducedAugLag P uStar ν θ τ
  let m := fun k ν ↦ eqpReducedAugLag P Phi (yTildeStar (ρSeq k)) ν (ρSeq k) θ τ
  have hF_eq : ∀ ν, F ν = ν 0 := fun ν ↦ by
    rw [show F ν = reducedAugLag P uStar ν θ τ from rfl, reducedAugLag_def, hal]
    simp [uStar, oneVec]
  have hm_eq : ∀ k ν, m k ν = (1 / (k + 1 : ℝ)) * ν 0 := fun k ν ↦ by
    have hk_in : ρSeq k ∈ Rcal := Or.inr ⟨k, rfl⟩
    rw [show m k ν = eqpReducedAugLag P Phi (yTildeStar (ρSeq k)) ν (ρSeq k) θ τ from rfl,
      eqpReducedAugLag_eq, heqp_al _ hk_in]
    have h0 : ρSeq k 0 = 1 / (k + 1 : ℝ) := rfl; have h1 : ρSeq k 1 = 1 / ((k + 1 : ℝ) ^ 2) := rfl
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    simp only [yTildeStar, oneVec, PiLp.smul_apply, smul_eq_mul, mul_one, h0, h1]
    field_simp [hk1.ne']
  have hgradF : ∀ x, gradient F x = oneVec := fun x ↦
    gradient_fin1_of_hasDerivAt hF_eq (hasDerivAt_id (x 0))
  have hgradm : ∀ k x, gradient (m k) x = (1 / (k + 1 : ℝ)) • oneVec := fun k x ↦ by
    rw [gradient_fin1_of_hasDerivAt (hm_eq k)
      (by simpa using hasDerivAt_const_mul_fn _ (hasDerivAt_id (x 0)))]
    ext i; fin_cases i; simp [oneVec]
  have hlu : ∀ i : Fin 1, P.μl i ≤ P.μu i := fun _ ↦ by norm_num [P]
  have hχ_m : ∀ k ≥ 1, ‖critMeasure (m k) P.μl P.μu (μSeq k)‖ = 1 / (k + 1 : ℝ) := fun k hk ↦ by
    dsimp only [μSeq]
    rw [critMeasure_def, sub_zero, norm_fin1, boxProj_apply_eq_max_min hlu, hgradm]
    have hle1 : 1 / (k + 1 : ℝ) ≤ 1 / 2 := by
      rw [one_div_le (by positivity) (by norm_num)]; norm_num
      exact_mod_cast (by omega : 2 ≤ k + 1)
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hval : (0 - (1 / (k + 1 : ℝ)) • oneVec) 0 = -(1 / (k + 1 : ℝ)) := by simp [oneVec]
    rw [hval, min_eq_left (by rw [show P.μu 0 = 1 / 2 by rfl]; linarith),
      max_eq_left (by rw [show P.μl 0 = -1 / 2 by rfl]; linarith), abs_neg, abs_of_pos hpos]
  have hχ_m0 : ‖critMeasure (m 0) P.μl P.μu (μSeq 0)‖ = 1 / 2 := by
    dsimp only [μSeq]; rw [critMeasure_def, sub_zero, norm_fin1, (boxProj_apply_eq_cases hlu _ 0).1]
    · norm_num [P]
    · rw [hgradm]; norm_num [P, oneVec]
  have hχ_F : ∀ k, ‖critMeasure F P.μl P.μu (μSeq k)‖ = 1 / 2 := fun k ↦ by
    dsimp only [μSeq]; rw [critMeasure_def, sub_zero, norm_fin1, (boxProj_apply_eq_cases hlu _ 0).1]
    · norm_num [P]
    · rw [hgradF]; norm_num [P, oneVec]
  refine ⟨P, 1, Phi, Ucal, Ycal, Rcal, θ, τ, domainVol, elemVol, uStar, yHatStar, lamHatStar,
    yTildeStar, ρSeq, μSeq, ΔSeq, δSeq,
    by decide, by decide, by decide, by decide, by decide, one_pos, hlu, ?_,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    Metric.isOpen_ball, by rw [hΦ]; exact Function.injective_id,
    hAH, paramDeriv_const_zero _ _ _ (fun u ↦ ⟨_, hres u⟩), hAR,
    fun ρ _ ↦ paramDeriv_const_zero _ _ _ (fun y ↦ ⟨_, heqp_res ρ y⟩),
    Or.inl rfl, ?_, differentiableOn_const _, fun ρ _ ↦ differentiableOn_const _, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ; rw [Optimization.mem_euclideanBox_iff] at hμ
    rw [Metric.mem_ball, dist_zero_right, norm_fin1]
    have h0 := hμ 0; dsimp [P] at h0; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [isUniqueRomPrimalSol_iff]; intro μ hμ
    have hr_eq : ∀ y, romResidual P Phi y μ = residual P y μ := fun y ↦ by
      rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
        matToCLM_one, ContinuousLinearMap.id_apply]
    simp_rw [hr_eq]; exact hu_sol μ hμ
  · refine fun μ _ ↦ ⟨hmem1, by rw [hΦ]; exact hmem1, hmem1, fun ρ hρ ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_fin1, show yTildeStar ρ μ 0 = ρ 1 / ρ 0 by
      simp [yTildeStar, oneVec]]
    exact lt_of_le_of_lt (hρ_prop ρ hρ).2.2.2 one_lt_two
  · have hm_grad : ∀ k,
        gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar (ρSeq k)) ν (ρSeq k) θ τ) =
          fun _ ↦ (1 / (k + 1 : ℝ)) • oneVec := fun k ↦ funext (hgradm k)
    refine {
      F_contDiffOn := by
        rw [show (fun ν ↦ reducedAugLag P uStar ν θ τ) = ⇑(coordCLM 0) from funext hF_eq]
        exact (coordCLM 0).contDiff.contDiffOn
      F_bddBelow := ⟨-1 / 2, by
        rintro _ ⟨μ, hμ, rfl⟩; change -1 / 2 ≤ F μ; rw [hF_eq μ]
        exact (Optimization.mem_euclideanBox_iff.mp hμ 0).1⟩
      m_contDiffOn := fun k ↦ by
        rw [show (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar (ρSeq k)) ν (ρSeq k) θ τ) =
          ⇑((1 / (k + 1 : ℝ)) • coordCLM 0) from funext (hm_eq k)]
        exact ((1 / (k + 1 : ℝ)) • coordCLM 0).contDiff.contDiffOn
      exists_hessian_bounds := ⟨1, zero_lt_one, 2, one_lt_two,
        fun x _ ↦ by
          have hg : gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) = fun _ ↦ oneVec :=
            funext hgradF
          rw [Optimization.gradHessian_eq_of_hasFDerivAt (H := 0)
            (by rw [hg]; exact hasFDerivAt_const oneVec x), norm_zero]; norm_num,
        fun k x _ ↦ by
          rw [Optimization.gradHessian_eq_of_hasFDerivAt (H := 0)
            (by rw [hm_grad k]; exact hasFDerivAt_const _ x), norm_zero]; norm_num⟩
      exists_beta_bound := ⟨1, one_pos, fun k ↦ by
        simpa only [add_zero] using betaCurvature_le_of_hess_le le_rfl fun x _ ↦ by
          rw [Optimization.gradHessian_eq_of_hasFDerivAt (H := 0)
            (by rw [hm_grad k]; exact hasFDerivAt_const _ x), norm_zero]⟩ }
  · intro k
    have hk_in : ρSeq k ∈ Rcal := Or.inr ⟨k, rfl⟩
    refine ⟨⟨le_rfl, by positivity, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
      hk_in, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · rw [mem_eqpConstraintIntersection_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [mem_eqpDomainVolSet_iff, Fin.sum_univ_three]
        have h2 : ρSeq k 2 = 1 := rfl; simp [domainVol, elemVol, h2, δSeq]
      · rw [mem_eqpPrimalResSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
          matToCLM_one, ContinuousLinearMap.id_apply, hres, heqp_res]
        simp only [μSeq, yHatStar, uStar]
        have h0 : ρSeq k 0 = 1 / (k + 1 : ℝ) := rfl; have hk1 : (0 : ℝ) < k + 1 := by positivity
        have h1 : ρSeq k 1 = 1 / ((k + 1 : ℝ) ^ 2) := rfl
        rw [linfVecNorm_le_iff (by positivity)]; intro i; fin_cases i
        simp only [oneVec, h0, h1, δSeq, Fin.zero_eta, Fin.isValue, ContinuousLinearMap.id_apply,
          add_neg_cancel, smul_apply, zero_sub, neg_add_rev, neg_neg, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, Real.norm_eq_abs, one_div, mul_one]
        rw [show ((k + 1 : ℝ) ^ 2)⁻¹ + -((k + 1 : ℝ)⁻¹) = -((k : ℝ) / ((k + 1 : ℝ) ^ 2)) by
          field_simp [hk1.ne']; ring, abs_neg, abs_of_nonneg (by positivity)]
      · rw [mem_eqpLagAdjResSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        rw [romAdjointLagrangian_eq, eqpAdjointLagrangian_eq]
        simp_rw [show (fun w ↦ romQoi P Phi w (μSeq k)) = fun _ ↦ 0 from funext fun w ↦ by
            rw [romQoi_def, qoi_def, Fin.sum_univ_three]; simp [P, μSeq],
          show (fun w ↦ eqpQoi P Phi w (μSeq k) (ρSeq k)) = fun _ ↦ 0 from funext fun w ↦ by
            rw [eqpQoi_eq, Fin.sum_univ_three]; simp [P, μSeq], hrom_side, heqp_side0]
        simp [lamHatStar, μSeq, δSeq]
      · rw [mem_eqpLagGradSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        rw [romGradReconstructLagrangian_eq, eqpGradReconstructLagrangian_eq]
        simp_rw [show (fun ν ↦ romQoi P Phi (yHatStar (μSeq k)) ν) = ⇑(coordCLM 0) from
            funext fun ν ↦ by
              rw [romQoi_def, qoi_def, Fin.sum_univ_three]
              simp [P, Phi, yHatStar, uStar, oneVec, elemState_def, matToCLM_one, coordCLM_apply],
          show (fun ν ↦ eqpQoi P Phi (yHatStar (μSeq k)) ν (ρSeq k)) = ⇑(coordCLM 0) from
            funext fun ν ↦ by
              rw [eqpQoi_eq, Fin.sum_univ_three]; have h2 : ρSeq k 2 = 1 := rfl
              simp [P, Phi, yHatStar, uStar, oneVec, romElemBasis_eq, matToCLM_one,
                h2, coordCLM_apply],
          hrom_side, heqp_side0, lamHatStar, μSeq, map_zero, ContinuousLinearMap.zero_comp,
          sub_zero, sub_self]
        simp [δSeq]
      · rw [mem_eqpConstraintSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        rw [hrom_side, heqp_side0]; simp [δSeq]
      · rw [mem_eqpDcdmuSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        simp_rw [hrom_side, heqp_side0]; simp [δSeq]
      · rw [mem_eqpDcdySet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        simp_rw [hrom_side, heqp_side0]; simp [δSeq]
      · rw [mem_eqpSensResSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        rw [romSensResidual_eq, eqpSensResidual_eq,
          show (fun ν ↦ romResidual P Phi (yHatStar (μSeq k)) ν) = fun _ ↦ 0 from funext fun ν ↦ by
            rw [romResidual_def, hΦ, ContinuousLinearMap.id_apply, Matrix.transpose_one,
              matToCLM_one, ContinuousLinearMap.id_apply, hres]; simp [yHatStar, uStar],
          show (fun ν ↦ eqpResidual P Phi (yHatStar (μSeq k)) ν (ρSeq k)) =
            fun _ ↦ (ρSeq k 0 • ContinuousLinearMap.id ℝ E(1)) (yHatStar (μSeq k)) +
              -(ρSeq k 1 • oneVec) from funext fun ν ↦ heqp_res _ _ ν,
          fderiv_const_zero, fderiv_const_zero]
        simp [δSeq]
      · rw [mem_eqpLagQoiSet_iff]; intro μ hμ; rw [mem_singleton_iff.mp hμ]
        rw [romAugLagLagrangian_eq, eqpAugLagLagrangian_eq, augLagLagrangian_def,
          qoi_def, eqpQoi_eq, hside, heqp_side, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [P, μSeq, δSeq]
    · rw [show (6 : ℝ) / (6 * 1) = 1 by norm_num, one_mul]
      rcases k with _ | k
      · rw [hχ_m0]; dsimp [δSeq, ΔSeq]; norm_num
      · rw [hχ_m (k + 1) (by omega)]
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) + 1 := by positivity
        rw [min_eq_left ((one_div_le hk1 one_pos).mpr (by push_cast; linarith))]
        dsimp [δSeq]
        have hnum : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by linarith
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq (by field_simp [hk1.ne'])
  · rintro ⟨ξ, hξ, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ξ
    have h := hbound (k + 1)
    have hle1 : 1 / ((k + 1 : ℕ) + 1 : ℝ) ≤ 1 := by
      rw [one_div_le (by positivity) one_pos]; push_cast; linarith
    rw [hχ_m (k + 1) (by omega), hgradm, hgradF, min_eq_left hle1, norm_fin1] at h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, oneVec, mul_one] at h
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) + 1 := by positivity
    rw [show 1 / ((k + 1 : ℕ) + 1 : ℝ) - 1 = -((k + 1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) by
          push_cast; field_simp [hk1.ne']; ring,
      abs_neg, abs_of_pos (by positivity)] at h
    have hmul := (mul_le_mul_of_nonneg_right h hk1.le).trans_eq (by field_simp [hk1.ne'])
    rw [div_mul_cancel₀ _ hk1.ne'] at hmul
    linarith
  · have h_ev : (fun k ↦ ‖critMeasure (m k) P.μl P.μu (μSeq k)‖) =ᶠ[Filter.atTop]
        fun k : ℕ ↦ 1 / (k + 1 : ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ hχ_m k hk⟩
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' h_ev.symm).liminf_eq
  · rw [show (fun k ↦ ‖critMeasure (fun ν ↦ reducedAugLag P uStar ν θ τ) P.μl P.μu (μSeq k)‖) =
      fun _ ↦ 1 / 2 from funext hχ_F, Filter.liminf_const]
    norm_num

end

end Papers.arxiv_2405_14827

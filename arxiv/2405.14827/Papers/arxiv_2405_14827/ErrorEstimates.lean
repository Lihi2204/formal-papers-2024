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

public import Papers.arxiv_2405_14827.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Residual-Based Output and Gradient Error Estimates (Theorem 1)

Formalization of Section 3.3 (`hyperreduction.tex` lines 447–475) and the residual-based output
and gradient error bounds of Theorem 1 (`the:qoi_grad_errbnd`, Wen & Zahr, `arXiv:2405.14827v1`).

## Main declarations

- **Pointwise estimates**: `Papers.arxiv_2405_14827.the_qoi_errbnd_at`,
  `the_qoi_grad_errbnd_at`.
- **Uniform objective error bound**: `the_qoi_errbnd`.
- **Gradient error bounds**: `the_qoi_grad_errbnd_explicit`, `the_qoi_grad_errbnd_repaired`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Finset Set
open ContinuousLinearMap (fst snd)
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Private definitional bridges and abstract residual-to-gradient error bounds -/

private lemma romAugLag_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAugLag P Phi y μ θ τ = augLag P (matToCLM Phi y) μ θ τ := by rw [romAugLag_def]

private lemma eqpReducedAugLag_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yStar : E(P.Nμ) → E(n)) (μ : E(P.Nμ))
    (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpReducedAugLag P Phi yStar μ ρ θ τ = eqpAugLag P Phi (yStar μ) μ ρ θ τ := by
  rw [eqpReducedAugLag_def]

private lemma isInvertible_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    (A.adjoint).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := A.inverse.adjoint) ?_ ?_
  · rw [← ContinuousLinearMap.adjoint_comp, hA.inverse_comp_self]
    exact ContinuousLinearMap.adjoint_id
  · rw [← ContinuousLinearMap.adjoint_comp, hA.self_comp_inverse]
    exact ContinuousLinearMap.adjoint_id

private lemma inverse_adjoint_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    (A.adjoint).inverse = A.inverse.adjoint := by
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · rw [← ContinuousLinearMap.adjoint_comp, hA.inverse_comp_self]
    exact ContinuousLinearMap.adjoint_id
  · rw [← ContinuousLinearMap.adjoint_comp, hA.self_comp_inverse]
    exact ContinuousLinearMap.adjoint_id

private lemma norm_inverse_adjoint_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    ‖(A.adjoint).inverse‖ = ‖A.inverse‖ := by
  rw [inverse_adjoint_eq hA]
  exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A.inverse

private lemma norm_le_opNorm_inverse_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E →L[ℝ] E} (hA : A.IsInvertible) (x : E) :
    ‖x‖ ≤ ‖A.inverse‖ * ‖A x‖ := by
  calc ‖x‖ = ‖A.inverse (A x)‖ := by rw [hA.inverse_apply_self]
    _ ≤ ‖A.inverse‖ * ‖A x‖ := A.inverse.le_opNorm (A x)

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

private lemma contDiffOn_first_arg {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E × F → G} {U : Set E} {D : Set F}
    (hΦ : ContDiffOn ℝ 1 Φ (U ×ˢ D)) {y : F} (hy : y ∈ D) :
    ContDiffOn ℝ 1 (fun v ↦ Φ (v, y)) U :=
  hΦ.comp (f := fun v ↦ (v, y)) (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ hx ↦ ⟨hx, hy⟩

private lemma norm_fderiv_le_of_lipschitzOn_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E}
    (hS : IsOpen S) {K : NNReal} (hf : LipschitzOnWith K f S) {x : E} (hx : x ∈ S) :
    ‖fderiv ℝ f x‖ ≤ K :=
  norm_fderiv_le_of_lipschitzOn ℝ (hS.mem_nhds hx) hf

private lemma segment_fderiv_integral_apply_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S) (hf : ContDiffOn ℝ 1 f S)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (x₂ + t • (x₁ - x₂))) (x₁ - x₂) = f x₁ - f x₂ := by
  let γ : ℝ → E := fun t ↦ x₂ + t • (x₁ - x₂)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hconv.add_smul_sub_mem hx₂ hx₁ ht
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hfd_cont : ContinuousOn (fderiv ℝ f) S := hf.continuousOn_fderiv_of_isOpen hS le_rfl
  have hcomp_cont : ContinuousOn (fun t ↦ fderiv ℝ f (γ t)) (Set.uIcc (0 : ℝ) 1) :=
    hfd_cont.comp hγ_cont.continuousOn hγ_mem
  have hint : IntervalIntegrable (fun t ↦ fderiv ℝ f (γ t)) MeasureTheory.volume 0 1 :=
    hcomp_cont.intervalIntegrable
  have hcomm := (ContinuousLinearMap.apply ℝ F (x₁ - x₂)).intervalIntegral_comp_comm hint
  change (ContinuousLinearMap.apply ℝ F (x₁ - x₂))
      (∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t)) = _
  rw [← hcomm]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (γ s)) ((fderiv ℝ f (γ t)) (x₁ - x₂)) t := by
    intro t ht
    have hAt : ContDiffAt ℝ 1 f (γ t) :=
      (hf (γ t) (hγ_mem t ht)).contDiffAt (hS.mem_nhds (hγ_mem t ht))
    have hf_at := (hAt.differentiableAt one_ne_zero).hasFDerivAt
    have hγ_at : HasDerivAt γ (x₁ - x₂) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x₁ - x₂)).const_add x₂
    exact hf_at.comp_hasDerivAt t hγ_at
  have hint_v :
      IntervalIntegrable (fun t ↦ (fderiv ℝ f (γ t)) (x₁ - x₂)) MeasureTheory.volume 0 1 :=
    (hcomp_cont.clm_apply continuousOn_const).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v
  simpa [γ] using hftc

private lemma abstract_state_err_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R : E → E} {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hR : ContDiffOn ℝ 1 R S) {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hR1 : R x₁ = 0) {MD : ℝ}
    (hD_inv : (∫ t in (0 : ℝ)..1, fderiv ℝ R (x₂ + t • (x₁ - x₂))).IsInvertible)
    (hD_bnd : ‖(∫ t in (0 : ℝ)..1, fderiv ℝ R (x₂ + t • (x₁ - x₂))).inverse‖ ≤ MD) :
    ‖x₁ - x₂‖ ≤ MD * ‖R x₂‖ := by
  set D := ∫ t in (0 : ℝ)..1, fderiv ℝ R (x₂ + t • (x₁ - x₂))
  have hDx : D (x₁ - x₂) = -R x₂ := by
    calc D (x₁ - x₂) = R x₁ - R x₂ := segment_fderiv_integral_apply_sub hS hconv hR hx₁ hx₂
      _ = -R x₂ := by rw [hR1, zero_sub]
  calc ‖x₁ - x₂‖ ≤ ‖D.inverse‖ * ‖D (x₁ - x₂)‖ := norm_le_opNorm_inverse_mul hD_inv (x₁ - x₂)
    _ = ‖D.inverse‖ * ‖R x₂‖ := by rw [hDx, norm_neg]
    _ ≤ MD * ‖R x₂‖ := mul_le_mul_of_nonneg_right hD_bnd (norm_nonneg _)

private lemma abstract_adjoint_err_le {d : ℕ} {R : E(d) → E(d)} {L : E(d) → ℝ} {S : Set E(d)}
    (hS : IsOpen S) {x₁ x₂ : E(d)} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    {L0 Lrx Llx : NNReal} {MD : ℝ} (hLip : LipschitzOnWith L0 L S)
    (hLrx : LipschitzOnWith Lrx (fderiv ℝ R) S) (hLlx : LipschitzOnWith Llx (fderiv ℝ L) S)
    (hD1_inv : (fderiv ℝ R x₁).IsInvertible) (hD1_bnd : ‖(fderiv ℝ R x₁).inverse‖ ≤ MD)
    (hD2_inv : (fderiv ℝ R x₂).IsInvertible) (hD2_bnd : ‖(fderiv ℝ R x₂).inverse‖ ≤ MD)
    {z₁ : E(d)} (z₂ : E(d)) (hadj1 : (fderiv ℝ R x₁).adjoint z₁ - gradient L x₁ = 0) :
    ‖z₁‖ ≤ MD * L0 ∧
      ‖z₁ - z₂‖ ≤ MD * (‖(fderiv ℝ R x₂).adjoint z₂ - gradient L x₂‖ +
        ((Lrx : ℝ) * (MD * L0) + Llx) * ‖x₁ - x₂‖) := by
  have hgrad1_norm : ‖gradient L x₁‖ ≤ L0 := by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E(d)), toDual_gradient]
    exact norm_fderiv_le_of_lipschitzOn_open hS hLip hx₁
  have hz1_eq : z₁ = (fderiv ℝ R x₁).adjoint.inverse (gradient L x₁) := by
    rw [sub_eq_zero] at hadj1
    exact ((isInvertible_adjoint hD1_inv).inverse_apply_eq.mpr hadj1.symm).symm
  have hz1_norm : ‖z₁‖ ≤ MD * L0 := by
    rw [hz1_eq]
    calc ‖(fderiv ℝ R x₁).adjoint.inverse (gradient L x₁)‖
        ≤ ‖(fderiv ℝ R x₁).adjoint.inverse‖ * ‖gradient L x₁‖ :=
          (fderiv ℝ R x₁).adjoint.inverse.le_opNorm _
      _ = ‖(fderiv ℝ R x₁).inverse‖ * ‖gradient L x₁‖ := by rw [norm_inverse_adjoint_eq hD1_inv]
      _ ≤ MD * L0 := mul_le_mul hD1_bnd hgrad1_norm (norm_nonneg _)
          (le_trans (norm_nonneg _) hD1_bnd)
  have hR_adj_diff : ‖((fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint) z₁‖ ≤
      Lrx * ‖x₁ - x₂‖ * (MD * L0) := by
    have h1 : ‖(fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint‖ =
        ‖fderiv ℝ R x₁ - fderiv ℝ R x₂‖ := by
      rw [← map_sub]
      exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _
    have h2 : ‖fderiv ℝ R x₁ - fderiv ℝ R x₂‖ ≤ Lrx * ‖x₁ - x₂‖ := by
      simpa [dist_eq_norm] using hLrx.dist_le_mul x₁ hx₁ x₂ hx₂
    calc ‖((fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint) z₁‖
        ≤ ‖(fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint‖ * ‖z₁‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Lrx * ‖x₁ - x₂‖) * (MD * L0) := by
          rw [h1]
          exact mul_le_mul h2 hz1_norm (norm_nonneg _) (mul_nonneg Lrx.coe_nonneg (norm_nonneg _))
      _ = Lrx * ‖x₁ - x₂‖ * (MD * L0) := rfl
  have hL_grad_diff : ‖gradient L x₂ - gradient L x₁‖ ≤ Llx * ‖x₁ - x₂‖ := by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E(d)), map_sub,
      toDual_gradient, toDual_gradient, norm_sub_rev]
    simpa [dist_eq_norm] using hLlx.dist_le_mul x₁ hx₁ x₂ hx₂
  have hz_eq : (fderiv ℝ R x₂).adjoint (z₂ - z₁) =
      ((fderiv ℝ R x₂).adjoint z₂ - gradient L x₂) + (gradient L x₂ - gradient L x₁) +
        ((fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint) z₁ := by
    rw [sub_eq_zero] at hadj1
    simp only [map_sub, sub_apply]
    rw [hadj1]
    abel
  refine ⟨hz1_norm, ?_⟩
  rw [norm_sub_rev]
  calc ‖z₂ - z₁‖ ≤ ‖(fderiv ℝ R x₂).adjoint.inverse‖ * ‖(fderiv ℝ R x₂).adjoint (z₂ - z₁)‖ :=
        norm_le_opNorm_inverse_mul (isInvertible_adjoint hD2_inv) (z₂ - z₁)
    _ = ‖(fderiv ℝ R x₂).inverse‖ * ‖(fderiv ℝ R x₂).adjoint (z₂ - z₁)‖ := by
        rw [norm_inverse_adjoint_eq hD2_inv]
    _ ≤ MD * (‖(fderiv ℝ R x₂).adjoint z₂ - gradient L x₂‖ +
        ((Lrx : ℝ) * (MD * L0) + Llx) * ‖x₁ - x₂‖) := by
        refine mul_le_mul hD2_bnd ?_ (norm_nonneg _) (le_trans (norm_nonneg _) hD2_bnd)
        rw [hz_eq]
        have htri : ‖((fderiv ℝ R x₂).adjoint z₂ - gradient L x₂) +
              (gradient L x₂ - gradient L x₁) +
              ((fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint) z₁‖ ≤
            ‖(fderiv ℝ R x₂).adjoint z₂ - gradient L x₂‖ + ‖gradient L x₂ - gradient L x₁‖ +
              ‖((fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint) z₁‖ := by
          linarith [norm_add_le ((fderiv ℝ R x₂).adjoint z₂ - gradient L x₂ +
              (gradient L x₂ - gradient L x₁))
            (((fderiv ℝ R x₁).adjoint - (fderiv ℝ R x₂).adjoint) z₁),
            norm_add_le ((fderiv ℝ R x₂).adjoint z₂ - gradient L x₂)
              (gradient L x₂ - gradient L x₁)]
        linarith

private lemma abstract_grad_err_le {d Nμ : ℕ} (R : E(d) → E(Nμ) → E(d))
    (L : E(d) → E(Nμ) → ℝ) {S : Set E(d)} (hS : IsOpen S) (hconv : Convex ℝ S)
    {μ : E(Nμ)} {x₁ x₂ : E(d)} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hR_cd : ContDiffOn ℝ 1 (fun v ↦ R v μ) S)
    {L0 Lrx Llx Lrmu Llmu : NNReal} {MD Mrmu : ℝ}
    (hLip : LipschitzOnWith L0 (fun v ↦ L v μ) S)
    (hLrx : LipschitzOnWith Lrx (fun v ↦ fderiv ℝ (fun w ↦ R w μ) v) S)
    (hLlx : LipschitzOnWith Llx (fun v ↦ fderiv ℝ (fun w ↦ L w μ) v) S)
    (hLrmu : LipschitzOnWith Lrmu (fun v ↦ fderiv ℝ (fun ν ↦ R v ν) μ) S)
    (hLlmu : LipschitzOnWith Llmu (fun v ↦ fderiv ℝ (fun ν ↦ L v ν) μ) S)
    (hMD : 0 ≤ MD)
    (hD_inv : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ R v μ) (x₂ + t • (x₁ - x₂))).IsInvertible)
    (hD_bnd : ‖(∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ R v μ) (x₂ + t • (x₁ - x₂))).inverse‖ ≤ MD)
    (hD1_inv : (fderiv ℝ (fun v ↦ R v μ) x₁).IsInvertible)
    (hD1_bnd : ‖(fderiv ℝ (fun v ↦ R v μ) x₁).inverse‖ ≤ MD)
    (hD2_inv : (fderiv ℝ (fun v ↦ R v μ) x₂).IsInvertible)
    (hD2_bnd : ‖(fderiv ℝ (fun v ↦ R v μ) x₂).inverse‖ ≤ MD)
    (hMrmu : ‖fderiv ℝ (fun ν ↦ R x₂ ν) μ‖ ≤ Mrmu)
    (hR1 : R x₁ μ = 0) {z₁ : E(d)} (z₂ : E(d))
    (hadj1 : (fderiv ℝ (fun v ↦ R v μ) x₁).adjoint z₁ - gradient (fun v ↦ L v μ) x₁ = 0) :
    ‖(fderiv ℝ (fun ν ↦ L x₁ ν) μ - (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ)) -
        (fderiv ℝ (fun ν ↦ L x₂ ν) μ - (innerSL ℝ z₂).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ))‖ ≤
      (MD * ((Lrmu : ℝ) * (MD * L0) + Llmu) +
          Mrmu * (MD ^ 2 * ((Lrx : ℝ) * (MD * L0) + Llx))) * ‖R x₂ μ‖ +
        (Mrmu * MD) * ‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖ := by
  have hMrmu_nn : 0 ≤ Mrmu := (norm_nonneg _).trans hMrmu
  have hx_err : ‖x₁ - x₂‖ ≤ MD * ‖R x₂ μ‖ :=
    abstract_state_err_le hS hconv hR_cd hx₁ hx₂ hR1 hD_inv hD_bnd
  obtain ⟨hz1_norm, hz_err⟩ := abstract_adjoint_err_le hS hx₁ hx₂ hLip
    hLrx hLlx hD1_inv hD1_bnd hD2_inv hD2_bnd z₂ hadj1
  have hdL_diff : ‖fderiv ℝ (fun ν ↦ L x₁ ν) μ - fderiv ℝ (fun ν ↦ L x₂ ν) μ‖ ≤
      Llmu * ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using hLlmu.dist_le_mul x₁ hx₁ x₂ hx₂
  have hdR_diff : ‖fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ‖ ≤
      Lrmu * ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using hLrmu.dist_le_mul x₁ hx₁ x₂ hx₂
  have hsplit : (fderiv ℝ (fun ν ↦ L x₁ ν) μ -
        (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ)) -
        (fderiv ℝ (fun ν ↦ L x₂ ν) μ - (innerSL ℝ z₂).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ)) =
      (fderiv ℝ (fun ν ↦ L x₁ ν) μ - fderiv ℝ (fun ν ↦ L x₂ ν) μ) -
        (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ) -
        (innerSL ℝ (z₁ - z₂)).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ) := by
    ext v; simp; ring
  have hnorm_inner : ∀ z : E(d), ‖innerSL ℝ z‖ = ‖z‖ := fun z ↦ by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E(d)) z]
    rfl
  have hterm2 : ‖(innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ -
      fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖ ≤ (MD * L0) * (Lrmu * ‖x₁ - x₂‖) := by
    calc ‖(innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖
        ≤ ‖innerSL ℝ z₁‖ * ‖fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (MD * L0) * (Lrmu * ‖x₁ - x₂‖) := by
          rw [hnorm_inner]
          exact mul_le_mul hz1_norm hdR_diff (norm_nonneg _) (mul_nonneg hMD L0.coe_nonneg)
  have hterm3 : ‖(innerSL ℝ (z₁ - z₂)).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖ ≤
      ‖z₁ - z₂‖ * Mrmu := by
    calc ‖(innerSL ℝ (z₁ - z₂)).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖
        ≤ ‖innerSL ℝ (z₁ - z₂)‖ * ‖fderiv ℝ (fun ν ↦ R x₂ ν) μ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖z₁ - z₂‖ * Mrmu := by
          rw [hnorm_inner]
          exact mul_le_mul_of_nonneg_left hMrmu (norm_nonneg _)
  have hcomb : ‖(fderiv ℝ (fun ν ↦ L x₁ ν) μ - (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ)) -
        (fderiv ℝ (fun ν ↦ L x₂ ν) μ - (innerSL ℝ z₂).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ))‖ ≤
      ((Lrmu : ℝ) * (MD * L0) + Llmu) * ‖x₁ - x₂‖ + Mrmu * ‖z₁ - z₂‖ := by
    rw [hsplit]
    have htri : ‖(fderiv ℝ (fun ν ↦ L x₁ ν) μ - fderiv ℝ (fun ν ↦ L x₂ ν) μ) -
            (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ) -
            (innerSL ℝ (z₁ - z₂)).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖ ≤
          ‖fderiv ℝ (fun ν ↦ L x₁ ν) μ - fderiv ℝ (fun ν ↦ L x₂ ν) μ‖ +
            ‖(innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖ +
            ‖(innerSL ℝ (z₁ - z₂)).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ)‖ := by
      linarith [norm_sub_le ((fderiv ℝ (fun ν ↦ L x₁ ν) μ - fderiv ℝ (fun ν ↦ L x₂ ν) μ) -
          (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ))
          ((innerSL ℝ (z₁ - z₂)).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ)),
        norm_sub_le (fderiv ℝ (fun ν ↦ L x₁ ν) μ - fderiv ℝ (fun ν ↦ L x₂ ν) μ)
          ((innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ - fderiv ℝ (fun ν ↦ R x₂ ν) μ))]
    linarith
  have hz_err' : ‖z₁ - z₂‖ ≤ MD ^ 2 * ((Lrx : ℝ) * (MD * L0) + Llx) * ‖R x₂ μ‖ +
      MD * ‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖ := by
    have hc : 0 ≤ (Lrx : ℝ) * (MD * L0) + Llx :=
      add_nonneg (mul_nonneg Lrx.coe_nonneg (mul_nonneg hMD L0.coe_nonneg)) Llx.coe_nonneg
    calc ‖z₁ - z₂‖
        ≤ MD * (‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖ +
            ((Lrx : ℝ) * (MD * L0) + Llx) * ‖x₁ - x₂‖) := hz_err
      _ ≤ MD * (‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖ +
            ((Lrx : ℝ) * (MD * L0) + Llx) * (MD * ‖R x₂ μ‖)) := by gcongr
      _ = MD ^ 2 * ((Lrx : ℝ) * (MD * L0) + Llx) * ‖R x₂ μ‖ +
            MD * ‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖ := by
          ring
  calc ‖(fderiv ℝ (fun ν ↦ L x₁ ν) μ - (innerSL ℝ z₁).comp (fderiv ℝ (fun ν ↦ R x₁ ν) μ)) -
          (fderiv ℝ (fun ν ↦ L x₂ ν) μ - (innerSL ℝ z₂).comp (fderiv ℝ (fun ν ↦ R x₂ ν) μ))‖
      ≤ ((Lrmu : ℝ) * (MD * L0) + Llmu) * (MD * ‖R x₂ μ‖) +
          Mrmu * (MD ^ 2 * ((Lrx : ℝ) * (MD * L0) + Llx) * ‖R x₂ μ‖ +
            MD * ‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖) :=
        hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hx_err
          (add_nonneg (mul_nonneg Lrmu.coe_nonneg (mul_nonneg hMD L0.coe_nonneg)) Llmu.coe_nonneg))
          (mul_le_mul_of_nonneg_left hz_err' hMrmu_nn))
    _ = (MD * ((Lrmu : ℝ) * (MD * L0) + Llmu) +
            Mrmu * (MD ^ 2 * ((Lrx : ℝ) * (MD * L0) + Llx))) * ‖R x₂ μ‖ +
          (Mrmu * MD) *
            ‖(fderiv ℝ (fun v ↦ R v μ) x₂).adjoint z₂ - gradient (fun v ↦ L v μ) x₂‖ := by
        ring

/-! ### Theorem 1 (`hyperreduction.tex` Section 3.3) -/

/-- Pointwise objective error estimate for Theorem 1 part 1 at a fixed parameter `μ ∈ P.Dcal`. -/
theorem the_qoi_errbnd_at (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (ρ : E(P.Ne)) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)} {θ : E(P.Nc)} {τ : ℝ}
    {uStar : E(P.Nμ) → E(P.Nu)} {yHatStar yTildeStar : E(P.Nμ) → E(n)}
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal)
    (hr_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    (hrT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ)
      (Ycal ×ˢ P.Dcal))
    {Lℓ LℓT : NNReal} {MD MDT : ℝ} {μ : E(P.Nμ)} (hμ : μ ∈ P.Dcal)
    (hu_mem : uStar μ ∈ Ucal) (hPhi_mem : matToCLM Phi (yHatStar μ) ∈ Ucal)
    (hyH_mem : yHatStar μ ∈ Ycal) (hyT_mem : yTildeStar μ ∈ Ycal)
    (hLℓ : LipschitzOnWith Lℓ (fun u ↦ augLag P u μ θ τ) Ucal)
    (hLℓT : LipschitzOnWith LℓT (fun y ↦ eqpAugLag P Phi y μ ρ θ τ) Ycal)
    (hu_zero : residual P (uStar μ) μ = 0)
    (hyT_zero : eqpResidual P Phi (yTildeStar μ) μ ρ = 0)
    (hD_inv : (hdmJacobianAvg P (uStar μ) (matToCLM Phi (yHatStar μ)) μ).IsInvertible)
    (hD_bnd : ‖(hdmJacobianAvg P (uStar μ) (matToCLM Phi (yHatStar μ)) μ).inverse‖ ≤ MD)
    (hDT_inv : (eqpJacobianAvg P Phi (yTildeStar μ) (yHatStar μ) μ ρ).IsInvertible)
    (hDT_bnd : ‖(eqpJacobianAvg P Phi (yTildeStar μ) (yHatStar μ) μ ρ).inverse‖ ≤ MDT) :
    |reducedAugLag P uStar μ θ τ - eqpReducedAugLag P Phi yTildeStar μ ρ θ τ| ≤
      ((Lℓ : ℝ) * MD + 1) * ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
        ((LℓT : ℝ) * MDT + 1) * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
        |romAugLag P Phi (yHatStar μ) μ θ τ - eqpAugLag P Phi (yHatStar μ) μ ρ θ τ| := by
  rw [hdmJacobianAvg_def] at hD_inv hD_bnd
  rw [eqpJacobianAvg_def] at hDT_inv hDT_bnd
  have hu_err := abstract_state_err_le hUcal_open hUcal_conv (contDiffOn_first_arg hr_cd hμ)
    hu_mem hPhi_mem hu_zero hD_inv hD_bnd
  have hy_err := abstract_state_err_le hYcal_open hYcal_conv (contDiffOn_first_arg hrT_cd hμ)
    hyT_mem hyH_mem hyT_zero hDT_inv hDT_bnd
  have h1 : |augLag P (uStar μ) μ θ τ - augLag P (matToCLM Phi (yHatStar μ)) μ θ τ| ≤
      ((Lℓ : ℝ) * MD + 1) * ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ := by
    have hLip1 : |augLag P (uStar μ) μ θ τ - augLag P (matToCLM Phi (yHatStar μ)) μ θ τ| ≤
        (Lℓ : ℝ) * ‖uStar μ - matToCLM Phi (yHatStar μ)‖ := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using
        hLℓ.dist_le_mul (uStar μ) hu_mem (matToCLM Phi (yHatStar μ)) hPhi_mem
    have hle := hLip1.trans (mul_le_mul_of_nonneg_left hu_err Lℓ.coe_nonneg)
    rw [← mul_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h3 : |eqpAugLag P Phi (yHatStar μ) μ ρ θ τ - eqpAugLag P Phi (yTildeStar μ) μ ρ θ τ| ≤
      ((LℓT : ℝ) * MDT + 1) * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ := by
    have hLip3 : |eqpAugLag P Phi (yHatStar μ) μ ρ θ τ -
        eqpAugLag P Phi (yTildeStar μ) μ ρ θ τ| ≤ (LℓT : ℝ) * ‖yTildeStar μ - yHatStar μ‖ := by
      rw [abs_sub_comm]
      simpa [Real.norm_eq_abs, dist_eq_norm] using
        hLℓT.dist_le_mul (yTildeStar μ) hyT_mem (yHatStar μ) hyH_mem
    have hle := hLip3.trans (mul_le_mul_of_nonneg_left hy_err LℓT.coe_nonneg)
    rw [← mul_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set a := augLag P (uStar μ) μ θ τ - augLag P (matToCLM Phi (yHatStar μ)) μ θ τ
  set b := romAugLag P Phi (yHatStar μ) μ θ τ - eqpAugLag P Phi (yHatStar μ) μ ρ θ τ
  set c := eqpAugLag P Phi (yHatStar μ) μ ρ θ τ - eqpAugLag P Phi (yTildeStar μ) μ ρ θ τ
  have hsplit : reducedAugLag P uStar μ θ τ - eqpReducedAugLag P Phi yTildeStar μ ρ θ τ =
      a + b + c := by
    simp only [a, b, c, reducedAugLag_def, eqpReducedAugLag_eq, romAugLag_eq]; ring
  rw [hsplit]
  linarith [abs_add_le (a + b) c, abs_add_le a b]

/-- **Theorem 1, part 1 (`eqn:eqp:qoi_errbnd`)**: residual-based error bound for the
hyperreduced objective `f̃_Φ(μ; ρ, θ, τ)` relative to `f(μ; θ, τ)` for fixed `θ, τ, ρ` on
convex open domains `Ucal, Ycal` containing the primal trajectories. -/
theorem the_qoi_errbnd (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (ρ : E(P.Ne)) (Ucal : Set E(P.Nu)) (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ)
    (uStar : E(P.Nμ) → E(P.Nu)) (yHatStar yTildeStar : E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal)
    (hAH : HdmRegularity P Ucal θ τ uStar)
    (hAR : EqpRegularityAt P Phi ρ Ycal θ τ yTildeStar)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal)
    (hPhiYHat_mem : ∀ μ ∈ P.Dcal, matToCLM Phi (yHatStar μ) ∈ Ucal)
    (hyHat_mem : ∀ μ ∈ P.Dcal, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ μ ∈ P.Dcal, yTildeStar μ ∈ Ycal) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ μ ∈ P.Dcal,
      |reducedAugLag P uStar μ θ τ - eqpReducedAugLag P Phi yTildeStar μ ρ θ τ| ≤
        c₁ * ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
          c₂ * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
          |romAugLag P Phi (yHatStar μ) μ θ τ - eqpAugLag P Phi (yHatStar μ) μ ρ θ τ| := by
  obtain ⟨Lℓ, hLℓ⟩ := hAH.l_lip
  obtain ⟨MD, hMD, hD⟩ := hAH.D_inv_bounded
  obtain ⟨LℓT, hLℓT⟩ := hAR.l_lip
  obtain ⟨MDT, hMDT, hDT⟩ := hAR.D_inv_bounded
  refine ⟨(Lℓ : ℝ) * MD + 1, by positivity, (LℓT : ℝ) * MDT + 1, by positivity, fun μ hμ ↦ ?_⟩
  obtain ⟨hD_inv, hD_bnd⟩ := hD (uStar μ) (huStar_mem μ hμ) (matToCLM Phi (yHatStar μ))
    (hPhiYHat_mem μ hμ) μ hμ
  obtain ⟨hDT_inv, hDT_bnd⟩ := hDT (yTildeStar μ) (hyTilde_mem μ hμ) (yHatStar μ)
    (hyHat_mem μ hμ) μ hμ
  exact the_qoi_errbnd_at P Phi ρ hUcal_open hUcal_conv hYcal_open hYcal_conv
    hAH.r_contDiff hAR.r_contDiff hμ (huStar_mem μ hμ) (hPhiYHat_mem μ hμ)
    (hyHat_mem μ hμ) (hyTilde_mem μ hμ) (hLℓ μ hμ) (hLℓT μ hμ)
    ((isUniquePrimalSol_iff P).mp hAH.unique_sol_bounded.1 μ hμ).1
    ((isUniqueEqpPrimalSol_iff P Phi ρ yTildeStar).mp hAR.unique_sol_bounded.1 μ hμ).1
    hD_inv hD_bnd hDT_inv hDT_bnd

/-- Pointwise gradient error estimate for Theorem 1 part 2 at a fixed parameter `μ ∈ P.Dcal`. -/
theorem the_qoi_grad_errbnd_at (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) {Ucal : Set E(P.Nu)} {Ycal : Set E(n)}
    {θ : E(P.Nc)} {τ : ℝ} {uStar : E(P.Nμ) → E(P.Nu)}
    {yHatStar : E(P.Nμ) → E(n)} (lamHatStar : E(P.Nμ) → E(n))
    {yTildeStar : E(P.Nμ) → E(n)} {μ : E(P.Nμ)}
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal) (hDcal_open : IsOpen P.Dcal)
    {Lℓ Lru Llu Lrmu Llmu : NNReal} {MD Mrmu : ℝ}
    (hr_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    (hl_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ augLag P p.1 p.2 θ τ) (Ucal ×ˢ P.Dcal))
    (hLℓ : LipschitzOnWith Lℓ (fun u ↦ augLag P u μ θ τ) Ucal)
    (hLru : LipschitzOnWith Lru (fun u ↦ fderiv ℝ (fun v ↦ residual P v μ) u) Ucal)
    (hLlu : LipschitzOnWith Llu (fun u ↦ fderiv ℝ (fun v ↦ augLag P v μ θ τ) u) Ucal)
    (hLrmu : LipschitzOnWith Lrmu (fun u ↦ fderiv ℝ (fun ν ↦ residual P u ν) μ) Ucal)
    (hLlmu : LipschitzOnWith Llmu (fun u ↦ fderiv ℝ (fun ν ↦ augLag P u ν θ τ) μ) Ucal)
    (hMD : 0 ≤ MD)
    (hD_pair : (hdmJacobianAvg P (uStar μ) (matToCLM Phi (yHatStar μ)) μ).IsInvertible ∧
      ‖(hdmJacobianAvg P (uStar μ) (matToCLM Phi (yHatStar μ)) μ).inverse‖ ≤ MD)
    (hD1 : (hdmJacobianAvg P (uStar μ) (uStar μ) μ).IsInvertible ∧
      ‖(hdmJacobianAvg P (uStar μ) (uStar μ) μ).inverse‖ ≤ MD)
    (hD2 : (hdmJacobianAvg P (matToCLM Phi (yHatStar μ))
        (matToCLM Phi (yHatStar μ)) μ).IsInvertible ∧
      ‖(hdmJacobianAvg P (matToCLM Phi (yHatStar μ))
        (matToCLM Phi (yHatStar μ)) μ).inverse‖ ≤ MD)
    (hMrmu : ‖fderiv ℝ (fun ν ↦ residual P (matToCLM Phi (yHatStar μ)) ν) μ‖ ≤ Mrmu)
    {LℓT LryT LlyT LrmuT LlmuT : NNReal} {MDT MrmuT : ℝ}
    (hrT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ)
      (Ycal ×ˢ P.Dcal))
    (hlT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 ρ θ τ)
      (Ycal ×ˢ P.Dcal))
    (hLℓT : LipschitzOnWith LℓT (fun y ↦ eqpAugLag P Phi y μ ρ θ τ) Ycal)
    (hLryT : LipschitzOnWith LryT (fun y ↦ fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y) Ycal)
    (hLlyT : LipschitzOnWith LlyT (fun y ↦ fderiv ℝ (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y) Ycal)
    (hLrmuT : LipschitzOnWith LrmuT (fun y ↦ fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) Ycal)
    (hLlmuT : LipschitzOnWith LlmuT (fun y ↦ fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ) Ycal)
    (hMDT : 0 ≤ MDT)
    (hDT_pair : (eqpJacobianAvg P Phi (yTildeStar μ) (yHatStar μ) μ ρ).IsInvertible ∧
      ‖(eqpJacobianAvg P Phi (yTildeStar μ) (yHatStar μ) μ ρ).inverse‖ ≤ MDT)
    (hDT1 : (eqpJacobianAvg P Phi (yTildeStar μ) (yTildeStar μ) μ ρ).IsInvertible ∧
      ‖(eqpJacobianAvg P Phi (yTildeStar μ) (yTildeStar μ) μ ρ).inverse‖ ≤ MDT)
    (hDT2 : (eqpJacobianAvg P Phi (yHatStar μ) (yHatStar μ) μ ρ).IsInvertible ∧
      ‖(eqpJacobianAvg P Phi (yHatStar μ) (yHatStar μ) μ ρ).inverse‖ ≤ MDT)
    (hMrmuT : ‖fderiv ℝ (fun ν ↦ eqpResidual P Phi (yHatStar μ) ν ρ) μ‖ ≤ MrmuT)
    (hμ : μ ∈ P.Dcal) (hu_diff : DifferentiableAt ℝ uStar μ)
    (hyT_diff : DifferentiableAt ℝ yTildeStar μ)
    (hu_mem : uStar μ ∈ Ucal) (hPhi_mem : matToCLM Phi (yHatStar μ) ∈ Ucal)
    (hyH_mem : yHatStar μ ∈ Ycal) (hyT_mem : yTildeStar μ ∈ Ycal)
    (hu_zero : ∀ ν ∈ P.Dcal, residual P (uStar ν) ν = 0)
    (hyT_zero : ∀ ν ∈ P.Dcal, eqpResidual P Phi (yTildeStar ν) ν ρ = 0) :
    ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
        gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μ‖ ≤
      (MD * ((Lrmu : ℝ) * (MD * Lℓ) + Llmu) +
          Mrmu * (MD ^ 2 * ((Lru : ℝ) * (MD * Lℓ) + Llu)) + 1) *
        ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
      (Mrmu * MD + 1) *
        ‖adjointResidual P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ‖ +
      (MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
          MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT)) + 1) *
        ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
      (MrmuT * MDT + 1) *
        ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ +
      ‖romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
        eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ := by
  have hr_at := contDiffOn_prod_partial hUcal_open hDcal_open hr_cd hu_mem hμ
  have hl_at := contDiffOn_prod_partial hUcal_open hDcal_open hl_cd hu_mem hμ
  have hrPhi_at := contDiffOn_prod_partial hUcal_open hDcal_open hr_cd hPhi_mem hμ
  have hrT_at := contDiffOn_prod_partial hYcal_open hDcal_open hrT_cd hyT_mem hμ
  have hlT_at := contDiffOn_prod_partial hYcal_open hDcal_open hlT_cd hyT_mem hμ
  rw [hdmJacobianAvg_self] at hD1 hD2
  rw [eqpJacobianAvg_self] at hDT1 hDT2
  rw [hdmJacobianAvg_def] at hD_pair
  rw [eqpJacobianAvg_def] at hDT_pair
  set lamStar := adjointSolOfInvertible P (uStar μ) μ θ τ
  set lamTilde := eqpAdjointSolOfInvertible P Phi (yTildeStar μ) μ ρ θ τ
  have hadj_hdm : adjointResidual P lamStar (uStar μ) μ θ τ = 0 :=
    (adjointResidual_eq_zero_iff_of_isInvertible P (isInvertible_adjoint hD1.1) lamStar).mpr rfl
  have hadj_eqp : eqpAdjointResidual P Phi lamTilde (yTildeStar μ) μ ρ θ τ = 0 :=
    (eqpAdjointResidual_eq_zero_iff_of_isInvertible P Phi
      (isInvertible_adjoint hDT1.1) lamTilde).mpr rfl
  have hg1 := gradient_reducedAugLag P hu_diff.hasFDerivAt hr_at.2.2 hl_at.2.2
    (Filter.eventually_of_mem (hDcal_open.mem_nhds hμ) hu_zero) hadj_hdm
  have hg2 := gradient_eqpReducedAugLag P Phi hyT_diff.hasFDerivAt hrT_at.2.2 hlT_at.2.2
    (Filter.eventually_of_mem (hDcal_open.mem_nhds hμ) hyT_zero) hadj_eqp
  have hhdm := abstract_grad_err_le (residual P) (fun u ν ↦ augLag P u ν θ τ) hUcal_open hUcal_conv
    hu_mem hPhi_mem (contDiffOn_first_arg hr_cd hμ) hLℓ hLru hLlu hLrmu hLlmu hMD
    hD_pair.1 hD_pair.2 hD1.1 hD1.2 hD2.1 hD2.2 hMrmu (hu_zero μ hμ)
    (matToCLM Phi (lamHatStar μ)) (by rw [← adjointResidual_def]; exact hadj_hdm)
  have heqp := abstract_grad_err_le (fun w ν ↦ eqpResidual P Phi w ν ρ)
    (fun w ν ↦ eqpAugLag P Phi w ν ρ θ τ) hYcal_open hYcal_conv hyT_mem hyH_mem
    (contDiffOn_first_arg hrT_cd hμ) hLℓT hLryT hLlyT hLrmuT hLlmuT hMDT
    hDT_pair.1 hDT_pair.2 hDT1.1 hDT1.2 hDT2.1 hDT2.2 hMrmuT (hyT_zero μ hμ)
    (lamHatStar μ) (by rw [← eqpAdjointResidual_def]; exact hadj_eqp)
  have hproj : gradReconstruct P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ =
      romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ :=
    (romGradReconstruct_eq_proj P Phi (lamHatStar μ) (yHatStar μ) μ θ τ hrPhi_at.2.1).symm
  set G1 := gradReconstruct P lamStar (uStar μ) μ θ τ
  set G2 := romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ
  set G3 := eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ
  set G4 := eqpGradReconstruct P Phi lamTilde (yTildeStar μ) μ ρ θ τ
  rw [← gradReconstruct_def P lamStar (uStar μ) μ θ τ,
    ← gradReconstruct_def P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ,
    ← adjointResidual_def P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ]
    at hhdm
  rw [← eqpGradReconstruct_def P Phi lamTilde (yTildeStar μ) μ ρ θ τ,
    ← eqpGradReconstruct_def P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ,
    ← eqpAdjointResidual_def P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ] at heqp
  change ‖G1 - gradReconstruct P (matToCLM Phi (lamHatStar μ))
      (matToCLM Phi (yHatStar μ)) μ θ τ‖ ≤
    (MD * ((Lrmu : ℝ) * (MD * Lℓ) + Llmu) + Mrmu * (MD ^ 2 * ((Lru : ℝ) * (MD * Lℓ) + Llu))) *
      ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
    (Mrmu * MD) *
      ‖adjointResidual P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ‖ at hhdm
  change ‖G4 - G3‖ ≤
    (MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
      MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT))) *
      ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
    (MrmuT * MDT) *
      ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ at heqp
  rw [hproj] at hhdm
  have hlhs : ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
      gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μ‖ = ‖G1 - G4‖ := by
    rw [hg1, hg2, ← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E(P.Nμ)), map_sub,
      toDual_gradReconstructVec P lamStar (uStar μ) μ θ τ hl_at.2.1,
      toDual_eqpGradReconstructVec P Phi lamTilde (yTildeStar μ) μ ρ θ τ hlT_at.2.1]
  have htri : ‖G1 - G4‖ ≤ ‖G1 - G2‖ + ‖G2 - G3‖ + ‖G4 - G3‖ := by
    rw [show G1 - G4 = (G1 - G2) + (G2 - G3) - (G4 - G3) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hcoeff :
      (MD * ((Lrmu : ℝ) * (MD * Lℓ) + Llmu) + Mrmu * (MD ^ 2 * ((Lru : ℝ) * (MD * Lℓ) + Llu))) *
        ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
      (Mrmu * MD) *
        ‖adjointResidual P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ‖ +
      (MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
        MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT))) *
        ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
      (MrmuT * MDT) *
        ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ ≤
      (MD * ((Lrmu : ℝ) * (MD * Lℓ) + Llmu) +
          Mrmu * (MD ^ 2 * ((Lru : ℝ) * (MD * Lℓ) + Llu)) + 1) *
        ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
      (Mrmu * MD + 1) *
        ‖adjointResidual P (matToCLM Phi (lamHatStar μ)) (matToCLM Phi (yHatStar μ)) μ θ τ‖ +
      (MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
          MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT)) + 1) *
        ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
      (MrmuT * MDT + 1) *
        ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ := by
    refine add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [hlhs]
  linarith [hhdm, heqp, htri, hcoeff]

/-- **Theorem 1, part 2 (`eqn:eqp:qoi_grad_errbnd`)**, explicit-constant form exposing how
`c₁', c₂', c₃', c₄'` depend on the HDM/EQP Lipschitz, inverse-Jacobian, and parameter-derivative
bounds. -/
theorem the_qoi_grad_errbnd_explicit (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) (Ucal : Set E(P.Nu)) (Ycal : Set E(n))
    (θ : E(P.Nc)) (τ : ℝ) (uStar : E(P.Nμ) → E(P.Nu))
    (yHatStar lamHatStar yTildeStar : E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal) (hDcal_open : IsOpen P.Dcal)
    {Lℓ Lru Llu Lrmu Llmu : NNReal} {MD Mrmu : ℝ}
    (hr_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ residual P p.1 p.2) (Ucal ×ˢ P.Dcal))
    (hl_cd : ContDiffOn ℝ 1 (fun p : E(P.Nu) × E(P.Nμ) ↦ augLag P p.1 p.2 θ τ) (Ucal ×ˢ P.Dcal))
    (hLℓ : ∀ μ ∈ P.Dcal, LipschitzOnWith Lℓ (fun u ↦ augLag P u μ θ τ) Ucal)
    (hLru : ∀ μ ∈ P.Dcal, LipschitzOnWith Lru (fun u ↦ fderiv ℝ (fun v ↦ residual P v μ) u) Ucal)
    (hLlu : ∀ μ ∈ P.Dcal,
      LipschitzOnWith Llu (fun u ↦ fderiv ℝ (fun v ↦ augLag P v μ θ τ) u) Ucal)
    (hLrmu : ∀ μ ∈ P.Dcal,
      LipschitzOnWith Lrmu (fun u ↦ fderiv ℝ (fun ν ↦ residual P u ν) μ) Ucal)
    (hLlmu : ∀ μ ∈ P.Dcal,
      LipschitzOnWith Llmu (fun u ↦ fderiv ℝ (fun ν ↦ augLag P u ν θ τ) μ) Ucal)
    (hMD : 0 ≤ MD)
    (hD : ∀ u₁ ∈ Ucal, ∀ u₂ ∈ Ucal, ∀ μ ∈ P.Dcal,
      (hdmJacobianAvg P u₁ u₂ μ).IsInvertible ∧ ‖(hdmJacobianAvg P u₁ u₂ μ).inverse‖ ≤ MD)
    (huStar_sol : IsUniquePrimalSol P uStar)
    (hMrmu : ∀ u ∈ Ucal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ residual P u ν) μ‖ ≤ Mrmu)
    {LℓT LryT LlyT LrmuT LlmuT : NNReal} {MDT MrmuT : ℝ}
    (hrT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ)
      (Ycal ×ˢ P.Dcal))
    (hlT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 ρ θ τ)
      (Ycal ×ˢ P.Dcal))
    (hLℓT : ∀ μ ∈ P.Dcal, LipschitzOnWith LℓT (fun y ↦ eqpAugLag P Phi y μ ρ θ τ) Ycal)
    (hLryT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LryT (fun y ↦ fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y) Ycal)
    (hLlyT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LlyT (fun y ↦ fderiv ℝ (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y) Ycal)
    (hLrmuT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LrmuT (fun y ↦ fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) Ycal)
    (hLlmuT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LlmuT (fun y ↦ fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ) Ycal)
    (hMDT : 0 ≤ MDT)
    (hDT : ∀ y₁ ∈ Ycal, ∀ y₂ ∈ Ycal, ∀ μ ∈ P.Dcal,
      (eqpJacobianAvg P Phi y₁ y₂ μ ρ).IsInvertible ∧
        ‖(eqpJacobianAvg P Phi y₁ y₂ μ ρ).inverse‖ ≤ MDT)
    (hyTilde_sol : IsUniqueEqpPrimalSol P Phi ρ yTildeStar)
    (hMrmuT : ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ‖ ≤ MrmuT)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal)
    (hPhiYHat_mem : ∀ μ ∈ P.Dcal, matToCLM Phi (yHatStar μ) ∈ Ucal)
    (hyHat_mem : ∀ μ ∈ P.Dcal, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ μ ∈ P.Dcal, yTildeStar μ ∈ Ycal) :
    ∀ μ ∈ P.Dcal,
      ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
          gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μ‖ ≤
        (MD * ((Lrmu : ℝ) * (MD * Lℓ) + Llmu) +
            Mrmu * (MD ^ 2 * ((Lru : ℝ) * (MD * Lℓ) + Llu)) + 1) *
          ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
        (Mrmu * MD + 1) *
          ‖adjointResidual P (matToCLM Phi (lamHatStar μ))
            (matToCLM Phi (yHatStar μ)) μ θ τ‖ +
        (MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
            MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT)) + 1) *
          ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
        (MrmuT * MDT + 1) *
          ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ +
        ‖romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
          eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ :=
  have huStar_diff : DifferentiableOn ℝ uStar P.Dcal :=
    differentiableOn_uStar_of_hdm P hUcal_open hDcal_open hr_cd
      (fun μ hμ ↦ (hD (uStar μ) (huStar_mem μ hμ) (uStar μ) (huStar_mem μ hμ) μ hμ).1)
      huStar_sol huStar_mem
  have hyTilde_diff : DifferentiableOn ℝ yTildeStar P.Dcal :=
    differentiableOn_yTildeStar_of_eqp P Phi ρ hYcal_open hDcal_open hrT_cd
      (fun μ hμ ↦ (hDT (yTildeStar μ) (hyTilde_mem μ hμ) (yTildeStar μ)
        (hyTilde_mem μ hμ) μ hμ).1)
      hyTilde_sol hyTilde_mem
  fun μ hμ ↦ the_qoi_grad_errbnd_at P Phi ρ lamHatStar hUcal_open hUcal_conv hYcal_open hYcal_conv
    hDcal_open hr_cd hl_cd (hLℓ μ hμ) (hLru μ hμ) (hLlu μ hμ) (hLrmu μ hμ) (hLlmu μ hμ) hMD
    (hD (uStar μ) (huStar_mem μ hμ) _ (hPhiYHat_mem μ hμ) μ hμ)
    (hD (uStar μ) (huStar_mem μ hμ) (uStar μ) (huStar_mem μ hμ) μ hμ)
    (hD _ (hPhiYHat_mem μ hμ) _ (hPhiYHat_mem μ hμ) μ hμ)
    (hMrmu _ (hPhiYHat_mem μ hμ) μ hμ) hrT_cd hlT_cd (hLℓT μ hμ) (hLryT μ hμ) (hLlyT μ hμ)
    (hLrmuT μ hμ) (hLlmuT μ hμ) hMDT (hDT (yTildeStar μ) (hyTilde_mem μ hμ) _ (hyHat_mem μ hμ) μ hμ)
    (hDT (yTildeStar μ) (hyTilde_mem μ hμ) (yTildeStar μ) (hyTilde_mem μ hμ) μ hμ)
    (hDT (yHatStar μ) (hyHat_mem μ hμ) (yHatStar μ) (hyHat_mem μ hμ) μ hμ)
    (hMrmuT _ (hyHat_mem μ hμ) μ hμ) hμ
    (huStar_diff.differentiableAt (hDcal_open.mem_nhds hμ))
    (hyTilde_diff.differentiableAt (hDcal_open.mem_nhds hμ))
    (huStar_mem μ hμ) (hPhiYHat_mem μ hμ) (hyHat_mem μ hμ) (hyTilde_mem μ hμ)
    (fun ν hν ↦ ((isUniquePrimalSol_iff P).mp huStar_sol ν hν).1)
    (fun ν hν ↦ ((isUniqueEqpPrimalSol_iff P Phi ρ yTildeStar).mp hyTilde_sol ν hν).1)

/-- **Theorem 1, part 2 (`eqn:eqp:qoi_grad_errbnd`), repaired**: gradient error bound under
`(AH1)-(AH11)`, `(AR1)-(AR11)`, and boundedness of `∂_μ r` and `∂_μ r̃_Φ` on open `P.Dcal`. -/
theorem the_qoi_grad_errbnd_repaired (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) (Ucal : Set E(P.Nu)) (Ycal : Set E(n))
    (θ : E(P.Nc)) (τ : ℝ) (uStar : E(P.Nμ) → E(P.Nu))
    (yHatStar lamHatStar yTildeStar : E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal) (hDcal_open : IsOpen P.Dcal)
    (hAH : HdmRegularity P Ucal θ τ uStar)
    (hAR : EqpRegularityAt P Phi ρ Ycal θ τ yTildeStar)
    (hB_hdm : HdmParamDerivBounded P Ucal)
    (hB_eqp : EqpParamDerivBounded P Phi Ycal ρ)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal)
    (hPhiYHat_mem : ∀ μ ∈ P.Dcal, matToCLM Phi (yHatStar μ) ∈ Ucal)
    (hyHat_mem : ∀ μ ∈ P.Dcal, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ μ ∈ P.Dcal, yTildeStar μ ∈ Ycal) :
    ∃ c₁' > 0, ∃ c₂' > 0, ∃ c₃' > 0, ∃ c₄' > 0, ∀ μ ∈ P.Dcal,
      ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
          gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μ‖ ≤
        c₁' * ‖residual P (matToCLM Phi (yHatStar μ)) μ‖ +
          c₂' * ‖adjointResidual P (matToCLM Phi (lamHatStar μ))
            (matToCLM Phi (yHatStar μ)) μ θ τ‖ +
          c₃' * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ +
          c₄' * ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ +
          ‖romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
            eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ := by
  obtain ⟨Lℓ, hLℓ⟩ := hAH.l_lip
  obtain ⟨Lru, hLru⟩ := hAH.r_du_lip
  obtain ⟨Llu, hLlu⟩ := hAH.l_du_lip
  obtain ⟨Lrmu, hLrmu⟩ := hAH.r_dmu_lip
  obtain ⟨Llmu, hLlmu⟩ := hAH.l_dmu_lip
  obtain ⟨MD, hMD, hD⟩ := hAH.D_inv_bounded
  obtain ⟨Mrmu, hMrmu_nn, hMrmu⟩ := (hdmParamDerivBounded_iff P Ucal).mp hB_hdm
  obtain ⟨LℓT, hLℓT⟩ := hAR.l_lip
  obtain ⟨LryT, hLryT⟩ := hAR.r_dy_lip
  obtain ⟨LlyT, hLlyT⟩ := hAR.l_dy_lip
  obtain ⟨LrmuT, hLrmuT⟩ := hAR.r_dmu_lip
  obtain ⟨LlmuT, hLlmuT⟩ := hAR.l_dmu_lip
  obtain ⟨MDT, hMDT, hDT⟩ := hAR.D_inv_bounded
  obtain ⟨MrmuT, hMrmuT_nn, hMrmuT⟩ := (eqpParamDerivBounded_iff P Phi Ycal ρ).mp hB_eqp
  refine ⟨_, by positivity, _, by positivity, _, by positivity, _, by positivity,
    the_qoi_grad_errbnd_explicit P Phi ρ Ucal Ycal θ τ uStar yHatStar lamHatStar yTildeStar
      hUcal_open hUcal_conv hYcal_open hYcal_conv hDcal_open hAH.r_contDiff hAH.l_contDiff
      hLℓ hLru hLlu hLrmu hLlmu hMD hD hAH.unique_sol_bounded.1 hMrmu
      hAR.r_contDiff hAR.l_contDiff hLℓT hLryT hLlyT hLrmuT hLlmuT hMDT hDT
      hAR.unique_sol_bounded.1 hMrmuT huStar_mem hPhiYHat_mem hyHat_mem hyTilde_mem⟩

end

end Papers.arxiv_2405_14827

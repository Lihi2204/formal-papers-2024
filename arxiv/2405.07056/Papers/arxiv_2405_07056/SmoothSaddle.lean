module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.KatoDifferentiability
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smooth Saddle Points and $[p,2]$ Smooth Minimizers

Formalizes Theorem `\label{thm:Smooth_saddle_points_correspond_to_p_eigenpairs}`
(`Main.tex:621-623, 721-841`) and the unnumbered `[p,2]` smooth minimizer theorem
(`Main.tex:1198-1200`) of Deidda–Segala–Putti (`arXiv:2405.07056`).

## Main declarations

- `smooth_saddle_point_isPLaplacianEigenpair`: differentiable local saddle points of
  `energyFunctional` (`2 < p`) yield simple weighted eigenvalues and $p$-Laplacian eigenpairs.
- `smooth_saddle_point_isPLaplacianEigenpair_of_isSaddlePointOn`: global `IsSaddlePointOn`
  specialization.
- `inducedMeasures_eq_smul_of_smooth_saddle`: proportionality of `(μ₀, ν₀)` to
  `(inducedEdgeMeasure, inducedNodeWeight)`.
- `smooth_minimizer_p2EnergyFunctional_isP2LaplacianEigenpair`: differentiable local minimizers of
  `p2EnergyFunctional` (`2 < p`) yield `[p,2]`-Laplacian eigenpairs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix

/-! ### 1. KKT Conditions on `ℳ⁺` and Smooth Saddle-Point Theorem -/

section SmoothSaddlePoints
variable {V : Type*}

private lemma weightedLaplacian_smul_measure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (c : ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ)
    (u : InternalNode B) :
    weightedLaplacian G B ω (c • μ) f u = c * weightedLaplacian G B ω μ f u := by
  rw [weightedLaplacian_def, weightedLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h <;> [simp only [Pi.smul_apply, smul_eq_mul]; skip] <;> ring

lemma isMinOn_nonneg_kkt {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {L : (ι → ℝ) →L[ℝ] ℝ} {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hmin : IsLocalMinOn f {x | ∀ i, 0 ≤ x i} x₀)
    (hf : HasFDerivWithinAt f L {x | ∀ i, 0 ≤ x i} x₀) :
    ∀ i : ι, 0 ≤ L (Pi.single i 1) ∧ L (Pi.single i 1) * x₀ i = 0 := by
  let _ := Fintype.ofFinite ι
  let S : Set (ι → ℝ) := {x | ∀ j, 0 ≤ x j}
  have hseg : ∀ (i : ι) (c : ℝ), (∀ j, 0 ≤ x₀ j + c * (Pi.single i (1 : ℝ) : ι → ℝ) j) →
      c • (Pi.single i (1 : ℝ) : ι → ℝ) ∈ posTangentConeAt S x₀ := fun i c hc ↦ by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rintro z ⟨u, v, hu, hv, _, rfl⟩ j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu (hx₀ j)) (mul_nonneg hv (hc j))
  intro i
  let dir : ι → ℝ := Pi.single i (1 : ℝ)
  have hge : 0 ≤ L dir := by
    have htan : (1 : ℝ) • dir ∈ posTangentConeAt S x₀ :=
      hseg i 1 fun j ↦ by
        simp only [one_mul, Pi.single_apply]
        split_ifs
        · exact add_nonneg (hx₀ j) zero_le_one
        · rw [add_zero]; exact hx₀ j
    simpa only [one_smul] using hmin.hasFDerivWithinAt_nonneg hf htan
  refine ⟨hge, ?_⟩
  rcases eq_or_lt_of_le (hx₀ i) with h0 | hpos
  · rw [← h0, mul_zero]
  · have htan' : (-(x₀ i)) • dir ∈ posTangentConeAt S x₀ :=
      hseg i (-(x₀ i)) fun j ↦ by
        simp only [Pi.single_apply]
        split_ifs with hji
        · subst hji; linarith
        · linarith [hx₀ j]
    have hneg := hmin.hasFDerivWithinAt_nonneg hf htan'
    rw [map_smul, smul_eq_mul] at hneg
    have hzero : L dir = 0 := by nlinarith
    rw [hzero, zero_mul]

lemma isMaxOn_nonneg_kkt {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {L : (ι → ℝ) →L[ℝ] ℝ} {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hmax : IsLocalMaxOn f {x | ∀ i, 0 ≤ x i} x₀)
    (hf : HasFDerivWithinAt f L {x | ∀ i, 0 ≤ x i} x₀) :
    ∀ i : ι, L (Pi.single i 1) ≤ 0 ∧ L (Pi.single i 1) * x₀ i = 0 := by
  let _ := Fintype.ofFinite ι
  have hf_neg : HasFDerivWithinAt (-f) (-L) {x | ∀ i, 0 ≤ x i} x₀ := hf.neg
  intro i
  obtain ⟨h1, h2⟩ := isMinOn_nonneg_kkt hx₀ hmax.neg hf_neg i
  simp only [neg_apply, neg_nonneg, neg_mul, neg_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

private lemma kkt_edge_proportional (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {k : ℕ}
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥)
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hmult : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1)
    {f₀ : InternalNode B → ℝ}
    (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) f₀)
    (hmin : IsLocalMinOn (fun μ ↦ (weightedEigenvalue G B ω μ ν₀ k)⁻¹ + edgeMass G p μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀) :
    let lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
    let cE := (lam₀ ^ 2 * weightedNodeNormSq B ν₀ f₀) ^ (-((p - 2) / 2))
    0 < cE ∧ ∀ e : G.edgeSet, μ₀ e = cE * (edgeGradAbs G B ω f₀ e) ^ (p - 2) := by
  classical
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
  set N := weightedNodeNormSq B ν₀ f₀
  set G_sq := weightedGradNormSq G B ω μ₀ f₀
  have hN : 0 < N := nodeNormSq_pos_of_eigenpair G B hν₀ hker₀ hf₀_eig
  have hG : G_sq = lam₀ * N := by
    have := hf₀_eig.weightedRayleigh_eq hω hN.ne'
    rw [weightedRayleigh_def, div_eq_iff hN.ne'] at this; exact this
  have hG_pos : 0 < G_sq := hG ▸ mul_pos hpos hN
  have hden : 0 < lam₀ ^ 2 * N := mul_pos (sq_pos_of_pos hpos) hN
  let L_inv := eigFormCLM G B ω f₀ (-(lam₀ ^ 2 * N)⁻¹) G_sq⁻¹
  let L_m := ∑ e : G.edgeSet, (|μ₀ e| ^ (p / (p - 2) - 2) * μ₀ e) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet ↦ ℝ) e
  have hD_prod : HasFDerivAt (fun μ : G.edgeSet → ℝ ↦ (μ, ν₀))
      (ContinuousLinearMap.inl ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)) μ₀ :=
    HasFDerivAt.congr_fderiv
      ((hasFDerivAt_id μ₀).prodMk (hasFDerivAt_const ν₀ μ₀))
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hD_inv : HasFDerivAt (fun μ ↦ (weightedEigenvalue G B ω μ ν₀ k)⁻¹)
      (L_inv.comp (ContinuousLinearMap.inl ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ))) μ₀ :=
    HasFDerivAt.congr_fderiv
      ((hasStrictFDerivAt_inv_weightedEigenvalue_of_simple G B hω hμ₀ hν₀ hker₀ hk hres hpos
        hmult hf₀_eig).hasFDerivAt.comp (f := fun μ ↦ (μ, ν₀)) μ₀ hD_prod)
      (ContinuousLinearMap.ext fun h ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, L_inv,
          eigFormCLM_apply]
        ring)
  have hD : HasFDerivWithinAt (fun μ ↦ (weightedEigenvalue G B ω μ ν₀ k)⁻¹ + edgeMass G p μ)
      (L_inv.comp (ContinuousLinearMap.inl ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)) + L_m)
      {μ | ∀ e, 0 ≤ μ e} μ₀ :=
    (hD_inv.add (hasFDerivAt_edgeMass G hp μ₀)).hasFDerivWithinAt
  have hS_μ : {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ} = {μ | ∀ e, 0 ≤ μ e} :=
    Set.ext fun _ ↦ isNonnegEdgeMeasure_iff G _
  have hkkt := isMinOn_nonneg_kkt ((isNonnegEdgeMeasure_iff G μ₀).mp hμ₀)
    (hS_μ ▸ hmin) hD
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hnode_0 : weightedNodeBilin B (0 : InternalNode B → ℝ) f₀ f₀ = 0 := by
    simp [weightedNodeBilin_eq_sum]
  refine ⟨Real.rpow_pos_of_pos hden _, fun e ↦ ?_⟩
  obtain ⟨hge, heq⟩ := hkkt e
  have hgrad_s : weightedGradBilin G B ω (Pi.single e (1 : ℝ)) f₀ f₀ =
      (edgeGradAbs G B ω f₀ e) ^ 2 := by
    rw [weightedGradBilin_self, weightedGradNormSq_def]
    simp [Pi.single_apply]
  have hL : (L_inv.comp (ContinuousLinearMap.inl ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)) + L_m)
      (Pi.single e (1 : ℝ)) =
      -(edgeGradAbs G B ω f₀ e) ^ 2 / (lam₀ ^ 2 * N) + μ₀ e ^ (2 / (p - 2)) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, L_inv, L_m, eigFormCLM_apply, hgrad_s,
      hnode_0, mul_zero, add_zero, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      rpow_mass_deriv_nonneg hp ((isNonnegEdgeMeasure_iff G μ₀).mp hμ₀ e)]
    ring
  rw [hL] at hge heq
  rcases eq_or_lt_of_le ((isNonnegEdgeMeasure_iff G μ₀).mp hμ₀ e) with h0 | hpos_e
  · have hzero : μ₀ e ^ (2 / (p - 2)) = 0 := by
      rw [← h0, Real.zero_rpow (div_pos two_pos hp2).ne']
    rw [hzero, add_zero] at hge
    have hsq0 : (edgeGradAbs G B ω f₀ e) ^ 2 = 0 := le_antisymm (by
      have := mul_nonneg hge hden.le; rw [div_mul_cancel₀ _ hden.ne'] at this; linarith)
      (sq_nonneg _)
    rw [← h0, sq_eq_zero_iff.mp hsq0, Real.zero_rpow hp2.ne', mul_zero]
  · have h1 : μ₀ e ^ (2 / (p - 2)) = (edgeGradAbs G B ω f₀ e) ^ 2 / (lam₀ ^ 2 * N) := by
      have hsum : -edgeGradAbs G B ω f₀ e ^ 2 / (lam₀ ^ 2 * N) + μ₀ e ^ (2 / (p - 2)) = 0 :=
        (mul_eq_zero.mp heq).resolve_right hpos_e.ne'
      rw [neg_div] at hsum; linarith
    have h2 := congrArg (· ^ ((p - 2) / 2)) h1
    rw [← Real.rpow_mul hpos_e.le, show (2 / (p - 2)) * ((p - 2) / 2) = 1 by
        field_simp [hp2.ne'], Real.rpow_one, div_eq_mul_inv,
      Real.mul_rpow (sq_nonneg _) (inv_pos.mpr hden).le,
      ← Real.rpow_two, ← Real.rpow_mul (edgeGradAbs_nonneg G B ω f₀ e),
      show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring,
      ← Real.rpow_neg_one (lam₀ ^ 2 * N), ← Real.rpow_mul hden.le,
      show (-1 : ℝ) * ((p - 2) / 2) = -((p - 2) / 2) by ring, mul_comm] at h2
    exact h2

private lemma kkt_node_proportional (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {k : ℕ}
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥)
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hmult : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1)
    {f₀ : InternalNode B → ℝ}
    (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) f₀)
    (hmax : IsLocalMaxOn (fun ν ↦ energyFunctional G B ω p k μ₀ ν)
      {ν | IsNonnegNodeWeight B ν} ν₀) :
    let lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
    let cE := (lam₀ ^ 2 * weightedNodeNormSq B ν₀ f₀) ^ (-((p - 2) / 2))
    let cV := (weightedGradNormSq G B ω μ₀ f₀) ^ (-((p - 2) / 2))
    0 < cV ∧ (∀ u : InternalNode B, ν₀ u = cV * |f₀ u| ^ (p - 2)) ∧
      cV / cE = lam₀ ^ ((p - 2) / 2) := by
  classical
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
  set N := weightedNodeNormSq B ν₀ f₀
  set G_sq := weightedGradNormSq G B ω μ₀ f₀
  have hN : 0 < N := nodeNormSq_pos_of_eigenpair G B hν₀ hker₀ hf₀_eig
  have hG : G_sq = lam₀ * N := by
    have := hf₀_eig.weightedRayleigh_eq hω hN.ne'
    rw [weightedRayleigh_def, div_eq_iff hN.ne'] at this; exact this
  have hG_pos : 0 < G_sq := hG ▸ mul_pos hpos hN
  let cE := (lam₀ ^ 2 * N) ^ (-((p - 2) / 2))
  let cV := G_sq ^ (-((p - 2) / 2))
  have hcV_pos : 0 < cV := Real.rpow_pos_of_pos hG_pos _
  let L_inv := eigFormCLM G B ω f₀ (-(lam₀ ^ 2 * N)⁻¹) G_sq⁻¹
  have hD_prod : HasFDerivAt (fun ν : InternalNode B → ℝ ↦ (μ₀, ν))
      (ContinuousLinearMap.inr ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)) ν₀ :=
    HasFDerivAt.congr_fderiv
      ((hasFDerivAt_const μ₀ ν₀).prodMk (hasFDerivAt_id ν₀))
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hD_inv : HasFDerivAt (fun ν ↦ (weightedEigenvalue G B ω μ₀ ν k)⁻¹)
      (L_inv.comp (ContinuousLinearMap.inr ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ))) ν₀ :=
    HasFDerivAt.congr_fderiv
      ((hasStrictFDerivAt_inv_weightedEigenvalue_of_simple G B hω hμ₀ hν₀ hker₀ hk hres hpos
        hmult hf₀_eig).hasFDerivAt.comp (f := fun ν ↦ (μ₀, ν)) ν₀ hD_prod)
      (ContinuousLinearMap.ext fun h ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, L_inv,
          eigFormCLM_apply]
        ring)
  have hD_ν : HasFDerivWithinAt (fun ν ↦ energyFunctional G B ω p k μ₀ ν)
      (L_inv.comp (ContinuousLinearMap.inr ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)) -
        ∑ u : InternalNode B, (|ν₀ u| ^ (p / (p - 2) - 2) * ν₀ u) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u)
      {ν | IsNonnegNodeWeight B ν} ν₀ :=
    (((hD_inv.add (hasFDerivAt_const (edgeMass G p μ₀) ν₀)).sub
      (hasFDerivAt_nodeMass B hp ν₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by simp [energyFunctional_def, add_sub_assoc])
      |>.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp)).hasFDerivWithinAt
  have hS_ν : {ν : InternalNode B → ℝ | IsNonnegNodeWeight B ν} = {ν | ∀ u, 0 ≤ ν u} :=
    Set.ext fun _ ↦ isNonnegNodeWeight_iff B _
  have hkkt_ν := isMaxOn_nonneg_kkt ((isNonnegNodeWeight_iff B ν₀).mp hν₀)
    (hS_ν ▸ hmax) (hS_ν ▸ hD_ν)
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hgrad_0 : weightedGradBilin G B ω (0 : G.edgeSet → ℝ) f₀ f₀ = 0 := by
    simp [weightedGradBilin_def]
  have hν_eq : ∀ u : InternalNode B, ν₀ u = cV * |f₀ u| ^ (p - 2) := fun u ↦ by
    obtain ⟨hle, heq⟩ := hkkt_ν u
    have hnode_s : weightedNodeBilin B (Pi.single u (1 : ℝ)) f₀ f₀ = (f₀ u) ^ 2 := by
      simp [weightedNodeBilin_eq_sum, Pi.single_apply, sq]
    have hL : (L_inv.comp (ContinuousLinearMap.inr ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)) -
        ∑ v : InternalNode B, (|ν₀ v| ^ (p / (p - 2) - 2) * ν₀ v) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) v)
        (Pi.single u (1 : ℝ)) = (f₀ u) ^ 2 / G_sq - ν₀ u ^ (2 / (p - 2)) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, L_inv, eigFormCLM_apply, hgrad_0,
        mul_zero, zero_add, hnode_s, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, rpow_mass_deriv_nonneg hp ((isNonnegNodeWeight_iff B ν₀).mp hν₀ u)]
      ring
    rw [hL] at hle heq
    rcases eq_or_lt_of_le ((isNonnegNodeWeight_iff B ν₀).mp hν₀ u) with h0 | hpos_u
    · have hzero : ν₀ u ^ (2 / (p - 2)) = 0 := by
        rw [← h0, Real.zero_rpow (div_pos two_pos hp2).ne']
      rw [hzero, sub_zero] at hle
      have hsq0 : (f₀ u) ^ 2 = 0 := le_antisymm (by
        have := mul_nonpos_of_nonpos_of_nonneg hle hG_pos.le
        rwa [div_mul_cancel₀ _ hG_pos.ne'] at this) (sq_nonneg _)
      rw [← h0, sq_eq_zero_iff.mp hsq0, abs_zero, Real.zero_rpow hp2.ne', mul_zero]
    · have h1 : ν₀ u ^ (2 / (p - 2)) = (f₀ u) ^ 2 / G_sq := by
        have : (f₀ u) ^ 2 / G_sq - ν₀ u ^ (2 / (p - 2)) = 0 :=
          (mul_eq_zero.mp heq).resolve_right hpos_u.ne'
        linarith
      have h2 := congrArg (· ^ ((p - 2) / 2)) h1
      rw [← Real.rpow_mul hpos_u.le, show (2 / (p - 2)) * ((p - 2) / 2) = 1 by
          field_simp [hp2.ne'], Real.rpow_one, div_eq_mul_inv,
        Real.mul_rpow (sq_nonneg _) (inv_pos.mpr hG_pos).le, ← sq_abs,
        ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (f₀ u)),
        show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring,
        ← Real.rpow_neg_one G_sq, ← Real.rpow_mul hG_pos.le,
        show (-1 : ℝ) * ((p - 2) / 2) = -((p - 2) / 2) by ring, mul_comm] at h2
      exact h2
  have hratio : cV / cE = lam₀ ^ ((p - 2) / 2) := by
    have h1 : cV = lam₀ ^ (-((p - 2) / 2)) * N ^ (-((p - 2) / 2)) := by
      dsimp [cV]; rw [hG, Real.mul_rpow hpos.le hN.le]
    have h2 : cE = lam₀ ^ (-(p - 2)) * N ^ (-((p - 2) / 2)) := by
      dsimp [cE]; rw [Real.mul_rpow (sq_nonneg _) hN.le, ← Real.rpow_two,
        ← Real.rpow_mul hpos.le, show (2 : ℝ) * -((p - 2) / 2) = -(p - 2) by ring]
    rw [h1, h2, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hN _).ne', ← Real.rpow_sub hpos]
    congr 1; ring
  exact ⟨hcV_pos, hν_eq, hratio⟩

/-- Measure-proportionality companion to Theorem
`\label{thm:Smooth_saddle_points_correspond_to_p_eigenpairs}` showing `(μ₀, ν₀)` coincide up to
positive scalar factors with `(inducedEdgeMeasure, inducedNodeWeight)` of `f₀`. -/
theorem inducedMeasures_eq_smul_of_smooth_saddle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {k : ℕ} {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) (hk : k < Fintype.card (InternalNode B))
    (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ energyFunctional G B ω p k q.1 q.2)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀))
    (hmin : IsLocalMinOn (fun μ ↦ energyFunctional G B ω p k μ ν₀)
      {μ | IsNonnegEdgeMeasure G μ} μ₀)
    (hmax : IsLocalMaxOn (fun ν ↦ energyFunctional G B ω p k μ₀ ν)
      {ν | IsNonnegNodeWeight B ν} ν₀)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀
      (weightedEigenvalue G B ω μ₀ ν₀ k) f₀) :
    ∃ (cE cV : ℝ), 0 < cE ∧ 0 < cV ∧
      μ₀ = cE • inducedEdgeMeasure G B ω p f₀ ∧
      ν₀ = cV • inducedNodeWeight B p f₀ ∧
      cV / cE = (weightedEigenvalue G B ω μ₀ ν₀ k) ^ ((p - 2) / 2) := by
  classical
  have hmult := (differentiableWithinAt_energyFunctional_iff_simple G B hω hp hμ₀ hν₀ hker₀ hk
    hres hpos).mp hdiff
  have hmin' : IsLocalMinOn (fun μ ↦ (weightedEigenvalue G B ω μ ν₀ k)⁻¹ + edgeMass G p μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀ :=
    Filter.Eventually.mono hmin fun μ hle ↦ by
      simp only [energyFunctional_def] at hle ⊢; linarith
  obtain ⟨hcE_pos, hμ_eq⟩ := kkt_edge_proportional G B hω hp hμ₀ hν₀ hker₀ hk hres hpos hmult
    hf₀_eig hmin'
  obtain ⟨hcV_pos, hν_eq, hratio⟩ := kkt_node_proportional G B hω hp hμ₀ hν₀ hker₀ hk hres hpos
    hmult hf₀_eig hmax
  refine ⟨_, _, hcE_pos, hcV_pos, funext fun e ↦ ?_, funext fun u ↦ ?_, hratio⟩
  · simpa [inducedEdgeMeasure_def] using hμ_eq e
  · simpa [inducedNodeWeight_def] using hν_eq u

/-- **Theorem `\label{thm:Smooth_saddle_points_correspond_to_p_eigenpairs}`**
(`Main.tex:621-623, 721-841`): if `(μ₀, ν₀) ∈ ℳ⁺(E) × ℳ⁺(V \ B)` is a differentiable local
saddle point of `energyFunctional G B ω p k` (`2 < p`) with `degenerateKer = ⊥`,
`resolventEigenvalue < 1`, and `0 < lam₀`, then `lam₀` is simple and
`(lam₀ ^ (p / 2), f₀)` is a $p$-Laplacian eigenpair. -/
theorem smooth_saddle_point_isPLaplacianEigenpair {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {k : ℕ} {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) (hk : k < Fintype.card (InternalNode B))
    (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ energyFunctional G B ω p k q.1 q.2)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀))
    (hmin : IsLocalMinOn (fun μ ↦ energyFunctional G B ω p k μ ν₀)
      {μ | IsNonnegEdgeMeasure G μ} μ₀)
    (hmax : IsLocalMaxOn (fun ν ↦ energyFunctional G B ω p k μ₀ ν)
      {ν | IsNonnegNodeWeight B ν} ν₀)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀
      (weightedEigenvalue G B ω μ₀ ν₀ k) f₀) :
    weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 ∧
      IsPLaplacianEigenpair G B ω p ((weightedEigenvalue G B ω μ₀ ν₀ k) ^ (p / 2)) f₀ := by
  have hmult : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 :=
    (differentiableWithinAt_energyFunctional_iff_simple G B hω hp hμ₀ hν₀ hker₀ hk hres hpos).mp
      hdiff
  obtain ⟨cE, cV, hcE_pos, _, hμ_sm, hν_sm, hratio⟩ :=
    inducedMeasures_eq_smul_of_smooth_saddle G B hω hp hμ₀ hν₀ hker₀ hk hres hpos hdiff hmin
      hmax hf₀_eig
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
  have hlam_pow : lam₀ ^ ((p - 2) / 2) * lam₀ = lam₀ ^ (p / 2) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  have hlam_pow' : lam₀ * (cV / cE) = lam₀ ^ (p / 2) := by
    rw [hratio, mul_comm, hlam_pow]
  refine ⟨hmult, (isPLaplacianEigenpair_iff G B ω p _ f₀).mpr ⟨hf₀_eig.ne_zero, fun u ↦ ?_⟩⟩
  have hlap : weightedLaplacian G B ω μ₀ f₀ u = cE * pLaplacian G B ω p f₀ u := by
    rw [hμ_sm, weightedLaplacian_smul_measure, pLaplacian_eq_weightedLaplacian_induced G B hω p]
  have hν_u : ν₀ u = cV * |f₀ u| ^ (p - 2) := by
    simpa [inducedNodeWeight_def] using congrFun hν_sm u
  have hlap' : cE * pLaplacian G B ω p f₀ u = cE * (lam₀ ^ (p / 2) *
      WeightedGraph.signedPow (p - 1) (f₀ u)) := by
    rw [← hlap, hf₀_eig.eq u, hν_u, WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring,
      ← hlam_pow']
    field_simp [hcE_pos.ne']
  exact mul_left_cancel₀ hcE_pos.ne' hlap'

/-- Global `IsSaddlePointOn` specialization of Theorem
`\label{thm:Smooth_saddle_points_correspond_to_p_eigenpairs}`. -/
theorem smooth_saddle_point_isPLaplacianEigenpair_of_isSaddlePointOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {k : ℕ}
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥)
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ energyFunctional G B ω p k q.1 q.2)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀))
    (hsaddle : IsSaddlePointOn {μ | IsNonnegEdgeMeasure G μ} {ν | IsNonnegNodeWeight B ν}
      (energyFunctional G B ω p k) μ₀ ν₀)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀
      (weightedEigenvalue G B ω μ₀ ν₀ k) f₀) :
    weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 ∧
      IsPLaplacianEigenpair G B ω p ((weightedEigenvalue G B ω μ₀ ν₀ k) ^ (p / 2)) f₀ :=
  smooth_saddle_point_isPLaplacianEigenpair G B hω hp hμ₀ hν₀ hker₀ hk hres hpos hdiff
    (isMinOn_iff.mpr fun μ hμ ↦ hsaddle μ hμ ν₀ hν₀).isLocalMinOn
    (isMaxOn_iff.mpr fun ν hν ↦ hsaddle μ₀ hμ₀ ν hν).isLocalMaxOn hf₀_eig

end SmoothSaddlePoints

/-! ### 2. Unnumbered `[p,2]` Smooth Minimizer Theorem (`Main.tex:1198-1200`) -/

section SmoothP2Minimizer

/-- **Unnumbered `[p,2]` Smooth Minimizer Theorem** (`Main.tex:1198-1200`): if `μ₀ ∈ ℳ⁺(E)` is
a differentiable local minimizer of `p2EnergyFunctional G B ω p ν k` (`2 < p`) with
`degenerateKer = ⊥`, `resolventEigenvalue < 1`, and `0 < lam₀`, then `lam₀` is simple and
`(lam₀ ^ (p - 1), f₀)` is a `[p,2]`-Laplacian eigenpair. -/
theorem smooth_minimizer_p2EnergyFunctional_isP2LaplacianEigenpair {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {k : ℕ} {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) (hker₀ : degenerateKer G B ω μ₀ ν = ⊥)
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν k)
    (hdiff : DifferentiableWithinAt ℝ (p2EnergyFunctional G B ω p ν k)
      {μ | IsNonnegEdgeMeasure G μ} μ₀)
    (hmin : IsLocalMinOn (p2EnergyFunctional G B ω p ν k) {μ | IsNonnegEdgeMeasure G μ} μ₀)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν
      (weightedEigenvalue G B ω μ₀ ν k) f₀) :
    weightedMultiplicity G B ω μ₀ ν (weightedEigenvalue G B ω μ₀ ν k) = 1 ∧
      IsP2LaplacianEigenpair G B ω p ν ((weightedEigenvalue G B ω μ₀ ν k) ^ (p - 1)) f₀ := by
  classical
  have he : DifferentiableWithinAt ℝ (edgeMass G p) {μ | IsNonnegEdgeMeasure G μ} μ₀ :=
    (hasFDerivAt_edgeMass G hp μ₀).differentiableAt.differentiableWithinAt
  have hinv_diff : DifferentiableWithinAt ℝ (fun μ ↦ (weightedEigenvalue G B ω μ ν k)⁻¹)
      {μ | IsNonnegEdgeMeasure G μ} μ₀ :=
    (hdiff.sub he).congr_of_eventuallyEq (Eventually.of_forall fun μ ↦ by
      simp [p2EnergyFunctional_def]) (by simp [p2EnergyFunctional_def])
  have hev : ∀ᶠ μ in 𝓝[{μ | IsNonnegEdgeMeasure G μ}] μ₀,
      0 < weightedEigenvalue G B ω μ ν k :=
    ((continuousAt_weightedEigenvalue G B hω hμ₀ hν hker₀ hk hres).comp_continuousWithinAt
      (f := fun μ ↦ (μ, ν)) (s := {μ | IsNonnegEdgeMeasure G μ})
      (ContinuousAt.continuousWithinAt (by fun_prop))).tendsto.eventually
      (Ioi_mem_nhds hpos)
  have hμ_diff : DifferentiableWithinAt ℝ (fun μ ↦ weightedEigenvalue G B ω μ ν k)
      {μ | IsNonnegEdgeMeasure G μ} μ₀ :=
    ((hasDerivAt_inv (inv_ne_zero hpos.ne')).differentiableAt.differentiableWithinAt.comp μ₀
      hinv_diff (Set.mapsTo_univ _ _)).congr_of_eventuallyEq
      (hev.mono fun μ _ ↦ by simp) (by simp)
  have hmult : weightedMultiplicity G B ω μ₀ ν (weightedEigenvalue G B ω μ₀ ν k) = 1 :=
    weightedMultiplicity_eq_one_of_differentiableWithinAt_edge G B hω hμ₀ hν hker₀ hk hres hpos
      hμ_diff
  set lam₀ := weightedEigenvalue G B ω μ₀ ν k
  set N := weightedNodeNormSq B ν f₀
  have hN : 0 < N := nodeNormSq_pos_of_eigenpair G B hν hker₀ hf₀_eig
  have hmin' : IsLocalMinOn (fun μ ↦ (weightedEigenvalue G B ω μ ν k)⁻¹ + edgeMass G p μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀ :=
    Filter.Eventually.mono hmin fun μ hle ↦ by
      simp only [p2EnergyFunctional_def] at hle ⊢; exact hle
  obtain ⟨hcE_pos, hμ_eq⟩ := kkt_edge_proportional G B hω hp hμ₀ hν hker₀ hk hres hpos hmult
    hf₀_eig hmin'
  let cE := (lam₀ ^ 2 * N) ^ (-((p - 2) / 2))
  have hcE_inv : cE⁻¹ * lam₀ = lam₀ ^ (p - 1) * N ^ ((p - 2) / 2) := by
    dsimp [cE]; rw [← Real.rpow_neg (mul_pos (sq_pos_of_pos hpos) hN).le, neg_neg,
      Real.mul_rpow (sq_nonneg _) hN.le, ← Real.rpow_two, ← Real.rpow_mul hpos.le,
      show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring, mul_comm (lam₀ ^ (p - 2)), mul_assoc]
    rw [← Real.rpow_add_one hpos.ne', mul_comm (lam₀ ^ _)]
    congr 2; ring
  refine ⟨hmult, (isP2LaplacianEigenpair_iff G B ω p ν _ f₀).mpr ⟨hN, fun u ↦ ?_⟩⟩
  have hμ_sm : μ₀ = cE • inducedEdgeMeasure G B ω p f₀ := by
    ext e; change μ₀ e = cE * inducedEdgeMeasure G B ω p f₀ e
    rw [hμ_eq e, inducedEdgeMeasure_def]
  have hlap : weightedLaplacian G B ω μ₀ f₀ u = cE * pLaplacian G B ω p f₀ u := by
    rw [hμ_sm, weightedLaplacian_smul_measure, pLaplacian_eq_weightedLaplacian_induced G B hω p]
  have hlap' : cE * pLaplacian G B ω p f₀ u =
      cE * (lam₀ ^ (p - 1) * ν u * N ^ ((p - 2) / 2) * f₀ u) := by
    rw [← hlap, hf₀_eig.eq u, show lam₀ ^ (p - 1) * ν u * N ^ ((p - 2) / 2) * f₀ u =
      (lam₀ ^ (p - 1) * N ^ ((p - 2) / 2)) * (ν u * f₀ u) by ring, ← hcE_inv]
    rw [show cE * (cE⁻¹ * lam₀ * (ν u * f₀ u)) = (cE * cE⁻¹) * (lam₀ * ν u * f₀ u) by ring,
      mul_inv_cancel₀ hcE_pos.ne', one_mul]
  exact mul_left_cancel₀ hcE_pos.ne' hlap'

end SmoothP2Minimizer

end Papers.arxiv_2405_07056

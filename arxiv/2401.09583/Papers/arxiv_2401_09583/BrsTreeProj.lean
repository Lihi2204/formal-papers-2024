module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.DistributionalIso.OrthogonalFactor
public import Papers.arxiv_2401_09583.BrsTreeBasic
public import Papers.arxiv_2401_09583.RomegaDefs

import PaperLib.Probability.Martingale.SharpBurkholder.CondSquareBound
import PaperLib.Probability.Martingale.SharpBurkholder.Inequality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Universal Tree Projections and Orthogonal Complementation of BRS Tree Subspaces

This module proves that for every prefix-closed forest `T : Set BrsNode` and every `1 < p < ∞`,
the closed tree subspace `brsTreeSubspace (ENNReal.ofReal p) T` is orthogonally complemented in
`L^p(brsTreeMeasure)` with constant `brsConst p = (p^* - 1)^2 * (p^* / 2)^{3/2}`.

The proof constructs the `L²` orthogonal projections onto finite prefix-closed subforests,
establishes a uniform `L^p` bound via a reverse-filtration Stein dual Doob inequality and sharp
Burkholder square-function bounds, and passes to the limit by density and duality, under standard
Lean axioms.

## Source correspondence

Supports Theorem `\label{Orth Compl spaces the BRS}` (`R_omega_p.tex:667-673`) of
`arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2401_09583.BRS

local instance instCompleteSpaceBrsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    CompleteSpace (brsTreeSubspace p T) :=
  (isClosed_brsTreeSubspace p T).completeSpace_coe

local instance instHasOrthogonalProjectionBrsTreeSubspace (T : Set BrsNode) :
    (brsTreeSubspace 2 T).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_brsTreeSubspace 2 T)

/-! ### Part 1: `L²` orthogonal projections onto finite tree subspaces -/

/-- Orthogonal projection `P_0 : L² → L²` onto constants `span {1}`. -/
private def brsConstProjL2 : Lp ℝ 2 brsTreeMeasure →L[ℝ] Lp ℝ 2 brsTreeMeasure :=
  condExpLpCLM ℝ 2 ⊥ brsTreeMeasure

/-- Orthogonal projection `P_σ : L² → L²` onto `V_σ(2)`:
`P_σ f = 𝔼[f · r_σ | 𝒜_σ] · r_σ`. -/
private def brsNodeProjL2 (σ : BrsNode) : Lp ℝ 2 brsTreeMeasure →L[ℝ] Lp ℝ 2 brsTreeMeasure :=
  (brsRadMulLI 2 σ).toLinearIsometry.toContinuousLinearMap.comp
    ((condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure).comp
      (brsRadMulLI 2 σ).toLinearIsometry.toContinuousLinearMap)

/-- Finite-forest orthogonal projection `P_F = P_0 + ∑_{σ ∈ F} P_σ` on `L²`. -/
private def brsFinsetProjL2 (F : Finset BrsNode) :
    Lp ℝ 2 brsTreeMeasure →L[ℝ] Lp ℝ 2 brsTreeMeasure :=
  brsConstProjL2 + ∑ σ ∈ F, brsNodeProjL2 σ

private lemma brsNodeProjL2_apply (σ : BrsNode) (f : Lp ℝ 2 brsTreeMeasure) :
    brsNodeProjL2 σ f =
      brsRadMulLI 2 σ (condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure (brsRadMulLI 2 σ f)) := by
  rw [brsNodeProjL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]

private lemma coeFn_brsConstProjL2 (f : Lp ℝ 2 brsTreeMeasure) :
    (brsConstProjL2 f : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure]
      brsTreeMeasure[(f : (BrsNode → Bool) → ℝ) | ⊥] :=
  coeFn_condExpLpCLM (m := ⊥) (p := 2) f

private lemma coeFn_brsNodeProjL2 (σ : BrsNode) (f : Lp ℝ 2 brsTreeMeasure) :
    (brsNodeProjL2 σ f : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure]
      fun ω ↦ brsTreeMeasure[fun ω' ↦ (f : (BrsNode → Bool) → ℝ) ω' * brsRad σ ω' |
        brsAncMeas σ] ω * brsRad σ ω := by
  rw [brsNodeProjL2_apply]
  filter_upwards [coeFn_brsRadMulLI 2 σ (condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure
      (brsRadMulLI 2 σ f)),
    coeFn_condExpLpCLM (𝕜 := ℝ) (m := brsAncMeas σ) (p := 2) (brsRadMulLI 2 σ f),
    condExp_congr_ae (m := brsAncMeas σ) (coeFn_brsRadMulLI 2 σ f)] with ω ha hb hc
  rw [ha, hb, hc]

private lemma brsConstProjL2_mem (f : Lp ℝ 2 brsTreeMeasure) :
    brsConstProjL2 f ∈ brsConstSubspace 2 := by
  have h1 : (brsConstProjL2 f : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure]
      fun _ ↦ ∫ ω, (f : (BrsNode → Bool) → ℝ) ω ∂brsTreeMeasure :=
    (coeFn_brsConstProjL2 f).trans
      (EventuallyEq.of_eq (condExp_bot (f : (BrsNode → Bool) → ℝ)))
  have hEq : brsConstProjL2 f =
      (∫ ω, (f : (BrsNode → Bool) → ℝ) ω ∂brsTreeMeasure) • brsConstOneLp 2 := by
    refine Lp.ext ?_
    filter_upwards [h1, Lp.coeFn_smul (∫ ω, (f : (BrsNode → Bool) → ℝ) ω ∂brsTreeMeasure)
      (brsConstOneLp 2), coeFn_brsConstOneLp 2] with ω ha hb hc
    rw [ha, hb, Pi.smul_apply, smul_eq_mul, hc, mul_one]
  rw [hEq, mem_brsConstSubspace_iff]
  exact ⟨_, rfl⟩

private lemma brsConstProjL2_apply_of_mem {f : Lp ℝ 2 brsTreeMeasure}
    (hf : f ∈ brsConstSubspace 2) : brsConstProjL2 f = f := by
  rw [mem_brsConstSubspace_iff] at hf; obtain ⟨c, rfl⟩ := hf
  rw [map_smul]; congr 1; refine Lp.ext ?_
  filter_upwards [coeFn_brsConstProjL2 (brsConstOneLp 2), coeFn_brsConstOneLp 2,
    condExp_congr_ae (m := ⊥) (coeFn_brsConstOneLp 2)] with ω ha hb hc
  rw [ha, hc, condExp_const bot_le (1 : ℝ), hb]

private lemma brsNodeProjL2_mem (σ : BrsNode) (f : Lp ℝ 2 brsTreeMeasure) :
    brsNodeProjL2 σ f ∈ brsNodeSubspace 2 σ :=
  (mem_brsNodeSubspace_iff 2).mpr
    ⟨condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure (brsRadMulLI 2 σ f),
      mem_lpMeas_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_condExpLpCLM _),
      (brsNodeProjL2_apply σ f).symm⟩

private lemma brsNodeProjL2_apply_of_mem {σ : BrsNode} {f : Lp ℝ 2 brsTreeMeasure}
    (hf : f ∈ brsNodeSubspace 2 σ) : brsNodeProjL2 σ f = f := by
  rcases (mem_brsNodeSubspace_iff 2).mp hf with ⟨h, hh, rfl⟩
  rw [brsNodeProjL2_apply, brsRadMulLI_apply_self,
    condExpLpCLM_of_aestronglyMeasurable' (brsAncMeas_le σ)
      (mem_lpMeas_iff_aestronglyMeasurable.mp hh)]

private lemma inner_condExpLpCLM_L2 {m : MeasurableSpace (BrsNode → Bool)}
    (hm : m ≤ MeasurableSpace.pi)
    (f g : Lp ℝ 2 brsTreeMeasure) :
    ⟪condExpLpCLM ℝ 2 m brsTreeMeasure f, g⟫_ℝ = ⟪f, condExpLpCLM ℝ 2 m brsTreeMeasure g⟫_ℝ := by
  have hint_eq : ∀ u v : Lp ℝ 2 brsTreeMeasure,
      ⟪condExpLpCLM ℝ 2 m brsTreeMeasure u, v⟫_ℝ =
        ∫ ω, brsTreeMeasure[(u : (BrsNode → Bool) → ℝ) | m] ω *
          brsTreeMeasure[(v : (BrsNode → Bool) → ℝ) | m] ω ∂brsTreeMeasure := by
    intro u v; rw [L2.inner_def]
    have h1 : (fun ω ↦ ⟪(condExpLpCLM ℝ 2 m brsTreeMeasure u : (BrsNode → Bool) → ℝ) ω,
        (v : (BrsNode → Bool) → ℝ) ω⟫_ℝ) =ᵐ[brsTreeMeasure]
        fun ω ↦ brsTreeMeasure[(u : (BrsNode → Bool) → ℝ) | m] ω *
          (v : (BrsNode → Bool) → ℝ) ω := by
      filter_upwards [coeFn_condExpLpCLM (𝕜 := ℝ) (m := m) (p := 2) u] with ω hω
      simp only [RCLike.inner_apply, conj_trivial]; rw [hω, mul_comm]
    have hmul_int : Integrable (fun ω ↦ brsTreeMeasure[(u : (BrsNode → Bool) → ℝ) | m] ω *
        (v : (BrsNode → Bool) → ℝ) ω) brsTreeMeasure :=
      ((Lp.memLp u).condExp one_le_two).integrable_mul (Lp.memLp v)
    rw [integral_congr_ae h1, ← integral_condExp (μ := brsTreeMeasure) hm
      (f := fun ω ↦ brsTreeMeasure[(u : (BrsNode → Bool) → ℝ) | m] ω *
        (v : (BrsNode → Bool) → ℝ) ω)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      hmul_int ((Lp.memLp v).integrable one_le_two))
  rw [hint_eq f g, real_inner_comm, hint_eq g f]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)

private lemma isSelfAdjoint_brsConstProjL2 : IsSelfAdjoint brsConstProjL2 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (inner_condExpLpCLM_L2 bot_le)

private lemma isSelfAdjoint_brsNodeProjL2 (σ : BrsNode) : IsSelfAdjoint (brsNodeProjL2 σ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro f g
  simp only [ContinuousLinearMap.coe_coe, brsNodeProjL2_apply]
  rw [inner_brsRadMulLI_left, inner_condExpLpCLM_L2 (brsAncMeas_le σ), ← inner_brsRadMulLI_left]

private lemma isSelfAdjoint_inner {A : Lp ℝ 2 brsTreeMeasure →L[ℝ] Lp ℝ 2 brsTreeMeasure}
    (hA : IsSelfAdjoint A) (u v : Lp ℝ 2 brsTreeMeasure) : ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]

private lemma inner_brsConst_brsNode (σ : BrsNode) {f g : Lp ℝ 2 brsTreeMeasure}
    (hf : f ∈ brsConstSubspace 2) (hg : g ∈ brsNodeSubspace 2 σ) : ⟪f, g⟫_ℝ = 0 := by
  rw [mem_brsConstSubspace_iff] at hf; obtain ⟨c, rfl⟩ := hf
  rcases (mem_brsNodeSubspace_iff 2).mp hg with ⟨h, hh, rfl⟩
  rw [inner_smul_left, L2.inner_def]
  have hsm := mem_lpMeas_iff_aestronglyMeasurable.mp hh
  let hm := hsm.mk (h : (BrsNode → Bool) → ℝ)
  have hind : IndepFun hm (brsRad σ) brsTreeMeasure := by
    rw [IndepFun_iff_Indep]
    have hI := indep_brsFinsetMeas_of_disjoint
      (Finset.disjoint_singleton_right.mpr (not_mem_brsAnc_self σ))
    rw [brsFinsetMeas_singleton] at hI
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hI (stronglyMeasurable_brsRad_coord σ).measurable.comap_le)
      (hsm.stronglyMeasurable_mk.measurable.comap_le.trans
        (brsAncMeas_le_iff.mpr fun τ hτ ↦ brsCoordMeas_le_brsFinsetMeas hτ))
  have hcongr : (fun ω ↦ ⟪(brsConstOneLp 2 : (BrsNode → Bool) → ℝ) ω,
      (brsRadMulLI 2 σ h : (BrsNode → Bool) → ℝ) ω⟫_ℝ) =ᵐ[brsTreeMeasure]
      hm * brsRad σ := by
    filter_upwards [coeFn_brsConstOneLp 2, coeFn_brsRadMulLI 2 σ h, hsm.ae_eq_mk]
      with ω h1 h2 h3
    simp only [RCLike.inner_apply, conj_trivial, Pi.mul_apply]; rw [h1, h2, h3]; ring
  rw [integral_congr_ae hcongr,
    hind.integral_mul_eq_mul_integral ((Lp.aestronglyMeasurable h).congr hsm.ae_eq_mk)
      (measurable_brsRad σ).aestronglyMeasurable, integral_brsRad, mul_zero, mul_zero]

private lemma inner_brsNode_brsNode_of_lt {σ₁ σ₂ : BrsNode} (hlt : σ₁ < σ₂)
    {f g : Lp ℝ 2 brsTreeMeasure}
    (hf : f ∈ brsNodeSubspace 2 σ₁) (hg : g ∈ brsNodeSubspace 2 σ₂) : ⟪f, g⟫_ℝ = 0 := by
  rcases (mem_brsNodeSubspace_iff 2).mp hf with ⟨h₁, hh₁, rfl⟩
  rcases (mem_brsNodeSubspace_iff 2).mp hg with ⟨h₂, hh₂, rfl⟩
  rw [L2.inner_def]
  have hsm₁ := mem_lpMeas_iff_aestronglyMeasurable.mp hh₁
  have hsm₂ := mem_lpMeas_iff_aestronglyMeasurable.mp hh₂
  let m₁ := hsm₁.mk (h₁ : (BrsNode → Bool) → ℝ)
  let m₂ := hsm₂.mk (h₂ : (BrsNode → Bool) → ℝ)
  let S : Finset BrsNode := insert σ₁ (brsAnc σ₁ ∪ brsAnc σ₂)
  have hnot : σ₂ ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_union, not_or]
    exact ⟨hlt.ne', fun hmem ↦ (brsAnc_lt hmem).trans hlt |>.ne rfl, not_mem_brsAnc_self σ₂⟩
  have hm₁_S : StronglyMeasurable[brsFinsetMeas S] m₁ := hsm₁.stronglyMeasurable_mk.mono
    (brsAncMeas_le_iff.mpr fun τ hτ ↦ brsCoordMeas_le_brsFinsetMeas
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hτ)))
  have hm₂_S : StronglyMeasurable[brsFinsetMeas S] m₂ := hsm₂.stronglyMeasurable_mk.mono
    (brsAncMeas_le_iff.mpr fun τ hτ ↦ brsCoordMeas_le_brsFinsetMeas
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hτ)))
  have hr₁_S : StronglyMeasurable[brsFinsetMeas S] (brsRad σ₁) :=
    (stronglyMeasurable_brsRad_coord σ₁).mono
      (brsCoordMeas_le_brsFinsetMeas (Finset.mem_insert_self _ _))
  have hprod_S : StronglyMeasurable[brsFinsetMeas S] (fun ω ↦ m₁ ω * brsRad σ₁ ω * m₂ ω) :=
    (hm₁_S.mul hr₁_S).mul hm₂_S
  have hind : IndepFun (fun ω ↦ m₁ ω * brsRad σ₁ ω * m₂ ω) (brsRad σ₂) brsTreeMeasure := by
    rw [IndepFun_iff_Indep]
    have hI := indep_brsFinsetMeas_of_disjoint (Finset.disjoint_singleton_right.mpr hnot)
    rw [brsFinsetMeas_singleton] at hI
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hI (stronglyMeasurable_brsRad_coord σ₂).measurable.comap_le)
      hprod_S.measurable.comap_le
  have hcongr : (fun ω ↦ ⟪(brsRadMulLI 2 σ₁ h₁ : (BrsNode → Bool) → ℝ) ω,
      (brsRadMulLI 2 σ₂ h₂ : (BrsNode → Bool) → ℝ) ω⟫_ℝ) =ᵐ[brsTreeMeasure]
      (fun ω ↦ m₁ ω * brsRad σ₁ ω * m₂ ω) * brsRad σ₂ := by
    filter_upwards [coeFn_brsRadMulLI 2 σ₁ h₁, coeFn_brsRadMulLI 2 σ₂ h₂,
      hsm₁.ae_eq_mk, hsm₂.ae_eq_mk] with ω ha hb hc hd
    simp only [RCLike.inner_apply, conj_trivial, Pi.mul_apply]; rw [ha, hb, hc, hd]; ring
  rw [integral_congr_ae hcongr,
    hind.integral_mul_eq_mul_integral (hprod_S.mono (brsFinsetMeas_le S)).aestronglyMeasurable
      (measurable_brsRad σ₂).aestronglyMeasurable, integral_brsRad, mul_zero]

private lemma inner_brsNode_brsNode_of_ne {σ₁ σ₂ : BrsNode} (hne : σ₁ ≠ σ₂)
    {f g : Lp ℝ 2 brsTreeMeasure}
    (hf : f ∈ brsNodeSubspace 2 σ₁) (hg : g ∈ brsNodeSubspace 2 σ₂) : ⟪f, g⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact inner_brsNode_brsNode_of_lt h hf hg
  · rw [real_inner_comm]; exact inner_brsNode_brsNode_of_lt h hg hf

private lemma brsNodeProjL2_comp_brsConstProjL2 (σ : BrsNode) (f : Lp ℝ 2 brsTreeMeasure) :
    brsNodeProjL2 σ (brsConstProjL2 f) = 0 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_zero_left, isSelfAdjoint_inner (isSelfAdjoint_brsNodeProjL2 σ)]
  exact inner_brsConst_brsNode σ (brsConstProjL2_mem f) (brsNodeProjL2_mem σ g)

private lemma brsConstProjL2_comp_brsNodeProjL2 (σ : BrsNode) (f : Lp ℝ 2 brsTreeMeasure) :
    brsConstProjL2 (brsNodeProjL2 σ f) = 0 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_zero_left, isSelfAdjoint_inner isSelfAdjoint_brsConstProjL2, real_inner_comm]
  exact inner_brsConst_brsNode σ (brsConstProjL2_mem g) (brsNodeProjL2_mem σ f)

private lemma brsNodeProjL2_comp_of_ne {σ₁ σ₂ : BrsNode} (hne : σ₁ ≠ σ₂)
    (f : Lp ℝ 2 brsTreeMeasure) : brsNodeProjL2 σ₁ (brsNodeProjL2 σ₂ f) = 0 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_zero_left, isSelfAdjoint_inner (isSelfAdjoint_brsNodeProjL2 σ₁)]
  exact inner_brsNode_brsNode_of_ne hne.symm (brsNodeProjL2_mem σ₂ f) (brsNodeProjL2_mem σ₁ g)

private lemma brsFinsetProjL2_mem (F : Finset BrsNode) (f : Lp ℝ 2 brsTreeMeasure) :
    brsFinsetProjL2 F f ∈ brsTreeSubspace 2 (F : Set BrsNode) := by
  rw [brsFinsetProjL2, add_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun σ hσ ↦ ?_)
  · rw [brsTreeSubspace_def]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left (brsConstProjL2_mem f))
  · exact brsNodeSubspace_le_brsTreeSubspace 2 hσ (brsNodeProjL2_mem σ f)

private lemma brsFinsetProjL2_apply_of_mem (F : Finset BrsNode) {f : Lp ℝ 2 brsTreeMeasure}
    (hf : f ∈ brsTreeSubspace 2 (F : Set BrsNode)) : brsFinsetProjL2 F f = f := by
  have hsub : brsTreeSubspace 2 (F : Set BrsNode) ≤
      LinearMap.ker (brsFinsetProjL2 F - ContinuousLinearMap.id ℝ _).toLinearMap := by
    rw [brsTreeSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun σ hσ ↦ ?_)) ?_
    · intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.id_apply, sub_eq_zero, brsFinsetProjL2, add_apply,
        FunLike.coe_sum, Finset.sum_apply, brsConstProjL2_apply_of_mem hx]
      have hzero : ∀ τ ∈ F, brsNodeProjL2 τ x = 0 := fun τ _ ↦ by
        rw [← brsConstProjL2_apply_of_mem hx, brsNodeProjL2_comp_brsConstProjL2]
      rw [Finset.sum_eq_zero hzero, add_zero]
    · intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.id_apply, sub_eq_zero, brsFinsetProjL2, add_apply,
        FunLike.coe_sum, Finset.sum_apply]
      have h0 : brsConstProjL2 x = 0 := by
        rw [← brsNodeProjL2_apply_of_mem hx, brsConstProjL2_comp_brsNodeProjL2]
      have hsum : ∑ τ ∈ F, brsNodeProjL2 τ x = brsNodeProjL2 σ x := Finset.sum_eq_single σ
        (fun τ _ hne ↦ by rw [← brsNodeProjL2_apply_of_mem hx, brsNodeProjL2_comp_of_ne hne])
        (fun hnot ↦ absurd hσ hnot)
      rw [h0, zero_add, hsum, brsNodeProjL2_apply_of_mem hx]
    · exact isClosed_eq (brsFinsetProjL2 F - ContinuousLinearMap.id ℝ _).continuous continuous_const
  have hker := hsub hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero] at hker
  exact hker

private lemma isSelfAdjoint_brsFinsetProjL2 (F : Finset BrsNode) :
    IsSelfAdjoint (brsFinsetProjL2 F) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', brsFinsetProjL2, map_add,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp isSelfAdjoint_brsConstProjL2, map_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_brsNodeProjL2 σ)

private lemma brsFinsetProjL2_eq_starProjection (F : Finset BrsNode) :
    brsFinsetProjL2 F = (brsTreeSubspace 2 (F : Set BrsNode)).starProjection := by
  ext1 f
  have hmem := brsFinsetProjL2_mem F f
  have horth : f - brsFinsetProjL2 F f ∈ (brsTreeSubspace 2 (F : Set BrsNode))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [inner_sub_right, sub_eq_zero]
    rw [← isSelfAdjoint_inner (isSelfAdjoint_brsFinsetProjL2 F) u f,
      brsFinsetProjL2_apply_of_mem F hu]
  have hproj := (brsTreeSubspace 2 (F : Set BrsNode)).starProjection_eq_self_iff.mpr hmem
  have hzero := (Submodule.starProjection_apply_eq_zero_iff _).mpr horth
  rw [map_sub, hproj, sub_eq_zero] at hzero; exact hzero.symm

/-! ### Part 2: Finite prefix-closed forest uniform `brsConst p` bound (`p ≥ 2`) -/

private lemma eLpNorm_brsFinsetProjL2_le {p : ℝ} (hp : 2 ≤ p)
    {F : Finset BrsNode} (hF : IsPrefixClosedFinset F)
    (f : Lp ℝ 2 brsTreeMeasure) (hf : MemLp (f : (BrsNode → Bool) → ℝ) (ENNReal.ofReal p)
      brsTreeMeasure) :
    eLpNorm (brsFinsetProjL2 F f : (BrsNode → Bool) → ℝ) (ENNReal.ofReal p) brsTreeMeasure ≤
      ENNReal.ofReal (brsConst p) *
        eLpNorm (f : (BrsNode → Bool) → ℝ) (ENNReal.ofReal p) brsTreeMeasure := by
  let N : ℕ := F.card; let e : Fin N ≃o F := F.orderIsoOfFin rfl
  let σ : Fin N → BrsNode := fun i ↦ (e i).1
  have hσ_mono : StrictMono σ := fun _ _ h ↦ e.strictMono h
  have hσ_mem : ∀ i : Fin N, σ i ∈ F := fun i ↦ (e i).2
  have hσ_surj : ∀ τ ∈ F, ∃ i : Fin N, σ i = τ := fun τ hτ ↦
    ⟨e.symm ⟨τ, hτ⟩, congrArg Subtype.val (e.apply_symm_apply ⟨τ, hτ⟩)⟩
  let ℱ_fun : ℕ → MeasurableSpace (BrsNode → Bool) := fun k ↦
    ⨆ (i : Fin N) (_ : i.1 < k), brsCoordMeas (σ i)
  have hℱ_mono : Monotone ℱ_fun :=
    fun _ _ hk ↦ iSup₂_le fun i hi ↦ le_iSup₂_of_le i (hi.trans_le hk) le_rfl
  have hℱ_le : ∀ k, ℱ_fun k ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) := fun _ ↦
    iSup₂_le fun i _ ↦ brsCoordMeas_le (σ i)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
    ⟨ℱ_fun, hℱ_mono, hℱ_le⟩
  have hℱ_zero : ℱ 0 = ⊥ := by
    change (⨆ (i : Fin N) (_ : i.1 < 0), brsCoordMeas (σ i)) = ⊥; simp
  have hℱ_succ : ∀ (j : ℕ) (hj : j < N), ℱ (j + 1) = ℱ j ⊔ brsCoordMeas (σ ⟨j, hj⟩) :=
    fun j hj ↦ by
      refine le_antisymm ?_ (sup_le (ℱ.mono (Nat.le_succ j)) (le_iSup₂_of_le ⟨j,
        hj⟩ (Nat.lt_succ_self j) le_rfl))
      refine iSup₂_le fun i hi ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · refine le_trans ?_ le_sup_left; exact le_iSup₂_of_le i hlt le_rfl
      · have hi' : i = ⟨j, hj⟩ := Fin.ext heq; rw [hi']; exact le_sup_right
  have hanc_le_ℱ : ∀ (j : ℕ) (hj : j < N), brsAncMeas (σ ⟨j, hj⟩) ≤ ℱ j := fun j hj ↦ by
    refine brsAncMeas_le_iff.mpr fun τ hτ ↦ ?_
    obtain ⟨i, rfl⟩ := hσ_surj τ (hF _ (hσ_mem ⟨j, hj⟩) τ hτ)
    exact le_iSup₂_of_le i (hσ_mono.lt_iff_lt.mp (brsAnc_lt hτ)) le_rfl
  let 𝒯 : ℕ → MeasurableSpace (BrsNode → Bool) :=
    fun j ↦ ⨆ (i : Fin N) (_ : j ≤ i.1), brsCoordMeas (σ i)
  have h𝒯_le : ∀ j, 𝒯 j ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) := fun _ ↦
    iSup₂_le fun i _ ↦ brsCoordMeas_le (σ i)
  have hind_ℱ_𝒯 : ∀ j, Indep (ℱ j) (𝒯 j) brsTreeMeasure := fun j ↦ by
    let S₁ : Set BrsNode := {τ | ∃ i : Fin N, i.1 < j ∧ σ i = τ}
    let S₂ : Set BrsNode := {τ | ∃ i : Fin N, j ≤ i.1 ∧ σ i = τ}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]; rintro τ ⟨i₁, h1, rfl⟩ ⟨i₂, h2, heq⟩
      have hi : i₁ = i₂ := hσ_mono.injective heq.symm; subst hi; omega
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (indep_iSup_brsCoordMeas_of_disjoint hdisj)
        (iSup₂_le fun i hi ↦ le_iSup₂_of_le (σ i) ⟨i, hi, rfl⟩ le_rfl))
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le (σ i) ⟨i, hi, rfl⟩ le_rfl)
  have hind_ℱ_coord : ∀ (j : ℕ) (hj : j < N), Indep (ℱ j) (brsCoordMeas (σ ⟨j,
    hj⟩)) brsTreeMeasure :=
    fun j hj ↦ indep_of_indep_of_le_right (hind_ℱ_𝒯 j) (le_iSup₂_of_le ⟨j, hj⟩ le_rfl le_rfl)
  let 𝒢_dec : ℕ → MeasurableSpace (BrsNode → Bool) := fun k ↦ match k with
    | 0 => inferInstance | j + 1 => if hj : j < N then brsAncMeas (σ ⟨j, hj⟩) ⊔ 𝒯 j else ⊥
  have h𝒢_dec_le : ∀ k, 𝒢_dec k ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
    fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ j =>
        dsimp only [𝒢_dec]; split_ifs with hj
        · exact sup_le (brsAncMeas_le _) (h𝒯_le j)
        · exact bot_le
  have h𝒢_dec_anti : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ N → 𝒢_dec k₂ ≤ 𝒢_dec k₁ := by
    intro k₁ k₂ h12 h2N; cases k₁ with
    | zero => exact h𝒢_dec_le k₂
    | succ j₁ =>
      cases k₂ with
      | zero => omega
      | succ j₂ =>
        have hj₁ : j₁ < N := by omega
        have hj₂ : j₂ < N := by omega
        have hj12 : j₁ ≤ j₂ := by omega
        simp only [𝒢_dec, hj₁, hj₂, ↓reduceDIte]; refine sup_le ?_ ?_
        · rcases eq_or_lt_of_le hj12 with rfl | hlt
          · exact le_sup_left
          · refine brsAncMeas_le_iff.mpr fun τ hτ ↦ ?_
            obtain ⟨i, rfl⟩ := hσ_surj τ (hF _ (hσ_mem ⟨j₂, hj₂⟩) τ hτ)
            by_cases hij : j₁ ≤ i.1
            · refine le_trans ?_ le_sup_right; exact le_iSup₂_of_le i hij le_rfl
            · exact (brsAncMeas_le_iff.mp le_sup_left (σ i)
                (brsAnc_of_lt_of_lt hτ (hσ_mono (Nat.lt_of_not_ge hij)) (hσ_mono hlt)))
        · refine iSup₂_le fun i hi ↦ le_trans ?_ le_sup_right
          exact le_iSup₂_of_le i (hj12.trans hi) le_rfl
  let 𝒢_inc_fun : ℕ → MeasurableSpace (BrsNode → Bool) :=
    fun j ↦ if j ≤ N then 𝒢_dec (N - j) else inferInstance
  have h𝒢_inc_mono : Monotone 𝒢_inc_fun := fun j₁ j₂ h12 ↦ by
    dsimp only [𝒢_inc_fun]; split_ifs with h1 h2 h2
    · exact h𝒢_dec_anti (N - j₂) (N - j₁) (Nat.sub_le_sub_left h12 N) (Nat.sub_le N j₁)
    · exact h𝒢_dec_le (N - j₁)
    · omega
    · exact le_rfl
  have h𝒢_inc_le : ∀ j, 𝒢_inc_fun j ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
    fun j ↦ by
      dsimp only [𝒢_inc_fun]; split_ifs
      · exact h𝒢_dec_le _
      · exact le_rfl
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
    ⟨𝒢_inc_fun, h𝒢_inc_mono, h𝒢_inc_le⟩
  let f₀ : (BrsNode → Bool) → ℝ := (f : (BrsNode → Bool) → ℝ)
  have hf_int : Integrable f₀ brsTreeMeasure := (Lp.memLp f).integrable one_le_two
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfr_lp : ∀ i : Fin N,
      MemLp (fun ω ↦ f₀ ω * brsRad (σ i) ω) (ENNReal.ofReal p) brsTreeMeasure :=
    fun i ↦ hf.mul (memLp_brsRad ⊤ (σ i))
  let d : ℕ → (BrsNode → Bool) → ℝ := fun k ↦ match k with
    | 0 => brsTreeMeasure[f₀ | ℱ 0]
    | j + 1 => if hj : j < N then
        fun ω ↦ brsTreeMeasure[fun ω' ↦ f₀ ω' * brsRad (σ ⟨j, hj⟩) ω' | ℱ j] ω * brsRad (σ ⟨j,
          hj⟩) ω
      else 0
  let g : ℕ → (BrsNode → Bool) → ℝ := fun k ↦ match k with
    | 0 => brsTreeMeasure[f₀ | ⊥]
    | j + 1 => if hj : j < N then
        fun ω ↦ brsTreeMeasure[fun ω' ↦ f₀ ω' * brsRad (σ ⟨j, hj⟩) ω' | brsAncMeas (σ ⟨j, hj⟩)] ω *
          brsRad (σ ⟨j, hj⟩) ω
      else 0
  have hd_meas : ∀ k < N + 1, StronglyMeasurable[ℱ k] (d k) := fun k hk ↦ by
    cases k with
    | zero => exact stronglyMeasurable_condExp
    | succ j =>
      have hj : j < N := Nat.lt_of_succ_lt_succ hk; simp only [d, hj, ↓reduceDIte]
      refine (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j))).mul ?_
      rw [hℱ_succ j hj]; exact (stronglyMeasurable_brsRad_coord _).mono le_sup_right
  have hd_lp : ∀ k < N + 1, MemLp (d k) (ENNReal.ofReal p) brsTreeMeasure := fun k hk ↦ by
    cases k with
    | zero => exact hf.condExp hp_ge1
    | succ j =>
      have hj : j < N := Nat.lt_of_succ_lt_succ hk; simp only [d, hj, ↓reduceDIte]
      exact ((hfr_lp ⟨j, hj⟩).condExp hp_ge1).mul (memLp_brsRad ⊤ _)
  have hd_eq_diff : ∀ (j : ℕ) (hj : j < N),
      d (j + 1) =ᵐ[brsTreeMeasure] fun ω ↦ brsTreeMeasure[f₀ | ℱ (j +
        1)] ω - brsTreeMeasure[f₀ | ℱ j] ω :=
    fun j hj ↦ by
      simp only [d, hj, ↓reduceDIte]
      have hbit := condExp_sup_brsCoord (ℱ.le j : ℱ j ≤ (inferInstance : MeasurableSpace _))
        (σ ⟨j, hj⟩) (hind_ℱ_coord j hj) hf_int
      rw [← hℱ_succ j hj] at hbit; filter_upwards [hbit] with ω hω; linarith
  have hd_diff : ∀ k, 0 < k → k < N + 1 →
      brsTreeMeasure[d k | ℱ (k - 1)] =ᵐ[brsTreeMeasure] 0 := by
    intro k hk0 hkN; cases k with
    | zero => omega
    | succ j =>
      have hj : j < N := Nat.lt_of_succ_lt_succ hkN; simp only [Nat.add_sub_cancel]
      refine (condExp_congr_ae (hd_eq_diff j hj)).trans
        ((condExp_sub integrable_condExp integrable_condExp (ℱ j)).trans ?_)
      filter_upwards [condExp_condExp_of_le (ℱ.mono (Nat.le_succ j)) (ℱ.le (j + 1)) (f := f₀),
        condExp_condExp_of_le (le_refl (ℱ j)) (ℱ.le j) (f := f₀)] with ω ha hb
      simp only [Pi.sub_apply, Pi.zero_apply] at ha hb ⊢; rw [ha, hb, sub_self]
  have hg_meas : ∀ k < N + 1, StronglyMeasurable[ℱ k] (g k) := fun k hk ↦ by
    cases k with
    | zero =>
      change StronglyMeasurable[ℱ 0] brsTreeMeasure[f₀ | ⊥]
      rw [hℱ_zero]; exact stronglyMeasurable_condExp
    | succ j =>
      have hj : j < N := Nat.lt_of_succ_lt_succ hk; simp only [g, hj, ↓reduceDIte]
      refine (stronglyMeasurable_condExp.mono
        ((hanc_le_ℱ j hj).trans (ℱ.mono (Nat.le_succ j)))).mul ?_
      rw [hℱ_succ j hj]; exact (stronglyMeasurable_brsRad_coord _).mono le_sup_right
  have hg_lp : ∀ k < N + 1, MemLp (g k) (ENNReal.ofReal p) brsTreeMeasure := fun k hk ↦ by
    cases k with
    | zero => exact hf.condExp hp_ge1
    | succ j =>
      have hj : j < N := Nat.lt_of_succ_lt_succ hk; simp only [g, hj, ↓reduceDIte]
      exact ((hfr_lp ⟨j, hj⟩).condExp hp_ge1).mul (memLp_brsRad ⊤ _)
  have hg_diff : ∀ k, 0 < k → k < N + 1 →
      brsTreeMeasure[g k | ℱ (k - 1)] =ᵐ[brsTreeMeasure] 0 := by
    intro k hk0 hkN; cases k with
    | zero => omega
    | succ j =>
      have hj : j < N :=
        Nat.lt_of_succ_lt_succ hkN; simp only [Nat.add_sub_cancel, g, hj, ↓reduceDIte]
      let h : (BrsNode → Bool) → ℝ :=
        brsTreeMeasure[fun ω' ↦ f₀ ω' * brsRad (σ ⟨j, hj⟩) ω' | brsAncMeas (σ ⟨j, hj⟩)]
      have hhr_int : Integrable (fun ω ↦ h ω * brsRad (σ ⟨j, hj⟩) ω) brsTreeMeasure := by
        have h1 : Integrable (fun ω ↦ brsRad (σ ⟨j, hj⟩) ω * h ω) brsTreeMeasure :=
          (integrable_condExp : Integrable h brsTreeMeasure).bdd_mul
            (measurable_brsRad _).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by rw [norm_brsRad])
        exact h1.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
      have hr_int : Integrable (brsRad (σ ⟨j, hj⟩)) brsTreeMeasure :=
        Integrable.of_bound (measurable_brsRad _).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by rw [norm_brsRad])
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
          (stronglyMeasurable_condExp.mono (hanc_le_ℱ j hj)) hhr_int hr_int,
        condExp_indep_eq (brsCoordMeas_le _) (ℱ.le j) (stronglyMeasurable_brsRad_coord _)
          (hind_ℱ_coord j hj).symm] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
      change brsTreeMeasure[h * brsRad (σ ⟨j, hj⟩) | ℱ j] ω = 0
      rw [h1, h2, integral_brsRad, mul_zero]
  have hg_sq_dec : ∀ k < N + 1,
      (fun ω ↦ g k ω ^ 2) ≤ᵐ[brsTreeMeasure] brsTreeMeasure[fun ω ↦ d k ω ^ 2 | 𝒢_dec k] :=
        fun k hk ↦ by
    cases k with
    | zero =>
      dsimp only [d, g, 𝒢_dec]; rw [hℱ_zero]
      have hce := condExp_of_stronglyMeasurable (m := MeasurableSpace.pi)
        (m₀ := MeasurableSpace.pi) (μ := brsTreeMeasure) le_rfl
        (((stronglyMeasurable_condExp (m := ⊥) (f := f₀)).mono bot_le).pow 2)
        ((Lp.memLp f).condExp one_le_two).integrable_sq
      exact (EventuallyEq.of_eq hce.symm).le
    | succ j =>
      have hj : j < N := Nat.lt_of_succ_lt_succ hk; simp only [d, g, 𝒢_dec, hj, ↓reduceDIte]
      let X : (BrsNode → Bool) → ℝ :=
        brsTreeMeasure[fun ω' ↦ f₀ ω' * brsRad (σ ⟨j, hj⟩) ω' | ℱ j]
      have hX_l2 : MemLp X 2 brsTreeMeasure :=
        ((Lp.memLp f).mul (memLp_brsRad ⊤ _)).condExp one_le_two
      have hX2_int : Integrable (fun ω ↦ X ω ^ 2) brsTreeMeasure := hX_l2.integrable_sq
      have hindep_eq : brsTreeMeasure[fun ω ↦ X ω ^ 2 | brsAncMeas (σ ⟨j, hj⟩) ⊔ 𝒯 j] =ᵐ[
          brsTreeMeasure] brsTreeMeasure[fun ω ↦ X ω ^ 2 | brsAncMeas (σ ⟨j, hj⟩)] :=
        condExp_sup_indep (ℱ.le j) (hanc_le_ℱ j hj) (h𝒯_le j) (hind_ℱ_𝒯 j)
          ((stronglyMeasurable_condExp : StronglyMeasurable[ℱ j] X).pow 2) hX2_int
      have hsq_eq : (fun ω ↦ (X ω * brsRad (σ ⟨j, hj⟩) ω) ^ 2) = fun ω ↦ X ω ^ 2 := by
        ext ω; rw [mul_pow, brsRad_sq, mul_one]
      rw [hsq_eq]
      filter_upwards [(condExp_condExp_of_le (hanc_le_ℱ j hj) (ℱ.le j)
          (f := fun ω' ↦ f₀ ω' * brsRad (σ ⟨j, hj⟩) ω')).symm,
        sq_condExp_le_condExp_sq (brsAncMeas_le (σ ⟨j, hj⟩)) hX_l2, hindep_eq] with ω h1 h2 h3
      rw [mul_pow, brsRad_sq, mul_one, h1, h3]; exact h2
  -- Reverse indices for Stein dual Doob
  let d_rev : ℕ → (BrsNode → Bool) → ℝ := fun j ↦ d (N - j)
  let g_rev : ℕ → (BrsNode → Bool) → ℝ := fun j ↦ g (N - j)
  have hrev_sq := eLpNorm_squareFunction_le_of_sq_le_condExp (𝒢 := 𝒢) hp (N := N + 1)
    (d := d_rev) (g := g_rev) (fun j hj ↦ hd_lp (N - j) (by omega))
    (fun j hj ↦ (hg_lp (N - j) (by omega)).aestronglyMeasurable) (fun j hj ↦ by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp hj
      change (fun ω ↦ g (N - j) ω ^ 2) ≤ᵐ[brsTreeMeasure]
        brsTreeMeasure[fun ω ↦ d (N - j) ω ^ 2 | if j ≤ N then 𝒢_dec (N - j) else inferInstance]
      simp only [hjN, ↓reduceIte]; exact hg_sq_dec (N - j) (by omega))
  have hsum_rev : ∀ (h : ℕ → (BrsNode → Bool) → ℝ) (ω : BrsNode → Bool),
      ∑ j ∈ Finset.range (N + 1), h (N - j) ω ^ 2 = ∑ k ∈ Finset.range (N + 1), h k ω ^ 2 :=
    fun h ω ↦ Finset.sum_range_reflect (fun k ↦ h k ω ^ 2) (N + 1)
  have hS_step : eLpNorm (fun ω ↦ (∑ k ∈ Finset.range (N + 1), g k ω ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) brsTreeMeasure ≤ ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) *
        eLpNorm (fun ω ↦ (∑ k ∈ Finset.range (N + 1), d k ω ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) brsTreeMeasure := by
    simpa only [d_rev, g_rev, hsum_rev] using hrev_sq
  have hstep1 := eLpNorm_sum_le_burkholder_squareFunction hp hg_meas hg_lp hg_diff
  have hstep3 := eLpNorm_squareFunction_le_burkholder hp hd_meas hd_lp hd_diff
  have hd_sum_ae : (fun ω ↦ ∑ k ∈ Finset.range (N + 1), d k ω) =ᵐ[brsTreeMeasure]
      brsTreeMeasure[f₀ | ℱ N] := by
    have hall : ∀ᵐ ω ∂brsTreeMeasure, ∀ j ∈ Finset.range N,
        d (j + 1) ω = brsTreeMeasure[f₀ | ℱ (j + 1)] ω - brsTreeMeasure[f₀ | ℱ j] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ hd_eq_diff j (Finset.mem_range.mp hj)
    filter_upwards [hall] with ω hω
    have htel : ∀ m ≤ N, ∑ k ∈ Finset.range (m + 1), d k ω = brsTreeMeasure[f₀ | ℱ m] ω := by
      intro m hm
      induction m with
      | zero => simp [d]
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
          hω r (Finset.mem_range.mpr hm)]; ring
    exact htel N le_rfl
  have hg_sum_ae : (brsFinsetProjL2 F f : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure]
      fun ω ↦ ∑ k ∈ Finset.range (N + 1), g k ω := by
    have hall : ∀ᵐ ω ∂brsTreeMeasure, ∀ τ ∈ F,
        (brsNodeProjL2 τ f : (BrsNode → Bool) → ℝ) ω =
          brsTreeMeasure[fun ω' ↦ f₀ ω' * brsRad τ ω' | brsAncMeas τ] ω * brsRad τ ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun τ _ ↦ coeFn_brsNodeProjL2 τ f
    filter_upwards [Lp.coeFn_add (brsConstProjL2 f) (∑ τ ∈ F, brsNodeProjL2 τ f),
      Lp.coeFn_finsetSum F (fun τ ↦ brsNodeProjL2 τ f), coeFn_brsConstProjL2 f, hall]
      with ω h1 h2 h3 h4
    rw [brsFinsetProjL2, add_apply, FunLike.coe_sum,
      Finset.sum_apply, h1, Pi.add_apply, h2, Finset.sum_apply, h3, Finset.sum_range_succ',
      add_comm]
    congr 1
    have hbij : ∑ τ ∈ F, (brsNodeProjL2 τ f : (BrsNode → Bool) → ℝ) ω =
        ∑ i : Fin N, (brsNodeProjL2 (σ i) f : (BrsNode → Bool) → ℝ) ω := by
      symm
      refine Finset.sum_bij (fun (i : Fin N) _ ↦ σ i) (fun i _ ↦ hσ_mem i)
        (fun i₁ _ i₂ _ h ↦ hσ_mono.injective h)
        (fun τ hτ ↦ by obtain ⟨i, rfl⟩ := hσ_surj τ hτ; exact ⟨i, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    let f_ext : ℕ → ℝ := fun j ↦
      if hj : j < N then (brsNodeProjL2 (σ ⟨j, hj⟩) f : (BrsNode → Bool) → ℝ) ω else 0
    have hbij2 : ∑ i : Fin N, (brsNodeProjL2 (σ i) f : (BrsNode → Bool) → ℝ) ω =
        ∑ i : Fin N, f_ext i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [f_ext, i.isLt]
    rw [hbij, hbij2, Fin.sum_univ_eq_sum_range f_ext N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < N := Finset.mem_range.mp hj
    simp only [f_ext, g, hj', ↓reduceDIte]; exact h4 (σ ⟨j, hj'⟩) (hσ_mem ⟨j, hj'⟩)
  have hconst : ENNReal.ofReal ((p - 1) * (p / 2)) *
      (ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (p - 1)) =
      ENNReal.ofReal (brsConst p) := by
    have hc1 : 0 ≤ (p - 1) * (p / 2) := by nlinarith
    have hc2 : 0 ≤ (p / 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc1, brsConst_def,
      burkholderPStar_eq_self_of_two_le hp]
    congr 1
    have hp2 : 0 < p / 2 := by linarith
    have hrpow : (p / 2) * (p / 2) ^ (1 / 2 : ℝ) = (p / 2) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp2, Real.rpow_one]
    calc (p - 1) * (p / 2) * ((p / 2) ^ (1 / 2 : ℝ) * (p - 1))
        = (p - 1) ^ 2 * ((p / 2) * (p / 2) ^ (1 / 2 : ℝ)) := by ring
      _ = (p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ) := by rw [hrpow]
  calc eLpNorm (brsFinsetProjL2 F f : (BrsNode → Bool) → ℝ) (ENNReal.ofReal p) brsTreeMeasure
      = eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (N + 1), g k ω) (ENNReal.ofReal p) brsTreeMeasure :=
        eLpNorm_congr_ae hg_sum_ae
    _ ≤ ENNReal.ofReal ((p - 1) * (p / 2)) *
          eLpNorm (fun ω ↦ (∑ k ∈ Finset.range (N + 1), g k ω ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) brsTreeMeasure := hstep1
    _ ≤ ENNReal.ofReal ((p - 1) * (p / 2)) * (ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) *
          eLpNorm (fun ω ↦ (∑ k ∈ Finset.range (N + 1), d k ω ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) brsTreeMeasure) := by gcongr
    _ ≤ ENNReal.ofReal ((p - 1) * (p / 2)) * (ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (p - 1) * eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (N + 1), d k ω)
            (ENNReal.ofReal p) brsTreeMeasure)) := by gcongr
    _ = ENNReal.ofReal (brsConst p) * eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (N + 1), d k ω)
          (ENNReal.ofReal p) brsTreeMeasure := by
        rw [← mul_assoc (ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ))),
          ← mul_assoc (ENNReal.ofReal ((p - 1) * (p / 2))), hconst]
    _ = ENNReal.ofReal (brsConst p) *
          eLpNorm (brsTreeMeasure[f₀ | ℱ N]) (ENNReal.ofReal p) brsTreeMeasure := by
        rw [eLpNorm_congr_ae hd_sum_ae]
    _ ≤ ENNReal.ofReal (brsConst p) * eLpNorm f₀ (ENNReal.ofReal p) brsTreeMeasure := by
        gcongr; exact eLpNorm_condExp_le_eLpNorm f₀ hp_ge1

/-! ### Part 3: Orthogonal complementation of `brsTreeSubspace` (`1 < p < ∞`) -/

private lemma exists_prefixClosedFinset_superset {T : Set BrsNode} (hT : IsPrefixClosed T)
    {S : Finset BrsNode} (hST : (S : Set BrsNode) ⊆ T) :
    ∃ F : Finset BrsNode, S ⊆ F ∧ (F : Set BrsNode) ⊆ T ∧ IsPrefixClosedFinset F := by
  classical
  refine ⟨S ∪ S.biUnion brsAnc, Finset.subset_union_left, ?_, ?_⟩
  · intro τ hτ; rcases Finset.mem_union.mp hτ with h1 | h2
    · exact hST h1
    · rcases Finset.mem_biUnion.mp h2 with ⟨σ, hσ, hτσ⟩; exact hT σ (hST hσ) τ hτσ
  · intro σ hσ ρ hρσ; rcases Finset.mem_union.mp hσ with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, h1, hρσ⟩)
    · rcases Finset.mem_biUnion.mp h2 with ⟨σ', hσ', hσσ'⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ', hσ', brsAnc_trans hρσ hσσ'⟩)

private lemma exists_finset_of_mem_brsTreeSpan {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Set BrsNode}
    {y : Lp ℝ p brsTreeMeasure}
    (hy : y ∈ brsConstSubspace p ⊔ ⨆ σ ∈ T, brsNodeSubspace p σ) :
    ∃ S : Finset BrsNode, (S : Set BrsNode) ⊆ T ∧ y ∈ brsTreeSubspace p (S : Set BrsNode) := by
  let M : Submodule ℝ (Lp ℝ p brsTreeMeasure) :=
    { carrier := {w | ∃ S : Finset BrsNode, (S : Set BrsNode) ⊆ T ∧
      w ∈ brsTreeSubspace p (S : Set BrsNode)}
      zero_mem' := ⟨∅, by simp, (brsTreeSubspace p _).zero_mem⟩
      add_mem' := by
        rintro a b ⟨S₁, h1, ha⟩ ⟨S₂, h2, hb⟩; classical
        exact ⟨S₁ ∪ S₂, Finset.coe_union S₁ S₂ ▸ Set.union_subset h1 h2,
          (brsTreeSubspace p _).add_mem
            (brsTreeSubspace_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha)
            (brsTreeSubspace_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb)⟩
      smul_mem' := fun c _ ⟨S, hS, hw⟩ ↦ ⟨S, hS, (brsTreeSubspace p _).smul_mem c hw⟩ }
  have hle : brsConstSubspace p ⊔ ⨆ σ ∈ T, brsNodeSubspace p σ ≤ M :=
    sup_le
      (fun _ hx ↦ ⟨∅, by simp, by
        rw [brsTreeSubspace_def]
        exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hx)⟩)
      (iSup₂_le fun σ hσ _ hx ↦ ⟨{σ}, by simpa using hσ,
        brsNodeSubspace_le_brsTreeSubspace p (Finset.mem_singleton_self σ) hx⟩)
  exact hle hy

private lemma tendsto_brsFinsetProjL2_starProjection {T : Set BrsNode} (hT : IsPrefixClosed T)
    (f : Lp ℝ 2 brsTreeMeasure) :
    ∃ F : ℕ → Finset BrsNode, (∀ n, (F n : Set BrsNode) ⊆ T ∧ IsPrefixClosedFinset (F n)) ∧
      Tendsto (fun n ↦ brsFinsetProjL2 (F n) f) atTop
        (𝓝 ((brsTreeSubspace 2 T).starProjection f)) := by
  let P_T := (brsTreeSubspace 2 T).starProjection
  let W : Submodule ℝ (Lp ℝ 2 brsTreeMeasure) :=
    brsConstSubspace 2 ⊔ ⨆ σ ∈ T, brsNodeSubspace 2 σ
  have hPT_mem : P_T f ∈ closure (W : Set (Lp ℝ 2 brsTreeMeasure)) := by
    rw [← Submodule.topologicalClosure_coe, ← brsTreeSubspace_def]
    exact Submodule.starProjection_apply_mem (brsTreeSubspace 2 T) f
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hPT_mem
  have hex : ∀ n, ∃ F : Finset BrsNode, (F : Set BrsNode) ⊆ T ∧ IsPrefixClosedFinset F ∧
      u n ∈ brsTreeSubspace 2 (F : Set BrsNode) := fun n ↦ by
    obtain ⟨S, hST, huS⟩ := exists_finset_of_mem_brsTreeSpan (hu_mem n)
    obtain ⟨F, hSF, hFT, hFcl⟩ := exists_prefixClosedFinset_superset hT hST
    exact ⟨F, hFT, hFcl, brsTreeSubspace_mono (Finset.coe_subset.mpr hSF) huS⟩
  choose F hFT hFcl huF using hex
  refine ⟨F, fun n ↦ ⟨hFT n, hFcl n⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hcomp : brsFinsetProjL2 (F n) (P_T f) = brsFinsetProjL2 (F n) f := by
    rw [brsFinsetProjL2_eq_starProjection (F n)]
    exact DFunLike.congr_fun
      (Submodule.starProjection_comp_starProjection_of_le (brsTreeSubspace_mono (hFT n))) f
  have hnorm_le : ‖brsFinsetProjL2 (F n) (u n - P_T f)‖ ≤ ‖u n - P_T f‖ := by
    rw [brsFinsetProjL2_eq_starProjection (F n)]
    exact (brsTreeSubspace 2 (F n : Set BrsNode)).norm_starProjection_apply_le _
  have hdiff : brsFinsetProjL2 (F n) f - P_T f =
      (u n - P_T f) - brsFinsetProjL2 (F n) (u n - P_T f) := by
    rw [map_sub, brsFinsetProjL2_apply_of_mem (F n) (huF n), hcomp]; abel
  rw [dist_eq_norm, hdiff]
  calc ‖(u n - P_T f) - brsFinsetProjL2 (F n) (u n - P_T f)‖
      ≤ ‖u n - P_T f‖ + ‖brsFinsetProjL2 (F n) (u n - P_T f)‖ := norm_sub_le _ _
    _ ≤ ‖u n - P_T f‖ + ‖u n - P_T f‖ := add_le_add le_rfl hnorm_le
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hN₀ n hn)
        (by simpa [dist_eq_norm] using hN₀ n hn)
    _ = ε := add_halves ε

private lemma brsFinsetProjL2_mem_brsTreeSubspace {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {T : Set BrsNode} {F : Finset BrsNode} (hFT : (F : Set BrsNode) ⊆ T)
    {f : Lp ℝ 2 brsTreeMeasure} (hf : MemLp (f : (BrsNode → Bool) → ℝ) r brsTreeMeasure)
    (hPf : MemLp (brsFinsetProjL2 F f : (BrsNode → Bool) → ℝ) r brsTreeMeasure) :
    hPf.toLp (brsFinsetProjL2 F f) ∈ brsTreeSubspace r T := by
  let c₀ : Lp ℝ r brsTreeMeasure :=
    (∫ ω, (f : (BrsNode → Bool) → ℝ) ω ∂brsTreeMeasure) • brsConstOneLp r
  have hfr : ∀ σ : BrsNode, MemLp (fun ω ↦ (f : (BrsNode → Bool) → ℝ) ω * brsRad σ ω)
      r brsTreeMeasure := fun σ ↦ hf.mul (memLp_brsRad ⊤ σ)
  let term : BrsNode → Lp ℝ r brsTreeMeasure := fun σ ↦
    brsRadMulLI r σ (condExpLpCLM ℝ r (brsAncMeas σ) brsTreeMeasure ((hfr σ).toLp _))
  have hw_eq : hPf.toLp (brsFinsetProjL2 F f) = c₀ + ∑ σ ∈ F, term σ := by
    refine Lp.ext ?_
    have hall : ∀ᵐ ω ∂brsTreeMeasure, ∀ σ ∈ F,
        (term σ : (BrsNode → Bool) → ℝ) ω = (brsNodeProjL2 σ f : (BrsNode → Bool) → ℝ) ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun σ _ ↦ by
        filter_upwards [coeFn_brsRadMulLI r σ (condExpLpCLM ℝ r (brsAncMeas σ) brsTreeMeasure
            ((hfr σ).toLp _)),
          coeFn_condExpLpCLM (𝕜 := ℝ) (m := brsAncMeas σ) (p := r) ((hfr σ).toLp _),
          condExp_congr_ae (m := brsAncMeas σ) (hfr σ).coeFn_toLp,
          coeFn_brsNodeProjL2 σ f] with ω ha hb hc hd
        rw [ha, hb, hc, ← hd]
    filter_upwards [hPf.coeFn_toLp, Lp.coeFn_add c₀ (∑ σ ∈ F, term σ),
      Lp.coeFn_smul (∫ ω, (f : (BrsNode → Bool) → ℝ) ω ∂brsTreeMeasure) (brsConstOneLp r),
      coeFn_brsConstOneLp r, Lp.coeFn_add (brsConstProjL2 f) (∑ σ ∈ F, brsNodeProjL2 σ f),
      coeFn_brsConstProjL2 f, Lp.coeFn_finsetSum F term,
      Lp.coeFn_finsetSum F (fun σ ↦ brsNodeProjL2 σ f), hall] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, brsFinsetProjL2, add_apply, FunLike.coe_sum, Finset.sum_apply, h5, Pi.add_apply, h6,
      condExp_bot, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, mul_one, h7, h8,
      Finset.sum_apply, Finset.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun σ hσ ↦ (h9 σ hσ).symm)
  rw [hw_eq]
  refine (brsTreeSubspace r T).add_mem
    (Submodule.smul_mem _ _ (brsConstOneLp_mem_brsTreeSubspace r T))
    (Submodule.sum_mem _ fun σ hσ ↦ brsNodeSubspace_le_brsTreeSubspace r (hFT hσ)
      ((mem_brsNodeSubspace_iff r).mpr
        ⟨condExpLpCLM ℝ r (brsAncMeas σ) brsTreeMeasure ((hfr σ).toLp _),
          mem_lpMeas_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_condExpLpCLM _), rfl⟩))

private lemma tendsto_eLpNorm_of_tendsto_L2_of_eLpNorm_bdd {p : ℝ} (hp2 : 2 < p)
    {h : ℕ → (BrsNode → Bool) → ℝ} (hh_m : ∀ n, AEStronglyMeasurable (h n) brsTreeMeasure)
    (hh2 : Tendsto (fun n ↦ eLpNorm (h n) 2 brsTreeMeasure) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hhp1 : ∀ n, eLpNorm (h n) (ENNReal.ofReal (p + 1)) brsTreeMeasure ≤ M) :
    Tendsto (fun n ↦ eLpNorm (h n) (ENNReal.ofReal p) brsTreeMeasure) atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  set θ : ℝ := 1 / (p - 1)
  have hθ0 : 0 < θ := one_div_pos.mpr (by linarith)
  have hθ1 : 0 < 1 - θ := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hexp : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ θ * (x ^ (p + 1)) ^ (1 - θ) = x ^ p := fun x ↦ by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
      (mul_nonneg zero_le_two hθ0.le) (mul_nonneg hp1_pos.le hθ1.le)]
    congr 1; simp only [θ]; field_simp [hp1_ne]; ring
  have hlin : ∀ n, ∫⁻ ω, ‖h n ω‖ₑ ^ p ∂brsTreeMeasure ≤
      (∫⁻ ω, ‖h n ω‖ₑ ^ (2 : ℝ) ∂brsTreeMeasure) ^ θ * (M ^ (p + 1)) ^ (1 - θ) := fun n ↦ by
    have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := brsTreeMeasure)
      ((hh_m n).eNorm.pow_const (2 : ℝ)) ((hh_m n).eNorm.pow_const (p + 1))
      hθ0.le hθ1.le (add_sub_cancel θ 1)
    have h1' : ∫⁻ ω, ‖h n ω‖ₑ ^ p ∂brsTreeMeasure ≤
        (∫⁻ ω, ‖h n ω‖ₑ ^ (2 : ℝ) ∂brsTreeMeasure) ^ θ *
          (∫⁻ ω, ‖h n ω‖ₑ ^ (p + 1) ∂brsTreeMeasure) ^ (1 - θ) := by
      convert h1 using 2; ext ω; exact (hexp ‖h n ω‖ₑ).symm
    refine h1'.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ hθ1.le) zero_le)
    have hle := hhp1 n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp1_pos).ne'
      ENNReal.ofReal_ne_top (hh_m n), ENNReal.toReal_ofReal hp1_pos.le] at hle
    calc ∫⁻ ω, ‖h n ω‖ₑ ^ (p + 1) ∂brsTreeMeasure
        = ((∫⁻ ω, ‖h n ω‖ₑ ^ (p + 1) ∂brsTreeMeasure) ^ (1 / (p + 1))) ^ (p + 1) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one]
      _ ≤ M ^ (p + 1) := ENNReal.rpow_le_rpow hle hp1_pos.le
  have hI2 : Tendsto (fun n ↦ ∫⁻ ω, ‖h n ω‖ₑ ^ (2 : ℝ) ∂brsTreeMeasure) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ eLpNorm (h n) 2 brsTreeMeasure ^ (2 : ℝ)) atTop
        (𝓝 ((0 : ℝ≥0∞) ^ (2 : ℝ))) :=
      (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp hh2
    rw [ENNReal.zero_rpow_of_pos zero_lt_two] at h0
    refine h0.congr fun n ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hh_m n),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  have hIp : Tendsto (fun n ↦ ∫⁻ ω, ‖h n ω‖ₑ ^ p ∂brsTreeMeasure) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) hlin
    have hconst_ne : (M ^ (p + 1)) ^ (1 - θ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hθ1.le (ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hM)
    have hmul := ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const (y :=
      θ)).continuousAt.tendsto.comp hI2) (Or.inr hconst_ne)
    simpa [ENNReal.zero_rpow_of_pos hθ0] using hmul
  have hfin : Tendsto (fun n ↦ (∫⁻ ω, ‖h n ω‖ₑ ^ p ∂brsTreeMeasure) ^ (1 / p)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (∫⁻ ω, ‖h n ω‖ₑ ^ p ∂brsTreeMeasure) ^ (1 / p)) atTop
        (𝓝 ((0 : ℝ≥0∞) ^ (1 / p))) :=
      (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hIp
    rwa [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at h0
  refine hfin.congr fun n ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top (hh_m n), ENNReal.toReal_ofReal hp_pos.le]

/-- **Bourgain–Rosenthal–Schechtman (1981, Section 3)**: for every `1 < p < ∞` and every
prefix-closed set `T : Set BrsNode`, the closed tree subspace `brsTreeSubspace (ENNReal.ofReal p) T`
is `brsConst p`-orthogonally complemented in `Lp ℝ (ENNReal.ofReal p) brsTreeMeasure`. -/
theorem isOrthogComplemented_brsTreeSubspace {p : ℝ} (hp1 : 1 < p)
    {T : Set BrsNode} (hT : IsPrefixClosed T) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
    IsOrthogComplemented (ENNReal.ofReal p) (brsConst p)
      (brsTreeSubspace (ENNReal.ofReal p) T) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hr_ge1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hr_ge1⟩
  let r := ENNReal.ofReal p
  have hr : r ≠ ∞ := ENNReal.ofReal_ne_top
  let P_T : Lp ℝ 2 brsTreeMeasure →L[ℝ] Lp ℝ 2 brsTreeMeasure :=
    (brsTreeSubspace 2 T).starProjection
  have hP_orth : IsOrthogProj P_T :=
    ⟨(brsTreeSubspace 2 T).isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩
  have h_ge2 : ∀ {s : ℝ}, 2 ≤ s → IsLpBoundedOrthogProj (ENNReal.ofReal s) (brsConst s) P_T := by
    intro s hs2
    refine ⟨hP_orth, brsConst_pos (by linarith), fun f hf ↦ ?_⟩
    obtain ⟨F, hFprop, hFlim⟩ := tendsto_brsFinsetProjL2_starProjection hT f
    obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hFlim).exists_seq_tendsto_ae
    exact Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall fun k ↦ eLpNorm_brsFinsetProjL2_le hs2 (hFprop (φ k)).2 f hf)
      (fun k ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hφ_ae
  have hP : IsLpBoundedOrthogProj r (brsConst p) P_T := by
    by_cases hp2 : 2 ≤ p
    · exact h_ge2 hp2
    · push Not at hp2
      let q : ℝ := p / (p - 1)
      have hqp : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp1).symm
      have hq2 : 2 ≤ q := by rw [le_div_iff₀ (by linarith)]; linarith
      have hqp_enn : (ENNReal.ofReal q).HolderConjugate r := ENNReal.HolderConjugate.of_toReal (by
        rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp_pos.le])
      have hQ := (h_ge2 hq2).holderConjugate (p := ENNReal.ofReal q) (q := r) hr
      have hconst_eq : brsConst q = brsConst p := by
        rw [brsConst_def, brsConst_def, burkholderPStar_eq_self_of_two_le hq2,
          burkholderPStar_def, max_eq_right (by linarith : p ≤ p / (p - 1))]
      rwa [hconst_eq] at hQ
  refine ⟨isClosed_brsTreeSubspace r T, hr, P_T, hP, le_antisymm ?_ ?_⟩
  · have hfix_cl : IsClosed {x : Lp ℝ r brsTreeMeasure | hP.extendLp hr x = x} :=
      isClosed_eq (hP.extendLp hr).continuous continuous_id
    have hfix_sub : brsTreeSubspace r T ≤
        LinearMap.ker (hP.extendLp hr - ContinuousLinearMap.id ℝ _).toLinearMap := by
      rw [brsTreeSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun σ hσ ↦ ?_)) ?_
      · rw [brsConstSubspace_def, Submodule.span_singleton_le_iff_mem]
        have h1_2 : MemLp (brsConstOneLp 2 : (BrsNode → Bool) → ℝ) r brsTreeMeasure :=
          (memLp_const (1 : ℝ)).ae_eq (coeFn_brsConstOneLp 2).symm
        have h1_eq : brsConstOneLp r = h1_2.toLp (brsConstOneLp 2) :=
          Lp.ext ((coeFn_brsConstOneLp r).trans ((coeFn_brsConstOneLp 2).symm.trans
            h1_2.coeFn_toLp.symm))
        have hP1 : P_T (brsConstOneLp 2) = brsConstOneLp 2 :=
          (brsTreeSubspace 2 T).starProjection_eq_self_iff.mpr
            (brsConstOneLp_mem_brsTreeSubspace 2 T)
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
          ContinuousLinearMap.id_apply, sub_eq_zero, h1_eq]
        refine Lp.ext ?_
        filter_upwards [hP.extendLp_apply_of_memLp hr (brsConstOneLp 2) h1_2,
          h1_2.coeFn_toLp] with ω ha hb
        rw [ha, hP1, hb]
      · rw [brsNodeSubspace_def]
        rintro _ ⟨h, hh, rfl⟩
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
          ContinuousLinearMap.id_apply, sub_eq_zero]
        obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
          (show (h : Lp ℝ r brsTreeMeasure) ∈ closure (lpTwoSubmodule (E := ℝ) (p := r)
              (μ := brsTreeMeasure) : Set _) by rw [(dense_lpTwoSubmodule hr).closure_eq]; trivial)
        let Φ : Lp ℝ r brsTreeMeasure →L[ℝ] Lp ℝ r brsTreeMeasure :=
          (brsRadMulLI r σ).toLinearIsometry.toContinuousLinearMap.comp
            (condExpLpCLM ℝ r (brsAncMeas σ) brsTreeMeasure)
        have hΦ_apply : ∀ x, Φ x =
            brsRadMulLI r σ (condExpLpCLM ℝ r (brsAncMeas σ) brsTreeMeasure x) := fun x ↦ by
          rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry]
        have hΦ_h : Φ h = brsRadMulLI r σ h := by
          rw [hΦ_apply, condExpLpCLM_of_aestronglyMeasurable' (brsAncMeas_le σ)
            (mem_lpMeas_iff_aestronglyMeasurable.mp hh)]
        change hP.extendLp hr (brsRadMulLI r σ h) = brsRadMulLI r σ h
        rw [← hΦ_h]
        refine isClosed_eq ((hP.extendLp hr).continuous.comp Φ.continuous) Φ.continuous
          |>.mem_of_tendsto hu_lim (Eventually.of_forall fun n ↦ ?_)
        let g₂ : Lp ℝ 2 brsTreeMeasure := lpTwoSubmodule.toL2 ⟨u n, hu_mem n⟩
        let v₂ : Lp ℝ 2 brsTreeMeasure :=
          brsRadMulLI 2 σ (condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure g₂)
        have hv₂_r : MemLp (v₂ : (BrsNode → Bool) → ℝ) r brsTreeMeasure := by
          have hg₂_r : MemLp (g₂ : (BrsNode → Bool) → ℝ) r brsTreeMeasure :=
            (Lp.memLp (u n)).ae_eq (lpTwoSubmodule.toL2_ae ⟨u n, hu_mem n⟩).symm
          exact (((hg₂_r.condExp hr_ge1).ae_eq
            (coeFn_condExpLpCLM (𝕜 := ℝ) (m := brsAncMeas σ) (p := 2) g₂).symm).mul
            (memLp_brsRad ⊤ σ)).ae_eq (coeFn_brsRadMulLI 2 σ _).symm
        have hPv₂ : P_T v₂ = v₂ := (brsTreeSubspace 2 T).starProjection_eq_self_iff.mpr
          (brsNodeSubspace_le_brsTreeSubspace 2 hσ
            ((mem_brsNodeSubspace_iff 2).mpr
              ⟨condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure g₂,
                mem_lpMeas_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_condExpLpCLM _),
                  rfl⟩))
        have hΦ_eq : Φ (u n) = hv₂_r.toLp v₂ := by
          refine Lp.ext ?_
          rw [hΦ_apply]
          filter_upwards [coeFn_brsRadMulLI r σ
              (condExpLpCLM ℝ r (brsAncMeas σ) brsTreeMeasure (u n)),
            coeFn_condExpLpCLM (𝕜 := ℝ) (m := brsAncMeas σ) (p := r) (u n),
            condExp_congr_ae (m := brsAncMeas σ) (lpTwoSubmodule.toL2_ae ⟨u n, hu_mem n⟩),
            coeFn_condExpLpCLM (𝕜 := ℝ) (m := brsAncMeas σ) (p := 2) g₂,
            coeFn_brsRadMulLI 2 σ (condExpLpCLM ℝ 2 (brsAncMeas σ) brsTreeMeasure g₂),
            hv₂_r.coeFn_toLp] with ω ha hb hc hd he hf'
          rw [ha, hb, ← hc, ← hd, ← he, hf']
        change hP.extendLp hr (Φ (u n)) = Φ (u n)
        rw [hΦ_eq]
        refine Lp.ext ?_
        filter_upwards [hP.extendLp_apply_of_memLp hr v₂ hv₂_r, hv₂_r.coeFn_toLp] with ω ha hb
        rw [ha, hPv₂, hb]
      · exact isClosed_eq (hP.extendLp hr - ContinuousLinearMap.id ℝ _).continuous continuous_const
    intro x hx
    have hker := hfix_sub hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero] at hker
    exact ⟨x, hker⟩
  · let r' := ENNReal.ofReal (p + 1)
    have hrr' : r ≤ r' := ENNReal.ofReal_le_ofReal (by linarith)
    let S_pre : Submodule ℝ (Lp ℝ r brsTreeMeasure) :=
      { carrier := {x | hP.extendLp hr x ∈ brsTreeSubspace r T}
        zero_mem' := by simp [(brsTreeSubspace r T).zero_mem]
        add_mem' := fun {a b} ha hb ↦ by
          change hP.extendLp hr (a + b) ∈ brsTreeSubspace r T
          rw [map_add]; exact (brsTreeSubspace r T).add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          change hP.extendLp hr (c • a) ∈ brsTreeSubspace r T
          rw [map_smul]; exact (brsTreeSubspace r T).smul_mem c ha }
    have hS_cl : IsClosed (S_pre : Set (Lp ℝ r brsTreeMeasure)) :=
      (isClosed_brsTreeSubspace r T).preimage (hP.extendLp hr).continuous
    have hsub_lp : ∀ f : Lp ℝ 2 brsTreeMeasure,
        MemLp (f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure →
        ∃ hf : MemLp (f : (BrsNode → Bool) → ℝ) r brsTreeMeasure, hf.toLp f ∈ S_pre := by
      intro f hf'; have hf := hf'.mono_exponent hrr'; refine ⟨hf, ?_⟩
      have hPf' : MemLp (P_T f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure :=
        ContinuousLinearMap.memLp_apply_of_eLpNorm_le P_T
          ⟨brsConst (p + 1), (h_ge2 (by linarith : 2 ≤ p + 1)).2.1.le⟩
          (h_ge2 (by linarith : 2 ≤ p + 1)).strongTypeBound f hf'
      have hPf := hPf'.mono_exponent hrr'
      have hext : hP.extendLp hr (hf.toLp f) = hPf.toLp (P_T f) :=
        Lp.ext ((hP.extendLp_apply_of_memLp hr f hf).trans hPf.coeFn_toLp.symm)
      change hP.extendLp hr (hf.toLp f) ∈ brsTreeSubspace r T; rw [hext]
      obtain ⟨F, hFprop, hFlim⟩ := tendsto_brsFinsetProjL2_starProjection hT f
      have hFn' : ∀ n, MemLp (brsFinsetProjL2 (F n) f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure :=
        fun n ↦ memLp_iff.mpr ((eLpNorm_brsFinsetProjL2_le (by linarith : 2 ≤
          p + 1) (hFprop n).2 f hf').trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf'.eLpNorm_lt_top))
      let w : ℕ → Lp ℝ r brsTreeMeasure := fun n ↦
        ((hFn' n).mono_exponent hrr').toLp (brsFinsetProjL2 (F n) f)
      have hw_lim : Tendsto w atTop (𝓝 (hPf.toLp (P_T f))) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        have hcongr : (fun n ↦ eLpNorm ((w n : (BrsNode → Bool) → ℝ) -
            (hPf.toLp (P_T f) : (BrsNode → Bool) → ℝ)) r brsTreeMeasure) =
            fun n ↦ eLpNorm ((brsFinsetProjL2 (F n) f - P_T f : Lp ℝ 2 brsTreeMeasure) :
              (BrsNode → Bool) → ℝ) r brsTreeMeasure := funext fun n ↦
          eLpNorm_congr_ae ((((hFn' n).mono_exponent hrr').coeFn_toLp.sub hPf.coeFn_toLp).trans
            (Lp.coeFn_sub _ _).symm)
        rw [hcongr]
        have hFlim2 : Tendsto (fun n ↦ eLpNorm ((brsFinsetProjL2 (F n) f - P_T f :
            Lp ℝ 2 brsTreeMeasure) : (BrsNode → Bool) → ℝ) 2 brsTreeMeasure) atTop (𝓝 0) :=
          ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hFlim).congr
            fun n ↦ eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
        by_cases hp2 : p ≤ 2
        · have hr2 : r ≤ 2 := by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            hFlim2 (fun _ ↦ zero_le) (fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le hr2)
        · push Not at hp2
          let M : ℝ≥0∞ := ENNReal.ofReal (brsConst (p + 1)) *
            eLpNorm (f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure +
            eLpNorm (P_T f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure
          have hM : M ≠ ∞ := ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne hf'.eLpNorm_lt_top.ne,
              hPf'.eLpNorm_lt_top.ne⟩
          refine tendsto_eLpNorm_of_tendsto_L2_of_eLpNorm_bdd hp2
            (fun _ ↦ Lp.aestronglyMeasurable _) hFlim2 hM fun n ↦ ?_
          calc eLpNorm ((brsFinsetProjL2 (F n) f - P_T f : Lp ℝ 2 brsTreeMeasure) :
                (BrsNode → Bool) → ℝ) r' brsTreeMeasure
              = eLpNorm ((brsFinsetProjL2 (F n) f : (BrsNode → Bool) → ℝ) -
                  (P_T f : (BrsNode → Bool) → ℝ)) r' brsTreeMeasure :=
                    eLpNorm_congr_ae (Lp.coeFn_sub _ _)
            _ ≤ eLpNorm (brsFinsetProjL2 (F n) f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure +
                  eLpNorm (P_T f : (BrsNode → Bool) → ℝ) r' brsTreeMeasure :=
                    eLpNorm_sub_le (hr_ge1.trans hrr')
            _ ≤ M := add_le_add
                (eLpNorm_brsFinsetProjL2_le (by linarith : 2 ≤ p + 1) (hFprop n).2 f hf') le_rfl
      exact (isClosed_brsTreeSubspace r T).mem_of_tendsto hw_lim (Eventually.of_forall fun n ↦
        brsFinsetProjL2_mem_brsTreeSubspace (hFprop n).1 hf ((hFn' n).mono_exponent hrr'))
    have hS_top : S_pre = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ hS_cl.closure_subset_iff.mpr ?_ (Lp.simpleFunc.dense hr x)
      intro y hy
      refine Lp.simpleFunc.induction (zero_lt_one.trans_le hr_ge1).ne' hr
        (P := fun s ↦ (s : Lp ℝ r brsTreeMeasure) ∈ S_pre)
        (fun c A hA _ ↦ ?_) (fun _ _ _ _ _ ih1 ih2 ↦ S_pre.add_mem ih1 ih2) ⟨y, hy⟩
      let ind_2 := indicatorConstLp 2 hA (measure_ne_top brsTreeMeasure A) c
      have hind' : MemLp (ind_2 : (BrsNode → Bool) → ℝ) r' brsTreeMeasure :=
        (memLp_indicator_const r' hA.nullMeasurableSet c (.inr (measure_ne_top _ _))).ae_eq
          (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top _ _) (c := c)).symm
      obtain ⟨hf, hmem⟩ := hsub_lp ind_2 hind'
      have hind_eq : hf.toLp ind_2 = indicatorConstLp r hA (measure_ne_top brsTreeMeasure A) c :=
        Lp.ext (hf.coeFn_toLp.trans
          ((indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top _ _) (c := c)).trans
            (indicatorConstLp_coeFn (p := r) (hs := hA) (hμs := measure_ne_top _ _)
              (c := c)).symm))
      rw [Lp.simpleFunc.coe_indicatorConst, ← hind_eq]
      exact hmem
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ S_pre := hS_top ▸ trivial
    exact hx

end Papers.arxiv_2401_09583.BRS

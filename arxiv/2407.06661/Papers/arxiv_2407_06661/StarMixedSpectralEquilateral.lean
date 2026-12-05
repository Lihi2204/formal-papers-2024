module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661, https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_06661.StarMixedSpectralStd

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Denumerable
import TauCeti.Analysis.Normed.Lp.Basic

import all Papers.arxiv_2407_06661.StarMixed
import all Papers.arxiv_2407_06661.StarMixedSpectralStd

/-!
# Equilateral Mixed Dirichlet--Neumann Star-Graph Completeness and Section 6.1 Errata

Completes Section 6.1 (`\label{spec_diff_neumann}`, lines 1250--1291, `\eqref{nini}`) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`) under standard Lean axioms for unit equilateral
(`L = 1`) mixed star networks (`NdPos + NnPos + NdNeg + NnNeg = N`, `1 ≤ NdPos + NdNeg`,
`kMinus < 0`): coupled eigenpair verification, orthonormal eigenmode completeness (`StarMixedEqIdx`,
`starMixedEqHilbertBasis`), coupled eigenvalue simplicity, infinite root existence on `(2,2,2,2)`
for `kMinus ∈ [-4, -1]`, and Section 6.1 errata counterexamples (L1259 `NdPos - 1`,
L1266 `NdNeg - 1`, L1282/L1284 `x`-denominators, and `\eqref{nini}` omitting `λ ≤ 0`).
-/

public section
noncomputable section
namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Group partition helpers and coupled eigenmode verification -/

private lemma starMixed_four_part {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (j : Fin N) :
    (isStarMixedPosDir NdPos j ∧ ¬isStarMixedPosNeu NdPos NnPos j ∧
      ¬isStarMixedNegDir NdPos NnPos NdNeg j ∧ ¬isStarMixedNegNeu NdPos NnPos NdNeg j) ∨
    (¬isStarMixedPosDir NdPos j ∧ isStarMixedPosNeu NdPos NnPos j ∧
      ¬isStarMixedNegDir NdPos NnPos NdNeg j ∧ ¬isStarMixedNegNeu NdPos NnPos NdNeg j) ∨
    (¬isStarMixedPosDir NdPos j ∧ ¬isStarMixedPosNeu NdPos NnPos j ∧
      isStarMixedNegDir NdPos NnPos NdNeg j ∧ ¬isStarMixedNegNeu NdPos NnPos NdNeg j) ∨
    (¬isStarMixedPosDir NdPos j ∧ ¬isStarMixedPosNeu NdPos NnPos j ∧
      ¬isStarMixedNegDir NdPos NnPos NdNeg j ∧ isStarMixedNegNeu NdPos NnPos NdNeg j) := by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
    isStarMixedNegNeu_iff]
  have := j.isLt; omega

private lemma starMixed_group_hk {N NdPos NnPos : ℕ} (NdNeg : ℕ) (kMinus : ℝ) (j : Fin N) :
    (isStarMixedPosDir NdPos j ∨ isStarMixedPosNeu NdPos NnPos j →
      starMixedConductivity NdPos NnPos kMinus j = 1) ∧
    (isStarMixedNegDir NdPos NnPos NdNeg j ∨ isStarMixedNegNeu NdPos NnPos NdNeg j →
      starMixedConductivity NdPos NnPos kMinus j = kMinus) := by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
    isStarMixedNegNeu_iff, starMixedConductivity_apply]
  exact ⟨fun h ↦ ite_eq_left (by omega), fun h ↦ ite_eq_right (by omega)⟩

private lemma starMixed_group_hd {N NdPos NnPos NdNeg : ℕ} (j : Fin N) :
    (isStarMixedPosDir NdPos j ∨ isStarMixedNegDir NdPos NnPos NdNeg j →
      isStarMixedDirEdge NdPos NnPos NdNeg j) ∧
    (isStarMixedPosNeu NdPos NnPos j ∨ isStarMixedNegNeu NdPos NnPos NdNeg j →
      ¬isStarMixedDirEdge NdPos NnPos NdNeg j) := by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
    isStarMixedNegNeu_iff, isStarMixedDirEdge_iff]
  exact ⟨fun h ↦ h, fun h h' ↦ by rcases h with h | h <;> rcases h' with h' | h' <;> omega⟩

private lemma finset_sum_split_four {N : ℕ} (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀]
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hp : ∀ j : Fin N, (P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨
      (¬P₀ j ∧ ¬P₁ j ∧ P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ P₃ j))
    (f : Fin N → ℝ) (c₀ c₁ c₂ c₃ : ℝ) (h0 : ∀ j, P₀ j → f j = c₀)
    (h1 : ∀ j, P₁ j → f j = c₁) (h2 : ∀ j, P₂ j → f j = c₂) (h3 : ∀ j, P₃ j → f j = c₃) :
    ∑ j : Fin N, f j = ((Finset.univ.filter P₀).card : ℝ) * c₀ +
      ((Finset.univ.filter P₁).card : ℝ) * c₁ + ((Finset.univ.filter P₂).card : ℝ) * c₂ +
      ((Finset.univ.filter P₃).card : ℝ) * c₃ := by
  have hf : ∀ j : Fin N, f j = (if P₀ j then c₀ else 0) + (if P₁ j then c₁ else 0) +
      (if P₂ j then c₂ else 0) + (if P₃ j then c₃ else 0) := fun j ↦ by
    rcases hp j with ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ <;>
      simp only [g0, g1, g2, g3, ↓reduceIte, add_zero, zero_add]
    exacts [h0 j g0, h1 j g1, h2 j g2, h3 j g3]
  simp_rw [hf, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma starMixedH2HatToL2_zero {N : ℕ} (L : Fin N → ℝ) : starMixedH2HatToL2 L 0 = 0 :=
  PiLp.ext fun j ↦ by simp [starMixedH2HatToL2_apply]

private lemma starMixedH2HatToL2_smul {N : ℕ} (L : Fin N → ℝ) (c : ℝ) (U : StarH2Hat L) :
    starMixedH2HatToL2 L (c • U) = c • starMixedH2HatToL2 L U :=
  PiLp.ext fun j ↦ by simp [starMixedH2HatToL2_apply]

private lemma smul_w22Affine (c a b : ℝ) :
    c • w22Affine zero_lt_one a b = w22Affine zero_lt_one (c * a) (c * b) := by
  refine edgeH2ToH1_injective 1 (edgeRepC0_injective zero_lt_one ?_); ext t
  rw [map_smul, map_smul, edgeH2ToH1_w22Affine, edgeH2ToH1_w22Affine, ContinuousMap.smul_apply,
    smul_eq_mul, edgeRepC0_w1pAffine, edgeRepC0_w1pAffine]; ring

private lemma starMixedHarmonic_kirchhoff {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (kMinus : ℝ) :
    ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL zero_lt_one
      (if isStarMixedDirEdge NdPos NnPos NdNeg j then w22Affine zero_lt_one 1 0
       else w22Affine zero_lt_one 0 1) = (NdPos : ℝ) + kMinus * NdNeg := by
  have hk := starMixed_group_hk (N := N) (NdPos := NdPos) (NnPos := NnPos) NdNeg kMinus
  have hd := starMixed_group_hd (N := N) (NdPos := NdPos) (NnPos := NnPos) (NdNeg := NdNeg)
  rw [finset_sum_split_four _ _ _ _ (starMixed_four_part hN) _ 1 0 kMinus 0
    (fun j g ↦ by rw [(hk j).1 (.inl g), ite_eq_left ((hd j).1 (.inl g)),
      edgeH2DerivTraceL_w22Affine]; ring)
    (fun j g ↦ by rw [(hk j).1 (.inr g), ite_eq_right ((hd j).2 (.inl g)),
      edgeH2DerivTraceL_w22Affine]; ring)
    (fun j g ↦ by rw [(hk j).2 (.inl g), ite_eq_left ((hd j).1 (.inr g)),
      edgeH2DerivTraceL_w22Affine]; ring)
    (fun j g ↦ by rw [(hk j).2 (.inr g), ite_eq_right ((hd j).2 (.inr g)),
      edgeH2DerivTraceL_w22Affine]; ring),
    card_filter_posDir hN, card_filter_posNeu hN, card_filter_negDir hN, card_filter_negNeu hN]
  ring

private lemma starMixedH2_mem_domain_and_eig {N NdPos NnPos NdNeg : ℕ} (hN : 1 ≤ N)
    {kMinus lam : ℝ} (U : StarH2Hat (fun _ : Fin N ↦ 1))
    (htrL : ∀ j, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = 1)
    (htr0 : ∀ j, isStarMixedDirEdge NdPos NnPos NdNeg j →
      edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) = 0)
    (hneu : ∀ j, ¬isStarMixedDirEdge NdPos NnPos NdNeg j → edgeH2DerivTrace0 zero_lt_one (U j) = 0)
    (hkirch : ∑ j : Fin N,
      starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL zero_lt_one (U j) = 0)
    (hode : ∀ j, -(starMixedConductivity NdPos NnPos kMinus j • edgeSecondDerivL2 1 (U j)) =
      lam • edgeValueL2 1 (edgeH2ToH1 1 (U j))) :
    let ψ := starMixedH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U
    ψ ≠ 0 ∧ ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ = lam • ψ :=
  have hmem := (starMixedStdOperator_domain _ _ _ _).symm ▸
    starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      (mem_starH1MixedSubmodule_iff.mpr ⟨fun i l ↦ (htrL i).trans (htrL l).symm, htr0⟩)
      hneu hkirch
  ⟨fun h0 ↦ by
    have h1 := htrL ⟨0, hN⟩
    rw [congrFun (starMixedH2HatToL2_injective _ (h0.trans (starMixedH2HatToL2_zero _).symm))
      ⟨0, hN⟩, Pi.zero_apply, map_zero, map_zero] at h1; exact zero_ne_one h1,
   hmem, PiLp.ext fun j ↦ by
    rw [starMixedStdOperator_apply_of_lift hmem j, PiLp.smul_apply, starMixedH2HatToL2_apply, hode]⟩

private lemma four_branch_H2_eq {N : ℕ} (NdPos NnPos NdNeg : ℕ) (f₁ f₂ f₃ f₄ : EdgeH2 1)
    (j : Fin N) :
    let U : StarH2Hat (fun _ : Fin N ↦ 1) := fun i ↦
      if isStarMixedPosDir NdPos i then f₁ else if isStarMixedPosNeu NdPos NnPos i then f₂
      else if isStarMixedNegDir NdPos NnPos NdNeg i then f₃ else f₄
    (isStarMixedPosDir NdPos j → U j = f₁) ∧ (isStarMixedPosNeu NdPos NnPos j → U j = f₂) ∧
    (isStarMixedNegDir NdPos NnPos NdNeg j → U j = f₃) ∧
    (isStarMixedNegNeu NdPos NnPos NdNeg j → U j = f₄) := by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
    isStarMixedNegNeu_iff]
  refine ⟨fun g ↦ by simp [g], fun g ↦ by simp [show ¬j.val < NdPos by omega, g],
    fun g ↦ by simp [show ¬j.val < NdPos by omega,
      show ¬(NdPos ≤ j.val ∧ j.val < NdPos + NnPos) by omega, g],
    fun _ ↦ by simp [show ¬j.val < NdPos by omega,
      show ¬(NdPos ≤ j.val ∧ j.val < NdPos + NnPos) by omega,
      show ¬(NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg) by omega]⟩

private lemma coupled_two_phase_mem_domain_and_eig {N NdPos NnPos NdNeg : ℕ} (hN1 : 1 ≤ N)
    (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁]
    [DecidablePred P₂] [DecidablePred P₃]
    (hp : ∀ j : Fin N, (P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨
      (¬P₀ j ∧ ¬P₁ j ∧ P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ P₃ j))
    {kMinus kP kQ θ ϕ lam : ℝ} (hϕ : 0 < ϕ) (U : StarH2Hat (fun _ : Fin N ↦ 1))
    (hU : ∀ j, (P₀ j → U j = (1 / Real.sin θ) • w22Sin zero_lt_one θ) ∧
      (P₁ j → U j = (1 / Real.cos θ) • w22CosSub zero_lt_one θ 0) ∧
      (P₂ j → U j = (1 / Real.sinh ϕ) • w22Sinh zero_lt_one ϕ) ∧
      (P₃ j → U j = (1 / Real.cosh ϕ) • w22CoshSub zero_lt_one ϕ 0))
    (hsin : ∀ j, P₀ j → Real.sin θ ≠ 0) (hcos : ∀ j, P₁ j → Real.cos θ ≠ 0)
    (hk : ∀ j, (P₀ j ∨ P₁ j → starMixedConductivity NdPos NnPos kMinus j = kP) ∧
      (P₂ j ∨ P₃ j → starMixedConductivity NdPos NnPos kMinus j = kQ))
    (hd : ∀ j, (P₀ j ∨ P₂ j → isStarMixedDirEdge NdPos NnPos NdNeg j) ∧
      (P₁ j ∨ P₃ j → ¬isStarMixedDirEdge NdPos NnPos NdNeg j))
    (hlamP : kP * θ ^ 2 = lam) (hlamQ : -(kQ * ϕ ^ 2) = lam)
    (hkirch : ((Finset.univ.filter P₀).card : ℝ) * (kP * θ * (Real.cos θ / Real.sin θ)) +
      ((Finset.univ.filter P₁).card : ℝ) * (-(kP * θ * (Real.sin θ / Real.cos θ))) +
      ((Finset.univ.filter P₂).card : ℝ) * (kQ * ϕ * (Real.cosh ϕ / Real.sinh ϕ)) +
      ((Finset.univ.filter P₃).card : ℝ) * (kQ * ϕ * (Real.sinh ϕ / Real.cosh ϕ)) = 0) :
    let ψ := starMixedH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U
    ψ ≠ 0 ∧ ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ = lam • ψ := by
  have hb : ∀ j : Fin N, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = 1 ∧
      (isStarMixedDirEdge NdPos NnPos NdNeg j → edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) = 0) ∧
      (¬isStarMixedDirEdge NdPos NnPos NdNeg j → edgeH2DerivTrace0 zero_lt_one (U j) = 0) ∧
      -(starMixedConductivity NdPos NnPos kMinus j • edgeSecondDerivL2 1 (U j)) =
        lam • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := fun j ↦ by
    rcases hp j with ⟨g, _⟩ | ⟨_, g, _⟩ | ⟨_, _, g, _⟩ | ⟨_, _, _, g⟩
    · rw [(hU j).1 g, (hk j).1 (.inl g)]
      refine ⟨by rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, smul_eq_mul,
          mul_one, one_div_mul_cancel (hsin j g)],
        fun _ ↦ by rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero],
        fun hn ↦ absurd ((hd j).1 (.inl g)) hn,
        by rw [map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul, edgeH2ToH1_w22Sin,
          smul_smul, smul_smul, smul_smul, ← neg_smul, ← hlamP]; congr 1; ring⟩
    · rw [(hU j).2.1 g, (hk j).1 (.inr g)]
      refine ⟨by rw [map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub, sub_zero,
          mul_one, smul_eq_mul, one_div_mul_cancel (hcos j g)],
        fun h ↦ absurd h ((hd j).2 (.inl g)),
        fun _ ↦ by rw [map_smul, edgeH2DerivTrace0_w22CosSub, mul_zero, Real.sin_zero,
          mul_zero, smul_zero],
        by rw [map_smul, edgeSecondDerivL2_w22CosSub, map_smul, map_smul, edgeH2ToH1_w22CosSub,
          smul_smul, smul_smul, smul_smul, ← neg_smul, ← hlamP]; congr 1; ring⟩
    · rw [(hU j).2.2.1 g, (hk j).2 (.inl g)]
      refine ⟨by rw [map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh, mul_one,
          smul_eq_mul, one_div_mul_cancel (Real.sinh_pos_iff.mpr hϕ).ne'],
        fun _ ↦ by rw [map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh, smul_zero],
        fun hn ↦ absurd ((hd j).1 (.inr g)) hn,
        by rw [map_smul, edgeSecondDerivL2_w22Sinh, map_smul, map_smul, edgeH2ToH1_w22Sinh,
          smul_smul, smul_smul, smul_smul, ← neg_smul, ← hlamQ]; congr 1; ring⟩
    · rw [(hU j).2.2.2 g, (hk j).2 (.inr g)]
      refine ⟨by rw [map_smul, map_smul, edgeH2ToH1_w22CoshSub, edgeTraceL_w1pCoshSub, sub_zero,
          mul_one, smul_eq_mul, one_div_mul_cancel (Real.cosh_pos ϕ).ne'],
        fun h ↦ absurd h ((hd j).2 (.inr g)),
        fun _ ↦ by rw [map_smul, edgeH2DerivTrace0_w22CoshSub, mul_zero, Real.sinh_zero,
          mul_zero, neg_zero, smul_zero],
        by rw [map_smul, edgeSecondDerivL2_w22CoshSub, map_smul, map_smul, edgeH2ToH1_w22CoshSub,
          smul_smul, smul_smul, smul_smul, ← neg_smul, ← hlamQ]; congr 1; ring⟩
  refine starMixedH2_mem_domain_and_eig hN1 U (fun j ↦ (hb j).1) (fun j ↦ (hb j).2.1)
    (fun j ↦ (hb j).2.2.1) ?_ (fun j ↦ (hb j).2.2.2)
  rwa [finset_sum_split_four P₀ P₁ P₂ P₃ hp _ (kP * θ * (Real.cos θ / Real.sin θ))
    (-(kP * θ * (Real.sin θ / Real.cos θ))) (kQ * ϕ * (Real.cosh ϕ / Real.sinh ϕ))
    (kQ * ϕ * (Real.sinh ϕ / Real.cosh ϕ))
    (fun j g ↦ by rw [(hk j).1 (.inl g), (hU j).1 g, map_smul, edgeH2DerivTraceL_w22Sin,
      smul_eq_mul, mul_one]; ring)
    (fun j g ↦ by rw [(hk j).1 (.inr g), (hU j).2.1 g, map_smul, edgeH2DerivTraceL_w22CosSub,
      sub_zero, mul_one, smul_eq_mul]; ring)
    (fun j g ↦ by rw [(hk j).2 (.inl g), (hU j).2.2.1 g, map_smul, edgeH2DerivTraceL_w22Sinh,
      mul_one, smul_eq_mul]; ring)
    (fun j g ↦ by rw [(hk j).2 (.inr g), (hU j).2.2.2 g, map_smul, edgeH2DerivTraceL_w22CoshSub,
      sub_zero, mul_one, smul_eq_mul]; ring)]

private lemma mul_kMinus_div_sqrt {kMinus x : ℝ} (hkM : kMinus < 0) :
    kMinus * (x / Real.sqrt (-kMinus)) = -(x * Real.sqrt (-kMinus)) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  calc kMinus * (x / Real.sqrt (-kMinus))
      = -(Real.sqrt (-kMinus) ^ 2) * (x / Real.sqrt (-kMinus)) := by
        rw [Real.sq_sqrt (neg_nonneg.mpr hkM.le), neg_neg]
    _ = -(x * Real.sqrt (-kMinus)) := by field_simp [hs.ne']

private lemma neg_kirch_eq {kMinus κ a b c d c₁ c₂ c₃ c₄ : ℝ} (hkM : kMinus < 0) :
    let s := Real.sqrt (-kMinus)
    c * (kMinus * (κ / s) * c₁) + d * -(kMinus * (κ / s) * c₂) +
      a * (1 * κ * c₃) + b * (1 * κ * c₄) =
    (κ / s) * (a * s * c₃ + b * s * c₄ - c * (-kMinus) * c₁ + d * (-kMinus) * c₂) := by
  intro s; have hs : s ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hkM)).ne'
  have hs2 : kMinus = -(s ^ 2) := by rw [Real.sq_sqrt (neg_nonneg.mpr hkM.le), neg_neg]
  rw [hs2]; field_simp [hs]; ring

/-- Every root `ω > 0` of `IsStarMixedPosCoupledDispersion` gives a nonzero eigenmode
`starMixedPosCoupledMode` in `D(A_mix)` with eigenvalue `ω ^ 2`. -/
theorem starMixedPosCoupledMode_mem_domain_and_eig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus ω : ℝ} (hkM : kMinus < 0)
    (hdisp : IsStarMixedPosCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω) :
    let ψ := starMixedPosCoupledMode N NdPos NnPos NdNeg kMinus ω
    ψ ≠ 0 ∧ ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ = (ω ^ 2) • ψ := by
  rcases hdisp with ⟨hω, hsin, hcos, hdisp_eq⟩
  refine coupled_two_phase_mem_domain_and_eig (by omega)
    (isStarMixedPosDir NdPos) (isStarMixedPosNeu NdPos NnPos)
    (isStarMixedNegDir NdPos NnPos NdNeg) (isStarMixedNegNeu NdPos NnPos NdNeg)
    (starMixed_four_part hN) (div_pos hω (Real.sqrt_pos.mpr (neg_pos.mpr hkM))) _
    (fun j ↦ four_branch_H2_eq NdPos NnPos NdNeg _ _ _ _ j)
    (fun j g ↦ hsin (by rw [isStarMixedPosDir_iff] at g; omega))
    (fun j g ↦ hcos (by rw [isStarMixedPosNeu_iff] at g; omega))
    (fun j ↦ starMixed_group_hk NdNeg kMinus j) (fun j ↦ starMixed_group_hd j)
    (one_mul _) (by rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hkM.le)]; field_simp [hkM.ne]) ?_
  rw [card_filter_posDir hN, card_filter_posNeu hN, card_filter_negDir hN, card_filter_negNeu hN,
    mul_kMinus_div_sqrt hkM]
  linear_combination ω * hdisp_eq

/-- When `(NdPos : ℝ) + kMinus * (NdNeg : ℝ) = 0`, `starMixedZeroCoupledMode` is nonzero and lies
in `ker(A_mix)` (`λ = 0`). -/
theorem starMixedZeroCoupledMode_mem_domain_and_eig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg) {kMinus : ℝ}
    (hzero : (NdPos : ℝ) + kMinus * (NdNeg : ℝ) = 0) :
    let ψ := starMixedZeroCoupledMode N NdPos NnPos NdNeg
    ψ ≠ 0 ∧ ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ = (0 : ℝ) • ψ := by
  let U := starMixedHarmonicH2 (L := fun _ : Fin N ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (isStarMixedDirEdge NdPos NnPos NdNeg) (fun _ ↦ 1)
  have hU_eq : ∀ j : Fin N, U j = if isStarMixedDirEdge NdPos NnPos NdNeg j then
      w22Affine zero_lt_one 1 0 else w22Affine zero_lt_one 0 1 := fun j ↦ by
    change (if isStarMixedDirEdge NdPos NnPos NdNeg j then
      w22Affine zero_lt_one (1 / 1) 0 else w22Affine zero_lt_one 0 1) = _
    rw [div_one]
  refine starMixedH2_mem_domain_and_eig (by omega) U
    (fun j ↦ by rw [hU_eq j]; split_ifs <;> rw [edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine] <;>
      norm_num)
    (fun j hj ↦ by rw [hU_eq j, ite_eq_left hj, edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine])
    (fun j hj ↦ by rw [hU_eq j, ite_eq_right hj, edgeH2DerivTrace0_w22Affine])
    (by simp_rw [hU_eq]; rw [starMixedHarmonic_kirchhoff hN kMinus, hzero])
    (fun j ↦ by rw [zero_smul, hU_eq j]; split_ifs <;>
      rw [edgeSecondDerivL2_w22Affine, smul_zero, neg_zero])

/-- Every root `κ > 0` of `IsStarMixedNegCoupledDispersion` gives a nonzero eigenmode
`starMixedNegCoupledMode` in `D(A_mix)` with eigenvalue `-(κ ^ 2)`. -/
theorem starMixedNegCoupledMode_mem_domain_and_eig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus κ : ℝ} (hkM : kMinus < 0)
    (hdisp : IsStarMixedNegCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus κ) :
    let ψ := starMixedNegCoupledMode N NdPos NnPos NdNeg kMinus κ
    ψ ≠ 0 ∧ ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ = (-(κ ^ 2)) • ψ := by
  rcases hdisp with ⟨hκ, hsin, hcos, hdisp_eq⟩
  refine coupled_two_phase_mem_domain_and_eig (by omega)
    (isStarMixedNegDir NdPos NnPos NdNeg) (isStarMixedNegNeu NdPos NnPos NdNeg)
    (isStarMixedPosDir NdPos) (isStarMixedPosNeu NdPos NnPos)
    (fun j ↦ by rcases starMixed_four_part hN j with h | h | h | h <;> tauto) hκ _
    (fun j ↦ ⟨(four_branch_H2_eq NdPos NnPos NdNeg _ _ _ _ j).2.2.1,
      (four_branch_H2_eq NdPos NnPos NdNeg _ _ _ _ j).2.2.2,
      (four_branch_H2_eq NdPos NnPos NdNeg _ _ _ _ j).1,
      (four_branch_H2_eq NdPos NnPos NdNeg _ _ _ _ j).2.1⟩)
    (fun j g ↦ hsin (by rw [isStarMixedNegDir_iff] at g; omega))
    (fun j g ↦ hcos (by rw [isStarMixedNegNeu_iff] at g; have := j.isLt; omega))
    (fun j ↦ ⟨(starMixed_group_hk NdNeg kMinus j).2, (starMixed_group_hk NdNeg kMinus j).1⟩)
    (fun j ↦ ⟨fun g ↦ (starMixed_group_hd j).1 g.symm, fun g ↦ (starMixed_group_hd j).2 g.symm⟩)
    (by rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hkM.le)]; field_simp [hkM.ne])
    (by rw [one_mul]) ?_
  rw [card_filter_negDir hN, card_filter_negNeu hN, card_filter_posDir hN, card_filter_posNeu hN,
    neg_kirch_eq hkM, hdisp_eq, mul_zero]

/-! ### 2. Complete eigenmode family, orthonormality, and Hilbert basis -/

/-- Index type for the complete unit-equilateral mixed-boundary eigenbasis (`G₁..G₄`
antisymmetric families together with the positive, zero, and negative coupled branches). -/
abbrev StarMixedEqIdx (N NdPos NnPos NdNeg NnNeg : ℕ) (kMinus : ℝ) : Type :=
  (ℕ × Fin ((Finset.univ.filter (isStarMixedPosDir NdPos (N := N))).card - 1)) ⊕
  (ℕ × Fin ((Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))).card - 1)) ⊕
  (ℕ × Fin ((Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))).card - 1)) ⊕
  (ℕ × Fin ((Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))).card - 1)) ⊕
  {ω : ℝ // IsStarMixedPosCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω} ⊕
  {_u : Unit // (NdPos : ℝ) + kMinus * (NdNeg : ℝ) = 0} ⊕
  {κ : ℝ // IsStarMixedNegCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus κ}

/-- Complete orthonormal eigenmode family of `starMixedEqStdOp`. -/
def starMixedEqModeFamily (N NdPos NnPos NdNeg NnNeg : ℕ) (kMinus : ℝ) :
    StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus → StarL2 (fun _ : Fin N ↦ (1 : ℝ))
  | Sum.inl (n, r) => starMixedAsymPosDirMode N NdPos n r
  | Sum.inr (Sum.inl (n, r)) => starMixedAsymPosNeuMode N NdPos NnPos n r
  | Sum.inr (Sum.inr (Sum.inl (n, r))) => starMixedAsymNegDirMode N NdPos NnPos NdNeg n r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, r)))) =>
      starMixedAsymNegNeuMode N NdPos NnPos NdNeg n r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨ω, _⟩)))) =>
      let v := starMixedPosCoupledMode N NdPos NnPos NdNeg kMinus ω; ‖v‖⁻¹ • v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) =>
      let v := starMixedZeroCoupledMode N NdPos NnPos NdNeg; ‖v‖⁻¹ • v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨κ, _⟩))))) =>
      let v := starMixedNegCoupledMode N NdPos NnPos NdNeg kMinus κ; ‖v‖⁻¹ • v

/-- Eigenvalue corresponding to each index in `StarMixedEqIdx`. -/
def starMixedEqModeEig (N NdPos NnPos NdNeg NnNeg : ℕ) (kMinus : ℝ) :
    StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus → ℝ
  | Sum.inl (n, _) => (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
  | Sum.inr (Sum.inl (n, _)) => (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2
  | Sum.inr (Sum.inr (Sum.inl (n, _))) => kMinus * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, _)))) =>
      kMinus * (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨ω, _⟩)))) => ω ^ 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨κ, _⟩))))) => -(κ ^ 2)

private lemma normalized_mixed_eigenvector {N NdPos NnPos NdNeg : ℕ} {kMinus lam : ℝ}
    {v : StarL2 (fun _ : Fin N ↦ 1)}
    (hv : v ≠ 0 ∧ ∃ hm : v ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨v, hm⟩ = lam • v) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ∃ hm : ‖v‖⁻¹ • v ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨‖v‖⁻¹ • v, hm⟩ = lam • (‖v‖⁻¹ • v) :=
  let ⟨hv_ne, hm, hAv⟩ := hv
  ⟨norm_smul_inv_norm hv_ne, (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain.smul_mem ‖v‖⁻¹ hm,
    by change starMixedEqStdOp N NdPos NnPos NdNeg kMinus (‖v‖⁻¹ • ⟨v, hm⟩) = lam • (‖v‖⁻¹ • v)
       rw [LinearPMap.map_smul, hAv, smul_comm]⟩

private lemma norm_starTensorMode_basis {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {ι : Type*}
    (b : HilbertBasis ι ℝ (EdgeL2 1)) (r : Fin ((Finset.univ.filter P).card - 1)) (n : ι) :
    ‖starTensorMode (starGroupZeroSumBasis P r).1 (b n)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_starTensorMode, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,
    show ‖((starGroupZeroSumBasis P r).1 : EuclideanSpace ℝ (Fin N))‖ =
      ‖starGroupZeroSumBasis P r‖ from rfl,
    (starGroupZeroSumBasis P).orthonormal.1 r, b.orthonormal.1 n, one_pow, mul_one, Real.sqrt_one]

/-- Every member of `starMixedEqModeFamily` has unit norm and satisfies the domain and eigenvalue
equation for `starMixedEqStdOp`. -/
theorem starMixedEqModeFamily_mem_domain_and_eig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) (i : StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus) :
    ‖starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus i‖ = 1 ∧
      ∃ hm : starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus i ∈
          (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
        starMixedEqStdOp N NdPos NnPos NdNeg kMinus
            ⟨starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus i, hm⟩ =
          starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus i •
            starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus i := by
  rcases i with ⟨n, r⟩ | ⟨n, r⟩ | ⟨n, r⟩ | ⟨n, r⟩ | ⟨ω, hω⟩ | ⟨⟨⟩, hz⟩ | ⟨κ, hκ⟩
  exacts [⟨norm_starTensorMode_basis _ (intervalSineHilbertBasis zero_lt_one) r n,
      starMixedAsymPosDirMode_eigenvector kMinus n r⟩,
    ⟨norm_starTensorMode_basis _ (intervalHalfCosineHilbertBasis zero_lt_one) r n,
      starMixedAsymPosNeuMode_eigenvector kMinus n r⟩,
    ⟨norm_starTensorMode_basis _ (intervalSineHilbertBasis zero_lt_one) r n,
      starMixedAsymNegDirMode_eigenvector kMinus n r⟩,
    ⟨norm_starTensorMode_basis _ (intervalHalfCosineHilbertBasis zero_lt_one) r n,
      starMixedAsymNegNeuMode_eigenvector kMinus n r⟩,
    normalized_mixed_eigenvector (starMixedPosCoupledMode_mem_domain_and_eig hN hDir hkM hω),
    normalized_mixed_eigenvector (starMixedZeroCoupledMode_mem_domain_and_eig hN hDir hz),
    normalized_mixed_eigenvector (starMixedNegCoupledMode_mem_domain_and_eig hN hDir hkM hκ)]

private lemma inner_eq_zero_of_eig_ne_mixed {N NdPos NnPos NdNeg : ℕ} {kMinus : ℝ}
    {ψ φ : StarL2 (fun _ : Fin N ↦ 1)} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≠ lam₂)
    (h1 : ∃ hm : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hm⟩ = lam₁ • ψ)
    (h2 : ∃ hm : φ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨φ, hm⟩ = lam₂ • φ) : ⟪ψ, φ⟫_ℝ = 0 := by
  obtain ⟨hm1, hA1⟩ := h1; obtain ⟨hm2, hA2⟩ := h2
  have hsym := isFormalAdjoint_starMixedStdOperator (fun _ : Fin N ↦ 1) (fun _ ↦ zero_lt_one)
    (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)
    ⟨ψ, hm1⟩ ⟨φ, hm2⟩
  rw [hA1, hA2, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
  exact by_contra fun hne ↦ hlam (mul_right_cancel₀ hne hsym)

private lemma inner_zeroSumTensor_eq_zero {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    {ι : Type*} (b : HilbertBasis ι ℝ (EdgeL2 1))
    {n₁ n₂ : ι} {r₁ r₂ : Fin ((Finset.univ.filter P).card - 1)} (hne : (n₁, r₁) ≠ (n₂, r₂)) :
    ⟪starTensorMode (starGroupZeroSumBasis P r₁).1 (b n₁),
      starTensorMode (starGroupZeroSumBasis P r₂).1 (b n₂)⟫_ℝ = 0 := by
  rw [inner_starTensorMode]; by_cases hn : n₁ = n₂
  · change ⟪starGroupZeroSumBasis P r₁, starGroupZeroSumBasis P r₂⟫_ℝ * _ = 0
    rw [(starGroupZeroSumBasis P).orthonormal.2 fun h ↦ hne (Prod.ext hn h), zero_mul]
  · rw [b.orthonormal.2 hn, mul_zero]

private lemma sin_eig_ne_halfCos_eig (n m : ℕ) :
    (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 ≠ (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 := fun h ↦ by
  have heq := (sq_eq_sq₀ (mul_pos (by positivity) Real.pi_pos).le
    (div_pos (mul_pos (by positivity) Real.pi_pos) zero_lt_two).le).mp h
  have h' := congrArg (· * 2 / Real.pi) heq; field_simp [Real.pi_ne_zero] at h'
  have hmul : 2 * (n + 1) = 2 * m + 1 :=
    Nat.cast_injective (R := ℝ) (by push_cast at h' ⊢; linarith)
  omega

private lemma asym_sin_sq_ne {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (r : Fin ((Finset.univ.filter P).card - 1)) {α : ℝ} (hα : 0 < α)
    (hsin : (∃ j, P j) → Real.sin α ≠ 0) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 ≠ α ^ 2 := fun h ↦
  let ⟨j, hj⟩ := Finset.card_pos.mp (by have := r.isLt; omega : 0 < (Finset.univ.filter P).card)
  hsin ⟨j, (Finset.mem_filter.mp hj).2⟩
    (by rw [(sq_eq_sq₀ hα.le (by positivity)).mp h.symm, Real.sin_nat_mul_pi])

private lemma asym_cos_sq_ne {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (r : Fin ((Finset.univ.filter P).card - 1)) {α : ℝ} (hα : 0 < α)
    (hcos : (∃ j, P j) → Real.cos α ≠ 0) (n : ℕ) :
    (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 ≠ α ^ 2 := fun h ↦
  let ⟨j, hj⟩ := Finset.card_pos.mp (by have := r.isLt; omega : 0 < (Finset.univ.filter P).card)
  hcos ⟨j, (Finset.mem_filter.mp hj).2⟩ (by
    rw [(sq_eq_sq₀ hα.le (by positivity)).mp h.symm]
    exact Real.cos_eq_zero_iff.mpr ⟨n, by push_cast; ring⟩)

private def modeRank {N NdPos NnPos NdNeg NnNeg : ℕ} {kMinus : ℝ} :
    StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus → ℕ
  | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 3
  | Sum.inr (Sum.inr (Sum.inl _)) => 4
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 5 | _ => 6

/-- Orthonormality of `starMixedEqModeFamily` in `StarL2 (fun _ : Fin N ↦ 1)`. -/
theorem orthonormal_starMixedEqModeFamily {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    Orthonormal ℝ (starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus) := by
  refine ⟨fun i ↦ (starMixedEqModeFamily_mem_domain_and_eig hN hDir hkM i).1, fun {i j} hij ↦ ?_⟩
  have e_ne : ∀ {x y : StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus},
      starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus x ≠
        starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus y →
      ⟪starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus x,
        starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus y⟫_ℝ = 0 := fun h ↦
    inner_eq_zero_of_eig_ne_mixed h (starMixedEqModeFamily_mem_domain_and_eig hN hDir hkM _).2
      (starMixedEqModeFamily_mem_domain_and_eig hN hDir hkM _).2
  wlog hle : modeRank i ≤ modeRank j generalizing i j
  · dsimp only; rw [real_inner_comm]; exact this hij.symm (le_of_not_ge hle)
  have eig_ord : ∀ x : StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus,
      (modeRank x < 3 → 0 < starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus x) ∧
      (modeRank x = 3 → starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus x = 0) ∧
      (3 < modeRank x → starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus x < 0) := fun x ↦ by
    have := Real.pi_pos
    rcases x with ⟨n, _⟩ | ⟨n, _⟩ | ⟨n, _⟩ | ⟨n, _⟩ | ⟨ω, hω⟩ | _ | ⟨κ, hκ⟩ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      dsimp [modeRank, starMixedEqModeEig] at h ⊢ <;>
      first | omega | positivity | exact sq_pos_of_pos hω.1 |
        exact mul_neg_of_neg_of_pos hkM (by positivity) | exact neg_lt_zero.mpr (sq_pos_of_pos hκ.1)
  by_cases hsame : (modeRank i < 3 ∧ modeRank j < 3) ∨
      (modeRank i = 3 ∧ modeRank j = 3) ∨ (3 < modeRank i ∧ 3 < modeRank j)
  · have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
    have neg_sq : ∀ {X κ : ℝ}, kMinus * X ^ 2 = -(κ ^ 2) → X ^ 2 = (κ / Real.sqrt (-kMinus)) ^ 2 :=
      fun {X κ} h ↦ by rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hkM.le)]
                       field_simp [hkM.ne]; linarith
    rcases i with ⟨n₁, r₁⟩ | ⟨n₁, r₁⟩ | ⟨n₁, r₁⟩ | ⟨n₁, r₁⟩ | ⟨ω₁, hω₁⟩ | ⟨⟨⟩, _⟩ | ⟨κ₁, hκ₁⟩ <;>
      rcases j with ⟨n₂, r₂⟩ | ⟨n₂, r₂⟩ | ⟨n₂, r₂⟩ | ⟨n₂, r₂⟩ | ⟨ω₂, hω₂⟩ | ⟨⟨⟩, _⟩ | ⟨κ₂, hκ₂⟩ <;>
      dsimp [modeRank] at hle hsame <;> try omega
    exacts [inner_zeroSumTensor_eq_zero _ _ (fun h ↦ hij (congrArg Sum.inl h)),
      e_ne (sin_eig_ne_halfCos_eig n₁ n₂),
      e_ne (asym_sin_sq_ne _ r₁ hω₂.1
        (fun ⟨_, h⟩ ↦ hω₂.2.1 (by rw [isStarMixedPosDir_iff] at h; omega)) n₁),
      inner_zeroSumTensor_eq_zero _ _ (fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inl) h)),
      e_ne (asym_cos_sq_ne _ r₁ hω₂.1
        (fun ⟨_, h⟩ ↦ hω₂.2.2.1 (by rw [isStarMixedPosNeu_iff] at h; omega)) n₁),
      inner_zeroSumTensor_eq_zero _ _ (fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) h)),
      e_ne fun h ↦ sin_eig_ne_halfCos_eig n₁ n₂ (mul_left_cancel₀ hkM.ne h),
      e_ne fun h ↦ asym_sin_sq_ne _ r₁ (div_pos hκ₂.1 hs)
        (fun ⟨_, g⟩ ↦ hκ₂.2.1 (by rw [isStarMixedNegDir_iff] at g; omega)) n₁ (neg_sq h),
      inner_zeroSumTensor_eq_zero _ _
        (fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) h)),
      e_ne fun h ↦ asym_cos_sq_ne _ r₁ (div_pos hκ₂.1 hs)
        (fun ⟨j₀, g⟩ ↦ hκ₂.2.2.1 (by rw [isStarMixedNegNeu_iff] at g; have := j₀.isLt; omega)) n₁
        (neg_sq h),
      e_ne fun h ↦ hij (by have := (sq_eq_sq₀ hω₁.1.le hω₂.1.le).mp h; subst this; rfl),
      absurd rfl hij,
      e_ne fun h ↦ hij (by
        have := (sq_eq_sq₀ hκ₁.1.le hκ₂.1.le).mp (neg_inj.mp h); subst this; rfl)]
  · refine e_ne fun heq ↦ hsame ?_
    have ei := eig_ord i; have ej := eig_ord j
    rcases lt_trichotomy (modeRank i) 3 with hi | hi | hi <;>
      rcases lt_trichotomy (modeRank j) 3 with hj | hj | hj <;>
      first | exact Or.inl ⟨hi, hj⟩ | exact Or.inr (Or.inl ⟨hi, hj⟩) |
        exact Or.inr (Or.inr ⟨hi, hj⟩) | omega |
        linarith [ei.1 hi, ej.2.1 hj] | linarith [ei.1 hi, ej.2.2 hj] |
        linarith [ei.2.1 hi, ej.2.2 hj]

private lemma piLp_sum_apply' {ι κ : Type*} {E : κ → Type*}
    [∀ k, SeminormedAddCommGroup (E k)] (s : Finset ι) (g : ι → PiLp 2 E) (j : κ) :
    (∑ r ∈ s, g r) j = ∑ r ∈ s, g r j := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma zeroSum_basis_mem_span {N NdPos NnPos : ℕ} {kMinus : ℝ} (P : Fin N → Prop)
    [DecidablePred P] (kP cD : ℝ) (hkP : ∀ j, P j → starMixedConductivity NdPos NnPos kMinus j = kP)
    (hkP_ne : kP ≠ 0) (hcD_ne : cD ≠ 0) (eb : HilbertBasis ℕ ℝ (EdgeL2 1)) (n : ℕ) (f : EdgeH2 1)
    (hf_eq : edgeValueL2 1 (edgeH2ToH1 1 (Real.sqrt 2 • f)) = eb n)
    (hdL : edgeH2DerivTraceL zero_lt_one f = cD) (U : StarH2Hat (fun _ : Fin N ↦ 1))
    {ψ : StarL2 (fun _ : Fin N ↦ 1)} (hU_L2 : starMixedH2HatToL2 (fun _ : Fin N ↦ 1) U = ψ)
    (hK : ∑ j : Fin N,
      starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL zero_lt_one (U j) = 0)
    (coeff : Fin N → ℝ) (hU_f : ∀ j, P j → U j = coeff j • f) (hU_zero : ∀ j, ¬P j → U j = 0) :
    ψ ∈ Submodule.span ℝ (Set.range fun q : ℕ × Fin ((Finset.univ.filter P).card - 1) ↦
      starTensorMode (starGroupZeroSumBasis P q.2).1 (eb q.1)) := by
  have hsum : ∑ j : Fin N, (if P j then coeff j else 0) = 0 := by
    have h1 : ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL zero_lt_one (U j) =
        (kP * cD) * ∑ j : Fin N, if P j then coeff j else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : P j
      · simp only [hj, ↓reduceIte]; rw [hkP j hj, hU_f j hj, map_smul, hdL, smul_eq_mul]; ring
      · simp only [hj, ↓reduceIte, mul_zero]; rw [hU_zero j hj, map_zero, mul_zero]
    exact (mul_eq_zero.mp (h1.symm.trans hK)).resolve_left (mul_ne_zero hkP_ne hcD_ne)
  let v : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun j : Fin N ↦ if P j then coeff j / Real.sqrt 2 else 0)
  have hv : v ∈ starGroupZeroSumSubmodule N P := ⟨fun j hj ↦ by simp [v, hj], by
    rw [show (∑ j : Fin N, v j) = (∑ j : Fin N, if P j then coeff j else 0) / Real.sqrt 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : P j <;> simp [v, hj], hsum, zero_div]⟩
  let b := starGroupZeroSumBasis P
  rw [show ψ = ∑ r : Fin ((Finset.univ.filter P).card - 1),
      ⟪b r, (⟨v, hv⟩ : starGroupZeroSumSubmodule N P)⟫_ℝ • starTensorMode (b r).1 (eb n) by
    refine PiLp.ext fun j ↦ ?_
    have hcoe := congrArg (fun x : starGroupZeroSumSubmodule N P ↦
      (x : EuclideanSpace ℝ (Fin N)) j) (b.sum_repr' ⟨v, hv⟩)
    rw [Submodule.coe_sum, piLp_sum_apply'] at hcoe
    simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul] at hcoe
    have hψj : ψ j = v j • eb n := by
      rw [← hU_L2, starMixedH2HatToL2_apply]; by_cases hj : P j
      · rw [hU_f j hj, map_smul, map_smul, ← hf_eq, map_smul, map_smul, smul_smul]
        simp [v, hj, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 zero_lt_two)]
      · rw [hU_zero j hj, map_zero, map_zero]; simp [v, hj]
    rw [hψj, ← hcoe, Finset.sum_smul, piLp_sum_apply']
    exact Finset.sum_congr rfl fun r _ ↦ by rw [PiLp.smul_apply]; exact (smul_smul _ _ _).symm]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n, r), rfl⟩)

private lemma zeroSum_sin_mem_span {N NdPos NnPos : ℕ} {kMinus : ℝ} (P : Fin N → Prop)
    [DecidablePred P] (kP : ℝ) (hkP : ∀ j, P j → starMixedConductivity NdPos NnPos kMinus j = kP)
    (hkP_ne : kP ≠ 0) (U : StarH2Hat (fun _ : Fin N ↦ 1)) {ψ : StarL2 (fun _ : Fin N ↦ 1)}
    (hU_L2 : starMixedH2HatToL2 (fun _ : Fin N ↦ 1) U = ψ)
    (hK : ∑ j : Fin N,
      starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL zero_lt_one (U j) = 0)
    {ω : ℝ} (hω : 0 < ω) (hsin : Real.sin ω = 0) (coeff : Fin N → ℝ)
    (hU_sin : ∀ j, P j → U j = coeff j • w22Sin zero_lt_one ω) (hU_zero : ∀ j, ¬P j → U j = 0) :
    ψ ∈ Submodule.span ℝ (Set.range fun q : ℕ × Fin ((Finset.univ.filter P).card - 1) ↦
      starTensorMode (starGroupZeroSumBasis P q.2).1
        (intervalSineHilbertBasis zero_lt_one q.1)) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  have : 0 < k := by_contra fun hle ↦ by
    push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hle) Real.pi_pos.le]
  let n : ℕ := (k - 1).toNat
  have hω_eq : ω = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    rw [← hk]; congr 1; exact_mod_cast (by omega : k = (n + 1 : ℤ))
  have hcos : Real.cos ω ≠ 0 := fun hc ↦ by
    have := Real.sin_sq_add_cos_sq ω; rw [hsin, hc] at this; norm_num at this
  exact zeroSum_basis_mem_span P kP (ω * Real.cos ω) hkP hkP_ne (mul_ne_zero hω.ne' hcos)
    (intervalSineHilbertBasis zero_lt_one) n (w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))
    (intervalSineHilbertBasis_unit_eq n) (by rw [edgeH2DerivTraceL_w22Sin, mul_one, ← hω_eq])
    U hU_L2 hK coeff (fun j hj ↦ by rw [hU_sin j hj, hω_eq]) hU_zero

private lemma zeroSum_cos_mem_span {N NdPos NnPos : ℕ} {kMinus : ℝ} (P : Fin N → Prop)
    [DecidablePred P] (kP : ℝ) (hkP : ∀ j, P j → starMixedConductivity NdPos NnPos kMinus j = kP)
    (hkP_ne : kP ≠ 0) (U : StarH2Hat (fun _ : Fin N ↦ 1)) {ψ : StarL2 (fun _ : Fin N ↦ 1)}
    (hU_L2 : starMixedH2HatToL2 (fun _ : Fin N ↦ 1) U = ψ)
    (hK : ∑ j : Fin N,
      starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL zero_lt_one (U j) = 0)
    {ω : ℝ} (hω : 0 < ω) (hcos : Real.cos ω = 0) (coeff : Fin N → ℝ)
    (hU_cos : ∀ j, P j → U j = coeff j • w22CosSub zero_lt_one ω 0)
    (hU_zero : ∀ j, ¬P j → U j = 0) :
    ψ ∈ Submodule.span ℝ (Set.range fun q : ℕ × Fin ((Finset.univ.filter P).card - 1) ↦
      starTensorMode (starGroupZeroSumBasis P q.2).1
        (intervalHalfCosineHilbertBasis zero_lt_one q.1)) := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos
  have : 0 ≤ k := by_contra fun hlt ↦ by
    push Not at hlt
    have h2k : (2 * (k : ℝ) + 1) ≤ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≤ 0)
    linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2k Real.pi_pos.le)
      zero_lt_two.le]
  let n : ℕ := k.toNat
  have hω_eq : ω = ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 := by
    rw [hk]; congr 2; exact_mod_cast (by omega : 2 * k + 1 = (2 * n + 1 : ℤ))
  have hsin : Real.sin ω ≠ 0 := fun hs ↦ by
    have := Real.sin_sq_add_cos_sq ω; rw [hs, hcos] at this; norm_num at this
  exact zeroSum_basis_mem_span P kP (-(ω * Real.sin ω)) hkP hkP_ne
    (neg_ne_zero.mpr (mul_ne_zero hω.ne' hsin)) (intervalHalfCosineHilbertBasis zero_lt_one) n
    (w22CosSub zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0)
    (intervalHalfCosineHilbertBasis_unit_eq n)
    (by rw [edgeH2DerivTraceL_w22CosSub, sub_zero, mul_one, ← hω_eq]) U hU_L2 hK coeff
    (fun j hj ↦ by rw [hU_cos j hj, hω_eq]) hU_zero

private lemma edge_w22Sinh_eq_of_trace0 {κ c : ℝ} (hκ : 0 < κ) {U : EdgeH2 1}
    (hode : edgeSecondDerivL2 1 U = (κ ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 U))
    (h0 : edgeTrace0 zero_lt_one (edgeH2ToH1 1 U) = 0)
    (hL : edgeTraceL zero_lt_one (edgeH2ToH1 1 U) = c) :
    U = (c / Real.sinh κ) • w22Sinh zero_lt_one κ := by
  have h := eq_smul_w22Sinh_add_smul_w22CoshSub zero_lt_one hκ.ne' hode
  rw [h0, zero_smul, add_zero] at h
  have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) h
  rw [hL, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh, smul_eq_mul, mul_one] at htr
  rwa [show edgeH2DerivTrace0 zero_lt_one U / κ = c / Real.sinh κ by
    rw [htr, mul_div_cancel_right₀ _ (Real.sinh_pos_iff.mpr hκ).ne']] at h

private lemma edge_w22CoshSub_eq_of_derivTrace0 {κ c : ℝ} (hκ : 0 < κ) {U : EdgeH2 1}
    (hode : edgeSecondDerivL2 1 U = (κ ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 U))
    (hd0 : edgeH2DerivTrace0 zero_lt_one U = 0)
    (hL : edgeTraceL zero_lt_one (edgeH2ToH1 1 U) = c) :
    U = (c / Real.cosh κ) • w22CoshSub zero_lt_one κ 0 := by
  have h := eq_smul_w22Sinh_add_smul_w22CoshSub zero_lt_one hκ.ne' hode
  rw [hd0, zero_div, zero_smul, zero_add] at h
  have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) h
  rw [hL, map_smul, map_smul, edgeH2ToH1_w22CoshSub, edgeTraceL_w1pCoshSub, sub_zero, mul_one,
    smul_eq_mul] at htr
  rwa [show edgeTrace0 zero_lt_one (edgeH2ToH1 1 U) = c / Real.cosh κ by
    rw [htr, mul_div_cancel_right₀ _ (Real.cosh_pos κ).ne']] at h

private lemma edge_ode_div_mixed {N NdPos NnPos : ℕ} {kMinus lam : ℝ}
    {U : StarH2Hat (fun _ : Fin N ↦ 1)} {j : Fin N}
    (hode : -(starMixedConductivity NdPos NnPos kMinus j • edgeSecondDerivL2 1 (U j)) =
      lam • edgeValueL2 1 (edgeH2ToH1 1 (U j)))
    {c c0 : ℝ} (hc : starMixedConductivity NdPos NnPos kMinus j = c) (hc_ne : c ≠ 0)
    (hc0 : -(c⁻¹ * lam) = c0) :
    edgeSecondDerivL2 1 (U j) = c0 • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := by
  rw [hc] at hode; have h' := congrArg (fun x : EdgeL2 1 ↦ (-c⁻¹) • x) hode
  simp only [smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc_ne, neg_one_smul, neg_neg] at h'
  rwa [hc0] at h'

private lemma eq_smul_four_branch_H2 {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (U : StarH2Hat (fun _ : Fin N ↦ 1))
    (c a₁ a₂ a₃ a₄ : ℝ) (g₁ g₂ g₃ g₄ : EdgeH2 1)
    (h0 : ∀ j, isStarMixedPosDir NdPos j → U j = (c / a₁) • g₁)
    (h1 : ∀ j, isStarMixedPosNeu NdPos NnPos j → U j = (c / a₂) • g₂)
    (h2 : ∀ j, isStarMixedNegDir NdPos NnPos NdNeg j → U j = (c / a₃) • g₃)
    (h3 : ∀ j, isStarMixedNegNeu NdPos NnPos NdNeg j → U j = (c / a₄) • g₄) :
    U = c • fun j : Fin N ↦
      if isStarMixedPosDir NdPos j then (1 / a₁) • g₁
      else if isStarMixedPosNeu NdPos NnPos j then (1 / a₂) • g₂
      else if isStarMixedNegDir NdPos NnPos NdNeg j then (1 / a₃) • g₃ else (1 / a₄) • g₄ := by
  funext j; rw [Pi.smul_apply]
  rcases starMixed_four_part hN j with ⟨g, _, _, _⟩ | ⟨h0', g, _, _⟩ |
      ⟨h0', h1', g, _⟩ | ⟨h0', h1', h2', g⟩ <;> simp only [*, ↓reduceIte, smul_smul, mul_one_div]

private def unitOpLift {N NdPos NnPos NdNeg : ℕ} {kMinus : ℝ}
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain) : StarH2Hat (fun _ : Fin N ↦ 1) :=
  starMixedOperatorLift (⟨ψ.1, le_of_eq (starMixedStdOperator_domain _ _ _ _) ψ.2⟩ :
    starMixedOperatorDomainSubmodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus))

private lemma unitOpLift_L2 {N NdPos NnPos NdNeg : ℕ} {kMinus : ℝ}
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain) :
    starMixedH2HatToL2 (fun _ : Fin N ↦ 1) (unitOpLift ψ) = ψ.1 :=
  starMixedH2HatToL2_starMixedOperatorLift
    ⟨ψ.1, le_of_eq (starMixedStdOperator_domain _ _ _ _) ψ.2⟩

private lemma eigenvector_lift_data {N NdPos NnPos NdNeg : ℕ} (hN1 : 1 ≤ N) {kMinus lam : ℝ}
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus ψ = lam • (ψ : StarL2 (fun _ : Fin N ↦ 1))) :
    let U := unitOpLift ψ
    (∃ c : ℝ, ∀ j : Fin N, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = c) ∧
    (∀ j : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j →
      edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) = 0) ∧
    (∀ j : Fin N, ¬isStarMixedDirEdge NdPos NnPos NdNeg j →
      edgeH2DerivTrace0 zero_lt_one (U j) = 0) ∧
    (∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
      edgeH2DerivTraceL zero_lt_one (U j)) = 0 ∧
    (∀ j : Fin N, -(starMixedConductivity NdPos NnPos kMinus j • edgeSecondDerivL2 1 (U j)) =
      lam • edgeValueL2 1 (edgeH2ToH1 1 (U j))) := by
  let ψ' : starMixedOperatorDomainSubmodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus) :=
    ⟨ψ.1, le_of_eq (starMixedStdOperator_domain _ _ _ _) ψ.2⟩
  obtain ⟨hL_eq, h0⟩ := mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')
  refine ⟨⟨edgeTraceL zero_lt_one (edgeH2ToH1 1 (unitOpLift ψ ⟨0, hN1⟩)), fun j ↦ by
    simpa [unitOpLift, starMixedH2HatToH1Hat_apply] using hL_eq j ⟨0, hN1⟩⟩,
    fun j hj ↦ by simpa [unitOpLift, starMixedH2HatToH1Hat_apply] using h0 j hj,
    fun j hj ↦ starMixedOperatorLift_neumann0 ψ' hj, starMixedOperatorLift_kirchhoff ψ', fun j ↦ ?_⟩
  have hj := congrArg (fun x : StarL2 (fun _ : Fin N ↦ 1) ↦ x j) hA
  have hj_l2 := congrArg (fun x : StarL2 (fun _ : Fin N ↦ 1) ↦ x j) (unitOpLift_L2 ψ)
  rwa [starMixedStdOperator_apply_coe_eq, PiLp.smul_apply, ← hj_l2, starMixedH2HatToL2_apply] at hj

private lemma coupled_two_phase_dichotomy {N NdPos NnPos NdNeg : ℕ} (hN1 : 1 ≤ N)
    {kMinus lam : ℝ} (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁]
    [DecidablePred P₂] [DecidablePred P₃]
    (hp : ∀ j : Fin N, (P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨
      (¬P₀ j ∧ ¬P₁ j ∧ P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ P₃ j))
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hψ : (ψ : StarL2 (fun _ : Fin N ↦ 1)) ≠ 0)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus ψ = lam • (ψ : StarL2 (fun _ : Fin N ↦ 1)))
    (kP kQ θ ϕ : ℝ) (hθ : 0 < θ) (hϕ : 0 < ϕ) (hkP_ne : kP ≠ 0) (hkQ_ne : kQ ≠ 0)
    (hlamP : kP * θ ^ 2 = lam) (hlamQ : -(kQ * ϕ ^ 2) = lam)
    (hk : ∀ j, (P₀ j ∨ P₁ j → starMixedConductivity NdPos NnPos kMinus j = kP) ∧
      (P₂ j ∨ P₃ j → starMixedConductivity NdPos NnPos kMinus j = kQ))
    (hd : ∀ j, (P₀ j ∨ P₂ j → isStarMixedDirEdge NdPos NnPos NdNeg j) ∧
      (P₁ j ∨ P₃ j → ¬isStarMixedDirEdge NdPos NnPos NdNeg j)) :
    (Real.sin θ = 0 ∧ (∃ j, P₀ j) ∧ (ψ : StarL2 (fun _ : Fin N ↦ 1)) ∈ Submodule.span ℝ
      (Set.range fun q : ℕ × Fin ((Finset.univ.filter P₀).card - 1) ↦
        starTensorMode (starGroupZeroSumBasis P₀ q.2).1
          (intervalSineHilbertBasis zero_lt_one q.1))) ∨
    (Real.cos θ = 0 ∧ (∃ j, P₁ j) ∧ (ψ : StarL2 (fun _ : Fin N ↦ 1)) ∈ Submodule.span ℝ
      (Set.range fun q : ℕ × Fin ((Finset.univ.filter P₁).card - 1) ↦
        starTensorMode (starGroupZeroSumBasis P₁ q.2).1
          (intervalHalfCosineHilbertBasis zero_lt_one q.1))) ∨
    (∃ c : ℝ, ((∃ j, P₀ j) → Real.sin θ ≠ 0) ∧ ((∃ j, P₁ j) → Real.cos θ ≠ 0) ∧
      (∀ j, P₀ j → unitOpLift ψ j = (c / Real.sin θ) • w22Sin zero_lt_one θ) ∧
      (∀ j, P₁ j → unitOpLift ψ j = (c / Real.cos θ) • w22CosSub zero_lt_one θ 0) ∧
      (∀ j, P₂ j → unitOpLift ψ j = (c / Real.sinh ϕ) • w22Sinh zero_lt_one ϕ) ∧
      (∀ j, P₃ j → unitOpLift ψ j = (c / Real.cosh ϕ) • w22CoshSub zero_lt_one ϕ 0) ∧
      ((Finset.univ.filter P₀).card : ℝ) * (kP * θ * (Real.cos θ / Real.sin θ)) +
        ((Finset.univ.filter P₁).card : ℝ) * (-(kP * θ * (Real.sin θ / Real.cos θ))) +
        ((Finset.univ.filter P₂).card : ℝ) * (kQ * ϕ * (Real.cosh ϕ / Real.sinh ϕ)) +
        ((Finset.univ.filter P₃).card : ℝ) * (kQ * ϕ * (Real.sinh ϕ / Real.cosh ϕ)) = 0) := by
  obtain ⟨⟨c, hLc⟩, h0_dir, h0_neu, hK, hode_raw⟩ := eigenvector_lift_data hN1 ψ hA
  set U := unitOpLift ψ; have hU_L2 := unitOpLift_L2 ψ
  have hode01 : ∀ j, P₀ j ∨ P₁ j → edgeSecondDerivL2 1 (U j) =
      (-(θ ^ 2)) • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := fun j hj ↦
    edge_ode_div_mixed (hode_raw j) ((hk j).1 hj) hkP_ne
      (by rw [← hlamP, inv_mul_cancel_left₀ hkP_ne])
  have hode23 : ∀ j, P₂ j ∨ P₃ j → edgeSecondDerivL2 1 (U j) =
      (ϕ ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := fun j hj ↦
    edge_ode_div_mixed (hode_raw j) ((hk j).2 hj) hkQ_ne
      (by rw [← hlamQ, mul_neg, neg_neg, inv_mul_cancel_left₀ hkQ_ne])
  let β : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 zero_lt_one (U j) / θ
  let γ : Fin N → ℝ := fun j ↦ edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j))
  have hG0 : ∀ j, P₀ j → U j = β j • w22Sin zero_lt_one θ := fun j hj ↦
    eq_smul_w22Sin_of_edgeTrace0_eq_zero zero_lt_one hθ.ne' (hode01 j (.inl hj))
      (h0_dir j ((hd j).1 (.inl hj)))
  have hG1 : ∀ j, P₁ j → U j = γ j • w22CosSub zero_lt_one θ 0 := fun j hj ↦
    eq_smul_w22CosSub_zero_of_edgeH2DerivTrace0_eq_zero zero_lt_one hθ.ne'
      (hode01 j (.inr hj)) (h0_neu j ((hd j).2 (.inl hj)))
  have hG2 : ∀ j, P₂ j → U j = (c / Real.sinh ϕ) • w22Sinh zero_lt_one ϕ := fun j hj ↦
    edge_w22Sinh_eq_of_trace0 hϕ (hode23 j (.inl hj)) (h0_dir j ((hd j).1 (.inr hj))) (hLc j)
  have hG3 : ∀ j, P₃ j → U j = (c / Real.cosh ϕ) • w22CoshSub zero_lt_one ϕ 0 := fun j hj ↦
    edge_w22CoshSub_eq_of_derivTrace0 hϕ (hode23 j (.inr hj))
      (h0_neu j ((hd j).2 (.inr hj))) (hLc j)
  have hc0' : ∀ j, P₀ j → c = β j * Real.sin θ := fun j hj ↦ by
    have ht := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) (hG0 j hj)
    rwa [hLc j, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
      smul_eq_mul, mul_one] at ht
  have hc1' : ∀ j, P₁ j → c = γ j * Real.cos θ := fun j hj ↦ by
    have ht := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) (hG1 j hj)
    rwa [hLc j, map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub, sub_zero,
      mul_one, smul_eq_mul] at ht
  by_cases hc0 : c = 0
  · subst hc0
    have h0_z : Real.sin θ ≠ 0 → ∀ j, P₀ j → U j = 0 := fun hs j g ↦ by
      rw [hG0 j g, (mul_eq_zero.mp (hc0' j g).symm).resolve_right hs, zero_smul]
    have h1_z : Real.cos θ ≠ 0 → ∀ j, P₁ j → U j = 0 := fun hc j g ↦ by
      rw [hG1 j g, (mul_eq_zero.mp (hc1' j g).symm).resolve_right hc, zero_smul]
    have zero_of : ∀ j, (P₀ j → U j = 0) → (P₁ j → U j = 0) → U j = 0 := fun j h0 h1 ↦ by
      rcases hp j with ⟨g, _⟩ | ⟨_, g, _⟩ | ⟨_, _, g, _⟩ | ⟨_, _, _, g⟩
      · exact h0 g
      · exact h1 g
      · rw [hG2 j g, zero_div, zero_smul]
      · rw [hG3 j g, zero_div, zero_smul]
    have hkill : (∀ j, U j = 0) → False := fun hU ↦ hψ (by
      rw [← hU_L2]; change starMixedH2HatToL2 _ U = 0
      rw [show U = 0 from funext hU, starMixedH2HatToL2_zero])
    by_cases hsin0 : Real.sin θ = 0
    · have hc_ne : Real.cos θ ≠ 0 := fun hc ↦ by
        have := Real.sin_sq_add_cos_sq θ; rw [hsin0, hc] at this; norm_num at this
      have hnot0 : ∀ j, ¬P₀ j → U j = 0 := fun j hj ↦ zero_of j (absurd · hj) (h1_z hc_ne j)
      exact Or.inl ⟨hsin0, by_contra fun hn ↦ hkill fun j ↦ hnot0 j (fun g ↦ hn ⟨j, g⟩),
        zeroSum_sin_mem_span P₀ kP (fun j g ↦ (hk j).1 (.inl g)) hkP_ne U hU_L2 hK hθ hsin0 _
          hG0 hnot0⟩
    · by_cases hcos0 : Real.cos θ = 0
      · have hnot1 : ∀ j, ¬P₁ j → U j = 0 := fun j hj ↦ zero_of j (h0_z hsin0 j) (absurd · hj)
        exact Or.inr <| Or.inl ⟨hcos0, by_contra fun hn ↦ hkill fun j ↦ hnot1 j (fun g ↦ hn ⟨j, g⟩),
          zeroSum_cos_mem_span P₁ kP (fun j g ↦ (hk j).1 (.inr g)) hkP_ne U hU_L2 hK hθ hcos0 _
            hG1 hnot1⟩
      · exact False.elim <| hkill fun j ↦ zero_of j (h0_z hsin0 j) (h1_z hcos0 j)
  · have hsin_nz : (∃ j, P₀ j) → Real.sin θ ≠ 0 := fun ⟨j, hj⟩ h0 ↦
      hc0 (by have h := hc0' j hj; rwa [h0, mul_zero] at h)
    have hcos_nz : (∃ j, P₁ j) → Real.cos θ ≠ 0 := fun ⟨j, hj⟩ h0 ↦
      hc0 (by have h := hc1' j hj; rwa [h0, mul_zero] at h)
    have hG0' : ∀ j, P₀ j → U j = (c / Real.sin θ) • w22Sin zero_lt_one θ := fun j hj ↦ by
      rw [hG0 j hj, (eq_div_iff (hsin_nz ⟨j, hj⟩)).mpr (hc0' j hj).symm]
    have hG1' : ∀ j, P₁ j → U j = (c / Real.cos θ) • w22CosSub zero_lt_one θ 0 := fun j hj ↦ by
      rw [hG1 j hj, (eq_div_iff (hcos_nz ⟨j, hj⟩)).mpr (hc1' j hj).symm]
    rw [finset_sum_split_four P₀ P₁ P₂ P₃ hp _ (c * (kP * θ * (Real.cos θ / Real.sin θ)))
      (c * (-(kP * θ * (Real.sin θ / Real.cos θ)))) (c * (kQ * ϕ * (Real.cosh ϕ / Real.sinh ϕ)))
      (c * (kQ * ϕ * (Real.sinh ϕ / Real.cosh ϕ)))
      (fun j hj ↦ by rw [(hk j).1 (.inl hj), hG0' j hj, map_smul, edgeH2DerivTraceL_w22Sin,
        mul_one, smul_eq_mul]; field_simp [hsin_nz ⟨j, hj⟩])
      (fun j hj ↦ by rw [(hk j).1 (.inr hj), hG1' j hj, map_smul, edgeH2DerivTraceL_w22CosSub,
        sub_zero, mul_one, smul_eq_mul]; field_simp [hcos_nz ⟨j, hj⟩])
      (fun j hj ↦ by rw [(hk j).2 (.inl hj), hG2 j hj, map_smul, edgeH2DerivTraceL_w22Sinh,
        mul_one, smul_eq_mul]; field_simp [(Real.sinh_pos_iff.mpr hϕ).ne'])
      (fun j hj ↦ by rw [(hk j).2 (.inr hj), hG3 j hj, map_smul, edgeH2DerivTraceL_w22CoshSub,
        sub_zero, mul_one, smul_eq_mul]; field_simp [(Real.cosh_pos ϕ).ne'])] at hK
    exact Or.inr <| Or.inr ⟨c, hsin_nz, hcos_nz, hG0', hG1', hG2, hG3,
      (mul_eq_zero.mp (by linear_combination hK : c * _ = 0)).resolve_left hc0⟩

private lemma mem_span_of_coupledH2_eq {N NdPos NnPos NdNeg NnNeg : ℕ} {kMinus : ℝ}
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain) (hψ : ψ.1 ≠ 0)
    (H₂ : StarH2Hat (fun _ : Fin N ↦ 1)) {c : ℝ} (hU_eq : unitOpLift ψ = c • H₂)
    (idx : StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus)
    (hidx : starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus idx =
      ‖starMixedH2HatToL2 (fun _ : Fin N ↦ 1) H₂‖⁻¹ • starMixedH2HatToL2 (fun _ : Fin N ↦ 1) H₂) :
    ψ.1 ∈ Submodule.span ℝ
      (Set.range (starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus)) := by
  let v := starMixedH2HatToL2 (fun _ : Fin N ↦ 1) H₂
  have hv_ne : v ≠ 0 := fun hv0 ↦ hψ <| by
    have hv0' := starMixedH2HatToL2_injective _ (hv0.trans (starMixedH2HatToL2_zero _).symm)
    rw [← unitOpLift_L2 ψ, hU_eq, hv0', smul_zero, starMixedH2HatToL2_zero]
  rw [show ψ.1 = (c * ‖v‖) • starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus idx by
    rw [hidx, ← unitOpLift_L2 ψ, hU_eq, starMixedH2HatToL2_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)

private lemma pos_eigenvector_dichotomy {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus ω : ℝ} (hkM : kMinus < 0) (hω : 0 < ω)
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hψ : (ψ : StarL2 (fun _ : Fin N ↦ 1)) ≠ 0)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus ψ = (ω ^ 2) • ψ.1) :
    ψ.1 ∈ Submodule.span ℝ (Set.range (starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus)) ∧
      (IsStarMixedPosCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω →
        ∃ c : ℝ, ψ.1 = c • starMixedPosCoupledMode N NdPos NnPos NdNeg kMinus ω) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  rcases coupled_two_phase_dichotomy (by omega) (isStarMixedPosDir NdPos)
      (isStarMixedPosNeu NdPos NnPos) (isStarMixedNegDir NdPos NnPos NdNeg)
      (isStarMixedNegNeu NdPos NnPos NdNeg) (starMixed_four_part hN) ψ hψ hA 1 kMinus ω
      (ω / Real.sqrt (-kMinus)) hω (div_pos hω hs) one_ne_zero hkM.ne (one_mul _)
      (by rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hkM.le)]; field_simp [hkM.ne])
      (fun j ↦ starMixed_group_hk NdNeg kMinus j) (fun j ↦ starMixed_group_hd j)
    with ⟨hsin0, ⟨_, hj₀⟩, hspan⟩ | ⟨hcos0, ⟨_, hj₀⟩, hspan⟩ |
      ⟨c, hsin_nz, hcos_nz, hG0, hG1, hG2, hG3, hdisp_eq⟩
  · exact ⟨Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨Sum.inl q, rfl⟩) hspan,
      fun hd ↦ False.elim (hd.2.1 (by rw [isStarMixedPosDir_iff] at hj₀; omega) hsin0)⟩
  · exact ⟨Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨Sum.inr (Sum.inl q), rfl⟩) hspan,
      fun hd ↦ False.elim (hd.2.2.1 (by rw [isStarMixedPosNeu_iff] at hj₀; omega) hcos0)⟩
  · rw [card_filter_posDir hN, card_filter_posNeu hN, card_filter_negDir hN,
      card_filter_negNeu hN, one_mul ω, mul_kMinus_div_sqrt hkM] at hdisp_eq
    have hdisp : IsStarMixedPosCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω :=
      ⟨hω, fun _ ↦ hsin_nz ⟨⟨0, by omega⟩, by rw [isStarMixedPosDir_iff]; dsimp; omega⟩,
        fun _ ↦ hcos_nz ⟨⟨NdPos, by omega⟩, by rw [isStarMixedPosNeu_iff]; dsimp; omega⟩,
        (mul_eq_zero.mp (by linear_combination hdisp_eq : ω * _ = 0)).resolve_left hω.ne'⟩
    have hU_eq := eq_smul_four_branch_H2 hN (unitOpLift ψ) c _ _ _ _ _ _ _ _ hG0 hG1 hG2 hG3
    exact ⟨mem_span_of_coupledH2_eq ψ hψ _ hU_eq
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨ω, hdisp⟩))))) rfl,
      fun _ ↦ ⟨c, by rw [← unitOpLift_L2 ψ, hU_eq, starMixedH2HatToL2_smul]; rfl⟩⟩

private lemma neg_eigenvector_dichotomy {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus κ : ℝ} (hkM : kMinus < 0) (hκ : 0 < κ)
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hψ : (ψ : StarL2 (fun _ : Fin N ↦ 1)) ≠ 0)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus ψ = (-(κ ^ 2)) • ψ.1) :
    ψ.1 ∈ Submodule.span ℝ (Set.range (starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus)) ∧
      (IsStarMixedNegCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus κ →
        ∃ c : ℝ, ψ.1 = c • starMixedNegCoupledMode N NdPos NnPos NdNeg kMinus κ) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM); have hα := div_pos hκ hs
  rcases coupled_two_phase_dichotomy (by omega) (isStarMixedNegDir NdPos NnPos NdNeg)
      (isStarMixedNegNeu NdPos NnPos NdNeg) (isStarMixedPosDir NdPos)
      (isStarMixedPosNeu NdPos NnPos)
      (fun j ↦ by rcases starMixed_four_part hN j with h | h | h | h <;> tauto)
      ψ hψ hA kMinus 1 (κ / Real.sqrt (-kMinus)) κ hα hκ hkM.ne one_ne_zero
      (by rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hkM.le)]; field_simp [hkM.ne]) (by rw [one_mul])
      (fun j ↦ ⟨(starMixed_group_hk NdNeg kMinus j).2, (starMixed_group_hk NdNeg kMinus j).1⟩)
      (fun j ↦ ⟨fun g ↦ (starMixed_group_hd j).1 g.symm, fun g ↦ (starMixed_group_hd j).2 g.symm⟩)
    with ⟨hsin0, ⟨_, hj₀⟩, hspan⟩ | ⟨hcos0, ⟨j₀, hj₀⟩, hspan⟩ |
      ⟨c, hsin_nz, hcos_nz, hG0, hG1, hG2, hG3, hdisp_eq⟩
  · exact ⟨Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨Sum.inr (Sum.inr (Sum.inl q)), rfl⟩)
        hspan,
      fun hd ↦ False.elim (hd.2.1 (by rw [isStarMixedNegDir_iff] at hj₀; omega) hsin0)⟩
  · exact ⟨Submodule.span_mono
        (by rintro _ ⟨q, rfl⟩; exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl q))), rfl⟩) hspan,
      fun hd ↦ False.elim
        (hd.2.2.1 (by rw [isStarMixedNegNeu_iff] at hj₀; have := j₀.isLt; omega) hcos0)⟩
  · rw [card_filter_negDir hN, card_filter_negNeu hN, card_filter_posDir hN,
      card_filter_posNeu hN, neg_kirch_eq hkM] at hdisp_eq
    have hdisp : IsStarMixedNegCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus κ :=
      ⟨hκ, fun _ ↦ hsin_nz ⟨⟨NdPos + NnPos, by omega⟩, by rw [isStarMixedNegDir_iff]; dsimp; omega⟩,
        fun _ ↦ hcos_nz ⟨⟨NdPos + NnPos + NdNeg, by omega⟩, by rw [isStarMixedNegNeu_iff]⟩,
        (mul_eq_zero.mp hdisp_eq).resolve_left hα.ne'⟩
    have hU_eq := eq_smul_four_branch_H2 hN (unitOpLift ψ) c _ _ _ _ _ _ _ _ hG2 hG3 hG0 hG1
    exact ⟨mem_span_of_coupledH2_eq ψ hψ _ hU_eq
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨κ, hdisp⟩)))))) rfl,
      fun _ ↦ ⟨c, by rw [← unitOpLift_L2 ψ, hU_eq, starMixedH2HatToL2_smul]; rfl⟩⟩

private lemma zero_eigenvector_classification {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hψ : (ψ : StarL2 (fun _ : Fin N ↦ 1)) ≠ 0)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus ψ = (0 : ℝ) • ψ.1) :
    (NdPos : ℝ) + kMinus * (NdNeg : ℝ) = 0 ∧
      ∃ c : ℝ, c ≠ 0 ∧ ψ.1 = c • starMixedZeroCoupledMode N NdPos NnPos NdNeg := by
  obtain ⟨⟨c, hLc⟩, h0_dir, h0_neu, hK, hode⟩ := eigenvector_lift_data (by omega) ψ hA
  let H₀ : Fin N → EdgeH2 1 := fun j ↦ if isStarMixedDirEdge NdPos NnPos NdNeg j then
    w22Affine zero_lt_one 1 0 else w22Affine zero_lt_one 0 1
  have hU_sec0 : ∀ j : Fin N, edgeSecondDerivL2 1 (unitOpLift ψ j) = 0 := fun j ↦
    (smul_eq_zero.mp (neg_eq_zero.mp ((hode j).trans (zero_smul _ _)))).resolve_left
      (starMixedConductivity_ne_zero hkM.ne j)
  have hU_eq : ∀ j : Fin N, unitOpLift ψ j = c • H₀ j := fun j ↦ by
    have h := eq_w22Affine zero_lt_one (hU_sec0 j); dsimp [H₀]
    by_cases hj : isStarMixedDirEdge NdPos NnPos NdNeg j
    · simp only [hj, ↓reduceIte, h0_dir j hj] at h ⊢
      have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) h
      rw [hLc j, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, mul_one, add_zero] at htr
      rw [h, ← htr, smul_w22Affine, mul_one, mul_zero]
    · simp only [hj, ↓reduceIte, h0_neu j hj] at h ⊢
      have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) h
      rw [hLc j, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, zero_mul, zero_add] at htr
      rw [h, ← htr, smul_w22Affine, mul_zero, mul_one]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hψ <| by
    rw [← unitOpLift_L2 ψ, show unitOpLift ψ = 0 from funext fun j ↦ by
      rw [hU_eq j, hc0, zero_smul]; rfl, starMixedH2HatToL2_zero]
  have hK' : c * ((NdPos : ℝ) + kMinus * NdNeg) = 0 := by
    rw [← starMixedHarmonic_kirchhoff hN kMinus, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hK
    rw [hU_eq j, map_smul, smul_eq_mul]; dsimp [H₀]; ring
  exact ⟨(mul_eq_zero.mp hK').resolve_left hc_ne, c, hc_ne, by
    rw [← unitOpLift_L2 ψ, show unitOpLift ψ = c • starMixedHarmonicH2
      (L := fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (isStarMixedDirEdge NdPos NnPos NdNeg)
      (fun _ ↦ 1) from funext fun j ↦ by
        rw [hU_eq j, Pi.smul_apply]
        change c • H₀ j = c • (if isStarMixedDirEdge NdPos NnPos NdNeg j then
          w22Affine zero_lt_one (1 / 1) 0 else w22Affine zero_lt_one 0 1)
        dsimp [H₀]; rw [div_one],
      starMixedH2HatToL2_smul]; rfl⟩

/-- Every nonzero eigenvector of `starMixedEqStdOp` lies in the linear span of
`starMixedEqModeFamily`. -/
theorem mem_span_starMixedEqModeFamily_of_eigenvector {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hψ : (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) ≠ 0) {lam : ℝ}
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus ψ =
      lam • (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))) :
    (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) ∈
      Submodule.span ℝ (Set.range (starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus)) := by
  rcases lt_trichotomy lam 0 with hlam | rfl | hlam
  · exact (neg_eigenvector_dichotomy hN hDir hkM (Real.sqrt_pos.mpr (neg_pos.mpr hlam)) ψ hψ
      (hA.trans (by rw [Real.sq_sqrt (neg_nonneg.mpr hlam.le), neg_neg]))).1
  · obtain ⟨hzero, c, _, hψ_eq⟩ := zero_eigenvector_classification hN hDir hkM ψ hψ hA
    let v := starMixedZeroCoupledMode N NdPos NnPos NdNeg
    have hv_ne := (starMixedZeroCoupledMode_mem_domain_and_eig hN hDir hzero).1
    rw [show (ψ : StarL2 _) = (c * ‖v‖) • starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), hzero⟩)))))) by
      change (ψ : StarL2 _) = (c * ‖v‖) • (‖v‖⁻¹ • v)
      rw [hψ_eq, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · exact (pos_eigenvector_dichotomy hN hDir hkM (Real.sqrt_pos.mpr hlam) ψ hψ
      (hA.trans (by rw [Real.sq_sqrt hlam.le]))).1

/-- Completeness of `starMixedEqModeFamily`: its orthogonal complement in `StarL2` is `⊥`. -/
theorem orthogonal_span_starMixedEqModeFamily_eq_bot {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    (Submodule.span ℝ (Set.range (starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus)))ᗮ =
      ⊥ := by
  obtain ⟨_, R, hR, hcomp⟩ := exists_isResolventAt_isCompactOperator_starMixedStdOperator
    (fun _ : Fin N ↦ 1) (fun _ ↦ zero_lt_one) (isStarMixedDirEdge NdPos NnPos NdNeg)
    (exists_isStarMixedDirEdge hN hDir) (starMixedConductivity_ne_zero hkM.ne)
  exact orthogonal_span_eigenvectors_eq_bot
    (isFormalAdjoint_starMixedStdOperator (fun _ : Fin N ↦ 1) (fun _ ↦ zero_lt_one)
      (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus))
    hR hcomp _ fun x hx ⟨_, hAx⟩ ↦
      mem_span_starMixedEqModeFamily_of_eigenvector hN hDir hkM x hx hAx

private lemma separableSpace_starL2_unit {N : ℕ} : SeparableSpace (StarL2 (fun _ : Fin N ↦ 1)) :=
  have : SeparableSpace (EdgeL2 1) :=
    have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
    (intervalSineHilbertBasis zero_lt_one).repr.symm.surjective.denseRange.separableSpace
      (intervalSineHilbertBasis zero_lt_one).repr.symm.continuous
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EdgeL2 1)).symm
  e.surjective.denseRange.separableSpace e.continuous

private lemma not_finiteDimensional_starL2_unit {N : ℕ} (hN : 1 ≤ N) :
    ¬FiniteDimensional ℝ (StarL2 (fun _ : Fin N ↦ 1)) := by
  let j₀ : Fin N := ⟨0, hN⟩; let b := intervalSineHilbertBasis zero_lt_one
  refine not_finiteDimensional_of_orthonormal_nat
    (v := fun n ↦ WithLp.toLp 2 (fun j : Fin N ↦ if h : j = j₀ then h ▸ b n else 0))
    (orthonormal_iff_ite.mpr fun m n ↦ ?_)
  rw [inner_starL2_eq_sum, Finset.sum_eq_single j₀]
  · exact orthonormal_iff_ite.mp b.orthonormal m n
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma countable_of_orthonormal_unit {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeparableSpace H] {v : ι → H} (hv : Orthonormal ℝ v) : Countable ι :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i : ι ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hsq : ‖v i - v j‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; ring
      have hlt : ‖v i - v j‖ < 1 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_left (v i) (v j) x, Metric.mem_ball.mp hxi, Metric.mem_ball.mp hxj]
      nlinarith [norm_nonneg (v i - v j)])
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))

private lemma infinite_of_hilbertBasis_unit {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    (b : HilbertBasis ι ℝ (StarL2 (fun _ : Fin N ↦ 1))) : Infinite ι := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  let _ : Fintype ι := Fintype.ofFinite ι
  let φ : StarL2 (fun _ : Fin N ↦ 1) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i ↦ b.repr x i
      map_add' := fun x y ↦ funext fun i ↦ by simp
      map_smul' := fun c x ↦ funext fun i ↦ by simp }
  exact not_finiteDimensional_starL2_unit hN
    (Module.Finite.of_injective φ fun _ _ h ↦ b.repr.injective (lp.ext h))

/-- Enumeration equivalence `StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus ≃ ℕ`. -/
def starMixedEqIdxEquiv {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus ≃ ℕ :=
  have horth := orthonormal_starMixedEqModeFamily hN hDir hkM
  have _ : SeparableSpace (StarL2 (fun _ : Fin N ↦ 1)) := separableSpace_starL2_unit
  have _ : Countable (StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus) :=
    countable_of_orthonormal_unit horth
  have _ : Infinite (StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus) :=
    infinite_of_hilbertBasis_unit (by omega) (HilbertBasis.mkOfOrthogonalEqBot horth
      (orthogonal_span_starMixedEqModeFamily_eq_bot hN hDir hkM))
  let _ : Encodable (StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus) := Encodable.ofCountable _
  let _ : Denumerable (StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus) :=
    Denumerable.ofEncodableOfInfinite _
  Denumerable.eqv (StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus)

/-- Complete `ℕ`-indexed orthonormal eigenbasis of `StarL2 (fun _ : Fin N ↦ 1)` for
`starMixedEqStdOp`. -/
def starMixedEqHilbertBasis {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    HilbertBasis ℕ ℝ (StarL2 (fun _ : Fin N ↦ (1 : ℝ))) :=
  HilbertBasis.mkOfOrthogonalEqBot ((orthonormal_starMixedEqModeFamily hN hDir hkM).comp _
    (starMixedEqIdxEquiv hN hDir hkM).symm.injective) (by
      rw [Set.range_comp, (starMixedEqIdxEquiv hN hDir hkM).symm.surjective.range_eq,
        Set.image_univ]; exact orthogonal_span_starMixedEqModeFamily_eq_bot hN hDir hkM)

/-- Eigenvalue sequence corresponding to `starMixedEqHilbertBasis`. -/
def starMixedEqEig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) : ℕ → ℝ :=
  fun n ↦ starMixedEqModeEig N NdPos NnPos NdNeg NnNeg kMinus
    ((starMixedEqIdxEquiv hN hDir hkM).symm n)

/-- Basis application formula rewriting `starMixedEqHilbertBasis` to `starMixedEqModeFamily`. -/
theorem starMixedEqHilbertBasis_apply {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) (n : ℕ) :
    starMixedEqHilbertBasis hN hDir hkM n =
      starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus
        ((starMixedEqIdxEquiv hN hDir hkM).symm n) := by
  rw [starMixedEqHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

/-- Every basis vector of `starMixedEqHilbertBasis` belongs to `D(A_mix)` and is an eigenvector
with eigenvalue `starMixedEqEig`. -/
theorem starMixedEqHilbertBasis_mem_domain_and_eig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0) (n : ℕ) :
    ∃ hm : starMixedEqHilbertBasis hN hDir hkM n ∈
        (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨starMixedEqHilbertBasis hN hDir hkM n, hm⟩ =
        starMixedEqEig hN hDir hkM n • starMixedEqHilbertBasis hN hDir hkM n := by
  rw [starMixedEqHilbertBasis_apply]
  exact (starMixedEqModeFamily_mem_domain_and_eig hN hDir hkM _).2

/-- Simplicity of positive coupled eigenvalues `ω ^ 2`. -/
theorem starMixedPosCoupled_eigenvalue_simple {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus ω : ℝ} (hkM : kMinus < 0)
    (hdisp : IsStarMixedPosCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω)
    (φ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus φ =
      (ω ^ 2) • (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))) :
    ∃ α : ℝ, (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) =
      α • starMixedPosCoupledMode N NdPos NnPos NdNeg kMinus ω := by
  by_cases hφ : (φ : StarL2 (fun _ : Fin N ↦ 1)) = 0
  · exact ⟨0, by rw [hφ, zero_smul]⟩
  · exact (pos_eigenvector_dichotomy hN hDir hkM hdisp.1 φ hφ hA).2 hdisp

/-- Simplicity of the zero eigenvalue. -/
theorem starMixedZeroCoupled_eigenvalue_simple {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus : ℝ} (hkM : kMinus < 0)
    (φ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus φ = 0) :
    ∃ α : ℝ, (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) =
      α • starMixedZeroCoupledMode N NdPos NnPos NdNeg := by
  by_cases hφ : (φ : StarL2 (fun _ : Fin N ↦ 1)) = 0
  · exact ⟨0, by rw [hφ, zero_smul]⟩
  · obtain ⟨_, c, _, hc⟩ := zero_eigenvector_classification hN hDir hkM φ hφ (by simpa using hA)
    exact ⟨c, hc⟩

/-- Simplicity of negative coupled eigenvalues `-(κ ^ 2)`. -/
theorem starMixedNegCoupled_eigenvalue_simple {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {kMinus κ : ℝ} (hkM : kMinus < 0)
    (hdisp : IsStarMixedNegCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus κ)
    (φ : (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain)
    (hA : starMixedEqStdOp N NdPos NnPos NdNeg kMinus φ =
      (-(κ ^ 2)) • (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))) :
    ∃ α : ℝ, (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) =
      α • starMixedNegCoupledMode N NdPos NnPos NdNeg kMinus κ := by
  by_cases hφ : (φ : StarL2 (fun _ : Fin N ↦ 1)) = 0
  · exact ⟨0, by rw [hφ, zero_smul]⟩
  · exact (neg_eigenvector_dichotomy hN hDir hkM hdisp.1 φ hφ hA).2 hdisp

/-! ### 3. Coupled root existence and Section 6.1 errata counterexamples -/

private lemma cos_add_nat_mul_pi' (x : ℝ) (n : ℕ) :
    Real.cos (x + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos x := by
  rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma sin_add_nat_mul_pi' (x : ℝ) (n : ℕ) :
    Real.sin (x + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  rw [Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma cot_sub_tan_at_one_24th :
    (11 : ℝ) ≤ Real.cos (1 / 24) / Real.sin (1 / 24) - Real.sin (1 / 24) / Real.cos (1 / 24) := by
  have hpi := Real.pi_gt_three
  have hs : 0 < Real.sin (1 / 24) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hs1 : Real.sin (1 / 24) ≤ 1 / 24 := Real.sin_le (by norm_num)
  have hc : 1 / 2 ≤ Real.cos (1 / 24) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  linarith [show (12 : ℝ) ≤ Real.cos (1 / 24) / Real.sin (1 / 24) from (le_div_iff₀ hs).mpr (by
      nlinarith), show Real.sin (1 / 24) / Real.cos (1 / 24) ≤ 1 / 12 from
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)]

private lemma coth_add_tanh_lt_of_gt_three_halves {x : ℝ} (hx : 3 / 2 < x) :
    Real.cosh x / Real.sinh x + Real.sinh x / Real.cosh x < 8 / 3 := by
  have hexp : 4 < Real.exp (2 * x) := by
    linarith [Real.add_one_lt_exp (by linarith : (2 * x : ℝ) ≠ 0)]
  have hcoth : Real.cosh x / Real.sinh x = (Real.exp (2 * x) + 1) / (Real.exp (2 * x) - 1) := by
    rw [Real.cosh_eq, Real.sinh_eq, show Real.exp (2 * x) = Real.exp x * Real.exp x by
      rw [← Real.exp_add]; congr 1; ring, Real.exp_neg]; field_simp [(Real.exp_pos x).ne']
  linarith [show Real.cosh x / Real.sinh x < 5 / 3 by
      rw [hcoth, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith,
    show Real.sinh x / Real.cosh x < 1 by
      rw [div_lt_one (Real.cosh_pos x)]; nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x]]

private lemma exists_mixed_disp_root_in_Ioo (m : ℕ) {c₁ c₂ r : ℝ} (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ 4)
    (hc₂ : 2 ≤ c₂) (hr : 0 < r) (hra : 3 / 2 < r * (1 / 24 + ((m + 1 : ℕ) : ℝ) * Real.pi)) :
    ∃ x ∈ Ioo (((m + 1 : ℕ) : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4),
      Real.sin x ≠ 0 ∧ Real.cos x ≠ 0 ∧
      c₁ * (Real.cosh (r * x) / Real.sinh (r * x) + Real.sinh (r * x) / Real.cosh (r * x)) -
        c₂ * (Real.cos x / Real.sin x - Real.sin x / Real.cos x) = 0 := by
  let a : ℝ := 1 / 24 + ((m + 1 : ℕ) : ℝ) * Real.pi
  let b : ℝ := Real.pi / 4 + ((m + 1 : ℕ) : ℝ) * Real.pi
  have hpi := Real.pi_gt_three; have hab : a < b := by dsimp [a, b]; linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hpow : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have htrig : ∀ x ∈ Icc a b, Real.sin x ≠ 0 ∧ Real.cos x ≠ 0 := fun x hx ↦ by
    let θ := x - ((m + 1 : ℕ) : ℝ) * Real.pi
    have h1 : 0 < θ := by have := hx.1; dsimp [a, θ] at *; linarith
    have h2 : θ < Real.pi / 2 := by have := hx.2; dsimp [b, θ] at *; linarith
    rw [show x = θ + ((m + 1 : ℕ) : ℝ) * Real.pi by simp [θ],
      sin_add_nat_mul_pi', cos_add_nat_mul_pi']
    exact ⟨mul_ne_zero hpow (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)).ne',
      mul_ne_zero hpow (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne'⟩
  have hsinh : ∀ x ∈ Icc a b, Real.sinh (r * x) ≠ 0 := fun x hx ↦
    (Real.sinh_pos_iff.mpr (mul_pos hr (lt_of_lt_of_le ha_pos hx.1))).ne'
  let f : ℝ → ℝ := fun x ↦
    c₁ * (Real.cosh (r * x) / Real.sinh (r * x) + Real.sinh (r * x) / Real.cosh (r * x)) -
      c₂ * (Real.cos x / Real.sin x - Real.sin x / Real.cos x)
  have hrx : ContinuousOn (fun x : ℝ ↦ r * x) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn
  have hf : ContinuousOn f (Icc a b) := (continuousOn_const.mul
    (((Real.continuous_cosh.comp_continuousOn hrx).div
        (Real.continuous_sinh.comp_continuousOn hrx) hsinh).add
      ((Real.continuous_sinh.comp_continuousOn hrx).div
        (Real.continuous_cosh.comp_continuousOn hrx) fun _ _ ↦ (Real.cosh_pos _).ne'))).sub
    (continuousOn_const.mul ((Real.continuous_cos.continuousOn.div
        Real.continuous_sin.continuousOn fun x hx ↦ (htrig x hx).1).sub
      (Real.continuous_sin.continuousOn.div
        Real.continuous_cos.continuousOn fun x hx ↦ (htrig x hx).2)))
  have hfa : f a < 0 := by
    dsimp [f, a]; rw [cos_add_nat_mul_pi', sin_add_nat_mul_pi', mul_div_mul_left _ _ hpow,
      mul_div_mul_left _ _ hpow]
    have h1 := coth_add_tanh_lt_of_gt_three_halves hra; have h2 := cot_sub_tan_at_one_24th
    nlinarith [add_pos (div_pos (Real.cosh_pos (r * a)) (Real.sinh_pos_iff.mpr (mul_pos hr ha_pos)))
      (div_pos (Real.sinh_pos_iff.mpr (mul_pos hr ha_pos)) (Real.cosh_pos (r * a)))]
  have hfb : 0 < f b := by
    have hb : 0 < r * b := mul_pos hr (lt_trans ha_pos hab)
    dsimp [f, b]; rw [cos_add_nat_mul_pi', sin_add_nat_mul_pi', mul_div_mul_left _ _ hpow,
      mul_div_mul_left _ _ hpow, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity), sub_self, mul_zero, sub_zero]
    exact mul_pos hc₁ (add_pos (div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr hb))
      (div_pos (Real.sinh_pos_iff.mpr hb) (Real.cosh_pos _)))
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hab.le hf ⟨hfa, hfb⟩
  exact ⟨x, ⟨lt_trans (by dsimp [a]; linarith) hx.1, by dsimp [b] at hx; linarith [hx.2]⟩,
    (htrig x (Ioo_subset_Icc_self hx)).1, (htrig x (Ioo_subset_Icc_self hx)).2, hfx⟩

private lemma exists_coupled_roots_2222_in_Ioo {kMinus : ℝ} (hk1 : -4 ≤ kMinus) (hk2 : kMinus ≤ -1)
    (m : ℕ) :
    (∃ ω ∈ Ioo (((m + 1 : ℕ) : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4),
      IsStarMixedPosCoupledDispersion 2 2 2 2 kMinus ω) ∧
    (∃ κ ∈ Ioo (Real.sqrt (-kMinus) * (((m + 1 : ℕ) : ℝ) * Real.pi))
        (Real.sqrt (-kMinus) * (((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)),
      IsStarMixedNegCoupledDispersion 2 2 2 2 kMinus κ) := by
  set s := Real.sqrt (-kMinus)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_le : s ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs_ge : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hpi := Real.pi_gt_three; have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  have ha3 : (3 : ℝ) < 1 / 24 + ((m + 1 : ℕ) : ℝ) * Real.pi := by nlinarith
  obtain ⟨ω, hω_m, hω_s, hω_c, hω_e⟩ := exists_mixed_disp_root_in_Ioo m (c₁ := 2 * s) (c₂ := 2)
    (r := 1 / s) (by positivity) (by linarith) le_rfl (by positivity)
    (by rw [one_div_mul_eq_div, lt_div_iff₀ hs_pos]; nlinarith)
  obtain ⟨α, hα_m, hα_s, hα_c, hα_e⟩ := exists_mixed_disp_root_in_Ioo m (c₁ := 2 * s)
    (c₂ := 2 * (-kMinus)) (r := s) (by positivity) (by linarith) (by linarith) hs_pos (by nlinarith)
  refine ⟨⟨ω, hω_m, lt_trans (by positivity) hω_m.1, fun _ ↦ hω_s, fun _ ↦ hω_c, ?_⟩,
    ⟨s * α, ⟨mul_lt_mul_of_pos_left hα_m.1 hs_pos, mul_lt_mul_of_pos_left hα_m.2 hs_pos⟩,
      mul_pos hs_pos (lt_trans (by positivity) hα_m.1), fun _ ↦ by rwa [mul_div_cancel_left₀ _
        hs_pos.ne'], fun _ ↦ by rwa [mul_div_cancel_left₀ _ hs_pos.ne'], ?_⟩⟩
  · rw [show ω / s = 1 / s * ω by ring]; linear_combination -hω_e
  · rw [mul_div_cancel_left₀ _ hs_pos.ne']; linear_combination hα_e

/-- On `(NdPos, NnPos, NdNeg, NnNeg) = (2, 2, 2, 2)` for any `kMinus ∈ [-4, -1]`, there exist
infinitely many positive coupled eigenvalues `ω_m^2` and negative coupled eigenvalues `-κ_m^2`. -/
theorem exists_infinite_pos_and_neg_coupled_2222 {kMinus : ℝ} (hk1 : -4 ≤ kMinus)
    (hk2 : kMinus ≤ -1) : ∃ (ω κ : ℕ → ℝ), ∀ m : ℕ,
      ω m ∈ Ioo (((m + 1 : ℕ) : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) ∧
      IsStarMixedPosCoupledDispersion 2 2 2 2 kMinus (ω m) ∧
      starMixedPosCoupledMode 8 2 2 2 kMinus (ω m) ≠ 0 ∧
      (∃ hm : starMixedPosCoupledMode 8 2 2 2 kMinus (ω m) ∈
          (starMixedEqStdOp 8 2 2 2 kMinus).domain,
        starMixedEqStdOp 8 2 2 2 kMinus ⟨starMixedPosCoupledMode 8 2 2 2 kMinus (ω m), hm⟩ =
          (ω m ^ 2) • starMixedPosCoupledMode 8 2 2 2 kMinus (ω m)) ∧
      κ m ∈ Ioo (Real.sqrt (-kMinus) * (((m + 1 : ℕ) : ℝ) * Real.pi))
        (Real.sqrt (-kMinus) * (((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)) ∧
      IsStarMixedNegCoupledDispersion 2 2 2 2 kMinus (κ m) ∧
      starMixedNegCoupledMode 8 2 2 2 kMinus (κ m) ≠ 0 ∧
      (∃ hm : starMixedNegCoupledMode 8 2 2 2 kMinus (κ m) ∈
          (starMixedEqStdOp 8 2 2 2 kMinus).domain,
        starMixedEqStdOp 8 2 2 2 kMinus ⟨starMixedNegCoupledMode 8 2 2 2 kMinus (κ m), hm⟩ =
          (-(κ m ^ 2)) • starMixedNegCoupledMode 8 2 2 2 kMinus (κ m)) := by
  refine ⟨fun m ↦ (exists_coupled_roots_2222_in_Ioo hk1 hk2 m).1.choose,
    fun m ↦ (exists_coupled_roots_2222_in_Ioo hk1 hk2 m).2.choose, fun m ↦ ?_⟩
  obtain ⟨hω_m, hω_d⟩ := (exists_coupled_roots_2222_in_Ioo hk1 hk2 m).1.choose_spec
  obtain ⟨hκ_m, hκ_d⟩ := (exists_coupled_roots_2222_in_Ioo hk1 hk2 m).2.choose_spec
  have hp := starMixedPosCoupledMode_mem_domain_and_eig (N := 8) (NdPos := 2) (NnPos := 2)
    (NdNeg := 2) (NnNeg := 2) rfl (by omega) (by linarith) hω_d
  have hn := starMixedNegCoupledMode_mem_domain_and_eig (N := 8) (NdPos := 2) (NnPos := 2)
    (NdNeg := 2) (NnNeg := 2) rfl (by omega) (by linarith) hκ_d
  exact ⟨hω_m, hω_d, hp.1, hp.2, hκ_m, hκ_d, hn.1, hn.2⟩

/-- Index type for the mode families listed in Section 6.1 (4 antisymmetric families and
positive coupled roots `\eqref{nini}`, omitting `λ = 0` and `λ < 0` coupled modes). -/
abbrev PaperMixedEqIdx (N NdPos NnPos NdNeg NnNeg : ℕ) (kMinus : ℝ) : Type :=
  (ℕ × Fin ((Finset.univ.filter (isStarMixedPosDir NdPos (N := N))).card - 1)) ⊕
  (ℕ × Fin ((Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))).card - 1)) ⊕
  (ℕ × Fin ((Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))).card - 1)) ⊕
  (ℕ × Fin ((Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))).card - 1)) ⊕
  {ω : ℝ // IsStarMixedPosCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω}

private def paperToFullMixedIdx (N NdPos NnPos NdNeg NnNeg : ℕ) (kMinus : ℝ) :
    PaperMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus →
      StarMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus
  | Sum.inl p => Sum.inl p | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl p)
  | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl p))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))

/-- The Section 6.1 listed mode family (`G₁..G₄` antisymmetric modes + `\eqref{nini}` positive
coupled modes, omitting `λ = 0` and `λ < 0` coupled branches). -/
def paperMixedEqModes (N NdPos NnPos NdNeg NnNeg : ℕ) (kMinus : ℝ) :
    PaperMixedEqIdx N NdPos NnPos NdNeg NnNeg kMinus → StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  fun i ↦ starMixedEqModeFamily N NdPos NnPos NdNeg NnNeg kMinus
    (paperToFullMixedIdx N NdPos NnPos NdNeg NnNeg kMinus i)

private lemma mem_orth_paperMixedEqModes {kMinus : ℝ} (hkM : kMinus < 0)
    (j : StarMixedEqIdx 8 2 2 2 2 kMinus)
    (hdiff : ∀ i, paperToFullMixedIdx 8 2 2 2 2 kMinus i ≠ j) {v : StarL2 _}
    (hv0 : v ≠ 0) (hv : starMixedEqModeFamily 8 2 2 2 2 kMinus j = ‖v‖⁻¹ • v) :
    v ∈ (Submodule.span ℝ (Set.range (paperMixedEqModes 8 2 2 2 2 kMinus)))ᗮ := by
  have horth := orthonormal_starMixedEqModeFamily (N := 8) (NdPos := 2) (NnPos := 2)
    (NdNeg := 2) (NnNeg := 2) rfl (by omega) hkM
  have hnorm : starMixedEqModeFamily 8 2 2 2 2 kMinus j ∈
      (Submodule.span ℝ (Set.range (paperMixedEqModes 8 2 2 2 2 kMinus)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [real_inner_comm]
    exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact horth.2 (hdiff i).symm) :
      _ ≤ LinearMap.ker (innerSL ℝ (starMixedEqModeFamily 8 2 2 2 2 kMinus j)).toLinearMap) hu
  rw [show v = ‖v‖ • starMixedEqModeFamily 8 2 2 2 2 kMinus j by
    rw [hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]]
  exact Submodule.smul_mem _ ‖v‖ hnorm

/-- **Erratum 5 refutation (non-resonant `kMinus = -2`)**: on `(2, 2, 2, 2)` at non-resonant
`kMinus = -2` (`|-2| / 1 ≠ 2 / 2` and `2 + (-2) * 2 = -2 ≠ 0`), the listed Section 6.1 families
fail completeness in `StarL2`: infinitely many negative coupled modes (`λ = -(κ_m ^ 2) < 0`) are
nonzero eigenvectors of `starMixedEqStdOp` orthogonal to `span(paperMixedEqModes)`. -/
theorem not_dense_span_paperMixedEqModes_2222 :
    |(-2 : ℝ)| / 1 ≠ (2 : ℝ) / 2 ∧ (2 : ℝ) + (-2 : ℝ) * 2 ≠ 0 ∧
    let S := Submodule.span ℝ (Set.range (paperMixedEqModes 8 2 2 2 2 (-2)))
    Sᗮ ≠ ⊥ ∧ ∃ κ : ℕ → ℝ, ∀ m : ℕ, 0 < κ m ∧ -(κ m ^ 2) < 0 ∧
      κ m ∈ Ioo (Real.sqrt 2 * (((m + 1 : ℕ) : ℝ) * Real.pi))
        (Real.sqrt 2 * (((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)) ∧
      IsStarMixedNegCoupledDispersion 2 2 2 2 (-2) (κ m) ∧
      starMixedNegCoupledMode 8 2 2 2 (-2) (κ m) ≠ 0 ∧
      (∃ hm : starMixedNegCoupledMode 8 2 2 2 (-2) (κ m) ∈
          (starMixedEqStdOp 8 2 2 2 (-2)).domain,
        starMixedEqStdOp 8 2 2 2 (-2) ⟨starMixedNegCoupledMode 8 2 2 2 (-2) (κ m), hm⟩ =
          (-(κ m ^ 2)) • starMixedNegCoupledMode 8 2 2 2 (-2) (κ m)) ∧
      starMixedNegCoupledMode 8 2 2 2 (-2) (κ m) ∈ Sᗮ := by
  refine ⟨by norm_num, by norm_num, ?_⟩; intro S
  obtain ⟨_, κ, hspec⟩ := exists_infinite_pos_and_neg_coupled_2222 (kMinus := -2)
    (by norm_num) (by norm_num)
  have hmem : ∀ m : ℕ, starMixedNegCoupledMode 8 2 2 2 (-2) (κ m) ∈ Sᗮ := fun m ↦
    mem_orth_paperMixedEqModes (by norm_num)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨κ m, (hspec m).2.2.2.2.2.1⟩))))))
      (fun i ↦ by rcases i with _ | _ | _ | _ | _ <;> simp [paperToFullMixedIdx])
      (hspec m).2.2.2.2.2.2.1 rfl
  refine ⟨fun h0 ↦ (hspec 0).2.2.2.2.2.2.1
      (by have h := hmem 0; rw [h0, Submodule.mem_bot] at h; exact h), κ, fun m ↦ ?_⟩
  obtain ⟨_, _, _, _, hκ_m, hκ_d, hκ_ne, hκ_e⟩ := hspec m
  rw [show (-(-2 : ℝ)) = 2 by norm_num] at hκ_m
  exact ⟨hκ_d.1, neg_lt_zero.mpr (sq_pos_of_pos hκ_d.1), hκ_m, hκ_d, hκ_ne, hκ_e, hmem m⟩

/-- **Erratum 5 resonant corollary (`kMinus = -1`)**: at resonant `kMinus = -1`
(`2 + (-1) * 2 = 0`), `starMixedZeroCoupledMode` (`λ = 0`) lies in `ker(starMixedEqStdOp) ∩ Sᗮ`. -/
theorem not_dense_span_paperMixedEqModes_2222_resonant :
    (2 : ℝ) + (-1 : ℝ) * 2 = 0 ∧
    let S := Submodule.span ℝ (Set.range (paperMixedEqModes 8 2 2 2 2 (-1)))
    Sᗮ ≠ ⊥ ∧ starMixedZeroCoupledMode 8 2 2 2 ≠ 0 ∧
    (∃ hm : starMixedZeroCoupledMode 8 2 2 2 ∈ (starMixedEqStdOp 8 2 2 2 (-1)).domain,
      starMixedEqStdOp 8 2 2 2 (-1) ⟨starMixedZeroCoupledMode 8 2 2 2, hm⟩ = 0) ∧
    starMixedZeroCoupledMode 8 2 2 2 ∈ Sᗮ := by
  refine ⟨by norm_num, ?_⟩; intro S
  obtain ⟨hz_ne, hm0, hA0⟩ := starMixedZeroCoupledMode_mem_domain_and_eig
    (N := 8) (NdPos := 2) (NnPos := 2) (NdNeg := 2) (NnNeg := 2) rfl (by omega)
    (kMinus := -1) (by norm_num)
  have hz_mem : starMixedZeroCoupledMode 8 2 2 2 ∈ Sᗮ := mem_orth_paperMixedEqModes (by norm_num)
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), by norm_num⟩))))))
    (fun i ↦ by rcases i with _ | _ | _ | _ | _ <;> simp [paperToFullMixedIdx]) hz_ne rfl
  exact ⟨fun h0 ↦ hz_ne (by rw [h0, Submodule.mem_bot] at hz_mem; exact hz_mem),
    hz_ne, ⟨hm0, by rwa [zero_smul] at hA0⟩, hz_mem⟩

/-- **Erratum 2 counterexample**: on `(NdPos, NnPos, NdNeg, NnNeg) = (1, 2, 1, 1)` (`N = 5`, all
counts `≥ 1`) at non-resonant `kMinus = -2` (`|-2| / 1 ≠ 1 / 1` and `1 + (-2) * 1 = -1 ≠ 0`),
L1259 `NdPos - 1 = 0`, yet `finrank = NnPos - 1 = 1` with a `((π / 2) ^ 2)`-eigenvector. -/
theorem counterexample_posNeu_multiplicity_L1259 :
    |(-2 : ℝ)| / 1 ≠ (1 : ℝ) / 1 ∧ (1 : ℝ) + (-2 : ℝ) * 1 ≠ 0 ∧ (1 : ℕ) - 1 = 0 ∧
      Module.finrank ℝ (starGroupZeroSumSubmodule 5 (isStarMixedPosNeu 1 2)) = 1 ∧
      (Finset.univ.filter (isStarMixedPosNeu 1 2 (N := 5))).card - 1 = 1 ∧
      ∃ ψ : StarL2 (fun _ : Fin 5 ↦ (1 : ℝ)), ψ ≠ 0 ∧
        ∃ hm : ψ ∈ (starMixedEqStdOp 5 1 2 1 (-2)).domain,
          starMixedEqStdOp 5 1 2 1 (-2) ⟨ψ, hm⟩ = ((Real.pi / 2) ^ 2) • ψ := by
  have hcard : (Finset.univ.filter (isStarMixedPosNeu 1 2 (N := 5))).card = 2 :=
    card_filter_posNeu (N := 5) (NdPos := 1) (NnPos := 2) (NdNeg := 1) (NnNeg := 1) rfl
  let r₀ : Fin ((Finset.univ.filter (isStarMixedPosNeu 1 2 (N := 5))).card - 1) := ⟨0, by omega⟩
  obtain ⟨hm, hA⟩ := starMixedAsymPosNeuMode_eigenvector (N := 5) (NdPos := 1) (NnPos := 2)
    (NdNeg := 1) (-2) 0 r₀
  exact ⟨by norm_num, by norm_num, rfl, by rw [finrank_starGroupZeroSumSubmodule, hcard],
    by rw [hcard], starMixedAsymPosNeuMode 5 1 2 0 r₀, norm_ne_zero_iff.mp (by
      rw [show ‖starMixedAsymPosNeuMode 5 1 2 0 r₀‖ = 1 from
        norm_starTensorMode_basis _ (intervalHalfCosineHilbertBasis zero_lt_one) r₀ 0]
      exact one_ne_zero), hm, by simpa using hA⟩

/-- **Erratum 3 counterexample**: on `(NdPos, NnPos, NdNeg, NnNeg) = (1, 1, 1, 2)` (`N = 5`, all
counts `≥ 1`) at non-resonant `kMinus = -2` (`|-2| / 1 ≠ 1 / 1` and `1 + (-2) * 1 = -1 ≠ 0`),
L1266 `NdNeg - 1 = 0`, yet `finrank = NnNeg - 1 = 1` with a `((-2) * (π / 2) ^ 2)`-eigenvector. -/
theorem counterexample_negNeu_multiplicity_L1266 :
    |(-2 : ℝ)| / 1 ≠ (1 : ℝ) / 1 ∧ (1 : ℝ) + (-2 : ℝ) * 1 ≠ 0 ∧ (1 : ℕ) - 1 = 0 ∧
      Module.finrank ℝ (starGroupZeroSumSubmodule 5 (isStarMixedNegNeu 1 1 1)) = 1 ∧
      (Finset.univ.filter (isStarMixedNegNeu 1 1 1 (N := 5))).card - 1 = 1 ∧
      (-2 : ℝ) * (Real.pi / 2) ^ 2 < 0 ∧
      ∃ ψ : StarL2 (fun _ : Fin 5 ↦ (1 : ℝ)), ψ ≠ 0 ∧
        ∃ hm : ψ ∈ (starMixedEqStdOp 5 1 1 1 (-2)).domain,
          starMixedEqStdOp 5 1 1 1 (-2) ⟨ψ, hm⟩ = ((-2 : ℝ) * (Real.pi / 2) ^ 2) • ψ := by
  have hcard : (Finset.univ.filter (isStarMixedNegNeu 1 1 1 (N := 5))).card = 2 :=
    card_filter_negNeu (N := 5) (NdPos := 1) (NnPos := 1) (NdNeg := 1) (NnNeg := 2) rfl
  let r₀ : Fin ((Finset.univ.filter (isStarMixedNegNeu 1 1 1 (N := 5))).card - 1) := ⟨0, by omega⟩
  obtain ⟨hm, hA⟩ := starMixedAsymNegNeuMode_eigenvector (N := 5) (NdPos := 1) (NnPos := 1)
    (NdNeg := 1) (-2) 0 r₀
  exact ⟨by norm_num, by norm_num, rfl, by rw [finrank_starGroupZeroSumSubmodule, hcard],
    by rw [hcard], mul_neg_of_neg_of_pos (by norm_num) (by positivity),
    starMixedAsymNegNeuMode 5 1 1 1 0 r₀, norm_ne_zero_iff.mp (by
      rw [show ‖starMixedAsymNegNeuMode 5 1 1 1 0 r₀‖ = 1 from
        norm_starTensorMode_basis _ (intervalHalfCosineHilbertBasis zero_lt_one) r₀ 0]
      exact one_ne_zero), hm, by simpa using hA⟩

/-- **Erratum 4 counterexample**: on `(2, 2, 2, 2)` at non-resonant `kMinus = -2`
(`|-2| / 1 ≠ 2 / 2` and `2 + (-2) * 2 = -2 ≠ 0`), for a positive coupled dispersion root `ω`
(`sin ω ≠ 0`), the literal L1282/L1284 formula with `x` inside `sinh((√λ/√|k^-|) x)` and
`cosh((√λ/√|k^-|) x)` evaluates pointwise on `(0, 1)` to the constant `sin ω` on `G₃, G₄`, failing
`U_j(0) = 0` on `G₃`, `-kMinus U_j'' = ω^2 U_j` on `G₃ ∪ G₄`, and membership in `D(A_mix)`. -/
theorem counterexample_literal_sinh_x_denom_L1282 :
    |(-2 : ℝ)| / 1 ≠ (2 : ℝ) / 2 ∧ (2 : ℝ) + (-2 : ℝ) * 2 ≠ 0 ∧
    ∃ ω : ℝ, IsStarMixedPosCoupledDispersion 2 2 2 2 (-2) ω ∧ Real.sin ω ≠ 0 ∧
      let U_lit : StarH2Hat (fun _ : Fin 8 ↦ (1 : ℝ)) := fun j ↦
        if isStarMixedPosDir 2 j then w22Sin zero_lt_one ω
        else if isStarMixedPosNeu 2 2 j then (Real.sin ω / Real.cos ω) • w22CosSub zero_lt_one ω 0
        else w22Affine zero_lt_one 0 (Real.sin ω)
      (∀ x ∈ Ioo (0 : ℝ) 1,
        (Real.sin ω / Real.sinh (ω / Real.sqrt (-(-2 : ℝ)) * x)) *
            Real.sinh (ω / Real.sqrt (-(-2 : ℝ)) * x) = Real.sin ω ∧
        (Real.sin ω / Real.cosh (ω / Real.sqrt (-(-2 : ℝ)) * x)) *
            Real.cosh (ω / Real.sqrt (-(-2 : ℝ)) * x) = Real.sin ω) ∧
      (∀ j : Fin 8, 4 ≤ j.val →
        edgeValueL2 1 (edgeH2ToH1 1 (U_lit j)) =ᵐ[volume.restrict (Ioo 0 1)]
          fun _ ↦ Real.sin ω) ∧
      (∀ j : Fin 8, isStarMixedNegDir 2 2 2 j →
        edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U_lit j)) ≠ 0) ∧
      (∀ j : Fin 8, 4 ≤ j.val →
        -((-2 : ℝ) • edgeSecondDerivL2 1 (U_lit j)) ≠
          (ω ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (U_lit j))) ∧
      starMixedH2HatToL2 (fun _ : Fin 8 ↦ (1 : ℝ)) U_lit ∉
        (starMixedEqStdOp 8 2 2 2 (-2)).domain := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  obtain ⟨ωs, _, hspec⟩ := exists_infinite_pos_and_neg_coupled_2222 (kMinus := -2)
    (by norm_num) (by norm_num)
  obtain ⟨_, hdisp, _⟩ := hspec 0; let ω := ωs 0; have hω := hdisp.1
  have hsin := hdisp.2.1 (by norm_num)
  let U_lit : StarH2Hat (fun _ : Fin 8 ↦ (1 : ℝ)) := fun j ↦
    if isStarMixedPosDir 2 j then w22Sin zero_lt_one ω
    else if isStarMixedPosNeu 2 2 j then (Real.sin ω / Real.cos ω) • w22CosSub zero_lt_one ω 0
    else w22Affine zero_lt_one 0 (Real.sin ω)
  have hge4 : ∀ j : Fin 8, 4 ≤ j.val → U_lit j = w22Affine zero_lt_one 0 (Real.sin ω) := fun j _ ↦
    by simp only [U_lit, isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
      show ¬ j.val < 2 by omega, show ¬ (2 ≤ j.val ∧ j.val < 2 + 2) by omega, ↓reduceIte]
  refine ⟨ω, hdisp, hsin, fun x hx ↦ ⟨div_mul_cancel₀ _ (Real.sinh_pos_iff.mpr
      (mul_pos (div_pos hω (by positivity)) hx.1)).ne',
    div_mul_cancel₀ _ (Real.cosh_pos _).ne'⟩,
    fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj heq ↦ ?_, fun hmem ↦ ?_⟩
  · rw [show edgeValueL2 1 (edgeH2ToH1 1 (U_lit j)) = edgeValueL2 1 (w1pAffine zero_lt_one 0
      (Real.sin ω)) by rw [hge4 j hj, edgeH2ToH1_w22Affine]]
    filter_upwards [edgeValueL2_w1pAffine_ae zero_lt_one 0 (Real.sin ω)] with x hx; simpa using hx
  · change edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U_lit j)) ≠ 0
    rw [hge4 j (by rw [isStarMixedNegDir_iff] at hj; omega), edgeH2ToH1_w22Affine,
      edgeTrace0_w1pAffine]; exact hsin
  · change -((-2 : ℝ) • edgeSecondDerivL2 1 (U_lit j)) =
      (ω ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (U_lit j)) at heq
    rw [hge4 j hj, edgeSecondDerivL2_w22Affine, smul_zero, neg_zero] at heq
    have htr := congrArg (edgeTrace0 zero_lt_one) (ext_edgeValueL2
      (((smul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero 2 hω.ne')).trans (map_zero _).symm))
    rw [edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine, map_zero] at htr; exact hsin htr
  · have h0 := (mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed
      (⟨starMixedH2HatToL2 _ U_lit, le_of_eq (starMixedStdOperator_domain _ _ _ _) hmem⟩ :
        starMixedOperatorDomainSubmodule (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
          (isStarMixedDirEdge 2 2 2) (starMixedConductivity 2 2 (-2))))).2 4
      (isStarMixedDirEdge_iff.mpr (Or.inr ⟨by decide, by decide⟩))
    rw [starMixedH2HatToH1Hat_apply, starMixedOperatorLift_eq_of_eq rfl, hge4 4 (by decide),
      edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine] at h0; exact hsin h0

end Papers.arxiv_2407_06661


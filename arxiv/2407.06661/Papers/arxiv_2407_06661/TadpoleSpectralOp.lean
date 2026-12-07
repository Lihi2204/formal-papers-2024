module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.IntervalModes
public import Papers.arxiv_2407_06661.SpectralOperators
public import Papers.arxiv_2407_06661.TadpoleWellPosed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2407_06661.IntervalLifts
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Spectral Operators and Antisymmetric Modes for Two-Phase Tadpole Networks

This module formalizes Section 7 intro and Section 7.1 (Proposition 7.1
`\label{self_adjoint_A_tadpole}`, Remark L1421, and Proposition 7.3 `\label{base_tad}`) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) under standard Lean axioms.

## Main declarations

* Indefinite weighted quadratic form (`L1378--1382`):
  `Papers.arxiv_2407_06661.tadpoleWeightedInner`,
  `Papers.arxiv_2407_06661.forall_tadpoleWeightedInner_pos_iff`.
* Broken `H²` embeddings, domain `D(A) = D(Ã)`, and unbounded operators `A`, `Ã` (`L1386--1422`):
  `Papers.arxiv_2407_06661.TadpoleH2Hat`,
  `Papers.arxiv_2407_06661.tadpoleH2HatToL2`,
  `Papers.arxiv_2407_06661.tadpoleH2HatToH1Hat`,
  `Papers.arxiv_2407_06661.tadpoleH10ToL2`,
  `Papers.arxiv_2407_06661.tadpoleOperatorDomainSubmodule`,
  `Papers.arxiv_2407_06661.tadpoleOperatorLift`,
  `Papers.arxiv_2407_06661.tadpoleStdOperator`,
  `Papers.arxiv_2407_06661.tadpoleAltOperator`,
  `Papers.arxiv_2407_06661.tadpoleStdOperator_eq_weak_iff`,
  `Papers.arxiv_2407_06661.tadpoleAltOperator_eq_weak_iff`.
* Proposition 7.1 and Remark L1421:
  `Papers.arxiv_2407_06661.isFormalAdjoint_tadpoleStdOperator`,
  `Papers.arxiv_2407_06661.exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator`,
  `Papers.arxiv_2407_06661.isSelfAdjoint_and_hasCompactResolvent_tadpoleStdOperator`,
  `Papers.arxiv_2407_06661.tadpoleStdOperator_ne_zero_of_ne_zero`,
  `Papers.arxiv_2407_06661.exists_inner_tadpoleAltOperator_ne`,
  `Papers.arxiv_2407_06661.not_isFormalAdjoint_tadpoleAltOperator`,
  `Papers.arxiv_2407_06661.not_isSelfAdjoint_tadpoleAltOperator`.
* Section 7.1: loop-reflection commutation, antisymmetric eigenpairs,
  positive and negative symmetric dispersion equations and infinite eigenvalue sequences,
  refutation of positive-only completeness, and repaired Proposition 7.3 (`HilbertBasis ℕ ℝ`).

## Source correspondence

* Section 7 (`\label{spec_tad}`, `\eqref{spec1_tad}`, `\eqref{spec2_tad}`, Proposition 7.1
  `\label{self_adjoint_A_tadpole}`, Remark L1421, Section 7.1, `\eqref{condis_tad1}`,
  Proposition 7.3 `\label{base_tad}`).

## Formalization Notes

* In Section 7 (`arXiv:2407.06661v2`, L1397 and L1417), the continuity condition prints
  `ψ_N(|e_2|)` for `ψ_2(|e_2|)`.
* In Section 7.1 (`arXiv:2407.06661v2`, L1443--1445 and Proposition 7.3 `\label{base_tad}`),
  the symmetric spectral characterization retains only positive eigenvalues `θ_j > 0` solving
  `2 tan(√θ L₁/2) + √|k⁻| coth((√θ/√|k⁻|) L₂) = 0`. For every `L₁ > 0`, `L₂ > 0`, and `k⁻ < 0`,
  `tadpoleStdOperator` also possesses infinitely many negative symmetric eigenvalues `θ = -κ² < 0`
  solving `√|k⁻| cot((κ/√|k⁻|) L₂) = 2 tanh(κ L₁/2)`, each orthogonal to all `λ > 0`
  eigenfunctions, so the positive-only eigenfunctions are incomplete in `L²(𝒯)`. Including the
  negative symmetric branch restores a complete orthonormal eigenbasis of `L²(𝒯)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Indefinite weighted inner product `(ψ, φ)_k` (Section 7.0, L1378--1382) -/

/-- Indefinite weighted quadratic form `(ψ, φ)_k = ⟪ψ₁, φ₁⟫_{L²} + kMinus * ⟪ψ₂, φ₂⟫_{L²}` on
`TadpoleL2 L₁ L₂` (Section 7, L1379--1382). -/
def tadpoleWeightedInner (L₁ L₂ : ℝ) (kMinus : ℝ) (ψ φ : TadpoleL2 L₁ L₂) : ℝ :=
  ⟪ψ.fst, φ.fst⟫_ℝ + kMinus * ⟪ψ.snd, φ.snd⟫_ℝ

theorem tadpoleWeightedInner_def (L₁ L₂ : ℝ) (kMinus : ℝ) (ψ φ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus ψ φ =
      ⟪ψ.fst, φ.fst⟫_ℝ + kMinus * ⟪ψ.snd, φ.snd⟫_ℝ := (rfl)

theorem tadpoleWeightedInner_apply (L₁ L₂ : ℝ) (kMinus : ℝ) (ψ φ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus ψ φ =
      ⟪ψ.fst, φ.fst⟫_ℝ + kMinus * ⟪ψ.snd, φ.snd⟫_ℝ := (rfl)

/-- Symmetry and bilinearity of `tadpoleWeightedInner`. -/
theorem tadpoleWeightedInner_symm (L₁ L₂ kMinus : ℝ) (ψ φ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus ψ φ = tadpoleWeightedInner L₁ L₂ kMinus φ ψ := by
  rw [tadpoleWeightedInner_def, tadpoleWeightedInner_def, real_inner_comm ψ.fst,
    real_inner_comm ψ.snd]

theorem tadpoleWeightedInner_add_left (L₁ L₂ kMinus : ℝ) (ψ₁ ψ₂ φ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus (ψ₁ + ψ₂) φ =
      tadpoleWeightedInner L₁ L₂ kMinus ψ₁ φ + tadpoleWeightedInner L₁ L₂ kMinus ψ₂ φ := by
  simp only [tadpoleWeightedInner_apply, WithLp.add_fst, WithLp.add_snd, inner_add_left]; ring

theorem tadpoleWeightedInner_add_right (L₁ L₂ kMinus : ℝ) (ψ φ₁ φ₂ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus ψ (φ₁ + φ₂) =
      tadpoleWeightedInner L₁ L₂ kMinus ψ φ₁ + tadpoleWeightedInner L₁ L₂ kMinus ψ φ₂ := by
  simp only [tadpoleWeightedInner_apply, WithLp.add_fst, WithLp.add_snd, inner_add_right]; ring

theorem tadpoleWeightedInner_smul_left (L₁ L₂ kMinus c : ℝ) (ψ φ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus (c • ψ) φ = c * tadpoleWeightedInner L₁ L₂ kMinus ψ φ := by
  simp only [tadpoleWeightedInner_apply, WithLp.smul_fst, WithLp.smul_snd, inner_smul_left,
    RCLike.conj_to_real]; ring

theorem tadpoleWeightedInner_smul_right (L₁ L₂ kMinus c : ℝ) (ψ φ : TadpoleL2 L₁ L₂) :
    tadpoleWeightedInner L₁ L₂ kMinus ψ (c • φ) = c * tadpoleWeightedInner L₁ L₂ kMinus ψ φ := by
  simp only [tadpoleWeightedInner_apply, WithLp.smul_fst, WithLp.smul_snd, inner_smul_right]; ring

theorem tadpoleL2_ext {L₁ L₂ : ℝ} {f g : TadpoleL2 L₁ L₂}
    (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g :=
  (WithLp.equiv 2 _).injective (Prod.ext h1 h2)

private theorem measurePreserving_sub_left_Ioo_tad (L : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := L))
  have hpre : (fun x : ℝ ↦ L - x) ⁻¹' Ioo 0 L = Ioo 0 L := by
    ext x; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rwa [hpre] at h

/-- For positive edge lengths `0 < L₁`, `0 < L₂`, the weighted quadratic form `(ψ, ψ)_k` is
strictly positive definite on `TadpoleL2 L₁ L₂` if and only if `0 < kMinus`. -/
theorem forall_tadpoleWeightedInner_pos_iff {L₁ L₂ : ℝ} (_hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) :
    (∀ ψ : TadpoleL2 L₁ L₂, ψ ≠ 0 → 0 < tadpoleWeightedInner L₁ L₂ kMinus ψ ψ) ↔ 0 < kMinus := by
  constructor
  · intro hpos
    let f : EdgeL2 L₂ := edgeValueL2 L₂ TauCeti.W1p.intervalCoord
    have hf : f ≠ 0 := fun h0 ↦ hL₂.ne' (by
      have h1 : (TauCeti.W1p.intervalCoord : EdgeH1 L₂) = 0 :=
        ext_edgeValueL2 (h0.trans (map_zero _).symm)
      simpa [h1] using (edgeTraceL_intervalCoord hL₂).symm)
    let ψ : TadpoleL2 L₁ L₂ := WithLp.toLp 2 (0, f)
    have hψ : ψ ≠ 0 :=
      fun h0 ↦ hf (by simpa [ψ] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) h0)
    have hst := hpos ψ hψ
    simp only [tadpoleWeightedInner_apply, ψ, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left,
      zero_add, real_inner_self_eq_norm_sq] at hst
    exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))).mp hst
  · intro hk ψ hψ
    rw [tadpoleWeightedInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    by_cases h1 : ψ.fst = 0
    · have h2 : ψ.snd ≠ 0 := fun h2 ↦ hψ (tadpoleL2_ext h1 h2)
      nlinarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h2), sq_nonneg ‖ψ.fst‖]
    · linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1), mul_nonneg hk.le (sq_nonneg ‖ψ.snd‖)]

/-! ### 2. Broken `H²` space, domain `D(A) = D(Ã)`, and unbounded operators `A`, `Ã` -/

/-- Broken second-order Sobolev space `H²(0, L₁) × H²(0, L₂)` on a two-edge tadpole graph. -/
abbrev TadpoleH2Hat (L₁ L₂ : ℝ) : Type := EdgeH2 L₁ × EdgeH2 L₂

/-- Canonical embedding `TadpoleH2Hat L₁ L₂ → TadpoleL2 L₁ L₂`. -/
def tadpoleH2HatToL2 (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) : TadpoleL2 L₁ L₂ :=
  WithLp.toLp 2 (edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1), edgeValueL2 L₂ (edgeH2ToH1 L₂ U.2))

@[simp] theorem tadpoleH2HatToL2_fst (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) :
    (tadpoleH2HatToL2 L₁ L₂ U).fst = edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1) := (rfl)

@[simp] theorem tadpoleH2HatToL2_snd (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) :
    (tadpoleH2HatToL2 L₁ L₂ U).snd = edgeValueL2 L₂ (edgeH2ToH1 L₂ U.2) := (rfl)

/-- The canonical embedding `tadpoleH2HatToL2 L₁ L₂` is injective. -/
theorem tadpoleH2HatToL2_injective (L₁ L₂ : ℝ) : Function.Injective (tadpoleH2HatToL2 L₁ L₂) :=
  fun _ _ h ↦ Prod.ext
    (edgeH2ToH1_injective L₁ (ext_edgeValueL2 (congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h)))
    (edgeH2ToH1_injective L₂ (ext_edgeValueL2 (congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) h)))

/-- First-order lift `TadpoleH2Hat L₁ L₂ → TadpoleH1Hat L₁ L₂`. -/
def tadpoleH2HatToH1Hat (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) : TadpoleH1Hat L₁ L₂ :=
  WithLp.toLp 2 (edgeH2ToH1 L₁ U.1, edgeH2ToH1 L₂ U.2)

@[simp] theorem tadpoleH2HatToH1Hat_fst (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) :
    (tadpoleH2HatToH1Hat L₁ L₂ U).fst = edgeH2ToH1 L₁ U.1 := (rfl)

@[simp] theorem tadpoleH2HatToH1Hat_snd (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) :
    (tadpoleH2HatToH1Hat L₁ L₂ U).snd = edgeH2ToH1 L₂ U.2 := (rfl)

@[simp] theorem tadpoleH1HatToL2_tadpoleH2HatToH1Hat (L₁ L₂ : ℝ) (U : TadpoleH2Hat L₁ L₂) :
    tadpoleH1HatToL2 L₁ L₂ (tadpoleH2HatToH1Hat L₁ L₂ U) = tadpoleH2HatToL2 L₁ L₂ U :=
  tadpoleL2_ext (by simp) (by simp)

/-- Continuous linear embedding `TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleL2 L₁ L₂`. -/
def tadpoleH10ToL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleL2 L₁ L₂ :=
  (tadpoleH1HatToL2 L₁ L₂).comp (tadpoleH10Submodule hL₁ hL₂).subtypeL

@[simp] theorem tadpoleH10ToL2_apply {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (u : TadpoleH10 hL₁ hL₂) : tadpoleH10ToL2 hL₁ hL₂ u = tadpoleH1HatToL2 L₁ L₂ u.1 := (rfl)

/-- Rellich--Kondrachov compactness of `TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleL2 L₁ L₂`. -/
theorem isCompactOperator_tadpoleH10ToL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    IsCompactOperator (tadpoleH10ToL2 hL₁ hL₂) :=
  (isCompactOperator_tadpoleH1HatToL2 hL₁ hL₂).comp_clm (tadpoleH10Submodule hL₁ hL₂).subtypeL

/-- Operator domain `D(A) = D(Ã) ⊆ TadpoleL2 L₁ L₂` (L1397--1398, L1417--1418): vectors
represented by `U = (U₁, U₂) : TadpoleH2Hat L₁ L₂` satisfying `U₂(0) = 0`,
`U₁(0) = U₁(L₁) = U₂(L₂)`, and Kirchhoff flux `U₁'(0) - U₁'(L₁) - kMinus * U₂'(L₂) = 0`. -/
def tadpoleOperatorDomainSubmodule {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ) :
    Submodule ℝ (TadpoleL2 L₁ L₂) where
  carrier := {ψ | ∃ U : TadpoleH2Hat L₁ L₂, tadpoleH2HatToL2 L₁ L₂ U = ψ ∧
    tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ ∧
    edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0}
  zero_mem' := ⟨0, tadpoleL2_ext (by simp [tadpoleH2HatToL2_fst]) (by simp [tadpoleH2HatToL2_snd]),
    mem_tadpoleH10Submodule_iff.mpr ⟨by simp, by simp, by simp⟩, by simp⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨U₁, hU₁, hH₁, hK₁⟩ ⟨U₂, hU₂, hH₂, hK₂⟩
    have hH : tadpoleH2HatToH1Hat L₁ L₂ (U₁ + U₂) =
        tadpoleH2HatToH1Hat L₁ L₂ U₁ + tadpoleH2HatToH1Hat L₁ L₂ U₂ :=
      (WithLp.equiv 2 _).injective (Prod.ext (map_add _ _ _) (map_add _ _ _))
    refine ⟨U₁ + U₂, tadpoleL2_ext ?_ ?_,
      hH ▸ (tadpoleH10Submodule hL₁ hL₂).add_mem hH₁ hH₂, ?_⟩
    · simp only [tadpoleH2HatToL2_fst, Prod.fst_add, map_add, WithLp.add_fst]
      exact congrArg₂ (· + ·)
        (by simpa [tadpoleH2HatToL2_fst] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hU₁)
        (by simpa [tadpoleH2HatToL2_fst] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hU₂)
    · simp only [tadpoleH2HatToL2_snd, Prod.snd_add, map_add, WithLp.add_snd]
      exact congrArg₂ (· + ·)
        (by simpa [tadpoleH2HatToL2_snd] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hU₁)
        (by simpa [tadpoleH2HatToL2_snd] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hU₂)
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; linarith
  smul_mem' := by
    rintro c ψ ⟨U, hU, hH, hK⟩
    have hHs : tadpoleH2HatToH1Hat L₁ L₂ (c • U) = c • tadpoleH2HatToH1Hat L₁ L₂ U :=
      (WithLp.equiv 2 _).injective (Prod.ext (map_smul _ _ _) (map_smul _ _ _))
    refine ⟨c • U, tadpoleL2_ext ?_ ?_,
      hHs ▸ (tadpoleH10Submodule hL₁ hL₂).smul_mem c hH, ?_⟩
    · simpa [tadpoleH2HatToL2_fst, map_smul] using
        congrArg (c • ·) (congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hU)
    · simpa [tadpoleH2HatToL2_snd, map_smul] using
        congrArg (c • ·) (congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hU)
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; linear_combination c * hK

theorem tadpoleOperatorDomainSubmodule_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) :
    (tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus : Set (TadpoleL2 L₁ L₂)) =
      {ψ | ∃ U : TadpoleH2Hat L₁ L₂, tadpoleH2HatToL2 L₁ L₂ U = ψ ∧
        tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ ∧
        edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
          kMinus * edgeH2DerivTraceL hL₂ U.2 = 0} := (rfl)

theorem mem_tadpoleOperatorDomainSubmodule_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {ψ : TadpoleL2 L₁ L₂} :
    ψ ∈ tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus ↔
      ∃ U : TadpoleH2Hat L₁ L₂, tadpoleH2HatToL2 L₁ L₂ U = ψ ∧
        tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ ∧
        edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
          kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := Iff.rfl

/-- Constructor putting `tadpoleH2HatToL2 L₁ L₂ U` into `tadpoleOperatorDomainSubmodule`. -/
theorem tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule {L₁ L₂ : ℝ} {hL₁ : 0 < L₁}
    {hL₂ : 0 < L₂} {kMinus : ℝ} {U : TadpoleH2Hat L₁ L₂}
    (hH : tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂)
    (hK : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0) :
    tadpoleH2HatToL2 L₁ L₂ U ∈ tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus := ⟨U, rfl, hH, hK⟩

/-- Extract the unique `TadpoleH2Hat L₁ L₂` lift of `ψ ∈ tadpoleOperatorDomainSubmodule`. -/
def tadpoleOperatorLift {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    (ψ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) : TadpoleH2Hat L₁ L₂ := ψ.2.choose

theorem tadpoleH2HatToL2_tadpoleOperatorLift {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} (ψ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) :
    tadpoleH2HatToL2 L₁ L₂ (tadpoleOperatorLift ψ) = ψ.1 := ψ.2.choose_spec.1

theorem tadpoleOperatorLift_eq_of_eq {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    {ψ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus} {U : TadpoleH2Hat L₁ L₂}
    (hU : tadpoleH2HatToL2 L₁ L₂ U = ψ.1) : tadpoleOperatorLift ψ = U :=
  tadpoleH2HatToL2_injective L₁ L₂ ((tadpoleH2HatToL2_tadpoleOperatorLift ψ).trans hU.symm)

theorem tadpoleOperatorLift_mem_tadpoleH10 {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} (ψ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) :
    tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift ψ) ∈ tadpoleH10Submodule hL₁ hL₂ :=
  ψ.2.choose_spec.2.1

theorem tadpoleOperatorLift_kirchhoff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    (ψ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) :
    edgeH2DerivTrace0 hL₁ (tadpoleOperatorLift ψ).1 -
      edgeH2DerivTraceL hL₁ (tadpoleOperatorLift ψ).1 -
      kMinus * edgeH2DerivTraceL hL₂ (tadpoleOperatorLift ψ).2 = 0 := ψ.2.choose_spec.2.2

private lemma tadpoleOperatorLift_add {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    (ψ₁ ψ₂ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) :
    tadpoleOperatorLift (ψ₁ + ψ₂) = tadpoleOperatorLift ψ₁ + tadpoleOperatorLift ψ₂ := by
  apply tadpoleOperatorLift_eq_of_eq
  refine tadpoleL2_ext ?_ ?_
  · have hf1 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) (tadpoleH2HatToL2_tadpoleOperatorLift ψ₁)
    have hf2 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) (tadpoleH2HatToL2_tadpoleOperatorLift ψ₂)
    simpa [tadpoleH2HatToL2_fst, map_add] using congrArg₂ (· + ·) hf1 hf2
  · have hs1 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) (tadpoleH2HatToL2_tadpoleOperatorLift ψ₁)
    have hs2 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) (tadpoleH2HatToL2_tadpoleOperatorLift ψ₂)
    simpa [tadpoleH2HatToL2_snd, map_add] using congrArg₂ (· + ·) hs1 hs2

private lemma tadpoleOperatorLift_smul {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    (c : ℝ) (ψ : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) :
    tadpoleOperatorLift (c • ψ) = c • tadpoleOperatorLift ψ := by
  apply tadpoleOperatorLift_eq_of_eq
  refine tadpoleL2_ext ?_ ?_
  · simpa [tadpoleH2HatToL2_fst, map_smul] using
      congrArg (c • ·) (congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst)
        (tadpoleH2HatToL2_tadpoleOperatorLift ψ))
  · simpa [tadpoleH2HatToL2_snd, map_smul] using
      congrArg (c • ·) (congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd)
        (tadpoleH2HatToL2_tadpoleOperatorLift ψ))

/-- Standard two-phase tadpole differential operator `A` (`L1395--1398`) acting as
`(ψ₁, ψ₂) ↦ (-ψ₁'', -kMinus • ψ₂'')` on `D(A)`. -/
def tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ) :
    TadpoleL2 L₁ L₂ →ₗ.[ℝ] TadpoleL2 L₁ L₂ where
  domain := tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus
  toFun :=
    { toFun := fun ψ ↦ WithLp.toLp 2
        (-edgeSecondDerivL2 L₁ (tadpoleOperatorLift ψ).1,
         -(kMinus • edgeSecondDerivL2 L₂ (tadpoleOperatorLift ψ).2))
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [tadpoleOperatorLift_add]
        refine tadpoleL2_ext ?_ ?_
        · simp only [WithLp.toLp_fst, WithLp.add_fst, Prod.fst_add, map_add]; abel
        · simp only [WithLp.toLp_snd, WithLp.add_snd, Prod.snd_add, map_add, smul_add]; abel
      map_smul' := fun c ψ ↦ by
        rw [tadpoleOperatorLift_smul]
        refine tadpoleL2_ext ?_ ?_
        · simp [map_smul]
        · simp [map_smul, smul_comm c] }

@[simp]
theorem tadpoleStdOperator_domain {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ) :
    (tadpoleStdOperator hL₁ hL₂ kMinus).domain =
      tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus := (rfl)

theorem mem_domain_tadpoleStdOperator_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {ψ : TadpoleL2 L₁ L₂} :
    ψ ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain ↔
      ∃ U : TadpoleH2Hat L₁ L₂, tadpoleH2HatToL2 L₁ L₂ U = ψ ∧
        tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ ∧
        edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
          kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := Iff.rfl

theorem tadpoleStdOperator_apply {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) :
    tadpoleStdOperator hL₁ hL₂ kMinus ψ =
      WithLp.toLp 2
        (-edgeSecondDerivL2 L₁
          (tadpoleOperatorLift ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩).1,
         -(kMinus • edgeSecondDerivL2 L₂
          (tadpoleOperatorLift ⟨ψ.1,
            le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩).2)) :=
  (rfl)

@[simp]
theorem tadpoleStdOperator_apply_of_lift_fst {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {U : TadpoleH2Hat L₁ L₂}
    (hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain) :
    (tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleH2HatToL2 L₁ L₂ U, hmem⟩).fst =
      -edgeSecondDerivL2 L₁ U.1 := by
  rw [tadpoleStdOperator_apply, WithLp.toLp_fst, tadpoleOperatorLift_eq_of_eq (U := U) rfl]

@[simp]
theorem tadpoleStdOperator_apply_of_lift_snd {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {U : TadpoleH2Hat L₁ L₂}
    (hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain) :
    (tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleH2HatToL2 L₁ L₂ U, hmem⟩).snd =
      -(kMinus • edgeSecondDerivL2 L₂ U.2) := by
  rw [tadpoleStdOperator_apply, WithLp.toLp_snd, tadpoleOperatorLift_eq_of_eq (U := U) rfl]

/-- Alternative two-phase tadpole differential operator `Ã` (`L1415--1418`) acting as
`(ψ₁, ψ₂) ↦ (-ψ₁'', -ψ₂'')` on the same domain `D(Ã) = D(A)`. -/
def tadpoleAltOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ) :
    TadpoleL2 L₁ L₂ →ₗ.[ℝ] TadpoleL2 L₁ L₂ where
  domain := tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus
  toFun :=
    { toFun := fun ψ ↦ WithLp.toLp 2
        (-edgeSecondDerivL2 L₁ (tadpoleOperatorLift ψ).1,
         -edgeSecondDerivL2 L₂ (tadpoleOperatorLift ψ).2)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [tadpoleOperatorLift_add]
        refine tadpoleL2_ext ?_ ?_
        · simp only [WithLp.toLp_fst, WithLp.add_fst, Prod.fst_add, map_add]; abel
        · simp only [WithLp.toLp_snd, WithLp.add_snd, Prod.snd_add, map_add]; abel
      map_smul' := fun c ψ ↦ by
        rw [tadpoleOperatorLift_smul]
        refine tadpoleL2_ext ?_ ?_ <;> simp [map_smul] }

@[simp]
theorem tadpoleAltOperator_domain {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ) :
    (tadpoleAltOperator hL₁ hL₂ kMinus).domain =
      tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus := (rfl)

theorem mem_domain_tadpoleAltOperator_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {ψ : TadpoleL2 L₁ L₂} :
    ψ ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain ↔
      ∃ U : TadpoleH2Hat L₁ L₂, tadpoleH2HatToL2 L₁ L₂ U = ψ ∧
        tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ ∧
        edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
          kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := Iff.rfl

theorem tadpoleAltOperator_apply {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {kMinus : ℝ}
    (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain) :
    tadpoleAltOperator hL₁ hL₂ kMinus ψ =
      WithLp.toLp 2
        (-edgeSecondDerivL2 L₁
          (tadpoleOperatorLift ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩).1,
         -edgeSecondDerivL2 L₂
          (tadpoleOperatorLift ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩).2) :=
  (rfl)

@[simp]
theorem tadpoleAltOperator_apply_of_lift_fst {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {U : TadpoleH2Hat L₁ L₂}
    (hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain) :
    (tadpoleAltOperator hL₁ hL₂ kMinus ⟨tadpoleH2HatToL2 L₁ L₂ U, hmem⟩).fst =
      -edgeSecondDerivL2 L₁ U.1 := by
  rw [tadpoleAltOperator_apply, WithLp.toLp_fst, tadpoleOperatorLift_eq_of_eq (U := U) rfl]

@[simp]
theorem tadpoleAltOperator_apply_of_lift_snd {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} {U : TadpoleH2Hat L₁ L₂}
    (hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain) :
    (tadpoleAltOperator hL₁ hL₂ kMinus ⟨tadpoleH2HatToL2 L₁ L₂ U, hmem⟩).snd =
      -edgeSecondDerivL2 L₂ U.2 := by
  rw [tadpoleAltOperator_apply, WithLp.toLp_snd, tadpoleOperatorLift_eq_of_eq (U := U) rfl]

/-! ### 3. Weak-to-strong `H²` regularity bridge and operator characterizations -/

/-- Integration-by-parts identity linking `tadpoleStdOperator` to `tadpoleFormConst`. -/
theorem inner_tadpoleStdOperator_eq_tadpoleFormConst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) (φ : TadpoleH10 hL₁ hL₂) :
    ⟪tadpoleStdOperator hL₁ hL₂ kMinus ψ, tadpoleH1HatToL2 L₁ L₂ φ.1⟫_ℝ =
      tadpoleFormConst hL₁ hL₂ 1 kMinus
        ⟨tadpoleH2HatToH1Hat L₁ L₂
            (tadpoleOperatorLift ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩),
          tadpoleOperatorLift_mem_tadpoleH10
            ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩⟩ φ := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  have hflux : 1 * edgeH2DerivTraceL hL₁ (tadpoleOperatorLift ψ').1 -
      1 * edgeH2DerivTrace0 hL₁ (tadpoleOperatorLift ψ').1 +
      kMinus * edgeH2DerivTraceL hL₂ (tadpoleOperatorLift ψ').2 = 0 := by
    linarith [tadpoleOperatorLift_kirchhoff ψ']
  have hibp := (tadpoleFormConst_eq_neg_secondDeriv_iff hL₁ hL₂ 1 kMinus
    (tadpoleOperatorLift ψ').1 (tadpoleOperatorLift ψ').2
    (tadpoleOperatorLift_mem_tadpoleH10 ψ')).mpr hflux φ
  change _ = tadpoleFormConst hL₁ hL₂ 1 kMinus
    ⟨WithLp.toLp 2 (edgeH2ToH1 L₁ (tadpoleOperatorLift ψ').1,
      edgeH2ToH1 L₂ (tadpoleOperatorLift ψ').2), tadpoleOperatorLift_mem_tadpoleH10 ψ'⟩ φ
  rw [hibp, inner_tadpoleL2_eq, tadpoleStdOperator_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, tadpoleH1HatToL2_fst, tadpoleH1HatToL2_snd,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Integration-by-parts identity linking `tadpoleAltOperator` to `tadpoleFormConst` via
`tadpoleWeightedInner`. -/
theorem tadpoleWeightedInner_tadpoleAltOperator_eq_tadpoleFormConst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (kMinus : ℝ) (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain)
    (φ : TadpoleH10 hL₁ hL₂) :
    tadpoleWeightedInner L₁ L₂ kMinus (tadpoleAltOperator hL₁ hL₂ kMinus ψ)
        (tadpoleH1HatToL2 L₁ L₂ φ.1) =
      tadpoleFormConst hL₁ hL₂ 1 kMinus
        ⟨tadpoleH2HatToH1Hat L₁ L₂
            (tadpoleOperatorLift ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩),
          tadpoleOperatorLift_mem_tadpoleH10
            ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩⟩ φ := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  have hflux : 1 * edgeH2DerivTraceL hL₁ (tadpoleOperatorLift ψ').1 -
      1 * edgeH2DerivTrace0 hL₁ (tadpoleOperatorLift ψ').1 +
      kMinus * edgeH2DerivTraceL hL₂ (tadpoleOperatorLift ψ').2 = 0 := by
    linarith [tadpoleOperatorLift_kirchhoff ψ']
  have hibp := (tadpoleFormConst_eq_neg_secondDeriv_iff hL₁ hL₂ 1 kMinus
    (tadpoleOperatorLift ψ').1 (tadpoleOperatorLift ψ').2
    (tadpoleOperatorLift_mem_tadpoleH10 ψ')).mpr hflux φ
  change _ = tadpoleFormConst hL₁ hL₂ 1 kMinus
    ⟨WithLp.toLp 2 (edgeH2ToH1 L₁ (tadpoleOperatorLift ψ').1,
      edgeH2ToH1 L₂ (tadpoleOperatorLift ψ').2), tadpoleOperatorLift_mem_tadpoleH10 ψ'⟩ φ
  rw [hibp, tadpoleWeightedInner_apply, tadpoleAltOperator_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, tadpoleH1HatToL2_fst, tadpoleH1HatToL2_snd,
    inner_neg_left]
  ring

/-- **Variational-to-strong `H²` regularity bridge** on two-edge tadpole networks: if `kMinus ≠ 0`,
`u ∈ TadpoleH10 hL₁ hL₂`, and `g ∈ TadpoleL2 L₁ L₂` satisfy
`a_k(u, φ) = ⟪g, φ⟫_{L²}` for all `φ ∈ TadpoleH10 hL₁ hL₂`, then `u ∈ D(A)` and `A u = g`. -/
theorem exists_mem_domain_tadpoleStdOperator_eq_of_variational {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (u : TadpoleH10 hL₁ hL₂) (g : TadpoleL2 L₁ L₂)
    (hvar : ∀ φ : TadpoleH10 hL₁ hL₂,
      tadpoleFormConst hL₁ hL₂ 1 kMinus u φ = ⟪g, tadpoleH1HatToL2 L₁ L₂ φ.1⟫_ℝ) :
    ∃ hu : tadpoleH1HatToL2 L₁ L₂ u.1 ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleH1HatToL2 L₁ L₂ u.1, hu⟩ = g := by
  have hw1 : ∀ ψ ∈ TauCeti.w1p0Submodule volume (edgeOpen L₁) 2,
      ⟪edgeDerivL2 L₁ u.1.fst, edgeDerivL2 L₁ ψ⟫_ℝ = ⟪g.fst, edgeValueL2 L₁ ψ⟫_ℝ := by
    intro ψ hψ
    obtain ⟨h0, hL⟩ := (mem_w1p0Submodule_edgeOpen_iff hL₁ ψ).mp hψ
    let φ : TadpoleH10 hL₁ hL₂ :=
      ⟨WithLp.toLp 2 (ψ, 0),
        mem_tadpoleH10Submodule_iff.mpr ⟨by simp, by simp [h0, hL], by simp [hL]⟩⟩
    have htest := hvar φ
    rw [tadpoleFormConst_apply, inner_tadpoleL2_eq] at htest
    simpa [φ] using htest
  have hw2 : ∀ ψ ∈ TauCeti.w1p0Submodule volume (edgeOpen L₂) 2,
      ⟪edgeDerivL2 L₂ u.1.snd, edgeDerivL2 L₂ ψ⟫_ℝ =
        ⟪kMinus⁻¹ • g.snd, edgeValueL2 L₂ ψ⟫_ℝ := by
    intro ψ hψ
    obtain ⟨h0, hL⟩ := (mem_w1p0Submodule_edgeOpen_iff hL₂ ψ).mp hψ
    let φ : TadpoleH10 hL₁ hL₂ :=
      ⟨WithLp.toLp 2 (0, ψ),
        mem_tadpoleH10Submodule_iff.mpr ⟨by simp [h0], by simp, by simp [hL]⟩⟩
    have htest := hvar φ
    rw [tadpoleFormConst_apply, inner_tadpoleL2_eq] at htest
    simp only [φ, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, inner_zero_right, mul_zero,
      zero_add, tadpoleH1HatToL2_fst, tadpoleH1HatToL2_snd] at htest
    rw [inner_smul_left, RCLike.conj_to_real, ← htest, inv_mul_cancel_left₀ hkM]
  obtain ⟨U₁, hU₁, -⟩ :=
    existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq hL₁ u.1.fst g.fst hw1
  obtain ⟨U₂, hU₂, -⟩ :=
    existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq hL₂ u.1.snd (kMinus⁻¹ • g.snd) hw2
  have hsec1 : -edgeSecondDerivL2 L₁ U₁ = g.fst :=
    neg_edgeSecondDerivL2_eq_of_forall_w1p0_inner_edgeDerivL2_eq hL₁ (hU₁.symm ▸ hw1)
  have hsec2' : -edgeSecondDerivL2 L₂ U₂ = kMinus⁻¹ • g.snd :=
    neg_edgeSecondDerivL2_eq_of_forall_w1p0_inner_edgeDerivL2_eq hL₂ (hU₂.symm ▸ hw2)
  have hsec2 : -(kMinus • edgeSecondDerivL2 L₂ U₂) = g.snd := by
    rw [← smul_neg, hsec2', smul_smul, mul_inv_cancel₀ hkM, one_smul]
  have hU1_sec : edgeSecondDerivL2 L₁ U₁ = -g.fst := by
    rw [← neg_neg (edgeSecondDerivL2 L₁ U₁), hsec1]
  have hU2_sec : kMinus • edgeSecondDerivL2 L₂ U₂ = -g.snd := by
    rw [← neg_neg (kMinus • edgeSecondDerivL2 L₂ U₂), hsec2]
  have hu_hat : WithLp.toLp 2 (edgeH2ToH1 L₁ U₁, edgeH2ToH1 L₂ U₂) = u.1 :=
    (WithLp.equiv 2 _).injective (Prod.ext hU₁ hU₂)
  have hUH10 : WithLp.toLp 2 (edgeH2ToH1 L₁ U₁, edgeH2ToH1 L₂ U₂) ∈ tadpoleH10Submodule hL₁ hL₂ :=
    hu_hat.symm ▸ u.2
  have hflux' : 1 * edgeH2DerivTraceL hL₁ U₁ - 1 * edgeH2DerivTrace0 hL₁ U₁ +
      kMinus * edgeH2DerivTraceL hL₂ U₂ = 0 := by
    refine (tadpoleFormConst_eq_neg_secondDeriv_iff hL₁ hL₂ 1 kMinus U₁ U₂ hUH10).mp fun φ ↦ ?_
    have hsub : (⟨WithLp.toLp 2 (edgeH2ToH1 L₁ U₁, edgeH2ToH1 L₂ U₂), hUH10⟩ :
        TadpoleH10 hL₁ hL₂) = u := Subtype.ext hu_hat
    rw [hsub, hvar φ, inner_tadpoleL2_eq, tadpoleH1HatToL2_fst, tadpoleH1HatToL2_snd, hU1_sec]
    have h2 : kMinus * ⟪edgeSecondDerivL2 L₂ U₂, edgeValueL2 L₂ φ.1.snd⟫_ℝ =
        -⟪g.snd, edgeValueL2 L₂ φ.1.snd⟫_ℝ := by
      have hsm : ⟪kMinus • edgeSecondDerivL2 L₂ U₂, edgeValueL2 L₂ φ.1.snd⟫_ℝ =
          kMinus * ⟪edgeSecondDerivL2 L₂ U₂, edgeValueL2 L₂ φ.1.snd⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real]
      rw [← hsm, hU2_sec, inner_neg_left]
    rw [h2, inner_neg_left]
    ring
  have hflux : edgeH2DerivTrace0 hL₁ U₁ - edgeH2DerivTraceL hL₁ U₁ -
      kMinus * edgeH2DerivTraceL hL₂ U₂ = 0 := by linarith
  have hU_L2 : tadpoleH2HatToL2 L₁ L₂ (U₁, U₂) = tadpoleH1HatToL2 L₁ L₂ u.1 :=
    tadpoleL2_ext (by simp [hU₁]) (by simp [hU₂])
  have hmem : tadpoleH1HatToL2 L₁ L₂ u.1 ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    hU_L2 ▸ tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule (U := (U₁, U₂)) hUH10 hflux
  refine ⟨hmem, tadpoleL2_ext ?_ ?_⟩
  · have hdom : (⟨tadpoleH1HatToL2 L₁ L₂ u.1, hmem⟩ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) =
        ⟨tadpoleH2HatToL2 L₁ L₂ (U₁, U₂), hU_L2.symm ▸ hmem⟩ := Subtype.ext hU_L2.symm
    rw [hdom, tadpoleStdOperator_apply_of_lift_fst, hsec1]
  · have hdom : (⟨tadpoleH1HatToL2 L₁ L₂ u.1, hmem⟩ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) =
        ⟨tadpoleH2HatToL2 L₁ L₂ (U₁, U₂), hU_L2.symm ▸ hmem⟩ := Subtype.ext hU_L2.symm
    rw [hdom, tadpoleStdOperator_apply_of_lift_snd, hsec2]

/-- Weak equivalence for `tadpoleStdOperator` (`\eqref{spec1_tad}`, L1388--1398): for `kMinus ≠ 0`,
`u ∈ TadpoleH10 hL₁ hL₂` satisfies `a_k(u, φ) = ⟪g, φ⟫_{L²}` for all `φ ∈ TadpoleH10` iff
`u ∈ D(A)` and `A u = g`. -/
theorem tadpoleStdOperator_eq_weak_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (u : TadpoleH10 hL₁ hL₂) (g : TadpoleL2 L₁ L₂) :
    (∃ hu : tadpoleH1HatToL2 L₁ L₂ u.1 ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleH1HatToL2 L₁ L₂ u.1, hu⟩ = g) ↔
      ∀ φ : TadpoleH10 hL₁ hL₂,
        tadpoleFormConst hL₁ hL₂ 1 kMinus u φ = ⟪g, tadpoleH1HatToL2 L₁ L₂ φ.1⟫_ℝ := by
  constructor
  · rintro ⟨hu, hAu⟩ φ
    have h := inner_tadpoleStdOperator_eq_tadpoleFormConst hL₁ hL₂ kMinus ⟨_, hu⟩ φ
    rw [hAu] at h
    let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
      ⟨tadpoleH1HatToL2 L₁ L₂ u.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) hu⟩
    have heq : (⟨tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift ψ'),
        tadpoleOperatorLift_mem_tadpoleH10 ψ'⟩ : TadpoleH10 hL₁ hL₂) = u := by
      apply Subtype.ext
      have hL2 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
      refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
      · exact ext_edgeValueL2 (by
          simpa [ψ', tadpoleH2HatToL2_fst, tadpoleH1HatToL2_fst] using
            congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hL2)
      · exact ext_edgeValueL2 (by
          simpa [ψ', tadpoleH2HatToL2_snd, tadpoleH1HatToL2_snd] using
            congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hL2)
    rw [heq] at h
    exact h.symm
  · exact exists_mem_domain_tadpoleStdOperator_eq_of_variational hL₁ hL₂ hkM u g

/-- Weak equivalence for `tadpoleAltOperator` (`\eqref{spec2_tad}`, L1412--1418): for `kMinus ≠ 0`,
`u ∈ TadpoleH10 hL₁ hL₂` satisfies `a_k(u, φ) = (g, φ)_k` for all `φ ∈ TadpoleH10` iff
`u ∈ D(Ã)` and `Ã u = g`. -/
theorem tadpoleAltOperator_eq_weak_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (u : TadpoleH10 hL₁ hL₂) (g : TadpoleL2 L₁ L₂) :
    (∃ hu : tadpoleH1HatToL2 L₁ L₂ u.1 ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain,
      tadpoleAltOperator hL₁ hL₂ kMinus ⟨tadpoleH1HatToL2 L₁ L₂ u.1, hu⟩ = g) ↔
      ∀ φ : TadpoleH10 hL₁ hL₂,
        tadpoleFormConst hL₁ hL₂ 1 kMinus u φ =
          tadpoleWeightedInner L₁ L₂ kMinus g (tadpoleH1HatToL2 L₁ L₂ φ.1) := by
  let gScaled : TadpoleL2 L₁ L₂ := WithLp.toLp 2 (g.fst, kMinus • g.snd)
  have hinner : ∀ φ : TadpoleH10 hL₁ hL₂,
      tadpoleWeightedInner L₁ L₂ kMinus g (tadpoleH1HatToL2 L₁ L₂ φ.1) =
        ⟪gScaled, tadpoleH1HatToL2 L₁ L₂ φ.1⟫_ℝ := fun φ ↦ by
    rw [tadpoleWeightedInner_apply, inner_tadpoleL2_eq]
    simp [gScaled, inner_smul_left]
  simp_rw [hinner]
  rw [← tadpoleStdOperator_eq_weak_iff hL₁ hL₂ hkM u gScaled]
  constructor
  · rintro ⟨hu, hAu⟩
    have hu' : tadpoleH1HatToL2 L₁ L₂ u.1 ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain := by
      simpa [tadpoleStdOperator_domain, tadpoleAltOperator_domain] using hu
    refine ⟨hu', tadpoleL2_ext ?_ ?_⟩
    · have h1 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hAu
      simpa [tadpoleStdOperator_apply, tadpoleAltOperator_apply, gScaled] using h1
    · have h2 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hAu
      rw [tadpoleAltOperator_apply, WithLp.toLp_snd] at h2
      rw [tadpoleStdOperator_apply, WithLp.toLp_snd, ← smul_neg]
      simpa [gScaled] using congrArg (kMinus • ·) h2
  · rintro ⟨hu, hAu⟩
    have hu' : tadpoleH1HatToL2 L₁ L₂ u.1 ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain := by
      simpa [tadpoleStdOperator_domain, tadpoleAltOperator_domain] using hu
    refine ⟨hu', tadpoleL2_ext ?_ ?_⟩
    · have h1 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hAu
      simpa [tadpoleStdOperator_apply, tadpoleAltOperator_apply, gScaled] using h1
    · have h2 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hAu
      rw [tadpoleStdOperator_apply, WithLp.toLp_snd, ← smul_neg] at h2
      rw [tadpoleAltOperator_apply, WithLp.toLp_snd]
      exact smul_right_injective (EdgeL2 L₂) hkM (by simpa [gScaled] using h2)

/-! ### 4. Proposition 7.1 and Remark L1421 -/

/-- Formal symmetry of `tadpoleStdOperator hL₁ hL₂ kMinus` for all `kMinus : ℝ`. -/
theorem isFormalAdjoint_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) :
    (tadpoleStdOperator hL₁ hL₂ kMinus).IsFormalAdjoint (tadpoleStdOperator hL₁ hL₂ kMinus) := by
  intro ψ φ
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let φ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨φ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) φ.2⟩
  let ψH10 : TadpoleH10 hL₁ hL₂ :=
    ⟨tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift ψ'), tadpoleOperatorLift_mem_tadpoleH10 ψ'⟩
  let φH10 : TadpoleH10 hL₁ hL₂ :=
    ⟨tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift φ'), tadpoleOperatorLift_mem_tadpoleH10 φ'⟩
  have h1 : ⟪tadpoleStdOperator hL₁ hL₂ kMinus ψ, (φ : TadpoleL2 L₁ L₂)⟫_ℝ =
      tadpoleFormConst hL₁ hL₂ 1 kMinus ψH10 φH10 := by
    rw [← tadpoleH2HatToL2_tadpoleOperatorLift φ', ← tadpoleH1HatToL2_tadpoleH2HatToH1Hat]
    exact inner_tadpoleStdOperator_eq_tadpoleFormConst hL₁ hL₂ kMinus ψ φH10
  have h2 : ⟪(ψ : TadpoleL2 L₁ L₂), tadpoleStdOperator hL₁ hL₂ kMinus φ⟫_ℝ =
      tadpoleFormConst hL₁ hL₂ 1 kMinus φH10 ψH10 := by
    rw [real_inner_comm, ← tadpoleH2HatToL2_tadpoleOperatorLift ψ',
      ← tadpoleH1HatToL2_tadpoleH2HatToH1Hat]
    exact inner_tadpoleStdOperator_eq_tadpoleFormConst hL₁ hL₂ kMinus φ ψH10
  exact h1.trans ((tadpoleFormConst_symm hL₁ hL₂ 1 kMinus ψH10 φH10).trans h2.symm)

/-- Compact resolvent at `0` for `tadpoleStdOperator hL₁ hL₂ kMinus` whenever `kMinus ≠ 0`
(from `isTCoercive_tadpoleFormConst` / Theorem 4.1 (`\ref{th_tadpole}`,
`existsUnique_tadpole_twoPhase`)). -/
theorem exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus ≠ 0) :
    ∃ R : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂,
      (tadpoleStdOperator hL₁ hL₂ kMinus).IsResolventAt 0 R ∧ IsCompactOperator R := by
  have hT0 : IsTCoercive (shiftedBilinearForm (tadpoleFormConst hL₁ hL₂ 1 kMinus)
      (tadpoleH10ToL2 hL₁ hL₂) 0) := by
    have heq : shiftedBilinearForm (tadpoleFormConst hL₁ hL₂ 1 kMinus)
        (tadpoleH10ToL2 hL₁ hL₂) 0 = tadpoleFormConst hL₁ hL₂ 1 kMinus := by ext u φ; simp
    rw [heq]; exact isTCoercive_tadpoleFormConst hL₁ hL₂ one_ne_zero hkM
  refine ⟨tCoerciveResolventCLM hT0, isResolventAt_tCoerciveResolventCLM
      (isFormalAdjoint_tadpoleStdOperator hL₁ hL₂ kMinus) ?_ hT0,
    isCompactOperator_tCoerciveResolventCLM hT0 (isCompactOperator_tadpoleH10ToL2 hL₁ hL₂)⟩
  intro u g hsol
  have hvar : ∀ φ : TadpoleH10 hL₁ hL₂,
      tadpoleFormConst hL₁ hL₂ 1 kMinus u φ = ⟪g, tadpoleH1HatToL2 L₁ L₂ φ.1⟫_ℝ := fun φ ↦ by
    simpa [tadpoleH10ToL2_apply] using hsol φ
  obtain ⟨hu, hAu⟩ := exists_mem_domain_tadpoleStdOperator_eq_of_variational hL₁ hL₂ hkM u g hvar
  refine ⟨hu, ?_⟩; simpa using hAu

/-- **Proposition 7.1**: for every `kMinus ≠ 0` (in particular
every `kMinus < 0`), `tadpoleStdOperator hL₁ hL₂ kMinus` is self-adjoint and admits a compact
resolvent. -/
theorem isSelfAdjoint_and_hasCompactResolvent_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus ≠ 0) :
    IsSelfAdjoint (tadpoleStdOperator hL₁ hL₂ kMinus) ∧
      (tadpoleStdOperator hL₁ hL₂ kMinus).HasCompactResolvent := by
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator hL₁ hL₂ hkM
  exact ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt
      (isFormalAdjoint_tadpoleStdOperator hL₁ hL₂ kMinus) hR,
    hasCompactResolvent_of_isResolventAt hR hcomp⟩

/-- Zero is never an eigenvalue of `tadpoleStdOperator hL₁ hL₂ kMinus` for any `kMinus ≠ 0`. -/
theorem tadpoleStdOperator_ne_zero_of_ne_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain)
    (hψ : (ψ : TadpoleL2 L₁ L₂) ≠ 0) :
    tadpoleStdOperator hL₁ hL₂ kMinus ψ ≠ 0 := by
  intro h0
  obtain ⟨R, hR, -⟩ := exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator hL₁ hL₂ hkM
  have hinv := hR.apply_smul_sub ψ
  rw [zero_smul, h0, sub_self, map_zero] at hinv
  exact hψ hinv.symm

/-- **Remark L1421 (analog of Remark 5.2)**: for every `kMinus ≠ 1` (in particular every
`kMinus < 0`), there exist `ψ, φ ∈ D(Ã)` with `⟪Ã ψ, φ⟫_{L²} ≠ ⟪ψ, Ã φ⟫_{L²}`. -/
theorem exists_inner_tadpoleAltOperator_ne {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ∃ ψ φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain,
      ⟪tadpoleAltOperator hL₁ hL₂ kMinus ψ, (φ : TadpoleL2 L₁ L₂)⟫_ℝ ≠
        ⟪(ψ : TadpoleL2 L₁ L₂), tadpoleAltOperator hL₁ hL₂ kMinus φ⟫_ℝ := by
  let U₁ : EdgeH2 L₁ := (kMinus * L₁ / 2) • w22Sin hL₁ (Real.pi / L₁)
  let U₂ : EdgeH2 L₂ := (-L₂) • w22Sin hL₂ (Real.pi / L₂)
  let U : TadpoleH2Hat L₁ L₂ := (U₁, U₂)
  let V₁ : EdgeH2 L₁ := w22Affine hL₁ 0 1
  let V₂ : EdgeH2 L₂ := w22Sin hL₂ (Real.pi / (2 * L₂))
  let V : TadpoleH2Hat L₁ L₂ := (V₁, V₂)
  have hU1_0 : edgeTrace0 hL₁ (edgeH2ToH1 L₁ U₁) = 0 := by
    dsimp [U₁]; rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
  have hU1_L : edgeTraceL hL₁ (edgeH2ToH1 L₁ U₁) = 0 := by
    dsimp [U₁]; rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
      div_mul_cancel₀ _ hL₁.ne', Real.sin_pi, smul_zero]
  have hU2_0 : edgeTrace0 hL₂ (edgeH2ToH1 L₂ U₂) = 0 := by
    dsimp [U₂]; rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
  have hU2_L : edgeTraceL hL₂ (edgeH2ToH1 L₂ U₂) = 0 := by
    dsimp [U₂]; rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
      div_mul_cancel₀ _ hL₂.ne', Real.sin_pi, smul_zero]
  have hU1_d0 : edgeH2DerivTrace0 hL₁ U₁ = kMinus * Real.pi / 2 := by
    dsimp [U₁]; rw [map_smul, edgeH2DerivTrace0_w22Sin, smul_eq_mul]; field_simp [hL₁.ne']
  have hU1_dL : edgeH2DerivTraceL hL₁ U₁ = -(kMinus * Real.pi / 2) := by
    dsimp [U₁]; rw [map_smul, edgeH2DerivTraceL_w22Sin, div_mul_cancel₀ _ hL₁.ne', Real.cos_pi,
      smul_eq_mul]; field_simp [hL₁.ne']
  have hU2_dL : edgeH2DerivTraceL hL₂ U₂ = Real.pi := by
    dsimp [U₂]; rw [map_smul, edgeH2DerivTraceL_w22Sin, div_mul_cancel₀ _ hL₂.ne', Real.cos_pi,
      smul_eq_mul]; field_simp [hL₂.ne']
  have hU_mem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule
      (mem_tadpoleH10Submodule_iff.mpr ⟨hU2_0, hU1_0.trans hU1_L.symm, hU1_L.trans hU2_L.symm⟩)
      (by change edgeH2DerivTrace0 hL₁ U₁ - edgeH2DerivTraceL hL₁ U₁ -
        kMinus * edgeH2DerivTraceL hL₂ U₂ = 0; rw [hU1_d0, hU1_dL, hU2_dL]; ring)
  have harg2 : Real.pi / (2 * L₂) * L₂ = Real.pi / 2 := by field_simp [hL₂.ne']
  have hV1_0 : edgeTrace0 hL₁ (edgeH2ToH1 L₁ V₁) = 1 := by
    dsimp [V₁]; rw [edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine]
  have hV1_L : edgeTraceL hL₁ (edgeH2ToH1 L₁ V₁) = 1 := by
    dsimp [V₁]; rw [edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine]; ring
  have hV2_0 : edgeTrace0 hL₂ (edgeH2ToH1 L₂ V₂) = 0 := by
    dsimp [V₂]; rw [edgeH2ToH1_w22Sin, edgeTrace0_w1pSin]
  have hV2_L : edgeTraceL hL₂ (edgeH2ToH1 L₂ V₂) = 1 := by
    dsimp [V₂]; rw [edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, harg2, Real.sin_pi_div_two]
  have hV1_d0 : edgeH2DerivTrace0 hL₁ V₁ = 0 := edgeH2DerivTrace0_w22Affine hL₁ 0 1
  have hV1_dL : edgeH2DerivTraceL hL₁ V₁ = 0 := edgeH2DerivTraceL_w22Affine hL₁ 0 1
  have hV2_dL : edgeH2DerivTraceL hL₂ V₂ = 0 := by
    dsimp [V₂]; rw [edgeH2DerivTraceL_w22Sin, harg2, Real.cos_pi_div_two, mul_zero]
  have hV_mem : tadpoleH2HatToL2 L₁ L₂ V ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule
      (mem_tadpoleH10Submodule_iff.mpr ⟨hV2_0, hV1_0.trans hV1_L.symm, hV1_L.trans hV2_L.symm⟩)
      (by change edgeH2DerivTrace0 hL₁ V₁ - edgeH2DerivTraceL hL₁ V₁ -
        kMinus * edgeH2DerivTraceL hL₂ V₂ = 0; rw [hV1_d0, hV1_dL, hV2_dL]; ring)
  let ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain := ⟨tadpoleH2HatToL2 L₁ L₂ U, hU_mem⟩
  let φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain := ⟨tadpoleH2HatToL2 L₁ L₂ V, hV_mem⟩
  refine ⟨ψ, φ, ?_⟩
  have hdiff : ⟪tadpoleAltOperator hL₁ hL₂ kMinus ψ, (φ : TadpoleL2 L₁ L₂)⟫_ℝ -
      ⟪(ψ : TadpoleL2 L₁ L₂), tadpoleAltOperator hL₁ hL₂ kMinus φ⟫_ℝ = (kMinus - 1) * Real.pi := by
    rw [inner_tadpoleL2_eq, inner_tadpoleL2_eq]
    simp only [ψ, φ, tadpoleAltOperator_apply_of_lift_fst, tadpoleAltOperator_apply_of_lift_snd,
      tadpoleH2HatToL2_fst, tadpoleH2HatToL2_snd, inner_neg_left, inner_neg_right]
    change -⟪edgeSecondDerivL2 L₁ U₁, edgeValueL2 L₁ (edgeH2ToH1 L₁ V₁)⟫_ℝ +
        -⟪edgeSecondDerivL2 L₂ U₂, edgeValueL2 L₂ (edgeH2ToH1 L₂ V₂)⟫_ℝ -
      (-⟪edgeValueL2 L₁ (edgeH2ToH1 L₁ U₁), edgeSecondDerivL2 L₁ V₁⟫_ℝ +
        -⟪edgeValueL2 L₂ (edgeH2ToH1 L₂ U₂), edgeSecondDerivL2 L₂ V₂⟫_ℝ) = _
    rw [real_inner_comm (edgeSecondDerivL2 L₁ V₁),
      real_inner_comm (edgeSecondDerivL2 L₂ V₂),
      inner_edgeSecondDerivL2_eq hL₁ U₁ (edgeH2ToH1 L₁ V₁),
      inner_edgeSecondDerivL2_eq hL₁ V₁ (edgeH2ToH1 L₁ U₁),
      inner_edgeSecondDerivL2_eq hL₂ U₂ (edgeH2ToH1 L₂ V₂),
      inner_edgeSecondDerivL2_eq hL₂ V₂ (edgeH2ToH1 L₂ U₂),
      hU1_0, hU1_L, hU2_0, hU2_L, hU1_d0, hU1_dL, hU2_dL,
      hV1_0, hV1_L, hV2_0, hV2_L, hV1_d0, hV1_dL, hV2_dL,
      real_inner_comm (edgeDerivL2 L₁ (edgeH2ToH1 L₁ U₁)),
      real_inner_comm (edgeDerivL2 L₂ (edgeH2ToH1 L₂ U₂))]
    ring
  intro heq
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (sub_ne_zero.mpr hk1) Real.pi_ne_zero hdiff.symm

/-- **Remark L1421 (formal asymmetry)**: `tadpoleAltOperator` is not formally symmetric for any
`kMinus ≠ 1`. -/
theorem not_isFormalAdjoint_tadpoleAltOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ¬ (tadpoleAltOperator hL₁ hL₂ kMinus).IsFormalAdjoint (tadpoleAltOperator hL₁ hL₂ kMinus) := by
  intro hsym
  obtain ⟨ψ, φ, hne⟩ := exists_inner_tadpoleAltOperator_ne hL₁ hL₂ hk1
  exact hne (hsym ψ φ)

/-- **Remark L1421 (non-self-adjointness)**: `tadpoleAltOperator` is not self-adjoint for any
`kMinus ≠ 1`. -/
theorem not_isSelfAdjoint_tadpoleAltOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ¬ IsSelfAdjoint (tadpoleAltOperator hL₁ hL₂ kMinus) := by
  intro hsa
  have hdense : Dense ((tadpoleAltOperator hL₁ hL₂ kMinus).domain : Set (TadpoleL2 L₁ L₂)) :=
    hsa.dense_domain
  have hsym : (tadpoleAltOperator hL₁ hL₂ kMinus).IsFormalAdjoint
      (tadpoleAltOperator hL₁ hL₂ kMinus) := by
    have hadj := (tadpoleAltOperator hL₁ hL₂ kMinus).adjoint_isFormalAdjoint hdense
    rwa [LinearPMap.isSelfAdjoint_def.mp hsa] at hadj
  exact not_isFormalAdjoint_tadpoleAltOperator hL₁ hL₂ hk1 hsym

/-! ### 5. Loop-reflection commutation and parity splitting of eigenspaces -/

theorem exists_edgeH2_reflect {L : ℝ} (hL : 0 < L) (U : EdgeH2 L) :
    ∃ RU : EdgeH2 L, edgeH2ToH1 L RU = edgeReflectH1 L (edgeH2ToH1 L U) ∧
      edgeSecondDerivL2 L RU = edgeReflectL2 L (edgeSecondDerivL2 L U) ∧
      edgeH2DerivTrace0 hL RU = -edgeH2DerivTraceL hL U ∧
      edgeH2DerivTraceL hL RU = -edgeH2DerivTrace0 hL U := by
  have hweak : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2,
      ⟪edgeDerivL2 L (edgeReflectH1 L (edgeH2ToH1 L U)), edgeDerivL2 L φ⟫_ℝ =
        ⟪-edgeReflectL2 L (edgeSecondDerivL2 L U), edgeValueL2 L φ⟫_ℝ := by
    intro φ hφ
    obtain ⟨h0, hL'⟩ := (mem_w1p0Submodule_edgeOpen_iff hL φ).mp hφ
    have hRφ := inner_edgeSecondDerivL2_eq hL U (edgeReflectH1 L φ)
    rw [edgeTrace0_edgeReflectH1, edgeTraceL_edgeReflectH1, h0, hL', mul_zero, mul_zero,
      sub_zero, zero_sub] at hRφ
    rw [edgeDerivL2_edgeReflectH1, inner_neg_left, inner_neg_left]
    have h1 : ⟪edgeReflectL2 L (edgeDerivL2 L (edgeH2ToH1 L U)), edgeDerivL2 L φ⟫_ℝ =
        -⟪edgeDerivL2 L (edgeH2ToH1 L U), edgeDerivL2 L (edgeReflectH1 L φ)⟫_ℝ := by
      have hi := (edgeReflectL2 L).inner_map_map
        (edgeReflectL2 L (edgeDerivL2 L (edgeH2ToH1 L U))) (edgeDerivL2 L φ)
      rw [edgeReflectL2_apply_apply] at hi
      rw [← hi, edgeDerivL2_edgeReflectH1, inner_neg_right, neg_neg]
    have h2 : ⟪edgeReflectL2 L (edgeSecondDerivL2 L U), edgeValueL2 L φ⟫_ℝ =
        ⟪edgeSecondDerivL2 L U, edgeValueL2 L (edgeReflectH1 L φ)⟫_ℝ := by
      have hi := (edgeReflectL2 L).inner_map_map
        (edgeReflectL2 L (edgeSecondDerivL2 L U)) (edgeValueL2 L φ)
      rw [edgeReflectL2_apply_apply, ← edgeValueL2_edgeReflectH1] at hi
      exact hi.symm
    rw [h1, h2, neg_neg]; linarith
  obtain ⟨RU, hRU1, -⟩ := existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq hL
    (edgeReflectH1 L (edgeH2ToH1 L U)) (-edgeReflectL2 L (edgeSecondDerivL2 L U)) hweak
  have hRU2 : edgeSecondDerivL2 L RU = edgeReflectL2 L (edgeSecondDerivL2 L U) := by
    have hneg := neg_edgeSecondDerivL2_eq_of_forall_w1p0_inner_edgeDerivL2_eq hL (hRU1.symm ▸ hweak)
    exact neg_injective hneg
  have hderiv : edgeH2DerivH1 L RU = -edgeReflectH1 L (edgeH2DerivH1 L U) := by
    apply ext_edgeValueL2
    rw [edgeValueL2_edgeH2DerivH1, hRU1, edgeDerivL2_edgeReflectH1, map_neg,
      edgeValueL2_edgeReflectH1, edgeValueL2_edgeH2DerivH1]
  refine ⟨RU, hRU1, hRU2, ?_, ?_⟩
  · rw [edgeH2DerivTrace0_apply, hderiv, map_neg, edgeTrace0_edgeReflectH1,
      ← edgeH2DerivTraceL_apply]
  · rw [edgeH2DerivTraceL_apply, hderiv, map_neg, edgeTraceL_edgeReflectH1,
      ← edgeH2DerivTrace0_apply]

/-- Loop reflection `tadpoleReflectL2 L₁ L₂` preserves the operator domain `D(A) = D(Ã)`. -/
theorem tadpoleReflectL2_mem_domain {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ)
    {ψ : TadpoleL2 L₁ L₂} (hψ : ψ ∈ tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus) :
    tadpoleReflectL2 L₁ L₂ ψ ∈ tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus := by
  obtain ⟨U, rfl, hH10, hflux⟩ := hψ
  obtain ⟨RU₁, hRU₁_1, -, hRU₁_d0, hRU₁_dL⟩ := exists_edgeH2_reflect hL₁ U.1
  obtain ⟨h20, h01, h12⟩ := mem_tadpoleH10Submodule_iff.mp hH10
  refine ⟨(RU₁, U.2), tadpoleL2_ext (by simp [hRU₁_1]) (by simp),
    mem_tadpoleH10Submodule_iff.mpr ?_, ?_⟩
  · simp only [tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd, hRU₁_1,
      edgeTrace0_edgeReflectH1, edgeTraceL_edgeReflectH1]
    exact ⟨h20, h01.symm, h01.trans h12⟩
  · rw [hRU₁_d0, hRU₁_dL]; linarith

/-- Loop reflection `tadpoleReflectL2` commutes with `tadpoleStdOperator`. -/
theorem tadpoleStdOperator_tadpoleReflectL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) :
    tadpoleStdOperator hL₁ hL₂ kMinus
        ⟨tadpoleReflectL2 L₁ L₂ ψ.1,
          le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm
            (tadpoleReflectL2_mem_domain hL₁ hL₂ kMinus
              (le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2))⟩ =
      tadpoleReflectL2 L₁ L₂ (tadpoleStdOperator hL₁ hL₂ kMinus ψ) := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let U := tadpoleOperatorLift ψ'
  have hU_eq : tadpoleH2HatToL2 L₁ L₂ U = ψ.1 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
  obtain ⟨RU₁, hRU₁_1, hRU₁_2, -, -⟩ := exists_edgeH2_reflect hL₁ U.1
  have hRU_eq : tadpoleH2HatToL2 L₁ L₂ (RU₁, U.2) = tadpoleReflectL2 L₁ L₂ ψ.1 :=
    tadpoleL2_ext (by rw [← hU_eq]; simp [hRU₁_1]) (by rw [← hU_eq]; simp)
  have hliftR : tadpoleOperatorLift
      ⟨tadpoleReflectL2 L₁ L₂ ψ.1, tadpoleReflectL2_mem_domain hL₁ hL₂ kMinus ψ'.2⟩ = (RU₁, U.2) :=
    tadpoleOperatorLift_eq_of_eq hRU_eq
  refine tadpoleL2_ext ?_ ?_
  · rw [tadpoleStdOperator_apply, tadpoleStdOperator_apply, WithLp.toLp_fst,
      tadpoleReflectL2_fst, WithLp.toLp_fst, hliftR, hRU₁_2, map_neg]
  · rw [tadpoleStdOperator_apply, tadpoleStdOperator_apply, WithLp.toLp_snd,
      tadpoleReflectL2_snd, WithLp.toLp_snd, hliftR]

/-- Loop reflection `tadpoleReflectL2` commutes with `tadpoleAltOperator`. -/
theorem tadpoleAltOperator_tadpoleReflectL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain) :
    tadpoleAltOperator hL₁ hL₂ kMinus
        ⟨tadpoleReflectL2 L₁ L₂ ψ.1,
          le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus).symm
            (tadpoleReflectL2_mem_domain hL₁ hL₂ kMinus
              (le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2))⟩ =
      tadpoleReflectL2 L₁ L₂ (tadpoleAltOperator hL₁ hL₂ kMinus ψ) := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let U := tadpoleOperatorLift ψ'
  have hU_eq : tadpoleH2HatToL2 L₁ L₂ U = ψ.1 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
  obtain ⟨RU₁, hRU₁_1, hRU₁_2, -, -⟩ := exists_edgeH2_reflect hL₁ U.1
  have hRU_eq : tadpoleH2HatToL2 L₁ L₂ (RU₁, U.2) = tadpoleReflectL2 L₁ L₂ ψ.1 :=
    tadpoleL2_ext (by rw [← hU_eq]; simp [hRU₁_1]) (by rw [← hU_eq]; simp)
  have hliftR : tadpoleOperatorLift
      ⟨tadpoleReflectL2 L₁ L₂ ψ.1, tadpoleReflectL2_mem_domain hL₁ hL₂ kMinus ψ'.2⟩ = (RU₁, U.2) :=
    tadpoleOperatorLift_eq_of_eq hRU_eq
  refine tadpoleL2_ext ?_ ?_
  · rw [tadpoleAltOperator_apply, tadpoleAltOperator_apply, WithLp.toLp_fst,
      tadpoleReflectL2_fst, WithLp.toLp_fst, hliftR, hRU₁_2, map_neg]
  · rw [tadpoleAltOperator_apply, tadpoleAltOperator_apply, WithLp.toLp_snd,
      tadpoleReflectL2_snd, WithLp.toLp_snd, hliftR]

/-- Parity decomposition of any eigenfunction of `tadpoleStdOperator`: every eigenvector `ψ`
splits as `ψ = ψ_asym + ψ_sym` into antisymmetric (`R ψ_asym = -ψ_asym`) and symmetric
(`R ψ_sym = ψ_sym`) eigenvectors in `D(A)` with the same eigenvalue `lam`. -/
theorem tadpoleStdOperator_eigenvector_parity_split {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus lam : ℝ) (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain)
    (heig : tadpoleStdOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) :
    ∃ (ψA ψS : (tadpoleStdOperator hL₁ hL₂ kMinus).domain),
      (ψA : TadpoleL2 L₁ L₂) + (ψS : TadpoleL2 L₁ L₂) = (ψ : TadpoleL2 L₁ L₂) ∧
      tadpoleReflectL2 L₁ L₂ ψA.1 = -ψA.1 ∧
      tadpoleReflectL2 L₁ L₂ ψS.1 = ψS.1 ∧
      tadpoleStdOperator hL₁ hL₂ kMinus ψA = lam • (ψA : TadpoleL2 L₁ L₂) ∧
      tadpoleStdOperator hL₁ hL₂ kMinus ψS = lam • (ψS : TadpoleL2 L₁ L₂) := by
  let Rψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    ⟨tadpoleReflectL2 L₁ L₂ ψ.1,
      le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm
        (tadpoleReflectL2_mem_domain hL₁ hL₂ kMinus
          (le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2))⟩
  have hARψ : tadpoleStdOperator hL₁ hL₂ kMinus Rψ = lam • (Rψ : TadpoleL2 L₁ L₂) := by
    rw [tadpoleStdOperator_tadpoleReflectL2 hL₁ hL₂ kMinus ψ, heig, map_smul]
  let ψA : (tadpoleStdOperator hL₁ hL₂ kMinus).domain := (1 / 2 : ℝ) • (ψ - Rψ)
  let ψS : (tadpoleStdOperator hL₁ hL₂ kMinus).domain := (1 / 2 : ℝ) • (ψ + Rψ)
  refine ⟨ψA, ψS, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ψA, ψS, Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add]; module
  · simp only [ψA, Rψ, Submodule.coe_smul_of_tower, Submodule.coe_sub, map_smul, map_sub,
      tadpoleReflectL2_apply_apply]; module
  · simp only [ψS, Rψ, Submodule.coe_smul_of_tower, Submodule.coe_add, map_smul, map_add,
      tadpoleReflectL2_apply_apply]; module
  · rw [LinearPMap.map_smul, LinearPMap.map_sub, heig, hARψ]
    simp only [ψA, Submodule.coe_smul_of_tower, Submodule.coe_sub]; module
  · rw [LinearPMap.map_smul, LinearPMap.map_add, heig, hARψ]
    simp only [ψS, Submodule.coe_smul_of_tower, Submodule.coe_add]; module

/-! ### 6. Section 7.1: Antisymmetric eigenpairs `(ν_j, φ^j)` (`L1429--1431`) -/

/-- The `j`-th antisymmetric eigenvalue `ν_j = 4 (j + 1)² π² / L₁²` (0-indexed `j : ℕ`, L1430). -/
def tadpoleAntisymEigval (L₁ : ℝ) (j : ℕ) : ℝ :=
  4 * ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / L₁ ^ 2

theorem tadpoleAntisymEigval_def (L₁ : ℝ) (j : ℕ) :
    tadpoleAntisymEigval L₁ j = 4 * ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / L₁ ^ 2 := (rfl)

/-- The `j`-th normalized antisymmetric eigenfunction
`φ^j = (√(2/L₁) sin(2(j+1)π x / L₁), 0)` in `TadpoleL2 L₁ L₂` (0-indexed `j : ℕ`, L1430). -/
def tadpoleAntisymMode {L₁ : ℝ} (hL₁ : 0 < L₁) (L₂ : ℝ) (j : ℕ) : TadpoleL2 L₁ L₂ :=
  WithLp.toLp 2 (intervalSineL2 hL₁ (2 * j + 1), 0)

@[simp]
theorem tadpoleAntisymMode_fst {L₁ : ℝ} (hL₁ : 0 < L₁) (L₂ : ℝ) (j : ℕ) :
    (tadpoleAntisymMode hL₁ L₂ j).fst = intervalSineL2 hL₁ (2 * j + 1) := (rfl)

@[simp]
theorem tadpoleAntisymMode_snd {L₁ : ℝ} (hL₁ : 0 < L₁) (L₂ : ℝ) (j : ℕ) :
    (tadpoleAntisymMode hL₁ L₂ j).snd = 0 := (rfl)

private lemma tadpoleAntisymMode_eq_lift {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (j : ℕ) :
    let ω : ℝ := 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁
    tadpoleH2HatToL2 L₁ L₂ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω, 0) =
      tadpoleAntisymMode hL₁ L₂ j := by
  intro ω
  refine tadpoleL2_ext ?_ (by simp [tadpoleH2HatToL2_snd])
  rw [tadpoleH2HatToL2_fst, tadpoleAntisymMode_fst, map_smul, map_smul, edgeH2ToH1_w22Sin]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 / L₁)) (edgeValueL2 L₁ (w1pSin hL₁ ω)),
    edgeValueL2_w1pSin_ae hL₁ ω, coeFn_intervalSineL2 hL₁ (2 * j + 1)] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  congr 2; dsimp [ω]; push_cast; ring

/-- Each antisymmetric mode `tadpoleAntisymMode hL₁ L₂ j` belongs to `D(A)` and satisfies
`A φ^j = ν_j • φ^j` and `R φ^j = -φ^j`. -/
theorem tadpoleAntisymMode_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus : ℝ)
    (j : ℕ) :
    ∃ hmem : tadpoleAntisymMode hL₁ L₂ j ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleAntisymMode hL₁ L₂ j, hmem⟩ =
        tadpoleAntisymEigval L₁ j • tadpoleAntisymMode hL₁ L₂ j ∧
      tadpoleReflectL2 L₁ L₂ (tadpoleAntisymMode hL₁ L₂ j) = -tadpoleAntisymMode hL₁ L₂ j := by
  let ω : ℝ := 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁
  let U : TadpoleH2Hat L₁ L₂ := (Real.sqrt (2 / L₁) • w22Sin hL₁ ω, 0)
  have hωL : ω * L₁ = ((2 * (j + 1) : ℕ) : ℝ) * Real.pi := by
    dsimp [ω]; push_cast; field_simp [hL₁.ne']
  have hU_eq : tadpoleH2HatToL2 L₁ L₂ U = tadpoleAntisymMode hL₁ L₂ j :=
    tadpoleAntisymMode_eq_lift hL₁ j
  have hmemU : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain := by
    refine tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule (mem_tadpoleH10Submodule_iff.mpr
      ⟨by simp [U], ?_, ?_⟩) ?_
    · change edgeTrace0 hL₁ (edgeH2ToH1 L₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω)) =
        edgeTraceL hL₁ (edgeH2ToH1 L₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω))
      rw [map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, edgeTraceL_w1pSin,
        hωL, Real.sin_nat_mul_pi]
    · change edgeTraceL hL₁ (edgeH2ToH1 L₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω)) =
        edgeTraceL hL₂ (edgeH2ToH1 L₂ 0)
      rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, hωL, Real.sin_nat_mul_pi,
        smul_zero, map_zero, map_zero]
    · change edgeH2DerivTrace0 hL₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω) -
        edgeH2DerivTraceL hL₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω) -
        kMinus * edgeH2DerivTraceL hL₂ 0 = 0
      rw [map_smul, map_smul, map_zero, mul_zero, sub_zero, edgeH2DerivTrace0_w22Sin,
        edgeH2DerivTraceL_w22Sin, hωL, Real.cos_nat_mul_pi,
        Even.neg_one_pow ⟨j + 1, by ring⟩, mul_one, sub_self]
  have hmem : tadpoleAntisymMode hL₁ L₂ j ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    hU_eq ▸ hmemU
  refine ⟨hmem, ?_, ?_⟩
  · have hdom : (⟨tadpoleAntisymMode hL₁ L₂ j, hmem⟩ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) =
        ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ := Subtype.ext hU_eq.symm
    rw [hdom]
    refine tadpoleL2_ext ?_ ?_
    · rw [tadpoleStdOperator_apply_of_lift_fst, WithLp.smul_fst, ← hU_eq, tadpoleH2HatToL2_fst]
      change -(edgeSecondDerivL2 L₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω)) =
        tadpoleAntisymEigval L₁ j •
          edgeValueL2 L₁ (edgeH2ToH1 L₁ (Real.sqrt (2 / L₁) • w22Sin hL₁ ω))
      rw [map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul, edgeH2ToH1_w22Sin,
        smul_smul, ← neg_smul, smul_smul]; congr 1
      dsimp [ω, tadpoleAntisymEigval]; ring
    · rw [tadpoleStdOperator_apply_of_lift_snd]; simp [U]
  · refine tadpoleL2_ext ?_ (by simp)
    rw [tadpoleReflectL2_fst, WithLp.neg_fst, tadpoleAntisymMode_fst]
    apply Lp.ext
    filter_upwards [edgeReflectL2_ae L₁ (intervalSineL2 hL₁ (2 * j + 1)),
      Lp.coeFn_neg (intervalSineL2 hL₁ (2 * j + 1)),
      coeFn_intervalSineL2 hL₁ (2 * j + 1),
      (measurePreserving_sub_left_Ioo_aux L₁).quasiMeasurePreserving.ae_eq_comp
        (coeFn_intervalSineL2 hL₁ (2 * j + 1))] with x h1 h2 h3 h4
    rw [h1, h2, Pi.neg_apply, h3]
    have h4' : (intervalSineL2 hL₁ (2 * j + 1) : ℝ → ℝ) (L₁ - x) =
        Real.sqrt (2 / L₁) *
          Real.sin (((2 * j + 1 + 1 : ℕ) : ℝ) * Real.pi * (L₁ - x) / L₁) := h4
    rw [h4']
    have harg : ((2 * j + 1 + 1 : ℕ) : ℝ) * Real.pi * (L₁ - x) / L₁ =
        ((2 * (j + 1) : ℕ) : ℝ) * Real.pi -
          ((2 * j + 1 + 1 : ℕ) : ℝ) * Real.pi * x / L₁ := by
      push_cast; field_simp [hL₁.ne']; ring
    rw [harg, Real.sin_nat_mul_pi_sub, Even.neg_one_pow ⟨j + 1, by ring⟩]; ring
where
  measurePreserving_sub_left_Ioo_aux (L : ℝ) :
      MeasurePreserving (fun x : ℝ ↦ L - x)
        (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := L))
    have hpre : (fun x : ℝ ↦ L - x) ⁻¹' Ioo 0 L = Ioo 0 L := by
      ext x; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rwa [hpre] at h

/-- The antisymmetric modes `tadpoleAntisymMode hL₁ L₂` are orthonormal in `TadpoleL2 L₁ L₂`. -/
theorem orthonormal_tadpoleAntisymMode {L₁ : ℝ} (hL₁ : 0 < L₁) (L₂ : ℝ) :
    Orthonormal ℝ (tadpoleAntisymMode hL₁ L₂) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_tadpoleL2_eq]
  simp only [tadpoleAntisymMode_fst, tadpoleAntisymMode_snd, inner_zero_left, add_zero,
    ← intervalSineHilbertBasis_apply]
  rw [orthonormal_iff_ite.mp (intervalSineHilbertBasis hL₁).orthonormal]
  simp

/-- Completeness of `tadpoleAntisymMode hL₁ L₂` on the antisymmetric subspace `{R f = -f}` of
`TadpoleL2 L₁ L₂` (via `ae_eq_zero_of_odd_around_half_and_ortho_even_sin`). -/
theorem eq_zero_of_tadpoleReflectL2_eq_neg_and_ortho_antisym {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    {f : TadpoleL2 L₁ L₂} (hodd : tadpoleReflectL2 L₁ L₂ f = -f)
    (horth : ∀ j : ℕ, ⟪f, tadpoleAntisymMode hL₁ L₂ j⟫_ℝ = 0) : f = 0 := by
  have h2 : f.snd = 0 := by
    have hs := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hodd
    rw [tadpoleReflectL2_snd, WithLp.neg_snd] at hs
    have h0 : f.snd + f.snd = 0 := by
      calc f.snd + f.snd = f.snd + -f.snd := by conv_lhs => rhs; rw [hs]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp (two_smul ℝ f.snd ▸ h0)).resolve_left two_ne_zero
  have h1_odd : ∀ᵐ x ∂volume.restrict (Ioo 0 L₁), f.fst (L₁ - x) = -f.fst x := by
    have hf := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hodd
    rw [tadpoleReflectL2_fst, WithLp.neg_fst] at hf
    filter_upwards [edgeReflectL2_ae L₁ f.fst, Lp.coeFn_neg f.fst, Lp.ext_iff.mp hf] with x h1 h2 h3
    rw [← h1, h3, h2, Pi.neg_apply]
  have h1 : f.fst = 0 := ae_eq_zero_of_odd_around_half_and_ortho_even_sin h1_odd fun j ↦ by
    have hj := horth j
    rw [inner_tadpoleL2_eq, tadpoleAntisymMode_fst, tadpoleAntisymMode_snd, inner_zero_right,
      add_zero, inner_edgeL2_eq_setIntegral] at hj
    have hcongr : ∫ x in Ioo 0 L₁, f.fst x * intervalSineL2 hL₁ (2 * j + 1) x =
        Real.sqrt (2 / L₁) *
          ∫ x in Ioo 0 L₁, f.fst x * Real.sin (2 * ((j + 1 : ℕ) : ℝ) * Real.pi * x / L₁) := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_intervalSineL2 hL₁ (2 * j + 1)] with x hx
      rw [hx, show ((2 * j + 1 + 1 : ℕ) : ℝ) * Real.pi * x / L₁ =
        2 * ((j + 1 : ℕ) : ℝ) * Real.pi * x / L₁ by push_cast; ring]; ring
    rw [hcongr] at hj
    exact (mul_eq_zero.mp hj).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  exact tadpoleL2_ext h1 h2

/-- **Exact classification of antisymmetric eigenfunctions** of `tadpoleStdOperator`: every
nonzero `ψ ∈ D(A)` with `R ψ = -ψ` and `A ψ = lam • ψ` has `lam = ν_j` for a unique `j : ℕ` and
is a nonzero scalar multiple of `tadpoleAntisymMode hL₁ L₂ j`. -/
theorem tadpoleStdOperator_antisym_eigenpair_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) {lam : ℝ} (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain)
    (hψ : (ψ : TadpoleL2 L₁ L₂) ≠ 0) (hodd : tadpoleReflectL2 L₁ L₂ ψ.1 = -ψ.1)
    (heig : tadpoleStdOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) :
    ∃ (j : ℕ) (c : ℝ), lam = tadpoleAntisymEigval L₁ j ∧ c ≠ 0 ∧
      (ψ : TadpoleL2 L₁ L₂) = c • tadpoleAntisymMode hL₁ L₂ j := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let U := tadpoleOperatorLift ψ'
  have hU_L2 : tadpoleH2HatToL2 L₁ L₂ U = ψ.1 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
  have hψ2 : ψ.1.snd = 0 := by
    have hs := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hodd
    rw [tadpoleReflectL2_snd, WithLp.neg_snd] at hs
    have h0 : ψ.1.snd + ψ.1.snd = 0 := by
      calc ψ.1.snd + ψ.1.snd = ψ.1.snd + -ψ.1.snd := by conv_lhs => rhs; rw [hs]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp (two_smul ℝ ψ.1.snd ▸ h0)).resolve_left two_ne_zero
  have hU2 : U.2 = 0 := edgeH2ToH1_injective L₂ (ext_edgeValueL2 (by
    rw [← tadpoleH2HatToL2_snd L₁ L₂ U, hU_L2, hψ2, map_zero, map_zero]))
  have hψ1_ne : ψ.1.fst ≠ 0 := fun h1 ↦ hψ (tadpoleL2_ext h1 hψ2)
  obtain ⟨_, h01, h12⟩ := mem_tadpoleH10Submodule_iff.mp (tadpoleOperatorLift_mem_tadpoleH10 ψ')
  have hU1_L : edgeTraceL hL₁ (edgeH2ToH1 L₁ U.1) = 0 := by
    change edgeTraceL hL₁ (edgeH2ToH1 L₁ U.1) = edgeTraceL hL₂ (edgeH2ToH1 L₂ U.2) at h12
    rwa [hU2, map_zero, map_zero] at h12
  have hU1_0 : edgeTrace0 hL₁ (edgeH2ToH1 L₁ U.1) = 0 := h01.trans hU1_L
  have hode1 : edgeSecondDerivL2 L₁ U.1 = (-lam) • edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1) := by
    have hmemU : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
      hU_L2.symm ▸ ψ.2
    have hdom : ψ = ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ := Subtype.ext hU_L2.symm
    have hf := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) (hdom ▸ heig)
    rw [tadpoleStdOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst] at hf
    simpa [neg_smul] using congrArg Neg.neg hf
  have hlam_pos : 0 < lam := by
    have hibp := inner_edgeSecondDerivL2_eq hL₁ U.1 (edgeH2ToH1 L₁ U.1)
    rw [hU1_0, hU1_L, mul_zero, mul_zero, sub_zero, zero_sub, hode1, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hibp
    have hv_ne : edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1) ≠ 0 := by
      rwa [← tadpoleH2HatToL2_fst L₁ L₂ U, hU_L2]
    have hv_pos : 0 < ‖edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1)‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
    have hd_pos : 0 < ‖edgeDerivL2 L₁ (edgeH2ToH1 L₁ U.1)‖ ^ 2 := by
      have hpoinc := norm_edgeValueL2_le_of_edgeTrace0_eq_zero hL₁ hU1_0
      have hd_ne : ‖edgeDerivL2 L₁ (edgeH2ToH1 L₁ U.1)‖ ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hpoinc
        exact hv_ne (norm_le_zero_iff.mp hpoinc)
      exact sq_pos_of_ne_zero hd_ne
    nlinarith
  set ω : ℝ := Real.sqrt lam
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hU1_eq : U.1 = (edgeH2DerivTrace0 hL₁ U.1 / ω) • w22Sin hL₁ ω :=
    eq_smul_w22Sin_of_edgeTrace0_eq_zero hL₁ hω_pos.ne' (by rw [hω_sq]; exact hode1) hU1_0
  set a : ℝ := edgeH2DerivTrace0 hL₁ U.1 / ω
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    rw [ha0, zero_smul] at hU1_eq
    exact hψ1_ne (by rw [← hU_L2, tadpoleH2HatToL2_fst, hU1_eq, map_zero, map_zero])
  have hRU1_eq : edgeH2ToH1 L₁ (-U.1) = edgeReflectH1 L₁ (edgeH2ToH1 L₁ U.1) := by
    apply ext_edgeValueL2
    rw [map_neg, map_neg, edgeValueL2_edgeReflectH1, ← tadpoleH2HatToL2_fst L₁ L₂ U, hU_L2]
    have hf := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hodd
    simpa [tadpoleReflectL2_fst, WithLp.neg_fst] using hf.symm
  obtain ⟨RU₁, hRU₁_1, _, hRU₁_d0, _⟩ := exists_edgeH2_reflect hL₁ U.1
  have hRU1_neg : RU₁ = -U.1 := edgeH2ToH1_injective L₁ (hRU₁_1.trans hRU1_eq.symm)
  have hd_eq : edgeH2DerivTrace0 hL₁ U.1 = edgeH2DerivTraceL hL₁ U.1 := by
    rw [hRU1_neg, map_neg] at hRU₁_d0; exact neg_injective hRU₁_d0
  have hcos1 : Real.cos (ω * L₁) = 1 := by
    have hL' : edgeH2DerivTraceL hL₁ U.1 = a * (ω * Real.cos (ω * L₁)) := by
      rw [hU1_eq, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul]
    have h0' : edgeH2DerivTrace0 hL₁ U.1 = a * ω := by
      rw [hU1_eq, map_smul, edgeH2DerivTrace0_w22Sin, smul_eq_mul]
    rw [h0', hL'] at hd_eq
    have haω : a * ω ≠ 0 := mul_ne_zero ha_ne hω_pos.ne'
    exact mul_left_cancel₀ haω (by linarith)
  have hsin_half : Real.sin (ω * L₁ / 2) = 0 := by
    have hc2 : Real.cos (ω * L₁) = 1 - 2 * Real.sin (ω * L₁ / 2) ^ 2 := by
      have hct := Real.cos_two_mul (ω * L₁ / 2)
      have hsc := Real.sin_sq_add_cos_sq (ω * L₁ / 2)
      rw [show 2 * (ω * L₁ / 2) = ω * L₁ by ring] at hct
      linarith
    exact sq_eq_zero_iff.mp (by linarith)
  obtain ⟨k, hk0⟩ := Real.sin_eq_zero_iff.mp hsin_half
  have hk : (k : ℝ) * (2 * Real.pi) = ω * L₁ := by linarith
  have hk_pos : 0 < k := by
    have hpos : 0 < (k : ℝ) * (2 * Real.pi) := hk.symm ▸ mul_pos hω_pos hL₁
    have hk_r : (0 : ℝ) < (k : ℝ) := (mul_pos_iff_of_pos_right (by positivity)).mp hpos
    exact_mod_cast hk_r
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hω_val : ω = 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁ := by
    have hk' : ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) = ω * L₁ := by exact_mod_cast hk
    field_simp [hL₁.ne']; linarith
  have hlam_val : lam = tadpoleAntisymEigval L₁ j := by
    rw [← hω_sq, hω_val, tadpoleAntisymEigval_def]; ring
  have hrt_ne : Real.sqrt (2 / L₁) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨j, a / Real.sqrt (2 / L₁), hlam_val, div_ne_zero ha_ne hrt_ne, ?_⟩
  rw [← tadpoleAntisymMode_eq_lift hL₁ j, ← hU_L2]
  refine tadpoleL2_ext ?_ (by simp [hU2])
  rw [WithLp.smul_fst, tadpoleH2HatToL2_fst, tadpoleH2HatToL2_fst, hU1_eq, hω_val]
  simp only [map_smul, smul_smul, div_mul_cancel₀ _ hrt_ne]


end Papers.arxiv_2407_06661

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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_06661.DispersionRoots
public import Papers.arxiv_2407_06661.SpectralOperators
public import Papers.arxiv_2407_06661.StarMixed

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Denumerable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mixed Dirichlet--Neumann Star-Graph Spectral Theory and Equilateral Representation

This module formalizes Section 6 intro and Section 6.1 of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) under standard Lean axioms for general mixed
star-graph counts `(NdPos NnPos NdNeg NnNeg : ℕ)` with `NdPos + NnPos + NdNeg + NnNeg = N`,
`1 ≤ NdPos + NdNeg`, and `kMinus < 0`.

## Main declarations

* Mixed conductivity and indefinite form: `starMixedConductivity`, `starMixedWeightedInner`,
  `forall_starMixedWeightedInner_pos_iff`.
* Mixed spectral operators `A_mix` and `Ã_mix`: `starMixedH2HatToL2`, `starMixedH2HatToH1Hat`,
  `starMixedOperatorDomainSubmodule`, `starMixedOperatorLift`, `starMixedStdOperator`,
  `starMixedAltOperator`, `inner_starMixedStdOperator_eq_starMixedFormConst`,
  `exists_mem_domain_starMixedStdOperator_eq_of_variational`,
  `isFormalAdjoint_starMixedStdOperator`,
  `exists_isResolventAt_isCompactOperator_starMixedStdOperator`,
  `isSelfAdjoint_and_hasCompactResolvent_starMixedStdOperator`,
  `isSelfAdjoint_and_hasCompactResolvent_starMixedStdOperator_twoPhase`,
  `exists_inner_starMixedAltOperator_ne`, `not_isFormalAdjoint_starMixedAltOperator`.
* Equilateral `L = 1` groups, antisymmetric modes, and coupled dispersion definitions:
  `starGroupZeroSumSubmodule`, `starMixedAsymPosDirMode`, `starMixedAsymPosNeuMode`,
  `starMixedAsymNegDirMode`, `starMixedAsymNegNeuMode`, `IsStarMixedPosCoupledDispersion`,
  `IsStarMixedNegCoupledDispersion`, `starMixedPosCoupledMode`, `starMixedNegCoupledMode`, and
  `starMixedZeroCoupledMode`.

## Source correspondence

* Section 6 intro: indefinite form, `A_mix`, `Ã_mix`,
  unconditional self-adjointness and compact resolvent, and Remark 5.2 asymmetry.
* Section 6.1 (`\label{spec_diff_neumann}`, `\eqref{nini}`): equilateral (`L = 1`) four
  antisymmetric families and coupled 3-branch definitions (completed with Hilbert basis and
  counterexamples in `StarMixedSpectralEquilateral`).

## Formalization Notes

In `arXiv:2407.06661v2` Section 6.1:
1. Line 1258 displays nine vector components instead of eight (extra trailing `0`).
2. Line 1259 writes `N_d^+ - 1` instead of `N_n^+ - 1` for the positive Neumann multiplicity.
3. Line 1266 writes `N_d^- - 1` instead of `N_n^- - 1` for the negative Neumann multiplicity.
4. Lines 1282 and 1284 include an extra `x` inside the denominator arguments of `sinh`/`cosh`.
5. Equation `\eqref{nini}` (lines 1268--1287) omits both the negative coupled branch (`λ < 0`,
   `κ = √(-λ) > 0`, `NdPos √|k^-| coth κ + NnPos √|k^-| tanh κ - NdNeg |k^-| cot(κ/√|k^-|) +
   NnNeg |k^-| tan(κ/√|k^-|) = 0`) and `λ = 0` (when `NdPos + kMinus * NdNeg = 0`), both
   refuted on `(2, 2, 2, 2)` with `kMinus = -1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Mixed two-phase conductivity and indefinite weighted quadratic form -/

/-- Mixed two-phase conductivity `j ↦ 1` on `j.val < NdPos + NnPos` and `kMinus` else. -/
@[expose] def starMixedConductivity (NdPos NnPos : ℕ) (kMinus : ℝ) {N : ℕ} (j : Fin N) : ℝ :=
  if j.val < NdPos + NnPos then 1 else kMinus

theorem starMixedConductivity_apply (NdPos NnPos : ℕ) (kMinus : ℝ) {N : ℕ} (j : Fin N) :
    starMixedConductivity NdPos NnPos kMinus j = if j.val < NdPos + NnPos then 1 else kMinus :=
  (rfl)

/-- Indefinite weighted quadratic form `(ψ, φ)_k` on `StarL2 L`. -/
def starMixedWeightedInner {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos : ℕ) (kMinus : ℝ)
    (ψ φ : StarL2 L) : ℝ :=
  (∑ j : Fin N with j.val < NdPos + NnPos, ⟪ψ j, φ j⟫_ℝ) +
    kMinus * ∑ j : Fin N with NdPos + NnPos ≤ j.val, ⟪ψ j, φ j⟫_ℝ

theorem starMixedWeightedInner_def {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos : ℕ) (kMinus : ℝ)
    (ψ φ : StarL2 L) :
    starMixedWeightedInner L NdPos NnPos kMinus ψ φ =
      (∑ j : Fin N with j.val < NdPos + NnPos, ⟪ψ j, φ j⟫_ℝ) +
        kMinus * ∑ j : Fin N with NdPos + NnPos ≤ j.val, ⟪ψ j, φ j⟫_ℝ := (rfl)

@[simp]
theorem starMixedWeightedInner_apply {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos : ℕ) (kMinus : ℝ)
    (ψ φ : StarL2 L) :
    starMixedWeightedInner L NdPos NnPos kMinus ψ φ =
      ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j * ⟪ψ j, φ j⟫_ℝ := by
  rw [starMixedWeightedInner_def, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin N ↦ j.val < NdPos + NnPos)]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj ↦ by
      simp [starMixedConductivity_apply, (Finset.mem_filter.mp hj).2])
    (Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ by
      have hge : ¬ j.val < NdPos + NnPos := (Finset.mem_filter.mp hj).2
      simp [starMixedConductivity_apply, hge])

/-- For `NdPos + NnPos < N` and `0 < L j`, `starMixedWeightedInner` is strictly positive
definite iff `0 < kMinus`. -/
theorem forall_starMixedWeightedInner_pos_iff {N NdPos NnPos : ℕ} (hDN : NdPos + NnPos < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus : ℝ) :
    (∀ ψ : StarL2 L, ψ ≠ 0 → 0 < starMixedWeightedInner L NdPos NnPos kMinus ψ ψ) ↔
      0 < kMinus := by
  constructor
  · intro hpos
    let iNeg : Fin N := ⟨NdPos + NnPos, hDN⟩
    have hf : edgeValueL2 (L iNeg) TauCeti.W1p.intervalCoord ≠ 0 := fun h0 ↦ by
      have htr : edgeTraceL (hL iNeg) (TauCeti.W1p.intervalCoord : EdgeH1 (L iNeg)) = 0 := by
        rw [ext_edgeValueL2 (h0.trans (map_zero _).symm), map_zero]
      rw [edgeTraceL_intervalCoord] at htr; exact (hL iNeg).ne' htr
    let ψ : StarL2 L := WithLp.toLp 2 (fun j : Fin N ↦
      if h : j = iNeg then h ▸ edgeValueL2 (L iNeg) TauCeti.W1p.intervalCoord else 0)
    have hψi : ψ iNeg = edgeValueL2 (L iNeg) TauCeti.W1p.intervalCoord := by simp [ψ]
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ hf (hψi.symm.trans (congrArg (fun x : StarL2 L ↦ x iNeg) h0))
    have hstrict := hpos ψ hψ_ne
    rw [starMixedWeightedInner_apply, Finset.sum_eq_single iNeg] at hstrict
    · have hi_ge : ¬ iNeg.val < NdPos + NnPos := by simp [iNeg]
      simp only [starMixedConductivity_apply, hi_ge, ↓reduceIte, hψi,
        real_inner_self_eq_norm_sq] at hstrict
      exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))).mp hstrict
    · intro j _ hj
      have hjv : ψ j = 0 := by simp [ψ, hj]
      simp [hjv]
    · intro hi; exact absurd (Finset.mem_univ iNeg) hi
  · intro hk ψ hψ
    rw [starMixedWeightedInner_apply]
    have hnn : ∀ j : Fin N,
        0 ≤ starMixedConductivity NdPos NnPos kMinus j * ⟪ψ j, ψ j⟫_ℝ := fun j ↦ by
      rw [real_inner_self_eq_norm_sq]; dsimp [starMixedConductivity]; split_ifs <;> positivity
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, ψ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (PiLp.ext hall)
    have hpos0 : 0 < starMixedConductivity NdPos NnPos kMinus j₀ * ⟪ψ j₀, ψ j₀⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      have hn : 0 < ‖ψ j₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj₀)
      dsimp [starMixedConductivity]; split_ifs <;> positivity
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₀))

/-! ### Unbounded mixed operators `A_mix` and `Ã_mix`, domain lift, and variational bridge -/

/-- Canonical embedding `StarH2Hat L → StarL2 L`. -/
def starMixedH2HatToL2 {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) : StarL2 L :=
  WithLp.toLp 2 (fun j : Fin N ↦ edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)))

theorem starMixedH2HatToL2_apply {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) (j : Fin N) :
    starMixedH2HatToL2 L U j = edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := (rfl)

theorem starMixedH2HatToL2_injective {N : ℕ} (L : Fin N → ℝ) :
    Function.Injective (starMixedH2HatToL2 L) := fun _ _ h ↦ funext fun j ↦
  edgeH2ToH1_injective (L j) (ext_edgeValueL2 (congrArg (fun x : StarL2 L ↦ x j) h))

/-- First-order lift `StarH2Hat L → StarH1Hat L`. -/
def starMixedH2HatToH1Hat {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) : StarH1Hat L :=
  WithLp.toLp 2 (fun j : Fin N ↦ edgeH2ToH1 (L j) (U j))

theorem starMixedH2HatToH1Hat_apply {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) (j : Fin N) :
    starMixedH2HatToH1Hat L U j = edgeH2ToH1 (L j) (U j) := (rfl)

@[simp]
theorem starH1HatToL2_starMixedH2HatToH1Hat {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) :
    starH1HatToL2 L (starMixedH2HatToH1Hat L U) = starMixedH2HatToL2 L U :=
  PiLp.ext fun j ↦ by simp [starMixedH2HatToH1Hat_apply, starMixedH2HatToL2_apply]

/-- Mixed spectral operator domain `D(A_mix) = D(Ã_mix) ⊆ StarL2 L`. -/
def starMixedOperatorDomainSubmodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) : Submodule ℝ (StarL2 L) where
  carrier := {ψ | ∃ U : StarH2Hat L, starMixedH2HatToL2 L U = ψ ∧
    starMixedH2HatToH1Hat L U ∈ starH1MixedSubmodule L hL isDir ∧
    (∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0) ∧
    ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0}
  zero_mem' := ⟨0, PiLp.ext fun j ↦ by simp [starMixedH2HatToL2_apply],
    mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ by simp [starMixedH2HatToH1Hat_apply],
      fun j _ ↦ by simp [starMixedH2HatToH1Hat_apply]⟩,
    fun j _ ↦ by simp, Finset.sum_eq_zero fun j _ ↦ by simp⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨U₁, hU₁, hH₁, hN₁, hK₁⟩ ⟨U₂, hU₂, hH₂, hN₂, hK₂⟩
    have hH : starMixedH2HatToH1Hat L (U₁ + U₂) =
        starMixedH2HatToH1Hat L U₁ + starMixedH2HatToH1Hat L U₂ :=
      PiLp.ext fun j ↦ (edgeH2ToH1 (L j)).map_add (U₁ j) (U₂ j)
    refine ⟨U₁ + U₂, PiLp.ext fun j ↦ ?_,
      hH ▸ (starH1MixedSubmodule L hL isDir).add_mem hH₁ hH₂,
      fun j hj ↦ by simp [Pi.add_apply, hN₁ j hj, hN₂ j hj],
      by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hK₁, hK₂]⟩
    have h1 := congrArg (fun x : StarL2 L ↦ x j) hU₁
    have h2 := congrArg (fun x : StarL2 L ↦ x j) hU₂
    simp [starMixedH2HatToL2_apply, Pi.add_apply, ← h1, ← h2]
  smul_mem' := by
    rintro c ψ ⟨U, hU, hH, hN, hK⟩
    have hHs : starMixedH2HatToH1Hat L (c • U) = c • starMixedH2HatToH1Hat L U :=
      PiLp.ext fun j ↦ (edgeH2ToH1 (L j)).map_smul c (U j)
    refine ⟨c • U, PiLp.ext fun j ↦ ?_,
      hHs ▸ (starH1MixedSubmodule L hL isDir).smul_mem c hH,
      fun j hj ↦ by simp [Pi.smul_apply, hN j hj],
      by simp [Pi.smul_apply, mul_left_comm _ c, ← Finset.mul_sum, hK]⟩
    have h1 := congrArg (fun x : StarL2 L ↦ x j) hU
    change edgeValueL2 (L j) (edgeH2ToH1 (L j) (c • U j)) = c • ψ j
    rw [map_smul, map_smul, ← h1]; rfl

theorem mem_starMixedOperatorDomainSubmodule_iff {N : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j, 0 < L j} {isDir : Fin N → Prop} {k : Fin N → ℝ} {ψ : StarL2 L} :
    ψ ∈ starMixedOperatorDomainSubmodule L hL isDir k ↔
      ∃ U : StarH2Hat L, starMixedH2HatToL2 L U = ψ ∧
        starMixedH2HatToH1Hat L U ∈ starH1MixedSubmodule L hL isDir ∧
        (∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0) ∧
        ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0 := Iff.rfl

theorem starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule {N : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j, 0 < L j} {isDir : Fin N → Prop} {k : Fin N → ℝ} {U : StarH2Hat L}
    (hH : starMixedH2HatToH1Hat L U ∈ starH1MixedSubmodule L hL isDir)
    (hN : ∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0)
    (hK : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0) :
    starMixedH2HatToL2 L U ∈ starMixedOperatorDomainSubmodule L hL isDir k :=
  ⟨U, rfl, hH, hN, hK⟩

/-- Extract the unique `StarH2Hat L` lift of `ψ ∈ starMixedOperatorDomainSubmodule`. -/
def starMixedOperatorLift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : starMixedOperatorDomainSubmodule L hL isDir k) : StarH2Hat L := ψ.2.choose

theorem starMixedH2HatToL2_starMixedOperatorLift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : starMixedOperatorDomainSubmodule L hL isDir k) :
    starMixedH2HatToL2 L (starMixedOperatorLift ψ) = ψ.1 := ψ.2.choose_spec.1

theorem starMixedOperatorLift_eq_of_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    {ψ : starMixedOperatorDomainSubmodule L hL isDir k} {U : StarH2Hat L}
    (hU : starMixedH2HatToL2 L U = ψ.1) : starMixedOperatorLift ψ = U :=
  starMixedH2HatToL2_injective L ((starMixedH2HatToL2_starMixedOperatorLift ψ).trans hU.symm)

theorem starMixedOperatorLift_mem_starH1Mixed {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : starMixedOperatorDomainSubmodule L hL isDir k) :
    starMixedH2HatToH1Hat L (starMixedOperatorLift ψ) ∈ starH1MixedSubmodule L hL isDir :=
  ψ.2.choose_spec.2.1

theorem starMixedOperatorLift_neumann0 {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : starMixedOperatorDomainSubmodule L hL isDir k) {j : Fin N} (hj : ¬ isDir j) :
    edgeH2DerivTrace0 (hL j) (starMixedOperatorLift ψ j) = 0 := ψ.2.choose_spec.2.2.1 j hj

theorem starMixedOperatorLift_kirchhoff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : starMixedOperatorDomainSubmodule L hL isDir k) :
    ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (starMixedOperatorLift ψ j) = 0 :=
  ψ.2.choose_spec.2.2.2

private lemma starMixedOperatorLift_add {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ₁ ψ₂ : starMixedOperatorDomainSubmodule L hL isDir k) :
    starMixedOperatorLift (ψ₁ + ψ₂) = starMixedOperatorLift ψ₁ + starMixedOperatorLift ψ₂ := by
  refine starMixedOperatorLift_eq_of_eq (PiLp.ext fun i ↦ ?_)
  have h1 := congrArg (fun x : StarL2 L ↦ x i) (starMixedH2HatToL2_starMixedOperatorLift ψ₁)
  have h2 := congrArg (fun x : StarL2 L ↦ x i) (starMixedH2HatToL2_starMixedOperatorLift ψ₂)
  simp [starMixedH2HatToL2_apply, Pi.add_apply, ← h1, ← h2]

private lemma starMixedOperatorLift_smul {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} (c : ℝ)
    (ψ : starMixedOperatorDomainSubmodule L hL isDir k) :
    starMixedOperatorLift (c • ψ) = c • starMixedOperatorLift ψ := by
  refine starMixedOperatorLift_eq_of_eq (PiLp.ext fun i ↦ ?_)
  have h1 := congrArg (fun x : StarL2 L ↦ x i) (starMixedH2HatToL2_starMixedOperatorLift ψ)
  simp [starMixedH2HatToL2_apply, Pi.smul_apply, ← h1]

/-- Standard mixed Dirichlet--Neumann star-graph operator `A_mix : U ↦ (j ↦ -k j • U_j'')`. -/
def starMixedStdOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) : StarL2 L →ₗ.[ℝ] StarL2 L where
  domain := starMixedOperatorDomainSubmodule L hL isDir k
  toFun :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun j : Fin N ↦
        -(k j • edgeSecondDerivL2 (L j) (starMixedOperatorLift ψ j)))
      map_add' := fun ψ₁ ψ₂ ↦ PiLp.ext fun j ↦ by
        rw [starMixedOperatorLift_add]
        simp only [Pi.add_apply, map_add, smul_add, neg_add, PiLp.add_apply]
      map_smul' := fun c ψ ↦ PiLp.ext fun j ↦ by
        rw [starMixedOperatorLift_smul]; simp [Pi.smul_apply, smul_comm c] }

@[simp]
theorem starMixedStdOperator_domain {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) :
    (starMixedStdOperator L hL isDir k).domain =
      starMixedOperatorDomainSubmodule L hL isDir k := (rfl)

theorem starMixedStdOperator_apply_coe_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : (starMixedStdOperator L hL isDir k).domain) (j : Fin N) :
    starMixedStdOperator L hL isDir k ψ j =
      -(k j • edgeSecondDerivL2 (L j) (starMixedOperatorLift
        ⟨ψ.1, le_of_eq (starMixedStdOperator_domain L hL isDir k) ψ.2⟩ j)) := (rfl)

@[simp]
theorem starMixedStdOperator_apply_of_lift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} {U : StarH2Hat L}
    (hmem : starMixedH2HatToL2 L U ∈ (starMixedStdOperator L hL isDir k).domain) (j : Fin N) :
    starMixedStdOperator L hL isDir k ⟨starMixedH2HatToL2 L U, hmem⟩ j =
      -(k j • edgeSecondDerivL2 (L j) (U j)) := by
  rw [starMixedStdOperator_apply_coe_eq, starMixedOperatorLift_eq_of_eq (U := U) rfl]

/-- Alternative mixed operator `Ã_mix : U ↦ (j ↦ -U_j'')` on `D(Ã_mix) = D(A_mix)`. -/
def starMixedAltOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) : StarL2 L →ₗ.[ℝ] StarL2 L where
  domain := starMixedOperatorDomainSubmodule L hL isDir k
  toFun :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun j : Fin N ↦
        -(edgeSecondDerivL2 (L j) (starMixedOperatorLift ψ j)))
      map_add' := fun ψ₁ ψ₂ ↦ PiLp.ext fun j ↦ by
        rw [starMixedOperatorLift_add]; simp only [Pi.add_apply, map_add, neg_add, PiLp.add_apply]
      map_smul' := fun c ψ ↦ PiLp.ext fun j ↦ by
        rw [starMixedOperatorLift_smul]; simp [Pi.smul_apply] }

@[simp]
theorem starMixedAltOperator_domain {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) :
    (starMixedAltOperator L hL isDir k).domain =
      starMixedOperatorDomainSubmodule L hL isDir k := (rfl)

theorem starMixedAltOperator_apply_coe_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ}
    (ψ : (starMixedAltOperator L hL isDir k).domain) (j : Fin N) :
    starMixedAltOperator L hL isDir k ψ j =
      -(edgeSecondDerivL2 (L j) (starMixedOperatorLift
        ⟨ψ.1, le_of_eq (starMixedAltOperator_domain L hL isDir k) ψ.2⟩ j)) := (rfl)

@[simp]
theorem starMixedAltOperator_apply_of_lift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} {U : StarH2Hat L}
    (hmem : starMixedH2HatToL2 L U ∈ (starMixedAltOperator L hL isDir k).domain) (j : Fin N) :
    starMixedAltOperator L hL isDir k ⟨starMixedH2HatToL2 L U, hmem⟩ j =
      -(edgeSecondDerivL2 (L j) (U j)) := by
  rw [starMixedAltOperator_apply_coe_eq, starMixedOperatorLift_eq_of_eq (U := U) rfl]

/-- Integration-by-parts identity connecting `starMixedStdOperator` to `starMixedFormConst`. -/
theorem inner_starMixedStdOperator_eq_starMixedFormConst {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop) (k : Fin N → ℝ)
    (ψ : (starMixedStdOperator L hL isDir k).domain) (φ : StarH1Mixed L hL isDir) :
    ⟪starMixedStdOperator L hL isDir k ψ, starH1HatToL2 L φ.1⟫_ℝ =
      starMixedFormConst L hL isDir k
        ⟨starMixedH2HatToH1Hat L (starMixedOperatorLift
            ⟨ψ.1, le_of_eq (starMixedStdOperator_domain L hL isDir k) ψ.2⟩),
          starMixedOperatorLift_mem_starH1Mixed
            ⟨ψ.1, le_of_eq (starMixedStdOperator_domain L hL isDir k) ψ.2⟩⟩ φ := by
  let ψ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨ψ.1, le_of_eq (starMixedStdOperator_domain L hL isDir k) ψ.2⟩
  obtain ⟨hcont, hdir⟩ := mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')
  have hibp := starMixedFormConst_eq_sum_neg_secondDeriv L hL isDir k (starMixedOperatorLift ψ')
    hcont hdir (fun j hj ↦ starMixedOperatorLift_neumann0 ψ' hj)
    (starMixedOperatorLift_kirchhoff ψ') φ
  change _ = starMixedFormConst L hL isDir k
    ⟨WithLp.toLp 2 fun j : Fin N ↦ edgeH2ToH1 (L j) (starMixedOperatorLift ψ' j),
      starMixedOperatorLift_mem_starH1Mixed ψ'⟩ φ
  rw [hibp, inner_starL2_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starMixedStdOperator_apply_coe_eq, starH1HatToL2_apply, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real]

/-- **Variational-to-Strong `H²` Regularity Bridge (mixed boundary)**: if `u ∈ StarH1Mixed` and
`g ∈ StarL2 L` satisfy `a_k(u, φ) = ⟪g, φ⟫_{L²}` for all `φ ∈ StarH1Mixed` and `k j ≠ 0`, then
`starH1HatToL2 L u.1 ∈ D(A_mix)` and `A_mix u = g`. -/
theorem exists_mem_domain_starMixedStdOperator_eq_of_variational {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop) (k : Fin N → ℝ) (hk : ∀ j : Fin N, k j ≠ 0)
    (u : StarH1Mixed L hL isDir) (g : StarL2 L)
    (hvar : ∀ φ : StarH1Mixed L hL isDir,
      starMixedFormConst L hL isDir k u φ = ⟪g, starH1HatToL2 L φ.1⟫_ℝ) :
    ∃ hu : starH1HatToL2 L u.1 ∈ (starMixedStdOperator L hL isDir k).domain,
      starMixedStdOperator L hL isDir k ⟨starH1HatToL2 L u.1, hu⟩ = g := by
  classical
  have hsingle : ∀ (j : Fin N) (ψ : EdgeH1 (L j)),
      (WithLp.toLp 2 (fun i : Fin N ↦ if h : i = j then h ▸ ψ else 0)) ∈
        starH1MixedSubmodule L hL isDir →
      k j * ⟪edgeDerivL2 (L j) (u.1 j), edgeDerivL2 (L j) ψ⟫_ℝ =
        ⟪g j, edgeValueL2 (L j) ψ⟫_ℝ := fun j ψ hmem ↦ by
    let φh : StarH1Hat L := WithLp.toLp 2 (fun i : Fin N ↦ if h : i = j then h ▸ ψ else 0)
    have htest := hvar ⟨φh, hmem⟩
    rw [starMixedFormConst_apply, inner_starL2_eq_sum] at htest
    have hsum1 : (∑ i : Fin N, k i * ⟪edgeDerivL2 (L i) (u.1 i), edgeDerivL2 (L i) (φh i)⟫_ℝ) =
        k j * ⟪edgeDerivL2 (L j) (u.1 j), edgeDerivL2 (L j) ψ⟫_ℝ :=
      (Finset.sum_eq_single j (fun i _ hij ↦ by
        have hi0 : φh i = 0 := by simp [φh, hij]
        simp [hi0]) (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp [φh])
    have hsum2 : (∑ i : Fin N, ⟪g i, starH1HatToL2 L φh i⟫_ℝ) = ⟪g j, edgeValueL2 (L j) ψ⟫_ℝ :=
      (Finset.sum_eq_single j (fun i _ hij ↦ by
        have hi0 : φh i = 0 := by simp [φh, hij]
        simp [hi0]) (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp [φh])
    rwa [hsum1, hsum2] at htest
  have hmem_w1p0 : ∀ (j : Fin N) (ψ : EdgeH1 (L j)),
      ψ ∈ TauCeti.w1p0Submodule volume (edgeOpen (L j)) 2 →
      (WithLp.toLp 2 (fun i : Fin N ↦ if h : i = j then h ▸ ψ else 0)) ∈
        starH1MixedSubmodule L hL isDir := fun j ψ hψ ↦ by
    obtain ⟨h0, hL'⟩ := (mem_w1p0Submodule_edgeOpen_iff (hL j) ψ).mp hψ
    refine mem_starH1MixedSubmodule_iff.mpr ⟨fun i l ↦ ?_, fun i _ ↦ ?_⟩
    · have ht : ∀ m : Fin N, edgeTraceL (hL m)
          ((WithLp.toLp 2 (fun p : Fin N ↦ if h : p = j then h ▸ ψ else 0) :
            StarH1Hat L) m) = 0 := fun m ↦ by
        change edgeTraceL (hL m) (if h : m = j then h ▸ ψ else 0) = 0
        split_ifs with h <;> [subst h; simp]; exact hL'
      exact (ht i).trans (ht l).symm
    · change edgeTrace0 (hL i) (if h : i = j then h ▸ ψ else 0) = 0
      split_ifs with h <;> [subst h; simp]; exact h0
  have hedge : ∀ j : Fin N, ∃! Uj : EdgeH2 (L j), edgeH2ToH1 (L j) Uj = u.1 j := fun j ↦
    existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq (hL j) (u.1 j) ((k j)⁻¹ • g j)
      fun ψ hψ ↦ by rw [inner_smul_left, RCLike.conj_to_real,
        ← hsingle j ψ (hmem_w1p0 j ψ hψ), inv_mul_cancel_left₀ (hk j)]
  let U : StarH2Hat L := fun j ↦ (hedge j).choose
  have hU_eq : ∀ j : Fin N, edgeH2ToH1 (L j) (U j) = u.1 j := fun j ↦ (hedge j).choose_spec.1
  have hU_sec : ∀ j : Fin N, -(k j • edgeSecondDerivL2 (L j) (U j)) = g j := fun j ↦ by
    have hneg := neg_edgeSecondDerivL2_eq_of_forall_w1p0_inner_edgeDerivL2_eq (hL j)
      (U := U j) (g := (k j)⁻¹ • g j) fun ψ hψ ↦ by rw [hU_eq j, inner_smul_left,
        RCLike.conj_to_real, ← hsingle j ψ (hmem_w1p0 j ψ hψ), inv_mul_cancel_left₀ (hk j)]
    rw [neg_eq_iff_eq_neg] at hneg
    rw [hneg, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ (hk j), one_smul]
  have hU_neu : ∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j hj ↦ by
    let ψ : EdgeH1 (L j) := TauCeti.W1p.const 1 - (1 / L j) • TauCeti.W1p.intervalCoord
    have hψ0 : edgeTrace0 (hL j) ψ = 1 := by simp [ψ]
    have hψL : edgeTraceL (hL j) ψ = 0 := by simp [ψ, inv_mul_cancel₀ (hL j).ne']
    have hmem : (WithLp.toLp 2 (fun i : Fin N ↦ if h : i = j then h ▸ ψ else 0)) ∈
        starH1MixedSubmodule L hL isDir := mem_starH1MixedSubmodule_iff.mpr ⟨fun i l ↦ by
      have ht : ∀ m : Fin N, edgeTraceL (hL m) (if h : m = j then h ▸ ψ else 0) = 0 :=
        fun m ↦ by split_ifs with h <;> [subst h; simp]; exact hψL
      exact (ht i).trans (ht l).symm, fun i hi ↦ by
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      change edgeTrace0 (hL i) (if h : i = j then h ▸ ψ else 0) = 0; simp [hij]⟩
    have hibp := inner_edgeSecondDerivL2_eq (hL j) (U j) ψ
    rw [hU_eq j, hψ0, hψL, mul_zero, zero_sub, mul_one] at hibp
    have htest := hsingle j ψ hmem
    rw [← hU_sec j, inner_neg_left, inner_smul_left, RCLike.conj_to_real] at htest
    exact (mul_eq_zero.mp (by linarith [congrArg (k j * ·) hibp])).resolve_left (hk j)
  have hU_kirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0 := by
    let φh : StarH1Hat L := WithLp.toLp 2 (fun j : Fin N ↦ (1 / L j) • TauCeti.W1p.intervalCoord)
    have htest := hvar ⟨φh, mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ by
      have ht : ∀ l : Fin N, edgeTraceL (hL l) (φh l) = 1 := fun l ↦ by
        simp [φh, inv_mul_cancel₀ (hL l).ne']
      exact (ht i).trans (ht j).symm, fun j _ ↦ by simp [φh]⟩⟩
    rw [starMixedFormConst_apply, inner_starL2_eq_sum] at htest
    have hLhs : (∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (u.1 j), edgeDerivL2 (L j) (φh j)⟫_ℝ) =
        ∑ j : Fin N, k j * (edgeH2DerivTraceL (hL j) (U j) - (1 / L j) *
          ⟪edgeSecondDerivL2 (L j) (U j), edgeValueL2 (L j) TauCeti.W1p.intervalCoord⟫_ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hibp := inner_edgeSecondDerivL2_eq (hL j) (U j) (φh j)
      have htr0 : edgeTrace0 (hL j) (φh j) = 0 := by simp [φh]
      have htrL : edgeTraceL (hL j) (φh j) = 1 := by simp [φh, inv_mul_cancel₀ (hL j).ne']
      rw [hU_eq j, htr0, htrL, mul_zero, sub_zero, mul_one] at hibp
      have hval : edgeValueL2 (L j) (φh j) =
          (1 / L j) • edgeValueL2 (L j) TauCeti.W1p.intervalCoord := by simp [φh]
      rw [hval, inner_smul_right] at hibp; congr 1; linarith
    have hRhs : (∑ j : Fin N, ⟪g j, starH1HatToL2 L φh j⟫_ℝ) = ∑ j : Fin N, k j * (-((1 / L j) *
        ⟪edgeSecondDerivL2 (L j) (U j), edgeValueL2 (L j) TauCeti.W1p.intervalCoord⟫_ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hU_sec j, starH1HatToL2_apply,
        show φh j = (1 / L j) • TauCeti.W1p.intervalCoord from rfl, map_smul, inner_neg_left,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hLhs, hRhs] at htest
    have hdiff := sub_eq_zero.mpr htest
    rw [← Finset.sum_sub_distrib] at hdiff
    exact (hdiff.symm.trans (Finset.sum_congr rfl fun j _ ↦ by ring)).symm
  have hu_eq : starMixedH2HatToL2 L U = starH1HatToL2 L u.1 :=
    PiLp.ext fun j ↦ by simp [starMixedH2HatToL2_apply, hU_eq j]
  have hmem : starH1HatToL2 L u.1 ∈ (starMixedStdOperator L hL isDir k).domain :=
    hu_eq ▸ starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      ((PiLp.ext hU_eq : starMixedH2HatToH1Hat L U = u.1) ▸ u.2) hU_neu hU_kirch
  refine ⟨hmem, PiLp.ext fun j ↦ ?_⟩
  have hdom : (⟨starH1HatToL2 L u.1, hmem⟩ : (starMixedStdOperator L hL isDir k).domain) =
      ⟨starMixedH2HatToL2 L U, hu_eq.symm ▸ hmem⟩ := Subtype.ext hu_eq.symm
  rw [hdom, starMixedStdOperator_apply_of_lift, hU_sec j]

/-- `starMixedStdOperator` is formally self-adjoint on `StarL2 L`. -/
theorem isFormalAdjoint_starMixedStdOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) :
    (starMixedStdOperator L hL isDir k).IsFormalAdjoint
      (starMixedStdOperator L hL isDir k) := fun ψ φ ↦ by
  let φ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨φ.1, by rw [← starMixedStdOperator_domain]; exact φ.2⟩
  let ψ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨ψ.1, by rw [← starMixedStdOperator_domain]; exact ψ.2⟩
  let φH1 : StarH1Mixed L hL isDir :=
    ⟨starMixedH2HatToH1Hat L (starMixedOperatorLift φ'), starMixedOperatorLift_mem_starH1Mixed φ'⟩
  let ψH1 : StarH1Mixed L hL isDir :=
    ⟨starMixedH2HatToH1Hat L (starMixedOperatorLift ψ'), starMixedOperatorLift_mem_starH1Mixed ψ'⟩
  have h1 : ⟪starMixedStdOperator L hL isDir k ψ, (φ : StarL2 L)⟫_ℝ =
      starMixedFormConst L hL isDir k ψH1 φH1 := by
    rw [← starMixedH2HatToL2_starMixedOperatorLift φ', ← starH1HatToL2_starMixedH2HatToH1Hat]
    exact inner_starMixedStdOperator_eq_starMixedFormConst L hL isDir k ψ φH1
  have h2 : ⟪(ψ : StarL2 L), starMixedStdOperator L hL isDir k φ⟫_ℝ =
      starMixedFormConst L hL isDir k φH1 ψH1 := by
    rw [real_inner_comm, ← starMixedH2HatToL2_starMixedOperatorLift ψ',
      ← starH1HatToL2_starMixedH2HatToH1Hat]
    exact inner_starMixedStdOperator_eq_starMixedFormConst L hL isDir k φ ψH1
  exact h1.trans ((starMixedFormConst_symm L hL isDir k ψH1 φH1).trans h2.symm)

/-! ### Unconditional shifted $T$-coercivity, self-adjointness, and compact resolvent -/

private def starMixedH1SubtypeL {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) : StarH1Mixed L hL isDir →L[ℝ] StarH1Hat L :=
  LinearMap.mkContinuous (starH1MixedSubmodule L hL isDir).subtype 1 fun u ↦ by
    rw [one_mul, Submodule.coe_subtype, Submodule.norm_coe]

private theorem starMixedH1SubtypeL_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (u : StarH1Mixed L hL isDir) :
    starMixedH1SubtypeL L hL isDir u = u.1 := rfl

private def starMixedH1ToL2 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) : StarH1Mixed L hL isDir →L[ℝ] StarL2 L :=
  (starH1HatToL2 L).comp (starMixedH1SubtypeL L hL isDir)

private theorem norm_starMixedH1ToL2_le {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (u : StarH1Mixed L hL isDir) :
    ‖starMixedH1ToL2 L hL isDir u‖ ≤ ‖u‖ := by
  have hsq : ‖starMixedH1ToL2 L hL isDir u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [show ‖u‖ = ‖(u : StarH1Hat L)‖ from (Submodule.norm_coe u).symm]
    change ‖starH1HatToL2 L u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2
    rw [norm_starL2_sq_eq_sum, norm_starH1Hat_sq_eq_sum]
    exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using norm_edgeValueL2_le (u.1 j)) 2
  nlinarith [norm_nonneg (starMixedH1ToL2 L hL isDir u), norm_nonneg u]

private theorem norm_starH1Mixed_sq_le_of_traceL_zero {N : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) {isDir : Fin N → Prop} {LMax : ℝ} (hLMax : ∀ j : Fin N, L j ≤ LMax)
    (u : StarH1Mixed L hL isDir) (htr0 : ∀ j : Fin N, edgeTraceL (hL j) (u.1 j) = 0) :
    ‖u‖ ^ 2 ≤ (1 + LMax ^ 2) * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u.1 j)‖ ^ 2 := by
  rw [← Submodule.norm_coe u, norm_starH1Hat_sq_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (norm_edgeH1_sq_le_of_edgeTraceL_eq_zero (hL j) (htr0 j)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ (hL j).le (hLMax j) 2))
      (sq_nonneg _))

private def starMixedSignFlipHat {N : ℕ} (L k : Fin N → ℝ) : StarH1Hat L →L[ℝ] StarH1Hat L :=
  let _ := Classical.decPred (fun j : Fin N ↦ 0 < k j)
  (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeH1 (L j))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦
      (if 0 < k j then (1 : ℝ) else -1) • starH1HatProj L j)

private theorem starMixedSignFlipHat_apply {N : ℕ} (L k : Fin N → ℝ) (u : StarH1Hat L)
    (j : Fin N) : starMixedSignFlipHat L k u j = (if 0 < k j then (1 : ℝ) else -1) • u j := by
  classical
  simp only [starMixedSignFlipHat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private theorem starMixedSignFlipHat_inv {N : ℕ} (L k : Fin N → ℝ) (u : StarH1Hat L) :
    starMixedSignFlipHat L k (starMixedSignFlipHat L k u) = u := by
  classical
  refine PiLp.ext fun j ↦ ?_
  rw [starMixedSignFlipHat_apply, starMixedSignFlipHat_apply, smul_smul]; split_ifs <;> simp

private theorem norm_starMixedSignFlipHat {N : ℕ} (L k : Fin N → ℝ) (u : StarH1Hat L) :
    ‖starMixedSignFlipHat L k u‖ = ‖u‖ := by
  classical
  have hsq : ‖starMixedSignFlipHat L k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_starH1Hat_sq_eq_sum, norm_starH1Hat_sq_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [starMixedSignFlipHat_apply, norm_smul, Real.norm_eq_abs]; split_ifs <;> simp
  nlinarith [norm_nonneg (starMixedSignFlipHat L k u), norm_nonneg u]

private def starMixedVertexTrace {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (j₀ : Fin N) : StarH1Mixed L hL isDir →L[ℝ] ℝ :=
  (edgeTraceL (hL j₀)).comp ((starH1HatProj L j₀).comp (starMixedH1SubtypeL L hL isDir))

private theorem starMixedVertexTrace_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (j₀ : Fin N) (u : StarH1Mixed L hL isDir) :
    starMixedVertexTrace L hL isDir j₀ u = edgeTraceL (hL j₀) (u.1 j₀) := by
  simp [starMixedVertexTrace, starMixedH1SubtypeL_apply]

private def starMixedProjZeroTrace {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (j₀ : Fin N) :
    StarH1Mixed L hL isDir →L[ℝ] StarH1Mixed L hL isDir :=
  ContinuousLinearMap.id ℝ _ -
    (starMixedVertexTrace L hL isDir j₀).smulRight (starMixedHarmonicState L hL isDir)

private theorem starMixedProjZeroTrace_trace {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {isDir : Fin N → Prop} [DecidablePred isDir] (j₀ j : Fin N) (u : StarH1Mixed L hL isDir) :
    edgeTraceL (hL j) ((starMixedProjZeroTrace L hL isDir j₀ u).1 j) = 0 := by
  let e := starMixedHarmonicState L hL isDir
  obtain ⟨huL, _⟩ := mem_starH1MixedSubmodule_iff.mp u.2
  obtain ⟨heL, _⟩ := mem_starH1MixedSubmodule_iff.mp e.2
  change edgeTraceL (hL j) ((u - starMixedVertexTrace L hL isDir j₀ u • e).1 j) = 0
  rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, PiLp.sub_apply, PiLp.smul_apply, map_sub,
    map_smul, smul_eq_mul, starMixedVertexTrace_apply, huL j j₀, heL j j₀,
    edgeTraceL_starMixedHarmonicState, mul_one, sub_self]

private def starMixedSignFlipZero {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) (j₀ : Fin N) :
    StarH1Mixed L hL isDir →L[ℝ] StarH1Mixed L hL isDir :=
  let P₀ := starMixedProjZeroTrace L hL isDir j₀
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨starMixedSignFlipHat L k (P₀ u).1, by
        obtain ⟨_, hdir⟩ := mem_starH1MixedSubmodule_iff.mp (P₀ u).2
        refine mem_starH1MixedSubmodule_iff.mpr ⟨fun i l ↦ ?_, fun j hj ↦ ?_⟩
        · rw [starMixedSignFlipHat_apply, starMixedSignFlipHat_apply, map_smul, map_smul,
            starMixedProjZeroTrace_trace, starMixedProjZeroTrace_trace, smul_zero, smul_zero]
        · rw [starMixedSignFlipHat_apply, map_smul, hdir j hj, smul_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [map_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [map_smul] }
    ‖P₀‖ fun u ↦ by
      change ‖starMixedSignFlipHat L k (P₀ u).1‖ ≤ ‖P₀‖ * ‖u‖
      rw [norm_starMixedSignFlipHat, Submodule.norm_coe]; exact P₀.le_opNorm u

private def starMixedShiftedTMap {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) (j₀ : Fin N) (sΔ : ℝ) :
    StarH1Mixed L hL isDir →L[ℝ] StarH1Mixed L hL isDir :=
  starMixedSignFlipZero L hL isDir k j₀ +
    (sΔ • starMixedVertexTrace L hL isDir j₀).smulRight (starMixedHarmonicState L hL isDir)

private theorem starMixedShiftedTMap_inv {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) (j₀ : Fin N)
    {sΔ : ℝ} (hsΔ : sΔ ^ 2 = 1) (u : StarH1Mixed L hL isDir) :
    starMixedShiftedTMap L hL isDir k j₀ sΔ
      (starMixedShiftedTMap L hL isDir k j₀ sΔ u) = u := by
  let P₀ := starMixedProjZeroTrace L hL isDir j₀
  let S₀ := starMixedSignFlipZero L hL isDir k j₀
  let vTr := starMixedVertexTrace L hL isDir j₀
  let TMap := starMixedShiftedTMap L hL isDir k j₀ sΔ
  have hT_app : ∀ x, TMap x = S₀ x + (sΔ * vTr x) • starMixedHarmonicState L hL isDir :=
    fun x ↦ by simp only [TMap, starMixedShiftedTMap, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]; rfl
  have hv_harm : starMixedVertexTrace L hL isDir j₀ (starMixedHarmonicState L hL isDir) = 1 := by
    rw [starMixedVertexTrace_apply, edgeTraceL_starMixedHarmonicState]
  have hv_S₀ : ∀ x, vTr (S₀ x) = 0 := fun x ↦ by
    dsimp [vTr, S₀]
    rw [starMixedVertexTrace_apply, show (starMixedSignFlipZero L hL isDir k j₀ x).1 =
      starMixedSignFlipHat L k (P₀ x).1 from rfl, starMixedSignFlipHat_apply, map_smul,
      starMixedProjZeroTrace_trace, smul_zero]
  have hvTu : vTr (TMap u) = sΔ * vTr u := by
    rw [hT_app, map_add, hv_S₀, zero_add, map_smul, smul_eq_mul]; dsimp [vTr]; rw [hv_harm, mul_one]
  have hP₀T : P₀ (TMap u) = S₀ u := by
    have hP₀S₀ : P₀ (S₀ u) = S₀ u := by
      change S₀ u - vTr (S₀ u) • _ = S₀ u; rw [hv_S₀, zero_smul, sub_zero]
    rw [hT_app, map_add, hP₀S₀, map_smul]
    simp only [P₀, starMixedProjZeroTrace, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, hv_harm, one_smul, sub_self, smul_zero, add_zero]
  have hS₀T : S₀ (TMap u) = P₀ u := Subtype.ext <| by
    change starMixedSignFlipHat L k (P₀ (TMap u)).1 = (P₀ u).1
    rw [hP₀T]; exact starMixedSignFlipHat_inv L k (P₀ u).1
  rw [hT_app, hS₀T, hvTu, ← mul_assoc, ← sq, hsΔ, one_mul]
  change (u - vTr u • _) + vTr u • _ = u; rw [sub_add_cancel]

private lemma shifted_coercivity_algebra {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (a : E →L[ℝ] E →L[ℝ] ℝ) (ι : E →L[ℝ] F)
    {μ sΔ S c₁ ε c₀ c : ℝ} {u u₀ s₀ e Tu : E}
    (hι_le : ∀ x : E, ‖ι x‖ ≤ ‖x‖) (hsΔ_sq : sΔ ^ 2 = 1) (hsΔ_abs : |sΔ| = 1)
    (hsΔ_S : 0 ≤ sΔ * S) (hc₁_pos : 0 < c₁) (hε_eq : ε = c₁ / 8) (hμ_eq : μ = -(sΔ * ε))
    (hc₀_1 : 2 * c₀ ≤ 3 * c₁ / 8) (hc₀_2 : 2 * c₀ * ‖e‖ ^ 2 ≤ (3 * c₁ / 32) * ‖ι e‖ ^ 2)
    (hc₀_nn : 0 ≤ c₀) (hu_eq : u = u₀ + c • e) (hTu_eq : Tu = s₀ + (sΔ * c) • e)
    (ha_u₀_e : a u₀ e = 0) (ha_e_s₀ : a e s₀ = 0) (ha_e_e : a e e = S)
    (ha_u₀_s₀ : c₁ * ‖u₀‖ ^ 2 ≤ a u₀ s₀) (hs₀_norm : ‖s₀‖ = ‖u₀‖) :
    c₀ * ‖u‖ ^ 2 ≤ shiftedBilinearForm a ι μ u Tu := by
  subst hε_eq
  have hε_pos : 0 < c₁ / 8 := by positivity
  have hμ_abs : |μ| = c₁ / 8 := by
    rw [hμ_eq, abs_neg, abs_mul, hsΔ_abs, one_mul, abs_of_pos hε_pos]
  have ha_val : a u Tu = a u₀ s₀ + (sΔ * S) * c ^ 2 := by
    simp only [hu_eq, hTu_eq, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      ha_u₀_e, ha_e_s₀, ha_e_e]; ring
  have hι_val : ⟪ι u, ι Tu⟫_ℝ = ⟪ι u₀, ι s₀⟫_ℝ + (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ +
      c * ⟪ι e, ι s₀⟫_ℝ + (sΔ * c ^ 2) * ‖ι e‖ ^ 2 := by
    rw [hu_eq, hTu_eq, map_add, map_smul, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
  have hB_expand : shiftedBilinearForm a ι μ u Tu = a u₀ s₀ +
      (sΔ * S + (c₁ / 8) * ‖ι e‖ ^ 2) * c ^ 2 - μ * ⟪ι u₀, ι s₀⟫_ℝ -
      μ * (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ - μ * c * ⟪ι e, ι s₀⟫_ℝ := by
    rw [shiftedBilinearForm_apply, ha_val, hι_val]
    have hμs : -(μ * ((sΔ * c ^ 2) * ‖ι e‖ ^ 2)) = (c₁ / 8) * ‖ι e‖ ^ 2 * c ^ 2 := by
      rw [hμ_eq]; linear_combination ((c₁ / 8) * c ^ 2 * ‖ι e‖ ^ 2) * hsΔ_sq
    linear_combination hμs
  have hterm1 : |μ * ⟪ι u₀, ι s₀⟫_ℝ| ≤ (c₁ / 8) * ‖u₀‖ ^ 2 := by
    rw [abs_mul, hμ_abs]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hι_le u₀) (hι_le s₀) (norm_nonneg _) (norm_nonneg _)))
      hε_pos.le).trans_eq (by rw [hs₀_norm, sq])
  have hterm2 : |μ * (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ| ≤ (c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖ := by
    rw [abs_mul, abs_mul, abs_mul, hμ_abs, hsΔ_abs, one_mul]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hι_le u₀) (norm_nonneg _))) (by positivity)).trans_eq
      (by ring)
  have hterm3 : |μ * c * ⟪ι e, ι s₀⟫_ℝ| ≤ (c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖ := by
    rw [abs_mul, abs_mul, hμ_abs]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hι_le s₀) (norm_nonneg _))) (by positivity)).trans_eq
      (by rw [hs₀_norm]; ring)
  have hsq' : (c₁ / 4) * |c| * ‖u₀‖ * ‖ι e‖ ≤
      (c₁ / 2) * ‖u₀‖ ^ 2 + (c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) := by
    have h := mul_nonneg hc₁_pos.le (sq_nonneg (4 * ‖u₀‖ - |c| * ‖ι e‖))
    rw [show c₁ * (4 * ‖u₀‖ - |c| * ‖ι e‖) ^ 2 = 16 * (c₁ * ‖u₀‖ ^ 2) -
      32 * ((c₁ / 4) * |c| * ‖u₀‖ * ‖ι e‖) + c₁ * (|c| ^ 2 * ‖ι e‖ ^ 2) by ring, sq_abs c] at h
    linarith
  have hlower : (3 * c₁ / 8) * ‖u₀‖ ^ 2 + (3 * c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) ≤
      shiftedBilinearForm a ι μ u Tu := by
    rw [hB_expand]; linarith [ha_u₀_s₀, (abs_le.mp hterm1).2, (abs_le.mp hterm2).2,
      (abs_le.mp hterm3).2, mul_nonneg hsΔ_S (sq_nonneg c), hsq']
  have hu_norm_sq : ‖u‖ ^ 2 ≤ 2 * ‖u₀‖ ^ 2 + 2 * (c ^ 2 * ‖e‖ ^ 2) := by
    have htri : ‖u‖ ≤ ‖u₀‖ + |c| * ‖e‖ := by
      rw [hu_eq]; exact (norm_add_le u₀ (c • e)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    nlinarith [pow_le_pow_left₀ (norm_nonneg u) htri 2, sq_nonneg (‖u₀‖ - |c| * ‖e‖), sq_abs c]
  calc c₀ * ‖u‖ ^ 2 ≤ (2 * c₀) * ‖u₀‖ ^ 2 + (2 * c₀ * ‖e‖ ^ 2) * c ^ 2 :=
        (mul_le_mul_of_nonneg_left hu_norm_sq hc₀_nn).trans_eq (by ring)
    _ ≤ (3 * c₁ / 8) * ‖u₀‖ ^ 2 + (3 * c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hc₀_1 (sq_nonneg ‖u₀‖),
          mul_le_mul_of_nonneg_right hc₀_2 (sq_nonneg c)]
    _ ≤ shiftedBilinearForm a ι μ u Tu := hlower

private theorem exists_mu_isTCoercive_starMixedShiftedForm {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop) (hDir : ∃ j₀ : Fin N, isDir j₀)
    {k : Fin N → ℝ} (hk : ∀ j : Fin N, k j ≠ 0) :
    ∃ μ : ℝ, IsTCoercive
      (shiftedBilinearForm (starMixedFormConst L hL isDir k) (starMixedH1ToL2 L hL isDir) μ) := by
  classical
  obtain ⟨j₀, _⟩ := hDir
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by intro h; subst h; exact j₀.elim0)
  let ι := starMixedH1ToL2 L hL isDir
  let a := starMixedFormConst L hL isDir k
  let e := starMixedHarmonicState L hL isDir
  have he_norm_pos : 0 < ‖ι e‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
    starMixedHarmonicState_ne_zero hN L hL isDir
      (Subtype.ext (starH1HatToL2_injective L (h0.trans (map_zero _).symm))))
  let S : ℝ := ∑ j : Fin N, if isDir j then k j / L j else 0
  let sΔ : ℝ := if 0 ≤ S then 1 else -1
  have hsΔ_sq : sΔ ^ 2 = 1 := by dsimp [sΔ]; split_ifs <;> norm_num
  have hsΔ_abs : |sΔ| = 1 := by dsimp [sΔ]; split_ifs <;> norm_num
  have hsΔ_S : 0 ≤ sΔ * S := by dsimp [sΔ]; split_ifs with hS <;> linarith
  let TMap := starMixedShiftedTMap L hL isDir k j₀ sΔ
  let T : StarH1Mixed L hL isDir ≃L[ℝ] StarH1Mixed L hL isDir :=
    ContinuousLinearEquiv.equivOfInverse TMap TMap
      (starMixedShiftedTMap_inv hL isDir k j₀ hsΔ_sq)
      (starMixedShiftedTMap_inv hL isDir k j₀ hsΔ_sq)
  have hU_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  let kMin : ℝ := Finset.univ.inf' hU_ne (fun j ↦ |k j|)
  have hkMin_pos : 0 < kMin := (Finset.lt_inf'_iff hU_ne).mpr fun j _ ↦ abs_pos.mpr (hk j)
  let LMax : ℝ := Finset.univ.sup' hU_ne L
  have hL_le : ∀ j : Fin N, L j ≤ LMax := fun j ↦ Finset.le_sup' L (Finset.mem_univ j)
  let c₁ : ℝ := kMin / (1 + LMax ^ 2)
  have hc₁_pos : 0 < c₁ := div_pos hkMin_pos (by positivity)
  have he_h1_pos : 0 < ‖e‖ ^ 2 := lt_of_lt_of_le he_norm_pos
    (pow_le_pow_left₀ (norm_nonneg _) (norm_starMixedH1ToL2_le L hL isDir e) 2)
  let c₀ : ℝ := min (3 * c₁ / 16) (3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨-(sΔ * (c₁ / 8)), IsTCoercive.of_apply_right T hc₀_pos fun u ↦ ?_⟩
  let P₀ := starMixedProjZeroTrace L hL isDir j₀
  let S₀ := starMixedSignFlipZero L hL isDir k j₀
  let vTr := starMixedVertexTrace L hL isDir j₀
  have hv_S₀ : vTr (S₀ u) = 0 := by
    dsimp [vTr, S₀]; rw [starMixedVertexTrace_apply,
      show (starMixedSignFlipZero L hL isDir k j₀ u).1 = starMixedSignFlipHat L k (P₀ u).1
      from rfl, starMixedSignFlipHat_apply, map_smul, starMixedProjZeroTrace_trace, smul_zero]
  have ha_u₀_S₀ : c₁ * ‖P₀ u‖ ^ 2 ≤ a (P₀ u) (S₀ u) := by
    have hform : a (P₀ u) (S₀ u) =
        ∑ j : Fin N, |k j| * ‖edgeDerivL2 (L j) ((P₀ u).1 j)‖ ^ 2 := by
      simp only [a, starMixedFormConst_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change k j * ⟪edgeDerivL2 (L j) ((P₀ u).1 j), edgeDerivL2 (L j) ((S₀ u).1 j)⟫_ℝ = _
      rw [show (S₀ u).1 = starMixedSignFlipHat L k (P₀ u).1 from rfl,
        starMixedSignFlipHat_apply, map_smul, inner_smul_right, real_inner_self_eq_norm_sq,
        ← mul_assoc]
      congr 1; split_ifs with h
      · rw [abs_of_pos h, mul_one]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (hk j))]; ring
    have hpoinc := norm_starH1Mixed_sq_le_of_traceL_zero hL hL_le (P₀ u)
      (fun j ↦ starMixedProjZeroTrace_trace hL j₀ j u)
    have hden_pos : (0 : ℝ) < 1 + LMax ^ 2 := by positivity
    calc c₁ * ‖P₀ u‖ ^ 2
        ≤ kMin * ∑ j : Fin N, ‖edgeDerivL2 (L j) ((P₀ u).1 j)‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left hpoinc hc₁_pos.le).trans_eq
            (by dsimp [c₁]; field_simp [hden_pos.ne'])
      _ ≤ a (P₀ u) (S₀ u) := by
          rw [hform, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (Finset.inf'_le (fun i ↦ |k i|) (Finset.mem_univ j)) (sq_nonneg _)
  have hc₀_1 : 2 * c₀ ≤ 3 * c₁ / 8 :=
    by linarith [min_le_left (3 * c₁ / 16) (3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2))]
  have hc₀_2 : 2 * c₀ * ‖e‖ ^ 2 ≤ (3 * c₁ / 32) * ‖ι e‖ ^ 2 := by
    have he1 : ‖e‖ ≠ 0 := fun h ↦ by
      rw [h, zero_pow two_ne_zero] at he_h1_pos; exact lt_irrefl 0 he_h1_pos
    have hmul := mul_le_mul_of_nonneg_right
      (min_le_right (3 * c₁ / 16) (3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2))) he_h1_pos.le
    rw [show 3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2) * ‖e‖ ^ 2 = (3 * c₁ / 64) * ‖ι e‖ ^ 2 by
      field_simp [he1]] at hmul
    linarith
  exact shifted_coercivity_algebra a ι (norm_starMixedH1ToL2_le L hL isDir) hsΔ_sq hsΔ_abs hsΔ_S
    hc₁_pos rfl rfl hc₀_1 hc₀_2 hc₀_pos.le
    (by change u = (u - vTr u • e) + vTr u • e; rw [sub_add_cancel])
    (by simp [T, TMap, starMixedShiftedTMap, ContinuousLinearMap.smulRight_apply, S₀, vTr, e])
    ((starMixedFormConst_symm L hL isDir k (P₀ u) e).trans (by
      rw [starMixedFormConst_harmonicState_left L hL isDir k j₀ (P₀ u),
        starMixedProjZeroTrace_trace, mul_zero]))
    (by rw [starMixedFormConst_harmonicState_left L hL isDir k j₀ (S₀ u),
      ← starMixedVertexTrace_apply, hv_S₀, mul_zero])
    (by rw [starMixedFormConst_harmonicState_left L hL isDir k j₀ e,
      edgeTraceL_starMixedHarmonicState, mul_one])
    ha_u₀_S₀ (by change ‖(S₀ u).1‖ = ‖(P₀ u).1‖; exact norm_starMixedSignFlipHat L k (P₀ u).1)

/-- Unconditional existence of a compact real resolvent operator for `starMixedStdOperator`. -/
theorem exists_isResolventAt_isCompactOperator_starMixedStdOperator {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop) (hDir : ∃ j₀ : Fin N, isDir j₀)
    {k : Fin N → ℝ} (hk : ∀ j : Fin N, k j ≠ 0) :
    ∃ (μ : ℝ) (R : StarL2 L →L[ℝ] StarL2 L),
      (starMixedStdOperator L hL isDir k).IsResolventAt μ R ∧ IsCompactOperator R := by
  obtain ⟨μ, hT⟩ := exists_mu_isTCoercive_starMixedShiftedForm L hL isDir hDir hk
  refine ⟨μ, tCoerciveResolventCLM hT, isResolventAt_tCoerciveResolventCLM
      (isFormalAdjoint_starMixedStdOperator L hL isDir k) ?_ hT,
    isCompactOperator_tCoerciveResolventCLM hT
      ((isCompactOperator_starH1HatToL2 hL).comp_clm (starMixedH1SubtypeL L hL isDir))⟩
  intro u g hsol
  have hvar : ∀ φ : StarH1Mixed L hL isDir, starMixedFormConst L hL isDir k u φ =
      ⟪g + μ • starMixedH1ToL2 L hL isDir u, starH1HatToL2 L φ.1⟫_ℝ := fun φ ↦ by
    have hφ := hsol φ
    change starMixedFormConst L hL isDir k u φ -
      μ * ⟪starH1HatToL2 L u.1, starH1HatToL2 L φ.1⟫_ℝ = ⟪g, starH1HatToL2 L φ.1⟫_ℝ at hφ
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    change _ = ⟪g, starH1HatToL2 L φ.1⟫_ℝ + μ * ⟪starH1HatToL2 L u.1, starH1HatToL2 L φ.1⟫_ℝ
    linarith
  obtain ⟨hu, hAu⟩ := exists_mem_domain_starMixedStdOperator_eq_of_variational L hL isDir k hk u
    (g + μ • starMixedH1ToL2 L hL isDir u) hvar
  refine ⟨hu, ?_⟩; change starMixedStdOperator L hL isDir k ⟨starH1HatToL2 L u.1, hu⟩ - _ = _
  rw [hAu]; change (g + μ • starH1HatToL2 L u.1) - μ • starH1HatToL2 L u.1 = g
  rw [add_sub_cancel_right]

/-- Unconditional self-adjointness and compact resolvent of `starMixedStdOperator`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_starMixedStdOperator {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop) (hDir : ∃ j₀ : Fin N, isDir j₀)
    {k : Fin N → ℝ} (hk : ∀ j : Fin N, k j ≠ 0) :
    IsSelfAdjoint (starMixedStdOperator L hL isDir k) ∧
      (starMixedStdOperator L hL isDir k).HasCompactResolvent := by
  obtain ⟨μ, R, hR, hcomp⟩ :=
    exists_isResolventAt_isCompactOperator_starMixedStdOperator L hL isDir hDir hk
  exact ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt
      (isFormalAdjoint_starMixedStdOperator L hL isDir k) hR,
    hasCompactResolvent_of_isResolventAt hR hcomp⟩

private lemma exists_isStarMixedDirEdge {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg) :
    ∃ j₀ : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j₀ := by
  rcases Nat.eq_zero_or_pos NdPos with rfl | h1
  · exact ⟨⟨NnPos, by omega⟩,
      isStarMixedDirEdge_iff.mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  · exact ⟨⟨0, by omega⟩, isStarMixedDirEdge_iff.mpr (Or.inl h1)⟩

private lemma starMixedConductivity_ne_zero {N NdPos NnPos : ℕ} {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (j : Fin N) :
    starMixedConductivity NdPos NnPos kMinus j ≠ 0 := by
  dsimp [starMixedConductivity]; split_ifs <;> [exact one_ne_zero; exact hkM]

/-- Two-phase specialization of self-adjointness and compact resolvent for
`starMixedStdOperator` with `1 ≤ NdPos + NdNeg` and `kMinus < 0`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_starMixedStdOperator_twoPhase
    {N NdPos NnPos NdNeg NnNeg : ℕ} (hN : NdPos + NnPos + NdNeg + NnNeg = N)
    (hDir : 1 ≤ NdPos + NdNeg) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ}
    (hkM : kMinus < 0) :
    IsSelfAdjoint (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)) ∧
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).HasCompactResolvent :=
  isSelfAdjoint_and_hasCompactResolvent_starMixedStdOperator L hL
    (isStarMixedDirEdge NdPos NnPos NdNeg) (exists_isStarMixedDirEdge hN hDir)
    (starMixedConductivity_ne_zero hkM.ne)

/-! ### Asymmetry of `Ã_mix` (mixed Remark 5.2 analog) -/

/-- Mixed Remark 5.2 analog: whenever two edges carry distinct conductivities `k j₁ ≠ k j₂`,
there exist `ψ, φ ∈ D(Ã_mix)` with `⟪Ã_mix ψ, φ⟫_{L²} ≠ ⟪ψ, Ã_mix φ⟫_{L²}`. -/
theorem exists_inner_starMixedAltOperator_ne {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (j₁ j₂ : Fin N) (hne : k j₁ ≠ k j₂) :
    ∃ ψ φ : (starMixedAltOperator L hL isDir k).domain,
      ⟪starMixedAltOperator L hL isDir k ψ, (φ : StarL2 L)⟫_ℝ ≠
        ⟪(ψ : StarL2 L), starMixedAltOperator L hL isDir k φ⟫_ℝ := by
  classical
  have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg k h)
  let f : ∀ j : Fin N, EdgeH2 (L j) := fun j ↦
    if isDir j then L j • w22Sin (hL j) (Real.pi / L j)
    else (2 * L j) • w22CosSub (hL j) (Real.pi / (2 * L j)) 0
  let U : StarH2Hat L := fun j ↦
    if j = j₁ then k j₂ • f j else if j = j₂ then (-(k j₁)) • f j else 0
  let V : StarH2Hat L := fun j ↦
    if isDir j then w22Sin (hL j) (Real.pi / (2 * L j)) else w22Affine (hL j) 0 1
  have hf_trL : ∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (f j)) = 0 := fun j ↦ by
    have hLj := (hL j).ne'; dsimp [f]; split_ifs
    · rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, div_mul_cancel₀ _ hLj,
        Real.sin_pi, smul_zero]
    · rw [map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub, sub_zero,
        show Real.pi / (2 * L j) * L j = Real.pi / 2 by field_simp [hLj],
        Real.cos_pi_div_two, smul_zero]
  have hf_dtrL : ∀ j : Fin N, edgeH2DerivTraceL (hL j) (f j) = -Real.pi := fun j ↦ by
    have hLj := (hL j).ne'; dsimp [f]; split_ifs
    · rw [map_smul, edgeH2DerivTraceL_w22Sin, div_mul_cancel₀ _ hLj, Real.cos_pi, smul_eq_mul]
      field_simp [hLj]
    · rw [map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero,
        show Real.pi / (2 * L j) * L j = Real.pi / 2 by field_simp [hLj],
        Real.sin_pi_div_two, smul_eq_mul]
      field_simp [hLj]
  have hf_dir : ∀ j : Fin N, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (f j)) = 0 :=
    fun j hj ↦ by
      dsimp [f]
      rw [ite_eq_left hj, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
  have hf_neu : ∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (f j) = 0 := fun j hj ↦ by
    dsimp [f]; rw [ite_eq_right hj, map_smul, edgeH2DerivTrace0_w22CosSub, mul_zero,
      Real.sin_zero, mul_zero, smul_zero]
  have hU_trL : ∀ j, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    dsimp [U]; split_ifs <;> simp [hf_trL j]
  have hU_dir : ∀ j, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j hj ↦ by
    dsimp [U]; split_ifs <;> simp [hf_dir j hj]
  have hU_neu : ∀ j, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j hj ↦ by
    dsimp [U]; split_ifs <;> simp [hf_neu j hj]
  have hU_dtrL : ∀ j : Fin N, edgeH2DerivTraceL (hL j) (U j) =
      if j = j₁ then -(k j₂ * Real.pi) else if j = j₂ then k j₁ * Real.pi else 0 := fun j ↦ by
    dsimp [U]; split_ifs <;> simp [hf_dtrL j]
  have hU_mem : starMixedH2HatToL2 L U ∈ (starMixedAltOperator L hL isDir k).domain := by
    refine starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ (hU_trL i).trans (hU_trL j).symm, hU_dir⟩)
      hU_neu ?_
    simp_rw [hU_dtrL]
    exact (Finset.sum_eq_add j₁ j₂ hjne (fun j _ h12 ↦ by simp [h12.1, h12.2])
      (fun h ↦ absurd (Finset.mem_univ j₁) h) (fun h ↦ absurd (Finset.mem_univ j₂) h)).trans
      (by simp [hjne.symm]; ring)
  have hV_trL : ∀ j, edgeTraceL (hL j) (edgeH2ToH1 (L j) (V j)) = 1 := fun j ↦ by
    have hLj := (hL j).ne'; dsimp [V]; split_ifs
    · rw [edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
        show Real.pi / (2 * L j) * L j = Real.pi / 2 by field_simp [hLj], Real.sin_pi_div_two]
    · rw [edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, zero_mul, zero_add]
  have hV_dir : ∀ j, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (V j)) = 0 := fun j hj ↦ by
    dsimp [V]; rw [ite_eq_left hj, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin]
  have hV_neu : ∀ j, ¬ isDir j → edgeH2DerivTrace0 (hL j) (V j) = 0 := fun j hj ↦ by
    dsimp [V]; rw [ite_eq_right hj, edgeH2DerivTrace0_w22Affine]
  have hV_dtrL : ∀ j, edgeH2DerivTraceL (hL j) (V j) = 0 := fun j ↦ by
    have hLj := (hL j).ne'; dsimp [V]; split_ifs
    · rw [edgeH2DerivTraceL_w22Sin,
        show Real.pi / (2 * L j) * L j = Real.pi / 2 by field_simp [hLj],
        Real.cos_pi_div_two, mul_zero]
    · rw [edgeH2DerivTraceL_w22Affine]
  have hV_mem : starMixedH2HatToL2 L V ∈ (starMixedAltOperator L hL isDir k).domain :=
    starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ (hV_trL i).trans (hV_trL j).symm, hV_dir⟩)
      hV_neu (by simp [hV_dtrL])
  refine ⟨⟨starMixedH2HatToL2 L U, hU_mem⟩, ⟨starMixedH2HatToL2 L V, hV_mem⟩, ?_⟩
  have hdiff : ⟪starMixedAltOperator L hL isDir k ⟨starMixedH2HatToL2 L U, hU_mem⟩,
      (⟨starMixedH2HatToL2 L V, hV_mem⟩ : (starMixedAltOperator L hL isDir k).domain)⟫_ℝ -
      ⟪(⟨starMixedH2HatToL2 L U, hU_mem⟩ : (starMixedAltOperator L hL isDir k).domain).1,
        starMixedAltOperator L hL isDir k ⟨starMixedH2HatToL2 L V, hV_mem⟩⟫_ℝ =
      (k j₂ - k j₁) * Real.pi := by
    rw [inner_starL2_eq_sum, inner_starL2_eq_sum, ← Finset.sum_sub_distrib]
    have hedge : ∀ j : Fin N,
        ⟪starMixedAltOperator L hL isDir k ⟨starMixedH2HatToL2 L U, hU_mem⟩ j,
            (starMixedH2HatToL2 L V) j⟫_ℝ -
          ⟪(starMixedH2HatToL2 L U) j,
            starMixedAltOperator L hL isDir k ⟨starMixedH2HatToL2 L V, hV_mem⟩ j⟫_ℝ =
        -(edgeH2DerivTraceL (hL j) (U j)) := fun j ↦ by
      have hp1 : edgeH2DerivTrace0 (hL j) (U j) * edgeTrace0 (hL j) (edgeH2ToH1 (L j) (V j)) =
          0 := by by_cases hj : isDir j <;> [rw [hV_dir j hj, mul_zero]; rw [hU_neu j hj, zero_mul]]
      have hp2 : edgeH2DerivTrace0 (hL j) (V j) * edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) =
          0 := by by_cases hj : isDir j <;> [rw [hU_dir j hj, mul_zero]; rw [hV_neu j hj, zero_mul]]
      rw [starMixedAltOperator_apply_of_lift, starMixedAltOperator_apply_of_lift]
      change ⟪-edgeSecondDerivL2 (L j) (U j), edgeValueL2 (L j) (edgeH2ToH1 (L j) (V j))⟫_ℝ -
          ⟪edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)), -edgeSecondDerivL2 (L j) (V j)⟫_ℝ = _
      rw [inner_neg_left, inner_neg_right,
        real_inner_comm (edgeSecondDerivL2 (L j) (V j))
          (edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))),
        inner_edgeSecondDerivL2_eq (hL j) (U j) (edgeH2ToH1 (L j) (V j)),
        inner_edgeSecondDerivL2_eq (hL j) (V j) (edgeH2ToH1 (L j) (U j)),
        hp1, hp2, hV_trL j, hU_trL j, hV_dtrL j,
        real_inner_comm (edgeDerivL2 (L j) (edgeH2ToH1 (L j) (U j)))]; ring
    simp_rw [hedge, hU_dtrL]
    exact (Finset.sum_eq_add j₁ j₂ hjne (fun j _ h12 ↦ by simp [h12.1, h12.2])
      (fun h ↦ absurd (Finset.mem_univ j₁) h) (fun h ↦ absurd (Finset.mem_univ j₂) h)).trans
      (by simp [hjne.symm]; ring)
  intro heq; rw [heq, sub_self] at hdiff
  exact mul_ne_zero (sub_ne_zero.mpr hne.symm) Real.pi_ne_zero hdiff.symm

/-- `starMixedAltOperator` fails to be formally self-adjoint whenever two edges carry distinct
conductivities. -/
theorem not_isFormalAdjoint_starMixedAltOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (j₁ j₂ : Fin N) (hne : k j₁ ≠ k j₂) :
    ¬ (starMixedAltOperator L hL isDir k).IsFormalAdjoint
        (starMixedAltOperator L hL isDir k) := fun hsym ↦
  let ⟨ψ, φ, hne'⟩ := exists_inner_starMixedAltOperator_ne L hL isDir k j₁ j₂ hne
  hne' (hsym ψ φ)

/-- Two-phase specialization of Remark 5.2 asymmetry for `starMixedAltOperator` when
`1 ≤ NdPos + NnPos`, `NdPos + NnPos < N`, and `kMinus ≠ 1`. -/
theorem not_isFormalAdjoint_starMixedAltOperator_twoPhase {N NdPos NnPos : ℕ}
    (hPos : 1 ≤ NdPos + NnPos) (hNeg : NdPos + NnPos < N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ¬ (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus)).IsFormalAdjoint
        (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus)) := by
  let j₁ : Fin N := ⟨0, lt_of_lt_of_le hPos hNeg.le⟩
  let j₂ : Fin N := ⟨NdPos + NnPos, hNeg⟩
  have hk1' : starMixedConductivity NdPos NnPos kMinus j₁ ≠
      starMixedConductivity NdPos NnPos kMinus j₂ := by
    have h1 : j₁.val < NdPos + NnPos := hPos
    have h2 : ¬ j₂.val < NdPos + NnPos := by simp [j₂]
    simp only [starMixedConductivity_apply, h1, ↓reduceIte, h2]; exact hk1.symm
  exact not_isFormalAdjoint_starMixedAltOperator L hL isDir
    (starMixedConductivity NdPos NnPos kMinus) j₁ j₂ hk1'

/-! ### Section 6.1: Equilateral (`L = 1`) group subspaces and antisymmetric families -/

/-- Positive-phase Dirichlet group `G₁` (`j < NdPos`). -/
@[expose] def isStarMixedPosDir (NdPos : ℕ) {N : ℕ} (j : Fin N) : Prop := j.val < NdPos
theorem isStarMixedPosDir_iff (NdPos : ℕ) {N : ℕ} (j : Fin N) :
    isStarMixedPosDir NdPos j ↔ j.val < NdPos := Iff.rfl
/-- Positive-phase Neumann group `G₂` (`NdPos ≤ j < NdPos + NnPos`). -/
@[expose] def isStarMixedPosNeu (NdPos NnPos : ℕ) {N : ℕ} (j : Fin N) : Prop :=
  NdPos ≤ j.val ∧ j.val < NdPos + NnPos
theorem isStarMixedPosNeu_iff (NdPos NnPos : ℕ) {N : ℕ} (j : Fin N) :
    isStarMixedPosNeu NdPos NnPos j ↔ NdPos ≤ j.val ∧ j.val < NdPos + NnPos := Iff.rfl
/-- Negative-phase Dirichlet group `G₃` (`NdPos + NnPos ≤ j < NdPos + NnPos + NdNeg`). -/
@[expose] def isStarMixedNegDir (NdPos NnPos NdNeg : ℕ) {N : ℕ} (j : Fin N) : Prop :=
  NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg
theorem isStarMixedNegDir_iff (NdPos NnPos NdNeg : ℕ) {N : ℕ} (j : Fin N) :
    isStarMixedNegDir NdPos NnPos NdNeg j ↔
      NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg := Iff.rfl
/-- Negative-phase Neumann group `G₄` (`NdPos + NnPos + NdNeg ≤ j`). -/
@[expose] def isStarMixedNegNeu (NdPos NnPos NdNeg : ℕ) {N : ℕ} (j : Fin N) : Prop :=
  NdPos + NnPos + NdNeg ≤ j.val
theorem isStarMixedNegNeu_iff (NdPos NnPos NdNeg : ℕ) {N : ℕ} (j : Fin N) :
    isStarMixedNegNeu NdPos NnPos NdNeg j ↔ NdPos + NnPos + NdNeg ≤ j.val := Iff.rfl

/-- Decidability instance for `isStarMixedPosDir`. -/
scoped instance instDecidablePredIsStarMixedPosDir (NdPos N : ℕ) :
    DecidablePred (isStarMixedPosDir NdPos (N := N)) :=
  fun j ↦ decidable_of_iff (j.val < NdPos) Iff.rfl

/-- Decidability instance for `isStarMixedPosNeu`. -/
scoped instance instDecidablePredIsStarMixedPosNeu (NdPos NnPos N : ℕ) :
    DecidablePred (isStarMixedPosNeu NdPos NnPos (N := N)) :=
  fun j ↦ decidable_of_iff (NdPos ≤ j.val ∧ j.val < NdPos + NnPos) Iff.rfl

/-- Decidability instance for `isStarMixedNegDir`. -/
scoped instance instDecidablePredIsStarMixedNegDir (NdPos NnPos NdNeg N : ℕ) :
    DecidablePred (isStarMixedNegDir NdPos NnPos NdNeg (N := N)) :=
  fun j ↦ decidable_of_iff (NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg) Iff.rfl

/-- Decidability instance for `isStarMixedNegNeu`. -/
scoped instance instDecidablePredIsStarMixedNegNeu (NdPos NnPos NdNeg N : ℕ) :
    DecidablePred (isStarMixedNegNeu NdPos NnPos NdNeg (N := N)) :=
  fun j ↦ decidable_of_iff (NdPos + NnPos + NdNeg ≤ j.val) Iff.rfl

private lemma card_filter_fin_Ico (a b : ℕ) {N : ℕ} (hb : b ≤ N) (_hab : a ≤ b) :
    (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.val ∧ j.val < b)).card = b - a := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have him : (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.val ∧ j.val < b)).image Fin.val =
      Finset.Ico a b := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hmj⟩ ↦ hmj ▸ hj, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm.2 hb⟩, hm, rfl⟩⟩
  rw [him, Nat.card_Ico]

private lemma card_filter_posDir {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) :
    (Finset.univ.filter (isStarMixedPosDir NdPos (N := N))).card = NdPos := by
  convert card_filter_fin_Ico 0 NdPos (N := N) (by omega) (Nat.zero_le _) using 2
  ext j; simp [isStarMixedPosDir]

private lemma card_filter_posNeu {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) :
    (Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))).card = NnPos := by
  convert card_filter_fin_Ico NdPos (NdPos + NnPos) (N := N) (by omega) (by omega) using 2
  · ext j; simp [isStarMixedPosNeu]
  · omega

private lemma card_filter_negDir {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) :
    (Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))).card = NdNeg := by
  convert card_filter_fin_Ico (NdPos + NnPos) (NdPos + NnPos + NdNeg)
    (N := N) (by omega) (by omega) using 2
  · ext j; simp [isStarMixedNegDir]
  · omega

private lemma card_filter_negNeu {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) :
    (Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))).card = NnNeg := by
  convert card_filter_fin_Ico (NdPos + NnPos + NdNeg) N (N := N) le_rfl (by omega) using 2
  · ext j; simp [isStarMixedNegNeu]
  · omega

/-- Vectors in `EuclideanSpace ℝ (Fin N)` supported on predicate `P`. -/
def starGroupSupportSubmodule (N : ℕ) (P : Fin N → Prop) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {c | ∀ j : Fin N, ¬ P j → c j = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hc₁ hc₂ j hj ↦ by simp [hc₁ j hj, hc₂ j hj]
  smul_mem' := fun r c hc j hj ↦ by simp [hc j hj]

/-- Zero-sum vectors in `EuclideanSpace ℝ (Fin N)` supported on predicate `P`. -/
def starGroupZeroSumSubmodule (N : ℕ) (P : Fin N → Prop) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {c | (∀ j : Fin N, ¬ P j → c j = 0) ∧ ∑ j : Fin N, c j = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' := fun ⟨hc₁, hs₁⟩ ⟨hc₂, hs₂⟩ ↦
    ⟨fun j hj ↦ by simp [hc₁ j hj, hc₂ j hj], by simp [Finset.sum_add_distrib, hs₁, hs₂]⟩
  smul_mem' := fun r c ⟨hc, hs⟩ ↦
    ⟨fun j hj ↦ by simp [hc j hj], by simp [← Finset.mul_sum, hs]⟩

/-- Dimension of `starGroupZeroSumSubmodule N P` equals `(Finset.univ.filter P).card - 1`. -/
theorem finrank_starGroupZeroSumSubmodule {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    Module.finrank ℝ (starGroupZeroSumSubmodule N P) = (Finset.univ.filter P).card - 1 := by
  let s : Finset (Fin N) := Finset.univ.filter P
  let eSupp : starGroupSupportSubmodule N P ≃ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun c j ↦ c.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun j ↦ if hj : P j then
        f ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ else 0),
        fun j hj ↦ by simp [hj]⟩
      left_inv := fun c ↦ Subtype.ext <| PiLp.ext fun j ↦ by
        by_cases hj : P j <;> [simp [hj]; simpa [hj] using (c.2 j hj).symm]
      right_inv := fun f ↦ funext fun j ↦ by
        have hj : P j.1 := (Finset.mem_filter.mp j.2).2; simp [hj] }
  have hSupp_fin : Module.finrank ℝ (starGroupSupportSubmodule N P) = s.card :=
    (eSupp.finrank_eq).trans ((Module.finrank_pi ℝ).trans (Fintype.card_coe s))
  let sumMap : starGroupSupportSubmodule N P →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∑ j : Fin N, c.1 j
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [← Finset.mul_sum] }
  let eZero : starGroupZeroSumSubmodule N P ≃ₗ[ℝ] LinearMap.ker sumMap :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨c.1.1, c.1.2, c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eZero.finrank_eq]
  change Module.finrank ℝ (LinearMap.ker sumMap) = s.card - 1
  rcases s.eq_empty_or_nonempty with hs | ⟨j₀, hj₀⟩
  · have h0 : Module.finrank ℝ (starGroupSupportSubmodule N P) = 0 := by rw [hSupp_fin, hs]; simp
    have hle : Module.finrank ℝ (LinearMap.ker sumMap) ≤
        Module.finrank ℝ (starGroupSupportSubmodule N P) := Submodule.finrank_le _
    rw [hs, Finset.card_empty]; omega
  · have _ : Module.Finite ℝ (starGroupSupportSubmodule N P) := eSupp.symm.finiteDimensional
    have hrange : LinearMap.range sumMap = ⊤ := top_le_iff.mp fun r _ ↦ by
      let v : starGroupSupportSubmodule N P :=
        ⟨WithLp.toLp 2 (fun j ↦ if j = j₀ then r else 0), fun j hj ↦ by
          change (if j = j₀ then r else 0) = 0
          split_ifs with h <;> [exact absurd (h ▸ (Finset.mem_filter.mp hj₀).2) hj; rfl]⟩
      refine ⟨v, ?_⟩
      change ∑ j : Fin N, (if j = j₀ then r else 0) = r
      simp
    have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hrange, finrank_top, Module.finrank_self, hSupp_fin] at hrk
    omega

/-- Orthonormal basis of the zero-sum subspace on group `P`. -/
def starGroupZeroSumBasis {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    OrthonormalBasis (Fin ((Finset.univ.filter P).card - 1)) ℝ
      (starGroupZeroSumSubmodule N P) :=
  (stdOrthonormalBasis ℝ (starGroupZeroSumSubmodule N P)).reindex
    (finCongr (finrank_starGroupZeroSumSubmodule P))

/-- Tensor-product mode `j ↦ c_j • φ` on the equilateral star graph `L = 1`. -/
def starTensorMode {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) (φ : EdgeL2 1) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  WithLp.toLp 2 (fun j : Fin N ↦ c j • φ)

@[simp]
theorem inner_starTensorMode {N : ℕ} (c₁ c₂ : EuclideanSpace ℝ (Fin N)) (φ₁ φ₂ : EdgeL2 1) :
    ⟪starTensorMode c₁ φ₁, starTensorMode c₂ φ₂⟫_ℝ = ⟪c₁, c₂⟫_ℝ * ⟪φ₁, φ₂⟫_ℝ := by
  rw [inner_starL2_eq_sum, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ⟪c₁ j • φ₁, c₂ j • φ₂⟫_ℝ = ⟪c₁.ofLp j, c₂.ofLp j⟫_ℝ * ⟪φ₁, φ₂⟫_ℝ
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]; ring

/-- Antisymmetric positive-Dirichlet family (`λ = ((n + 1) π)²`, multiplicity `NdPos - 1`). -/
def starMixedAsymPosDirMode (N NdPos : ℕ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedPosDir NdPos (N := N))).card - 1)) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starTensorMode (starGroupZeroSumBasis (isStarMixedPosDir NdPos (N := N)) r).1
    (intervalSineHilbertBasis zero_lt_one n)

/-- Antisymmetric positive-Neumann family (`λ = ((2n + 1) π / 2)²`, multiplicity `NnPos - 1`). -/
def starMixedAsymPosNeuMode (N NdPos NnPos : ℕ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))).card - 1)) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starTensorMode (starGroupZeroSumBasis (isStarMixedPosNeu NdPos NnPos (N := N)) r).1
    (intervalHalfCosineHilbertBasis zero_lt_one n)

/-- Antisymmetric negative-Dirichlet family (`λ = kMinus ((n + 1) π)²`, mult `NdNeg - 1`). -/
def starMixedAsymNegDirMode (N NdPos NnPos NdNeg : ℕ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))).card - 1)) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starTensorMode (starGroupZeroSumBasis (isStarMixedNegDir NdPos NnPos NdNeg (N := N)) r).1
    (intervalSineHilbertBasis zero_lt_one n)

/-- Antisymmetric negative-Neumann family (`λ = kMinus ((2n + 1) π / 2)²`, mult `NnNeg - 1`). -/
def starMixedAsymNegNeuMode (N NdPos NnPos NdNeg : ℕ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))).card - 1)) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starTensorMode (starGroupZeroSumBasis (isStarMixedNegNeu NdPos NnPos NdNeg (N := N)) r).1
    (intervalHalfCosineHilbertBasis zero_lt_one n)

private lemma intervalSineHilbertBasis_unit_eq (n : ℕ) :
    edgeValueL2 1 (edgeH2ToH1 1 (Real.sqrt 2 •
      w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))) =
      intervalSineHilbertBasis zero_lt_one n := by
  rw [map_smul, map_smul, edgeH2ToH1_w22Sin]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)
      (edgeValueL2 1 (w1pSin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))),
    edgeValueL2_w1pSin_ae zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi),
    coeFn_intervalSineHilbertBasis zero_lt_one n] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_one]; ring_nf

private lemma intervalHalfCosineHilbertBasis_unit_eq (n : ℕ) :
    edgeValueL2 1 (edgeH2ToH1 1 (Real.sqrt 2 •
      w22CosSub zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0)) =
      intervalHalfCosineHilbertBasis zero_lt_one n := by
  rw [map_smul, map_smul, edgeH2ToH1_w22CosSub]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)
      (edgeValueL2 1 (w1pCosSub zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0)),
    edgeValueL2_w1pCosSub_ae zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0,
    coeFn_intervalHalfCosineHilbertBasis zero_lt_one n] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_one]; ring_nf

private lemma starTensorMode_sine_eigenvector {N : ℕ} (isDir : Fin N → Prop) (k : Fin N → ℝ)
    (P : Fin N → Prop) (kP : ℝ) (hkP : ∀ j, P j → k j = kP) (hPD : ∀ j, P j → isDir j)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ starGroupZeroSumSubmodule N P) (n : ℕ) :
    let ψ := starTensorMode c (intervalSineHilbertBasis zero_lt_one n)
    ∃ hmem : ψ ∈ (starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) isDir k).domain,
      starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) isDir k ⟨ψ, hmem⟩ =
        (kP * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) • ψ := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let ω : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  let U : StarH2Hat L := fun j ↦ (c j * Real.sqrt 2) • w22Sin zero_lt_one ω
  have hL2 : starMixedH2HatToL2 L U =
      starTensorMode c (intervalSineHilbertBasis zero_lt_one n) := by
    refine PiLp.ext fun j ↦ ?_
    change edgeValueL2 1 (edgeH2ToH1 1 ((c j * Real.sqrt 2) • w22Sin zero_lt_one ω)) =
      c j • intervalSineHilbertBasis zero_lt_one n
    rw [mul_smul, map_smul, map_smul, intervalSineHilbertBasis_unit_eq n]
  have htrL : ∀ j, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    change edgeTraceL zero_lt_one (edgeH2ToH1 1 ((c j * Real.sqrt 2) • w22Sin zero_lt_one ω)) = 0
    rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTraceL_w1pSin, mul_one,
      Real.sin_nat_mul_pi, smul_zero]
  have htr0 : ∀ j, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j _ ↦ by
    change edgeTrace0 zero_lt_one (edgeH2ToH1 1 ((c j * Real.sqrt 2) • w22Sin zero_lt_one ω)) = 0
    rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTrace0_w1pSin, smul_zero]
  have hneu : ∀ j, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j hj ↦ by
    have hP : ¬ P j := fun h ↦ hj (hPD j h)
    dsimp [U]; rw [hc.1 j hP, zero_mul, zero_smul, map_zero]
  have hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0 := by
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) =
        (kP * (Real.sqrt 2 * ω * Real.cos ω)) * c j := fun j ↦ by
      by_cases hP : P j
      · change k j * edgeH2DerivTraceL zero_lt_one ((c j * Real.sqrt 2) • w22Sin zero_lt_one ω) = _
        rw [map_smul, edgeH2DerivTraceL_w22Sin, hkP j hP, mul_one, smul_eq_mul]; ring
      · dsimp [U]; rw [hc.1 j hP, zero_mul, zero_smul, map_zero, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum, hc.2, mul_zero]
  have hmem := starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
    (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ (htrL i).trans (htrL j).symm, htr0⟩)
    hneu hkirch
  rw [hL2] at hmem
  refine ⟨hmem, PiLp.ext fun j ↦ ?_⟩
  have hdom : (⟨starTensorMode c (intervalSineHilbertBasis zero_lt_one n), hmem⟩ :
      (starMixedStdOperator L hL isDir k).domain) = ⟨starMixedH2HatToL2 L U, hL2.symm ▸ hmem⟩ :=
    Subtype.ext hL2.symm
  rw [hdom, starMixedStdOperator_apply_of_lift]
  change -(k j • edgeSecondDerivL2 1 (U j)) =
    (kP * ω ^ 2) • (c j • intervalSineHilbertBasis zero_lt_one n)
  by_cases hP : P j
  · dsimp [U]
    rw [mul_smul, map_smul, map_smul, edgeSecondDerivL2_w22Sin, hkP j hP,
      ← intervalSineHilbertBasis_unit_eq n, map_smul, edgeH2ToH1_w22Sin, map_smul]
    simp only [smul_smul, ω]; rw [← neg_smul]; congr 1; ring
  · dsimp [U]
    rw [hc.1 j hP, zero_mul, zero_smul, map_zero, smul_zero, neg_zero, zero_smul, smul_zero]

private lemma starTensorMode_cos_eigenvector {N : ℕ} (isDir : Fin N → Prop) (k : Fin N → ℝ)
    (P : Fin N → Prop) (kP : ℝ) (hkP : ∀ j, P j → k j = kP) (hPN : ∀ j, P j → ¬ isDir j)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ starGroupZeroSumSubmodule N P) (n : ℕ) :
    let ψ := starTensorMode c (intervalHalfCosineHilbertBasis zero_lt_one n)
    ∃ hmem : ψ ∈ (starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) isDir k).domain,
      starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) isDir k ⟨ψ, hmem⟩ =
        (kP * (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2) • ψ := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2
  let U : StarH2Hat L := fun j ↦ (c j * Real.sqrt 2) • w22CosSub zero_lt_one ω 0
  have hL2 : starMixedH2HatToL2 L U =
      starTensorMode c (intervalHalfCosineHilbertBasis zero_lt_one n) := by
    refine PiLp.ext fun j ↦ ?_
    change edgeValueL2 1 (edgeH2ToH1 1 ((c j * Real.sqrt 2) • w22CosSub zero_lt_one ω 0)) =
      c j • intervalHalfCosineHilbertBasis zero_lt_one n
    rw [mul_smul, map_smul, map_smul, intervalHalfCosineHilbertBasis_unit_eq n]
  have hcosω : Real.cos ω = 0 := Real.cos_eq_zero_iff.mpr ⟨n, by simp [ω]⟩
  have htrL : ∀ j, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    change edgeTraceL zero_lt_one
      (edgeH2ToH1 1 ((c j * Real.sqrt 2) • w22CosSub zero_lt_one ω 0)) = 0
    rw [map_smul, edgeH2ToH1_w22CosSub, map_smul, edgeTraceL_w1pCosSub, sub_zero, mul_one,
      hcosω, smul_zero]
  have htr0 : ∀ j, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j hj ↦ by
    have hP : ¬ P j := fun h ↦ hPN j h hj
    dsimp [U]; rw [hc.1 j hP, zero_mul, zero_smul, map_zero, map_zero]
  have hneu : ∀ j, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j _ ↦ by
    change edgeH2DerivTrace0 zero_lt_one ((c j * Real.sqrt 2) • w22CosSub zero_lt_one ω 0) = 0
    rw [map_smul, edgeH2DerivTrace0_w22CosSub, mul_zero, Real.sin_zero, mul_zero, smul_zero]
  have hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0 := by
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) =
        (-(kP * (Real.sqrt 2 * ω * Real.sin ω))) * c j := fun j ↦ by
      by_cases hP : P j
      · change k j * edgeH2DerivTraceL zero_lt_one
          ((c j * Real.sqrt 2) • w22CosSub zero_lt_one ω 0) = _
        rw [map_smul, edgeH2DerivTraceL_w22CosSub, hkP j hP, sub_zero, mul_one, smul_eq_mul]; ring
      · dsimp [U]; rw [hc.1 j hP, zero_mul, zero_smul, map_zero, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum, hc.2, mul_zero]
  have hmem := starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
    (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ (htrL i).trans (htrL j).symm, htr0⟩)
    hneu hkirch
  rw [hL2] at hmem
  refine ⟨hmem, PiLp.ext fun j ↦ ?_⟩
  have hdom : (⟨starTensorMode c (intervalHalfCosineHilbertBasis zero_lt_one n), hmem⟩ :
      (starMixedStdOperator L hL isDir k).domain) = ⟨starMixedH2HatToL2 L U, hL2.symm ▸ hmem⟩ :=
    Subtype.ext hL2.symm
  rw [hdom, starMixedStdOperator_apply_of_lift]
  change -(k j • edgeSecondDerivL2 1 (U j)) =
    (kP * ω ^ 2) • (c j • intervalHalfCosineHilbertBasis zero_lt_one n)
  by_cases hP : P j
  · dsimp [U]
    rw [mul_smul, map_smul, map_smul, edgeSecondDerivL2_w22CosSub, hkP j hP,
      ← intervalHalfCosineHilbertBasis_unit_eq n, map_smul, edgeH2ToH1_w22CosSub, map_smul]
    simp only [smul_smul, ω]; rw [← neg_smul]; congr 1; ring
  · dsimp [U]
    rw [hc.1 j hP, zero_mul, zero_smul, map_zero, smul_zero, neg_zero, zero_smul, smul_zero]

private lemma asymMode_sine_eig {N NdPos NnPos NdNeg : ℕ} (kMinus : ℝ) (P : Fin N → Prop)
    [DecidablePred P] (kP : ℝ) (hkP : ∀ j, P j → starMixedConductivity NdPos NnPos kMinus j = kP)
    (hPD : ∀ j, P j → isStarMixedDirEdge NdPos NnPos NdNeg j) (n : ℕ)
    (r : Fin ((Finset.univ.filter P).card - 1)) :
    let ψ := starTensorMode (starGroupZeroSumBasis P r).1 (intervalSineHilbertBasis zero_lt_one n)
    ∃ hmem : ψ ∈ (starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)).domain,
      starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
          (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)
          ⟨ψ, hmem⟩ = (kP * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) • ψ :=
  starTensorMode_sine_eigenvector (isStarMixedDirEdge NdPos NnPos NdNeg)
    (starMixedConductivity NdPos NnPos kMinus) P kP hkP hPD (starGroupZeroSumBasis P r).2 n

private lemma asymMode_cos_eig {N NdPos NnPos NdNeg : ℕ} (kMinus : ℝ) (P : Fin N → Prop)
    [DecidablePred P] (kP : ℝ) (hkP : ∀ j, P j → starMixedConductivity NdPos NnPos kMinus j = kP)
    (hPN : ∀ j, P j → ¬ isStarMixedDirEdge NdPos NnPos NdNeg j) (n : ℕ)
    (r : Fin ((Finset.univ.filter P).card - 1)) :
    let ψ := starTensorMode (starGroupZeroSumBasis P r).1
      (intervalHalfCosineHilbertBasis zero_lt_one n)
    ∃ hmem : ψ ∈ (starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)).domain,
      starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
          (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)
          ⟨ψ, hmem⟩ = (kP * (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2) • ψ :=
  starTensorMode_cos_eigenvector (isStarMixedDirEdge NdPos NnPos NdNeg)
    (starMixedConductivity NdPos NnPos kMinus) P kP hkP hPN (starGroupZeroSumBasis P r).2 n

/-- Equilateral unit-edge mixed Dirichlet--Neumann standard operator `A_mix`. -/
abbrev starMixedEqStdOp (N NdPos NnPos NdNeg : ℕ) (kMinus : ℝ) :=
  starMixedStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)

/-- Positive-Dirichlet antisymmetric modes are eigenvectors with `λ = ((n + 1) π)²`. -/
theorem starMixedAsymPosDirMode_eigenvector {N NdPos NnPos NdNeg : ℕ}
    (kMinus : ℝ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedPosDir NdPos (N := N))).card - 1)) :
    let ψ := starMixedAsymPosDirMode N NdPos n r
    ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ =
        (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 • ψ := by
  simpa only [one_mul, starMixedAsymPosDirMode] using
    asymMode_sine_eig (NdPos := NdPos) (NnPos := NnPos) (NdNeg := NdNeg) kMinus
      (isStarMixedPosDir NdPos (N := N)) 1
      (fun j (hj : j.val < NdPos) ↦ by
        simp only [starMixedConductivity_apply, show j.val < NdPos + NnPos by omega, ↓reduceIte])
      (fun j hj ↦ isStarMixedDirEdge_iff.mpr (Or.inl hj)) n r

/-- Positive-Neumann antisymmetric modes are eigenvectors with `λ = ((2n + 1) π / 2)²`. -/
theorem starMixedAsymPosNeuMode_eigenvector {N NdPos NnPos NdNeg : ℕ}
    (kMinus : ℝ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))).card - 1)) :
    let ψ := starMixedAsymPosNeuMode N NdPos NnPos n r
    ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ =
        (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 • ψ := by
  simpa only [one_mul, starMixedAsymPosNeuMode] using
    asymMode_cos_eig (NdPos := NdPos) (NnPos := NnPos) (NdNeg := NdNeg) kMinus
      (isStarMixedPosNeu NdPos NnPos (N := N)) 1
      (fun j hj ↦ by simp only [starMixedConductivity_apply, hj.2, ↓reduceIte])
      (fun j hj hdir ↦ by
        have hge : NdPos ≤ j.val := hj.1; have hlt : j.val < NdPos + NnPos := hj.2
        rcases isStarMixedDirEdge_iff.mp hdir with h | h <;> omega) n r

/-- Negative-Dirichlet antisymmetric modes are eigenvectors with `λ = kMinus * ((n + 1) π)²`. -/
theorem starMixedAsymNegDirMode_eigenvector {N NdPos NnPos NdNeg : ℕ}
    (kMinus : ℝ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))).card - 1)) :
    let ψ := starMixedAsymNegDirMode N NdPos NnPos NdNeg n r
    ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ =
        (kMinus * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) • ψ :=
  asymMode_sine_eig (NdPos := NdPos) (NnPos := NnPos) (NdNeg := NdNeg) kMinus
    (isStarMixedNegDir NdPos NnPos NdNeg (N := N)) kMinus
    (fun j hj ↦ by
      have hge : NdPos + NnPos ≤ j.val := hj.1
      simp only [starMixedConductivity_apply, show ¬ j.val < NdPos + NnPos by omega, ↓reduceIte])
    (fun j hj ↦ isStarMixedDirEdge_iff.mpr (Or.inr hj)) n r

/-- Negative-Neumann antisymmetric modes are eigenvectors with
`λ = kMinus * ((2n + 1) π / 2)²`. -/
theorem starMixedAsymNegNeuMode_eigenvector {N NdPos NnPos NdNeg : ℕ}
    (kMinus : ℝ) (n : ℕ)
    (r : Fin ((Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))).card - 1)) :
    let ψ := starMixedAsymNegNeuMode N NdPos NnPos NdNeg n r
    ∃ hmem : ψ ∈ (starMixedEqStdOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqStdOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ =
        (kMinus * (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2) • ψ :=
  asymMode_cos_eig (NdPos := NdPos) (NnPos := NnPos) (NdNeg := NdNeg) kMinus
    (isStarMixedNegNeu NdPos NnPos NdNeg (N := N)) kMinus
    (fun j hj ↦ by
      have hge : NdPos + NnPos + NdNeg ≤ j.val := hj
      simp only [starMixedConductivity_apply, show ¬ j.val < NdPos + NnPos by omega, ↓reduceIte])
    (fun j hj hdir ↦ by
      have hge : NdPos + NnPos + NdNeg ≤ j.val := hj
      rcases isStarMixedDirEdge_iff.mp hdir with h | h <;> omega) n r

/-! ### Coupled 3-branch dispersion relations (`λ > 0`, `λ = 0`, `λ < 0`) -/

/-- Positive coupled dispersion relation `\eqref{nini}` for `λ = ω^2 > 0` (`ω > 0`). -/
def IsStarMixedPosCoupledDispersion (NdPos NnPos NdNeg NnNeg : ℕ) (kMinus ω : ℝ) : Prop :=
  0 < ω ∧ (NdPos ≠ 0 → Real.sin ω ≠ 0) ∧ (NnPos ≠ 0 → Real.cos ω ≠ 0) ∧
    (NdPos : ℝ) * (Real.cos ω / Real.sin ω) - (NnPos : ℝ) * (Real.sin ω / Real.cos ω) -
      Real.sqrt (-kMinus) * (NdNeg : ℝ) *
        (Real.cosh (ω / Real.sqrt (-kMinus)) / Real.sinh (ω / Real.sqrt (-kMinus))) -
      Real.sqrt (-kMinus) * (NnNeg : ℝ) *
        (Real.sinh (ω / Real.sqrt (-kMinus)) / Real.cosh (ω / Real.sqrt (-kMinus))) = 0

/-- Negative coupled dispersion relation (`λ = -κ^2 < 0`, `κ > 0`) omitted from `\eqref{nini}`. -/
def IsStarMixedNegCoupledDispersion (NdPos NnPos NdNeg NnNeg : ℕ) (kMinus κ : ℝ) : Prop :=
  0 < κ ∧ (NdNeg ≠ 0 → Real.sin (κ / Real.sqrt (-kMinus)) ≠ 0) ∧
    (NnNeg ≠ 0 → Real.cos (κ / Real.sqrt (-kMinus)) ≠ 0) ∧
    (NdPos : ℝ) * Real.sqrt (-kMinus) * (Real.cosh κ / Real.sinh κ) +
      (NnPos : ℝ) * Real.sqrt (-kMinus) * (Real.sinh κ / Real.cosh κ) -
      (NdNeg : ℝ) * (-kMinus) *
        (Real.cos (κ / Real.sqrt (-kMinus)) / Real.sin (κ / Real.sqrt (-kMinus))) +
      (NnNeg : ℝ) * (-kMinus) *
        (Real.sin (κ / Real.sqrt (-kMinus)) / Real.cos (κ / Real.sqrt (-kMinus))) = 0

/-- `H²` profile of a positive coupled mode normalized to `U_j(1) = 1` at the central vertex. -/
def starMixedPosCoupledH2 (N NdPos NnPos NdNeg : ℕ) (kMinus ω : ℝ) :
    StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
  let α := ω / Real.sqrt (-kMinus)
  if isStarMixedPosDir NdPos j then (1 / Real.sin ω) • w22Sin zero_lt_one ω
  else if isStarMixedPosNeu NdPos NnPos j then (1 / Real.cos ω) • w22CosSub zero_lt_one ω 0
  else if isStarMixedNegDir NdPos NnPos NdNeg j then (1 / Real.sinh α) • w22Sinh zero_lt_one α
  else (1 / Real.cosh α) • w22CoshSub zero_lt_one α 0

/-- `L²` profile of a positive coupled mode (`λ = ω^2 > 0`). -/
def starMixedPosCoupledMode (N NdPos NnPos NdNeg : ℕ) (kMinus ω : ℝ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starMixedH2HatToL2 _ (starMixedPosCoupledH2 N NdPos NnPos NdNeg kMinus ω)

/-- `L²` profile of the zero coupled harmonic mode (`λ = 0`). -/
def starMixedZeroCoupledMode (N NdPos NnPos NdNeg : ℕ) : StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starMixedH2HatToL2 _ (starMixedHarmonicH2 (L := fun _ : Fin N ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (isStarMixedDirEdge NdPos NnPos NdNeg) (fun _ ↦ 1))

/-- `H²` profile of a negative coupled mode normalized to `U_j(1) = 1` at the central vertex. -/
def starMixedNegCoupledH2 (N NdPos NnPos NdNeg : ℕ) (kMinus κ : ℝ) :
    StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
  let α := κ / Real.sqrt (-kMinus)
  if isStarMixedPosDir NdPos j then (1 / Real.sinh κ) • w22Sinh zero_lt_one κ
  else if isStarMixedPosNeu NdPos NnPos j then (1 / Real.cosh κ) • w22CoshSub zero_lt_one κ 0
  else if isStarMixedNegDir NdPos NnPos NdNeg j then (1 / Real.sin α) • w22Sin zero_lt_one α
  else (1 / Real.cos α) • w22CosSub zero_lt_one α 0

/-- `L²` profile of a negative coupled mode (`λ = -κ^2 < 0`). -/
def starMixedNegCoupledMode (N NdPos NnPos NdNeg : ℕ) (kMinus κ : ℝ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starMixedH2HatToL2 _ (starMixedNegCoupledH2 N NdPos NnPos NdNeg kMinus κ)

end Papers.arxiv_2407_06661

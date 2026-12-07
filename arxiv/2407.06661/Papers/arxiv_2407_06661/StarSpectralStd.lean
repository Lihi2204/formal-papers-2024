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

public import Papers.arxiv_2407_06661.DispersionRoots
public import Papers.arxiv_2407_06661.SpectralOperators
public import Papers.arxiv_2407_06661.StarDirichlet
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Standard Spectral Theory of Dirichlet Star-Graph Metamaterial Networks

This module formalizes Section 5.0 (the indefinite weighted quadratic form, differential
operators `A` and `Ã`, Proposition 5.1, and Remark 5.2) of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v2`) under standard Lean axioms.

## Main declarations

* Indefinite weighted quadratic form (`L859--863`):
  `Papers.arxiv_2407_06661.twoPhaseConductivity`,
  `Papers.arxiv_2407_06661.starWeightedInner`, and
  `Papers.arxiv_2407_06661.forall_starWeightedInner_pos_iff`.
* Spectral operators `A` (`starStdOperator`) and `Ã` (`starAltOperator`), domain lift API,
  variational-to-strong `H²` regularity bridge, Proposition 5.1,
  and Remark 5.2:
  `Papers.arxiv_2407_06661.starH2HatToL2`,
  `Papers.arxiv_2407_06661.starH2HatToH1Hat`,
  `Papers.arxiv_2407_06661.starOperatorDomainSubmodule`,
  `Papers.arxiv_2407_06661.starOperatorLift`,
  `Papers.arxiv_2407_06661.starStdOperator`,
  `Papers.arxiv_2407_06661.starAltOperator`,
  `Papers.arxiv_2407_06661.inner_starStdOperator_eq_starDirichletFormConst`,
  `Papers.arxiv_2407_06661.exists_mem_domain_starStdOperator_eq_of_variational`,
  `Papers.arxiv_2407_06661.isFormalAdjoint_starStdOperator`,
  `Papers.arxiv_2407_06661.exists_isResolventAt_isCompactOperator_starStdOperator`,
  `Papers.arxiv_2407_06661.isSelfAdjoint_and_hasCompactResolvent_starStdOperator`,
  `Papers.arxiv_2407_06661.exists_isResolventAt_zero_starStdOperator_equilateral`,
  `Papers.arxiv_2407_06661.exists_inner_starAltOperator_ne`, and
  `Papers.arxiv_2407_06661.not_isFormalAdjoint_starAltOperator`.

## Source correspondence

* Section 5 (`\ref{spec_star}`, Proposition `\ref{self_adjoint_A}`, Remark
  `\ref{non_self_adjoint_A}`): indefinite quadratic form, operators `A` and `Ã`, unconditional
  self-adjointness and compact resolvent for `kMinus < 0`, equilateral zero-resolvent
  specialization away from `|kMinus| = D / (N - D)`, and asymmetry of `Ã`.

## Formalization Notes

None (the self-adjointness and compact-resolvent conclusion of Proposition `\ref{self_adjoint_A}`
holds unconditionally for every `kMinus < 0`, with `0` in the resolvent set away from
`|kMinus| = D / (N - D)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Indefinite weighted quadratic form `(ψ, φ)_k` (Section 5.0, L859--863) -/

/-- Two-phase edge conductivity function `j ↦ 1` on `{j | j.val < D}` and `j ↦ kMinus` on
`{j | D ≤ j.val}`. -/
@[expose] def twoPhaseConductivity (D : ℕ) (kMinus : ℝ) {N : ℕ} (j : Fin N) : ℝ :=
  if j.val < D then 1 else kMinus

@[simp]
theorem twoPhaseConductivity_apply (D : ℕ) (kMinus : ℝ) {N : ℕ} (j : Fin N) :
    twoPhaseConductivity D kMinus j = if j.val < D then 1 else kMinus := (rfl)

/-- Indefinite weighted quadratic form
`(ψ, φ)_k = ∑_{j < D} ⟪ψ_j, φ_j⟫_{L²} + kMinus * ∑_{D ≤ j} ⟪ψ_j, φ_j⟫_{L²}` on `StarL2 L`. -/
def starWeightedInner {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus : ℝ) (ψ φ : StarL2 L) : ℝ :=
  (∑ j : Fin N with j.val < D, ⟪ψ j, φ j⟫_ℝ) +
    kMinus * ∑ j : Fin N with D ≤ j.val, ⟪ψ j, φ j⟫_ℝ

theorem starWeightedInner_def {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus : ℝ) (ψ φ : StarL2 L) :
    starWeightedInner L D kMinus ψ φ =
      (∑ j : Fin N with j.val < D, ⟪ψ j, φ j⟫_ℝ) +
        kMinus * ∑ j : Fin N with D ≤ j.val, ⟪ψ j, φ j⟫_ℝ := (rfl)

@[simp]
theorem starWeightedInner_apply {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus : ℝ)
    (ψ φ : StarL2 L) :
    starWeightedInner L D kMinus ψ φ =
      ∑ j : Fin N, twoPhaseConductivity D kMinus j * ⟪ψ j, φ j⟫_ℝ := by
  rw [starWeightedInner_def, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_filter.mp hj).2]
  · refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
    have hge : ¬ j.val < D := (Finset.mem_filter.mp hj).2
    simp [hge]

/-- Edgewise-nonzero indicator vector in `StarL2 L` supported on a single edge `i` when
`0 < L i`. -/
private lemma exists_edgeL2_ne_zero {L : ℝ} (hL : 0 < L) : ∃ f : EdgeL2 L, f ≠ 0 := by
  refine ⟨edgeValueL2 L TauCeti.W1p.intervalCoord, fun h0 ↦ ?_⟩
  have h1 : (TauCeti.W1p.intervalCoord : EdgeH1 L) = 0 :=
    ext_edgeValueL2 (h0.trans (map_zero (edgeValueL2 L)).symm)
  have htr : edgeTraceL hL (TauCeti.W1p.intervalCoord : EdgeH1 L) = 0 := by rw [h1, map_zero]
  rw [edgeTraceL_intervalCoord] at htr
  exact hL.ne' htr

/-- Section 5.0 (L863): for `1 ≤ D < N` and positive edge lengths `0 < L j`, the weighted
quadratic form `(ψ, ψ)_k` is strictly positive definite on `StarL2 L` if and only if
`0 < kMinus`. -/
theorem forall_starWeightedInner_pos_iff {N D : ℕ} (_hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus : ℝ) :
    (∀ ψ : StarL2 L, ψ ≠ 0 → 0 < starWeightedInner L D kMinus ψ ψ) ↔ 0 < kMinus := by
  constructor
  · intro hpos
    let iNeg : Fin N := ⟨D, hDN⟩
    obtain ⟨f, hf⟩ := exists_edgeL2_ne_zero (hL iNeg)
    let ψ : StarL2 L := WithLp.toLp 2 (fun j : Fin N ↦ if h : j = iNeg then h ▸ f else 0)
    have hψi : ψ iNeg = f := by simp [ψ]
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ hf <| by
      have hi : ψ iNeg = 0 := congrArg (fun x : StarL2 L ↦ x iNeg) h0
      exact hψi.symm.trans hi
    have hstrict := hpos ψ hψ_ne
    rw [starWeightedInner_apply, Finset.sum_eq_single iNeg] at hstrict
    · have hi_ge : ¬ iNeg.val < D := by simp [iNeg]
      simp only [twoPhaseConductivity_apply, hi_ge, ↓reduceIte, hψi,
        real_inner_self_eq_norm_sq] at hstrict
      exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))).mp hstrict
    · intro j _ hj
      have hjv : ψ j = 0 := by simp [ψ, hj]
      simp [hjv]
    · intro hi; exact absurd (Finset.mem_univ iNeg) hi
  · intro hk ψ hψ
    rw [starWeightedInner_apply]
    have hnn : ∀ j : Fin N, 0 ≤ twoPhaseConductivity D kMinus j * ‖ψ j‖ ^ 2 := fun j ↦ by
      dsimp [twoPhaseConductivity]; split_ifs <;> positivity
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, ψ j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hψ (PiLp.ext hall)
    have hpos0 : 0 < twoPhaseConductivity D kMinus j₀ * ‖ψ j₀‖ ^ 2 := by
      have hn : 0 < ‖ψ j₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj₀)
      dsimp [twoPhaseConductivity]; split_ifs <;> positivity
    have hsum : ∑ j : Fin N, twoPhaseConductivity D kMinus j * ‖ψ j‖ ^ 2 =
        ∑ j : Fin N, twoPhaseConductivity D kMinus j * ⟪ψ j, ψ j⟫_ℝ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_self_eq_norm_sq]
    rw [← hsum]
    exact lt_of_lt_of_le hpos0
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₀))

/-! ### Unbounded operators `A` and `Ã`, domain submodule, and variational equivalence -/

/-- Canonical embedding `StarH2Hat L → StarL2 L` sending `U` to
`(edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)))`. -/
def starH2HatToL2 {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) : StarL2 L :=
  WithLp.toLp 2 (fun j : Fin N ↦ edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)))

@[simp]
theorem starH2HatToL2_apply {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) (j : Fin N) :
    starH2HatToL2 L U j = edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := (rfl)

/-- The canonical embedding `starH2HatToL2 L : StarH2Hat L → StarL2 L` is injective. -/
theorem starH2HatToL2_injective {N : ℕ} (L : Fin N → ℝ) : Function.Injective (starH2HatToL2 L) := by
  intro U₁ U₂ h
  funext j
  exact edgeH2ToH1_injective (L j) (ext_edgeValueL2 (congrArg (fun x : StarL2 L ↦ x j) h))

/-- First-order lift `(edgeH2ToH1 (L j) (U j))` of `U : StarH2Hat L` into `StarH1Hat L`. -/
def starH2HatToH1Hat {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) : StarH1Hat L :=
  WithLp.toLp 2 (fun j : Fin N ↦ edgeH2ToH1 (L j) (U j))

@[simp]
theorem starH2HatToH1Hat_apply {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) (j : Fin N) :
    starH2HatToH1Hat L U j = edgeH2ToH1 (L j) (U j) := (rfl)

/-- `starH1HatToL2 L (starH2HatToH1Hat L U) = starH2HatToL2 L U`. -/
@[simp]
theorem starH1HatToL2_starH2HatToH1Hat {N : ℕ} (L : Fin N → ℝ) (U : StarH2Hat L) :
    starH1HatToL2 L (starH2HatToH1Hat L U) = starH2HatToL2 L U :=
  PiLp.ext fun j ↦ by simp

/-- Domain `D(A) = D(Ã) ⊆ StarL2 L` (L876--878, L895--897): vectors represented by
`U : StarH2Hat L` satisfying `U_j(0) = 0`, central continuity `U_i(L_i) = U_j(L_j)`, and Kirchhoff
flux balance `∑_{j < D} U_j'(L_j) + kMinus * ∑_{D ≤ j} U_j'(L_j) = 0`. -/
def starOperatorDomainSubmodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus : ℝ) : Submodule ℝ (StarL2 L) where
  carrier := {ψ | ∃ U : StarH2Hat L, starH2HatToL2 L U = ψ ∧
    starH2HatToH1Hat L U ∈ starH10Submodule L hL ∧
    ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0}
  zero_mem' := ⟨0,
    PiLp.ext fun j ↦ by
      change edgeValueL2 (L j) (edgeH2ToH1 (L j) 0) = (0 : StarL2 L) j
      rw [map_zero, map_zero]; rfl,
    mem_starH10Submodule_iff.mpr
      ⟨fun i j ↦ by
        change edgeTraceL (hL i) (edgeH2ToH1 (L i) 0) = edgeTraceL (hL j) (edgeH2ToH1 (L j) 0)
        rw [map_zero, map_zero, map_zero, map_zero],
       fun j ↦ by
        change edgeTrace0 (hL j) (edgeH2ToH1 (L j) 0) = 0
        rw [map_zero, map_zero]⟩,
    by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) 0 = 0
      rw [map_zero, mul_zero]⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨U₁, hU₁, hH₁, hK₁⟩ ⟨U₂, hU₂, hH₂, hK₂⟩
    have hH : starH2HatToH1Hat L (U₁ + U₂) = starH2HatToH1Hat L U₁ + starH2HatToH1Hat L U₂ :=
      PiLp.ext fun j ↦ (edgeH2ToH1 (L j)).map_add (U₁ j) (U₂ j)
    refine ⟨U₁ + U₂, PiLp.ext fun j ↦ ?_, hH ▸ (starH10Submodule L hL).add_mem hH₁ hH₂, ?_⟩
    · have h1 := congrArg (fun x : StarL2 L ↦ x j) hU₁
      have h2 := congrArg (fun x : StarL2 L ↦ x j) hU₂
      change edgeValueL2 (L j) (edgeH2ToH1 (L j) (U₁ j + U₂ j)) = ψ₁ j + ψ₂ j
      rw [map_add, map_add, ← h1, ← h2]; rfl
    · simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hK₁, hK₂, add_zero]
  smul_mem' := by
    rintro c ψ ⟨U, hU, hH, hK⟩
    have hHs : starH2HatToH1Hat L (c • U) = c • starH2HatToH1Hat L U :=
      PiLp.ext fun j ↦ (edgeH2ToH1 (L j)).map_smul c (U j)
    refine ⟨c • U, PiLp.ext fun j ↦ ?_, hHs ▸ (starH10Submodule L hL).smul_mem c hH, ?_⟩
    · have h1 := congrArg (fun x : StarL2 L ↦ x j) hU
      change edgeValueL2 (L j) (edgeH2ToH1 (L j) (c • U j)) = c • ψ j
      rw [map_smul, map_smul, ← h1]; rfl
    · simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
        hK, mul_zero]

theorem starOperatorDomainSubmodule_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus : ℝ) :
    (starOperatorDomainSubmodule L hL D kMinus : Set (StarL2 L)) =
      {ψ | ∃ U : StarH2Hat L, starH2HatToL2 L U = ψ ∧
        starH2HatToH1Hat L U ∈ starH10Submodule L hL ∧
        ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0} := (rfl)

@[simp]
theorem mem_starOperatorDomainSubmodule_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} {ψ : StarL2 L} :
    ψ ∈ starOperatorDomainSubmodule L hL D kMinus ↔
      ∃ U : StarH2Hat L, starH2HatToL2 L U = ψ ∧
        starH2HatToH1Hat L U ∈ starH10Submodule L hL ∧
        ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0 := Iff.rfl

/-- Constructor putting `starH2HatToL2 L U` into `starOperatorDomainSubmodule L hL D kMinus`. -/
theorem starH2HatToL2_mem_starOperatorDomainSubmodule {N : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j, 0 < L j} {D : ℕ} {kMinus : ℝ} {U : StarH2Hat L}
    (hH : starH2HatToH1Hat L U ∈ starH10Submodule L hL)
    (hK : ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0) :
    starH2HatToL2 L U ∈ starOperatorDomainSubmodule L hL D kMinus :=
  ⟨U, rfl, hH, hK⟩

/-- Extract the unique `StarH2Hat L` lift of `ψ ∈ starOperatorDomainSubmodule L hL D kMinus`. -/
def starOperatorLift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j} {D : ℕ} {kMinus : ℝ}
    (ψ : starOperatorDomainSubmodule L hL D kMinus) : StarH2Hat L :=
  ψ.2.choose

theorem starH2HatToL2_starOperatorLift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ : starOperatorDomainSubmodule L hL D kMinus) :
    starH2HatToL2 L (starOperatorLift ψ) = ψ.1 :=
  ψ.2.choose_spec.1

theorem starOperatorLift_eq_of_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} {ψ : starOperatorDomainSubmodule L hL D kMinus} {U : StarH2Hat L}
    (hU : starH2HatToL2 L U = ψ.1) : starOperatorLift ψ = U :=
  starH2HatToL2_injective L ((starH2HatToL2_starOperatorLift ψ).trans hU.symm)

theorem starOperatorLift_mem_starH10 {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ : starOperatorDomainSubmodule L hL D kMinus) :
    starH2HatToH1Hat L (starOperatorLift ψ) ∈ starH10Submodule L hL :=
  ψ.2.choose_spec.2.1

theorem starOperatorLift_kirchhoff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ : starOperatorDomainSubmodule L hL D kMinus) :
    ∑ j : Fin N, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL (hL j) (starOperatorLift ψ j) = 0 :=
  ψ.2.choose_spec.2.2

/-- The standard Dirichlet star-graph differential operator `A` (`L875--878`) as a `LinearPMap`
on `StarL2 L`, mapping `U ↦ (j ↦ -twoPhaseConductivity D kMinus j • U_j'')`. -/
def starStdOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) (kMinus : ℝ) :
    StarL2 L →ₗ.[ℝ] StarL2 L where
  domain := starOperatorDomainSubmodule L hL D kMinus
  toFun :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun j : Fin N ↦
        -(twoPhaseConductivity D kMinus j •
          edgeSecondDerivL2 (L j) (starOperatorLift ψ j)))
      map_add' := fun ψ₁ ψ₂ ↦ PiLp.ext fun j ↦ by
        have hlift : starOperatorLift (ψ₁ + ψ₂) =
            starOperatorLift ψ₁ + starOperatorLift ψ₂ := by
          apply starOperatorLift_eq_of_eq
          refine PiLp.ext fun i ↦ ?_
          have h1 := congrArg (fun x : StarL2 L ↦ x i) (starH2HatToL2_starOperatorLift ψ₁)
          have h2 := congrArg (fun x : StarL2 L ↦ x i) (starH2HatToL2_starOperatorLift ψ₂)
          simp only [starH2HatToL2_apply, Submodule.coe_add, PiLp.add_apply, Pi.add_apply,
            map_add] at h1 h2 ⊢
          rw [h1, h2]
        rw [hlift]
        simp only [Pi.add_apply, map_add, smul_add, neg_add, PiLp.add_apply]
      map_smul' := fun c ψ ↦ PiLp.ext fun j ↦ by
        have hlift : starOperatorLift (c • ψ) = c • starOperatorLift ψ := by
          apply starOperatorLift_eq_of_eq
          refine PiLp.ext fun i ↦ ?_
          have h1 := congrArg (fun x : StarL2 L ↦ x i) (starH2HatToL2_starOperatorLift ψ)
          simp only [starH2HatToL2_apply, Submodule.coe_smul_of_tower, PiLp.smul_apply,
            Pi.smul_apply, map_smul] at h1 ⊢
          rw [h1]
        rw [hlift]
        simp [Pi.smul_apply, map_smul, smul_comm c] }

@[simp]
theorem starStdOperator_domain {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus : ℝ) :
    (starStdOperator L hL D kMinus).domain = starOperatorDomainSubmodule L hL D kMinus := (rfl)

theorem starStdOperator_apply_coe_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ : (starStdOperator L hL D kMinus).domain) (j : Fin N) :
    starStdOperator L hL D kMinus ψ j =
      -(twoPhaseConductivity D kMinus j •
        edgeSecondDerivL2 (L j)
          (starOperatorLift ⟨ψ.1, le_of_eq (starStdOperator_domain L hL D kMinus) ψ.2⟩ j)) :=
  (rfl)

@[simp]
theorem starStdOperator_apply_of_lift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} {U : StarH2Hat L}
    (hmem : starH2HatToL2 L U ∈ (starStdOperator L hL D kMinus).domain) (j : Fin N) :
    starStdOperator L hL D kMinus ⟨starH2HatToL2 L U, hmem⟩ j =
      -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 (L j) (U j)) := by
  rw [starStdOperator_apply_coe_eq, starOperatorLift_eq_of_eq (U := U) rfl]

/-- The alternative operator `Ã` (`L894--897`) on the same domain `D(Ã) = D(A)`, mapping
`U ↦ (j ↦ -U_j'')`. -/
def starAltOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) (kMinus : ℝ) :
    StarL2 L →ₗ.[ℝ] StarL2 L where
  domain := starOperatorDomainSubmodule L hL D kMinus
  toFun :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun j : Fin N ↦
        -(edgeSecondDerivL2 (L j) (starOperatorLift ψ j)))
      map_add' := fun ψ₁ ψ₂ ↦ PiLp.ext fun j ↦ by
        have hlift : starOperatorLift (ψ₁ + ψ₂) =
            starOperatorLift ψ₁ + starOperatorLift ψ₂ := by
          apply starOperatorLift_eq_of_eq
          refine PiLp.ext fun i ↦ ?_
          have h1 := congrArg (fun x : StarL2 L ↦ x i) (starH2HatToL2_starOperatorLift ψ₁)
          have h2 := congrArg (fun x : StarL2 L ↦ x i) (starH2HatToL2_starOperatorLift ψ₂)
          simp only [starH2HatToL2_apply, Submodule.coe_add, PiLp.add_apply, Pi.add_apply,
            map_add] at h1 h2 ⊢
          rw [h1, h2]
        rw [hlift]
        simp only [Pi.add_apply, map_add, neg_add, PiLp.add_apply]
      map_smul' := fun c ψ ↦ PiLp.ext fun j ↦ by
        have hlift : starOperatorLift (c • ψ) = c • starOperatorLift ψ := by
          apply starOperatorLift_eq_of_eq
          refine PiLp.ext fun i ↦ ?_
          have h1 := congrArg (fun x : StarL2 L ↦ x i) (starH2HatToL2_starOperatorLift ψ)
          simp only [starH2HatToL2_apply, Submodule.coe_smul_of_tower, PiLp.smul_apply,
            Pi.smul_apply, map_smul] at h1 ⊢
          rw [h1]
        rw [hlift]
        simp [Pi.smul_apply, map_smul] }

@[simp]
theorem starAltOperator_domain {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus : ℝ) :
    (starAltOperator L hL D kMinus).domain = starOperatorDomainSubmodule L hL D kMinus := (rfl)

theorem starAltOperator_apply_coe_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ : (starAltOperator L hL D kMinus).domain) (j : Fin N) :
    starAltOperator L hL D kMinus ψ j =
      -(edgeSecondDerivL2 (L j)
        (starOperatorLift ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩ j)) :=
  (rfl)

@[simp]
theorem starAltOperator_apply_of_lift {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} {U : StarH2Hat L}
    (hmem : starH2HatToL2 L U ∈ (starAltOperator L hL D kMinus).domain) (j : Fin N) :
    starAltOperator L hL D kMinus ⟨starH2HatToL2 L U, hmem⟩ j =
      -(edgeSecondDerivL2 (L j) (U j)) := by
  rw [starAltOperator_apply_coe_eq, starOperatorLift_eq_of_eq (U := U) rfl]

/-- Integration-by-parts identity connecting `starStdOperator` to the variational form `a_k`. -/
theorem inner_starStdOperator_eq_starDirichletFormConst {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (D : ℕ) (kMinus : ℝ)
    (ψ : (starStdOperator L hL D kMinus).domain) (φ : StarH10 L hL) :
    ⟪starStdOperator L hL D kMinus ψ, starH1HatToL2 L φ.1⟫_ℝ =
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus)
        ⟨starH2HatToH1Hat L
            (starOperatorLift ⟨ψ.1, le_of_eq (starStdOperator_domain L hL D kMinus) ψ.2⟩),
          starOperatorLift_mem_starH10
            ⟨ψ.1, le_of_eq (starStdOperator_domain L hL D kMinus) ψ.2⟩⟩ φ := by
  let ψ' : starOperatorDomainSubmodule L hL D kMinus :=
    ⟨ψ.1, le_of_eq (starStdOperator_domain L hL D kMinus) ψ.2⟩
  have hibp := starDirichletFormConst_eq_sum_neg_secondDeriv L hL (twoPhaseConductivity D kMinus)
    (starOperatorLift ψ') (starOperatorLift_mem_starH10 ψ') (starOperatorLift_kirchhoff ψ') φ
  change _ = starDirichletFormConst L hL (twoPhaseConductivity D kMinus)
    ⟨WithLp.toLp 2 fun j : Fin N ↦ edgeH2ToH1 (L j) (starOperatorLift ψ' j),
      starOperatorLift_mem_starH10 ψ'⟩ φ
  rw [hibp, inner_starL2_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starStdOperator_apply_coe_eq, starH1HatToL2_apply, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real]

/-- **Variational-to-Strong `H²` Regularity Bridge**: if `u ∈ StarH10 L hL` and `g ∈ StarL2 L`
satisfy `a_k(u, φ) = ⟪g, φ⟫_{L²}` for all `φ ∈ StarH10 L hL`, and every conductivity
`twoPhaseConductivity D kMinus j ≠ 0`, then `starH1HatToL2 L u ∈ D(A)` and `A u = g`. -/
theorem exists_mem_domain_starStdOperator_eq_of_variational {N : ℕ} (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (D : ℕ) (kMinus : ℝ) (hkM : kMinus ≠ 0)
    (u : StarH10 L hL) (g : StarL2 L)
    (hvar : ∀ φ : StarH10 L hL,
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u φ =
        ⟪g, starH1HatToL2 L φ.1⟫_ℝ) :
    ∃ hu : starH1HatToL2 L u.1 ∈ (starStdOperator L hL D kMinus).domain,
      starStdOperator L hL D kMinus ⟨starH1HatToL2 L u.1, hu⟩ = g := by
  classical
  have hk_nz : ∀ j : Fin N, twoPhaseConductivity D kMinus j ≠ 0 := fun j ↦ by
    dsimp [twoPhaseConductivity]; split_ifs <;> [exact one_ne_zero; exact hkM]
  have hedge_reg : ∀ j : Fin N, ∃! Uj : EdgeH2 (L j), edgeH2ToH1 (L j) Uj = u.1 j := fun j ↦ by
    refine existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq (hL j) (u.1 j)
      ((twoPhaseConductivity D kMinus j)⁻¹ • g j) fun ψ hψ ↦ ?_
    obtain ⟨h0, hL'⟩ := (mem_w1p0Submodule_edgeOpen_iff (hL j) ψ).mp hψ
    let φhat : StarH1Hat L := WithLp.toLp 2 (fun i : Fin N ↦ if h : i = j then h ▸ ψ else 0)
    have hφ_mem : φhat ∈ starH10Submodule L hL := by
      refine mem_starH10Submodule_iff.mpr ⟨fun i l ↦ ?_, fun i ↦ ?_⟩
      · have hi : edgeTraceL (hL i) (φhat i) = 0 := by
          dsimp [φhat]; split_ifs with h <;> [subst h; simp]; exact hL'
        have hl : edgeTraceL (hL l) (φhat l) = 0 := by
          dsimp [φhat]; split_ifs with h <;> [subst h; simp]; exact hL'
        exact hi.trans hl.symm
      · dsimp [φhat]; split_ifs with h <;> [subst h; simp]; exact h0
    have htest := hvar ⟨φhat, hφ_mem⟩
    rw [starDirichletFormConst_apply, inner_starL2_eq_sum] at htest
    have hLhs : (∑ i : Fin N, twoPhaseConductivity D kMinus i *
          ⟪edgeDerivL2 (L i) (u.1 i), edgeDerivL2 (L i) (φhat i)⟫_ℝ) =
        twoPhaseConductivity D kMinus j * ⟪edgeDerivL2 (L j) (u.1 j), edgeDerivL2 (L j) ψ⟫_ℝ := by
      rw [Finset.sum_eq_single j]
      · simp [φhat]
      · intro i _ hij; have hi0 : φhat i = 0 := by simp [φhat, hij]
        simp [hi0]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hRhs : (∑ i : Fin N, ⟪g i, starH1HatToL2 L φhat i⟫_ℝ) = ⟪g j, edgeValueL2 (L j) ψ⟫_ℝ := by
      rw [Finset.sum_eq_single j]
      · simp [φhat]
      · intro i _ hij; have hi0 : φhat i = 0 := by simp [φhat, hij]
        simp [hi0]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hLhs, hRhs] at htest
    rw [inner_smul_left, RCLike.conj_to_real, ← htest, inv_mul_cancel_left₀ (hk_nz j)]
  let U : StarH2Hat L := fun j ↦ (hedge_reg j).choose
  have hU_eq : ∀ j : Fin N, edgeH2ToH1 (L j) (U j) = u.1 j := fun j ↦
    (hedge_reg j).choose_spec.1
  have hU_sec : ∀ j : Fin N,
      -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 (L j) (U j)) = g j := fun j ↦ by
    have hneg := neg_edgeSecondDerivL2_eq_of_forall_w1p0_inner_edgeDerivL2_eq (hL j)
      (U := U j) (g := (twoPhaseConductivity D kMinus j)⁻¹ • g j) fun ψ hψ ↦ by
        rw [hU_eq j]
        obtain ⟨h0, hL'⟩ := (mem_w1p0Submodule_edgeOpen_iff (hL j) ψ).mp hψ
        let φhat : StarH1Hat L := WithLp.toLp 2 (fun i : Fin N ↦ if h : i = j then h ▸ ψ else 0)
        have hφ_mem : φhat ∈ starH10Submodule L hL := by
          refine mem_starH10Submodule_iff.mpr ⟨fun i l ↦ ?_, fun i ↦ ?_⟩
          · have hi : edgeTraceL (hL i) (φhat i) = 0 := by
              dsimp [φhat]; split_ifs with h <;> [subst h; simp]; exact hL'
            have hl : edgeTraceL (hL l) (φhat l) = 0 := by
              dsimp [φhat]; split_ifs with h <;> [subst h; simp]; exact hL'
            exact hi.trans hl.symm
          · dsimp [φhat]; split_ifs with h <;> [subst h; simp]; exact h0
        have htest := hvar ⟨φhat, hφ_mem⟩
        rw [starDirichletFormConst_apply, inner_starL2_eq_sum] at htest
        have hLhs : (∑ i : Fin N, twoPhaseConductivity D kMinus i *
              ⟪edgeDerivL2 (L i) (u.1 i), edgeDerivL2 (L i) (φhat i)⟫_ℝ) =
            twoPhaseConductivity D kMinus j *
              ⟪edgeDerivL2 (L j) (u.1 j), edgeDerivL2 (L j) ψ⟫_ℝ := by
          rw [Finset.sum_eq_single j]
          · simp [φhat]
          · intro i _ hij; have hi0 : φhat i = 0 := by simp [φhat, hij]
            simp [hi0]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        have hRhs : (∑ i : Fin N, ⟪g i, starH1HatToL2 L φhat i⟫_ℝ) =
            ⟪g j, edgeValueL2 (L j) ψ⟫_ℝ := by
          rw [Finset.sum_eq_single j]
          · simp [φhat]
          · intro i _ hij; have hi0 : φhat i = 0 := by simp [φhat, hij]
            simp [hi0]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        rw [hLhs, hRhs] at htest
        rw [inner_smul_left, RCLike.conj_to_real, ← htest, inv_mul_cancel_left₀ (hk_nz j)]
    rw [neg_eq_iff_eq_neg] at hneg
    rw [hneg, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ (hk_nz j), one_smul]
  have hUH10 : starH2HatToH1Hat L U ∈ starH10Submodule L hL := by
    have heq : starH2HatToH1Hat L U = u.1 := PiLp.ext hU_eq
    rw [heq]; exact u.2
  have hUKirch :
      ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · let φhat : StarH1Hat L :=
        WithLp.toLp 2 (fun j : Fin N ↦ (1 / L j) • TauCeti.W1p.intervalCoord)
      have hφ_mem : φhat ∈ starH10Submodule L hL := by
        refine mem_starH10Submodule_iff.mpr ⟨fun i j ↦ ?_, fun j ↦ by simp [φhat]⟩
        have htr : ∀ l : Fin N, edgeTraceL (hL l) (φhat l) = 1 := fun l ↦ by
          simp [φhat, inv_mul_cancel₀ (hL l).ne']
        exact (htr i).trans (htr j).symm
      have htest := hvar ⟨φhat, hφ_mem⟩
      rw [starDirichletFormConst_apply] at htest
      have hLhs : (∑ j : Fin N, twoPhaseConductivity D kMinus j *
            ⟪edgeDerivL2 (L j) (u.1 j), edgeDerivL2 (L j) (φhat j)⟫_ℝ) =
          ∑ j : Fin N, twoPhaseConductivity D kMinus j *
            (edgeH2DerivTraceL (hL j) (U j) -
              (1 / L j) * ⟪edgeSecondDerivL2 (L j) (U j),
                edgeValueL2 (L j) TauCeti.W1p.intervalCoord⟫_ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hibp := inner_edgeSecondDerivL2_eq (hL j) (U j) (φhat j)
        have htr0 : edgeTrace0 (hL j) (φhat j) = 0 := by simp [φhat]
        have htrL : edgeTraceL (hL j) (φhat j) = 1 := by
          simp [φhat, inv_mul_cancel₀ (hL j).ne']
        rw [hU_eq j, htr0, htrL, mul_zero, sub_zero, mul_one] at hibp
        have hval : edgeValueL2 (L j) (φhat j) =
            (1 / L j) • edgeValueL2 (L j) TauCeti.W1p.intervalCoord := by simp [φhat]
        rw [hval, inner_smul_right] at hibp
        congr 1; linarith
      have hRhs : ⟪g, starH1HatToL2 L φhat⟫_ℝ =
          ∑ j : Fin N, twoPhaseConductivity D kMinus j *
            (-((1 / L j) * ⟪edgeSecondDerivL2 (L j) (U j),
              edgeValueL2 (L j) TauCeti.W1p.intervalCoord⟫_ℝ)) := by
        rw [inner_starL2_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hU_sec j, starH1HatToL2_apply,
          show φhat j = (1 / L j) • TauCeti.W1p.intervalCoord from rfl,
          map_smul, inner_neg_left, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        ring
      rw [hLhs, hRhs] at htest
      have hdiff := sub_eq_zero.mpr htest
      rw [← Finset.sum_sub_distrib] at hdiff
      refine hdiff.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hu_eq : starH2HatToL2 L U = starH1HatToL2 L u.1 :=
    PiLp.ext fun j ↦ by simp [starH2HatToL2_apply, hU_eq j]
  have hmem : starH1HatToL2 L u.1 ∈ (starStdOperator L hL D kMinus).domain :=
    hu_eq ▸ starH2HatToL2_mem_starOperatorDomainSubmodule hUH10 hUKirch
  refine ⟨hmem, PiLp.ext fun j ↦ ?_⟩
  have hdom_eq : (⟨starH1HatToL2 L u.1, hmem⟩ : (starStdOperator L hL D kMinus).domain) =
      ⟨starH2HatToL2 L U, hu_eq.symm ▸ hmem⟩ := Subtype.ext hu_eq.symm
  rw [hdom_eq, starStdOperator_apply_of_lift, hU_sec j]

/-- **Proposition 5.1 (Symmetry)**: `starStdOperator L hL D kMinus` is formally self-adjoint
on `StarL2 L` for all `L`, `D`, `kMinus`. -/
theorem isFormalAdjoint_starStdOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus : ℝ) :
    (starStdOperator L hL D kMinus).IsFormalAdjoint (starStdOperator L hL D kMinus) := by
  intro ψ φ
  let φ' : starOperatorDomainSubmodule L hL D kMinus :=
    ⟨φ.1, by rw [← starStdOperator_domain]; exact φ.2⟩
  let ψ' : starOperatorDomainSubmodule L hL D kMinus :=
    ⟨ψ.1, by rw [← starStdOperator_domain]; exact ψ.2⟩
  let φH10 : StarH10 L hL :=
    ⟨starH2HatToH1Hat L (starOperatorLift φ'), starOperatorLift_mem_starH10 φ'⟩
  let ψH10 : StarH10 L hL :=
    ⟨starH2HatToH1Hat L (starOperatorLift ψ'), starOperatorLift_mem_starH10 ψ'⟩
  have h1 : ⟪starStdOperator L hL D kMinus ψ, (φ : StarL2 L)⟫_ℝ =
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) ψH10 φH10 := by
    rw [← starH2HatToL2_starOperatorLift φ', ← starH1HatToL2_starH2HatToH1Hat]
    exact inner_starStdOperator_eq_starDirichletFormConst L hL D kMinus ψ φH10
  have h2 : ⟪(ψ : StarL2 L), starStdOperator L hL D kMinus φ⟫_ℝ =
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) φH10 ψH10 := by
    rw [real_inner_comm, ← starH2HatToL2_starOperatorLift ψ', ← starH1HatToL2_starH2HatToH1Hat]
    exact inner_starStdOperator_eq_starDirichletFormConst L hL D kMinus φ ψH10
  have hsymm : starDirichletFormConst L hL (twoPhaseConductivity D kMinus) ψH10 φH10 =
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) φH10 ψH10 := by
    rw [starDirichletFormConst_apply, starDirichletFormConst_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]
  exact h1.trans (hsymm.trans h2.symm)

/-! ### Unconditional $T$-coercivity of shifted `a_k`, self-adjointness, and compact resolvent -/

/-- The canonical harmonic vector `e_harm ∈ StarH10 L hL` equal to `x / L j` on every edge `j`,
taking central vertex value `1`. -/
private def starHarmonicBasisVector {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    StarH10 L hL :=
  ⟨WithLp.toLp 2 (fun j : Fin N ↦ (1 / L j) • TauCeti.W1p.intervalCoord),
    mem_starH10Submodule_iff.mpr ⟨fun i j ↦ by
      have htr : ∀ l : Fin N, edgeTraceL (hL l) ((1 / L l) • TauCeti.W1p.intervalCoord) = 1 :=
        fun l ↦ by simp [inv_mul_cancel₀ (hL l).ne']
      exact (htr i).trans (htr j).symm, fun j ↦ by simp⟩⟩

private theorem starHarmonicBasisVector_traceL {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (j : Fin N) : edgeTraceL (hL j) ((starHarmonicBasisVector L hL).1 j) = 1 := by
  simp [starHarmonicBasisVector, inv_mul_cancel₀ (hL j).ne']

private theorem starHarmonicBasisVector_ne_zero {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) : starHarmonicBasisVector L hL ≠ 0 := by
  intro h0
  let j₀ : Fin N := ⟨0, hN⟩
  have htr : edgeTraceL (hL j₀) ((starHarmonicBasisVector L hL).1 j₀) = 0 := by
    have hj := congrArg (fun x : StarH1Hat L ↦ x j₀) (congrArg Subtype.val h0)
    change (starHarmonicBasisVector L hL).1 j₀ = 0 at hj
    rw [hj, map_zero]
  rw [starHarmonicBasisVector_traceL] at htr; exact one_ne_zero htr

private theorem starH1HatToL2_starHarmonicBasisVector_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    starH1HatToL2 L (starHarmonicBasisVector L hL).1 ≠ 0 := by
  intro h0
  exact starHarmonicBasisVector_ne_zero hN hL
    (Subtype.ext (starH1HatToL2_injective L (h0.trans (map_zero (starH1HatToL2 L)).symm)))

private theorem starDirichletFormConst_harmonic_left {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus : ℝ) (j₀ : Fin N) (φ : StarH10 L hL) :
    starDirichletFormConst L hL (twoPhaseConductivity D kMinus)
        (starHarmonicBasisVector L hL) φ =
      (∑ j : Fin N, twoPhaseConductivity D kMinus j / L j) * edgeTraceL (hL j₀) (φ.1 j₀) := by
  obtain ⟨hφL, hφ0⟩ := mem_starH10Submodule_iff.mp φ.2
  rw [starDirichletFormConst_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (fun x ↦ edgeDerivL2 (L j) TauCeti.W1p.intervalCoord x *
        edgeDerivL2 (L j) (φ.1 j) x) =ᵐ[volume.restrict (Ioo 0 (L j))]
      fun x ↦ edgeDerivL2 (L j) (φ.1 j) x := by
    filter_upwards [edgeDerivL2_intervalCoord_ae (L j)] with x hx; rw [hx, one_mul]
  change twoPhaseConductivity D kMinus j *
      ⟪edgeDerivL2 (L j) ((1 / L j) • TauCeti.W1p.intervalCoord), edgeDerivL2 (L j) (φ.1 j)⟫_ℝ = _
  rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_edgeL2_eq_setIntegral,
    integral_congr_ae h1, setIntegral_edgeDerivL2_eq_sub (hL j), hφ0 j, sub_zero, hφL j j₀]
  ring

private theorem starH10_mem_of_signFlip_pinned {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (D : ℕ) {u : StarH10 L hL} (j₀ : Fin N) (htr0 : edgeTraceL (hL j₀) (u.1 j₀) = 0) :
    WithLp.toLp 2 (fun j : Fin N ↦ (if j.val < D then (1 : ℝ) else -1) • u.1 j) ∈
      starH10Submodule L hL := by
  obtain ⟨huL, hu0⟩ := mem_starH10Submodule_iff.mp u.2
  refine mem_starH10Submodule_iff.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [map_smul, huL i j₀, huL j j₀, htr0, smul_zero]
  · simp only [map_smul, hu0 j, smul_zero]

private def starH10SubtypeL {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    StarH10 L hL →L[ℝ] StarH1Hat L :=
  LinearMap.mkContinuous (starH10Submodule L hL).subtype 1 fun u ↦ by
    rw [one_mul, Submodule.coe_subtype, Submodule.norm_coe]

private theorem starH10SubtypeL_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (u : StarH10 L hL) : starH10SubtypeL L hL u = u.1 := rfl

private def starH10ToL2 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    StarH10 L hL →L[ℝ] StarL2 L :=
  (starH1HatToL2 L).comp (starH10SubtypeL L hL)

private theorem starH10ToL2_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (u : StarH10 L hL) : starH10ToL2 L hL u = starH1HatToL2 L u.1 := rfl

private theorem norm_starH10ToL2_le {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (u : StarH10 L hL) : ‖starH10ToL2 L hL u‖ ≤ ‖u‖ := by
  have hsq : ‖starH10ToL2 L hL u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hcoe : ‖u‖ = ‖(u : StarH1Hat L)‖ := (Submodule.norm_coe u).symm
    rw [starH10ToL2_apply, hcoe, norm_starL2_sq_eq_sum, norm_starH1Hat_sq_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [starH1HatToL2_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_edgeValueL2_le (u.1 j)) 2
  nlinarith [norm_nonneg (starH10ToL2 L hL u), norm_nonneg u]

private theorem isCompactOperator_starH10ToL2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    IsCompactOperator (starH10ToL2 L hL) :=
  (isCompactOperator_starH1HatToL2 hL).comp_clm (starH10SubtypeL L hL)

private def starSignFlipHat {N : ℕ} (L : Fin N → ℝ) (D : ℕ) : StarH1Hat L →L[ℝ] StarH1Hat L :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeH1 (L j))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦
      (if j.val < D then (1 : ℝ) else -1) • starH1HatProj L j)

private theorem starSignFlipHat_apply {N : ℕ} (L : Fin N → ℝ) (D : ℕ)
    (u : StarH1Hat L) (j : Fin N) :
    starSignFlipHat L D u j = (if j.val < D then (1 : ℝ) else -1) • u j := by
  simp only [starSignFlipHat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private theorem starSignFlipHat_inv {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (u : StarH1Hat L) :
    starSignFlipHat L D (starSignFlipHat L D u) = u :=
  PiLp.ext fun j ↦ by
    rw [starSignFlipHat_apply, starSignFlipHat_apply, smul_smul]; split_ifs <;> simp

private theorem norm_starSignFlipHat {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (u : StarH1Hat L) :
    ‖starSignFlipHat L D u‖ = ‖u‖ := by
  have hsq : ‖starSignFlipHat L D u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_starH1Hat_sq_eq_sum, norm_starH1Hat_sq_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [starSignFlipHat_apply, norm_smul, Real.norm_eq_abs]
    split_ifs <;> simp
  nlinarith [norm_nonneg (starSignFlipHat L D u), norm_nonneg u]

private def starVertexTrace {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j₀ : Fin N) :
    StarH10 L hL →L[ℝ] ℝ :=
  (edgeTraceL (hL j₀)).comp ((starH1HatProj L j₀).comp (starH10SubtypeL L hL))

private theorem starVertexTrace_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (j₀ : Fin N) (u : StarH10 L hL) :
    starVertexTrace L hL j₀ u = edgeTraceL (hL j₀) (u.1 j₀) := by
  simp [starVertexTrace, starH10SubtypeL_apply]

private theorem starVertexTrace_harmonic {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (j₀ : Fin N) :
    starVertexTrace L hL j₀ (starHarmonicBasisVector L hL) = 1 := by
  rw [starVertexTrace_apply, starHarmonicBasisVector_traceL]

private def starProjZeroTrace {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j₀ : Fin N) :
    StarH10 L hL →L[ℝ] StarH10 L hL :=
  ContinuousLinearMap.id ℝ _ -
    (starVertexTrace L hL j₀).smulRight (starHarmonicBasisVector L hL)

private theorem starProjZeroTrace_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (j₀ : Fin N) (u : StarH10 L hL) :
    starProjZeroTrace L hL j₀ u =
      u - starVertexTrace L hL j₀ u • starHarmonicBasisVector L hL := rfl

private theorem starProjZeroTrace_trace {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (j₀ j : Fin N) (u : StarH10 L hL) :
    edgeTraceL (hL j) ((starProjZeroTrace L hL j₀ u).1 j) = 0 := by
  let e := starHarmonicBasisVector L hL
  obtain ⟨huL, _⟩ := mem_starH10Submodule_iff.mp u.2
  obtain ⟨heL, _⟩ := mem_starH10Submodule_iff.mp e.2
  rw [starProjZeroTrace_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower, PiLp.sub_apply,
    PiLp.smul_apply, map_sub, map_smul, smul_eq_mul, starVertexTrace_apply, huL j j₀, heL j j₀,
    starHarmonicBasisVector_traceL, mul_one, sub_self]

private theorem starProjZeroTrace_harmonic {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (j₀ : Fin N) :
    starProjZeroTrace L hL j₀ (starHarmonicBasisVector L hL) = 0 := by
  rw [starProjZeroTrace_apply, starVertexTrace_harmonic, one_smul, sub_self]

private def starSignFlipZero {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) : StarH10 L hL →L[ℝ] StarH10 L hL :=
  let P₀ := starProjZeroTrace L hL j₀
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨starSignFlipHat L D (P₀ u).1, by
          rw [show starSignFlipHat L D (P₀ u).1 = WithLp.toLp 2 (fun j : Fin N ↦
              (if j.val < D then (1 : ℝ) else -1) • (P₀ u).1 j) from
            PiLp.ext (starSignFlipHat_apply L D (P₀ u).1)]
          exact starH10_mem_of_signFlip_pinned hL D j₀ (starProjZeroTrace_trace hL j₀ j₀ u)⟩
      map_add' := fun u v ↦ Subtype.ext <| by simp [map_add]
      map_smul' := fun c u ↦ Subtype.ext <| by simp [map_smul] }
    ‖P₀‖ fun u ↦ by
      change ‖starSignFlipHat L D (P₀ u).1‖ ≤ ‖P₀‖ * ‖u‖
      rw [norm_starSignFlipHat, Submodule.norm_coe]
      exact P₀.le_opNorm u

private theorem starSignFlipZero_coe {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) (u : StarH10 L hL) :
    (starSignFlipZero L hL D j₀ u).1 =
      starSignFlipHat L D (starProjZeroTrace L hL j₀ u).1 := rfl

private theorem starVertexTrace_starSignFlipZero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) (u : StarH10 L hL) :
    starVertexTrace L hL j₀ (starSignFlipZero L hL D j₀ u) = 0 := by
  rw [starVertexTrace_apply, starSignFlipZero_coe, starSignFlipHat_apply, map_smul,
    starProjZeroTrace_trace, smul_zero]

private theorem norm_starSignFlipZero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) (u : StarH10 L hL) :
    ‖starSignFlipZero L hL D j₀ u‖ = ‖starProjZeroTrace L hL j₀ u‖ := by
  change ‖(starSignFlipZero L hL D j₀ u).1‖ = ‖(starProjZeroTrace L hL j₀ u).1‖
  rw [starSignFlipZero_coe, norm_starSignFlipHat]

private def starShiftedTMap {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) (sΔ : ℝ) : StarH10 L hL →L[ℝ] StarH10 L hL :=
  starSignFlipZero L hL D j₀ +
    (sΔ • starVertexTrace L hL j₀).smulRight (starHarmonicBasisVector L hL)

private theorem starShiftedTMap_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) (sΔ : ℝ) (u : StarH10 L hL) :
    starShiftedTMap L hL D j₀ sΔ u =
      starSignFlipZero L hL D j₀ u +
        (sΔ * starVertexTrace L hL j₀ u) • starHarmonicBasisVector L hL := by
  simp [starShiftedTMap, ContinuousLinearMap.smulRight_apply]

private theorem starShiftedTMap_inv {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (D : ℕ) (j₀ : Fin N) {sΔ : ℝ} (hsΔ : sΔ ^ 2 = 1) (u : StarH10 L hL) :
    starShiftedTMap L hL D j₀ sΔ (starShiftedTMap L hL D j₀ sΔ u) = u := by
  let P₀ := starProjZeroTrace L hL j₀
  let S₀ := starSignFlipZero L hL D j₀
  let vTr := starVertexTrace L hL j₀
  let TMap := starShiftedTMap L hL D j₀ sΔ
  have hvTu : vTr (TMap u) = sΔ * vTr u := by
    rw [starShiftedTMap_apply, map_add, starVertexTrace_starSignFlipZero, zero_add, map_smul,
      smul_eq_mul, starVertexTrace_harmonic, mul_one]
  have hP₀S₀ : P₀ (S₀ u) = S₀ u := by
    rw [starProjZeroTrace_apply, starVertexTrace_starSignFlipZero, zero_smul, sub_zero]
  have hP₀T : P₀ (TMap u) = S₀ u := by
    rw [starShiftedTMap_apply, map_add, hP₀S₀, map_smul, starProjZeroTrace_harmonic, smul_zero,
      add_zero]
  have hS₀T : S₀ (TMap u) = P₀ u := by
    apply Subtype.ext
    rw [starSignFlipZero_coe, show starProjZeroTrace L hL j₀ (TMap u) = S₀ u from hP₀T,
      starSignFlipZero_coe, starSignFlipHat_inv]
  rw [starShiftedTMap_apply, hS₀T, hvTu, ← mul_assoc, ← sq, hsΔ, one_mul,
    starProjZeroTrace_apply, sub_add_cancel]

private lemma shifted_coercivity_algebra {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (a : E →L[ℝ] E →L[ℝ] ℝ) (ι : E →L[ℝ] F)
    {μ sΔ S c₁ ε c₀ c : ℝ} {u u₀ s₀ e Tu : E}
    (hι_le : ∀ x : E, ‖ι x‖ ≤ ‖x‖)
    (hsΔ_sq : sΔ ^ 2 = 1) (hsΔ_abs : |sΔ| = 1) (hsΔ_S : 0 ≤ sΔ * S)
    (hc₁_pos : 0 < c₁) (hε_eq : ε = c₁ / 8) (hμ_eq : μ = -(sΔ * ε))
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
      ha_u₀_e, ha_e_s₀, ha_e_e]
    ring
  have hι_val : ⟪ι u, ι Tu⟫_ℝ =
      ⟪ι u₀, ι s₀⟫_ℝ + (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ + c * ⟪ι e, ι s₀⟫_ℝ +
        (sΔ * c ^ 2) * ‖ι e‖ ^ 2 := by
    rw [hu_eq, hTu_eq, map_add, map_smul, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hB_expand : shiftedBilinearForm a ι μ u Tu =
      a u₀ s₀ + (sΔ * S + (c₁ / 8) * ‖ι e‖ ^ 2) * c ^ 2 -
        μ * ⟪ι u₀, ι s₀⟫_ℝ - μ * (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ - μ * c * ⟪ι e, ι s₀⟫_ℝ := by
    rw [shiftedBilinearForm_apply, ha_val, hι_val]
    have hμs : -(μ * ((sΔ * c ^ 2) * ‖ι e‖ ^ 2)) = (c₁ / 8) * ‖ι e‖ ^ 2 * c ^ 2 := by
      rw [hμ_eq]; linear_combination ((c₁ / 8) * c ^ 2 * ‖ι e‖ ^ 2) * hsΔ_sq
    linear_combination hμs
  have hterm1 : |μ * ⟪ι u₀, ι s₀⟫_ℝ| ≤ (c₁ / 8) * ‖u₀‖ ^ 2 := by
    calc |μ * ⟪ι u₀, ι s₀⟫_ℝ|
        = (c₁ / 8) * |⟪ι u₀, ι s₀⟫_ℝ| := by rw [abs_mul, hμ_abs]
      _ ≤ (c₁ / 8) * (‖ι u₀‖ * ‖ι s₀‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hε_pos.le
      _ ≤ (c₁ / 8) * (‖u₀‖ * ‖s₀‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hι_le u₀) (hι_le s₀) (norm_nonneg _) (norm_nonneg _)) hε_pos.le
      _ = (c₁ / 8) * ‖u₀‖ ^ 2 := by rw [hs₀_norm, sq]
  have hterm2 : |μ * (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ| ≤ (c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖ := by
    calc |μ * (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ|
        = (c₁ / 8) * |c| * |⟪ι u₀, ι e⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_mul, hμ_abs, hsΔ_abs, one_mul]
      _ ≤ (c₁ / 8) * |c| * (‖ι u₀‖ * ‖ι e‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (c₁ / 8) * |c| * (‖u₀‖ * ‖ι e‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hι_le u₀) (norm_nonneg _)) (by positivity)
      _ = (c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖ := by ring
  have hterm3 : |μ * c * ⟪ι e, ι s₀⟫_ℝ| ≤ (c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖ := by
    calc |μ * c * ⟪ι e, ι s₀⟫_ℝ|
        = (c₁ / 8) * |c| * |⟪ι e, ι s₀⟫_ℝ| := by rw [abs_mul, abs_mul, hμ_abs]
      _ ≤ (c₁ / 8) * |c| * (‖ι e‖ * ‖ι s₀‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (c₁ / 8) * |c| * (‖ι e‖ * ‖s₀‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hι_le s₀) (norm_nonneg _)) (by positivity)
      _ = (c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖ := by rw [hs₀_norm]; ring
  have hlower : (3 * c₁ / 8) * ‖u₀‖ ^ 2 + (3 * c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) ≤
      shiftedBilinearForm a ι μ u Tu := by
    have h1 : -((c₁ / 8) * ‖u₀‖ ^ 2) ≤ -(μ * ⟪ι u₀, ι s₀⟫_ℝ) := by linarith [(abs_le.mp hterm1).2]
    have h2 : -((c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖) ≤ -(μ * (sΔ * c) * ⟪ι u₀, ι e⟫_ℝ) := by
      linarith [(abs_le.mp hterm2).2]
    have h3 : -((c₁ / 8) * |c| * ‖u₀‖ * ‖ι e‖) ≤ -(μ * c * ⟪ι e, ι s₀⟫_ℝ) := by
      linarith [(abs_le.mp hterm3).2]
    have hS_nn : 0 ≤ sΔ * S * c ^ 2 := mul_nonneg hsΔ_S (sq_nonneg c)
    have hsq' : (c₁ / 4) * |c| * ‖u₀‖ * ‖ι e‖ ≤
        (c₁ / 2) * ‖u₀‖ ^ 2 + (c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) := by
      have h : 0 ≤ c₁ * (4 * ‖u₀‖ - |c| * ‖ι e‖) ^ 2 := mul_nonneg hc₁_pos.le (sq_nonneg _)
      have h_eq : c₁ * (4 * ‖u₀‖ - |c| * ‖ι e‖) ^ 2 =
          16 * (c₁ * ‖u₀‖ ^ 2) - 32 * ((c₁ / 4) * |c| * ‖u₀‖ * ‖ι e‖) +
            c₁ * (|c| ^ 2 * ‖ι e‖ ^ 2) := by ring
      rw [h_eq, sq_abs c] at h
      linarith
    rw [hB_expand]
    linarith [ha_u₀_s₀, h1, h2, h3, hS_nn, hsq']
  have hu_norm_sq : ‖u‖ ^ 2 ≤ 2 * ‖u₀‖ ^ 2 + 2 * (c ^ 2 * ‖e‖ ^ 2) := by
    have htri : ‖u‖ ≤ ‖u₀‖ + |c| * ‖e‖ := by
      rw [hu_eq]
      exact (norm_add_le u₀ (c • e)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    have hsq1 : ‖u‖ ^ 2 ≤ (‖u₀‖ + |c| * ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) htri 2
    have hsq2 : 0 ≤ (‖u₀‖ - |c| * ‖e‖) ^ 2 := sq_nonneg _
    have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
    nlinarith
  have hupper :
      c₀ * ‖u‖ ^ 2 ≤ (3 * c₁ / 8) * ‖u₀‖ ^ 2 + (3 * c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) := by
    calc c₀ * ‖u‖ ^ 2
        ≤ c₀ * (2 * ‖u₀‖ ^ 2 + 2 * (c ^ 2 * ‖e‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hu_norm_sq hc₀_nn
      _ = (2 * c₀) * ‖u₀‖ ^ 2 + (2 * c₀ * ‖e‖ ^ 2) * c ^ 2 := by ring
      _ ≤ (3 * c₁ / 8) * ‖u₀‖ ^ 2 + ((3 * c₁ / 32) * ‖ι e‖ ^ 2) * c ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hc₀_1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hc₀_2 (sq_nonneg _))
      _ = (3 * c₁ / 8) * ‖u₀‖ ^ 2 + (3 * c₁ / 32) * (c ^ 2 * ‖ι e‖ ^ 2) := by ring
  exact hupper.trans hlower

private theorem exists_mu_isTCoercive_starShiftedForm {N : ℕ} (hN : 1 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ μ : ℝ, IsTCoercive
      (shiftedBilinearForm (starDirichletFormConst L hL (twoPhaseConductivity D kMinus))
        (starH10ToL2 L hL) μ) := by
  classical
  let ι : StarH10 L hL →L[ℝ] StarL2 L := starH10ToL2 L hL
  let a := starDirichletFormConst L hL (twoPhaseConductivity D kMinus)
  let j₀ : Fin N := ⟨0, hN⟩
  let e : StarH10 L hL := starHarmonicBasisVector L hL
  have he_norm_pos : 0 < ‖ι e‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (starH1HatToL2_starHarmonicBasisVector_ne_zero hN hL))
  let S : ℝ := ∑ j : Fin N, twoPhaseConductivity D kMinus j / L j
  let vTrace := starVertexTrace L hL j₀
  let P₀ := starProjZeroTrace L hL j₀
  let S₀ := starSignFlipZero L hL D j₀
  have hι_le : ∀ u : StarH10 L hL, ‖ι u‖ ≤ ‖u‖ := norm_starH10ToL2_le L hL
  let sΔ : ℝ := if 0 ≤ S then 1 else -1
  have hsΔ_sq : sΔ ^ 2 = 1 := by dsimp [sΔ]; split_ifs <;> norm_num
  have hsΔ_abs : |sΔ| = 1 := by dsimp [sΔ]; split_ifs <;> norm_num
  have hsΔ_S : 0 ≤ sΔ * S := by dsimp [sΔ]; split_ifs with hS <;> linarith
  let TMap := starShiftedTMap L hL D j₀ sΔ
  let T : StarH10 L hL ≃L[ℝ] StarH10 L hL :=
    ContinuousLinearEquiv.equivOfInverse TMap TMap
      (starShiftedTMap_inv hL D j₀ hsΔ_sq) (starShiftedTMap_inv hL D j₀ hsΔ_sq)
  have hT_apply : ∀ u : StarH10 L hL, T u = S₀ u + (sΔ * vTrace u) • e :=
    starShiftedTMap_apply hL D j₀ sΔ
  let kMin : ℝ := min 1 |kMinus|
  have hkMin_pos : 0 < kMin := lt_min zero_lt_one (abs_pos.mpr hkM.ne)
  let LMax : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ L
  have hL_le : ∀ j : Fin N, L j ≤ LMax := fun j ↦ Finset.le_sup' L (Finset.mem_univ j)
  let c₁ : ℝ := kMin / (1 + LMax ^ 2)
  have hc₁_pos : 0 < c₁ := div_pos hkMin_pos (by positivity)
  let ε : ℝ := c₁ / 8
  let μ : ℝ := -(sΔ * ε)
  have he_h1_pos : 0 < ‖e‖ ^ 2 :=
    lt_of_lt_of_le he_norm_pos (pow_le_pow_left₀ (norm_nonneg _) (hι_le e) 2)
  let c₀ : ℝ := min (3 * c₁ / 16) (3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨μ, IsTCoercive.of_apply_right T hc₀_pos fun u ↦ ?_⟩
  set u₀ : StarH10 L hL := P₀ u
  set c : ℝ := vTrace u
  have hu_decomp : u = u₀ + c • e := by
    dsimp [u₀, c, P₀, vTrace, e]
    rw [starProjZeroTrace_apply, sub_add_cancel]
  have ha_symm : ∀ x y : StarH10 L hL, a x y = a y x := fun x y ↦ by
    dsimp [a]; rw [starDirichletFormConst_apply, starDirichletFormConst_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]
  have ha_e_u₀ : a e u₀ = 0 := by
    rw [starDirichletFormConst_harmonic_left L hL D kMinus j₀ u₀,
      starProjZeroTrace_trace, mul_zero]
  have ha_u₀_e : a u₀ e = 0 := (ha_symm u₀ e).trans ha_e_u₀
  have ha_e_S₀ : a e (S₀ u) = 0 := by
    rw [starDirichletFormConst_harmonic_left L hL D kMinus j₀ (S₀ u),
      ← starVertexTrace_apply, starVertexTrace_starSignFlipZero, mul_zero]
  have ha_e_e : a e e = S := by
    rw [starDirichletFormConst_harmonic_left L hL D kMinus j₀ e,
      starHarmonicBasisVector_traceL hL j₀, mul_one]
  have ha_u₀_S₀ : c₁ * ‖u₀‖ ^ 2 ≤ a u₀ (S₀ u) := by
    have hform : a u₀ (S₀ u) =
        ∑ j : Fin N, |twoPhaseConductivity D kMinus j| * ‖edgeDerivL2 (L j) (u₀.1 j)‖ ^ 2 := by
      simp only [a, starDirichletFormConst_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change twoPhaseConductivity D kMinus j *
          ⟪edgeDerivL2 (L j) (u₀.1 j), edgeDerivL2 (L j) ((S₀ u).1 j)⟫_ℝ = _
      rw [starSignFlipZero_coe, starSignFlipHat_apply, map_smul, inner_smul_right,
        real_inner_self_eq_norm_sq, ← mul_assoc]
      congr 1
      dsimp [twoPhaseConductivity]; split_ifs
      · simp
      · rw [mul_neg_one, abs_of_neg hkM]
    have hk_le : ∀ j : Fin N, kMin ≤ |twoPhaseConductivity D kMinus j| := fun j ↦ by
      dsimp [kMin, twoPhaseConductivity]; split_ifs
      · simp
      · exact min_le_right 1 |kMinus|
    have hsum_le : kMin * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u₀.1 j)‖ ^ 2 ≤ a u₀ (S₀ u) := by
      rw [hform, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hk_le j) (sq_nonneg _)
    have hpoinc := norm_starH10_sq_le_sum_edgeDerivL2_sq hL_le u₀
    have hden_pos : (0 : ℝ) < 1 + LMax ^ 2 := by positivity
    calc c₁ * ‖u₀‖ ^ 2
        ≤ c₁ * ((1 + LMax ^ 2) * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u₀.1 j)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpoinc hc₁_pos.le
      _ = kMin * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u₀.1 j)‖ ^ 2 := by
          dsimp [c₁]; field_simp [hden_pos.ne']
      _ ≤ a u₀ (S₀ u) := hsum_le
  have hc₀_1 : 2 * c₀ ≤ 3 * c₁ / 8 :=
    by linarith [min_le_left (3 * c₁ / 16) (3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2))]
  have hc₀_2 : 2 * c₀ * ‖e‖ ^ 2 ≤ (3 * c₁ / 32) * ‖ι e‖ ^ 2 := by
    have hle := min_le_right (3 * c₁ / 16) (3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2))
    have hmul := mul_le_mul_of_nonneg_right hle he_h1_pos.le
    have he1 : ‖e‖ ≠ 0 := fun h ↦ by
      rw [h, zero_pow two_ne_zero] at he_h1_pos; exact lt_irrefl 0 he_h1_pos
    have hsimp :
        3 * c₁ * ‖ι e‖ ^ 2 / (64 * ‖e‖ ^ 2) * ‖e‖ ^ 2 = (3 * c₁ / 64) * ‖ι e‖ ^ 2 := by
      field_simp [he1]
    linarith
  exact shifted_coercivity_algebra a ι hι_le hsΔ_sq hsΔ_abs hsΔ_S hc₁_pos rfl rfl hc₀_1 hc₀_2
    hc₀_pos.le hu_decomp (hT_apply u) ha_u₀_e ha_e_S₀ ha_e_e ha_u₀_S₀
    (norm_starSignFlipZero hL D j₀ u)

private theorem exists_isResolventAt_isCompactOperator_of_isTCoercive_starShiftedForm
    {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus μ : ℝ} (hkM : kMinus ≠ 0)
    (hT : IsTCoercive
      (shiftedBilinearForm (starDirichletFormConst L hL (twoPhaseConductivity D kMinus))
        (starH10ToL2 L hL) μ)) :
    ∃ R : StarL2 L →L[ℝ] StarL2 L,
      (starStdOperator L hL D kMinus).IsResolventAt μ R ∧ IsCompactOperator R := by
  refine ⟨tCoerciveResolventCLM hT, isResolventAt_tCoerciveResolventCLM
      (isFormalAdjoint_starStdOperator L hL D kMinus) ?_ hT,
    isCompactOperator_tCoerciveResolventCLM hT (isCompactOperator_starH10ToL2 hL)⟩
  intro u g hsol
  have hvar : ∀ φ : StarH10 L hL,
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u φ =
        ⟪g + μ • starH10ToL2 L hL u, starH1HatToL2 L φ.1⟫_ℝ := fun φ ↦ by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, ← starH10ToL2_apply L hL φ]
    have hφ := hsol φ
    linarith
  obtain ⟨hu, hAu⟩ :=
    exists_mem_domain_starStdOperator_eq_of_variational L hL D kMinus hkM u
      (g + μ • starH10ToL2 L hL u) hvar
  have hu' : starH10ToL2 L hL u ∈ (starStdOperator L hL D kMinus).domain := by
    rw [starH10ToL2_apply]; exact hu
  refine ⟨hu', ?_⟩
  have hsub : (⟨starH10ToL2 L hL u, hu'⟩ : (starStdOperator L hL D kMinus).domain) =
      ⟨starH1HatToL2 L u.1, hu⟩ := Subtype.ext (starH10ToL2_apply L hL u)
  rw [hsub, hAu, add_sub_cancel_right]

/-- Unconditional existence of a compact real resolvent operator for `starStdOperator L hL D kMinus`
whenever `1 ≤ N`, `0 < L j`, and `kMinus < 0`. -/
theorem exists_isResolventAt_isCompactOperator_starStdOperator {N : ℕ} (hN : 1 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (μ : ℝ) (R : StarL2 L →L[ℝ] StarL2 L),
      (starStdOperator L hL D kMinus).IsResolventAt μ R ∧ IsCompactOperator R := by
  obtain ⟨μ, hT⟩ := exists_mu_isTCoercive_starShiftedForm hN L hL D hkM
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_isCompactOperator_of_isTCoercive_starShiftedForm L hL D hkM.ne hT
  exact ⟨μ, R, hR, hcomp⟩

/-- **Proposition 5.1**: for every `1 ≤ N`, positive edge lengths
`0 < L j`, phase split `D`, and negative conductivity `kMinus < 0`, the Dirichlet star-graph
operator `starStdOperator L hL D kMinus` is self-adjoint and admits a compact resolvent. -/
theorem isSelfAdjoint_and_hasCompactResolvent_starStdOperator {N : ℕ} (hN : 1 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : kMinus < 0) :
    IsSelfAdjoint (starStdOperator L hL D kMinus) ∧
      (starStdOperator L hL D kMinus).HasCompactResolvent := by
  obtain ⟨μ, R, hR, hcomp⟩ := exists_isResolventAt_isCompactOperator_starStdOperator hN L hL D hkM
  exact ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt
      (isFormalAdjoint_starStdOperator L hL D kMinus) hR,
    hasCompactResolvent_of_isResolventAt hR hcomp⟩

/-- **Proposition 5.1 (Equilateral zero-resolvent specialization)**: on an equilateral star network
(`L j = L₀ > 0`, `1 ≤ D < N`, `kMinus < 0`) away from the plasmonic resonance
`|kMinus| ≠ D / (N - D)`, `0` lies in the resolvent set of `starStdOperator`, with compact
resolvent operator `R = -A⁻¹`. -/
theorem exists_isResolventAt_zero_starStdOperator_equilateral {N D : ℕ}
    (hD : 1 ≤ D) (hDN : D < N) {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL_eq : ∀ j : Fin N, L j = L₀) {kMinus : ℝ} (hkM : kMinus < 0)
    (hne : |kMinus| ≠ (D : ℝ) / ((N : ℝ) - (D : ℝ))) :
    ∃ R : StarL2 L →L[ℝ] StarL2 L,
      (starStdOperator L hL D kMinus).IsResolventAt 0 R ∧ IsCompactOperator R := by
  have hT0 : IsTCoercive
      (shiftedBilinearForm (starDirichletFormConst L hL (twoPhaseConductivity D kMinus))
        (starH10ToL2 L hL) 0) := by
    have heq : shiftedBilinearForm (starDirichletFormConst L hL (twoPhaseConductivity D kMinus))
        (starH10ToL2 L hL) 0 =
        starDirichletFormConst L hL (fun j ↦ if j.val < D then 1 else kMinus) := by
      ext u φ; simp [twoPhaseConductivity]
    rw [heq]
    exact isTCoercive_starDirichletFormConst_equilateral hD hDN hL hL₀ hL_eq hkM hne
  exact exists_isResolventAt_isCompactOperator_of_isTCoercive_starShiftedForm L hL D hkM.ne hT0

/-! ### Remark 5.2: asymmetry of `starAltOperator` -/

/-- **Remark 5.2**: whenever `1 ≤ D < N`, `0 < L j`, and
`kMinus ≠ 1` (in particular for every `kMinus < 0`), there exist `ψ, φ ∈ D(Ã)` with
`⟪Ã ψ, φ⟫_{L²} ≠ ⟪ψ, Ã φ⟫_{L²}`. -/
theorem exists_inner_starAltOperator_ne {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ∃ ψ φ : (starAltOperator L hL D kMinus).domain,
      ⟪starAltOperator L hL D kMinus ψ, (φ : StarL2 L)⟫_ℝ ≠
        ⟪(ψ : StarL2 L), starAltOperator L hL D kMinus φ⟫_ℝ := by
  classical
  let jPos : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  let jNeg : Fin N := ⟨D, hDN⟩
  have hjne : jPos ≠ jNeg := by
    intro h; have := congrArg Fin.val h; dsimp [jPos, jNeg] at this; omega
  let U : StarH2Hat L := fun j ↦
    if j = jPos then (kMinus * L j) • w22Sin (hL j) (Real.pi / L j)
    else if j = jNeg then (-L j) • w22Sin (hL j) (Real.pi / L j)
    else 0
  let V : StarH2Hat L := fun j ↦ w22Sin (hL j) (Real.pi / (2 * L j))
  have hU_tr0 : ∀ j : Fin N, edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    dsimp [U]; split_ifs
    · rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
    · rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
    · rw [map_zero, map_zero]
  have hU_trL : ∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    have hLj := (hL j).ne'
    dsimp [U]; split_ifs
    · rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
        div_mul_cancel₀ _ hLj, Real.sin_pi, smul_zero]
    · rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
        div_mul_cancel₀ _ hLj, Real.sin_pi, smul_zero]
    · rw [map_zero, map_zero]
  have hU_dtrL : ∀ j : Fin N, edgeH2DerivTraceL (hL j) (U j) =
      if j = jPos then -(kMinus * Real.pi) else if j = jNeg then Real.pi else 0 := fun j ↦ by
    have hLj := (hL j).ne'
    dsimp [U]; split_ifs
    · rw [map_smul, edgeH2DerivTraceL_w22Sin, div_mul_cancel₀ _ hLj, Real.cos_pi, smul_eq_mul]
      field_simp [hLj]
    · rw [map_smul, edgeH2DerivTraceL_w22Sin, div_mul_cancel₀ _ hLj, Real.cos_pi, smul_eq_mul]
      field_simp [hLj]
    · simp
  have hU_mem : starH2HatToL2 L U ∈ (starAltOperator L hL D kMinus).domain := by
    refine starH2HatToL2_mem_starOperatorDomainSubmodule
      (mem_starH10Submodule_iff.mpr ⟨fun i j ↦ (hU_trL i).trans (hU_trL j).symm, hU_tr0⟩) ?_
    have hterm : ∀ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) =
        if j = jPos then -(kMinus * Real.pi) else if j = jNeg then kMinus * Real.pi else 0 :=
      fun j ↦ by
        rw [hU_dtrL j]; split_ifs with h1 h2
        · subst h1; have hlt : jPos.val < D := hD; simp [twoPhaseConductivity, hlt]
        · subst h2; have hge : ¬ jNeg.val < D := by simp [jNeg]
          simp [twoPhaseConductivity, hge]
        · simp
    simp_rw [hterm]
    rw [Finset.sum_eq_add jPos jNeg hjne]
    · simp [hjne.symm]
    · intro j _ h12; simp [h12.1, h12.2]
    · intro h; exact absurd (Finset.mem_univ jPos) h
    · intro h; exact absurd (Finset.mem_univ jNeg) h
  have hV_tr0 : ∀ j : Fin N, edgeTrace0 (hL j) (edgeH2ToH1 (L j) (V j)) = 0 := fun j ↦ by
    rw [show V j = w22Sin (hL j) (Real.pi / (2 * L j)) from rfl,
      edgeH2ToH1_w22Sin, edgeTrace0_w1pSin]
  have hV_trL : ∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (V j)) = 1 := fun j ↦ by
    have hLj := (hL j).ne'
    have harg : Real.pi / (2 * L j) * L j = Real.pi / 2 := by field_simp [hLj]
    rw [show V j = w22Sin (hL j) (Real.pi / (2 * L j)) from rfl,
      edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, harg, Real.sin_pi_div_two]
  have hV_dtrL : ∀ j : Fin N, edgeH2DerivTraceL (hL j) (V j) = 0 := fun j ↦ by
    have hLj := (hL j).ne'
    have harg : Real.pi / (2 * L j) * L j = Real.pi / 2 := by field_simp [hLj]
    rw [show V j = w22Sin (hL j) (Real.pi / (2 * L j)) from rfl, edgeH2DerivTraceL_w22Sin, harg,
      Real.cos_pi_div_two, mul_zero]
  have hV_mem : starH2HatToL2 L V ∈ (starAltOperator L hL D kMinus).domain :=
    starH2HatToL2_mem_starOperatorDomainSubmodule
      (mem_starH10Submodule_iff.mpr ⟨fun i j ↦ (hV_trL i).trans (hV_trL j).symm, hV_tr0⟩)
      (by simp [hV_dtrL])
  let ψ : (starAltOperator L hL D kMinus).domain := ⟨starH2HatToL2 L U, hU_mem⟩
  let φ : (starAltOperator L hL D kMinus).domain := ⟨starH2HatToL2 L V, hV_mem⟩
  refine ⟨ψ, φ, ?_⟩
  have hdiff : ⟪starAltOperator L hL D kMinus ψ, (φ : StarL2 L)⟫_ℝ -
      ⟪(ψ : StarL2 L), starAltOperator L hL D kMinus φ⟫_ℝ = (kMinus - 1) * Real.pi := by
    rw [inner_starL2_eq_sum, inner_starL2_eq_sum, ← Finset.sum_sub_distrib]
    have hedge : ∀ j : Fin N,
        ⟪starAltOperator L hL D kMinus ψ j, (φ : StarL2 L) j⟫_ℝ -
          ⟪(ψ : StarL2 L) j, starAltOperator L hL D kMinus φ j⟫_ℝ =
        -(edgeH2DerivTraceL (hL j) (U j)) := fun j ↦ by
      rw [starAltOperator_apply_of_lift, starAltOperator_apply_of_lift]
      change ⟪-edgeSecondDerivL2 (L j) (U j), edgeValueL2 (L j) (edgeH2ToH1 (L j) (V j))⟫_ℝ -
          ⟪edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)), -edgeSecondDerivL2 (L j) (V j)⟫_ℝ = _
      rw [inner_neg_left, inner_neg_right,
        real_inner_comm (edgeSecondDerivL2 (L j) (V j))
          (edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))),
        inner_edgeSecondDerivL2_eq (hL j) (U j) (edgeH2ToH1 (L j) (V j)),
        inner_edgeSecondDerivL2_eq (hL j) (V j) (edgeH2ToH1 (L j) (U j)),
        hV_tr0 j, hV_trL j, hU_tr0 j, hU_trL j, hV_dtrL j,
        real_inner_comm (edgeDerivL2 (L j) (edgeH2ToH1 (L j) (U j)))]
      ring
    simp_rw [hedge, hU_dtrL]
    rw [Finset.sum_eq_add jPos jNeg hjne]
    · simp [hjne.symm]; ring
    · intro j _ h12; simp [h12.1, h12.2]
    · intro h; exact absurd (Finset.mem_univ jPos) h
    · intro h; exact absurd (Finset.mem_univ jNeg) h
  intro heq
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (sub_ne_zero.mpr hk1) Real.pi_ne_zero hdiff.symm

/-- **Remark 5.2 (`\label{non_self_adjoint_A}`, formal asymmetry)**: `starAltOperator` is not
formally self-adjoint whenever `1 ≤ D < N`, `0 < L j`, and `kMinus ≠ 1`. -/
theorem not_isFormalAdjoint_starAltOperator {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ¬ (starAltOperator L hL D kMinus).IsFormalAdjoint (starAltOperator L hL D kMinus) := by
  intro hsym
  obtain ⟨ψ, φ, hne⟩ := exists_inner_starAltOperator_ne hD hDN L hL hk1
  exact hne (hsym ψ φ)

end Papers.arxiv_2407_06661

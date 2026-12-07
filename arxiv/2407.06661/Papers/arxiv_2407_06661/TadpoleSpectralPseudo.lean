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

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2407_06661.IntervalLifts
public import Papers.arxiv_2407_06661.TadpoleSpectralOp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2407_06661.DispersionRoots
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Pseudo-Eigenfunctions and Riesz Basis Analysis on Two-Phase Tadpole Networks (Section 7.2)

This module formalizes Section 7.2 (`\eqref{condis_tad1bis}`, `\eqref{id1}`, `\eqref{id2}`, and
Proposition `\ref{prop-Riesz_1bis}`, `ammari_bonnetier_duca.tex:1458--1493`) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) under standard Lean axioms.

## Main declarations

* Weighted formal symmetry and antisymmetric eigenpairs (`L1458--1460`):
  `tadpoleWeightedInner_tadpoleAltOperator_symm`, `tadpoleAltOperator_antisymMode_eigenpair`.
* Symmetric pseudo-eigenmodes (`\eqref{condis_tad1bis}`, `\eqref{id1}`, `\eqref{id2}`):
  `tadpoleSymResonantDispersion`, `tadpoleSymResonant_div_mem_rat`, `tadpoleSymResonantMode`,
  `tadpoleSymResonantMode_eigenpair`, `tadpoleSymAltDispersion`, `tadpoleSymAltMode`,
  `tadpoleSymAltMode_eigenpair`, `tadpoleAltOperator_sym_pos_eigenpair`,
  `tadpoleAltOperator_eigenspace_pos_le_one`.
* Refutations of Proposition `\ref{prop-Riesz_1bis}` (`L1490--1492`) for `kMinus < 0`:
  `tadpoleSymNegMode`, `exists_neg_eigenvector_tadpoleAltOperator`,
  `not_dense_span_pos_eigenvectors_tadpoleAltOperator`,
  `not_isRieszBasis_pos_eigenvectors_tadpoleAltOperator_concrete`,
  `exists_tadpoleKreinNull_freq`, `tadpoleKreinFreq`, `tadpoleKreinKMinus`,
  `tadpoleKreinNullMode`, `tadpoleWeightedInner_tadpoleKreinNullMode_self`,
  `tadpoleKreinOrthWitness`, `inner_tadpoleKreinOrthWitness_eigenvector_eq_zero`,
  `not_dense_span_eigenvectors_tadpoleAltOperator_krein`,
  `not_isRieszBasis_eigenvectors_tadpoleAltOperator_krein`.
* Sharp positive repair (`0 < kMinus`) for Proposition `\ref{prop-Riesz_1bis}`:
  `tadpoleWeightEquiv`, `tadpoleWeightedSymOperator`,
  `isFormalAdjoint_tadpoleWeightedSymOperator`,
  `exists_isResolventAt_zero_isCompactOperator_tadpoleWeightedSymOperator`,
  `isSelfAdjoint_and_hasCompactResolvent_tadpoleWeightedSymOperator`,
  `exists_hilbertBasis_eigenvectors_tadpoleWeightedSymOperator`,
  `eigenvalue_pos_of_tadpoleAltOperator_pos_kMinus`,
  `prop_riesz_1bis_tadpoleAltOperator_of_pos`.

## Source correspondence

* Section 7.2 (`\eqref{condis_tad1bis}`, `\eqref{id1}`, `\eqref{id2}`, Proposition
  `\ref{prop-Riesz_1bis}`, `ammari_bonnetier_duca.tex:1458--1493`).

## Formalization Notes

* Proposition `\ref{prop-Riesz_1bis}` (`arXiv:2407.06661v2`, L1490--1492) asserts that the
  positive-eigenvalue pseudo-eigenfunctions `(ψ̃^n)_{n ≥ 1}` of `Ã` (`tadpoleAltOperator`) form a
  Riesz basis of `L²(𝒯)` without requiring `kMinus > 0`. When `kMinus < 0`, this fails in two
  ways: (i) for every `-2 < kMinus < 0` (e.g. `L₁ = 2, L₂ = 1, kMinus = -1`), `Ã` has a
  negative symmetric eigenvalue `λ = -κ² < 0` whose eigenfunction is `(·, ·)_k`-orthogonal to
  all positive-eigenvalue modes; and (ii) on `(L₁, L₂) = (2, √2)`, at `k₀ = tadpoleKreinKMinus < 0`,
  `Ã` has a Krein-null symmetric eigenfunction `ψ₀` with `(ψ₀, ψ₀)_{k₀} = 0`, so
  `(ψ₀₁, k₀ ψ₀₂) ≠ 0` is `L²`-orthogonal to every eigenfunction of `Ã` for every `λ ∈ ℝ`. When
  `0 < kMinus`, conjugating `Ã` by `(u₁, u₂) ↦ (u₁, √kMinus u₂)` yields a self-adjoint operator
  with compact resolvent and an `ℕ`-indexed Riesz basis of eigenfunctions with positive
  eigenvalues.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Weighted symmetry of `tadpoleAltOperator` and antisymmetric eigenpairs -/

/-- `tadpoleAltOperator` is formally symmetric with respect to `tadpoleWeightedInner L₁ L₂ kMinus`
on `D(Ã)` for all `kMinus : ℝ`. -/
theorem tadpoleWeightedInner_tadpoleAltOperator_symm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) (ψ φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain) :
    tadpoleWeightedInner L₁ L₂ kMinus (tadpoleAltOperator hL₁ hL₂ kMinus ψ) (φ : TadpoleL2 L₁ L₂) =
      tadpoleWeightedInner L₁ L₂ kMinus (ψ : TadpoleL2 L₁ L₂)
        (tadpoleAltOperator hL₁ hL₂ kMinus φ) := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let φ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨φ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) φ.2⟩
  let ψH10 : TadpoleH10 hL₁ hL₂ :=
    ⟨tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift ψ'), tadpoleOperatorLift_mem_tadpoleH10 ψ'⟩
  let φH10 : TadpoleH10 hL₁ hL₂ :=
    ⟨tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift φ'), tadpoleOperatorLift_mem_tadpoleH10 φ'⟩
  have h1 : tadpoleWeightedInner L₁ L₂ kMinus (tadpoleAltOperator hL₁ hL₂ kMinus ψ)
        (φ : TadpoleL2 L₁ L₂) = tadpoleFormConst hL₁ hL₂ 1 kMinus ψH10 φH10 := by
    rw [← tadpoleH2HatToL2_tadpoleOperatorLift φ', ← tadpoleH1HatToL2_tadpoleH2HatToH1Hat]
    exact tadpoleWeightedInner_tadpoleAltOperator_eq_tadpoleFormConst hL₁ hL₂ kMinus ψ φH10
  have h2 : tadpoleWeightedInner L₁ L₂ kMinus (ψ : TadpoleL2 L₁ L₂)
        (tadpoleAltOperator hL₁ hL₂ kMinus φ) = tadpoleFormConst hL₁ hL₂ 1 kMinus φH10 ψH10 := by
    rw [tadpoleWeightedInner_symm, ← tadpoleH2HatToL2_tadpoleOperatorLift ψ',
      ← tadpoleH1HatToL2_tadpoleH2HatToH1Hat]
    exact tadpoleWeightedInner_tadpoleAltOperator_eq_tadpoleFormConst hL₁ hL₂ kMinus φ ψH10
  exact h1.trans ((tadpoleFormConst_symm hL₁ hL₂ 1 kMinus ψH10 φH10).trans h2.symm)

private lemma tadpoleAltOperator_eq_std_of_snd_eq_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain) (h2 : ψ.1.snd = 0) :
    tadpoleAltOperator hL₁ hL₂ kMinus ψ =
      tadpoleStdOperator hL₁ hL₂ kMinus
        ⟨ψ.1, le_of_eq ((tadpoleAltOperator_domain hL₁ hL₂ kMinus).trans
          (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm) ψ.2⟩ := by
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  have hU2 : (tadpoleOperatorLift ψ').2 = 0 := edgeH2ToH1_injective L₂ (ext_edgeValueL2 (by
    have hs := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd)
      (tadpoleH2HatToL2_tadpoleOperatorLift ψ')
    simpa [ψ', tadpoleH2HatToL2_snd, h2] using hs))
  refine tadpoleL2_ext (by simp [tadpoleAltOperator_apply, tadpoleStdOperator_apply]) ?_
  rw [tadpoleAltOperator_apply, tadpoleStdOperator_apply, WithLp.toLp_snd, WithLp.toLp_snd]
  change -edgeSecondDerivL2 L₂ (tadpoleOperatorLift ψ').2 =
    -(kMinus • edgeSecondDerivL2 L₂ (tadpoleOperatorLift ψ').2)
  rw [hU2, map_zero, smul_zero]

/-- Each antisymmetric mode `tadpoleAntisymMode hL₁ L₂ j` belongs to `D(Ã)` and satisfies
`Ã φ^j = ν_j • φ^j` and `R φ^j = -φ^j` (Section 7.2, `L1459`). -/
theorem tadpoleAltOperator_antisymMode_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus : ℝ) (j : ℕ) :
    ∃ hmem : tadpoleAntisymMode hL₁ L₂ j ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain,
      tadpoleAltOperator hL₁ hL₂ kMinus ⟨tadpoleAntisymMode hL₁ L₂ j, hmem⟩ =
        tadpoleAntisymEigval L₁ j • tadpoleAntisymMode hL₁ L₂ j ∧
      tadpoleReflectL2 L₁ L₂ (tadpoleAntisymMode hL₁ L₂ j) = -tadpoleAntisymMode hL₁ L₂ j := by
  obtain ⟨hmemStd, heigStd, hrefl⟩ := tadpoleAntisymMode_eigenpair hL₁ hL₂ kMinus j
  have hmem : tadpoleAntisymMode hL₁ L₂ j ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain := by
    simpa [tadpoleAltOperator_domain, tadpoleStdOperator_domain] using hmemStd
  refine ⟨hmem, ?_, hrefl⟩
  rw [tadpoleAltOperator_eq_std_of_snd_eq_zero hL₁ hL₂ kMinus _ (tadpoleAntisymMode_snd hL₁ L₂ j)]
  exact heigStd

private lemma edgeReflectL2_eq_self_of_ae_symm {L : ℝ} (f : EdgeL2 L) (g : ℝ → ℝ)
    (hfg : f =ᵐ[volume.restrict (Ioo 0 L)] g) (hsym : ∀ x, g (L - x) = g x) :
    edgeReflectL2 L f = f := by
  apply Lp.ext
  have hmp : MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := L))
    rwa [preimage_const_sub_Ioo, sub_zero, sub_self] at h
  filter_upwards [edgeReflectL2_ae L f, hmp.quasiMeasurePreserving.ae_eq_comp hfg, hfg] with
    x h1 h2 h3
  have h2' : (f : ℝ → ℝ) (L - x) = g (L - x) := h2
  rw [h1, h2', hsym x, h3]

private lemma w22CosSub_half_reflect {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeReflectL2 L (edgeValueL2 L (edgeH2ToH1 L (w22CosSub hL ω (L / 2)))) =
      edgeValueL2 L (edgeH2ToH1 L (w22CosSub hL ω (L / 2))) := by
  rw [edgeH2ToH1_w22CosSub]
  exact edgeReflectL2_eq_self_of_ae_symm _ _ (edgeValueL2_w1pCosSub_ae hL ω (L / 2)) fun x ↦ by
    rw [show ω * (L - x - L / 2) = -(ω * (x - L / 2)) by ring, Real.cos_neg]

private lemma w22CosSub_half_ne_zero {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeValueL2 L (edgeH2ToH1 L (w22CosSub hL ω (L / 2))) ≠ 0 := fun h0 ↦ by
  have h1 : edgeH2ToH1 L (w22CosSub hL ω (L / 2)) = 0 :=
    ext_edgeValueL2 (h0.trans (map_zero _).symm)
  have hrep := congrArg (fun u : EdgeH1 L ↦ edgeRepC0 hL u ⟨L / 2, by constructor <;> linarith⟩) h1
  rw [edgeH2ToH1_w22CosSub, edgeRepC0_w1pCosSub, map_zero, ContinuousMap.zero_apply] at hrep
  simp at hrep

private lemma sym_w22CosSub_of_ode {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = -(ω ^ 2) • edgeValueL2 L (edgeH2ToH1 L U))
    (hsym : edgeReflectH1 L (edgeH2ToH1 L U) = edgeH2ToH1 L U) :
    ∃ β : ℝ, U = β • w22CosSub hL ω (L / 2) := by
  let a := edgeH2DerivTrace0 hL U
  let b := edgeTrace0 hL (edgeH2ToH1 L U)
  have hrep := eq_smul_w22Sin_add_smul_w22CosSub hL hω hode
  have htrL : edgeTraceL hL (edgeH2ToH1 L U) = b := by
    have := congrArg (edgeTrace0 hL) hsym; rwa [edgeTrace0_edgeReflectH1] at this
  obtain ⟨RU, hRU1, -, -, hRUdL⟩ := exists_edgeH2_reflect hL U
  have hdL : edgeH2DerivTraceL hL U = -a := by
    rwa [edgeH2ToH1_injective L (hRU1.trans hsym)] at hRUdL
  have h1 : (a / ω) * Real.sin (ω * L) + b * Real.cos (ω * L) = b := by
    have := congrArg (fun V ↦ edgeTraceL hL (edgeH2ToH1 L V)) hrep
    rw [map_add, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeH2ToH1_w22CosSub, map_add, map_smul,
      map_smul, edgeTraceL_w1pSin, edgeTraceL_w1pCosSub, sub_zero, smul_eq_mul, smul_eq_mul,
      htrL] at this
    exact this.symm
  have h2 : a * Real.cos (ω * L) - b * ω * Real.sin (ω * L) = -a := by
    have := congrArg (edgeH2DerivTraceL hL) hrep
    rw [map_add, map_smul, map_smul, edgeH2DerivTraceL_w22Sin, edgeH2DerivTraceL_w22CosSub,
      sub_zero, smul_eq_mul, smul_eq_mul, hdL, ← mul_assoc, div_mul_cancel₀ _ hω] at this
    linarith
  let β : ℝ := b * Real.cos (ω * (L / 2)) + (a / ω) * Real.sin (ω * (L / 2))
  have h2a : ω * L = 2 * (ω * (L / 2)) := by ring
  have hcos2 := Real.cos_two_mul (ω * (L / 2))
  have hsin2 := Real.sin_two_mul (ω * (L / 2))
  have hsq := Real.sin_sq_add_cos_sq (ω * (L / 2))
  rw [← h2a] at hcos2 hsin2
  refine ⟨β, sub_eq_zero.mp (eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := -(ω ^ 2))
    hL ?_ ?_ ?_)⟩
  · rw [map_sub, map_smul, hode, edgeSecondDerivL2_w22CosSub, map_sub, map_smul,
      edgeH2ToH1_w22CosSub, map_sub, map_smul, smul_sub, smul_comm _ (-(ω ^ 2))]
  · rw [map_sub, map_smul, edgeH2ToH1_w22CosSub, map_sub, map_smul, edgeTrace0_w1pCosSub,
      smul_eq_mul]
    change b - β * Real.cos (ω * (L / 2)) = 0
    dsimp [β]; linear_combination -1 / 2 * h1 + b / 2 * hcos2 + a / (2 * ω) * hsin2
  · rw [map_sub, map_smul, edgeH2DerivTrace0_w22CosSub, smul_eq_mul]
    change a - β * (ω * Real.sin (ω * (L / 2))) = 0
    dsimp [β]; field_simp [hω]
    have hcos2' : Real.cos (ω * L) = 2 * Real.cos (ω * L / 2) ^ 2 - 1 := by
      simpa [two_mul, add_halves] using Real.cos_two_mul (ω * L / 2)
    have hsin2' : Real.sin (ω * L) = 2 * Real.sin (ω * L / 2) * Real.cos (ω * L / 2) := by
      simpa [two_mul, add_halves] using Real.sin_two_mul (ω * L / 2)
    have hsq' : Real.sin (ω * L / 2) ^ 2 + Real.cos (ω * L / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    rw [hcos2', hsin2'] at h2
    linear_combination (1 / 2 : ℝ) * h2 - a * hsq'

/-! ### 2. Symmetric pseudo-eigenmodes (`\eqref{condis_tad1bis}`, `\eqref{id1}`, `\eqref{id2}`) -/

/-- Resonant symmetric dispersion condition (`\eqref{id1}`, `L1471`):
`cos(ω L₁ / 2) = 0 ∧ sin(ω L₂) = 0`. -/
def tadpoleSymResonantDispersion (L₁ L₂ ω : ℝ) : Prop :=
  Real.cos (ω * L₁ / 2) = 0 ∧ Real.sin (ω * L₂) = 0

theorem tadpoleSymResonantDispersion_def (L₁ L₂ ω : ℝ) :
    tadpoleSymResonantDispersion L₁ L₂ ω ↔ Real.cos (ω * L₁ / 2) = 0 ∧ Real.sin (ω * L₂) = 0 :=
  Iff.rfl

/-- Resonant symmetric modes (`\eqref{id1}`, `L1471--1474`) at `0 < L₂` and `ω ≠ 0` require
`L₁ / L₂ ∈ ℚ`. -/
theorem tadpoleSymResonant_div_mem_rat {L₁ L₂ ω : ℝ} (hL₂ : 0 < L₂) (hω : ω ≠ 0)
    (hres : tadpoleSymResonantDispersion L₁ L₂ ω) :
    L₁ / L₂ ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.1 hres.1
  obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.1 hres.2
  have hk₂_ne : (k₂ : ℝ) ≠ 0 := fun hk0 ↦
    mul_ne_zero hω hL₂.ne' (by rw [← hk₂, hk0, zero_mul])
  refine ⟨(2 * k₁ + 1 : ℚ) / k₂, ?_⟩
  have h1 : ω * L₁ = (2 * (k₁ : ℝ) + 1) * Real.pi := by linarith
  have h2 : ω * L₂ = (k₂ : ℝ) * Real.pi := hk₂.symm
  rw [Rat.cast_div]; push_cast
  calc (2 * (k₁ : ℝ) + 1) / (k₂ : ℝ)
      = ((2 * (k₁ : ℝ) + 1) * Real.pi) / ((k₂ : ℝ) * Real.pi) := by
        rw [div_eq_div_iff hk₂_ne (mul_ne_zero hk₂_ne Real.pi_ne_zero)]; ring
    _ = (ω * L₁) / (ω * L₂) := by rw [h1, h2]
    _ = L₁ / L₂ := mul_div_mul_left L₁ L₂ hω

/-- Canonical resonant symmetric `H²` profile (`\eqref{id1}`, `L1475--1476`):
`(cos(ω (x - L₁ / 2)), (2 sin(ω L₁ / 2) / (kMinus cos(ω L₂))) sin(ω x))`. -/
def tadpoleSymResonantMode {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus ω : ℝ) :
    TadpoleH2Hat L₁ L₂ :=
  (w22CosSub hL₁ ω (L₁ / 2),
   ((2 * Real.sin (ω * L₁ / 2)) / (kMinus * Real.cos (ω * L₂))) • w22Sin hL₂ ω)

theorem tadpoleSymResonantMode_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus ω : ℝ) :
    tadpoleSymResonantMode hL₁ hL₂ kMinus ω =
      (w22CosSub hL₁ ω (L₁ / 2),
       ((2 * Real.sin (ω * L₁ / 2)) / (kMinus * Real.cos (ω * L₂))) • w22Sin hL₂ ω) := (rfl)

/-- Forward verification for resonant symmetric modes (`\eqref{id1}`, `L1471--1476`). -/
theorem tadpoleSymResonantMode_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus ω : ℝ} (hkM : kMinus ≠ 0) (hres : tadpoleSymResonantDispersion L₁ L₂ ω) :
    let ψ : TadpoleL2 L₁ L₂ :=
      tadpoleH2HatToL2 L₁ L₂ (tadpoleSymResonantMode hL₁ hL₂ kMinus ω)
    ∃ hmem : ψ ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain,
      ψ ≠ 0 ∧ tadpoleReflectL2 L₁ L₂ ψ = ψ ∧
      tadpoleAltOperator hL₁ hL₂ kMinus ⟨ψ, hmem⟩ = (ω ^ 2) • ψ := by
  have hcos2_ne : Real.cos (ω * L₂) ≠ 0 := fun h0 ↦ by
    have hsq := Real.sin_sq_add_cos_sq (ω * L₂); rw [hres.2, h0] at hsq; norm_num at hsq
  let U : TadpoleH2Hat L₁ L₂ := tadpoleSymResonantMode hL₁ hL₂ kMinus ω
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : ω * (L₁ / 2) = ω * L₁ / 2 := by ring
  have hH10 : tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ := by
    refine mem_tadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_⟩
    · dsimp [U]; rw [tadpoleSymResonantMode_def, tadpoleH2HatToH1Hat_snd, map_smul, map_smul,
        edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
    · dsimp [U]; rw [tadpoleSymResonantMode_def, tadpoleH2HatToH1Hat_fst, edgeH2ToH1_w22CosSub,
        edgeTrace0_w1pCosSub, edgeTraceL_w1pCosSub, hhalf]
    · dsimp [U]; rw [tadpoleSymResonantMode_def, tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd,
        map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeH2ToH1_w22Sin, edgeTraceL_w1pCosSub,
        edgeTraceL_w1pSin, hhalf, hmul, smul_eq_mul, hres.1, hres.2, mul_zero]
  have hflux : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := by
    dsimp [U]; rw [tadpoleSymResonantMode_def, edgeH2DerivTrace0_w22CosSub,
      edgeH2DerivTraceL_w22CosSub, map_smul, edgeH2DerivTraceL_w22Sin, hhalf, hmul, smul_eq_mul]
    field_simp [hkM, hcos2_ne]; ring
  have hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain := by
    rw [tadpoleAltOperator_domain]
    exact tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule hH10 hflux
  refine ⟨hmem, fun h0 ↦ w22CosSub_half_ne_zero hL₁ ω (by
      simpa [U, tadpoleSymResonantMode_def] using
        congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h0),
    tadpoleL2_ext (by simpa [U, tadpoleSymResonantMode_def] using w22CosSub_half_reflect hL₁ ω)
      (by simp),
    tadpoleL2_ext ?_ ?_⟩
  · rw [tadpoleAltOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst]
    rw [tadpoleSymResonantMode_def, edgeSecondDerivL2_w22CosSub, edgeH2ToH1_w22CosSub,
      neg_smul, neg_neg]
  · rw [tadpoleAltOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd]
    rw [tadpoleSymResonantMode_def, map_smul, edgeSecondDerivL2_w22Sin, map_smul,
      map_smul, edgeH2ToH1_w22Sin, neg_smul, smul_neg, neg_neg, smul_comm]

/-- Non-resonant symmetric dispersion relation (`\eqref{id2}`, `L1478`):
`2 tan(ω L₁ / 2) - kMinus cot(ω L₂) = 0`. -/
def tadpoleSymAltDispersion (L₁ L₂ kMinus ω : ℝ) : Prop :=
  2 * Real.tan (ω * L₁ / 2) - kMinus * Real.cot (ω * L₂) = 0

theorem tadpoleSymAltDispersion_def (L₁ L₂ kMinus ω : ℝ) :
    tadpoleSymAltDispersion L₁ L₂ kMinus ω ↔
      2 * Real.tan (ω * L₁ / 2) - kMinus * Real.cot (ω * L₂) = 0 := Iff.rfl

/-- Canonical non-resonant symmetric `H²` profile (`\eqref{id2}`, `L1480`):
`(cos(ω (x - L₁ / 2)), (cos(ω L₁ / 2) / sin(ω L₂)) sin(ω x))`. -/
def tadpoleSymAltMode {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ω : ℝ) :
    TadpoleH2Hat L₁ L₂ :=
  (w22CosSub hL₁ ω (L₁ / 2),
   (Real.cos (ω * L₁ / 2) / Real.sin (ω * L₂)) • w22Sin hL₂ ω)

theorem tadpoleSymAltMode_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ω : ℝ) :
    tadpoleSymAltMode hL₁ hL₂ ω =
      (w22CosSub hL₁ ω (L₁ / 2),
       (Real.cos (ω * L₁ / 2) / Real.sin (ω * L₂)) • w22Sin hL₂ ω) := (rfl)

/-- Forward verification for non-resonant symmetric modes (`\eqref{id2}`, `L1478--1480`). -/
theorem tadpoleSymAltMode_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus ω : ℝ} (hcos : Real.cos (ω * L₁ / 2) ≠ 0) (hsin : Real.sin (ω * L₂) ≠ 0)
    (hdisp : tadpoleSymAltDispersion L₁ L₂ kMinus ω) :
    let ψ : TadpoleL2 L₁ L₂ := tadpoleH2HatToL2 L₁ L₂ (tadpoleSymAltMode hL₁ hL₂ ω)
    ∃ hmem : ψ ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain,
      ψ ≠ 0 ∧ tadpoleReflectL2 L₁ L₂ ψ = ψ ∧
      tadpoleAltOperator hL₁ hL₂ kMinus ⟨ψ, hmem⟩ = (ω ^ 2) • ψ := by
  let U : TadpoleH2Hat L₁ L₂ := tadpoleSymAltMode hL₁ hL₂ ω
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : ω * (L₁ / 2) = ω * L₁ / 2 := by ring
  have hH10 : tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ := by
    refine mem_tadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_⟩
    · dsimp [U]; rw [tadpoleSymAltMode_def, tadpoleH2HatToH1Hat_snd, map_smul, map_smul,
        edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
    · dsimp [U]; rw [tadpoleSymAltMode_def, tadpoleH2HatToH1Hat_fst, edgeH2ToH1_w22CosSub,
        edgeTrace0_w1pCosSub, edgeTraceL_w1pCosSub, hhalf]
    · dsimp [U]; rw [tadpoleSymAltMode_def, tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd,
        map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeH2ToH1_w22Sin, edgeTraceL_w1pCosSub,
        edgeTraceL_w1pSin, hhalf, hmul, smul_eq_mul]
      exact (div_mul_cancel₀ _ hsin).symm
  have hflux : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := by
    dsimp [U]; rw [tadpoleSymAltMode_def, edgeH2DerivTrace0_w22CosSub,
      edgeH2DerivTraceL_w22CosSub, map_smul, edgeH2DerivTraceL_w22Sin, hhalf, hmul, smul_eq_mul]
    rw [tadpoleSymAltDispersion_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hdisp
    have hmul' := congrArg (· * (ω * Real.cos (ω * L₁ / 2) * Real.sin (ω * L₂))) hdisp
    simp only [zero_mul] at hmul'; field_simp [hcos, hsin] at hmul' ⊢; linarith
  have hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain := by
    rw [tadpoleAltOperator_domain]
    exact tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule hH10 hflux
  refine ⟨hmem, fun h0 ↦ w22CosSub_half_ne_zero hL₁ ω (by
      simpa [U, tadpoleSymAltMode_def] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h0),
    tadpoleL2_ext (by simpa [U, tadpoleSymAltMode_def] using w22CosSub_half_reflect hL₁ ω)
      (by simp),
    tadpoleL2_ext ?_ ?_⟩
  · rw [tadpoleAltOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst]
    rw [tadpoleSymAltMode_def, edgeSecondDerivL2_w22CosSub, edgeH2ToH1_w22CosSub,
      neg_smul, neg_neg]
  · rw [tadpoleAltOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd]
    rw [tadpoleSymAltMode_def, map_smul, edgeSecondDerivL2_w22Sin, map_smul,
      map_smul, edgeH2ToH1_w22Sin, neg_smul, smul_neg, neg_neg, smul_comm]

/-- **Complete classification of positive symmetric eigenfunctions of `tadpoleAltOperator`**
(`\eqref{condis_tad1bis}`, `\eqref{id1}`, `\eqref{id2}`, `L1460--1481`). -/
theorem tadpoleAltOperator_sym_pos_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain) (hψ : (ψ : TadpoleL2 L₁ L₂) ≠ 0)
    (hsym : tadpoleReflectL2 L₁ L₂ ψ.1 = ψ.1)
    (heig : tadpoleAltOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) :
    let ω : ℝ := Real.sqrt lam
    (tadpoleSymResonantDispersion L₁ L₂ ω ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) =
          c • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymResonantMode hL₁ hL₂ kMinus ω)) ∨
    (Real.cos (ω * L₁ / 2) ≠ 0 ∧ Real.sin (ω * L₂) ≠ 0 ∧
      tadpoleSymAltDispersion L₁ L₂ kMinus ω ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) = c • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymAltMode hL₁ hL₂ ω)) := by
  let ω : ℝ := Real.sqrt lam
  have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let U := tadpoleOperatorLift ψ'
  have hU_L2 : tadpoleH2HatToL2 L₁ L₂ U = ψ.1 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
  have hmemU : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    hU_L2.symm ▸ ψ.2
  have hdom : ψ = ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ := Subtype.ext hU_L2.symm
  have hode1 : edgeSecondDerivL2 L₁ U.1 = -(ω ^ 2) • edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1) := by
    have hf := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) (hdom ▸ heig)
    rw [tadpoleAltOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst,
      ← hω_sq] at hf
    simpa [neg_smul] using congrArg Neg.neg hf
  have hode2 : edgeSecondDerivL2 L₂ U.2 = -(ω ^ 2) • edgeValueL2 L₂ (edgeH2ToH1 L₂ U.2) := by
    have hs := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) (hdom ▸ heig)
    rw [tadpoleAltOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd,
      ← hω_sq] at hs
    simpa [neg_smul] using congrArg Neg.neg hs
  have hsym1 : edgeReflectH1 L₁ (edgeH2ToH1 L₁ U.1) = edgeH2ToH1 L₁ U.1 := by
    apply ext_edgeValueL2
    rw [edgeValueL2_edgeReflectH1, ← tadpoleH2HatToL2_fst L₁ L₂ U, hU_L2]
    simpa [tadpoleReflectL2_fst] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hsym
  obtain ⟨β₁, hU1⟩ := sym_w22CosSub_of_ode hL₁ hω.ne' hode1 hsym1
  obtain ⟨h20, _, h12⟩ := mem_tadpoleH10Submodule_iff.mp (tadpoleOperatorLift_mem_tadpoleH10 ψ')
  rw [tadpoleH2HatToH1Hat_snd] at h20
  rw [tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd] at h12
  have hU2 : U.2 = (edgeH2DerivTrace0 hL₂ U.2 / ω) • w22Sin hL₂ ω :=
    eq_smul_w22Sin_of_edgeTrace0_eq_zero hL₂ hω.ne' hode2 h20
  set β₂ : ℝ := edgeH2DerivTrace0 hL₂ U.2 / ω
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : ω * (L₁ / 2) = ω * L₁ / 2 := by ring
  have hcont : β₁ * Real.cos (ω * L₁ / 2) = β₂ * Real.sin (ω * L₂) := by
    change edgeTraceL hL₁ (edgeH2ToH1 L₁ U.1) = edgeTraceL hL₂ (edgeH2ToH1 L₂ U.2) at h12
    rw [hU1, hU2, map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CosSub,
      edgeH2ToH1_w22Sin, edgeTraceL_w1pCosSub, edgeTraceL_w1pSin, hhalf, hmul, smul_eq_mul,
      smul_eq_mul] at h12
    exact h12
  have hflux : 2 * β₁ * Real.sin (ω * L₁ / 2) - kMinus * β₂ * Real.cos (ω * L₂) = 0 := by
    have hf := tadpoleOperatorLift_kirchhoff ψ'
    change edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 at hf
    rw [hU1, hU2, map_smul, map_smul, map_smul, edgeH2DerivTrace0_w22CosSub,
      edgeH2DerivTraceL_w22CosSub, edgeH2DerivTraceL_w22Sin, hhalf, hmul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul] at hf
    exact (mul_eq_zero.mp (by linarith :
      ω * (2 * β₁ * Real.sin (ω * L₁ / 2) - kMinus * β₂ * Real.cos (ω * L₂)) = 0)).resolve_left
      hω.ne'
  have htrig_ne : ∀ θ : ℝ, Real.sin θ = 0 → Real.cos θ ≠ 0 := fun θ hs hc ↦ by
    have hsq := Real.sin_sq_add_cos_sq θ; rw [hs, hc] at hsq; norm_num at hsq
  by_cases hcos0 : Real.cos (ω * L₁ / 2) = 0
  · left
    have hsin1_ne : Real.sin (ω * L₁ / 2) ≠ 0 := fun hs ↦ htrig_ne _ hs hcos0
    have hsin20 : Real.sin (ω * L₂) = 0 := by
      by_contra hsin2_ne
      have hβ₂0 : β₂ = 0 :=
        (mul_eq_zero.mp (by rw [hcos0, mul_zero] at hcont; exact hcont.symm)).resolve_right
          hsin2_ne
      rw [hβ₂0, mul_zero, zero_mul, sub_zero] at hflux
      have hβ₁0 : β₁ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hflux).resolve_right hsin1_ne)).resolve_left two_ne_zero
      exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, hβ₁0]) (by simp [hU2, hβ₂0]))
    have hcos2_ne : Real.cos (ω * L₂) ≠ 0 := htrig_ne _ hsin20
    have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_mul, zero_sub, neg_eq_zero] at hflux
      have hβ₂0 : β₂ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hflux).resolve_right hcos2_ne)).resolve_left hkM
      exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, h0]) (by simp [hU2, hβ₂0]))
    have hβ₂_eq : β₂ = β₁ * ((2 * Real.sin (ω * L₁ / 2)) / (kMinus * Real.cos (ω * L₂))) := by
      field_simp [hkM, hcos2_ne]; linarith
    refine ⟨⟨hcos0, hsin20⟩, β₁, hβ₁_ne, ?_⟩
    rw [← hU_L2]
    refine tadpoleL2_ext ?_ ?_
    · rw [WithLp.smul_fst, tadpoleH2HatToL2_fst, tadpoleH2HatToL2_fst, hU1]
      dsimp [ω]; rw [tadpoleSymResonantMode_def, map_smul, map_smul]
    · rw [WithLp.smul_snd, tadpoleH2HatToL2_snd, tadpoleH2HatToL2_snd, hU2, hβ₂_eq]
      dsimp [ω]; rw [tadpoleSymResonantMode_def, map_smul, map_smul, map_smul, map_smul, smul_smul]
  · right
    have hsin2_ne : Real.sin (ω * L₂) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hcont
      have hβ₁0 : β₁ = 0 := (mul_eq_zero.mp hcont).resolve_right hcos0
      rw [hβ₁0, mul_zero, zero_mul, zero_sub, neg_eq_zero] at hflux
      have hβ₂0 : β₂ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hflux).resolve_right (htrig_ne _ h0))).resolve_left hkM
      exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, hβ₁0]) (by simp [hU2, hβ₂0]))
    have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ by
      have hβ₂0 : β₂ = 0 :=
        (mul_eq_zero.mp (by rw [h0, zero_mul] at hcont; exact hcont.symm)).resolve_right hsin2_ne
      exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, h0]) (by simp [hU2, hβ₂0]))
    have hβ₂_eq : β₂ = β₁ * (Real.cos (ω * L₁ / 2) / Real.sin (ω * L₂)) := by
      field_simp [hsin2_ne]; linarith
    have hdisp : tadpoleSymAltDispersion L₁ L₂ kMinus ω := by
      rw [tadpoleSymAltDispersion_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
      rw [hβ₂_eq] at hflux
      have h1 : β₁ * (2 * Real.sin (ω * L₁ / 2) * Real.sin (ω * L₂) -
          kMinus * Real.cos (ω * L₁ / 2) * Real.cos (ω * L₂)) = 0 := by
        field_simp [hsin2_ne] at hflux; linarith
      have h2 := (mul_eq_zero.mp h1).resolve_left hβ₁_ne
      field_simp [hcos0, hsin2_ne]; linarith
    refine ⟨hcos0, hsin2_ne, hdisp, β₁, hβ₁_ne, ?_⟩
    rw [← hU_L2]
    refine tadpoleL2_ext ?_ ?_
    · rw [WithLp.smul_fst, tadpoleH2HatToL2_fst, tadpoleH2HatToL2_fst, hU1]
      dsimp [ω]; rw [tadpoleSymAltMode_def, map_smul, map_smul]
    · rw [WithLp.smul_snd, tadpoleH2HatToL2_snd, tadpoleH2HatToL2_snd, hU2, hβ₂_eq]
      dsimp [ω]; rw [tadpoleSymAltMode_def, map_smul, map_smul, map_smul, map_smul, smul_smul]

private lemma tadpoleAltOperator_eigenvector_parity_split {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus lam : ℝ) (u : (tadpoleAltOperator hL₁ hL₂ kMinus).domain)
    (heu : tadpoleAltOperator hL₁ hL₂ kMinus u = lam • (u : TadpoleL2 L₁ L₂)) :
    ∃ (uA uS : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
      (uA : TadpoleL2 L₁ L₂) + (uS : TadpoleL2 L₁ L₂) = (u : TadpoleL2 L₁ L₂) ∧
      tadpoleReflectL2 L₁ L₂ uA.1 = -uA.1 ∧ tadpoleReflectL2 L₁ L₂ uS.1 = uS.1 ∧
      tadpoleAltOperator hL₁ hL₂ kMinus uA = lam • (uA : TadpoleL2 L₁ L₂) ∧
      tadpoleAltOperator hL₁ hL₂ kMinus uS = lam • (uS : TadpoleL2 L₁ L₂) := by
  let Ru : (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    ⟨tadpoleReflectL2 L₁ L₂ u.1,
      le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus).symm
        (tadpoleReflectL2_mem_domain hL₁ hL₂ kMinus
          (le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) u.2))⟩
  have hARu : tadpoleAltOperator hL₁ hL₂ kMinus Ru = lam • (Ru : TadpoleL2 L₁ L₂) := by
    rw [tadpoleAltOperator_tadpoleReflectL2 hL₁ hL₂ kMinus u, heu, map_smul]
  refine ⟨(1 / 2 : ℝ) • (u - Ru), (1 / 2 : ℝ) • (u + Ru), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add]; module
  · simp only [Ru, Submodule.coe_smul_of_tower, Submodule.coe_sub, map_smul, map_sub,
      tadpoleReflectL2_apply_apply]; module
  · simp only [Ru, Submodule.coe_smul_of_tower, Submodule.coe_add, map_smul, map_add,
      tadpoleReflectL2_apply_apply]; module
  · rw [LinearPMap.map_smul, LinearPMap.map_sub, heu, hARu]
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub]; module
  · rw [LinearPMap.map_smul, LinearPMap.map_add, heu, hARu]
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_add]; module

private lemma tadpoleAltOperator_antisym_eigenpair_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (kMinus lam : ℝ) (u : (tadpoleAltOperator hL₁ hL₂ kMinus).domain)
    (hu : (u : TadpoleL2 L₁ L₂) ≠ 0) (hodd : tadpoleReflectL2 L₁ L₂ u.1 = -u.1)
    (heig : tadpoleAltOperator hL₁ hL₂ kMinus u = lam • (u : TadpoleL2 L₁ L₂)) :
    ∃ (j : ℕ) (c : ℝ), lam = tadpoleAntisymEigval L₁ j ∧ c ≠ 0 ∧
      (u : TadpoleL2 L₁ L₂) = c • tadpoleAntisymMode hL₁ L₂ j := by
  have hu2 : u.1.snd = 0 := by
    have hs := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) hodd
    rw [tadpoleReflectL2_snd, WithLp.neg_snd] at hs
    exact (smul_eq_zero.mp (by rw [two_smul, add_eq_zero_iff_eq_neg.mpr hs] :
      (2 : ℝ) • u.1.snd = 0)).resolve_left two_ne_zero
  exact tadpoleStdOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus ⟨u.1, _⟩ hu hodd
    ((tadpoleAltOperator_eq_std_of_snd_eq_zero hL₁ hL₂ kMinus u hu2).symm.trans heig)

/-- Under irrational length ratio `L₁ / L₂ ∉ ℚ` and `kMinus ≠ 0`, every positive eigenvalue
`lam > 0` of `tadpoleAltOperator` is simple (`dim ker(Ã - lam I) ≤ 1`). -/
theorem tadpoleAltOperator_eigenspace_pos_le_one {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) {kMinus lam : ℝ} (hkM : kMinus ≠ 0)
    (hlam : 0 < lam) {ψ φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain}
    (hψ_ne : (ψ : TadpoleL2 L₁ L₂) ≠ 0)
    (heigψ : tadpoleAltOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂))
    (heigφ : tadpoleAltOperator hL₁ hL₂ kMinus φ = lam • (φ : TadpoleL2 L₁ L₂)) :
    ∃ c : ℝ, (φ : TadpoleL2 L₁ L₂) = c • (ψ : TadpoleL2 L₁ L₂) := by
  let ω : ℝ := Real.sqrt lam
  have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  have hno_res : ∀ (u : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
      (u : TadpoleL2 L₁ L₂) ≠ 0 → tadpoleReflectL2 L₁ L₂ u.1 = u.1 →
      tadpoleAltOperator hL₁ hL₂ kMinus u = lam • (u : TadpoleL2 L₁ L₂) →
      ∃ c : ℝ, c ≠ 0 ∧ (u : TadpoleL2 L₁ L₂) =
        c • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymAltMode hL₁ hL₂ ω) := fun u hu_ne husym hueig ↦ by
    rcases tadpoleAltOperator_sym_pos_eigenpair hL₁ hL₂ hkM hlam u hu_ne husym hueig with
      ⟨hres, -⟩ | ⟨_, _, _, c, hc, hu_eq⟩
    · exact False.elim (hirr (tadpoleSymResonant_div_mem_rat hL₂ hω.ne' hres))
    · exact ⟨c, hc, hu_eq⟩
  have hno_both : ∀ (u v : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
      (u : TadpoleL2 L₁ L₂) ≠ 0 → tadpoleReflectL2 L₁ L₂ u.1 = -u.1 →
      tadpoleAltOperator hL₁ hL₂ kMinus u = lam • (u : TadpoleL2 L₁ L₂) →
      (v : TadpoleL2 L₁ L₂) ≠ 0 → tadpoleReflectL2 L₁ L₂ v.1 = v.1 →
      tadpoleAltOperator hL₁ hL₂ kMinus v = lam • (v : TadpoleL2 L₁ L₂) → False := by
    intro u v hu_ne huodd hueig hv_ne hvsym hveig
    obtain ⟨j, _, hlam_j, -⟩ :=
      tadpoleAltOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus lam u hu_ne huodd hueig
    rcases tadpoleAltOperator_sym_pos_eigenpair hL₁ hL₂ hkM hlam v hv_ne hvsym hveig with
      ⟨hres, -⟩ | ⟨_, hsin2, hdisp, -⟩
    · exact hirr (tadpoleSymResonant_div_mem_rat hL₂ hω.ne' hres)
    · have hω_j : ω = 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁ := by
        have hsq : ω ^ 2 = (2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁) ^ 2 := by
          rw [hω_sq, hlam_j, tadpoleAntisymEigval_def]; ring
        have hpos2 : 0 < 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁ := by positivity
        nlinarith
      have hsin1 : Real.sin (ω * L₁ / 2) = 0 := by
        rw [show ω * L₁ / 2 = ((j + 1 : ℕ) : ℝ) * Real.pi by rw [hω_j]; field_simp [hL₁.ne'],
          Real.sin_nat_mul_pi]
      rw [tadpoleSymAltDispersion_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin,
        hsin1, zero_div, mul_zero, zero_sub, neg_eq_zero] at hdisp
      have hcos2 : Real.cos (ω * L₂) = 0 :=
        (div_eq_zero_iff.mp ((mul_eq_zero.mp hdisp).resolve_left hkM)).resolve_right hsin2
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos2
      apply hirr; refine ⟨(4 * ((j + 1 : ℕ) : ℚ)) / (2 * k + 1), ?_⟩
      have hnum : ω * L₁ = (2 * ((j + 1 : ℕ) : ℝ)) * Real.pi := by
        rw [hω_j]; field_simp [hL₁.ne']
      have hden : ω * L₂ = (2 * (k : ℝ) + 1) * Real.pi / 2 := by linarith
      have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by exact_mod_cast (show (2 * k + 1 : ℤ) ≠ 0 by omega)
      rw [Rat.cast_div]; push_cast; push_cast at hnum
      calc (4 * ((j : ℝ) + 1)) / (2 * (k : ℝ) + 1)
          = ((2 * ((j : ℝ) + 1)) * Real.pi) / ((2 * (k : ℝ) + 1) * Real.pi / 2) := by
            field_simp [Real.pi_ne_zero, h2k]; ring
        _ = (ω * L₁) / (ω * L₂) := by rw [hnum, hden]
        _ = L₁ / L₂ := mul_div_mul_left L₁ L₂ hω.ne'
  obtain ⟨ψA, ψS, hψ_sum, hψA_odd, hψS_sym, hψA_eig, hψS_eig⟩ :=
    tadpoleAltOperator_eigenvector_parity_split hL₁ hL₂ kMinus lam ψ heigψ
  obtain ⟨φA, φS, hφ_sum, hφA_odd, hφS_sym, hφA_eig, hφS_eig⟩ :=
    tadpoleAltOperator_eigenvector_parity_split hL₁ hL₂ kMinus lam φ heigφ
  by_cases hψS0 : (ψS : TadpoleL2 L₁ L₂) = 0
  · have hψA_ne : (ψA : TadpoleL2 L₁ L₂) ≠ 0 :=
    fun h0 ↦ hψ_ne (by rw [← hψ_sum, h0, hψS0, add_zero])
    have hφS0 : (φS : TadpoleL2 L₁ L₂) = 0 := by
      by_contra hne; exact hno_both ψA φS hψA_ne hψA_odd hψA_eig hne hφS_sym hφS_eig
    obtain ⟨j, c₁, hlam_j, hc₁, hψA_eq⟩ :=
      tadpoleAltOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus lam ψA hψA_ne hψA_odd hψA_eig
    by_cases hφA0 : (φA : TadpoleL2 L₁ L₂) = 0
    · refine ⟨0, ?_⟩; rw [← hφ_sum, hφA0, hφS0, add_zero, zero_smul]
    · obtain ⟨j', c₂, hlam_j', _, hφA_eq⟩ :=
        tadpoleAltOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus lam φA hφA0 hφA_odd hφA_eig
      have hjj : j = j' := by
        have heq_j : ((j + 1 : ℕ) : ℝ) ^ 2 = ((j' + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 := hlam_j.symm.trans hlam_j'
          rw [tadpoleAntisymEigval_def, tadpoleAntisymEigval_def] at h1
          field_simp [pow_ne_zero 2 hL₁.ne', pow_ne_zero 2 Real.pi_ne_zero] at h1; linarith
        have h1 : ((j + 1 : ℕ) : ℝ) = ((j' + 1 : ℕ) : ℝ) := by nlinarith
        have h2 : j + 1 = j' + 1 := by exact_mod_cast h1
        omega
      subst hjj; refine ⟨c₂ / c₁, ?_⟩
      rw [← hφ_sum, hφS0, add_zero, ← hψ_sum, hψS0, add_zero, hφA_eq, hψA_eq, smul_smul,
        div_mul_cancel₀ _ hc₁]
  · have hψA0 : (ψA : TadpoleL2 L₁ L₂) = 0 := by
      by_contra hne; exact hno_both ψA ψS hne hψA_odd hψA_eig hψS0 hψS_sym hψS_eig
    have hφA0 : (φA : TadpoleL2 L₁ L₂) = 0 := by
      by_contra hne; exact hno_both φA ψS hne hφA_odd hφA_eig hψS0 hψS_sym hψS_eig
    obtain ⟨c₁, hc₁, hψS_eq⟩ := hno_res ψS hψS0 hψS_sym hψS_eig
    by_cases hφS0 : (φS : TadpoleL2 L₁ L₂) = 0
    · refine ⟨0, ?_⟩; rw [← hφ_sum, hφA0, hφS0, add_zero, zero_smul]
    · obtain ⟨c₂, _, hφS_eq⟩ := hno_res φS hφS0 hφS_sym hφS_eig
      refine ⟨c₂ / c₁, ?_⟩
      rw [← hφ_sum, hφA0, zero_add, ← hψ_sum, hψA0, zero_add, hφS_eq, hψS_eq, smul_smul,
        div_mul_cancel₀ _ hc₁]

/-! ### 3. Refutation 1 of Proposition `\ref{prop-Riesz_1bis}` (`-2 < kMinus < 0`) -/

private lemma not_dense_span_of_ortho {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} {g : H} (hg : g ≠ 0) (horth : ∀ x ∈ S, ⟪g, x⟫_ℝ = 0) :
    ¬ Dense (Submodule.span ℝ S : Set H) := by
  intro hdense
  have horth_bot := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense)
  have hmem : g ∈ (Submodule.span ℝ S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    have hle : Submodule.span ℝ S ≤ LinearMap.ker (innerSL ℝ g).toLinearMap := by
      rw [Submodule.span_le]; exact fun x hx ↦ horth x hx
    intro u hu; have hu0 : ⟪g, u⟫_ℝ = 0 := hle hu; rwa [real_inner_comm]
  change g ∈ (Submodule.span ℝ S)ᗮ at hmem
  rw [show (Submodule.span ℝ S)ᗮ = ⊥ from horth_bot, Submodule.mem_bot] at hmem
  exact hg hmem

/-- Negative-eigenvalue symmetric `H²` profile (`lam = -κ² < 0`, `κ > 0`):
`(cosh(κ (x - L₁ / 2)), (cosh(κ L₁ / 2) / sinh(κ L₂)) sinh(κ x))`. -/
def tadpoleSymNegMode {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (κ : ℝ) :
    TadpoleH2Hat L₁ L₂ :=
  (w22CoshSub hL₁ κ (L₁ / 2),
   (Real.cosh (κ * L₁ / 2) / Real.sinh (κ * L₂)) • w22Sinh hL₂ κ)

theorem tadpoleSymNegMode_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (κ : ℝ) :
    tadpoleSymNegMode hL₁ hL₂ κ =
      (w22CoshSub hL₁ κ (L₁ / 2),
       (Real.cosh (κ * L₁ / 2) / Real.sinh (κ * L₂)) • w22Sinh hL₂ κ) := (rfl)

/-- **Omitted negative-eigenvalue hyperbolic branch for `-2 < kMinus < 0`**: for every `0 < L₁`,
`0 < L₂`, and `-2 < kMinus < 0`, there exist `κ > 0` solving
`tanh(κ L₁ / 2) * tanh(κ L₂) = (-kMinus) / 2` and a nonzero symmetric eigenfunction `ψ_- ∈ D(Ã)`
with strictly negative eigenvalue `-(κ ^ 2) < 0`. -/
theorem exists_neg_eigenvector_tadpoleAltOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hk_lo : -2 < kMinus) (hk_hi : kMinus < 0) :
    ∃ (κ : ℝ) (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
      0 < κ ∧ Real.tanh (κ * (L₁ / 2)) * Real.tanh (κ * L₂) = (-kMinus) / 2 ∧
      (ψ : TadpoleL2 L₁ L₂) ≠ 0 ∧
      tadpoleReflectL2 L₁ L₂ (ψ : TadpoleL2 L₁ L₂) = (ψ : TadpoleL2 L₁ L₂) ∧
      tadpoleAltOperator hL₁ hL₂ kMinus ψ = (-(κ ^ 2)) • (ψ : TadpoleL2 L₁ L₂) := by
  have hc0 : 0 < (-kMinus) / 2 := by linarith
  have hc1 : (-kMinus) / 2 < 1 := by linarith
  obtain ⟨κ, hκ, hdisp⟩ := exists_pos_tanh_mul_tanh_eq (half_pos hL₁) hL₂ hc0 hc1
  have hsh : Real.sinh (κ * L₂) ≠ 0 := Real.sinh_ne_zero.mpr (mul_pos hκ hL₂).ne'
  let U : TadpoleH2Hat L₁ L₂ := tadpoleSymNegMode hL₁ hL₂ κ
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : κ * (L₁ / 2) = κ * L₁ / 2 := by ring
  have hH10 : tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ := by
    refine mem_tadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_⟩
    · dsimp [U]; rw [tadpoleSymNegMode_def, tadpoleH2HatToH1Hat_snd, map_smul, map_smul,
        edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh, smul_zero]
    · dsimp [U]; rw [tadpoleSymNegMode_def, tadpoleH2HatToH1Hat_fst, edgeH2ToH1_w22CoshSub,
        edgeTrace0_w1pCoshSub, edgeTraceL_w1pCoshSub, hhalf]
    · dsimp [U]; rw [tadpoleSymNegMode_def, tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd,
        map_smul, map_smul, edgeH2ToH1_w22CoshSub, edgeH2ToH1_w22Sinh, edgeTraceL_w1pCoshSub,
        edgeTraceL_w1pSinh, hhalf, hmul, smul_eq_mul]
      exact (div_mul_cancel₀ _ hsh).symm
  have hflux : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := by
    dsimp [U]; rw [tadpoleSymNegMode_def, edgeH2DerivTrace0_w22CoshSub,
      edgeH2DerivTraceL_w22CoshSub, map_smul, edgeH2DerivTraceL_w22Sinh, hhalf, hmul, smul_eq_mul]
    have hdisp' := hdisp
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hmul] at hdisp'
    have h1 : 2 * Real.sinh (κ * L₁ / 2) * Real.sinh (κ * L₂) =
        (-kMinus) * Real.cosh (κ * L₁ / 2) * Real.cosh (κ * L₂) := by
      field_simp [(Real.cosh_pos _).ne'] at hdisp'; linarith
    field_simp [hsh]; linear_combination -κ * h1
  have hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain := by
    rw [tadpoleAltOperator_domain]
    exact tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule hH10 hflux
  refine ⟨κ, ⟨tadpoleH2HatToL2 L₁ L₂ U, hmem⟩, hκ, hdisp, ?_, ?_, ?_⟩
  · intro h0
    have h1 : edgeH2ToH1 L₁ (w22CoshSub hL₁ κ (L₁ / 2)) = 0 := ext_edgeValueL2 (by
      simpa [U, tadpoleSymNegMode_def, tadpoleH2HatToL2_fst] using
        congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h0)
    have hrep := congrArg (fun u : EdgeH1 L₁ ↦ edgeRepC0 hL₁ u ⟨L₁ / 2,
      by constructor <;> linarith⟩) h1
    rw [edgeH2ToH1_w22CoshSub, edgeRepC0_w1pCoshSub, map_zero, ContinuousMap.zero_apply] at hrep
    simp at hrep
  · refine tadpoleL2_ext ?_ (by simp)
    rw [tadpoleReflectL2_fst, tadpoleH2HatToL2_fst]
    dsimp [U]; rw [tadpoleSymNegMode_def, edgeH2ToH1_w22CoshSub]
    exact edgeReflectL2_eq_self_of_ae_symm _ _ (edgeValueL2_w1pCoshSub_ae hL₁ κ (L₁ / 2)) fun x ↦ by
      rw [show κ * (L₁ - x - L₁ / 2) = -(κ * (x - L₁ / 2)) by ring, Real.cosh_neg]
  · refine tadpoleL2_ext ?_ ?_
    · rw [tadpoleAltOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst]
      dsimp [U]; rw [tadpoleSymNegMode_def, edgeSecondDerivL2_w22CoshSub, edgeH2ToH1_w22CoshSub,
        neg_smul]
    · rw [tadpoleAltOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd]
      dsimp [U]; rw [tadpoleSymNegMode_def, map_smul, edgeSecondDerivL2_w22Sinh, map_smul,
        map_smul, edgeH2ToH1_w22Sinh, neg_smul, smul_comm]

/-- **Counterexample to Proposition `\ref{prop-Riesz_1bis}` (`L1490--1492`, negative-eigenvalue
incompleteness)**: for every `0 < L₁`, `0 < L₂`, and `-2 < kMinus < 0`, the positive-eigenvalue
eigenfunctions of `tadpoleAltOperator` are orthogonal to `(ψ_-.fst, kMinus • ψ_-.snd) ≠ 0`, so
their span is not dense and no positive-eigenvalue eigenfamily forms an `IsRieszBasis`. -/
theorem not_dense_span_pos_eigenvectors_tadpoleAltOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hk_lo : -2 < kMinus) (hk_hi : kMinus < 0) :
    ¬ Dense (Submodule.span ℝ {x : TadpoleL2 L₁ L₂ |
      ∃ (μ : ℝ) (φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
        0 < μ ∧ (φ : TadpoleL2 L₁ L₂) = x ∧
          tadpoleAltOperator hL₁ hL₂ kMinus φ = μ • (φ : TadpoleL2 L₁ L₂)} :
      Set (TadpoleL2 L₁ L₂)) ∧
    ∀ {ι : Type*} (v : ι → TadpoleL2 L₁ L₂) (A B : ℝ),
      (∀ i : ι, ∃ (μ : ℝ) (φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
        0 < μ ∧ (φ : TadpoleL2 L₁ L₂) = v i ∧
          tadpoleAltOperator hL₁ hL₂ kMinus φ = μ • (φ : TadpoleL2 L₁ L₂)) →
      ¬ InnerProductSpace.IsRieszBasis ℝ v A B := by
  obtain ⟨κ, ψ, hκ, _, hψ_ne, _, hψ_eig⟩ :=
    exists_neg_eigenvector_tadpoleAltOperator hL₁ hL₂ hk_lo hk_hi
  let g : TadpoleL2 L₁ L₂ := WithLp.toLp 2 (ψ.1.fst, kMinus • ψ.1.snd)
  have hg_ne : g ≠ 0 := fun h0 ↦ hψ_ne (tadpoleL2_ext
    (by simpa [g] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h0)
    (by
      have hs := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) h0
      simp only [g, WithLp.toLp_snd, WithLp.zero_snd, smul_eq_zero] at hs
      exact hs.resolve_left hk_hi.ne))
  let S : Set (TadpoleL2 L₁ L₂) := {x |
    ∃ (μ : ℝ) (φ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain),
      0 < μ ∧ (φ : TadpoleL2 L₁ L₂) = x ∧
        tadpoleAltOperator hL₁ hL₂ kMinus φ = μ • (φ : TadpoleL2 L₁ L₂)}
  have hnot_dense : ¬ Dense (Submodule.span ℝ S : Set (TadpoleL2 L₁ L₂)) :=
    not_dense_span_of_ortho hg_ne (by
      rintro _ ⟨μ, φ, hμ, hφx, hφ_eig⟩
      subst hφx
      have hinner_eq : ⟪g, (φ : TadpoleL2 L₁ L₂)⟫_ℝ =
          tadpoleWeightedInner L₁ L₂ kMinus ψ.1 (φ : TadpoleL2 L₁ L₂) := by
        rw [inner_tadpoleL2_eq, tadpoleWeightedInner_apply]; simp [g, inner_smul_left]
      rw [hinner_eq]
      have hsym := tadpoleWeightedInner_tadpoleAltOperator_symm hL₁ hL₂ kMinus ψ φ
      rw [hψ_eig, hφ_eig, tadpoleWeightedInner_smul_left, tadpoleWeightedInner_smul_right] at hsym
      exact (mul_eq_zero.mp (by linarith : (-(κ ^ 2) - μ) * _ = 0)).resolve_left
        (by nlinarith [sq_pos_of_pos hκ]))
  refine ⟨hnot_dense, fun v A B hv hrb ↦ ?_⟩
  have hsub : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ S := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (hv i)
  exact hnot_dense
    (Dense.mono (SetLike.coe_subset_coe.mpr hsub) (InnerProductSpace.isRieszBasis_iff.mp hrb).2)

/-- Concrete specialization of `not_dense_span_pos_eigenvectors_tadpoleAltOperator` at
`(L₁, L₂, kMinus) = (2, 1, -1)`. -/
theorem not_isRieszBasis_pos_eigenvectors_tadpoleAltOperator_concrete {ι : Type*}
    (v : ι → TadpoleL2 2 1) (A B : ℝ)
    (hv : ∀ i : ι, ∃ (μ : ℝ) (φ : (tadpoleAltOperator two_pos one_pos (-1)).domain),
      0 < μ ∧ (φ : TadpoleL2 2 1) = v i ∧
        tadpoleAltOperator two_pos one_pos (-1) φ = μ • (φ : TadpoleL2 2 1)) :
    ¬ InnerProductSpace.IsRieszBasis ℝ v A B :=
  (not_dense_span_pos_eigenvectors_tadpoleAltOperator two_pos one_pos
    (by norm_num) (by norm_num)).2 v A B hv

/-! ### 4. Refutation 2 of Proposition `\ref{prop-Riesz_1bis}` (`(2, √2)`, Krein-null mode) -/

private lemma norm_edgeValueL2_w1pSin_sq_tad {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) :
    ‖edgeValueL2 L (w1pSin hL ω)‖ ^ 2 = (2 * ω * L - Real.sin (2 * ω * L)) / (4 * ω) := by
  rw [← real_inner_self_eq_norm_sq, inner_edgeL2_eq_setIntegral]
  have hae : (fun x : ℝ ↦ (edgeValueL2 L (w1pSin hL ω) : ℝ → ℝ) x *
        (edgeValueL2 L (w1pSin hL ω) : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sin (ω * x) ^ 2 := by
    filter_upwards [edgeValueL2_w1pSin_ae hL ω] with x hx; rw [hx, sq]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * ω * x) / (4 * ω)
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt F (Real.sin (ω * x) ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * t) / (4 * ω))
        (Real.cos (2 * ω * x) / 2) x := by
      refine (((Real.hasDerivAt_sin (2 * ω * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 * ω))).div_const (4 * ω)).congr_deriv ?_
      field_simp [hω]; ring
    refine (((hasDerivAt_id x).div_const 2).sub h2).congr_deriv ?_
    rw [Real.sin_sq_eq_half_sub, mul_assoc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      0 L)]
  simp only [F, zero_div, mul_zero, Real.sin_zero, sub_zero]; field_simp [hω]; ring

private lemma norm_edgeValueL2_w1pCosSub_half_sq {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) :
    ‖edgeValueL2 L (w1pCosSub hL ω (L / 2))‖ ^ 2 =
      (2 * ω * L + 2 * Real.sin (ω * L)) / (4 * ω) := by
  rw [← real_inner_self_eq_norm_sq, inner_edgeL2_eq_setIntegral]
  have hae : (fun x : ℝ ↦ (edgeValueL2 L (w1pCosSub hL ω (L / 2)) : ℝ → ℝ) x *
        (edgeValueL2 L (w1pCosSub hL ω (L / 2)) : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.cos (ω * (x - L / 2)) ^ 2 := by
    filter_upwards [edgeValueL2_w1pCosSub_ae hL ω (L / 2)] with x hx; rw [hx, sq]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (2 * ω * (x - L / 2)) / (4 * ω)
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt F (Real.cos (ω * (x - L / 2)) ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * (t - L / 2)) / (4 * ω))
        (Real.cos (2 * ω * (x - L / 2)) / 2) x := by
      refine (((Real.hasDerivAt_sin (2 * ω * (x - L / 2))).comp x
        (by simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul (2 * ω))).div_const
          (4 * ω)).congr_deriv ?_
      field_simp [hω]; ring
    refine (((hasDerivAt_id x).div_const 2).add h2).congr_deriv ?_
    have hcos2 : Real.cos (2 * ω * (x - L / 2)) = 2 * Real.cos (ω * (x - L / 2)) ^ 2 - 1 := by
      rw [show 2 * ω * (x - L / 2) = 2 * (ω * (x - L / 2)) by ring, Real.cos_two_mul]
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).pow 2).intervalIntegrable 0 L)]
  have haL : 2 * ω * (L - L / 2) = ω * L := by ring
  have ha0 : 2 * ω * (0 - L / 2) = -(ω * L) := by ring
  dsimp [F]
  rw [haL, ha0, Real.sin_neg]
  field_simp [hω]; ring

/-- Existence of a Krein-null frequency `ω₀ ∈ (π / √2, π)` on `(L₁, L₂) = (2, √2)`. -/
theorem exists_tadpoleKreinNull_freq :
    ∃ ω₀ ∈ Ioo (Real.pi / Real.sqrt 2) Real.pi,
      Real.sin (2 * Real.sqrt 2 * ω₀) + Real.sqrt 2 * Real.sin (2 * ω₀) = 0 ∧
        0 < Real.sin ω₀ ∧ Real.cos ω₀ < 0 ∧
        Real.sin (Real.sqrt 2 * ω₀) < 0 ∧ Real.cos (Real.sqrt 2 * ω₀) < 0 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsin_sq2_neg : Real.sin (Real.sqrt 2 * Real.pi) < 0 := by
    rw [show Real.sqrt 2 * Real.pi = (Real.sqrt 2 * Real.pi - Real.pi) + Real.pi by ring,
      Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsqrt2_gt])
      (by nlinarith [Real.pi_pos, hsqrt2_lt])
  have hsin_2sq2_pos : 0 < Real.sin (2 * Real.sqrt 2 * Real.pi) := by
    rw [show 2 * Real.sqrt 2 * Real.pi = (2 * Real.sqrt 2 * Real.pi - 2 * Real.pi) + 2 * Real.pi by
        ring, Real.sin_add_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsqrt2_gt])
      (by nlinarith [Real.pi_pos, hsqrt2_lt])
  let a : ℝ := Real.pi / Real.sqrt 2
  let b : ℝ := Real.pi
  let f : ℝ → ℝ := fun ω ↦ Real.sin (2 * Real.sqrt 2 * ω) + Real.sqrt 2 * Real.sin (2 * ω)
  have hcont : ContinuousOn f (Icc a b) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).continuousOn
  have hfa : f a < 0 := by
    have ha1 : 2 * Real.sqrt 2 * a = 2 * Real.pi := by dsimp [a]; field_simp [hsqrt2_pos.ne']
    have ha2 : 2 * a = Real.sqrt 2 * Real.pi := by
      dsimp [a]; rw [mul_div_assoc', div_eq_iff hsqrt2_pos.ne']
      calc 2 * Real.pi = (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by
            rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        _ = Real.sqrt 2 * Real.pi * Real.sqrt 2 := by ring
    simp only [f, ha1, ha2, Real.sin_two_pi, zero_add]
    exact mul_neg_of_pos_of_neg hsqrt2_pos hsin_sq2_neg
  have hfb : 0 < f b := by
    simp only [f, b, Real.sin_two_pi, mul_zero, add_zero]; exact hsin_2sq2_pos
  obtain ⟨ω₀, hω₀_mem, hω₀_eq⟩ :=
    intermediate_value_Ioo (div_lt_self Real.pi_pos (by linarith)).le hcont ⟨hfa, hfb⟩
  have hω₀_gt_half : Real.pi / 2 < ω₀ := by
    have : Real.pi / 2 < Real.pi / Real.sqrt 2 :=
      div_lt_div_of_pos_left Real.pi_pos hsqrt2_pos (by linarith)
    linarith [hω₀_mem.1]
  have hsq2_ω₀_gt : Real.pi < Real.sqrt 2 * ω₀ := (div_lt_iff₀' hsqrt2_pos).mp hω₀_mem.1
  have hsq2_ω₀_lt : Real.sqrt 2 * ω₀ < 3 * Real.pi / 2 := by
    nlinarith [Real.pi_pos, hsqrt2_lt, hω₀_mem.2]
  have hshift : Real.sqrt 2 * ω₀ - Real.pi ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by linarith, by linarith [Real.pi_pos]⟩
  refine ⟨ω₀, hω₀_mem, hω₀_eq,
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hω₀_gt_half]) hω₀_mem.2,
    Real.cos_neg_of_pi_div_two_lt_of_lt hω₀_gt_half (by linarith [Real.pi_pos, hω₀_mem.2]), ?_, ?_⟩
  · rw [show Real.sqrt 2 * ω₀ = (Real.sqrt 2 * ω₀ - Real.pi) + Real.pi by ring,
      Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi hshift.1 (by linarith [Real.pi_pos, hshift.2])
  · rw [show Real.sqrt 2 * ω₀ = (Real.sqrt 2 * ω₀ - Real.pi) + Real.pi by ring,
      Real.cos_add_pi, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hshift.1], hshift.2⟩

/-- Distinguished Krein-null frequency `ω₀ ∈ (π / √2, π)` on `(L₁, L₂) = (2, √2)`. -/
def tadpoleKreinFreq : ℝ := exists_tadpoleKreinNull_freq.choose

/-- Distinguished negative conductivity `k₀ < 0` matched to `tadpoleKreinFreq` on `(2, √2)`. -/
def tadpoleKreinKMinus : ℝ :=
  2 * (Real.sin tadpoleKreinFreq / Real.cos tadpoleKreinFreq) /
    (Real.cos (Real.sqrt 2 * tadpoleKreinFreq) / Real.sin (Real.sqrt 2 * tadpoleKreinFreq))

theorem tadpoleKreinFreq_mem_Ioo :
    tadpoleKreinFreq ∈ Ioo (Real.pi / Real.sqrt 2) Real.pi :=
  exists_tadpoleKreinNull_freq.choose_spec.1

theorem tadpoleKreinKMinus_neg : tadpoleKreinKMinus < 0 := by
  have hs := exists_tadpoleKreinNull_freq.choose_spec
  dsimp [tadpoleKreinKMinus]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg two_pos (div_neg_of_pos_of_neg hs.2.2.1 hs.2.2.2.1))
    (div_pos_of_neg_of_neg hs.2.2.2.2.2 hs.2.2.2.2.1)

private lemma tadpole_two_sqrt2_irr :
    (2 : ℝ) / Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ) := by
  have heq : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]; exact irrational_sqrt_two

private lemma tadpoleKreinNullMode_mem_and_eigen :
    let hL₁ : (0 : ℝ) < 2 := two_pos
    let hL₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    ∃ hmem : tadpoleH2HatToL2 2 (Real.sqrt 2) (tadpoleSymAltMode hL₁ hL₂ tadpoleKreinFreq) ∈
        (tadpoleAltOperator hL₁ hL₂ tadpoleKreinKMinus).domain,
      tadpoleH2HatToL2 2 (Real.sqrt 2) (tadpoleSymAltMode hL₁ hL₂ tadpoleKreinFreq) ≠ 0 ∧
      tadpoleAltOperator hL₁ hL₂ tadpoleKreinKMinus
          ⟨tadpoleH2HatToL2 2 (Real.sqrt 2) (tadpoleSymAltMode hL₁ hL₂ tadpoleKreinFreq), hmem⟩ =
        (tadpoleKreinFreq ^ 2) •
          tadpoleH2HatToL2 2 (Real.sqrt 2) (tadpoleSymAltMode hL₁ hL₂ tadpoleKreinFreq) := by
  intro hL₁ hL₂
  have hs := exists_tadpoleKreinNull_freq.choose_spec
  have hcos1 : Real.cos (tadpoleKreinFreq * 2 / 2) ≠ 0 := by
    have : tadpoleKreinFreq * 2 / 2 = tadpoleKreinFreq := by ring
    rw [this]; exact hs.2.2.2.1.ne
  have hsin2 : Real.sin (tadpoleKreinFreq * Real.sqrt 2) ≠ 0 := by
    rw [mul_comm]; exact hs.2.2.2.2.1.ne
  have hdisp : tadpoleSymAltDispersion 2 (Real.sqrt 2) tadpoleKreinKMinus tadpoleKreinFreq := by
    rw [tadpoleSymAltDispersion_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin,
      show tadpoleKreinFreq * 2 / 2 = tadpoleKreinFreq by ring,
      mul_comm tadpoleKreinFreq (Real.sqrt 2)]
    dsimp [tadpoleKreinKMinus]
    have hc1 : Real.cos tadpoleKreinFreq ≠ 0 := hs.2.2.2.1.ne
    have hs2 : Real.sin (Real.sqrt 2 * tadpoleKreinFreq) ≠ 0 := hs.2.2.2.2.1.ne
    have hc2 : Real.cos (Real.sqrt 2 * tadpoleKreinFreq) ≠ 0 := hs.2.2.2.2.2.ne
    field_simp [hc1, hs2, hc2]; ring
  obtain ⟨hmem, hne, _, heig⟩ := tadpoleSymAltMode_eigenpair hL₁ hL₂ hcos1 hsin2 hdisp
  exact ⟨hmem, hne, heig⟩

/-- Explicit Krein-null eigenfunction `ψ₀ ∈ D(Ã)` on `(L₁, L₂) = (2, √2)` at
`kMinus = tadpoleKreinKMinus < 0` and eigenvalue `tadpoleKreinFreq ^ 2`. -/
def tadpoleKreinNullMode :
    (tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus).domain :=
  ⟨tadpoleH2HatToL2 2 (Real.sqrt 2)
      (tadpoleSymAltMode two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinFreq),
    tadpoleKreinNullMode_mem_and_eigen.choose⟩

@[simp]
theorem tadpoleKreinNullMode_coe :
    (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)) =
      tadpoleH2HatToL2 2 (Real.sqrt 2)
        (tadpoleSymAltMode two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinFreq) := (rfl)

theorem tadpoleKreinNullMode_ne_zero :
    (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)) ≠ 0 :=
  tadpoleKreinNullMode_mem_and_eigen.choose_spec.1

theorem tadpoleAltOperator_tadpoleKreinNullMode :
    tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus
        tadpoleKreinNullMode =
      (tadpoleKreinFreq ^ 2) • (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)) :=
  tadpoleKreinNullMode_mem_and_eigen.choose_spec.2

/-- `tadpoleKreinNullMode` has vanishing indefinite weighted self-product `(ψ₀, ψ₀)_{k₀} = 0`. -/
theorem tadpoleWeightedInner_tadpoleKreinNullMode_self :
    tadpoleWeightedInner 2 (Real.sqrt 2) tadpoleKreinKMinus
      (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2))
      (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)) = 0 := by
  have hs := exists_tadpoleKreinNull_freq.choose_spec
  have hω_pos : 0 < tadpoleKreinFreq := by
    have : 0 < Real.pi / Real.sqrt 2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr two_pos)
    linarith [tadpoleKreinFreq_mem_Ioo.1]
  have hω_ne : tadpoleKreinFreq ≠ 0 := hω_pos.ne'
  rw [tadpoleWeightedInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h0 : ‖(tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)).fst‖ ^ 2 =
      (4 * tadpoleKreinFreq + 2 * Real.sin (2 * tadpoleKreinFreq)) / (4 * tadpoleKreinFreq) := by
    rw [tadpoleKreinNullMode_coe, tadpoleH2HatToL2_fst, tadpoleSymAltMode_def, edgeH2ToH1_w22CosSub,
      norm_edgeValueL2_w1pCosSub_half_sq two_pos hω_ne]; ring_nf
  have h1 : ‖(tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)).snd‖ ^ 2 =
      (Real.cos tadpoleKreinFreq / Real.sin (Real.sqrt 2 * tadpoleKreinFreq)) ^ 2 *
        ((2 * Real.sqrt 2 * tadpoleKreinFreq - Real.sin (2 * Real.sqrt 2 * tadpoleKreinFreq)) /
          (4 * tadpoleKreinFreq)) := by
    rw [tadpoleKreinNullMode_coe, tadpoleH2HatToL2_snd, tadpoleSymAltMode_def, map_smul, map_smul,
      edgeH2ToH1_w22Sin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_edgeValueL2_w1pSin_sq_tad (Real.sqrt_pos.mpr two_pos) hω_ne,
      show tadpoleKreinFreq * 2 / 2 = tadpoleKreinFreq by ring,
      mul_comm tadpoleKreinFreq (Real.sqrt 2),
      show 2 * tadpoleKreinFreq * Real.sqrt 2 = 2 * Real.sqrt 2 * tadpoleKreinFreq by ring]
  have h2sin : Real.sin (2 * Real.sqrt 2 * tadpoleKreinFreq) =
      -(Real.sqrt 2 * Real.sin (2 * tadpoleKreinFreq)) := eq_neg_of_add_eq_zero_left hs.2.1
  have hdouble1 : Real.sin (2 * tadpoleKreinFreq) =
      2 * Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq :=
    Real.sin_two_mul tadpoleKreinFreq
  have hprod :
      Real.sin (Real.sqrt 2 * tadpoleKreinFreq) * Real.cos (Real.sqrt 2 * tadpoleKreinFreq) =
      -(Real.sqrt 2 * (Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq)) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← mul_assoc, ← Real.sin_two_mul, ← mul_assoc, h2sin, hdouble1]; ring
  rw [h0, h1, h2sin, hdouble1]
  have hs1 : Real.sin tadpoleKreinFreq ≠ 0 := hs.2.2.1.ne'
  have hc1 : Real.cos tadpoleKreinFreq ≠ 0 := hs.2.2.2.1.ne
  have hs2 : Real.sin (Real.sqrt 2 * tadpoleKreinFreq) ≠ 0 := hs.2.2.2.2.1.ne
  have hc2 : Real.cos (Real.sqrt 2 * tadpoleKreinFreq) ≠ 0 := hs.2.2.2.2.2.ne
  have hkM_mul : tadpoleKreinKMinus *
      (Real.cos tadpoleKreinFreq / Real.sin (Real.sqrt 2 * tadpoleKreinFreq)) ^ 2 =
      2 * Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq /
        (Real.sin (Real.sqrt 2 * tadpoleKreinFreq) * Real.cos (Real.sqrt 2 * tadpoleKreinFreq))
          := by
    dsimp [tadpoleKreinKMinus]
    set θ₂ := Real.sqrt 2 * tadpoleKreinFreq
    field_simp [hc1, hs2, hc2]
  calc (4 * tadpoleKreinFreq + 2 * (2 * Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq)) /
        (4 * tadpoleKreinFreq) +
      tadpoleKreinKMinus *
        ((Real.cos tadpoleKreinFreq / Real.sin (Real.sqrt 2 * tadpoleKreinFreq)) ^ 2 *
          ((2 * Real.sqrt 2 * tadpoleKreinFreq -
            -(Real.sqrt 2 * (2 * Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq))) /
            (4 * tadpoleKreinFreq)))
      = ((2 * tadpoleKreinFreq + 2 * Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq) /
          (2 * tadpoleKreinFreq * Real.sin (Real.sqrt 2 * tadpoleKreinFreq) *
            Real.cos (Real.sqrt 2 * tadpoleKreinFreq))) *
          (Real.sin (Real.sqrt 2 * tadpoleKreinFreq) * Real.cos (Real.sqrt 2 * tadpoleKreinFreq) +
            Real.sqrt 2 * (Real.sin tadpoleKreinFreq * Real.cos tadpoleKreinFreq)) := by
        rw [← mul_assoc tadpoleKreinKMinus, hkM_mul]
        set θ₂ := Real.sqrt 2 * tadpoleKreinFreq
        field_simp [hω_ne, hs2, hc2]
        ring
    _ = 0 := by rw [hprod, neg_add_cancel, mul_zero]

/-- Nonzero witness vector `g₀ := (ψ₀.fst, tadpoleKreinKMinus • ψ₀.snd) ∈ TadpoleL2 2 (√2)`
orthogonal to EVERY eigenvector of `tadpoleAltOperator` across all `lam ∈ ℝ`. -/
def tadpoleKreinOrthWitness : TadpoleL2 2 (Real.sqrt 2) :=
  WithLp.toLp 2
    ((tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)).fst,
     tadpoleKreinKMinus • (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2)).snd)

theorem tadpoleKreinOrthWitness_ne_zero : tadpoleKreinOrthWitness ≠ 0 := fun h0 ↦
  tadpoleKreinNullMode_ne_zero (tadpoleL2_ext
    (by simpa [tadpoleKreinOrthWitness] using
      congrArg (fun x : TadpoleL2 2 (Real.sqrt 2) ↦ x.fst) h0)
    (by
      have hs := congrArg (fun x : TadpoleL2 2 (Real.sqrt 2) ↦ x.snd) h0
      simp only [tadpoleKreinOrthWitness, WithLp.toLp_snd, WithLp.zero_snd, smul_eq_zero] at hs
      exact hs.resolve_left tadpoleKreinKMinus_neg.ne))

/-- **Counterexample to Proposition `\ref{prop-Riesz_1bis}` (orthogonality across ALL `lam ∈ ℝ`)**:
`tadpoleKreinOrthWitness ≠ 0` is `L²`-orthogonal to every real eigenvector of `tadpoleAltOperator`
on `(2, √2)` at `kMinus = tadpoleKreinKMinus < 0`, for EVERY eigenvalue `lam ∈ ℝ`. -/
theorem inner_tadpoleKreinOrthWitness_eigenvector_eq_zero (lam : ℝ)
    (φ : (tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus).domain)
    (heig : tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus φ =
      lam • (φ : TadpoleL2 2 (Real.sqrt 2))) :
    ⟪tadpoleKreinOrthWitness, (φ : TadpoleL2 2 (Real.sqrt 2))⟫_ℝ = 0 := by
  have hinner_eq : ⟪tadpoleKreinOrthWitness, (φ : TadpoleL2 2 (Real.sqrt 2))⟫_ℝ =
      tadpoleWeightedInner 2 (Real.sqrt 2) tadpoleKreinKMinus
        (tadpoleKreinNullMode : TadpoleL2 2 (Real.sqrt 2))
        (φ : TadpoleL2 2 (Real.sqrt 2)) := by
    rw [inner_tadpoleL2_eq, tadpoleWeightedInner_apply]; simp [tadpoleKreinOrthWitness,
      inner_smul_left]
  rw [hinner_eq]
  by_cases hlam : lam = tadpoleKreinFreq ^ 2
  · rw [hlam] at heig
    have hω_sq_pos : 0 < tadpoleKreinFreq ^ 2 := sq_pos_of_pos (by
      have : 0 < Real.pi / Real.sqrt 2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr two_pos)
      linarith [tadpoleKreinFreq_mem_Ioo.1])
    obtain ⟨c, hc⟩ := tadpoleAltOperator_eigenspace_pos_le_one two_pos (Real.sqrt_pos.mpr two_pos)
      tadpole_two_sqrt2_irr tadpoleKreinKMinus_neg.ne hω_sq_pos tadpoleKreinNullMode_ne_zero
      tadpoleAltOperator_tadpoleKreinNullMode heig
    rw [hc, tadpoleWeightedInner_smul_right, tadpoleWeightedInner_tadpoleKreinNullMode_self,
      mul_zero]
  · have hsym := tadpoleWeightedInner_tadpoleAltOperator_symm two_pos (Real.sqrt_pos.mpr two_pos)
      tadpoleKreinKMinus tadpoleKreinNullMode φ
    rw [tadpoleAltOperator_tadpoleKreinNullMode, heig, tadpoleWeightedInner_smul_left,
      tadpoleWeightedInner_smul_right] at hsym
    exact (mul_eq_zero.mp (by linarith : (tadpoleKreinFreq ^ 2 - lam) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (Ne.symm hlam))

private def tadpoleKreinEigenspaceSet : Set (TadpoleL2 2 (Real.sqrt 2)) :=
  {x | ∃ (lam : ℝ)
      (φ : (tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus).domain),
    (φ : TadpoleL2 2 (Real.sqrt 2)) = x ∧
      tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus φ =
        lam • (φ : TadpoleL2 2 (Real.sqrt 2))}

/-- **Counterexample to Proposition `\ref{prop-Riesz_1bis}` (non-density)**: the real
eigenfunctions of `tadpoleAltOperator` at `(2, √2, tadpoleKreinKMinus)` do not span a dense
subspace of `TadpoleL2 2 (√2)`. -/
theorem not_dense_span_eigenvectors_tadpoleAltOperator_krein :
    ¬ Dense (Submodule.span ℝ {x : TadpoleL2 2 (Real.sqrt 2) |
      ∃ (lam : ℝ)
        (φ : (tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus).domain),
        (φ : TadpoleL2 2 (Real.sqrt 2)) = x ∧
          tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus φ =
            lam • (φ : TadpoleL2 2 (Real.sqrt 2))} : Set (TadpoleL2 2 (Real.sqrt 2))) :=
  not_dense_span_of_ortho tadpoleKreinOrthWitness_ne_zero (by
    rintro _ ⟨lam, φ, hφx, heig⟩; subst hφx
    exact inner_tadpoleKreinOrthWitness_eigenvector_eq_zero lam φ heig)

/-- **Counterexample to Proposition `\ref{prop-Riesz_1bis}` (no Riesz basis across ALL `lam ∈ ℝ`)**:
no family of real eigenfunctions of `tadpoleAltOperator` on `(2, √2)` at `tadpoleKreinKMinus`
forms an `InnerProductSpace.IsRieszBasis` of `TadpoleL2 2 (√2)`. -/
theorem not_isRieszBasis_eigenvectors_tadpoleAltOperator_krein {ι : Type*}
    (v : ι → TadpoleL2 2 (Real.sqrt 2)) (A B : ℝ)
    (heig : ∀ i : ι, ∃ (lam : ℝ)
      (φ : (tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus).domain),
      (φ : TadpoleL2 2 (Real.sqrt 2)) = v i ∧
        tadpoleAltOperator two_pos (Real.sqrt_pos.mpr two_pos) tadpoleKreinKMinus φ =
          lam • (φ : TadpoleL2 2 (Real.sqrt 2))) :
    ¬ InnerProductSpace.IsRieszBasis ℝ v A B := fun hrb ↦ by
  have hsub : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ tadpoleKreinEigenspaceSet := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (heig i)
  exact not_dense_span_eigenvectors_tadpoleAltOperator_krein
    (Dense.mono (SetLike.coe_subset_coe.mpr hsub) (InnerProductSpace.isRieszBasis_iff.mp hrb).2)

/-! ### 5. Sharp positive repair (`0 < kMinus`) for Proposition `\ref{prop-Riesz_1bis}` -/

private def tadpoleDiagCLM (L₁ L₂ a b : ℝ) : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (a • x.fst, b • x.snd)
      map_add' := fun x y ↦ tadpoleL2_ext (by simp [smul_add]) (by simp [smul_add])
      map_smul' := fun c x ↦ tadpoleL2_ext (by simp [smul_comm c]) (by simp [smul_comm c]) }
    (max |a| |b|)
    fun x ↦ by
      set M : ℝ := max |a| |b|
      have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
      have hnorm_sq : ∀ u : TadpoleL2 L₁ L₂, ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 := fun u ↦ by
        rw [← real_inner_self_eq_norm_sq, inner_tadpoleL2_eq, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq]
      have hsq : ‖WithLp.toLp 2 (a • x.fst, b • x.snd)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        rw [hnorm_sq, mul_pow, hnorm_sq]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, mul_pow]
        have ha : |a| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
        have hb : |b| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
        nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd‖]
      change ‖WithLp.toLp 2 (a • x.fst, b • x.snd)‖ ≤ M * ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (a • x.fst, b • x.snd)),
        mul_nonneg hM (norm_nonneg x)]

private theorem tadpoleDiagCLM_apply (L₁ L₂ a b : ℝ) (x : TadpoleL2 L₁ L₂) :
    tadpoleDiagCLM L₁ L₂ a b x = WithLp.toLp 2 (a • x.fst, b • x.snd) := (rfl)

/-- Diagonal Hilbert-space equivalence `W : TadpoleL2 L₁ L₂ ≃L[ℝ] TadpoleL2 L₁ L₂` mapping
`(u₁, u₂) ↦ (u₁, √kMinus • u₂)` for `0 < kMinus`. -/
def tadpoleWeightEquiv (L₁ L₂ : ℝ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    TadpoleL2 L₁ L₂ ≃L[ℝ] TadpoleL2 L₁ L₂ :=
  ContinuousLinearEquiv.equivOfInverse
    (tadpoleDiagCLM L₁ L₂ 1 (Real.sqrt kMinus))
    (tadpoleDiagCLM L₁ L₂ 1 (Real.sqrt kMinus)⁻¹)
    (fun x ↦ tadpoleL2_ext (by simp [tadpoleDiagCLM_apply]) (by
      simp only [tadpoleDiagCLM_apply, WithLp.toLp_snd, smul_smul]
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hkM).ne', one_smul]))
    (fun x ↦ tadpoleL2_ext (by simp [tadpoleDiagCLM_apply]) (by
      simp only [tadpoleDiagCLM_apply, WithLp.toLp_snd, smul_smul]
      rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hkM).ne', one_smul]))

@[simp]
theorem tadpoleWeightEquiv_apply (L₁ L₂ : ℝ) {kMinus : ℝ} (hkM : 0 < kMinus)
    (x : TadpoleL2 L₁ L₂) :
    tadpoleWeightEquiv L₁ L₂ hkM x = WithLp.toLp 2 (x.fst, Real.sqrt kMinus • x.snd) :=
  tadpoleL2_ext (by simp [tadpoleWeightEquiv, tadpoleDiagCLM_apply])
    (by simp [tadpoleWeightEquiv, tadpoleDiagCLM_apply])

@[simp]
theorem tadpoleWeightEquiv_symm_apply (L₁ L₂ : ℝ) {kMinus : ℝ} (hkM : 0 < kMinus)
    (x : TadpoleL2 L₁ L₂) :
    (tadpoleWeightEquiv L₁ L₂ hkM).symm x =
      WithLp.toLp 2 (x.fst, (Real.sqrt kMinus)⁻¹ • x.snd) :=
  tadpoleL2_ext (by simp [tadpoleWeightEquiv, tadpoleDiagCLM_apply])
    (by simp [tadpoleWeightEquiv, tadpoleDiagCLM_apply])

theorem inner_tadpoleWeightEquiv_eq_tadpoleWeightedInner (L₁ L₂ : ℝ) {kMinus : ℝ}
    (hkM : 0 < kMinus) (x y : TadpoleL2 L₁ L₂) :
    ⟪tadpoleWeightEquiv L₁ L₂ hkM x, tadpoleWeightEquiv L₁ L₂ hkM y⟫_ℝ =
      tadpoleWeightedInner L₁ L₂ kMinus x y := by
  rw [tadpoleWeightEquiv_apply, tadpoleWeightEquiv_apply, inner_tadpoleL2_eq,
    tadpoleWeightedInner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [← mul_assoc, ← sq, Real.sq_sqrt hkM.le]

/-- Conjugated operator `B = W ∘ Ã ∘ W⁻¹` on `TadpoleL2 L₁ L₂` for `0 < kMinus`. -/
def tadpoleWeightedSymOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {kMinus : ℝ}
    (hkM : 0 < kMinus) : TadpoleL2 L₁ L₂ →ₗ.[ℝ] TadpoleL2 L₁ L₂ where
  domain := (tadpoleAltOperator hL₁ hL₂ kMinus).domain.comap
    ((tadpoleWeightEquiv L₁ L₂ hkM).symm : TadpoleL2 L₁ L₂ →ₗ[ℝ] TadpoleL2 L₁ L₂)
  toFun :=
    { toFun := fun φ ↦ tadpoleWeightEquiv L₁ L₂ hkM
        (tadpoleAltOperator hL₁ hL₂ kMinus ⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm φ.1, φ.2⟩)
      map_add' := fun φ₁ φ₂ ↦ by
        have hsum : (⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm (φ₁ + φ₂).1, (φ₁ + φ₂).2⟩ :
              (tadpoleAltOperator hL₁ hL₂ kMinus).domain) =
            ⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm φ₁.1, φ₁.2⟩ +
              ⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm φ₂.1, φ₂.2⟩ :=
          Subtype.ext (map_add (tadpoleWeightEquiv L₁ L₂ hkM).symm φ₁.1 φ₂.1)
        rw [hsum, (tadpoleAltOperator hL₁ hL₂ kMinus).map_add, map_add]
      map_smul' := fun c φ ↦ by
        have hsm : (⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm (c • φ).1, (c • φ).2⟩ :
              (tadpoleAltOperator hL₁ hL₂ kMinus).domain) =
            c • ⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm φ.1, φ.2⟩ :=
          Subtype.ext (map_smul (tadpoleWeightEquiv L₁ L₂ hkM).symm c φ.1)
        rw [hsm, (tadpoleAltOperator hL₁ hL₂ kMinus).map_smul, map_smul]; rfl }

@[simp]
theorem mem_tadpoleWeightedSymOperator_domain_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} (hkM : 0 < kMinus) {φ : TadpoleL2 L₁ L₂} :
    φ ∈ (tadpoleWeightedSymOperator hL₁ hL₂ hkM).domain ↔
      (tadpoleWeightEquiv L₁ L₂ hkM).symm φ ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain := Iff.rfl

theorem tadpoleWeightedSymOperator_apply_coe {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} (hkM : 0 < kMinus) (φ : (tadpoleWeightedSymOperator hL₁ hL₂ hkM).domain) :
    tadpoleWeightedSymOperator hL₁ hL₂ hkM φ =
      tadpoleWeightEquiv L₁ L₂ hkM (tadpoleAltOperator hL₁ hL₂ kMinus
        ⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm φ.1,
          (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp φ.2⟩) := (rfl)

theorem tadpoleWeightedSymOperator_eigenvector_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} (hkM : 0 < kMinus) (φ : (tadpoleWeightedSymOperator hL₁ hL₂ hkM).domain)
    (lam : ℝ) :
    tadpoleWeightedSymOperator hL₁ hL₂ hkM φ = lam • (φ : TadpoleL2 L₁ L₂) ↔
      tadpoleAltOperator hL₁ hL₂ kMinus ⟨(tadpoleWeightEquiv L₁ L₂ hkM).symm φ.1,
          (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp φ.2⟩ =
        lam • (tadpoleWeightEquiv L₁ L₂ hkM).symm φ.1 := by
  rw [tadpoleWeightedSymOperator_apply_coe]
  constructor
  · intro h
    have h1 := congrArg (tadpoleWeightEquiv L₁ L₂ hkM).symm h
    rw [ContinuousLinearEquiv.symm_apply_apply, map_smul] at h1
    exact h1
  · intro h
    have h1 := congrArg (tadpoleWeightEquiv L₁ L₂ hkM) h
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1

/-- `tadpoleWeightedSymOperator` is formally self-adjoint for every `0 < kMinus`. -/
theorem isFormalAdjoint_tadpoleWeightedSymOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : 0 < kMinus) :
    (tadpoleWeightedSymOperator hL₁ hL₂ hkM).IsFormalAdjoint
      (tadpoleWeightedSymOperator hL₁ hL₂ hkM) := by
  intro φ₁ φ₂
  let W := tadpoleWeightEquiv L₁ L₂ hkM
  let ψ₁ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    ⟨W.symm φ₁.1, (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp φ₁.2⟩
  let ψ₂ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    ⟨W.symm φ₂.1, (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp φ₂.2⟩
  have h1 : ⟪tadpoleWeightedSymOperator hL₁ hL₂ hkM φ₁, (φ₂ : TadpoleL2 L₁ L₂)⟫_ℝ =
      tadpoleWeightedInner L₁ L₂ kMinus (tadpoleAltOperator hL₁ hL₂ kMinus ψ₁) ψ₂.1 := by
    rw [tadpoleWeightedSymOperator_apply_coe, show (φ₂ : TadpoleL2 L₁ L₂) = W ψ₂.1 from
      (W.apply_symm_apply φ₂.1).symm]
    exact inner_tadpoleWeightEquiv_eq_tadpoleWeightedInner L₁ L₂ hkM _ _
  have h2 : ⟪(φ₁ : TadpoleL2 L₁ L₂), tadpoleWeightedSymOperator hL₁ hL₂ hkM φ₂⟫_ℝ =
      tadpoleWeightedInner L₁ L₂ kMinus ψ₁.1 (tadpoleAltOperator hL₁ hL₂ kMinus ψ₂) := by
    rw [tadpoleWeightedSymOperator_apply_coe, show (φ₁ : TadpoleL2 L₁ L₂) = W ψ₁.1 from
      (W.apply_symm_apply φ₁.1).symm]
    exact inner_tadpoleWeightEquiv_eq_tadpoleWeightedInner L₁ L₂ hkM _ _
  exact h1.trans ((tadpoleWeightedInner_tadpoleAltOperator_symm hL₁ hL₂ kMinus ψ₁ ψ₂).trans h2.symm)

private lemma tadpoleWeight_sq_alt_eq_std {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {kMinus : ℝ} (hkM : 0 < kMinus) (ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain) :
    tadpoleWeightEquiv L₁ L₂ hkM
        (tadpoleWeightEquiv L₁ L₂ hkM (tadpoleAltOperator hL₁ hL₂ kMinus ψ)) =
      tadpoleStdOperator hL₁ hL₂ kMinus
        ⟨ψ.1, le_of_eq ((tadpoleAltOperator_domain hL₁ hL₂ kMinus).trans
          (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm) ψ.2⟩ := by
  refine tadpoleL2_ext ?_ ?_
  · simp only [tadpoleWeightEquiv_apply, tadpoleAltOperator_apply, tadpoleStdOperator_apply,
      WithLp.toLp_fst]
  · simp only [tadpoleWeightEquiv_apply, tadpoleAltOperator_apply, tadpoleStdOperator_apply,
      WithLp.toLp_snd, smul_smul, ← sq, Real.sq_sqrt hkM.le, smul_neg]

/-- `0` lies in the resolvent set of `tadpoleWeightedSymOperator`, with compact resolvent
`R_B = W ∘ R_A ∘ W` via `exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator`. -/
theorem exists_isResolventAt_zero_isCompactOperator_tadpoleWeightedSymOperator {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ R : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂,
      (tadpoleWeightedSymOperator hL₁ hL₂ hkM).IsResolventAt 0 R ∧ IsCompactOperator R := by
  obtain ⟨R_A, hR_A, hcomp_A⟩ :=
    exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator hL₁ hL₂ hkM.ne'
  let W := tadpoleWeightEquiv L₁ L₂ hkM
  let R_B : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂ :=
    (W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂).comp
      (R_A.comp (W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂))
  have hdom : ∀ g : TadpoleL2 L₁ L₂, R_B g ∈ (tadpoleWeightedSymOperator hL₁ hL₂ hkM).domain :=
    fun g ↦ by
      rw [mem_tadpoleWeightedSymOperator_domain_iff]
      change W.symm (W (R_A (W g))) ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain
      rw [W.symm_apply_apply, tadpoleAltOperator_domain, ← tadpoleStdOperator_domain]
      exact hR_A.mem_domain (W g)
  have hcomp_B : IsCompactOperator R_B := by
    change IsCompactOperator (⇑(W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂) ∘
      (⇑R_A ∘ ⇑(W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂)))
    exact (hcomp_A.comp_clm (W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂)).clm_comp
      (W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂)
  refine ⟨R_B, ⟨hdom, fun g ↦ ?_, fun φ ↦ ?_⟩, hcomp_B⟩
  · have hA_eq := hR_A.smul_sub_apply (W g)
    rw [zero_smul, zero_sub] at hA_eq ⊢
    have hsym_dom : (⟨W.symm (R_B g),
          (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp (hdom g)⟩ :
          (tadpoleAltOperator hL₁ hL₂ kMinus).domain) =
        ⟨R_A (W g), by
          rw [tadpoleAltOperator_domain, ← tadpoleStdOperator_domain]
          exact hR_A.mem_domain (W g)⟩ := Subtype.ext (W.symm_apply_apply _)
    rw [tadpoleWeightedSymOperator_apply_coe, hsym_dom]
    apply W.injective
    change W (-(W (tadpoleAltOperator hL₁ hL₂ kMinus ⟨R_A (W g), _⟩))) = W g
    rw [map_neg, tadpoleWeight_sq_alt_eq_std hkM]; exact hA_eq
  · let ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
      ⟨W.symm φ.1, (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp φ.2⟩
    let ψStd : (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
      ⟨ψ.1, le_of_eq ((tadpoleAltOperator_domain hL₁ hL₂ kMinus).trans
        (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm) ψ.2⟩
    have hW_eq : W ((0 : ℝ) • (φ : TadpoleL2 L₁ L₂) - tadpoleWeightedSymOperator hL₁ hL₂ hkM φ) =
        (0 : ℝ) • (ψStd : TadpoleL2 L₁ L₂) - tadpoleStdOperator hL₁ hL₂ kMinus ψStd := by
      rw [zero_smul, zero_sub, tadpoleWeightedSymOperator_apply_coe, map_neg,
        tadpoleWeight_sq_alt_eq_std hkM, zero_smul, zero_sub]
    change W (R_A (W ((0 : ℝ) • (φ : TadpoleL2 L₁ L₂) -
      tadpoleWeightedSymOperator hL₁ hL₂ hkM φ))) = φ.1
    rw [hW_eq, hR_A.apply_smul_sub ψStd]; exact W.apply_symm_apply φ.1

/-- `tadpoleWeightedSymOperator` is self-adjoint and has compact resolvent for all `0 < L₁`,
`0 < L₂`, and `0 < kMinus`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_tadpoleWeightedSymOperator {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : 0 < kMinus) :
    IsSelfAdjoint (tadpoleWeightedSymOperator hL₁ hL₂ hkM) ∧
      (tadpoleWeightedSymOperator hL₁ hL₂ hkM).HasCompactResolvent := by
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_tadpoleWeightedSymOperator hL₁ hL₂ hkM
  exact ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt
      (isFormalAdjoint_tadpoleWeightedSymOperator hL₁ hL₂ hkM) hR,
    hasCompactResolvent_of_isResolventAt hR hcomp⟩

private lemma separableSpace_tadpoleL2 (L₁ L₂ : ℝ) : SeparableSpace (TadpoleL2 L₁ L₂) := by
  have hnt : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hs : ∀ L : ℝ, SeparableSpace (EdgeL2 L) := fun L ↦
    let _ : SecondCountableTopology (EdgeL2 L) :=
      MeasureTheory.Lp.SecondCountableTopology (X := ℝ) (E := ℝ)
        (μ := volume.restrict (Ioo 0 L)) (p := 2)
    inferInstance
  have _ : SeparableSpace (EdgeL2 L₁) := hs L₁
  have _ : SeparableSpace (EdgeL2 L₂) := hs L₂
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeL2 L₁) (EdgeL2 L₂)).symm
  exact e.surjective.denseRange.separableSpace e.continuous

/-- Orthonormal Hilbert basis of `TadpoleL2 L₁ L₂` consisting of eigenvectors of
`tadpoleWeightedSymOperator hL₁ hL₂ hkM` (`0 < kMinus`). -/
theorem exists_hilbertBasis_eigenvectors_tadpoleWeightedSymOperator {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (b : HilbertBasis ℕ ℝ (TadpoleL2 L₁ L₂)) (eig : ℕ → ℝ),
      ∀ n : ℕ, ∃ h : b n ∈ (tadpoleWeightedSymOperator hL₁ hL₂ hkM).domain,
        tadpoleWeightedSymOperator hL₁ hL₂ hkM ⟨b n, h⟩ = eig n • b n := by
  have _ : SeparableSpace (TadpoleL2 L₁ L₂) := separableSpace_tadpoleL2 L₁ L₂
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_tadpoleWeightedSymOperator hL₁ hL₂ hkM
  exact exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_of_orthonormal_nat (orthonormal_tadpoleAntisymMode hL₁ L₂))
    (isFormalAdjoint_tadpoleWeightedSymOperator hL₁ hL₂ hkM) hR hcomp

/-- When `0 < kMinus`, `0 < L₁`, and `0 < L₂`, every real eigenvalue of `tadpoleAltOperator` is
strictly positive. -/
theorem eigenvalue_pos_of_tadpoleAltOperator_pos_kMinus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus lam : ℝ} (hkM : 0 < kMinus) {ψ : (tadpoleAltOperator hL₁ hL₂ kMinus).domain}
    (hψ_ne : (ψ : TadpoleL2 L₁ L₂) ≠ 0)
    (heig : tadpoleAltOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) : 0 < lam := by
  have hpos_w : 0 < tadpoleWeightedInner L₁ L₂ kMinus (ψ : TadpoleL2 L₁ L₂) (ψ : TadpoleL2 L₁ L₂) :=
    (forall_tadpoleWeightedInner_pos_iff hL₁ hL₂ kMinus).mpr hkM (ψ : TadpoleL2 L₁ L₂) hψ_ne
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleAltOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let u : TadpoleH10 hL₁ hL₂ :=
    ⟨tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift ψ'), tadpoleOperatorLift_mem_tadpoleH10 ψ'⟩
  have hu_l2 : tadpoleH1HatToL2 L₁ L₂ u.1 = (ψ : TadpoleL2 L₁ L₂) := by
    change tadpoleH1HatToL2 L₁ L₂ (tadpoleH2HatToH1Hat L₁ L₂ (tadpoleOperatorLift ψ')) =
      (ψ : TadpoleL2 L₁ L₂)
    rw [tadpoleH1HatToL2_tadpoleH2HatToH1Hat, tadpoleH2HatToL2_tadpoleOperatorLift]
  have hibp : tadpoleWeightedInner L₁ L₂ kMinus (tadpoleAltOperator hL₁ hL₂ kMinus ψ)
        (ψ : TadpoleL2 L₁ L₂) = tadpoleFormConst hL₁ hL₂ 1 kMinus u u := by
    conv_lhs => rhs; rw [← hu_l2]
    exact tadpoleWeightedInner_tadpoleAltOperator_eq_tadpoleFormConst hL₁ hL₂ kMinus ψ u
  have hEq : lam * tadpoleWeightedInner L₁ L₂ kMinus (ψ : TadpoleL2 L₁ L₂) (ψ : TadpoleL2 L₁ L₂) =
      tadpoleFormConst hL₁ hL₂ 1 kMinus u u := by
    rw [← hibp, heig, tadpoleWeightedInner_smul_left]
  have ha_pos : 0 < tadpoleFormConst hL₁ hL₂ 1 kMinus u u := by
    rw [tadpoleFormConst_apply, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    refine lt_of_le_of_ne (by positivity) (fun heq0 ↦ ?_)
    have heq0' := heq0.symm
    have hd1 : edgeDerivL2 L₁ u.1.fst = 0 := norm_le_zero_iff.mp (by
      have h1 : ‖edgeDerivL2 L₁ u.1.fst‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖edgeDerivL2 L₁ u.1.fst‖, sq_nonneg ‖edgeDerivL2 L₂ u.1.snd‖]
      nlinarith [norm_nonneg (edgeDerivL2 L₁ u.1.fst)])
    have hd2 : edgeDerivL2 L₂ u.1.snd = 0 := norm_le_zero_iff.mp (by
      have h2 : kMinus * ‖edgeDerivL2 L₂ u.1.snd‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖edgeDerivL2 L₁ u.1.fst‖, sq_nonneg ‖edgeDerivL2 L₂ u.1.snd‖]
      have h2' : ‖edgeDerivL2 L₂ u.1.snd‖ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left hkM.ne'
      nlinarith [norm_nonneg (edgeDerivL2 L₂ u.1.snd)])
    obtain ⟨h20, _, h12⟩ := mem_tadpoleH10Submodule_iff.mp u.2
    have hv2 : edgeValueL2 L₂ u.1.snd = 0 := norm_le_zero_iff.mp (by
      have hp := norm_edgeValueL2_le_of_edgeTrace0_eq_zero hL₂ h20
      rw [hd2, norm_zero, mul_zero] at hp; exact hp)
    have hu2 : u.1.snd = 0 := ext_edgeValueL2 (hv2.trans (map_zero _).symm)
    have hv1 : edgeValueL2 L₁ u.1.fst = 0 := norm_le_zero_iff.mp (by
      have hp := norm_edgeValueL2_le_of_edgeTraceL_eq_zero hL₁ (by simpa [hu2] using h12)
      rw [hd1, norm_zero, mul_zero] at hp; exact hp)
    exact hψ_ne (by
      rw [← hu_l2]
      exact tadpoleL2_ext (by simp [tadpoleH1HatToL2_fst, hv1])
        (by simp [tadpoleH1HatToL2_snd, hv2]))
  rw [← hEq] at ha_pos; exact (mul_pos_iff_of_pos_right hpos_w).mp ha_pos

/-- **Sharp positive repair of Proposition `\ref{prop-Riesz_1bis}` (`L1490--1492`)**: for every
`0 < L₁`, `0 < L₂`, and `0 < kMinus`, `tadpoleAltOperator` admits an `ℕ`-indexed Riesz basis
`ψ : ℕ → TadpoleL2 L₁ L₂` of eigenfunctions with strictly positive eigenvalues `eig n > 0`. -/
theorem prop_riesz_1bis_tadpoleAltOperator_of_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (ψ : ℕ → TadpoleL2 L₁ L₂) (eig : ℕ → ℝ) (A B : ℝ),
      0 < A ∧ A ≤ B ∧
      InnerProductSpace.IsRieszBasis ℝ ψ A B ∧
      (∀ n : ℕ, ∃ h : ψ n ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain,
        ψ n ≠ 0 ∧ 0 < eig n ∧
          tadpoleAltOperator hL₁ hL₂ kMinus ⟨ψ n, h⟩ = eig n • ψ n) := by
  have _ : Nontrivial (TadpoleL2 L₁ L₂) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact not_finiteDimensional_of_orthonormal_nat (orthonormal_tadpoleAntisymMode hL₁ L₂)
      inferInstance
  obtain ⟨b, eig, hb⟩ := exists_hilbertBasis_eigenvectors_tadpoleWeightedSymOperator hL₁ hL₂ hkM
  let W := tadpoleWeightEquiv L₁ L₂ hkM
  let ψ : ℕ → TadpoleL2 L₁ L₂ := fun n ↦ W.symm (b n)
  let A : ℝ := ‖(W : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂)‖⁻¹ ^ 2
  let B : ℝ := ‖(W.symm : TadpoleL2 L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂)‖ ^ 2
  have hrb : InnerProductSpace.IsRieszBasis ℝ ψ A B :=
    isRieszBasis_of_continuousLinearEquiv b W.symm
  have hAB := (InnerProductSpace.isRieszSequence_iff_finset.mp
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1)
  have hAB_le : A ≤ B := by
    have h0 := hAB.2.2 {0} (fun _ ↦ 1)
    simp only [Finset.sum_singleton, one_smul, norm_one, one_pow] at h0; linarith
  refine ⟨ψ, eig, A, B, hAB.1, hAB_le, hrb, fun n ↦ ?_⟩
  obtain ⟨hb_dom, hb_eig⟩ := hb n
  have hψ_dom : ψ n ∈ (tadpoleAltOperator hL₁ hL₂ kMinus).domain :=
    (mem_tadpoleWeightedSymOperator_domain_iff hkM).mp hb_dom
  have hψ_ne : ψ n ≠ 0 := fun h0 ↦ by
    have hb0 : b n = 0 := by simpa [ψ] using congrArg W h0
    have hnorm := b.orthonormal.1 n
    rw [hb0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hψ_eig : tadpoleAltOperator hL₁ hL₂ kMinus ⟨ψ n, hψ_dom⟩ = eig n • ψ n :=
    (tadpoleWeightedSymOperator_eigenvector_iff hkM ⟨b n, hb_dom⟩ (eig n)).mp hb_eig
  exact ⟨hψ_dom, hψ_ne,
    eigenvalue_pos_of_tadpoleAltOperator_pos_kMinus hL₁ hL₂ hkM hψ_ne hψ_eig, hψ_eig⟩

end Papers.arxiv_2407_06661

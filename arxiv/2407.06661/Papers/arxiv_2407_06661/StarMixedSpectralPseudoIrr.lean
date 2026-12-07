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
public import Papers.arxiv_2407_06661.StarSpectralPseudoIrr
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Non-Equilateral Pseudo-Eigenfunction Spectral Theory on Mixed Star Networks

This module formalizes Section 6.4 (`ammari_bonnetier_duca.tex:1348-1369`) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) for `starMixedAltOperator` (`Ã_mix : ψ ↦ -ψ''`
on `D(Ã_mix) = D(A_mix)`) under standard Lean axioms:
1. Irrational-ratio eigenvalue simplicity (`starMixedAltIrr_pos_eigenvalue_simple`,
   `starMixedAltIrr_eigenvalue_simple`), exact `L1350` cot/tan dispersion
   (`starMixedAltIrrPosDispersion`, `_def`, `_iff_cot_tan`), and repaired pseudo-eigenfunctions
   (`starMixedAltIrrPosH2`, `_apply`, `_eigenpair`, `starMixedAltIrr_pos_eigenpair`,
   `exists_eigenvector_starMixedAltOperator_pos_iff`).
2. `0`-`sorry` refutations of Section 6.4 errata for `kMinus < 0`: literal `L1356-1367` formula
   (`paperSection64LiteralH2`, `counterexample_section64_literal_formula_L1356`) and genuine
   `(1, 0, 0, 1)` mixed-boundary non-resonant Krein-null witness (`mixedKreinLengths`,
   `mixedKreinFreq`, `mixedKreinKMinus`, `mixedKreinNonresonant`,
   `exists_kreinNull_eigenvector_starMixedAltOperator`,
   `not_dense_span_eigenvectors_starMixedAltOperator_krein_mixed`,
   `not_isRieszBasis_eigenvectors_starMixedAltOperator_krein_mixed`).
3. Sharp positive-conductivity (`0 < kMinus`, `1 ≤ NdPos + NdNeg`) Riesz-basis repair
   (`starMixedWeightEquiv`, `starMixedWeightedSymOperator`,
   `isSelfAdjoint_and_hasCompactResolvent_starMixedWeightedSymOperator`,
   `exists_hilbertBasis_eigenvectors_starMixedWeightedSymOperator`,
   `eigenvalue_pos_of_starMixedAltOperator_pos_kMinus`,
   `exists_rieszBasis_starMixedAltOperator_of_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Section 6.4 dispersion, repaired pseudo-modes, and simplicity (`kMinus ≠ 0`) -/

/-- Exact Section 6.4 (`ammari_bonnetier_duca.tex:1350`) positive-branch dispersion equation
for `starMixedAltOperator` at frequency `ω = √λ > 0`:
`∑_{G₁} cot(ω L_j) - ∑_{G₂} tan(ω L_j) + k⁻ ∑_{G₃} cot(ω L_j) - k⁻ ∑_{G₄} tan(ω L_j) = 0`. -/
def starMixedAltIrrPosDispersion {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus ω : ℝ) : Prop :=
  (∑ j with isStarMixedPosDir NdPos j, Real.cos (ω * L j) / Real.sin (ω * L j)) -
    (∑ j with isStarMixedPosNeu NdPos NnPos j, Real.sin (ω * L j) / Real.cos (ω * L j)) +
    kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j,
      Real.cos (ω * L j) / Real.sin (ω * L j)) -
    kMinus * (∑ j with isStarMixedNegNeu NdPos NnPos NdNeg j,
      Real.sin (ω * L j) / Real.cos (ω * L j)) = 0

theorem starMixedAltIrrPosDispersion_def {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus ω : ℝ) :
    starMixedAltIrrPosDispersion L NdPos NnPos NdNeg kMinus ω ↔
      (∑ j with isStarMixedPosDir NdPos j, Real.cos (ω * L j) / Real.sin (ω * L j)) -
        (∑ j with isStarMixedPosNeu NdPos NnPos j, Real.sin (ω * L j) / Real.cos (ω * L j)) +
        kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j,
          Real.cos (ω * L j) / Real.sin (ω * L j)) -
        kMinus * (∑ j with isStarMixedNegNeu NdPos NnPos NdNeg j,
          Real.sin (ω * L j) / Real.cos (ω * L j)) = 0 := Iff.rfl

theorem starMixedAltIrrPosDispersion_iff_cot_tan {N : ℕ} (L : Fin N → ℝ)
    (NdPos NnPos NdNeg : ℕ) (kMinus ω : ℝ) :
    starMixedAltIrrPosDispersion L NdPos NnPos NdNeg kMinus ω ↔
      (∑ j with isStarMixedPosDir NdPos j, Real.cot (ω * L j)) -
        (∑ j with isStarMixedPosNeu NdPos NnPos j, Real.tan (ω * L j)) +
        kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j, Real.cot (ω * L j)) -
        kMinus * (∑ j with isStarMixedNegNeu NdPos NnPos NdNeg j, Real.tan (ω * L j)) = 0 := by
  simp only [starMixedAltIrrPosDispersion_def, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]

/-- Repaired Section 6.4 (`ammari_bonnetier_duca.tex:1353-1368`) positive-branch `H²` profile
normalized to central trace `U_j(L_j) = 1`: `sin(ω x) / sin(ω L_j)` on Dirichlet edges and
`cos(ω x) / cos(ω L_j)` on Neumann edges. -/
def starMixedAltIrrPosH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (ω : ℝ) : StarH2Hat L := fun j ↦
  if isStarMixedDirEdge NdPos NnPos NdNeg j then
    (Real.sin (ω * L j))⁻¹ • w22Sin (hL j) ω
  else (Real.cos (ω * L j))⁻¹ • w22CosSub (hL j) ω 0

@[simp]
theorem starMixedAltIrrPosH2_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (ω : ℝ) (j : Fin N) :
    starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω j =
      if isStarMixedDirEdge NdPos NnPos NdNeg j then
        (Real.sin (ω * L j))⁻¹ • w22Sin (hL j) ω
      else (Real.cos (ω * L j))⁻¹ • w22CosSub (hL j) ω 0 := (rfl)

theorem starMixedH2HatToL2_starMixedAltIrrPosH2_apply {N : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (NdPos NnPos NdNeg : ℕ) (ω : ℝ) (j : Fin N) :
    starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j =
      if isStarMixedDirEdge NdPos NnPos NdNeg j then
        (Real.sin (ω * L j))⁻¹ • edgeValueL2 (L j) (w1pSin (hL j) ω)
      else (Real.cos (ω * L j))⁻¹ • edgeValueL2 (L j) (w1pCosSub (hL j) ω 0) := by
  rw [starMixedH2HatToL2_apply, starMixedAltIrrPosH2_apply]
  split_ifs
  · rw [map_smul, map_smul, edgeH2ToH1_w22Sin]
  · rw [map_smul, map_smul, edgeH2ToH1_w22CosSub]

private lemma sum_split_four_alt {N : ℕ} (a b c : ℕ) (f : Fin N → ℝ) :
    ∑ j : Fin N, f j =
      (∑ j with isStarMixedPosDir a j, f j) + (∑ j with isStarMixedPosNeu a b j, f j) +
        (∑ j with isStarMixedNegDir a b c j, f j) +
        (∑ j with isStarMixedNegNeu a b c j, f j) := by
  rw [Finset.sum_congr rfl fun j _ ↦ show f j =
      (if isStarMixedPosDir a j then f j else 0) + (if isStarMixedPosNeu a b j then f j else 0) +
        (if isStarMixedNegDir a b c j then f j else 0) +
        (if isStarMixedNegNeu a b c j then f j else 0) by
    simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
      isStarMixedNegNeu_iff]
    rcases lt_or_ge j.val a with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]; ring
    · rcases lt_or_ge j.val (a + b) with h2 | h2
      · rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩, ite_eq_right (by omega),
          ite_eq_right (by omega)]; ring
      · rcases lt_or_ge j.val (a + b + c) with h3 | h3
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h2, h3⟩,
            ite_eq_right (by omega)]; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left h3]; ring]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter]

private lemma kirchhoff_smul_altPosH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (kMinus ω c : ℝ) :
    ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j) =
      (c * ω) *
        ((∑ j with isStarMixedPosDir NdPos j, Real.cos (ω * L j) / Real.sin (ω * L j)) -
          (∑ j with isStarMixedPosNeu NdPos NnPos j, Real.sin (ω * L j) / Real.cos (ω * L j)) +
          kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j,
            Real.cos (ω * L j) / Real.sin (ω * L j)) -
          kMinus * (∑ j with isStarMixedNegNeu NdPos NnPos NdNeg j,
            Real.sin (ω * L j) / Real.cos (ω * L j))) := by
  rw [sum_split_four_alt NdPos NnPos NdNeg]
  have hd : ∀ (P : Fin N → Prop) [DecidablePred P] (a : ℝ) (g : Fin N → ℝ),
      (∀ j, P j → starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL (hL j)
        ((c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j) = a * g j) →
      (∑ j with P j, starMixedConductivity NdPos NnPos kMinus j * edgeH2DerivTraceL (hL j)
        ((c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j)) = a * ∑ j with P j, g j :=
    fun P _ a g h ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_filter.mp hj).2
  have hDir1 : ∀ j, isStarMixedDirEdge NdPos NnPos NdNeg j → edgeH2DerivTraceL (hL j)
      ((c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j) =
      (c * ω) * (Real.cos (ω * L j) / Real.sin (ω * L j)) := fun j hj ↦ by
    rw [Pi.smul_apply, starMixedAltIrrPosH2_apply, ite_eq_left hj, map_smul, map_smul,
      edgeH2DerivTraceL_w22Sin, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring
  have hNeu1 : ∀ j, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → edgeH2DerivTraceL (hL j)
      ((c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j) =
      -(c * ω) * (Real.sin (ω * L j) / Real.cos (ω * L j)) := fun j hj ↦ by
    rw [Pi.smul_apply, starMixedAltIrrPosH2_apply, ite_eq_right hj, map_smul, map_smul,
      edgeH2DerivTraceL_w22CosSub, sub_zero, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring
  rw [hd (isStarMixedPosDir NdPos) (c * ω) (fun j ↦ Real.cos (ω * L j) / Real.sin (ω * L j))
      fun j h ↦ by
        rw [starMixedConductivity_apply, ite_eq_left ((isStarMixedPosDir_iff _ _).mp h |>.trans_le
          (Nat.le_add_right _ _)), one_mul,
          hDir1 j (isStarMixedDirEdge_iff.mpr (.inl ((isStarMixedPosDir_iff _ _).mp h)))],
    hd (isStarMixedPosNeu NdPos NnPos) (-(c * ω))
      (fun j ↦ Real.sin (ω * L j) / Real.cos (ω * L j)) fun j h ↦ by
        have hj := (isStarMixedPosNeu_iff _ _ _).mp h
        rw [starMixedConductivity_apply, ite_eq_left hj.2, one_mul,
          hNeu1 j (by rw [isStarMixedDirEdge_iff]; omega)],
    hd (isStarMixedNegDir NdPos NnPos NdNeg) (c * ω * kMinus)
      (fun j ↦ Real.cos (ω * L j) / Real.sin (ω * L j)) fun j h ↦ by
        have hj := (isStarMixedNegDir_iff _ _ _ _).mp h
        rw [starMixedConductivity_apply, ite_eq_right (by omega),
          hDir1 j (isStarMixedDirEdge_iff.mpr (.inr hj))]; ring,
    hd (isStarMixedNegNeu NdPos NnPos NdNeg) (-(c * ω * kMinus))
      (fun j ↦ Real.sin (ω * L j) / Real.cos (ω * L j)) fun j h ↦ by
        have hj := (isStarMixedNegNeu_iff _ _ _ _).mp h
        rw [starMixedConductivity_apply, ite_eq_right (by omega),
          hNeu1 j (by rw [isStarMixedDirEdge_iff]; omega)]; ring]; ring

private lemma edgeValueL2_ne_zero_of_traceL_mixed {L : ℝ} (hL : 0 < L) {U : EdgeH2 L}
    (htr : edgeTraceL hL (edgeH2ToH1 L U) ≠ 0) : edgeValueL2 L (edgeH2ToH1 L U) ≠ 0 := fun h0 ↦
  htr (by rw [ext_edgeValueL2 (h0.trans (map_zero (edgeValueL2 L)).symm), map_zero])

private lemma starMixedAltIrrPosH2_traceL {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (ω c : ℝ)
    (hsin : ∀ j : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j → Real.sin (ω * L j) ≠ 0)
    (hcos : ∀ j : Fin N, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → Real.cos (ω * L j) ≠ 0)
    (j : Fin N) :
    edgeTraceL (hL j) (edgeH2ToH1 (L j)
      ((c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) j)) = c := by
  rw [Pi.smul_apply, starMixedAltIrrPosH2_apply]; split_ifs with hd
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
      smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (hsin j hd), mul_one]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub,
      sub_zero, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (hcos j hd), mul_one]

/-- **Section 6.4 forward pseudo-eigenmode theorem (`L1350--1368`)**: when `ω > 0`,
`sin(ω L_j) ≠ 0` on Dirichlet edges, `cos(ω L_j) ≠ 0` on Neumann edges, and
`starMixedAltIrrPosDispersion` holds, `starMixedH2HatToL2 L (starMixedAltIrrPosH2 ...)` lies in
`D(Ã_mix)`, is nonzero, and satisfies `Ã_mix ψ = ω ^ 2 • ψ`. -/
theorem starMixedAltIrrPosH2_eigenpair {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (NdPos NnPos NdNeg : ℕ) (kMinus ω : ℝ) (hω : 0 < ω)
    (hsin : ∀ j : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j → Real.sin (ω * L j) ≠ 0)
    (hcos : ∀ j : Fin N, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → Real.cos (ω * L j) ≠ 0)
    (hdisp : starMixedAltIrrPosDispersion L NdPos NnPos NdNeg kMinus ω) :
    ∃ hmem : starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) ∈
        (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
          (starMixedConductivity NdPos NnPos kMinus)).domain,
      starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) ≠ 0 ∧
      starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)
        ⟨starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω), hmem⟩ =
        (ω ^ 2) • starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) := by
  let _ := hω; let U := starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω
  have htr : ∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 1 := fun j ↦ by
    simpa [U] using starMixedAltIrrPosH2_traceL hL NdPos NnPos NdNeg ω 1 hsin hcos j
  have hH1 : starMixedH2HatToH1Hat L U ∈
      starH1MixedSubmodule L hL (isStarMixedDirEdge NdPos NnPos NdNeg) :=
    mem_starH1MixedSubmodule_iff.mpr
      ⟨fun i j ↦ by simp only [starMixedH2HatToH1Hat_apply]; exact (htr i).trans (htr j).symm,
       fun j hj ↦ by
        rw [starMixedH2HatToH1Hat_apply]; dsimp [U]
        rw [starMixedAltIrrPosH2_apply, ite_eq_left hj, map_smul, map_smul, edgeH2ToH1_w22Sin,
          edgeTrace0_w1pSin, smul_zero]⟩
  have hNeu : ∀ j : Fin N, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j →
      edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j hj ↦ by
    dsimp [U]
    rw [starMixedAltIrrPosH2_apply, ite_eq_right hj, map_smul, edgeH2DerivTrace0_w22CosSub]
    simp [mul_zero, Real.sin_zero]
  have hKirch : ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
      edgeH2DerivTraceL (hL j) (U j) = 0 := by
    rw [← one_smul ℝ U, kirchhoff_smul_altPosH2,
      (starMixedAltIrrPosDispersion_def L NdPos NnPos NdNeg kMinus ω).mp hdisp, mul_zero]
  have hmem : starMixedH2HatToL2 L U ∈
      (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain :=
    (starMixedAltOperator_domain L hL _ _).symm ▸
      starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule hH1 hNeu hKirch
  refine ⟨hmem, fun h0 ↦ ?_, PiLp.ext fun j ↦ ?_⟩
  · have hj := congrArg (fun x : StarL2 L ↦ x ⟨0, hN⟩) h0
    rw [starMixedH2HatToL2_apply, PiLp.zero_apply] at hj
    exact edgeValueL2_ne_zero_of_traceL_mixed (hL ⟨0, hN⟩) (by rw [htr]; exact one_ne_zero) hj
  · rw [starMixedAltOperator_apply_of_lift, PiLp.smul_apply, starMixedH2HatToL2_apply,
      starMixedAltIrrPosH2_apply]
    split_ifs
    · rw [map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul, edgeH2ToH1_w22Sin,
        neg_smul, smul_neg, neg_neg, smul_comm]
    · rw [map_smul, edgeSecondDerivL2_w22CosSub, map_smul, map_smul, edgeH2ToH1_w22CosSub,
        neg_smul, smul_neg, neg_neg, smul_comm]

private lemma eq_zero_of_mul_sin_cos_alt_kirchhoff {N : ℕ} (S₁ S₂ : Finset (Fin N))
    (hdisj : Disjoint S₁ S₂) {L a b : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    (hsin : ∀ j ∈ S₁, a j * Real.sin (ω * L j) = 0)
    (hcos : ∀ j ∈ S₂, b j * Real.cos (ω * L j) = 0)
    (hsum : (∑ j ∈ S₁, a j * (ω * Real.cos (ω * L j))) -
      (∑ j ∈ S₂, b j * (ω * Real.sin (ω * L j))) = 0) :
    (∀ j ∈ S₁, a j = 0) ∧ (∀ j ∈ S₂, b j = 0) := by
  by_cases hex1 : ∃ j₁ ∈ S₁, Real.sin (ω * L j₁) = 0
  · obtain ⟨j₁, hj₁S, hj₁s⟩ := hex1
    have hcos_nz : Real.cos (ω * L j₁) ≠ 0 := fun hc ↦ by
      have hs := Real.sin_sq_add_cos_sq (ω * L j₁); rw [hj₁s, hc] at hs; norm_num at hs
    have ha_o : ∀ j ∈ S₁, j ≠ j₁ → a j = 0 := fun j hj hjne ↦
      (mul_eq_zero.mp (hsin j hj)).resolve_right fun h ↦
        not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hirr hjne.symm) hω ⟨hj₁s, h⟩
    have hb : ∀ j ∈ S₂, b j = 0 := fun j hj ↦ (mul_eq_zero.mp (hcos j hj)).resolve_right fun h ↦
      not_sin_eq_zero_and_cos_eq_zero_of_div_notMem_rat
        (hirr (i := j₁) (j := j) fun (e : j₁ = j) ↦ Finset.disjoint_left.mp hdisj hj₁S (e ▸ hj))
        hω ⟨hj₁s, h⟩
    have hS2 : ∑ j ∈ S₂, b j * (ω * Real.sin (ω * L j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb j hj, zero_mul]
    rw [hS2, sub_zero, Finset.sum_eq_single j₁ (fun j hj hn ↦ by rw [ha_o j hj hn, zero_mul])
      (fun h ↦ absurd hj₁S h)] at hsum
    have ha₁ := (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero hω hcos_nz)
    exact ⟨fun j hj ↦ if h : j = j₁ then h ▸ ha₁ else ha_o j hj h, hb⟩
  · push Not at hex1
    have ha : ∀ j ∈ S₁, a j = 0 := fun j hj ↦ (mul_eq_zero.mp (hsin j hj)).resolve_right (hex1 j hj)
    have hS1 : ∑ j ∈ S₁, a j * (ω * Real.cos (ω * L j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [ha j hj, zero_mul]
    rw [hS1, zero_sub, neg_eq_zero] at hsum
    by_cases hex2 : ∃ j₂ ∈ S₂, Real.cos (ω * L j₂) = 0
    · obtain ⟨j₂, hj₂S, hj₂c⟩ := hex2
      have hsin_nz : Real.sin (ω * L j₂) ≠ 0 := fun hs ↦ by
        have h := Real.sin_sq_add_cos_sq (ω * L j₂); rw [hs, hj₂c] at h; norm_num at h
      have hb_o : ∀ j ∈ S₂, j ≠ j₂ → b j = 0 := fun j hj hjne ↦
        (mul_eq_zero.mp (hcos j hj)).resolve_right fun h ↦
          not_cos_eq_zero_and_cos_eq_zero_of_div_notMem_rat (hirr hjne.symm) hω ⟨hj₂c, h⟩
      rw [Finset.sum_eq_single j₂ (fun j hj hn ↦ by rw [hb_o j hj hn, zero_mul])
        (fun h ↦ absurd hj₂S h)] at hsum
      have hb₂ := (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero hω hsin_nz)
      exact ⟨ha, fun j hj ↦ if h : j = j₂ then h ▸ hb₂ else hb_o j hj h⟩
    · push Not at hex2
      exact ⟨ha, fun j hj ↦ (mul_eq_zero.mp (hcos j hj)).resolve_right (hex2 j hj)⟩

private lemma exists_starMixedAltOperatorLift_data {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} {lam : ℝ}
    (ψ : (starMixedAltOperator L hL isDir k).domain)
    (heig : starMixedAltOperator L hL isDir k ψ = lam • (ψ : StarL2 L)) (j₀ : Fin N) :
    ∃ (U : StarH2Hat L) (c : ℝ), starMixedH2HatToL2 L U = ψ.1 ∧
      (∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = c) ∧
      (∀ j : Fin N, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0) ∧
      (∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0) ∧
      (∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0) ∧
      (∀ j : Fin N, -(edgeSecondDerivL2 (L j) (U j)) =
        lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) := by
  let ψ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨ψ.1, le_of_eq (starMixedAltOperator_domain L hL isDir k) ψ.2⟩
  obtain ⟨hcont, hdir0⟩ :=
    mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')
  simp only [starMixedH2HatToH1Hat_apply] at hcont hdir0
  have hdom : ψ = ⟨starMixedH2HatToL2 L (starMixedOperatorLift ψ'), by
      rw [starMixedAltOperator_domain, starMixedH2HatToL2_starMixedOperatorLift]; exact ψ'.2⟩ :=
    Subtype.ext (starMixedH2HatToL2_starMixedOperatorLift ψ').symm
  refine ⟨starMixedOperatorLift ψ',
    edgeTraceL (hL j₀) (edgeH2ToH1 (L j₀) (starMixedOperatorLift ψ' j₀)),
    starMixedH2HatToL2_starMixedOperatorLift ψ', fun j ↦ hcont j j₀, hdir0,
    fun j hj ↦ starMixedOperatorLift_neumann0 ψ' hj, starMixedOperatorLift_kirchhoff ψ',
    fun j ↦ ?_⟩
  have h1 := congrArg (fun x : StarL2 L ↦ x j) heig
  rwa [hdom, starMixedAltOperator_apply_of_lift, PiLp.smul_apply, starMixedH2HatToL2_apply] at h1

/-- **Section 6.4 positive-eigenpair classification (`L1349--1368`)**: under pairwise irrational
length ratios (`L i / L j ∉ ℚ` for `i ≠ j`) and `kMinus ≠ 0`, every nonzero positive-eigenvalue
eigenvector `ψ ∈ D(Ã_mix)` (`lam > 0`, `ω = √lam`) satisfies `sin(ω L_j) ≠ 0` on Dirichlet
edges, `cos(ω L_j) ≠ 0` on Neumann edges, `starMixedAltIrrPosDispersion`, is a nonzero scalar
multiple of `starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω)`, and has
every edge component nonzero. -/
theorem starMixedAltIrr_pos_eigenpair {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (ψ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain)
    (hψ : (ψ : StarL2 L) ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (heig : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) :
    let ω := Real.sqrt lam
    (∀ j : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j → Real.sin (ω * L j) ≠ 0) ∧
      (∀ j : Fin N, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → Real.cos (ω * L j) ≠ 0) ∧
      starMixedAltIrrPosDispersion L NdPos NnPos NdNeg kMinus ω ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) =
        c • starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  intro ω; have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ hψ (PiLp.ext fun j ↦ (h0 ▸ j).elim0)
  obtain ⟨U, c, hU_L2, hc_eq, hdir0, hneu0, hKirch, hode⟩ :=
    exists_starMixedAltOperatorLift_data ψ heig ⟨0, hN_pos⟩
  have hode' : ∀ j : Fin N, edgeSecondDerivL2 (L j) (U j) =
      -(ω ^ 2) • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := fun j ↦ by
    have h := hode j; rw [← Real.sq_sqrt hlam.le, neg_eq_iff_eq_neg, ← neg_smul] at h; exact h
  let a : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / ω
  let b : Fin N → ℝ := fun j ↦ edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j))
  have hU_dir : ∀ j, isStarMixedDirEdge NdPos NnPos NdNeg j → U j = a j • w22Sin (hL j) ω :=
    fun j hj ↦ eq_smul_w22Sin_of_edgeTrace0_eq_zero (hL j) hω.ne' (hode' j) (hdir0 j hj)
  have hU_neu : ∀ j, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j →
      U j = b j • w22CosSub (hL j) ω 0 := fun j hj ↦
    eq_smul_w22CosSub_zero_of_edgeH2DerivTrace0_eq_zero (hL j) hω.ne' (hode' j) (hneu0 j hj)
  have hc_dir : ∀ j, isStarMixedDirEdge NdPos NnPos NdNeg j → a j * Real.sin (ω * L j) = c :=
    fun j hj ↦ by
      have h := hc_eq j
      rwa [hU_dir j hj, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, smul_eq_mul] at h
  have hc_neu : ∀ j, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → b j * Real.cos (ω * L j) = c :=
    fun j hj ↦ by
      have h := hc_eq j
      rwa [hU_neu j hj, map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub,
        sub_zero, smul_eq_mul] at h
  have hk_nz : ∀ j : Fin N, starMixedConductivity NdPos NnPos kMinus j ≠ 0 := fun j ↦ by
    rw [starMixedConductivity_apply]; split_ifs <;> [exact one_ne_zero; exact hkM]
  have hc_ne : c ≠ 0 := fun hcz ↦ by
    let S₁ := Finset.univ.filter (isStarMixedDirEdge NdPos NnPos NdNeg (N := N))
    let S₂ := Finset.univ.filter (fun j : Fin N ↦ ¬ isStarMixedDirEdge NdPos NnPos NdNeg j)
    let a' : Fin N → ℝ := fun j ↦ starMixedConductivity NdPos NnPos kMinus j * a j
    let b' : Fin N → ℝ := fun j ↦ starMixedConductivity NdPos NnPos kMinus j * b j
    have hK := hKirch
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (isStarMixedDirEdge NdPos NnPos NdNeg (N := N))] at hK
    have hs1 : (∑ j ∈ S₁, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) (U j)) = ∑ j ∈ S₁, a' j * (ω * Real.cos (ω * L j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hU_dir j (Finset.mem_filter.mp hj).2, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul]
        dsimp [a']; ring
    have hs2 : (∑ j ∈ S₂, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) (U j)) = -(∑ j ∈ S₂, b' j * (ω * Real.sin (ω * L j))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hU_neu j (Finset.mem_filter.mp hj).2, map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero,
        smul_eq_mul]; dsimp [b']; ring
    change (∑ j ∈ S₁, _) + (∑ j ∈ S₂, _) = 0 at hK
    rw [hs1, hs2, ← sub_eq_add_neg] at hK
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    obtain ⟨ha0, hb0⟩ := eq_zero_of_mul_sin_cos_alt_kirchhoff S₁ S₂ hdisj hω.ne' hirr
      (fun j hj ↦ by dsimp [a']; rw [mul_assoc, (hc_dir j (Finset.mem_filter.mp hj).2).trans hcz,
        mul_zero])
      (fun j hj ↦ by dsimp [b']; rw [mul_assoc, (hc_neu j (Finset.mem_filter.mp hj).2).trans hcz,
        mul_zero]) hK
    have hUz : U = 0 := funext fun j ↦ by
      by_cases hd : isStarMixedDirEdge NdPos NnPos NdNeg j
      · rw [hU_dir j hd, (mul_eq_zero.mp (ha0 j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hd⟩))).resolve_left (hk_nz j), zero_smul]; rfl
      · rw [hU_neu j hd, (mul_eq_zero.mp (hb0 j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hd⟩))).resolve_left (hk_nz j), zero_smul]; rfl
    exact hψ (by rw [← hU_L2, hUz]; exact PiLp.ext fun j ↦ by simp [starMixedH2HatToL2_apply])
  have hsin : ∀ j, isStarMixedDirEdge NdPos NnPos NdNeg j → Real.sin (ω * L j) ≠ 0 :=
    fun j hj h0 ↦ hc_ne (by simpa [h0] using (hc_dir j hj).symm)
  have hcos : ∀ j, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → Real.cos (ω * L j) ≠ 0 :=
    fun j hj h0 ↦ hc_ne (by simpa [h0] using (hc_neu j hj).symm)
  have hU_eq : U = c • starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω := funext fun j ↦ by
    rw [Pi.smul_apply, starMixedAltIrrPosH2_apply]; split_ifs with hd
    · rw [hU_dir j hd, ← hc_dir j hd, smul_smul, mul_inv_cancel_right₀ (hsin j hd)]
    · rw [hU_neu j hd, ← hc_neu j hd, smul_smul, mul_inv_cancel_right₀ (hcos j hd)]
  have hψ_eq : (ψ : StarL2 L) =
      c • starMixedH2HatToL2 L (starMixedAltIrrPosH2 hL NdPos NnPos NdNeg ω) :=
    hU_L2.symm.trans ((congrArg (starMixedH2HatToL2 L) hU_eq).trans (PiLp.ext fun j ↦ by
      simp only [starMixedH2HatToL2_apply, PiLp.smul_apply, Pi.smul_apply, map_smul]))
  have hdisp : starMixedAltIrrPosDispersion L NdPos NnPos NdNeg kMinus ω := by
    rw [hU_eq, kirchhoff_smul_altPosH2, mul_eq_zero] at hKirch
    exact hKirch.resolve_left (mul_ne_zero hc_ne hω.ne')
  refine ⟨hsin, hcos, hdisp, ⟨c, hc_ne, hψ_eq⟩, fun j ↦ ?_⟩
  rw [← hU_L2, starMixedH2HatToL2_apply]
  exact edgeValueL2_ne_zero_of_traceL_mixed (hL j) ((hc_eq j).symm ▸ hc_ne)

/-- **Section 6.4 positive-eigenvalue dispersion characterization (`L1350`)**: under
pairwise irrational length ratios and `kMinus ≠ 0`, `lam > 0` (`ω = √lam`) is an eigenvalue of
`starMixedAltOperator` iff `sin(ω L_j) ≠ 0` on Dirichlet edges, `cos(ω L_j) ≠ 0` on Neumann
edges, and `starMixedAltIrrPosDispersion` holds. -/
theorem exists_eigenvector_starMixedAltOperator_pos_iff {N : ℕ} (hN : 1 ≤ N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    (NdPos NnPos NdNeg : ℕ) {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam) :
    (∃ ψ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain,
      (ψ : StarL2 L) ≠ 0 ∧
        starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
          (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) ↔
      (∀ j : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j → Real.sin (Real.sqrt lam * L j) ≠ 0) ∧
      (∀ j : Fin N, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j →
        Real.cos (Real.sqrt lam * L j) ≠ 0) ∧
      starMixedAltIrrPosDispersion L NdPos NnPos NdNeg kMinus (Real.sqrt lam) :=
  ⟨fun ⟨ψ, hψ_ne, heig⟩ ↦
    let ⟨hs, hc, hd, _⟩ := starMixedAltIrr_pos_eigenpair hL hirr hkM ψ hψ_ne hlam heig
    ⟨hs, hc, hd⟩,
   fun ⟨hsin, hcos, hdisp⟩ ↦
    let ⟨hmem, hne, heig⟩ := starMixedAltIrrPosH2_eigenpair hN hL NdPos NnPos NdNeg kMinus
      (Real.sqrt lam) (Real.sqrt_pos.mpr hlam) hsin hcos hdisp
    ⟨⟨_, hmem⟩, hne, by simpa [Real.sq_sqrt hlam.le] using heig⟩⟩

/-- **Simplicity of positive eigenvalues of `starMixedAltOperator` (`L1349`)**: under
pairwise irrational length ratios and `kMinus ≠ 0`, any two `lam > 0` eigenvectors of
`starMixedAltOperator` are linearly dependent (`ψ₂ = c • ψ₁` when `ψ₁ ≠ 0`). -/
theorem starMixedAltIrr_pos_eigenvalue_simple {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    {ψ₁ ψ₂ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain}
    (hψ₁ : (ψ₁ : StarL2 L) ≠ 0)
    (h₁ : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₁ = lam • (ψ₁ : StarL2 L))
    (h₂ : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₂ = lam • (ψ₂ : StarL2 L)) :
    ∃ c : ℝ, (ψ₂ : StarL2 L) = c • (ψ₁ : StarL2 L) := by
  by_cases hψ₂ : (ψ₂ : StarL2 L) = 0
  · exact ⟨0, by simp [hψ₂]⟩
  · obtain ⟨_, _, _, ⟨c₁, hc₁, hrep₁⟩, _⟩ :=
      starMixedAltIrr_pos_eigenpair hL hirr hkM ψ₁ hψ₁ hlam h₁
    obtain ⟨_, _, _, ⟨c₂, _, hrep₂⟩, _⟩ :=
      starMixedAltIrr_pos_eigenpair hL hirr hkM ψ₂ hψ₂ hlam h₂
    exact ⟨c₂ / c₁, by rw [hrep₁, hrep₂, smul_smul, div_mul_cancel₀ _ hc₁]⟩

private lemma eq_zero_of_ode_nonneg_of_traceL_zero {L : ℝ} (hL : 0 < L) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) {U : EdgeH2 L}
    (hode : -(edgeSecondDerivL2 L U) = (-c₀) • edgeValueL2 L (edgeH2ToH1 L U))
    (hL0 : edgeTraceL hL (edgeH2ToH1 L U) = 0)
    (h0 : edgeTrace0 hL (edgeH2ToH1 L U) = 0 ∨ edgeH2DerivTrace0 hL U = 0) : U = 0 := by
  have hibp := inner_edgeSecondDerivL2_eq hL U (edgeH2ToH1 L U)
  have hbc : edgeH2DerivTrace0 hL U * edgeTrace0 hL (edgeH2ToH1 L U) = 0 := by
    rcases h0 with h | h <;> simp [h]
  rw [hL0, mul_zero, hbc, sub_zero, zero_sub,
    show ⟪edgeSecondDerivL2 L U, edgeValueL2 L (edgeH2ToH1 L U)⟫_ℝ =
      c₀ * ‖edgeValueL2 L (edgeH2ToH1 L U)‖ ^ 2 by
      rw [neg_eq_iff_eq_neg.mp hode, neg_smul, neg_neg, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq], real_inner_self_eq_norm_sq] at hibp
  have hderiv0 : edgeDerivL2 L (edgeH2ToH1 L U) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg ‖edgeDerivL2 L (edgeH2ToH1 L U)‖,
      mul_nonneg hc₀ (sq_nonneg ‖edgeValueL2 L (edgeH2ToH1 L U)‖)]))
  have hle := norm_edgeValueL2_le_of_edgeTraceL_eq_zero hL hL0
  rw [hderiv0, norm_zero, mul_zero] at hle
  exact edgeH2ToH1_injective L (ext_edgeValueL2
    ((norm_le_zero_iff.mp hle).trans (map_zero (edgeValueL2 L)).symm) |>.trans
      (map_zero (edgeH2ToH1 L)).symm)

private lemma starMixedAlt_le_zero_simple {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) {kMinus lam : ℝ} (hlam : lam ≤ 0)
    {ψ₁ ψ₂ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain}
    (hψ₁ : (ψ₁ : StarL2 L) ≠ 0)
    (h₁ : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₁ = lam • (ψ₁ : StarL2 L))
    (h₂ : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₂ = lam • (ψ₂ : StarL2 L)) :
    ∃ c : ℝ, (ψ₂ : StarL2 L) = c • (ψ₁ : StarL2 L) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ hψ₁ (PiLp.ext fun j ↦ (h0 ▸ j).elim0)
  obtain ⟨U₁, c₁, hL₁, hc₁, hd₁, hn₁, _, ho₁⟩ :=
    exists_starMixedAltOperatorLift_data ψ₁ h₁ ⟨0, hN_pos⟩
  obtain ⟨U₂, c₂, hL₂, hc₂, hd₂, hn₂, _, ho₂⟩ :=
    exists_starMixedAltOperatorLift_data ψ₂ h₂ ⟨0, hN_pos⟩
  have hc₁_ne : c₁ ≠ 0 := fun hc0 ↦ hψ₁ <| hL₁.symm.trans <| PiLp.ext fun j ↦ by
    have hj : U₁ j = 0 := eq_zero_of_ode_nonneg_of_traceL_zero (hL j) (neg_nonneg.mpr hlam)
      (by simpa using ho₁ j) (hc₁ j |>.trans hc0)
      (by by_cases hd : isStarMixedDirEdge NdPos NnPos NdNeg j <;>
        [exact .inl (hd₁ j hd); exact .inr (hn₁ j hd)])
    simp [starMixedH2HatToL2_apply, hj]
  have hdiff : ∀ j : Fin N, c₁ • U₂ j - c₂ • U₁ j = 0 := fun j ↦
    eq_zero_of_ode_nonneg_of_traceL_zero (hL j) (neg_nonneg.mpr hlam) (by
      rw [map_sub, map_smul, map_smul, neg_sub, neg_eq_iff_eq_neg.mp (ho₁ j),
        neg_eq_iff_eq_neg.mp (ho₂ j), map_sub, map_smul, map_smul]
      simp only [neg_neg, smul_neg, sub_neg_eq_add, smul_smul]
      rw [mul_comm c₁ lam, mul_comm c₂ lam, ← smul_smul, ← smul_smul, add_comm, ← sub_eq_add_neg,
        ← smul_sub, map_sub, map_smul, map_smul])
      (by simp [map_sub, map_smul, hc₁ j, hc₂ j]; ring)
      (by by_cases hd : isStarMixedDirEdge NdPos NnPos NdNeg j <;>
        [exact .inl (by simp [map_sub, map_smul, hd₁ j hd, hd₂ j hd]);
         exact .inr (by simp [map_sub, map_smul, hn₁ j hd, hn₂ j hd])])
  refine ⟨c₂ / c₁, ?_⟩
  rw [← hL₁, ← hL₂]; refine PiLp.ext fun j ↦ ?_
  rw [starMixedH2HatToL2_apply, PiLp.smul_apply, starMixedH2HatToL2_apply,
    show U₂ j = (c₂ / c₁) • U₁ j from by
      rw [← inv_smul_smul₀ hc₁_ne (U₂ j), sub_eq_zero.mp (hdiff j), smul_smul, div_eq_inv_mul],
    map_smul, map_smul]

/-- **Simplicity of all real eigenvalues of `starMixedAltOperator` (`L1349`)**: under
pairwise irrational length ratios and `kMinus ≠ 0`, every eigenvalue `lam : ℝ` (`lam > 0`,
`lam = 0`, or `lam < 0`) of `starMixedAltOperator` has eigenspace of dimension `≤ 1`. -/
theorem starMixedAltIrr_eigenvalue_simple {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0)
    {ψ₁ ψ₂ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain}
    (hψ₁ : (ψ₁ : StarL2 L) ≠ 0)
    (h₁ : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₁ = lam • (ψ₁ : StarL2 L))
    (h₂ : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₂ = lam • (ψ₂ : StarL2 L)) :
    ∃ c : ℝ, (ψ₂ : StarL2 L) = c • (ψ₁ : StarL2 L) := by
  by_cases hψ₂ : (ψ₂ : StarL2 L) = 0
  · exact ⟨0, by simp [hψ₂]⟩
  · rcases le_or_gt lam 0 with hle | hpos
    · exact starMixedAlt_le_zero_simple hL hle hψ₁ h₁ h₂
    · exact starMixedAltIrr_pos_eigenvalue_simple hL hirr hkM hpos hψ₁ h₁ h₂

/-! ### 2. Counterexamples to Section 6.4 errata (`kMinus < 0`) -/

/-- Literal piecewise formula in Section 6.4 (`ammari_bonnetier_duca.tex:1356-1367`). -/
def paperSection64LiteralH2 {L : Fin 8 → ℝ} (hL : ∀ j, 0 < L j) (kMinus ω : ℝ) :
    StarH2Hat L := fun j ↦
  let α := ω / Real.sqrt (-kMinus)
  if isStarMixedPosDir 2 j then w22Sin (hL j) ω
  else if isStarMixedPosNeu 2 2 j then (Real.sin ω / Real.cos ω) • w22CosSub (hL j) ω 0
  else if isStarMixedNegDir 2 2 2 j then
    (Real.sin ω / Real.sinh α) • w22Sin (hL j) α
  else (Real.sin ω / Real.cosh α) • w22CosSub (hL j) α 0

/-- **Section 6.4 L1356--1367 counterexample**: on explicit pairwise-irrational-ratio lengths
`L : Fin 8 → ℝ` (`L j = 1 + (j + 1) √2`) and `kMinus = -2 < 0`, the literal piecewise formula at
`ω = π / 4` fails central vertex continuity (`U_0(L_0) ≠ U_1(L_1)`), fails membership in
`D(Ã_mix)`, and fails `-U_j'' = ω^2 U_j` on edges `4 ≤ j < 8`. -/
theorem counterexample_section64_literal_formula_L1356 :
    let L : Fin 8 → ℝ := fun j ↦ 1 + ((j.val + 1 : ℕ) : ℝ) * Real.sqrt 2
    ∃ (hL : ∀ j : Fin 8, 0 < L j),
      (∀ ⦃i j : Fin 8⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ)) ∧
      edgeTraceL (hL 0) (edgeH2ToH1 (L 0) (paperSection64LiteralH2 hL (-2) (Real.pi / 4) 0)) ≠
        edgeTraceL (hL 1) (edgeH2ToH1 (L 1) (paperSection64LiteralH2 hL (-2) (Real.pi / 4) 1)) ∧
      starMixedH2HatToL2 L (paperSection64LiteralH2 hL (-2) (Real.pi / 4)) ∉
        (starMixedAltOperator L hL (isStarMixedDirEdge 2 2 2)
          (starMixedConductivity 2 2 (-2))).domain ∧
      ∀ j : Fin 8, 4 ≤ j.val →
        -(edgeSecondDerivL2 (L j) (paperSection64LiteralH2 hL (-2) (Real.pi / 4) j)) ≠
          ((Real.pi / 4) ^ 2) •
            edgeValueL2 (L j) (edgeH2ToH1 (L j) (paperSection64LiteralH2 hL (-2) (Real.pi / 4) j))
              := by
  intro L
  have hL : ∀ j : Fin 8, 0 < L j := fun j ↦ by dsimp [L]; positivity
  have hirr : ∀ ⦃i j : Fin 8⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ) :=
    fun i j hij ⟨q, hq⟩ ↦ by
    have hmul : L i = (q : ℝ) * L j := (div_eq_iff (hL j).ne').mp hq.symm
    let a : ℚ := (i.val + 1 : ℕ); let b : ℚ := (j.val + 1 : ℕ)
    have hab : a ≠ b := by dsimp [a, b]; exact_mod_cast fun h ↦ hij (Fin.ext (Nat.succ.inj h))
    have hlin : ((a - q * b : ℚ) : ℝ) * Real.sqrt 2 = ((q - 1 : ℚ) : ℝ) := by
      dsimp [L, a, b] at hmul ⊢; push_cast at hmul ⊢; linarith
    by_cases hden : a - q * b = 0
    · rw [hden, Rat.cast_zero, zero_mul] at hlin
      have hq1 : q = 1 := sub_eq_zero.mp (Rat.cast_injective (hlin.symm.trans Rat.cast_zero.symm))
      rw [hq1, one_mul, sub_eq_zero] at hden; exact hab hden
    · exact irrational_sqrt_two ⟨(q - 1) / (a - q * b), by
        rw [Rat.cast_div, ← hlin, mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr hden)]⟩
  let U := paperSection64LiteralH2 hL (-2) (Real.pi / 4)
  have hU0 : U 0 = w22Sin (hL 0) (Real.pi / 4) := by
    dsimp [U, paperSection64LiteralH2]; rw [ite_eq_left (by rw [isStarMixedPosDir_iff]; decide)]
  have hU1 : U 1 = w22Sin (hL 1) (Real.pi / 4) := by
    dsimp [U, paperSection64LiteralH2]; rw [ite_eq_left (by rw [isStarMixedPosDir_iff]; decide)]
  have htr_ne : edgeTraceL (hL 0) (edgeH2ToH1 (L 0) (U 0)) ≠
      edgeTraceL (hL 1) (edgeH2ToH1 (L 1) (U 1)) := by
    rw [hU0, hU1, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin]
    have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpi := Real.pi_pos
    have hL0_eq : L 0 = 1 + Real.sqrt 2 := by simp [L]
    have hL1_eq : L 1 = 1 + 2 * Real.sqrt 2 := by simp [L]; norm_num
    rw [← Real.sin_pi_sub (Real.pi / 4 * L 1), ← Real.sin_pi_sub (Real.pi / 4 * L 0)]
    exact (Real.strictMonoOn_sin ⟨by rw [hL1_eq]; nlinarith, by rw [hL1_eq]; nlinarith⟩
      ⟨by rw [hL0_eq]; nlinarith, by rw [hL0_eq]; nlinarith⟩
      (by rw [hL0_eq, hL1_eq]; nlinarith)).ne'
  refine ⟨hL, hirr, htr_ne, fun hmem ↦ htr_ne ?_, fun j hj heq ↦ ?_⟩
  · let ψ' : starMixedOperatorDomainSubmodule L hL (isStarMixedDirEdge 2 2 2)
        (starMixedConductivity 2 2 (-2)) :=
      ⟨starMixedH2HatToL2 L U, le_of_eq (starMixedAltOperator_domain L hL _ _) hmem⟩
    have hcont := (mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')).1 0 1
    rwa [starMixedH2HatToH1Hat_apply, starMixedH2HatToH1Hat_apply,
      starMixedOperatorLift_eq_of_eq rfl] at hcont
  · let α := Real.pi / 4 / Real.sqrt (-(-2 : ℝ))
    have hα_pos : 0 < α := by positivity
    have hα_sq_ne : α ^ 2 ≠ (Real.pi / 4) ^ 2 := fun h ↦ by
      have h2 : α ^ 2 * 2 = (Real.pi / 4) ^ 2 := by
        dsimp [α]; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp
      rw [h] at h2; nlinarith [sq_pos_of_pos Real.pi_pos]
    have hUj : paperSection64LiteralH2 hL (-2) (Real.pi / 4) j =
        (if isStarMixedNegDir 2 2 2 j then (Real.sin (Real.pi / 4) / Real.sinh α) • w22Sin (hL j) α
        else (Real.sin (Real.pi / 4) / Real.cosh α) • w22CosSub (hL j) α 0) := by
      dsimp [paperSection64LiteralH2]
      rw [ite_eq_right (by rw [isStarMixedPosDir_iff]; omega),
        ite_eq_right (by rw [isStarMixedPosNeu_iff]; omega)]
    have hsin4 : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    by_cases hnd : isStarMixedNegDir 2 2 2 j
    · rw [hUj, ite_eq_left hnd, map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul,
        edgeH2ToH1_w22Sin, smul_smul, smul_smul, ← neg_smul] at heq
      have hsc := (smul_left_injective ℝ (edgeValueL2_w1pSin_ne_zero (hL j) hα_pos.ne')) heq
      exact hα_sq_ne (mul_left_cancel₀ (div_pos hsin4 (Real.sinh_pos_iff.mpr hα_pos)).ne'
        (by linear_combination hsc))
    · rw [hUj, ite_eq_right hnd, map_smul, edgeSecondDerivL2_w22CosSub, map_smul, map_smul,
        edgeH2ToH1_w22CosSub, smul_smul, smul_smul, ← neg_smul] at heq
      have hne0 : edgeValueL2 (L j) (w1pCosSub (hL j) α 0) ≠ 0 := fun h0 ↦ by
        have htr := congrArg (edgeTrace0 (hL j)) (ext_edgeValueL2 (h0.trans (map_zero _).symm))
        rw [edgeTrace0_w1pCosSub, mul_zero, Real.cos_zero, map_zero] at htr; exact one_ne_zero htr
      have hsc := (smul_left_injective ℝ hne0) heq
      exact hα_sq_ne (mul_left_cancel₀ (div_pos hsin4 (Real.cosh_pos α)).ne'
        (by linear_combination hsc))

/-- Exact `L²` norm squared of `edgeValueL2 L (w1pCosSub hL ω 0)` on `(0, L)` for `ω ≠ 0`. -/
theorem norm_edgeValueL2_w1pCosSub_sq {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) :
    ‖edgeValueL2 L (w1pCosSub hL ω 0)‖ ^ 2 = (2 * ω * L + Real.sin (2 * ω * L)) / (4 * ω) := by
  rw [← real_inner_self_eq_norm_sq, inner_edgeL2_eq_setIntegral]
  have hae : (fun x : ℝ ↦ (edgeValueL2 L (w1pCosSub hL ω 0) : ℝ → ℝ) x *
        (edgeValueL2 L (w1pCosSub hL ω 0) : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.cos (ω * x) ^ 2 := by
    filter_upwards [edgeValueL2_w1pCosSub_ae hL ω 0] with x hx; rw [hx, sub_zero, sq]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (2 * ω * x) / (4 * ω)
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt F (Real.cos (ω * x) ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t ↦ Real.sin (2 * ω * t) / (4 * ω)) (Real.cos (2 * ω * x) / 2) x := by
      refine (((Real.hasDerivAt_sin (2 * ω * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 * ω))).div_const (4 * ω)).congr_deriv ?_
      field_simp [hω]; ring
    refine (((hasDerivAt_id x).div_const 2).add h2).congr_deriv ?_
    have h2x := Real.cos_two_mul (ω * x); have h1 := Real.sin_sq_add_cos_sq (ω * x)
    rw [show 2 * ω * x = 2 * (ω * x) by ring]; linarith
  have hc : Continuous (fun x ↦ Real.cos (ω * x) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 L)]
  simp only [F, zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]; field_simp [hω]; ring

/-- Edge lengths `![1, √2]` for the genuine `(1, 0, 0, 1)` mixed-boundary counterexample. -/
def mixedKreinLengths : Fin 2 → ℝ := ![1, Real.sqrt 2]

@[simp] theorem mixedKreinLengths_zero : mixedKreinLengths 0 = 1 := by simp [mixedKreinLengths]
@[simp] theorem mixedKreinLengths_one : mixedKreinLengths 1 = Real.sqrt 2 := by
  simp [mixedKreinLengths]

theorem mixedKreinLengths_pos : ∀ j : Fin 2, 0 < mixedKreinLengths j := fun j ↦ by
  fin_cases j <;> simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

theorem mixedKreinLengths_irr :
    ∀ ⦃i j : Fin 2⦄, i ≠ j →
      mixedKreinLengths i / mixedKreinLengths j ∉ Set.range ((↑) : ℚ → ℝ) := by
  intro i j hij ⟨q, hq⟩; fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · dsimp [mixedKreinLengths] at hq
    exact irrational_sqrt_two ⟨q⁻¹, by rw [Rat.cast_inv, hq, one_div, inv_inv]⟩
  · dsimp [mixedKreinLengths] at hq; exact irrational_sqrt_two ⟨q, by simpa using hq⟩
  · exact absurd rfl hij

private lemma exists_mixedKreinNull_freq :
    ∃ ω₀ ∈ Ioo (Real.pi / (2 * Real.sqrt 2)) (Real.pi / 2),
      Real.sqrt 2 * Real.sin (2 * ω₀) + Real.sin (2 * Real.sqrt 2 * ω₀) = 0 ∧
        0 < Real.sin ω₀ ∧ 0 < Real.cos ω₀ ∧
        0 < Real.sin (Real.sqrt 2 * ω₀) ∧ Real.cos (Real.sqrt 2 * ω₀) < 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let a : ℝ := Real.pi / (2 * Real.sqrt 2); let b : ℝ := Real.pi / 2
  let g : ℝ → ℝ := fun ω ↦ -(Real.sqrt 2 * Real.sin (2 * ω) + Real.sin (2 * Real.sqrt 2 * ω))
  have hga : g a < 0 := by
    have ha1 : 2 * Real.sqrt 2 * a = Real.pi := by dsimp [a]; field_simp [hs2.ne']
    have ha2 : 2 * a = Real.pi / Real.sqrt 2 := by dsimp [a]; field_simp [hs2.ne']
    simp only [g, ha1, Real.sin_pi, add_zero, neg_lt_zero, ha2]
    exact mul_pos hs2 (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hs2)
      (div_lt_self Real.pi_pos (by linarith)))
  have hfb : 0 < g b := by
    have hb1 : 2 * b = Real.pi := by dsimp [b]; ring
    have hb2 : 2 * Real.sqrt 2 * b = (Real.sqrt 2 * Real.pi - Real.pi) + Real.pi := by
      dsimp [b]; ring
    simp only [g, hb1, hb2, Real.sin_pi, mul_zero, zero_add, Real.sin_add_pi, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs2_gt])
      (by nlinarith [Real.pi_pos, hs2_lt])
  have hcont : ContinuousOn g (Icc a b) :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg.continuousOn
  obtain ⟨ω₀, hω₀, hω₀_eq⟩ := intermediate_value_Ioo
    (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) hcont ⟨hga, hfb⟩
  have hω₀_pos : 0 < ω₀ := lt_trans (div_pos Real.pi_pos (by positivity)) hω₀.1
  have hω₀_lt : ω₀ < Real.pi / 2 := hω₀.2
  have h2ω₀_gt : Real.pi / 2 < Real.sqrt 2 * ω₀ := by
    have h1 := mul_lt_mul_of_pos_left hω₀.1 hs2
    rwa [show Real.sqrt 2 * a = Real.pi / 2 by dsimp [a]; field_simp [hs2.ne']] at h1
  exact ⟨ω₀, hω₀, neg_eq_zero.mp hω₀_eq,
    Real.sin_pos_of_pos_of_lt_pi hω₀_pos (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω₀_lt⟩,
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, h2ω₀_gt])
      (by nlinarith [Real.pi_pos, hs2_lt]),
    Real.cos_neg_of_pi_div_two_lt_of_lt h2ω₀_gt (by nlinarith [Real.pi_pos, hs2_lt])⟩

/-- Distinguished frequency `ω₀ ∈ (π / (2 √2), π / 2)` producing a genuine mixed-boundary
`(1, 0, 0, 1)` Krein-null eigenmode on `mixedKreinLengths = ![1, √2]`. -/
def mixedKreinFreq : ℝ := exists_mixedKreinNull_freq.choose

/-- Distinguished negative conductivity `kMinus < 0` matched to `mixedKreinFreq`. -/
def mixedKreinKMinus : ℝ :=
  (Real.cos mixedKreinFreq / Real.sin mixedKreinFreq) *
    (Real.cos (Real.sqrt 2 * mixedKreinFreq) / Real.sin (Real.sqrt 2 * mixedKreinFreq))

theorem mixedKreinFreq_mem_Ioo :
    mixedKreinFreq ∈ Ioo (Real.pi / (2 * Real.sqrt 2)) (Real.pi / 2) :=
  exists_mixedKreinNull_freq.choose_spec.1

theorem mixedKreinKMinus_neg : mixedKreinKMinus < 0 :=
  let hs := exists_mixedKreinNull_freq.choose_spec
  mul_neg_of_pos_of_neg (div_pos hs.2.2.2.1 hs.2.2.1)
    (div_neg_of_neg_of_pos hs.2.2.2.2.2 hs.2.2.2.2.1)

/-- Non-resonance of the `(1, 0, 0, 1)` mixed-boundary Krein-null witness:
`∑_{Dir} k_j / L_j = 1 / 1 = 1 ≠ 0`. -/
theorem mixedKreinNonresonant :
    (∑ j : Fin 2, if isStarMixedDirEdge 1 0 0 j then
      starMixedConductivity 1 0 mixedKreinKMinus j / mixedKreinLengths j else 0) ≠ 0 := by
  rw [Fin.sum_univ_two, ite_eq_left (by rw [isStarMixedDirEdge_iff]; decide),
    ite_eq_right (by rw [isStarMixedDirEdge_iff]; decide)]
  simp only [starMixedConductivity_apply, mixedKreinLengths_zero]; norm_num

private lemma mixedKreinNullMode_mem_and_eigen :
    ∃ hmem : starMixedH2HatToL2 mixedKreinLengths
          (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq) ∈
        (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
          (starMixedConductivity 1 0 mixedKreinKMinus)).domain,
      starMixedH2HatToL2 mixedKreinLengths
          (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq) ≠ 0 ∧
        starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
          (starMixedConductivity 1 0 mixedKreinKMinus)
          ⟨starMixedH2HatToL2 mixedKreinLengths
            (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq), hmem⟩ =
          (mixedKreinFreq ^ 2) • starMixedH2HatToL2 mixedKreinLengths
            (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq) := by
  have hs := exists_mixedKreinNull_freq.choose_spec
  have hω : 0 < mixedKreinFreq :=
    lt_trans (div_pos Real.pi_pos (by positivity)) mixedKreinFreq_mem_Ioo.1
  have hs0 : Real.sin mixedKreinFreq ≠ 0 := hs.2.2.1.ne'
  have hs1 : Real.sin (Real.sqrt 2 * mixedKreinFreq) ≠ 0 := hs.2.2.2.2.1.ne'
  have hc1 : Real.cos (Real.sqrt 2 * mixedKreinFreq) ≠ 0 := hs.2.2.2.2.2.ne
  have hsin : ∀ j : Fin 2, isStarMixedDirEdge 1 0 0 j →
      Real.sin (mixedKreinFreq * mixedKreinLengths j) ≠ 0 := fun j hj ↦ by
    fin_cases j; · simpa using hs0
    · rw [isStarMixedDirEdge_iff] at hj; dsimp at hj; omega
  have hcos : ∀ j : Fin 2, ¬ isStarMixedDirEdge 1 0 0 j →
      Real.cos (mixedKreinFreq * mixedKreinLengths j) ≠ 0 := fun j hj ↦ by
    fin_cases j; · exact absurd (by rw [isStarMixedDirEdge_iff]; decide) hj
    · dsimp [mixedKreinLengths]; rw [mul_comm]; exact hc1
  have hdisp : starMixedAltIrrPosDispersion mixedKreinLengths 1 0 0
      mixedKreinKMinus mixedKreinFreq := by
    rw [starMixedAltIrrPosDispersion_def,
      show Finset.univ.filter (isStarMixedPosDir 1 (N := 2)) = {0} by decide,
      show Finset.univ.filter (isStarMixedPosNeu 1 0 (N := 2)) = ∅ by decide,
      show Finset.univ.filter (isStarMixedNegDir 1 0 0 (N := 2)) = ∅ by decide,
      show Finset.univ.filter (isStarMixedNegNeu 1 0 0 (N := 2)) = {1} by decide]
    simp only [Finset.sum_singleton, Finset.sum_empty, mixedKreinLengths_zero,
      mixedKreinLengths_one, mul_one, sub_zero, mul_zero, add_zero, mixedKreinKMinus]
    rw [mul_comm mixedKreinFreq (Real.sqrt 2)]; field_simp [hs0, hs1, hc1]; ring
  exact starMixedAltIrrPosH2_eigenpair (by decide) mixedKreinLengths_pos 1 0 0
    mixedKreinKMinus mixedKreinFreq hω hsin hcos hdisp

/-- Explicit Krein-null eigenfunction `ψ₀ ∈ D(Ã_mix)` on the genuine `(1, 0, 0, 1)` mixed star
`mixedKreinLengths = ![1, √2]` at `kMinus = mixedKreinKMinus < 0` and eigenvalue
`mixedKreinFreq ^ 2 > 0`. -/
def mixedKreinNullMode :
    (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
      (starMixedConductivity 1 0 mixedKreinKMinus)).domain :=
  ⟨starMixedH2HatToL2 mixedKreinLengths
      (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq),
    mixedKreinNullMode_mem_and_eigen.choose⟩

theorem mixedKreinNullMode_ne_zero : (mixedKreinNullMode : StarL2 mixedKreinLengths) ≠ 0 :=
  mixedKreinNullMode_mem_and_eigen.choose_spec.1

theorem starMixedAltOperator_mixedKreinNullMode :
    starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
        (starMixedConductivity 1 0 mixedKreinKMinus) mixedKreinNullMode =
      (mixedKreinFreq ^ 2) • (mixedKreinNullMode : StarL2 mixedKreinLengths) :=
  mixedKreinNullMode_mem_and_eigen.choose_spec.2

theorem starMixedWeightedInner_mixedKreinNullMode_self :
    starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus
      (mixedKreinNullMode : StarL2 mixedKreinLengths)
      (mixedKreinNullMode : StarL2 mixedKreinLengths) = 0 := by
  have hs := exists_mixedKreinNull_freq.choose_spec
  have hω_ne : mixedKreinFreq ≠ 0 :=
    (lt_trans (div_pos Real.pi_pos (by positivity)) mixedKreinFreq_mem_Ioo.1).ne'
  have hs0 : Real.sin mixedKreinFreq ≠ 0 := hs.2.2.1.ne'
  have hs1 : Real.sin (Real.sqrt 2 * mixedKreinFreq) ≠ 0 := hs.2.2.2.2.1.ne'
  have hc1 : Real.cos (Real.sqrt 2 * mixedKreinFreq) ≠ 0 := hs.2.2.2.2.2.ne
  have hprod : Real.sqrt 2 * (Real.sin mixedKreinFreq * Real.cos mixedKreinFreq) =
      -(Real.sin (Real.sqrt 2 * mixedKreinFreq) * Real.cos (Real.sqrt 2 * mixedKreinFreq)) := by
    have h2 : Real.sqrt 2 * Real.sin (2 * mixedKreinFreq) +
        Real.sin (2 * Real.sqrt 2 * mixedKreinFreq) = 0 := hs.2.1
    have hd1 := Real.sin_two_mul mixedKreinFreq
    have hd2 : Real.sin (2 * Real.sqrt 2 * mixedKreinFreq) =
        2 * Real.sin (Real.sqrt 2 * mixedKreinFreq) * Real.cos (Real.sqrt 2 * mixedKreinFreq) := by
      rw [mul_assoc, Real.sin_two_mul]
    linear_combination (h2 - Real.sqrt 2 * hd1 - hd2) / 2
  have hd0 : isStarMixedDirEdge 1 0 0 (0 : Fin 2) := by rw [isStarMixedDirEdge_iff]; decide
  have hd1 : ¬ isStarMixedDirEdge 1 0 0 (1 : Fin 2) := by rw [isStarMixedDirEdge_iff]; decide
  have hn0 : ‖(mixedKreinNullMode : StarL2 mixedKreinLengths) 0‖ ^ 2 =
      (Real.sin mixedKreinFreq)⁻¹ ^ 2 *
        ((2 * mixedKreinFreq - Real.sin (2 * mixedKreinFreq)) / (4 * mixedKreinFreq)) := by
    change ‖starMixedH2HatToL2 mixedKreinLengths
        (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq) 0‖ ^ 2 = _
    rw [starMixedH2HatToL2_starMixedAltIrrPosH2_apply, ite_eq_left hd0, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_edgeValueL2_w1pSin_sq (mixedKreinLengths_pos 0) hω_ne]
    simp
  have hn1 : ‖(mixedKreinNullMode : StarL2 mixedKreinLengths) 1‖ ^ 2 =
      (Real.cos (Real.sqrt 2 * mixedKreinFreq))⁻¹ ^ 2 *
        ((2 * Real.sqrt 2 * mixedKreinFreq + Real.sin (2 * Real.sqrt 2 * mixedKreinFreq)) /
          (4 * mixedKreinFreq)) := by
    change ‖starMixedH2HatToL2 mixedKreinLengths
        (starMixedAltIrrPosH2 mixedKreinLengths_pos 1 0 0 mixedKreinFreq) 1‖ ^ 2 = _
    rw [starMixedH2HatToL2_starMixedAltIrrPosH2_apply, ite_eq_right hd1, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs,
      norm_edgeValueL2_w1pCosSub_sq (mixedKreinLengths_pos 1) hω_ne, mixedKreinLengths_one,
      show 2 * mixedKreinFreq * Real.sqrt 2 = 2 * Real.sqrt 2 * mixedKreinFreq by ring,
      mul_comm mixedKreinFreq (Real.sqrt 2)]
  rw [starMixedWeightedInner_apply, Fin.sum_univ_two]
  simp only [starMixedConductivity_apply, real_inner_self_eq_norm_sq, Fin.val_zero, Fin.val_one]
  rw [ite_eq_left (by decide), ite_eq_right (by decide), one_mul, hn0, hn1, Real.sin_two_mul,
    show 2 * Real.sqrt 2 * mixedKreinFreq = 2 * (Real.sqrt 2 * mixedKreinFreq) by ring,
    Real.sin_two_mul]
  set s₀ := Real.sin mixedKreinFreq; set c₀ := Real.cos mixedKreinFreq
  set s₁ := Real.sin (Real.sqrt 2 * mixedKreinFreq)
  set c₁ := Real.cos (Real.sqrt 2 * mixedKreinFreq)
  have hk_eq : mixedKreinKMinus = (c₀ / s₀) * (c₁ / s₁) := rfl
  have hcalc : s₀⁻¹ ^ 2 * ((2 * mixedKreinFreq - 2 * s₀ * c₀) / (4 * mixedKreinFreq)) +
      mixedKreinKMinus * (c₁⁻¹ ^ 2 *
        ((2 * (Real.sqrt 2 * mixedKreinFreq) + 2 * s₁ * c₁) / (4 * mixedKreinFreq))) =
      (c₁ / (2 * mixedKreinFreq * s₀ ^ 2 * s₁ * c₁ ^ 2)) *
        (s₁ * c₁ + Real.sqrt 2 * (s₀ * c₀)) * mixedKreinFreq := by
    rw [hk_eq]; field_simp [hω_ne, hs0, hs1, hc1]; ring
  rw [hcalc, hprod, add_neg_cancel, mul_zero, zero_mul]

private theorem starMixedWeightedInner_starMixedAltOperator_eq {N : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j, 0 < L j} {isDir : Fin N → Prop} {NdPos NnPos : ℕ} {kMinus : ℝ}
    (ψ φ : (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus)).domain) :
    starMixedWeightedInner L NdPos NnPos kMinus
        (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus) ψ)
        (φ : StarL2 L) =
      ⟪starMixedStdOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus)
        ⟨ψ.1, le_of_eq ((starMixedAltOperator_domain L hL isDir _).trans
          (starMixedStdOperator_domain L hL isDir _).symm) ψ.2⟩,
        (φ : StarL2 L)⟫_ℝ := by
  rw [starMixedWeightedInner_apply, inner_starL2_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starMixedAltOperator_apply_coe_eq, starMixedStdOperator_apply_coe_eq, inner_neg_left,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real, mul_neg]

private theorem starMixedWeightedInner_starMixedAltOperator_symm {N : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j, 0 < L j} {isDir : Fin N → Prop} {NdPos NnPos : ℕ} {kMinus : ℝ}
    (ψ φ : (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus)).domain) :
    starMixedWeightedInner L NdPos NnPos kMinus
        (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus) ψ)
        (φ : StarL2 L) =
      starMixedWeightedInner L NdPos NnPos kMinus (ψ : StarL2 L)
        (starMixedAltOperator L hL isDir (starMixedConductivity NdPos NnPos kMinus) φ) := by
  have hsym := isFormalAdjoint_starMixedStdOperator L hL isDir
    (starMixedConductivity NdPos NnPos kMinus)
    ⟨ψ.1, le_of_eq ((starMixedAltOperator_domain L hL isDir _).trans
      (starMixedStdOperator_domain L hL isDir _).symm) ψ.2⟩
    ⟨φ.1, le_of_eq ((starMixedAltOperator_domain L hL isDir _).trans
      (starMixedStdOperator_domain L hL isDir _).symm) φ.2⟩
  exact (starMixedWeightedInner_starMixedAltOperator_eq ψ φ).trans
    (hsym.trans ((real_inner_comm _ _).trans
      ((starMixedWeightedInner_starMixedAltOperator_eq φ ψ).symm.trans (by
        rw [starMixedWeightedInner_apply, starMixedWeightedInner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (real_inner_comm _ _)))))

private def mixedKreinOrthWitness : StarL2 mixedKreinLengths :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ starMixedConductivity 1 0 mixedKreinKMinus j •
    (mixedKreinNullMode : StarL2 mixedKreinLengths) j)

private theorem mixedKreinOrthWitness_ne_zero : mixedKreinOrthWitness ≠ 0 := fun h0 ↦
  mixedKreinNullMode_ne_zero (PiLp.ext fun j ↦ by
    have hj := congrArg (fun x : StarL2 mixedKreinLengths ↦ x j) h0
    simp only [mixedKreinOrthWitness, PiLp.zero_apply] at hj
    exact (smul_eq_zero.mp hj).resolve_left (by
      rw [starMixedConductivity_apply]
      split_ifs <;> [exact one_ne_zero; exact mixedKreinKMinus_neg.ne]))

private theorem inner_mixedKreinOrthWitness_eigenvector_eq_zero (lam : ℝ)
    (φ : (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
      (starMixedConductivity 1 0 mixedKreinKMinus)).domain)
    (heig : starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos
        (isStarMixedDirEdge 1 0 0) (starMixedConductivity 1 0 mixedKreinKMinus) φ =
      lam • (φ : StarL2 mixedKreinLengths)) :
    ⟪mixedKreinOrthWitness, (φ : StarL2 mixedKreinLengths)⟫_ℝ = 0 := by
  have hsmul : ∀ (a : ℝ) (u v : StarL2 mixedKreinLengths),
      starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus u (a • v) =
        a * starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus u v ∧
      starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus (a • u) v =
        a * starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus u v := fun a u v ↦ by
    simp only [starMixedWeightedInner_apply, Finset.mul_sum]
    exact ⟨Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.smul_apply, inner_smul_right]; ring,
      Finset.sum_congr rfl fun j _ ↦ by
        rw [PiLp.smul_apply, inner_smul_left, RCLike.conj_to_real]; ring⟩
  rw [show ⟪mixedKreinOrthWitness, (φ : StarL2 mixedKreinLengths)⟫_ℝ =
      starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus
        (mixedKreinNullMode : StarL2 mixedKreinLengths) (φ : StarL2 mixedKreinLengths) by
    rw [inner_starL2_eq_sum, starMixedWeightedInner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪starMixedConductivity 1 0 mixedKreinKMinus j •
      (mixedKreinNullMode : StarL2 mixedKreinLengths) j, (φ : StarL2 mixedKreinLengths) j⟫_ℝ = _
    rw [inner_smul_left, RCLike.conj_to_real]]
  by_cases hlam : lam = mixedKreinFreq ^ 2
  · rw [hlam] at heig
    obtain ⟨c, hc⟩ := starMixedAltIrr_pos_eigenvalue_simple mixedKreinLengths_pos
      mixedKreinLengths_irr mixedKreinKMinus_neg.ne
      (sq_pos_of_pos (lt_trans (div_pos Real.pi_pos (by positivity)) mixedKreinFreq_mem_Ioo.1))
      mixedKreinNullMode_ne_zero starMixedAltOperator_mixedKreinNullMode heig
    rw [hc, (hsmul c _ _).1, starMixedWeightedInner_mixedKreinNullMode_self, mul_zero]
  · have hsym := starMixedWeightedInner_starMixedAltOperator_symm mixedKreinNullMode φ
    rw [starMixedAltOperator_mixedKreinNullMode, heig, (hsmul lam _ _).1,
      (hsmul (mixedKreinFreq ^ 2) _ _).2] at hsym
    exact (mul_eq_zero.mp (by linarith : (mixedKreinFreq ^ 2 - lam) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (Ne.symm hlam))

private def mixedKreinEigenspaceSet : Set (StarL2 mixedKreinLengths) :=
  {x | ∃ (lam : ℝ) (φ : (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos
      (isStarMixedDirEdge 1 0 0) (starMixedConductivity 1 0 mixedKreinKMinus)).domain),
    (φ : StarL2 mixedKreinLengths) = x ∧
      starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
        (starMixedConductivity 1 0 mixedKreinKMinus) φ =
        lam • (φ : StarL2 mixedKreinLengths)}

/-- **Section 6.4 genuine mixed-boundary Krein-null eigenfunction counterexample (`kMinus < 0`)**:
on the genuine mixed Dirichlet--Neumann `(1, 0, 0, 1)` star network `mixedKreinLengths = ![1, √2]`
(edge `0` Dirichlet, edge `1` Neumann, pairwise irrational length ratio, non-resonant Dirichlet
sum `∑_{Dir} k_j / L_j = 1 ≠ 0`) at `kMinus = mixedKreinKMinus < 0`, `starMixedAltOperator` admits
a nonzero eigenfunction at `λ = mixedKreinFreq ^ 2 > 0` with vanishing indefinite weighted
self-product `starMixedWeightedInner = 0`. -/
theorem exists_kreinNull_eigenvector_starMixedAltOperator :
    mixedKreinKMinus < 0 ∧
      (∑ j : Fin 2, if isStarMixedDirEdge 1 0 0 j then
        starMixedConductivity 1 0 mixedKreinKMinus j / mixedKreinLengths j else 0) ≠ 0 ∧
      ∃ ψ : (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos
          (isStarMixedDirEdge 1 0 0) (starMixedConductivity 1 0 mixedKreinKMinus)).domain,
        (ψ : StarL2 mixedKreinLengths) ≠ 0 ∧
        starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
            (starMixedConductivity 1 0 mixedKreinKMinus) ψ =
          (mixedKreinFreq ^ 2) • (ψ : StarL2 mixedKreinLengths) ∧
        starMixedWeightedInner mixedKreinLengths 1 0 mixedKreinKMinus
          (ψ : StarL2 mixedKreinLengths) (ψ : StarL2 mixedKreinLengths) = 0 :=
  ⟨mixedKreinKMinus_neg, mixedKreinNonresonant, mixedKreinNullMode, mixedKreinNullMode_ne_zero,
    starMixedAltOperator_mixedKreinNullMode, starMixedWeightedInner_mixedKreinNullMode_self⟩

/-- **Section 6.4 genuine mixed-boundary non-density counterexample (`kMinus < 0`)**: the real
eigenfunctions of `starMixedAltOperator` on the `(1, 0, 0, 1)` mixed star `mixedKreinLengths`
at `kMinus = mixedKreinKMinus < 0` do not span a dense subspace of
`StarL2 mixedKreinLengths`. -/
theorem not_dense_span_eigenvectors_starMixedAltOperator_krein_mixed :
    ¬ Dense (Submodule.span ℝ {x : StarL2 mixedKreinLengths |
      ∃ (lam : ℝ) (φ : (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos
        (isStarMixedDirEdge 1 0 0) (starMixedConductivity 1 0 mixedKreinKMinus)).domain),
        (φ : StarL2 mixedKreinLengths) = x ∧
          starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
            (starMixedConductivity 1 0 mixedKreinKMinus) φ =
            lam • (φ : StarL2 mixedKreinLengths)} :
      Set (StarL2 mixedKreinLengths)) := fun hdense ↦ by
  have horth_bot := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense)
  have hmem : mixedKreinOrthWitness ∈ (Submodule.span ℝ mixedKreinEigenspaceSet)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hle : Submodule.span ℝ mixedKreinEigenspaceSet ≤
        LinearMap.ker (innerSL ℝ mixedKreinOrthWitness).toLinearMap :=
      Submodule.span_le.mpr fun _ ⟨lam, φ, hx, heig⟩ ↦
        hx ▸ inner_mixedKreinOrthWitness_eigenvector_eq_zero lam φ heig
    exact (real_inner_comm _ _).trans (hle hu)
  change (Submodule.span ℝ mixedKreinEigenspaceSet)ᗮ = ⊥ at horth_bot
  change mixedKreinOrthWitness ∈ (Submodule.span ℝ mixedKreinEigenspaceSet)ᗮ at hmem
  rw [horth_bot, Submodule.mem_bot] at hmem; exact mixedKreinOrthWitness_ne_zero hmem

/-- **Section 6.4 genuine mixed-boundary Riesz-basis counterexample (`kMinus < 0`)**: no family
of real eigenfunctions of `starMixedAltOperator` on the `(1, 0, 0, 1)` mixed star
`mixedKreinLengths` at `kMinus = mixedKreinKMinus < 0` forms an `InnerProductSpace.IsRieszBasis` of
`StarL2 mixedKreinLengths`. -/
theorem not_isRieszBasis_eigenvectors_starMixedAltOperator_krein_mixed {ι : Type*}
    (v : ι → StarL2 mixedKreinLengths) (A B : ℝ)
    (heig : ∀ i : ι, ∃ (lam : ℝ)
      (φ : (starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos
        (isStarMixedDirEdge 1 0 0) (starMixedConductivity 1 0 mixedKreinKMinus)).domain),
        (φ : StarL2 mixedKreinLengths) = v i ∧
          starMixedAltOperator mixedKreinLengths mixedKreinLengths_pos (isStarMixedDirEdge 1 0 0)
            (starMixedConductivity 1 0 mixedKreinKMinus) φ =
            lam • (φ : StarL2 mixedKreinLengths)) :
    ¬ InnerProductSpace.IsRieszBasis ℝ v A B := fun hrb ↦ by
  have hsub : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ mixedKreinEigenspaceSet :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ Submodule.subset_span (hi ▸ heig i)
  exact not_dense_span_eigenvectors_starMixedAltOperator_krein_mixed
    (Dense.mono (SetLike.coe_subset_coe.mpr hsub) (InnerProductSpace.isRieszBasis_iff.mp hrb).2)

/-! ### 3. Sharp positive-conductivity repair (`0 < kMinus`, `1 ≤ NdPos + NdNeg`) -/

/-- Diagonal Hilbert-space equivalence `W : StarL2 L ≃L[ℝ] StarL2 L` multiplying edge `j` by `1`
for `j < NdPos + NnPos` and `√kMinus` for `NdPos + NnPos ≤ j` (`0 < kMinus`). -/
def starMixedWeightEquiv {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos : ℕ) {kMinus : ℝ}
    (hkM : 0 < kMinus) : StarL2 L ≃L[ℝ] StarL2 L :=
  starWeightEquiv L (NdPos + NnPos) hkM

@[simp]
theorem starMixedWeightEquiv_apply {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos : ℕ) {kMinus : ℝ}
    (hkM : 0 < kMinus) (x : StarL2 L) (j : Fin N) :
    starMixedWeightEquiv L NdPos NnPos hkM x j = starWeight (NdPos + NnPos) kMinus j • x j :=
  starWeightEquiv_apply L (NdPos + NnPos) hkM x j

@[simp]
theorem starMixedWeightEquiv_symm_apply {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos : ℕ) {kMinus : ℝ}
    (hkM : 0 < kMinus) (x : StarL2 L) (j : Fin N) :
    (starMixedWeightEquiv L NdPos NnPos hkM).symm x j =
      (starWeight (NdPos + NnPos) kMinus j)⁻¹ • x j :=
  starWeightEquiv_symm_apply L (NdPos + NnPos) hkM x j

theorem inner_starMixedWeightEquiv_eq_starMixedWeightedInner {N : ℕ} (L : Fin N → ℝ)
    (NdPos NnPos : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) (x y : StarL2 L) :
    ⟪starMixedWeightEquiv L NdPos NnPos hkM x, starMixedWeightEquiv L NdPos NnPos hkM y⟫_ℝ =
      starMixedWeightedInner L NdPos NnPos kMinus x y := by
  rw [inner_starL2_eq_sum, starMixedWeightedInner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starMixedWeightEquiv_apply, starMixedWeightEquiv_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, ← sq, starWeight_sq hkM j,
    twoPhaseConductivity_apply, starMixedConductivity_apply]

/-- Conjugated mixed operator `B_mix = W ∘ Ã_mix ∘ W⁻¹` on `StarL2 L` for `0 < kMinus`. -/
def starMixedWeightedSymOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) : StarL2 L →ₗ.[ℝ] StarL2 L where
  domain := (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
    (starMixedConductivity NdPos NnPos kMinus)).domain.comap
      ((starMixedWeightEquiv L NdPos NnPos hkM).symm : StarL2 L →ₗ[ℝ] StarL2 L)
  toFun :=
    { toFun := fun φ ↦ starMixedWeightEquiv L NdPos NnPos hkM
        (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
          (starMixedConductivity NdPos NnPos kMinus)
          ⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm φ.1, φ.2⟩)
      map_add' := fun φ₁ φ₂ ↦ by
        have hsum : (⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm (φ₁ + φ₂).1, (φ₁ + φ₂).2⟩ :
              (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
                (starMixedConductivity NdPos NnPos kMinus)).domain) =
            ⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm φ₁.1, φ₁.2⟩ +
              ⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm φ₂.1, φ₂.2⟩ :=
          Subtype.ext (map_add (starMixedWeightEquiv L NdPos NnPos hkM).symm φ₁.1 φ₂.1)
        rw [hsum, (starMixedAltOperator L hL _ _).map_add, map_add]
      map_smul' := fun c φ ↦ by
        have hsm : (⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm (c • φ).1, (c • φ).2⟩ :
              (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
                (starMixedConductivity NdPos NnPos kMinus)).domain) =
            c • ⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm φ.1, φ.2⟩ :=
          Subtype.ext (map_smul (starMixedWeightEquiv L NdPos NnPos hkM).symm c φ.1)
        rw [hsm, (starMixedAltOperator L hL _ _).map_smul, map_smul]; rfl }

@[simp]
theorem mem_starMixedWeightedSymOperator_domain_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus) {φ : StarL2 L} :
    φ ∈ (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).domain ↔
      (starMixedWeightEquiv L NdPos NnPos hkM).symm φ ∈
        (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
          (starMixedConductivity NdPos NnPos kMinus)).domain := Iff.rfl

theorem starMixedWeightedSymOperator_apply_coe {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus)
    (φ : (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).domain) :
    starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM φ =
      starMixedWeightEquiv L NdPos NnPos hkM
        (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
          (starMixedConductivity NdPos NnPos kMinus)
          ⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm φ.1,
            (mem_starMixedWeightedSymOperator_domain_iff hkM).mp φ.2⟩) := (rfl)

theorem starMixedWeightedSymOperator_eigenvector_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus)
    (φ : (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).domain) (lam : ℝ) :
    starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM φ = lam • (φ : StarL2 L) ↔
      starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)
        ⟨(starMixedWeightEquiv L NdPos NnPos hkM).symm φ.1,
          (mem_starMixedWeightedSymOperator_domain_iff hkM).mp φ.2⟩ =
        lam • (starMixedWeightEquiv L NdPos NnPos hkM).symm φ.1 := by
  rw [starMixedWeightedSymOperator_apply_coe]
  exact ⟨fun h ↦ by simpa [map_smul] using congrArg (starMixedWeightEquiv L NdPos NnPos hkM).symm h,
    fun h ↦ by simpa [map_smul] using congrArg (starMixedWeightEquiv L NdPos NnPos hkM) h⟩

/-- `starMixedWeightedSymOperator` is formally self-adjoint for every `0 < kMinus`. -/
theorem isFormalAdjoint_starMixedWeightedSymOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).IsFormalAdjoint
      (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM) := by
  intro φ₁ φ₂; let W := starMixedWeightEquiv L NdPos NnPos hkM
  let ψ₁ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain :=
    ⟨W.symm φ₁.1, (mem_starMixedWeightedSymOperator_domain_iff hkM).mp φ₁.2⟩
  let ψ₂ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain :=
    ⟨W.symm φ₂.1, (mem_starMixedWeightedSymOperator_domain_iff hkM).mp φ₂.2⟩
  have h1 : ⟪starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM φ₁, (φ₂ : StarL2 L)⟫_ℝ =
      starMixedWeightedInner L NdPos NnPos kMinus (starMixedAltOperator L hL _ _ ψ₁) ψ₂.1 := by
    rw [starMixedWeightedSymOperator_apply_coe, show (φ₂ : StarL2 L) = W ψ₂.1 from
      (W.apply_symm_apply φ₂.1).symm, inner_starMixedWeightEquiv_eq_starMixedWeightedInner]
  have h2 : ⟪(φ₁ : StarL2 L), starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM φ₂⟫_ℝ =
      starMixedWeightedInner L NdPos NnPos kMinus ψ₁.1 (starMixedAltOperator L hL _ _ ψ₂) := by
    rw [starMixedWeightedSymOperator_apply_coe, show (φ₁ : StarL2 L) = W ψ₁.1 from
      (W.apply_symm_apply φ₁.1).symm, inner_starMixedWeightEquiv_eq_starMixedWeightedInner]
  exact h1.trans ((starMixedWeightedInner_starMixedAltOperator_symm ψ₁ ψ₂).trans h2.symm)

private lemma exists_isStarMixedDirEdge_irr {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg) :
    ∃ j₀ : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j₀ := by
  rcases Nat.eq_zero_or_pos NdPos with rfl | h1
  · exact ⟨⟨NnPos, by omega⟩, isStarMixedDirEdge_iff.mpr (Or.inr ⟨by dsimp; omega,
      by dsimp; omega⟩)⟩
  · exact ⟨⟨0, by omega⟩, isStarMixedDirEdge_iff.mpr (Or.inl h1)⟩

private lemma separableSpace_starL2_mixed {N : ℕ} (L : Fin N → ℝ) : SeparableSpace (StarL2 L) := by
  have hnt : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hs : ∀ j : Fin N, SeparableSpace (EdgeL2 (L j)) := fun j ↦
    let _ : SecondCountableTopology (EdgeL2 (L j)) := MeasureTheory.Lp.SecondCountableTopology
      (X := ℝ) (E := ℝ) (μ := volume.restrict (Ioo 0 (L j))) (p := 2)
    inferInstance
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeL2 (L j))).symm
  exact e.surjective.denseRange.separableSpace e.continuous

private lemma not_finiteDimensional_starL2_mixed {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) : ¬ FiniteDimensional ℝ (StarL2 L) := by
  let j₀ : Fin N := ⟨0, hN⟩; set L₀ : ℝ := L j₀; have hL₀ : 0 < L₀ := hL j₀
  let I : ℕ → Set ℝ := fun n ↦ Ioo (L₀ / 2 ^ (n + 1)) (L₀ / 2 ^ n)
  let c : ℕ → ℝ := fun n ↦ Real.sqrt (2 ^ (n + 1) / L₀)
  have hI_sub : ∀ n : ℕ, I n ⊆ Ioo 0 L₀ := fun n x hx ↦ ⟨lt_trans (by positivity) hx.1,
    lt_of_lt_of_le hx.2 (div_le_self hL₀.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))⟩
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (I m) (I n) := fun {m n} hmn ↦
    Set.disjoint_left.mpr fun x hxm hxn ↦ by
      have hle := div_le_div_of_nonneg_left hL₀.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
      rw [Nat.succ_eq_add_one] at hle; linarith [hxm.1, hxn.2]
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with h | rfl | h <;> [exact hlt h; exact absurd rfl hmn;
      exact (hlt h).symm]
  have hmemLp : ∀ n : ℕ,
      MemLp ((I n).indicator fun _ : ℝ ↦ c n) 2 (volume.restrict (Ioo 0 L₀)) := fun n ↦
    MemLp.of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable (c n)
      (Filter.Eventually.of_forall fun x ↦ by
        have hc : 0 ≤ c n := Real.sqrt_nonneg _
        by_cases hx : x ∈ I n <;> simp [hx, abs_of_nonneg hc, hc])
  let f : ℕ → EdgeL2 L₀ := fun n ↦ (hmemLp n).toLp ((I n).indicator fun _ : ℝ ↦ c n)
  let v : ℕ → StarL2 L := fun n ↦ WithLp.toLp 2 (fun j : Fin N ↦ if h : j = j₀ then h ▸ f n else 0)
  refine not_finiteDimensional_of_orthonormal_nat (v := v) (orthonormal_iff_ite.mpr fun m n ↦ ?_)
  rw [inner_starL2_eq_sum, Finset.sum_eq_single j₀ _ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  · simp only [v, dite_true, inner_edgeL2_eq_setIntegral]
    rw [MeasureTheory.integral_congr_ae (by
      filter_upwards [(hmemLp m).coeFn_toLp, (hmemLp n).coeFn_toLp] with x hm hn; rw [hm, hn])]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]
      have hmul : (fun x : ℝ ↦ (I m).indicator (fun _ ↦ c m) x *
          (I m).indicator (fun _ ↦ c m) x) = (I m).indicator (fun _ ↦ c m ^ 2) := by
        ext x; by_cases hx : x ∈ I m <;> simp [hx, sq]
      rw [hmul, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (hI_sub m),
        setIntegral_const, Measure.real, Real.volume_Ioo,
        show L₀ / 2 ^ m - L₀ / 2 ^ (m + 1) = L₀ / 2 ^ (m + 1) by rw [pow_succ]; field_simp; ring,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.sq_sqrt (by positivity)]
      field_simp [hL₀.ne']
    · simp only [hmn, ↓reduceIte]
      rw [show (fun x : ℝ ↦ (I m).indicator (fun _ ↦ c m) x * (I n).indicator (fun _ ↦ c n) x) =
          fun _ ↦ 0 from funext fun x ↦ by by_cases hxm : x ∈ I m <;>
            [simp [hxm, Set.disjoint_left.mp (hI_disj hmn) hxm]; simp [hxm]],
        MeasureTheory.integral_zero]
  · intro j _ hj; simp [v, hj]

private lemma nontrivial_starL2_mixed {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    Nontrivial (StarL2 L) := by
  let j₀ : Fin N := ⟨0, hN⟩
  refine ⟨⟨WithLp.toLp 2 (fun j ↦ if h : j = j₀ then h ▸ edgeValueL2 (L j₀)
    (w1pAffine (hL j₀) 1 0) else 0), 0, fun h0 ↦ ?_⟩⟩
  have h0' : (if h : j₀ = j₀ then h ▸ edgeValueL2 (L j₀) (w1pAffine (hL j₀) 1 0) else 0) =
      (0 : EdgeL2 (L j₀)) := congrArg (fun x : StarL2 L ↦ x j₀) h0
  rw [dite_eq_left rfl] at h0'
  have htr := congrArg (edgeTraceL (hL j₀)) (ext_edgeValueL2 (h0'.trans (map_zero _).symm))
  rw [edgeTraceL_w1pAffine, map_zero] at htr; linarith [hL j₀]

private lemma mixed_weight_sq_alt_eq_std {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j, 0 < L j} {kMinus : ℝ} (hkM : 0 < kMinus)
    (ψ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain) :
    starMixedWeightEquiv L NdPos NnPos hkM
        (starMixedWeightEquiv L NdPos NnPos hkM
          (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
            (starMixedConductivity NdPos NnPos kMinus) ψ)) =
      starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)
        ⟨ψ.1, le_of_eq ((starMixedAltOperator_domain L hL _ _).trans
          (starMixedStdOperator_domain L hL _ _).symm) ψ.2⟩ := by
  refine PiLp.ext fun j ↦ ?_
  rw [starMixedWeightEquiv_apply, starMixedWeightEquiv_apply, starMixedAltOperator_apply_coe_eq,
    starMixedStdOperator_apply_coe_eq, smul_smul, ← sq, starWeight_sq hkM j,
    twoPhaseConductivity_apply, starMixedConductivity_apply, smul_neg]

private theorem exists_isResolventAt_zero_isCompactOperator_starMixedWeightedSymOperator
    {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ R : StarL2 L →L[ℝ] StarL2 L,
      (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).IsResolventAt 0 R ∧
        IsCompactOperator R := by
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  let W := starMixedWeightEquiv L NdPos NnPos hkM
  have hk_pos : ∀ j : Fin N, 0 < k j := fun j ↦ by
    dsimp [k]; rw [starMixedConductivity_apply]; split_ifs <;> [exact zero_lt_one; exact hkM]
  obtain ⟨j₀, hj₀⟩ := exists_isStarMixedDirEdge_irr hN hDir
  have hsum_pos : 0 < ∑ j : Fin N, if isDir j then k j / L j else 0 :=
    lt_of_lt_of_le (by rw [ite_eq_left hj₀]; exact div_pos (hk_pos j₀) (hL j₀))
      (Finset.single_le_sum (fun j _ ↦ by
        split_ifs; · exact div_nonneg (hk_pos j).le (hL j).le
        · exact le_rfl) (Finset.mem_univ j₀))
  have hT := isTCoercive_starMixedFormConst L hL isDir k (fun j ↦ (hk_pos j).ne') ⟨j₀, hj₀⟩
    hsum_pos.ne'
  let ιSub : StarH1Mixed L hL isDir →L[ℝ] StarH1Hat L := (starH1MixedSubmodule L hL isDir).subtypeL
  let ι : StarH1Mixed L hL isDir →L[ℝ] StarL2 L := (starH1HatToL2 L).comp ιSub
  have hT0 : IsTCoercive (shiftedBilinearForm (starMixedFormConst L hL isDir k) ι 0) :=
    (show shiftedBilinearForm (starMixedFormConst L hL isDir k) ι 0 =
      starMixedFormConst L hL isDir k by ext u φ; simp [shiftedBilinearForm_apply]).symm ▸ hT
  let R_A : StarL2 L →L[ℝ] StarL2 L := tCoerciveResolventCLM hT0
  have hR_A : (starMixedStdOperator L hL isDir k).IsResolventAt 0 R_A := by
    refine isResolventAt_tCoerciveResolventCLM (isFormalAdjoint_starMixedStdOperator L hL isDir k)
      (fun u g hvar ↦ ?_) hT0
    obtain ⟨hu, hAu⟩ := exists_mem_domain_starMixedStdOperator_eq_of_variational L hL isDir k
      (fun j ↦ (hk_pos j).ne') u g (fun φ ↦ by simpa [ι, ιSub] using hvar φ)
    exact ⟨hu, by rw [show (⟨ι u, hu⟩ : (starMixedStdOperator L hL isDir k).domain) =
      ⟨starH1HatToL2 L u.1, hu⟩ from rfl, hAu, zero_smul, sub_zero]⟩
  let R_B : StarL2 L →L[ℝ] StarL2 L :=
    (W : StarL2 L →L[ℝ] StarL2 L).comp (R_A.comp (W : StarL2 L →L[ℝ] StarL2 L))
  have hdom : ∀ g : StarL2 L,
      R_B g ∈ (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).domain := fun g ↦ by
    rw [mem_starMixedWeightedSymOperator_domain_iff]
    change W.symm (W (R_A (W g))) ∈ (starMixedAltOperator L hL isDir k).domain
    rw [W.symm_apply_apply, starMixedAltOperator_domain, ← starMixedStdOperator_domain]
    exact hR_A.mem_domain (W g)
  have hcomp_B : IsCompactOperator R_B :=
    ((isCompactOperator_tCoerciveResolventCLM hT0
      ((isCompactOperator_starH1HatToL2 hL).comp_clm ιSub)).comp_clm
      (W : StarL2 L →L[ℝ] StarL2 L)).clm_comp (W : StarL2 L →L[ℝ] StarL2 L)
  refine ⟨R_B, ⟨hdom, fun g ↦ ?_, fun φ ↦ ?_⟩, hcomp_B⟩
  · have hA_eq := hR_A.smul_sub_apply (W g); rw [zero_smul, zero_sub] at hA_eq ⊢
    rw [starMixedWeightedSymOperator_apply_coe, show (⟨W.symm (R_B g),
        (mem_starMixedWeightedSymOperator_domain_iff hkM).mp (hdom g)⟩ :
        (starMixedAltOperator L hL isDir k).domain) =
      ⟨R_A (W g), by rw [starMixedAltOperator_domain, ← starMixedStdOperator_domain]
                     exact hR_A.mem_domain (W g)⟩ from Subtype.ext (W.symm_apply_apply _)]
    apply W.injective; change W (-(W (starMixedAltOperator L hL isDir k ⟨R_A (W g), _⟩))) = W g
    rw [map_neg, mixed_weight_sq_alt_eq_std hkM]; exact hA_eq
  · let ψStd : (starMixedStdOperator L hL isDir k).domain := ⟨W.symm φ.1,
      le_of_eq ((starMixedAltOperator_domain L hL isDir k).trans
        (starMixedStdOperator_domain L hL isDir k).symm)
        ((mem_starMixedWeightedSymOperator_domain_iff hkM).mp φ.2)⟩
    change W (R_A (W ((0 : ℝ) • (φ : StarL2 L) -
      starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM φ))) = φ.1
    rw [show W ((0 : ℝ) • (φ : StarL2 L) -
          starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM φ) =
        (0 : ℝ) • (ψStd : StarL2 L) - starMixedStdOperator L hL isDir k ψStd by
      rw [zero_smul, zero_sub, starMixedWeightedSymOperator_apply_coe, map_neg,
        mixed_weight_sq_alt_eq_std hkM, zero_smul, zero_sub],
      hR_A.apply_smul_sub ψStd]; exact W.apply_symm_apply φ.1

/-- `starMixedWeightedSymOperator` is formally self-adjoint for every `0 < kMinus`
and `1 ≤ NdPos + NdNeg`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_starMixedWeightedSymOperator
    {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hkM : 0 < kMinus) :
    IsSelfAdjoint (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM) ∧
      (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).HasCompactResolvent :=
  let ⟨_, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_starMixedWeightedSymOperator hN hDir L hL hkM
  ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt
    (isFormalAdjoint_starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM) hR,
    hasCompactResolvent_of_isResolventAt hR hcomp⟩

/-- Complete orthonormal eigenbasis of `starMixedWeightedSymOperator` for `0 < kMinus`. -/
theorem exists_hilbertBasis_eigenvectors_starMixedWeightedSymOperator
    {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (b : HilbertBasis ℕ ℝ (StarL2 L)) (eig : ℕ → ℝ),
      ∀ n : ℕ, ∃ h : b n ∈ (starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM).domain,
        starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM ⟨b n, h⟩ = eig n • b n :=
  let _ : SeparableSpace (StarL2 L) := separableSpace_starL2_mixed L
  let ⟨_, hR, hR_comp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_starMixedWeightedSymOperator hN hDir L hL hkM
  exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_starL2_mixed (by omega) hL)
    (isFormalAdjoint_starMixedWeightedSymOperator L hL NdPos NnPos NdNeg hkM) hR hR_comp

/-- Every nonzero eigenfunction of `starMixedAltOperator` for `0 < kMinus` and
`1 ≤ NdPos + NdNeg` has strictly positive eigenvalue `0 < lam`. -/
theorem eigenvalue_pos_of_starMixedAltOperator_pos_kMinus {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    {L : Fin N → ℝ} {hL : ∀ j, 0 < L j} {kMinus : ℝ} (hkM : 0 < kMinus)
    {ψ : (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain}
    (hψ_ne : (ψ : StarL2 L) ≠ 0) {lam : ℝ}
    (heig : starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) :
    0 < lam := by
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  have hk_pos : ∀ j : Fin N, 0 < k j := fun j ↦ by
    dsimp [k]; rw [starMixedConductivity_apply]; split_ifs <;> [exact zero_lt_one; exact hkM]
  let ψStd : (starMixedStdOperator L hL isDir k).domain := ⟨ψ.1, le_of_eq
    ((starMixedAltOperator_domain L hL isDir k).trans
      (starMixedStdOperator_domain L hL isDir k).symm) ψ.2⟩
  let ψDom : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨ψStd.1, le_of_eq (starMixedStdOperator_domain L hL isDir k) ψStd.2⟩
  let u : StarH1Mixed L hL isDir := ⟨starMixedH2HatToH1Hat L (starMixedOperatorLift ψDom),
    starMixedOperatorLift_mem_starH1Mixed ψDom⟩
  have hu_l2 : starH1HatToL2 L u.1 = ψ.1 := by
    rw [← starMixedH2HatToL2_starMixedOperatorLift ψDom]
    exact PiLp.ext fun j ↦ by
      rw [starH1HatToL2_apply, starMixedH2HatToL2_apply, starMixedH2HatToH1Hat_apply]
  have hform : starMixedFormConst L hL isDir k u u =
      ⟪starMixedStdOperator L hL isDir k ψStd, ψ.1⟫_ℝ :=
    (hu_l2 ▸ inner_starMixedStdOperator_eq_starMixedFormConst L hL isDir k ψStd u).symm
  have hinner : ⟪starMixedStdOperator L hL isDir k ψStd, ψ.1⟫_ℝ =
      lam * starMixedWeightedInner L NdPos NnPos kMinus ψ.1 ψ.1 := by
    rw [← starMixedWeightedInner_starMixedAltOperator_eq ψ ψ, heig, starMixedWeightedInner_apply,
      starMixedWeightedInner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [PiLp.smul_apply, inner_smul_left, RCLike.conj_to_real]; ring
  have hpos_w : 0 < starMixedWeightedInner L NdPos NnPos kMinus ψ.1 ψ.1 := by
    rw [← inner_starMixedWeightEquiv_eq_starMixedWeightedInner L NdPos NnPos hkM]
    refine lt_of_le_of_ne real_inner_self_nonneg fun h0 ↦ hψ_ne ?_
    simpa using congrArg (starMixedWeightEquiv L NdPos NnPos hkM).symm
      (inner_self_eq_zero.mp h0.symm)
  have ha_pos : 0 < starMixedFormConst L hL isDir k u u := by
    refine lt_of_le_of_ne ((starMixedFormConst_apply L hL isDir k u u).symm ▸
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hk_pos j).le real_inner_self_nonneg) fun h0 ↦ ?_
    rw [starMixedFormConst_apply] at h0
    have hzero_term : ∀ j : Fin N, k j * ‖edgeDerivL2 (L j) (u.1 j)‖ ^ 2 = 0 := fun j ↦ by
      have hnn : ∀ i : Fin N, 0 ≤ k i * ‖edgeDerivL2 (L i) (u.1 i)‖ ^ 2 :=
        fun i ↦ mul_nonneg (hk_pos i).le (sq_nonneg _)
      exact le_antisymm ((Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)).trans
        (by simpa [real_inner_self_eq_norm_sq] using le_of_eq h0.symm)) (hnn j)
    have hderiv0 : ∀ j : Fin N, edgeDerivL2 (L j) (u.1 j) = 0 := fun j ↦ norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero_term j)).resolve_left (hk_pos j).ne'))
    obtain ⟨j₀, hj₀⟩ := exists_isStarMixedDirEdge_irr hN hDir
    obtain ⟨hcont, hdir0⟩ := mem_starH1MixedSubmodule_iff.mp u.2
    have hj₀_zero : u.1 j₀ = 0 := by
      have hle0 := norm_edgeValueL2_le_of_edgeTrace0_eq_zero (hL j₀) (hdir0 j₀ hj₀)
      rw [hderiv0 j₀, norm_zero, mul_zero] at hle0
      exact ext_edgeValueL2 ((norm_le_zero_iff.mp hle0).trans (map_zero (edgeValueL2 (L j₀))).symm)
    have hconst : ∀ j : Fin N, u.1 j = 0 := fun j ↦ by
      have hleL := norm_edgeValueL2_le_of_edgeTraceL_eq_zero (hL j)
        (by rw [hcont j j₀, hj₀_zero, map_zero])
      rw [hderiv0 j, norm_zero, mul_zero] at hleL
      exact ext_edgeValueL2 ((norm_le_zero_iff.mp hleL).trans (map_zero (edgeValueL2 (L j))).symm)
    exact hψ_ne (by rw [← hu_l2]; exact PiLp.ext fun j ↦ by simp [starH1HatToL2_apply, hconst j])
  rw [hform.trans hinner] at ha_pos; exact (mul_pos_iff_of_pos_right hpos_w).mp ha_pos

/-- **Sharp positive repair for Sections 6.3 and 6.4 (`0 < kMinus`, `1 ≤ NdPos + NdNeg`)**:
for EVERY `0 < kMinus` and EVERY positive edge-length profile `L : Fin N → ℝ` (`0 < L j`),
`starMixedAltOperator` admits an `ℕ`-indexed Riesz basis `ψ : ℕ → StarL2 L` (`0 < A ≤ B`)
consisting of eigenfunctions with strictly positive eigenvalues `eig : ℕ → ℝ`. -/
theorem exists_rieszBasis_starMixedAltOperator_of_pos {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (ψ : ℕ → StarL2 L) (eig : ℕ → ℝ) (A B : ℝ),
      0 < A ∧ A ≤ B ∧ InnerProductSpace.IsRieszBasis ℝ ψ A B ∧
      (∀ n : ℕ, ∃ h : ψ n ∈ (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
          (starMixedConductivity NdPos NnPos kMinus)).domain,
        ψ n ≠ 0 ∧ 0 < eig n ∧
          starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
            (starMixedConductivity NdPos NnPos kMinus) ⟨ψ n, h⟩ = eig n • ψ n) := by
  have _ : Nontrivial (StarL2 L) := nontrivial_starL2_mixed (by omega) hL
  obtain ⟨b, eig, hb⟩ :=
    exists_hilbertBasis_eigenvectors_starMixedWeightedSymOperator hN hDir L hL hkM
  let W := starMixedWeightEquiv L NdPos NnPos hkM
  let ψ : ℕ → StarL2 L := fun n ↦ W.symm (b n)
  let A : ℝ := ‖(W : StarL2 L →L[ℝ] StarL2 L)‖⁻¹ ^ 2
  let B : ℝ := ‖(W.symm : StarL2 L →L[ℝ] StarL2 L)‖ ^ 2
  have hrb : InnerProductSpace.IsRieszBasis ℝ ψ A B :=
    isRieszBasis_of_continuousLinearEquiv b W.symm
  have hAB := InnerProductSpace.isRieszSequence_iff_finset.mp
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1
  refine ⟨ψ, eig, A, B, hAB.1, by
    have h0 := hAB.2.2 {0} (fun _ ↦ 1)
    simp only [Finset.sum_singleton, one_smul, norm_one, one_pow] at h0; linarith, hrb, fun n ↦ ?_⟩
  obtain ⟨hb_dom, hb_eig⟩ := hb n
  have hψ_dom : ψ n ∈ (starMixedAltOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain :=
    (mem_starMixedWeightedSymOperator_domain_iff hkM).mp hb_dom
  have hψ_ne : ψ n ≠ 0 := fun h0 ↦ by
    have hb0 : b n = 0 := by simpa [ψ] using congrArg W h0
    have hnorm := b.orthonormal.1 n; rw [hb0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hψ_eig := (starMixedWeightedSymOperator_eigenvector_iff hkM ⟨b n, hb_dom⟩ (eig n)).mp hb_eig
  exact ⟨hψ_dom, hψ_ne,
    eigenvalue_pos_of_starMixedAltOperator_pos_kMinus hN hDir hkM hψ_ne hψ_eig, hψ_eig⟩

end Papers.arxiv_2407_06661

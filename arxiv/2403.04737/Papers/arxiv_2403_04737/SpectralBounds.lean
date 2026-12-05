module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian L. Cortes, Dario Rocca, Jerome
   Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias
   Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif, "Assessing the query complexity
   limits of quantum phase estimation using symmetry aware spectral bounds", arXiv:2403.04737,
   https://arxiv.org/abs/2403.04737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Complex.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# General Spectral Bounds and LCU 1-Norm Lower Bounds

This module formalizes the general spectral bound for linear combination of unitaries (LCU)
decompositions of bounded Hermitian operators on complex Hilbert spaces, the Hamiltonian evolution
and block-encoding oracle normalization properties, and the Weyl / Rayleigh subadditivity bound
for sums of Hermitian operators from `arXiv:2403.04737` (Sections I, II, and Appendix A.1).

## Main definitions

- `Papers.arxiv_2403_04737.spectralMax`: supremum `E_max` of the real spectrum of a bounded
  operator on a complex Hilbert space.
- `Papers.arxiv_2403_04737.spectralMin`: infimum `E_min` of the real spectrum of a bounded
  operator on a complex Hilbert space.
- `Papers.arxiv_2403_04737.spectralRange`: spectral range `Δ = E_max - E_min`.
- `Papers.arxiv_2403_04737.lcuOneNorm`: LCU 1-norm `λ = ∑ k, ‖c k‖`.

## Main results

- `Papers.arxiv_2403_04737.general_spectral_bound`: Theorem 1 (`thm:GeneralSpectralBound`,
  `main.tex:99-106`), proving `(1 / 2) * Δ ≤ λ` for every LCU decomposition of a bounded
  Hermitian operator.
- `Papers.arxiv_2403_04737.general_spectral_bound_shift_invariant`: shift-invariant strengthening
  showing `(1 / 2) * Δ ≤ λ` even after subtracting an arbitrary scalar identity shift.
- `Papers.arxiv_2403_04737.exists_optimal_shift_two_unitary_lcu`: exact 2-unitary LCU
  saturation of `(1 / 2) * Δ` after centering the spectrum.
- `Papers.arxiv_2403_04737.hamiltonianEvolution_rescaled_spectrum_subset` and
  `Papers.arxiv_2403_04737.blockEncoding_rescaled_spectrum_subset`: Section II QPE oracle
  spectral enclosure properties (`main.tex:131-156`).
- `Papers.arxiv_2403_04737.incoherent_spectral_bound`: Appendix A.1 (`incoherent_bound`,
  `main.tex:417`), proving `(1 / 2) * Δ(∑ i, A_i) ≤ ∑ i, (1 / 2) * Δ(A_i)`.
-/

public section

namespace Papers.arxiv_2403_04737

open scoped ComplexOrder InnerProductSpace Pointwise

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The highest point `E_max` of the real spectrum of a bounded operator on a complex Hilbert
space. For a bounded self-adjoint operator on a nontrivial Hilbert space, this equals the supremum
of its Rayleigh quotient and (in finite dimensions) its largest eigenvalue. -/
noncomputable def spectralMax (A : H →L[ℂ] H) : ℝ :=
  sSup (spectrum ℝ A)

/-- The lowest point `E_min` of the real spectrum of a bounded operator on a complex Hilbert space.
For a bounded self-adjoint operator on a nontrivial Hilbert space, this equals the infimum of its
Rayleigh quotient and (in finite dimensions) its smallest eigenvalue. -/
noncomputable def spectralMin (A : H →L[ℂ] H) : ℝ :=
  sInf (spectrum ℝ A)

/-- The spectral range `Δ = E_max - E_min` of a bounded operator on a complex Hilbert space. -/
noncomputable def spectralRange (A : H →L[ℂ] H) : ℝ :=
  spectralMax A - spectralMin A

lemma spectralRange_eq (A : H →L[ℂ] H) :
    spectralRange A = spectralMax A - spectralMin A := by rfl

/-- The 1-norm `λ = ∑ k, ‖c k‖` of the complex coefficients in a linear combination of unitaries
(LCU) decomposition (`main.tex:119`, Eq. (2)). -/
noncomputable def lcuOneNorm {ι : Type*} [Fintype ι] (c : ι → ℂ) : ℝ :=
  ∑ k, ‖c k‖

lemma lcuOneNorm_nonneg {ι : Type*} [Fintype ι] (c : ι → ℂ) : 0 ≤ lcuOneNorm c :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

end Definitions

section SpectrumTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma spectrum_real_add_smul_one (A : H →L[ℂ] H) (c : ℝ) :
    spectrum ℝ (A + (c : ℂ) • (1 : H →L[ℂ] H)) = (· + c) '' spectrum ℝ A := by
  have h1 : A + (c : ℂ) • (1 : H →L[ℂ] H) = A + algebraMap ℝ (H →L[ℂ] H) c := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h1]
  ext r
  simp only [spectrum.mem_iff, Set.mem_image]
  constructor
  · intro hr
    refine ⟨r - c, ?_, sub_add_cancel r c⟩
    have heq : algebraMap ℝ (H →L[ℂ] H) (r - c) - A =
        algebraMap ℝ (H →L[ℂ] H) r - (A + algebraMap ℝ (H →L[ℂ] H) c) := by
      rw [map_sub]
      abel
    rwa [heq]
  · rintro ⟨s, hs, rfl⟩
    have heq : algebraMap ℝ (H →L[ℂ] H) (s + c) - (A + algebraMap ℝ (H →L[ℂ] H) c) =
        algebraMap ℝ (H →L[ℂ] H) s - A := by
      rw [map_add]
      abel
    rwa [heq]

lemma spectrum_real_neg (A : H →L[ℂ] H) :
    spectrum ℝ (-A) = Neg.neg '' spectrum ℝ A := by
  ext r
  simp only [spectrum.mem_iff, Set.mem_image]
  constructor
  · intro hr
    refine ⟨-r, ?_, neg_neg r⟩
    have heq : algebraMap ℝ (H →L[ℂ] H) (-r) - A = -(algebraMap ℝ (H →L[ℂ] H) r - -A) := by
      rw [map_neg]
      abel
    rw [heq, IsUnit.neg_iff]
    exact hr
  · rintro ⟨s, hs, rfl⟩
    have heq : algebraMap ℝ (H →L[ℂ] H) (-s) - -A = -(algebraMap ℝ (H →L[ℂ] H) s - A) := by
      rw [map_neg]
      abel
    rw [heq, IsUnit.neg_iff]
    exact hs

lemma spectrum_real_smul_of_pos (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c) :
    spectrum ℝ ((c : ℂ) • A) = (c * ·) '' spectrum ℝ A := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsmul : ∀ (a : ℝ) (B : H →L[ℂ] H), (a : ℂ) • B = a • B := fun _ _ ↦ rfl
  ext r
  simp only [spectrum.mem_iff, Set.mem_image]
  constructor
  · intro hr
    refine ⟨c⁻¹ * r, ?_, mul_inv_cancel_left₀ hc0 r⟩
    have heq : algebraMap ℝ (H →L[ℂ] H) r - (c : ℂ) • A =
        c • (algebraMap ℝ (H →L[ℂ] H) (c⁻¹ * r) - A) := by
      ext x
      simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel_left₀ hc0, hsmul]
    rw [heq] at hr
    intro hu
    exact hr (hu.smul (Units.mk0 c hc0))
  · rintro ⟨s, hs, rfl⟩
    have heq : algebraMap ℝ (H →L[ℂ] H) (c * s) - (c : ℂ) • A =
        c • (algebraMap ℝ (H →L[ℂ] H) s - A) := by
      ext x
      simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, hsmul]
    rw [heq]
    intro hu
    apply hs
    have hinv : IsUnit (c⁻¹ • (c • (algebraMap ℝ (H →L[ℂ] H) s - A))) :=
      hu.smul (Units.mk0 c⁻¹ (inv_ne_zero hc0))
    rwa [inv_smul_smul₀ hc0] at hinv

lemma spectralRange_zero [Nontrivial H] : spectralRange (0 : H →L[ℂ] H) = 0 := by
  unfold spectralRange spectralMax spectralMin
  rw [spectrum.zero_eq]
  simp

lemma bddAbove_rayleighQuotient_subtype (A : H →L[ℂ] H) :
    BddAbove (Set.range fun x : {x : H // x ≠ 0} ↦ A.rayleighQuotient x) := by
  refine ⟨‖A‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans (A.rayleighQuotient_le_norm x)

lemma bddBelow_rayleighQuotient_subtype (A : H →L[ℂ] H) :
    BddBelow (Set.range fun x : {x : H // x ≠ 0} ↦ A.rayleighQuotient x) := by
  refine ⟨-‖A‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h := A.rayleighQuotient_le_norm x
  linarith [neg_abs_le (A.rayleighQuotient x)]

private lemma rayleighQuotient_add_real_smul_one (A : H →L[ℂ] H) (c : ℝ) {x : H} (hx : x ≠ 0) :
    (A + (c : ℂ) • (1 : H →L[ℂ] H)).rayleighQuotient x = A.rayleighQuotient x + c := by
  unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
  have hinner : RCLike.re ⟪(A + (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ =
      RCLike.re ⟪A x, x⟫_ℂ + c * ‖x‖ ^ 2 := by
    have h1 : (A + (c : ℂ) • (1 : H →L[ℂ] H)) x = A x + (c : ℂ) • x := rfl
    rw [h1, inner_add_left, inner_smul_left, map_add, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [hxx]
  change RCLike.re ⟪(A + (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ / ‖x‖ ^ 2 =
    RCLike.re ⟪A x, x⟫_ℂ / ‖x‖ ^ 2 + c
  rw [hinner]
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  field_simp [hnorm]

end SpectrumTransform

section SpectralAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma spectrum_real_eq_re_image {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectrum ℝ A = Complex.re '' spectrum ℂ A :=
  hA.spectrumRestricts.image.symm

lemma spectrum_real_isCompact {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsCompact (spectrum ℝ A) := by
  rw [spectrum_real_eq_re_image hA]
  exact (spectrum.isCompact A).image Complex.continuous_re

lemma spectrum_real_bddAbove {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    BddAbove (spectrum ℝ A) :=
  (spectrum_real_isCompact hA).bddAbove

lemma spectrum_real_bddBelow {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    BddBelow (spectrum ℝ A) :=
  (spectrum_real_isCompact hA).bddBelow

lemma spectrum_real_nonempty [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (spectrum ℝ A).Nonempty := by
  rw [spectrum_real_eq_re_image hA]
  exact (spectrum.nonempty A).image Complex.re

/-- `spectralMax A` belongs to the real spectrum of a bounded self-adjoint operator `A` on a
nontrivial Hilbert space. -/
theorem spectralMax_mem_spectrum [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMax A ∈ spectrum ℝ A :=
  (spectrum_real_isCompact hA).sSup_mem (spectrum_real_nonempty hA)

/-- `spectralMin A` belongs to the real spectrum of a bounded self-adjoint operator `A` on a
nontrivial Hilbert space. -/
theorem spectralMin_mem_spectrum [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMin A ∈ spectrum ℝ A :=
  (spectrum_real_isCompact hA).sInf_mem (spectrum_real_nonempty hA)

lemma le_spectralMax_of_mem_spectrum {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r ∈ spectrum ℝ A) : r ≤ spectralMax A :=
  le_csSup (spectrum_real_bddAbove hA) hr

lemma spectralMin_le_of_mem_spectrum {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r ∈ spectrum ℝ A) : spectralMin A ≤ r :=
  csInf_le (spectrum_real_bddBelow hA) hr

lemma spectralMin_le_spectralMax [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMin A ≤ spectralMax A :=
  csInf_le (spectrum_real_bddBelow hA) (spectralMax_mem_spectrum hA)

lemma spectralRange_nonneg [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    0 ≤ spectralRange A :=
  sub_nonneg.mpr (spectralMin_le_spectralMax hA)

lemma abs_le_norm_of_mem_spectrum {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r ∈ spectrum ℝ A) : |r| ≤ ‖A‖ := by
  have hz : (r : ℂ) ∈ quasispectrum ℂ A := by
    refine spectrum_subset_quasispectrum ℂ A ?_
    rw [← hA.spectrumRestricts.algebraMap_image]
    exact ⟨r, hr, rfl⟩
  have h1 : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ A := by
    rw [spectralRadius]
    exact le_iSup₂ (f := fun z (_ : z ∈ quasispectrum ℂ A) ↦ (‖z‖₊ : ENNReal)) (r : ℂ) hz
  rw [hA.spectralRadius_eq_nnNorm] at h1
  have h2 : ‖(r : ℂ)‖ ≤ ‖A‖ := by exact_mod_cast h1
  simpa [Complex.norm_real] using h2

/-- For a bounded self-adjoint operator on a nontrivial Hilbert space, `‖A‖` equals
`max |E_max| |E_min|`. -/
theorem norm_eq_max_abs_spectralMax_spectralMin [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ‖A‖ = max |spectralMax A| |spectralMin A| := by
  apply le_antisymm
  · have hrad : (spectralRadius ℂ A).toReal = ‖A‖ :=
      hA.toReal_spectralRadius_complex_eq_norm
    rw [← hrad]
    have hnn : 0 ≤ max |spectralMax A| |spectralMin A| := le_max_of_le_left (abs_nonneg _)
    rw [← ENNReal.toReal_ofReal hnn]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    rw [spectralRadius]
    refine iSup₂_le fun z hz ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hz' : z ∈ spectrum ℂ A := by
        rw [quasispectrum_eq_spectrum_union_zero] at hz
        exact hz.resolve_right hz0
      have hzre : z.re ∈ spectrum ℝ A := by
        rw [spectrum_real_eq_re_image hA]
        exact ⟨z, hz', rfl⟩
      have hnorm : ‖z‖ = |z.re| := by
        conv_lhs => rw [hA.mem_spectrum_eq_re hz']
        rw [Complex.norm_real, Real.norm_eq_abs]
      have habs : |z.re| ≤ max |spectralMax A| |spectralMin A| := by
        have hlo := spectralMin_le_of_mem_spectrum hA hzre
        have hhi := le_spectralMax_of_mem_spectrum hA hzre
        rw [abs_le]
        constructor
        · calc -(max |spectralMax A| |spectralMin A|)
              ≤ -|spectralMin A| := neg_le_neg (le_max_right _ _)
            _ ≤ spectralMin A := neg_abs_le _
            _ ≤ z.re := hlo
        · calc z.re ≤ spectralMax A := hhi
            _ ≤ |spectralMax A| := le_abs_self _
            _ ≤ max |spectralMax A| |spectralMin A| := le_max_left _ _
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm]
      exact ENNReal.ofReal_le_ofReal habs
  · exact max_le (abs_le_norm_of_mem_spectrum hA (spectralMax_mem_spectrum hA))
      (abs_le_norm_of_mem_spectrum hA (spectralMin_mem_spectrum hA))

lemma spectralMax_le_norm [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMax A ≤ ‖A‖ :=
  (le_abs_self _).trans (abs_le_norm_of_mem_spectrum hA (spectralMax_mem_spectrum hA))

lemma neg_spectralMin_le_norm [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    -spectralMin A ≤ ‖A‖ :=
  (neg_le_abs _).trans (abs_le_norm_of_mem_spectrum hA (spectralMin_mem_spectrum hA))

lemma spectralMax_add_smul_one [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    spectralMax (A + (c : ℂ) • (1 : H →L[ℂ] H)) = spectralMax A + c := by
  unfold spectralMax
  rw [spectrum_real_add_smul_one]
  have hne := spectrum_real_nonempty hA
  have hbdd := spectrum_real_bddAbove hA
  have hbdd' : BddAbove ((· + c) '' spectrum ℝ A) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M + c, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (hM hr) c
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (le_csSup hbdd hr) c
  · rw [← le_sub_iff_add_le]
    refine csSup_le hne fun r hr ↦ ?_
    rw [le_sub_iff_add_le]
    exact le_csSup hbdd' ⟨r, hr, rfl⟩

lemma spectralMin_add_smul_one [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    spectralMin (A + (c : ℂ) • (1 : H →L[ℂ] H)) = spectralMin A + c := by
  unfold spectralMin
  rw [spectrum_real_add_smul_one]
  have hne := spectrum_real_nonempty hA
  have hbdd := spectrum_real_bddBelow hA
  have hbdd' : BddBelow ((· + c) '' spectrum ℝ A) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m + c, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (hm hr) c
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne fun r hr ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le hbdd' ⟨r, hr, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (csInf_le hbdd hr) c

lemma spectralMax_sub_smul_one [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    spectralMax (A - (c : ℂ) • (1 : H →L[ℂ] H)) = spectralMax A - c := by
  have heq : A - (c : ℂ) • (1 : H →L[ℂ] H) = A + ((-c : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    simp [sub_eq_add_neg]
  rw [heq, spectralMax_add_smul_one hA (-c), sub_eq_add_neg]

lemma spectralMin_sub_smul_one [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    spectralMin (A - (c : ℂ) • (1 : H →L[ℂ] H)) = spectralMin A - c := by
  have heq : A - (c : ℂ) • (1 : H →L[ℂ] H) = A + ((-c : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    simp [sub_eq_add_neg]
  rw [heq, spectralMin_add_smul_one hA (-c), sub_eq_add_neg]

lemma spectralRange_add_smul_one [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    spectralRange (A + (c : ℂ) • (1 : H →L[ℂ] H)) = spectralRange A := by
  unfold spectralRange
  rw [spectralMax_add_smul_one hA c, spectralMin_add_smul_one hA c]
  ring

lemma spectralRange_sub_smul_one [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    spectralRange (A - (c : ℂ) • (1 : H →L[ℂ] H)) = spectralRange A := by
  unfold spectralRange
  rw [spectralMax_sub_smul_one hA c, spectralMin_sub_smul_one hA c]
  ring

lemma spectralMax_neg {A : H →L[ℂ] H} (_hA : IsSelfAdjoint A) :
    spectralMax (-A) = -spectralMin A := by
  unfold spectralMax spectralMin
  rw [spectrum_real_neg, Set.image_neg_eq_neg, Real.sSup_neg]

lemma spectralMin_neg {A : H →L[ℂ] H} (_hA : IsSelfAdjoint A) :
    spectralMin (-A) = -spectralMax A := by
  unfold spectralMax spectralMin
  rw [spectrum_real_neg, Set.image_neg_eq_neg, Real.sInf_neg]

lemma spectralRange_neg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralRange (-A) = spectralRange A := by
  unfold spectralRange
  rw [spectralMax_neg hA, spectralMin_neg hA]
  ring

lemma spectralMax_smul_of_nonneg [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 ≤ c) :
    spectralMax ((c : ℂ) • A) = c * spectralMax A := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [Complex.ofReal_zero, zero_smul, zero_mul]
    unfold spectralMax
    rw [spectrum.zero_eq]
    simp
  · unfold spectralMax
    rw [spectrum_real_smul_of_pos A hpos]
    have hne := spectrum_real_nonempty hA
    have hbdd := spectrum_real_bddAbove hA
    have hbdd' : BddAbove ((c * ·) '' spectrum ℝ A) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨c * M, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM hr) hc
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hc
    · rw [← le_div_iff₀' hpos]
      refine csSup_le hne fun r hr ↦ ?_
      rw [le_div_iff₀' hpos]
      exact le_csSup hbdd' ⟨r, hr, rfl⟩

lemma spectralMin_smul_of_nonneg [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 ≤ c) :
    spectralMin ((c : ℂ) • A) = c * spectralMin A := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [Complex.ofReal_zero, zero_smul, zero_mul]
    unfold spectralMin
    rw [spectrum.zero_eq]
    simp
  · unfold spectralMin
    rw [spectrum_real_smul_of_pos A hpos]
    have hne := spectrum_real_nonempty hA
    have hbdd := spectrum_real_bddBelow hA
    have hbdd' : BddBelow ((c * ·) '' spectrum ℝ A) := by
      obtain ⟨m, hm⟩ := hbdd
      refine ⟨c * m, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (hm hr) hc
    apply le_antisymm
    · rw [← div_le_iff₀' hpos]
      refine le_csInf hne fun r hr ↦ ?_
      rw [div_le_iff₀' hpos]
      exact csInf_le hbdd' ⟨r, hr, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hr) hc

lemma spectralRange_smul_of_nonneg [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 ≤ c) :
    spectralRange ((c : ℂ) • A) = c * spectralRange A := by
  unfold spectralRange
  rw [spectralMax_smul_of_nonneg hA hc, spectralMin_smul_of_nonneg hA hc]
  ring

/-- Helper: `isSelfAdjoint` for `A + c • 1` with real `c`. -/
lemma isSelfAdjoint_add_real_smul_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint (A + (c : ℂ) • (1 : H →L[ℂ] H)) := by
  refine hA.add ?_
  rw [isSelfAdjoint_iff, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

lemma isSelfAdjoint_sub_real_smul_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint (A - (c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
  exact isSelfAdjoint_add_real_smul_one hA (-c)

/-- For any bounded self-adjoint operator on a nontrivial complex Hilbert space, the supremum of
the real spectrum equals the supremum of the Rayleigh quotient. -/
theorem spectralMax_eq_iSup_rayleighQuotient [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    spectralMax A = ⨆ x : {x : H // x ≠ 0}, A.rayleighQuotient x := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have : Nonempty {x : H // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  let c : ℝ := ‖A‖ + 1
  let B : H →L[ℂ] H := A + (c : ℂ) • (1 : H →L[ℂ] H)
  have hB : IsSelfAdjoint B := isSelfAdjoint_add_real_smul_one hA c
  have hBsym : (B : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  have hB_ray_pos : ∀ x : {x : H // x ≠ 0}, 0 ≤ B.rayleighQuotient x := by
    intro x
    rw [rayleighQuotient_add_real_smul_one A c x.2]
    have h := neg_abs_le (A.rayleighQuotient x)
    have h2 := A.rayleighQuotient_le_norm x
    linarith
  have hB_min_pos : 0 ≤ spectralMin B := by
    rw [spectralMin_add_smul_one hA c]
    linarith [neg_spectralMin_le_norm hA]
  have hB_max_eq_norm : spectralMax B = ‖B‖ := by
    rw [norm_eq_max_abs_spectralMax_spectralMin hB]
    have hle := spectralMin_le_spectralMax hB
    rw [abs_of_nonneg (hB_min_pos.trans hle), abs_of_nonneg hB_min_pos, max_eq_left hle]
  have hnorm_eq : ‖B‖ = ⨆ x : {x : H // x ≠ 0}, B.rayleighQuotient x := by
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient B hBsym]
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
        exact (hB_ray_pos ⟨x₀, hx₀⟩).trans
          (le_ciSup (bddAbove_rayleighQuotient_subtype B) ⟨x₀, hx₀⟩)
      · rw [abs_of_nonneg (hB_ray_pos ⟨x, hx⟩)]
        exact le_ciSup (bddAbove_rayleighQuotient_subtype B) ⟨x, hx⟩
    · refine ciSup_le fun x ↦ ?_
      rw [← abs_of_nonneg (hB_ray_pos x)]
      exact le_ciSup (ContinuousLinearMap.bddAbove_rayleighQuotient B) x.1
  have hshift_sup : (⨆ x : {x : H // x ≠ 0}, B.rayleighQuotient x) =
      (⨆ x : {x : H // x ≠ 0}, A.rayleighQuotient x) + c := by
    have hfun : (fun x : {x : H // x ≠ 0} ↦ B.rayleighQuotient x) =
        fun x : {x : H // x ≠ 0} ↦ A.rayleighQuotient x + c := by
      ext x
      exact rayleighQuotient_add_real_smul_one A c x.2
    rw [hfun]
    have hbdd_shift : BddAbove (Set.range fun y : {x : H // x ≠ 0} ↦ A.rayleighQuotient y + c) := by
      refine ⟨‖A‖ + c, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact add_le_add_left ((le_abs_self _).trans (A.rayleighQuotient_le_norm y)) c
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      exact add_le_add_left (le_ciSup (bddAbove_rayleighQuotient_subtype A) x) c
    · rw [← le_sub_iff_add_le]
      refine ciSup_le fun x ↦ ?_
      rw [le_sub_iff_add_le]
      exact le_ciSup hbdd_shift x
  have hmaxB := spectralMax_add_smul_one hA c
  linarith [hB_max_eq_norm, hnorm_eq, hshift_sup, hmaxB]

/-- For any bounded self-adjoint operator on a nontrivial complex Hilbert space, the infimum of
the real spectrum equals the infimum of the Rayleigh quotient. -/
theorem spectralMin_eq_iInf_rayleighQuotient [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    spectralMin A = ⨅ x : {x : H // x ≠ 0}, A.rayleighQuotient x := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have : Nonempty {x : H // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  have h1 := spectralMax_eq_iSup_rayleighQuotient hA.neg
  rw [spectralMax_neg hA] at h1
  have hneg : (⨆ x : {x : H // x ≠ 0}, (-A).rayleighQuotient x) =
      -(⨅ x : {x : H // x ≠ 0}, A.rayleighQuotient x) := by
    have hfun : (fun x : {x : H // x ≠ 0} ↦ (-A).rayleighQuotient x) =
        fun x : {x : H // x ≠ 0} ↦ -(A.rayleighQuotient x) := by
      ext x
      exact ContinuousLinearMap.rayleighQuotient_neg_apply A x.1
    rw [hfun, iSup, iInf]
    have hrange : (Set.range fun x : {x : H // x ≠ 0} ↦ -A.rayleighQuotient x) =
        -(Set.range fun x : {x : H // x ≠ 0} ↦ A.rayleighQuotient x) := by
      ext r
      simp [Set.mem_neg, neg_eq_iff_eq_neg]
    rw [hrange, Real.sSup_neg]
  linarith

lemma rayleighQuotient_le_spectralMax [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {x : H} (hx : x ≠ 0) : A.rayleighQuotient x ≤ spectralMax A := by
  rw [spectralMax_eq_iSup_rayleighQuotient hA]
  exact le_ciSup (bddAbove_rayleighQuotient_subtype A) ⟨x, hx⟩

lemma spectralMin_le_rayleighQuotient [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {x : H} (hx : x ≠ 0) : spectralMin A ≤ A.rayleighQuotient x := by
  rw [spectralMin_eq_iInf_rayleighQuotient hA]
  exact ciInf_le (bddBelow_rayleighQuotient_subtype A) ⟨x, hx⟩

lemma re_inner_le_spectralMax_mul_sq [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (x : H) : RCLike.re ⟪A x, x⟫_ℂ ≤ spectralMax A * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h := rayleighQuotient_le_spectralMax hA hx
    rwa [ContinuousLinearMap.rayleighQuotient, div_le_iff₀ hpos] at h

lemma spectralMin_mul_sq_le_re_inner [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (x : H) : spectralMin A * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h := spectralMin_le_rayleighQuotient hA hx
    rwa [ContinuousLinearMap.rayleighQuotient, le_div_iff₀ hpos] at h

/-- On a finite-dimensional nontrivial complex Hilbert space, `spectralMax A` is literally an
eigenvalue of `A`. -/
theorem hasEigenvalue_spectralMax [FiniteDimensional ℂ H] [Nontrivial H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Module.End.HasEigenvalue (A : H →ₗ[ℂ] H) (spectralMax A : ℂ) := by
  rw [spectralMax_eq_iSup_rayleighQuotient hA]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  exact hsym.hasEigenvalue_iSup_of_finiteDimensional

/-- On a finite-dimensional nontrivial complex Hilbert space, `spectralMin A` is literally an
eigenvalue of `A`. -/
theorem hasEigenvalue_spectralMin [FiniteDimensional ℂ H] [Nontrivial H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Module.End.HasEigenvalue (A : H →ₗ[ℂ] H) (spectralMin A : ℂ) := by
  rw [spectralMin_eq_iInf_rayleighQuotient hA]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  exact hsym.hasEigenvalue_iInf_of_finiteDimensional

/-- Unitary conjugation preserves the real spectrum of a bounded operator. -/
lemma spectrum_real_conj_unitary (A : H →L[ℂ] H) (U : unitary (H →L[ℂ] H)) :
    spectrum ℝ ((star U : H →L[ℂ] H) ∘L A ∘L (U : H →L[ℂ] H)) = spectrum ℝ A := by
  let e : (H →L[ℂ] H) ≃ₐ[ℝ] (H →L[ℂ] H) :=
    (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (star U)).toAlgEquiv.restrictScalars ℝ
  have heq : (star U : H →L[ℂ] H) ∘L A ∘L (U : H →L[ℂ] H) = e A := by
    ext x
    simp [e, Unitary.conjStarAlgAut_apply, ContinuousLinearMap.mul_def]
  rw [heq]
  exact AlgEquiv.spectrum_eq e A

lemma spectralMax_conj_unitary (A : H →L[ℂ] H) (U : unitary (H →L[ℂ] H)) :
    spectralMax ((star U : H →L[ℂ] H) ∘L A ∘L (U : H →L[ℂ] H)) = spectralMax A := by
  unfold spectralMax
  rw [spectrum_real_conj_unitary]

lemma spectralMin_conj_unitary (A : H →L[ℂ] H) (U : unitary (H →L[ℂ] H)) :
    spectralMin ((star U : H →L[ℂ] H) ∘L A ∘L (U : H →L[ℂ] H)) = spectralMin A := by
  unfold spectralMin
  rw [spectrum_real_conj_unitary]

lemma spectralRange_conj_unitary (A : H →L[ℂ] H) (U : unitary (H →L[ℂ] H)) :
    spectralRange ((star U : H →L[ℂ] H) ∘L A ∘L (U : H →L[ℂ] H)) = spectralRange A := by
  unfold spectralRange
  rw [spectralMax_conj_unitary, spectralMin_conj_unitary]

end SpectralAPI

section GeneralSpectralBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Half the spectral range of a bounded self-adjoint operator is bounded above by its operator
norm (`main.tex:155`): `Δ / 2 ≤ ‖H‖`. -/
theorem half_spectralRange_le_norm [Nontrivial H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (1 / 2 : ℝ) * spectralRange A ≤ ‖A‖ := by
  unfold spectralRange
  linarith [spectralMax_le_norm hA, neg_spectralMin_le_norm hA]

/-- The operator norm of any unitary operator on a Hilbert space is at most `1`. -/
private lemma norm_coe_unitary_le_one (U : unitary (H →L[ℂ] H)) : ‖(U : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [Unitary.norm_map, one_mul]

/-- The operator norm of any linear combination of unitaries is bounded above by its 1-norm. -/
theorem norm_le_lcuOneNorm {ι : Type*} [Fintype ι] {A : H →L[ℂ] H}
    {c : ι → ℂ} {U : ι → unitary (H →L[ℂ] H)}
    (hLCU : ∑ k, c k • (U k : H →L[ℂ] H) = A) :
    ‖A‖ ≤ lcuOneNorm c := by
  rw [← hLCU]
  calc ‖∑ k, c k • (U k : H →L[ℂ] H)‖
      ≤ ∑ k, ‖c k • (U k : H →L[ℂ] H)‖ := norm_sum_le _ _
    _ = ∑ k, ‖c k‖ * ‖(U k : H →L[ℂ] H)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
    _ ≤ ∑ k, ‖c k‖ * 1 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_coe_unitary_le_one (U k)) (norm_nonneg _)
    _ = lcuOneNorm c := by simp [lcuOneNorm]

/-- **Theorem 1 (General spectral bound, `thm:GeneralSpectralBound`, `main.tex:99-106`)**:
For any bounded Hermitian operator `A` on a nontrivial complex Hilbert space, every LCU
decomposition `A = ∑ k, c k • U k` satisfies `(1 / 2) * Δ ≤ λ`, where `Δ = E_max - E_min` is the
spectral range and `λ = ∑ k, ‖c k‖` is the 1-norm. -/
theorem general_spectral_bound [Nontrivial H] {ι : Type*} [Fintype ι] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {c : ι → ℂ} {U : ι → unitary (H →L[ℂ] H)}
    (hLCU : ∑ k, c k • (U k : H →L[ℂ] H) = A) :
    (1 / 2 : ℝ) * spectralRange A ≤ lcuOneNorm c :=
  (half_spectralRange_le_norm hA).trans (norm_le_lcuOneNorm hLCU)

/-- Shift-invariant strengthening of Theorem 1: if `A = c₀ • 1 + ∑ k, c k • U k` (allowing an
arbitrary real identity shift excluded from the 1-norm), then `(1 / 2) * Δ(A) ≤ ∑ k, ‖c k‖`. -/
theorem general_spectral_bound_shift_invariant [Nontrivial H] {ι : Type*} [Fintype ι]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c₀ : ℝ) {c : ι → ℂ}
    {U : ι → unitary (H →L[ℂ] H)}
    (hLCU : (c₀ : ℂ) • (1 : H →L[ℂ] H) + ∑ k, c k • (U k : H →L[ℂ] H) = A) :
    (1 / 2 : ℝ) * spectralRange A ≤ lcuOneNorm c := by
  have hsub : ∑ k, c k • (U k : H →L[ℂ] H) = A - (c₀ : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← hLCU, add_sub_cancel_left]
  rw [← spectralRange_sub_smul_one hA c₀]
  exact general_spectral_bound (isSelfAdjoint_sub_real_smul_one hA c₀) hsub

/-- Every bounded self-adjoint operator `A` with `‖A‖ ≤ α` admits a 2-unitary LCU decomposition
whose 1-norm equals `α`. -/
theorem exists_two_unitary_lcu_of_norm_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {α : ℝ}
    (hα : ‖A‖ ≤ α) :
    ∃ (c : Fin 2 → ℂ) (U : Fin 2 → unitary (H →L[ℂ] H)),
      (∑ k, c k • (U k : H →L[ℂ] H) = A) ∧ lcuOneNorm c = α := by
  have hα0 : 0 ≤ α := (norm_nonneg A).trans hα
  rcases eq_or_lt_of_le hα0 with rfl | hpos
  · have hA0 : A = 0 := norm_le_zero_iff.mp hα
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_, ?_⟩
    · simp [hA0]
    · simp [lcuOneNorm]
  · let a : H →L[ℂ] H := ((α⁻¹ : ℝ) : ℂ) • A
    have ha_sa : IsSelfAdjoint a := by
      rw [isSelfAdjoint_iff, star_smul, hA.star_eq, Complex.star_def, Complex.conj_ofReal]
    have ha_norm : ‖a‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα0)]
      exact (mul_le_mul_of_nonneg_left hα (inv_nonneg.mpr hα0)).trans_eq
        (inv_mul_cancel₀ (ne_of_gt hpos))
    let u : unitary (H →L[ℂ] H) := selfAdjoint.unitarySelfAddISMul ⟨a, ha_sa⟩ ha_norm
    refine ⟨fun _ ↦ ((α / 2 : ℝ) : ℂ), ![u, star u], ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hreal : (u : H →L[ℂ] H) + (star u : H →L[ℂ] H) = (2 : ℂ) • a := by
        have hr := selfAdjoint.realPart_unitarySelfAddISMul
          (⟨a, ha_sa⟩ : selfAdjoint (H →L[ℂ] H)) ha_norm
        have hcoe : (⅟2 : ℝ) • ((u : H →L[ℂ] H) + star (u : H →L[ℂ] H)) = a := by
          simpa [realPart_apply_coe] using congrArg Subtype.val hr
        calc (u : H →L[ℂ] H) + (star u : H →L[ℂ] H)
            = (2 : ℝ) • ((⅟2 : ℝ) • ((u : H →L[ℂ] H) + star (u : H →L[ℂ] H))) := by
                rw [smul_smul, mul_invOf_self, one_smul]
          _ = (2 : ℝ) • a := by rw [hcoe]
          _ = (2 : ℂ) • a := by norm_cast
      calc ((α / 2 : ℝ) : ℂ) • (u : H →L[ℂ] H) + ((α / 2 : ℝ) : ℂ) • (star u : H →L[ℂ] H)
          = ((α / 2 : ℝ) : ℂ) • ((u : H →L[ℂ] H) + (star u : H →L[ℂ] H)) := by rw [smul_add]
        _ = ((α / 2 : ℝ) : ℂ) • ((2 : ℂ) • a) := by rw [hreal]
        _ = (((α / 2 : ℝ) : ℂ) * (2 : ℂ) * ((α⁻¹ : ℝ) : ℂ)) • A := by
            simp only [a, smul_smul, mul_assoc]
        _ = (1 : ℂ) • A := by
            congr 1
            have h1 : (α / 2 : ℝ) * 2 * α⁻¹ = 1 := by
              field_simp [ne_of_gt hpos]
            exact_mod_cast h1
        _ = A := one_smul ℂ A
    · unfold lcuOneNorm
      rw [Fin.sum_univ_two]
      simp only [Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hα0 (by norm_num : (0 : ℝ) ≤ 2))]
      ring

/-- Shifting a bounded self-adjoint operator by its spectral midpoint `(E_max + E_min) / 2` makes
its operator norm equal to `Δ / 2`, so it admits a 2-unitary LCU saturating Theorem 1. -/
theorem exists_optimal_shift_two_unitary_lcu [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    let m : ℝ := (spectralMax A + spectralMin A) / 2
    let A' : H →L[ℂ] H := A - (m : ℂ) • (1 : H →L[ℂ] H)
    ‖A'‖ = (1 / 2 : ℝ) * spectralRange A ∧
      ∃ (c : Fin 2 → ℂ) (U : Fin 2 → unitary (H →L[ℂ] H)),
        (∑ k, c k • (U k : H →L[ℂ] H) = A') ∧
          lcuOneNorm c = (1 / 2 : ℝ) * spectralRange A := by
  intro m A'
  have hA' : IsSelfAdjoint A' := isSelfAdjoint_sub_real_smul_one hA m
  have hnorm : ‖A'‖ = (1 / 2 : ℝ) * spectralRange A := by
    rw [norm_eq_max_abs_spectralMax_spectralMin hA', spectralMax_sub_smul_one hA m,
      spectralMin_sub_smul_one hA m]
    have h1 : spectralMax A - m = (1 / 2 : ℝ) * spectralRange A := by
      unfold spectralRange; dsimp [m]; ring
    have h2 : spectralMin A - m = -((1 / 2 : ℝ) * spectralRange A) := by
      unfold spectralRange; dsimp [m]; ring
    rw [h1, h2, abs_neg, max_self, abs_of_nonneg]
    exact mul_nonneg (by norm_num) (spectralRange_nonneg hA)
  exact ⟨hnorm, exists_two_unitary_lcu_of_norm_le hA' (le_of_eq hnorm)⟩

end GeneralSpectralBound

section QPEOracleRescaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section II (Hamiltonian Evolution Oracle rescaling, `main.tex:135-138`)**:
Rescaling `H' = c₁ • H + c₂ • 1` with `c₁ = 2π / Δ` and `c₂ = -(2π / Δ) E_min` maps the real
spectrum of `H` into `[0, 2π]` with extremal points `0` and `2π`. -/
theorem hamiltonianEvolution_rescaled_spectrum_subset [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hΔ : 0 < spectralRange A) :
    let c₁ : ℝ := 2 * Real.pi / spectralRange A
    let c₂ : ℝ := -(2 * Real.pi / spectralRange A) * spectralMin A
    let A' : H →L[ℂ] H := (c₁ : ℂ) • A + (c₂ : ℂ) • (1 : H →L[ℂ] H)
    spectrum ℝ A' ⊆ Set.Icc 0 (2 * Real.pi) ∧
      spectralMin A' = 0 ∧ spectralMax A' = 2 * Real.pi := by
  intro c₁ c₂ A'
  have hc₁ : 0 < c₁ := div_pos (by positivity) hΔ
  have hc₁_nn : 0 ≤ c₁ := le_of_lt hc₁
  have hsmul_sa : IsSelfAdjoint ((c₁ : ℂ) • A) := by
    rw [isSelfAdjoint_iff, star_smul, hA.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hA'_sa : IsSelfAdjoint A' := isSelfAdjoint_add_real_smul_one hsmul_sa c₂
  have hmin : spectralMin A' = 0 := by
    rw [spectralMin_add_smul_one hsmul_sa c₂, spectralMin_smul_of_nonneg hA hc₁_nn]
    dsimp [c₁, c₂]
    ring
  have hmax : spectralMax A' = 2 * Real.pi := by
    rw [spectralMax_add_smul_one hsmul_sa c₂, spectralMax_smul_of_nonneg hA hc₁_nn]
    dsimp [c₁, c₂]
    have hsub : spectralMax A - spectralMin A = spectralRange A := rfl
    have hΔ0 : spectralRange A ≠ 0 := ne_of_gt hΔ
    calc 2 * Real.pi / spectralRange A * spectralMax A +
            -(2 * Real.pi / spectralRange A) * spectralMin A
        = (2 * Real.pi / spectralRange A) * (spectralMax A - spectralMin A) := by ring
      _ = (2 * Real.pi / spectralRange A) * spectralRange A := by rw [hsub]
      _ = 2 * Real.pi := div_mul_cancel₀ _ hΔ0
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, hmin, hmax⟩
  · rw [← hmin]; exact spectralMin_le_of_mem_spectrum hA'_sa hr
  · rw [← hmax]; exact le_spectralMax_of_mem_spectrum hA'_sa hr

/-- Outer-enclosure rescaling for approximate spectral bounds `Ẽ_min ≤ E_min` and
`E_max ≤ Ẽ_max` (repairing the reversed lower-bound inequality in `main.tex:138`): the rescaled
spectrum lies in `[0, 2π]`. -/
theorem hamiltonianEvolution_approx_rescaled_spectrum_subset [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {eMin eMax : ℝ}
    (hlo : eMin ≤ spectralMin A) (hhi : spectralMax A ≤ eMax) (hlt : eMin < eMax) :
    let Δt : ℝ := eMax - eMin
    let c₁ : ℝ := 2 * Real.pi / Δt
    let c₂ : ℝ := -(2 * Real.pi / Δt) * eMin
    let A' : H →L[ℂ] H := (c₁ : ℂ) • A + (c₂ : ℂ) • (1 : H →L[ℂ] H)
    spectrum ℝ A' ⊆ Set.Icc 0 (2 * Real.pi) := by
  intro Δt c₁ c₂ A' r hr
  have hΔt : 0 < Δt := sub_pos.mpr hlt
  have hc₁ : 0 < c₁ := div_pos (by positivity) hΔt
  have hc₁_nn : 0 ≤ c₁ := le_of_lt hc₁
  have hsmul_sa : IsSelfAdjoint ((c₁ : ℂ) • A) := by
    rw [isSelfAdjoint_iff, star_smul, hA.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hA'_sa : IsSelfAdjoint A' := isSelfAdjoint_add_real_smul_one hsmul_sa c₂
  have hmin_ge : 0 ≤ spectralMin A' := by
    rw [spectralMin_add_smul_one hsmul_sa c₂, spectralMin_smul_of_nonneg hA hc₁_nn]
    dsimp [c₁, c₂]
    have : 0 ≤ c₁ * (spectralMin A - eMin) := mul_nonneg hc₁_nn (sub_nonneg.mpr hlo)
    linarith
  have hmax_le : spectralMax A' ≤ 2 * Real.pi := by
    rw [spectralMax_add_smul_one hsmul_sa c₂, spectralMax_smul_of_nonneg hA hc₁_nn]
    have h1 : c₁ * spectralMax A + c₂ = c₁ * (spectralMax A - eMin) := by
      dsimp [c₁, c₂]; ring
    rw [h1]
    calc c₁ * (spectralMax A - eMin)
        ≤ c₁ * (eMax - eMin) := mul_le_mul_of_nonneg_left (sub_le_sub_right hhi eMin) hc₁_nn
      _ = 2 * Real.pi := div_mul_cancel₀ _ (ne_of_gt hΔt)
  exact ⟨hmin_ge.trans (spectralMin_le_of_mem_spectrum hA'_sa hr),
    (le_spectralMax_of_mem_spectrum hA'_sa hr).trans hmax_le⟩

/-- Counterexample to the reversed inequality `E_min ≤ Ẽ_min` stated in prose at `main.tex:138`:
taking `A = 0` on `ℂ` (so `E_min = E_max = 0`), `Ẽ_min = 1`, `Ẽ_max = 2` satisfies
`E_min ≤ Ẽ_min` and `E_max ≤ Ẽ_max`, yet the rescaled operator `(2π / (Ẽ_max - Ẽ_min)) A -
(2π / (Ẽ_max - Ẽ_min)) Ẽ_min • 1` has eigenvalue `-2π ∉ [0, 2π]`. -/
theorem hamiltonianEvolution_reversed_bound_counterexample :
    let A : ℂ →L[ℂ] ℂ := 0
    let eMin : ℝ := 1
    let eMax : ℝ := 2
    let c₁ : ℝ := 2 * Real.pi / (eMax - eMin)
    let c₂ : ℝ := -(2 * Real.pi / (eMax - eMin)) * eMin
    let A' : ℂ →L[ℂ] ℂ := (c₁ : ℂ) • A + (c₂ : ℂ) • (1 : ℂ →L[ℂ] ℂ)
    IsSelfAdjoint A ∧ spectralMin A ≤ eMin ∧ spectralMax A ≤ eMax ∧ eMin < eMax ∧
      ∃ r ∈ spectrum ℝ A', r ∉ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have h0_sa : IsSelfAdjoint (0 : ℂ →L[ℂ] ℂ) := IsSelfAdjoint.zero _
  have hspec0 : spectrum ℝ (0 : ℂ →L[ℂ] ℂ) = {0} := spectrum.zero_eq
  have hmin0 : spectralMin (0 : ℂ →L[ℂ] ℂ) = 0 := by
    unfold spectralMin; rw [hspec0]; simp
  have hmax0 : spectralMax (0 : ℂ →L[ℂ] ℂ) = 0 := by
    unfold spectralMax; rw [hspec0]; simp
  refine ⟨h0_sa, by linarith, by linarith, by norm_num, -(2 * Real.pi), ?_, ?_⟩
  · have hc₂ : -(2 * Real.pi / ((2 : ℝ) - 1)) * 1 = -(2 * Real.pi) := by ring
    have hA' : ((2 * Real.pi / ((2 : ℝ) - 1) : ℝ) : ℂ) • (0 : ℂ →L[ℂ] ℂ) +
        ((-(2 * Real.pi / ((2 : ℝ) - 1)) * 1 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) =
        (0 : ℂ →L[ℂ] ℂ) + ((-(2 * Real.pi) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
      rw [hc₂, smul_zero]
    rw [hA', spectrum_real_add_smul_one, hspec0]
    exact ⟨0, rfl, by ring⟩
  · intro hmem
    linarith [hmem.1, Real.pi_pos]

/-- **Section II (Block-encoding spectral enclosure, `main.tex:152`)**:
For any LCU decomposition of a bounded Hermitian operator `A` with positive 1-norm `λ > 0`, the
rescaled operator `A / λ` has its entire real spectrum inside `[-1, 1]`. -/
theorem blockEncoding_rescaled_spectrum_subset {ι : Type*} [Fintype ι]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {c : ι → ℂ} {U : ι → unitary (H →L[ℂ] H)}
    (hLCU : ∑ k, c k • (U k : H →L[ℂ] H) = A) (hpos : 0 < lcuOneNorm c) :
    spectrum ℝ (((lcuOneNorm c)⁻¹ : ℝ) • A) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro r hr
  have hinv_pos : 0 < (lcuOneNorm c)⁻¹ := inv_pos.mpr hpos
  have hinv_nn : 0 ≤ (lcuOneNorm c)⁻¹ := le_of_lt hinv_pos
  have hsmul_sa : IsSelfAdjoint ((((lcuOneNorm c)⁻¹ : ℝ) : ℂ) • A) := by
    rw [isSelfAdjoint_iff, star_smul, hA.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hr' : r ∈ spectrum ℝ ((((lcuOneNorm c)⁻¹ : ℝ) : ℂ) • A) := hr
  have habs : |r| ≤ ‖(((lcuOneNorm c)⁻¹ : ℝ) : ℂ) • A‖ :=
    abs_le_norm_of_mem_spectrum hsmul_sa hr'
  have hnorm_le : ‖(((lcuOneNorm c)⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hinv_nn]
    exact (mul_le_mul_of_nonneg_left (norm_le_lcuOneNorm hLCU) hinv_nn).trans_eq
      (inv_mul_cancel₀ (ne_of_gt hpos))
  exact abs_le.mp (habs.trans hnorm_le)

end QPEOracleRescaling

section IncoherentBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Weyl / Rayleigh subadditivity for the maximal spectral point of a sum of two bounded
self-adjoint operators. -/
theorem spectralMax_add_le [Nontrivial H] {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    spectralMax (A + B) ≤ spectralMax A + spectralMax B := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have : Nonempty {x : H // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  rw [spectralMax_eq_iSup_rayleighQuotient (hA.add hB)]
  refine ciSup_le fun x ↦ ?_
  rw [ContinuousLinearMap.rayleighQuotient_add]
  exact add_le_add (rayleighQuotient_le_spectralMax hA x.2)
    (rayleighQuotient_le_spectralMax hB x.2)

/-- Weyl / Rayleigh superadditivity for the minimal spectral point of a sum of two bounded
self-adjoint operators. -/
theorem le_spectralMin_add [Nontrivial H] {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    spectralMin A + spectralMin B ≤ spectralMin (A + B) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have : Nonempty {x : H // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  rw [spectralMin_eq_iInf_rayleighQuotient (hA.add hB)]
  refine le_ciInf fun x ↦ ?_
  rw [ContinuousLinearMap.rayleighQuotient_add]
  exact add_le_add (spectralMin_le_rayleighQuotient hA x.2)
    (spectralMin_le_rayleighQuotient hB x.2)

/-- Subadditivity of the spectral range under addition of two bounded self-adjoint operators. -/
theorem spectralRange_add_le [Nontrivial H] {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    spectralRange (A + B) ≤ spectralRange A + spectralRange B := by
  unfold spectralRange
  linarith [spectralMax_add_le hA hB, le_spectralMin_add hA hB]

/-- **Appendix A.1 (Incoherent spectral bound, `incoherent_bound`, `main.tex:417`, Eq. (A.1))**:
For any finite sum `H = ∑ i ∈ s, A i` of bounded Hermitian operators on a nontrivial complex
Hilbert space, half the spectral range of `H` is bounded above by the sum of half the spectral
ranges of the summands: `(1 / 2) * Δ(∑ i ∈ s, A i) ≤ ∑ i ∈ s, (1 / 2) * Δ(A i)`. -/
theorem incoherent_spectral_bound [Nontrivial H] {ι : Type*} (s : Finset ι)
    (A : ι → H →L[ℂ] H) (hA : ∀ i ∈ s, IsSelfAdjoint (A i)) :
    (1 / 2 : ℝ) * spectralRange (∑ i ∈ s, A i) ≤
      ∑ i ∈ s, (1 / 2 : ℝ) * spectralRange (A i) := by
  classical
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  induction s using Finset.induction_on with
  | empty => simp [spectralRange_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hAa : IsSelfAdjoint (A a) := hA a (Finset.mem_insert_self a t)
    have hAt : ∀ i ∈ t, IsSelfAdjoint (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hsum_sa : IsSelfAdjoint (∑ i ∈ t, A i) := isSelfAdjoint_sum t hAt
    exact (spectralRange_add_le hAa hsum_sa).trans (add_le_add le_rfl (ih hAt))

end IncoherentBound

end Papers.arxiv_2403_04737

end

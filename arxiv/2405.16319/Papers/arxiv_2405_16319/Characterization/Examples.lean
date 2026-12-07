module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Bergman.MaxDiscPrelim
public import Papers.arxiv_2405_16319.Characterization.BergmanLike
public import Papers.arxiv_2405_16319.Reformulation.CoeffIdentity

import Papers.arxiv_2405_16319.Characterization.DiagonalPairs
import Papers.arxiv_2405_16319.DirectPassage.PolynomialMultipliers
import Papers.arxiv_2405_16319.HolomorphicDomains
import Papers.arxiv_2405_16319.NecessaryConditions

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Bergman-Like Complete Pick Examples, Cubic Counterexample, and Diagonal Schur Tails

This module formalizes the concrete Bergman-like characterizations, counterexamples, and diagonal
Schur-tail equivalence from McCullough and Tsikalas, *"The complete Pick property for pairs of
kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under standard Lean axioms:

1. **Product Bergman-like characterization**:
   `prodBergmanKernel_isCompletePickPair_tfae` and
   `prodBergmanKernel_isCompletePickPair_iff_isContractiveMultiplier`.
2. **Ball Bergman-like characterization**:
   `ballBergmanKernel_isCompletePickPair_tfae` and
   `ballBergmanKernel_isCompletePickPair_iff_isContractiveMultiplier`.
3. **Positivity conditions are necessary but not sufficient** (Proposition 7.4 (necbutnotsuf),
   Eq. (7.3) (somewhatbetternec)):
   `not_isCompletePickPair_cubicCounterKernel_szegoThreeFinOne`,
   `exists_diagHolomorphic_posSemidef_quotients_not_isCompletePickPair`, and
   `posSemidef_div_of_isMultInvariant_cubicCounterKernel_szegoThreeFinOne`.
4. **Diagonal equivalence of iterated Schur complements and Bergman tails**:
   `iterCoeffSchur_diag_eq`, `iterCoeffKernel_diag_eq_sub_sum`,
   `iterCoeffKernel_diag_eq_iterSubSeqKernel_id`, and
   `bergman_isCompletePickPair_iff_forall_tail_div_posSemidef`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Example 6.6 (finallyanex) (lines 2279–2337): `prodBergmanKernel_isCompletePickPair_tfae`,
  `prodBergmanKernel_isCompletePickPair_iff_isContractiveMultiplier`.
* Example 6.8 (finallyanex2) (lines 2338–2368): `ballBergmanKernel_isCompletePickPair_tfae`,
  `ballBergmanKernel_isCompletePickPair_iff_isContractiveMultiplier`.
* Proposition 7.4 (necbutnotsuf), Eq. (7.3) (somewhatbetternec) (lines 2477–2514):
  `not_isCompletePickPair_cubicCounterKernel_szegoThreeFinOne`,
  `exists_diagHolomorphic_posSemidef_quotients_not_isCompletePickPair`,
  `posSemidef_div_of_isMultInvariant_cubicCounterKernel_szegoThreeFinOne`.
* Remark 8.11 (twokeys) (lines 2820–2826): `iterCoeffSchur_diag_eq`,
  `iterCoeffKernel_diag_eq_sub_sum`, `iterCoeffKernel_diag_eq_iterSubSeqKernel_id`,
  `bergman_isCompletePickPair_iff_forall_tail_div_posSemidef`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Product and Ball Bergman-Like Characterizations -/

section BergmanLikeCharacterizations

variable {g : ℕ}

private lemma posSemidef_ofReal_mul {ι : Type*} {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hM : M.PosSemidef) : Matrix.PosSemidef fun i j ↦ (c : ℂ) * M i j := by
  have heq : (fun i j ↦ (c : ℂ) * M i j) = c • M := by
    ext i j; simp [Matrix.smul_apply, Complex.real_smul]
  exact heq ▸ hM.smul hc

private lemma restrict_isNormalizedDiagHolomorphicKernelOn {Ω₁ Ω₂ : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω₁ k kc)
    (hopen : IsOpen Ω₂) (hconn : IsPreconnected Ω₂) (h0 : (0 : Fin g → ℂ) ∈ Ω₂)
    (hsub : Ω₂ ⊆ Ω₁) : IsNormalizedDiagHolomorphicKernelOn Ω₂ k kc := by
  rw [isNormalizedDiagHolomorphicKernelOn_iff, isDiagHolomorphicKernelOn_iff_diagConvDomain]
  exact ⟨⟨hopen, hconn, h0, hk.isDiagHolomorphicKernelOn.coeff_pos,
    hsub.trans hk.isDiagHolomorphicKernelOn.subset_diagConvDomain,
    fun z hz w hw ↦ hk.isDiagHolomorphicKernelOn.eq_diagSeriesKernel (hsub hz) (hsub hw)⟩,
    hk.coeff_zero⟩

private lemma one_sub_weighted_sum_ne_zero {q : Fin g → ℝ} (hq : ∀ i, 0 ≤ q i)
    {z w : Fin g → ℂ} (hz : ∑ i : Fin g, q i * ‖z i‖ ^ 2 < 1)
    (hw : ∑ i : Fin g, q i * ‖w i‖ ^ 2 < 1) :
    1 - ∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i)) ≠ 0 := by
  have hnorm : ‖∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i))‖ < 1 := by
    calc ‖∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i))‖
        ≤ ∑ i : Fin g, ‖(q i : ℂ) * (z i * starRingEnd ℂ (w i))‖ := norm_sum_le _ _
      _ = ∑ i : Fin g, q i * (‖z i‖ * ‖w i‖) := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq i), RCLike.norm_conj]
      _ ≤ ∑ i : Fin g, (q i * ‖z i‖ ^ 2 + q i * ‖w i‖ ^ 2) / 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hq i, sq_nonneg (‖z i‖ - ‖w i‖)]
      _ = ((∑ i : Fin g, q i * ‖z i‖ ^ 2) + ∑ i : Fin g, q i * ‖w i‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ < 1 := by linarith
  exact sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hnorm)

private lemma linearMasterCert_isCompletePickPair_iff {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    {U : Set (Fin g → ℂ)} {S : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hU : diagUnitDomain (masterCertCoeff kc) = U)
    (hS : ∀ z w : Fin g → ℂ, Complex.diagSeriesKernel (masterCertCoeff kc) z w = S z w)
    (hS_ne : ∀ z ∈ U, ∀ w ∈ U, 1 - S z w ≠ 0) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      Ω ⊆ U ∧ Matrix.PosSemidef fun z w : Ω ↦ (1 - S z.1 w.1) * ℓ z.1 w.1 := by
  have hc_pos : 0 < ℓc 0 := hℓ.coeff_pos 0
  have hcp_norm :
      IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
        IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1)
          (fun z w : Ω ↦ ((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1) := by
    have h1 := isCompletePickPair_pos_mul_iff (k := fun z w : Ω ↦ k z.1 w.1)
      (ℓ := fun z w : Ω ↦ ℓ z.1 w.1) one_pos (inv_pos.mpr hc_pos)
    simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_inv] using h1.symm
  rw [hcp_norm]
  constructor
  · intro hcp
    have hΩ_U : Ω ⊆ U := by
      rcases domains_of_isCompletePickPair_normalized hk hℓ.normalize hcp with ⟨h1, h2, -, -, -⟩
      exact h1.trans (h2.trans_eq hU)
    obtain ⟨q, hq_psd, hq_eq⟩ :=
      (isCompletePickPair_iff_exists_posSemidef_mul_masterCertKernel hk hℓ.normalize).mp hcp
    refine ⟨hΩ_U, ?_⟩
    have heq : (fun z w : Ω ↦ (1 - S z.1 w.1) * ℓ z.1 w.1) =
        fun z w : Ω ↦ (ℓc 0 : ℂ) * q z w := by
      ext z w
      have hm := hq_eq z w
      rw [masterCertKernel_apply, hS z.1 w.1] at hm
      have hne := hS_ne z.1 (hΩ_U z.2) w.1 (hΩ_U w.2)
      have hc0 : (ℓc 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have h1 : (1 - S z.1 w.1) * (((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1) = q z w := by
        rw [hm, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      calc (1 - S z.1 w.1) * ℓ z.1 w.1
          = (ℓc 0 : ℂ) * ((1 - S z.1 w.1) * (((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1)) := by
            field_simp [hc0]
        _ = (ℓc 0 : ℂ) * q z w := by rw [h1]
    exact heq ▸ posSemidef_ofReal_mul hc_pos.le hq_psd
  · rintro ⟨hΩ_U, hpsd⟩
    rw [isCompletePickPair_iff_exists_posSemidef_mul_masterCertKernel hk hℓ.normalize]
    refine ⟨fun z w : Ω ↦ ((ℓc 0 : ℂ))⁻¹ * ((1 - S z.1 w.1) * ℓ z.1 w.1), ?_, fun z w ↦ ?_⟩
    · simpa only [Complex.ofReal_inv] using posSemidef_ofReal_mul (inv_nonneg.mpr hc_pos.le) hpsd
    · rw [masterCertKernel_apply, hS z.1 w.1]
      have hne := hS_ne z.1 (hΩ_U z.2) w.1 (hΩ_U w.2)
      field_simp [hne]

/-- Complete characterization of complete Pick pairs `(prodBergmanKernel p, ℓ)` for any (not
necessarily normalized) diagonal holomorphic kernel `ℓ` on a domain `Ω ⊆ 𝔻^g`: equivalence with
complete Carathéodory interpolation, the sub-unit domain inclusion and positivity of
`(1 - ∑ i, p_i z_i conj(w_i)) * ℓ(z, w)`, and positivity of the row-multiplier defect kernel. -/
theorem prodBergmanKernel_isCompletePickPair_tfae {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i)
    {Ω : Set (Fin g → ℂ)} (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    List.TFAE [
      IsCompletePickPair (fun z w : Ω ↦ prodBergmanKernel p z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      IsCompleteCaratheodoryPair (Ω := Ω) (prodBergmanKernel p) ℓ (prodBergmanCoeff p) ℓc,
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < 1} ∧
        Matrix.PosSemidef (fun z w : Ω ↦
          (1 - ∑ i : Fin g, (p i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1),
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < 1} ∧
        (multiplierDefectKernel (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
          (fun z : Ω ↦ prodBergmanRowCLM p z.1)).PosSemidef
    ] := by
  have hk := restrict_isNormalizedDiagHolomorphicKernelOn
    (isNormalizedDiagHolomorphicKernelOn_prodBergmanKernel hp)
    hℓ.isOpen hℓ.isPreconnected hℓ.zero_mem hΩ_sub
  tfae_have 1 ↔ 2 :=
    isCompletePickPair_iff_isCompleteCaratheodoryPair hk.isDiagHolomorphicKernelOn hℓ
  tfae_have 1 ↔ 3 :=
    linearMasterCert_isCompletePickPair_iff
      (U := {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < 1})
      (S := fun z w ↦ ∑ i : Fin g, (p i : ℂ) * (z i * starRingEnd ℂ (w i)))
      hk hℓ
      (diagUnitDomain_masterCertCoeff_prodBergmanCoeff hp)
      (diagSeriesKernel_masterCertCoeff_prodBergmanCoeff hp)
      fun z hz w hw ↦ by
        simpa only [Complex.ofReal_natCast] using
          one_sub_weighted_sum_ne_zero (fun i ↦ Nat.cast_nonneg (p i)) hz hw
  tfae_have 3 ↔ 4 :=
    and_congr_right fun _ ↦ posSemidef_one_sub_prodBergman_mul_iff_multiplierDefectKernel p Ω ℓ
  tfae_finish

/-- Contractive row-multiplier characterization of complete Pick pairs `(prodBergmanKernel p, ℓ)`
for any diagonal holomorphic kernel `ℓ` on a domain `Ω ⊆ 𝔻^g`. -/
theorem prodBergmanKernel_isCompletePickPair_iff_isContractiveMultiplier {p : Fin g → ℕ}
    (hp : ∀ i, 1 ≤ p i) {Ω : Set (Fin g → ℂ)} (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    {Hk Hℓ : Type*} [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin g))]
    [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ] [RKHS ℂ Hℓ Ω ℂ]
    (hHk : RKHS.kernel Hk = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin g)))
    (hHℓ : RKHS.kernel Hℓ = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ) :
    IsCompletePickPair (fun z w : Ω ↦ prodBergmanKernel p z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < 1} ∧
        IsContractiveMultiplier Hk Hℓ (fun z : Ω ↦ prodBergmanRowCLM p z.1) := by
  have h13 : IsCompletePickPair (fun z w : Ω ↦ prodBergmanKernel p z.1 w.1)
        (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < 1} ∧
        Matrix.PosSemidef (fun z w : Ω ↦
          (1 - ∑ i : Fin g, (p i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1) :=
    (prodBergmanKernel_isCompletePickPair_tfae hp hΩ_sub hℓ).out 1 3
  rw [h13, isContractiveMultiplier_prodBergmanRowCLM_iff hHk hHℓ p]

/-- Complete characterization of complete Pick pairs `(ballBergmanKernel g α, ℓ)` for any (not
necessarily normalized) diagonal holomorphic kernel `ℓ` on a domain `Ω ⊆ 𝔹_g`: equivalence with
complete Carathéodory interpolation, the scaled ball inclusion and positivity of
`(1 - α ⟨z, w⟩) * ℓ(z, w)`, and positivity of the row-multiplier defect kernel. -/
theorem ballBergmanKernel_isCompletePickPair_tfae {α : ℕ} (hα : 1 ≤ α)
    {Ω : Set (Fin g → ℂ)} (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    List.TFAE [
      IsCompletePickPair (fun z w : Ω ↦ ballBergmanKernel g α z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      IsCompleteCaratheodoryPair (Ω := Ω) (ballBergmanKernel g α) ℓ (ballBergmanCoeff α) ℓc,
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} ∧
        Matrix.PosSemidef (fun z w : Ω ↦
          (1 - (α : ℂ) * ∑ i : Fin g, z.1 i * starRingEnd ℂ (w.1 i)) * ℓ z.1 w.1),
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} ∧
        (multiplierDefectKernel (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
          (fun z : Ω ↦ ballBergmanRowCLM g α z.1)).PosSemidef
    ] := by
  have hk := restrict_isNormalizedDiagHolomorphicKernelOn
    (isNormalizedDiagHolomorphicKernelOn_ballBergmanKernel (g := g) hα)
    hℓ.isOpen hℓ.isPreconnected hℓ.zero_mem hΩ_sub
  tfae_have 1 ↔ 2 :=
    isCompletePickPair_iff_isCompleteCaratheodoryPair hk.isDiagHolomorphicKernelOn hℓ
  tfae_have 1 ↔ 3 :=
    linearMasterCert_isCompletePickPair_iff
      (U := {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹})
      (S := fun z w ↦ (α : ℂ) * ∑ i : Fin g, z i * starRingEnd ℂ (w i))
      hk hℓ
      (diagUnitDomain_masterCertCoeff_ballBergmanCoeff hα)
      (diagSeriesKernel_masterCertCoeff_ballBergmanCoeff hα)
      fun z hz w hw ↦ by
        have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
        have hz' : ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 < 1 := by
          rw [← Finset.mul_sum]
          have h := mul_lt_mul_of_pos_left hz hα_pos
          rwa [mul_inv_cancel₀ hα_pos.ne'] at h
        have hw' : ∑ i : Fin g, (α : ℝ) * ‖w i‖ ^ 2 < 1 := by
          rw [← Finset.mul_sum]
          have h := mul_lt_mul_of_pos_left hw hα_pos
          rwa [mul_inv_cancel₀ hα_pos.ne'] at h
        have hne := one_sub_weighted_sum_ne_zero (fun _ : Fin g ↦ Nat.cast_nonneg α) hz' hw'
        simpa only [Finset.mul_sum, Complex.ofReal_natCast] using hne
  tfae_have 3 ↔ 4 :=
    and_congr_right fun _ ↦ posSemidef_one_sub_ballBergman_mul_iff_multiplierDefectKernel g α Ω ℓ
  tfae_finish

/-- Contractive row-multiplier characterization of complete Pick pairs `(ballBergmanKernel g α, ℓ)`
for any diagonal holomorphic kernel `ℓ` on a domain `Ω ⊆ 𝔹_g`. -/
theorem ballBergmanKernel_isCompletePickPair_iff_isContractiveMultiplier {α : ℕ} (hα : 1 ≤ α)
    {Ω : Set (Fin g → ℂ)} (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    {Hk Hℓ : Type*} [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin g))]
    [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ] [RKHS ℂ Hℓ Ω ℂ]
    (hHk : RKHS.kernel Hk = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin g)))
    (hHℓ : RKHS.kernel Hℓ = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ) :
    IsCompletePickPair (fun z w : Ω ↦ ballBergmanKernel g α z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} ∧
        IsContractiveMultiplier Hk Hℓ (fun z : Ω ↦ ballBergmanRowCLM g α z.1) := by
  have h13 : IsCompletePickPair (fun z w : Ω ↦ ballBergmanKernel g α z.1 w.1)
        (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} ∧
        Matrix.PosSemidef (fun z w : Ω ↦
          (1 - (α : ℂ) * ∑ i : Fin g, z.1 i * starRingEnd ℂ (w.1 i)) * ℓ z.1 w.1) :=
    (ballBergmanKernel_isCompletePickPair_tfae hα hΩ_sub hℓ).out 1 3
  rw [h13, isContractiveMultiplier_ballBergmanRowCLM_iff hHk hHℓ α]

end BergmanLikeCharacterizations

/-! ### 2. Positivity Conditions Are Necessary But Not Sufficient -/

section CubicCounterexampleResult

private lemma cubic_and_szego_ne_zero_of_ball {z w : Fin 1 → ℂ}
    (hz : z ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) (hw : w ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) :
    cubicCounterKernel z w ≠ 0 ∧ szegoThreeFinOne z w ≠ 0 := by
  let x : ℂ := z 0 * starRingEnd ℂ (w 0)
  have hx : ‖x‖ < 1 / 9 := by
    dsimp only [x]; rw [norm_mul, RCLike.norm_conj]
    have hz0 := (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
    have hw0 := (norm_le_pi_norm w 0).trans_lt (mem_ball_zero_iff.mp hw)
    nlinarith [norm_nonneg (z 0), norm_nonneg (w 0)]
  have hq : 1 + x + 4 * x ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℂ) = -(x + 4 * x ^ 2) := by linear_combination h0
    have h4 : ‖(4 : ℂ) * x ^ 2‖ = 4 * ‖x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow]
    have hn : (1 : ℝ) ≤ ‖x‖ + 4 * ‖x‖ ^ 2 :=
      calc (1 : ℝ) = ‖-(x + 4 * x ^ 2)‖ := by rw [← h1, norm_one]
        _ ≤ ‖x‖ + ‖(4 : ℂ) * x ^ 2‖ := (norm_neg _).trans_le (norm_add_le x _)
        _ = ‖x‖ + 4 * ‖x‖ ^ 2 := by rw [h4]
    nlinarith [norm_nonneg x]
  have hs : 1 - 3 * x ≠ 0 := fun h0 ↦ by
    have hn : (1 : ℝ) = 3 * ‖x‖ := by
      rw [← norm_one (α := ℂ), sub_eq_zero.mp h0, norm_mul, Complex.norm_ofNat]
    linarith
  rw [cubicCounterKernel_def, szegoThreeFinOne_def]
  exact ⟨inv_ne_zero (mul_ne_zero hq hs), inv_ne_zero hs⟩

/-- The pair `(cubicCounterKernel, szegoThreeFinOne)` is not a complete Pick pair on
`Metric.ball (0 : Fin 1 → ℂ) (1 / 3)`. -/
theorem not_isCompletePickPair_cubicCounterKernel_szegoThreeFinOne :
    ¬ IsCompletePickPair
      (fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦ cubicCounterKernel z.1 w.1)
      (fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦ szegoThreeFinOne z.1 w.1) := by
  intro hcp
  obtain ⟨q, hq_psd, hq_eq⟩ := (isCompletePickPair_iff_exists_posSemidef_mul_masterCertKernel
    isNormalizedDiagHolomorphicKernelOn_cubicCounterKernel
    isNormalizedDiagHolomorphicKernelOn_szegoThreeFinOne).mp hcp
  have hdiv : (fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦
      szegoThreeFinOne z.1 w.1 / masterCertKernel cubicCounterCoeff z.1 w.1) = q := by
    ext z w
    rw [hq_eq z w, mul_div_cancel_right₀ _ (masterCertKernel_cubicCounterCoeff_ne_zero z.2 w.2)]
  exact not_posSemidef_szegoThreeFinOne_div_masterCertKernel (hdiv ▸ hq_psd)

/-- Explicit normalized diagonal holomorphic witness `(k, ℓ, s̃)` on
`Metric.ball (0 : Fin 1 → ℂ) (1 / 3)` where `s̃` is a complete Pick kernel and both `s̃ / k` and
`ℓ / s̃` are positive semidefinite, yet `(k, ℓ)` is not a complete Pick pair. -/
theorem exists_diagHolomorphic_posSemidef_quotients_not_isCompletePickPair :
    ∃ (Ω : Set (Fin 1 → ℂ)) (k ℓ sTilde : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ)
      (kc ℓc sc : (Fin 1 → ℕ) → ℝ),
      IsNormalizedDiagHolomorphicKernelOn Ω k kc ∧
      IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc ∧
      IsNormalizedDiagHolomorphicKernelOn Ω sTilde sc ∧
      IsCompletePickKernel (fun z w : Ω ↦ sTilde z.1 w.1) ∧
      Matrix.PosSemidef (fun z w : Ω ↦ sTilde z.1 w.1 / k z.1 w.1) ∧
      Matrix.PosSemidef (fun z w : Ω ↦ ℓ z.1 w.1 / sTilde z.1 w.1) ∧
      ¬ IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) :=
  ⟨ball (0 : Fin 1 → ℂ) (1 / 3), cubicCounterKernel, szegoThreeFinOne, szegoThreeFinOne,
    cubicCounterCoeff, (fun a ↦ 3 ^ a 0), (fun a ↦ 3 ^ a 0),
    isNormalizedDiagHolomorphicKernelOn_cubicCounterKernel,
    isNormalizedDiagHolomorphicKernelOn_szegoThreeFinOne,
    isNormalizedDiagHolomorphicKernelOn_szegoThreeFinOne,
    isCompletePickKernel_szegoThreeFinOne,
    posSemidef_szegoThreeFinOne_div_cubicCounterKernel,
    posSemidef_szegoThreeFinOne_div_self,
    not_isCompletePickPair_cubicCounterKernel_szegoThreeFinOne⟩

/-- For every complete scalar reproducing kernel Hilbert space `H` with kernel `szegoThreeFinOne`
on `Metric.ball (0 : Fin 1 → ℂ) (1 / 3)` and every closed multiplier-invariant subspace `M` of `H`,
the quotient kernel `(z, w) ↦ RKHS.kernel M z w 1 / cubicCounterKernel z.1 w.1` is positive
semidefinite (showing that positivity for all multiplier-invariant subspaces is insufficient for
the complete Pick property). -/
theorem posSemidef_div_of_isMultInvariant_cubicCounterKernel_szegoThreeFinOne {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (ball (0 : Fin 1 → ℂ) (1 / 3)) ℂ]
    (hH : RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator
      (fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦ szegoThreeFinOne z.1 w.1))
    (M : Submodule ℂ H) [CompleteSpace M]
    (hMinv : ∀ (φ : ball (0 : Fin 1 → ℂ) (1 / 3) → ℂ) (f : H), f ∈ M → ∀ T : H →L[ℂ] H,
      (∀ (h : H) (x : ball (0 : Fin 1 → ℂ) (1 / 3)), T h x = φ x * h x) → T f ∈ M) :
    Matrix.PosSemidef fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦
      RKHS.kernel M z w 1 / cubicCounterKernel z.1 w.1 := by
  have hsz := isNormalizedDiagHolomorphicKernelOn_szegoThreeFinOne
  exact posSemidef_div_of_isMultInvariant_of_posSemidef_quotients
    hsz.isDiagHolomorphicKernelOn.isHolomorphicKernelOn.posSemidef
    (fun z w ↦ (cubic_and_szego_ne_zero_of_ball z.2 w.2).1)
    (fun z w ↦ (cubic_and_szego_ne_zero_of_ball z.2 w.2).2)
    isCompletePickKernel_szegoThreeFinOne
    posSemidef_szegoThreeFinOne_div_cubicCounterKernel
    posSemidef_szegoThreeFinOne_div_self
    hH M hMinv

end CubicCounterexampleResult

/-! ### 3. Diagonal Equivalence of Iterated Schur Complements and Bergman Tails -/

section DiagonalSchurTails

/-- For a diagonal coefficient matrix `C i j = if i = j then (d i : ℂ) else 0` with `∀ n, 0 < d n`,
the `n`-th iterated coefficient Schur complement simply zeroes the first `n` diagonal entries. -/
theorem iterCoeffSchur_diag_eq {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (n i j : ℕ) :
    iterCoeffSchur (fun a b ↦ if a = b then (d a : ℂ) else 0) n i j =
      if i = j ∧ n ≤ i then (d i : ℂ) else 0 := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [iterCoeffSchur_succ, ih i j, ih i n, ih n j, ih n n]
    have hdn : (d n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd n).ne'
    rcases eq_or_ne i n with rfl | hi
    · rcases eq_or_ne i j with rfl | hj
      · simp
      · simp [hj]
    · simp [hi, show (i = j ∧ n ≤ i) ↔ (i = j ∧ n + 1 ≤ i) by omega]

/-- For a univariate normalized diagonal holomorphic kernel `ℓ` on `ball (0 : ℂ) r` with
coefficients `ℓd`, the `n`-th iterated Schur kernel `iterCoeffKernel` equals the tail
`ℓ z w - ∑ m ∈ Finset.range n, (ℓd m : ℂ) * (z * conj w) ^ m`. -/
theorem iterCoeffKernel_diag_eq_sub_sum {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓd : ℕ → ℝ}
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓd (a 0)))
    (n : ℕ) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    iterCoeffKernel (fun i k ↦ if i = k then (ℓd i : ℂ) else 0) n z w =
      ℓ z w - ∑ m ∈ Finset.range n, (ℓd m : ℂ) * (z * starRingEnd ℂ w) ^ m := by
  rcases isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff.mp hℓ with ⟨_, _, hpos, hsum⟩
  rw [iterCoeffKernel_def]
  have hsupp : Function.support (fun p : ℕ × ℕ ↦
      if n ≤ p.1 ∧ n ≤ p.2 then
        iterCoeffSchur (fun a b ↦ if a = b then (ℓd a : ℂ) else 0) n p.1 p.2 *
          z ^ p.1 * starRingEnd ℂ (w ^ p.2)
      else 0) ⊆ Set.range (fun m : ℕ ↦ (m, m)) := fun ⟨a, b⟩ hp ↦ by
    by_contra hnot; apply hp
    have hne : a ≠ b := fun h ↦ hnot ⟨a, by simp [h]⟩
    simp [iterCoeffSchur_diag_eq hpos, hne]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let e := Equiv.ofInjective (fun m : ℕ ↦ (m, m)) fun a b h ↦ (Prod.mk.inj h).1
  rw [← e.tsum_eq]
  have hterm : (fun m : ℕ ↦ if n ≤ (e m).1.1 ∧ n ≤ (e m).1.2 then
        iterCoeffSchur (fun a b ↦ if a = b then (ℓd a : ℂ) else 0) n (e m).1.1 (e m).1.2 *
          z ^ (e m).1.1 * starRingEnd ℂ (w ^ (e m).1.2)
      else 0) =
      fun m : ℕ ↦ if n ≤ m then (ℓd m : ℂ) * (z * starRingEnd ℂ w) ^ m else 0 := by
    ext m
    have hm : (e m).1 = (m, m) := rfl
    rw [hm]; dsimp only
    by_cases hnm : n ≤ m
    · simp only [hnm, and_self, ↓reduceIte, iterCoeffSchur_diag_eq hpos, map_pow, mul_pow]
      ring
    · simp [hnm]
  rw [hterm]
  have hf := hsum z hz w hw
  have hsplit : ∑' m : ℕ, (if n ≤ m then (ℓd m : ℂ) * (z * starRingEnd ℂ w) ^ m else 0) =
      ∑' k : ℕ, (ℓd (k + n) : ℂ) * (z * starRingEnd ℂ w) ^ (k + n) := by
    have hs : Function.support (fun m : ℕ ↦
        if n ≤ m then (ℓd m : ℂ) * (z * starRingEnd ℂ w) ^ m else 0) ⊆
        Set.range (fun k : ℕ ↦ k + n) := fun m hm ↦ by
      by_contra hnot; apply hm
      have hlt : ¬ n ≤ m := fun h ↦ hnot ⟨m - n, Nat.sub_add_cancel h⟩
      simp [hlt]
    rw [← tsum_subtype_eq_of_support_subset hs]
    let e2 := Equiv.ofInjective (fun k : ℕ ↦ k + n) fun a b h ↦ by dsimp at h; omega
    rw [← e2.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hk : (e2 k).1 = k + n := rfl
    rw [hk]; simp
  rw [hsplit]
  exact ((hasSum_nat_add_iff' n).mpr hf).tsum_eq

/-- On a univariate normalized diagonal holomorphic kernel `ℓ`, the `(j + 1)`-th iterated Schur
kernel coincides with the diagonal tail `iterSubSeqKernel kc ℓd ℓ id j`. -/
theorem iterCoeffKernel_diag_eq_iterSubSeqKernel_id {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {kc ℓd : ℕ → ℝ}
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓd (a 0)))
    (j : ℕ) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    iterCoeffKernel (fun i k ↦ if i = k then (ℓd i : ℂ) else 0) (j + 1) z w =
      iterSubSeqKernel kc ℓd ℓ id j z w :=
  (iterCoeffKernel_diag_eq_sub_sum hℓ (j + 1) hz hw).trans (iterSubSeqKernel_id kc ℓd ℓ j z w).symm

private lemma invSeriesCoeff_bergmanSeq (n : ℕ) :
    invSeriesCoeff (fun m : ℕ ↦ (m + 1 : ℝ)) n =
      if n = 0 then 1 else if n = 1 then -2 else if n = 2 then 1 else 0 := by
  let kc : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)
  let b : ℕ → ℝ := fun m ↦ if m = 0 then 1 else if m = 1 then -2 else if m = 2 then 1 else 0
  let δ : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 0
  have hconv : ∀ m ≤ n, ∑ j ∈ Finset.range (m + 1), b j * kc (m - j) = δ m := by
    intro m _
    rcases m with _ | _ | _ | k
    · simp [b, kc, δ]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [b, kc, δ]; norm_num
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [b, kc, δ]; norm_num
    · have hsub : ∑ j ∈ Finset.range (k + 3 + 1), b j * kc (k + 3 - j) =
          ∑ j ∈ Finset.range 3, b j * kc (k + 3 - j) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
        have h3 : 3 ≤ j := by simp only [Finset.mem_range] at hj; omega
        simp [b, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [b, kc, δ, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        one_ne_zero, show (2 : ℕ) ≠ 1 by decide, Nat.sub_zero,
        show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
      push_cast; ring
  have hdiv_eq := (forall_le_sum_mul_eq_iff_divSeriesCoeff (kc := kc) (by simp [kc]) δ b n).mp
    hconv n le_rfl
  have hdiv_inv : divSeriesCoeff δ kc n = invSeriesCoeff kc n := by
    rw [divSeriesCoeff_def, Finset.sum_eq_single n]
    · simp [δ]
    · intro j hj hne
      have hlt : j < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      simp [δ, show n - j ≠ 0 by omega]
    · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  exact (hdiv_inv.symm.trans hdiv_eq.symm)

private lemma divSeriesCoeff_bergmanSeq_one (fc : ℕ → ℝ) :
    divSeriesCoeff fc (fun m : ℕ ↦ (m + 1 : ℝ)) 1 = fc 1 - 2 * fc 0 := by
  rw [divSeriesCoeff_one]; norm_num; ring

private lemma divSeriesCoeff_bergmanSeq_add_two (fc : ℕ → ℝ) (k : ℕ) :
    divSeriesCoeff fc (fun m : ℕ ↦ (m + 1 : ℝ)) (k + 2) =
      fc (k + 2) - 2 * fc (k + 1) + fc k := by
  rw [divSeriesCoeff_def]
  have hsub : ∑ j ∈ Finset.range (k + 2 + 1),
        fc (k + 2 - j) * invSeriesCoeff (fun m : ℕ ↦ (m + 1 : ℝ)) j =
      ∑ j ∈ Finset.range 3,
        fc (k + 2 - j) * invSeriesCoeff (fun m : ℕ ↦ (m + 1 : ℝ)) j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    have h3 : 3 ≤ j := by simp only [Finset.mem_range] at hj; omega
    rw [invSeriesCoeff_bergmanSeq]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [invSeriesCoeff_bergmanSeq, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero,
    show (2 : ℕ) ≠ 1 by decide, Nat.sub_zero, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega]
  ring

private lemma hasSum_bergmanKernel_ball {r : ℝ} (hr1 : r ≤ 1) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (z * starRingEnd ℂ w) ^ n) (bergmanKernel z w) := by
  have hx : ‖z * starRingEnd ℂ w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans_le hr1
    have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.mp hw).trans_le hr1
    nlinarith [norm_nonneg z, norm_nonneg w]
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 hx
  rw [one_div, ← bergmanKernel_apply] at h
  exact h.congr_fun fun n ↦ by rw [Nat.choose_one_right]; push_cast; rfl

private lemma isCompletePickPair_comp_equiv {X Y : Type*} (e : X ≃ Y) {k ℓ : Y → Y → ℂ}
    (hcp : IsCompletePickPair k ℓ) :
    IsCompletePickPair (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y)) := by
  rcases isCompletePickPair_iff.mp hcp with ⟨hk_psd, hℓ_psd, hcp_int⟩
  refine isCompletePickPair_iff.mpr ⟨hk_psd.submatrix e, hℓ_psd.submatrix e, fun n N z W hP ↦ ?_⟩
  have hP' : (pickMatrix k ℓ (fun i ↦ e (z i)) W).PosSemidef := by
    have heq : pickMatrix k ℓ (fun i ↦ e (z i)) W =
        pickMatrix (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y)) z W := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply]
    exact heq ▸ hP
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp_int n N (fun i ↦ e (z i)) W hP'
  refine ⟨fun x ↦ Φ (e x), ?_, hΦ_int⟩
  have heq : matrixMultiplierDefect (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y))
        (fun x ↦ Φ (e x)) =
      (matrixMultiplierDefect k ℓ Φ).submatrix (Prod.map e id) (Prod.map e id) := by
    ext ⟨x, a⟩ ⟨y, b⟩; simp [matrixMultiplierDefect_apply]
  exact heq ▸ hΦ_psd.submatrix _

private def ballFinOneEquiv (r : ℝ) :
    Metric.ball (0 : Fin 1 → ℂ) r ≃ Metric.ball (0 : ℂ) r where
  toFun z := ⟨z.1 0, by
    have hz := mem_ball_zero_iff.mp z.2
    rw [mem_ball_zero_iff]
    exact (norm_le_pi_norm z.1 0).trans_lt hz⟩
  invFun u := ⟨fun _ ↦ u.1, by
    have hu := mem_ball_zero_iff.mp u.2
    rw [mem_ball_zero_iff, pi_norm_lt_iff (lt_of_le_of_lt (norm_nonneg u.1) hu)]
    intro _; exact hu⟩
  left_inv z := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := rfl

/-- For a univariate normalized diagonal holomorphic kernel `ℓ` on `ball (0 : ℂ) r` (`0 < r ≤ 1`),
`(bergmanKernel, ℓ)` is a complete Pick pair if and only if `ℓ / bergmanKernel` and every
diagonal tail `(ℓ - ∑_{m ≤ j} ℓ_m (z conj w)^m) / bergmanKernel` are positive semidefinite. -/
theorem bergman_isCompletePickPair_iff_forall_tail_div_posSemidef {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {ℓ : ℂ → ℂ → ℂ} {ℓd : ℕ → ℝ}
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓd (a 0))) :
    IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1)
        (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ↔
      Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1 / bergmanKernel z.1 w.1) ∧
        ∀ j : ℕ, Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦
          (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓd m : ℂ) * (z.1 * starRingEnd ℂ w.1) ^ m) /
            bergmanKernel z.1 w.1) := by
  rcases isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff.mp hℓ with ⟨_, hℓ0, hℓ_pos, hℓ_sum⟩
  let kcB : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)
  have hkcB0 : kcB 0 = 1 := by simp [kcB]
  have hkB_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, bergmanKernel z w ≠ 0 :=
    fun _ hz _ hw ↦ bergmanKernel_ne_zero hr1 hz hw
  have hhkB : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (kcB n : ℂ) * (z * starRingEnd ℂ w) ^ n) (bergmanKernel z w) :=
    fun _ hz _ hw ↦ hasSum_bergmanKernel_ball hr1 hz hw
  have hrhs_iff :
      (Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1 / bergmanKernel z.1 w.1) ∧
        ∀ j : ℕ, Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦
          (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓd m : ℂ) * (z.1 * starRingEnd ℂ w.1) ^ m) /
            bergmanKernel z.1 w.1)) ↔
      ∀ n : ℕ, 2 * ℓd n ≤ ℓd (n + 1) := by
    have htail_eq (j : ℕ) :
        (fun z w : ball (0 : ℂ) r ↦
          (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓd m : ℂ) * (z.1 * starRingEnd ℂ w.1) ^ m) /
            bergmanKernel z.1 w.1) =
        fun z w : ball (0 : ℂ) r ↦
          iterSubSeqKernel kcB ℓd ℓ id j z.1 w.1 / bergmanKernel z.1 w.1 := by
      ext z w; rw [iterSubSeqKernel_id]
    simp_rw [htail_eq]
    rw [posSemidef_div_iff_nonneg_divSeriesCoeff hr0 hkcB0 hhkB hℓ_sum hkB_ne]
    have htail_iff (j : ℕ) :
        Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦
          iterSubSeqKernel kcB ℓd ℓ id j z.1 w.1 / bergmanKernel z.1 w.1) ↔
        ∀ n : ℕ, 0 ≤ divSeriesCoeff (iterSubSeqCoeff kcB ℓd id j) kcB n :=
      posSemidef_div_iff_nonneg_divSeriesCoeff hr0 hkcB0 hhkB
        (fun _ hz _ hw ↦ hasSum_iterSubSeqCoeff id j (hℓ_sum _ hz _ hw)) hkB_ne
    simp_rw [htail_iff]
    constructor
    · rintro ⟨h0, htail⟩ n
      cases n with
      | zero =>
        have h1 := h0 1; rw [divSeriesCoeff_bergmanSeq_one] at h1; linarith
      | succ j =>
        have h2 := htail j (j + 2)
        rw [divSeriesCoeff_bergmanSeq_add_two] at h2
        simp only [iterSubSeqCoeff_id, lt_add_iff_pos_right, Nat.ofNat_pos, Nat.lt_succ_self,
          lt_self_iff_false, ↓reduceIte, add_zero] at h2
        linarith
    · intro hstep
      refine ⟨fun n ↦ ?_, fun j n ↦ ?_⟩
      · rcases n with _ | _ | k
        · simp [(hℓ_pos 0).le]
        · rw [divSeriesCoeff_bergmanSeq_one]; linarith [hstep 0]
        · rw [divSeriesCoeff_bergmanSeq_add_two]; linarith [hstep (k + 1), hℓ_pos k]
      · rcases n with _ | _ | k
        · simp [iterSubSeqCoeff_id]
        · rw [divSeriesCoeff_bergmanSeq_one]
          simp only [iterSubSeqCoeff_id, Nat.not_lt_zero, ↓reduceIte, mul_zero, sub_zero]
          split_ifs; exacts [(hℓ_pos 1).le, le_rfl]
        · rw [divSeriesCoeff_bergmanSeq_add_two]
          simp only [iterSubSeqCoeff_id]
          split_ifs
          · linarith [hstep (k + 1), hℓ_pos k]
          · linarith [hstep (k + 1)]
          · omega
          · linarith [hℓ_pos (k + 2)]
          · omega
          · omega
          · omega
          · norm_num
  rw [hrhs_iff]
  have hp : ∀ i : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; norm_num
  have hΩ_sub : ball (0 : Fin 1 → ℂ) r ⊆ {z : Fin 1 → ℂ | ∀ i, ‖z i‖ < 1} := fun z hz i ↦ by
    fin_cases i
    exact ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)).trans_le hr1
  have hk_fin := restrict_isNormalizedDiagHolomorphicKernelOn
    (isNormalizedDiagHolomorphicKernelOn_prodBergmanKernel hp)
    isOpen_ball (convex_ball (0 : Fin 1 → ℂ) r).isPreconnected (mem_ball_self hr0) hΩ_sub
  let e := ballFinOneEquiv r
  have hcp_fin :
      IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1)
          (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ↔
        IsCompletePickPair (fun z w : ball (0 : Fin 1 → ℂ) r ↦ prodBergmanKernel ![2] z.1 w.1)
          (fun z w : ball (0 : Fin 1 → ℂ) r ↦ ℓ (z.1 0) (w.1 0)) := by
    have hk_eq (z w : ball (0 : Fin 1 → ℂ) r) :
        bergmanKernel (e z).1 (e w).1 = prodBergmanKernel ![2] z.1 w.1 := by
      simp [e, ballFinOneEquiv, prodBergmanKernel_apply, bergmanKernel_apply]
    constructor
    · intro hcp
      have h1 := isCompletePickPair_comp_equiv e hcp
      exact (show (fun z w : ball (0 : Fin 1 → ℂ) r ↦ bergmanKernel (e z).1 (e w).1) =
          fun z w ↦ prodBergmanKernel ![2] z.1 w.1 from funext₂ hk_eq) ▸ h1
    · intro hcp
      have h1 := isCompletePickPair_comp_equiv e.symm hcp
      have hk_eq' (z w : ball (0 : ℂ) r) :
          prodBergmanKernel ![2] (e.symm z).1 (e.symm w).1 = bergmanKernel z.1 w.1 := by
        simp [e, ballFinOneEquiv, prodBergmanKernel_apply, bergmanKernel_apply]
      exact (show (fun z w : ball (0 : ℂ) r ↦ prodBergmanKernel ![2] (e.symm z).1 (e.symm w).1) =
          fun z w ↦ bergmanKernel z.1 w.1 from funext₂ hk_eq') ▸ h1
  rw [hcp_fin, isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk_fin hℓ,
    isFormalShimorinCertificate_iff_le]
  let ϑ : (Fin 1 → ℕ) → ℝ := masterCertCoeff (prodBergmanCoeff ![2])
  have hϑ_nn : ∀ a, 0 ≤ ϑ a :=
    masterCertCoeff_nonneg fun a ↦ (prodBergmanCoeff_pos hp a).le
  have hϑ1 : ϑ (Pi.single 0 1) = 2 :=
    (masterCertCoeff_prodBergmanCoeff_single hp 0).trans (by norm_num)
  have hsum_ϑ (f : (Fin 1 → ℕ) → ℝ) {a : Fin 1 → ℕ} (ha : a ≠ 0) :
      ∑ u ∈ multiBoxPos a, ϑ u * f (a - u) = 2 * f (a - Pi.single 0 1) := by
    have ha0 : 1 ≤ a 0 := by
      by_contra hlt; apply ha; ext i; fin_cases i; change a 0 = 0; omega
    have hmem : Pi.single 0 1 ∈ multiBoxPos a := by
      rw [mem_multiBoxPos_iff]
      refine ⟨fun i ↦ by fin_cases i; simpa using ha0, fun h ↦ by
        have := congrFun h 0; simp at this⟩
    rw [Finset.sum_eq_single (Pi.single 0 1)]
    · rw [hϑ1]
    · intro u hu hne
      obtain ⟨_, hu0⟩ := mem_multiBoxPos_iff.mp hu
      have hu_ge : 2 ≤ multiLen u := by
        have hpos : 0 < u 0 := by
          by_contra h0; apply hu0; ext i; fin_cases i; change u 0 = 0; omega
        have hne1 : u 0 ≠ 1 := fun h1 ↦ hne <| funext fun i ↦ by fin_cases i; simp [h1]
        rw [multiLen_def]; simp; omega
      rw [show ϑ u = 0 from masterCertCoeff_prodBergmanCoeff_of_two_le hp hu_ge, zero_mul]
    · intro hnot; exact (hnot hmem).elim
  constructor
  · rintro ⟨-, -, -, -, hℓ_ineq, -⟩ n
    let a : Fin 1 → ℕ := fun _ ↦ n + 1
    have ha : a ≠ 0 := fun h ↦ by have := congrFun h 0; simp [a] at this
    have h1 := hℓ_ineq a ha
    rw [hsum_ϑ (fun b ↦ ℓd (b 0)) ha] at h1
    simpa [a] using h1
  · intro hstep
    refine ⟨masterCertCoeff_zero _, hϑ_nn, by simp [hℓ0], by simp, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rw [hsum_ϑ (fun b ↦ ℓd (b 0)) ha]
      have ha0 : 1 ≤ a 0 := by
        by_contra hlt; apply ha; ext i; fin_cases i; change a 0 = 0; omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' ha0
      simpa [hn] using hstep n
    · rw [hsum_ϑ (prodBergmanCoeff ![2]) ha]
      have ha0 : Pi.single 0 1 ≤ a := fun i ↦ by
        fin_cases i; change 1 ≤ a 0
        by_contra hlt; apply ha; ext j; fin_cases j
        change a 0 = 0; omega
      simpa using prodBergmanCoeff_le_mul_sub_single hp 0 ha0

end DiagonalSchurTails

end Papers.arxiv_2405_16319

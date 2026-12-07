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

public import Papers.arxiv_2405_16319.Characterization.BergmanLike
public import Papers.arxiv_2405_16319.Characterization.Domains

import Papers.arxiv_2405_16319.DirectPassage.Passage
import Papers.arxiv_2405_16319.Sufficiency.GeneralSufficiency

import Papers.arxiv_2405_16319.Bergman.NonDiagonal
import Papers.arxiv_2405_16319.Caratheodory.Equivalence
import Papers.arxiv_2405_16319.Caratheodory.MasterCert
import Papers.arxiv_2405_16319.Certificates.Holomorphic
import Papers.arxiv_2405_16319.HolomorphicDomains
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Complete Characterization of Diagonal Holomorphic Complete Pick Pairs

This module establishes the main characterization theorems for diagonal holomorphic complete Pick
pairs from McCullough and Tsikalas, *"The complete Pick property for pairs of kernels and
Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under standard Lean axioms:

1. **Positive constant rescaling equivalences**: invariance of `IsCompletePickKernel`,
   `IsCompletePickPair`, `HasStrongShimorinCertificate`, and `HasShimorinCertificate` under
   positive scalar rescaling of kernels.
2. **Master-certificate quotient positivity**: proving `Ω ⊆ diagUnitDomain (masterCertCoeff kc)`
   and upgrading `ℓ = q * masterCertKernel kc` (`q ⪰ 0`) to a strong Shimorin certificate on `Ω`.
3. **Complete characterization for normalized diagonal holomorphic pairs** (Theorem 6.4
   (mainextmain), Eq. (6.2) (inclusions)): the maximal domain chain, the 7-way TFAE linking
   complete Pick pairs,
   complete Carathéodory pairs, the master certificate, diagonal holomorphic strong Shimorin
   certificates, strong Shimorin certificates, and Shimorin certificates, together with domain
   independence.
4. **Introduction headline theorems**: the refined 5-way normalized characterization and the
general unnormalized
   equivalences `CP ↔ CC`, `CP ↔ HasStrongShimorinCertificate`, and `CP ↔ HasShimorinCertificate`.
5. **Minimality of the master certificate**: both a disproof of the
   literal unrestricted statement (omitting the diagonal holomorphy hypothesis on `sTilde`) via
   `(bergmanKernel, (1 - 9 z conj w)⁻¹)` on `(1 / 3)𝔻`, and the sharp repaired theorem assuming
   `IsDiagHolomorphicKernelOn Ω sTilde sc`.

## Main declarations

* `isCompletePickKernel_pos_mul`, `isCompletePickPair_pos_mul_iff`,
  `hasStrongShimorinCertificate_pos_mul_iff`, `hasShimorinCertificate_pos_mul_iff`.
* `subset_diagUnitDomain_of_posSemidef_mul_masterCertKernel`,
  `isStrongShimorinCertificate_masterCertKernel_of_posSemidef_mul`.
* `domains_of_isCompletePickPair_normalized`,
  `isCompletePickPair_normalizedDiagHolomorphic_tfae`,
  `isCompletePickPair_iff_isStrongShimorinCertificate_masterCertKernel`,
  `isCompletePickPair_iff_exists_posSemidef_mul_masterCertKernel`,
  `isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff`,
  `isCompletePickPair_normalizedDiagHolomorphic_iff_on_domain`.
* `introextmain_domains_and_tfae`, `isCompletePickPair_iff_isCompleteCaratheodoryPair`,
  `isCompletePickPair_iff_hasStrongShimorinCertificate`,
  `isCompletePickPair_iff_hasShimorinCertificate`.
* `exists_nonDiag_strongShimorinCertificate_not_div_masterCertKernel`,
  `not_canoncorol_unrestricted`,
  `exists_posSemidef_mul_masterCertKernel_of_isDiagHolomorphic_strongShimorinCertificate`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Theorem 1.4 (intromain) (lines 244–247): `isCompletePickPair_iff_hasStrongShimorinCertificate`.
* Theorem 1.6 (introextmain) (lines 286–304): `introextmain_domains_and_tfae`.
* Theorem 1.7 (CPisCC) (lines 334–336): `isCompletePickPair_iff_isCompleteCaratheodoryPair`.
* Theorem 6.4 (mainextmain), Eq. (6.2) (inclusions) (lines 2204–2246):
  `domains_of_isCompletePickPair_normalized`,
  `isCompletePickPair_normalizedDiagHolomorphic_tfae`,
  `isCompletePickPair_normalizedDiagHolomorphic_iff_on_domain`.
* Corollary 6.5 (canoncorol) (lines 2251–2271):
  `exists_nonDiag_strongShimorinCertificate_not_div_masterCertKernel`,
  `not_canoncorol_unrestricted`,
  `exists_posSemidef_mul_masterCertKernel_of_isDiagHolomorphic_strongShimorinCertificate`.

## Formalization Notes

* In Corollary 6.5 (canoncorol) (lines 2251–2259), the prose immediately preceding the
  corollary (lines 2248–2249) states that `s = (1 - ϑ)⁻¹` is minimum among *diagonal holomorphic*
  strong Shimorin certificates, whereas the corollary statement at line 2257 omits the hypothesis
  that `s̃` is diagonal holomorphic. The literal unrestricted statement is disproved in
  `not_canoncorol_unrestricted` via `(bergmanKernel, (1 - 9 z w̄)⁻¹)` on `(1 / 3)𝔻`, and the sharp
  repaired statement assuming `IsDiagHolomorphicKernelOn Ω sTilde sc` is proved in
  `exists_posSemidef_mul_masterCertKernel_of_isDiagHolomorphic_strongShimorinCertificate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Positive Constant Rescaling Equivalences -/

section PositiveRescaling

variable {X : Type*}

private lemma posSemidef_ofReal_mul {ι : Type*} {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hM : M.PosSemidef) : Matrix.PosSemidef fun i j ↦ (c : ℂ) * M i j := by
  have heq : (fun i j ↦ (c : ℂ) * M i j) = c • M := by
    ext i j; simp [Matrix.smul_apply, Complex.real_smul]
  exact heq ▸ hM.smul hc

private lemma isCompletePickPair_pos_mul {k ℓ : X → X → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcp : IsCompletePickPair k ℓ) :
    IsCompletePickPair (fun z w ↦ (c₁ : ℂ) * k z w) (fun z w ↦ (c₂ : ℂ) * ℓ z w) := by
  rcases isCompletePickPair_iff.mp hcp with ⟨hk_psd, hℓ_psd, hcp_int⟩
  refine isCompletePickPair_iff.mpr
    ⟨posSemidef_ofReal_mul hc₁.le hk_psd, posSemidef_ofReal_mul hc₂.le hℓ_psd, fun n N z W hP ↦ ?_⟩
  have hc₁c : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁.ne'
  have hc₂c : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂.ne'
  let r : ℝ := Real.sqrt (c₁ / c₂)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc₁ hc₂)
  have hrr : r * r = c₁ / c₂ := Real.mul_self_sqrt (div_nonneg hc₁.le hc₂.le)
  have hmul {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ} (t : ℝ) :
      ((t : ℂ) • M₁) * ((t : ℂ) • M₂)ᴴ = ((t * t : ℝ) : ℂ) • (M₁ * M₂ᴴ) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    push_cast; rfl
  have hP_orig : (pickMatrix k ℓ z (fun i ↦ (r : ℂ) • W i)).PosSemidef := by
    have heq : pickMatrix k ℓ z (fun i ↦ (r : ℂ) • W i) =
        fun p q ↦ ((c₂⁻¹ : ℝ) : ℂ) *
          pickMatrix (fun x y ↦ (c₁ : ℂ) * k x y) (fun x y ↦ (c₂ : ℂ) * ℓ x y) z W p q := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [pickMatrix_apply, hmul, Matrix.smul_apply, smul_eq_mul, hrr]
      push_cast; field_simp [hc₁c, hc₂c]
    exact heq ▸ posSemidef_ofReal_mul (inv_nonneg.mpr hc₂.le) hP
  obtain ⟨Φ₀, hΦ₀_psd, hΦ₀_int⟩ := hcp_int n N z (fun i ↦ (r : ℂ) • W i) hP_orig
  refine ⟨fun x ↦ ((r⁻¹ : ℝ) : ℂ) • Φ₀ x, ?_, fun i ↦ ?_⟩
  · have heq : matrixMultiplierDefect (fun x y ↦ (c₁ : ℂ) * k x y) (fun x y ↦ (c₂ : ℂ) * ℓ x y)
        (fun x ↦ ((r⁻¹ : ℝ) : ℂ) • Φ₀ x) =
        fun p q ↦ (c₂ : ℂ) * matrixMultiplierDefect k ℓ Φ₀ p q := by
      ext ⟨x, a⟩ ⟨y, b⟩
      simp only [matrixMultiplierDefect_apply, hmul, Matrix.smul_apply, smul_eq_mul, ← mul_inv,
        hrr, inv_div]
      push_cast; field_simp [hc₁c, hc₂c]
    exact heq ▸ posSemidef_ofReal_mul hc₂.le hΦ₀_psd
  · dsimp only
    rw [hΦ₀_int i, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne',
      Complex.ofReal_one, one_smul]

/-- Scaling both kernels of a pair by positive real constants preserves `IsCompletePickPair`. -/
theorem isCompletePickPair_pos_mul_iff {k ℓ : X → X → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCompletePickPair (fun z w ↦ (c₁ : ℂ) * k z w) (fun z w ↦ (c₂ : ℂ) * ℓ z w) ↔
      IsCompletePickPair k ℓ := by
  refine ⟨fun h ↦ ?_, isCompletePickPair_pos_mul hc₁ hc₂⟩
  have h1 : (fun z w ↦ ((c₁⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) * k z w)) = k := funext₂ fun z w ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc₁.ne', Complex.ofReal_one, one_mul]
  have h2 : (fun z w ↦ ((c₂⁻¹ : ℝ) : ℂ) * ((c₂ : ℂ) * ℓ z w)) = ℓ := funext₂ fun z w ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc₂.ne', Complex.ofReal_one, one_mul]
  exact h1 ▸ h2 ▸ isCompletePickPair_pos_mul (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) h

/-- Scaling a complete Pick kernel by a positive real constant yields a complete Pick kernel. -/
theorem isCompletePickKernel_pos_mul {s : X → X → ℂ} {c : ℝ} (hc : 0 < c)
    (hs : IsCompletePickKernel s) : IsCompletePickKernel fun z w ↦ (c : ℂ) * s z w :=
  isCompletePickKernel_iff.mpr <|
    (isCompletePickPair_pos_mul_iff hc hc).mpr (isCompletePickKernel_iff.mp hs)

private lemma hasStrongShimorinCertificate_pos_mul {k ℓ : X → X → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hstr : HasStrongShimorinCertificate k ℓ) :
    HasStrongShimorinCertificate (fun z w ↦ (c₁ : ℂ) * k z w) (fun z w ↦ (c₂ : ℂ) * ℓ z w) := by
  obtain ⟨s, hs⟩ := hasStrongShimorinCertificate_iff.mp hstr
  rcases isStrongShimorinCertificate_iff.mp hs with
    ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨q, hq_psd, hℓ_fac⟩⟩
  have hc₁c : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁.ne'
  refine hasStrongShimorinCertificate_iff.mpr ⟨fun z w ↦ (c₁ : ℂ) * s z w,
    isStrongShimorinCertificate_iff.mpr ⟨isCompletePickKernel_pos_mul hc₁ hs_cp,
      ⟨h, hh_psd, fun z w ↦ by rw [hk_fac z w]; ring⟩,
      ⟨fun z w ↦ ((c₂ / c₁ : ℝ) : ℂ) * q z w,
        posSemidef_ofReal_mul (div_nonneg hc₂.le hc₁.le) hq_psd, fun z w ↦ ?_⟩⟩⟩
  rw [hℓ_fac z w]; push_cast; field_simp [hc₁c]

/-- Scaling both kernels by positive real constants preserves `HasStrongShimorinCertificate`. -/
theorem hasStrongShimorinCertificate_pos_mul_iff {k ℓ : X → X → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasStrongShimorinCertificate (fun z w ↦ (c₁ : ℂ) * k z w) (fun z w ↦ (c₂ : ℂ) * ℓ z w) ↔
      HasStrongShimorinCertificate k ℓ := by
  refine ⟨fun h ↦ ?_, hasStrongShimorinCertificate_pos_mul hc₁ hc₂⟩
  have h1 : (fun z w ↦ ((c₁⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) * k z w)) = k := funext₂ fun z w ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc₁.ne', Complex.ofReal_one, one_mul]
  have h2 : (fun z w ↦ ((c₂⁻¹ : ℝ) : ℂ) * ((c₂ : ℂ) * ℓ z w)) = ℓ := funext₂ fun z w ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc₂.ne', Complex.ofReal_one, one_mul]
  exact h1 ▸ h2 ▸ hasStrongShimorinCertificate_pos_mul (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) h

private lemma schurKernel_ofReal_mul {k : X → X → ℂ} {c : ℝ} (hc : c ≠ 0) (z w v : X) :
    schurKernel (fun x y ↦ (c : ℂ) * k x y) z w v = (c : ℂ) * schurKernel k z w v := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [schurKernel_apply]
  by_cases hkz : k z z = 0
  · simp [hkz]
  · field_simp [hcc, hkz]

private lemma hasShimorinCertificate_pos_mul {k ℓ : X → X → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsh : HasShimorinCertificate k ℓ) :
    HasShimorinCertificate (fun z w ↦ (c₁ : ℂ) * k z w) (fun z w ↦ (c₂ : ℂ) * ℓ z w) := by
  obtain ⟨p, hp⟩ := hasShimorinCertificate_iff.mp hsh
  refine hasShimorinCertificate_iff.mpr ⟨p, isShimorinCertificate_iff.mpr fun z ↦ ?_⟩
  rcases isShimorinCertificate_iff.mp hp z with ⟨hp_psd, hℓ_psd, hk_psd⟩
  refine ⟨hp_psd, ?_, ?_⟩
  · have heq : (fun w v ↦ schurKernel (fun x y ↦ (c₂ : ℂ) * ℓ x y) z w v -
        p z w v * ((c₂ : ℂ) * ℓ w v)) =
        fun w v ↦ (c₂ : ℂ) * (schurKernel ℓ z w v - p z w v * ℓ w v) := funext₂ fun w v ↦ by
      rw [schurKernel_ofReal_mul hc₂.ne']; ring
    exact heq ▸ posSemidef_ofReal_mul hc₂.le hℓ_psd
  · have heq : (fun w v ↦ p z w v * ((c₁ : ℂ) * k w v) -
        schurKernel (fun x y ↦ (c₁ : ℂ) * k x y) z w v) =
        fun w v ↦ (c₁ : ℂ) * (p z w v * k w v - schurKernel k z w v) := funext₂ fun w v ↦ by
      rw [schurKernel_ofReal_mul hc₁.ne']; ring
    exact heq ▸ posSemidef_ofReal_mul hc₁.le hk_psd

/-- Scaling both kernels by positive real constants preserves `HasShimorinCertificate`. -/
theorem hasShimorinCertificate_pos_mul_iff {k ℓ : X → X → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasShimorinCertificate (fun z w ↦ (c₁ : ℂ) * k z w) (fun z w ↦ (c₂ : ℂ) * ℓ z w) ↔
      HasShimorinCertificate k ℓ := by
  refine ⟨fun h ↦ ?_, hasShimorinCertificate_pos_mul hc₁ hc₂⟩
  have h1 : (fun z w ↦ ((c₁⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) * k z w)) = k := funext₂ fun z w ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc₁.ne', Complex.ofReal_one, one_mul]
  have h2 : (fun z w ↦ ((c₂⁻¹ : ℝ) : ℂ) * ((c₂ : ℂ) * ℓ z w)) = ℓ := funext₂ fun z w ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc₂.ne', Complex.ofReal_one, one_mul]
  exact h1 ▸ h2 ▸ hasShimorinCertificate_pos_mul (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) h

end PositiveRescaling

/-! ### 2. Master-Certificate Quotient Positivity and Domain Inclusion -/

section MasterCertificateQuotient

variable {g : ℕ}

private lemma diag_re_ge_coeff_zero_of_isDiagHolomorphicKernelOn {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) {z : Fin g → ℂ} (hz : z ∈ Ω) :
    kc 0 ≤ (k z z).re := by
  have hsum : HasSum (fun a : Fin g → ℕ ↦ kc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) (k z z).re := by
    refine (Complex.reCLM.hasSum (hk.hasSum hz hz)).congr_fun fun a ↦ ?_
    have hprod : (∏ j : Fin g, (z j * starRingEnd ℂ (z j)) ^ a j) =
        ((∏ j : Fin g, ‖z j‖ ^ (2 * a j) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
    rw [Complex.reCLM_apply, hprod, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hle := hsum.summable.le_tsum 0 fun a _ ↦
    mul_nonneg (hk.coeff_pos a).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  rw [hsum.tsum_eq] at hle
  simpa using hle

private lemma diag_ne_zero_of_isDiagHolomorphicKernelOn {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (z : Ω) : k z.1 z.1 ≠ 0 := fun h0 ↦ by
  have hge := diag_re_ge_coeff_zero_of_isDiagHolomorphicKernelOn hk z.2
  rw [h0, Complex.zero_re] at hge
  linarith [hk.coeff_pos 0]

/-- If `(k, ℓ)` is a pair of normalized diagonal holomorphic kernels on `Ω` and `ℓ = q * s` on `Ω`
for a positive-semidefinite kernel `q` and the master certificate `s = masterCertKernel kc`, then
`Ω ⊆ diagUnitDomain (masterCertCoeff kc)`. -/
theorem subset_diagUnitDomain_of_posSemidef_mul_masterCertKernel {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hdiv : ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
      ∀ z w : Ω, ℓ z.1 w.1 = q z w * masterCertKernel kc z.1 w.1) :
    Ω ⊆ diagUnitDomain (masterCertCoeff kc) := by
  obtain ⟨q, hq_psd, hfac⟩ := hdiv
  let ϑ : (Fin g → ℕ) → ℝ := masterCertCoeff kc
  have hϑ0 : ϑ 0 = 0 := masterCertCoeff_zero kc
  have hΩ_conv : Ω ⊆ Complex.diagConvDomain ϑ :=
    hk.isDiagHolomorphicKernelOn.subset_diagConvDomain.trans
      (masterCert_domains_of_normalizedDiagHolomorphic hk).2.2
  intro z hz
  refine mem_diagUnitDomain_iff.mpr ⟨hΩ_conv hz, ?_⟩
  let R : ℝ := ∑' a : Fin g → ℕ, if a = 0 then (0 : ℝ) else ϑ a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)
  change R < 1
  have hϑ_diag : Complex.diagSeriesKernel ϑ z z = (R : ℂ) := by
    have hterm (a : Fin g → ℕ) : (ϑ a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (z j)) ^ a j =
        ((if a = 0 then (0 : ℝ) else ϑ a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j) : ℝ) : ℂ) := by
      have hprod : (∏ j : Fin g, (z j * starRingEnd ℂ (z j)) ^ a j) =
          ((∏ j : Fin g, ‖z j‖ ^ (2 * a j) : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
      rw [hprod]
      split_ifs with ha
      · subst ha; simp [hϑ0]
      · simp
    rw [Complex.diagSeriesKernel_def]
    simp only [hterm, ← Complex.ofReal_tsum]
    rfl
  have hℓ_ge : 1 ≤ (ℓ z z).re :=
    hℓ.coeff_zero ▸ diag_re_ge_coeff_zero_of_isDiagHolomorphicKernelOn
      hℓ.isDiagHolomorphicKernelOn hz
  have hq_diag := RCLike.nonneg_iff.mp (hq_psd.diag_nonneg (i := ⟨z, hz⟩))
  have hre : (ℓ z z).re = (q ⟨z, hz⟩ ⟨z, hz⟩).re * (1 - R)⁻¹ := by
    have h1 := congrArg Complex.re (hfac ⟨z, hz⟩ ⟨z, hz⟩)
    rw [masterCertKernel_apply, show masterCertCoeff kc = ϑ from rfl, hϑ_diag,
      show (1 - (R : ℂ))⁻¹ = (((1 - R)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    exact h1
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with h1 | hgt
  · rw [← h1, sub_self, _root_.inv_zero, mul_zero] at hre; linarith
  · have hneg : (1 - R)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have hprod_le : (q ⟨z, hz⟩ ⟨z, hz⟩).re * (1 - R)⁻¹ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq_diag.1 hneg.le
    linarith

/-- If `(k, ℓ)` is a pair of normalized diagonal holomorphic kernels on `Ω` and `ℓ = q * s` on `Ω`
for a positive-semidefinite kernel `q` and the master certificate `s = masterCertKernel kc`, then
`masterCertKernel kc` is a strong Shimorin certificate for `(k, ℓ)` on `Ω`. -/
theorem isStrongShimorinCertificate_masterCertKernel_of_posSemidef_mul {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hdiv : ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
      ∀ z w : Ω, ℓ z.1 w.1 = q z w * masterCertKernel kc z.1 w.1) :
    IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z w : Ω ↦ masterCertKernel kc z.1 w.1) := by
  have hΩ_sub : Ω ⊆ diagUnitDomain (masterCertCoeff kc) :=
    subset_diagUnitDomain_of_posSemidef_mul_masterCertKernel hk hℓ hdiv
  have hs_cp : IsCompletePickKernel (fun z w : Ω ↦ masterCertKernel kc z.1 w.1) :=
    isCompletePickKernel_masterCertKernel (fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le)
      hΩ_sub
  rcases masterCertDefect_holomorphic_and_factorization hk with ⟨-, -, -, -, -, hh_psd, hh_fac⟩
  obtain ⟨q, hq_psd, hq_eq⟩ := hdiv
  let ι : Ω → diagUnitDomain (masterCertCoeff kc) := fun z ↦ ⟨z.1, hΩ_sub z.2⟩
  refine isStrongShimorinCertificate_iff.mpr ⟨hs_cp,
    ⟨fun z w : Ω ↦ 1 - Complex.diagSeriesKernel kc z.1 w.1 *
        (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z.1 w.1),
      hh_psd.submatrix ι, fun z w ↦ ?_⟩,
    ⟨q, hq_psd, fun z w ↦ by rw [hq_eq z w, mul_comm]⟩⟩
  rw [hk.isDiagHolomorphicKernelOn.eq_diagSeriesKernel z.2 w.2]
  exact hh_fac z.1 (hΩ_sub z.2) w.1 (hΩ_sub w.2)

end MasterCertificateQuotient

/-! ### 3. Complete Characterization for Normalized Diagonal Holomorphic Pairs -/

section NormalizedCharacterization

variable {g : ℕ}

/-- Maximal domain chain `Ω ⊆ Ω_ℓ ⊆ Ω_ϑ^1 = Ω_s ⊆ Ω_k ⊆ Ω_ϑ` for a complete Pick pair of
normalized diagonal holomorphic kernels. -/
theorem domains_of_isCompletePickPair_normalized {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) :
    Ω ⊆ Complex.diagConvDomain ℓc ∧
      Complex.diagConvDomain ℓc ⊆ diagUnitDomain (masterCertCoeff kc) ∧
      diagUnitDomain (masterCertCoeff kc) =
        Complex.diagConvDomain (recipDiagCoeff (masterCertCoeff kc)) ∧
      diagUnitDomain (masterCertCoeff kc) ⊆ Complex.diagConvDomain kc ∧
      Complex.diagConvDomain kc ⊆ Complex.diagConvDomain (masterCertCoeff kc) := by
  have hCC := isCompleteCaratheodoryPair_of_isCompletePickPair_normalized hk hℓ hcp
  rcases domains_and_strongShimorinCertificate_of_isCompleteCaratheodoryPair hk hℓ hCC with
    ⟨hΩℓ, hℓϑ, -, -⟩
  rcases masterCert_domains_of_normalizedDiagHolomorphic hk with ⟨hrec, hϑk, hkϑ⟩
  exact ⟨hΩℓ, hℓϑ, hrec.symm, hϑk, hkϑ⟩

/-- Seven-way equivalence characterizing complete Pick pairs of normalized diagonal holomorphic
kernels via complete Carathéodory interpolation, the master certificate, quotient positivity,
diagonal holomorphic strong Shimorin certificates, strong Shimorin certificates, and Shimorin
certificates. -/
theorem isCompletePickPair_normalizedDiagHolomorphic_tfae {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    List.TFAE [
      IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc,
      IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z w : Ω ↦ masterCertKernel kc z.1 w.1),
      ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
        ∀ z w : Ω, ℓ z.1 w.1 = q z w * masterCertKernel kc z.1 w.1,
      ∃ (s : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (sc : (Fin g → ℕ) → ℝ),
        IsDiagHolomorphicKernelOn Ω s sc ∧
          IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
            (fun z w : Ω ↦ s z.1 w.1),
      HasStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      HasShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
    ] := by
  have hkd := hk.isDiagHolomorphicKernelOn
  have hℓd := hℓ.isDiagHolomorphicKernelOn
  tfae_have 1 → 2 := isCompleteCaratheodoryPair_of_isCompletePickPair_normalized hk hℓ
  tfae_have 2 → 3 := fun hCC ↦
    (domains_and_strongShimorinCertificate_of_isCompleteCaratheodoryPair hk hℓ hCC).2.2.2
  tfae_have 3 → 4 := fun hstr ↦ by
    obtain ⟨q, hq_psd, hq_eq⟩ := (isStrongShimorinCertificate_iff.mp hstr).2.2
    exact ⟨q, hq_psd, fun z w ↦ by rw [hq_eq z w, mul_comm]⟩
  tfae_have 4 → 3 := isStrongShimorinCertificate_masterCertKernel_of_posSemidef_mul hk hℓ
  tfae_have 4 → 5 := fun hdiv ↦ by
    have hΩ_sub := subset_diagUnitDomain_of_posSemidef_mul_masterCertKernel hk hℓ hdiv
    have hstr := isStrongShimorinCertificate_masterCertKernel_of_posSemidef_mul hk hℓ hdiv
    have hm := (isNormalizedDiagHolomorphicKernelOn_masterCertKernel hk).isDiagHolomorphicKernelOn
    refine ⟨masterCertKernel kc, recipDiagCoeff (masterCertCoeff kc), ?_, hstr⟩
    rw [isDiagHolomorphicKernelOn_iff_diagConvDomain]
    exact ⟨hkd.isOpen, hkd.isPreconnected, hkd.zero_mem, hm.coeff_pos,
      hΩ_sub.trans hm.subset_diagConvDomain,
      fun z hz w hw ↦ hm.eq_diagSeriesKernel (hΩ_sub hz) (hΩ_sub hw)⟩
  tfae_have 5 → 6 := fun ⟨s, _, _, hstr⟩ ↦
    hasStrongShimorinCertificate_iff.mpr ⟨fun z w : Ω ↦ s z.1 w.1, hstr⟩
  tfae_have 6 → 7 := hasShimorinCertificate_of_hasStrongShimorinCertificate
    hkd.isHolomorphicKernelOn.posSemidef
    (diag_ne_zero_of_isDiagHolomorphicKernelOn hkd)
    (diag_ne_zero_of_isDiagHolomorphicKernelOn hℓd)
  tfae_have 7 → 1 := isCompletePickPair_of_hasShimorinCertificate
    hkd.isHolomorphicKernelOn.posSemidef
    hℓd.isHolomorphicKernelOn.posSemidef
    (diag_ne_zero_of_isDiagHolomorphicKernelOn hkd)
  tfae_finish

/-- A normalized diagonal holomorphic pair `(k, ℓ)` is a complete Pick pair on `Ω` if and only if
`masterCertKernel kc` is a strong Shimorin certificate for `(k, ℓ)` on `Ω`. -/
theorem isCompletePickPair_iff_isStrongShimorinCertificate_masterCertKernel {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z w : Ω ↦ masterCertKernel kc z.1 w.1) :=
  (isCompletePickPair_normalizedDiagHolomorphic_tfae hk hℓ).out 1 3

/-- A normalized diagonal holomorphic pair `(k, ℓ)` is a complete Pick pair on `Ω` if and only if
`ℓ = q * masterCertKernel kc` on `Ω` for a positive-semidefinite kernel `q`. -/
theorem isCompletePickPair_iff_exists_posSemidef_mul_masterCertKernel {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
        ∀ z w : Ω, ℓ z.1 w.1 = q z w * masterCertKernel kc z.1 w.1 :=
  (isCompletePickPair_normalizedDiagHolomorphic_tfae hk hℓ).out 1 4

/-- A normalized diagonal holomorphic pair `(k, ℓ)` is a complete Pick pair on `Ω` if and only if
`masterCertCoeff kc` is a formal Shimorin certificate for `(kc, ℓc)`. -/
theorem isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      IsFormalShimorinCertificate kc ℓc (masterCertCoeff kc) :=
  ((isCompletePickPair_normalizedDiagHolomorphic_tfae hk hℓ).out 1 2).trans
    (isCompleteCaratheodoryPair_iff_isFormalShimorinCertificate_masterCertCoeff hk hℓ)

/-- Domain independence of the complete Pick property for normalized diagonal holomorphic pairs
sharing the same coefficient sequences `(kc, ℓc)`. -/
theorem isCompletePickPair_normalizedDiagHolomorphic_iff_on_domain {Ω₁ Ω₂ : Set (Fin g → ℂ)}
    {k₁ ℓ₁ k₂ ℓ₂ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk₁ : IsNormalizedDiagHolomorphicKernelOn Ω₁ k₁ kc)
    (hℓ₁ : IsNormalizedDiagHolomorphicKernelOn Ω₁ ℓ₁ ℓc)
    (hk₂ : IsNormalizedDiagHolomorphicKernelOn Ω₂ k₂ kc)
    (hℓ₂ : IsNormalizedDiagHolomorphicKernelOn Ω₂ ℓ₂ ℓc) :
    IsCompletePickPair (fun z w : Ω₁ ↦ k₁ z.1 w.1) (fun z w : Ω₁ ↦ ℓ₁ z.1 w.1) ↔
      IsCompletePickPair (fun z w : Ω₂ ↦ k₂ z.1 w.1) (fun z w : Ω₂ ↦ ℓ₂ z.1 w.1) :=
  (isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk₁ hℓ₁).trans
    (isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk₂ hℓ₂).symm

end NormalizedCharacterization

/-! ### 4. Headline Introduction Theorems -/

section HeadlineTheorems

variable {g : ℕ}

/-- Refined characterization for normalized diagonal holomorphic pairs: domain inclusions
`Ω ⊆ Ω_ℓ ⊆ Ω_ϑ^1 ⊆ Ω_k` together with the five-way equivalence between `IsCompletePickPair`,
`HasShimorinCertificate`, `HasStrongShimorinCertificate`, strong Shimorin certification by
`masterCertKernel kc`, and positive-semidefinite quotient factorization `ℓ = q * s`. -/
theorem introextmain_domains_and_tfae {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    (IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) →
      Ω ⊆ Complex.diagConvDomain ℓc ∧
        Complex.diagConvDomain ℓc ⊆ diagUnitDomain (masterCertCoeff kc) ∧
        diagUnitDomain (masterCertCoeff kc) ⊆ Complex.diagConvDomain kc) ∧
    List.TFAE [
      IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      HasShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      HasStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1),
      IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z w : Ω ↦ masterCertKernel kc z.1 w.1),
      ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
        ∀ z w : Ω, ℓ z.1 w.1 = q z w * masterCertKernel kc z.1 w.1
    ] := by
  refine ⟨fun hcp ↦ ?_, ?_⟩
  · rcases domains_of_isCompletePickPair_normalized hk hℓ hcp with ⟨h1, h2, -, h4, -⟩
    exact ⟨h1, h2, h4⟩
  · have htfae := isCompletePickPair_normalizedDiagHolomorphic_tfae hk hℓ
    tfae_have 1 ↔ 2 := htfae.out 1 7
    tfae_have 1 ↔ 3 := htfae.out 1 6
    tfae_have 1 ↔ 4 := htfae.out 1 3
    tfae_have 1 ↔ 5 := htfae.out 1 4
    tfae_finish

private lemma isCompletePickPair_normalize_iff {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ ((kc 0 : ℂ))⁻¹ * k z.1 w.1)
        (fun z w : Ω ↦ ((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1) ↔
      IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
  simpa only [Complex.ofReal_inv] using
    isCompletePickPair_pos_mul_iff (k := fun z w : Ω ↦ k z.1 w.1)
      (ℓ := fun z w : Ω ↦ ℓ z.1 w.1) (inv_pos.mpr (hk.coeff_pos 0)) (inv_pos.mpr (hℓ.coeff_pos 0))

/-- A pair `(k, ℓ)` of (not necessarily normalized) diagonal holomorphic kernels on `Ω` is a
complete Pick pair if and only if it is a complete Carathéodory pair. -/
theorem isCompletePickPair_iff_isCompleteCaratheodoryPair {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc :=
  calc IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      ↔ IsCompletePickPair (fun z w : Ω ↦ ((kc 0 : ℂ))⁻¹ * k z.1 w.1)
          (fun z w : Ω ↦ ((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1) :=
        (isCompletePickPair_normalize_iff hk hℓ).symm
    _ ↔ IsCompleteCaratheodoryPair (Ω := Ω)
          (fun z w ↦ ((kc 0 : ℂ))⁻¹ * k z w) (fun z w ↦ ((ℓc 0 : ℂ))⁻¹ * ℓ z w)
          (fun a ↦ (kc 0)⁻¹ * kc a) (fun a ↦ (ℓc 0)⁻¹ * ℓc a) :=
        (isCompletePickPair_normalizedDiagHolomorphic_tfae hk.normalize hℓ.normalize).out 1 2
    _ ↔ HasMatrixCompleteCaratheodory (fun a ↦ (kc 0)⁻¹ * kc a) (fun a ↦ (ℓc 0)⁻¹ * ℓc a) :=
        isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory
          hk.normalize.isDiagHolomorphicKernelOn hℓ.normalize.isDiagHolomorphicKernelOn
    _ ↔ HasMatrixCompleteCaratheodory kc ℓc :=
        hasMatrixCompleteCaratheodory_normalize_iff hk.coeff_pos hℓ.coeff_pos
    _ ↔ IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc :=
        (isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk hℓ).symm

/-- A pair `(k, ℓ)` of (not necessarily normalized) diagonal holomorphic kernels on `Ω` is a
complete Pick pair if and only if it possesses a strong Shimorin certificate on `Ω`. -/
theorem isCompletePickPair_iff_hasStrongShimorinCertificate {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      HasStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
  have hstr_norm :
      HasStrongShimorinCertificate (fun z w : Ω ↦ ((kc 0 : ℂ))⁻¹ * k z.1 w.1)
          (fun z w : Ω ↦ ((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1) ↔
        HasStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
    simpa only [Complex.ofReal_inv] using
      hasStrongShimorinCertificate_pos_mul_iff (k := fun z w : Ω ↦ k z.1 w.1)
        (ℓ := fun z w : Ω ↦ ℓ z.1 w.1) (inv_pos.mpr (hk.coeff_pos 0)) (inv_pos.mpr (hℓ.coeff_pos 0))
  exact (isCompletePickPair_normalize_iff hk hℓ).symm.trans <|
    ((isCompletePickPair_normalizedDiagHolomorphic_tfae hk.normalize hℓ.normalize).out 1 6).trans
      hstr_norm

/-- A pair `(k, ℓ)` of (not necessarily normalized) diagonal holomorphic kernels on `Ω` is a
complete Pick pair if and only if it possesses a Shimorin certificate on `Ω`. -/
theorem isCompletePickPair_iff_hasShimorinCertificate {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      HasShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
  have hsh_norm :
      HasShimorinCertificate (fun z w : Ω ↦ ((kc 0 : ℂ))⁻¹ * k z.1 w.1)
          (fun z w : Ω ↦ ((ℓc 0 : ℂ))⁻¹ * ℓ z.1 w.1) ↔
        HasShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
    simpa only [Complex.ofReal_inv] using
      hasShimorinCertificate_pos_mul_iff (k := fun z w : Ω ↦ k z.1 w.1)
        (ℓ := fun z w : Ω ↦ ℓ z.1 w.1) (inv_pos.mpr (hk.coeff_pos 0)) (inv_pos.mpr (hℓ.coeff_pos 0))
  exact (isCompletePickPair_normalize_iff hk hℓ).symm.trans <|
    ((isCompletePickPair_normalizedDiagHolomorphic_tfae hk.normalize hℓ.normalize).out 1 7).trans
      hsh_norm

end HeadlineTheorems

/-! ### 5. Minimality of the Master Certificate: Unrestricted Disproof and Sharp Repair -/

section MasterCertificateMinimality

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

private lemma isStrongShimorinCertificate_comp_equiv {X Y : Type*} (e : X ≃ Y)
    {k ℓ s : Y → Y → ℂ} (hstr : IsStrongShimorinCertificate k ℓ s) :
    IsStrongShimorinCertificate (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y))
      (fun x y ↦ s (e x) (e y)) := by
  rcases isStrongShimorinCertificate_iff.mp hstr with
    ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨q, hq_psd, hℓ_fac⟩⟩
  refine isStrongShimorinCertificate_iff.mpr
    ⟨isCompletePickKernel_iff.mpr (isCompletePickPair_comp_equiv e (isCompletePickKernel_iff.mp
      hs_cp)),
      ⟨fun x y ↦ h (e x) (e y), hh_psd.submatrix e, fun x y ↦ hk_fac (e x) (e y)⟩,
      ⟨fun x y ↦ q (e x) (e y), hq_psd.submatrix e, fun x y ↦ hℓ_fac (e x) (e y)⟩⟩

private lemma finOne_norm_eq (z : Fin 1 → ℂ) : ‖z‖ = ‖z 0‖ := by
  refine le_antisymm ?_ (norm_le_pi_norm z 0)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (z 0))]
  intro i; fin_cases i; exact le_rfl

private def ballFinOneEquiv (r : ℝ) :
    Metric.ball (0 : Fin 1 → ℂ) r ≃ Metric.ball (0 : ℂ) r where
  toFun z := ⟨z.1 0, by
    have hz := z.2
    rw [mem_ball_zero_iff, finOne_norm_eq] at hz
    exact mem_ball_zero_iff.mpr hz⟩
  invFun u := ⟨fun _ ↦ u.1, by
    have hu := u.2
    rw [mem_ball_zero_iff] at hu
    rw [mem_ball_zero_iff, finOne_norm_eq]
    exact hu⟩
  left_inv z := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := rfl

private lemma isNormalizedDiagHolomorphicKernelOn_szegoNineFinOne :
    IsNormalizedDiagHolomorphicKernelOn (Metric.ball (0 : Fin 1 → ℂ) (1 / 3))
      (fun z w : Fin 1 → ℂ ↦ (1 - 9 * z 0 * starRingEnd ℂ (w 0))⁻¹)
      (fun a : Fin 1 → ℕ ↦ (9 : ℝ) ^ a 0) := by
  let Ω : Set (Fin 1 → ℂ) := Metric.ball (0 : Fin 1 → ℂ) (1 / 3)
  let ℓ : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ := fun z w ↦ (1 - 9 * z 0 * starRingEnd ℂ (w 0))⁻¹
  let ℓc : (Fin 1 → ℕ) → ℝ := fun a ↦ (9 : ℝ) ^ a 0
  have hsum (z : Fin 1 → ℂ) (hz : z ∈ Ω) (w : Fin 1 → ℂ) (hw : w ∈ Ω) :
      HasSum (fun a : Fin 1 → ℕ ↦ (ℓc a : ℂ) * ∏ j : Fin 1, (z j * starRingEnd ℂ (w j)) ^ a j)
        (ℓ z w) := by
    have hz' : ‖z 0‖ < 1 / 3 := by simpa [Ω, mem_ball_zero_iff, finOne_norm_eq] using hz
    have hw' : ‖w 0‖ < 1 / 3 := by simpa [Ω, mem_ball_zero_iff, finOne_norm_eq] using hw
    have hlt : ‖(9 : ℂ) * (z 0 * starRingEnd ℂ (w 0))‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, RCLike.norm_conj]
      nlinarith [norm_nonneg (z 0), norm_nonneg (w 0)]
    let eN : (Fin 1 → ℕ) ≃ ℕ :=
      ⟨fun a ↦ a 0, fun n _ ↦ n, fun a ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    have hgeom := hasSum_geometric_of_norm_lt_one hlt
    rw [show (1 - (9 : ℂ) * (z 0 * starRingEnd ℂ (w 0)))⁻¹ = ℓ z w by dsimp only [ℓ]; ring_nf]
      at hgeom
    exact (eN.hasSum_iff.mpr hgeom).congr_fun fun a ↦ by
      simp [eN, ℓc, mul_pow]
  rw [isNormalizedDiagHolomorphicKernelOn_iff, isDiagHolomorphicKernelOn_iff_diagConvDomain]
  refine ⟨⟨Metric.isOpen_ball, (convex_ball (0 : Fin 1 → ℂ) (1 / 3)).isPreconnected,
    Metric.mem_ball_self (by norm_num), fun _ ↦ by positivity, fun x hx ↦ ?_,
    fun z hz w hw ↦ ?_⟩, by simp⟩
  · rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
    refine ⟨r, hr, fun y hy ↦ (Complex.reCLM.hasSum (hsum y (hball hy) y (hball hy))).summable.congr
      fun a ↦ ?_⟩
    have hprod : (∏ j : Fin 1, (y j * starRingEnd ℂ (y j)) ^ a j) =
        ((∏ j : Fin 1, ‖y j‖ ^ (2 * a j) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
    rw [Complex.reCLM_apply, hprod, ← Complex.ofReal_mul, Complex.ofReal_re,
      abs_of_pos (by positivity : 0 < ℓc a)]
  · rw [Complex.diagSeriesKernel_def]; exact (hsum z hz w hw).tsum_eq.symm

/-- Explicit counterexample showing that the master certificate `masterCertKernel kc` does not
divide every (possibly non-diagonal) strong Shimorin certificate for a normalized diagonal
holomorphic complete Pick pair `(k, ℓ)` on a domain `Ω ⊆ diagUnitDomain (masterCertCoeff kc)`. -/
theorem exists_nonDiag_strongShimorinCertificate_not_div_masterCertKernel :
    let Ω : Set (Fin 1 → ℂ) := Metric.ball (0 : Fin 1 → ℂ) (1 / 3)
    let k : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ := prodBergmanKernel ![2]
    let kc : (Fin 1 → ℕ) → ℝ := prodBergmanCoeff ![2]
    let ℓ : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ :=
      fun z w ↦ (1 - 9 * z 0 * starRingEnd ℂ (w 0))⁻¹
    let ℓc : (Fin 1 → ℕ) → ℝ := fun a ↦ (9 : ℝ) ^ a 0
    IsNormalizedDiagHolomorphicKernelOn Ω k kc ∧
      IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc ∧
      Ω ⊆ diagUnitDomain (masterCertCoeff kc) ∧
      IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ∧
      ∃ sTilde : Ω → Ω → ℂ,
        IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) sTilde ∧
        ¬ ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
          ∀ z w : Ω, sTilde z w = masterCertKernel kc z.1 w.1 * q z w := by
  intro Ω k kc ℓ ℓc
  have hp : ∀ i : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; norm_num
  have hΩ_sub_poly : Ω ⊆ {z : Fin 1 → ℂ | ∀ i, ‖z i‖ < 1} := fun z hz i ↦ by
    fin_cases i
    have hz' : ‖z 0‖ < 1 / 3 := by simpa [Ω, mem_ball_zero_iff, finOne_norm_eq] using hz
    change ‖z 0‖ < 1
    linarith
  have hk_poly := isNormalizedDiagHolomorphicKernelOn_prodBergmanKernel hp
  have hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc := by
    rw [isNormalizedDiagHolomorphicKernelOn_iff, isDiagHolomorphicKernelOn_iff_diagConvDomain]
    exact ⟨⟨Metric.isOpen_ball, (convex_ball (0 : Fin 1 → ℂ) (1 / 3)).isPreconnected,
      Metric.mem_ball_self (by norm_num), hk_poly.isDiagHolomorphicKernelOn.coeff_pos,
      hΩ_sub_poly.trans hk_poly.isDiagHolomorphicKernelOn.subset_diagConvDomain,
      fun z hz w hw ↦ hk_poly.isDiagHolomorphicKernelOn.eq_diagSeriesKernel
        (hΩ_sub_poly hz) (hΩ_sub_poly hw)⟩, hk_poly.coeff_zero⟩
  have hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc :=
    isNormalizedDiagHolomorphicKernelOn_szegoNineFinOne
  have hΩ_sub_unit : Ω ⊆ diagUnitDomain (masterCertCoeff kc) := by
    rw [diagUnitDomain_masterCertCoeff_prodBergmanCoeff hp]
    intro z hz
    have hz' : ‖z 0‖ < 1 / 3 := by simpa [Ω, mem_ball_zero_iff, finOne_norm_eq] using hz
    change ∑ i : Fin 1, ((![2] : Fin 1 → ℕ) i : ℝ) * ‖z i‖ ^ 2 < 1
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_ofNat]
    nlinarith [norm_nonneg (z 0)]
  let e : Ω ≃ Metric.ball (0 : ℂ) (1 / 3) := ballFinOneEquiv (1 / 3)
  have hk_eq (z w : Ω) : k z.1 w.1 = bergmanKernel (e z).1 (e w).1 := by
    simp [k, e, ballFinOneEquiv, prodBergmanKernel_apply, bergmanKernel_apply]
  have hℓ_eq (z w : Ω) : ℓ z.1 w.1 = (1 - 9 * (e z).1 * conj (e w).1)⁻¹ := by
    simp [ℓ, e, ballFinOneEquiv]
  have hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
    have htrans := isCompletePickPair_comp_equiv e isCompletePickPair_bergman_szegoNine
    exact (show (fun z w : Ω ↦ bergmanKernel (e z).1 (e w).1) = fun z w : Ω ↦ k z.1 w.1 from
      funext₂ fun z w ↦ (hk_eq z w).symm) ▸
      (show (fun z w : Ω ↦ (1 - 9 * (e z).1 * conj (e w).1)⁻¹) = fun z w : Ω ↦ ℓ z.1 w.1 from
        funext₂ fun z w ↦ (hℓ_eq z w).symm) ▸ htrans
  refine ⟨hk, hℓ, hΩ_sub_unit, hcp, ?_⟩
  have hmaster : IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z w : Ω ↦ masterCertKernel kc z.1 w.1) :=
    (isCompletePickPair_iff_isStrongShimorinCertificate_masterCertKernel hk hℓ).mp hcp
  have hmaster_ℂ : IsStrongShimorinCertificate
      (fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ bergmanKernel z.1 w.1)
      (fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ (1 - 9 * z.1 * conj w.1)⁻¹)
      (fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ masterCertKernel kc (e.symm z).1 (e.symm w).1) := by
    have htr := isStrongShimorinCertificate_comp_equiv e.symm hmaster
    have hk' : (fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ k (e.symm z).1 (e.symm w).1) =
        fun z w ↦ bergmanKernel z.1 w.1 := funext₂ fun z w ↦ by
      rw [hk_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hℓ' : (fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ ℓ (e.symm z).1 (e.symm w).1) =
        fun z w ↦ (1 - 9 * z.1 * conj w.1)⁻¹ := funext₂ fun z w ↦ by
      rw [hℓ_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hk' ▸ hℓ' ▸ htr
  by_contra hforall
  push Not at hforall
  refine not_exists_min_strongShimorinCert_bergman_szegoNine
    ⟨fun z w ↦ masterCertKernel kc (e.symm z).1 (e.symm w).1, hmaster_ℂ, fun s' hs'_cert ↦ ?_⟩
  have hs'_pull : IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z w : Ω ↦ s' (e z) (e w)) := by
    have htr := isStrongShimorinCertificate_comp_equiv e hs'_cert
    exact (show (fun z w : Ω ↦ bergmanKernel (e z).1 (e w).1) = fun z w : Ω ↦ k z.1 w.1 from
      funext₂ fun z w ↦ (hk_eq z w).symm) ▸
      (show (fun z w : Ω ↦ (1 - 9 * (e z).1 * conj (e w).1)⁻¹) = fun z w : Ω ↦ ℓ z.1 w.1 from
        funext₂ fun z w ↦ (hℓ_eq z w).symm) ▸ htr
  obtain ⟨q, hq_psd, hq_eq⟩ := hforall (fun z w : Ω ↦ s' (e z) (e w)) hs'_pull
  refine ⟨fun z w ↦ q (e.symm z) (e.symm w), hq_psd.submatrix e.symm, fun z w ↦ ?_⟩
  simpa only [Equiv.apply_symm_apply] using hq_eq (e.symm z) (e.symm w)

/-- Disproof of the unrestricted universal minimality claim for `masterCertKernel kc` when the
competing strong Shimorin certificate `sTilde` is not assumed to be diagonal holomorphic. -/
theorem not_canoncorol_unrestricted :
    ¬ ∀ (g : ℕ) (Ω : Set (Fin g → ℂ))
        (k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc ℓc : (Fin g → ℕ) → ℝ),
        IsNormalizedDiagHolomorphicKernelOn Ω k kc →
        IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc →
        Ω ⊆ diagUnitDomain (masterCertCoeff kc) →
        IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) →
        ∀ sTilde : Ω → Ω → ℂ,
          IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
            sTilde →
          ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
            ∀ z w : Ω, sTilde z w = masterCertKernel kc z.1 w.1 * q z w := by
  intro hall
  rcases exists_nonDiag_strongShimorinCertificate_not_div_masterCertKernel with
    ⟨hk, hℓ, hsub, hcp, sTilde, hsTilde_cert, hnot⟩
  exact hnot (hall 1 _ _ _ _ _ hk hℓ hsub hcp sTilde hsTilde_cert)

/-- Sharp minimality of the master certificate among diagonal holomorphic strong Shimorin
certificates: if `k` is normalized diagonal holomorphic on `Ω` and `sTilde` is a diagonal
holomorphic strong Shimorin certificate for `(k, ℓ)` on `Ω`, then there exists a
positive-semidefinite kernel `q` on `Ω` such that `sTilde = masterCertKernel kc * q` on `Ω`. -/
theorem exists_posSemidef_mul_masterCertKernel_of_isDiagHolomorphic_strongShimorinCertificate
    {g : ℕ} {Ω : Set (Fin g → ℂ)} {k ℓ sTilde : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {kc sc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hsTilde_diag : IsDiagHolomorphicKernelOn Ω sTilde sc)
    (hsTilde_cert : IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ sTilde z.1 w.1)) :
    ∃ q : Ω → Ω → ℂ, Matrix.PosSemidef q ∧
      ∀ z w : Ω, sTilde z.1 w.1 = masterCertKernel kc z.1 w.1 * q z w := by
  rcases isStrongShimorinCertificate_iff.mp hsTilde_cert with ⟨hs_cp, hh, -⟩
  have h1_psd : Matrix.PosSemidef (fun _ _ : Ω ↦ (1 : ℂ)) := by
    have heq : (fun _ _ : Ω ↦ star (1 : ℂ) * (1 : ℂ)) = fun _ _ : Ω ↦ (1 : ℂ) := by
      ext _ _; simp
    exact heq ▸ TauCeti.posSemidef_rankOne (fun _ : Ω ↦ (1 : ℂ))
  have hstr_ks : HasStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1)
      (fun z w : Ω ↦ sTilde z.1 w.1) :=
    hasStrongShimorinCertificate_iff.mpr ⟨fun z w : Ω ↦ sTilde z.1 w.1,
      isStrongShimorinCertificate_iff.mpr ⟨hs_cp, hh,
        ⟨fun _ _ ↦ 1, h1_psd, fun _ _ ↦ (mul_one _).symm⟩⟩⟩
  have hcp_ks : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ sTilde z.1 w.1) :=
    (isCompletePickPair_iff_hasStrongShimorinCertificate
      hk.isDiagHolomorphicKernelOn hsTilde_diag).mpr hstr_ks
  have hsc0 : 0 < sc 0 := hsTilde_diag.coeff_pos 0
  have hcp_norm : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1)
      (fun z w : Ω ↦ ((sc 0 : ℂ))⁻¹ * sTilde z.1 w.1) := by
    have h1 : (fun z w : Ω ↦ ((1 : ℝ) : ℂ) * k z.1 w.1) = fun z w : Ω ↦ k z.1 w.1 :=
      funext₂ fun _ _ ↦ by simp
    have h2 : (fun z w : Ω ↦ (((sc 0)⁻¹ : ℝ) : ℂ) * sTilde z.1 w.1) =
        fun z w : Ω ↦ ((sc 0 : ℂ))⁻¹ * sTilde z.1 w.1 :=
      funext₂ fun _ _ ↦ by rw [Complex.ofReal_inv]
    exact h1 ▸ h2 ▸ (isCompletePickPair_pos_mul_iff one_pos (inv_pos.mpr hsc0)).mpr hcp_ks
  obtain ⟨q₀, hq₀_psd, hq₀_eq⟩ :=
    (isCompletePickPair_iff_exists_posSemidef_mul_masterCertKernel hk hsTilde_diag.normalize).mp
      hcp_norm
  refine ⟨fun z w ↦ (sc 0 : ℂ) * q₀ z w, posSemidef_ofReal_mul hsc0.le hq₀_psd, fun z w ↦ ?_⟩
  have h1 := congrArg ((sc 0 : ℂ) * ·) (hq₀_eq z w)
  have hsc0c : (sc 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc0.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hsc0c, one_mul] at h1
  rw [h1]; ring

end MasterCertificateMinimality

end Papers.arxiv_2405_16319

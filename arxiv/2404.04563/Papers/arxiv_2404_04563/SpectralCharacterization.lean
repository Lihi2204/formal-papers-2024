module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Shiho Oi, "Multiplicatively
   spectrum-preserving maps on $C^{*}$-algebras", arXiv:2404.04563 (v1),
   https://arxiv.org/abs/2404.04563v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Spectral Characterizations of Self-Adjoint Elements in Unital $C^*$-Algebras

This module formalizes the spectral characterization lemmas of Section 2 of Michiya Mori and
Shiho Oi, *Multiplicatively spectrum-preserving maps on $C^*$-algebras* (`arXiv:2404.04563v1`),
under standard Lean axioms.

In a unital $C^*$-algebra $A$, we establish:
1. Annihilation of products by positive square roots: if $x \in A_+$ and $y \in A$ satisfy
   $x y = 0$ (respectively $y x = 0$), then $x^{1/2} y = 0$ (respectively $y x^{1/2} = 0$).
2. Jacobson's nonzero spectral symmetry $\sigma(a b) \setminus \{0\} = \sigma(b a) \setminus \{0\}$
   for arbitrary elements $a, b$ of a unital $\mathbb{C}$-algebra.
3. Orthogonal-corner characterization via real product spectra: for $x \in A_{\mathrm{sa}}$,
   $\sigma(x y) \subseteq \mathbb{R}$ for every $y \in A_{\mathrm{sa}}$ if and only if
   $x_+ y x_- = 0$ for every $y \in A$.
4. Uniqueness of self-adjoint elements from spectra against strictly positive elements: if
   $a, b \in A_{\mathrm{sa}}$ satisfy $\sigma(a y) = \sigma(b y)$ for every strictly positive
   (positive invertible) $y \in A_+^{-1}$, then $a = b$.

## Main declarations

- `Papers.arxiv_2404_04563.sqrt_mul_eq_zero_of_mul_eq_zero`: left annihilation by `CFC.sqrt x`
  from `0 ≤ x` and `x * y = 0`.
- `Papers.arxiv_2404_04563.mul_sqrt_eq_zero_of_mul_eq_zero`: right annihilation by `CFC.sqrt x`
  from `0 ≤ x` and `y * x = 0`.
- `Papers.arxiv_2404_04563.spectrum_mul_diff_zero_comm`: Jacobson's identity
  `spectrum ℂ (a * b) \ {0} = spectrum ℂ (b * a) \ {0}`.
- `Papers.arxiv_2404_04563.forall_isSelfAdjoint_spectrum_mul_subset_real_iff`: equivalence between
  `∀ y, IsSelfAdjoint y → spectrum ℂ (x * y) ⊆ Set.range Complex.ofReal` and
  `∀ y, x⁺ * y * x⁻ = 0` for self-adjoint `x`.
- `Papers.arxiv_2404_04563.mem_spectrum_add_iff_of_forall_isStrictlyPositive_spectrum_mul_eq`:
  invariance of `(μ : ℂ) ∈ spectrum ℂ (x + ·)` for `‖x‖ < |μ|` when `a` and `b` have identical
  product spectra against all strictly positive elements.
- `Papers.arxiv_2404_04563.max_norm_add_le_or_norm_add_eq`: norm dichotomy
  `max ‖x + a‖ ‖x + b‖ ≤ ‖x‖ ∨ ‖x + a‖ = ‖x + b‖` under equal product spectra against strictly
  positive elements.
- `Papers.arxiv_2404_04563.eq_of_forall_isStrictlyPositive_spectrum_mul_eq`: equality `a = b` of
  self-adjoint elements whose products with every strictly positive element have equal spectra.

## Source correspondence

- `main.tex` (`arXiv:2404.04563v1`, Section 2, lines 123–235):
  - Lemma 2 (`\label{lemma0}`, lines 136–140):
    `Papers.arxiv_2404_04563.sqrt_mul_eq_zero_of_mul_eq_zero`,
    `Papers.arxiv_2404_04563.mul_sqrt_eq_zero_of_mul_eq_zero`.
  - Equation (2) (`\label{abba}`, lines 146–149):
    `Papers.arxiv_2404_04563.spectrum_mul_diff_zero_comm`.
  - Lemma 3 (`\label{lemma2}`, lines 153–192):
    `Papers.arxiv_2404_04563.forall_isSelfAdjoint_spectrum_mul_subset_real_iff`.
  - Lemma 4 (`\label{lemma1}`, lines 195–202):
    `Papers.arxiv_2404_04563.mem_spectrum_add_iff_of_forall_isStrictlyPositive_spectrum_mul_eq`.
  - Corollary 5 (`\label{lemma5}`, lines 204–205):
    `Papers.arxiv_2404_04563.max_norm_add_le_or_norm_add_eq`.
  - Lemma 6 (`\label{spectrum}`, lines 209–235):
    `Papers.arxiv_2404_04563.eq_of_forall_isStrictlyPositive_spectrum_mul_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexStarModule

namespace Papers.arxiv_2404_04563

/-! ### Square-Root Annihilation and Jacobson's Nonzero Spectrum Symmetry -/

section SqrtAnnihilation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a unital $C^*$-algebra $A$, if $x \ge 0$ and $x y = 0$, then $x^{1/2} y = 0$. -/
theorem sqrt_mul_eq_zero_of_mul_eq_zero {x y : A} (hx : 0 ≤ x) (hxy : x * y = 0) :
    CFC.sqrt x * y = 0 := by
  rw [← star_mul_self_eq_zero]
  calc
    star (CFC.sqrt x * y) * (CFC.sqrt x * y)
        = star y * (CFC.sqrt x * CFC.sqrt x) * y := by
          rw [star_mul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq]
          simp only [mul_assoc]
    _ = star y * (x * y) := by rw [CFC.sqrt_mul_sqrt_self x hx, mul_assoc]
    _ = 0 := by rw [hxy, mul_zero]

/-- In a unital $C^*$-algebra $A$, if $x \ge 0$ and $y x = 0$, then $y x^{1/2} = 0$. -/
theorem mul_sqrt_eq_zero_of_mul_eq_zero {x y : A} (hx : 0 ≤ x) (hyx : y * x = 0) :
    y * CFC.sqrt x = 0 := by
  apply star_eq_zero.mp
  rw [star_mul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq]
  apply sqrt_mul_eq_zero_of_mul_eq_zero hx
  rw [← hx.isSelfAdjoint.star_eq, ← star_mul, hyx, star_zero]

end SqrtAnnihilation

section Jacobson

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Jacobson's nonzero spectral symmetry: for any elements $a, b$ in a unital $\mathbb{C}$-algebra,
$\sigma_{\mathbb{C}}(a b) \setminus \{0\} = \sigma_{\mathbb{C}}(b a) \setminus \{0\}$. -/
theorem spectrum_mul_diff_zero_comm (a b : A) :
    spectrum ℂ (a * b) \ {0} = spectrum ℂ (b * a) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, hne⟩ ↦ ⟨?_, hne⟩, fun ⟨hz, hne⟩ ↦ ⟨?_, hne⟩⟩
  · exact (spectrum.unit_mem_mul_comm (r := Units.mk0 z hne)).mp hz
  · exact (spectrum.unit_mem_mul_comm (r := Units.mk0 z hne)).mpr hz

end Jacobson

/-! ### Orthogonal Positive and Negative Parts via Real Product Spectra -/

section RealProductSpectrum

variable {A : Type*} [CStarAlgebra A]

/-- For a self-adjoint element $x$ of a unital $C^*$-algebra $A$, the product $x y$ has real
spectrum for every self-adjoint $y \in A$ if and only if $x_+ y x_- = 0$ for every $y \in A$. -/
theorem forall_isSelfAdjoint_spectrum_mul_subset_real_iff {x : A} (hx : IsSelfAdjoint x) :
    (∀ y : A, IsSelfAdjoint y → spectrum ℂ (x * y) ⊆ Set.range Complex.ofReal) ↔
      ∀ y : A, x⁺ * y * x⁻ = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hx_pos : 0 ≤ x⁺ := CFC.posPart_nonneg x
  have hx_neg : 0 ≤ x⁻ := CFC.negPart_nonneg x
  set sp : A := CFC.sqrt x⁺
  set sn : A := CFC.sqrt x⁻
  have hsp_sa : IsSelfAdjoint sp := (CFC.sqrt_nonneg x⁺).isSelfAdjoint
  have hsn_sa : IsSelfAdjoint sn := (CFC.sqrt_nonneg x⁻).isSelfAdjoint
  have hsp_sq : sp * sp = x⁺ := CFC.sqrt_mul_sqrt_self x⁺ hx_pos
  have hsn_sq : sn * sn = x⁻ := CFC.sqrt_mul_sqrt_self x⁻ hx_neg
  have hsp_sn : sp * sn = 0 :=
    mul_sqrt_eq_zero_of_mul_eq_zero hx_neg
      (sqrt_mul_eq_zero_of_mul_eq_zero hx_pos (CFC.posPart_mul_negPart x))
  have hsn_sp : sn * sp = 0 :=
    mul_sqrt_eq_zero_of_mul_eq_zero hx_pos
      (sqrt_mul_eq_zero_of_mul_eq_zero hx_neg (CFC.negPart_mul_posPart x))
  set u : A := sp + sn
  set d : A := sp - sn
  have hud : u * d = x := by
    have hexp : (sp + sn) * (sp - sn) = sp * sp - sp * sn + sn * sp - sn * sn := by noncomm_ring
    rw [hexp, hsp_sq, hsn_sq, hsp_sn, hsn_sp, sub_zero, add_zero, CFC.posPart_sub_negPart x hx]
  refine ⟨fun hreal ↦ ?_, fun horth y hy μ hμ ↦ ?_⟩
  · have hsa_orth : ∀ y : A, IsSelfAdjoint y → x⁺ * y * x⁻ = 0 := by
      intro y hy
      set z : A := sp * y * sn + sn * y * sp
      have hz_sa : IsSelfAdjoint z := by
        rw [IsSelfAdjoint, star_add, star_mul, star_mul, star_mul, star_mul,
          hsp_sa.star_eq, hsn_sa.star_eq, hy.star_eq, add_comm]
        simp only [z, mul_assoc]
      set v : A := d * z
      have huv : u * v = x * z := by rw [← mul_assoc, hud]
      have hsp_z : sp * z = x⁺ * y * sn := by
        have h1 : sp * (sp * y * sn + sn * y * sp) =
            (sp * sp) * y * sn + (sp * sn) * y * sp := by noncomm_ring
        rw [h1, hsp_sq, hsp_sn, zero_mul, zero_mul, add_zero]
      have hsn_z : sn * z = x⁻ * y * sp := by
        have h1 : sn * (sp * y * sn + sn * y * sp) =
            (sn * sp) * y * sn + (sn * sn) * y * sp := by noncomm_ring
        rw [h1, hsn_sp, hsn_sq, zero_mul, zero_mul, zero_add]
      set w : A := x⁺ * y * x⁻ - x⁻ * y * x⁺
      have hvu : v * u = w := by
        have hv_eq : v = x⁺ * y * sn - x⁻ * y * sp := by
          change (sp - sn) * z = _
          rw [sub_mul, hsp_z, hsn_z]
        rw [hv_eq]
        have h1 : (x⁺ * y * sn - x⁻ * y * sp) * (sp + sn) =
            x⁺ * y * (sn * sp) + x⁺ * y * (sn * sn) -
              x⁻ * y * (sp * sp) - x⁻ * y * (sp * sn) := by noncomm_ring
        rw [h1, hsn_sp, hsn_sq, hsp_sq, hsp_sn, mul_zero, zero_add, mul_zero, sub_zero]
      have hw_star : star w = -w := by
        simp only [w, star_sub, star_mul, hx_pos.isSelfAdjoint.star_eq,
          hx_neg.isSelfAdjoint.star_eq, hy.star_eq, mul_assoc, neg_sub]
      have hIw_sa : IsSelfAdjoint (Complex.I • w) := by
        rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I, hw_star, smul_neg,
          neg_smul, neg_neg]
      have hIw_spec : ∀ k ∈ spectrum ℂ (Complex.I • w), k = 0 := by
        intro k hk
        by_contra hk0
        have hk_im : k.im = 0 := hIw_sa.im_eq_zero_of_mem_spectrum hk
        let Iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
        set μ : ℂ := -Complex.I * k
        have hIμ : Iu • μ = k := by
          change Complex.I * (-Complex.I * k) = k
          rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        have hμ0 : μ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk0
        have hμ_w : μ ∈ spectrum ℂ w := by
          refine (spectrum.smul_mem_smul_iff (a := w) (s := μ) (r := Iu)).mp ?_
          simpa [Iu, hIμ] using hk
        have hμ_xz : μ ∈ spectrum ℂ (x * z) := by
          have hmem : μ ∈ spectrum ℂ (v * u) \ {0} := ⟨hvu.symm ▸ hμ_w, hμ0⟩
          rw [spectrum_mul_diff_zero_comm v u, huv] at hmem
          exact hmem.1
        obtain ⟨r, hr⟩ := hreal z hz_sa hμ_xz
        have hμ_im : μ.im = 0 := by rw [← hr, Complex.ofReal_im]
        have hk_re : k.re = 0 := by
          have hk_eq : k = Complex.I * μ := hIμ.symm
          rw [hk_eq, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
            hμ_im, neg_zero]
        exact hk0 (Complex.ext hk_re hk_im)
      have hw_zero : w = 0 := by
        nontriviality A
        have hnorm0 : ‖Complex.I • w‖ = 0 := by
          rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (Complex.I • w) hIw_sa with hmem | hmem
          · have h0 := hIw_spec _ (spectrum.algebraMap_mem ℂ hmem)
            exact Complex.ofReal_eq_zero.mp h0
          · have h0 := hIw_spec _ (spectrum.algebraMap_mem ℂ hmem)
            exact neg_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
        have hIw0 : Complex.I • w = 0 := norm_eq_zero.mp hnorm0
        exact (smul_eq_zero.mp hIw0).resolve_left Complex.I_ne_zero
      have hc_eq : x⁺ * y * x⁻ = x⁻ * y * x⁺ := sub_eq_zero.mp hw_zero
      set c : A := x⁺ * y * x⁻
      have hc_star : star c = c := by
        calc
          star c = x⁻ * y * x⁺ := by
            simp only [c, star_mul, hx_pos.isSelfAdjoint.star_eq, hx_neg.isSelfAdjoint.star_eq,
              hy.star_eq, mul_assoc]
          _ = c := hc_eq.symm
      rw [← star_mul_self_eq_zero, hc_star]
      calc
        (x⁺ * y * x⁻) * (x⁺ * y * x⁻)
            = x⁺ * y * (x⁻ * x⁺) * y * x⁻ := by noncomm_ring
        _ = 0 := by rw [CFC.negPart_mul_posPart x, mul_zero, zero_mul, zero_mul]
    intro y
    rw [← realPart_add_I_smul_imaginaryPart y, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      hsa_orth _ (ℜ y).prop, hsa_orth _ (ℑ y).prop, smul_zero, add_zero]
  · have h1 : sp * y * sn = 0 := by
      have hleft : sp * (y * x⁻) = 0 :=
        sqrt_mul_eq_zero_of_mul_eq_zero hx_pos (by rw [← mul_assoc, horth y])
      exact mul_sqrt_eq_zero_of_mul_eq_zero hx_neg (by rwa [mul_assoc])
    have h2 : sn * y * sp = 0 := by
      apply star_eq_zero.mp
      calc
        star (sn * y * sp) = sp * (y * sn) := by
          rw [star_mul, star_mul, hsp_sa.star_eq, hsn_sa.star_eq, hy.star_eq]
        _ = sp * y * sn := (mul_assoc sp y sn).symm
        _ = 0 := h1
    set v : A := d * y
    have huv : u * v = x * y := by rw [← mul_assoc, hud]
    have hvu : v * u = sp * y * sp - sn * y * sn := by
      change (sp - sn) * y * (sp + sn) = _
      have hexp : (sp - sn) * y * (sp + sn) =
          sp * y * sp + sp * y * sn - sn * y * sp - sn * y * sn := by noncomm_ring
      rw [hexp, h1, h2, add_zero, sub_zero]
    have hvu_sa : IsSelfAdjoint (v * u) := by
      rw [hvu, IsSelfAdjoint, star_sub, star_mul, star_mul, star_mul, star_mul,
        hsp_sa.star_eq, hsn_sa.star_eq, hy.star_eq]
      simp only [mul_assoc]
    by_cases hμ0 : μ = 0
    · exact ⟨0, hμ0 ▸ Complex.ofReal_zero⟩
    · have hmem : μ ∈ spectrum ℂ (u * v) \ {0} := ⟨huv.symm ▸ hμ, hμ0⟩
      rw [spectrum_mul_diff_zero_comm u v] at hmem
      exact ⟨μ.re, (hvu_sa.mem_spectrum_eq_re hmem.1).symm⟩

private lemma exists_real_mem_spectrum_abs_eq_norm [Nontrivial A] {z : A} (hz : IsSelfAdjoint z) :
    ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ z ∧ |μ| = ‖z‖ := by
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum z hz with hmem | hmem
  · exact ⟨‖z‖, spectrum.algebraMap_mem ℂ hmem, abs_of_nonneg (norm_nonneg z)⟩
  · exact ⟨-‖z‖, spectrum.algebraMap_mem ℂ hmem,
      by rw [abs_neg, abs_of_nonneg (norm_nonneg z)]⟩

end RealProductSpectrum

/-! ### Uniqueness of Self-Adjoint Elements from Strictly Positive Product Spectra -/

section StrictlyPositiveSpectrum

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma mem_spectrum_add_iff_of_norm_lt {a b x : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hspec : ∀ y : A, IsStrictlyPositive y → spectrum ℂ (a * y) = spectrum ℂ (b * y))
    (hx : IsSelfAdjoint x) {μ : ℝ} (hμ : ‖x‖ < μ) :
    (μ : ℂ) ∈ spectrum ℂ (x + a) ↔ (μ : ℂ) ∈ spectrum ℂ (x + b) := by
  set u : A := algebraMap ℝ A μ - x
  have hu_eq : u = algebraMap ℂ A (μ : ℂ) - x := by
    simp [u, IsScalarTower.algebraMap_apply ℝ ℂ A]
  have hu_nonneg : 0 ≤ u := by
    have hsub : 0 ≤ μ - ‖x‖ := (sub_pos.mpr hμ).le
    have h1 : x ≤ algebraMap ℝ A ‖x‖ := hx.le_algebraMap_norm_self
    have h2 : algebraMap ℝ A ‖x‖ ≤ algebraMap ℝ A μ := by
      rw [← sub_nonneg, ← map_sub, Algebra.algebraMap_eq_smul_one]
      exact smul_nonneg hsub zero_le_one
    exact sub_nonneg.mpr (h1.trans h2)
  have hu_unit : IsUnit u := by
    nontriviality A
    rw [hu_eq]
    refine spectrum.mem_resolventSet_of_norm_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((norm_nonneg x).trans_lt hμ)]
    exact hμ
  have hu : IsStrictlyPositive u := ⟨hu_nonneg, hu_unit⟩
  set v : A := Ring.inverse u
  have hv : IsStrictlyPositive v := hu.ringInverse
  have huv : u * v = 1 := Ring.mul_inverse_cancel u hu_unit
  have key : ∀ {c : A}, IsSelfAdjoint c →
      ((μ : ℂ) ∈ spectrum ℂ (x + c) ↔ (1 : ℂ) ∈ spectrum ℂ (c * v)) := by
    intro c hc
    have hfac : algebraMap ℂ A (μ : ℂ) - (x + c) = u * (1 - v * c) := by
      rw [← sub_sub, ← hu_eq]
      calc
        u - c = u - (u * v) * c := by rw [huv, one_mul]
        _ = u * (1 - v * c) := by rw [mul_sub, mul_one, mul_assoc]
    have hstar_vc : star (v * c) = c * v := by
      rw [star_mul, hc.star_eq, hv.isSelfAdjoint.star_eq]
    rw [spectrum.mem_iff, hfac, hu_unit.mul_left_iff, ← map_one (algebraMap ℂ A),
      ← spectrum.mem_iff]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have hst : star (1 : ℂ) ∈ spectrum ℂ (star (v * c)) := by
        rw [spectrum.map_star]
        exact Set.mem_star.mpr (by simpa using h1)
      simpa [hstar_vc] using hst
    · have hst : star (1 : ℂ) ∈ spectrum ℂ (star (v * c)) := by
        simpa [hstar_vc] using h1
      rw [spectrum.map_star] at hst
      simpa using Set.mem_star.mp hst
  rw [key ha, hspec v hv, ← key hb]

/-- Let $a, b, x$ be self-adjoint elements of a unital $C^*$-algebra $A$ such that
$\sigma_{\mathbb{C}}(a y) = \sigma_{\mathbb{C}}(b y)$ for every strictly positive element $y \in A$.
For any real number $\mu$ with $\|x\| < |\mu|$, one has
$\mu \in \sigma_{\mathbb{C}}(x + a) \iff \mu \in \sigma_{\mathbb{C}}(x + b)$. -/
theorem mem_spectrum_add_iff_of_forall_isStrictlyPositive_spectrum_mul_eq
    {a b x : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hspec : ∀ y : A, IsStrictlyPositive y → spectrum ℂ (a * y) = spectrum ℂ (b * y))
    (hx : IsSelfAdjoint x) {μ : ℝ} (hμ : ‖x‖ < |μ|) :
    (μ : ℂ) ∈ spectrum ℂ (x + a) ↔ (μ : ℂ) ∈ spectrum ℂ (x + b) := by
  rcases lt_abs.mp hμ with hpos | hneg
  · exact mem_spectrum_add_iff_of_norm_lt ha hb hspec hx hpos
  · have hspec_neg : ∀ y : A, IsStrictlyPositive y →
        spectrum ℂ (-a * y) = spectrum ℂ (-b * y) := by
      intro y hy
      rw [neg_mul, neg_mul, ← spectrum.neg_eq, ← spectrum.neg_eq, hspec y hy]
    have hnorm : ‖-x‖ < -μ := by rwa [norm_neg]
    have hiff := mem_spectrum_add_iff_of_norm_lt ha.neg hb.neg hspec_neg hx.neg hnorm
    have hmem_neg : ∀ z : A,
        ((-μ : ℝ) : ℂ) ∈ spectrum ℂ (-x + -z) ↔ (μ : ℂ) ∈ spectrum ℂ (x + z) := by
      intro z
      have hadd : -x + -z = -(x + z) := by abel
      rw [Complex.ofReal_neg, hadd, ← spectrum.neg_eq, Set.neg_mem_neg]
    rwa [hmem_neg a, hmem_neg b] at hiff

/-- Let $a, b, x$ be self-adjoint elements of a unital $C^*$-algebra $A$ such that
$\sigma_{\mathbb{C}}(a y) = \sigma_{\mathbb{C}}(b y)$ for every strictly positive element $y \in A$.
Then either $\max(\|x + a\|, \|x + b\|) \le \|x\|$ or $\|x + a\| = \|x + b\|$. -/
theorem max_norm_add_le_or_norm_add_eq
    {a b x : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hspec : ∀ y : A, IsStrictlyPositive y → spectrum ℂ (a * y) = spectrum ℂ (b * y))
    (hx : IsSelfAdjoint x) :
    max ‖x + a‖ ‖x + b‖ ≤ ‖x‖ ∨ ‖x + a‖ = ‖x + b‖ := by
  by_cases hle : max ‖x + a‖ ‖x + b‖ ≤ ‖x‖
  · exact Or.inl hle
  · right
    nontriviality A
    have hlt : ‖x‖ < max ‖x + a‖ ‖x + b‖ := not_le.mp hle
    rcases le_total ‖x + a‖ ‖x + b‖ with hab | hba
    · rw [max_eq_right hab] at hlt
      obtain ⟨μ, hμ_mem, hμ_abs⟩ := exists_real_mem_spectrum_abs_eq_norm (hx.add hb)
      have hx_lt : ‖x‖ < |μ| := hμ_abs.symm ▸ hlt
      have hμ_a := (mem_spectrum_add_iff_of_forall_isStrictlyPositive_spectrum_mul_eq
        ha hb hspec hx hx_lt).mpr hμ_mem
      have hba : ‖x + b‖ ≤ ‖x + a‖ := by
        have h1 : ‖(μ : ℂ)‖ ≤ ‖x + a‖ := spectrum.norm_le_norm_of_mem hμ_a
        rwa [Complex.norm_real, Real.norm_eq_abs, hμ_abs] at h1
      exact le_antisymm hab hba
    · rw [max_eq_left hba] at hlt
      obtain ⟨μ, hμ_mem, hμ_abs⟩ := exists_real_mem_spectrum_abs_eq_norm (hx.add ha)
      have hx_lt : ‖x‖ < |μ| := hμ_abs.symm ▸ hlt
      have hμ_b := (mem_spectrum_add_iff_of_forall_isStrictlyPositive_spectrum_mul_eq
        ha hb hspec hx hx_lt).mp hμ_mem
      have hab : ‖x + a‖ ≤ ‖x + b‖ := by
        have h1 : ‖(μ : ℂ)‖ ≤ ‖x + b‖ := spectrum.norm_le_norm_of_mem hμ_b
        rwa [Complex.norm_real, Real.norm_eq_abs, hμ_abs] at h1
      exact le_antisymm hab hba

/-- If $a$ and $b$ are self-adjoint elements of a unital $C^*$-algebra $A$ such that
$\sigma_{\mathbb{C}}(a y) = \sigma_{\mathbb{C}}(b y)$ for every strictly positive element $y \in A$,
then $a = b$. -/
theorem eq_of_forall_isStrictlyPositive_spectrum_mul_eq
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hspec : ∀ y : A, IsStrictlyPositive y → spectrum ℂ (a * y) = spectrum ℂ (b * y)) :
    a = b := by
  have hind : ∀ m : ℕ,
      ‖((m : ℝ) + 1) • b - (m : ℝ) • a‖ ≤ ‖b‖ ∧ ‖((m : ℝ) + 1) • (b - a)‖ ≤ ‖b‖ := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_smul, zero_smul, sub_zero]
      refine ⟨le_rfl, ?_⟩
      rcases max_norm_add_le_or_norm_add_eq ha hb hspec hb.neg with hmax | heq
      · have h1 : ‖-b + a‖ ≤ ‖-b‖ := (le_max_left _ _).trans hmax
        have hsub : -b + a = -(b - a) := by abel
        rwa [hsub, norm_neg, norm_neg] at h1
      · have hsub : -b + a = -(b - a) := by abel
        rw [hsub, norm_neg, neg_add_cancel, norm_zero] at heq
        rw [heq]
        exact norm_nonneg b
    | succ m ih =>
      set k : ℝ := (m : ℝ) + 1
      have hk_cast : ((m + 1 : ℕ) : ℝ) = k := Nat.cast_add_one m
      rw [hk_cast]
      have hx1_sa : IsSelfAdjoint (k • (b - a)) := (IsSelfAdjoint.all k).smul (hb.sub ha)
      have hstep1 : ‖(k + 1) • b - k • a‖ ≤ ‖b‖ := by
        have hxb : k • (b - a) + b = (k + 1) • b - k • a := by module
        have hxa : k • (b - a) + a = k • b - (m : ℝ) • a := by
          simp only [k]
          module
        rcases max_norm_add_le_or_norm_add_eq ha hb hspec hx1_sa with hmax | heq
        · rw [← hxb]
          exact ((le_max_right _ _).trans hmax).trans ih.2
        · rw [← hxb, ← heq, hxa]
          exact ih.1
      have hx2_sa : IsSelfAdjoint (k • a - (k + 1) • b) :=
        ((IsSelfAdjoint.all k).smul ha).sub ((IsSelfAdjoint.all (k + 1)).smul hb)
      have hstep2 : ‖(k + 1) • (b - a)‖ ≤ ‖b‖ := by
        have hxa : k • a - (k + 1) • b + a = -((k + 1) • (b - a)) := by module
        have hxb : k • a - (k + 1) • b + b = -(k • (b - a)) := by module
        have hx_neg : k • a - (k + 1) • b = -((k + 1) • b - k • a) := by abel
        rcases max_norm_add_le_or_norm_add_eq ha hb hspec hx2_sa with hmax | heq
        · have h1 : ‖k • a - (k + 1) • b + a‖ ≤ ‖k • a - (k + 1) • b‖ :=
            (le_max_left _ _).trans hmax
          rw [hxa, norm_neg, hx_neg, norm_neg] at h1
          exact h1.trans hstep1
        · rw [hxa, norm_neg, hxb, norm_neg] at heq
          rw [heq]
          exact ih.2
      exact ⟨hstep1, hstep2⟩
  by_contra hab
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  obtain ⟨m, hm⟩ := exists_nat_gt (‖b‖ / ‖b - a‖)
  have hlt1 : ‖b‖ < (m : ℝ) * ‖b - a‖ := (div_lt_iff₀ hpos).mp hm
  have hbound : ((m : ℝ) + 1) * ‖b - a‖ ≤ ‖b‖ := by
    have h := (hind m).2
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos] at h
  linarith

end StrictlyPositiveSpectrum

end Papers.arxiv_2404_04563

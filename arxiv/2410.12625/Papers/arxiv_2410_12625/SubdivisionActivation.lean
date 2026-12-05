module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Subdivision.Scheme
public import Papers.arxiv_2410_12625.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Subdivision-Based Refinable Activation Functions

This module formalizes the subdivision-theoretic construction and structural properties of
activation functions `associatedActivation d φ` induced by a compactly supported basic limit
function `φ : ℝ → ℝ` of a convergent stationary binary subdivision scheme:
1. Formal bilateral Laurent convolution identities for upsampled sequences
   (`laurent_mul_compSq_coeff`, `tsum_mul_mask_eq_of_laurent_eq`).
2. Properties of `associatedActivation d φ` (`associatedActivation_eq_neg_half_of_le`,
   `associatedActivation_eq_half_of_ge`, `associatedActivation_eq_sum_range`,
   `associatedActivation_contDiff`, `associatedActivation_sub_sub_one`,
   `associatedActivation_neg_of_symm`, `associatedActivation_isRefinableWith`,
   `associatedActivation_monotone`, `associatedActivation_sumsIdentityWith`).
3. Subdivision approximation of `associatedActivation d φ` from the bi-infinite step sequence
   `stepInitSeq` / `stepInitLp` (`associatedActivation_shift_eq_subdivision_limit`).

## Main declarations

- **Bilateral Laurent convolution**:
  `Papers.arxiv_2410_12625.laurent_mul_compSq_coeff`,
  `Papers.arxiv_2410_12625.tsum_mul_mask_eq_of_laurent_eq`.
- **Properties of `associatedActivation`**:
  `Papers.arxiv_2410_12625.associatedActivation_eq_neg_half_of_le`,
  `Papers.arxiv_2410_12625.associatedActivation_eq_half_of_ge`,
  `Papers.arxiv_2410_12625.associatedActivation_eq_sum_range`,
  `Papers.arxiv_2410_12625.associatedActivation_contDiff`,
  `Papers.arxiv_2410_12625.associatedActivation_sub_sub_one`,
  `Papers.arxiv_2410_12625.associatedActivation_neg_of_symm`,
  `Papers.arxiv_2410_12625.associatedActivation_isRefinableWith`,
  `Papers.arxiv_2410_12625.associatedActivation_monotone`,
  `Papers.arxiv_2410_12625.associatedActivation_sumsIdentityWith`.
- **Subdivision limit representation**:
  `Papers.arxiv_2410_12625.stepInitSeq`, `Papers.arxiv_2410_12625.stepInitSeq_def`,
  `Papers.arxiv_2410_12625.stepInitSeq_of_neg`, `Papers.arxiv_2410_12625.stepInitSeq_of_nonneg`,
  `Papers.arxiv_2410_12625.memℓp_infty_stepInitSeq`, `Papers.arxiv_2410_12625.stepInitLp`,
  `Papers.arxiv_2410_12625.stepInitLp_def`, `Papers.arxiv_2410_12625.stepInitLp_apply`,
  `Papers.arxiv_2410_12625.associatedActivation_shift_eq_subdivision_limit`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`, Section 3.2
`\label{sec_subdivision}`):
- Lemma: `laurent_mul_compSq_coeff`, `tsum_mul_mask_eq_of_laurent_eq`.
- Theorem:
  - Item `(a)`: `associatedActivation_eq_neg_half_of_le`,
    `associatedActivation_eq_half_of_ge`, `associatedActivation_eq_sum_range`.
  - Item `(b)`: `associatedActivation_contDiff`.
  - Item `(c)`: `associatedActivation_sub_sub_one`.
  - Item `(d)`: `associatedActivation_neg_of_symm`.
  - Item `(e)`: `associatedActivation_isRefinableWith`,
    `associatedActivation_monotone`.
  - Item `(f)`: `associatedActivation_sumsIdentityWith`.
- Remark (subdivision limit from initial step sequence): `stepInitSeq`, `stepInitLp`,
  `associatedActivation_shift_eq_subdivision_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_12625

open PaperLib
open scoped ENNReal LaurentPolynomial

/-! ### Bilateral Laurent Convolution Identities -/

section BilateralConvolution

/-- Coefficient formula for the discrete Cauchy convolution of a finitely supported mask symbol
`LaurentPolynomial.ofMask a ha` with the dyadic upsampling `(ofLp c).compSq` of a bounded sequence
`c : lp (fun _ : ℤ ↦ ℝ) ∞`. -/
theorem laurent_mul_compSq_coeff {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    ((LaurentPolynomial.ofMask a ha) • (Subdivision.BilateralSeries.ofLp c).compSq).coeff i =
      ∑' m : ℤ, c m * a (i - 2 * m) :=
  Subdivision.BilateralSeries.ofMask_smul_compSq_ofLp_coeff ha c i

/-- Coefficientwise equality of upsampled and ordinary Cauchy convolutions when
`(ofMask a ha) • (ofLp c).compSq = (ofMask b hb) • ofLp c`. -/
theorem tsum_mul_mask_eq_of_laurent_eq {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    {c : lp (fun _ : ℤ ↦ ℝ) ∞}
    (h : (LaurentPolynomial.ofMask a ha) • (Subdivision.BilateralSeries.ofLp c).compSq =
      (LaurentPolynomial.ofMask b hb) • Subdivision.BilateralSeries.ofLp c)
    (i : ℤ) :
    (∑' m : ℤ, c m * a (i - 2 * m)) = ∑' m : ℤ, b m * c (i - m) :=
  Subdivision.BilateralSeries.tsum_lp_mul_mask_eq_of_smul_compSq_eq ha hb h i

end BilateralConvolution

/-! ### Step Initial Sequence and Subdivision Limit Representation -/

section StepInit

/-- Bi-infinite initial step sequence taking value `-(1 / 2)` on negative integers and `1 / 2` on
nonnegative integers. -/
@[expose] noncomputable def stepInitSeq (l : ℤ) : ℝ :=
  if l < 0 then -(1 / 2) else 1 / 2

/-- Definitional unfolding of `stepInitSeq`. -/
theorem stepInitSeq_def (l : ℤ) :
    stepInitSeq l = if l < 0 then -(1 / 2) else 1 / 2 := rfl

@[simp, grind =]
theorem stepInitSeq_of_neg {l : ℤ} (hl : l < 0) : stepInitSeq l = -(1 / 2) :=
  ite_eq_left hl

@[simp, grind =]
theorem stepInitSeq_of_nonneg {l : ℤ} (hl : 0 ≤ l) : stepInitSeq l = 1 / 2 :=
  ite_eq_right (not_lt.mpr hl)

/-- Decomposition `stepInitSeq l = -(1 / 2) + Subdivision.heavisideSeq l`. -/
theorem stepInitSeq_eq_neg_half_add_heavisideSeq (l : ℤ) :
    stepInitSeq l = -(1 / 2) + Subdivision.heavisideSeq l := by
  rw [stepInitSeq_def, Subdivision.heavisideSeq_def]
  split_ifs <;> linarith

/-- The bi-infinite step sequence `stepInitSeq` is monotone on `ℤ`. -/
theorem stepInitSeq_monotone : Monotone stepInitSeq := by
  intro l₁ l₂ hle
  rw [stepInitSeq_def, stepInitSeq_def]
  split_ifs <;> linarith

/-- The bi-infinite step sequence `stepInitSeq` belongs to `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_stepInitSeq : Memℓp stepInitSeq ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨l, rfl⟩
  dsimp only
  rw [stepInitSeq_def]
  split_ifs <;> norm_num

/-- Bundled bi-infinite initial step sequence in `lp (fun _ : ℤ ↦ ℝ) ∞`. -/
@[expose] noncomputable def stepInitLp : lp (fun _ : ℤ ↦ ℝ) ∞ :=
  ⟨stepInitSeq, memℓp_infty_stepInitSeq⟩

/-- Definitional unfolding of `stepInitLp`. -/
theorem stepInitLp_def :
    stepInitLp = ⟨stepInitSeq, memℓp_infty_stepInitSeq⟩ := rfl

@[simp, grind =]
theorem stepInitLp_apply (l : ℤ) : stepInitLp l = stepInitSeq l := rfl

private lemma phi_eq_zero_of_le_zero {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {x : ℝ} (hx : x ≤ 0) :
    φ x = 0 := by
  by_contra hne
  exact not_lt_of_ge hx (hsupp hne).1

private lemma phi_eq_zero_of_ge_add_one {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {x : ℝ}
    (hx : (d : ℝ) + 1 ≤ x) :
    φ x = 0 := by
  by_contra hne
  exact not_lt_of_ge hx (hsupp hne).2

private noncomputable def shiftBounds (d : ℕ) (u : ℝ) : Finset ℤ :=
  Finset.Icc (⌊u⌋ - ((d : ℤ) + 2)) (⌈u⌉ + 2)

private lemma phi_sub_int_eq_zero_of_notMem_shiftBounds {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {u : ℝ} {i : ℤ}
    (hi : i ∉ shiftBounds d u) :
    φ (u - (i : ℝ)) = 0 := by
  by_contra hne
  have hmem := hsupp hne
  have hfl := Int.floor_le u
  have hcl := Int.le_ceil u
  have h1 : ((⌊u⌋ - ((d : ℤ) + 2) : ℤ) : ℝ) < (i : ℝ) := by push_cast; linarith [hmem.2]
  have h2 : (i : ℝ) < ((⌈u⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [hmem.1]
  exact hi (Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩)

private lemma tsum_int_mul_phi_eq_sum_range {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) (w : ℤ → ℝ)
    {u : ℝ} (hu_low : (d : ℝ) ≤ u) {N : ℕ} (hu_high : u ≤ (N : ℝ)) :
    (∑' z : ℤ, w z * φ (u - (z : ℝ))) = ∑ k ∈ Finset.range N, w k * φ (u - (k : ℕ)) := by
  have hint :
      (∑' z : ℤ, w z * φ (u - (z : ℝ))) =
        ∑ z ∈ (Finset.range N).image (fun k : ℕ ↦ (k : ℤ)), w z * φ (u - (z : ℝ)) := by
    refine tsum_eq_sum fun z hz ↦ ?_
    rcases lt_or_ge z 0 with hlt | hge
    · have hz_le : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [phi_eq_zero_of_ge_add_one hsupp (by linarith), mul_zero]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
      have hkN : N ≤ k := by
        by_contra hltN
        exact hz (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (not_le.mp hltN), rfl⟩)
      have hk_real : (N : ℝ) ≤ (k : ℕ) := Nat.cast_le.mpr hkN
      rw [Int.cast_natCast, phi_eq_zero_of_le_zero hsupp (by linarith), mul_zero]
  rw [hint, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Int.cast_natCast]

private lemma tsum_nat_phi_eq_tsum_heaviside {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) (u : ℝ) :
    (∑' m : ℕ, φ (u - (m : ℕ))) =
      ∑' m : ℤ, Subdivision.heavisideLp m * φ (u - (m : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge u
  have hnat : (∑' m : ℕ, φ (u - (m : ℕ))) = ∑ m ∈ Finset.range N, φ (u - (m : ℕ)) := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    have hm_real : (N : ℝ) ≤ (m : ℕ) := Nat.cast_le.mpr hm
    exact phi_eq_zero_of_le_zero hsupp (by linarith)
  have hint :
      (∑' m : ℤ, Subdivision.heavisideLp m * φ (u - (m : ℝ))) =
        ∑ m ∈ (Finset.range N).image (fun k : ℕ ↦ (k : ℤ)),
          Subdivision.heavisideLp m * φ (u - (m : ℝ)) := by
    refine tsum_eq_sum fun z hz ↦ ?_
    rcases lt_or_ge z 0 with hlt | hge
    · rw [Subdivision.heavisideLp_apply, Subdivision.heavisideSeq_of_neg hlt, zero_mul]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
      have hkN : N ≤ k := by
        by_contra hltN
        exact hz (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (not_le.mp hltN), rfl⟩)
      have hk_real : (N : ℝ) ≤ (k : ℕ) := Nat.cast_le.mpr hkN
      rw [Int.cast_natCast, phi_eq_zero_of_le_zero hsupp (by linarith), mul_zero]
  rw [hnat, hint, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Subdivision.heavisideLp_apply, Subdivision.heavisideSeq_of_nonneg (Nat.cast_nonneg k),
    one_mul, Int.cast_natCast]

/-- For a convergent binary subdivision scheme with basic limit function `φ` supported in
`(0, d + 1)`, the continuous limit `f_inf` generated from the initial step sequence `stepInitLp`
satisfies `f_inf t = associatedActivation d φ (t - d / 2)` for all `t : ℝ`. -/
theorem associatedActivation_shift_eq_subdivision_limit {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : Subdivision.IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1))
    {f_inf : ℝ → ℝ} (hf_cont : Continuous f_inf)
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |Subdivision.subdivisionIter a k stepInitLp i -
        f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε)
    (t : ℝ) :
    f_inf t = associatedActivation d φ (t - (d : ℝ) / 2) := by
  rw [hconv.limit_eq_tsum stepInitLp hf_cont hf_conv t, associatedActivation_apply]
  have hsum1 : Summable (fun l : ℤ ↦ -(1 / 2 : ℝ) * φ (t - (l : ℝ))) :=
    summable_of_ne_finset_zero (s := shiftBounds d t) fun l hl ↦ by
      rw [phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hl, mul_zero]
  have hsum2 : Summable (fun l : ℤ ↦ Subdivision.heavisideLp l * φ (t - (l : ℝ))) :=
    summable_of_ne_finset_zero (s := shiftBounds d t) fun l hl ↦ by
      rw [phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hl, mul_zero]
  have hrew : (fun l : ℤ ↦ stepInitLp l * φ (t - (l : ℝ))) =
      fun l : ℤ ↦ -(1 / 2 : ℝ) * φ (t - (l : ℝ)) +
        Subdivision.heavisideLp l * φ (t - (l : ℝ)) := by
    funext l
    rw [stepInitLp_apply, stepInitSeq_eq_neg_half_add_heavisideSeq,
      Subdivision.heavisideLp_apply, add_mul]
  rw [hrew, hsum1.tsum_add hsum2, tsum_mul_left, hconv.tsum_shift_eq_one t,
    ← tsum_nat_phi_eq_tsum_heaviside hsupp t, mul_one, sub_add_cancel]

end StepInit

/-! ### Structural Properties of Subdivision-Based Activation Functions -/

section ActivationProperties

private lemma associatedActivation_eq_sum_range_of_le {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {t : ℝ} {N : ℕ}
    (htN : t + (d : ℝ) / 2 ≤ (N : ℝ)) :
    associatedActivation d φ t =
      -(1 / 2 : ℝ) + ∑ m ∈ Finset.range N, φ (t + (d : ℝ) / 2 - (m : ℕ)) := by
  rw [associatedActivation_apply, tsum_eq_sum]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  have hm_real : (N : ℝ) ≤ (m : ℕ) := Nat.cast_le.mpr hm
  exact phi_eq_zero_of_le_zero hsupp (by linarith)

private lemma summable_associatedActivation_terms {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) (t : ℝ) :
    Summable (fun m : ℕ ↦ φ (t + (d : ℝ) / 2 - (m : ℕ))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (t + (d : ℝ) / 2)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  have hm_real : (N : ℝ) ≤ (m : ℕ) := Nat.cast_le.mpr hm
  exact phi_eq_zero_of_le_zero hsupp (by linarith)

/-- Left saturation: `associatedActivation d φ t = -(1 / 2)` for all `t ≤ -(d / 2)` whenever
`φ` is supported in `(0, d + 1)`. -/
theorem associatedActivation_eq_neg_half_of_le {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {t : ℝ}
    (ht : t ≤ -((d : ℝ) / 2)) :
    associatedActivation d φ t = -(1 / 2) := by
  have h0 : t + (d : ℝ) / 2 ≤ ((0 : ℕ) : ℝ) := by rw [Nat.cast_zero]; linarith
  have h := associatedActivation_eq_sum_range_of_le hsupp (N := 0) h0
  simpa using h

/-- Right saturation: `associatedActivation d φ t = 1 / 2` for all `d / 2 ≤ t` whenever `φ` is
the basic limit function of a convergent subdivision scheme and is supported in `(0, d + 1)`. -/
theorem associatedActivation_eq_half_of_ge {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : Subdivision.IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {t : ℝ}
    (ht : (d : ℝ) / 2 ≤ t) :
    associatedActivation d φ t = 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (t + (d : ℝ) / 2)
  have h1 := tsum_int_mul_phi_eq_sum_range hsupp (fun _ ↦ 1) (by linarith) hN
  simp only [one_mul] at h1
  rw [associatedActivation_eq_sum_range_of_le hsupp hN, ← h1,
    hconv.tsum_shift_eq_one (t + (d : ℝ) / 2)]
  norm_num

/-- Finite-sum representation on `[-d / 2, d / 2]`: for `-(d / 2) ≤ t ≤ d / 2`,
`associatedActivation d φ t = -(1 / 2) + ∑ m ∈ Finset.range d, φ (t + d / 2 - m)`. -/
theorem associatedActivation_eq_sum_range {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {t : ℝ}
    (_ht1 : -((d : ℝ) / 2) ≤ t) (ht2 : t ≤ (d : ℝ) / 2) :
    associatedActivation d φ t =
      -(1 / 2) + ∑ m ∈ Finset.range d, φ (t + (d : ℝ) / 2 - (m : ℕ)) :=
  associatedActivation_eq_sum_range_of_le hsupp (N := d) (by linarith)

/-- Regularity inheritance: if `φ` is supported in `(0, d + 1)` and `ContDiff ℝ n φ`, then
`associatedActivation d φ` is also `ContDiff ℝ n`. -/
theorem associatedActivation_contDiff {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (associatedActivation d φ) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  obtain ⟨N, hN⟩ := exists_nat_ge (t₀ + 1 + (d : ℝ) / 2)
  let g : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) + ∑ m ∈ Finset.range N, φ (t + (d : ℝ) / 2 - (m : ℕ))
  have hg : ContDiff ℝ n g :=
    (contDiff_const : ContDiff ℝ n (fun _ : ℝ ↦ -(1 / 2 : ℝ))).add
      (ContDiff.sum fun m _ ↦ hφ.comp ((contDiff_id.add contDiff_const).sub contDiff_const))
  have hev : associatedActivation d φ =ᶠ[nhds t₀] g := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀)
      (by linarith : t₀ < t₀ + 1)) fun t ht ↦ ?_
    exact associatedActivation_eq_sum_range_of_le hsupp (N := N) (by linarith [ht.2])
  exact hg.contDiffAt.congr_of_eventuallyEq hev

/-- Unit-step difference identity: `associatedActivation d φ t - associatedActivation d φ (t - 1) =
φ (t + d / 2)` for every `t : ℝ`. -/
theorem associatedActivation_sub_sub_one {φ : ℝ → ℝ} {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) (t : ℝ) :
    associatedActivation d φ t - associatedActivation d φ (t - 1) = φ (t + (d : ℝ) / 2) := by
  have hsum := summable_associatedActivation_terms hsupp t
  rw [associatedActivation_apply, associatedActivation_apply, hsum.tsum_eq_zero_add]
  have hshift :
      (∑' m : ℕ, φ (t + (d : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))) =
        ∑' m : ℕ, φ (t - 1 + (d : ℝ) / 2 - (m : ℕ)) := by
    refine tsum_congr fun m ↦ ?_
    congr 1
    push_cast
    ring
  rw [hshift, Nat.cast_zero, sub_zero]
  ring

/-- Odd symmetry inheritance: if `φ` is supported in `(0, d + 1)` and symmetric about `(d + 1) / 2`
(`φ s = φ (d + 1 - s)`), then `associatedActivation d φ (-t) = -associatedActivation d φ t` for
every `t : ℝ`. -/
theorem associatedActivation_neg_of_symm {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : Subdivision.IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1))
    (hsymm : ∀ s : ℝ, φ s = φ ((d : ℝ) + 1 - s)) :
    ∀ t : ℝ, associatedActivation d φ (-t) = -associatedActivation d φ t := by
  have hind : ∀ n : ℕ, ∀ t : ℝ, ((d : ℝ) - (n : ℝ)) / 2 ≤ |t| →
      associatedActivation d φ (-t) = -associatedActivation d φ t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, sub_zero] at ht
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht
        rw [associatedActivation_eq_neg_half_of_le hsupp (by linarith),
          associatedActivation_eq_half_of_ge hconv hsupp ht]
      · rw [abs_of_neg ht0] at ht
        rw [associatedActivation_eq_half_of_ge hconv hsupp ht,
          associatedActivation_eq_neg_half_of_le hsupp (by linarith)]
        ring
    | succ n ih =>
      have hstep_pos : ∀ t : ℝ, 0 ≤ t → ((d : ℝ) - ((n + 1 : ℕ) : ℝ)) / 2 ≤ t →
          associatedActivation d φ (-t) = -associatedActivation d φ t := by
        intro t ht0 ht
        have ht1_ge : ((d : ℝ) - (n : ℝ)) / 2 ≤ |t + 1| := by
          rw [abs_of_nonneg (by linarith : 0 ≤ t + 1)]
          push_cast at ht
          linarith
        have hih := ih (t + 1) ht1_ge
        have hd1 : associatedActivation d φ (t + 1) - associatedActivation d φ t =
            φ (t + 1 + (d : ℝ) / 2) := by
          simpa using associatedActivation_sub_sub_one hsupp (t + 1)
        have hd2 := associatedActivation_sub_sub_one hsupp (-t)
        have hphi_eq : φ (t + 1 + (d : ℝ) / 2) = φ (-t + (d : ℝ) / 2) := by
          rw [hsymm (t + 1 + (d : ℝ) / 2)]
          congr 1; ring
        have hneg_eq : -(t + 1) = -t - 1 := by ring
        rw [hneg_eq] at hih
        linarith
      intro t ht
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht
        exact hstep_pos t ht0 ht
      · rw [abs_of_neg ht0] at ht
        have h := hstep_pos (-t) (by linarith) ht
        rw [neg_neg] at h
        linarith
  intro t
  refine hind d t ?_
  rw [sub_self, zero_div]
  exact abs_nonneg t

private lemma double_tsum_heaviside_mask_phi {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (ha : (Function.support a).Finite) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) (s : ℝ) :
    (∑' m : ℤ, Subdivision.heavisideLp m *
      ∑' k : ℤ, a k * φ (2 * s - 2 * (m : ℝ) - (k : ℝ))) =
      ∑' i : ℤ, (∑' m : ℤ, Subdivision.heavisideLp m * a (i - 2 * m)) *
        φ (2 * s - (i : ℝ)) := by
  classical
  let F_i := shiftBounds d (2 * s)
  let F_m : Finset ℤ := ha.toFinset.biUnion fun k ↦ F_i.image fun i ↦ (i - k) / 2
  have hFm : ∀ m k : ℤ, a k ≠ 0 → φ (2 * s - 2 * (m : ℝ) - (k : ℝ)) ≠ 0 → m ∈ F_m := by
    intro m k hak hphik
    have hi_mem : k + 2 * m ∈ F_i := by
      by_contra hnot
      have h0 := phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hnot
      have harg : 2 * s - ((k + 2 * m : ℤ) : ℝ) = 2 * s - 2 * (m : ℝ) - (k : ℝ) := by
        push_cast; ring
      rw [harg] at h0
      exact hphik h0
    exact Finset.mem_biUnion.mpr ⟨k, ha.mem_toFinset.mpr hak,
      Finset.mem_image.mpr ⟨k + 2 * m, hi_mem, by omega⟩⟩
  have hlhs :
      (∑' m : ℤ, Subdivision.heavisideLp m *
        ∑' k : ℤ, a k * φ (2 * s - 2 * (m : ℝ) - (k : ℝ))) =
        ∑ p ∈ F_m ×ˢ ha.toFinset,
          Subdivision.heavisideLp p.1 * a p.2 * φ (2 * s - 2 * (p.1 : ℝ) - (p.2 : ℝ)) := by
    rw [tsum_eq_sum (s := F_m), Finset.sum_product]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [tsum_eq_sum (s := ha.toFinset), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · intro k hk
        have ha0 : a k = 0 := by by_contra hne; exact hk (ha.mem_toFinset.mpr hne)
        rw [ha0, zero_mul]
    · intro m hm
      have hinner : (∑' k : ℤ, a k * φ (2 * s - 2 * (m : ℝ) - (k : ℝ))) = 0 := by
        rw [tsum_eq_sum (s := ∅)]
        · simp
        · intro k _
          by_cases ha0 : a k = 0
          · rw [ha0, zero_mul]
          · by_cases hphi0 : φ (2 * s - 2 * (m : ℝ) - (k : ℝ)) = 0
            · rw [hphi0, mul_zero]
            · exact absurd (hFm m k ha0 hphi0) hm
      rw [hinner, mul_zero]
  have hrhs :
      (∑' i : ℤ, (∑' m : ℤ, Subdivision.heavisideLp m * a (i - 2 * m)) *
        φ (2 * s - (i : ℝ))) =
        ∑ q ∈ F_i ×ˢ F_m,
          Subdivision.heavisideLp q.2 * a (q.1 - 2 * q.2) * φ (2 * s - (q.1 : ℝ)) := by
    rw [tsum_eq_sum (s := F_i), Finset.sum_product]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [tsum_eq_sum (s := F_m), Finset.sum_mul]
      intro m hm
      have ha0 : a (i - 2 * m) = 0 := by
        by_contra hne
        exact hm (Finset.mem_biUnion.mpr ⟨i - 2 * m, ha.mem_toFinset.mpr hne,
          Finset.mem_image.mpr ⟨i, hi, by omega⟩⟩)
      rw [ha0, mul_zero]
    · intro i hi
      rw [phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hi, mul_zero]
  have hsub1 :
      (∑ p ∈ F_m ×ˢ ha.toFinset,
        Subdivision.heavisideLp p.1 * a p.2 * φ (2 * s - 2 * (p.1 : ℝ) - (p.2 : ℝ))) =
        ∑ p ∈ {p ∈ F_m ×ˢ ha.toFinset | p.2 + 2 * p.1 ∈ F_i},
          Subdivision.heavisideLp p.1 * a p.2 * φ (2 * s - 2 * (p.1 : ℝ) - (p.2 : ℝ)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hp, true_and] at hnot
    have h0 := phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hnot
    have harg : 2 * s - ((p.2 + 2 * p.1 : ℤ) : ℝ) = 2 * s - 2 * (p.1 : ℝ) - (p.2 : ℝ) := by
      push_cast; ring
    rw [harg] at h0
    rw [h0, mul_zero]
  have hsub2 :
      (∑ q ∈ F_i ×ˢ F_m,
        Subdivision.heavisideLp q.2 * a (q.1 - 2 * q.2) * φ (2 * s - (q.1 : ℝ))) =
        ∑ q ∈ {q ∈ F_i ×ˢ F_m | q.1 - 2 * q.2 ∈ ha.toFinset},
          Subdivision.heavisideLp q.2 * a (q.1 - 2 * q.2) * φ (2 * s - (q.1 : ℝ)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hq, true_and] at hnot
    have ha0 : a (q.1 - 2 * q.2) = 0 := by
      by_contra hne; exact hnot (ha.mem_toFinset.mpr hne)
    rw [ha0, mul_zero, zero_mul]
  rw [hlhs, hrhs, hsub1, hsub2]
  refine Finset.sum_bij' (fun p _ ↦ (p.2 + 2 * p.1, p.1)) (fun q _ ↦ (q.2, q.1 - 2 * q.2)) ?_ ?_
    (fun p _ ↦ by ext <;> simp) (fun q _ ↦ by ext <;> simp) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, add_sub_cancel_right] at hp ⊢
    exact ⟨⟨hp.2, hp.1.1⟩, hp.1.2⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, sub_add_cancel] at hq ⊢
    exact ⟨⟨hq.1.2, hq.2⟩, hq.1.1⟩
  · intro p _
    have harg : 2 * s - ((p.2 + 2 * p.1 : ℤ) : ℝ) = 2 * s - 2 * (p.1 : ℝ) - (p.2 : ℝ) := by
      push_cast; ring
    rw [harg]
    simp only [add_sub_cancel_right]

private lemma double_tsum_b_heaviside_phi {b : ℤ → ℝ} {φ : ℝ → ℝ}
    (hb : (Function.support b).Finite) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) (s : ℝ) :
    (∑' i : ℤ, (∑' l : ℤ, b l * Subdivision.heavisideLp (i - l)) *
      φ (2 * s - (i : ℝ))) =
      ∑' l : ℤ, b l * ∑' j : ℤ, Subdivision.heavisideLp j * φ (2 * s - (l : ℝ) - (j : ℝ)) := by
  classical
  let F_i := shiftBounds d (2 * s)
  let F_j : Finset ℤ := hb.toFinset.biUnion fun l ↦ F_i.image fun i ↦ i - l
  have hlhs :
      (∑' i : ℤ, (∑' l : ℤ, b l * Subdivision.heavisideLp (i - l)) *
        φ (2 * s - (i : ℝ))) =
        ∑ p ∈ F_i ×ˢ hb.toFinset,
          b p.2 * Subdivision.heavisideLp (p.1 - p.2) * φ (2 * s - (p.1 : ℝ)) := by
    rw [tsum_eq_sum (s := F_i), Finset.sum_product]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_eq_sum (s := hb.toFinset), Finset.sum_mul]
      intro l hl
      have hb0 : b l = 0 := by by_contra hne; exact hl (hb.mem_toFinset.mpr hne)
      rw [hb0, zero_mul]
    · intro i hi
      rw [phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hi, mul_zero]
  have hrhs :
      (∑' l : ℤ, b l * ∑' j : ℤ, Subdivision.heavisideLp j * φ (2 * s - (l : ℝ) - (j : ℝ))) =
        ∑ q ∈ {q ∈ hb.toFinset ×ˢ F_j | q.1 + q.2 ∈ F_i},
          b q.1 * Subdivision.heavisideLp q.2 * φ (2 * s - (q.1 : ℝ) - (q.2 : ℝ)) := by
    have h1 :
        (∑' l : ℤ, b l * ∑' j : ℤ, Subdivision.heavisideLp j * φ (2 * s - (l : ℝ) - (j : ℝ))) =
          ∑ q ∈ hb.toFinset ×ˢ F_j,
            b q.1 * Subdivision.heavisideLp q.2 * φ (2 * s - (q.1 : ℝ) - (q.2 : ℝ)) := by
      rw [tsum_eq_sum (s := hb.toFinset), Finset.sum_product]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [tsum_eq_sum (s := F_j), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
        · intro j hj
          have harg : 2 * s - (l : ℝ) - (j : ℝ) = 2 * s - ((l + j : ℤ) : ℝ) := by push_cast; ring
          have hphi0 : φ (2 * s - ((l + j : ℤ) : ℝ)) = 0 :=
            phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp fun hmem ↦
              hj (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨l + j, hmem, by omega⟩⟩)
          rw [harg, hphi0, mul_zero]
      · intro l hl
        have hb0 : b l = 0 := by by_contra hne; exact hl (hb.mem_toFinset.mpr hne)
        rw [hb0, zero_mul]
    rw [h1]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hq, true_and] at hnot
    have harg : 2 * s - (q.1 : ℝ) - (q.2 : ℝ) = 2 * s - ((q.1 + q.2 : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, phi_sub_int_eq_zero_of_notMem_shiftBounds hsupp hnot, mul_zero]
  rw [hlhs, hrhs]
  refine Finset.sum_bij' (fun p _ ↦ (p.2, p.1 - p.2)) (fun q _ ↦ (q.1 + q.2, q.1)) ?_ ?_
    (fun p _ ↦ by ext <;> simp) (fun q _ ↦ by ext <;> simp) ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpi, hpl⟩
    simp only [Finset.mem_filter, Finset.mem_product, hpl, true_and, add_sub_cancel, hpi, and_true]
    exact Finset.mem_biUnion.mpr ⟨p.2, hpl, Finset.mem_image.mpr ⟨p.1, hpi, rfl⟩⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact Finset.mem_product.mpr ⟨hq.2, hq.1.1⟩
  · intro p _
    have harg : 2 * s - (p.1 : ℝ) = 2 * s - (p.2 : ℝ) - ((p.1 - p.2 : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg]

private lemma sum_fin_succ_eq_sum_Icc (d : ℕ) (f : ℤ → ℝ) :
    (∑ l : Fin (d + 1), f (l : ℕ)) = ∑ i ∈ Finset.Icc (0 : ℤ) (d : ℤ), f i := by
  refine Finset.sum_bij (fun (l : Fin (d + 1)) _ ↦ ((l : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp l.isLt⟩
  · intro l₁ _ l₂ _ h
    exact Fin.ext (Nat.cast_injective h)
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi0, hid⟩
    exact ⟨⟨i.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg hi0⟩
  · intro _ _
    rfl

/-- Refinability of `associatedActivation d φ`: if `φ` is the basic limit function of a convergent
subdivision scheme with mask `a` supported in `(0, d + 1)` and
`ofMask a ha = (1 + T 1) * ofMask b hb`, then `associatedActivation d φ` is refinable with mask
length `d + 1`, shift `d / 2`, and coefficients `l ↦ b l`. -/
theorem associatedActivation_isRefinableWith {a b : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : Subdivision.IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1))
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha =
      (1 + LaurentPolynomial.T 1) * LaurentPolynomial.ofMask b hb) :
    IsRefinableWith (associatedActivation d φ) (d + 1) ((d : ℝ) / 2)
      (fun l : Fin (d + 1) ↦ b (l : ℕ)) := by
  have hd_supp := hconv.mask_support_subset_of_support_subset hsupp
  have hb_supp : ∀ l : ℤ, b l ≠ 0 → 0 ≤ l ∧ l ≤ (d : ℤ) := by
    intro l hl
    refine LaurentPolynomial.coeff_eq_zero_outside_Icc_of_one_add_T_mul hab ?_ (by simpa using hl)
    intro i hi
    rw [LaurentPolynomial.coeff_ofMask] at hi
    exact hd_supp.2 hi
  have hb1 : LaurentPolynomial.evalUnit 1 (LaurentPolynomial.ofMask b hb) = 1 :=
    LaurentPolynomial.evalUnit_one_of_eq_one_add_T_mul hab (hconv.evalUnit_one_eq_two ha)
  have hb_sum_fin : ∑ l : Fin (d + 1), b (l : ℕ) = 1 := by
    rw [sum_fin_succ_eq_sum_Icc,
      ← LaurentPolynomial.evalUnit_one_ofMask_eq_sum hb (s := Finset.Icc (0 : ℤ) (d : ℤ))
        (fun i hi ↦ Finset.mem_Icc.mpr (hb_supp i hi)), hb1]
  have h_heav :
      (LaurentPolynomial.ofMask a ha) •
        (Subdivision.BilateralSeries.ofLp Subdivision.heavisideLp).compSq =
      (LaurentPolynomial.ofMask b hb) •
        Subdivision.BilateralSeries.ofLp Subdivision.heavisideLp :=
    (Subdivision.smul_compSq_heavisideLp_eq_smul_iff _ _).mpr hab
  refine ⟨by omega, fun t ↦ ?_⟩
  set s : ℝ := t + (d : ℝ) / 2
  have hphi_ref : ∀ m : ℤ,
      φ (s - (m : ℝ)) = ∑' k : ℤ, a k * φ (2 * s - 2 * (m : ℝ) - (k : ℝ)) := by
    intro m
    rw [hconv.two_scale_refinable (s - (m : ℝ))]
    refine tsum_congr fun k ↦ ?_
    congr 2
    ring
  have htsum_chain :
      (∑' m : ℕ, φ (s - (m : ℕ))) =
        ∑ l : Fin (d + 1), b (l : ℕ) * ∑' m : ℕ, φ (2 * s - (l : ℕ) - (m : ℕ)) := by
    rw [tsum_nat_phi_eq_tsum_heaviside hsupp s]
    simp_rw [hphi_ref]
    rw [double_tsum_heaviside_mask_phi ha hsupp s]
    simp_rw [tsum_mul_mask_eq_of_laurent_eq ha hb h_heav]
    rw [double_tsum_b_heaviside_phi hb hsupp s]
    have hinner_nat : ∀ l : ℤ,
        (∑' j : ℤ, Subdivision.heavisideLp j * φ (2 * s - (l : ℝ) - (j : ℝ))) =
          ∑' m : ℕ, φ (2 * s - (l : ℝ) - (m : ℕ)) := by
      intro l
      simpa only [sub_sub] using (tsum_nat_phi_eq_tsum_heaviside hsupp (2 * s - (l : ℝ))).symm
    simp_rw [hinner_nat]
    rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) (d : ℤ)),
      ← sum_fin_succ_eq_sum_Icc d (fun l ↦ b l * ∑' m : ℕ, φ (2 * s - (l : ℝ) - (m : ℕ)))]
    · simp only [Int.cast_natCast]
    · intro l hl
      have hb0 : b l = 0 := by
        by_contra hne
        exact hl (Finset.mem_Icc.mpr (hb_supp l hne))
      rw [hb0, zero_mul]
  rw [associatedActivation_apply]
  change -(1 / 2 : ℝ) + ∑' m : ℕ, φ (s - (m : ℕ)) = _
  rw [htsum_chain]
  have hconst : -(1 / 2 : ℝ) = ∑ l : Fin (d + 1), b (l : ℕ) * (-(1 / 2 : ℝ)) := by
    rw [← Finset.sum_mul, hb_sum_fin, one_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← mul_add, associatedActivation_apply]
  congr 1
  have harg : (2 * t + (d : ℝ) / 2 - (l : ℕ)) + (d : ℝ) / 2 = 2 * s - (l : ℕ) := by
    dsimp [s]; ring
  simp_rw [harg]

/-- Monotonicity of `associatedActivation d φ`: if the difference mask `b` is entrywise
nonnegative (`0 ≤ b l` for all `l : ℤ`), then `associatedActivation d φ` is monotone on `ℝ`. -/
theorem associatedActivation_monotone {a b : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : Subdivision.IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1))
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha =
      (1 + LaurentPolynomial.T 1) * LaurentPolynomial.ofMask b hb)
    (hb_nonneg : ∀ l : ℤ, 0 ≤ b l) :
    Monotone (associatedActivation d φ) := by
  obtain ⟨f_inf, hf_cont, hf_conv⟩ :=
    ((Subdivision.isConvergentScheme_def a φ).mp hconv).2.2.2.1 stepInitLp
  have hf_mono : Monotone f_inf :=
    hconv.monotone_limit hab hb_nonneg stepInitSeq_monotone hf_cont hf_conv
  intro t₁ t₂ hle
  have h1 := associatedActivation_shift_eq_subdivision_limit hconv hsupp hf_cont hf_conv
    (t₁ + (d : ℝ) / 2)
  have h2 := associatedActivation_shift_eq_subdivision_limit hconv hsupp hf_cont hf_conv
    (t₂ + (d : ℝ) / 2)
  rw [add_sub_cancel_right] at h1 h2
  rw [← h1, ← h2]
  exact hf_mono (by linarith)

private lemma sum_range_sub_add (B : ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ Finset.range B, ∑ m ∈ Finset.range (B - l), g (l + m)) =
      ∑ k ∈ Finset.range B, ((k : ℝ) + 1) * g k := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, show B + 1 - B = 1 by omega, Finset.range_one,
      Finset.sum_singleton, add_zero]
    have hsplit :
        (∑ l ∈ Finset.range B, ∑ m ∈ Finset.range (B + 1 - l), g (l + m)) =
          (∑ l ∈ Finset.range B, ∑ m ∈ Finset.range (B - l), g (l + m)) +
            ∑ _l ∈ Finset.range B, g B := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlB : l ≤ B := (Finset.mem_range.mp hl).le
      rw [show B + 1 - l = (B - l) + 1 by omega, Finset.sum_range_succ,
        show l + (B - l) = B by omega]
    rw [hsplit, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_succ]
    ring

/-- Polynomial identity generation: if `φ` is supported in `(0, d + 1)` and satisfies the linear
reproduction identity `∑' i : ℤ, i * φ (s - i) = s - (d + 1) / 2`, then for every `B ≥ d`,
`associatedActivation d φ` sums the identity on `[-(B - d + 1) / 2, (B - d + 1) / 2]` with `B`
shifts and offset `(B - 1) / 2`. -/
theorem associatedActivation_sumsIdentityWith {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : Subdivision.IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1))
    (hpoly : ∀ s : ℝ, (∑' i : ℤ, (i : ℝ) * φ (s - (i : ℝ))) = s - ((d : ℝ) + 1) / 2)
    {B : ℕ} (hdB : d ≤ B) :
    SumsIdentityWith (associatedActivation d φ)
      (Set.Icc (-(((B : ℝ) - (d : ℝ) + 1) / 2)) (((B : ℝ) - (d : ℝ) + 1) / 2))
      B (((B : ℝ) - 1) / 2) := by
  have hd1 : 1 ≤ d := (hconv.mask_support_subset_of_support_subset hsupp).1
  have hB1 : 1 ≤ B := hd1.trans hdB
  have hdB_real : (d : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hdB
  have hrad_pos : 0 < ((B : ℝ) - (d : ℝ) + 1) / 2 := by linarith
  refine ⟨Set.ordConnected_Icc, ?_, hB1, fun t ht ↦ ?_⟩
  · rw [interior_Icc]
    exact ⟨by linarith, hrad_pos⟩
  · set u : ℝ := t + ((B : ℝ) + (d : ℝ) - 1) / 2
    have hu_low : (d : ℝ) - 1 ≤ u := by dsimp [u]; linarith [ht.1]
    have hu_high : u ≤ (B : ℝ) := by dsimp [u]; linarith [ht.2]
    have hterm : ∀ l : Fin B,
        associatedActivation d φ (t + ((B : ℝ) - 1) / 2 - (l : ℕ)) =
          -(1 / 2 : ℝ) + ∑ m ∈ Finset.range (B - (l : ℕ)), φ (u - (((l : ℕ) + m : ℕ) : ℝ)) := by
      intro l
      have harg : (t + ((B : ℝ) - 1) / 2 - (l : ℕ)) + (d : ℝ) / 2 = u - (l : ℕ) := by
        dsimp [u]; ring
      have hle : (t + ((B : ℝ) - 1) / 2 - (l : ℕ)) + (d : ℝ) / 2 ≤ ((B - (l : ℕ) : ℕ) : ℝ) := by
        rw [harg, Nat.cast_sub l.isLt.le]
        linarith
      rw [associatedActivation_eq_sum_range_of_le hsupp hle]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      rw [harg]
      push_cast
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun l ↦ ∑ m ∈ Finset.range (B - l), φ (u - ((l + m : ℕ) : ℝ))) B,
      sum_range_sub_add B (fun k ↦ φ (u - (k : ℕ)))]
    have hshift_range :
        (∑ k ∈ Finset.range B, ((k : ℝ) + 1) * φ (u - (k : ℕ))) =
          ∑ j ∈ Finset.range (B + 1), (j : ℝ) * φ (u + 1 - (j : ℕ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      ring
    rw [hshift_range]
    have htsum_eq := tsum_int_mul_phi_eq_sum_range hsupp (fun z ↦ (z : ℝ))
      (u := u + 1) (N := B + 1) (by linarith) (by push_cast; linarith)
    simp only [Int.cast_natCast] at htsum_eq
    rw [← htsum_eq, hpoly (u + 1)]
    dsimp [u]
    ring

end ActivationProperties

end Papers.arxiv_2410_12625

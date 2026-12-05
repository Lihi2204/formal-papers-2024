module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v1),
   https://arxiv.org/abs/2402.03964v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_03964.Defs

/-!
# Bi-Angular Overlap Counts and Mutually Unbiased Weighing Matrices

Formalizes cross-basis Parseval identities, orthogonality-fraction bounds motivating Almost Perfect
Mutually Unbiased Bases, exact bi-angular inner-product counts per basis vector and across full
APMUB/APRMUB families, rationality of $\beta^2$, exact two-valued overlap sets $\Delta$, and the
equivalence between Almost Perfect MUBs and Mutually Unbiased Weighing Matrices (MUWMs/MURWMs),
corresponding to Section 4.1 and Section 4.1.1 of `arXiv:2402.03964v1` under standard Lean axioms.

## Main declarations

- **Parseval & bounds**: `sum_norm_sq_complexRowInner_eq_one`, `sum_sq_realRowInner_eq_one`,
  `sum_sum_norm_sq_complexRowInner_eq_card`, `sum_sum_sq_realRowInner_eq_card`,
  `nonorthogonality_count_bounds`, `orthogonality_fraction_bounds`.
- **Bi-angular counts, rationality of $\beta^2$ & exact $\Delta$**: `IsAPMUBFamily.card_angle_eq`,
  `IsAPMUBFamily.card_orthogonal_eq`, `IsAPRMUBFamily.card_angle_eq`,
  `IsAPRMUBFamily.card_orthogonal_eq`, `IsAPMUBFamily.exists_nat_div_eq_sq`,
  `IsAPMUBFamily.one_le_beta`, `exists_rat_sq_of_isAPMUBFamily`, `exists_rat_sq_of_isAPRMUBFamily`,
  `IsAPMUBFamily.crossInnerMagnitudes_eq`, `IsAPRMUBFamily.realCrossInnerMagnitudes_eq`,
  `IsAPMUBFamily.row_injective`, `IsAPMUBFamily.card_row_image_eq`, `IsAPRMUBFamily.row_injective`,
  `IsAPRMUBFamily.card_row_image_eq`, `IsAPMUBFamily.card_total_orthogonal_eq`,
  `IsAPMUBFamily.card_total_angle_eq`, `IsAPRMUBFamily.card_total_orthogonal_eq`,
  `IsAPRMUBFamily.card_total_angle_eq`.
- **MUWMs & equivalence**: `AreMutuallyUnbiasedWeighingMatrices`, `IsMUWMFamily`,
  `AreMutuallyUnbiasedRealWeighingMatrices`, `IsMURWMFamily`, `apmubToMUWM`, `muwmToAPMUB`,
  `exists_isAPMUBFamily_iff_exists_isMUWMFamily`,
  `exists_isAPMUBFamily_delta_iff_exists_isMUWMFamily`, `aprmubToMURWM`, `murwmToAPRMUB`,
  `exists_isAPRMUBFamily_iff_exists_isMURWMFamily`,
  `exists_isAPRMUBFamily_delta_iff_exists_isMURWMFamily`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v1`):
  - Section 4.1, Equation (2) (lines 415–425): `sum_norm_sq_complexRowInner_eq_one`,
    `sum_sum_norm_sq_complexRowInner_eq_card`, `nonorthogonality_count_bounds`,
    `orthogonality_fraction_bounds`.
  - Section 4.1, Lemma 5 and Corollary 1 (lines 441–462):
    `IsAPMUBFamily.card_angle_eq`, `IsAPMUBFamily.card_orthogonal_eq`,
    `IsAPRMUBFamily.card_angle_eq`, `IsAPRMUBFamily.card_orthogonal_eq`,
    `exists_rat_sq_of_isAPMUBFamily`, `IsAPMUBFamily.crossInnerMagnitudes_eq`,
    `IsAPMUBFamily.card_row_image_eq`, `IsAPMUBFamily.card_total_orthogonal_eq`,
    `IsAPMUBFamily.card_total_angle_eq`, `IsAPRMUBFamily.card_total_orthogonal_eq`,
    `IsAPRMUBFamily.card_total_angle_eq`.
  - Section 4.1.1, Definition 8 and Lemma 6 (lines 468–489):
    `AreMutuallyUnbiasedWeighingMatrices`, `IsMUWMFamily`,
    `AreMutuallyUnbiasedRealWeighingMatrices`, `IsMURWMFamily`, `apmubToMUWM`, `muwmToAPMUB`,
    `exists_isAPMUBFamily_iff_exists_isMUWMFamily`,
    `exists_isAPMUBFamily_delta_iff_exists_isMUWMFamily`,
    `exists_isAPRMUBFamily_iff_exists_isMURWMFamily`,
    `exists_isAPRMUBFamily_delta_iff_exists_isMURWMFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix
open scoped Matrix

/-! ### 1. Cross-Basis Parseval Identities and Orthogonality-Fraction Bounds -/

section ParsevalAndBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Row Parseval identity across two complex orthonormal basis matrices. -/
theorem sum_norm_sq_complexRowInner_eq_one {M₁ M₂ : Matrix n n ℂ}
    (hM₁ : IsComplexOrthonormalBasis M₁) (hM₂ : IsComplexOrthonormalBasis M₂) (i : n) :
    ∑ j : n, ‖complexRowInner (M₁ i) (M₂ j)‖ ^ 2 = 1 := by
  have hU : (M₁ * M₂ᴴ) * (M₁ * M₂ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc M₂ᴴ, hM₂.conjTranspose_mul, Matrix.one_mul, hM₁.mul_conjTranspose]
  have hdiag : ((M₁ * M₂ᴴ) * (M₁ * M₂ᴴ)ᴴ) i i = (1 : Matrix n n ℂ) i i := by rw [hU]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ j : n, (M₁ * M₂ᴴ) i j * (M₁ * M₂ᴴ)ᴴ j i).re = 1 := by rw [hdiag, Complex.one_re]
  rw [Complex.re_sum] at hre
  have hterm : ∀ j : n, ((M₁ * M₂ᴴ) i j * (M₁ * M₂ᴴ)ᴴ j i).re =
      ‖complexRowInner (M₁ i) (M₂ j)‖ ^ 2 := fun j ↦ by
    rw [conjTranspose_apply, mul_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, norm_mul_conjTranspose_apply]
  rwa [Finset.sum_congr rfl fun j _ ↦ hterm j] at hre

/-- Total cross-basis Parseval identity across all row pairs of two complex orthonormal bases. -/
theorem sum_sum_norm_sq_complexRowInner_eq_card {M₁ M₂ : Matrix n n ℂ}
    (hM₁ : IsComplexOrthonormalBasis M₁) (hM₂ : IsComplexOrthonormalBasis M₂) :
    ∑ i : n, ∑ j : n, ‖complexRowInner (M₁ i) (M₂ j)‖ ^ 2 = (Fintype.card n : ℝ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ sum_norm_sq_complexRowInner_eq_one hM₁ hM₂ i]; simp

/-- Row Parseval identity across two real orthonormal basis matrices. -/
theorem sum_sq_realRowInner_eq_one {M₁ M₂ : Matrix n n ℝ}
    (hM₁ : IsRealOrthonormalBasis M₁) (hM₂ : IsRealOrthonormalBasis M₂) (i : n) :
    ∑ j : n, realRowInner (M₁ i) (M₂ j) ^ 2 = 1 := by
  have h := sum_norm_sq_complexRowInner_eq_one hM₁.toComplex hM₂.toComplex i
  simp_rw [norm_complexRowInner_map_ofReal, sq_abs] at h; exact h

/-- Total cross-basis Parseval identity across all row pairs of two real orthonormal bases. -/
theorem sum_sum_sq_realRowInner_eq_card {M₁ M₂ : Matrix n n ℝ}
    (hM₁ : IsRealOrthonormalBasis M₁) (hM₂ : IsRealOrthonormalBasis M₂) :
    ∑ i : n, ∑ j : n, realRowInner (M₁ i) (M₂ j) ^ 2 = (Fintype.card n : ℝ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ sum_sq_realRowInner_eq_one hM₁ hM₂ i]; simp

/-- Double-sided Parseval bounds on the count `n₂` of non-orthogonal cross-basis row pairs when
every non-zero overlap magnitude lies in `[βmin / √d, βmax / √d]`. -/
theorem nonorthogonality_count_bounds {M₁ M₂ : Matrix n n ℂ} {βmin βmax : ℝ}
    (hM₁ : IsComplexOrthonormalBasis M₁) (hM₂ : IsComplexOrthonormalBasis M₂)
    (hn : 0 < Fintype.card n) (hβmin : 0 ≤ βmin)
    (hbounds : ∀ p : n × n, complexRowInner (M₁ p.1) (M₂ p.2) ≠ 0 →
      βmin / Real.sqrt (Fintype.card n) ≤ ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ∧
        ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ≤ βmax / Real.sqrt (Fintype.card n)) :
    (#(Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) ≠ 0)) : ℝ) *
        βmin ^ 2 / (Fintype.card n : ℝ) ^ 2 ≤ 1 ∧
      1 ≤ (#(Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) ≠ 0)) : ℝ) *
        βmax ^ 2 / (Fintype.card n : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  let S₂ := Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) ≠ 0)
  have htotal : ∑ p ∈ S₂, ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ^ 2 = (Fintype.card n : ℝ) := by
    have hprod : ∑ p : n × n, ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ^ 2 = (Fintype.card n : ℝ) := by
      rw [Fintype.sum_prod_type]; exact sum_sum_norm_sq_complexRowInner_eq_card hM₁ hM₂
    rw [← hprod]; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
    have hp0 : complexRowInner (M₁ p.1) (M₂ p.2) = 0 := by
      by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
    rw [hp0, norm_zero, zero_pow two_ne_zero]
  have hlow : (#S₂ : ℝ) * (βmin ^ 2 / (Fintype.card n : ℝ)) ≤ (Fintype.card n : ℝ) :=
    calc (#S₂ : ℝ) * (βmin ^ 2 / (Fintype.card n : ℝ))
      _ = ∑ _p ∈ S₂, (βmin ^ 2 / (Fintype.card n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S₂, ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ^ 2 := Finset.sum_le_sum fun p hp ↦ by
          have hsq := pow_le_pow_left₀ (div_nonneg hβmin (Real.sqrt_nonneg _))
            (hbounds p (Finset.mem_filter.mp hp).2).1 2
          rwa [div_pow, Real.sq_sqrt hd_pos.le] at hsq
      _ = (Fintype.card n : ℝ) := htotal
  have hhigh : (Fintype.card n : ℝ) ≤ (#S₂ : ℝ) * (βmax ^ 2 / (Fintype.card n : ℝ)) :=
    calc (Fintype.card n : ℝ)
      _ = ∑ p ∈ S₂, ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ^ 2 := htotal.symm
      _ ≤ ∑ _p ∈ S₂, (βmax ^ 2 / (Fintype.card n : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hbounds p (Finset.mem_filter.mp hp).2).2 2
          rwa [div_pow, Real.sq_sqrt hd_pos.le] at hsq
      _ = (#S₂ : ℝ) * (βmax ^ 2 / (Fintype.card n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hr₁ : (#S₂ : ℝ) * βmin ^ 2 / (Fintype.card n : ℝ) ^ 2 =
      ((#S₂ : ℝ) * (βmin ^ 2 / (Fintype.card n : ℝ))) / (Fintype.card n : ℝ) := by ring
  have hr₂ : (#S₂ : ℝ) * βmax ^ 2 / (Fintype.card n : ℝ) ^ 2 =
      ((#S₂ : ℝ) * (βmax ^ 2 / (Fintype.card n : ℝ))) / (Fintype.card n : ℝ) := by ring
  exact ⟨hr₁ ▸ (div_le_one hd_pos).mpr hlow, hr₂ ▸ (one_le_div hd_pos).mpr hhigh⟩

/-- Bounds on the fraction `n₁ / d²` of orthogonal cross-basis row pairs between two complex
orthonormal basis matrices when non-zero overlap magnitudes lie in `[βmin / √d, βmax / √d]`. -/
theorem orthogonality_fraction_bounds {M₁ M₂ : Matrix n n ℂ} {βmin βmax : ℝ}
    (hM₁ : IsComplexOrthonormalBasis M₁) (hM₂ : IsComplexOrthonormalBasis M₂)
    (hn : 0 < Fintype.card n) (hβmin : 0 < βmin) (hβmax : 0 < βmax)
    (hbounds : ∀ p : n × n, complexRowInner (M₁ p.1) (M₂ p.2) ≠ 0 →
      βmin / Real.sqrt (Fintype.card n) ≤ ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ∧
        ‖complexRowInner (M₁ p.1) (M₂ p.2)‖ ≤ βmax / Real.sqrt (Fintype.card n)) :
    1 - 1 / βmin ^ 2 ≤
        (#(Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) = 0)) : ℝ) /
          (Fintype.card n : ℝ) ^ 2 ∧
      (#(Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) = 0)) : ℝ) /
          (Fintype.card n : ℝ) ^ 2 ≤ 1 - 1 / βmax ^ 2 := by
  have hd2_ne : (Fintype.card n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_pos.mpr hn).ne'
  rcases nonorthogonality_count_bounds hM₁ hM₂ hn hβmin.le hbounds with ⟨hlow, hhigh⟩
  let S₁ := Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) = 0)
  let S₂ := Finset.univ.filter (fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) ≠ 0)
  have hpart : #S₁ + #S₂ = Fintype.card n ^ 2 := by
    simpa [S₁, S₂, Fintype.card_prod, sq] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (n × n)))
      (p := fun p : n × n ↦ complexRowInner (M₁ p.1) (M₂ p.2) = 0)
  have hpartR : (#S₁ : ℝ) + (#S₂ : ℝ) = (Fintype.card n : ℝ) ^ 2 := by exact_mod_cast hpart
  have hrel : (#S₁ : ℝ) / (Fintype.card n : ℝ) ^ 2 = 1 - (#S₂ : ℝ) / (Fintype.card n : ℝ) ^ 2 := by
    have : ((#S₁ : ℝ) + (#S₂ : ℝ)) / (Fintype.card n : ℝ) ^ 2 = 1 := by rw [hpartR, div_self hd2_ne]
    rw [add_div] at this; linarith
  have hn₂_le : (#S₂ : ℝ) / (Fintype.card n : ℝ) ^ 2 ≤ 1 / βmin ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hβmin)]; simpa [S₂, mul_div_right_comm] using hlow
  have hn₂_ge : 1 / βmax ^ 2 ≤ (#S₂ : ℝ) / (Fintype.card n : ℝ) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hβmax)]; simpa [S₂, mul_div_right_comm] using hhigh
  change 1 - 1 / βmin ^ 2 ≤ (#S₁ : ℝ) / (Fintype.card n : ℝ) ^ 2 ∧
    (#S₁ : ℝ) / (Fintype.card n : ℝ) ^ 2 ≤ 1 - 1 / βmax ^ 2
  constructor <;> linarith

end ParsevalAndBounds

/-! ### 2. Bi-Angular Counts, Rationality of $\beta^2$, and Exact Two-Valued $\Delta$ -/

section BiangularCounts

private lemma card_filter_prod_univ {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    #(Finset.univ.filter P) = ∑ a : α, #(Finset.univ.filter (fun b : β ↦ P (a, b))) := by
  simp only [Finset.card_filter]; exact Fintype.sum_prod_type _

private lemma complexRowInner_map_ofReal_eq_zero {n : Type*} [Fintype n]
    (M₁ M₂ : Matrix n n ℝ) (i j : n) :
    (complexRowInner ((M₁.map Complex.ofReal) i) ((M₂.map Complex.ofReal) j) = 0) ↔
      realRowInner (M₁ i) (M₂ j) = 0 := by
  rw [← norm_eq_zero, norm_complexRowInner_map_ofReal, abs_eq_zero]

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- In an APMUB family `M` (`0 < Fintype.card n`), any basis vector `M l i` has overlap `β / √d`
with `d / β ^ 2` basis vectors of `M m` (`l ≠ m`). -/
theorem IsAPMUBFamily.card_angle_eq {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) {l m : ι} (hlm : l ≠ m) (hn : 0 < Fintype.card n) (i : n) :
    (#(Finset.univ.filter (fun j : n ↦
        ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n))) : ℝ) =
      (Fintype.card n : ℝ) / β ^ 2 := by
  rcases isAPMUBFamily_iff.mp h with ⟨hβ₀, _, hONB, hΔ⟩
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  let S₂ := Finset.univ.filter (fun j : n ↦
    ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n))
  have hp := sum_norm_sq_complexRowInner_eq_one (hONB l) (hONB m) i
  have hsf : ∑ j : n, ‖complexRowInner (M l i) (M m j)‖ ^ 2 =
      ∑ j ∈ S₂, ‖complexRowInner (M l i) (M m j)‖ ^ 2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    exact (hΔ l m hlm i j).elim (fun h0 ↦ by rw [h0, zero_pow two_ne_zero]) fun h1 ↦
      False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))
  have hc : ∑ j ∈ S₂, ‖complexRowInner (M l i) (M m j)‖ ^ 2 =
      (#S₂ : ℝ) * (β ^ 2 / (Fintype.card n : ℝ)) := by
    have hsq : ∀ j ∈ S₂, ‖complexRowInner (M l i) (M m j)‖ ^ 2 =
        β ^ 2 / (Fintype.card n : ℝ) := fun j hj ↦ by
      rw [(Finset.mem_filter.mp hj).2, div_pow, Real.sq_sqrt hd_pos.le]
    rw [Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul]
  rw [hsf, hc] at hp
  have hβ2_ne : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ₀.ne'
  have hd_ne : (Fintype.card n : ℝ) ≠ 0 := hd_pos.ne'
  calc (#S₂ : ℝ) = (#S₂ : ℝ) * (β ^ 2 / (Fintype.card n : ℝ)) * ((Fintype.card n : ℝ) / β ^ 2) := by
        field_simp
    _ = (Fintype.card n : ℝ) / β ^ 2 := by rw [hp, one_mul]

/-- In an APMUB family `M` (`0 < Fintype.card n`), any basis vector `M l i` is orthogonal to
`(1 - 1 / β ^ 2) * d` basis vectors of `M m` (`l ≠ m`). -/
theorem IsAPMUBFamily.card_orthogonal_eq {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) {l m : ι} (hlm : l ≠ m) (hn : 0 < Fintype.card n) (i : n) :
    (#(Finset.univ.filter (fun j : n ↦ complexRowInner (M l i) (M m j) = 0)) : ℝ) =
      (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := by
  rcases isAPMUBFamily_iff.mp h with ⟨hβ₀, _, _, hΔ⟩
  have hval_ne : β / Real.sqrt (Fintype.card n) ≠ 0 :=
    (div_pos hβ₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).ne'
  have hfn : Finset.univ.filter (fun j : n ↦ ¬ complexRowInner (M l i) (M m j) = 0) =
      Finset.univ.filter (fun j : n ↦
        ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ (hΔ l m hlm i j).resolve_left (norm_ne_zero_iff.mpr hne),
      fun h1 h0 ↦ hval_ne (by rw [← h1, h0, norm_zero])⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
    (p := fun j : n ↦ complexRowInner (M l i) (M m j) = 0)
  rw [hfn, Finset.card_univ] at hadd
  have haddR : (#(Finset.univ.filter (fun j : n ↦ complexRowInner (M l i) (M m j) = 0)) : ℝ) +
      (#(Finset.univ.filter (fun j : n ↦ ‖complexRowInner (M l i) (M m j)‖ =
        β / Real.sqrt (Fintype.card n))) : ℝ) = (Fintype.card n : ℝ) := by exact_mod_cast hadd
  rw [h.card_angle_eq hlm hn i] at haddR
  have hβ2_ne : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ₀.ne'
  have hsub : (Fintype.card n : ℝ) - (Fintype.card n : ℝ) / β ^ 2 =
      (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := by field_simp
  linarith

/-- Norm-form variant of `IsAPMUBFamily.card_orthogonal_eq`. -/
theorem IsAPMUBFamily.card_norm_zero_eq {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) {l m : ι} (hlm : l ≠ m) (hn : 0 < Fintype.card n) (i : n) :
    (#(Finset.univ.filter (fun j : n ↦ ‖complexRowInner (M l i) (M m j)‖ = 0)) : ℝ) =
      (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := by
  simpa [norm_eq_zero] using h.card_orthogonal_eq hlm hn i

/-- Real counterpart of `IsAPMUBFamily.card_angle_eq` for APRMUB families. -/
theorem IsAPRMUBFamily.card_angle_eq {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) {l m : ι} (hlm : l ≠ m) (hn : 0 < Fintype.card n) (i : n) :
    (#(Finset.univ.filter (fun j : n ↦
        |realRowInner (M l i) (M m j)| = β / Real.sqrt (Fintype.card n))) : ℝ) =
      (Fintype.card n : ℝ) / β ^ 2 := by
  have hc := h.toComplex.card_angle_eq hlm hn i
  simp_rw [norm_complexRowInner_map_ofReal] at hc; exact hc

/-- Real counterpart of `IsAPMUBFamily.card_orthogonal_eq` for APRMUB families. -/
theorem IsAPRMUBFamily.card_orthogonal_eq {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) {l m : ι} (hlm : l ≠ m) (hn : 0 < Fintype.card n) (i : n) :
    (#(Finset.univ.filter (fun j : n ↦ realRowInner (M l i) (M m j) = 0)) : ℝ) =
      (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := by
  have hc := h.toComplex.card_orthogonal_eq hlm hn i
  simp_rw [complexRowInner_map_ofReal_eq_zero] at hc; exact hc

/-- For any APMUB family of at least two bases in positive dimension `d`, `β ^ 2 = d / t₂` for a
positive integer `t₂ ≤ d`. -/
theorem IsAPMUBFamily.exists_nat_div_eq_sq [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) (hι : 1 < Fintype.card ι) (hn : 0 < Fintype.card n) :
    ∃ t₂ : ℕ, 0 < t₂ ∧ t₂ ≤ Fintype.card n ∧ β ^ 2 = (Fintype.card n : ℝ) / (t₂ : ℝ) := by
  rcases Fintype.one_lt_card_iff.mp hι, Fintype.card_pos_iff.mp hn with ⟨⟨l, m, hlm⟩, ⟨i⟩⟩
  let S₂ := Finset.univ.filter (fun j : n ↦
    ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n))
  have hcard := h.card_angle_eq hlm hn i
  have hβ₀ : 0 < β := (isAPMUBFamily_iff.mp h).1
  have ht₂ : (0 : ℝ) < (#S₂ : ℝ) := by
    rw [hcard]; exact div_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hβ₀)
  refine ⟨#S₂, Nat.cast_pos.mp ht₂,
    by simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset n)), ?_⟩
  rw [eq_div_iff ht₂.ne', hcard, mul_div_cancel₀ _ (sq_pos_of_pos hβ₀).ne']

/-- For any APMUB family of at least two bases in positive dimension, `1 ≤ β`. -/
theorem IsAPMUBFamily.one_le_beta [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) (hι : 1 < Fintype.card ι) (hn : 0 < Fintype.card n) :
    1 ≤ β := by
  rcases h.exists_nat_div_eq_sq hι hn with ⟨t₂, ht₂_pos, ht₂_le, hsq⟩
  have hβ₀ : 0 < β := (isAPMUBFamily_iff.mp h).1
  have h1 : 1 ≤ β ^ 2 := by rw [hsq, one_le_div (Nat.cast_pos.mpr ht₂_pos)]; exact_mod_cast ht₂_le
  nlinarith

/-- Rationality of `β ^ 2` for any APMUB family of at least two bases in positive dimension. -/
theorem exists_rat_sq_of_isAPMUBFamily [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) (hι : 1 < Fintype.card ι) (hn : 0 < Fintype.card n) :
    ∃ q : ℚ, (q : ℝ) = β ^ 2 := by
  rcases h.exists_nat_div_eq_sq hι hn with ⟨t₂, _, _, hsq⟩
  exact ⟨(Fintype.card n : ℚ) / (t₂ : ℚ), by simp [hsq]⟩

/-- Rationality of `β ^ 2` for any APRMUB family of at least two bases in positive dimension. -/
theorem exists_rat_sq_of_isAPRMUBFamily [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) (hι : 1 < Fintype.card ι) (hn : 0 < Fintype.card n) :
    ∃ q : ℚ, (q : ℝ) = β ^ 2 := exists_rat_sq_of_isAPMUBFamily h.toComplex hι hn

/-- Exact two-valued cross-basis overlap set `Δ = {0, β / √d}` when `1 < Fintype.card ι`,
`0 < Fintype.card n`, and `1 < β`. -/
theorem IsAPMUBFamily.crossInnerMagnitudes_eq [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) (hι : 1 < Fintype.card ι) (hn : 0 < Fintype.card n) (hβ : 1 < β) :
    crossInnerMagnitudes M = {0, β / Real.sqrt (Fintype.card n)} := by
  apply Set.Subset.antisymm h.crossInnerMagnitudes_subset
  rcases Fintype.one_lt_card_iff.mp hι, Fintype.card_pos_iff.mp hn with ⟨⟨l, m, hlm⟩, ⟨i⟩⟩
  rintro x (rfl | rfl)
  · have hposR : (0 : ℝ) <
        (#(Finset.univ.filter (fun j : n ↦ ‖complexRowInner (M l i) (M m j)‖ = 0)) : ℝ) := by
      rw [h.card_norm_zero_eq hlm hn i]
      have hlt : 1 / β ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
      exact mul_pos (by linarith) (Nat.cast_pos.mpr hn)
    rcases Finset.card_pos.mp (Nat.cast_pos.mp hposR) with ⟨j, hj⟩
    exact mem_crossInnerMagnitudes_iff.mpr ⟨l, m, hlm, i, j, (Finset.mem_filter.mp hj).2.symm⟩
  · have hposR : (0 : ℝ) < (#(Finset.univ.filter (fun j : n ↦
        ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n))) : ℝ) := by
      rw [h.card_angle_eq hlm hn i]
      exact div_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos (by linarith))
    rcases Finset.card_pos.mp (Nat.cast_pos.mp hposR) with ⟨j, hj⟩
    exact mem_crossInnerMagnitudes_iff.mpr ⟨l, m, hlm, i, j, (Finset.mem_filter.mp hj).2.symm⟩

/-- Real counterpart of `IsAPMUBFamily.crossInnerMagnitudes_eq` for APRMUB families. -/
theorem IsAPRMUBFamily.realCrossInnerMagnitudes_eq [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) (hι : 1 < Fintype.card ι) (hn : 0 < Fintype.card n) (hβ : 1 < β) :
    realCrossInnerMagnitudes M = {0, β / Real.sqrt (Fintype.card n)} := by
  rw [← crossInnerMagnitudes_ofReal]; exact h.toComplex.crossInnerMagnitudes_eq hι hn hβ

/-- Whenever `β ≠ √d`, all row vectors `M l i` across an APMUB family are pairwise distinct. -/
theorem IsAPMUBFamily.row_injective {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) (hβ : β ≠ Real.sqrt (Fintype.card n)) :
    Function.Injective (fun p : ι × n ↦ M p.1 p.2) := by
  rcases isAPMUBFamily_iff.mp h with ⟨_, _, hONB, hΔ⟩
  rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ heq; dsimp at heq
  have hself : ‖complexRowInner (M l₁ i₁) (M l₂ i₂)‖ = 1 := by
    rw [← heq, (hONB l₁).complexRowInner_self i₁, norm_one]
  by_cases hl : l₁ = l₂
  · subst hl; by_cases hi : i₁ = i₂
    · subst hi; rfl
    · rw [(hONB l₁).complexRowInner_eq_zero_of_ne hi, norm_zero] at hself
      exact False.elim (zero_ne_one hself)
  · rcases hΔ l₁ l₂ hl i₁ i₂ with h0 | h1
    · rw [h0] at hself; exact False.elim (zero_ne_one hself)
    · rw [h1] at hself
      have hsqrt_ne : Real.sqrt (Fintype.card n) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₁⟩))).ne'
      exact False.elim (hβ ((div_eq_one_iff_eq hsqrt_ne).mp hself))

/-- Whenever `β ≠ √d`, an APMUB family of `r` bases in dimension `d` produces `r * d` vectors. -/
theorem IsAPMUBFamily.card_row_image_eq [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) (hβ : β ≠ Real.sqrt (Fintype.card n)) :
    #(Finset.univ.image (fun p : ι × n ↦ M p.1 p.2)) = Fintype.card ι * Fintype.card n := by
  rw [Finset.card_image_of_injective _ (h.row_injective hβ), Finset.card_univ, Fintype.card_prod]

/-- Global orthogonality count for an APMUB family: each `M l i` is orthogonal to
`(d - 1) + (r - 1) * (1 - 1 / β ^ 2) * d` other indexed basis vectors. -/
theorem IsAPMUBFamily.card_total_orthogonal_eq [Fintype ι] [DecidableEq ι] {β : ℝ}
    {M : ι → Matrix n n ℂ} (h : IsAPMUBFamily β M) (hn : 0 < Fintype.card n) (l : ι) (i : n) :
    (#((Finset.univ.erase (l, i)).filter (fun p : ι × n ↦
        complexRowInner (M l i) (M p.1 p.2) = 0)) : ℝ) =
      ((Fintype.card n : ℝ) - 1) +
        ((Fintype.card ι : ℝ) - 1) * (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := by
  have hONB : IsComplexOrthonormalBasis (M l) := (isAPMUBFamily_iff.mp h).2.2.1 l
  have heq : (Finset.univ.erase (l, i)).filter
      (fun p : ι × n ↦ complexRowInner (M l i) (M p.1 p.2) = 0) =
      Finset.univ.filter (fun p : ι × n ↦ complexRowInner (M l i) (M p.1 p.2) = 0) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨fun hpli ↦ one_ne_zero
      (by rwa [hpli, hONB.complexRowInner_self i] at hp), hp⟩⟩
  rw [heq, card_filter_prod_univ, Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hsame : Finset.univ.filter (fun j : n ↦ complexRowInner (M l i) (M l j) = 0) =
      Finset.univ.erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h0 hji ↦ one_ne_zero (by rwa [hji, hONB.complexRowInner_self i] at h0),
      fun hji ↦ hONB.complexRowInner_eq_zero_of_ne (Ne.symm hji)⟩
  have hcongr : ∀ m ∈ Finset.univ.erase l,
      (#(Finset.univ.filter (fun j : n ↦ complexRowInner (M l i) (M m j) = 0)) : ℝ) =
      (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := fun m hm ↦
    h.card_orthogonal_eq (Finset.ne_of_mem_erase hm).symm hn i
  have hι_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨l⟩
  rw [hsame, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hn,
    Nat.cast_one, Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Nat.cast_sub hι_pos,
    Nat.cast_one, mul_assoc]

/-- Global bi-angular overlap count for an APMUB family: each `M l i` has overlap magnitude
`β / √d` with `(r - 1) * (d / β ^ 2)` other indexed basis vectors. -/
theorem IsAPMUBFamily.card_total_angle_eq [Fintype ι] [DecidableEq ι] {β : ℝ}
    {M : ι → Matrix n n ℂ} (h : IsAPMUBFamily β M) (hn : 0 < Fintype.card n) (l : ι) (i : n) :
    (#((Finset.univ.erase (l, i)).filter (fun p : ι × n ↦
        ‖complexRowInner (M l i) (M p.1 p.2)‖ = β / Real.sqrt (Fintype.card n))) : ℝ) =
      ((Fintype.card ι : ℝ) - 1) * ((Fintype.card n : ℝ) / β ^ 2) := by
  rcases isAPMUBFamily_iff.mp h with ⟨hβ₀, _, hONB, _⟩
  have hval_ne : β / Real.sqrt (Fintype.card n) ≠ 0 :=
    (div_pos hβ₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).ne'
  have hrew : (Finset.univ.erase (l, i)).filter (fun p : ι × n ↦
      ‖complexRowInner (M l i) (M p.1 p.2)‖ = β / Real.sqrt (Fintype.card n)) =
      Finset.univ.filter (fun p : ι × n ↦ p.1 ≠ l ∧
        ‖complexRowInner (M l i) (M p.1 p.2)‖ = β / Real.sqrt (Fintype.card n)) := by
    ext ⟨m, j⟩; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    refine ⟨fun ⟨hne, hnorm⟩ ↦ ⟨fun hml ↦ ?_, hnorm⟩, fun ⟨hml, hnorm⟩ ↦
      ⟨fun hEq ↦ hml (congr_arg Prod.fst hEq), hnorm⟩⟩
    subst hml
    rw [(hONB m).complexRowInner_eq_zero_of_ne (fun hij ↦ hne (by rw [hij])), norm_zero] at hnorm
    exact hval_ne hnorm.symm
  rw [hrew, card_filter_prod_univ, Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hcongr : ∀ m ∈ Finset.univ.erase l,
      (#(Finset.univ.filter (fun j : n ↦ m ≠ l ∧
        ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n))) : ℝ) =
      (Fintype.card n : ℝ) / β ^ 2 := fun m hm ↦ by
    have hml : m ≠ l := Finset.ne_of_mem_erase hm
    simpa [hml] using h.card_angle_eq hml.symm hn i
  have hι_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨l⟩
  simp only [ne_eq, not_true_eq_false, false_and, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, zero_add]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Nat.cast_sub hι_pos,
    Nat.cast_one]

/-- Whenever `β ≠ √d`, all row vectors `M l i` across an APRMUB family are pairwise distinct. -/
theorem IsAPRMUBFamily.row_injective {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) (hβ : β ≠ Real.sqrt (Fintype.card n)) :
    Function.Injective (fun p : ι × n ↦ M p.1 p.2) := fun _ _ hp ↦
  h.toComplex.row_injective hβ (funext fun x ↦ congr_arg Complex.ofReal (congr_fun hp x))

/-- Whenever `β ≠ √d`, an APRMUB family of `r` bases in dimension `d` produces `r * d` vectors. -/
theorem IsAPRMUBFamily.card_row_image_eq [Fintype ι] {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) (hβ : β ≠ Real.sqrt (Fintype.card n)) :
    #(Finset.univ.image (fun p : ι × n ↦ M p.1 p.2)) = Fintype.card ι * Fintype.card n := by
  rw [Finset.card_image_of_injective _ (h.row_injective hβ), Finset.card_univ, Fintype.card_prod]

/-- Global orthogonality count for an APRMUB family over `Finset.univ.erase (l, i)`. -/
theorem IsAPRMUBFamily.card_total_orthogonal_eq [Fintype ι] [DecidableEq ι] {β : ℝ}
    {M : ι → Matrix n n ℝ} (h : IsAPRMUBFamily β M) (hn : 0 < Fintype.card n) (l : ι) (i : n) :
    (#((Finset.univ.erase (l, i)).filter (fun p : ι × n ↦
        realRowInner (M l i) (M p.1 p.2) = 0)) : ℝ) =
      ((Fintype.card n : ℝ) - 1) +
        ((Fintype.card ι : ℝ) - 1) * (1 - 1 / β ^ 2) * (Fintype.card n : ℝ) := by
  have hc := h.toComplex.card_total_orthogonal_eq hn l i
  simp_rw [complexRowInner_map_ofReal_eq_zero] at hc; exact hc

/-- Global bi-angular overlap count for an APRMUB family over `Finset.univ.erase (l, i)`. -/
theorem IsAPRMUBFamily.card_total_angle_eq [Fintype ι] [DecidableEq ι] {β : ℝ}
    {M : ι → Matrix n n ℝ} (h : IsAPRMUBFamily β M) (hn : 0 < Fintype.card n) (l : ι) (i : n) :
    (#((Finset.univ.erase (l, i)).filter (fun p : ι × n ↦
        |realRowInner (M l i) (M p.1 p.2)| = β / Real.sqrt (Fintype.card n))) : ℝ) =
      ((Fintype.card ι : ℝ) - 1) * ((Fintype.card n : ℝ) / β ^ 2) := by
  have hc := h.toComplex.card_total_angle_eq hn l i
  simp_rw [norm_complexRowInner_map_ofReal] at hc; exact hc

end BiangularCounts

/-! ### 3. Mutually Unbiased Weighing Matrices and Equivalence with APMUBs -/

section ForwardMaps
variable {n : Type*} [Fintype n]

/-- Constructs `r` complex weighing matrices `M 0 * (M k.succ)ᴴ` from an `(r + 1)`-APMUB family. -/
def apmubToMUWM {r : ℕ} (M : Fin (r + 1) → Matrix n n ℂ) : Fin r → Matrix n n ℂ :=
  fun k ↦ M 0 * (M k.succ)ᴴ
lemma apmubToMUWM_def {r : ℕ} (M : Fin (r + 1) → Matrix n n ℂ) :
    apmubToMUWM M = fun k ↦ M 0 * (M k.succ)ᴴ := by rfl
@[simp, grind =] lemma apmubToMUWM_apply {r : ℕ} (M : Fin (r + 1) → Matrix n n ℂ) (k : Fin r) :
    apmubToMUWM M k = M 0 * (M k.succ)ᴴ := by rfl

/-- Constructs `r` real weighing matrices `M 0 * (M k.succ)ᵀ` from an `(r + 1)`-APRMUB family. -/
def aprmubToMURWM {r : ℕ} (M : Fin (r + 1) → Matrix n n ℝ) : Fin r → Matrix n n ℝ :=
  fun k ↦ M 0 * (M k.succ)ᵀ
lemma aprmubToMURWM_def {r : ℕ} (M : Fin (r + 1) → Matrix n n ℝ) :
    aprmubToMURWM M = fun k ↦ M 0 * (M k.succ)ᵀ := by rfl
@[simp, grind =] lemma aprmubToMURWM_apply {r : ℕ} (M : Fin (r + 1) → Matrix n n ℝ) (k : Fin r) :
    aprmubToMURWM M k = M 0 * (M k.succ)ᵀ := by rfl

end ForwardMaps

section BackwardMaps
variable {n : Type*} [DecidableEq n]

/-- Constructs `(r + 1)` complex bases `(1, (W 0)ᴴ, …)` from an `r`-element MUWM family `W`. -/
def muwmToAPMUB {r : ℕ} (W : Fin r → Matrix n n ℂ) : Fin (r + 1) → Matrix n n ℂ :=
  Fin.cases 1 (fun k ↦ (W k)ᴴ)
lemma muwmToAPMUB_def {r : ℕ} (W : Fin r → Matrix n n ℂ) :
    muwmToAPMUB W = Fin.cases 1 (fun k ↦ (W k)ᴴ) := by rfl
@[simp, grind =] lemma muwmToAPMUB_zero {r : ℕ} (W : Fin r → Matrix n n ℂ) :
    muwmToAPMUB W 0 = 1 := by rfl
@[simp, grind =] lemma muwmToAPMUB_succ {r : ℕ} (W : Fin r → Matrix n n ℂ) (k : Fin r) :
    muwmToAPMUB W k.succ = (W k)ᴴ := by rfl

/-- Constructs `(r + 1)` real bases `(1, (W 0)ᵀ, …)` from an `r`-element MURWM family `W`. -/
def murwmToAPRMUB {r : ℕ} (W : Fin r → Matrix n n ℝ) : Fin (r + 1) → Matrix n n ℝ :=
  Fin.cases 1 (fun k ↦ (W k)ᵀ)
lemma murwmToAPRMUB_def {r : ℕ} (W : Fin r → Matrix n n ℝ) :
    murwmToAPRMUB W = Fin.cases 1 (fun k ↦ (W k)ᵀ) := by rfl
@[simp, grind =] lemma murwmToAPRMUB_zero {r : ℕ} (W : Fin r → Matrix n n ℝ) :
    murwmToAPRMUB W 0 = 1 := by rfl
@[simp, grind =] lemma murwmToAPRMUB_succ {r : ℕ} (W : Fin r → Matrix n n ℝ) (k : Fin r) :
    murwmToAPRMUB W k.succ = (W k)ᵀ := by rfl

end BackwardMaps

section MutuallyUnbiasedWeighingMatrices

private lemma map_ofReal_mul {n : Type*} [Fintype n] (M₁ M₂ : Matrix n n ℝ) :
    M₁.map Complex.ofReal * M₂.map Complex.ofReal = (M₁ * M₂).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
private lemma conjTranspose_map_ofReal {n : Type*} (M : Matrix n n ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by ext i j; simp
private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma map_ofReal_injective {n : Type*} :
    Function.Injective (fun M : Matrix n n ℝ ↦ M.map Complex.ofReal) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (by simpa using congr_arg (fun A ↦ A i j) h)
private lemma isComplexWeighingMatrix_map_ofReal_iff {n : Type*} [Fintype n] [DecidableEq n]
    {w : ℝ} {W : Matrix n n ℝ} :
    IsComplexWeighingMatrix w (W.map Complex.ofReal) ↔ IsRealWeighingMatrix w W :=
  ⟨fun h ↦ isRealWeighingMatrix_iff_abs.mpr ⟨h.pos, map_ofReal_injective (by
    dsimp; rw [← map_ofReal_mul, ← conjTranspose_map_ofReal, h.conjTranspose_mul, map_ofReal_one]),
    fun i j ↦ by simpa [Complex.norm_real] using h.entry_eq_zero_or_norm_eq i j⟩,
    fun h ↦ h.toComplex⟩
private lemma isComplexOrthonormalBasis_map_ofReal_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} :
    IsComplexOrthonormalBasis (M.map Complex.ofReal) ↔ IsRealOrthonormalBasis M :=
  ⟨fun h ↦ isRealOrthonormalBasis_iff.mpr ⟨map_ofReal_injective (by
    dsimp; rw [← map_ofReal_mul, ← conjTranspose_map_ofReal, h.mul_conjTranspose, map_ofReal_one]),
    map_ofReal_injective (by dsimp; rw [← map_ofReal_mul, ← conjTranspose_map_ofReal,
      h.conjTranspose_mul, map_ofReal_one])⟩, fun h ↦ h.toComplex⟩
private lemma isAPMUBFamily_map_ofReal_iff {ι n : Type*} [Fintype n] [DecidableEq n]
    {β : ℝ} {M : ι → Matrix n n ℝ} :
    IsAPMUBFamily β (fun l ↦ (M l).map Complex.ofReal) ↔ IsAPRMUBFamily β M := by
  simp only [isAPMUBFamily_iff, isAPRMUBFamily_iff, isComplexOrthonormalBasis_map_ofReal_iff,
    norm_complexRowInner_map_ofReal]

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- Two complex weighing matrices `W₁, W₂` of weight `w` are *mutually unbiased weighing matrices*
(MUWM) if `W₁ᴴ * W₂` is again a complex weighing matrix of weight `w`. -/
def AreMutuallyUnbiasedWeighingMatrices (w : ℝ) (W₁ W₂ : Matrix n n ℂ) : Prop :=
  IsComplexWeighingMatrix w W₁ ∧ IsComplexWeighingMatrix w W₂ ∧ IsComplexWeighingMatrix w (W₁ᴴ * W₂)
lemma areMutuallyUnbiasedWeighingMatrices_def (w : ℝ) (W₁ W₂ : Matrix n n ℂ) :
    AreMutuallyUnbiasedWeighingMatrices w W₁ W₂ ↔ IsComplexWeighingMatrix w W₁ ∧
      IsComplexWeighingMatrix w W₂ ∧ IsComplexWeighingMatrix w (W₁ᴴ * W₂) := Iff.rfl
@[simp, grind =] lemma areMutuallyUnbiasedWeighingMatrices_iff {w : ℝ} {W₁ W₂ : Matrix n n ℂ} :
    AreMutuallyUnbiasedWeighingMatrices w W₁ W₂ ↔ IsComplexWeighingMatrix w W₁ ∧
      IsComplexWeighingMatrix w W₂ ∧ IsComplexWeighingMatrix w (W₁ᴴ * W₂) := Iff.rfl

/-- Symmetry of `AreMutuallyUnbiasedWeighingMatrices`. -/
theorem AreMutuallyUnbiasedWeighingMatrices.symm {w : ℝ} {W₁ W₂ : Matrix n n ℂ}
    (h : AreMutuallyUnbiasedWeighingMatrices w W₁ W₂) :
    AreMutuallyUnbiasedWeighingMatrices w W₂ W₁ := by
  rcases areMutuallyUnbiasedWeighingMatrices_iff.mp h with ⟨h₁, h₂, h₁₂⟩
  exact areMutuallyUnbiasedWeighingMatrices_iff.mpr ⟨h₂, h₁, by simpa using h₁₂.conjTranspose⟩

/-- An indexed family `W : ι → Matrix n n ℂ` is a family of *mutually unbiased weighing matrices*
(MUWM) of weight `w` if each `W l` and each `(W l)ᴴ * W m` (`l ≠ m`) has weight `w`. -/
def IsMUWMFamily (w : ℝ) (W : ι → Matrix n n ℂ) : Prop :=
  (∀ l : ι, IsComplexWeighingMatrix w (W l)) ∧
    ∀ l m : ι, l ≠ m → IsComplexWeighingMatrix w ((W l)ᴴ * W m)
lemma isMUWMFamily_def (w : ℝ) (W : ι → Matrix n n ℂ) :
    IsMUWMFamily w W ↔ (∀ l : ι, IsComplexWeighingMatrix w (W l)) ∧
      ∀ l m : ι, l ≠ m → IsComplexWeighingMatrix w ((W l)ᴴ * W m) := Iff.rfl
@[simp, grind =] lemma isMUWMFamily_iff {w : ℝ} {W : ι → Matrix n n ℂ} :
    IsMUWMFamily w W ↔ (∀ l : ι, IsComplexWeighingMatrix w (W l)) ∧
      ∀ l m : ι, l ≠ m → IsComplexWeighingMatrix w ((W l)ᴴ * W m) := Iff.rfl

/-- Distinct members of an MUWM family are mutually unbiased weighing matrices. -/
theorem IsMUWMFamily.areMutuallyUnbiasedWeighingMatrices {w : ℝ} {W : ι → Matrix n n ℂ}
    (h : IsMUWMFamily w W) {l m : ι} (hlm : l ≠ m) :
    AreMutuallyUnbiasedWeighingMatrices w (W l) (W m) := by
  rcases isMUWMFamily_iff.mp h with ⟨hW, hpair⟩
  exact areMutuallyUnbiasedWeighingMatrices_iff.mpr ⟨hW l, hW m, hpair l m hlm⟩

/-- Two real weighing matrices `W₁, W₂` of weight `w` are *mutually unbiased real weighing matrices*
(MURWM) if `W₁ᵀ * W₂` is again a real weighing matrix of weight `w`. -/
def AreMutuallyUnbiasedRealWeighingMatrices (w : ℝ) (W₁ W₂ : Matrix n n ℝ) : Prop :=
  IsRealWeighingMatrix w W₁ ∧ IsRealWeighingMatrix w W₂ ∧ IsRealWeighingMatrix w (W₁ᵀ * W₂)
lemma areMutuallyUnbiasedRealWeighingMatrices_def (w : ℝ) (W₁ W₂ : Matrix n n ℝ) :
    AreMutuallyUnbiasedRealWeighingMatrices w W₁ W₂ ↔ IsRealWeighingMatrix w W₁ ∧
      IsRealWeighingMatrix w W₂ ∧ IsRealWeighingMatrix w (W₁ᵀ * W₂) := Iff.rfl
@[simp, grind =] lemma areMutuallyUnbiasedRealWeighingMatrices_iff {w : ℝ} {W₁ W₂ : Matrix n n ℝ} :
    AreMutuallyUnbiasedRealWeighingMatrices w W₁ W₂ ↔ IsRealWeighingMatrix w W₁ ∧
      IsRealWeighingMatrix w W₂ ∧ IsRealWeighingMatrix w (W₁ᵀ * W₂) := Iff.rfl

/-- Symmetry of `AreMutuallyUnbiasedRealWeighingMatrices`. -/
theorem AreMutuallyUnbiasedRealWeighingMatrices.symm {w : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (h : AreMutuallyUnbiasedRealWeighingMatrices w W₁ W₂) :
    AreMutuallyUnbiasedRealWeighingMatrices w W₂ W₁ := by
  rcases areMutuallyUnbiasedRealWeighingMatrices_iff.mp h with ⟨h₁, h₂, h₁₂⟩
  exact areMutuallyUnbiasedRealWeighingMatrices_iff.mpr ⟨h₂, h₁, by simpa using h₁₂.transpose⟩

/-- Embedding mutually unbiased real weighing matrices into `ℂ` yields MUWMs of weight `w`. -/
theorem AreMutuallyUnbiasedRealWeighingMatrices.toComplex {w : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (h : AreMutuallyUnbiasedRealWeighingMatrices w W₁ W₂) :
    AreMutuallyUnbiasedWeighingMatrices w (W₁.map Complex.ofReal) (W₂.map Complex.ofReal) := by
  rcases areMutuallyUnbiasedRealWeighingMatrices_iff.mp h with ⟨h₁, h₂, h₁₂⟩
  refine areMutuallyUnbiasedWeighingMatrices_iff.mpr ⟨h₁.toComplex, h₂.toComplex, ?_⟩
  rw [conjTranspose_map_ofReal, map_ofReal_mul]; exact h₁₂.toComplex

/-- An indexed family `W : ι → Matrix n n ℝ` is a family of *mutually unbiased real weighing
matrices* (MURWM) of weight `w` if each `W l` and each `(W l)ᵀ * W m` (`l ≠ m`) has weight `w`. -/
def IsMURWMFamily (w : ℝ) (W : ι → Matrix n n ℝ) : Prop :=
  (∀ l : ι, IsRealWeighingMatrix w (W l)) ∧
    ∀ l m : ι, l ≠ m → IsRealWeighingMatrix w ((W l)ᵀ * W m)
lemma isMURWMFamily_def (w : ℝ) (W : ι → Matrix n n ℝ) :
    IsMURWMFamily w W ↔ (∀ l : ι, IsRealWeighingMatrix w (W l)) ∧
      ∀ l m : ι, l ≠ m → IsRealWeighingMatrix w ((W l)ᵀ * W m) := Iff.rfl
@[simp, grind =] lemma isMURWMFamily_iff {w : ℝ} {W : ι → Matrix n n ℝ} :
    IsMURWMFamily w W ↔ (∀ l : ι, IsRealWeighingMatrix w (W l)) ∧
      ∀ l m : ι, l ≠ m → IsRealWeighingMatrix w ((W l)ᵀ * W m) := Iff.rfl

/-- Distinct members of an MURWM family are mutually unbiased real weighing matrices. -/
theorem IsMURWMFamily.areMutuallyUnbiasedRealWeighingMatrices {w : ℝ} {W : ι → Matrix n n ℝ}
    (h : IsMURWMFamily w W) {l m : ι} (hlm : l ≠ m) :
    AreMutuallyUnbiasedRealWeighingMatrices w (W l) (W m) := by
  rcases isMURWMFamily_iff.mp h with ⟨hW, hpair⟩
  exact areMutuallyUnbiasedRealWeighingMatrices_iff.mpr ⟨hW l, hW m, hpair l m hlm⟩

private lemma isMUWMFamily_map_ofReal_iff {w : ℝ} {W : ι → Matrix n n ℝ} :
    IsMUWMFamily w (fun l ↦ (W l).map Complex.ofReal) ↔ IsMURWMFamily w W := by
  simp only [isMUWMFamily_iff, isMURWMFamily_iff, conjTranspose_map_ofReal, map_ofReal_mul,
    isComplexWeighingMatrix_map_ofReal_iff]

/-- Embedding an MURWM family into `ℂ` yields an MUWM family of the same weight. -/
theorem IsMURWMFamily.toComplex {w : ℝ} {W : ι → Matrix n n ℝ} (h : IsMURWMFamily w W) :
    IsMUWMFamily w (fun l ↦ (W l).map Complex.ofReal) := isMUWMFamily_map_ofReal_iff.mpr h

private lemma one_div_sqrt_div_sq {d β : ℝ} (hd : 0 < d) (hβ : 0 < β) :
    1 / Real.sqrt (d / β ^ 2) = β / Real.sqrt d := by
  rw [Real.sqrt_div hd.le, Real.sqrt_sq hβ.le, one_div_div]

private lemma isComplexWeighingMatrix_mul_conjTranspose_of_isAPMUB {β : ℝ}
    {M : ι → Matrix n n ℂ} (h : IsAPMUBFamily β M) {l m : ι} (hlm : l ≠ m)
    (hn : 0 < Fintype.card n) :
    IsComplexWeighingMatrix ((Fintype.card n : ℝ) / β ^ 2) (M l * (M m)ᴴ) := by
  rcases isAPMUBFamily_iff.mp h with ⟨hβ₀, _, hONB, hΔ⟩
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  rw [isComplexWeighingMatrix_iff_norm]
  refine ⟨div_pos hd_pos (sq_pos_of_pos hβ₀), ?_, fun i j ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (M l)ᴴ, (hONB l).conjTranspose_mul, Matrix.one_mul,
      (hONB m).mul_conjTranspose]
  · rw [one_div_sqrt_div_sq hd_pos hβ₀]
    rcases hΔ l m hlm i j with h0 | h1
    · rw [← norm_mul_conjTranspose_apply, norm_eq_zero] at h0; exact Or.inl h0
    · rw [← norm_mul_conjTranspose_apply] at h1; exact Or.inr h1

/-- `apmubToMUWM` maps an `(r + 1)`-element APMUB family to an `r`-element MUWM family of weight
`d / β ^ 2`. -/
theorem IsAPMUBFamily.isMUWMFamily_apmubToMUWM {r : ℕ} {β : ℝ}
    {M : Fin (r + 1) → Matrix n n ℂ} (h : IsAPMUBFamily β M) (hn : 0 < Fintype.card n) :
    IsMUWMFamily ((Fintype.card n : ℝ) / β ^ 2) (apmubToMUWM M) := by
  have hONB0 : IsComplexOrthonormalBasis (M 0) := (isAPMUBFamily_iff.mp h).2.2.1 0
  refine isMUWMFamily_iff.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
  · rw [apmubToMUWM_apply]
    exact isComplexWeighingMatrix_mul_conjTranspose_of_isAPMUB h (Fin.succ_ne_zero k).symm hn
  · have hprod : (apmubToMUWM M k₁)ᴴ * apmubToMUWM M k₂ = M k₁.succ * (M k₂.succ)ᴴ := by
      rw [apmubToMUWM_apply, apmubToMUWM_apply, Matrix.conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (M 0)ᴴ,
        hONB0.conjTranspose_mul, Matrix.one_mul]
    rw [hprod]
    exact isComplexWeighingMatrix_mul_conjTranspose_of_isAPMUB h (Fin.succ_inj.ne.mpr hk) hn

/-- `muwmToAPMUB` maps an `r`-element MUWM family of weight `d / β ^ 2` (`0 < β ≤ 2`) to an
`(r + 1)`-element APMUB family with parameter `β`. -/
theorem IsMUWMFamily.isAPMUBFamily_muwmToAPMUB {r : ℕ} {β : ℝ}
    {W : Fin r → Matrix n n ℂ} (h : IsMUWMFamily ((Fintype.card n : ℝ) / β ^ 2) W)
    (hn : 0 < Fintype.card n) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    IsAPMUBFamily β (muwmToAPMUB W) := by
  rcases isMUWMFamily_iff.mp h with ⟨hW, hpair⟩
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  have hentry_of : ∀ {A : Matrix n n ℂ},
      IsComplexWeighingMatrix ((Fintype.card n : ℝ) / β ^ 2) A →
      ∀ i j : n, ‖A i j‖ = 0 ∨ ‖A i j‖ = β / Real.sqrt (Fintype.card n) := by
    intro A hA i j; rcases hA.entry_eq_zero_or_norm_eq i j with h0 | h1
    · exact Or.inl (by simp [h0])
    · rw [one_div_sqrt_div_sq hd_pos hβ₀] at h1; exact Or.inr h1
  refine isAPMUBFamily_iff.mpr ⟨hβ₀, hβ₂, fun l ↦ ?_, fun l m ↦ ?_⟩
  · refine Fin.cases ?_ (fun k ↦ ?_) l
    · rw [muwmToAPMUB_zero, isComplexOrthonormalBasis_iff]; simp
    · rw [muwmToAPMUB_succ]; exact (hW k).conjTranspose.isComplexOrthonormalBasis
  · revert m; refine Fin.cases ?_ (fun k₁ ↦ ?_) l
    · intro m; refine Fin.cases (fun h00 ↦ False.elim (h00 rfl)) (fun k₂ _ i j ↦ ?_) m
      rw [← norm_mul_conjTranspose_apply, muwmToAPMUB_zero, muwmToAPMUB_succ,
        Matrix.one_mul, conjTranspose_conjTranspose]
      exact hentry_of (hW k₂) i j
    · intro m; refine Fin.cases (fun _ i j ↦ ?_) (fun k₂ hk₁₂ i j ↦ ?_) m
      · rw [← norm_mul_conjTranspose_apply, muwmToAPMUB_succ, muwmToAPMUB_zero,
          conjTranspose_one, Matrix.mul_one]
        exact hentry_of (hW k₁).conjTranspose i j
      · rw [← norm_mul_conjTranspose_apply, muwmToAPMUB_succ, muwmToAPMUB_succ,
          conjTranspose_conjTranspose]
        exact hentry_of (hpair k₁ k₂ (fun hEq ↦ hk₁₂ (congr_arg Fin.succ hEq))) i j

/-- Equivalence between `(r + 1)` complex APMUBs (`0 < β ≤ 2`) in positive dimension `d` and `r`
mutually unbiased complex weighing matrices of order `d` and weight `d / β ^ 2`. -/
theorem exists_isAPMUBFamily_iff_exists_isMUWMFamily {r : ℕ} {β : ℝ}
    (hn : 0 < Fintype.card n) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    (∃ M : Fin (r + 1) → Matrix n n ℂ, IsAPMUBFamily β M) ↔
      ∃ W : Fin r → Matrix n n ℂ, IsMUWMFamily ((Fintype.card n : ℝ) / β ^ 2) W :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨apmubToMUWM M, hM.isMUWMFamily_apmubToMUWM hn⟩,
    fun ⟨W, hW⟩ ↦ ⟨muwmToAPMUB W, hW.isAPMUBFamily_muwmToAPMUB hn hβ₀ hβ₂⟩⟩

/-- Exact two-valued `Δ = {0, β / √d}` equivalence (`0 < r`, `1 < β ≤ 2`) between `(r + 1)` complex
APMUBs attaining `crossInnerMagnitudes M = {0, β / √d}` and `r` MUWMs of weight `d / β ^ 2`. -/
theorem exists_isAPMUBFamily_delta_iff_exists_isMUWMFamily {r : ℕ} {β : ℝ}
    (hr : 0 < r) (hn : 0 < Fintype.card n) (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) :
    (∃ M : Fin (r + 1) → Matrix n n ℂ,
        IsAPMUBFamily β M ∧ crossInnerMagnitudes M = {0, β / Real.sqrt (Fintype.card n)}) ↔
      ∃ W : Fin r → Matrix n n ℂ, IsMUWMFamily ((Fintype.card n : ℝ) / β ^ 2) W := by
  have hβ₀ : 0 < β := by linarith
  have hcard : 1 < Fintype.card (Fin (r + 1)) := by rw [Fintype.card_fin]; omega
  refine ⟨fun ⟨M, hM, _⟩ ↦ ⟨apmubToMUWM M, hM.isMUWMFamily_apmubToMUWM hn⟩, fun ⟨W, hW⟩ ↦ ?_⟩
  have hM := hW.isAPMUBFamily_muwmToAPMUB hn hβ₀ hβ₂
  exact ⟨muwmToAPMUB W, hM, hM.crossInnerMagnitudes_eq hcard hn hβ₁⟩

/-- `aprmubToMURWM` maps an `(r + 1)`-element APRMUB family to an `r`-element MURWM family of
weight `d / β ^ 2`. -/
theorem IsAPRMUBFamily.isMURWMFamily_aprmubToMURWM {r : ℕ} {β : ℝ}
    {M : Fin (r + 1) → Matrix n n ℝ} (h : IsAPRMUBFamily β M) (hn : 0 < Fintype.card n) :
    IsMURWMFamily ((Fintype.card n : ℝ) / β ^ 2) (aprmubToMURWM M) := by
  rw [← isMUWMFamily_map_ofReal_iff]
  have hmap : (fun k ↦ (aprmubToMURWM M k).map Complex.ofReal) =
      apmubToMUWM (fun l ↦ (M l).map Complex.ofReal) := by
    funext k; rw [aprmubToMURWM_apply, apmubToMUWM_apply, conjTranspose_map_ofReal, map_ofReal_mul]
  rw [hmap]; exact h.toComplex.isMUWMFamily_apmubToMUWM hn

/-- `murwmToAPRMUB` maps an `r`-element MURWM family of weight `d / β ^ 2` (`0 < β ≤ 2`) to an
`(r + 1)`-element APRMUB family with parameter `β`. -/
theorem IsMURWMFamily.isAPRMUBFamily_murwmToAPRMUB {r : ℕ} {β : ℝ}
    {W : Fin r → Matrix n n ℝ} (h : IsMURWMFamily ((Fintype.card n : ℝ) / β ^ 2) W)
    (hn : 0 < Fintype.card n) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    IsAPRMUBFamily β (murwmToAPRMUB W) := by
  rw [← isAPMUBFamily_map_ofReal_iff]
  have hmap : (fun l ↦ (murwmToAPRMUB W l).map Complex.ofReal) =
      muwmToAPMUB (fun k ↦ (W k).map Complex.ofReal) := by
    funext l; refine Fin.cases ?_ (fun k ↦ ?_) l
    · rw [murwmToAPRMUB_zero, muwmToAPMUB_zero, map_ofReal_one]
    · rw [murwmToAPRMUB_succ, muwmToAPMUB_succ, conjTranspose_map_ofReal]
  rw [hmap]; exact h.toComplex.isAPMUBFamily_muwmToAPMUB hn hβ₀ hβ₂

/-- Equivalence between `(r + 1)` real APRMUBs (`0 < β ≤ 2`) in positive dimension `d` and `r`
mutually unbiased real weighing matrices of order `d` and weight `d / β ^ 2`. -/
theorem exists_isAPRMUBFamily_iff_exists_isMURWMFamily {r : ℕ} {β : ℝ}
    (hn : 0 < Fintype.card n) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    (∃ M : Fin (r + 1) → Matrix n n ℝ, IsAPRMUBFamily β M) ↔
      ∃ W : Fin r → Matrix n n ℝ, IsMURWMFamily ((Fintype.card n : ℝ) / β ^ 2) W :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨aprmubToMURWM M, hM.isMURWMFamily_aprmubToMURWM hn⟩,
    fun ⟨W, hW⟩ ↦ ⟨murwmToAPRMUB W, hW.isAPRMUBFamily_murwmToAPRMUB hn hβ₀ hβ₂⟩⟩

/-- Exact two-valued `Δ = {0, β / √d}` equivalence (`0 < r`, `1 < β ≤ 2`) between `(r + 1)` real
APRMUBs attaining `realCrossInnerMagnitudes M = {0, β / √d}` and `r` MURWMs of weight
`d / β ^ 2`. -/
theorem exists_isAPRMUBFamily_delta_iff_exists_isMURWMFamily {r : ℕ} {β : ℝ}
    (hr : 0 < r) (hn : 0 < Fintype.card n) (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) :
    (∃ M : Fin (r + 1) → Matrix n n ℝ,
        IsAPRMUBFamily β M ∧ realCrossInnerMagnitudes M = {0, β / Real.sqrt (Fintype.card n)}) ↔
      ∃ W : Fin r → Matrix n n ℝ, IsMURWMFamily ((Fintype.card n : ℝ) / β ^ 2) W := by
  have hβ₀ : 0 < β := by linarith
  have hcard : 1 < Fintype.card (Fin (r + 1)) := by rw [Fintype.card_fin]; omega
  refine ⟨fun ⟨M, hM, _⟩ ↦ ⟨aprmubToMURWM M, hM.isMURWMFamily_aprmubToMURWM hn⟩, fun ⟨W, hW⟩ ↦ ?_⟩
  have hM := hW.isAPRMUBFamily_murwmToAPRMUB hn hβ₀ hβ₂
  exact ⟨murwmToAPRMUB W, hM, hM.realCrossInnerMagnitudes_eq hcard hn hβ₁⟩

end MutuallyUnbiasedWeighingMatrices

end Papers.arxiv_2402_03964

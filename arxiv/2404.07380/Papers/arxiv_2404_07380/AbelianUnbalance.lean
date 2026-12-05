module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Jaber, Shachar Lovett, Anthony
   Ostuni, "Strong Bounds for Skew-Corner-Free Sets", arXiv:2404.07380,
   https://arxiv.org/abs/2404.07380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import PaperLib.Combinatorics.Additive.RegularBohr
public import Papers.arxiv_2404_07380.Defs

import PaperLib.Combinatorics.Additive.SpectralMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bohr-Set Non-Uniformity, Decoupling, and Unbalancing (Section 4.2.1–4.2.2)

This module formalizes the non-uniformity and unbalancing pipeline for regular Bohr sets in
finite additive abelian groups `G` (Section 4.2.1–4.2.2, `ostuni_2025.tex`, lines 779–992, of
`arXiv:2404.07380`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_07380.bohr_nonuniform` (`lem:nonuniform`): Hölder bridge from
  skew-corner deficiency on a Bohr slice to weighted $L^p(\mu_C)$ non-uniformity.
- `Papers.arxiv_2404_07380.expectLpNormWeighted_sum_diffConv_translateFun_le`
  (`lem:settoconvolve`): regular Bohr Fourier decoupling into a spectrally nonnegative measure
  `ν = (μ_{B'} ∘ μ_{B'}) ∗ (μ_{B''} ∘ μ_{B''})`.
- `Papers.arxiv_2404_07380.bohr_decoupling_centered` (`cor:usedecoupling`): instantiation on the
  centered column-difference sum.
- `Papers.arxiv_2404_07380.bohr_unbalancing_of_centered` (`thm:usingoddmoments`): upward
  $L^{p'}(\nu)$ unbalancing for `diagConvSum` using `exists_expectLpNormWeighted_add_one_ge`.
- `Papers.arxiv_2404_07380.bohr_unbalancing` (`lem:unbalancing_int`): combined decoupling,
  unbalancing, and averaging to `μ_{C'} ∗ μ_{C'' - x}` for some `x ∈ C' + C''`.

## Source correspondence

- Lemma `\label{lem:nonuniform}` (`ostuni_2025.tex:783-838`): `bohr_nonuniform` (uses
  `p = 2 * max 1 ⌈d⌉₊` to handle `d = 0` and fixes the minor typos `E_C[D'] ≥ 2^{-d}` and
  `2^{d/p} ≤ 3/2` at lines 833 and 837).
- Lemma `\label{lem:settoconvolve}` (`ostuni_2025.tex:868-907`):
  `expectLpNormWeighted_sum_diffConv_translateFun_le` (regularity of `B', B''` is not needed).
- Corollary `\label{cor:usedecoupling}` (`ostuni_2025.tex:911-931`): `bohr_decoupling_centered`.
- Lemma `\label{thm:usingoddmoments}` (`ostuni_2025.tex:935-973`):
  `bohr_unbalancing_of_centered` (fixes the missing `ε` factor in line 970).
- Lemma `\label{lem:unbalancing_int}` (`ostuni_2025.tex:850-860, 977-992`): `bohr_unbalancing`
  (regularity of `C', C''` is not needed for this step).
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Common Algebraic, Inner-Product, and Convolution Helpers -/

section Helpers

private lemma expect_nonneg_of {G : Type*} [Fintype G] {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ 𝔼 x : G, f x := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ hf x) (Nat.cast_nonneg _)

private lemma expect_sum_comm {G ι : Type*} [Fintype G] (s : Finset ι) (f : ι → G → ℝ) :
    𝔼 x : G, ∑ i ∈ s, f i x = ∑ i ∈ s, 𝔼 x : G, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div]; rw [Finset.sum_comm]

private lemma expectInner_sum_left {G ι : Type*} [Fintype G] (s : Finset ι) (f : ι → G → ℝ)
    (w : G → ℝ) :
    expectInner (fun x ↦ ∑ i ∈ s, f i x) w = ∑ i ∈ s, expectInner (f i) w := by
  simp only [expectInner_def, Finset.sum_mul]
  exact expect_sum_comm s (fun i x ↦ f i x * w x)

private lemma isProbDist_nonneg {G : Type*} [Fintype G] {ν : G → ℝ}
    (hν : IsProbDist ν) (x : G) : 0 ≤ ν x :=
  ((isProbDist_def ν).mp hν).1 x

private lemma isProbDist_expect {G : Type*} [Fintype G] {ν : G → ℝ}
    (hν : IsProbDist ν) : 𝔼 x : G, ν x = 1 :=
  ((isProbDist_def ν).mp hν).2

private lemma expectLpNormWeighted_nonneg {G : Type*} [Fintype G] {ν : G → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (p : ℕ) (f : G → ℝ) :
    0 ≤ expectLpNormWeighted ν p f := by
  rw [expectLpNormWeighted_def]
  exact Real.rpow_nonneg (expect_nonneg_of fun x ↦ mul_nonneg (hν x) (by positivity)) _

private lemma expectLpNormWeighted_pow {G : Type*} [Fintype G] {ν : G → ℝ}
    (hν : ∀ x, 0 ≤ ν x) {p : ℕ} (hp : 1 ≤ p) (f : G → ℝ) :
    expectLpNormWeighted ν p f ^ p = 𝔼 x : G, ν x * |f x| ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p :=
    expect_nonneg_of fun x ↦ mul_nonneg (hν x) (by positivity)
  rw [expectLpNormWeighted_def, ← Real.rpow_natCast _ p, ← Real.rpow_mul hnn,
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma diffConv_smul_left {G : Type*} [AddCommGroup G] [Fintype G] (c : ℝ)
    (f g : G → ℝ) (x : G) :
    diffConv (fun y ↦ c * f y) g x = c * diffConv f g x := by
  simp only [diffConv_apply, mul_assoc]
  exact (Finset.mul_expect Finset.univ (fun y ↦ f y * g (x + y)) c).symm

private lemma diffConv_smul_right {G : Type*} [AddCommGroup G] [Fintype G] (c : ℝ)
    (f g : G → ℝ) (x : G) :
    diffConv f (fun y ↦ c * g y) x = c * diffConv f g x := by
  simp only [diffConv_apply]
  have hmul : (fun y : G ↦ f y * (c * g (x + y))) = fun y ↦ c * (f y * g (x + y)) := by
    ext y; ring
  rw [hmul, ← Finset.mul_expect]

private lemma diffConv_sub_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (f₁ f₂ g₁ g₂ : G → ℝ) (x : G) :
    diffConv (fun y ↦ f₁ y - f₂ y) (fun y ↦ g₁ y - g₂ y) x =
      diffConv f₁ g₁ x - diffConv f₁ g₂ x - diffConv f₂ g₁ x + diffConv f₂ g₂ x := by
  simp only [diffConv_apply]
  have hmul : ∀ y : G, (f₁ y - f₂ y) * (g₁ (x + y) - g₂ (x + y)) =
      f₁ y * g₁ (x + y) - f₁ y * g₂ (x + y) - f₂ y * g₁ (x + y) + f₂ y * g₂ (x + y) :=
    fun y ↦ by ring
  simp_rw [hmul, Finset.expect_add_distrib, Finset.expect_sub_distrib]

private lemma indicatorFun_vadd_eq_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g y : G) :
    indicatorFun (g +ᵥ A) y = indicatorFun A (y - g) := by
  have hmem : y ∈ g +ᵥ A ↔ y - g ∈ A := by
    rw [Finset.mem_vadd_finset]
    exact ⟨fun ⟨z, hz, h⟩ ↦ by subst h; simpa [vadd_eq_add] using hz,
      fun hy ↦ ⟨y - g, hy, by rw [vadd_eq_add]; abel⟩⟩
  by_cases hy : y - g ∈ A
  · rw [indicatorFun_eq_one_of_mem (hmem.mpr hy), indicatorFun_eq_one_of_mem hy]
  · rw [indicatorFun_eq_zero_of_notMem (fun h ↦ hy (hmem.mp h)), indicatorFun_eq_zero_of_notMem hy]

private lemma expectLinfNorm_indicatorFun_le_one {G : Type*} [Fintype G] [Nonempty G]
    (A : Finset G) : expectLinfNorm (indicatorFun A) ≤ 1 := by
  rw [expectLinfNorm_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [abs_of_nonneg (indicatorFun_nonneg A x)]
  exact indicatorFun_le_one A x

private lemma expectLinfNorm_normalizedIndicator_le {G : Type*} [Fintype G] [Nonempty G]
    (A : Finset G) : expectLinfNorm (normalizedIndicator A) ≤ (Fintype.card G : ℝ) / (#A : ℝ) := by
  rw [expectLinfNorm_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [abs_of_nonneg (normalizedIndicator_nonneg A x)]
  exact normalizedIndicator_le_div x

private lemma expectInner_indicatorFun_normalizedIndicator_of_subset
    {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G} {R : BohrSpec G}
    (hsub : A ⊆ R.toFinset) :
    expectInner (indicatorFun A) (normalizedIndicator R.toFinset) =
      ((#A : ℝ) / Fintype.card G) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) := by
  rw [expectInner_def]
  have hterm : ∀ y : G, indicatorFun A y * normalizedIndicator R.toFinset y =
      indicatorFun A y * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) := fun y ↦ by
    by_cases hy : y ∈ A
    · rw [normalizedIndicator_eq_of_mem (hsub hy)]
    · rw [indicatorFun_eq_zero_of_notMem hy, zero_mul, zero_mul]
  simp_rw [hterm, ← Finset.expect_mul, expect_indicatorFun]

private lemma expectInner_normalizedIndicator_self {G : Type*} [AddCommGroup G] [Fintype G]
    (R : BohrSpec G) :
    expectInner (normalizedIndicator R.toFinset) (normalizedIndicator R.toFinset) =
      (Fintype.card G : ℝ) / (#R.toFinset : ℝ) := by
  rw [expectInner_def]
  have hterm : ∀ y : G, normalizedIndicator R.toFinset y * normalizedIndicator R.toFinset y =
      normalizedIndicator R.toFinset y * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) := fun y ↦ by
    by_cases hy : y ∈ R.toFinset
    · rw [normalizedIndicator_eq_of_mem hy]
    · rw [normalizedIndicator_eq_zero_of_notMem hy, zero_mul, zero_mul]
  simp_rw [hterm, ← Finset.expect_mul, expect_normalizedIndicator_eq_one R.toFinset_nonempty,
    one_mul]

private lemma sum_alpha_pos_and_alpha_pos {G : Type*} [AddCommGroup G] [Fintype G]
    (R : BohrSpec G) (C : Finset G) (hC_ne : C.Nonempty) (col : G → Finset G) (d : ℝ)
    (hsum : 2 ^ (-d) * (#R.toFinset : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ)) :
    0 < ∑ g ∈ C, (#(col g) : ℝ) / Fintype.card G ∧
      0 < ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) ^ 2 := by
  have : Nonempty G := ⟨hC_ne.choose⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr hC_ne.card_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-d) := Real.rpow_pos_of_pos zero_lt_two _
  have hsum_alpha_pos : 0 < ∑ g ∈ C, (#(col g) : ℝ) / Fintype.card G := by
    rw [← Finset.sum_div]
    exact div_pos (lt_of_lt_of_le (by positivity) hsum) hG_pos
  have hCS := sq_sum_le_card_mul_sum_sq (s := C) (f := fun g ↦ (#(col g) : ℝ) / Fintype.card G)
  exact ⟨hsum_alpha_pos,
    pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hsum_alpha_pos) hCS) hC_pos.le⟩

private lemma alpha_inv_sum_le {G : Type*} [AddCommGroup G] [Fintype G]
    (R : BohrSpec G) (C : Finset G) (hC_ne : C.Nonempty) (col : G → Finset G) (d : ℝ)
    (hsum : 2 ^ (-d) * (#R.toFinset : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ)) :
    (∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
        ∑ g ∈ C, (#(col g) : ℝ) / Fintype.card G ≤
      (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) := by
  have : Nonempty G := ⟨hC_ne.choose⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr hC_ne.card_pos
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := Real.rpow_pos_of_pos zero_lt_two _
  obtain ⟨hS_pos, hα_pos⟩ := sum_alpha_pos_and_alpha_pos R C hC_ne col d hsum
  set S : ℝ := ∑ g ∈ C, (#(col g) : ℝ) / Fintype.card G
  set α : ℝ := ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) ^ 2
  have hCS : S ^ 2 ≤ (#C : ℝ) * α :=
    sq_sum_le_card_mul_sum_sq (s := C) (f := fun g ↦ (#(col g) : ℝ) / Fintype.card G)
  have h1 : α⁻¹ * S ≤ (#C : ℝ) / S := by
    rw [le_div_iff₀ hS_pos, show α⁻¹ * S * S = α⁻¹ * S ^ 2 by ring, inv_mul_le_iff₀ hα_pos]
    simpa [mul_comm] using hCS
  have hS_ge : (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) * (#C : ℝ) / Fintype.card G ≤ S := by
    dsimp [S]; rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hsum hG_pos.le
  have h2_eq : (#C : ℝ) / ((2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) * (#C : ℝ) / Fintype.card G) =
      (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) := by
    rw [Real.rpow_neg zero_le_two]
    field_simp [h2d_pos.ne', hR_pos.ne', hC_pos.ne', hG_pos.ne']
  exact h1.trans ((div_le_div_of_nonneg_left hC_pos.le (by positivity) hS_ge).trans_eq h2_eq)

private lemma abs_alpha_sum_le {G : Type*} [AddCommGroup G] [Fintype G]
    (R : BohrSpec G) (C : Finset G) (hC_ne : C.Nonempty) (col : G → Finset G) (d : ℝ)
    (hsum : 2 ^ (-d) * (#R.toFinset : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ))
    {B : ℝ} (hB : 0 ≤ B) (φ : G → ℝ) (hφ : ∀ g ∈ C, |φ g| ≤ B) :
    |(∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
        ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) * φ g| ≤
      (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) * B := by
  have hα_pos := (sum_alpha_pos_and_alpha_pos R C hC_ne col d hsum).2
  set α : ℝ := ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) ^ 2
  have h1 : |α⁻¹ * ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) * φ g| ≤
      (α⁻¹ * ∑ g ∈ C, (#(col g) : ℝ) / Fintype.card G) * B := by
    calc |α⁻¹ * ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) * φ g|
        = α⁻¹ * |∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) * φ g| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      _ ≤ α⁻¹ * ∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) * B := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα_pos.le)
            refine (Finset.abs_sum_le_sum_abs _ C).trans (Finset.sum_le_sum fun g hg ↦ ?_)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hφ g hg) (by positivity)
      _ = (α⁻¹ * ∑ g ∈ C, (#(col g) : ℝ) / Fintype.card G) * B := by
            rw [← Finset.sum_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_right (alpha_inv_sum_le R C hC_ne col d hsum) hB)

private lemma abs_alpha_sq_sum_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : 0 < ∑ i ∈ s, w i ^ 2)
    {B : ℝ} (φ : ι → ℝ) (hφ : ∀ i ∈ s, |φ i| ≤ B) :
    |(∑ i ∈ s, w i ^ 2)⁻¹ * ∑ i ∈ s, w i ^ 2 * φ i| ≤ B := by
  calc |(∑ i ∈ s, w i ^ 2)⁻¹ * ∑ i ∈ s, w i ^ 2 * φ i|
      = (∑ i ∈ s, w i ^ 2)⁻¹ * |∑ i ∈ s, w i ^ 2 * φ i| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hw.le)]
    _ ≤ (∑ i ∈ s, w i ^ 2)⁻¹ * ∑ i ∈ s, w i ^ 2 * B := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hw.le)
          refine (Finset.abs_sum_le_sum_abs _ s).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hφ i hi) (sq_nonneg _)
    _ = B := by rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]

private lemma expectInner_diffConv_right_translate_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (u v w : G → ℝ) (g : G) :
    expectInner (diffConv u (fun z ↦ v (z - g))) w =
      expectInner (expectConv u (fun t ↦ w (t + g))) v := by
  simp only [expectInner_def, diffConv_apply, expectConv_apply, Finset.expect_mul]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (y - g)) _ _ fun x ↦ ?_
  dsimp only [Equiv.coe_addRight]
  rw [show x + (y - g) - y + g = x by abel, show x + y - g = x + (y - g) by abel]
  ring

private lemma expectInner_diffConv_left_translate_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (v u w : G → ℝ) (g : G) :
    expectInner (diffConv v (fun z ↦ u (z - g))) w =
      expectInner (expectConv u (fun t ↦ w (g - t))) v := by
  simp only [expectInner_def, diffConv_apply, expectConv_apply, Finset.expect_mul]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (y - g)) _ _ fun x ↦ ?_
  dsimp only [Equiv.coe_addRight]
  rw [show g - (y - (x + (y - g))) = x by abel, show x + y - g = x + (y - g) by abel]
  ring

private noncomputable def diracDist {G : Type*} [Fintype G] [DecidableEq G] (z₀ x : G) : ℝ :=
  if x = z₀ then (Fintype.card G : ℝ) else 0

private lemma isProbDist_diracDist {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (z₀ : G) : IsProbDist (diracDist z₀) := by
  rw [isProbDist_def]
  refine ⟨fun x ↦ by dsimp [diracDist]; split_ifs <;> positivity, ?_⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp only [diracDist, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma expectConv_diracDist {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (z₀ x : G) : expectConv f (diracDist z₀) x = f (x - z₀) := by
  have : Nonempty G := ⟨x⟩
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ y : G, f y * diracDist z₀ (x - y) = f (x - z₀) * (Fintype.card G : ℝ) := by
    refine (Finset.sum_eq_single (x - z₀) ?_ fun h ↦ absurd (Finset.mem_univ _) h).trans ?_
    · intro y _ hy
      simp [diracDist, show x - y ≠ z₀ from fun h ↦ hy (by rw [← h]; abel)]
    · simp [diracDist]
  rw [hsum, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma abs_diffConv_sub_zero_le {G : Type*} [AddCommGroup G] [Fintype G]
    {R : BohrSpec G} (hR : R.IsRegular) {σ : ℝ} (hσ0 : 0 ≤ σ)
    {x : G} (hx : x ∈ (R.dilate σ).toFinset) (u : G → ℝ) :
    |diffConv u (normalizedIndicator R.toFinset) x -
        diffConv u (normalizedIndicator R.toFinset) 0| ≤
      200 * expectLinfNorm u * σ * (R.rank : ℝ) ∧
    |diffConv (normalizedIndicator R.toFinset) u x -
        diffConv (normalizedIndicator R.toFinset) u 0| ≤
      200 * expectLinfNorm u * σ * (R.rank : ℝ) := by
  classical
  have : Nonempty G := ⟨x⟩
  have hnx : -x ∈ (R.dilate σ).toFinset := (BohrSpec.neg_mem_toFinset_iff).mpr hx
  have hsupp_of : ∀ z₀ ∈ (R.dilate σ).toFinset,
      ∀ y, diracDist z₀ y ≠ 0 → y ∈ (R.dilate σ).toFinset := fun z₀ hz₀ y hy ↦ by
    have : y = z₀ := by by_contra hne; exact hy (by simp [diracDist, hne])
    exact this ▸ hz₀
  have hid1 : diffConv u (normalizedIndicator R.toFinset) x =
      expectInner (expectConv u (diracDist x)) (normalizedIndicator R.toFinset) := by
    simp only [diffConv_apply, expectInner_def, expectConv_diracDist]
    refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
    dsimp only [Equiv.coe_addLeft]
    rw [add_sub_cancel_left, mul_comm, add_comm x y]
  have hid2 : diffConv (normalizedIndicator R.toFinset) u x =
      expectInner (expectConv u (diracDist (-x))) (normalizedIndicator R.toFinset) := by
    simp only [diffConv_apply, expectInner_def, expectConv_diracDist]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    rw [sub_neg_eq_add, add_comm y x, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hid1, show diffConv u (normalizedIndicator R.toFinset) 0 =
        expectInner u (normalizedIndicator R.toFinset) by simp [diffConv_apply, expectInner_def]]
    exact BohrSpec.abs_expectInner_expectConv_sub_le hR hσ0 (isProbDist_diracDist x)
      (hsupp_of x hx) u
  · rw [hid2, show diffConv (normalizedIndicator R.toFinset) u 0 =
        expectInner u (normalizedIndicator R.toFinset) by
        rw [diffConv_apply, ← expectInner_def, expectInner_comm]; simp]
    exact BohrSpec.abs_expectInner_expectConv_sub_le hR hσ0 (isProbDist_diracDist (-x))
      (hsupp_of (-x) hnx) u

private lemma isProbDist_and_supp_expectConv_diffConv {G : Type*} [AddCommGroup G] [Fintype G]
    (R B' B'' : BohrSpec G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB' : B'.toFinset ⊆ (R.dilate ρ).toFinset) (hB'' : B''.toFinset ⊆ (R.dilate ρ).toFinset) :
    let ν := expectConv
      (diffConv (normalizedIndicator B'.toFinset) (normalizedIndicator B'.toFinset))
      (diffConv (normalizedIndicator B''.toFinset) (normalizedIndicator B''.toFinset))
    IsProbDist ν ∧ ∀ y, ν y ≠ 0 → y ∈ (R.dilate (4 * ρ)).toFinset := by
  classical
  intro ν
  have hprob : IsProbDist ν := isProbDist_expectConv
    (isProbDist_diffConv (isProbDist_normalizedIndicator B'.toFinset_nonempty)
      (isProbDist_normalizedIndicator B'.toFinset_nonempty))
    (isProbDist_diffConv (isProbDist_normalizedIndicator B''.toFinset_nonempty)
      (isProbDist_normalizedIndicator B''.toFinset_nonempty))
  have hsupp_diff : ∀ {A : BohrSpec G}, A.toFinset ⊆ (R.dilate ρ).toFinset → ∀ u : G,
      diffConv (normalizedIndicator A.toFinset) (normalizedIndicator A.toFinset) u ≠ 0 →
        u ∈ (R.dilate (2 * ρ)).toFinset := by
    intro A hA u hu
    rw [diffConv_apply, Fintype.expect_eq_sum_div_card] at hu
    have hne : ∑ y : G,
        normalizedIndicator A.toFinset y * normalizedIndicator A.toFinset (u + y) ≠ 0 :=
      fun h ↦ hu (by rw [h, zero_div])
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hy1 : y ∈ (R.dilate ρ).toFinset := hA (by
      by_contra h; exact hy (by rw [normalizedIndicator_eq_zero_of_notMem h, zero_mul]))
    have hy2 : u + y ∈ (R.dilate ρ).toFinset := hA (by
      by_contra h; exact hy (by rw [normalizedIndicator_eq_zero_of_notMem h, mul_zero]))
    have hadd := R.add_dilate_toFinset_subset hρ hρ
      (Finset.add_mem_add hy2 ((BohrSpec.neg_mem_toFinset_iff).mpr hy1))
    simpa [two_mul, add_assoc] using hadd
  refine ⟨hprob, fun y hy ↦ ?_⟩
  dsimp [ν] at hy
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card] at hy
  have hne : ∑ u : G,
      diffConv (normalizedIndicator B'.toFinset) (normalizedIndicator B'.toFinset) u *
        diffConv (normalizedIndicator B''.toFinset) (normalizedIndicator B''.toFinset)
          (y - u) ≠ 0 := fun h ↦ hy (by rw [h, zero_div])
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu1 := hsupp_diff hB' u (fun h ↦ hu (by rw [h, zero_mul]))
  have hu2 := hsupp_diff hB'' (y - u) (fun h ↦ hu (by rw [h, mul_zero]))
  have hadd := R.add_dilate_toFinset_subset (by linarith) (by linarith)
    (Finset.add_mem_add hu1 hu2)
  simpa [show 2 * ρ + 2 * ρ = 4 * ρ by ring, add_sub_cancel] using hadd

private lemma isSpectrallyNonneg_smul_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    {c : ℝ} (hc : 0 ≤ c) {f : G → ℝ} (hf : IsSpectrallyNonneg f) :
    IsSpectrallyNonneg (fun x ↦ c * f x) := by
  rw [isSpectrallyNonneg_def]
  intro γ
  obtain ⟨r, hr, hγ⟩ := (isSpectrallyNonneg_def f).mp hf γ
  refine ⟨c * r, mul_nonneg hc hr, ?_⟩
  have hfn : (fun x : G ↦ ((c * f x : ℝ) : ℂ)) = (c : ℂ) • fun x ↦ (f x : ℂ) := by
    ext x; simp
  rw [hfn, fourierTransform_smul, Pi.smul_apply, smul_eq_mul, hγ, Complex.ofReal_mul]

end Helpers

/-! ### Non-Uniformity (`lem:nonuniform`) -/

section Nonuniformity

/-- **Bohr non-uniformity dichotomy** (`lem:nonuniform`, `ostuni_2025.tex:783-838`):
for `ε > 0`, a regular Bohr set `R` of rank `r`, `C = R_σ` with `0 < σ ≤ ε / (4800 * r * 2^d)`,
and a column family `col g ⊆ R` (`g ∈ C`) with `∑_{g ∈ C} |col g| ≥ 2^{-d} |R| |C|`, either
`skewConvSum col C` and the column-size weight `D` have normalized inner product within
`ε · μ(R)⁻¹` of `μ(R)⁻¹`, or the centered difference-convolution sum has weighted `L^p(μ_C)` norm
at least `(ε / 2) · μ(R)⁻¹` for some even `2 ≤ p ≤ 2 * max 1 ⌈d⌉₊`. -/
theorem bohr_nonuniform
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ε : ℝ} (hε : 0 < ε)
    {R : BohrSpec G} (hR : R.IsRegular)
    {σ : ℝ} (hσ0 : 0 < σ) {d : ℝ} (hd : 0 ≤ d)
    (hσ_le : σ ≤ ε / (4800 * (R.rank : ℝ) * (2 : ℝ) ^ d))
    (col : G → Finset G)
    (hsub : ∀ g ∈ (R.dilate σ).toFinset, col g ⊆ R.toFinset)
    (hsum : 2 ^ (-d) * (#R.toFinset : ℝ) * (#(R.dilate σ).toFinset : ℝ) ≤
      ∑ g ∈ (R.dilate σ).toFinset, (#(col g) : ℝ)) :
    |expectInner (normalizedDensity (skewConvSum col (R.dilate σ).toFinset))
        (normalizedDensity fun x ↦ if x ∈ (R.dilate σ).toFinset then (#(col x) : ℝ) else 0) -
      (Fintype.card G : ℝ) / (#R.toFinset : ℝ)| ≤
        ε * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ∨
    ∃ p : ℕ, Even p ∧ 2 ≤ p ∧ p ≤ 2 * max 1 ⌈d⌉₊ ∧
      (ε / 2) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
        expectLpNormWeighted (normalizedIndicator (R.dilate σ).toFinset) p
          (fun x ↦
            (∑ g ∈ (R.dilate σ).toFinset, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
              ∑ g ∈ (R.dilate σ).toFinset,
                diffConv
                  (fun y ↦ indicatorFun (col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                  (fun y ↦ indicatorFun (g +ᵥ col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset (y - g))
                  x) := by
  let C : Finset G := (R.dilate σ).toFinset
  let D : G → ℝ := fun x ↦ if x ∈ C then (#(col x) : ℝ) else 0
  let μR : G → ℝ := normalizedIndicator R.toFinset
  let α_g : G → ℝ := fun g ↦ (#(col g) : ℝ) / Fintype.card G
  let α : ℝ := ∑ g ∈ C, α_g g ^ 2
  let M : ℝ := (Fintype.card G : ℝ) / (#R.toFinset : ℝ)
  let f₀ : G → ℝ := fun x ↦ α⁻¹ * ∑ g ∈ C,
    diffConv (fun y ↦ indicatorFun (col g) y - α_g g * μR y)
      (fun y ↦ indicatorFun (g +ᵥ col g) y - α_g g * μR (y - g)) x
  have hC_ne : C.Nonempty := (R.dilate σ).toFinset_nonempty
  have : Nonempty G := ⟨hC_ne.choose⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr hC_ne.card_pos
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨hsum_α_pos, hα_pos⟩ := sum_alpha_pos_and_alpha_pos R C hC_ne col d hsum
  have hD_nn : ∀ x, 0 ≤ D x := fun x ↦ by dsimp [D]; split_ifs <;> positivity
  have hED : 𝔼 x : G, D x = ∑ g ∈ C, α_g g := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsumD : ∑ x : G, D x = ∑ x ∈ C, (#(col x) : ℝ) := by
      dsimp [D]; rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsumD, Finset.sum_div]
  have hw_prob : IsProbDist (normalizedDensity D) :=
    isProbDist_normalizedDensity hD_nn (by rw [hED]; exact hsum_α_pos.ne')
  have hw_supp : ∀ x, normalizedDensity D x ≠ 0 → x ∈ C := fun x hx ↦ by
    by_contra hxC
    exact hx (by
      rw [normalizedDensity_apply]; dsimp [D]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxC, zero_div])
  by_cases hcase :
      |expectInner (normalizedDensity (skewConvSum col C)) (normalizedDensity D) - M| ≤ ε * M
  · exact Or.inl hcase
  push Not at hcase
  right
  have hdecomp :
      expectInner (normalizedDensity (skewConvSum col C)) (normalizedDensity D) - M -
          expectInner f₀ (normalizedDensity D) =
        α⁻¹ * ∑ g ∈ C, α_g g *
            (expectInner (diffConv (indicatorFun (col g)) (fun z ↦ μR (z - g)))
                (normalizedDensity D) - α_g g * M) +
          α⁻¹ * ∑ g ∈ C, α_g g *
            (expectInner (diffConv μR (fun z ↦ indicatorFun (col g) (z - g)))
                (normalizedDensity D) - α_g g * M) -
          α⁻¹ * ∑ g ∈ C, α_g g ^ 2 *
            (expectInner (diffConv μR (fun z ↦ μR (z - g))) (normalizedDensity D) - M) := by
    have hf_sub : ∀ g ∈ C,
        expectInner (diffConv (indicatorFun (col g)) (indicatorFun (g +ᵥ col g)))
            (normalizedDensity D) -
          expectInner
            (diffConv (fun y ↦ indicatorFun (col g) y - α_g g * μR y)
              (fun y ↦ indicatorFun (g +ᵥ col g) y - α_g g * μR (y - g)))
            (normalizedDensity D) =
          α_g g * expectInner (diffConv (indicatorFun (col g)) (fun z ↦ μR (z - g)))
              (normalizedDensity D) +
            α_g g * expectInner (diffConv μR (fun z ↦ indicatorFun (col g) (z - g)))
              (normalizedDensity D) -
            α_g g ^ 2 * expectInner (diffConv μR (fun z ↦ μR (z - g))) (normalizedDensity D) := by
      intro g _
      have heq_fn :
          diffConv (fun y ↦ indicatorFun (col g) y - α_g g * μR y)
              (fun y ↦ indicatorFun (g +ᵥ col g) y - α_g g * μR (y - g)) =
            fun x ↦
              diffConv (indicatorFun (col g)) (indicatorFun (g +ᵥ col g)) x -
                α_g g * diffConv (indicatorFun (col g)) (fun z ↦ μR (z - g)) x -
                α_g g * diffConv μR (fun z ↦ indicatorFun (col g) (z - g)) x +
                α_g g ^ 2 * diffConv μR (fun z ↦ μR (z - g)) x := by
        ext x
        rw [diffConv_sub_sub, diffConv_smul_right, diffConv_smul_left, diffConv_smul_left,
          diffConv_smul_right, show indicatorFun (g +ᵥ col g) = fun z ↦ indicatorFun (col g) (z - g)
            from funext (indicatorFun_vadd_eq_translate (col g) g)]
        ring
      rw [heq_fn, expectInner_def, expectInner_def]
      simp only [sub_mul, add_mul, Finset.expect_sub_distrib, Finset.expect_add_distrib,
        mul_assoc, ← Finset.mul_expect]
      simp only [← expectInner_def]
      ring
    have hlhs :
        expectInner (normalizedDensity (skewConvSum col C)) (normalizedDensity D) -
            expectInner f₀ (normalizedDensity D) =
          α⁻¹ * ∑ g ∈ C,
            (expectInner (diffConv (indicatorFun (col g)) (indicatorFun (g +ᵥ col g)))
                (normalizedDensity D) -
              expectInner
                (diffConv (fun y ↦ indicatorFun (col g) y - α_g g * μR y)
                  (fun y ↦ indicatorFun (g +ᵥ col g) y - α_g g * μR (y - g)))
                (normalizedDensity D)) := by
      have hskew_norm :
          normalizedDensity (skewConvSum col C) = fun x ↦ α⁻¹ * skewConvSum col C x := by
        ext x; rw [normalizedDensity_apply, expect_skewConvSum, div_eq_inv_mul]
      rw [hskew_norm, expectInner_smul_left, expectInner_smul_left, ← mul_sub, skewConvSum_def]
      rw [expectInner_sum_left, expectInner_sum_left, ← Finset.sum_sub_distrib]
    have hconst : α⁻¹ * ∑ g ∈ C, α_g g ^ 2 * M = M := by
      rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
    rw [sub_right_comm, hlhs, Finset.sum_congr rfl hf_sub]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    have hM1 : α⁻¹ * ∑ g ∈ C, α_g g * (α_g g * M) = M := by simpa [sq, mul_assoc] using hconst
    linarith [hconst, hM1]
  have hν_right : ∀ g ∈ C, IsProbDist (fun t ↦ normalizedDensity D (t + g)) ∧
      ∀ t, normalizedDensity D (t + g) ≠ 0 → t ∈ (R.dilate (2 * σ)).toFinset := fun g hg ↦
    ⟨(isProbDist_def _).mpr ⟨fun t ↦ isProbDist_nonneg hw_prob (t + g), by
        rw [← isProbDist_expect hw_prob]
        exact Fintype.expect_equiv (Equiv.addRight g) _ _ fun _ ↦ rfl⟩,
      fun t ht ↦ by
        simpa [two_mul] using R.add_dilate_toFinset_subset hσ0.le hσ0.le
          (Finset.add_mem_add (hw_supp (t + g) ht) ((BohrSpec.neg_mem_toFinset_iff).mpr hg))⟩
  have hν_left : ∀ g ∈ C, IsProbDist (fun t ↦ normalizedDensity D (g - t)) ∧
      ∀ t, normalizedDensity D (g - t) ≠ 0 → t ∈ (R.dilate (2 * σ)).toFinset := fun g hg ↦
    ⟨(isProbDist_def _).mpr ⟨fun t ↦ isProbDist_nonneg hw_prob (g - t), by
        rw [← isProbDist_expect hw_prob]
        exact Fintype.expect_equiv (Equiv.subLeft g) _ _ fun _ ↦ rfl⟩,
      fun t ht ↦ by
        simpa [two_mul, sub_eq_add_neg] using R.add_dilate_toFinset_subset hσ0.le hσ0.le
          (Finset.add_mem_add hg ((BohrSpec.neg_mem_toFinset_iff).mpr (hw_supp (g - t) ht)))⟩
  have h2σ_nn : 0 ≤ 2 * σ := by linarith
  have hrank_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
  have h2d_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := Real.one_le_rpow (by norm_num) hd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := lt_of_lt_of_le zero_lt_one h2d_ge
  have h400_le : 400 * σ * (R.rank : ℝ) * (2 : ℝ) ^ d ≤ ε / 12 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4800 * R.rank * (2 : ℝ) ^ d)).mp hσ_le
    linarith
  have h400_M : (2 : ℝ) ^ d * M * (400 * σ * (R.rank : ℝ)) ≤ (ε / 12) * M := by
    calc (2 : ℝ) ^ d * M * (400 * σ * (R.rank : ℝ))
        = (400 * σ * (R.rank : ℝ) * (2 : ℝ) ^ d) * M := by ring
      _ ≤ (ε / 12) * M := mul_le_mul_of_nonneg_right h400_le hM_nn
  have hterm2 := (abs_alpha_sum_le R C hC_ne col d hsum (B := 400 * σ * (R.rank : ℝ))
    (by positivity)
    (fun g ↦ expectInner (diffConv (indicatorFun (col g)) (fun z ↦ μR (z - g)))
      (normalizedDensity D) - α_g g * M)
    fun g hg ↦ by
      dsimp only [μR]
      rw [expectInner_diffConv_right_translate_eq,
        ← expectInner_indicatorFun_normalizedIndicator_of_subset (hsub g hg)]
      obtain ⟨hνp, hνs⟩ := hν_right g hg
      have hconv := BohrSpec.abs_expectInner_expectConv_sub_le hR h2σ_nn hνp hνs
        (indicatorFun (col g))
      nlinarith [expectLinfNorm_indicatorFun_le_one (col g),
        show (0 : ℝ) ≤ 2 * σ * R.rank by positivity]).trans h400_M
  have hterm3 := (abs_alpha_sum_le R C hC_ne col d hsum (B := 400 * σ * (R.rank : ℝ))
    (by positivity)
    (fun g ↦ expectInner (diffConv μR (fun z ↦ indicatorFun (col g) (z - g)))
      (normalizedDensity D) - α_g g * M)
    fun g hg ↦ by
      dsimp only [μR]
      rw [expectInner_diffConv_left_translate_eq,
        ← expectInner_indicatorFun_normalizedIndicator_of_subset (hsub g hg)]
      obtain ⟨hνp, hνs⟩ := hν_left g hg
      have hconv := BohrSpec.abs_expectInner_expectConv_sub_le hR h2σ_nn hνp hνs
        (indicatorFun (col g))
      nlinarith [expectLinfNorm_indicatorFun_le_one (col g),
        show (0 : ℝ) ≤ 2 * σ * R.rank by positivity]).trans h400_M
  have hterm4 :
      |α⁻¹ * ∑ g ∈ C, α_g g ^ 2 *
          (expectInner (diffConv μR (fun z ↦ μR (z - g))) (normalizedDensity D) - M)| ≤
        (ε / 12) * M := by
    refine (abs_alpha_sq_sum_le C hα_pos (B := 400 * M * σ * (R.rank : ℝ)) _
      fun g hg ↦ ?_).trans (by
        have : 400 * σ * (R.rank : ℝ) ≤ ε / 12 := by nlinarith [h400_le, h2d_ge]
        nlinarith [hM_nn])
    dsimp only [μR, M]
    rw [expectInner_diffConv_right_translate_eq, ← expectInner_normalizedIndicator_self R]
    obtain ⟨hνp, hνs⟩ := hν_right g hg
    have hconv := BohrSpec.abs_expectInner_expectConv_sub_le hR h2σ_nn hνp hνs
      (normalizedIndicator R.toFinset)
    nlinarith [expectLinfNorm_normalizedIndicator_le R.toFinset,
      expectInner_normalizedIndicator_self R, show (0 : ℝ) ≤ 2 * σ * R.rank by positivity]
  have herr_total :
      |expectInner (normalizedDensity (skewConvSum col C)) (normalizedDensity D) - M -
          expectInner f₀ (normalizedDensity D)| ≤ (ε / 4) * M := by
    have htri :
        |expectInner (normalizedDensity (skewConvSum col C)) (normalizedDensity D) - M -
            expectInner f₀ (normalizedDensity D)| ≤
          |α⁻¹ * ∑ g ∈ C, α_g g *
              (expectInner (diffConv (indicatorFun (col g)) fun z ↦ μR (z - g))
                (normalizedDensity D) - α_g g * M)| +
            |α⁻¹ * ∑ g ∈ C, α_g g *
              (expectInner (diffConv μR fun z ↦ indicatorFun (col g) (z - g))
                (normalizedDensity D) - α_g g * M)| +
            |α⁻¹ * ∑ g ∈ C, α_g g ^ 2 *
              (expectInner (diffConv μR fun z ↦ μR (z - g)) (normalizedDensity D) - M)| := by
      rw [hdecomp]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [α, α_g] at htri hterm4
    linarith [htri, hterm2, hterm3, hterm4]
  have hf₀_inner : (3 / 4 : ℝ) * ε * M ≤ |expectInner f₀ (normalizedDensity D)| := by
    have h1 := abs_sub_abs_le_abs_sub
      (expectInner (normalizedDensity (skewConvSum col C)) (normalizedDensity D) - M)
      (expectInner f₀ (normalizedDensity D))
    linarith [h1, herr_total, hcase]
  let D' : G → ℝ := fun x ↦ D x / (#R.toFinset : ℝ)
  have hD'0 : ∀ x, 0 ≤ D' x := fun x ↦ div_nonneg (hD_nn x) hR_pos.le
  have hD'1 : ∀ x, D' x ≤ 1 := fun x ↦ by
    dsimp [D', D]; split_ifs with hx
    · rw [div_le_one hR_pos]; exact_mod_cast Finset.card_le_card (hsub x hx)
    · simp
  have hμD'_eq : normalizedDensity D' = normalizedDensity D := by
    ext x
    rw [normalizedDensity_apply, normalizedDensity_apply, ← Finset.expect_div,
      div_div_div_cancel_right₀ hR_pos.ne']
  let μC : G → ℝ := normalizedIndicator C
  let E_CD : ℝ := expectInner μC D'
  have hECD_ge : (2 : ℝ) ^ (-d) ≤ E_CD := by
    dsimp [E_CD]; rw [expectInner_normalizedIndicator_eq]
    have hsumD' : ∑ x ∈ C, D' x = (∑ x ∈ C, (#(col x) : ℝ)) / (#R.toFinset : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx ↦ by simp [D', D, hx]
    rw [hsumD', div_div, le_div_iff₀ (mul_pos hR_pos hC_pos)]
    linarith [hsum]
  have hECD_pos : 0 < E_CD := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hECD_ge
  have hED'_eq : 𝔼 x : G, D' x = ((#C : ℝ) / Fintype.card G) * E_CD := by
    have hsumD' : ∑ x : G, D' x = ∑ x ∈ C, D' x := by
      rw [← Finset.sum_subset (Finset.subset_univ C)]; intro x _ hx; simp [D', D, hx]
    have hinner_eq : E_CD = (∑ x ∈ C, D' x) / (#C : ℝ) := expectInner_normalizedIndicator_eq C D'
    rw [Fintype.expect_eq_sum_div_card, hsumD', hinner_eq]
    field_simp [hC_pos.ne', hG_pos.ne']
  have hinner_weighted :
      expectInner f₀ (normalizedDensity D) = E_CD⁻¹ * expectInnerWeighted μC f₀ D' := by
    rw [← hμD'_eq, expectInner_def, expectInnerWeighted_def, Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [normalizedDensity_apply, hED'_eq]
    by_cases hx : x ∈ C
    · dsimp only [μC]; rw [normalizedIndicator_eq_of_mem hx]
      field_simp [hG_pos.ne', hC_pos.ne', hECD_pos.ne']
    · have hDx : D' x = 0 := by simp [D', D, hx]
      simp [hDx]
  let m : ℕ := max 1 ⌈d⌉₊
  let p : ℕ := 2 * m
  have hm_ge : 1 ≤ m := le_max_left 1 _
  have hp_ge1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_ge1
  refine ⟨p, even_two_mul m, by omega, le_rfl, ?_⟩
  have hholder := abs_expectInnerWeighted_le_expectLpNormWeighted
    (normalizedIndicator_nonneg C) hD'0 hD'1 hp_ge1 (f := f₀)
  have hnorm_nn := expectLpNormWeighted_nonneg (normalizedIndicator_nonneg C) p f₀
  have hpow_le : E_CD ^ (1 - (p : ℝ)⁻¹) / E_CD ≤ (2 : ℝ) ^ (d / (p : ℝ)) := by
    have hsub_eq : E_CD ^ (1 - (p : ℝ)⁻¹) / E_CD = (E_CD⁻¹) ^ ((p : ℝ)⁻¹) := by
      calc E_CD ^ (1 - (p : ℝ)⁻¹) / E_CD
          = E_CD ^ (1 - (p : ℝ)⁻¹) / E_CD ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = E_CD ^ ((1 - (p : ℝ)⁻¹) - 1) := (Real.rpow_sub hECD_pos _ _).symm
        _ = E_CD ^ (-(p : ℝ)⁻¹) := by ring_nf
        _ = (E_CD ^ ((p : ℝ)⁻¹))⁻¹ := Real.rpow_neg hECD_pos.le _
        _ = (E_CD⁻¹) ^ ((p : ℝ)⁻¹) := (Real.inv_rpow hECD_pos.le _).symm
    have hinv_le : E_CD⁻¹ ≤ (2 : ℝ) ^ d := by
      have h1 := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two (-d)) hECD_ge
      rwa [Real.rpow_neg zero_le_two, inv_inv] at h1
    rw [hsub_eq]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hECD_pos.le) hinv_le
      (inv_nonneg.mpr hp_pos.le)).trans_eq (by rw [← Real.rpow_mul zero_le_two, div_eq_mul_inv])
  have hd_div_le : d / (p : ℝ) ≤ 1 / 2 := by
    have hd_m : d ≤ (m : ℝ) := (Nat.le_ceil d).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rw [show (p : ℝ) = 2 * (m : ℝ) by push_cast [p]; rfl,
      div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have h2dp_le : (2 : ℝ) ^ (d / (p : ℝ)) ≤ 3 / 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd_div_le
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; norm_num
    exact h1.trans h2.le
  have hupper :
      |expectInner f₀ (normalizedDensity D)| ≤ expectLpNormWeighted μC p f₀ * (3 / 2) := by
    have hE_eq : (𝔼 x : G, μC x * D' x) = E_CD := by dsimp [E_CD]; rw [expectInner_def]
    rw [hinner_weighted, abs_mul, abs_of_nonneg (inv_nonneg.mpr hECD_pos.le)]
    calc E_CD⁻¹ * |expectInnerWeighted μC f₀ D'|
        ≤ E_CD⁻¹ * (expectLpNormWeighted μC p f₀ * (𝔼 x : G, μC x * D' x) ^ (1 - (p : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hholder (inv_nonneg.mpr hECD_pos.le)
      _ = expectLpNormWeighted μC p f₀ * (E_CD ^ (1 - (p : ℝ)⁻¹) / E_CD) := by
            rw [hE_eq]; ring
      _ ≤ expectLpNormWeighted μC p f₀ * (2 : ℝ) ^ (d / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le hnorm_nn
      _ ≤ expectLpNormWeighted μC p f₀ * (3 / 2) :=
            mul_le_mul_of_nonneg_left h2dp_le hnorm_nn
  linarith [hf₀_inner, hupper]

end Nonuniformity

/-! ### Decoupling and Unbalancing (`lem:settoconvolve`–`lem:unbalancing_int`) -/

section DecouplingAndUnbalancing

/-- **Regular Bohr Fourier decoupling** (`lem:settoconvolve`, `ostuni_2025.tex:868-907`):
for an even integer `p ≥ 1`, a regular Bohr set `B` of rank `r`, and Bohr sets
`B', B'' ⊆ B_τ` with `0 < τ ≤ 1 / (800 * r)`, decoupling removes the shifts `g` at a factor of `2`
and passes to `ν = (μ_{B'} ∘ μ_{B'}) ∗ (μ_{B''} ∘ μ_{B''})`. -/
theorem expectLpNormWeighted_sum_diffConv_translateFun_le
    {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp_even : Even p) (hp : 1 ≤ p)
    (S : Finset G) (f : G → G → ℝ)
    {B B' B'' : BohrSpec G} (hB : B.IsRegular)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_le : τ ≤ 1 / (800 * (B.rank : ℝ)))
    (hB' : B'.toFinset ⊆ (B.dilate τ).toFinset)
    (hB'' : B''.toFinset ⊆ (B.dilate τ).toFinset) :
    (1 / 2 : ℝ) * expectLpNormWeighted (normalizedIndicator B.toFinset) p
        (fun x ↦ ∑ g ∈ S, diffConv (f g) (translateFun (f g) g) x) ≤
      expectLpNormWeighted
        (expectConv
          (diffConv (normalizedIndicator B'.toFinset) (normalizedIndicator B'.toFinset))
          (diffConv (normalizedIndicator B''.toFinset) (normalizedIndicator B''.toFinset)))
        p (fun x ↦ ∑ g ∈ S, diffConv (f g) (f g) x) := by
  classical
  let μB' : G → ℝ := normalizedIndicator B'.toFinset
  let μB'' : G → ℝ := normalizedIndicator B''.toFinset
  let ν : G → ℝ := expectConv (diffConv μB' μB') (diffConv μB'' μB'')
  let F₁ : G → ℝ := fun x ↦ ∑ g ∈ S, diffConv (f g) (translateFun (f g) g) x
  let F₂ : G → ℝ := fun x ↦ ∑ g ∈ S, diffConv (f g) (f g) x
  obtain ⟨hν_prob, hν_supp⟩ := isProbDist_and_supp_expectConv_diffConv B B' B'' hτ0.le hB' hB''
  have h4τ_le : 4 * τ ≤ 1 / (200 * (B.rank : ℝ)) := by
    have hrank_pos : (0 : ℝ) < B.rank := Nat.cast_pos.mpr B.rank_pos
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 800 * B.rank)).mp hτ_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 200 * B.rank)]; linarith
  have hdom := BohrSpec.le_two_mul_expectConv_dilate hB (by linarith) h4τ_le hν_prob hν_supp
  let Φ : AddChar G ℂ → ℝ := fun γ ↦ ∑ g ∈ S, ‖fourierTransform (fun y ↦ (f g y : ℂ)) γ‖ ^ 2
  have hFTν : ∀ γ : AddChar G ℂ,
      fourierTransform (fun x ↦ (ν x : ℂ)) γ =
        ((‖fourierTransform (fun x ↦ (μB' x : ℂ)) γ‖ ^ 2 *
          ‖fourierTransform (fun x ↦ (μB'' x : ℂ)) γ‖ ^ 2 : ℝ) : ℂ) := fun γ ↦ by
    dsimp [ν]
    rw [fourierTransform_expectConv, fourierTransform_diffConv, fourierTransform_diffConv]
    have hm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hm, hm, Complex.ofReal_mul]
  have hFT₁ : ∀ γ : AddChar G ℂ,
      fourierTransform (fun x ↦ (F₁ x : ℂ)) γ =
        ∑ g ∈ S, γ (-g) * ((‖fourierTransform (fun y ↦ (f g y : ℂ)) γ‖ ^ 2 : ℝ) : ℂ) := by
    intro γ
    have hfn : (fun x ↦ (F₁ x : ℂ)) =
        ∑ g ∈ S, (fun x : G ↦ (diffConv (f g) (translateFun (f g) g) x : ℂ)) := by
      ext x; dsimp [F₁]; simp
    rw [hfn, fourierTransform_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [fourierTransform_diffConv, show fourierTransform (fun x ↦ (translateFun (f g) g x : ℂ)) γ =
        γ (-g) * fourierTransform (fun x ↦ (f g x : ℂ)) γ by
      simp_rw [translateFun_apply]; exact fourierTransform_translate (fun x ↦ (f g x : ℂ)) g γ]
    calc star (fourierTransform (fun x ↦ (f g x : ℂ)) γ) *
            (γ (-g) * fourierTransform (fun x ↦ (f g x : ℂ)) γ)
        = γ (-g) * (fourierTransform (fun x ↦ (f g x : ℂ)) γ *
            star (fourierTransform (fun x ↦ (f g x : ℂ)) γ)) := by ring
      _ = γ (-g) * ((‖fourierTransform (fun x ↦ (f g x : ℂ)) γ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hFT₂ : fourierTransform (fun x ↦ (F₂ x : ℂ)) = fun γ ↦ (Φ γ : ℂ) := by
    ext γ
    have hfn : (fun x ↦ (F₂ x : ℂ)) =
        ∑ g ∈ S, (fun x : G ↦ (diffConv (f g) (f g) x : ℂ)) := by
      ext x; dsimp [F₂]; simp
    rw [hfn, fourierTransform_sum, Finset.sum_apply]
    simp_rw [fourierTransform_diffConv]
    dsimp only [Φ]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_le : ∀ γ, ‖fourierTransform (fun x ↦ (F₁ x : ℂ)) γ‖ ≤ Φ γ := fun γ ↦ by
    rw [hFT₁ γ]
    refine (norm_sum_le S _).trans_eq (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have htrans_le : ∀ t : G, 𝔼 x : G, ν (x - t) * F₁ x ^ p ≤ 𝔼 x : G, ν x * F₂ x ^ p := fun t ↦ by
    have hre_id : ∀ (g : G → ℝ) (s : G),
        (𝔼 x : G, (ν (x - s) : ℂ) * (g x : ℂ) ^ p).re = 𝔼 x : G, ν (x - s) * g x ^ p := by
      intro g s
      have hsum : (∑ x : G, (ν (x - s) : ℂ) * (g x : ℂ) ^ p) =
          ((∑ x : G, ν (x - s) * g x ^ p : ℝ) : ℂ) := by push_cast; rfl
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have hre₁ : 𝔼 x : G, ν (x - t) * F₁ x ^ p =
        (∑ γ : AddChar G ℂ, fourierTransform (fun x ↦ (ν x : ℂ)) γ * γ (-t) *
          iterFourierConv p (fourierTransform (fun x ↦ (F₁ x : ℂ))) (-γ)).re := by
      rw [← hre_id F₁ t, expect_translate_mul_pow_eq_sum_iterFourierConv
        (fun x ↦ (ν x : ℂ)) (fun x ↦ (F₁ x : ℂ)) t hp]
    have hre₂ : 𝔼 x : G, ν x * F₂ x ^ p =
        (∑ γ : AddChar G ℂ, fourierTransform (fun x ↦ (ν x : ℂ)) γ *
          iterFourierConv p (fun χ ↦ (Φ χ : ℂ)) (-γ)).re := by
      have hC := expect_translate_mul_pow_eq_sum_iterFourierConv
        (fun x ↦ (ν x : ℂ)) (fun x ↦ (F₂ x : ℂ)) 0 hp
      have h0 : 𝔼 x : G, ν x * F₂ x ^ p = (𝔼 x : G, (ν (x - 0) : ℂ) * (F₂ x : ℂ) ^ p).re := by
        simpa using (hre_id F₂ 0).symm
      rw [h0, hC, hFT₂]
      congr 1; exact Finset.sum_congr rfl fun γ _ ↦ by simp
    rw [hre₁, hre₂, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    set rν : ℝ := ‖fourierTransform (fun x ↦ (μB' x : ℂ)) γ‖ ^ 2 *
      ‖fourierTransform (fun x ↦ (μB'' x : ℂ)) γ‖ ^ 2
    have hrν_nn : 0 ≤ rν := by positivity
    rw [hFTν γ]
    have hnorm_term :
        ((rν : ℂ) * γ (-t) *
            iterFourierConv p (fourierTransform (fun x ↦ (F₁ x : ℂ))) (-γ)).re ≤
          rν * ‖iterFourierConv p (fourierTransform (fun x ↦ (F₁ x : ℂ))) (-γ)‖ := by
      refine (Complex.re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hrν_nn]
    have hiter_le :
        ‖iterFourierConv p (fourierTransform (fun x ↦ (F₁ x : ℂ))) (-γ)‖ ≤
          (iterFourierConv p (fun χ ↦ (Φ χ : ℂ)) (-γ)).re :=
      (iterFourierConv_norm_le _ (-γ)).trans
        (iterFourierConv_mono_real (fun _ ↦ norm_nonneg _) hnorm_le (-γ))
    rw [show ((rν : ℂ) * iterFourierConv p (fun χ ↦ (Φ χ : ℂ)) (-γ)).re =
        rν * (iterFourierConv p (fun χ ↦ (Φ χ : ℂ)) (-γ)).re by simp [Complex.mul_re]]
    exact hnorm_term.trans (mul_le_mul_of_nonneg_left hiter_le hrν_nn)
  let μBd : G → ℝ := normalizedIndicator (B.dilate (1 + 4 * τ)).toFinset
  have havg : 𝔼 x : G, normalizedIndicator B.toFinset x * |F₁ x| ^ p ≤
      2 * 𝔼 x : G, ν x * |F₂ x| ^ p := by
    have hpow_le : 𝔼 x : G, normalizedIndicator B.toFinset x * F₁ x ^ p ≤
        2 * 𝔼 x : G, ν x * F₂ x ^ p := by
      calc 𝔼 x : G, normalizedIndicator B.toFinset x * F₁ x ^ p
          ≤ 𝔼 x : G, (2 * expectConv μBd ν x) * F₁ x ^ p :=
              Finset.expect_le_expect fun x _ ↦
                mul_le_mul_of_nonneg_right (hdom x) (hp_even.pow_nonneg _)
        _ = 2 * 𝔼 x : G, expectConv μBd ν x * F₁ x ^ p := by
              rw [Finset.mul_expect]
              exact Finset.expect_congr rfl fun x _ ↦ by ring
        _ = 2 * 𝔼 t : G, μBd t * 𝔼 x : G, ν (x - t) * F₁ x ^ p := by
              congr 1
              simp_rw [expectConv_apply, Finset.expect_mul]
              rw [Finset.expect_comm]
              refine Finset.expect_congr rfl fun t _ ↦ ?_
              rw [Finset.mul_expect]
              exact Finset.expect_congr rfl fun x _ ↦ by ring
        _ ≤ 2 * 𝔼 t : G, μBd t * 𝔼 x : G, ν x * F₂ x ^ p :=
              mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun t _ ↦
                mul_le_mul_of_nonneg_left (htrans_le t) (normalizedIndicator_nonneg _ t))
                zero_le_two
        _ = 2 * 𝔼 x : G, ν x * F₂ x ^ p := by
              rw [← Finset.expect_mul,
                expect_normalizedIndicator_eq_one (B.dilate (1 + 4 * τ)).toFinset_nonempty, one_mul]
    simpa only [hp_even.pow_abs] using hpow_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hLHS_nn : 0 ≤ 𝔼 x : G, normalizedIndicator B.toFinset x * |F₁ x| ^ p :=
    expect_nonneg_of fun x ↦ mul_nonneg (normalizedIndicator_nonneg _ x) (by positivity)
  have hRHS_nn : 0 ≤ 𝔼 x : G, ν x * |F₂ x| ^ p :=
    expect_nonneg_of fun x ↦ mul_nonneg (isProbDist_nonneg hν_prob x) (by positivity)
  have hrpow := Real.rpow_le_rpow hLHS_nn havg (inv_nonneg.mpr hp_pos.le)
  rw [Real.mul_rpow zero_le_two hRHS_nn] at hrpow
  have h2p_le : (2 : ℝ) ^ ((p : ℝ)⁻¹) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (inv_le_one_of_one_le₀ (by exact_mod_cast hp))).trans_eq (Real.rpow_one 2)
  have hnorm_le_2 : expectLpNormWeighted (normalizedIndicator B.toFinset) p F₁ ≤
      2 * expectLpNormWeighted ν p F₂ := by
    rw [expectLpNormWeighted_def, expectLpNormWeighted_def]
    exact hrpow.trans (mul_le_mul_of_nonneg_right h2p_le (Real.rpow_nonneg hRHS_nn _))
  linarith [hnorm_le_2]

/-- **Centered Bohr decoupling** (`cor:usedecoupling`, `ostuni_2025.tex:911-931`):
instantiation of `expectLpNormWeighted_sum_diffConv_translateFun_le` on the centered difference
convolution sum. -/
theorem bohr_decoupling_centered
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ε : ℝ} {p : ℕ} (hp_even : Even p) (hp : 1 ≤ p)
    {R C : BohrSpec G} (hC : C.IsRegular) (col : G → Finset G)
    {C' C'' : BohrSpec G} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ_le : τ ≤ 1 / (800 * (C.rank : ℝ)))
    (hC' : C'.toFinset ⊆ (C.dilate τ).toFinset)
    (hC'' : C''.toFinset ⊆ (C.dilate τ).toFinset)
    (hnorm :
      ε * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
        expectLpNormWeighted (normalizedIndicator C.toFinset) p
          (fun x ↦
            (∑ g ∈ C.toFinset, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
              ∑ g ∈ C.toFinset,
                diffConv
                  (fun y ↦ indicatorFun (col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                  (fun y ↦ indicatorFun (g +ᵥ col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset (y - g))
                  x)) :
    (ε / 2) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
      expectLpNormWeighted
        (expectConv
          (diffConv (normalizedIndicator C'.toFinset) (normalizedIndicator C'.toFinset))
          (diffConv (normalizedIndicator C''.toFinset) (normalizedIndicator C''.toFinset)))
        p
        (fun x ↦
          (∑ g ∈ C.toFinset, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
            ∑ g ∈ C.toFinset,
              diffConv
                (fun y ↦ indicatorFun (col g) y -
                  ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                (fun y ↦ indicatorFun (col g) y -
                  ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                x) := by
  let μR : G → ℝ := normalizedIndicator R.toFinset
  let α_g : G → ℝ := fun g ↦ (#(col g) : ℝ) / Fintype.card G
  let α : ℝ := ∑ g ∈ C.toFinset, α_g g ^ 2
  let f : G → G → ℝ := fun g y ↦ indicatorFun (col g) y - α_g g * μR y
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdec := expectLpNormWeighted_sum_diffConv_translateFun_le hp_even hp C.toFinset f
    hC hτ0 hτ_le hC' hC''
  have htr : ∀ g x : G,
      diffConv (f g) (translateFun (f g) g) x =
        diffConv (fun y ↦ indicatorFun (col g) y - α_g g * μR y)
          (fun y ↦ indicatorFun (g +ᵥ col g) y - α_g g * μR (y - g)) x := fun g x ↦ by
    congr 1; ext y; rw [translateFun_apply]; dsimp [f]; rw [indicatorFun_vadd_eq_translate]
  simp_rw [htr] at hdec
  rw [expectLpNormWeighted_smul_of_nonneg (normalizedIndicator C.toFinset)
    (normalizedIndicator_nonneg C.toFinset) hp (inv_nonneg.mpr hα_nn)] at hnorm
  have hν_nn : ∀ x, 0 ≤
      expectConv
        (diffConv (normalizedIndicator C'.toFinset) (normalizedIndicator C'.toFinset))
        (diffConv (normalizedIndicator C''.toFinset) (normalizedIndicator C''.toFinset)) x :=
    expectConv_nonneg
      (diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _))
      (diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _))
  rw [expectLpNormWeighted_smul_of_nonneg _ hν_nn hp (inv_nonneg.mpr hα_nn)]
  linarith [hnorm, mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr hα_nn)]

/-- **Bohr unbalancing from centered norm** (`thm:usingoddmoments`, `ostuni_2025.tex:935-973`):
given `ε ∈ (0, 1)`, a regular Bohr set `R`, a nonempty `C ⊆ G`, subsets `col g ⊆ R` (`g ∈ C`)
with `∑_{g ∈ C} |col g| ≥ 2^{-d} |R| |C|`, and a spectrally nonnegative probability measure `ν`
supported on `R_σ` with `σ ≤ ε / (2400 * rank(R) * 2^d)`, any `L^p(ν)` bound `≥ ε · μ(R)⁻¹` on
the centered diagonal sum upgrades to an `L^{p'}(ν)` bound `≥ (1 + ε / 4) · μ(R)⁻¹` on
`μ_{diagConvSum col C}` for some `1 ≤ p' ≤ C_c * p`. -/
theorem bohr_unbalancing_of_centered
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_c : ℕ, 0 < C_c ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {R : BohrSpec G}, R.IsRegular →
      ∀ (C : Finset G), C.Nonempty → ∀ (col : G → Finset G),
      (∀ g ∈ C, col g ⊆ R.toFinset) →
      ∀ {d : ℝ}, 0 ≤ d →
      2 ^ (-d) * (#R.toFinset : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ) →
      ∀ {σ : ℝ}, 0 < σ →
      σ ≤ ε / (2400 * (R.rank : ℝ) * (2 : ℝ) ^ d) →
      ∀ {ν : G → ℝ}, IsProbDist ν → IsSpectrallyNonneg ν →
      (∀ x, ν x ≠ 0 → x ∈ (R.dilate σ).toFinset) →
      ∀ {p : ℕ}, 1 ≤ p →
      ε * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
        expectLpNormWeighted ν p
          (fun x ↦
            (∑ g ∈ C, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
              ∑ g ∈ C,
                diffConv
                  (fun y ↦ indicatorFun (col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                  (fun y ↦ indicatorFun (col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                  x) →
      ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ C_c * p ∧
        (1 + ε / 4) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
          expectLpNormWeighted ν p' (normalizedDensity (diagConvSum col C)) := by
  classical
  obtain ⟨C_c, hCc_pos, hspec⟩ := exists_expectLpNormWeighted_add_one_ge hε0 hε1
  refine ⟨C_c, hCc_pos, ?_⟩
  intro G _ _ R hR C hC_ne col hsub d hd hsum σ hσ0 hσ_le ν hν_prob hν_spec hν_supp p hp hnorm
  have : Nonempty G := ⟨hC_ne.choose⟩
  let μR : G → ℝ := normalizedIndicator R.toFinset
  let α_g : G → ℝ := fun g ↦ (#(col g) : ℝ) / Fintype.card G
  let α : ℝ := ∑ g ∈ C, α_g g ^ 2
  let M : ℝ := (Fintype.card G : ℝ) / (#R.toFinset : ℝ)
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hM_pos : 0 < M := div_pos hG_pos hR_pos
  obtain ⟨_, hα_pos⟩ := sum_alpha_pos_and_alpha_pos R C hC_ne col d hsum
  let F'₀ : G → ℝ := fun x ↦ α⁻¹ * ∑ g ∈ C,
    diffConv (fun y ↦ indicatorFun (col g) y - α_g g * μR y)
      (fun y ↦ indicatorFun (col g) y - α_g g * μR y) x
  let f_norm : G → ℝ := fun x ↦ M⁻¹ * F'₀ x
  have hf_spec : IsSpectrallyNonneg f_norm :=
    isSpectrallyNonneg_smul_nonneg (inv_nonneg.mpr hM_pos.le)
      (isSpectrallyNonneg_smul_nonneg (inv_nonneg.mpr hα_pos.le)
        (isSpectrallyNonneg_sum C _ fun g _ ↦ isSpectrallyNonneg_diffConv_self _))
  have hf_norm_ge : ε ≤ expectLpNormWeighted ν p f_norm := by
    rw [expectLpNormWeighted_smul_of_nonneg ν
      (isProbDist_nonneg hν_prob) hp (inv_nonneg.mpr hM_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hM_pos.le)
    calc ε = ε * (M⁻¹ * M) := by rw [inv_mul_cancel₀ hM_pos.ne', mul_one]
      _ = M⁻¹ * (ε * M) := by ring
      _ ≤ M⁻¹ * expectLpNormWeighted ν p F'₀ := hmul
  obtain ⟨p', hp'1, hp'_le, hp'_ge⟩ := hspec hν_prob hν_spec hf_spec hp hf_norm_ge
  refine ⟨p', hp'1, hp'_le, ?_⟩
  have hF'₀_add_M : (1 + ε / 2) * M ≤ expectLpNormWeighted ν p' (fun x ↦ F'₀ x + M) := by
    have hmul := mul_le_mul_of_nonneg_left hp'_ge hM_pos.le
    rw [← expectLpNormWeighted_smul_of_nonneg ν (isProbDist_nonneg hν_prob) hp'1 hM_pos.le] at hmul
    have hfn : (fun x ↦ M * (f_norm x + 1)) = fun x ↦ F'₀ x + M := by
      ext x; dsimp [f_norm]; field_simp [hM_pos.ne']
    rw [hfn] at hmul; linarith [hmul]
  let err : G → ℝ := fun x ↦ α⁻¹ * ∑ g ∈ C,
    (α_g g * diffConv (indicatorFun (col g)) μR x +
      α_g g * diffConv μR (indicatorFun (col g)) x - α_g g ^ 2 * diffConv μR μR x)
  have hdiag_norm : normalizedDensity (diagConvSum col C) = fun x ↦ F'₀ x + err x := by
    ext x
    rw [normalizedDensity_apply, expect_diagConvSum, div_eq_inv_mul, diagConvSum_apply]
    dsimp [F'₀, err]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [diffConv_sub_sub, diffConv_smul_right, diffConv_smul_left, diffConv_smul_left,
      diffConv_smul_right]
    ring
  have herr0 : err 0 = M := by
    dsimp [err]
    have h0 : ∑ g ∈ C, (α_g g * diffConv (indicatorFun (col g)) μR 0 +
        α_g g * diffConv μR (indicatorFun (col g)) 0 - α_g g ^ 2 * diffConv μR μR 0) = α * M := by
      dsimp only [α]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have h1 : diffConv (indicatorFun (col g)) μR 0 = α_g g * M := by
        dsimp only [μR]; simp only [diffConv_apply, zero_add]; rw [← expectInner_def]
        exact expectInner_indicatorFun_normalizedIndicator_of_subset (hsub g hg)
      have h2 : diffConv μR (indicatorFun (col g)) 0 = α_g g * M := by
        dsimp only [μR]; simp only [diffConv_apply, zero_add]
        rw [← expectInner_def, expectInner_comm]
        exact expectInner_indicatorFun_normalizedIndicator_of_subset (hsub g hg)
      have h3 : diffConv μR μR 0 = M := by
        dsimp only [μR]; simp only [diffConv_apply, zero_add]; rw [← expectInner_def]
        exact expectInner_normalizedIndicator_self R
      rw [h1, h2, h3]; ring
    rw [h0, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
  have h2d_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := Real.one_le_rpow (by norm_num) hd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := lt_of_lt_of_le zero_lt_one h2d_ge
  have hrank_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
  have h200_le : 200 * σ * (R.rank : ℝ) * (2 : ℝ) ^ d ≤ ε / 12 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2400 * R.rank * (2 : ℝ) ^ d)).mp hσ_le
    linarith
  have h200_M : (2 : ℝ) ^ d * M * (200 * σ * (R.rank : ℝ)) ≤ (ε / 12) * M := by
    calc (2 : ℝ) ^ d * M * (200 * σ * (R.rank : ℝ))
        = (200 * σ * (R.rank : ℝ) * (2 : ℝ) ^ d) * M := by ring
      _ ≤ (ε / 12) * M := mul_le_mul_of_nonneg_right h200_le hM_pos.le
  have herr_bound : ∀ x : G, ν x ≠ 0 → |err x - M| ≤ (ε / 4) * M := fun x hx ↦ by
    have hx_mem := hν_supp x hx
    have ha := (abs_alpha_sum_le R C hC_ne col d hsum (B := 200 * σ * (R.rank : ℝ))
      (by positivity)
      (fun g ↦ diffConv (indicatorFun (col g)) μR x - diffConv (indicatorFun (col g)) μR 0)
      fun g _ ↦ by
        have h := (abs_diffConv_sub_zero_le hR hσ0.le hx_mem (indicatorFun (col g))).1
        nlinarith [expectLinfNorm_indicatorFun_le_one (col g),
          show (0 : ℝ) ≤ σ * R.rank by positivity]).trans h200_M
    have hb := (abs_alpha_sum_le R C hC_ne col d hsum (B := 200 * σ * (R.rank : ℝ))
      (by positivity)
      (fun g ↦ diffConv μR (indicatorFun (col g)) x - diffConv μR (indicatorFun (col g)) 0)
      fun g _ ↦ by
        have h := (abs_diffConv_sub_zero_le hR hσ0.le hx_mem (indicatorFun (col g))).2
        nlinarith [expectLinfNorm_indicatorFun_le_one (col g),
          show (0 : ℝ) ≤ σ * R.rank by positivity]).trans h200_M
    have hc : |α⁻¹ * ∑ g ∈ C, α_g g ^ 2 * (diffConv μR μR x - diffConv μR μR 0)| ≤ (ε / 12) * M :=
      (abs_alpha_sq_sum_le C hα_pos (B := 200 * M * σ * (R.rank : ℝ)) _ fun _ _ ↦ by
        have h := (abs_diffConv_sub_zero_le hR hσ0.le hx_mem μR).1
        nlinarith [expectLinfNorm_normalizedIndicator_le R.toFinset,
          show (0 : ℝ) ≤ σ * R.rank by positivity]).trans (by
        have : 200 * σ * (R.rank : ℝ) ≤ ε / 12 := by nlinarith [h200_le, h2d_ge]
        nlinarith [hM_pos])
    have hsplit :
        err x - M =
          α⁻¹ * ∑ g ∈ C, α_g g *
              (diffConv (indicatorFun (col g)) μR x - diffConv (indicatorFun (col g)) μR 0) +
            α⁻¹ * ∑ g ∈ C, α_g g *
              (diffConv μR (indicatorFun (col g)) x - diffConv μR (indicatorFun (col g)) 0) -
            α⁻¹ * ∑ g ∈ C, α_g g ^ 2 * (diffConv μR μR x - diffConv μR μR 0) := by
      rw [← herr0]; dsimp [err]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]; ring
    have htri : |err x - M| ≤
        |α⁻¹ * ∑ g ∈ C, α_g g *
            (diffConv (indicatorFun (col g)) μR x - diffConv (indicatorFun (col g)) μR 0)| +
          |α⁻¹ * ∑ g ∈ C, α_g g *
            (diffConv μR (indicatorFun (col g)) x - diffConv μR (indicatorFun (col g)) 0)| +
          |α⁻¹ * ∑ g ∈ C, α_g g ^ 2 * (diffConv μR μR x - diffConv μR μR 0)| := by
      rw [hsplit]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [α, α_g] at htri hc
    linarith [htri, ha, hb, hc]
  have herr_lp : expectLpNormWeighted ν p' (fun x ↦ M - err x) ≤ (ε / 4) * M := by
    refine expectLpNormWeighted_le_of_forall_le hν_prob hp'1 (by positivity) fun x hx ↦ ?_
    rw [abs_sub_comm]; exact herr_bound x hx
  have hsub_lp := expectLpNormWeighted_sub_le (isProbDist_nonneg hν_prob) hp'1
    (fun x ↦ F'₀ x + M) (fun x ↦ M - err x)
  have hfn_sub : (fun x ↦ F'₀ x + M) - (fun x ↦ M - err x) = fun x ↦ F'₀ x + err x := by
    ext x; simp only [Pi.sub_apply]; ring
  rw [hfn_sub, ← hdiag_norm] at hsub_lp
  change (1 + ε / 4) * M ≤ _
  linarith [hF'₀_add_M, herr_lp, hsub_lp]

private lemma expectConv_assoc {G : Type*} [AddCommGroup G] [Fintype G] (f g h : G → ℝ) :
    expectConv (expectConv f g) h = expectConv f (expectConv g h) := by
  ext x
  simp only [expectConv_apply, Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  refine (Fintype.expect_equiv (Equiv.addLeft y)
    (fun w ↦ f y * (g w * h (x - y - w)))
    (fun z ↦ f y * g (z - y) * h (x - z)) fun w ↦ ?_).symm
  dsimp only [Equiv.coe_addLeft]
  rw [add_sub_cancel_left, show x - (y + w) = x - y - w by abel]
  ring

private lemma diffConv_self_eq_expectConv_of_neg {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : ∀ x, f (-x) = f x) :
    diffConv f f = expectConv f f := by
  ext x
  simp only [diffConv_apply, expectConv_apply]
  refine Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_
  simp only [Equiv.neg_apply, hf, sub_eq_add_neg, neg_neg]

private lemma expectLpNormWeighted_expectConv_self_avg {G : Type*} [AddCommGroup G] [Fintype G]
    {ψ F : G → ℝ} {S : Finset G} (hψ_prob : IsProbDist ψ)
    (hψ_supp : ∀ x, ψ x ≠ 0 → x ∈ S) (hψ_symm : ∀ x, ψ (-x) = ψ x)
    {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 ≤ T)
    (hnorm : T ≤ expectLpNormWeighted (expectConv ψ ψ) p F) :
    ∃ x ∈ S, T ≤ expectLpNormWeighted (fun z ↦ ψ (z + x)) p F := by
  have hconv_nn : ∀ z, 0 ≤ expectConv ψ ψ z :=
    expectConv_nonneg (isProbDist_nonneg hψ_prob) (isProbDist_nonneg hψ_prob)
  have hpow_ge : T ^ p ≤ 𝔼 z : G, expectConv ψ ψ z * |F z| ^ p :=
    (pow_le_pow_left₀ hT hnorm p).trans_eq (expectLpNormWeighted_pow hconv_nn hp F)
  have havg_eq :
      𝔼 z : G, expectConv ψ ψ z * |F z| ^ p =
        𝔼 x : G, ψ x * (𝔼 z : G, ψ (z + x) * |F z| ^ p) := by
    have hconv_eq : ∀ z : G, expectConv ψ ψ z = 𝔼 x : G, ψ x * ψ (z + x) := fun z ↦ by
      rw [expectConv_apply]
      refine (Fintype.expect_equiv (Equiv.neg G) _ _ fun x ↦ ?_).symm
      simp only [Equiv.neg_apply, hψ_symm, sub_neg_eq_add]
    simp_rw [hconv_eq, Finset.expect_mul, Finset.mul_expect]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun z _ ↦ by ring
  by_contra hno
  push Not at hno
  have hlt_pow : ∀ x ∈ S, 𝔼 z : G, ψ (z + x) * |F z| ^ p < T ^ p := fun x hx ↦ by
    have hnn := expectLpNormWeighted_nonneg (fun z ↦ isProbDist_nonneg hψ_prob (z + x)) p F
    have hlt := pow_lt_pow_left₀ (hno x hx) hnn (by omega : p ≠ 0)
    rwa [expectLpNormWeighted_pow (fun z ↦ isProbDist_nonneg hψ_prob (z + x)) hp F] at hlt
  have hex_pos : ∃ x₀ : G, 0 < ψ x₀ := by
    by_contra hno_pos
    push Not at hno_pos
    have hzero : ∀ x : G, ψ x = 0 := fun x ↦ le_antisymm (hno_pos x) (isProbDist_nonneg hψ_prob x)
    have h1 := isProbDist_expect hψ_prob
    simp [hzero] at h1
  obtain ⟨x₀, hx₀_pos⟩ := hex_pos
  have : Nonempty G := ⟨x₀⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lt :
      ∑ x : G, ψ x * (𝔼 z : G, ψ (z + x) * |F z| ^ p) < ∑ x : G, ψ x * T ^ p := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_)
      ⟨x₀, Finset.mem_univ x₀, mul_lt_mul_of_pos_left (hlt_pow x₀ (hψ_supp x₀ hx₀_pos.ne')) hx₀_pos⟩
    by_cases hx : ψ x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (hlt_pow x (hψ_supp x hx)).le (isProbDist_nonneg hψ_prob x)
  have hexp_lt : 𝔼 x : G, ψ x * (𝔼 z : G, ψ (z + x) * |F z| ^ p) < 𝔼 x : G, ψ x * T ^ p := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    exact div_lt_div_of_pos_right hsum_lt hG_pos
  rw [← Finset.expect_mul, isProbDist_expect hψ_prob, one_mul, ← havg_eq] at hexp_lt
  linarith

/-- **Bohr unbalancing** (`lem:unbalancing_int`, `ostuni_2025.tex:850-860, 977-992`):
combines centered decoupling (`bohr_decoupling_centered`), spectral-moment unbalancing
(`bohr_unbalancing_of_centered`), and finite averaging to deduce an `L^{p'}(μ_{C'} ∗ μ_{C'' - x})`
lower bound `(1 + ε / 8) · μ(R)⁻¹` on `μ_{diagConvSum col C}` for some `x ∈ C' + C''` and
`1 ≤ p' ≤ C_u * p`. -/
theorem bohr_unbalancing
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_u : ℕ, 0 < C_u ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {R : BohrSpec G}, R.IsRegular →
      ∀ {σ : ℝ}, 0 < σ → ∀ {d : ℝ}, 0 ≤ d →
      σ ≤ ε / (9600 * (R.rank : ℝ) * (2 : ℝ) ^ d) →
      (R.dilate σ).IsRegular →
      ∀ {C' C'' : BohrSpec G} {τ : ℝ}, 0 < τ →
      τ ≤ 1 / (800 * ((R.dilate σ).rank : ℝ)) →
      C'.toFinset ⊆ ((R.dilate σ).dilate τ).toFinset →
      C''.toFinset ⊆ ((R.dilate σ).dilate τ).toFinset →
      ∀ (col : G → Finset G),
      (∀ g ∈ (R.dilate σ).toFinset, col g ⊆ R.toFinset) →
      2 ^ (-d) * (#R.toFinset : ℝ) * (#(R.dilate σ).toFinset : ℝ) ≤
        ∑ g ∈ (R.dilate σ).toFinset, (#(col g) : ℝ) →
      ∀ {p : ℕ}, Even p → 2 ≤ p →
      ε * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
        expectLpNormWeighted (normalizedIndicator (R.dilate σ).toFinset) p
          (fun x ↦
            (∑ g ∈ (R.dilate σ).toFinset, ((#(col g) : ℝ) / Fintype.card G) ^ 2)⁻¹ *
              ∑ g ∈ (R.dilate σ).toFinset,
                diffConv
                  (fun y ↦ indicatorFun (col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset y)
                  (fun y ↦ indicatorFun (g +ᵥ col g) y -
                    ((#(col g) : ℝ) / Fintype.card G) * normalizedIndicator R.toFinset (y - g))
                  x) →
      ∃ x ∈ C'.toFinset + C''.toFinset, ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ C_u * p ∧
        (1 + ε / 8) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
          expectLpNormWeighted
            (expectConv (normalizedIndicator C'.toFinset)
              (normalizedIndicator (-x +ᵥ C''.toFinset)))
            p' (normalizedDensity (diagConvSum col (R.dilate σ).toFinset)) := by
  obtain ⟨C_u, hCu_pos, hcent⟩ :=
    bohr_unbalancing_of_centered (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
  refine ⟨C_u, hCu_pos, ?_⟩
  intro G _ _ _ R hR σ hσ0 d hd hσ_le hC C' C'' τ hτ0 hτ_le hC' hC'' col hsub hsum p
    hp_even hp hnorm
  have hp1 : 1 ≤ p := by omega
  have hdec := bohr_decoupling_centered hp_even hp1 hC col hτ0 hτ_le hC' hC'' hnorm
  let μ₁ : G → ℝ := normalizedIndicator C'.toFinset
  let μ₂ : G → ℝ := normalizedIndicator C''.toFinset
  let ψ : G → ℝ := expectConv μ₁ μ₂
  let ν : G → ℝ := expectConv (diffConv μ₁ μ₁) (diffConv μ₂ μ₂)
  have hsymm : ∀ (B : BohrSpec G) (x : G),
      normalizedIndicator B.toFinset (-x) = normalizedIndicator B.toFinset x := fun B x ↦ by
    by_cases hx : x ∈ B.toFinset
    · rw [normalizedIndicator_eq_of_mem ((BohrSpec.neg_mem_toFinset_iff).mpr hx),
        normalizedIndicator_eq_of_mem hx]
    · rw [normalizedIndicator_eq_zero_of_notMem (fun h ↦ hx ((BohrSpec.neg_mem_toFinset_iff).mp h)),
        normalizedIndicator_eq_zero_of_notMem hx]
  have hC'_sub : C'.toFinset ⊆ (R.dilate (σ * τ)).toFinset := by
    simpa [R.dilate_dilate hσ0.le τ] using hC'
  have hC''_sub : C''.toFinset ⊆ (R.dilate (σ * τ)).toFinset := by
    simpa [R.dilate_dilate hσ0.le τ] using hC''
  obtain ⟨hν_prob, hν_supp'⟩ :=
    isProbDist_and_supp_expectConv_diffConv R C' C'' (mul_nonneg hσ0.le hτ0.le) hC'_sub hC''_sub
  have hν_supp : ∀ y, ν y ≠ 0 → y ∈ (R.dilate (4 * σ * τ)).toFinset := fun y hy ↦ by
    rw [mul_assoc]; exact hν_supp' y hy
  have hν_spec : IsSpectrallyNonneg ν :=
    isSpectrallyNonneg_expectConv (isSpectrallyNonneg_diffConv_self μ₁)
      (isSpectrallyNonneg_diffConv_self μ₂)
  have h4στ_le : 4 * σ * τ ≤ (ε / 2) / (2400 * (R.rank : ℝ) * (2 : ℝ) ^ d) := by
    have hC_rk : (1 : ℝ) ≤ (R.dilate σ).rank := Nat.one_le_cast.mpr (R.dilate σ).rank_pos
    have hτ_1_800 : τ ≤ 1 / 800 :=
      hτ_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hrank_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := Real.rpow_pos_of_pos zero_lt_two _
    have h1 : 4 * σ * τ ≤ 4 * (ε / (9600 * (R.rank : ℝ) * (2 : ℝ) ^ d)) * (1 / 800) :=
      (mul_le_mul_of_nonneg_left hτ_1_800 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le (by norm_num)) (by norm_num))
    have h2 : 4 * (ε / (9600 * (R.rank : ℝ) * (2 : ℝ) ^ d)) * (1 / 800) ≤
        (ε / 2) / (2400 * (R.rank : ℝ) * (2 : ℝ) ^ d) := by
      rw [show 4 * (ε / (9600 * (R.rank : ℝ) * (2 : ℝ) ^ d)) * (1 / 800) =
            ε / (1920000 * ((R.rank : ℝ) * (2 : ℝ) ^ d)) by ring,
        show (ε / 2) / (2400 * (R.rank : ℝ) * (2 : ℝ) ^ d) =
            ε / (4800 * ((R.rank : ℝ) * (2 : ℝ) ^ d)) by ring]
      exact div_le_div_of_nonneg_left hε0.le (by positivity)
        (by nlinarith [mul_pos hrank_pos h2d_pos])
    exact h1.trans h2
  obtain ⟨p', hp'1, hp'_le, hp'_ge⟩ :=
    hcent hR (R.dilate σ).toFinset (R.dilate σ).toFinset_nonempty col hsub hd hsum
      (by positivity) h4στ_le hν_prob hν_spec hν_supp hp1 hdec
  have hp'_ge' : (1 + ε / 8) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
      expectLpNormWeighted ν p' (normalizedDensity (diagConvSum col (R.dilate σ).toFinset)) := by
    simpa [show (ε / 2) / 4 = ε / 8 by ring] using hp'_ge
  have hν_eq : ν = expectConv ψ ψ := by
    dsimp [ν, ψ]
    rw [diffConv_self_eq_expectConv_of_neg (hsymm C'),
      diffConv_self_eq_expectConv_of_neg (hsymm C''),
      expectConv_assoc, ← expectConv_assoc μ₁ μ₂ μ₂,
      expectConv_comm (expectConv μ₁ μ₂) μ₂, ← expectConv_assoc μ₁ μ₂ (expectConv μ₁ μ₂)]
  have hψ_prob : IsProbDist ψ :=
    isProbDist_expectConv (isProbDist_normalizedIndicator C'.toFinset_nonempty)
      (isProbDist_normalizedIndicator C''.toFinset_nonempty)
  have hψ_symm : ∀ x, ψ (-x) = ψ x := fun x ↦ by
    dsimp [ψ]; rw [expectConv_apply, expectConv_apply]
    refine Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_
    simp only [Equiv.neg_apply]
    dsimp only [μ₁, μ₂]
    rw [hsymm C', show -x - y = -(x - -y) by abel, hsymm C'']
  have hψ_supp : ∀ x, ψ x ≠ 0 → x ∈ C'.toFinset + C''.toFinset := fun x hx ↦ by
    dsimp [ψ] at hx
    rw [expectConv_apply, Fintype.expect_eq_sum_div_card] at hx
    have hne : ∑ y : G, μ₁ y * μ₂ (x - y) ≠ 0 := fun h ↦ hx (by rw [h, zero_div])
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hy1 : y ∈ C'.toFinset := by
      by_contra hn; dsimp only [μ₁] at hy
      exact hy (by rw [normalizedIndicator_eq_zero_of_notMem hn, zero_mul])
    have hy2 : x - y ∈ C''.toFinset := by
      by_contra hn; dsimp only [μ₂] at hy
      exact hy (by rw [normalizedIndicator_eq_zero_of_notMem hn, mul_zero])
    simpa [add_sub_cancel] using Finset.add_mem_add hy1 hy2
  rw [hν_eq] at hp'_ge'
  obtain ⟨x, hxS, hx_ge⟩ :=
    expectLpNormWeighted_expectConv_self_avg hψ_prob hψ_supp hψ_symm hp'1 (by positivity) hp'_ge'
  refine ⟨x, hxS, p', hp'1, hp'_le, ?_⟩
  have hψ_shift : (fun z ↦ ψ (z + x)) =
      expectConv (normalizedIndicator C'.toFinset) (normalizedIndicator (-x +ᵥ C''.toFinset)) := by
    ext z; dsimp [ψ, μ₁, μ₂]; rw [expectConv_apply, expectConv_apply]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    congr 1
    have hmem : z - y ∈ -x +ᵥ C''.toFinset ↔ z + x - y ∈ C''.toFinset := by
      rw [Finset.mem_vadd_finset]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by
          rw [vadd_eq_add] at h
          have hw_eq : w = z + x - y := calc
            w = (-x + w) + x := by abel
            _ = (z - y) + x := by rw [h]
            _ = z + x - y := by abel
          exact hw_eq ▸ hw,
        fun hzx ↦ ⟨z + x - y, hzx, by rw [vadd_eq_add]; abel⟩⟩
    by_cases h : z + x - y ∈ C''.toFinset
    · rw [normalizedIndicator_eq_of_mem h, normalizedIndicator_eq_of_mem (hmem.mpr h),
        Finset.card_vadd_finset]
    · rw [normalizedIndicator_eq_zero_of_notMem h,
        normalizedIndicator_eq_zero_of_notMem (fun h' ↦ h (hmem.mp h'))]
  rwa [← hψ_shift]

end DecouplingAndUnbalancing

end Papers.arxiv_2404_07380

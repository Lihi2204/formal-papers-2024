module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Regularity, Doubling, and Change-of-Variables Theory for Chordal Bohr Sets

This module develops the Bohr-set infrastructure for Luka Milićević's paper
*Good bounds for sets lacking skew corners* (`arXiv:2404.07180v1`) in Lean with standard axioms:

1. **Elementary properties of Bohr sets (`BohrSet.carrier_dilate_add_subset`,
   `BohrSet.card_carrier_ge_min`, `BohrSet.card_carrier_ge`, `BohrSet.card_dilate_two_le`,
   `BohrSet.exists_isRegular_dilate`)**: dilated subadditivity `B_δ + B_{δ'} ⊆ B_{δ + δ'}`,
   the discrete pigeonhole size lower bound `|B| ≥ (min 1 (ρ / (2π)))^d N` (hence
   `|B| ≥ (ρ / (2π))^d N` for `ρ ≤ 2π`), the doubling bound `|B_2| ≤ 6^d |B|`, and Bourgain's
   existence of a regular dilate `B_δ` with `δ ∈ [1/2, 1]`.
2. **Linear change of variables on regular Bohr sets (`chVar_basic_complex`, `chVar_basic`,
   `chVar_general_complex`, `chVar_general`, `chVar_single`, `chVar_diff`)**: single-variable and
   multi-variable shift invariance bounds for expectations of bounded complex- and real-valued
   functions over products of regular Bohr sets.
3. **Averaging over translates of narrow subsets (`BohrSet.exists_translate_finAvg_ge`)**:
   existence of a translate `t + S ⊆ B` preserving the expectation of `[0, 1]`-valued functions up
   to `ε` whenever `S ⊆ B_λ` is nonempty, `0 < λ ≤ 1`, and `200 d λ ≤ ε`.

## Main declarations

* `Papers.arxiv_2404_07180.BohrSet.carrier_dilate_add_subset`,
  `Papers.arxiv_2404_07180.BohrSet.mem_dilate_add`,
  `Papers.arxiv_2404_07180.BohrSet.intCast_smul_mem_dilate`
* `Papers.arxiv_2404_07180.BohrSet.card_carrier_ge_min`,
  `Papers.arxiv_2404_07180.BohrSet.card_carrier_ge`,
  `Papers.arxiv_2404_07180.BohrSet.not_card_carrier_ge_unbounded_radius`
* `Papers.arxiv_2404_07180.BohrSet.card_dilate_two_le`,
  `Papers.arxiv_2404_07180.BohrSet.exists_isRegular_dilate`,
  `Papers.arxiv_2404_07180.BohrSet.abs_finAvg_shift_sub_le`
* `Papers.arxiv_2404_07180.chVar_basic_complex`,
  `Papers.arxiv_2404_07180.chVar_basic`,
  `Papers.arxiv_2404_07180.chVar_general_complex`,
  `Papers.arxiv_2404_07180.chVar_general`,
  `Papers.arxiv_2404_07180.chVar_single`,
  `Papers.arxiv_2404_07180.chVar_diff`
* `Papers.arxiv_2404_07180.BohrSet.exists_translate_finAvg_ge`,
  `Papers.arxiv_2404_07180.BohrSet.exists_translate_finAvg_ge_of_le_div`,
  `Papers.arxiv_2404_07180.BohrSet.exists_image_add_finAvg_ge`,
  `Papers.arxiv_2404_07180.BohrSet.not_exists_translate_subset_of_gt_one`

## Source correspondence

* Section 2.1, Lemma 3 (`main.tex` lines 301–308): `BohrSet.carrier_dilate_add_subset`,
  `BohrSet.card_carrier_ge_min`, `BohrSet.card_carrier_ge`, `BohrSet.card_dilate_two_le`,
  `BohrSet.exists_isRegular_dilate`.
* Section 2.1, Lemma 4 (`main.tex` lines 312–331): `chVar_basic_complex`, `chVar_basic`.
* Section 2.1, Lemma 5 (`main.tex` lines 335–353): `chVar_general_complex`, `chVar_general`.
* Section 2.1, Corollary 6 (`main.tex` lines 357–365): `BohrSet.exists_translate_finAvg_ge`.

## Formalization Notes

* In Section 2.1, Lemma 3(ii) (`main.tex` line 304), `|B| ≥ (ρ / (2π))^d N` requires `ρ ≤ 2π`
  (since chordal distances lie in `[0, 2]`, while Definition of Bohr sets allows arbitrary `ρ ≥ 0`);
  `BohrSet.card_carrier_ge_min` proves the unconditional `(min 1 (ρ / (2π)))^d N` bound, and
  `BohrSet.not_card_carrier_ge_unbounded_radius` gives an explicit `ZMod 2` counterexample for
  unbounded `ρ`.
* In Section 2.1, Corollary 6 (`main.tex` lines 357–359), the conclusion `t + S ⊆ B` requires
  `λ ≤ 1` when `ε ≥ 200 d`, witnessed by `BohrSet.not_exists_translate_subset_of_gt_one` on
  `ZMod 5`. Furthermore, the proof in `BohrSet.exists_translate_finAvg_ge` uses only regularity of
  `B` itself rather than assuming `B_{1 - λ}` is regular.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma abs_intCast_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma card_sdiff_cast_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (#(t \ s) : ℝ) = (#t : ℝ) - (#s : ℝ) := by
  have hc := Finset.sum_sdiff h (f := fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  linarith

private lemma singleton_add_eq_image {G : Type*} [Add G] [DecidableEq G] (t : G) (S : Finset G) :
    ({t} + S : Finset G) = S.image (t + ·) := by
  ext x; simp [Finset.mem_add]

/-! ### 1. Elementary Properties of Chordal Bohr Sets -/

namespace BohrSet

section SubadditivityAndSize

variable {N : ℕ} [NeZero N]

/-- Dilated subadditivity
`(B.dilate δ).carrier + (B.dilate δ').carrier ⊆ (B.dilate (δ + δ')).carrier`
for nonnegative dilation factors `0 ≤ δ` and `0 ≤ δ'`. -/
theorem carrier_dilate_add_subset (B : BohrSet N) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    (B.dilate δ).carrier + (B.dilate δ').carrier ⊆ (B.dilate (δ + δ')).carrier := by
  rw [carrier_def, carrier_def, carrier_def, charFreqs_dilate, charFreqs_dilate, charFreqs_dilate,
    radius_dilate_of_nonneg B hδ, radius_dilate_of_nonneg B hδ',
    radius_dilate_of_nonneg B (add_nonneg hδ hδ'), add_mul]
  exact AddChar.add_bohrFinset_subset B.charFreqs (δ * B.radius) (δ' * B.radius)

/-- Elementwise dilated subadditivity: if `x ∈ (B.dilate δ).carrier` and `y ∈ (B.dilate δ').carrier`
with `0 ≤ δ` and `0 ≤ δ'`, then `x + y ∈ (B.dilate (δ + δ')).carrier`. -/
theorem mem_dilate_add (B : BohrSet N) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    {x y : ZMod N} (hx : x ∈ (B.dilate δ).carrier) (hy : y ∈ (B.dilate δ').carrier) :
    x + y ∈ (B.dilate (δ + δ')).carrier :=
  B.carrier_dilate_add_subset hδ hδ' (Finset.add_mem_add hx hy)

/-- Elementwise dilated difference membership: if `x ∈ (B.dilate δ).carrier` and
`y ∈ (B.dilate δ').carrier` with `0 ≤ δ` and `0 ≤ δ'`, then
`x - y ∈ (B.dilate (δ + δ')).carrier`. -/
theorem mem_dilate_sub (B : BohrSet N) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    {x y : ZMod N} (hx : x ∈ (B.dilate δ).carrier) (hy : y ∈ (B.dilate δ').carrier) :
    x - y ∈ (B.dilate (δ + δ')).carrier := by
  rw [sub_eq_add_neg]
  exact B.mem_dilate_add hδ hδ' hx ((B.dilate δ').neg_mem_carrier_iff.mpr hy)

/-- Natural scalar multiples of `x ∈ B.carrier` lie in `(B.dilate n).carrier`. -/
theorem nsmul_mem_dilate (B : BohrSet N) :
    ∀ (n : ℕ) {x : ZMod N}, x ∈ B.carrier → n • x ∈ (B.dilate (n : ℝ)).carrier
  | 0, _, _ => by rw [zero_nsmul]; exact (B.dilate (0 : ℕ)).zero_mem_carrier
  | n + 1, x, hx => by
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one]
    exact B.mem_dilate_add (Nat.cast_nonneg n) zero_le_one (B.nsmul_mem_dilate n hx)
      (by rwa [dilate_one])

/-- Integer scalar multiples of `x ∈ B.carrier` lie in `(B.dilate |(m : ℝ)|).carrier`. -/
theorem intCast_smul_mem_dilate (B : BohrSet N) (m : ℤ) {x : ZMod N} (hx : x ∈ B.carrier) :
    m • x ∈ (B.dilate |(m : ℝ)|).carrier := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact B.nsmul_mem_dilate n hx
  · rw [neg_zsmul, natCast_zsmul, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), neg_mem_carrier_iff]
    exact B.nsmul_mem_dilate n hx

/-- Integer scalar multiples of `x ∈ (B.dilate ρ).carrier` (`0 ≤ ρ`) lie in
`(B.dilate (|(m : ℝ)| * ρ)).carrier`. -/
theorem zsmul_mem_dilate_mul (B : BohrSet N) {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℤ) {x : ZMod N}
    (hx : x ∈ (B.dilate ρ).carrier) :
    m • x ∈ (B.dilate (|(m : ℝ)| * ρ)).carrier := by
  rw [← B.dilate_dilate hρ (abs_nonneg (m : ℝ))]
  exact (B.dilate ρ).intCast_smul_mem_dilate m hx

private lemma carrier_eq_univ_of_rank_eq_zero {B : BohrSet N} (hr : B.rank = 0) :
    B.carrier = Finset.univ := by
  have hempty : B.freqs = ∅ := Finset.card_eq_zero.mp hr
  ext x; simp [hempty]

private lemma norm_stdAddChar_intCast_sub_one_le (m : ℤ) :
    ‖(ZMod.stdAddChar (m : ZMod N) : ℂ) - 1‖ ≤ 2 * Real.pi * |(m : ℝ)| / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  rw [ZMod.stdAddChar_coe]
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
  have hexp : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((N : ℕ) : ℂ)) =
      Complex.I * (θ : ℂ) := by simp only [θ]; push_cast; ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, habs2]
  calc
    2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |θ| := by rw [abs_div, habs2]; ring
    _ = 2 * Real.pi * |(m : ℝ)| / (N : ℝ) := by
      simp only [θ, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hNpos]

/-- Unconditional size lower bound for a chordal Bohr set on `ZMod N`:
`(min 1 (B.radius / (2 * π))) ^ B.rank * N ≤ #B.carrier`. -/
theorem card_carrier_ge_min (B : BohrSet N) :
    (min 1 (B.radius / (2 * Real.pi))) ^ B.rank * (N : ℝ) ≤ (#B.carrier : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rcases Nat.eq_zero_or_pos B.rank with hrd0 | hrd
  · rw [hrd0, pow_zero, one_mul, carrier_eq_univ_of_rank_eq_zero hrd0, Finset.card_univ, ZMod.card]
  set α : ℝ := min 1 (B.radius / (2 * Real.pi))
  have hα_nonneg : 0 ≤ α := le_min zero_le_one (div_nonneg B.radius_nonneg Real.two_pi_pos.le)
  have hα_le_one : α ≤ 1 := min_le_left _ _
  rcases hα_nonneg.eq_or_lt with hα0 | hα_pos
  · rw [← hα0, zero_pow hrd.ne', zero_mul]; exact Nat.cast_nonneg _
  set L : ℕ := ⌈α * (N : ℝ)⌉₊
  have hL_le_N : L ≤ N := Nat.ceil_le.mpr (by nlinarith)
  have hαN_le_L : α * (N : ℝ) ≤ L := Nat.le_ceil _
  have hL_sub_lt : (L : ℝ) - 1 < α * (N : ℝ) := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hα_pos.le hNpos.le)]
  let I : Finset (ZMod N) := (Finset.range L).image Nat.cast
  have hI_card : #I = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    rw [← ZMod.val_natCast_of_lt (ha.trans_le hL_le_N),
      ← ZMod.val_natCast_of_lt (hb.trans_le hL_le_N), hab]
  let S : (B.freqs → ZMod N) → Finset (ZMod N) := fun u ↦
    Finset.univ.filter fun x ↦ ∀ r : B.freqs, r.1 * x - u r ∈ I
  have hsum_S : ∑ u : B.freqs → ZMod N, #(S u) = N * L ^ B.rank := by
    simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hfiber : ∀ x : ZMod N,
        (∑ u : B.freqs → ZMod N, if ∀ r : B.freqs, r.1 * x - u r ∈ I then 1 else 0) =
          L ^ B.rank := by
      intro x
      let e : (B.freqs → ZMod N) ≃ (B.freqs → ZMod N) :=
        { toFun := fun u r ↦ r.1 * x - u r
          invFun := fun u r ↦ r.1 * x - u r
          left_inv := fun u ↦ funext fun r ↦ sub_sub_cancel (r.1 * x) (u r)
          right_inv := fun u ↦ funext fun r ↦ sub_sub_cancel (r.1 * x) (u r) }
      have heq := Fintype.sum_equiv e
        (fun u ↦ if ∀ r : B.freqs, r.1 * x - u r ∈ I then 1 else 0)
        (fun v ↦ if ∀ r : B.freqs, v r ∈ I then 1 else 0) (fun _ ↦ rfl)
      have hpi : (Finset.univ.filter fun v : B.freqs → ZMod N ↦ ∀ r : B.freqs, v r ∈ I) =
          Fintype.piFinset (fun _ : B.freqs ↦ I) := by ext v; simp [Fintype.mem_piFinset]
      rw [heq, ← Finset.sum_filter, hpi, Finset.sum_const, smul_eq_mul, mul_one]
      simp [Fintype.card_piFinset, hI_card, rank_def]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hcard_univ : (#(Finset.univ : Finset (B.freqs → ZMod N)) : ℝ) = (N : ℝ) ^ B.rank := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card, rank_def]; push_cast; rfl
  have hsum_ge :
      ∑ _u ∈ (Finset.univ : Finset (B.freqs → ZMod N)), α ^ B.rank * (N : ℝ) ≤
        ∑ u ∈ (Finset.univ : Finset (B.freqs → ZMod N)), (#(S u) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_univ, ← Nat.cast_sum, hsum_S]
    push_cast
    calc
      (N : ℝ) ^ B.rank * (α ^ B.rank * (N : ℝ)) = (α * (N : ℝ)) ^ B.rank * (N : ℝ) := by
        rw [mul_pow]; ring
      _ ≤ (L : ℝ) ^ B.rank * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hαN_le_L _) hNpos.le
      _ = (N : ℝ) * (L : ℝ) ^ B.rank := mul_comm _ _
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_ge
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hu₀))
  have hinj_sub : #(S u₀) ≤ #B.carrier := by
    refine Finset.card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
      (fun _ _ _ _ hab ↦ sub_left_injective hab)
    simp only [Finset.mem_coe, mem_carrier_iff] at hx hx₀ ⊢
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx₀
    intro r hr
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (hx ⟨r, hr⟩)
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.mem_image.mp (hx₀ ⟨r, hr⟩)
    rw [Finset.mem_range] at hj hj₀
    set m : ℤ := (j : ℤ) - (j₀ : ℤ)
    have hrx : r * (x - x₀) = (m : ZMod N) := by
      rw [← show (r * x - u₀ ⟨r, hr⟩) - (r * x₀ - u₀ ⟨r, hr⟩) = r * (x - x₀) by ring,
        ← hj_eq, ← hj₀_eq]
      simp [m]
    have hm_abs : |(m : ℝ)| ≤ (L : ℝ) - 1 := by
      have hj_le : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hj
      have hj₀_le : (j₀ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hj₀
      rw [show (m : ℝ) = (j : ℝ) - (j₀ : ℝ) by simp [m], abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) j₀]
    have hm_le : |(m : ℝ)| ≤ B.radius / (2 * Real.pi) * (N : ℝ) :=
      ((hm_abs.trans_lt hL_sub_lt).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hNpos.le)).le
    rw [hrx]
    calc
      ‖(ZMod.stdAddChar (m : ZMod N) : ℂ) - 1‖ ≤ 2 * Real.pi * |(m : ℝ)| / (N : ℝ) :=
        norm_stdAddChar_intCast_sub_one_le m
      _ ≤ 2 * Real.pi * (B.radius / (2 * Real.pi) * (N : ℝ)) / (N : ℝ) := by gcongr
      _ = B.radius := by field_simp [hNpos.ne', Real.two_pi_pos.ne']
  exact hu₀.trans (Nat.cast_le.mpr hinj_sub)

/-- Size lower bound `(B.radius / (2 * π)) ^ B.rank * N ≤ #B.carrier` for chordal Bohr sets with
`B.radius ≤ 2 * π`. -/
theorem card_carrier_ge (B : BohrSet N) (hρ : B.radius ≤ 2 * Real.pi) :
    (B.radius / (2 * Real.pi)) ^ B.rank * (N : ℝ) ≤ (#B.carrier : ℝ) := by
  simpa only [min_eq_right ((div_le_one Real.two_pi_pos).mpr hρ)] using B.card_carrier_ge_min

/-- Counterexample on `ZMod 2` showing that `B.radius ≤ 2 * π` cannot be dropped from
`BohrSet.card_carrier_ge`: for `B = Bohr({1}, 7)`, `#B.carrier ≤ 2 < (7 / (2 * π)) ^ 1 * 2`. -/
theorem not_card_carrier_ge_unbounded_radius :
    let B : BohrSet 2 := ⟨{1}, 7, by norm_num⟩
    (#B.carrier : ℝ) < (B.radius / (2 * Real.pi)) ^ B.rank * (2 : ℝ) := by
  intro B
  have hcard : (#B.carrier : ℝ) ≤ 2 := by
    have hle : #B.carrier ≤ #(Finset.univ : Finset (ZMod 2)) := Finset.card_le_univ _
    exact_mod_cast hle.trans_eq (by decide : #(Finset.univ : Finset (ZMod 2)) = 2)
  have hrank : B.rank = 1 := by decide
  rw [hrank, show B.radius = 7 from rfl, pow_one,
    show (7 : ℝ) / (2 * Real.pi) * 2 = 7 / Real.pi by ring]
  exact hcard.trans_lt ((lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2]))

end SubadditivityAndSize

/-! ### 2. Doubling Estimate and Existence of Regular Dilates -/

section DoublingAndRegularity

private noncomputable def bin6 (t : ℝ) : Fin 6 :=
  ⟨min 5 ⌊(t + 1) * 3⌋₊, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)⟩

private lemma abs_sub_le_of_bin6_eq {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (heq : bin6 t₁ = bin6 t₂) :
    |t₁ - t₂| ≤ 1 / 3 := by
  set i := (bin6 t₁).1
  have hbin : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (bin6 t).1 = i →
      (i : ℝ) ≤ (t + 1) * 3 ∧ (t + 1) * 3 ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t + 1) * 3 := by linarith [ht.1]
    have htop : (t + 1) * 3 ≤ 6 := by linarith [ht.2]
    dsimp [bin6] at hti
    set n := ⌊(t + 1) * 3⌋₊
    rcases le_total 5 n with hkn | hnk
    · have hi_eq : 5 = i := by simpa [min_eq_left hkn] using hti
      refine ⟨?_, by rw [← hi_eq]; norm_num; linarith⟩
      have hle : ((5 : ℕ) : ℝ) ≤ (t + 1) * 3 := (Nat.cast_le.mpr hkn).trans (Nat.floor_le hnn)
      rwa [hi_eq] at hle
    · have hi_eq : n = i := by simpa [min_eq_right hnk] using hti
      rw [← hi_eq]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exp_I_mul_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul, mul_comm] at h

private lemma norm_sub_one_eq_two_abs_sin_arg {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ = 2 * |Real.sin (z.arg / 2)| := by
  conv_lhs => rw [← exp_I_mul_arg_of_norm_eq_one hz]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num]

private lemma norm_sub_eq_two_abs_sin_arg_sub {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    ‖z₁ - z₂‖ = 2 * |Real.sin ((z₁.arg - z₂.arg) / 2)| := by
  conv_lhs => rw [← exp_I_mul_arg_of_norm_eq_one hz₁, ← exp_I_mul_arg_of_norm_eq_one hz₂]
  have hfact : Complex.exp (Complex.I * (z₁.arg : ℂ)) - Complex.exp (Complex.I * (z₂.arg : ℂ)) =
      Complex.exp (Complex.I * (z₂.arg : ℂ)) *
        (Complex.exp (Complex.I * ((z₁.arg - z₂.arg : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfact, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num]

private lemma abs_sin_eq_sin_abs (u : ℝ) (hu : |u| ≤ Real.pi / 2) :
    |Real.sin u| = Real.sin |u| := by
  have hsin_nn : 0 ≤ Real.sin |u| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [Real.pi_pos])
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0, abs_of_nonneg (by rwa [abs_of_nonneg hu0] at hsin_nn)]
  · rw [abs_of_nonpos hu0] at hsin_nn ⊢
    rw [← neg_neg u, Real.sin_neg (-u), neg_neg, abs_neg, abs_of_nonneg hsin_nn]

private lemma abs_sin_le_sin_of_abs_le {u a : ℝ} (ha : a ≤ Real.pi / 2) (hu : |u| ≤ a) :
    |Real.sin u| ≤ Real.sin a := by
  rw [abs_sin_eq_sin_abs u (hu.trans ha)]
  exact Real.monotoneOn_sin ⟨by linarith [abs_nonneg u, Real.pi_pos], hu.trans ha⟩
    ⟨by linarith [abs_nonneg u, hu, Real.pi_pos], ha⟩ hu

/-- Doubling estimate `#(B.dilate 2).carrier ≤ 6 ^ B.rank * #B.carrier` for every chordal Bohr set
`B` on `ZMod N`. -/
theorem card_dilate_two_le {N : ℕ} [NeZero N] (B : BohrSet N) :
    #(B.dilate 2).carrier ≤ 6 ^ B.rank * #B.carrier := by
  classical
  rcases B.radius_nonneg.eq_or_lt with hρ0 | hρ_pos
  · rw [show B.dilate 2 = B from
      BohrSet.ext rfl (by rw [radius_dilate_of_nonneg B zero_le_two, ← hρ0, mul_zero])]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  set ρ : ℝ := B.radius
  set W : ℝ := if 1 ≤ ρ then Real.pi else 6 * Real.arcsin (ρ / 2)
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have harcsin_lt : ρ < 1 → Real.arcsin (ρ / 2) < Real.pi / 6 := fun h1 ↦ by
    rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.sin_pi_div_six]
    linarith
  have hW_pos : 0 < W := by
    dsimp only [W]; split_ifs with h1
    · exact Real.pi_pos
    · linarith [Real.arcsin_pos.mpr (show 0 < ρ / 2 by linarith)]
  have harg_le_W : ∀ x ∈ (B.dilate 2).carrier, ∀ r ∈ B.freqs,
      |(ZMod.stdAddChar (r * x) : ℂ).arg| ≤ W := by
    intro x hx r hr
    set z : ℂ := ZMod.stdAddChar (r * x)
    have hz : ‖z‖ = 1 := norm_stdAddChar (r * x)
    have hθ_pi : |z.arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.arg_mem_Ioc z).1.le, (Complex.arg_mem_Ioc z).2⟩
    dsimp only [W]; split_ifs with h1
    · exact hθ_pi
    · push Not at h1
      set α : ℝ := Real.arcsin (ρ / 2)
      have hα_pos : 0 < α := Real.arcsin_pos.mpr (by linarith)
      have hα_lt : α < Real.pi / 6 := harcsin_lt h1
      have hsin3α : ρ < Real.sin (3 * α) := by
        rw [Real.sin_three_mul, Real.sin_arcsin (by linarith) (by linarith)]
        nlinarith [show ρ ^ 2 < 1 by nlinarith]
      have hx_mem : ‖z - 1‖ ≤ 2 * ρ := by
        simpa [radius_dilate_of_nonneg B zero_le_two] using (mem_carrier_iff.mp hx) r hr
      rw [norm_sub_one_eq_two_abs_sin_arg hz] at hx_mem
      have habs_div : |z.arg / 2| = |z.arg| / 2 := by rw [abs_div, habs2]
      have hsin_θ : Real.sin (|z.arg| / 2) ≤ ρ := by
        rw [abs_sin_eq_sin_abs (z.arg / 2) (by rw [habs_div]; linarith), habs_div] at hx_mem
        linarith
      have hlt_arg : |z.arg| / 2 < 3 * α := by
        by_contra hge; push Not at hge
        linarith [Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], by linarith⟩ hge, hsin_θ.trans_lt hsin3α]
      linarith
  have hdiff_ρ : ∀ {z₁ z₂ : ℂ}, ‖z₁‖ = 1 → ‖z₂‖ = 1 →
      |z₁.arg - z₂.arg| ≤ W / 3 → ‖z₁ - z₂‖ ≤ ρ := by
    intro z₁ z₂ hz₁ hz₂ hdiff
    rw [norm_sub_eq_two_abs_sin_arg_sub hz₁ hz₂]
    have hhalf : |(z₁.arg - z₂.arg) / 2| ≤ W / 6 := by rw [abs_div, habs2]; linarith
    dsimp only [W] at hhalf; split_ifs at hhalf with h1
    · have hle := abs_sin_le_sin_of_abs_le (by linarith [Real.pi_pos]) hhalf
      rw [Real.sin_pi_div_six] at hle; linarith
    · push Not at h1
      have hα_lt := harcsin_lt h1
      rw [show 6 * Real.arcsin (ρ / 2) / 6 = Real.arcsin (ρ / 2) by ring] at hhalf
      have hle := abs_sin_le_sin_of_abs_le (by linarith [Real.pi_pos]) hhalf
      rw [Real.sin_arcsin (by linarith) (by linarith)] at hle; linarith
  let sig : ZMod N → (B.freqs → Fin 6) := fun x r ↦
    bin6 ((ZMod.stdAddChar (r.1 * x) : ℂ).arg / W)
  rw [Finset.card_eq_sum_card_fiberwise (f := sig) (s := (B.dilate 2).carrier)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  calc
    ∑ c ∈ (Finset.univ : Finset (B.freqs → Fin 6)), #{x ∈ (B.dilate 2).carrier | sig x = c}
      ≤ ∑ _c ∈ (Finset.univ : Finset (B.freqs → Fin 6)), #B.carrier := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rcases ({x ∈ (B.dilate 2).carrier | sig x = c} : Finset (ZMod N)).eq_empty_or_nonempty
          with hemp | ⟨x₀, hx₀⟩
        · simp [hemp]
        · obtain ⟨hx₀_mem, hx₀_sig⟩ := Finset.mem_filter.mp hx₀
          refine Finset.card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
            (fun _ _ _ _ hsub ↦ sub_left_injective hsub)
          simp only [Finset.mem_coe, Finset.mem_filter] at hx
          simp only [Finset.mem_coe, mem_carrier_iff]
          intro r hr
          have hbin_eq : bin6 ((ZMod.stdAddChar (r * x) : ℂ).arg / W) =
              bin6 ((ZMod.stdAddChar (r * x₀) : ℂ).arg / W) :=
            congrFun (hx.2.trans hx₀_sig.symm) ⟨r, hr⟩
          have ht₁ : (ZMod.stdAddChar (r * x) : ℂ).arg / W ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hW_pos, div_le_one hW_pos]
            exact harg_le_W x hx.1 r hr
          have ht₂ : (ZMod.stdAddChar (r * x₀) : ℂ).arg / W ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hW_pos, div_le_one hW_pos]
            exact harg_le_W x₀ hx₀_mem r hr
          have hdiv_diff := abs_sub_le_of_bin6_eq ht₁ ht₂ hbin_eq
          have harg_diff : |(ZMod.stdAddChar (r * x) : ℂ).arg -
              (ZMod.stdAddChar (r * x₀) : ℂ).arg| ≤ W / 3 := by
            rw [← sub_div, abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos] at hdiv_diff; linarith
          have hnorm_eq : ‖(ZMod.stdAddChar (r * (x - x₀)) : ℂ) - 1‖ =
              ‖(ZMod.stdAddChar (r * x) : ℂ) - (ZMod.stdAddChar (r * x₀) : ℂ)‖ := by
            rw [← one_mul ‖(ZMod.stdAddChar (r * (x - x₀)) : ℂ) - 1‖,
              ← norm_stdAddChar (r * x₀), ← norm_mul]
            congr 1
            rw [mul_sub, mul_one, ← ZMod.stdAddChar.map_add_eq_mul]
            congr 2; ring
          rw [hnorm_eq]
          exact hdiff_ρ (norm_stdAddChar _) (norm_stdAddChar _) harg_diff
    _ = 6 ^ B.rank * #B.carrier := by simp [rank_def]

private def evens {ι : Type*} : List ι → List ι
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

private def odds {ι : Type*} (l : List ι) : List ι := evens l.tail

private lemma sum_map_eq_evens_add_odds {ι : Type*} (f : ι → ℝ) :
    ∀ l : List ι, (l.map f).sum = ((evens l).map f).sum + ((odds l).map f).sum
  | [] => by simp [evens, odds]
  | [a] => by simp [evens, odds]
  | a :: b :: rest => by
    have ih1 := sum_map_eq_evens_add_odds f rest
    have ih2 := sum_map_eq_evens_add_odds f (b :: rest)
    simp only [evens, odds, List.tail_cons, List.map_cons, List.sum_cons] at ih1 ih2 ⊢
    linarith

private def SkipChain {ι : Type*} (L R : ι → ℝ) : List ι → Prop
  | [] | [_] | [_, _] => True
  | a :: b :: c :: rest => R a ≤ L c ∧ SkipChain L R (b :: c :: rest)

private lemma SkipChain.tail {ι : Type*} {L R : ι → ℝ} :
    ∀ {l : List ι}, SkipChain L R l → SkipChain L R l.tail
  | [], _ | [_], _ | [_, _], _ => trivial
  | _ :: _ :: _ :: _, h => h.2

private lemma SkipChain.isChain_evens {ι : Type*} {L R : ι → ℝ} :
    ∀ {l : List ι}, SkipChain L R l → (evens l).IsChain (fun i j ↦ R i ≤ L j)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | [_, _], _ => List.isChain_singleton _
  | a :: b :: c :: rest, ⟨hac, hrest⟩ => by
    have ih := SkipChain.isChain_evens hrest.tail
    rcases rest with _ | ⟨_, _⟩
    · exact List.isChain_cons_cons.mpr ⟨hac, List.isChain_singleton _⟩
    · exact List.isChain_cons_cons.mpr ⟨hac, ih⟩

private lemma sum_telescoping_of_isChain_cons {ι : Type*} {g : ℝ → ℝ}
    (hg : Monotone g) (L R : ι → ℝ) {u₁ : ℝ} :
    ∀ (a : ι) (rest : List ι), (a :: rest).IsChain (fun i j ↦ R i ≤ L j) →
      (∀ i ∈ a :: rest, R i ≤ u₁) →
      ((a :: rest).map fun i ↦ g (R i) - g (L i)).sum ≤ g u₁ - g (L a)
  | a, [], _, hmem => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [hg (hmem a (List.mem_cons_self ..))]
  | a, b :: rest, hch, hmem => by
    obtain ⟨hab, hch'⟩ := List.isChain_cons_cons.mp hch
    have ih := sum_telescoping_of_isChain_cons hg L R b rest hch'
      (fun i hi ↦ hmem i (List.mem_cons_of_mem a hi))
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith [hg hab]

private lemma sum_telescoping_of_isChain {ι : Type*} {g : ℝ → ℝ} (hg : Monotone g)
    (L R : ι → ℝ) {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) (l : List ι)
    (hch : l.IsChain (fun i j ↦ R i ≤ L j)) (hbds : ∀ i ∈ l, u₀ ≤ L i ∧ R i ≤ u₁) :
    (l.map fun i ↦ g (R i) - g (L i)).sum ≤ g u₁ - g u₀ := by
  rcases l with _ | ⟨a, rest⟩
  · simp only [List.map_nil, List.sum_nil]; linarith [hg hu]
  · linarith [sum_telescoping_of_isChain_cons hg L R a rest hch (fun i hi ↦ (hbds i hi).2),
      hg (hbds a (List.mem_cons_self ..)).1]

private lemma sum_lengths_gt_of_chain {ι : Type*} (L R : ι → ℝ) {b : ℝ} :
    ∀ (l : List ι) (hl : l ≠ []) (x : ℝ), L (l.head hl) < x → b < R (l.getLast hl) →
      l.IsChain (fun i j ↦ L j < R i) → b - x < (l.map fun i ↦ R i - L i).sum
  | [], hl, _, _, _, _ => absurd rfl hl
  | [i₀], _, x, hL, hR, _ => by
    simp only [List.head_cons, List.getLast_singleton, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hL hR ⊢
    linarith
  | i₀ :: i₁ :: rest, _, x, hL, hR, hch => by
    obtain ⟨h01, hch'⟩ := List.isChain_cons_cons.mp hch
    have ih := sum_lengths_gt_of_chain L R (i₁ :: rest) (List.cons_ne_nil _ _) (R i₀)
      h01 (by simpa using hR) hch'
    simp only [List.head_cons, List.map_cons, List.sum_cons] at hL ih ⊢
    linarith

private lemma exists_greedy_chain {ι : Type*} (L R : ι → ℝ) {b : ℝ} :
    ∀ (n : ℕ) (I : Finset ι), #I ≤ n → ∀ x : ℝ, x ≤ b →
      (∀ y ∈ Set.Icc x b, ∃ i ∈ I, L i < y ∧ y < R i) →
      ∃ (l : List ι) (hl : l ≠ []), (∀ i ∈ l, i ∈ I) ∧ L (l.head hl) < x ∧
        b < R (l.getLast hl) ∧ l.IsChain (fun i j ↦ L j < R i) ∧
        (∀ i ∈ l.tail, x ≤ L i) ∧ SkipChain L R l
  | 0, I, hcard, x, hxb, hcov => by
    obtain ⟨i, hi, _⟩ := hcov x ⟨le_rfl, hxb⟩
    simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hi
  | n + 1, I, hcard, x, hxb, hcov => by
    classical
    let S₀ : Finset ι := I.filter fun i ↦ L i < x ∧ x < R i
    have hS₀ : S₀.Nonempty := by
      obtain ⟨i, hi, hLi, hRi⟩ := hcov x ⟨le_rfl, hxb⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hLi, hRi⟩⟩
    obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S₀ R hS₀
    obtain ⟨hi₀I, hLi₀, hxRi₀⟩ := Finset.mem_filter.mp hi₀S
    rcases lt_or_ge b (R i₀) with hbR | hRb
    · refine ⟨[i₀], List.cons_ne_nil _ _, fun i hi ↦ ?_, hLi₀, hbR,
        List.isChain_singleton _, fun _ hi ↦ by simp at hi, trivial⟩
      exact (List.mem_singleton.mp hi) ▸ hi₀I
    · let I' : Finset ι := I.filter fun i ↦ x ≤ L i
      have hssub : I' ⊂ I := Finset.filter_ssubset.mpr ⟨i₀, hi₀I, not_le.mpr hLi₀⟩
      have hcard' : #I' ≤ n := Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
      have hcov' : ∀ y ∈ Set.Icc (R i₀) b, ∃ i ∈ I', L i < y ∧ y < R i := by
        intro y hy
        obtain ⟨i, hiI, hLi, hRi⟩ := hcov y ⟨hxRi₀.le.trans hy.1, hy.2⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨hiI, ?_⟩, hLi, hRi⟩
        by_contra hlt; push Not at hlt
        have hiS₀ : i ∈ S₀ := Finset.mem_filter.mpr ⟨hiI, hlt, by linarith [hy.1]⟩
        linarith [hmax i hiS₀, hy.1]
      obtain ⟨l', hl', hmem', hhead', hlast', hch', htail', hskip'⟩ :=
        exists_greedy_chain L R n I' hcard' (R i₀) hRb hcov'
      rcases l' with _ | ⟨i₁, tail'⟩
      · exact absurd rfl hl'
      refine ⟨i₀ :: i₁ :: tail', List.cons_ne_nil _ _, ?_, hLi₀, by simpa using hlast',
        List.isChain_cons_cons.mpr ⟨hhead', hch'⟩,
        fun i hi ↦ (Finset.mem_filter.mp (hmem' i hi)).2, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hi₀I
        · exact (Finset.mem_filter.mp (hmem' i hi')).1
      · rcases tail' with _ | ⟨i₂, _⟩
        · trivial
        · exact ⟨htail' i₂ (List.mem_cons_self ..), hskip'⟩

private lemma mul_log_two_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log 2 ≤ Real.log (1 + x) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  rwa [show (1 - x) * 1 + x * 2 = 1 + x by ring] at hconc

/-- Bourgain's regularity lemma: for every chordal Bohr set `B` on `ZMod N`, there exists a
dilation factor `δ ∈ [1/2, 1]` such that `B.dilate δ` is regular. -/
theorem exists_isRegular_dilate {N : ℕ} [NeZero N] (B : BohrSet N) :
    ∃ δ ∈ Set.Icc (1 / 2 : ℝ) 1, (B.dilate δ).IsRegular := by
  classical
  set d : ℕ := B.rank
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [dilate_one, isRegular_def]
    intro δ _ _
    have hd0' : B.rank = 0 := hd0
    rw [hd0', carrier_eq_univ_of_rank_eq_zero hd0,
      carrier_eq_univ_of_rank_eq_zero (by rw [rank_dilate]; exact hd0)]
    simp
  by_contra hnone; push Not at hnone
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos
  let g : ℝ → ℝ := fun u ↦ Real.log (#(B.dilate (Real.exp u)).carrier : ℝ)
  have hg_mono : Monotone g := fun u₁ u₂ hu ↦
    Real.log_le_log (Nat.cast_pos.mpr (B.dilate _).card_carrier_pos)
      (Nat.cast_le.mpr (Finset.card_le_card (B.carrier_dilate_mono (Real.exp_le_exp.mpr hu))))
  have hg_tot : g 0 - g (-Real.log 2) ≤ (d : ℝ) * Real.log 6 := by
    have hexp0 : B.dilate (Real.exp 0) = B := by rw [Real.exp_zero, dilate_one]
    have hexp_neg : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
    have hdil2 : (B.dilate (1 / 2)).dilate 2 = B := by
      rw [B.dilate_dilate (by norm_num) zero_le_two]; norm_num
    have hdouble : (#B.carrier : ℝ) ≤ (6 : ℝ) ^ d * (#(B.dilate (1 / 2)).carrier : ℝ) := by
      have h := (B.dilate (1 / 2)).card_dilate_two_le
      rw [hdil2, rank_dilate] at h; exact_mod_cast h
    have hlog := Real.log_le_log (Nat.cast_pos.mpr B.card_carrier_pos) hdouble
    rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (B.dilate _).card_carrier_pos).ne',
      Real.log_pow] at hlog
    dsimp only [g]; rw [hexp0, hexp_neg]; linarith
  set a : ℝ := -0.86 * Real.log 2
  set b : ℝ := -0.14 * Real.log 2
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hlocal : ∀ u ∈ Set.Icc a b, ∃ L R : ℝ,
      -Real.log 2 ≤ L ∧ L < u ∧ u < R ∧ R ≤ 0 ∧
        8.1 * (d : ℝ) * (R - L) < g R - g L := by
    intro u hu
    let Bu : BohrSet N := B.dilate (Real.exp u)
    have hBu_pos : (0 : ℝ) < #Bu.carrier := Nat.cast_pos.mpr Bu.card_carrier_pos
    have hu_exp : Real.exp u ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, by
        simpa using Real.exp_le_exp.mpr (show u ≤ 0 by dsimp [b] at hu; linarith [hu.2])⟩
      have := Real.exp_le_exp.mpr (show -Real.log 2 ≤ u by dsimp [a] at hu; linarith [hu.1])
      rw [Real.exp_neg, Real.exp_log zero_lt_two] at this; linarith
    have hnotreg := hnone (Real.exp u) hu_exp
    rw [isRegular_def, rank_dilate] at hnotreg; push Not at hnotreg
    obtain ⟨t, ht1, ht12, hviol⟩ := hnotreg
    change ((1 - 12 * (d : ℝ) * |t|) * (#Bu.carrier : ℝ) ≤ (#(Bu.dilate (1 + t)).carrier : ℝ)) →
      (1 + 12 * (d : ℝ) * |t|) * (#Bu.carrier : ℝ) < (#(Bu.dilate (1 + t)).carrier : ℝ) at hviol
    have ht_ne : t ≠ 0 := by rintro rfl; simp [dilate_one] at hviol
    set s : ℝ := |t|
    have hs_pos : 0 < s := abs_pos.mpr ht_ne
    have hs_12 : 12 * (d : ℝ) * s ≤ 1 := ht12
    have hs_le_inv12 : s ≤ 1 / 12 := by nlinarith
    have hds_pos : 0 < (d : ℝ) * s := mul_pos hd_real_pos hs_pos
    have hbase_step : ∃ l r : ℝ,
        l < r ∧ r - l ≤ 1 / 11 ∧ l ≤ u ∧ u ≤ r ∧
          8.2 * (d : ℝ) * (r - l) < g r - g l := by
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have hts : t = -s := by simp [s, abs_of_neg ht_neg]
        have hupper_ok : (#(Bu.dilate (1 + t)).carrier : ℝ) ≤
            (1 + 12 * (d : ℝ) * s) * (#Bu.carrier : ℝ) := by
          have hsub : (Bu.dilate (1 + t)).carrier ⊆ Bu.carrier :=
            (Bu.carrier_dilate_mono (by linarith : 1 + t ≤ 1)).trans_eq (by rw [dilate_one])
          linarith [Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub),
            mul_nonneg (by positivity : 0 ≤ 12 * (d : ℝ) * s) hBu_pos.le]
        have hlt_low : (#(Bu.dilate (1 - s)).carrier : ℝ) <
            (1 - 12 * (d : ℝ) * s) * (#Bu.carrier : ℝ) := by
          by_contra hge; push Not at hge
          rw [show 1 - s = 1 + t by linarith] at hge
          exact not_lt_of_ge hupper_ok (hviol hge)
        set l : ℝ := u + Real.log (1 - s)
        have h1s_pos : 0 < 1 - s := by linarith
        have hexp_l : B.dilate (Real.exp l) = Bu.dilate (1 - s) := by
          dsimp only [Bu]; rw [B.dilate_dilate (Real.exp_pos u).le h1s_pos.le]; congr 1
          rw [Real.exp_add, Real.exp_log h1s_pos, mul_comm]
        have hpos_lhs : (0 : ℝ) < #(Bu.dilate (1 - s)).carrier :=
          Nat.cast_pos.mpr (Bu.dilate (1 - s)).card_carrier_pos
        have h12_pos : 0 < 1 - 12 * (d : ℝ) * s :=
          pos_of_mul_pos_left (hpos_lhs.trans hlt_low) hBu_pos.le
        have hlog_lt := Real.log_lt_log hpos_lhs hlt_low
        rw [Real.log_mul h12_pos.ne' hBu_pos.ne', ← hexp_l] at hlog_lt
        have hlog12 : Real.log (1 - 12 * (d : ℝ) * s) ≤ -12 * (d : ℝ) * s := by
          linarith [Real.log_le_sub_one_of_pos h12_pos]
        have hrl_pos : 0 < u - l := by dsimp [l]; linarith [Real.log_neg h1s_pos (by linarith)]
        have hrl_ub : u - l ≤ 12 / 11 * s := by
          have heq : u - l = Real.log ((1 - s)⁻¹) := by dsimp [l]; rw [Real.log_inv]; ring
          have hinv : (1 - s)⁻¹ - 1 ≤ 12 / 11 * s := by
            rw [show (1 - s)⁻¹ - 1 = s / (1 - s) by field_simp [h1s_pos.ne']; ring,
              div_le_iff₀ h1s_pos]
            nlinarith
          linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h1s_pos)]
        refine ⟨l, u, by linarith, by linarith, by linarith, le_rfl, ?_⟩
        change 8.2 * (d : ℝ) * (u - l) < Real.log (#Bu.carrier : ℝ) -
          Real.log (#(B.dilate (Real.exp l)).carrier : ℝ)
        nlinarith
      · have h1t : 1 + s = 1 + t := by dsimp [s]; rw [abs_of_pos ht_pos]
        have hlow_ok : (1 - 12 * (d : ℝ) * s) * (#Bu.carrier : ℝ) ≤
            (#(Bu.dilate (1 + s)).carrier : ℝ) := by
          have hsub : Bu.carrier ⊆ (Bu.dilate (1 + s)).carrier := by
            have := Bu.carrier_dilate_mono (by linarith : (1 : ℝ) ≤ 1 + s)
            rwa [dilate_one] at this
          have hcard : (#Bu.carrier : ℝ) ≤ (#(Bu.dilate (1 + s)).carrier : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          linarith [mul_nonneg (by positivity : 0 ≤ 12 * (d : ℝ) * s) hBu_pos.le]
        have hgt_up : (1 + 12 * (d : ℝ) * s) * (#Bu.carrier : ℝ) <
            (#(Bu.dilate (1 + s)).carrier : ℝ) := by
          rw [h1t] at hlow_ok ⊢; exact hviol hlow_ok
        set r : ℝ := u + Real.log (1 + s)
        have h1s_pos : 0 < 1 + s := by linarith
        have hexp_r : B.dilate (Real.exp r) = Bu.dilate (1 + s) := by
          dsimp only [Bu]; rw [B.dilate_dilate (Real.exp_pos u).le h1s_pos.le]; congr 1
          rw [Real.exp_add, Real.exp_log h1s_pos, mul_comm]
        have hlog_gt := Real.log_lt_log
          (mul_pos (by positivity : 0 < 1 + 12 * (d : ℝ) * s) hBu_pos) hgt_up
        rw [Real.log_mul (by positivity) hBu_pos.ne', ← hexp_r] at hlog_gt
        have hconc := mul_log_two_le_log_one_add (x := 12 * (d : ℝ) * s) (by positivity) hs_12
        have hrl_pos : 0 < r - u := by
          dsimp [r]; linarith [Real.log_pos (by linarith : 1 < 1 + s)]
        have hrl_ub : r - u ≤ s := by dsimp [r]; linarith [Real.log_le_sub_one_of_pos h1s_pos]
        refine ⟨u, r, by linarith, by linarith, le_rfl, by linarith, ?_⟩
        change 8.2 * (d : ℝ) * (r - u) < Real.log (#(B.dilate (Real.exp r)).carrier : ℝ) -
          Real.log (#Bu.carrier : ℝ)
        nlinarith
    obtain ⟨l, r, hlr, hrl11, hlu, hur, hslope⟩ := hbase_step
    set L : ℝ := l - 0.005 * (r - l)
    set R : ℝ := r + 0.005 * (r - l)
    refine ⟨L, R, by dsimp [L, a] at hu ⊢; linarith [hu.1], by dsimp [L]; linarith,
      by dsimp [R]; linarith, by dsimp [R, b] at hu ⊢; linarith [hu.2], ?_⟩
    have hgL : g L ≤ g l := hg_mono (by dsimp [L]; linarith)
    have hgR : g r ≤ g R := hg_mono (by dsimp [R]; linarith)
    rw [show R - L = 1.01 * (r - l) by dsimp [L, R]; ring]
    nlinarith
  choose Lf Rf hLf_ge hLf_lt hRf_gt hRf_le hLfRf_slope using
    fun (u : Set.Icc a b) ↦ hlocal u.1 u.2
  obtain ⟨I, hI_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun u : Set.Icc a b ↦ Set.Ioo (Lf u) (Rf u)) (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hLf_lt ⟨x, hx⟩, hRf_gt ⟨x, hx⟩⟩)
  have hcov_fin : ∀ y ∈ Set.Icc a b, ∃ u ∈ I, Lf u < y ∧ y < Rf u := fun y hy ↦ by
    simpa only [Set.mem_iUnion, Set.mem_Ioo, exists_prop] using hI_cov hy
  obtain ⟨l, hl, _, hhead, hlast, hch, _, hskip⟩ :=
    exists_greedy_chain Lf Rf #I I le_rfl a hab hcov_fin
  have hlen_gt : b - a < (l.map fun u ↦ Rf u - Lf u).sum :=
    sum_lengths_gt_of_chain Lf Rf l hl a hhead hlast hch
  have hsum_gt : 8.1 * (d : ℝ) * (l.map fun u ↦ Rf u - Lf u).sum <
      (l.map fun u ↦ g (Rf u) - g (Lf u)).sum := by
    have haux : ∀ s : List (Set.Icc a b), s ≠ [] →
        8.1 * (d : ℝ) * (s.map fun u ↦ Rf u - Lf u).sum <
          (s.map fun u ↦ g (Rf u) - g (Lf u)).sum := by
      intro s hs
      induction s with
      | nil => exact absurd rfl hs
      | cons u rest ih =>
        rcases rest with _ | ⟨_, _⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact hLfRf_slope u
        · have ih' := ih (List.cons_ne_nil _ _)
          simp only [List.map_cons, List.sum_cons] at ih' ⊢
          linarith [hLfRf_slope u]
    exact haux l hl
  have hbds_all : ∀ u : Set.Icc a b, -Real.log 2 ≤ Lf u ∧ Rf u ≤ 0 :=
    fun u ↦ ⟨hLf_ge u, hRf_le u⟩
  have hevens_le : ((evens l).map fun u ↦ g (Rf u) - g (Lf u)).sum ≤ g 0 - g (-Real.log 2) :=
    sum_telescoping_of_isChain hg_mono Lf Rf (by linarith) (evens l) hskip.isChain_evens
      (fun u _ ↦ hbds_all u)
  have hodds_le : ((odds l).map fun u ↦ g (Rf u) - g (Lf u)).sum ≤ g 0 - g (-Real.log 2) :=
    sum_telescoping_of_isChain hg_mono Lf Rf (by linarith) (odds l) hskip.tail.isChain_evens
      (fun u _ ↦ hbds_all u)
  have hsum_le : (l.map fun u ↦ g (Rf u) - g (Lf u)).sum ≤ 2 * (d : ℝ) * Real.log 6 := by
    rw [sum_map_eq_evens_add_odds]; linarith
  have hba_eq : b - a = 0.72 * Real.log 2 := by dsimp [a, b]; ring
  have hlog6_lt : Real.log 6 < 1.7918 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_three_lt_d9, hlog2_lt]
  nlinarith

end DoublingAndRegularity

end BohrSet

/-! ### 3. Linear Change of Variables on Regular Bohr Sets -/

section ChangeOfVariables

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    (∏ i ∈ s, p i ≤ 1) ∧ (1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha01 := hp a (Finset.mem_insert_self a s)
    obtain ⟨hprod1, ih'⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
    have hprod0 : 0 ≤ ∏ i ∈ s, p i :=
      Finset.prod_nonneg fun i hi ↦ (hp i (Finset.mem_insert_of_mem hi)).1
    exact ⟨by nlinarith, by nlinarith⟩

private lemma norm_inv_card_mul_sum_le {α : Type*} (S : Finset α) (f : α → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ S, ‖f x‖ ≤ M) :
    ‖(#S : ℂ)⁻¹ * ∑ x ∈ S, f x‖ ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hM]
  have hpos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (#S : ℝ)⁻¹ * ‖∑ x ∈ S, f x‖ ≤ (#S : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le S f) (inv_nonneg.mpr hpos.le)
    _ ≤ (#S : ℝ)⁻¹ * ∑ _x ∈ S, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (inv_nonneg.mpr hpos.le)
    _ = M := by simp [hpos.ne']

private lemma chVar_pointwise_complex {N k d : ℕ} [NeZero N]
    (B : Fin k → BohrSet N) (hreg : ∀ i, (B i).IsRegular) (hrank : ∀ i, (B i).rank ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {y : ZMod N} (hy : ∀ i, y ∈ ((B i).dilate ρ).carrier)
    (ν : Fin k → ℤ) (G : (Fin k → ZMod N) → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) :
    ‖(#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
        ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier), G x -
      (#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
        ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier), G (fun i ↦ x i + ν i • y)‖ ≤
      24 * ρ * (k : ℝ) * (d : ℝ) * (Finset.univ.sup fun i ↦ (ν i).natAbs : ℕ) := by
  classical
  set B_pi := Fintype.piFinset fun i ↦ (B i).carrier
  set K : ℕ := Finset.univ.sup fun i ↦ (ν i).natAbs
  have hrhs_nn : 0 ≤ 24 * ρ * (k : ℝ) * (d : ℝ) * (K : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hfun : (fun x : Fin 0 → ZMod N ↦ G (fun i ↦ x i + ν i • y)) = G :=
      funext fun _ ↦ congrArg G (Subsingleton.elim _ _)
    rw [hfun, sub_self, norm_zero]; exact hrhs_nn
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have hν0 : ∀ i : Fin k, ν i = 0 := fun i ↦ Int.natAbs_eq_zero.mp (Nat.le_zero.mp
      ((Finset.le_sup (f := fun j ↦ (ν j).natAbs) (Finset.mem_univ i)).trans_eq hK0))
    simp only [hν0, zero_smul, add_zero, sub_self, norm_zero]; exact hrhs_nn
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have huniv : ∀ i : Fin k, (B i).carrier = Finset.univ := fun i ↦
      BohrSet.carrier_eq_univ_of_rank_eq_zero (Nat.le_zero.mp (hrank i))
    have hBpi_univ : B_pi = Finset.univ := by ext x; simp [B_pi, huniv]
    have hsum_eq : (∑ x : Fin k → ZMod N, G (fun i ↦ x i + ν i • y)) =
        ∑ x : Fin k → ZMod N, G x :=
      Fintype.sum_equiv (Equiv.addRight (fun i ↦ ν i • y))
        (fun x ↦ G (fun i ↦ x i + ν i • y)) G (fun _ ↦ rfl)
    rw [hBpi_univ, hsum_eq, sub_self, norm_zero]
    exact hrhs_nn
  have htriv_le_two :
      ‖(#B_pi : ℂ)⁻¹ * ∑ x ∈ B_pi, G x -
        (#B_pi : ℂ)⁻¹ * ∑ x ∈ B_pi, G (fun i ↦ x i + ν i • y)‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add
      (norm_inv_card_mul_sum_le B_pi G zero_le_one (fun x _ ↦ hG x))
      (norm_inv_card_mul_sum_le B_pi _ zero_le_one (fun _ _ ↦ hG _))).trans_eq (by norm_num))
  set t : ℝ := (K : ℝ) * ρ
  have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg K) hρ
  rcases lt_or_ge 1 (12 * (d : ℝ) * t) with hbig | hsmall
  · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
    have hle_k : 24 * ρ * 1 * (d : ℝ) * (K : ℝ) ≤ 24 * ρ * (k : ℝ) * (d : ℝ) * (K : ℝ) := by gcongr
    dsimp [t] at hbig; linarith
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos
  have ht_le_one : t ≤ 1 := by nlinarith
  let X_i : Fin k → Finset (ZMod N) := fun i ↦ ((B i).dilate (1 - t)).carrier
  let X : Finset (Fin k → ZMod N) := Fintype.piFinset X_i
  let τ : (Fin k → ZMod N) → (Fin k → ZMod N) := fun x i ↦ x i + ν i • y
  have hτ_inj : Function.Injective τ := fun x₁ x₂ h ↦
    funext fun i ↦ add_right_cancel (congrFun h i)
  have hXi_sub : ∀ i : Fin k, X_i i ⊆ (B i).carrier := fun i ↦
    ((B i).carrier_dilate_mono (by linarith : 1 - t ≤ 1)).trans_eq (by rw [BohrSet.dilate_one])
  have hX_sub : X ⊆ B_pi := fun x hx ↦
    Fintype.mem_piFinset.mpr fun i ↦ hXi_sub i (Fintype.mem_piFinset.mp hx i)
  have hτ_sub : X.image τ ⊆ B_pi := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    have hvy : ν i • y ∈ ((B i).dilate t).carrier := by
      refine (B i).carrier_dilate_mono ?_ ((B i).zsmul_mem_dilate_mul hρ (ν i) (hy i))
      rw [abs_intCast_eq_natAbs]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ (ν j).natAbs) (Finset.mem_univ i))) hρ
    have hmem := (B i).mem_dilate_add (by linarith : 0 ≤ 1 - t) ht_nn (hx i) hvy
    rwa [show 1 - t + t = 1 by ring, BohrSet.dilate_one] at hmem
  have hdiff_sum :
      (∑ x ∈ B_pi, G x) - (∑ x ∈ B_pi, G (τ x)) =
        (∑ x ∈ B_pi \ X.image τ, G x) - (∑ x ∈ B_pi \ X, G (τ x)) := by
    have hs₁ := Finset.sum_sdiff hτ_sub (f := G)
    have hs₂ := Finset.sum_sdiff hX_sub (f := fun x ↦ G (τ x))
    rw [Finset.sum_image hτ_inj.injOn] at hs₁
    linear_combination -hs₁ + hs₂
  have hBpi_pos : (0 : ℝ) < #B_pi :=
    Nat.cast_pos.mpr (Fintype.piFinset_nonempty.mpr fun i ↦ (B i).carrier_nonempty).card_pos
  have hnorm_sdiff :
      ‖(∑ x ∈ B_pi, G x) - (∑ x ∈ B_pi, G (τ x))‖ ≤ 2 * ((#B_pi : ℝ) - (#X : ℝ)) := by
    rw [hdiff_sum]
    have h1 : ‖∑ x ∈ B_pi \ X.image τ, G x‖ ≤ #(B_pi \ X.image τ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ ↦ hG x).trans (by simp))
    have h2 : ‖∑ x ∈ B_pi \ X, G (τ x)‖ ≤ #(B_pi \ X) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ ↦ hG (τ x)).trans (by simp))
    have hc1 : (#(B_pi \ X.image τ) : ℝ) = (#B_pi : ℝ) - (#X : ℝ) := by
      rw [card_sdiff_cast_eq hτ_sub, Finset.card_image_of_injective _ hτ_inj]
    have hc2 : (#(B_pi \ X) : ℝ) = (#B_pi : ℝ) - (#X : ℝ) := card_sdiff_cast_eq hX_sub
    linarith [norm_sub_le (∑ x ∈ B_pi \ X.image τ, G x) (∑ x ∈ B_pi \ X, G (τ x))]
  have hratio : 1 - (#X : ℝ) / (#B_pi : ℝ) ≤ (k : ℝ) * (12 * (d : ℝ) * t) := by
    rw [show (#X : ℝ) = ∏ i : Fin k, (#(X_i i) : ℝ) by simp [X, Fintype.card_piFinset],
      show (#B_pi : ℝ) = ∏ i : Fin k, (#(B i).carrier : ℝ) by simp [B_pi, Fintype.card_piFinset],
      ← Finset.prod_div_distrib]
    let p : Fin k → ℝ := fun i ↦ (#(X_i i) : ℝ) / (#(B i).carrier : ℝ)
    have hp01 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ p i ∧ p i ≤ 1 := fun i _ ↦ by
      have hpos : (0 : ℝ) < #(B i).carrier := Nat.cast_pos.mpr (B i).card_carrier_pos
      exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
        (div_le_one hpos).mpr (Nat.cast_le.mpr (Finset.card_le_card (hXi_sub i)))⟩
    have hp_reg : ∀ i : Fin k, 1 - p i ≤ 12 * (d : ℝ) * t := fun i ↦ by
      have hri : ((B i).rank : ℝ) ≤ d := Nat.cast_le.mpr (hrank i)
      have h12i : 12 * ((B i).rank : ℝ) * |-t| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg ht_nn]; nlinarith
      have hreg_i := (hreg i (-t) (by rwa [abs_neg, abs_of_nonneg ht_nn]) h12i).1
      rw [abs_neg, abs_of_nonneg ht_nn, show 1 + -t = 1 - t by ring] at hreg_i
      have hpos : (0 : ℝ) < #(B i).carrier := Nat.cast_pos.mpr (B i).card_carrier_pos
      have hdiv := (le_div_iff₀ hpos).mpr hreg_i
      dsimp [p, X_i]; nlinarith
    exact (one_sub_prod_le_sum_one_sub Finset.univ p hp01).2.trans
      ((Finset.sum_le_sum fun i _ ↦ hp_reg i).trans_eq (by simp))
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (#B_pi : ℝ)⁻¹ * ‖(∑ x ∈ B_pi, G x) - (∑ x ∈ B_pi, G (τ x))‖
      ≤ (#B_pi : ℝ)⁻¹ * (2 * ((#B_pi : ℝ) - (#X : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm_sdiff (inv_nonneg.mpr hBpi_pos.le)
    _ = 2 * (1 - (#X : ℝ) / (#B_pi : ℝ)) := by field_simp [hBpi_pos.ne']
    _ ≤ 2 * ((k : ℝ) * (12 * (d : ℝ) * t)) := mul_le_mul_of_nonneg_left hratio zero_le_two
    _ = 24 * ρ * (k : ℝ) * (d : ℝ) * (K : ℝ) := by dsimp [t]; ring

private lemma finAvg_piFinset_one {α : Type*} (A : Finset α) (f : α → ℝ) :
    finAvg (Fintype.piFinset fun _ : Fin 1 ↦ A) (fun x ↦ f (x 0)) = finAvg A f := by
  classical
  rw [finAvg_def, finAvg_def]
  have hcard : #(Fintype.piFinset fun _ : Fin 1 ↦ A) = #A := by simp [Fintype.card_piFinset]
  have hsum : (∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ A), f (x 0)) = ∑ a ∈ A, f a :=
    Finset.sum_bij (fun x _ ↦ x 0) (fun x hx ↦ Fintype.mem_piFinset.mp hx 0)
      (fun _ _ _ _ h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h)
      (fun a ha ↦ ⟨fun _ ↦ a, Fintype.mem_piFinset.mpr fun _ ↦ ha, rfl⟩) (fun _ _ ↦ rfl)
  rw [hcard, hsum]

/-- Single-shift regular Bohr expectation bound: for a regular Bohr set `B`, `0 ≤ ρ`,
`s ∈ (B.dilate ρ).carrier`, and `g : ZMod N → ℝ` bounded in absolute value by `1`, shifting by `s`
changes `finAvg B.carrier g` by at most `24 * ρ * B.rank`. -/
theorem BohrSet.abs_finAvg_shift_sub_le {N : ℕ} [NeZero N] (B : BohrSet N) (hreg : B.IsRegular)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {s : ZMod N} (hs : s ∈ (B.dilate ρ).carrier)
    (g : ZMod N → ℝ) (hg : ∀ y, |g y| ≤ 1) :
    |finAvg B.carrier (fun y ↦ g (y + s)) - finAvg B.carrier g| ≤ 24 * ρ * (B.rank : ℝ) := by
  have hc := chVar_pointwise_complex (k := 1) (d := B.rank) (fun _ ↦ B) (fun _ ↦ hreg)
    (fun _ ↦ le_rfl) hρ (fun _ ↦ hs) (fun _ ↦ 1) (fun x ↦ (g (x 0) : ℂ))
    (fun x ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hg (x 0))
  rw [show (Finset.univ.sup fun _ : Fin 1 ↦ (1 : ℤ).natAbs) = 1 by decide] at hc
  have hlhs : |finAvg B.carrier (fun y ↦ g (y + s)) - finAvg B.carrier g| =
      ‖(#(Fintype.piFinset fun _ : Fin 1 ↦ B.carrier) : ℂ)⁻¹ *
          ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ B.carrier), (g (x 0) : ℂ) -
        (#(Fintype.piFinset fun _ : Fin 1 ↦ B.carrier) : ℂ)⁻¹ *
          ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ B.carrier), (g (x 0 + (1 : ℤ) • s) : ℂ)‖ := by
    rw [abs_sub_comm, ← finAvg_piFinset_one B.carrier g,
      ← finAvg_piFinset_one B.carrier (fun y ↦ g (y + s)), ← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    simp only [finAvg_def, one_smul]
    push_cast
    rfl
  rw [hlhs]; push_cast at hc; linarith

/-- Basic linear change-of-variables inequality for complex-valued functions bounded in norm by `1`
over regular chordal Bohr sets `B_0, ..., B_{k-1}` of rank at most `d` and a dummy set
`S ⊆ ⋂_i (B_i)_ρ`. -/
theorem chVar_basic_complex {N k d : ℕ} [NeZero N]
    (B : Fin k → BohrSet N) (hreg : ∀ i, (B i).IsRegular) (hrank : ∀ i, (B i).rank ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {S : Finset (ZMod N)} (hS : ∀ i, S ⊆ ((B i).dilate ρ).carrier)
    (ν : Fin k → ℤ) (F : (Fin k → ZMod N) → ZMod N → ℂ) (hF : ∀ x y, ‖F x y‖ ≤ 1) :
    ‖(#S : ℂ)⁻¹ * ∑ y ∈ S,
        ((#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
          ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier), F x y) -
      (#S : ℂ)⁻¹ * ∑ y ∈ S,
        ((#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
          ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier), F (fun i ↦ x i + ν i • y) y)‖ ≤
      50 * ρ * (k : ℝ) * (d : ℝ) * (Finset.univ.sup fun i ↦ (ν i).natAbs : ℕ) := by
  set K : ℕ := Finset.univ.sup fun i ↦ (ν i).natAbs
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine norm_inv_card_mul_sum_le S _ (by positivity) fun y hy ↦ ?_
  have h24 := chVar_pointwise_complex B hreg hrank hρ (fun i ↦ hS i hy) ν
    (fun x ↦ F x y) (fun x ↦ hF x y)
  linarith [show 0 ≤ ρ * (k : ℝ) * (d : ℝ) * (K : ℝ) by positivity]

/-- Basic linear change-of-variables inequality for real-valued functions bounded in absolute value
by `1` over regular chordal Bohr sets `B_0, ..., B_{k-1}` of rank at most `d` and a dummy set
`S ⊆ ⋂_i (B_i)_ρ`. -/
theorem chVar_basic {N k d : ℕ} [NeZero N]
    (B : Fin k → BohrSet N) (hreg : ∀ i, (B i).IsRegular) (hrank : ∀ i, (B i).rank ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {S : Finset (ZMod N)} (hS : ∀ i, S ⊆ ((B i).dilate ρ).carrier)
    (ν : Fin k → ℤ) (F : (Fin k → ZMod N) → ZMod N → ℝ) (hF : ∀ x y, |F x y| ≤ 1) :
    |finAvg S (fun y ↦ finAvg (Fintype.piFinset fun i ↦ (B i).carrier) (fun x ↦ F x y)) -
      finAvg S (fun y ↦ finAvg (Fintype.piFinset fun i ↦ (B i).carrier)
        (fun x ↦ F (fun i ↦ x i + ν i • y) y))| ≤
      50 * ρ * (k : ℝ) * (d : ℝ) * (Finset.univ.sup fun i ↦ (ν i).natAbs : ℕ) := by
  have hc := chVar_basic_complex B hreg hrank hρ hS ν (fun x y ↦ (F x y : ℂ))
    (fun x y ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hF x y)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine le_of_eq_of_le (congrArg norm ?_) hc
  simp only [finAvg_def]; push_cast; rfl

private lemma piFinset_avg_comm {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℂ) :
    (#A : ℂ)⁻¹ * ∑ a ∈ A, ((#B : ℂ)⁻¹ * ∑ b ∈ B, f a b) =
      (#B : ℂ)⁻¹ * ∑ b ∈ B, ((#A : ℂ)⁻¹ * ∑ a ∈ A, f a b) := by
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_assoc, mul_comm (#A : ℂ)⁻¹, mul_assoc]

private lemma piFinset_cons_avg {α : Type*} {ℓ : ℕ} (Y : Fin (ℓ + 1) → Finset α)
    (g : (Fin (ℓ + 1) → α) → ℂ) :
    (#(Fintype.piFinset Y) : ℂ)⁻¹ * ∑ y ∈ Fintype.piFinset Y, g y =
      (#(Y 0) : ℂ)⁻¹ * ∑ y₀ ∈ Y 0,
        ((#(Fintype.piFinset (Fin.tail Y)) : ℂ)⁻¹ *
          ∑ y' ∈ Fintype.piFinset (Fin.tail Y), g (Fin.cons y₀ y')) := by
  classical
  have hcard : (#(Fintype.piFinset Y) : ℂ) =
      (#(Y 0) : ℂ) * (#(Fintype.piFinset (Fin.tail Y)) : ℂ) := by
    simp [Fintype.card_piFinset, Fin.prod_univ_succ, Fin.tail]
  have hsum : ∑ y ∈ Fintype.piFinset Y, g y =
      ∑ y₀ ∈ Y 0, ∑ y' ∈ Fintype.piFinset (Fin.tail Y), g (Fin.cons y₀ y') := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun y _ ↦ (y 0, Fin.tail y))
      (fun y hy ↦ Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hy 0, Fintype.mem_piFinset.mpr fun j ↦
          Fintype.mem_piFinset.mp hy j.succ⟩)
      (fun _ _ _ _ h ↦ funext fun j ↦ Fin.cases (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2) j)
      (fun p hp ↦ ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr fun j ↦
        Fin.cases (Finset.mem_product.mp hp).1
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) j, by simp⟩)
      (fun _ _ ↦ by simp)
  simp_rw [← Finset.mul_sum]
  rw [hsum, hcard, mul_inv, mul_assoc]

private lemma avg3_perm_321 {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → ℂ) :
    (#A : ℂ)⁻¹ * ∑ a ∈ A, ((#B : ℂ)⁻¹ * ∑ b ∈ B, ((#C : ℂ)⁻¹ * ∑ c ∈ C, f a b c)) =
      (#C : ℂ)⁻¹ * ∑ c ∈ C, ((#B : ℂ)⁻¹ * ∑ b ∈ B, ((#A : ℂ)⁻¹ * ∑ a ∈ A, f a b c)) := by
  simp_rw [piFinset_avg_comm B C]
  rw [piFinset_avg_comm A C]
  exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ piFinset_avg_comm A B fun a b ↦ f a b c)

private lemma avg3_perm_213 {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → ℂ) :
    (#A : ℂ)⁻¹ * ∑ a ∈ A, ((#B : ℂ)⁻¹ * ∑ b ∈ B, ((#C : ℂ)⁻¹ * ∑ c ∈ C, f a b c)) =
      (#B : ℂ)⁻¹ * ∑ b ∈ B, ((#A : ℂ)⁻¹ * ∑ a ∈ A, ((#C : ℂ)⁻¹ * ∑ c ∈ C, f a b c)) :=
  piFinset_avg_comm A B fun a b ↦ (#C : ℂ)⁻¹ * ∑ c ∈ C, f a b c

private lemma avg3_perm_312 {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → ℂ) :
    (#A : ℂ)⁻¹ * ∑ a ∈ A, ((#B : ℂ)⁻¹ * ∑ b ∈ B, ((#C : ℂ)⁻¹ * ∑ c ∈ C, f a b c)) =
      (#C : ℂ)⁻¹ * ∑ c ∈ C, ((#A : ℂ)⁻¹ * ∑ a ∈ A, ((#B : ℂ)⁻¹ * ∑ b ∈ B, f a b c)) := by
  simp_rw [piFinset_avg_comm B C]
  exact piFinset_avg_comm A C fun a c ↦ (#B : ℂ)⁻¹ * ∑ b ∈ B, f a b c

private lemma chVar_multi_dummy_complex {N k d : ℕ} [NeZero N]
    (B : Fin k → BohrSet N) (hreg : ∀ i, (B i).IsRegular) (hrank : ∀ i, (B i).rank ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ {ℓ : ℕ} (Y : Fin ℓ → Finset (ZMod N)) (_hY : ∀ j i, Y j ⊆ ((B i).dilate ρ).carrier)
      (ν : Fin k → Fin ℓ → ℤ) (G : (Fin k → ZMod N) → (Fin ℓ → ZMod N) → ℂ)
      (_hG : ∀ x y, ‖G x y‖ ≤ 1) {M : ℕ} (_hM : ∀ i j, (ν i j).natAbs ≤ M),
      ‖(#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
          ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier),
            ((#(Fintype.piFinset Y) : ℂ)⁻¹ * ∑ y ∈ Fintype.piFinset Y, G x y) -
        (#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
          ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier),
            ((#(Fintype.piFinset Y) : ℂ)⁻¹ * ∑ y ∈ Fintype.piFinset Y,
              G (fun i ↦ x i + ∑ j : Fin ℓ, ν i j • y j) y)‖ ≤
        50 * ρ * (k : ℝ) * (ℓ : ℝ) * (d : ℝ) * (M : ℝ)
  | 0, _, _, _, _, _, _, _ => by simp
  | ℓ + 1, Y, hY, ν, G, hG, M, hM => by
    set B_pi := Fintype.piFinset fun i ↦ (B i).carrier
    set Y' := Fin.tail Y
    set Y'_pi := Fintype.piFinset Y'
    simp_rw [piFinset_cons_avg Y]
    let T₀ : ℂ := (#B_pi : ℂ)⁻¹ * ∑ x ∈ B_pi, ((#(Y 0) : ℂ)⁻¹ * ∑ y₀ ∈ Y 0,
      ((#Y'_pi : ℂ)⁻¹ * ∑ y' ∈ Y'_pi, G x (Fin.cons y₀ y')))
    let T₁ : ℂ := (#B_pi : ℂ)⁻¹ * ∑ x ∈ B_pi, ((#(Y 0) : ℂ)⁻¹ * ∑ y₀ ∈ Y 0,
      ((#Y'_pi : ℂ)⁻¹ * ∑ y' ∈ Y'_pi, G (fun i ↦ x i + ν i 0 • y₀) (Fin.cons y₀ y')))
    let T₂ : ℂ := (#B_pi : ℂ)⁻¹ * ∑ x ∈ B_pi, ((#(Y 0) : ℂ)⁻¹ * ∑ y₀ ∈ Y 0,
      ((#Y'_pi : ℂ)⁻¹ * ∑ y' ∈ Y'_pi,
        G (fun i ↦ x i + ∑ j : Fin (ℓ + 1), ν i j • (Fin.cons y₀ y' : Fin (ℓ + 1) → ZMod N) j)
          (Fin.cons y₀ y')))
    change ‖T₀ - T₂‖ ≤ 50 * ρ * (k : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * (d : ℝ) * (M : ℝ)
    have hstep1 : ‖T₀ - T₁‖ ≤ 50 * ρ * (k : ℝ) * (d : ℝ) * (M : ℝ) := by
      rw [show T₀ = _ from avg3_perm_321 B_pi (Y 0) Y'_pi fun x y₀ y' ↦ G x (Fin.cons y₀ y'),
        show T₁ = _ from avg3_perm_321 B_pi (Y 0) Y'_pi fun x y₀ y' ↦
          G (fun i ↦ x i + ν i 0 • y₀) (Fin.cons y₀ y'),
        ← mul_sub, ← Finset.sum_sub_distrib]
      refine norm_inv_card_mul_sum_le Y'_pi _ (by positivity) fun y' _ ↦ ?_
      have hb := chVar_basic_complex B hreg hrank hρ (hY 0) (fun i ↦ ν i 0)
        (fun x y₀ ↦ G x (Fin.cons y₀ y')) (fun x y₀ ↦ hG x (Fin.cons y₀ y'))
      exact hb.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.sup_le fun i _ ↦ hM i 0)) (by positivity))
    have hstep2 : ‖T₁ - T₂‖ ≤ 50 * ρ * (k : ℝ) * (ℓ : ℝ) * (d : ℝ) * (M : ℝ) := by
      have hT₂ : T₂ = (#(Y 0) : ℂ)⁻¹ * ∑ y₀ ∈ Y 0, ((#B_pi : ℂ)⁻¹ * ∑ x ∈ B_pi,
          ((#Y'_pi : ℂ)⁻¹ * ∑ y' ∈ Y'_pi,
            G (fun i ↦ (x i + ∑ j : Fin ℓ, ν i j.succ • y' j) + ν i 0 • y₀) (Fin.cons y₀ y'))) := by
        refine (avg3_perm_213 B_pi (Y 0) Y'_pi _).trans
          (congrArg _ (Finset.sum_congr rfl fun y₀ _ ↦ congrArg _ (Finset.sum_congr rfl fun x _ ↦
            congrArg _ (Finset.sum_congr rfl fun y' _ ↦ congrArg (G · (Fin.cons y₀ y')) ?_))))
        ext i; rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; abel
      rw [show T₁ = _ from avg3_perm_213 B_pi (Y 0) Y'_pi fun x y₀ y' ↦
          G (fun i ↦ x i + ν i 0 • y₀) (Fin.cons y₀ y'),
        hT₂, ← mul_sub, ← Finset.sum_sub_distrib]
      refine norm_inv_card_mul_sum_le (Y 0) _ (by positivity) fun y₀ _ ↦ ?_
      exact chVar_multi_dummy_complex B hreg hrank hρ Y' (fun j i ↦ hY j.succ i)
        (fun i j ↦ ν i j.succ) (fun x y' ↦ G (fun i ↦ x i + ν i 0 • y₀) (Fin.cons y₀ y'))
        (fun _ _ ↦ hG _ _) (fun i j ↦ hM i j.succ)
    calc
      ‖T₀ - T₂‖ = ‖(T₀ - T₁) + (T₁ - T₂)‖ := by ring_nf
      _ ≤ ‖T₀ - T₁‖ + ‖T₁ - T₂‖ := norm_add_le _ _
      _ ≤ 50 * ρ * (k : ℝ) * (d : ℝ) * (M : ℝ) +
          50 * ρ * (k : ℝ) * (ℓ : ℝ) * (d : ℝ) * (M : ℝ) := add_le_add hstep1 hstep2
      _ = 50 * ρ * (k : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * (d : ℝ) * (M : ℝ) := by push_cast; ring

/-- General multi-variable linear change-of-variables inequality for complex-valued functions
bounded in norm by `1` over regular chordal Bohr sets `B_0, ..., B_{k-1}` of rank at most `d`,
dummy variable sets `Y_0, ..., Y_{ℓ-1} ⊆ ⋂_i (B_i)_ρ`, and auxiliary variable sets
`Z_0, ..., Z_{m-1}`. -/
theorem chVar_general_complex {N k ℓ m d : ℕ} [NeZero N]
    (B : Fin k → BohrSet N) (hreg : ∀ i, (B i).IsRegular) (hrank : ∀ i, (B i).rank ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Y : Fin ℓ → Finset (ZMod N)) (hY : ∀ j i, Y j ⊆ ((B i).dilate ρ).carrier)
    (Z : Fin m → Finset (ZMod N)) (ν : Fin k → Fin ℓ → ℤ)
    (F : (Fin k → ZMod N) → (Fin ℓ → ZMod N) → (Fin m → ZMod N) → ℂ)
    (hF : ∀ x y z, ‖F x y z‖ ≤ 1) :
    ‖(#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
        ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier),
          ((#(Fintype.piFinset Y) : ℂ)⁻¹ * ∑ y ∈ Fintype.piFinset Y,
            ((#(Fintype.piFinset Z) : ℂ)⁻¹ * ∑ z ∈ Fintype.piFinset Z, F x y z)) -
      (#(Fintype.piFinset fun i ↦ (B i).carrier) : ℂ)⁻¹ *
        ∑ x ∈ Fintype.piFinset (fun i ↦ (B i).carrier),
          ((#(Fintype.piFinset Y) : ℂ)⁻¹ * ∑ y ∈ Fintype.piFinset Y,
            ((#(Fintype.piFinset Z) : ℂ)⁻¹ * ∑ z ∈ Fintype.piFinset Z,
              F (fun i ↦ x i + ∑ j : Fin ℓ, ν i j • y j) y z))‖ ≤
      50 * ρ * (k : ℝ) * (ℓ : ℝ) * (d : ℝ) *
        (Finset.univ.sup (fun p : Fin k × Fin ℓ ↦ (ν p.1 p.2).natAbs) : ℕ) := by
  set B_pi := Fintype.piFinset fun i ↦ (B i).carrier
  set Y_pi := Fintype.piFinset Y
  set Z_pi := Fintype.piFinset Z
  rw [avg3_perm_312 B_pi Y_pi Z_pi F,
    avg3_perm_312 B_pi Y_pi Z_pi (fun x y z ↦ F (fun i ↦ x i + ∑ j : Fin ℓ, ν i j • y j) y z),
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine norm_inv_card_mul_sum_le Z_pi _ (by positivity) fun z _ ↦ ?_
  exact chVar_multi_dummy_complex B hreg hrank hρ Y hY ν (fun x y ↦ F x y z)
    (fun x y ↦ hF x y z)
    (fun i j ↦ Finset.le_sup (f := fun p : Fin k × Fin ℓ ↦ (ν p.1 p.2).natAbs)
      (Finset.mem_univ (i, j)))

/-- General multi-variable linear change-of-variables inequality for real-valued functions bounded
in absolute value by `1` over regular chordal Bohr sets `B_0, ..., B_{k-1}` of rank at most `d`,
dummy variable sets `Y_0, ..., Y_{ℓ-1} ⊆ ⋂_i (B_i)_ρ`, and auxiliary variable sets
`Z_0, ..., Z_{m-1}`. -/
theorem chVar_general {N k ℓ m d : ℕ} [NeZero N]
    (B : Fin k → BohrSet N) (hreg : ∀ i, (B i).IsRegular) (hrank : ∀ i, (B i).rank ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Y : Fin ℓ → Finset (ZMod N)) (hY : ∀ j i, Y j ⊆ ((B i).dilate ρ).carrier)
    (Z : Fin m → Finset (ZMod N)) (ν : Fin k → Fin ℓ → ℤ)
    (F : (Fin k → ZMod N) → (Fin ℓ → ZMod N) → (Fin m → ZMod N) → ℝ)
    (hF : ∀ x y z, |F x y z| ≤ 1) :
    |finAvg (Fintype.piFinset fun i ↦ (B i).carrier)
        (fun x ↦ finAvg (Fintype.piFinset Y)
          (fun y ↦ finAvg (Fintype.piFinset Z) (fun z ↦ F x y z))) -
      finAvg (Fintype.piFinset fun i ↦ (B i).carrier)
        (fun x ↦ finAvg (Fintype.piFinset Y)
          (fun y ↦ finAvg (Fintype.piFinset Z)
            (fun z ↦ F (fun i ↦ x i + ∑ j : Fin ℓ, ν i j • y j) y z)))| ≤
      50 * ρ * (k : ℝ) * (ℓ : ℝ) * (d : ℝ) *
        (Finset.univ.sup (fun p : Fin k × Fin ℓ ↦ (ν p.1 p.2).natAbs) : ℕ) := by
  have hc := chVar_general_complex B hreg hrank hρ Y hY Z ν (fun x y z ↦ (F x y z : ℂ))
    (fun x y z ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hF x y z)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine le_of_eq_of_le (congrArg norm ?_) hc
  simp only [finAvg_def]; push_cast; rfl

private lemma finAvg_comm {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℝ) :
    finAvg A (fun a ↦ finAvg B (fun b ↦ f a b)) =
      finAvg B (fun b ↦ finAvg A (fun a ↦ f a b)) := by
  simp only [finAvg_def, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_assoc, mul_comm (#A : ℝ)⁻¹, mul_assoc]

private lemma abs_finAvg_le_of_le {α : Type*} (S : Finset α) (f : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ S, |f x| ≤ M) :
    |finAvg S f| ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hM
  have hpos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  rw [finAvg_def, abs_mul, abs_inv, abs_of_pos hpos]
  calc
    (#S : ℝ)⁻¹ * |∑ x ∈ S, f x| ≤ (#S : ℝ)⁻¹ * ∑ x ∈ S, |f x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (#S : ℝ)⁻¹ * ∑ _x ∈ S, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (inv_nonneg.mpr hpos.le)
    _ = M := by simp [hpos.ne']

/-- Single-Bohr-set, single-dummy-variable change-of-variables specialization: for regular `B`,
`S ⊆ (B.dilate ρ).carrier`, `m : ℤ`, and `|F x y| ≤ 1`,
`|𝔼_{x ∈ B, y ∈ S} F(x, y) - 𝔼_{x ∈ B, y ∈ S} F(x + m • y, y)| ≤ 50 * ρ * B.rank * |m|`. -/
theorem chVar_single {N : ℕ} [NeZero N] (B : BohrSet N) (hreg : B.IsRegular)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {S : Finset (ZMod N)} (hS : S ⊆ (B.dilate ρ).carrier)
    (m : ℤ) (F : ZMod N → ZMod N → ℝ) (hF : ∀ x y, |F x y| ≤ 1) :
    |finAvg B.carrier (fun x ↦ finAvg S (fun y ↦ F x y)) -
      finAvg B.carrier (fun x ↦ finAvg S (fun y ↦ F (x + m • y) y))| ≤
      50 * ρ * (B.rank : ℝ) * |(m : ℝ)| := by
  have hb := chVar_basic (k := 1) (d := B.rank) (fun _ ↦ B) (fun _ ↦ hreg)
    (fun _ ↦ le_rfl) hρ (fun _ ↦ hS) (fun _ ↦ m) (fun x y ↦ F (x 0) y)
    (fun x y ↦ hF (x 0) y)
  have h1 : (fun y ↦ finAvg (Fintype.piFinset fun _ : Fin 1 ↦ B.carrier) (fun x ↦ F (x 0) y)) =
      (fun y ↦ finAvg B.carrier (fun x ↦ F x y)) :=
    funext fun y ↦ finAvg_piFinset_one B.carrier (fun x ↦ F x y)
  have h2 : (fun y ↦ finAvg (Fintype.piFinset fun _ : Fin 1 ↦ B.carrier)
        (fun x ↦ F (x 0 + m • y) y)) =
      (fun y ↦ finAvg B.carrier (fun x ↦ F (x + m • y) y)) :=
    funext fun y ↦ finAvg_piFinset_one B.carrier (fun x ↦ F (x + m • y) y)
  dsimp only at hb
  rw [h1, h2] at hb
  rw [finAvg_comm B.carrier S, finAvg_comm B.carrier S (fun x y ↦ F (x + m • y) y)]
  have hsup : ((Finset.univ.sup fun _ : Fin 1 ↦ m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
    have hs1 : (Finset.univ.sup fun _ : Fin 1 ↦ m.natAbs) = m.natAbs :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin 1 ↦ m.natAbs) (Finset.mem_univ 0))
    rw [hs1, abs_intCast_eq_natAbs]
  rw [hsup] at hb; push_cast at hb; linarith

/-- Difference-shift change-of-variables specialization `x ↦ x + s - t` on a regular Bohr set `B`
with two dummy sets `S₁, S₂ ⊆ (B.dilate ρ).carrier` and `|F x s t| ≤ 1`, bounded by
`100 * ρ * B.rank`. -/
theorem chVar_diff {N : ℕ} [NeZero N] (B : BohrSet N) (hreg : B.IsRegular)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {S₁ S₂ : Finset (ZMod N)}
    (hS₁ : S₁ ⊆ (B.dilate ρ).carrier) (hS₂ : S₂ ⊆ (B.dilate ρ).carrier)
    (F : ZMod N → ZMod N → ZMod N → ℝ) (hF : ∀ x s t, |F x s t| ≤ 1) :
    |finAvg B.carrier (fun x ↦ finAvg S₁ (fun s ↦ finAvg S₂ (fun t ↦ F x s t))) -
      finAvg B.carrier (fun x ↦ finAvg S₁ (fun s ↦ finAvg S₂ (fun t ↦ F (x + s - t) s t)))| ≤
      100 * ρ * (B.rank : ℝ) := by
  let A₀ : ℝ := finAvg B.carrier (fun x ↦ finAvg S₁ (fun s ↦ finAvg S₂ (fun t ↦ F x s t)))
  let A₁ : ℝ := finAvg B.carrier (fun x ↦ finAvg S₁ (fun s ↦ finAvg S₂ (fun t ↦ F (x + s) s t)))
  let A₂ : ℝ :=
    finAvg B.carrier (fun x ↦ finAvg S₁ (fun s ↦ finAvg S₂ (fun t ↦ F (x + s - t) s t)))
  change |A₀ - A₂| ≤ 100 * ρ * (B.rank : ℝ)
  have h1 : |A₀ - A₁| ≤ 50 * ρ * (B.rank : ℝ) := by
    have hs := chVar_single B hreg hρ hS₁ 1 (fun x s ↦ finAvg S₂ (fun t ↦ F x s t))
      (fun x s ↦ abs_finAvg_le_of_le S₂ _ zero_le_one (fun t _ ↦ hF x s t))
    simpa only [one_smul, Int.cast_one, abs_one, mul_one] using hs
  have h2 : |A₁ - A₂| ≤ 50 * ρ * (B.rank : ℝ) := by
    have hA₂ : A₂ = finAvg S₁ (fun s ↦ finAvg B.carrier (fun x ↦ finAvg S₂
        (fun t ↦ F ((x + (-1 : ℤ) • t) + s) s t))) := by
      refine (finAvg_comm B.carrier S₁ _).trans (congrArg (finAvg S₁) (funext fun s ↦
        congrArg (finAvg B.carrier) (funext fun x ↦ congrArg (finAvg S₂) (funext fun t ↦ ?_))))
      congr 1; abel
    rw [show A₁ = _ from finAvg_comm B.carrier S₁ _, hA₂, finAvg_def, finAvg_def, ← mul_sub,
      ← Finset.sum_sub_distrib, ← finAvg_def]
    refine abs_finAvg_le_of_le S₁ _ (by positivity) fun s _ ↦ ?_
    have hs := chVar_single B hreg hρ hS₂ (-1) (fun x t ↦ F (x + s) s t)
      (fun x t ↦ hF (x + s) s t)
    simpa only [Int.cast_neg, Int.cast_one, abs_neg, abs_one, mul_one] using hs
  calc
    |A₀ - A₂| = |(A₀ - A₁) + (A₁ - A₂)| := by ring_nf
    _ ≤ |A₀ - A₁| + |A₁ - A₂| := abs_add_le _ _
    _ ≤ 50 * ρ * (B.rank : ℝ) + 50 * ρ * (B.rank : ℝ) := add_le_add h1 h2
    _ = 100 * ρ * (B.rank : ℝ) := by ring

end ChangeOfVariables

/-! ### 4. Averaging over Translates of Subsets of Small Dilates -/

namespace BohrSet

section TranslateAveraging

private lemma finAvg_singleton_add {N : ℕ} (t : ZMod N) (S : Finset (ZMod N))
    (f : ZMod N → ℝ) :
    finAvg ({t} + S) f = finAvg S (fun y ↦ f (t + y)) := by
  classical
  rw [singleton_add_eq_image, finAvg_def, finAvg_def,
    Finset.card_image_of_injective _ (add_right_injective t),
    Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]

/-- Averaging over translates of narrow subsets: if `B` is a regular Bohr set on `ZMod N`,
`f : ZMod N → ℝ` takes values in `[0, 1]` on `B.carrier` with `finAvg B.carrier f ≥ c`,
`0 < lam ≤ 1`, `0 < ε`, `200 * B.rank * lam ≤ ε`, and `S ⊆ (B.dilate lam).carrier` is nonempty,
then there exists `t : ZMod N` such that `{t} + S ⊆ B.carrier` and
`finAvg ({t} + S) f ≥ c - ε`. -/
theorem exists_translate_finAvg_ge {N : ℕ} [NeZero N] (B : BohrSet N) (hreg : B.IsRegular)
    {f : ZMod N → ℝ} (hf : ∀ x ∈ B.carrier, 0 ≤ f x ∧ f x ≤ 1)
    {c : ℝ} (hc : c ≤ finAvg B.carrier f)
    {lam ε : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hε_pos : 0 < ε)
    (hlam_ε : 200 * (B.rank : ℝ) * lam ≤ ε)
    {S : Finset (ZMod N)} (hS_ne : S.Nonempty) (hS_sub : S ⊆ (B.dilate lam).carrier) :
    ∃ t : ZMod N, ({t} + S : Finset (ZMod N)) ⊆ B.carrier ∧ c - ε ≤ finAvg ({t} + S) f := by
  classical
  set d : ℕ := B.rank
  rcases le_or_gt c ε with hc_le_ε | hε_lt_c
  · have hS_B : S ⊆ B.carrier :=
      hS_sub.trans ((B.carrier_dilate_mono hlam_le).trans_eq (by rw [dilate_one]))
    refine ⟨0, ?_, ?_⟩
    · rw [singleton_add_eq_image, show S.image ((0 : ZMod N) + ·) = S by ext x; simp]
      exact hS_B
    · rw [finAvg_singleton_add, finAvg_def]
      have hnn : 0 ≤ (#S : ℝ)⁻¹ * ∑ y ∈ S, f (0 + y) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun y hy ↦ by simpa using (hf y (hS_B hy)).1)
      linarith
  have hc_pos : 0 < c := hε_pos.trans hε_lt_c
  have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hc_le_one : c ≤ 1 := hc.trans <| by
    rw [finAvg_def]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ (hf x hx).2)
      (inv_nonneg.mpr hB_pos.le)).trans_eq (by simp [hB_pos.ne'])
  have h12_half : 12 * (d : ℝ) * lam ≤ 1 / 2 := by
    linarith [mul_nonneg (Nat.cast_nonneg d) hlam_pos.le, hε_lt_c.trans_le hc_le_one]
  let B₁ : Finset (ZMod N) := (B.dilate (1 - lam)).carrier
  have hB₁_sub_B : B₁ ⊆ B.carrier :=
    (B.carrier_dilate_mono (by linarith : 1 - lam ≤ 1)).trans_eq (by rw [dilate_one])
  have hB₁_ne : B₁.Nonempty := (B.dilate (1 - lam)).carrier_nonempty
  have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁_ne.card_pos
  have hreg_B₁ : (1 - 12 * (d : ℝ) * lam) * (#B.carrier : ℝ) ≤ (#B₁ : ℝ) := by
    have habs : |-lam| = lam := by rw [abs_neg, abs_of_pos hlam_pos]
    have h := (hreg (-lam) (by rwa [habs]) (by rw [habs]; dsimp [d] at h12_half; linarith)).1
    rwa [habs, show 1 + -lam = 1 - lam by ring] at h
  have hB₁_ge_half : (1 / 2 : ℝ) * (#B.carrier : ℝ) ≤ (#B₁ : ℝ) := by nlinarith
  have htrans_sub : ∀ t ∈ B₁, ({t} + S : Finset (ZMod N)) ⊆ B.carrier := by
    intro t ht z hz
    rw [singleton_add_eq_image, Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hmem := B.mem_dilate_add (by linarith : 0 ≤ 1 - lam) hlam_pos.le ht (hS_sub hy)
    rwa [show 1 - lam + lam = 1 by ring, dilate_one] at hmem
  have hy_bound : ∀ y ∈ S, (c - ε) * (#B₁ : ℝ) ≤ ∑ t ∈ B₁, f (t + y) := by
    intro y hy
    let Iy : Finset (ZMod N) := B₁.image (· + y)
    have hIy_sub : Iy ⊆ B.carrier := fun z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact htrans_sub t ht (by rw [singleton_add_eq_image]; exact Finset.mem_image_of_mem _ hy)
    have hsum_split : ∑ x ∈ B.carrier, f x =
        (∑ x ∈ B.carrier \ Iy, f x) + (∑ t ∈ B₁, f (t + y)) := by
      have hs := (Finset.sum_sdiff hIy_sub (f := f)).symm
      rwa [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)] at hs
    have hsdiff_le : ∑ x ∈ B.carrier \ Iy, f x ≤ (#B.carrier : ℝ) - (#B₁ : ℝ) :=
      (Finset.sum_le_sum fun x hx ↦ (hf x (Finset.sdiff_subset hx)).2).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_sdiff_cast_eq hIy_sub]
        dsimp only [Iy]; rw [Finset.card_image_of_injective _ (add_left_injective y)]
    have hsumB_ge : c * (#B.carrier : ℝ) ≤ ∑ x ∈ B.carrier, f x := by
      rw [mul_comm]; exact (le_inv_mul_iff₀ hB_pos).mp (by rwa [← finAvg_def])
    have hc_mul_ge : c * (#B₁ : ℝ) ≤ c * (#B.carrier : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hB₁_sub_B)) hc_pos.le
    have herr_le : (#B.carrier : ℝ) - (#B₁ : ℝ) ≤ ε * (#B₁ : ℝ) := by
      have h2 : 12 * (d : ℝ) * lam * (#B.carrier : ℝ) ≤ 24 * (d : ℝ) * lam * (#B₁ : ℝ) := by
        nlinarith [show 0 ≤ 24 * (d : ℝ) * lam by positivity]
      have h3 : 24 * (d : ℝ) * lam ≤ ε := by linarith [mul_nonneg (Nat.cast_nonneg d) hlam_pos.le]
      exact (by linarith : (#B.carrier : ℝ) - (#B₁ : ℝ) ≤ 12 * (d : ℝ) * lam * (#B.carrier : ℝ))
        |>.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hB₁_pos.le))
    linarith
  have havg_ge : ∑ _t ∈ B₁, (c - ε) ≤ ∑ t ∈ B₁, finAvg ({t} + S) f := by
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
    simp_rw [finAvg_singleton_add, finAvg_def, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    calc
      (#B₁ : ℝ) * (c - ε) = (#S : ℝ)⁻¹ * ∑ _y ∈ S, (c - ε) * (#B₁ : ℝ) := by
        simp [hS_pos.ne', mul_comm]
      _ ≤ (#S : ℝ)⁻¹ * ∑ y ∈ S, ∑ t ∈ B₁, f (t + y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hy_bound) (inv_nonneg.mpr hS_pos.le)
  obtain ⟨t, htB₁, ht_avg⟩ := Finset.exists_le_of_sum_le hB₁_ne havg_ge
  exact ⟨t, htrans_sub t htB₁, ht_avg⟩

/-- Division-form wrapper of `BohrSet.exists_translate_finAvg_ge` for `1 ≤ B.rank` and
`lam ≤ ε / (200 * B.rank)`. -/
theorem exists_translate_finAvg_ge_of_le_div {N : ℕ} [NeZero N] (B : BohrSet N)
    (hreg : B.IsRegular) (hd : 1 ≤ B.rank)
    {f : ZMod N → ℝ} (hf : ∀ x ∈ B.carrier, 0 ≤ f x ∧ f x ≤ 1)
    {c : ℝ} (hc : c ≤ finAvg B.carrier f)
    {lam ε : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hε_pos : 0 < ε)
    (hlam_div : lam ≤ ε / (200 * (B.rank : ℝ)))
    {S : Finset (ZMod N)} (hS_ne : S.Nonempty) (hS_sub : S ⊆ (B.dilate lam).carrier) :
    ∃ t : ZMod N, ({t} + S : Finset (ZMod N)) ⊆ B.carrier ∧ c - ε ≤ finAvg ({t} + S) f := by
  have hpos : (0 : ℝ) < 200 * (B.rank : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  exact B.exists_translate_finAvg_ge hreg hf hc hlam_pos hlam_le hε_pos
    (by linarith [(le_div_iff₀ hpos).mp hlam_div]) hS_ne hS_sub

/-- Image-form wrapper of `BohrSet.exists_translate_finAvg_ge`, producing `S.image (t + ·)`. -/
theorem exists_image_add_finAvg_ge {N : ℕ} [NeZero N] (B : BohrSet N) (hreg : B.IsRegular)
    {f : ZMod N → ℝ} (hf : ∀ x ∈ B.carrier, 0 ≤ f x ∧ f x ≤ 1)
    {c : ℝ} (hc : c ≤ finAvg B.carrier f)
    {lam ε : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hε_pos : 0 < ε)
    (hlam_ε : 200 * (B.rank : ℝ) * lam ≤ ε)
    {S : Finset (ZMod N)} (hS_ne : S.Nonempty) (hS_sub : S ⊆ (B.dilate lam).carrier) :
    ∃ t : ZMod N, S.image (t + ·) ⊆ B.carrier ∧ c - ε ≤ finAvg (S.image (t + ·)) f := by
  obtain ⟨t, hsub, havg⟩ := B.exists_translate_finAvg_ge hreg hf hc hlam_pos hlam_le hε_pos
    hlam_ε hS_ne hS_sub
  rw [singleton_add_eq_image] at hsub havg; exact ⟨t, hsub, havg⟩

private lemma two_mul_sin_pi_div_five_gt : (13 : ℝ) / 12 < 2 * Real.sin (Real.pi / 5) := by
  have hcube := Real.sin_gt_sub_cube (x := Real.pi / 5) (by positivity)
  have hpow : (Real.pi / 5) ^ 3 ≤ (3.15 / 5 : ℝ) ^ 3 := by gcongr; exact Real.pi_lt_d2.le
  linarith [Real.pi_gt_d2]

private lemma norm_stdAddChar_five_gt_of_ne_zero {x : ZMod 5} (hx : x ≠ 0) :
    (13 : ℝ) / 12 < ‖(ZMod.stdAddChar x : ℂ) - 1‖ := by
  have hsin1 := two_mul_sin_pi_div_five_gt
  have hsin2 : 2 * Real.sin (Real.pi / 5) < 2 * Real.sin (2 * Real.pi / 5) := by
    linarith [Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 5 < 2 * Real.pi / 5)]
  have hval : ∀ m : ℤ, ‖(ZMod.stdAddChar (m : ZMod 5) : ℂ) - 1‖ =
      2 * |Real.sin ((m : ℝ) * Real.pi / 5)| := fun m ↦ by
    rw [ZMod.stdAddChar_coe, show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((5 : ℕ) : ℂ)) =
      Complex.I * ((2 * (m : ℝ) * Real.pi / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    congr 3; ring
  have hcases : x = ((1 : ℤ) : ZMod 5) ∨ x = ((2 : ℤ) : ZMod 5) ∨
      x = ((-2 : ℤ) : ZMod 5) ∨ x = ((-1 : ℤ) : ZMod 5) := by revert x hx; decide
  have hpos1 : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos2 : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hval 1, Int.cast_one, one_mul, abs_of_pos hpos1]; exact hsin1
  · rw [hval 2, Int.cast_ofNat, abs_of_pos hpos2]; exact hsin1.trans hsin2
  · rw [hval (-2), Int.cast_neg, Int.cast_ofNat, neg_mul, neg_div, Real.sin_neg, abs_neg,
      abs_of_pos hpos2]; exact hsin1.trans hsin2
  · rw [hval (-1), Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div, Real.sin_neg,
      abs_neg, abs_of_pos hpos1]; exact hsin1

/-- Counterexample on `ZMod 5` showing that `lam ≤ 1` cannot be omitted in
`BohrSet.exists_translate_finAvg_ge`: for `B = Bohr({1}, 1)`, `lam = 2`, `ε = 400`, and
`S = (B.dilate 2).carrier`, `B` is regular of rank `1`, `lam ≤ ε / (200 * B.rank)`, and `S` is
nonempty with `S ⊆ (B.dilate lam).carrier`, yet no translate `{t} + S` is contained in
`B.carrier`. -/
theorem not_exists_translate_subset_of_gt_one :
    let B : BohrSet 5 := ⟨{1}, 1, zero_le_one⟩
    let S : Finset (ZMod 5) := (B.dilate 2).carrier
    B.IsRegular ∧ B.rank = 1 ∧ (2 : ℝ) ≤ 400 / (200 * (B.rank : ℝ)) ∧
      S.Nonempty ∧ S ⊆ (B.dilate 2).carrier ∧
      ¬ ∃ t : ZMod 5, ({t} + S : Finset (ZMod 5)) ⊆ B.carrier := by
  intro B S
  have hrank : B.rank = 1 := by decide
  have hcarrier_le : ∀ {r : ℝ}, 0 ≤ r → r ≤ 13 / 12 →
      AddChar.bohrFinset B.charFreqs r = {0} := fun hr0 hr13 ↦ by
    ext x
    simp only [AddChar.mem_bohrFinset_iff, mem_charFreqs_iff, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h _ ⟨_, _, hψ⟩ ↦ by subst h hψ; simpa using hr0⟩
    by_contra hx0
    have hle := hx (freqCharEmb 1) ⟨1, Finset.mem_singleton_self 1, rfl⟩
    simp only [freqCharEmb_apply, one_mul] at hle
    linarith [norm_stdAddChar_five_gt_of_ne_zero hx0]
  have hB0 : B.carrier = {0} := hcarrier_le zero_le_one (by norm_num)
  have hreg : B.IsRegular := by
    rw [isRegular_def, hrank]; intro δ _ h12; norm_num at h12
    have habs := abs_le.mp (by linarith : |δ| ≤ 1 / 12)
    have hdil0 : (B.dilate (1 + δ)).carrier = {0} := by
      rw [carrier_def, charFreqs_dilate, radius_dilate_of_nonneg B (by linarith)]
      exact hcarrier_le (by dsimp [B]; linarith) (by dsimp [B]; linarith)
    rw [hB0, hdil0]; simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    exact ⟨by linarith [abs_nonneg δ], by linarith [abs_nonneg δ]⟩
  have hS_univ : S = Finset.univ := by
    ext x; simp only [S, mem_carrier_iff, Finset.mem_univ, iff_true]; intro r hr
    rw [Finset.mem_singleton.mp hr, one_mul, radius_dilate_of_nonneg B zero_le_two]
    have hnorm : ‖(ZMod.stdAddChar x : ℂ) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_stdAddChar, norm_one]; norm_num)
    simpa [B] using hnorm
  refine ⟨hreg, hrank, by rw [hrank]; norm_num, (B.dilate 2).carrier_nonempty, Subset.rfl, ?_⟩
  rintro ⟨t, hsub⟩
  have hcard_tS : #({t} + S : Finset (ZMod 5)) = 5 := by
    rw [singleton_add_eq_image, hS_univ,
      Finset.card_image_of_injective _ (add_right_injective t), Finset.card_univ, ZMod.card]
  have hcard_le := Finset.card_le_card hsub
  rw [hcard_tS, hB0, Finset.card_singleton] at hcard_le; omega

end TranslateAveraging

end BohrSet

end Papers.arxiv_2404_07180

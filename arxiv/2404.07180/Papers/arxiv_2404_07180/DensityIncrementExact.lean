module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval

/-!
# Exact Statement of Proposition 11 (`densincprop`)

This module proves the exact unweakened statement of Proposition 11 (`densincprop`, `main.tex`
lines 437–446, with the necessary chordal radius hypothesis `B.radius ≤ 2`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

While `MainTheorem.lean` proves `skewCornerFree_zmod_bound` and `mainthm` directly from the
constructive six-step theorem `density_increment_sub` (whose proof achieves radius lower bound
`B.radius * exp (-d') / (2 * d) ^ d'` on a subset `X' ⊆ X ∩ ({x₀} + B'.carrier)`), here we
upgrade `alpha_le_inv_one_add_of_smallness` and `mainthm` to the exact Proposition 11 statement
`densincprop` with radius lower bound `B.radius * exp (-d') / d ^ 3` directly on
`X ∩ ({x₀} + B'.carrier)`.

## Main declarations

* `Papers.arxiv_2404_07180.densincprop`

## Source correspondence

* Section 3, Proposition 11 (`main.tex` lines 437–446): `densincprop`.

## Formalization Notes

* See `README.md#formalization-notes` and `not_density_increment_unbounded_radius`
  (`DensityIncrement.lean`) for why `B.radius ≤ 2` is necessary in `densincprop`.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

section Proposition11Exact

private lemma chordalLb {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) :
    let m : ℕ := min x.val (N - x.val)
    1 ≤ m ∧ 2 * m ≤ N ∧ (x = (m : ZMod N) ∨ x = -(m : ZMod N)) ∧
      4 * (m : ℝ) / (N : ℝ) ≤ ‖(ZMod.stdAddChar x : ℂ) - 1‖ := by
  intro m
  have hx0 : x.val ≠ 0 := by
    intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
  have hxlt : x.val < N := ZMod.val_lt x
  have hm1 : 1 ≤ m := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hx0, Nat.sub_pos_of_lt hxlt⟩
  have hm2 : 2 * m ≤ N := by dsimp [m]; omega
  have hdisj : x = (m : ZMod N) ∨ x = -(m : ZMod N) := by
    rcases le_or_gt x.val (N - x.val) with hle | hgt
    · left; dsimp [m]; rw [min_eq_left hle, ZMod.natCast_zmod_val]
    · right
      have hx_zmod : x + ((N - x.val : ℕ) : ZMod N) = 0 := by
        have hx_sum : x.val + (N - x.val) = N := Nat.add_sub_cancel' hxlt.le
        calc x + ((N - x.val : ℕ) : ZMod N)
            = ((x.val : ℕ) : ZMod N) + ((N - x.val : ℕ) : ZMod N) := by
              rw [ZMod.natCast_zmod_val]
          _ = ((x.val + (N - x.val) : ℕ) : ZMod N) := by rw [Nat.cast_add]
          _ = (N : ZMod N) := by rw [hx_sum]
          _ = 0 := ZMod.natCast_self N
      dsimp [m]; rw [min_eq_right hgt.le, eq_neg_iff_add_eq_zero]; exact hx_zmod
  have hnorm : ‖(ZMod.stdAddChar x : ℂ) - 1‖ = ‖(ZMod.stdAddChar (m : ZMod N) : ℂ) - 1‖ := by
    rcases hdisj with hx_pos | hx_neg
    · rw [hx_pos]
    · rw [hx_neg]
      have hneg : ZMod.stdAddChar (-(m : ZMod N)) = (ZMod.stdAddChar (m : ZMod N))⁻¹ :=
        AddChar.map_neg_eq_inv _ _
      rw [hneg]
      set z : ℂ := ZMod.stdAddChar (m : ZMod N)
      have hz : ‖z‖ = 1 := by simp [z, ZMod.stdAddChar_apply]
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hz ▸ zero_lt_one)
      rw [show z⁻¹ - 1 = z⁻¹ * (1 - z) by rw [mul_sub, mul_one, inv_mul_cancel₀ hz0],
        norm_mul, norm_inv, hz, inv_one, one_mul, norm_sub_rev]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsin_lb : 4 * (m : ℝ) / (N : ℝ) ≤ ‖(ZMod.stdAddChar (m : ZMod N) : ℂ) - 1‖ := by
    rw [show (m : ZMod N) = ((m : ℤ) : ZMod N) by simp, ZMod.stdAddChar_coe]
    set θ : ℝ := Real.pi * (m : ℝ) / (N : ℝ)
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) / ((N : ℕ) : ℂ) =
        Complex.I * ((2 * θ : ℝ) : ℂ) := by
      simp only [θ, Int.cast_natCast]; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num, show (2 * θ) / 2 = θ by ring]
    have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ_pi : θ ≤ Real.pi / 2 := by
      have hm2R : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm2
      dsimp [θ]; rw [div_le_div_iff₀ hNpos zero_lt_two]; nlinarith [Real.pi_pos]
    have hms := Real.mul_le_sin hθ0 hθ_pi
    have hsin0 : 0 ≤ Real.sin θ := (mul_nonneg (by positivity) hθ0).trans hms
    rw [abs_of_nonneg hsin0]
    calc 4 * (m : ℝ) / (N : ℝ) = 2 * ((2 / Real.pi) * θ) := by
          dsimp [θ]; field_simp [Real.pi_ne_zero, hNpos.ne']; norm_num
      _ ≤ 2 * Real.sin θ := by gcongr
  exact ⟨hm1, hm2, hdisj, hnorm ▸ hsin_lb⟩

private lemma zeroSingletonCase {N : ℕ} [NeZero N] {d d' : ℕ} (C α δ : ℝ) (hC : 1 ≤ C)
    (hC_α : (1 + C⁻¹) * α ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ1 : δ ≤ 1)
    {B B' : BohrSet N} {X : Finset (ZMod N)} {A : Finset (ZMod N × ZMod N)}
    (hA_sub : A ⊆ X ×ˢ B.carrier) (hA_ne : A.Nonempty)
    (hB'_reg : B'.IsRegular) (hB'_sub : B'.carrier ⊆ B.carrier) (hB'_rad : B'.radius ≤ 2)
    (hd'1 : 1 ≤ d') (hd'_ub : (d' : ℝ) ≤ C * (Real.log (2 * α⁻¹)) ^ C * (Real.log (2 * δ⁻¹)) ^ C)
    (hB'_rank : B'.rank ≤ d + d')
    (hB'_rad_lb : B.radius * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 ≤ B'.radius)
    (hB'0 : B'.carrier = {0}) :
    ∃ (B'' : BohrSet N) (d'' : ℕ) (x₀ y₀ : ZMod N),
      B''.IsRegular ∧ B''.carrier ⊆ B.carrier ∧ B''.radius ≤ 2 ∧ 1 ≤ d'' ∧
      (d'' : ℝ) ≤ C * (Real.log (2 * α⁻¹)) ^ C * (Real.log (2 * δ⁻¹)) ^ C ∧
      B''.rank ≤ d + d'' ∧ B.radius * Real.exp (-(d'' : ℝ)) / (d : ℝ) ^ 3 ≤ B''.radius ∧
      (1 + C⁻¹) * α * (#(X ∩ ({x₀} + B''.carrier)) : ℝ) * (#({y₀} + B''.carrier) : ℝ) ≤
        (#(A ∩ ((X ∩ ({x₀} + B''.carrier)) ×ˢ ({y₀} + B''.carrier))) : ℝ) ∧
      C⁻¹ * α ^ C * δ * (#B''.carrier : ℝ) ≤ (#(X ∩ ({x₀} + B''.carrier)) : ℝ) := by
  obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hA_ne
  have hx₀X : x₀ ∈ X := (Finset.mem_product.mp (hA_sub hp₀)).1
  have hx0 : X ∩ ({x₀} + B'.carrier) = {x₀} := by
    rw [hB'0]; ext z; simp [hx₀X]
  have hy0 : ({y₀} + B'.carrier : Finset (ZMod N)) = {y₀} := by
    rw [hB'0]; ext z; simp
  have hA0 : A ∩ ({x₀} ×ˢ {y₀}) = {(x₀, y₀)} := by
    ext p; simp [hp₀]
  refine ⟨B', d', x₀, y₀, hB'_reg, hB'_sub, hB'_rad, hd'1, hd'_ub, hB'_rank, hB'_rad_lb, ?_, ?_⟩
  · rw [hx0, hy0, hA0]; simp only [Finset.card_singleton, Nat.cast_one, mul_one]; exact hC_α
  · rw [hx0, hB'0]; simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have hC0 : 0 < C := zero_lt_one.trans_le hC
    calc C⁻¹ * α ^ C * δ
        ≤ C⁻¹ * α ^ C * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = C⁻¹ * α ^ C := mul_one _
      _ ≤ C⁻¹ * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hα0 hα1 hC0.le) (by positivity)
      _ ≤ 1 := (mul_one C⁻¹).trans_le (inv_le_one_of_one_le₀ hC)

private lemma zeroRadBohrProp {N : ℕ} [NeZero N] (B : BohrSet N) :
    let B0 : BohrSet N := ⟨insert 1 B.freqs, 0, le_rfl⟩
    B0.carrier = {0} ∧ B0.IsRegular ∧ B0.rank ≤ B.rank + 1 := by
  intro B0
  refine ⟨?_, ?_, ?_⟩
  · ext z; constructor
    · intro hz
      have h1 := (BohrSet.mem_carrier_iff.mp hz) 1 (Finset.mem_insert_self _ _)
      change ‖(ZMod.stdAddChar (1 * z) : ℂ) - 1‖ ≤ 0 at h1
      rw [one_mul, norm_le_zero_iff, sub_eq_zero] at h1
      exact Finset.mem_singleton.mpr
        (ZMod.injective_stdAddChar (by simpa [ZMod.stdAddChar_apply] using h1))
    · intro hz; rw [Finset.mem_singleton.mp hz]; exact B0.zero_mem_carrier
  · intro θ _ _
    have hdil : (B0.dilate (1 + θ)).carrier = B0.carrier := by
      rw [BohrSet.carrier_def, BohrSet.charFreqs_dilate,
        show (B0.dilate (1 + θ)).radius = B0.radius from mul_zero _, ← BohrSet.carrier_def]
    rw [hdil]
    have hnn : (0 : ℝ) ≤ #B0.carrier := Nat.cast_nonneg _
    have h12 : 0 ≤ 12 * (B0.rank : ℝ) * |θ| := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  · exact Finset.card_insert_le 1 B.freqs

/-- **Exact Proposition 11 (`main.tex` lines 437–446)**: there exists an
absolute constant `C ≥ 1` such that for any regular Bohr set `B` in `ZMod N` of rank `≤ d` (`d ≥ 1`)
and radius `B.radius ≤ 2`, nonempty `X ⊆ B.carrier`, and nonempty skew-corner-free
`A ⊆ X ×ˢ B.carrier` satisfying `9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ #(B.dilate μ₀).carrier`, there exist
regular `B' ⊆ B` of rank `≤ d + d'` (`1 ≤ d' ≤ C * (log (2 * α⁻¹)) ^ C * (log (2 * δ⁻¹)) ^ C`) and
radius `≥ B.radius * exp (-d') / d ^ 3`, together with translates `x₀ + B'`, `y₀ + B'`, achieving
density `≥ (1 + C⁻¹) * α` on `(X ∩ ({x₀} + B'.carrier)) ×ˢ ({y₀} + B'.carrier)` and size
`#(X ∩ ({x₀} + B'.carrier)) ≥ C⁻¹ * α ^ C * δ * #B'.carrier`. (See
`not_density_increment_unbounded_radius` for why `B.radius ≤ 2` is necessary.) -/
theorem densincprop :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ} [NeZero N] {d : ℕ}, 1 ≤ d →
        ∀ (B : BohrSet N), B.IsRegular → B.rank ≤ d → B.radius ≤ 2 →
        ∀ {X : Finset (ZMod N)}, X ⊆ B.carrier → X.Nonempty →
        ∀ {A : Finset (ZMod N × ZMod N)}, A ⊆ X ×ˢ B.carrier → A.Nonempty →
        (let δ := (#X : ℝ) / (#B.carrier : ℝ)
         let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
         let μ₀ := (α * δ / (2 * (d : ℝ))) ^ (C * (Real.log (2 * δ⁻¹)) ^ 2)
         9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ₀).carrier : ℝ)) →
        IsSkewCornerFree (A : Set (ZMod N × ZMod N)) →
        let δ := (#X : ℝ) / (#B.carrier : ℝ)
        let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
        ∃ (B' : BohrSet N) (d' : ℕ) (x₀ y₀ : ZMod N),
          B'.IsRegular ∧ B'.carrier ⊆ B.carrier ∧ B'.radius ≤ 2 ∧ 1 ≤ d' ∧
          (d' : ℝ) ≤ C * (Real.log (2 * α⁻¹)) ^ C * (Real.log (2 * δ⁻¹)) ^ C ∧
          B'.rank ≤ d + d' ∧ B.radius * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 ≤ B'.radius ∧
          (1 + C⁻¹) * α * (#(X ∩ ({x₀} + B'.carrier)) : ℝ) * (#({y₀} + B'.carrier) : ℝ) ≤
            (#(A ∩ ((X ∩ ({x₀} + B'.carrier)) ×ˢ ({y₀} + B'.carrier))) : ℝ) ∧
          C⁻¹ * α ^ C * δ * (#B'.carrier : ℝ) ≤ (#(X ∩ ({x₀} + B'.carrier)) : ℝ) := by
  classical
  obtain ⟨c, hc0, hmain⟩ := mainthm
  obtain ⟨C, hC_def⟩ :
      ∃ x : ℝ, x = max densIncConst (max 1000 (max (2 / c) (4 * (10 / c) ^ (1 / c)))) := ⟨_, rfl⟩
  have hC_dens : densIncConst ≤ C := hC_def ▸ le_max_left _ _
  have hC_1000 : 1000 ≤ C := hC_def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := one_le_densIncConst.trans hC_dens
  have hCc2 : 2 ≤ C * c := (div_le_iff₀ hc0).mp
    (hC_def ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC_pow : 10 ≤ c * (C / 4) ^ c := by
    have h4 : (10 / c) ^ (1 / c) ≤ C / 4 := by
      have h1 : 4 * (10 / c) ^ (1 / c) ≤ C :=
        hC_def ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) h4 hc0.le
    rw [one_div, Real.rpow_inv_rpow (by positivity) hc0.ne'] at hpow
    exact (div_le_iff₀' hc0).mp hpow
  refine ⟨C, hC1, ?_⟩
  intro N _ d hd B hB_reg hrank hrad X hX_sub hX_ne A hA_sub hA_ne hsmall hA_free
  dsimp only at hsmall ⊢
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = (#X : ℝ) / (#B.carrier : ℝ) := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ)) := ⟨_, rfl⟩
  rw [← hδ_def, ← hα_def] at hsmall ⊢
  have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
  have hδ0 : 0 < δ := hδ_def ▸ div_pos hX_pos hB_pos
  have hδ1 : δ ≤ 1 :=
    hδ_def ▸ (div_le_one hB_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hX_sub))
  have hα0 : 0 < α := hα_def ▸ div_pos (Nat.cast_pos.mpr hA_ne.card_pos) (mul_pos hX_pos hB_pos)
  have hα1 : α ≤ 1 := hα_def ▸ (div_le_one (mul_pos hX_pos hB_pos)).mpr (by
    have hc := Finset.card_le_card hA_sub; rw [Finset.card_product] at hc; exact_mod_cast hc)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let μ₀C : ℝ := (α * δ / (2 * (d : ℝ))) ^ (C * (Real.log (2 * δ⁻¹)) ^ 2)
  let μ₀D : ℝ := (α * δ / (2 * (d : ℝ))) ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2)
  have hbase_pos : 0 < α * δ / (2 * (d : ℝ)) := by positivity
  have hbase_le1 : α * δ / (2 * (d : ℝ)) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hμ₀_le : μ₀C ≤ μ₀D := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1
    (mul_le_mul_of_nonneg_right hC_dens (sq_nonneg _))
  have hsmallD : 9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ₀D).carrier : ℝ) :=
    hsmall.trans (Nat.cast_le.mpr (Finset.card_le_card (B.carrier_dilate_mono hμ₀_le)))
  have hC_α : (1 + C⁻¹) * α ≤ 1 := by
    have hD_α := alpha_le_inv_one_add_of_smallness hd B hB_reg hrank hrad hX_sub hX_ne hA_sub
      hA_ne (by rwa [← hδ_def, ← hα_def]) hA_free
    dsimp only at hD_α; rw [← hα_def] at hD_α
    have hinv : C⁻¹ ≤ densIncConst⁻¹ := inv_anti₀ densIncConst_pos hC_dens
    have hm := mul_le_mul_of_nonneg_right hinv hα0.le
    linarith only [hD_α, hm]
  obtain ⟨hμ₀D_nn, hμ₀D_sm⟩ := mu0_nonneg_and_small hd hα0 hα1 hδ0 hδ1
  obtain ⟨_, hlog2, huv⟩ := alpha_mul_delta_le_of_isSkewCornerFree B hB_reg hrank hX_sub hX_ne
    hA_sub hA_ne hA_free hμ₀D_nn hμ₀D_sm (by rwa [← hδ_def, ← hα_def])
  rw [← hδ_def, ← hα_def] at huv
  obtain ⟨u, hu_def⟩ : ∃ x : ℝ, x = Real.log (2 * α⁻¹) := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ x : ℝ, x = Real.log (2 * δ⁻¹) := ⟨_, rfl⟩
  rw [← hu_def, ← hv_def] at huv ⊢
  have hu_ge : 11 / 16 ≤ u := hu_def ▸
    hlog2.trans (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hα0).mpr (by linarith only [hα1])))
  have hv_ge : 11 / 16 ≤ v := hv_def ▸
    hlog2.trans (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hδ0).mpr (by linarith only [hδ1])))
  have huv1 : 1 ≤ u * v := huv
  have huv_nn : 0 ≤ u * v := zero_le_one.trans huv1
  have huC : 1 ≤ (u * v) ^ C := Real.one_le_rpow huv1 (zero_le_one.trans hC1)
  have hC_prod : C * (u * v) ^ C = C * u ^ C * v ^ C := by
    rw [Real.mul_rpow (by linarith only [hu_ge]) (by linarith only [hv_ge]), mul_assoc]
  obtain ⟨d', hd'_def⟩ : ∃ n : ℕ, n = ⌊C * u ^ C * v ^ C⌋₊ := ⟨_, rfl⟩
  have hd'_ub : (d' : ℝ) ≤ C * u ^ C * v ^ C := hd'_def ▸ Nat.floor_le (by positivity)
  have hd'_gt : C * u ^ C * v ^ C - 1 < (d' : ℝ) := by
    rw [hd'_def]; linarith only [Nat.lt_floor_add_one (C * u ^ C * v ^ C)]
  have hd'_ge_half : (C / 2) * (u * v) ^ C ≤ (d' : ℝ) := by
    rw [← hC_prod] at hd'_gt
    have h2 : 2 ≤ C * (u * v) ^ C := by nlinarith only [hC_1000, huC]
    linarith only [hd'_gt, h2]
  have h1000 : (1000 : ℝ) ≤ C * u ^ C * v ^ C := by
    rw [← hC_prod]; nlinarith only [hC_1000, huC]
  have hd'_ge1000 : 1000 ≤ d' := hd'_def ▸ Nat.le_floor h1000
  have hd'1 : 1 ≤ d' := by omega
  have hd'_ub_log : (d' : ℝ) ≤ C * Real.log (2 * α⁻¹) ^ C * Real.log (2 * δ⁻¹) ^ C := by
    rw [← hu_def, ← hv_def]; exact hd'_ub
  rcases B.radius_nonneg.eq_or_lt with hrad0 | hrad_pos
  · obtain ⟨hB0_car, hB0_reg, hB0_rk⟩ := zeroRadBohrProp B
    have hB0_rk' : (⟨insert (1 : ZMod N) B.freqs, 0, le_rfl⟩ : BohrSet N).rank ≤ d + d' := by
      have htmp : B.rank + 1 ≤ d + d' := by omega
      exact hB0_rk.trans htmp
    have hres := zeroSingletonCase C α δ hC1 hC_α hα0.le hα1 hδ1 hA_sub hA_ne hB0_reg
      (by rw [hB0_car]; exact Finset.singleton_subset_iff.mpr B.zero_mem_carrier)
      (by norm_num) hd'1 hd'_ub_log hB0_rk'
      (by change B.radius * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 ≤ 0
          rw [← hrad0, zero_mul, zero_div])
      hB0_car
    rwa [← hu_def, ← hv_def] at hres
  obtain ⟨ρ', hρ'_def⟩ : ∃ x : ℝ, x = B.radius * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := hρ'_def ▸ by positivity
  let Bc : BohrSet N := ⟨insert 1 B.freqs, 2 * ρ', by positivity⟩
  obtain ⟨θ, ⟨hθ_lb, hθ_ub⟩, hB'_reg⟩ := Bc.exists_isRegular_dilate
  let B' : BohrSet N := Bc.dilate θ
  have hθ0 : 0 ≤ θ := by linarith only [hθ_lb]
  have hB'_rad_eq : B'.radius = θ * (2 * ρ') := Bc.radius_dilate_of_nonneg hθ0
  have hB'_rad_lb : ρ' ≤ B'.radius := by
    rw [hB'_rad_eq]; nlinarith only [hθ_lb, hρ'0]
  have hB'_rad_ub : B'.radius ≤ 2 * ρ' := by
    rw [hB'_rad_eq]; nlinarith only [hθ_ub, hρ'0]
  have hexp_d'_gt : (1000 : ℝ) < Real.exp (d' : ℝ) := by
    have hd10 : (10 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (by omega : 10 ≤ d')
    have h1 : (2.7 : ℝ) ^ 10 ≤ Real.exp (10 : ℝ) := by
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by positivity) h27 10
        _ = Real.exp ((10 : ℕ) * 1) := (Real.exp_nat_mul 1 10).symm
        _ = Real.exp 10 := by norm_num
    have h2 : (1000 : ℝ) < (2.7 : ℝ) ^ 10 := by norm_num
    exact h2.trans_le (h1.trans (Real.exp_le_exp.mpr hd10))
  have h2ρ'_le : 2 * ρ' ≤ B.radius := by
    rw [hρ'_def]
    have h2e : 2 * Real.exp (-(d' : ℝ)) ≤ 1 := by
      rw [Real.exp_neg]
      have hinv := inv_mul_cancel₀ (Real.exp_pos (d' : ℝ)).ne'
      nlinarith only [hexp_d'_gt, hinv]
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    calc 2 * (B.radius * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3)
        = B.radius * (2 * Real.exp (-(d' : ℝ))) / (d : ℝ) ^ 3 := by ring
      _ ≤ B.radius * 1 / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2e hrad_pos.le) zero_lt_one hd3
      _ = B.radius := by ring
  have hB'_rad2 : B'.radius ≤ 2 := (hB'_rad_ub.trans h2ρ'_le).trans hrad
  have hB'_sub : B'.carrier ⊆ B.carrier := by
    intro z hz
    rw [BohrSet.mem_carrier_iff] at hz ⊢
    intro r hr
    exact (hz r (Finset.mem_insert_of_mem hr)).trans (hB'_rad_ub.trans h2ρ'_le)
  have hB'_rank : B'.rank ≤ d + d' := by
    change #(insert (1 : ZMod N) B.freqs) ≤ d + d'
    have h1 := Finset.card_insert_le (1 : ZMod N) B.freqs
    change #B.freqs ≤ d at hrank; omega
  by_cases hB'0 : B'.carrier = {0}
  · have hres := zeroSingletonCase C α δ hC1 hC_α hα0.le hα1 hδ1 hA_sub hA_ne hB'_reg hB'_sub
      hB'_rad2 hd'1 hd'_ub_log hB'_rank (hρ'_def ▸ hB'_rad_lb) hB'0
    rwa [← hu_def, ← hv_def] at hres
  exfalso
  obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ B'.carrier, x ≠ 0 := by
    by_contra! hzero
    apply hB'0
    ext z
    refine ⟨fun hz ↦ Finset.mem_singleton.mpr (hzero z hz), fun hz ↦ ?_⟩
    rw [Finset.mem_singleton.mp hz]
    exact B'.zero_mem_carrier
  obtain ⟨hm1, _, hx_eq, hchord⟩ := chordalLb hx_ne
  set m : ℕ := min x.val (N - x.val)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hx_norm1 : ‖(ZMod.stdAddChar x : ℂ) - 1‖ ≤ 4 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 := by
    have h1 := (BohrSet.mem_carrier_iff.mp hx_mem) 1 (Finset.mem_insert_self _ _)
    rw [one_mul] at h1
    have h2 : 2 * ρ' ≤ 4 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 := by
      rw [hρ'_def, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hexp0 : 0 ≤ Real.exp (-(d' : ℝ)) := Real.exp_nonneg _
      nlinarith only [hrad, hexp0]
    exact h1.trans (hB'_rad_ub.trans h2)
  have hm_ub : (m : ℝ) ≤ (N : ℝ) * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 := by
    have h1 : 4 * (m : ℝ) / (N : ℝ) ≤ 4 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 :=
      hchord.trans hx_norm1
    rw [div_le_div_iff₀ hN_posR (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h1]
  obtain ⟨L, hL_def⟩ : ∃ n : ℕ, n = ⌊Real.exp (d' : ℝ) / 200⌋₊ := ⟨_, rfl⟩
  have hL_ub : (L : ℝ) ≤ Real.exp (d' : ℝ) / 200 := hL_def ▸ Nat.floor_le (by positivity)
  have hL1_lb : Real.exp (d' : ℝ) / 200 < ((L + 1 : ℕ) : ℝ) := by
    rw [hL_def]; push_cast; exact Nat.lt_floor_add_one _
  have hLm_lt : (L : ℝ) * (m : ℝ) < (N : ℝ) := by
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    calc (L : ℝ) * (m : ℝ)
        ≤ (Real.exp (d' : ℝ) / 200) * ((N : ℝ) * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3) :=
          mul_le_mul hL_ub hm_ub (Nat.cast_nonneg m) (by positivity)
      _ = (N : ℝ) / (200 * (d : ℝ) ^ 3) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos (d' : ℝ)).ne']
      _ < (N : ℝ) := div_lt_self hN_posR (by linarith only [hd3])
  have hx_dil : x ∈ (B.dilate (2 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3)).carrier := by
    rw [BohrSet.mem_carrier_iff, B.radius_dilate_of_nonneg (by positivity)]
    intro r hr
    have h1 := (BohrSet.mem_carrier_iff.mp hx_mem) r (Finset.mem_insert_of_mem hr)
    exact h1.trans (hB'_rad_ub.trans_eq (by rw [hρ'_def]; ring))
  let η : ℝ := 1 / (48 * (d : ℝ))
  have hη0 : 0 ≤ η := by positivity
  have hj_dil : ∀ {j : ℕ}, j ≤ L →
      (j : ℤ) • x ∈ (B.dilate η).carrier := fun {j} hj ↦ by
    have h1 := B.zsmul_mem_dilate_mul (by positivity) (j : ℤ) hx_dil
    have habs : |((j : ℤ) : ℝ)| * (2 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3) ≤ η := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j)]
      have hjL : (j : ℝ) ≤ Real.exp (d' : ℝ) / 200 := (Nat.cast_le.mpr hj).trans hL_ub
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
      calc (j : ℝ) * (2 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3)
          ≤ (Real.exp (d' : ℝ) / 200) * (2 * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hjL (by positivity)
        _ = 1 / (100 * (d : ℝ) ^ 3) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos (d' : ℝ)).ne']; norm_num
        _ ≤ 1 / (48 * (d : ℝ)) := one_div_le_one_div_of_le (by positivity)
            (by nlinarith only [hd1, hd2])
    exact B.carrier_dilate_mono habs h1
  let B_ext : Finset (ZMod N) := (B.dilate (1 + η)).carrier
  have hB_ext_ne : B_ext.Nonempty := (B.dilate (1 + η)).carrier_nonempty
  have hB_ext_card : (#B_ext : ℝ) ≤ (5 / 4 : ℝ) * (#B.carrier : ℝ) := by
    have h12_q : 12 * (B.rank : ℝ) * |η| ≤ 1 / 4 := by
      rw [abs_of_nonneg hη0]
      have hle : (B.rank : ℝ) ≤ d := Nat.cast_le.mpr hrank
      calc 12 * (B.rank : ℝ) * (1 / (48 * (d : ℝ)))
          ≤ 12 * (d : ℝ) * (1 / (48 * (d : ℝ))) := by gcongr
        _ = 1 / 4 := by field_simp [show (d : ℝ) ≠ 0 by linarith only [hd1]]; norm_num
    have h12 : 12 * (B.rank : ℝ) * |η| ≤ 1 := h12_q.trans (by norm_num)
    have hη1 : |η| ≤ 1 := by
      rw [abs_of_nonneg hη0]; dsimp [η]; rw [div_le_one (by positivity)]; linarith only [hd1]
    have hreg := (hB_reg η hη1 h12).2
    calc (#B_ext : ℝ) ≤ (1 + 12 * (B.rank : ℝ) * |η|) * (#B.carrier : ℝ) := hreg
      _ ≤ (1 + 1 / 4) * (#B.carrier : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [h12_q]) hB_pos.le
      _ = (5 / 4 : ℝ) * (#B.carrier : ℝ) := by norm_num
  let I : Finset ℤ := Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ)
  let P : Finset (ℤ × ℤ) := I ×ˢ I
  let S : ZMod N → ZMod N → Finset (ℤ × ℤ) := fun u₀ v₀ ↦
    P.filter fun p ↦ (u₀ + (p.1 - 1) • x, v₀ + (p.2 - 1) • x) ∈ A
  have hI_card : #I = L + 1 := by simp only [I, Int.card_Icc]; omega
  have hP_card : #P = (L + 1) ^ 2 := by rw [Finset.card_product, hI_card, sq]
  have hsub_ext : ∀ {j : ℤ} {z : ZMod N}, z ∈ B.carrier → j ∈ I →
      z - (j - 1) • x ∈ B_ext := fun {j z} hz hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjn : ((j - 1).toNat : ℕ) ≤ L := by omega
    have hjz : ((j - 1).toNat : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
    have hmem : (j - 1) • x ∈ (B.dilate η).carrier := by rw [← hjz]; exact hj_dil hjn
    exact B.mem_dilate_sub zero_le_one hη0 (by rwa [B.dilate_one]) hmem
  have hsum_eq : ∑ w ∈ B_ext ×ˢ B_ext, #(S w.1 w.2) = (L + 1) ^ 2 * #A := by
    have hcard_f : ∀ u₀ v₀ : ZMod N, #(S u₀ v₀) =
        ∑ p ∈ P, if (u₀ + (p.1 - 1) • x, v₀ + (p.2 - 1) • x) ∈ A then (1 : ℕ) else 0 :=
      fun u₀ v₀ ↦ by simp only [S, Finset.card_filter]
    simp_rw [hcard_f]
    rw [Finset.sum_comm]
    have hfiber : ∀ p ∈ P,
        (∑ w ∈ B_ext ×ˢ B_ext,
          if (w.1 + (p.1 - 1) • x, w.2 + (p.2 - 1) • x) ∈ A then (1 : ℕ) else 0) = #A := by
      intro p hp
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      refine Finset.card_bij (fun w _ ↦ (w.1 + (p.1 - 1) • x, w.2 + (p.2 - 1) • x))
        (fun w hw ↦ (Finset.mem_filter.mp hw).2) ?_ ?_
      · intro w₁ _ w₂ _ h
        exact Prod.ext (add_right_cancel (Prod.mk.inj h).1) (add_right_cancel (Prod.mk.inj h).2)
      · intro q hqA
        obtain ⟨hqX, hqB⟩ := Finset.mem_product.mp (hA_sub hqA)
        refine ⟨(q.1 - (p.1 - 1) • x, q.2 - (p.2 - 1) • x), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hsub_ext (hX_sub hqX) hp1, hsub_ext hqB hp2⟩, ?_⟩, ?_⟩
        · simp [sub_add_cancel, hqA]
        · simp [sub_add_cancel]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hP_card]
  have havg_bound : ∃ w ∈ B_ext ×ˢ B_ext,
      (16 / 25 : ℝ) * α * δ * ((L + 1 : ℕ) : ℝ) ^ 2 ≤ (#(S w.1 w.2) : ℝ) := by
    have hsumR : ∑ w ∈ B_ext ×ˢ B_ext, (#(S w.1 w.2) : ℝ) =
        ((L + 1 : ℕ) : ℝ) ^ 2 * α * δ * (#B.carrier : ℝ) ^ 2 := by
      rw [← Nat.cast_sum, hsum_eq]; push_cast
      have hA_eq : (#A : ℝ) = α * δ * (#B.carrier : ℝ) ^ 2 := by
        have h1 : α * ((#X : ℝ) * (#B.carrier : ℝ)) = (#A : ℝ) :=
          hα_def ▸ div_mul_cancel₀ (#A : ℝ) (mul_ne_zero hX_pos.ne' hB_pos.ne')
        have h2 : δ * (#B.carrier : ℝ) = (#X : ℝ) :=
          hδ_def ▸ div_mul_cancel₀ (#X : ℝ) hB_pos.ne'
        calc (#A : ℝ) = α * ((#X : ℝ) * (#B.carrier : ℝ)) := h1.symm
          _ = α * ((δ * (#B.carrier : ℝ)) * (#B.carrier : ℝ)) := by rw [h2]
          _ = α * δ * (#B.carrier : ℝ) ^ 2 := by ring
      rw [hA_eq]; ring
    have hcard_prod : (#(B_ext ×ˢ B_ext) : ℝ) ≤ (25 / 16 : ℝ) * (#B.carrier : ℝ) ^ 2 := by
      rw [Finset.card_product]; push_cast
      have hnn : (0 : ℝ) ≤ #B_ext := Nat.cast_nonneg _
      nlinarith only [mul_self_le_mul_self hnn hB_ext_card]
    have hconst : ∑ _w ∈ B_ext ×ˢ B_ext, ((16 / 25 : ℝ) * α * δ * ((L + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑ w ∈ B_ext ×ˢ B_ext, (#(S w.1 w.2) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hsumR]
      calc (#(B_ext ×ˢ B_ext) : ℝ) * ((16 / 25 : ℝ) * α * δ * ((L + 1 : ℕ) : ℝ) ^ 2)
          ≤ ((25 / 16 : ℝ) * (#B.carrier : ℝ) ^ 2) *
              ((16 / 25 : ℝ) * α * δ * ((L + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_prod (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) ^ 2 * α * δ * (#B.carrier : ℝ) ^ 2 := by ring
    exact Finset.exists_le_of_sum_le (hB_ext_ne.product hB_ext_ne) hconst
  obtain ⟨⟨u₀, v₀⟩, _, hS_lb⟩ := havg_bound
  have hS_free : IsSkewCornerFree (S u₀ v₀ : Set (ℤ × ℤ)) := by
    rw [isSkewCornerFree_iff]
    intro p₁ p₂ p'₂ a h1 h2 h3
    obtain ⟨hp12P, hA1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
    obtain ⟨_, hA2'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
    obtain ⟨hp1aP, hA3'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h3)
    obtain ⟨hp1_ge, hp1_le⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp12P).1
    obtain ⟨hp1a_ge, hp1a_le⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp1aP).1
    have ha_le : a.natAbs ≤ L := by omega
    have hA2 : (u₀ + (p₁ - 1) • x, (v₀ + (p₂ - 1) • x) + a • x) ∈ A := by
      have heq : (v₀ + (p₂ - 1) • x) + a • x = v₀ + (p₂ + a - 1) • x := by
        rw [show (p₂ + a - 1 : ℤ) = (p₂ - 1) + a by ring, add_zsmul, add_assoc]
      rw [heq]; exact hA2'
    have hA3 : ((u₀ + (p₁ - 1) • x) + a • x, v₀ + (p'₂ - 1) • x) ∈ A := by
      have heq : (u₀ + (p₁ - 1) • x) + a • x = u₀ + (p₁ + a - 1) • x := by
        rw [show (p₁ + a - 1 : ℤ) = (p₁ - 1) + a by ring, add_zsmul, add_assoc]
      rw [heq]; exact hA3'
    have hax : a • x = 0 := isSkewCornerFree_iff.mp hA_free _ _ _ (a • x) hA1 hA2 hA3
    by_contra ha0
    have hdvd_Z : (N : ℤ) ∣ a * (m : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rcases hx_eq with hxm | hxm
      · simpa [zsmul_eq_mul, hxm, Int.cast_mul] using hax
      · have hax' : -((a * (m : ℤ) : ℤ) : ZMod N) = 0 := by
          simpa [zsmul_eq_mul, hxm, Int.cast_mul, mul_neg] using hax
        exact neg_eq_zero.mp hax'
    have hdvd_N : N ∣ a.natAbs * m := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd_Z
    have hpos : 0 < a.natAbs * m := Nat.mul_pos (Int.natAbs_pos.mpr ha0) hm1
    have hlt_N : a.natAbs * m < N := by
      have : ((a.natAbs * m : ℕ) : ℝ) < (N : ℝ) := by
        push_cast
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha_le) (Nat.cast_nonneg m)).trans_lt
          hLm_lt
      exact_mod_cast this
    exact (Nat.le_of_dvd hpos hdvd_N).not_gt hlt_N
  have hS_main := hmain (L + 1) (S u₀ v₀) (Finset.filter_subset _ _) hS_free
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hS_exp : (16 / 25 : ℝ) * α * δ ≤ Real.exp (-c * (Real.log ((L + 1 : ℕ) : ℝ)) ^ c) :=
    le_of_mul_le_mul_right (hS_lb.trans hS_main) (sq_pos_of_pos hL1_pos)
  have hlog200 : Real.log 200 < 6 := by
    have hexp6 : (200 : ℝ) < Real.exp 6 := by
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (200 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by positivity) h27 6
        _ = Real.exp ((6 : ℕ) * 1) := (Real.exp_nat_mul 1 6).symm
        _ = Real.exp 6 := by norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6
  have hlogL : (C / 4) * (u * v) ^ C ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
    have h1 : (d' : ℝ) - Real.log 200 ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
      have hle := Real.log_le_log (by positivity) hL1_lb.le
      rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hle
    have h2 : (1 / 2 : ℝ) * (d' : ℝ) ≤ (d' : ℝ) - Real.log 200 := by
      have hd1000 : (1000 : ℝ) ≤ d' := by exact_mod_cast hd'_ge1000
      linarith only [hd1000, hlog200]
    linarith only [hd'_ge_half, h1, h2]
  have hpow_uv : 10 * (u * v) ≤ c * (Real.log ((L + 1 : ℕ) : ℝ)) ^ c := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogL hc0.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul huv_nn] at h1
    have h2 : (u * v) ≤ (u * v) ^ (C * c) :=
      (by rw [Real.rpow_one] : u * v = (u * v) ^ (1 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le huv1 (by linarith only [hCc2]))
    have h3 : (10 : ℝ) * (u * v) ≤ c * ((C / 4) ^ c * (u * v) ^ (C * c)) :=
      calc 10 * (u * v) ≤ (c * (C / 4) ^ c) * (u * v) := mul_le_mul_of_nonneg_right hC_pow huv_nn
        _ ≤ (c * (C / 4) ^ c) * (u * v) ^ (C * c) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hc0.le (by positivity))
        _ = c * ((C / 4) ^ c * (u * v) ^ (C * c)) := by ring
    exact h3.trans (mul_le_mul_of_nonneg_left h1 hc0.le)
  have hlog_uv : Real.log (25 / (16 * α * δ)) < 10 * (u * v) := by
    have h1 : 25 / (16 * α * δ) ≤ (2 * α⁻¹) * (2 * δ⁻¹) := by
      rw [show (2 * α⁻¹) * (2 * δ⁻¹) = 4 / (α * δ) by field_simp [hα0.ne', hδ0.ne']; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg hα0.le hδ0.le]
    have h2 : Real.log (25 / (16 * α * δ)) ≤ u + v :=
      (Real.log_le_log (by positivity) h1).trans_eq (by
        rw [Real.log_mul (by positivity) (by positivity), ← hu_def, ← hv_def])
    have h3 : u + v ≤ 4 * (u * v) := by nlinarith only [hu_ge, hv_ge]
    linarith only [h2, h3, huv1]
  have hexp_lt : Real.exp (-c * (Real.log ((L + 1 : ℕ) : ℝ)) ^ c) < (16 / 25 : ℝ) * α * δ := by
    have hlt := Real.exp_lt_exp.mpr (by linarith only [hpow_uv, hlog_uv] :
      -c * (Real.log ((L + 1 : ℕ) : ℝ)) ^ c < -Real.log (25 / (16 * α * δ)))
    rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div,
      show (16 * α * δ) / 25 = (16 / 25 : ℝ) * α * δ by ring] at hlt
  linarith only [hS_exp, hexp_lt]

end Proposition11Exact

end Papers.arxiv_2404_07180

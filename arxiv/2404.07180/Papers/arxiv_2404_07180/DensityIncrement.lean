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

public import Papers.arxiv_2404_07180.DensityIncrementBridge
public import Papers.arxiv_2404_07180.DensityIncrementScaling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Density Increment Proposition for Skew-Corner-Free Sets

This module assembles the constructive six-step density-increment proposition
(`density_increment_sub`, `exists_density_increment_sub_const`, Proposition 11) for Luka
Milićević's paper *Good bounds for sets lacking skew corners* (`arXiv:2404.07180v2`) under
standard Lean axioms, together with its density-cap corollary and the sharpness counterexample for
unbounded Bohr radius (the exact `main.tex:437–446` conclusion with `/ d ^ 3` and
`X ∩ ({x₀} + B'.carrier)` is proved in `DensityIncrementExact.lean` as `densincprop` using
`alpha_le_inv_one_add_of_smallness` and `mainthm`):

1. **`density_increment_sub` & `exists_density_increment_sub_const`**: combines
   `step1_column_dichotomy_tight`, `step1_bohr_regularization`, `step1_translate_regularize`,
   `step2_imbalance_relaxed`, `step3_unbalancing`, `step4_sifting`, `step5_almost_periodicity`,
   `step6_extract_increment`, and `dense_smallness_params` / `final_rank_and_radius_bounds`.
2. **`alpha_le_inv_one_add_of_smallness`**: deduces `(1 + densIncConst⁻¹) * α ≤ 1` whenever the
   Bohr-dilate smallness condition holds.
3. **`not_density_increment_unbounded_radius`**: constructs a Behrend-sphere column-uniformized
   skew-corner-free set in `ZMod (32 ^ 120)` and a rank-`1` regular full-group Bohr set of large
   radius showing that `B.radius ≤ 2` cannot be omitted in the exact Proposition 11 statement.

## Main declarations

* `Papers.arxiv_2404_07180.density_increment_sub`
* `Papers.arxiv_2404_07180.exists_density_increment_sub_const`
* `Papers.arxiv_2404_07180.alpha_le_inv_one_add_of_smallness`
* `Papers.arxiv_2404_07180.not_density_increment_unbounded_radius`

## Source correspondence

* Section 3, Proposition 11 (`main.tex` lines 437–446 and 475–743): `density_increment_sub`,
  `exists_density_increment_sub_const` (and `densincprop` in `DensityIncrementExact.lean`).

## Formalization Notes

* In Section 3, Proposition 11 (`main.tex` lines 437–446), the chordal Bohr radius must satisfy
  `B.radius ≤ 2` (or be capped when invoking almost-periodicity and Behrend spheres):
  `not_density_increment_unbounded_radius` refutes the exact `main.tex:437–446` statement without
  `B.radius ≤ 2` for every `C ≥ 1` using a rank-`1` full-group Bohr set on `ZMod (32 ^ 120)`. In
  the iteration of Theorem 1 (`MainTheorem.lean`), `B₀ = univBohr N` has radius `1 ≤ 2`, and `B'`
  always inherits `B'.radius ≤ 2`.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Full Six-Step Density Increment Proposition -/

section DensityIncrementTheorem

private lemma sAddImg {G : Type*} [Add G] [DecidableEq G] (t : G) (S : Finset G) :
    ({t} + S : Finset G) = S.image (t + ·) := by ext x; simp [Finset.mem_add]

private lemma sAddCard {G : Type*} [AddCommGroup G] [DecidableEq G] (t : G) (S : Finset G) :
    #({t} + S : Finset G) = #S := by
  rw [sAddImg, card_image_of_injective _ (add_right_injective t)]

private lemma neDiv {α : Type*} {S : Finset α} {b : ℝ} (hb : 0 ≤ b) (h : 0 < (#S : ℝ) / b) :
    S.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by
  rcases hb.eq_or_lt with rfl | h0; · simp at h
  · exact (zero_mul b) ▸ (lt_div_iff₀ h0).mp h))

private lemma addSAdd {G : Type*} [AddSemigroup G] [DecidableEq G] {S : Finset G} {t₀ w a : G}
    (ha : a ∈ ({t₀} + S : Finset G)) : w + a ∈ ({w + t₀} + S : Finset G) := by
  rw [sAddImg, mem_image] at ha ⊢; obtain ⟨b, hb, rfl⟩ := ha; exact ⟨b, hb, add_assoc w t₀ b⟩

private lemma univR2 {N : ℕ} [NeZero N] (B : BohrSet N)
    (hρ : 2 ≤ B.radius) : B.carrier = Finset.univ := by
  ext x; simp only [BohrSet.mem_carrier_iff, mem_univ, iff_true]; intro r _
  have h1 : ‖(ZMod.stdAddChar (r * x) : ℂ)‖ = 1 := by simp [ZMod.stdAddChar_apply]
  exact (norm_sub_le _ _).trans (by rw [h1, norm_one]; linarith only [hρ])

/-- **Full six-step density increment proposition** (`main.tex` Section 3, Proposition 11, lines
437–446 and 475–743): for any regular Bohr set `B` in `ZMod N` of rank `≤ d` and radius `≤ 2`,
nonempty `X ⊆ B.carrier`, and nonempty skew-corner-free `A ⊆ X ×ˢ B.carrier` satisfying
`9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ #(B.dilate μ₀).carrier`, there exist regular `B' ⊆ B` with
`B'.radius ≤ 2`, `d' ≥ 1`, `x₀, y₀`, and dense `X' ⊆ X ∩ ({x₀} + B'.carrier)` with relative
density `≥ (1 + densIncConst⁻¹) * α`. -/
theorem density_increment_sub {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B : BohrSet N) (hB_reg : B.IsRegular) (hrank : B.rank ≤ d) (hrad : B.radius ≤ 2)
    {X : Finset (ZMod N)} (hX_sub : X ⊆ B.carrier) (hX_ne : X.Nonempty)
    {A : Finset (ZMod N × ZMod N)} (hA_sub : A ⊆ X ×ˢ B.carrier) (hA_ne : A.Nonempty)
    (hsmall :
      let δ := (#X : ℝ) / (#B.carrier : ℝ); let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
      let μ₀ := (α * δ / (2 * (d : ℝ))) ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2)
      9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ₀).carrier : ℝ))
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N))) :
    let δ := (#X : ℝ) / (#B.carrier : ℝ); let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
    ∃ (B' : BohrSet N) (d' : ℕ) (x₀ y₀ : ZMod N) (X' : Finset (ZMod N)),
      B'.IsRegular ∧ B'.carrier ⊆ B.carrier ∧ B'.radius ≤ 2 ∧ 1 ≤ d' ∧
      (d' : ℝ) ≤ densIncConst * (Real.log (2 * α⁻¹)) ^ densIncConst *
        (Real.log (2 * δ⁻¹)) ^ densIncConst ∧
      B'.rank ≤ d + d' ∧ B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'.radius ∧
      X' ⊆ X ∩ ({x₀} + B'.carrier) ∧
      (1 + densIncConst⁻¹) * α * (#X' : ℝ) * (#({y₀} + B'.carrier) : ℝ) ≤
        (#(A ∩ (X' ×ˢ ({y₀} + B'.carrier))) : ℝ) ∧
      densIncConst⁻¹ * α ^ densIncConst * δ * (#B'.carrier : ℝ) ≤ (#X' : ℝ) := by
  classical
  dsimp only at hsmall ⊢
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = (#X : ℝ) / (#B.carrier : ℝ) := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ)) := ⟨_, rfl⟩
  rw [← hδ_def, ← hα_def] at hsmall ⊢
  have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
  have hδ0 : 0 < δ := hδ_def ▸ div_pos hX_pos hB_pos
  have hδ1 : δ ≤ 1 := hδ_def ▸ (div_le_one hB_pos).mpr (Nat.cast_le.mpr (card_le_card hX_sub))
  have hα0 : 0 < α := hα_def ▸ div_pos (Nat.cast_pos.mpr hA_ne.card_pos) (mul_pos hX_pos hB_pos)
  have hα1 : α ≤ 1 := hα_def ▸ (div_le_one (mul_pos hX_pos hB_pos)).mpr (by
    have hc := card_le_card hA_sub; rw [card_product] at hc; exact_mod_cast hc)
  obtain ⟨hμ₀_nn, hμ₀_small⟩ := mu0_nonneg_and_small hd hα0 hα1 hδ0 hδ1
  obtain ⟨_, hlog2_lb, huv_ge1⟩ := alpha_mul_delta_le_of_isSkewCornerFree B hB_reg hrank hX_sub
    hX_ne hA_sub hA_ne hA_free hμ₀_nn hμ₀_small (by rwa [← hδ_def, ← hα_def])
  rw [← hδ_def, ← hα_def] at huv_ge1
  have hdens_A : (#A : ℝ) = α * ((#X : ℝ) * (#B.carrier : ℝ)) :=
    hα_def ▸ (div_mul_cancel₀ _ (mul_pos hX_pos hB_pos).ne').symm
  rcases step1_column_dichotomy_tight hX_ne B.carrier_nonempty hA_sub hα0 hdens_A with
    ⟨X₁, hX₁_sub, hX₁_card, hX₁_inc⟩ | ⟨X₂, hX₂_sub, hX₂_card, hX₂_col⟩
  · have h0_add : ({(0 : ZMod N)} + B.carrier : Finset (ZMod N)) = B.carrier := by
      rw [sAddImg]; ext x; simp
    have hc_inv : densIncConst⁻¹ ≤ ((2 : ℝ) ^ (-13 : ℤ)) ^ 2 :=
      (densIncConst_inv_le_zpow (k := 26) (by decide)).trans_eq (by norm_num)
    have hlog_ge : ∀ {t : ℝ}, 0 < t → t ≤ 1 → 0 ≤ Real.log (2 * t⁻¹) := fun ht0 ht1 ↦
      Real.log_nonneg ((le_mul_inv_iff₀ ht0).mpr (by linarith))
    have h1_rpow : (1 : ℝ) ≤ (Real.log (2 * α⁻¹)) ^ densIncConst *
        (Real.log (2 * δ⁻¹)) ^ densIncConst := by
      rw [← Real.mul_rpow (hlog_ge hα0 hα1) (hlog_ge hδ0 hδ1)]
      exact Real.one_le_rpow huv_ge1 densIncConst_pos.le
    refine ⟨B, 1, 0, 0, X₁, hB_reg, Subset.rfl, hrad, le_rfl, ?_,
      hrank.trans (Nat.le_add_right d 1), ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_one, mul_assoc]
      exact (one_mul (1 : ℝ)).symm.trans_le
        (mul_le_mul one_le_densIncConst h1_rpow zero_le_one densIncConst_pos.le)
    · rw [Nat.cast_one, pow_one]
      exact (div_le_self (mul_nonneg B.radius_nonneg (Real.exp_nonneg _))
        (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hd])).trans
        (mul_le_of_le_one_right B.radius_nonneg (Real.exp_le_one_iff.mpr (by norm_num)))
    · rw [h0_add]; exact subset_inter hX₁_sub (hX₁_sub.trans hX_sub)
    · rw [h0_add, mul_assoc ((1 + densIncConst⁻¹) * α) (#X₁ : ℝ)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hc_inv]) hα0.le)
        (mul_nonneg (Nat.cast_nonneg #X₁) hB_pos.le)).trans hX₁_inc
    · have hα_pow := (Real.rpow_le_rpow_of_exponent_ge hα0 hα1 one_le_densIncConst).trans_eq
        (Real.rpow_one α)
      have hX_eq : δ * (#B.carrier : ℝ) = (#X : ℝ) := hδ_def ▸ div_mul_cancel₀ _ hB_pos.ne'
      exact (((by rw [← hX_eq]; ring : densIncConst⁻¹ * α ^ densIncConst * δ * (#B.carrier : ℝ) =
        (densIncConst⁻¹ * α ^ densIncConst) * (#X : ℝ)).trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul hc_inv hα_pow (Real.rpow_nonneg hα0.le _) (by norm_num)) hX_pos.le)).trans_eq
        (by ring)).trans hX₁_card
  · obtain ⟨δ₂, hδ₂_def⟩ : ∃ x : ℝ, x = (#X₂ : ℝ) / (#B.carrier : ℝ) := ⟨_, rfl⟩
    have hδ₂_lb : (8 / 9 : ℝ) * δ ≤ δ₂ := by
      rw [hδ₂_def, hδ_def, mul_div_assoc']; exact div_le_div_of_nonneg_right hX₂_card hB_pos.le
    have hδ₂0 : 0 < δ₂ := (by positivity : 0 < (8 / 9 : ℝ) * δ).trans_le hδ₂_lb
    have hdens₂ : (#X₂ : ℝ) = δ₂ * (#B.carrier : ℝ) :=
      hδ₂_def ▸ (div_mul_cancel₀ _ hB_pos.ne').symm
    obtain ⟨r_half, hr_half⟩ :
        ∃ x : ℕ, x = ⌈Real.log (2 * ((8 / 9 : ℝ) * δ)⁻¹) / Real.log 2⌉₊ + 2 ^ 16 := ⟨_, rfl⟩
    obtain ⟨r, hr_def⟩ : ∃ x : ℕ, x = 2 * r_half := ⟨_, rfl⟩
    obtain ⟨r', hr'_def⟩ : ∃ x : ℕ, x = 64 * r := ⟨_, rfl⟩
    obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ, x = ((α * δ) / (2 * (d : ℝ))) ^ (385 * r) := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκ_def]; have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; positivity
    obtain ⟨t, lam, i_reg, hi_le_M, hκ_i_lam, hlam1, hreg_lam, hδ_reg_i, hno_inc_raw⟩ :=
      step1_bohr_regularization B hB_reg (hX₂_sub.trans hX_sub) hδ₂0 hdens₂ hκ0
    obtain ⟨M_reg, hM_reg⟩ :
        ∃ x : ℕ, x = ⌈Real.log (2 / δ₂) / Real.log (1 + (2 : ℝ) ^ (-14 : ℤ))⌉₊ + 1 := ⟨_, rfl⟩
    rw [← hM_reg] at hi_le_M; have hlam0 : 0 < lam := (pow_pos hκ0 i_reg).trans_le hκ_i_lam
    obtain ⟨hX_reg_sub, hA_reg_sub, hA_reg_free, hX_reg_card, hcol_reg, hno_inc_shift⟩ :=
      step1_translate_regularize B (t := t) (lam := lam) hA_free hX₂_col
    obtain ⟨X_reg, hX_reg_def⟩ :
        ∃ s : Finset (ZMod N), s = (X₂.image fun x ↦ x - t) ∩ (B.dilate lam).carrier := ⟨_, rfl⟩
    obtain ⟨A_reg, hA_reg_def⟩ : ∃ s : Finset (ZMod N × ZMod N),
        s = (A.image fun p ↦ (p.1 - t, p.2)) ∩ (X_reg ×ˢ B.carrier) := ⟨_, rfl⟩
    rw [← hX_reg_def] at hX_reg_sub hA_reg_sub hA_reg_free hX_reg_card hcol_reg hno_inc_shift
    rw [← hA_reg_def] at hA_reg_sub hA_reg_free hcol_reg
    obtain ⟨δ_reg, hδ_reg_def⟩ : ∃ x : ℝ, x = (#X_reg : ℝ) / (#(B.dilate lam).carrier : ℝ) :=
      ⟨_, rfl⟩
    have hBlam_pos : (0 : ℝ) < #(B.dilate lam).carrier :=
      Nat.cast_pos.mpr (B.dilate lam).card_carrier_pos
    have hdens_reg : (#X_reg : ℝ) = δ_reg * (#(B.dilate lam).carrier : ℝ) :=
      hδ_reg_def ▸ (div_mul_cancel₀ _ hBlam_pos.ne').symm
    have hδ_reg_lb : δ₂ ≤ δ_reg :=
      (le_mul_of_one_le_right hδ₂0.le (one_le_pow₀ (by norm_num))).trans
        (hδ_reg_i.trans_eq (by rw [hδ_reg_def, hX_reg_card]))
    have hδ_reg1 : δ_reg ≤ 1 :=
      hδ_reg_def ▸ (div_le_one hBlam_pos).mpr (Nat.cast_le.mpr (card_le_card hX_reg_sub))
    have hδ_reg0 : 0 < δ_reg := hδ₂0.trans_le hδ_reg_lb
    obtain ⟨μ, hreg_μ, hμ_lb, hμ_ub⟩ :=
      exists_isRegular_dilate_band B (by positivity : 0 < 2 * κ * lam)
    have hμ_lb' : κ * lam ≤ μ := by linarith only [hμ_lb]
    obtain ⟨ν, hreg_ν, hν_lb_arg, hν_ub_arg⟩ := exists_isRegular_dilate_band B
      (by
        have hμ0 : 0 < μ := (mul_pos hκ0 hlam0).trans_le hμ_lb'
        have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; positivity :
        0 < ((α * δ) / (2 * (d : ℝ))) ^ (5 * r') * μ)
    obtain ⟨hr_even, hr_pos, hr'_ge22, hr_log, hμ0, hμ1, hν0, hν_le_μ, hμ_c₂, hμ_αδ, hμ_r,
        hμ_unbal, hμ_col, hμ₀_le_μ, hν_sift, hν_narrow, hν_ge_b, hr_ub, hM_ub⟩ :=
      dense_smallness_params hd hα0 hα1 hδ0 hδ1 hlog2_lb hδ₂_lb hδ_reg_lb hδ_reg1 hlam0 hlam1
        hr_half hr_def hr'_def hM_reg hi_le_M hκ_def hκ_i_lam hμ_lb' hμ_ub hν_lb_arg hν_ub_arg
    have hno_inc_reg : ∀ z : ZMod N, finAvg (B.dilate μ).carrier (fun a ↦ setInd X_reg (z + a)) ≤
        (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ_reg := fun z ↦
      (hno_inc_shift μ z).trans
        ((hno_inc_raw (t + z) μ hμ_lb' hreg_μ).trans_eq (by rw [hδ_reg_def, hX_reg_card]))
    have hBμ_card : (64 / 9 : ℝ) * α⁻¹ ^ 2 * δ_reg⁻¹ ^ 2 ≤ (#(B.dilate μ).carrier : ℝ) := by
      have hinv := (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity) (hδ₂_lb.trans hδ_reg_lb)) 2).trans_eq
        (by rw [mul_inv, mul_pow]; norm_num : ((8 / 9 : ℝ) * δ)⁻¹ ^ 2 = (81 / 64 : ℝ) * δ⁻¹ ^ 2)
      exact ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)).trans
        (hsmall.trans (Nat.cast_le.mpr (card_le_card (B.carrier_dilate_mono hμ₀_le_μ))))
    obtain ⟨x₀, _, hδ_μ_lb, hδ_μ_ub, himbal⟩ :=
      step2_imbalance_relaxed B hB_reg hd hrank hlam0 hμ0 hα0 hδ_reg0 hreg_lam hX_reg_sub
        hdens_reg hA_reg_sub hA_reg_free hcol_reg hno_inc_reg hμ_c₂ hμ_αδ hBμ_card
        hr_even hr_log hr_pos hμ_r
    obtain ⟨δ_μ, hδ_μ_def⟩ :
        ∃ x : ℝ, x = finAvg (B.dilate μ).carrier (fun a ↦ setInd X_reg (x₀ + a)) := ⟨_, rfl⟩
    rw [← hδ_μ_def] at hδ_μ_lb hδ_μ_ub
    have hδ_μ0 : 0 < δ_μ := (by positivity : 0 < (α ^ 2 * δ_reg) / 8).trans_le hδ_μ_lb
    have hδ_μ_lb' := hδ_μ_lb; rw [hδ_μ_def] at hδ_μ_lb'
    have hunbal := step3_unbalancing B hB_reg hd hrank hμ0 hα0 hδ_reg0
      (fun x hx ↦ (hcol_reg x hx).1) hr_even hr_pos hδ_μ_lb' (hδ_μ_def ▸ hδ_μ_ub) himbal
      (hr'_def ▸ hμ_unbal)
    obtain ⟨y'₀, D, Y, Z, hy'₀, hD_sub, hY_sub, hZ_sub, hD_corr, hDYZ, hβ_lb, hγ_lb, _⟩ :=
      step4_sifting B hB_reg hd hrank hμ0 hμ1 hν0 hα0 hδ_reg0 hδ_μ_lb' hreg_μ
        (hr'_def ▸ hr'_ge22) hunbal (hr'_def ▸ hν_sift)
    have hβ_lb_ap := hβ_lb; rw [← hδ_μ_def, ← hr'_def] at hβ_lb_ap
    have hγ_lb_ap := hγ_lb; rw [← hδ_μ_def, ← hr'_def] at hγ_lb_ap
    obtain ⟨B', d'_ap, hB'_reg, hB'_sub_ν, hd'_ap1, hB'_rank_ap, hB'_rad_ap, hd'_ap_ub, hcorr5⟩ :=
      step5_almost_periodicity B hd hrank hrad hν0 (hν_le_μ.trans hμ1) hα0 hδ_μ0 hreg_ν
        hD_sub hY_sub hZ_sub (hδ_μ_def ▸ hD_corr) hDYZ hβ_lb_ap hγ_lb_ap
    obtain ⟨β, hβ_def⟩ : ∃ x : ℝ, x = (#Y : ℝ) / (#(B.dilate μ).carrier : ℝ) := ⟨_, rfl⟩
    obtain ⟨γ, hγ_def⟩ : ∃ x : ℝ, x = (#Z : ℝ) / (#(B.dilate ν).carrier : ℝ) := ⟨_, rfl⟩
    rw [← hβ_def] at hβ_lb_ap hB'_rad_ap hd'_ap_ub; rw [← hγ_def] at hγ_lb_ap hd'_ap_ub
    have hβ1 : β ≤ 1 := hβ_def ▸ (div_le_one (Nat.cast_pos.mpr
      (B.dilate μ).card_carrier_pos)).mpr (Nat.cast_le.mpr (card_le_card hY_sub))
    have hγ1 : γ ≤ 1 := hγ_def ▸ (div_le_one (Nat.cast_pos.mpr
      (B.dilate ν).card_carrier_pos)).mpr (Nat.cast_le.mpr (card_le_card hZ_sub))
    have hlow_βγ :
        (1 / 2 : ℝ) * ((α ^ 4 * δ) / 16) ^ r' ≤ (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' := by
      rw [mul_assoc, pow_mul α 2 r', ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ r') (by norm_num)
      have hm := mul_le_mul_of_nonneg_left (hδ₂_lb.trans hδ_reg_lb) (sq_nonneg α)
      have hδ_μ16 : (α ^ 2 * δ) / 16 ≤ δ_μ :=
        (by linarith only [hm, show α ^ 2 * ((8 / 9 : ℝ) * δ) = (8 / 9) * (α ^ 2 * δ) by ring,
          show 0 ≤ α ^ 2 * δ by positivity] : (α ^ 2 * δ) / 16 ≤ (α ^ 2 * δ_reg) / 8).trans hδ_μ_lb
      exact (by ring : (α ^ 4 * δ) / 16 = α ^ 2 * ((α ^ 2 * δ) / 16)).trans_le
        (mul_le_mul_of_nonneg_left hδ_μ16 (by positivity))
    have hY_ne := neDiv (Nat.cast_nonneg _) (hβ_def ▸
      (by positivity : 0 < (1 / 2 : ℝ) * ((α ^ 4 * δ) / 16) ^ r').trans_le (hlow_βγ.trans hβ_lb_ap))
    have hZ_ne := neDiv (Nat.cast_nonneg _) (hγ_def ▸
      (by positivity : 0 < (1 / 2 : ℝ) * ((α ^ 4 * δ) / 16) ^ r').trans_le (hlow_βγ.trans hγ_lb_ap))
    obtain ⟨x₁, y₁, X'', hX''_sub, hX''_lb, hX''_inc⟩ :=
      step6_extract_increment B hB_reg hrank hμ0 hν0 hν_le_μ hα0 hδ_reg0 hreg_μ hA_reg_sub
        (fun x hx ↦ (hcol_reg x hx).2) hy'₀ hδ_μ_lb' hμ_col hν_narrow hY_sub hZ_sub hY_ne hZ_ne
        hB'_sub_ν (hδ_μ_def ▸ hcorr5)
    rw [BohrSet.radius_dilate_of_nonneg B hν0.le] at hB'_rad_ap
    obtain ⟨d', hd'1, hd'_ap_le, hd'_ub_final, hB'_rad_final⟩ :=
      final_rank_and_radius_bounds hd hα0 hα1 hδ0 hδ1 hlog2_lb huv_ge1 B.radius_nonneg
        hr_pos hr'_def hr_ub hM_ub hν_ge_b hd'_ap1 hd'_ap_ub
        (hlow_βγ.trans hβ_lb_ap) hβ1 (hlow_βγ.trans hγ_lb_ap) hγ1 hB'_rad_ap
    let X' : Finset (ZMod N) := X''.image (t + ·)
    have hX'_card : #X' = #X'' := card_image_of_injective _ (add_right_injective t)
    let B'_fin : BohrSet N := if B'.radius ≤ 2 then B' else BohrSet.univBohr N
    have hB'_sub_B : B'.carrier ⊆ B.carrier :=
      hB'_sub_ν.trans ((B.carrier_dilate_mono (hν_le_μ.trans hμ1)).trans_eq
        (congrArg BohrSet.carrier B.dilate_one))
    have hB'_car_eq : B'_fin.carrier = B'.carrier := by
      dsimp only [B'_fin]; split_ifs with h2
      · rfl
      · rw [BohrSet.carrier_univBohr]; exact (univR2 B' (not_le.mp h2).le).symm
    have hB'_fin_reg : B'_fin.IsRegular := by
      dsimp only [B'_fin]; split_ifs with h2
      · exact hB'_reg
      · exact BohrSet.isRegular_univBohr N
    have hB'_fin_rad2 : B'_fin.radius ≤ 2 := by
      dsimp only [B'_fin]; split_ifs with h2
      · exact h2
      · rw [BohrSet.radius_univBohr]; norm_num
    have hB'_fin_rank : B'_fin.rank ≤ d + d' := by
      dsimp only [B'_fin]; split_ifs with h2
      · exact hB'_rank_ap.trans (Nat.add_le_add_left hd'_ap_le d)
      · rw [BohrSet.rank_univBohr]; omega
    have hB'_fin_rad_lb : B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'_fin.radius := by
      dsimp only [B'_fin]; split_ifs with h2
      · exact hB'_rad_final
      · rw [BohrSet.radius_univBohr]
        have hnum : B.radius * Real.exp (-(d' : ℝ)) ≤ 2 :=
          (mul_le_of_le_one_right B.radius_nonneg
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg d')))).trans hrad
        have hden : (2 : ℝ) ≤ (2 * (d : ℝ)) ^ d' := by
          have hd1 : (2 : ℝ) ≤ 2 * (d : ℝ) := by
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
          exact (hd1.trans_eq (pow_one _).symm).trans (pow_le_pow_right₀ (by linarith) hd'1)
        exact (div_le_div₀ (by positivity) hnum zero_lt_two hden).trans (by norm_num)
    refine ⟨B'_fin, d', t + x₁, y₁, X', hB'_fin_reg, hB'_car_eq ▸ hB'_sub_B, hB'_fin_rad2,
      hd'1, hd'_ub_final, hB'_fin_rank, hB'_fin_rad_lb, ?_, ?_, ?_⟩
    · rw [hB'_car_eq]; intro u hu; obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      obtain ⟨hz_Xreg, hz_sh⟩ := mem_inter.mp (hX''_sub hz); rw [hX_reg_def] at hz_Xreg
      obtain ⟨w_x, hw_X₂, hw_eq⟩ := mem_image.mp (mem_of_mem_inter_left hz_Xreg)
      exact mem_inter.mpr ⟨hX₂_sub (by rwa [← hw_eq, add_sub_cancel]), addSAdd hz_sh⟩
    · rw [hB'_car_eq, hX'_card]; have hcard_A_le :
          #(A_reg ∩ (X'' ×ˢ ({y₁} + B'.carrier))) ≤ #(A ∩ (X' ×ˢ ({y₁} + B'.carrier))) :=
        card_le_card_of_injOn (fun p ↦ (t + p.1, p.2)) (fun p hp ↦ by
          obtain ⟨hpA, hpP⟩ := mem_inter.mp hp; obtain ⟨hpX'', hpy⟩ := mem_product.mp hpP
          rw [hA_reg_def] at hpA
          obtain ⟨q, hqA, hq_eq⟩ := mem_image.mp (mem_of_mem_inter_left hpA)
          have htp : (t + p.1, p.2) = q :=
            Prod.ext (by rw [← (Prod.mk.inj hq_eq).1]; abel_nf) (Prod.mk.inj hq_eq).2.symm
          exact mem_inter.mpr ⟨show (t + p.1, p.2) ∈ A from htp ▸ hqA,
            mem_product.mpr ⟨mem_image_of_mem _ hpX'', hpy⟩⟩)
          (fun _ _ _ _ h ↦ Prod.ext (add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      have hc_inv : 1 + densIncConst⁻¹ ≤ 1 + (2 : ℝ) ^ (-13 : ℤ) := by
        have := densIncConst_inv_le_zpow (k := 13) (by decide); linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hc_inv hα0.le) (Nat.cast_nonneg #X'')) (Nat.cast_nonneg _)).trans
        (hX''_inc.trans (Nat.cast_le.mpr hcard_A_le))
    · rw [hB'_car_eq, hX'_card]
      have hc_inv := (densIncConst_inv_le_zpow (k := 29) (by decide)).trans_eq
        (by norm_num : (2 : ℝ) ^ (-(29 : ℕ) : ℤ) = (2 : ℝ) ^ (-28 : ℤ) * (1 / 2 : ℝ))
      have hα_pow := (Real.rpow_le_rpow_of_exponent_ge hα0 hα1
        ((by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ 3).trans
          (pow_le_densIncConst (by decide)))).trans_eq (Real.rpow_natCast α 5)
      have hδ_reg_ge : (1 / 2 : ℝ) * δ ≤ δ_reg :=
        (by linarith : (1 / 2 : ℝ) * δ ≤ (8 / 9 : ℝ) * δ).trans (hδ₂_lb.trans hδ_reg_lb)
      have hstep : densIncConst⁻¹ * α ^ densIncConst * δ ≤ (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul hc_inv hα_pow (Real.rpow_nonneg hα0.le _)
          (by norm_num)) hδ0.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left hδ_reg_ge (by positivity))
      exact (mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)).trans hX''_lb

/-- Immediate density-cap corollary of `density_increment_sub`: under the smallness hypothesis,
`(1 + densIncConst⁻¹) * α ≤ 1`. -/
theorem alpha_le_inv_one_add_of_smallness {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B : BohrSet N) (hB_reg : B.IsRegular) (hrank : B.rank ≤ d) (hrad : B.radius ≤ 2)
    {X : Finset (ZMod N)} (hX_sub : X ⊆ B.carrier) (hX_ne : X.Nonempty)
    {A : Finset (ZMod N × ZMod N)} (hA_sub : A ⊆ X ×ˢ B.carrier) (hA_ne : A.Nonempty)
    (hsmall :
      let δ := (#X : ℝ) / (#B.carrier : ℝ); let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
      let μ₀ := (α * δ / (2 * (d : ℝ))) ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2)
      9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ₀).carrier : ℝ))
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N))) :
    let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
    (1 + densIncConst⁻¹) * α ≤ 1 := by
  classical
  dsimp only; obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = (#X : ℝ) / (#B.carrier : ℝ) := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ)) := ⟨_, rfl⟩
  rw [← hα_def]; have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
  have hδ0 : 0 < δ := hδ_def ▸ div_pos hX_pos hB_pos
  have hα0 : 0 < α := hα_def ▸ div_pos (Nat.cast_pos.mpr hA_ne.card_pos) (mul_pos hX_pos hB_pos)
  obtain ⟨B', _, _, y₀, X', _, _, _, _, _, _, _, _, hinc, hX'_lb⟩ :=
    density_increment_sub hd B hB_reg hrank hrad hX_sub hX_ne hA_sub hA_ne hsmall hA_free
  rw [← hα_def] at hinc hX'_lb; rw [← hδ_def] at hX'_lb
  have hB'_pos : (0 : ℝ) < #B'.carrier := Nat.cast_pos.mpr B'.card_carrier_pos
  have hX'_pos : (0 : ℝ) < #X' := (mul_pos (mul_pos (mul_pos (inv_pos.mpr densIncConst_pos)
    (Real.rpow_pos_of_pos hα0 _)) hδ0) hB'_pos).trans_le hX'_lb
  have hy₀B'_pos : (0 : ℝ) < #({y₀} + B'.carrier) := by rw [sAddCard]; exact hB'_pos
  have hcard_ub : (#(A ∩ (X' ×ˢ ({y₀} + B'.carrier))) : ℝ) ≤
      (#X' : ℝ) * (#({y₀} + B'.carrier) : ℝ) := by
    have hc := card_le_card (inter_subset_right (s₁ := A) (s₂ := X' ×ˢ ({y₀} + B'.carrier)))
    rw [card_product] at hc; exact_mod_cast hc
  exact le_of_mul_le_mul_right (by linarith [hinc.trans hcard_ub] :
    ((1 + densIncConst⁻¹) * α) * ((#X' : ℝ) * (#({y₀} + B'.carrier) : ℝ)) ≤
      1 * ((#X' : ℝ) * (#({y₀} + B'.carrier) : ℝ))) (mul_pos hX'_pos hy₀B'_pos)

/-- Existential-constant wrapper for `density_increment_sub` matching the quantifier structure of
Proposition 11 (`main.tex` line 437). (For the exact `ρ * exp (-d') / d ^ 3` and
`X ∩ ({x₀} + B'.carrier)` conclusion, see `densincprop` in `DensityIncrementExact.lean`.) -/
theorem exists_density_increment_sub_const :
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
        ∃ (B' : BohrSet N) (d' : ℕ) (x₀ y₀ : ZMod N) (X' : Finset (ZMod N)),
          B'.IsRegular ∧ B'.carrier ⊆ B.carrier ∧ B'.radius ≤ 2 ∧ 1 ≤ d' ∧
          (d' : ℝ) ≤ C * (Real.log (2 * α⁻¹)) ^ C * (Real.log (2 * δ⁻¹)) ^ C ∧
          B'.rank ≤ d + d' ∧
          B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'.radius ∧
          X' ⊆ X ∩ ({x₀} + B'.carrier) ∧
          (1 + C⁻¹) * α * (#X' : ℝ) * (#({y₀} + B'.carrier) : ℝ) ≤
            (#(A ∩ (X' ×ˢ ({y₀} + B'.carrier))) : ℝ) ∧
          C⁻¹ * α ^ C * δ * (#B'.carrier : ℝ) ≤ (#X' : ℝ) := by
  refine ⟨densIncConst, one_le_densIncConst, ?_⟩
  intro N _ d hd B hB_reg hrank hrad X hX_sub hX_ne A hA_sub hA_ne hsmall hA_free
  exact density_increment_sub hd B hB_reg hrank hrad hX_sub hX_ne hA_sub hA_ne hsmall hA_free

end DensityIncrementTheorem

/-! ### 2. Sharpness of `B.radius ≤ 2`: Unbounded-Radius Counterexample -/

section UnboundedRadiusCounterexample

private def e32 {m : ℕ} (f : Fin m → ℕ) : ℕ := ∑ i : Fin m, f i * 32 ^ (i : ℕ)

private lemma e32Lt {m : ℕ} (f : Fin m → ℕ) (hf : ∀ i, f i < 32) : e32 f < 32 ^ m := by
  induction m with
  | zero => simp [e32]
  | succ m ih =>
    rw [e32, Fin.sum_univ_castSucc, pow_succ]; simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ i : Fin m, f i.castSucc * 32 ^ (i : ℕ) < 32 ^ m := ih _ fun i ↦ hf _
    have h2 : f (Fin.last m) * 32 ^ m ≤ 31 * 32 ^ m :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hf (Fin.last m)))
    omega

private lemma e32Inj {m : ℕ} {f g : Fin m → ℕ} (hf : ∀ i, f i < 32) (hg : ∀ i, g i < 32)
    (h : e32 f = e32 g) : f = g := by
  induction m with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    have hdv : ∀ r q, r < 32 ^ m → (r + q * 32 ^ m) / 32 ^ m = q := fun r q hr ↦ by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]
    rw [e32, e32, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have h1 := e32Lt _ fun i ↦ hf i.castSucc; have h2 := e32Lt _ fun i ↦ hg i.castSucc
    dsimp [e32] at h1 h2
    have hl : f (Fin.last m) = g (Fin.last m) := by
      have hd := congrArg (· / 32 ^ m) h; rwa [hdv _ _ h1, hdv _ _ h2] at hd
    have hi := ih (fun i ↦ hf _) (fun i ↦ hg _) (by rw [hl] at h; exact Nat.add_right_cancel h)
    funext i; exact Fin.lastCases hl (fun j ↦ congr_fun hi j) i

private def cPhi (m : ℕ) : (Fin m → ℤ) →+ ZMod (32 ^ m) where
  toFun u := ∑ i : Fin m, (u i : ZMod (32 ^ m)) * (32 : ZMod (32 ^ m)) ^ (i : ℕ)
  map_zero' := by simp
  map_add' u v := by simp [Int.cast_add, add_mul, sum_add_distrib]

private def cBox (m : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m ↦ (Finset.range 16).map ⟨Nat.cast, Nat.cast_injective⟩

private lemma memCBox {m : ℕ} {u : Fin m → ℤ} (hu : u ∈ cBox m) (i : Fin m) :
    0 ≤ u i ∧ u i < 16 := by
  obtain ⟨d, hd, hde⟩ := by simpa [cBox] using Fintype.mem_piFinset.mp hu i
  rw [← hde]; exact ⟨Nat.cast_nonneg d, by exact_mod_cast hd⟩

private lemma cFrei {m : ℕ} {u v w z : Fin m → ℤ} (hu : u ∈ cBox m) (hv : v ∈ cBox m)
    (hw : w ∈ cBox m) (hz : z ∈ cBox m)
    (h : cPhi m u + cPhi m z = cPhi m v + cPhi m w) : u + z = v + w := by
  have : NeZero (32 ^ m) := ⟨by positivity⟩
  let a : Fin m → ℕ := fun i ↦ (u i + z i).toNat; let b : Fin m → ℕ := fun i ↦ (v i + w i).toNat
  have ha : ∀ i, (a i : ℤ) = u i + z i ∧ a i < 32 := fun i ↦ by
    have ⟨_, _⟩ := memCBox hu i; have ⟨_, _⟩ := memCBox hz i
    exact ⟨Int.toNat_of_nonneg (by omega), by dsimp [a]; omega⟩
  have hb : ∀ i, (b i : ℤ) = v i + w i ∧ b i < 32 := fun i ↦ by
    have ⟨_, _⟩ := memCBox hv i; have ⟨_, _⟩ := memCBox hw i
    exact ⟨Int.toNat_of_nonneg (by omega), by dsimp [b]; omega⟩
  have hcast : ∀ (f : Fin m → ℕ) (p q : Fin m → ℤ), (∀ i, (f i : ℤ) = p i + q i) →
      (e32 f : ZMod (32 ^ m)) = cPhi m p + cPhi m q := fun f p q hfpq ↦ by
    rw [← map_add, e32, Nat.cast_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, hfpq i]; rfl
  have hmod : (e32 a : ZMod (32 ^ m)) = (e32 b : ZMod (32 ^ m)) := by
    rw [hcast a u z (fun i ↦ (ha i).1), hcast b v w (fun i ↦ (hb i).1), h]
  have heval : e32 a = e32 b := by
    have hv := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt (e32Lt a fun i ↦ (ha i).2),
      ZMod.val_natCast_of_lt (e32Lt b fun i ↦ (hb i).2)] at hv
  have hab := e32Inj (fun i ↦ (ha i).2) (fun i ↦ (hb i).2) heval
  funext i; change u i + z i = v i + w i; rw [← (ha i).1, ← (hb i).1, hab]

private lemma exCF (m : ℕ) (hm : m = 120) :
    ∃ (X : Finset (ZMod (32 ^ m))) (A : Finset (ZMod (32 ^ m) × ZMod (32 ^ m))) (K : ℕ),
      X.Nonempty ∧ A.Nonempty ∧ A ⊆ X ×ˢ Finset.univ ∧ 32 * 1024 ^ 90 ≤ #A ∧ #A = #X * K ∧
      IsSkewCornerFree (A : Set (ZMod (32 ^ m) × ZMod (32 ^ m))) ∧
      ∀ ⦃X' : Finset (ZMod (32 ^ m))⦄, X' ⊆ X → #(A ∩ (X' ×ˢ Finset.univ)) = #X' * K := by
  classical
  obtain ⟨M_cap, hM_cap⟩ : ∃ z : ℤ, z = 27000 := ⟨27000, rfl⟩
  let qm : (Fin m → ℤ) × (Fin m → ℤ) → ℤ × ℤ × ℤ :=
    fun p ↦ (∑ i, p.1 i ^ 2, ∑ i, p.2 i ^ 2, ∑ i, p.1 i * p.2 i)
  let I : Finset ℤ := Finset.Icc 0 M_cap; let cod := I ×ˢ (I ×ˢ I)
  have hbox : #(cBox m) = 1024 ^ 48 := by
    have hb : #(cBox m) = 16 ^ m := by
      simp [cBox, Fintype.card_piFinset, Finset.card_map, card_range, prod_const]
    rw [hb, hm]; norm_num
  have hprod : #(cBox m ×ˢ cBox m) = 1024 ^ 96 := by rw [card_product, hbox]; norm_num
  have hcod : #cod = 27001 ^ 3 := by simp [cod, I, Int.card_Icc, hM_cap, card_product]
  have hmaps : ∀ p ∈ cBox m ×ˢ cBox m, qm p ∈ cod := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hb : ∀ f : Fin m → ℤ, (∀ i, 0 ≤ f i ∧ f i ≤ 225) → ∑ i, f i ∈ I := fun f hf ↦
      mem_Icc.mpr ⟨sum_nonneg fun i _ ↦ (hf i).1,
        (sum_le_card_nsmul Finset.univ f 225 fun i _ ↦ (hf i).2).trans
          (by simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, hm, hM_cap]; norm_num)⟩
    refine mem_product.mpr ⟨hb _ fun i ↦ ?_, mem_product.mpr ⟨hb _ fun i ↦ ?_, hb _ fun i ↦ ?_⟩⟩
    · have ⟨_, _⟩ := memCBox hp1 i; exact ⟨sq_nonneg _, by nlinarith⟩
    · have ⟨_, _⟩ := memCBox hp2 i; exact ⟨sq_nonneg _, by nlinarith⟩
    · have ⟨_, _⟩ := memCBox hp1 i; have ⟨_, _⟩ := memCBox hp2 i
      exact ⟨mul_nonneg ‹_› ‹_›, by nlinarith⟩
  have hexR : ∃ R ∈ cod, 32 * 1024 ^ 91 ≤ #((cBox m ×ˢ cBox m).filter (qm · = R)) := by
    by_contra! hlt; have h0 : (0 : ℤ) ∈ I := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle : #cod * (32 * 1024 ^ 91) ≤ 1024 ^ 96 := by
      rw [hcod, show (1024 : ℕ) ^ 96 = (32 * 1024 ^ 4) * (32 * 1024 ^ 91) by norm_num]
      exact Nat.mul_le_mul_right _ (by norm_num)
    exact ((sum_lt_sum_of_nonempty ⟨(0, 0, 0), mem_product.mpr ⟨h0, mem_product.mpr ⟨h0, h0⟩⟩⟩
      fun R hR ↦ hlt R hR).trans_eq (by simp [cod]) |>.trans_le hle).ne
      ((card_eq_sum_card_fiberwise hmaps).symm.trans hprod)
  obtain ⟨R, _, hFlb⟩ := hexR; let F := (cBox m ×ˢ cBox m).filter (qm · = R)
  have hFsub : F ⊆ cBox m ×ˢ cBox m := filter_subset _ _
  have hFfree : IsSkewCornerFree (F : Set ((Fin m → ℤ) × (Fin m → ℤ))) := by
    rw [isSkewCornerFree_iff]; intro u v v' d h1 h2 h3
    have hq1 := (mem_filter.mp h1).2; have hq2 := (mem_filter.mp h2).2
    have hq3 := (mem_filter.mp h3).2
    have hud : ∑ i : Fin m, u i * d i = 0 := by
      have hs : ∑ i, u i * (v i + d i) - ∑ i, u i * v i = 0 := by
        change (qm (u, v + d)).2.2 - (qm (u, v)).2.2 = 0; rw [hq2, hq1, sub_self]
      rw [← sum_sub_distrib] at hs; convert hs using 2 with i; ring
    have hd2 : ∑ i : Fin m, d i ^ 2 = 0 := by
      have hs : ∑ i, (u i + d i) ^ 2 - ∑ i, u i ^ 2 = 0 := by
        change (qm (u + d, v')).1 - (qm (u, v)).1 = 0; rw [hq3, hq1, sub_self]
      have hr : ∑ i, (u i + d i) ^ 2 - ∑ i, u i ^ 2 = 2 * ∑ i, u i * d i + ∑ i, d i ^ 2 := by
        rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      linarith only [hs, hr, hud]
    have hall := (Fintype.sum_eq_zero_iff_of_nonneg fun i : Fin m ↦ sq_nonneg (d i)).mp hd2
    funext i; exact sq_eq_zero_iff.mp (congr_fun hall i)
  have hinj : Set.InjOn (cPhi m) (cBox m : Set (Fin m → ℤ)) := fun _ hu _ hv huv ↦
    add_right_cancel (cFrei hu hv hu hu (by rw [huv]))
  let A₀ := F.image (Prod.map (cPhi m) (cPhi m))
  have hA₀c : #A₀ = #F := card_image_of_injOn fun _ hp₁ _ hp₂ hp ↦ by
    obtain ⟨h1a, h1b⟩ := mem_product.mp (hFsub hp₁); obtain ⟨h2a, h2b⟩ := mem_product.mp (hFsub hp₂)
    exact Prod.ext (hinj h1a h2a (Prod.mk.inj hp).1) (hinj h1b h2b (Prod.mk.inj hp).2)
  have hA₀f : IsSkewCornerFree (A₀ : Set (ZMod (32 ^ m) × ZMod (32 ^ m))) := by
    rw [show (A₀ : Set _) = Prod.map (cPhi m) (cPhi m) '' (F : Set _) from coe_image]
    refine hFfree.image_of_add_eq_add_on (s := (cBox m : Set _))
      (fun _ hp ↦ by simpa only [coe_product] using mem_coe.mpr (hFsub hp)) (cPhi m)
      fun _ _ _ _ hu hv hw hz h ↦ cFrei hu hv hw hz h
  let colF : ZMod (32 ^ m) → Finset (ZMod (32 ^ m) × ZMod (32 ^ m)) := fun x ↦ A₀.filter (·.1 = x)
  have hcolF : ∀ x : ZMod (32 ^ m), #(colF x) ≤ 1024 ^ 48 := fun x ↦ by
    have hsub : colF x ⊆ {x} ×ˢ (cBox m).image (cPhi m) := fun _ hp ↦ by
      obtain ⟨hpA, rfl⟩ := mem_filter.mp hp; obtain ⟨q, hqF, rfl⟩ := mem_image.mp hpA
      exact mem_product.mpr ⟨mem_singleton_self _,
        mem_image_of_mem _ (mem_product.mp (hFsub hqF)).2⟩
    exact (card_le_card hsub).trans ((by rw [card_product, card_singleton, one_mul] :
      #({x} ×ˢ (cBox m).image (cPhi m)) = #((cBox m).image (cPhi m))).trans_le
      (card_image_le.trans_eq hbox))
  have hmlog : ∀ p ∈ A₀, Nat.log 2 #(colF p.1) ∈ Finset.range 481 := fun p hp ↦ by
    obtain ⟨E, hE⟩ : ∃ e : ℕ, e = 481 := ⟨481, rfl⟩
    have hne : #(colF p.1) ≠ 0 := ((card_pos (s := colF p.1)).mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩).ne'
    rw [← hE]; refine Finset.mem_range.mpr (Nat.log_lt_of_lt_pow hne ?_)
    have hpE : 2 * 1024 ^ 48 = 2 ^ E := by
      rw [show (1024 : ℕ) ^ 48 = (2 ^ 10) ^ 48 by norm_num, ← pow_mul, ← pow_succ', hE]
    exact (hcolF p.1).trans_lt (by rw [← hpE]; exact lt_two_mul_self (by positivity))
  have hexJ : ∃ j ∈ Finset.range 481,
      64 * 1024 ^ 90 ≤ #(A₀.filter fun p ↦ Nat.log 2 #(colF p.1) = j) := by
    by_contra! hlt
    have hub := (sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by norm_num)⟩
      fun j hj ↦ hlt j hj).trans_eq
      (by simp : ∑ _j ∈ Finset.range 481, 64 * 1024 ^ 90 = 481 * (64 * 1024 ^ 90))
    have h481 : 481 * (64 * 1024 ^ 90) ≤ 32 * 1024 ^ 91 := by
      rw [show 32 * (1024 : ℕ) ^ 91 = 512 * (64 * 1024 ^ 90) by norm_num]
      exact Nat.mul_le_mul_right _ (by norm_num)
    exact (hub.trans_le h481).not_ge (card_eq_sum_card_fiberwise hmlog ▸ hA₀c.symm ▸ hFlb)
  obtain ⟨j, _, hA₁lb⟩ := hexJ
  let A₁ := A₀.filter fun p ↦ Nat.log 2 #(colF p.1) = j; let X := A₁.image Prod.fst; let K := 2 ^ j
  have hXc : ∀ x ∈ X, K ≤ #(colF x) ∧ #(colF x) ≤ 2 * K := fun x hx ↦ by
    obtain ⟨p, hpA₁, rfl⟩ := mem_image.mp hx; obtain ⟨hpA₀, hje⟩ := mem_filter.mp hpA₁
    have hne : #(colF p.1) ≠ 0 :=
      ((card_pos (s := colF p.1)).mpr ⟨p, mem_filter.mpr ⟨hpA₀, rfl⟩⟩).ne'
    refine ⟨by change 2 ^ j ≤ #(colF p.1); rw [← hje]; exact Nat.pow_log_le_self 2 hne, ?_⟩
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two #(colF p.1)
    rw [hje, pow_succ'] at hlt; exact hlt.le
  have hXK : 32 * 1024 ^ 90 ≤ #X * K := by
    have hsub : A₁ ⊆ X.biUnion colF := fun p hp ↦
      mem_biUnion.mpr ⟨p.1, mem_image_of_mem _ hp, mem_filter.mpr ⟨(mem_filter.mp hp).1, rfl⟩⟩
    have h2 : ∑ x ∈ X, #(colF x) ≤ #X * (2 * K) := by
      simpa [smul_eq_mul] using
        sum_le_card_nsmul X (fun x ↦ #(colF x)) (2 * K) fun x hx ↦ (hXc x hx).2
    exact Nat.le_of_mul_le_mul_left ((by norm_num : 2 * (32 * 1024 ^ 90) = 64 * 1024 ^ 90).symm ▸
      hA₁lb.trans ((card_le_card hsub).trans (card_biUnion_le.trans (h2.trans_eq (by ring)))))
      zero_lt_two
  let S : ZMod (32 ^ m) → Finset (ZMod (32 ^ m) × ZMod (32 ^ m)) := fun x ↦
    if h : K ≤ #(colF x) then (exists_subset_card_eq h).choose else ∅
  have hSp : ∀ x ∈ X, S x ⊆ colF x ∧ #(S x) = K := fun x hx ↦ by
    have hK := (hXc x hx).1; simp only [S, hK, ↓reduceDIte]
    exact (exists_subset_card_eq hK).choose_spec
  have hSf : ∀ {x}, x ∈ X → ∀ {p}, p ∈ S x → p.1 = x :=
    fun hx _ hp ↦ (mem_filter.mp ((hSp _ hx).1 hp)).2
  have hSd : (X : Set (ZMod (32 ^ m))).PairwiseDisjoint S := fun _ hx₁ _ hx₂ hne ↦
    disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne ((hSf hx₁ hp₁).symm.trans (hSf hx₂ hp₂))
  let A := X.biUnion S
  have hAc : #A = #X * K := by rw [card_biUnion hSd, sum_congr rfl fun x hx ↦ (hSp x hx).2]; simp
  have hAp : 0 < #A := lt_of_lt_of_le (by positivity) (hAc.symm ▸ hXK)
  refine ⟨X, A, K, card_pos.mp (by nlinarith [hAp, hAc]), card_pos.mp hAp,
    fun _ hp ↦ let ⟨x, hxX, hpS⟩ := mem_biUnion.mp hp
      mem_product.mpr ⟨hSf hxX hpS ▸ hxX, mem_univ _⟩,
    hAc.symm ▸ hXK, hAc,
    hA₀f.mono (coe_subset.mpr
      (biUnion_subset.mpr fun _ hx ↦ (hSp _ hx).1.trans (filter_subset _ _))),
    fun X' hX' ↦ ?_⟩
  have heq : A ∩ (X' ×ˢ Finset.univ) = X'.biUnion S := by
    ext p; simp only [A, mem_inter, mem_biUnion, mem_product, mem_univ, and_true]
    exact ⟨fun ⟨⟨x, hxX, hpS⟩, hpX'⟩ ↦ ⟨x, hSf hxX hpS ▸ hpX', hpS⟩,
      fun ⟨x, hxX', hpS⟩ ↦ ⟨⟨x, hX' hxX', hpS⟩, (hSf (hX' hxX') hpS).symm ▸ hxX'⟩⟩
  rw [heq, card_biUnion (hSd.subset (coe_subset.mpr hX')),
    sum_congr rfl fun x hx ↦ (hSp x (hX' hx)).2]; simp

private lemma regR3 {N : ℕ} [NeZero N] {ρ : ℝ} (hρ : 3 ≤ ρ) :
    (⟨{(1 : ZMod N)}, ρ, by linarith⟩ : BohrSet N).IsRegular := by
  set B : BohrSet N := ⟨{(1 : ZMod N)}, ρ, by linarith⟩
  have hrk : B.rank = 1 := by simp [B, BohrSet.rank_def]
  intro δ _ h12; rw [hrk, Nat.cast_one] at h12
  have hlb : -1 / 12 ≤ δ := by linarith [(abs_le.mp (by linarith only [h12] : |δ| ≤ 1 / 12)).1]
  have hdil : 2 ≤ (B.dilate (1 + δ)).radius := by
    rw [BohrSet.radius_dilate_of_nonneg B (by linarith)]; change 2 ≤ (1 + δ) * ρ; nlinarith
  rw [univR2 B (by change 2 ≤ ρ; linarith),
    univR2 _ hdil, hrk, Nat.cast_one]
  have hnn : (0 : ℝ) ≤ #(Finset.univ : Finset (ZMod N)) := Nat.cast_nonneg _
  exact ⟨by nlinarith [abs_nonneg δ], by nlinarith [abs_nonneg δ]⟩

/-- **Sharpness of `B.radius ≤ 2` in Proposition 11** (`main.tex` lines 437–446): for every `C ≥ 1`,
omitting `B.radius ≤ 2` makes the exact Proposition 11 statement false, via a rank-`1` full-group
Bohr set and a column-uniformized Behrend-sphere skew-corner-free set. -/
theorem not_density_increment_unbounded_radius (C : ℝ) (hC : 1 ≤ C) :
    ¬ (∀ (N : ℕ) [NeZero N] (d : ℕ), 1 ≤ d →
      ∀ (B : BohrSet N), B.IsRegular → B.rank ≤ d →
      ∀ (X : Finset (ZMod N)), X ⊆ B.carrier → X.Nonempty →
      ∀ (A : Finset (ZMod N × ZMod N)), A ⊆ X ×ˢ B.carrier → A.Nonempty →
      let δ := (#X : ℝ) / (#B.carrier : ℝ); let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
      let μ₀ := (α * δ / (2 * (d : ℝ))) ^ (C * (Real.log (2 * δ⁻¹)) ^ 2)
      9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ₀).carrier : ℝ) →
      IsSkewCornerFree (A : Set (ZMod N × ZMod N)) →
      ∃ (B' : BohrSet N) (d' : ℕ) (x₀ y₀ : ZMod N),
        B'.IsRegular ∧ B'.carrier ⊆ B.carrier ∧ 1 ≤ d' ∧
        (d' : ℝ) ≤ C * (Real.log (2 * α⁻¹)) ^ C * (Real.log (2 * δ⁻¹)) ^ C ∧ B'.rank ≤ d + d' ∧
        B.radius * Real.exp (-(d' : ℝ)) / (d : ℝ) ^ 3 ≤ B'.radius ∧
        (1 + C⁻¹) * α * (#(X ∩ ({x₀} + B'.carrier)) : ℝ) * (#({y₀} + B'.carrier) : ℝ) ≤
          (#(A ∩ ((X ∩ ({x₀} + B'.carrier)) ×ˢ ({y₀} + B'.carrier))) : ℝ) ∧
        C⁻¹ * α ^ C * δ * (#B'.carrier : ℝ) ≤ (#(X ∩ ({x₀} + B'.carrier)) : ℝ)) := by
  classical
  intro hclaim; obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 120 := ⟨120, rfl⟩
  have : NeZero (32 ^ m) := ⟨by positivity⟩
  obtain ⟨X, A, K, hXne, hAne, hAsub, hAlb, hAc, hAfree, hAunif⟩ :=
    exCF m hm
  have hNc : #(Finset.univ : Finset (ZMod (32 ^ m))) = 32 ^ m := by simp
  have hNp : (0 : ℝ) < ((32 ^ m : ℕ) : ℝ) := by positivity
  have hXp : (0 : ℝ) < #X := Nat.cast_pos.mpr hXne.card_pos
  have hAp : (0 : ℝ) < #A := Nat.cast_pos.mpr hAne.card_pos
  set δ := (#X : ℝ) / ((32 ^ m : ℕ) : ℝ); set α := (#A : ℝ) / ((#X : ℝ) * ((32 ^ m : ℕ) : ℝ))
  have hα0 : 0 < α := div_pos hAp (mul_pos hXp hNp)
  set μ₀ := (α * δ / (2 * (1 : ℝ))) ^ (C * (Real.log (2 * δ⁻¹)) ^ 2)
  have hμ₀p : 0 < μ₀ :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hα0 (div_pos hXp hNp)) (by norm_num)) _
  set Dm := C * (Real.log (2 * α⁻¹)) ^ C * (Real.log (2 * δ⁻¹)) ^ C
  set ρ := max 3 (max (2 / μ₀) (2 * Real.exp (2 * |Dm|)))
  have hρ3 : 3 ≤ ρ := le_max_left _ _
  have hρμ : 2 / μ₀ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρe : 2 * Real.exp (2 * |Dm|) ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  let B : BohrSet (32 ^ m) := ⟨{1}, ρ, by linarith⟩
  have hBu : B.carrier = Finset.univ :=
    univR2 B (by change 2 ≤ ρ; linarith)
  have hBμu : (B.dilate μ₀).carrier = Finset.univ := univR2 _ (by
    rw [BohrSet.radius_dilate_of_nonneg B hμ₀p.le]; change 2 ≤ μ₀ * ρ
    have := (div_le_iff₀ hμ₀p).mp hρμ; linarith)
  have hsmall : 9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ₀).carrier : ℝ) := by
    rw [hBμu, hNc]
    have hαδ : α * δ = (#A : ℝ) / ((32 ^ m : ℕ) : ℝ) ^ 2 := by dsimp [α, δ]; field_simp
    have hinv : α⁻¹ ^ 2 * δ⁻¹ ^ 2 = ((32 ^ m : ℕ) : ℝ) ^ 4 / (#A : ℝ) ^ 2 := by
      rw [← mul_pow, ← mul_inv, hαδ, inv_div]; ring
    rw [mul_assoc 9, hinv, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hAp)]
    have hAsq : (1024 : ℝ) ^ 181 ≤ (#A : ℝ) ^ 2 :=
      (by norm_num : (1024 : ℝ) ^ 181 = ((32 : ℝ) * 1024 ^ 90) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hAlb) 2)
    have hNeq : ((32 ^ m : ℕ) : ℝ) = (1024 : ℝ) ^ 60 := by
      exact_mod_cast (by rw [hm]; norm_num : 32 ^ m = 1024 ^ 60)
    calc 9 * ((32 ^ m : ℕ) : ℝ) ^ 4 = 9 * (1024 : ℝ) ^ 240 := by rw [hNeq]; norm_num
      _ ≤ 1024 * (1024 : ℝ) ^ 240 := by gcongr; norm_num
      _ = (1024 : ℝ) ^ 60 * (1024 : ℝ) ^ 181 := by norm_num
      _ ≤ ((32 ^ m : ℕ) : ℝ) * (#A : ℝ) ^ 2 := by rw [← hNeq]; gcongr
  have hspec := hclaim (32 ^ m) 1 le_rfl B (regR3 hρ3)
    (by simp [B, BohrSet.rank_def]) X (hBu ▸ subset_univ X) hXne A (hBu ▸ hAsub) hAne
  dsimp only at hspec; rw [show #B.carrier = 32 ^ m by rw [hBu, hNc], Nat.cast_one] at hspec
  obtain ⟨B', d', x₀, y₀, _, _, _, hd'u, _, hB'r, hinc, _⟩ := hspec hsmall hAfree
  have hd'a : (d' : ℝ) ≤ |Dm| := hd'u.trans (le_abs_self Dm)
  have hB'r2 : 2 ≤ B'.radius := by
    have h1 : ρ * Real.exp (-(d' : ℝ)) ≤ B'.radius := by
      simpa only [one_pow, div_one] using hB'r
    have h3 : Real.exp (-2 * |Dm|) ≤ Real.exp (-(d' : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg Dm])
    calc (2 : ℝ) = (2 * Real.exp (2 * |Dm|)) * Real.exp (-2 * |Dm|) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ ρ * Real.exp (-2 * |Dm|) := by gcongr
      _ ≤ ρ * Real.exp (-(d' : ℝ)) := by gcongr
      _ ≤ B'.radius := h1
  have hB'u : B'.carrier = Finset.univ := univR2 B' hB'r2
  have hx₀u : ({x₀} + B'.carrier : Finset (ZMod (32 ^ m))) = Finset.univ := by
    rw [hB'u, sAddImg]; ext z
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_image.mpr ⟨z - x₀, mem_univ _, add_sub_cancel x₀ z⟩⟩
  have hy₀u : ({y₀} + B'.carrier : Finset (ZMod (32 ^ m))) = Finset.univ := by
    rw [hB'u, sAddImg]; ext z
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_image.mpr ⟨z - y₀, mem_univ _, add_sub_cancel y₀ z⟩⟩
  have hC0 : 0 < C := by linarith
  have hαK : α * ((32 ^ m : ℕ) : ℝ) = (K : ℝ) := mul_left_cancel₀ hXp.ne' (by
    have h1 : α * ((#X : ℝ) * ((32 ^ m : ℕ) : ℝ)) = (#X : ℝ) * (K : ℝ) := by
      dsimp [α]; rw [div_mul_cancel₀ _ (mul_pos hXp hNp).ne', hAc, Nat.cast_mul]
    linarith)
  rw [hx₀u, inter_univ, hy₀u, hNc, hAunif Subset.rfl, Nat.cast_mul, ← hαK] at hinc
  have hp : 0 < C⁻¹ * (α * (#X : ℝ) * ((32 ^ m : ℕ) : ℝ)) := by positivity
  linarith

end UnboundedRadiusCounterexample

end Papers.arxiv_2404_07180

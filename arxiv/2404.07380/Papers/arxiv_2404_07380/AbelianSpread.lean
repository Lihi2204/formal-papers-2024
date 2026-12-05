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
public import Papers.arxiv_2404_07380.SpreadSets

import PaperLib.Combinatorics.Additive.BourgainRegularBohr
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Simultaneous Bohr Spreadness via Iterative Density Increment (`lem:simul-spread`)

This module formalizes Section 4.1 (`ostuni_2025.tex`, lines 682–745) of `arXiv:2404.07380`:
the iterative density increment producing a regular Bohr set `R`, a regular dilate
`C = R_ρ + w`, and shifts `{x_g}` such that `{(A_g - x_g) ∩ R}_{g ∈ C}` is
`(r, δ, 1 + ε)`-simultaneously spread in `R` while preserving squared density `≥ 2^{-d}`.

## Main declarations

- `Papers.arxiv_2404_07380.bohr_univ_dilate_toFinset`
- `Papers.arxiv_2404_07380.bohr_univ_dilate_isRegular`
- `Papers.arxiv_2404_07380.isSimSpreadBohr_vadd_translate`
- `Papers.arxiv_2404_07380.exists_bohr_isSimSpreadBohr`

## Source correspondence

- Lemma `\label{lem:simul-spread}` (`ostuni_2025.tex:690-744`): `exists_bohr_isSimSpreadBohr`
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Full-Group Dilates, Translation, and Width Normalization -/

section BohrSpreadHelpers

/-- Every nonnegative dilate of `BohrSpec.univ G` equals `Finset.univ`. -/
theorem bohr_univ_dilate_toFinset {G : Type*} [AddCommGroup G] [Fintype G]
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((BohrSpec.univ G).dilate ρ).toFinset = Finset.univ := by
  ext x
  simp only [BohrSpec.mem_toFinset_iff, BohrSpec.dilate_freq, BohrSpec.univ_freq,
    Finset.mem_singleton, forall_eq, AddChar.zero_apply, sub_self, norm_zero,
    Finset.mem_univ, iff_true]
  rw [BohrSpec.dilate_width_of_nonneg _ hρ, BohrSpec.univ_width_zero]
  positivity

/-- Every nonnegative dilate of `BohrSpec.univ G` is a regular Bohr specification. -/
theorem bohr_univ_dilate_isRegular {G : Type*} [AddCommGroup G] [Fintype G]
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((BohrSpec.univ G).dilate ρ).IsRegular := by
  intro κ hκ0 hκ1
  rw [BohrSpec.dilate_rank, BohrSpec.univ_rank] at hκ1 ⊢
  have h1m : 0 ≤ 1 - κ := by norm_num at hκ1; linarith
  have h1p : 0 ≤ 1 + κ := by linarith
  rw [BohrSpec.dilate_dilate _ hρ, BohrSpec.dilate_dilate _ hρ,
    bohr_univ_dilate_toFinset (mul_nonneg hρ h1p),
    bohr_univ_dilate_toFinset (mul_nonneg hρ h1m),
    bohr_univ_dilate_toFinset hρ, Nat.cast_one]
  have hcard : (0 : ℝ) ≤ #(Finset.univ : Finset G) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- Translating an index set `w +ᵥ C` by `-w` preserves `(r, δ, lam)`-simultaneous spreadness. -/
theorem isSimSpreadBohr_vadd_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {R : BohrSpec G} {C : Finset G} {w : G} {r : ℕ} {δ lam : ℝ} {col : G → Finset G}
    (hsp : IsSimSpreadBohr R (w +ᵥ C) r δ lam col) :
    IsSimSpreadBohr R C r δ lam (fun g ↦ col (g + w)) := by
  rw [isSimSpreadBohr_def] at hsp ⊢
  intro B' hB' hle hrk hsize x
  have hsumL :
      ∑ g ∈ C, ((#((-x g +ᵥ col (g + w)) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ^ 2 =
        ∑ h ∈ w +ᵥ C, ((#((-(x (h - w)) +ᵥ col h) ∩ B'.toFinset) : ℝ) /
          (#B'.toFinset : ℝ)) ^ 2 := by
    refine Finset.sum_bij (fun g _ ↦ w + g) ?_ ?_ ?_ ?_
    · intro g hg
      exact Finset.vadd_mem_vadd_finset hg
    · intro g₁ _ g₂ _ h
      exact add_left_cancel h
    · intro h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_vadd_finset.mp hh
      exact ⟨g, hg, rfl⟩
    · intro g _
      rw [add_comm w g, add_sub_cancel_right]
  have hsumR :
      ∑ g ∈ C, ((#(col (g + w)) : ℝ) / (#R.toFinset : ℝ)) ^ 2 =
        ∑ h ∈ w +ᵥ C, ((#(col h) : ℝ) / (#R.toFinset : ℝ)) ^ 2 := by
    refine Finset.sum_bij (fun g _ ↦ w + g) ?_ ?_ ?_ ?_
    · intro g hg
      exact Finset.vadd_mem_vadd_finset hg
    · intro g₁ _ g₂ _ h
      exact add_left_cancel h
    · intro h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_vadd_finset.mp hh
      exact ⟨g, hg, rfl⟩
    · intro g _
      rw [add_comm w g]
  rw [hsumL, hsumR]
  exact hsp B' hB' hle hrk hsize (fun h ↦ x (h - w))

private noncomputable def capBohr {G : Type*} [AddCommGroup G] (B : BohrSpec G) : BohrSpec G where
  freq := B.freq
  freq_nonempty := B.freq_nonempty
  width := fun ψ ↦ min (200 / 99 : ℝ) (B.width ψ)
  width_nonneg := fun ψ ↦ le_min (by norm_num) (B.width_nonneg ψ)
  width_eq_zero_of_notMem := fun ψ hψ ↦ by
    rw [B.width_eq_zero_of_notMem ψ hψ, min_eq_right (by norm_num)]

private lemma capBohr_rank {G : Type*} [AddCommGroup G] (B : BohrSpec G) :
    (capBohr B).rank = B.rank := rfl

private lemma capBohr_width_le {G : Type*} [AddCommGroup G] (B : BohrSpec G) (ψ : AddChar G ℂ) :
    (capBohr B).width ψ ≤ 200 / 99 :=
  min_le_left _ _

private lemma capBohr_le {G : Type*} [AddCommGroup G] {B R : BohrSpec G}
    (hle : B ≤ R) : capBohr B ≤ R := by
  rw [BohrSpec.le_def] at hle ⊢
  refine ⟨hle.1, fun ψ hψ ↦ ?_⟩
  exact (min_le_right _ _).trans (hle.2 ψ hψ)

private lemma norm_char_sub_one_le_two {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) : ‖ψ x - 1‖ ≤ 2 := by
  calc
    ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [ψ.norm_apply x, norm_one]
    _ = 2 := by norm_num

private lemma capBohr_dilate_toFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSpec G) {t : ℝ} (ht : 99 / 100 ≤ t) :
    ((capBohr B).dilate t).toFinset = (B.dilate t).toFinset := by
  have ht0 : 0 ≤ t := by linarith
  ext x
  simp only [BohrSpec.mem_toFinset_iff, BohrSpec.dilate_freq]
  refine forall₂_congr fun ψ _ ↦ ?_
  rw [BohrSpec.dilate_width_of_nonneg _ ht0, BohrSpec.dilate_width_of_nonneg _ ht0]
  dsimp [capBohr]
  rcases le_total (B.width ψ) (200 / 99 : ℝ) with hw | hw
  · rw [min_eq_right hw]
  · rw [min_eq_left hw]
    have h2 : ‖ψ x - 1‖ ≤ 2 := norm_char_sub_one_le_two ψ x
    have ht_cap : 2 ≤ t * (200 / 99 : ℝ) := by nlinarith
    have ht_orig : 2 ≤ t * B.width ψ := ht_cap.trans (mul_le_mul_of_nonneg_left hw ht0)
    exact iff_of_true (h2.trans ht_cap) (h2.trans ht_orig)

private lemma capBohr_isRegular {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSpec G} (hB : B.IsRegular) : (capBohr B).IsRegular := by
  intro κ hκ0 hκ1
  rw [capBohr_rank] at hκ1 ⊢
  have hrk1 : (1 : ℝ) ≤ B.rank := Nat.one_le_cast.mpr B.rank_pos
  have hκ_le : κ ≤ 1 / 100 :=
    hκ1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h1p : (99 / 100 : ℝ) ≤ 1 + κ := by linarith
  have h1m : (99 / 100 : ℝ) ≤ 1 - κ := by linarith
  have hbase : (capBohr B).toFinset = B.toFinset := by
    simpa [BohrSpec.dilate_one] using capBohr_dilate_toFinset B (by norm_num : (99 / 100 : ℝ) ≤ 1)
  rw [capBohr_dilate_toFinset B h1p, capBohr_dilate_toFinset B h1m, hbase]
  exact hB κ hκ0 hκ1

private lemma bohr_iter_bound {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hd : 0 ≤ d)
    {k : ℕ} (hk : (1 + ε / 2) ^ k ≤ (2 : ℝ) ^ d) : k ≤ ⌈4 * d / ε⌉₊ := by
  have hexp : Real.exp (ε / 4) ≤ 1 + ε / 2 := by
    have h1 : 1 - ε / 4 ≤ Real.exp (-(ε / 4)) := by
      have := Real.add_one_le_exp (-(ε / 4))
      linarith
    have hpos : 0 < 1 - ε / 4 := by linarith
    have hinv : Real.exp (ε / 4) ≤ (1 - ε / 4)⁻¹ := by
      rw [← inv_inv (Real.exp (ε / 4)), ← Real.exp_neg]
      exact inv_anti₀ hpos h1
    have hrat : (1 - ε / 4)⁻¹ ≤ 1 + ε / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    exact hinv.trans hrat
  have hexp_k : Real.exp ((k : ℝ) * (ε / 4)) ≤ Real.exp (d * Real.log 2) := by
    calc
      Real.exp ((k : ℝ) * (ε / 4)) = (Real.exp (ε / 4)) ^ k := by
          rw [Real.exp_nat_mul]
      _ ≤ (1 + ε / 2) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hexp k
      _ ≤ (2 : ℝ) ^ d := hk
      _ = Real.exp (d * Real.log 2) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hle_mul : (k : ℝ) * (ε / 4) ≤ d * Real.log 2 := Real.exp_le_exp.mp hexp_k
  have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hle_d : (k : ℝ) * (ε / 4) ≤ d := hle_mul.trans (mul_le_of_le_one_right hd hlog2)
  have hk_real : (k : ℝ) ≤ 4 * d / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  by_contra hnot
  have h1 : (⌈4 * d / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hnot)
  have h2 := Nat.le_ceil (4 * d / ε)
  linarith

end BohrSpreadHelpers

/-! ### Iterative Simultaneous Spreadness in Bohr Sets (`lem:simul-spread`) -/

section SimultaneousSpreadBohr

private lemma bohr_spread_step {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ε δ τ d σ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ0 : 0 < τ) {r i : ℕ}
    (col : G → Finset G) {R : BohrSpec G}
    (hτ_le : τ ≤ ε / (800 * (2 : ℝ) ^ d * (R.rank : ℝ)))
    (hσ0 : 0 < σ) (hC_reg : (R.dilate σ).IsRegular)
    {w : G} {x : G → G}
    (hdens : (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
        (#(w +ᵥ (R.dilate σ).toFinset) : ℝ) ≤
      ∑ g ∈ w +ᵥ (R.dilate σ).toFinset, (#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) ^ 2)
    (hnot : ¬ IsSimSpreadBohr R (w +ᵥ (R.dilate σ).toFinset) r δ (1 + ε)
      (fun g ↦ (-x g +ᵥ col g) ∩ R.toFinset)) :
    ∃ (R' : BohrSpec G) (c : ℝ) (w' : G) (x'' : G → G),
      R'.IsRegular ∧ R'.rank ≤ R.rank + r ∧
      (∀ ψ ∈ R'.freq, R'.width ψ ≤ 200 / 99) ∧
      δ * (#R.toFinset : ℝ) ≤ (#R'.toFinset : ℝ) ∧
      c ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      (R'.dilate (σ * τ * c)).IsRegular ∧
      (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d) * (#R'.toFinset : ℝ) ^ 2 *
          (#(w' +ᵥ (R'.dilate (σ * τ * c)).toFinset) : ℝ) ≤
        ∑ g ∈ w' +ᵥ (R'.dilate (σ * τ * c)).toFinset,
          (#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) ^ 2 := by
  classical
  set C_b : BohrSpec G := R.dilate σ
  set C : Finset G := C_b.toFinset
  rw [isSimSpreadBohr_def] at hnot
  push Not at hnot
  obtain ⟨B', hB'_reg, hB'_le, hB'_rk, hB'_sz, x', hlt⟩ := hnot
  let R' : BohrSpec G := capBohr B'
  have hR'_reg : R'.IsRegular := capBohr_isRegular hB'_reg
  have hR'_le : R' ≤ R := capBohr_le hB'_le
  have hR'_rk : R'.rank ≤ R.rank + r := by simpa [R', capBohr_rank] using hB'_rk
  have hR'_fin : R'.toFinset = B'.toFinset := by
    simpa [R', BohrSpec.dilate_one] using
      capBohr_dilate_toFinset B' (by norm_num : (99 / 100 : ℝ) ≤ 1)
  have hR'_sz : δ * (#R.toFinset : ℝ) ≤ (#R'.toFinset : ℝ) := by
    rwa [hR'_fin]
  let x'' : G → G := fun g ↦ x g + x' g
  have hsub_pt : ∀ g : G,
      (-x' g +ᵥ ((-x g +ᵥ col g) ∩ R.toFinset)) ∩ B'.toFinset ⊆
        (-x'' g +ᵥ col g) ∩ R'.toFinset := by
    intro g z hz
    rw [hR'_fin]
    simp only [Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add] at hz ⊢
    rcases hz with ⟨⟨y, ⟨⟨a, ha, rfl⟩, _⟩, rfl⟩, hzB⟩
    refine ⟨⟨a, ha, ?_⟩, hzB⟩
    dsimp [x'']
    abel
  let f : G → ℝ := fun g ↦
    if g ∈ w +ᵥ C then
      ((#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2
    else 0
  let fw : G → ℝ := fun g ↦ f (w + g)
  have hfw_nn : ∀ g : G, 0 ≤ fw g := fun g ↦ by
    dsimp [fw, f]
    split_ifs <;> positivity
  have hfw_le_one : ∀ g : G, fw g ≤ 1 := fun g ↦ by
    dsimp [fw, f]
    split_ifs
    · have hR'_pos : (0 : ℝ) < #R'.toFinset := Nat.cast_pos.mpr R'.card_toFinset_pos
      have hle : (#((-x'' (w + g) +ᵥ col (w + g)) ∩ R'.toFinset) : ℝ) ≤ #R'.toFinset :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hdiv : (#((-x'' (w + g) +ᵥ col (w + g)) ∩ R'.toFinset) : ℝ) /
          (#R'.toFinset : ℝ) ≤ 1 :=
        (div_le_one hR'_pos).mpr hle
      exact pow_le_one₀ (by positivity) hdiv
    · norm_num
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr C_b.card_toFinset_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hR'_pos : (0 : ℝ) < #R'.toFinset := Nat.cast_pos.mpr R'.card_toFinset_pos
  have hLinf : expectLinfNorm fw ≤ 1 := by
    rw [expectLinfNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_
    rw [abs_of_nonneg (hfw_nn g)]
    exact hfw_le_one g
  have hfw_avg :
      (1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) <
        expectInner fw (normalizedIndicator C) := by
    rw [expectInner_comm, expectInner_normalizedIndicator_eq]
    have hsum_eq : ∑ g ∈ C, fw g = ∑ g ∈ w +ᵥ C, f g := by
      refine Finset.sum_bij (fun g _ ↦ w + g) ?_ ?_ ?_ ?_
      · intro g hg; exact Finset.vadd_mem_vadd_finset hg
      · intro _ _ _ _ h; exact add_left_cancel h
      · intro h hh
        obtain ⟨g, hg, rfl⟩ := Finset.mem_vadd_finset.mp hh
        exact ⟨g, hg, rfl⟩
      · intro _ _; rfl
    have hsum_f : ∑ g ∈ w +ᵥ C, f g =
        ∑ g ∈ w +ᵥ C, ((#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      dsimp [f]; simp [hg]
    have hcard_le :
        ∑ g ∈ w +ᵥ C, ((#((-x' g +ᵥ ((-x g +ᵥ col g) ∩ R.toFinset)) ∩ B'.toFinset) : ℝ) /
            (#B'.toFinset : ℝ)) ^ 2 ≤
          ∑ g ∈ w +ᵥ C, ((#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [hR'_fin]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card (hR'_fin ▸ hsub_pt g)
    have hlt_dens :
        (1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) * (#C : ℝ) <
          ∑ g ∈ w +ᵥ C, ((#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
      have hbase :
          (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) * (#C : ℝ) ≤
            ∑ g ∈ w +ᵥ C, ((#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) / (#R.toFinset : ℝ)) ^ 2 := by
        have hrew :
            ∑ g ∈ w +ᵥ C, ((#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) / (#R.toFinset : ℝ)) ^ 2 =
              (∑ g ∈ w +ᵥ C, (#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) ^ 2) /
                (#R.toFinset : ℝ) ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div]
        rw [hrew, le_div_iff₀ (sq_pos_of_pos hR_pos)]
        have hcw : (#(w +ᵥ C) : ℝ) = (#C : ℝ) := by
          exact_mod_cast Finset.card_vadd_finset w C
        calc
          (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) * (#C : ℝ) * (#R.toFinset : ℝ) ^ 2
            = (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 * (#(w +ᵥ C) : ℝ) := by
                rw [hcw]; ring
          _ ≤ ∑ g ∈ w +ᵥ C, (#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) ^ 2 := hdens
      have h1e : (1 + ε) * ((1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) * (#C : ℝ)) ≤
          (1 + ε) * ∑ g ∈ w +ᵥ C,
            ((#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) / (#R.toFinset : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      exact (h1e.trans_lt (hlt.trans_le hcard_le)).trans_eq' (by ring)
    rw [hsum_eq, hsum_f]
    exact (lt_div_iff₀ hC_pos).mpr hlt_dens
  obtain ⟨c, hcIcc, hC'_reg⟩ := (R'.dilate (σ * τ)).exists_regular_dilate
  have hC'_reg' : (R'.dilate (σ * τ * c)).IsRegular := by
    rwa [← BohrSpec.dilate_dilate R' (mul_pos hσ0 hτ0).le c]
  let C'_b : BohrSpec G := R'.dilate (σ * τ * c)
  let C' : Finset G := C'_b.toFinset
  have hC'_sub : C' ⊆ (C_b.dilate τ).toFinset := by
    have h1 : C'_b ≤ R'.dilate (σ * τ) := by
      dsimp [C'_b]
      rw [← BohrSpec.dilate_dilate R' (mul_pos hσ0 hτ0).le c]
      calc
        (R'.dilate (σ * τ)).dilate c ≤ (R'.dilate (σ * τ)).dilate 1 :=
            BohrSpec.dilate_le_dilate _ hcIcc.2
        _ = R'.dilate (σ * τ) := BohrSpec.dilate_one _
    have h2 : R'.dilate (σ * τ) ≤ R.dilate (σ * τ) :=
      BohrSpec.subBohr_dilate hR'_le (mul_pos hσ0 hτ0).le
    have h3 : R.dilate (σ * τ) = C_b.dilate τ :=
      (BohrSpec.dilate_dilate R hσ0.le τ).symm
    exact BohrSpec.subBohr_toFinset_subset (h1.trans (h3 ▸ h2))
  let ν : G → ℝ := normalizedIndicator C'
  have hν_prob : IsProbDist ν := isProbDist_normalizedIndicator C'_b.toFinset_nonempty
  have hν_supp : ∀ y : G, ν y ≠ 0 → y ∈ (C_b.dilate τ).toFinset := by
    intro y hy
    by_contra hy_not
    have hyC' : y ∉ C' := fun h ↦ hy_not (hC'_sub h)
    exact hy (normalizedIndicator_eq_zero_of_notMem hyC')
  have happrox := C_b.abs_expectInner_expectConv_sub_le hC_reg hτ0.le hν_prob hν_supp fw
  have hrank_eq : (C_b.rank : ℝ) = (R.rank : ℝ) := by simp [C_b, BohrSpec.dilate_rank]
  have herr : 200 * expectLinfNorm fw * τ * (C_b.rank : ℝ) ≤
      (ε / 4) * (1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) := by
    have hR_rk_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hτ_mul : τ * (R.rank : ℝ) ≤ ε / (800 * (2 : ℝ) ^ d) := by
      have h := mul_le_mul_of_nonneg_right hτ_le hR_rk_pos.le
      refine h.trans_eq ?_
      field_simp [hR_rk_pos.ne', h2d_pos.ne']
    have hstep1 : 200 * expectLinfNorm fw * τ * (C_b.rank : ℝ) ≤
        200 * 1 * (τ * (R.rank : ℝ)) := by
      rw [hrank_eq]
      have h1 : 200 * expectLinfNorm fw ≤ 200 * 1 := by linarith
      have h2 : 0 ≤ τ * (R.rank : ℝ) := mul_nonneg hτ0.le hR_rk_pos.le
      calc
        200 * expectLinfNorm fw * τ * (R.rank : ℝ)
          = (200 * expectLinfNorm fw) * (τ * (R.rank : ℝ)) := by ring
        _ ≤ (200 * 1) * (τ * (R.rank : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
        _ = 200 * 1 * (τ * (R.rank : ℝ)) := by ring
    have hstep2 : 200 * 1 * (τ * (R.rank : ℝ)) ≤ (ε / 4) * (2 : ℝ) ^ (-d) := by
      have h2m : (2 : ℝ) ^ (-d) = ((2 : ℝ) ^ d)⁻¹ := Real.rpow_neg (by norm_num) d
      rw [h2m]
      calc
        200 * 1 * (τ * (R.rank : ℝ)) ≤ 200 * (ε / (800 * (2 : ℝ) ^ d)) := by linarith
        _ = (ε / 4) * ((2 : ℝ) ^ d)⁻¹ := by field_simp [h2d_pos.ne']; ring
    have h1p_ge : 1 ≤ (1 + ε) * (1 + ε / 2) ^ i := by
      have h1 : 1 ≤ 1 + ε := by linarith
      have h2 : 1 ≤ (1 + ε / 2) ^ i := one_le_pow₀ (by linarith)
      nlinarith
    calc
      200 * expectLinfNorm fw * τ * (C_b.rank : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ (-d) :=
          hstep1.trans hstep2
      _ ≤ (ε / 4) * (2 : ℝ) ^ (-d) * ((1 + ε) * (1 + ε / 2) ^ i) :=
          le_mul_of_one_le_right (by positivity) h1p_ge
      _ = (ε / 4) * (1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d) := by ring
  have hconv_lb :
      (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d) <
        expectInner (expectConv fw ν) (normalizedIndicator C) := by
    have habs := (abs_sub_le_iff.mp happrox).2
    have h1 : (1 - ε / 4) * ((1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d)) <
        expectInner fw (normalizedIndicator C) -
          200 * expectLinfNorm fw * τ * (C_b.rank : ℝ) := by
      nlinarith [hfw_avg, herr]
    have h2 : (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d) ≤
        (1 - ε / 4) * ((1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d)) := by
      have hlin : 1 + ε / 2 ≤ (1 - ε / 4) * (1 + ε) := by nlinarith
      calc
        (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d)
          = (1 + ε / 2) * ((1 + ε / 2) ^ i * (2 : ℝ) ^ (-d)) := by rw [pow_succ']; ring
        _ ≤ ((1 - ε / 4) * (1 + ε)) * ((1 + ε / 2) ^ i * (2 : ℝ) ^ (-d)) :=
            mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = (1 - ε / 4) * ((1 + ε) * (1 + ε / 2) ^ i * (2 : ℝ) ^ (-d)) := by ring
    linarith
  have hconv_eq :
      expectInner (expectConv fw ν) (normalizedIndicator C) =
        (∑ g ∈ C, (∑ h ∈ C', fw (g + h)) / (#C' : ℝ)) / (#C : ℝ) := by
    rw [expectInner_comm, expectInner_normalizedIndicator_eq]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hneg_eq : expectConv fw ν g = expectInner ν (fun h ↦ fw (g + h)) := by
      rw [expectConv_comm, expectConv_apply, expectInner_def]
      refine Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_
      simp only [Equiv.neg_apply, ← sub_eq_add_neg]
      have hν_neg : ν (-y) = ν y := by
        dsimp [ν]
        by_cases hy : y ∈ C'
        · have hy' : -y ∈ C' := C'_b.neg_mem_toFinset_iff.mpr hy
          rw [normalizedIndicator_eq_of_mem hy', normalizedIndicator_eq_of_mem hy]
        · have hy' : -y ∉ C' := fun hc ↦ hy (C'_b.neg_mem_toFinset_iff.mp hc)
          rw [normalizedIndicator_eq_zero_of_notMem hy', normalizedIndicator_eq_zero_of_notMem hy]
      rw [hν_neg]
    rw [hneg_eq, expectInner_normalizedIndicator_eq]
  rw [hconv_eq, lt_div_iff₀ hC_pos] at hconv_lb
  have hex_g : ∃ g₀ ∈ C, (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d) <
      (∑ h ∈ C', fw (g₀ + h)) / (#C' : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ g ∈ C, (∑ h ∈ C', fw (g + h)) / (#C' : ℝ) ≤
        ∑ _g ∈ C, (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d) :=
      Finset.sum_le_sum fun g hg ↦ hno g hg
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum_le
    linarith
  obtain ⟨g₀, _, hg₀⟩ := hex_g
  refine ⟨R', c, w + g₀, x'', hR'_reg, hR'_rk, fun ψ _ ↦ capBohr_width_le B' ψ,
    hR'_sz, hcIcc, hC'_reg', ?_⟩
  have hC'_pos : (0 : ℝ) < #C' := Nat.cast_pos.mpr C'_b.card_toFinset_pos
  rw [lt_div_iff₀ hC'_pos] at hg₀
  have hfw_le_sq :
      ∑ h ∈ C', fw (g₀ + h) ≤
        ∑ h ∈ (w + g₀) +ᵥ C',
          ((#((-x'' h +ᵥ col h) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
    calc
      ∑ h ∈ C', fw (g₀ + h)
        ≤ ∑ h ∈ C', ((#((-x'' ((w + g₀) + h) +ᵥ col ((w + g₀) + h)) ∩ R'.toFinset) : ℝ) /
            (#R'.toFinset : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          dsimp [fw, f]
          rw [← add_assoc w g₀ h]
          split_ifs
          · exact le_rfl
          · positivity
      _ = ∑ h ∈ (w + g₀) +ᵥ C',
            ((#((-x'' h +ᵥ col h) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
          refine Finset.sum_bij (fun h _ ↦ (w + g₀) + h) ?_ ?_ ?_ ?_
          · intro h hh; exact Finset.vadd_mem_vadd_finset hh
          · intro _ _ _ _ h; exact add_left_cancel h
          · intro y hy
            obtain ⟨h, hh, rfl⟩ := Finset.mem_vadd_finset.mp hy
            exact ⟨h, hh, rfl⟩
          · intro _ _; rfl
  have hnum_lt :
      (1 + ε / 2) ^ (i + 1) * (2 : ℝ) ^ (-d) * (#((w + g₀) +ᵥ C') : ℝ) <
        ∑ h ∈ (w + g₀) +ᵥ C',
          ((#((-x'' h +ᵥ col h) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
    have hcw : (#((w + g₀) +ᵥ C') : ℝ) = (#C' : ℝ) := by
      exact_mod_cast Finset.card_vadd_finset (w + g₀) C'
    rw [hcw]
    exact hg₀.trans_le hfw_le_sq
  have hsum_sq :
      ∑ h ∈ (w + g₀) +ᵥ C',
          (#((-x'' h +ᵥ col h) ∩ R'.toFinset) : ℝ) ^ 2 =
        (#R'.toFinset : ℝ) ^ 2 *
          ∑ h ∈ (w + g₀) +ᵥ C',
            ((#((-x'' h +ᵥ col h) ∩ R'.toFinset) : ℝ) / (#R'.toFinset : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [div_pow]
    field_simp [hR'_pos.ne']
  rw [hsum_sq]
  have hmul := mul_le_mul_of_nonneg_left hnum_lt.le (sq_nonneg (#R'.toFinset : ℝ))
  refine hmul.trans_eq' ?_
  dsimp [C']
  ring

/-- **Simultaneous Bohr spreadness via iterative density increment** (`lem:simul-spread`):
for `ε, δ ∈ (0, 1)`, `ρ₀ ∈ (0, 1]`, `r ≥ 1`, `d ≥ 0`, and `∑_{g ∈ G} |A_g|^2 ≥ 2^{-d} |G|^3`,
there exist a regular Bohr set `R` of rank `≤ 1 + r * k` (hence `≤ r * (1 + kMax)`), density
`≥ δ^k ≥ δ^{kMax}`, widths `≤ 200 / 99`, a regular dilate `R_ρ` with
`ρ₀ (τ / 2)^{kMax} ≤ ρ₀ (τ / 2)^k ≤ ρ ≤ ρ₀` (where `k ≤ kMax = ⌈4d / ε⌉₊` and
`τ = min (1 / 2) (ε / (800 · 2^d · rkMax))`), and shifts `w ∈ G`, `{x_g}` such that
`{(A_g - x_g) ∩ R}_{g ∈ w +ᵥ R_ρ}` is `(r, δ, 1 + ε)`-simultaneously spread in `R` and
satisfies `∑_{g ∈ w +ᵥ R_ρ} |(A_g - x_g) ∩ R|^2 ≥ 2^{-d} |R|^2 |R_ρ|`. -/
theorem exists_bohr_isSimSpreadBohr {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ε δ ρ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1) {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (col : G → Finset G)
    (hcol : (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 3 ≤ ∑ g : G, (#(col g) : ℝ) ^ 2) :
    let kMax := ⌈4 * d / ε⌉₊
    let rkMax := 1 + r * kMax
    let τ := min (1 / 2 : ℝ) (ε / (800 * (2 : ℝ) ^ d * (rkMax : ℝ)))
    ∃ (R : BohrSpec G) (ρ : ℝ) (w : G) (x : G → G) (k : ℕ),
      k ≤ kMax ∧
      R.IsRegular ∧ R.rank ≤ 1 + r * k ∧ R.rank ≤ r * (1 + kMax) ∧
      (∀ ψ ∈ R.freq, R.width ψ ≤ 200 / 99) ∧
      δ ^ k * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ) ∧
      δ ^ kMax * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ) ∧
      (R.dilate ρ).IsRegular ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ρ₀ * (τ / 2) ^ k ≤ ρ ∧ ρ₀ * (τ / 2) ^ kMax ≤ ρ ∧
      (1 ≤ k → ρ ≤ τ) ∧
      IsSimSpreadBohr R (w +ᵥ (R.dilate ρ).toFinset) r δ (1 + ε)
        (fun g ↦ (-x g +ᵥ col g) ∩ R.toFinset) ∧
      (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 * (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) ≤
        ∑ g ∈ w +ᵥ (R.dilate ρ).toFinset, (#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) ^ 2 := by
  classical
  intro kMax rkMax τ
  have hτ0 : 0 < τ := by
    refine lt_min (by norm_num) ?_
    have hrk_pos : (0 : ℝ) < rkMax := by positivity
    positivity
  have hτ_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_bound : τ ≤ ε / (800 * (2 : ℝ) ^ d * (rkMax : ℝ)) := min_le_right _ _
  have hrec : ∀ k : ℕ, k ≤ kMax →
      (∃ (R : BohrSpec G) (ρ : ℝ) (w : G) (x : G → G) (i : ℕ),
        i ≤ k ∧ R.IsRegular ∧ R.rank ≤ 1 + r * i ∧
        (∀ ψ ∈ R.freq, R.width ψ ≤ 200 / 99) ∧
        δ ^ i * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ) ∧
        (R.dilate ρ).IsRegular ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ₀ * (τ / 2) ^ i ≤ ρ ∧
        (1 ≤ i → ρ ≤ τ) ∧
        IsSimSpreadBohr R (w +ᵥ (R.dilate ρ).toFinset) r δ (1 + ε)
          (fun g ↦ (-x g +ᵥ col g) ∩ R.toFinset) ∧
        (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 * (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) ≤
          ∑ g ∈ w +ᵥ (R.dilate ρ).toFinset, (#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) ^ 2) ∨
      (∃ (R : BohrSpec G) (ρ : ℝ) (w : G) (x : G → G),
        R.IsRegular ∧ R.rank ≤ 1 + r * k ∧
        (∀ ψ ∈ R.freq, R.width ψ ≤ 200 / 99) ∧
        δ ^ k * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ) ∧
        (R.dilate ρ).IsRegular ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ₀ * (τ / 2) ^ k ≤ ρ ∧
        (1 ≤ k → ρ ≤ τ) ∧
        (1 + ε / 2) ^ k * (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
            (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) ≤
          ∑ g ∈ w +ᵥ (R.dilate ρ).toFinset, (#((-x g +ᵥ col g) ∩ R.toFinset) : ℝ) ^ 2) := by
    intro k hk_le
    induction k with
    | zero =>
      let R0 := BohrSpec.univ G
      let w0 : G := 0
      let x0 : G → G := fun _ ↦ 0
      have hC0 : (R0.dilate ρ₀).toFinset = Finset.univ := bohr_univ_dilate_toFinset hρ₀0.le
      have hC0_reg : (R0.dilate ρ₀).IsRegular := bohr_univ_dilate_isRegular hρ₀0.le
      have hbase_sum :
          (1 + ε / 2) ^ 0 * (2 : ℝ) ^ (-d) * (#R0.toFinset : ℝ) ^ 2 *
              (#(w0 +ᵥ (R0.dilate ρ₀).toFinset) : ℝ) ≤
            ∑ g ∈ w0 +ᵥ (R0.dilate ρ₀).toFinset,
              (#((-x0 g +ᵥ col g) ∩ R0.toFinset) : ℝ) ^ 2 := by
        have h1 : (1 + ε / 2) ^ 0 * (2 : ℝ) ^ (-d) * (#R0.toFinset : ℝ) ^ 2 *
            (#(w0 +ᵥ (R0.dilate ρ₀).toFinset) : ℝ) =
            (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 3 := by
          rw [Finset.card_vadd_finset, hC0]
          simp only [R0, BohrSpec.univ_toFinset, Finset.card_univ, pow_zero, one_mul]
          ring
        rw [h1]
        refine hcol.trans_eq ?_
        rw [hC0]
        have hw_univ : w0 +ᵥ (Finset.univ : Finset G) = Finset.univ := by simp
        rw [hw_univ]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [R0, x0, BohrSpec.univ_toFinset]
      by_cases hsp : IsSimSpreadBohr R0 (w0 +ᵥ (R0.dilate ρ₀).toFinset) r δ (1 + ε)
          (fun g ↦ (-x0 g +ᵥ col g) ∩ R0.toFinset)
      · left
        refine ⟨R0, ρ₀, w0, x0, 0, le_rfl, BohrSpec.isRegular_univ, by simp [R0], ?_, ?_,
          hC0_reg, hρ₀0, le_rfl, by simp, fun h ↦ by omega, hsp, ?_⟩
        · intro ψ hψ
          rw [BohrSpec.univ_freq, Finset.mem_singleton] at hψ
          subst hψ
          rw [BohrSpec.univ_width_zero]
          norm_num
        · simp [R0, BohrSpec.univ_toFinset]
        · simpa using hbase_sum
      · right
        refine ⟨R0, ρ₀, w0, x0, BohrSpec.isRegular_univ, by simp [R0], ?_, ?_,
          hC0_reg, hρ₀0, le_rfl, by simp, fun h ↦ by omega, hbase_sum⟩
        · intro ψ hψ
          rw [BohrSpec.univ_freq, Finset.mem_singleton] at hψ
          subst hψ
          rw [BohrSpec.univ_width_zero]
          norm_num
        · simp [R0, BohrSpec.univ_toFinset]
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk_le) with
        ⟨R, ρ, w, x, i, hik, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
        ⟨R, ρ, w, x, hR_reg, hR_rk, hR_w, hR_sz, hC_reg, hρ0, hρ_le, hρ_lb, hρ_tau, hdens⟩
      · left
        exact ⟨R, ρ, w, x, i, hik.trans (Nat.le_succ k), h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          h11⟩
      · by_cases hsp : IsSimSpreadBohr R (w +ᵥ (R.dilate ρ).toFinset) r δ (1 + ε)
            (fun g ↦ (-x g +ᵥ col g) ∩ R.toFinset)
        · left
          refine ⟨R, ρ, w, x, k, Nat.le_succ k, hR_reg, hR_rk, hR_w, hR_sz, hC_reg, hρ0, hρ_le,
            hρ_lb, hρ_tau, hsp, ?_⟩
          have h1p : 1 ≤ (1 + ε / 2) ^ k := one_le_pow₀ (by linarith)
          have hle_rhs : (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
              (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) ≤
              (1 + ε / 2) ^ k * (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
                (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) := by
            have hn : 0 ≤ (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
                (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) := by positivity
            calc
              (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 * (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ)
                ≤ (1 + ε / 2) ^ k * ((2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
                    (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ)) := le_mul_of_one_le_left hn h1p
              _ = _ := by ring
          exact hle_rhs.trans hdens
        · have hR_rk_le : R.rank ≤ rkMax := by
            dsimp [rkMax]
            exact hR_rk.trans
              (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.le_of_succ_le hk_le)) 1)
          have hτ_R : τ ≤ ε / (800 * (2 : ℝ) ^ d * (R.rank : ℝ)) := by
            refine hτ_bound.trans ?_
            have hR_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
            gcongr
          obtain ⟨R', c, w', x'', hR'_reg, hR'_rk, hR'_w, hR'_sz, hcIcc, hC'_reg, hdens'⟩ :=
            bohr_spread_step hε0 hε1 hτ0 col hτ_R hρ0 hC_reg hdens hsp
          right
          have hc0 : 0 < c := by linarith [hcIcc.1]
          have hρ'_0 : 0 < ρ * τ * c := mul_pos (mul_pos hρ0 hτ0) hc0
          have hτc_le_1 : τ * c ≤ 1 := by nlinarith [hcIcc.2]
          have hρ'_le : ρ * τ * c ≤ ρ₀ := by
            calc ρ * τ * c = ρ * (τ * c) := mul_assoc _ _ _
              _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hτc_le_1 hρ0.le
              _ ≤ ρ₀ := by linarith
          have hρ'_lb : ρ₀ * (τ / 2) ^ (k + 1) ≤ ρ * τ * c := by
            calc ρ₀ * (τ / 2) ^ (k + 1) = (ρ₀ * (τ / 2) ^ k) * (τ * (1 / 2 : ℝ)) := by
                  rw [pow_succ]; ring
              _ ≤ ρ * (τ * c) := mul_le_mul hρ_lb
                  (mul_le_mul_of_nonneg_left hcIcc.1 hτ0.le) (by positivity) hρ0.le
              _ = ρ * τ * c := by ring
          have hρ'_tau : ρ * τ * c ≤ τ := by
            have hρc_le_1 : ρ * c ≤ 1 := by nlinarith [hρ_le, hρ₀1, hcIcc.2]
            calc ρ * τ * c = (ρ * c) * τ := by ring
              _ ≤ 1 * τ := mul_le_mul_of_nonneg_right hρc_le_1 hτ0.le
              _ = τ := one_mul τ
          refine ⟨R', ρ * τ * c, w', x'', hR'_reg, ?_, hR'_w, ?_, hC'_reg, hρ'_0, hρ'_le,
            hρ'_lb, fun _ ↦ hρ'_tau, hdens'⟩
          · calc R'.rank ≤ R.rank + r := hR'_rk
              _ ≤ (1 + r * k) + r := Nat.add_le_add_right hR_rk r
              _ = 1 + r * (k + 1) := by ring
          · calc δ ^ (k + 1) * (Fintype.card G : ℝ) = δ * (δ ^ k * (Fintype.card G : ℝ)) := by
                  rw [pow_succ']; ring
              _ ≤ δ * (#R.toFinset : ℝ) := mul_le_mul_of_nonneg_left hR_sz hδ0.le
              _ ≤ (#R'.toFinset : ℝ) := hR'_sz
  rcases hrec kMax le_rfl with
    ⟨R, ρ, w, x, i, hik, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
    ⟨R, ρ, w, x, hR_reg, hR_rk, hR_w, hR_sz, hC_reg, hρ0, hρ_le, hρ_lb, hρ_tau, hdens⟩
  · have hrk_ub : R.rank ≤ r * (1 + kMax) := by
      calc
        R.rank ≤ 1 + r * i := h2
        _ ≤ r + r * kMax := Nat.add_le_add hr (Nat.mul_le_mul_left r hik)
        _ = r * (1 + kMax) := by ring
    have hδ_ub : δ ^ kMax * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ0.le hδ1.le hik)
        (Nat.cast_nonneg _)).trans h4
    have hρ_ub : ρ₀ * (τ / 2) ^ kMax ≤ ρ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by linarith) hik)
        hρ₀0.le).trans h8
    exact ⟨R, ρ, w, x, i, hik, h1, h2, hrk_ub, h3, h4, hδ_ub, h5, h6, h7, h8, hρ_ub, h9, h10, h11⟩
  · by_cases hsp : IsSimSpreadBohr R (w +ᵥ (R.dilate ρ).toFinset) r δ (1 + ε)
        (fun g ↦ (-x g +ᵥ col g) ∩ R.toFinset)
    · have h1p : 1 ≤ (1 + ε / 2) ^ kMax := one_le_pow₀ (by linarith)
      have hle_rhs : (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
          (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) ≤
          (1 + ε / 2) ^ kMax * (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
            (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) := by
        have hn : 0 ≤ (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
            (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) := by positivity
        calc
          (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 * (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ)
            ≤ (1 + ε / 2) ^ kMax * ((2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) ^ 2 *
                (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ)) := le_mul_of_one_le_left hn h1p
          _ = _ := by ring
      have hrk_ub : R.rank ≤ r * (1 + kMax) := by
        calc
          R.rank ≤ 1 + r * kMax := hR_rk
          _ ≤ r + r * kMax := Nat.add_le_add_right hr _
          _ = r * (1 + kMax) := by ring
      exact ⟨R, ρ, w, x, kMax, le_rfl, hR_reg, hR_rk, hrk_ub, hR_w, hR_sz, hR_sz, hC_reg, hρ0,
        hρ_le, hρ_lb, hρ_lb, hρ_tau, hsp, hle_rhs.trans hdens⟩
    · have hR_rk_le : R.rank ≤ rkMax := hR_rk
      have hτ_R : τ ≤ ε / (800 * (2 : ℝ) ^ d * (R.rank : ℝ)) := by
        refine hτ_bound.trans ?_
        have hR_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
        gcongr
      obtain ⟨R', c, w', x'', _, _, _, _, _, hC'_reg, hdens'⟩ :=
        bohr_spread_step hε0 hε1 hτ0 col hτ_R hρ0 hC_reg hdens hsp
      have hsum_ub :
          ∑ g ∈ w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset,
              (#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) ^ 2 ≤
            (#R'.toFinset : ℝ) ^ 2 * (#(w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset) : ℝ) := by
        calc
          ∑ g ∈ w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset,
              (#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) ^ 2
            ≤ ∑ _g ∈ w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset, (#R'.toFinset : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun g _ ↦ ?_
                have hle : (#((-x'' g +ᵥ col g) ∩ R'.toFinset) : ℝ) ≤ #R'.toFinset :=
                  Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
          _ = (#R'.toFinset : ℝ) ^ 2 * (#(w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hprod_pos :
          0 < (#R'.toFinset : ℝ) ^ 2 * (#(w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset) : ℝ) := by
        have hr' : 0 < #R'.toFinset := R'.card_toFinset_pos
        have hc' : 0 < #(w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset) := by
          rw [Finset.card_vadd_finset]
          exact (R'.dilate (ρ * τ * c)).card_toFinset_pos
        positivity
      have hle_1 : (1 + ε / 2) ^ (kMax + 1) * (2 : ℝ) ^ (-d) ≤ 1 := by
        have hcomb := hdens'.trans hsum_ub
        have hcomb' : ((1 + ε / 2) ^ (kMax + 1) * (2 : ℝ) ^ (-d)) *
            ((#R'.toFinset : ℝ) ^ 2 * (#(w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset) : ℝ)) ≤
            1 * ((#R'.toFinset : ℝ) ^ 2 * (#(w' +ᵥ (R'.dilate (ρ * τ * c)).toFinset) : ℝ)) := by
          linarith
        exact le_of_mul_le_mul_right hcomb' hprod_pos
      have hle_2d : (1 + ε / 2) ^ (kMax + 1) ≤ (2 : ℝ) ^ d := by
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have h2m : (2 : ℝ) ^ (-d) = ((2 : ℝ) ^ d)⁻¹ := Real.rpow_neg (by norm_num) d
        rw [h2m] at hle_1
        have := mul_le_mul_of_nonneg_right hle_1 h2d_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ h2d_pos.ne', mul_one, one_mul] at this
      have hk_le' : kMax + 1 ≤ kMax := bohr_iter_bound hε0 hε1 hd hle_2d
      omega

end SimultaneousSpreadBohr

end Papers.arxiv_2404_07380

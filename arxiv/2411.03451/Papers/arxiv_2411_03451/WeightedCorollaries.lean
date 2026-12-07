module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_03451.Applications
public import Papers.arxiv_2411_03451.UnweightedCorollaries
public import Papers.arxiv_2411_03451.WeightedSparsifier

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Sparsification Applications (§6.5)

Formalization of the weighted sparsification applications in §6.5 of `arXiv:2411.03451v2`
(*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan
Guruswami), proved under standard Lean axioms.

## Main declarations

- `wsprCode_groupSupportCode_bound`, `exists_isWeightedGroupCodeSparsifier_bound` (§6.5.1, Theorem
  6.8): weighted sparsifiers for non-Abelian group codes `H ≤ G^ι` of support size
  `≤ 4_000_000_000 * log_2 |H| * log_2^7(4m) / ε^2` for any non-negative weights `w₀ : ι → ℝ_{≥ 0}`.
- `wsprCSP_dichotomy_carbonnel` (§6.5.2, Theorem 6.10): maximum-size dichotomy for weighted CSP
  sparsification: `wSPR(R, n, ε) = Ω(n^r)` iff `HasTwoCubeCopy Rᶜ` (equivalently `R` intersects
  some `2`-subcube in a single tuple); otherwise
  `wSPR(R, n, ε) = O(n^{r - 2^{1 - r}} * (log_2(4n))^7 / ε^2)` uniformly over `ε ∈ (0, 1)`.
- `wsprCSP_maltsev_bound`, `wsprCSP_maltsev_isBigO` (§6.5.3, Theorem 6.12): weighted sparsification
  of Mal'tsev predicate complements in size `O_D(n * (r * log_2(4n))^7 / ε^2)` uniformly over
  `ε ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset Filter Asymptotics
open scoped BigOperators

section WeightedGroupSparsifier

/-- Weighted sparsity bound for finite non-Abelian group support codes (§6.5.1, Theorem 6.8):
for any finite group `G`, subgroup `H ≤ G^ι`, and `ε ∈ (0, 1)`,
`wSPR(C_H, ε) ≤ 4_000_000_000 * log_2 |H| * log_2^7(4 * |ι|) / ε^2`. -/
theorem wsprCode_groupSupportCode_bound {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (wsprCode (groupSupportCode H) ε : ℝ) ≤
      4000000000 * Real.logb 2 (Fintype.card H) *
        (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  have hcode := (wsprCode_bounds (groupSupportCode H) hε0 hε1).2
  have hcl := clCode_groupSupportCode_le_log H
  have hlog_nn : 0 ≤ (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm0 | hm_pos
    · simp [hm0]
    · have : 0 ≤ Real.logb 2 (4 * (Fintype.card ι : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card ι))
      positivity
  refine hcode.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl (by norm_num)) hlog_nn

/-- Existence of sparse weighted `(w₀, ε)`-sparsifiers for any finite group code `H ≤ G^ι` and
non-negative input weight function `w₀ : ι → ℝ_{≥ 0}` (§6.5.1, Theorem 6.8). -/
theorem exists_isWeightedGroupCodeSparsifier_bound {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] (H : Subgroup (ι → G)) [Fintype H] {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w : ι → ℝ, IsWeightedGroupCodeSparsifier H w₀ ε w ∧
      (weightSuppCard w : ℝ) ≤
        4000000000 * Real.logb 2 (Fintype.card H) *
          (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  cases nonempty_fintype G
  obtain ⟨w, hw, hcard⟩ :=
    exists_isWeightedCodeSparsifier_eq_wsprCodeFixed (groupSupportCode H) hw₀ hε0.le
  have hbound := wsprCodeFixed_le_of_nonneg (groupSupportCode H) hw₀ hε0 hε1
  have hcl := clCode_groupSupportCode_le_log H
  have hlog_nn : 0 ≤ (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm0 | hm_pos
    · simp [hm0]
    · have : 0 ≤ Real.logb 2 (4 * (Fintype.card ι : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card ι))
      positivity
  refine ⟨w, (isWeightedGroupCodeSparsifier_iff_isWeightedCodeSparsifier H w₀ ε w).mpr hw, ?_⟩
  rw [hcard]
  refine hbound.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl (by norm_num)) hlog_nn

end WeightedGroupSparsifier

section WeightedCarbonnelSparsifier

private lemma log_le_inv_alpha_rpow_w {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have hx_pos : 0 < x := by positivity
  have h1 : Real.log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)]
  rw [Real.log_rpow hx_pos] at h1
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)

/-- Carbonnel maximum-size dichotomy for weighted CSP sparsification (§6.5.2, Theorem 6.10):
for `r ≥ 1`, for every `ε ∈ (0, 1)`, `wSPR(R, n, ε) = Ω(n^r)` iff `HasTwoCubeCopy Rᶜ`
(equivalently `R` intersects some `2`-subcube in a single tuple); otherwise
`wSPR(R, n, ε) = O(n^{r - 2^{1 - r}} * (log_2(4n))^7 / ε^2)` uniformly over `ε ∈ (0, 1)`. -/
theorem wsprCSP_dichotomy_carbonnel {r : ℕ} {D : Type*} [Finite D] (R : Set (Fin r → D))
    (hr : 1 ≤ r) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (((fun n : ℕ ↦ (n : ℝ) ^ r) =O[atTop] fun n ↦ (wsprCSP R n ε : ℝ)) ↔
        HasTwoCubeCopy Rᶜ)) ∧
      (¬ HasTwoCubeCopy Rᶜ →
        (fun p : ℕ × ℝ ↦ (wsprCSP R p.1 p.2 : ℝ))
          =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
          fun p ↦ (p.1 : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
            (Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2) := by
  have hdich := clCSP_dichotomy_carbonnel (R := Rᶜ) hr
  have hupper : ¬ HasTwoCubeCopy Rᶜ →
      (fun p : ℕ × ℝ ↦ (wsprCSP R p.1 p.2 : ℝ))
        =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
        fun p ↦ (p.1 : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
          (Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2 := fun hnot ↦ by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hdich.2 hnot)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    refine IsBigO.of_bound (4000000000 * (r : ℝ) ^ 7 * max C 0)
      (Filter.eventually_prod_principal_iff.mpr
        (eventually_atTop.mpr ⟨max N 1, fun n hn ε hε ↦ ?_⟩))
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hwspr := (wsprCSP_bounds R hr hn1 hε0 hε1).2
    have hNn := hN n (le_trans (le_max_left N 1) hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hNn
    have hlog_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; linarith)
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcl_le : (clCSP Rᶜ n : ℝ) ≤
        max C 0 * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) :=
      hNn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow_nn)
    refine hwspr.trans ?_
    rw [mul_pow, show 4000000000 * (clCSP Rᶜ n : ℝ) *
        ((r : ℝ) ^ 7 * (Real.logb 2 (4 * (n : ℝ))) ^ 7) / ε ^ 2 =
        4000000000 * (r : ℝ) ^ 7 * (clCSP Rᶜ n : ℝ) *
          ((Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) by ring]
    have hmul : 4000000000 * (r : ℝ) ^ 7 * (clCSP Rᶜ n : ℝ) ≤
        4000000000 * (r : ℝ) ^ 7 * (max C 0 * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcl_le (by positivity)
    calc 4000000000 * (r : ℝ) ^ 7 * (clCSP Rᶜ n : ℝ) *
          ((Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2)
        ≤ (4000000000 * (r : ℝ) ^ 7 *
            (max C 0 * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))))) *
            ((Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 4000000000 * (r : ℝ) ^ 7 * max C 0 *
            ((n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
              (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := by ring
  refine ⟨fun {ε} hε0 hε1 ↦ ⟨fun hO ↦ by_contra fun hnot ↦ ?_, fun hcube ↦ ?_⟩, hupper⟩
  · obtain ⟨C', hC'⟩ := isBigO_iff.mp (hupper hnot)
    rw [Filter.eventually_prod_principal_iff] at hC'
    have hupper_eps : (fun n : ℕ ↦ (wsprCSP R n ε : ℝ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
          (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 :=
      IsBigO.of_bound C' (hC'.mono fun n hn ↦ hn ε ⟨hε0, hε1⟩)
    have hO' := hO.trans hupper_eps
    obtain ⟨C, hC⟩ := isBigO_iff.mp hO'
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let δ : ℝ := (2 : ℝ) ^ (1 - (r : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
    let α : ℝ := δ / 14
    have hα_pos : 0 < α := by positivity
    have hlog_bound : ∀ n : ℕ, 1 ≤ n →
        (Real.logb 2 (4 * (n : ℝ))) ^ 7 ≤ (4 / (α * Real.log 2)) ^ 7 * (n : ℝ) ^ (δ / 2) :=
      fun n hn ↦ by
        have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        have h4n_ge1 : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog_4n : Real.log (4 * (n : ℝ)) ≤ 4 * α⁻¹ * (n : ℝ) ^ α := by
          have hl : Real.log (4 * (n : ℝ)) = Real.log 4 + Real.log (n : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
          have h4 : Real.log 4 ≤ 4 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hln := log_le_inv_alpha_rpow_w hn_real hα_pos
          have hpow_ge1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_real hα_pos.le
          have h4_le_inv : (4 : ℝ) ≤ α⁻¹ := by
            rw [← one_div, le_div_iff₀ hα_pos]
            have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (by have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith)
            dsimp only [α]; linarith
          have hln4 : (4 : ℝ) ≤ α⁻¹ * (n : ℝ) ^ α := by
            calc (4 : ℝ) ≤ α⁻¹ := h4_le_inv
              _ = α⁻¹ * 1 := (mul_one _).symm
              _ ≤ α⁻¹ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow_ge1 (inv_nonneg.mpr hα_pos.le)
          nlinarith
        have hlogb_le : Real.logb 2 (4 * (n : ℝ)) ≤
            (4 / (α * Real.log 2)) * (n : ℝ) ^ α := by
          rw [Real.logb, div_le_iff₀ hlog2_pos]
          calc Real.log (4 * (n : ℝ)) ≤ 4 * α⁻¹ * (n : ℝ) ^ α := hlog_4n
            _ = (4 / (α * Real.log 2)) * (n : ℝ) ^ α * Real.log 2 := by
                field_simp [hα_pos.ne', hlog2_pos.ne']
        have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) := Real.logb_nonneg (by norm_num) h4n_ge1
        calc (Real.logb 2 (4 * (n : ℝ))) ^ 7
            ≤ ((4 / (α * Real.log 2)) * (n : ℝ) ^ α) ^ 7 :=
              pow_le_pow_left₀ hlogb_nn hlogb_le 7
          _ = (4 / (α * Real.log 2)) ^ 7 * ((n : ℝ) ^ α) ^ 7 := by rw [mul_pow]
          _ = (4 / (α * Real.log 2)) ^ 7 * (n : ℝ) ^ (δ / 2) := by
              congr 1
              rw [← Real.rpow_natCast ((n : ℝ) ^ α) 7, ← Real.rpow_mul (Nat.cast_nonneg n),
                show α * ((7 : ℕ) : ℝ) = δ / 2 by push_cast; dsimp only [α]; ring]
    let K : ℝ := max C 0 * (4 / (α * Real.log 2)) ^ 7 / ε ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually_gt_atTop K)
    let n : ℕ := max (max N M) 1
    have hn1 : 1 ≤ n := le_max_right _ 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1 := hN n (le_trans (le_max_left N M) (le_max_left _ 1))
    have h2 := hM n (le_trans (le_max_right N M) (le_max_left _ 1))
    have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; linarith)
    rw [Real.norm_of_nonneg (pow_nonneg hn_pos.le r), Real.norm_of_nonneg (by positivity)] at h1
    have hprod : (n : ℝ) ^ ((r : ℝ) - δ) * (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 ≤
        ((4 / (α * Real.log 2)) ^ 7 / ε ^ 2) * (n : ℝ) ^ ((r : ℝ) - δ / 2) := by
      have hsub : (n : ℝ) ^ ((r : ℝ) - δ) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ ((r : ℝ) - δ / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc (n : ℝ) ^ ((r : ℝ) - δ) * (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2
          ≤ (n : ℝ) ^ ((r : ℝ) - δ) *
              ((4 / (α * Real.log 2)) ^ 7 * (n : ℝ) ^ (δ / 2)) / ε ^ 2 := by
            gcongr; exact hlog_bound n hn1
        _ = ((4 / (α * Real.log 2)) ^ 7 / ε ^ 2) *
              ((n : ℝ) ^ ((r : ℝ) - δ) * (n : ℝ) ^ (δ / 2)) := by ring
        _ = ((4 / (α * Real.log 2)) ^ 7 / ε ^ 2) * (n : ℝ) ^ ((r : ℝ) - δ / 2) := by rw [hsub]
    have hle_K : (n : ℝ) ^ r ≤ K * (n : ℝ) ^ ((r : ℝ) - δ / 2) := by
      calc (n : ℝ) ^ r
          ≤ C * ((n : ℝ) ^ ((r : ℝ) - δ) * (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := h1
        _ ≤ max C 0 * ((n : ℝ) ^ ((r : ℝ) - δ) * (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := by
            gcongr; exact le_max_left C 0
        _ ≤ max C 0 * (((4 / (α * Real.log 2)) ^ 7 / ε ^ 2) * (n : ℝ) ^ ((r : ℝ) - δ / 2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = K * (n : ℝ) ^ ((r : ℝ) - δ / 2) := by dsimp only [K]; ring
    rw [show (n : ℝ) ^ r = (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ ((r : ℝ) - δ / 2) by
      rw [← Real.rpow_add hn_pos, show δ / 2 + ((r : ℝ) - δ / 2) = r by ring,
        Real.rpow_natCast]] at hle_K
    have hdiv := le_of_mul_le_mul_right hle_K (Real.rpow_pos_of_pos hn_pos _)
    linarith
  · have hspr_O := (sprCSP_dichotomy_carbonnel R hr).1 hε0 hε1 |>.mpr hcube
    have hle_wspr : (fun n : ℕ ↦ (sprCSP R n ε : ℝ)) =O[atTop] fun n ↦ (wsprCSP R n ε : ℝ) :=
      IsBigO.of_bound 1 (eventually_atTop.mpr ⟨0, fun n _ ↦ by
        rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast sprCSP_le_wsprCSP R n ε⟩)
    exact hspr_O.trans hle_wspr

end WeightedCarbonnelSparsifier

section WeightedMaltsev

/-- Weighted Mal'tsev sparsification (§6.5.3, Theorem 6.12): for every Mal'tsev predicate `R ⊆ D^r`
on a finite domain `D` (`1 ≤ r`, `1 ≤ n`, `ε ∈ (0, 1)`),
`wSPR(Rᶜ, n, ε) ≤ 4_000_000_000 * (|D| * (|D| - 1) * n + 2) * (r * log_2(4n))^7 / ε^2`. -/
theorem wsprCSP_maltsev_bound {r n : ℕ} {D : Type*} [Fintype D] {φ : D → D → D → D}
    {R : Set (Fin r → D)} (hR : IsMaltsevPred φ R) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (wsprCSP Rᶜ n ε : ℝ) ≤
      4000000000 * ((Fintype.card D * (Fintype.card D - 1) * n + 2 : ℕ) : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by
  have hwspr := (wsprCSP_bounds Rᶜ hr hn hε0 hε1).2
  rw [compl_compl] at hwspr
  have hcl : (clCSP R n : ℝ) ≤ ((Fintype.card D * (Fintype.card D - 1) * n + 2 : ℕ) : ℝ) := by
    exact_mod_cast clCSP_le_of_isMaltsevPred hR n
  have hlog_nn : 0 ≤ ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by
    have : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
    positivity
  refine hwspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl (by norm_num)) hlog_nn

/-- Asymptotic weighted Mal'tsev sparsification (§6.5.3, Theorem 6.12), uniform over `ε ∈ (0, 1)`:
`wSPR(Rᶜ, n, ε) = O_D(n * (r * log_2(4n))^7 / ε^2)`. -/
theorem wsprCSP_maltsev_isBigO {r : ℕ} {D : Type*} [Finite D] {φ : D → D → D → D}
    {R : Set (Fin r → D)} (hR : IsMaltsevPred φ R) (hr : 1 ≤ r) :
    (fun p : ℕ × ℝ ↦ (wsprCSP Rᶜ p.1 p.2 : ℝ))
      =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (p.1 : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2 := by
  cases nonempty_fintype D
  refine IsBigO.of_bound (4000000000 * ((Fintype.card D * (Fintype.card D - 1) + 2 : ℕ) : ℝ))
    (Filter.eventually_prod_principal_iff.mpr (eventually_atTop.mpr ⟨1, fun n hn ε hε ↦ ?_⟩))
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hb := wsprCSP_maltsev_bound hR hr hn hε0 hε1
  have hlog_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcard : Fintype.card D * (Fintype.card D - 1) * n + 2 ≤
      (Fintype.card D * (Fintype.card D - 1) + 2) * n := by nlinarith
  have hcard_r : ((Fintype.card D * (Fintype.card D - 1) * n + 2 : ℕ) : ℝ) ≤
      ((Fintype.card D * (Fintype.card D - 1) + 2 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast hcard
  refine hb.trans ?_
  calc 4000000000 * ((Fintype.card D * (Fintype.card D - 1) * n + 2 : ℕ) : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2
      ≤ 4000000000 * (((Fintype.card D * (Fintype.card D - 1) + 2 : ℕ) : ℝ) * (n : ℝ)) *
          ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by gcongr
    _ = 4000000000 * ((Fintype.card D * (Fintype.card D - 1) + 2 : ℕ) : ℝ) *
          ((n : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := by ring

end WeightedMaltsev

end Papers.arxiv_2411_03451

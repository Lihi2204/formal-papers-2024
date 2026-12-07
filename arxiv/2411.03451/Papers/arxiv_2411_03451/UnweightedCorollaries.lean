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
public import Papers.arxiv_2411_03451.CodeSparsifier
public import Papers.arxiv_2411_03451.UnresolvedPredicates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unweighted Sparsification Applications (§6, §7.4 / Theorem 1.4, §8.1)

Formalization of the unweighted sparsification corollaries of `thm:main-code` and `thm:main` in
`arXiv:2411.03451v2` (*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek
and Venkatesan Guruswami), proved under standard Lean axioms.

## Main declarations

- `sprCode_groupSupportCode_bound`, `exists_isGroupCodeSparsifier_bound` (§6.1,
  `thm:group-sparsifier` / Theorem 6.1): non-Abelian group code sparsifiers of size
  `≤ 400 * log_2 |H| * log_2^7(4m) / ε^2`.
- `hasTwoCubeCopy_compl_iff_card_univ_one`, `sprCSP_dichotomy_carbonnel` (§6.2, Theorem 6.3):
  maximum-size sparsification dichotomy `Ω(n^r)` vs
  `O(n^{r - 2^{1 - r}} * (r log_2(4n))^7 / ε^2)` uniformly in `ε ∈ (0, 1)`.
- `sprCSP_maltsev_bound`, `sprCSP_maltsev_isBigO` (§6.3, `thm:maltsev-spr` / Theorem 6.5): Mal'tsev
  predicate complement sparsification `O_D(n (r log_2(4n))^7 / ε^2)` uniformly in `ε ∈ (0, 1)`.
- `sprCSP_compl_minor_bound`, `sprCSP_compl_proj_surjective_isBigO`,
  `sprCSP_compl_proj_bijective_bound`, `sprCSP_compl_domainRestrict_bound`,
  `sprCSP_union_bound` (§6.4, Theorem 6.7): gadget reductions for unweighted CSP sparsification.
- `sprCSP_threeLinStar_compl_zmod_three_bounds` (§1 & §7.4, `thm:3linG-intro` / Theorem 1.4
  sparsification part): non-integral sparsification exponent bounds `Ω(n^{1.5})` and
  `O(n^{1.6} (log n)^8 / ε^2)` uniformly in `ε ∈ (0, 1)` for `overline{3LIN*_{Z/3Z}}`.
- `sprCSP_bckPredicate_compl_isBigO` (§8.1 corollary): `O(n^{1.5} (log n)^8 / ε^2)` sparsification
  uniformly in `ε ∈ (0, 1)` for `overline{BCK}`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset Filter Asymptotics
open scoped BigOperators

section GroupSparsifier

/-- Explicit sparsifiability bound for non-Abelian group codes (`thm:group-sparsifier` / Theorem
6.1, §6.1): for any finite group `G`, subgroup `H ≤ G^ι`, and `ε ∈ (0, 1)`,
`SPR(C_H, ε) ≤ 400 * log_2 |H| * log_2^7(4 * |ι|) / ε^2`. -/
theorem sprCode_groupSupportCode_bound {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCode (groupSupportCode H) ε : ℝ) ≤
      400 * Real.logb 2 (Fintype.card H) *
        (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  have hcode := sprCode_le_precise (groupSupportCode H) hε0 hε1
  have hnrd := nrdCode_groupSupportCode_le_log H
  have hlog_nn : 0 ≤ (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm0 | hm_pos
    · simp [hm0]
    · have : 0 ≤ Real.logb 2 (4 * (Fintype.card ι : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card ι))
      positivity
  refine hcode.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnrd (by norm_num)) hlog_nn

/-- Explicit `ε`-sparsifier existence for any finite group code `H ≤ G^ι` (`thm:group-sparsifier` /
Theorem 6.1, §6.1). -/
theorem exists_isGroupCodeSparsifier_bound {G ι : Type*} [Group G] [Finite G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w : ι → ℝ, IsGroupCodeSparsifier H ε w ∧
      (weightSuppCard w : ℝ) ≤
        400 * Real.logb 2 (Fintype.card H) *
          (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  cases nonempty_fintype G
  obtain ⟨w, hw, hcard⟩ := exists_isCodeSparsifier_eq_sprCode (groupSupportCode H) hε0.le
  exact ⟨w, (isGroupCodeSparsifier_iff_isCodeSparsifier H ε w).mpr hw,
    hcard ▸ sprCode_groupSupportCode_bound H hε0 hε1⟩

end GroupSparsifier

section CarbonnelSparsifier

/-- Complement `2`-cube characterization: `Rᶜ` contains a `2`-cube copy iff there exist `2`-element
subsets `D_0, …, D_{r-1} ⊆ D` whose Cartesian product intersects `R` in exactly one tuple. -/
theorem hasTwoCubeCopy_compl_iff_card_univ_one {r : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (R : Set (Fin r → D)) [DecidablePred (· ∈ R)] :
    HasTwoCubeCopy Rᶜ ↔
      ∃ D_sub : Fin r → Finset D, (∀ i, #(D_sub i) = 2) ∧
        #(Finset.univ.filter fun t : Fin r → D ↦ (∀ i, t i ∈ D_sub i) ∧ t ∈ R) = 1 := by
  classical
  rw [hasTwoCubeCopy_iff_card_univ Rᶜ]
  refine exists_congr fun D_sub ↦ and_congr_right fun hcard ↦ ?_
  let B := Finset.univ.filter fun t : Fin r → D ↦ ∀ i, t i ∈ D_sub i
  let A := Finset.univ.filter fun t : Fin r → D ↦ (∀ i, t i ∈ D_sub i) ∧ t ∈ R
  let Ac := Finset.univ.filter fun t : Fin r → D ↦ (∀ i, t i ∈ D_sub i) ∧ t ∈ Rᶜ
  have hB : #B = 2 ^ r := by
    have hEq : B = Fintype.piFinset D_sub := by ext t; simp [B, Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset]; simp [hcard]
  have hdisj : Disjoint A Ac := Finset.disjoint_left.mpr fun t htA htAc ↦
    (mem_filter.mp htAc).2.2 (mem_filter.mp htA).2.2
  have huniv : A ∪ Ac = B := by
    ext t; simp only [mem_union, mem_filter, mem_univ, true_and, Set.mem_compl_iff, B, A, Ac]
    tauto
  have hsum : #A + #Ac = 2 ^ r := by rw [← card_union_of_disjoint hdisj, huniv, hB]
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  change #Ac = 2 ^ r - 1 ↔ #A = 1
  omega

private lemma log_le_inv_alpha_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have hx_pos : 0 < x := by positivity
  have h1 : Real.log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)]
  rw [Real.log_rpow hx_pos] at h1
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)

/-- Carbonnel maximum-size dichotomy for unweighted CSP sparsification (Theorem 6.3, §6.2):
for `r ≥ 1`, for every `ε ∈ (0, 1)`, `SPR(R, n, ε) = Ω(n^r)` iff `HasTwoCubeCopy Rᶜ`
(equivalently `R` intersects some `2`-subcube in a single tuple); otherwise
`SPR(R, n, ε) = O(n^{r - 2^{1 - r}} * (log_2(4n))^7 / ε^2)` uniformly over `ε ∈ (0, 1)`. -/
theorem sprCSP_dichotomy_carbonnel {r : ℕ} {D : Type*} [Finite D] (R : Set (Fin r → D))
    (hr : 1 ≤ r) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (((fun n : ℕ ↦ (n : ℝ) ^ r) =O[atTop] fun n ↦ (sprCSP R n ε : ℝ)) ↔
        HasTwoCubeCopy Rᶜ)) ∧
      (¬ HasTwoCubeCopy Rᶜ →
        (fun p : ℕ × ℝ ↦ (sprCSP R p.1 p.2 : ℝ))
          =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
          fun p ↦ (p.1 : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
            (Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2) := by
  have hdich := nrdCSP_dichotomy_carbonnel (R := Rᶜ) hr
  have hupper : ¬ HasTwoCubeCopy Rᶜ →
      (fun p : ℕ × ℝ ↦ (sprCSP R p.1 p.2 : ℝ))
        =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
        fun p ↦ (p.1 : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
          (Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2 := fun hnot ↦ by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hdich.2 hnot)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    refine IsBigO.of_bound (400 * (r : ℝ) ^ 7 * max C 0)
      (Filter.eventually_prod_principal_iff.mpr
        (eventually_atTop.mpr ⟨max N 1, fun n hn ε hε ↦ ?_⟩))
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hspr := (sprCSP_bounds R hr hn1 hε0 hε1).2
    have hNn := hN n (le_trans (le_max_left N 1) hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hNn
    have hlog_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; linarith)
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hCmax : C ≤ max C 0 := le_max_left C 0
    have hnrd_le : (nrdCSP Rᶜ n : ℝ) ≤
        max C 0 * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) :=
      hNn.trans (mul_le_mul_of_nonneg_right hCmax hrpow_nn)
    refine hspr.trans ?_
    rw [mul_pow, show 400 * (nrdCSP Rᶜ n : ℝ) *
        ((r : ℝ) ^ 7 * (Real.logb 2 (4 * (n : ℝ))) ^ 7) / ε ^ 2 =
        400 * (r : ℝ) ^ 7 * (nrdCSP Rᶜ n : ℝ) *
          ((Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) by ring]
    have hmul : 400 * (r : ℝ) ^ 7 * (nrdCSP Rᶜ n : ℝ) ≤
        400 * (r : ℝ) ^ 7 * (max C 0 * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ)))) :=
      mul_le_mul_of_nonneg_left hnrd_le (by positivity)
    calc 400 * (r : ℝ) ^ 7 * (nrdCSP Rᶜ n : ℝ) * ((Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2)
        ≤ (400 * (r : ℝ) ^ 7 * (max C 0 * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))))) *
            ((Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 400 * (r : ℝ) ^ 7 * max C 0 *
            ((n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) *
              (Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := by ring
  refine ⟨fun {ε} hε0 hε1 ↦ ⟨fun hO ↦ by_contra fun hnot ↦ ?_, fun hcube ↦ ?_⟩, hupper⟩
  · obtain ⟨C', hC'⟩ := isBigO_iff.mp (hupper hnot)
    rw [Filter.eventually_prod_principal_iff] at hC'
    have hupper_eps : (fun n : ℕ ↦ (sprCSP R n ε : ℝ)) =O[atTop]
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
          have hln := log_le_inv_alpha_rpow hn_real hα_pos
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
  · have hnrd_O := hdich.1.mpr hcube
    have hle_spr : (fun n : ℕ ↦ (nrdCSP Rᶜ n : ℝ)) =O[atTop] fun n ↦ (sprCSP R n ε : ℝ) :=
      IsBigO.of_bound 1 (eventually_atTop.mpr ⟨0, fun n _ ↦ by
        rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast nrdCSP_compl_le_sprCSP R n hε0 hε1⟩)
    exact hnrd_O.trans hle_spr

end CarbonnelSparsifier

section MaltsevAndGadgets

/-- Mal'tsev sparsification (`thm:maltsev-spr` / Theorem 6.5, §6.3): for every Mal'tsev predicate
`R ⊆ D^r` on a finite domain `D` (`1 ≤ r`, `1 ≤ n`, `ε ∈ (0, 1)`),
`SPR(Rᶜ, n, ε) ≤ 400 * (|D| * (|D| - 1) * n + 1) * (r * log_2(4n))^7 / ε^2`. -/
theorem sprCSP_maltsev_bound {r n : ℕ} {D : Type*} [Fintype D] {φ : D → D → D → D}
    {R : Set (Fin r → D)} (hR : IsMaltsevPred φ R) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCSP Rᶜ n ε : ℝ) ≤
      400 * ((Fintype.card D * (Fintype.card D - 1) * n + 1 : ℕ) : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by
  have hspr := (sprCSP_bounds Rᶜ hr hn hε0 hε1).2
  rw [compl_compl] at hspr
  have hnrd : (nrdCSP R n : ℝ) ≤ ((Fintype.card D * (Fintype.card D - 1) * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast nrdCSP_le_of_isMaltsevPred hR n
  have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hlog_nn : 0 ≤ ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by positivity
  refine hspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnrd (by norm_num)) hlog_nn

/-- Asymptotic Mal'tsev sparsification (`thm:maltsev-spr` / Theorem 6.5, §6.3), uniform over
`ε ∈ (0, 1)`: `SPR(Rᶜ, n, ε) = O_D(n * (r log_2(4n))^7 / ε^2)`. -/
theorem sprCSP_maltsev_isBigO {r : ℕ} {D : Type*} [Finite D] {φ : D → D → D → D}
    {R : Set (Fin r → D)} (hR : IsMaltsevPred φ R) (hr : 1 ≤ r) :
    (fun p : ℕ × ℝ ↦ (sprCSP Rᶜ p.1 p.2 : ℝ))
      =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (p.1 : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2 := by
  cases nonempty_fintype D
  refine IsBigO.of_bound (400 * ((Fintype.card D * (Fintype.card D - 1) + 1 : ℕ) : ℝ))
    (Filter.eventually_prod_principal_iff.mpr (eventually_atTop.mpr ⟨1, fun n hn ε hε ↦ ?_⟩))
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hb := sprCSP_maltsev_bound hR hr hn hε0 hε1
  have hlog_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcard : Fintype.card D * (Fintype.card D - 1) * n + 1 ≤
      (Fintype.card D * (Fintype.card D - 1) + 1) * n := by nlinarith
  have hcard_r : ((Fintype.card D * (Fintype.card D - 1) * n + 1 : ℕ) : ℝ) ≤
      ((Fintype.card D * (Fintype.card D - 1) + 1 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast hcard
  refine hb.trans ?_
  calc 400 * ((Fintype.card D * (Fintype.card D - 1) * n + 1 : ℕ) : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2
      ≤ 400 * (((Fintype.card D * (Fintype.card D - 1) + 1 : ℕ) : ℝ) * (n : ℝ)) *
          ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by gcongr
    _ = 400 * ((Fintype.card D * (Fintype.card D - 1) + 1 : ℕ) : ℝ) *
          ((n : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := by ring

/-- Gadget reduction for unweighted CSP sparsification (contravariant minor, Theorem 6.7 item 1,
§6.4): for `R = {b : Fin s → D | b ∘ τ ∈ P}`,
`SPR(Rᶜ, n, ε) ≤ 400 * SPR(Pᶜ, n, ε) * (s log_2(4n))^7 / ε^2`. -/
theorem sprCSP_compl_minor_bound {r s n : ℕ} {D : Type*} [Finite D] (P : Set (Fin r → D))
    (τ : Fin r → Fin s) (hs : 1 ≤ s) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCSP {b : Fin s → D | b ∘ τ ∈ P}ᶜ n ε : ℝ) ≤
      400 * (sprCSP Pᶜ n ε : ℝ) * ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by
  have hspr := (sprCSP_bounds {b : Fin s → D | b ∘ τ ∈ P}ᶜ hs hn hε0 hε1).2
  rw [compl_compl] at hspr
  have hnrd : (nrdCSP {b : Fin s → D | b ∘ τ ∈ P} n : ℝ) ≤ (sprCSP Pᶜ n ε : ℝ) := by
    exact_mod_cast (nrdCSP_minor_le P τ n).trans
      (compl_compl P ▸ nrdCSP_compl_le_sprCSP Pᶜ n hε0 hε1)
  have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hlog_nn : 0 ≤ ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by positivity
  refine hspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnrd (by norm_num)) hlog_nn

/-- Gadget reduction for unweighted CSP sparsification (bijective projection, Theorem 6.7 item 1,
§6.4): for bijective `π : Fin s → Fin r`,
`SPR(Rᶜ, n, ε) ≤ 400 * SPR(Pᶜ, n, ε) * (s log_2(4n))^7 / ε^2`. -/
theorem sprCSP_compl_proj_bijective_bound {r s n : ℕ} {D : Type*} [Finite D]
    (P : Set (Fin r → D)) {π : Fin s → Fin r} (hπ : Function.Bijective π)
    (hs : 1 ≤ s) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π}ᶜ n ε : ℝ) ≤
      400 * (sprCSP Pᶜ n ε : ℝ) * ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by
  have hspr := (sprCSP_bounds {b : Fin s → D | ∃ a ∈ P, b = a ∘ π}ᶜ hs hn hε0 hε1).2
  rw [compl_compl] at hspr
  have hnrd : (nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n : ℝ) ≤ (sprCSP Pᶜ n ε : ℝ) := by
    exact_mod_cast (nrdCSP_proj_bijective_eq P hπ n).le.trans
      (compl_compl P ▸ nrdCSP_compl_le_sprCSP Pᶜ n hε0 hε1)
  have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hlog_nn : 0 ≤ ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by positivity
  refine hspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnrd (by norm_num)) hlog_nn

/-- Gadget reduction for unweighted CSP sparsification (surjective direct-image projection,
Theorem 6.7 item 1, §6.4, repaired for surjective maps), uniform over `ε ∈ (0, 1)`: for
`P ≠ Set.univ` and `π : Fin s → Fin r` surjective,
`SPR(Rᶜ, n, ε) = O(SPR(Pᶜ, n, ε) * (s log_2(4n))^7 / ε^2)`. -/
theorem sprCSP_compl_proj_surjective_isBigO {r s : ℕ} {D : Type*} [Finite D]
    {P : Set (Fin r → D)} (hnu : P ≠ Set.univ) {π : Fin s → Fin r} (hπ : Function.Surjective π)
    (hs : 1 ≤ s) :
    (fun p : ℕ × ℝ ↦ (sprCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π}ᶜ p.1 p.2 : ℝ))
      =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (sprCSP Pᶜ p.1 p.2 : ℝ) * ((s : ℝ) * Real.logb 2 (4 * (p.1 : ℝ))) ^ 7 / p.2 ^ 2 := by
  have hO := nrdCSP_proj_surjective_isBigO hnu hπ
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine IsBigO.of_bound (400 * max C 0)
    (Filter.eventually_prod_principal_iff.mpr (eventually_atTop.mpr ⟨max N 1, fun n hn ε hε ↦ ?_⟩))
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hlog_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; linarith)
  have hspr := (sprCSP_bounds {b : Fin s → D | ∃ a ∈ P, b = a ∘ π}ᶜ hs hn1 hε0 hε1).2
  rw [compl_compl] at hspr
  have hNn := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hNn
  have hC_spr : (nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n : ℝ) ≤
      max C 0 * (sprCSP Pᶜ n ε : ℝ) := by
    have hnrd_spr : (nrdCSP P n : ℝ) ≤ (sprCSP Pᶜ n ε : ℝ) := by
      exact_mod_cast (compl_compl P ▸ nrdCSP_compl_le_sprCSP Pᶜ n hε0 hε1)
    exact hNn.trans (mul_le_mul (le_max_left C 0) hnrd_spr (Nat.cast_nonneg _)
      (le_max_right C 0))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine hspr.trans ?_
  calc 400 * (nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n : ℝ) *
        ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2
      ≤ 400 * (max C 0 * (sprCSP Pᶜ n ε : ℝ)) *
          ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by gcongr
    _ = 400 * max C 0 *
          ((sprCSP Pᶜ n ε : ℝ) * ((s : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2) := by ring

/-- Gadget reduction for unweighted CSP sparsification (domain restriction, Theorem 6.7 item 2,
§6.4): for `R = {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P}` with `1 ≤ r ≤ n`,
`SPR(Rᶜ, n, ε) ≤ 400 * (2 * r^2)^r * SPR(Pᶜ, n, ε) * (r log_2(4n))^7 / ε^2`. -/
theorem sprCSP_compl_domainRestrict_bound {r n : ℕ} {D E : Type*} [Finite E]
    (P : Set (Fin r → D)) (f : Fin r → E → D) (hr : 1 ≤ r) (hn : r ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCSP {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P}ᶜ n ε : ℝ) ≤
      400 * ((2 * r ^ 2) ^ r : ℕ) * (sprCSP Pᶜ n ε : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by
  have hn1 : 1 ≤ n := hr.trans hn
  have hspr := (sprCSP_bounds {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P}ᶜ hr hn1 hε0 hε1).2
  rw [compl_compl] at hspr
  have hnrd : (nrdCSP {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P} n : ℝ) ≤
      (((2 * r ^ 2) ^ r : ℕ) : ℝ) * (sprCSP Pᶜ n ε : ℝ) := by
    exact_mod_cast (nrdCSP_domainRestrict_le P f hr hn).trans
      (Nat.mul_le_mul_left _ (compl_compl P ▸ nrdCSP_compl_le_sprCSP Pᶜ n hε0 hε1))
  have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hlog_nn : 0 ≤ ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by positivity
  refine hspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  calc 400 * (nrdCSP {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P} n : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7
      ≤ 400 * ((((2 * r ^ 2) ^ r : ℕ) : ℝ) * (sprCSP Pᶜ n ε : ℝ)) *
          ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by gcongr
    _ = 400 * ((2 * r ^ 2) ^ r : ℕ) * (sprCSP Pᶜ n ε : ℝ) *
          ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by ring

/-- Gadget reduction for unweighted CSP sparsification (disjunction, Theorem 6.7 item 3, §6.4):
`SPR(P ∪ Q, n, ε) ≤ 400 * (SPR(P, n, ε) + SPR(Q, n, ε)) * (r log_2(4n))^7 / ε^2`. -/
theorem sprCSP_union_bound {r n : ℕ} {D : Type*} [Finite D] (P Q : Set (Fin r → D))
    (hr : 1 ≤ r) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCSP (P ∪ Q) n ε : ℝ) ≤
      400 * ((sprCSP P n ε + sprCSP Q n ε : ℕ) : ℝ) *
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 := by
  have hspr := (sprCSP_bounds (P ∪ Q) hr hn hε0 hε1).2
  have hnrd : (nrdCSP (P ∪ Q)ᶜ n : ℝ) ≤ ((sprCSP P n ε + sprCSP Q n ε : ℕ) : ℝ) := by
    have hcomp : (P ∪ Q)ᶜ = Pᶜ ∩ Qᶜ := Set.compl_union P Q
    rw [hcomp]
    exact_mod_cast (nrdCSP_inter_le Pᶜ Qᶜ n).trans
      (Nat.add_le_add (nrdCSP_compl_le_sprCSP P n hε0 hε1) (nrdCSP_compl_le_sprCSP Q n hε0 hε1))
  have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hlog_nn : 0 ≤ ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 := by positivity
  refine hspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnrd (by norm_num)) hlog_nn

end MaltsevAndGadgets

section SpecificPredicateSparsifiers

private lemma logb_four_mul_le_three_div_log_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (4 * (n : ℝ)) ≤ (3 / Real.log 2) * Real.log (n : ℝ) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log (4 * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog4 : Real.log 4 ≤ 2 * Real.log (n : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hn_real) (by norm_num)
    linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  calc Real.log (4 * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := h4
    _ = (3 / Real.log 2) * Real.log (n : ℝ) * Real.log 2 := by field_simp [hlog2_pos.ne']

/-- Theorem 1.4 (`thm:3linG-intro`, sparsification part, §1 & §7.4), uniform over `ε ∈ (0, 1)`:
`SPR((3LIN*_{Z/3Z})ᶜ, n, ε) = Ω(n^{1.5})` and
`SPR((3LIN*_{Z/3Z})ᶜ, n, ε) = O(n^{1.6} (log n)^8 / ε^2)`. -/
theorem sprCSP_threeLinStar_compl_zmod_three_bounds :
    ((fun p : ℕ × ℝ ↦ (p.1 : ℝ) ^ (3 / 2 : ℝ))
      =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (sprCSP (threeLinStar (ZMod 3))ᶜ p.1 p.2 : ℝ)) ∧
    ((fun p : ℕ × ℝ ↦ (sprCSP (threeLinStar (ZMod 3))ᶜ p.1 p.2 : ℝ))
      =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (p.1 : ℝ) ^ (8 / 5 : ℝ) * (Real.log (p.1 : ℝ)) ^ 8 / p.2 ^ 2) := by
  have hbounds := nrdCSP_threeLinStar_zmod_three_bounds
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := isBigO_iff.mp hbounds.1
    refine IsBigO.of_bound (max C 0) (Filter.eventually_prod_principal_iff.mpr
      (hC.mono fun n hn ε hε ↦ ?_))
    have hn' : ‖(n : ℝ) ^ (3 / 2 : ℝ)‖ ≤ C * ‖(nrdCSP (threeLinStar (ZMod 3)) n : ℝ)‖ := hn
    have hspr_ge : ‖(nrdCSP (threeLinStar (ZMod 3)) n : ℝ)‖ ≤
        ‖(sprCSP (threeLinStar (ZMod 3))ᶜ n ε : ℝ)‖ := by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (compl_compl (threeLinStar (ZMod 3)) ▸
        nrdCSP_compl_le_sprCSP (threeLinStar (ZMod 3))ᶜ n hε.1 hε.2)
    have h1 : C * ‖(nrdCSP (threeLinStar (ZMod 3)) n : ℝ)‖ ≤
        max C 0 * ‖(nrdCSP (threeLinStar (ZMod 3)) n : ℝ)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
    exact (hn'.trans h1).trans (mul_le_mul_of_nonneg_left hspr_ge (le_max_right C 0))
  · obtain ⟨C, hC⟩ := isBigO_iff.mp hbounds.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    refine IsBigO.of_bound (400 * (3 : ℝ) ^ 7 * (3 / Real.log 2) ^ 7 * max C 0)
      (Filter.eventually_prod_principal_iff.mpr
        (eventually_atTop.mpr ⟨max N 2, fun n hn ε hε ↦ ?_⟩))
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    have hn1 : 1 ≤ n := by omega
    have hspr := (sprCSP_bounds (threeLinStar (ZMod 3))ᶜ (by norm_num : 1 ≤ 3) hn1 hε0 hε1).2
    rw [compl_compl] at hspr
    have hNn := hN n (le_trans (le_max_left N 2) hn)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hNn
    have hlog_le := logb_four_mul_le_three_div_log_two_mul_log hn2
    have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine hspr.trans ?_
    calc 400 * (nrdCSP (threeLinStar (ZMod 3)) n : ℝ) *
          ((3 : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2
        ≤ 400 * (max C 0 * ((n : ℝ) ^ (8 / 5 : ℝ) * Real.log (n : ℝ))) *
            ((3 : ℝ) * ((3 / Real.log 2) * Real.log (n : ℝ))) ^ 7 / ε ^ 2 := by
          gcongr
          exact hNn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      _ = (400 * (3 : ℝ) ^ 7 * (3 / Real.log 2) ^ 7 * max C 0) *
            ((n : ℝ) ^ (8 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 8 / ε ^ 2) := by ring

/-- Sparsification corollary for `BCK` (§8.1), uniform over `ε ∈ (0, 1)`:
`SPR(BCKᶜ, n, ε) = O(n^{1.5} (log n)^8 / ε^2)`. -/
theorem sprCSP_bckPredicate_compl_isBigO :
    (fun p : ℕ × ℝ ↦ (sprCSP bckPredicateᶜ p.1 p.2 : ℝ))
      =O[atTop ×ˢ Filter.principal (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (p.1 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (p.1 : ℝ)) ^ 8 / p.2 ^ 2 := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp nrdCSP_bckPredicate_isBigO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine IsBigO.of_bound (400 * (3 : ℝ) ^ 7 * (3 / Real.log 2) ^ 7 * max C 0)
    (Filter.eventually_prod_principal_iff.mpr
      (eventually_atTop.mpr ⟨max N 2, fun n hn ε hε ↦ ?_⟩))
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hn1 : 1 ≤ n := by omega
  have hspr := (sprCSP_bounds bckPredicateᶜ (by norm_num : 1 ≤ 3) hn1 hε0 hε1).2
  rw [compl_compl] at hspr
  have hNn := hN n (le_trans (le_max_left N 2) hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hNn
  have hlog_le := logb_four_mul_le_three_div_log_two_mul_log hn2
  have hlogb_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine hspr.trans ?_
  calc 400 * (nrdCSP bckPredicate n : ℝ) *
        ((3 : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2
      ≤ 400 * (max C 0 * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ))) *
          ((3 : ℝ) * ((3 / Real.log 2) * Real.log (n : ℝ))) ^ 7 / ε ^ 2 := by
        gcongr
        exact hNn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    _ = (400 * (3 : ℝ) ^ 7 * (3 / Real.log 2) ^ 7 * max C 0) *
          ((n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 8 / ε ^ 2) := by ring

end SpecificPredicateSparsifiers

end Papers.arxiv_2411_03451

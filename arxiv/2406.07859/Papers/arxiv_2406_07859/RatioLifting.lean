module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.Composition
public import Papers.arxiv_2406_07859.OddMaxBit
public import Papers.arxiv_2406_07859.SymmetricMonotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bounded `fmbs / mbs` Ratio Under Iterated Composition

This module formalizes Proposition `ineq` (Appendix B) and Theorem `thm: ratio` (Section 3.1 &
Appendix B) of Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`):

## Main results

* `prod_range_one_sub_two_pow_inv_ge_exp_neg_two`, `tprod_one_sub_two_pow_inv_ge_exp_neg_two`:
  `∏_{i=1}^∞ (1 - 2^{-i}) ≥ 1 / e^2` (Proposition `ineq`, Appendix B).
* `fmbs_iterComp_le_ratioBound_mul_mbs_iterComp`, `fmbs_div_mbs_iterComp_le`
  (**Theorem `thm: ratio`**): there exists `p : ℕ → ℝ` (explicitly `ratioBound n`, depending
  only on `n`) such that for every `f : {0, 1}^n → {0, 1}` and every `l : ℕ`,
  `fmbs(f^l) ≤ p(n) · mbs(f^l)` (and `fmbs(f^l) / mbs(f^l) ≤ p(n)`).
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Filter Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Proposition `ineq`: `∏_{i=1}^∞ (1 - 2^{-i}) ≥ e^{-2}` -/

private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans hfga
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ih' hps hga

private theorem prod_le_one_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg hf0 hf1

/-- Each factor `1 - 2^{-(i+1)}` is strictly positive. -/
theorem one_sub_two_pow_neg_succ_pos (i : ℕ) : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(i + 1 : ℤ)) := by
  rw [show -(i + 1 : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
  have h : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((2 : ℝ) ^ (i + 1))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h
  linarith

/-- Finite partial product bound `∏_{i=1}^N (1 - 2^{-i}) ≥ e^{-2}`. -/
theorem prod_range_one_sub_two_pow_inv_ge_exp_neg_two (N : ℕ) :
    Real.exp (-2) ≤ ∏ i ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(i + 1 : ℤ))) := by
  have hpos : ∀ i ∈ Finset.range N, 0 < 1 - (2 : ℝ) ^ (-(i + 1 : ℤ)) := fun i _ ↦
    one_sub_two_pow_neg_succ_pos i
  have hinv_le : ∀ i : ℕ, (1 - (2 : ℝ) ^ (-(i + 1 : ℤ)))⁻¹ ≤ Real.exp ((2 : ℝ)⁻¹ ^ i) := by
    intro i
    have h1 : (1 - (2 : ℝ) ^ (-(i + 1 : ℤ)))⁻¹ ≤ (2 : ℝ)⁻¹ ^ i + 1 := by
      have hp := one_sub_two_pow_neg_succ_pos i
      rw [inv_le_iff_one_le_mul₀' hp]
      rw [show -(i + 1 : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
        inv_pow, pow_succ, mul_inv]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast Nat.one_le_pow i 2 (by norm_num)
      have hmul : (1 - ((2 : ℝ) ^ i)⁻¹ * 2⁻¹) * (((2 : ℝ) ^ i)⁻¹ + 1) =
          1 + ((2 : ℝ) ^ i)⁻¹ * (1 / 2 - ((2 : ℝ) ^ i)⁻¹ * 2⁻¹) := by ring
      rw [hmul]
      have hsub : 0 ≤ 1 / 2 - ((2 : ℝ) ^ i)⁻¹ * 2⁻¹ := by
        have : ((2 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
        linarith
      nlinarith [inv_nonneg.mpr h2pos.le]
    exact h1.trans (Real.add_one_le_exp _)
  have hprod_inv : (∏ i ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(i + 1 : ℤ))))⁻¹ ≤ Real.exp 2 := by
    rw [← Finset.prod_inv_distrib]
    calc ∏ i ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(i + 1 : ℤ)))⁻¹
        ≤ ∏ i ∈ Finset.range N, Real.exp ((2 : ℝ)⁻¹ ^ i) :=
          prod_le_prod_nonneg (fun i _ ↦ inv_nonneg.mpr (one_sub_two_pow_neg_succ_pos i).le)
            (fun i _ ↦ hinv_le i)
      _ = Real.exp (∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ i) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have hdiv : ((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * (2 : ℝ)⁻¹ ^ N := by ring
          have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
          linarith
  have hprod_pos : 0 < ∏ i ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(i + 1 : ℤ))) :=
    Finset.prod_pos hpos
  rw [Real.exp_neg]
  exact (inv_le_comm₀ hprod_pos (Real.exp_pos 2)).mp hprod_inv

/-- **Proposition `ineq`** (`arXiv:2406.07859`, Appendix B):
`∏_{i=1}^∞ (1 - 2^{-i}) ≥ 1 / e^2`. -/
theorem tprod_one_sub_two_pow_inv_ge_exp_neg_two :
    Real.exp (-2) ≤ ∏' i : ℕ, (1 - (2 : ℝ) ^ (-(i + 1 : ℤ))) := by
  let f : ℕ → ℝ := fun i ↦ 1 - (2 : ℝ) ^ (-(i + 1 : ℤ))
  let P : ℕ → ℝ := fun N ↦ ∏ i ∈ Finset.range N, f i
  have hle1 : ∀ i, f i ≤ 1 := fun i ↦ by
    dsimp [f]; linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(i + 1 : ℤ))]
  have hpos : ∀ i, 0 < f i := one_sub_two_pow_neg_succ_pos
  have hanti : Antitone P := by
    refine antitone_nat_of_succ_le fun N ↦ ?_
    dsimp [P]
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ (hpos i).le) (hle1 N)
  have hbdd : BddBelow (Set.range P) :=
    ⟨Real.exp (-2), by rintro _ ⟨N, rfl⟩; exact prod_range_one_sub_two_pow_inv_ge_exp_neg_two N⟩
  have htend : Tendsto P atTop (nhds (⨅ N, P N)) := tendsto_atTop_ciInf hanti hbdd
  have hlim_ge : Real.exp (-2) ≤ ⨅ N, P N :=
    le_ciInf fun N ↦ prod_range_one_sub_two_pow_inv_ge_exp_neg_two N
  have hhasProd : HasProd f (⨅ N, P N) := by
    rw [HasProd, SummationFilter.unconditional_filter]
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
    refine ⟨Finset.range N, fun s hs ↦ ?_⟩
    have hPs_le : ∏ i ∈ s, f i ≤ P N := by
      dsimp [P]
      rw [← Finset.prod_sdiff hs]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ (hpos i).le)
        (prod_le_one_nonneg (fun i _ ↦ (hpos i).le) (fun i _ ↦ hle1 i))
    have hM_le : ∃ M, s ⊆ Finset.range M := ⟨s.sup id + 1, fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
    obtain ⟨M, hM⟩ := hM_le
    have hPM_le : P M ≤ ∏ i ∈ s, f i := by
      dsimp [P]
      rw [← Finset.prod_sdiff hM]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ (hpos i).le)
        (prod_le_one_nonneg (fun i _ ↦ (hpos i).le) (fun i _ ↦ hle1 i))
    have hinf_le : ⨅ k, P k ≤ P M := ciInf_le hbdd M
    have hPN_dist : |P N - ⨅ k, P k| < ε / 2 := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hPN_le : P N - ⨅ k, P k < ε / 2 := (le_abs_self _).trans_lt hPN_dist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hinf_le.trans hPM_le))]
    linarith
  rw [hhasProd.tprod_eq]
  exact hlim_ge

/-! ### Core LP-Rounding Step for `f ∘ g` -/

/-- The one-sided ratio `R(g) := max (fmbs^0(g) / mbs^0(g)) (fmbs^1(g) / mbs^1(g))`. -/
noncomputable def maxOneSidedRatio {m : ℕ} (g : BooleanFunction m) : ℝ :=
  max (fractionalMonotoneBlockSensitivityFor g false / (monotoneBlockSensitivityFor g false : ℝ))
    (fractionalMonotoneBlockSensitivityFor g true / (monotoneBlockSensitivityFor g true : ℝ))

/-- For any non-monotone `g`, `1 ≤ maxOneSidedRatio g`. -/
theorem one_le_maxOneSidedRatio {m : ℕ} {g : BooleanFunction m} (hg : IsNonMonotoneBool g) :
    1 ≤ maxOneSidedRatio g := by
  have hm0 : (0 : ℝ) < (monotoneBlockSensitivityFor g false : ℝ) :=
    Nat.cast_pos.mpr (one_le_monotoneBlockSensitivityFor_of_nonMonotone hg false)
  have h1 : 1 ≤ fractionalMonotoneBlockSensitivityFor g false /
      (monotoneBlockSensitivityFor g false : ℝ) :=
    (one_le_div hm0).mpr
      (monotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivityFor g false)
  exact h1.trans (le_max_left _ _)

/-- Key LP-rounding step (`arXiv:2406.07859`, Section 3.1 / Appendix B):
for any `f : {0, 1}^n → {0, 1}` and non-monotone `g : {0, 1}^m → {0, 1}`,
`fmbs^z(f ∘ g) ≤ maxOneSidedRatio g · (mbs^z(f ∘ g) + 2^n)`. -/
theorem fmbsFor_blockCompose_le_maxRatio_mul_mbsFor_add_two_pow {n m : ℕ}
    (f : BooleanFunction n) {g : BooleanFunction m} (hg : IsNonMonotoneBool g) (z : Bool) :
    fractionalMonotoneBlockSensitivityFor (blockCompose f g) z ≤
      maxOneSidedRatio g *
        ((monotoneBlockSensitivityFor (blockCompose f g) z : ℝ) + (2 : ℝ) ^ n) := by
  classical
  have hR_ge1 : 1 ≤ maxOneSidedRatio g := one_le_maxOneSidedRatio hg
  have hR_pos : 0 < maxOneSidedRatio g := lt_of_lt_of_le zero_lt_one hR_ge1
  by_cases hfz : ∃ x : BitString (n * m), blockCompose f g x = z
  · obtain ⟨x, hfx, hx_opt⟩ := exists_fractionalMonotoneBlockSensitivityFor_eq hfz
    obtain ⟨w, hw, hw_opt⟩ := exists_optimal_fractionalMonotoneBlockWeight (blockCompose f g) x
    let y : BitString n := fun i ↦ g (unpackBlocks x i)
    -- Assign to each monotone-sensitive block `W` of `f ∘ g` at `x` a minimal sensitive block
    -- `pickB W` of `f` at `y` inside its outer flip set.
    have hpick : ∀ W : Block (n * m), IsMonotoneSensitiveBlock (blockCompose f g) x W →
        ∃ B : Block n, IsMinimalSensitiveBlock f y B ∧
          ∀ i ∈ B, IsMonotoneSensitiveBlock g (unpackBlocks x i) (blockSlice W i) := by
      intro W hW
      have hS := outerFlipSet_isSensitiveBlock f g x hW.2
      obtain ⟨B, hBS, hBmin⟩ := hS.exists_isMinimalSensitiveBlock_subset
      refine ⟨B, hBmin, fun i hi ↦ ?_⟩
      have hiS := (Finset.mem_filter.mp (hBS hi)).2
      refine ⟨fun j hj ↦ ?_, hiS⟩
      rw [unpackBlocks_apply]
      exact hW.1 (finProdFinEquiv (i, j)) (mem_blockSlice.mp hj)
    let pickB (W : Block (n * m)) : Block n :=
      if hW : IsMonotoneSensitiveBlock (blockCompose f g) x W then (hpick W hW).choose else ∅
    let α (B : Block n) : ℝ :=
      ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦
          IsMonotoneSensitiveBlock (blockCompose f g) x W ∧ pickB W = B), w W
    have hα0 : ∀ B, 0 ≤ α B := fun B ↦ Finset.sum_nonneg fun W _ ↦ hw.1 W
    have hα_supp : ∀ B, ¬IsSensitiveBlock f y B → α B = 0 := fun B hB ↦ by
      apply Finset.sum_eq_zero
      intro W hW
      obtain ⟨hWmon, hWeq⟩ := (Finset.mem_filter.mp hW).2
      exfalso
      have hspec := (hpick W hWmon).choose_spec
      simp only [pickB, hWmon, ↓reduceDIte] at hWeq
      exact hB (hWeq ▸ hspec.1.1)
    have hα_sum : ∑ B : Block n, α B =
        fractionalMonotoneBlockSensitivityFor (blockCompose f g) z := by
      rw [← hx_opt, ← hw_opt]
      let S := Finset.univ.filter (fun W : Block (n * m) ↦
        IsMonotoneSensitiveBlock (blockCompose f g) x W)
      have hfilt : ∑ W : Block (n * m), w W = ∑ W ∈ S, w W := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro W _ hWnot
        apply hw.2.2.1
        intro hWmon
        exact hWnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWmon⟩)
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := pickB) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      dsimp only [α, S]
      congr 1; ext W; simp
    -- For every outer coordinate `i`, `∑ B with i ∈ B, α B ≤ fmbs^{y i}(g)`.
    have hα_coord : ∀ i : Fin n,
        ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), α B ≤
          fractionalMonotoneBlockSensitivityFor g (y i) := by
      intro i
      let Fi := Finset.univ.filter fun W : Block (n * m) ↦
        IsMonotoneSensitiveBlock (blockCompose f g) x W ∧ i ∈ pickB W
      have hsum_Fi : ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), α B =
          ∑ W ∈ Fi, w W := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := pickB)
          (t := Finset.univ.filter (fun B : Block n ↦ i ∈ B))
          (fun W hW ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.2⟩)]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hiB : i ∈ B := (Finset.mem_filter.mp hB).2
        dsimp only [α, Fi]
        congr 1; ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.symm ▸ hiB⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hsum_Fi]
      -- Push `w` down onto the `i`-th slice `c : Block m → ℝ`.
      let c : Block m → ℝ := fun E ↦ ∑ W ∈ Fi.filter (fun W ↦ blockSlice W i = E), w W
      have hc0 : ∀ E, 0 ≤ c E := fun E ↦ Finset.sum_nonneg fun W _ ↦ hw.1 W
      have hc_supp : ∀ E, ¬IsMonotoneSensitiveBlock g (unpackBlocks x i) E → c E = 0 := by
        intro E hE
        apply Finset.sum_eq_zero
        intro W hW
        have hWFi := (Finset.mem_filter.mp hW).1
        have hWE := (Finset.mem_filter.mp hW).2
        have hWmon := (Finset.mem_filter.mp hWFi).2.1
        have hiW := (Finset.mem_filter.mp hWFi).2.2
        have hspec := (hpick W hWmon).choose_spec
        simp only [pickB, hWmon, ↓reduceDIte] at hiW
        exact absurd (hWE ▸ hspec.2 i hiW) hE
      have hc_cap : ∀ j : Fin m,
          ∑ E ∈ Finset.univ.filter (fun E : Block m ↦ j ∈ E), c E ≤ 1 := by
        intro j
        have hsum_c : ∑ E ∈ Finset.univ.filter (fun E : Block m ↦ j ∈ E), c E =
            ∑ W ∈ Fi.filter (fun W ↦ finProdFinEquiv (i, j) ∈ W), w W := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun W ↦ blockSlice W i)
            (t := Finset.univ.filter (fun E : Block m ↦ j ∈ E))
            (fun W hW ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, mem_blockSlice.mpr (Finset.mem_filter.mp hW).2⟩)]
          refine Finset.sum_congr rfl fun E hE ↦ ?_
          have hjE : j ∈ E := (Finset.mem_filter.mp hE).2
          dsimp only [c]
          congr 1; ext W
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hWFi, hEq⟩
            exact ⟨⟨hWFi, by rw [← mem_blockSlice, hEq]; exact hjE⟩, hEq⟩
          · rintro ⟨⟨hWFi, _⟩, hEq⟩
            exact ⟨hWFi, hEq⟩
        rw [hsum_c]
        calc ∑ W ∈ Fi.filter (fun W ↦ finProdFinEquiv (i, j) ∈ W), w W
            ≤ ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ finProdFinEquiv (i, j) ∈ W),
                w W :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun W hW ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩)
                (fun W _ _ ↦ hw.1 W)
          _ ≤ 1 := hw.2.2.2 (finProdFinEquiv (i, j))
      have hc1 : ∀ E, c E ≤ 1 := fun E ↦ by
        by_cases hE : IsMonotoneSensitiveBlock g (unpackBlocks x i) E
        · obtain ⟨j, hj⟩ := hE.2.nonempty
          exact (Finset.single_le_sum (fun D _ ↦ hc0 D)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).trans (hc_cap j)
        · rw [hc_supp E hE]; exact zero_le_one
      have hcsum : ∑ E : Block m, c E = ∑ W ∈ Fi, w W := by
        dsimp only [c]
        exact Finset.sum_fiberwise_of_maps_to (s := Fi) (t := Finset.univ)
          (g := fun W ↦ blockSlice W i) (f := w) (fun _ _ ↦ Finset.mem_univ _)
      rw [← hcsum]
      exact (sum_le_fractionalMonotoneBlockSensitivityAt ⟨hc0, hc1, hc_supp, hc_cap⟩).trans
        (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor rfl)
    -- Round each `α B / maxOneSidedRatio g` down to an integer `k B : ℕ`.
    let k : Block n → ℕ := fun B ↦ ⌊α B / maxOneSidedRatio g⌋₊
    have hk_le_real : ∀ B : Block n, (k B : ℝ) ≤ α B / maxOneSidedRatio g := fun B ↦
      Nat.floor_le (div_nonneg (hα0 B) hR_pos.le)
    have hreal_lt_hk : ∀ B : Block n, α B / maxOneSidedRatio g ≤ (k B : ℝ) + 1 := fun B ↦
      (Nat.lt_floor_add_one _).le
    have hk_supp : ∀ B, 0 < k B → IsSensitiveBlock f y B := by
      intro B hkB
      by_contra hnot
      have h0 : α B = 0 := hα_supp B hnot
      have : k B = 0 := by simp [k, h0]
      omega
    -- Coordinate capacities: `∀ i, ∑ B with i ∈ B, k B ≤ mbs^{y i}(g)`.
    have hk_coord : ∀ i : Fin n,
        ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), k B ≤
          monotoneBlockSensitivityFor g (y i) := by
      intro i
      have hm_pos : (0 : ℝ) < (monotoneBlockSensitivityFor g (y i) : ℝ) :=
        Nat.cast_pos.mpr (one_le_monotoneBlockSensitivityFor_of_nonMonotone hg (y i))
      have hratio_le : fractionalMonotoneBlockSensitivityFor g (y i) /
          (monotoneBlockSensitivityFor g (y i) : ℝ) ≤ maxOneSidedRatio g := by
        cases y i
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hfmbs_le : fractionalMonotoneBlockSensitivityFor g (y i) / maxOneSidedRatio g ≤
          (monotoneBlockSensitivityFor g (y i) : ℝ) := by
        rw [div_le_iff₀ hR_pos]
        have h1 := (div_le_iff₀ hm_pos).mp hratio_le
        linarith
      have hcast : ((∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), k B : ℕ) : ℝ) ≤
          (monotoneBlockSensitivityFor g (y i) : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), (k B : ℝ)
            ≤ ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), α B / maxOneSidedRatio g :=
              Finset.sum_le_sum fun B _ ↦ hk_le_real B
          _ = (∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), α B) / maxOneSidedRatio g := by
              rw [Finset.sum_div]
          _ ≤ fractionalMonotoneBlockSensitivityFor g (y i) / maxOneSidedRatio g :=
              div_le_div_of_nonneg_right (hα_coord i) hR_pos.le
          _ ≤ (monotoneBlockSensitivityFor g (y i) : ℝ) := hfmbs_le
      exact_mod_cast hcast
    -- Build `∑ B, k B` pairwise disjoint monotone-sensitive blocks of `f ∘ g` at `x'`.
    obtain ⟨p0, hgp0, hp0_opt⟩ :=
      exists_monotoneBlockSensitivityFor_eq (exists_eq_of_isNonMonotoneBool hg false)
    obtain ⟨p1, hgp1, hp1_opt⟩ :=
      exists_monotoneBlockSensitivityFor_eq (exists_eq_of_isNonMonotoneBool hg true)
    obtain ⟨G0, hG0, hG0card⟩ := exists_isMonotoneSensitiveFamily_card_eq g p0
    obtain ⟨G1, hG1, hG1card⟩ := exists_isMonotoneSensitiveFamily_card_eq g p1
    let p : Bool → BitString m := fun b ↦ if b then p1 else p0
    let G : Bool → Finset (Block m) := fun b ↦ if b then G1 else G0
    have hp : ∀ b, g (p b) = b := fun b ↦ by cases b <;> simp [p, hgp0, hgp1]
    have hGfam : ∀ b, IsMonotoneSensitiveFamily g (p b) (G b) := fun b ↦ by
      cases b <;> simpa [p, G] using (by first | exact hG0 | exact hG1)
    have hGcard : ∀ b, (G b).card = monotoneBlockSensitivityFor g b := fun b ↦ by
      cases b
      · simpa [G] using hG0card.trans hp0_opt
      · simpa [G] using hG1card.trans hp1_opt
    let eB : Block n ≃ Fin (Fintype.card (Block n)) := Fintype.equivFin (Block n)
    let offset (i : Fin n) (B : Block n) : ℕ :=
      ∑ B' ∈ Finset.univ.filter (fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B), k B'
    have hslot_lt : ∀ (i : Fin n) (B : Block n) (hi : i ∈ B) (t : Fin (k B)),
        offset i B + t.1 < (G (y i)).card := by
      intro i B hi t
      rw [hGcard (y i)]
      have hsub : insert B (Finset.univ.filter (fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B)) ⊆
          Finset.univ.filter (fun B' : Block n ↦ i ∈ B') := by
        intro B' hB'
        rcases Finset.mem_insert.mp hB' with rfl | hB'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB').2.1⟩
      have hnot : B ∉ Finset.univ.filter (fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B) := by
        simp
      have hsum_le : k B + offset i B ≤ ∑ B' ∈ Finset.univ.filter (fun B' : Block n ↦ i ∈ B'),
          k B' := by
        rw [← Finset.sum_insert hnot]
        exact Finset.sum_le_sum_of_subset hsub
      have hle := hk_coord i
      omega
    let slotBlock (i : Fin n) (idx : ℕ) : Block m :=
      if h : idx < (G (y i)).card then ((G (y i)).equivFin.symm ⟨idx, h⟩).1 else ∅
    have hslot_mem : ∀ (i : Fin n) {idx : ℕ} (h : idx < (G (y i)).card),
        slotBlock i idx ∈ G (y i) := fun i idx h ↦ by
      simp only [slotBlock, h, ↓reduceDIte]
      exact ((G (y i)).equivFin.symm ⟨idx, h⟩).2
    have hslot_inj : ∀ (i : Fin n) {idx₁ idx₂ : ℕ} (h₁ : idx₁ < (G (y i)).card)
        (h₂ : idx₂ < (G (y i)).card), slotBlock i idx₁ = slotBlock i idx₂ → idx₁ = idx₂ := by
      intro i idx₁ idx₂ h₁ h₂ heq
      simp only [slotBlock, h₁, h₂, ↓reduceDIte] at heq
      have hsub := Subtype.ext heq
      exact Fin.mk.inj ((G (y i)).equivFin.symm.injective hsub)
    let x' : BitString (n * m) := packBlocks fun i ↦ p (y i)
    have hfx' : blockCompose f g x' = z := by
      rw [blockCompose_packBlocks]
      have hvec : (fun i : Fin n ↦ g (p (y i))) = y := funext fun i ↦ hp (y i)
      rw [hvec]
      simpa [blockCompose_apply, y] using hfx
    let idxType := Σ B : Block n, Fin (k B)
    let mkW : idxType → Block (n * m) := fun ⟨B, t⟩ ↦
      Finset.univ.filter fun q : Fin (n * m) ↦
        (finProdFinEquiv.symm q).1 ∈ B ∧
        (finProdFinEquiv.symm q).2 ∈ slotBlock (finProdFinEquiv.symm q).1
          (offset (finProdFinEquiv.symm q).1 B + t.1)
    have hmkW_mon : ∀ a : idxType, IsMonotoneSensitiveBlock (blockCompose f g) x' (mkW a) := by
      rintro ⟨B, t⟩
      have hBsens : IsSensitiveBlock f y B := hk_supp B (Nat.lt_of_le_of_lt (Nat.zero_le _) t.2)
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · obtain ⟨hiB, hjS⟩ := (Finset.mem_filter.mp hq).2
        set i := (finProdFinEquiv.symm q).1
        have hlt := hslot_lt i B hiB t
        have hmon := (hGfam (y i)).1 _ (hslot_mem i hlt)
        simp only [x', packBlocks_apply]
        exact hmon.1 _ hjS
      · rw [isSensitiveBlock_iff, blockCompose_apply, blockCompose_packBlocks]
        have hvec : (fun i : Fin n ↦ g (unpackBlocks (flipBlock (mkW ⟨B, t⟩) x') i)) =
            flipBlock B y := by
          funext i
          rw [unpackBlocks_flipBlock]
          have hunp : unpackBlocks x' i = p (y i) := by simp [x']
          rw [hunp]
          by_cases hi : i ∈ B
          · have hsl : blockSlice (mkW ⟨B, t⟩) i = slotBlock i (offset i B + t.1) := by
              ext j
              simp only [mem_blockSlice, mkW, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply, hi]
            rw [hsl, flipBlock_apply_of_mem hi]
            have hsens := ((hGfam (y i)).1 _ (hslot_mem i (hslot_lt i B hi t))).2
            rw [isSensitiveBlock_iff, hp (y i)] at hsens
            cases hv : g (flipBlock (slotBlock i (offset i B + t.1)) (p (y i))) <;>
              cases hyi : y i <;> simp_all
          · have hsl : blockSlice (mkW ⟨B, t⟩) i = ∅ := by
              ext j
              simp only [mem_blockSlice, mkW, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply, hi, false_and, Finset.notMem_empty]
            rw [hsl, flipBlock_empty, flipBlock_apply_of_notMem hi, hp (y i)]
        have hvec0 : (fun i : Fin n ↦ g (p (y i))) = y := funext fun i ↦ hp (y i)
        rw [hvec, hvec0]
        exact hBsens
    have hmkW_disj : ∀ a b : idxType, a ≠ b → Disjoint (mkW a) (mkW b) := by
      rintro ⟨B₁, t₁⟩ ⟨B₂, t₂⟩ hne
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hi1, hj1⟩ := (Finset.mem_filter.mp hq1).2
      obtain ⟨hi2, hj2⟩ := (Finset.mem_filter.mp hq2).2
      set i := (finProdFinEquiv.symm q).1
      have hlt1 := hslot_lt i B₁ hi1 t₁
      have hlt2 := hslot_lt i B₂ hi2 t₂
      have hidx_ne : offset i B₁ + t₁.1 ≠ offset i B₂ + t₂.1 := by
        by_cases hBeq : B₁ = B₂
        · subst hBeq
          have ht : t₁ ≠ t₂ := fun h ↦ hne (by subst h; rfl)
          have hval : t₁.1 ≠ t₂.1 := fun h ↦ ht (Fin.ext h)
          omega
        · have he_ne : eB B₁ ≠ eB B₂ := fun h ↦ hBeq (eB.injective h)
          rcases lt_or_gt_of_ne he_ne with hlt | hgt
          · have hsub : insert B₁
                (Finset.univ.filter fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B₁) ⊆
                Finset.univ.filter fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B₂ := by
              intro B' hB'
              rcases Finset.mem_insert.mp hB' with rfl | hB'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hlt⟩
              · have h := (Finset.mem_filter.mp hB').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.trans hlt⟩
            have hnot : B₁ ∉ Finset.univ.filter (fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B₁) := by
              simp
            have hle : k B₁ + offset i B₁ ≤ offset i B₂ := by
              dsimp only [offset]
              rw [← Finset.sum_insert hnot]
              exact Finset.sum_le_sum_of_subset hsub
            omega
          · have hsub : insert B₂
                (Finset.univ.filter fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B₂) ⊆
                Finset.univ.filter fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B₁ := by
              intro B' hB'
              rcases Finset.mem_insert.mp hB' with rfl | hB'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2, hgt⟩
              · have h := (Finset.mem_filter.mp hB').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.trans hgt⟩
            have hnot : B₂ ∉ Finset.univ.filter (fun B' : Block n ↦ i ∈ B' ∧ eB B' < eB B₂) := by
              simp
            have hle : k B₂ + offset i B₂ ≤ offset i B₁ := by
              dsimp only [offset]
              rw [← Finset.sum_insert hnot]
              exact Finset.sum_le_sum_of_subset hsub
            omega
      have hbl_ne : slotBlock i (offset i B₁ + t₁.1) ≠ slotBlock i (offset i B₂ + t₂.1) :=
        fun h ↦ hidx_ne (hslot_inj i hlt1 hlt2 h)
      exact Finset.disjoint_left.mp
        ((hGfam (y i)).2 (hslot_mem i hlt1) (hslot_mem i hlt2) hbl_ne) hj1 hj2
    have hmkW_inj : Function.Injective mkW := by
      intro a b heq
      by_contra hne
      have hd := hmkW_disj a b hne
      rw [heq, disjoint_self, Finset.bot_eq_empty] at hd
      exact (hmkW_mon b).2.nonempty.ne_empty hd
    let fam : Finset (Block (n * m)) := Finset.univ.image mkW
    have hfam_card : fam.card = ∑ B : Block n, k B := by
      rw [Finset.card_image_of_injective _ hmkW_inj, Finset.card_univ, Fintype.card_sigma]
      simp
    have hfam : IsMonotoneSensitiveFamily (blockCompose f g) x' fam := by
      refine ⟨fun W hW ↦ ?_, fun A hA B hB hne ↦ ?_⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hW
        exact hmkW_mon a
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hB
        exact hmkW_disj a b fun h ↦ hne (congrArg mkW h)
    have hsum_k_le : ∑ B : Block n, k B ≤ monotoneBlockSensitivityFor (blockCompose f g) z := by
      rw [← hfam_card]
      exact (card_le_monotoneBlockSensitivityAt hfam).trans
        (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hfx')
    -- Conclude the rounding inequality.
    have hdiv_le : fractionalMonotoneBlockSensitivityFor (blockCompose f g) z /
        maxOneSidedRatio g ≤
        (monotoneBlockSensitivityFor (blockCompose f g) z : ℝ) + (2 : ℝ) ^ n := by
      calc fractionalMonotoneBlockSensitivityFor (blockCompose f g) z / maxOneSidedRatio g
          = (∑ B : Block n, α B) / maxOneSidedRatio g := by rw [hα_sum]
        _ = ∑ B : Block n, α B / maxOneSidedRatio g := Finset.sum_div _ _ _
        _ ≤ ∑ B : Block n, ((k B : ℝ) + 1) := Finset.sum_le_sum fun B _ ↦ hreal_lt_hk B
        _ = ((∑ B : Block n, k B : ℕ) : ℝ) + (2 : ℝ) ^ n := by
            rw [Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
              Nat.cast_ofNat]
        _ ≤ (monotoneBlockSensitivityFor (blockCompose f g) z : ℝ) + (2 : ℝ) ^ n := by
            gcongr
    simpa [mul_comm] using (div_le_iff₀ hR_pos).mp hdiv_le
  · push Not at hfz
    rw [fractionalMonotoneBlockSensitivityFor_eq_zero_of_forall_ne hfz]
    positivity

/-! ### Theorem `thm: ratio`: Bounded `fmbs(f^l) / mbs(f^l)` for all `l` -/

/-- Step bound on `maxOneSidedRatio (iterComp f (l + 1))`. -/
private theorem maxOneSidedRatio_iterComp_succ_le {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) {l : ℕ} (hl : 1 ≤ l) :
    maxOneSidedRatio (iterComp f (l + 1)) ≤
      maxOneSidedRatio (iterComp f l) *
        (1 + (2 : ℝ) ^ n /
          (min (monotoneBlockSensitivityFor (iterComp f (l + 1)) false)
            (monotoneBlockSensitivityFor (iterComp f (l + 1)) true) : ℝ)) := by
  have hgl : IsNonMonotoneBool (iterComp f l) := isNonMonotoneBool_iterComp hf hl
  have hgl1 : IsNonMonotoneBool (iterComp f (l + 1)) :=
    isNonMonotoneBool_iterComp hf (by omega)
  have hR_pos : 0 < maxOneSidedRatio (iterComp f l) :=
    lt_of_lt_of_le zero_lt_one (one_le_maxOneSidedRatio hgl)
  have hbranch : ∀ z : Bool,
      fractionalMonotoneBlockSensitivityFor (iterComp f (l + 1)) z /
          (monotoneBlockSensitivityFor (iterComp f (l + 1)) z : ℝ) ≤
        maxOneSidedRatio (iterComp f l) *
          (1 + (2 : ℝ) ^ n /
            (min (monotoneBlockSensitivityFor (iterComp f (l + 1)) false)
              (monotoneBlockSensitivityFor (iterComp f (l + 1)) true) : ℝ)) := by
    intro z
    have hstep := fmbsFor_blockCompose_le_maxRatio_mul_mbsFor_add_two_pow f hgl z
    conv_lhs =>
      rw [iterComp_succ_eq_reindex, fractionalMonotoneBlockSensitivityFor_reindexFun,
        monotoneBlockSensitivityFor_reindexFun]
    set m_z : ℕ := monotoneBlockSensitivityFor (blockCompose f (iterComp f l)) z
    have hm_pos : (0 : ℝ) < (m_z : ℝ) := by
      have h1 := one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl1 z
      rw [iterComp_succ_eq_reindex, monotoneBlockSensitivityFor_reindexFun] at h1
      exact Nat.cast_pos.mpr h1
    have hmin_pos : (0 : ℝ) <
        (min (monotoneBlockSensitivityFor (iterComp f (l + 1)) false)
          (monotoneBlockSensitivityFor (iterComp f (l + 1)) true) : ℝ) := by
      have h0 := one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl1 false
      have h1 := one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl1 true
      exact lt_min (Nat.cast_pos.mpr h0) (Nat.cast_pos.mpr h1)
    have hmin_le : (min (monotoneBlockSensitivityFor (iterComp f (l + 1)) false)
        (monotoneBlockSensitivityFor (iterComp f (l + 1)) true) : ℝ) ≤ (m_z : ℝ) := by
      have hm_eq : m_z = monotoneBlockSensitivityFor (iterComp f (l + 1)) z := by
        rw [iterComp_succ_eq_reindex, monotoneBlockSensitivityFor_reindexFun]
      rw [hm_eq]
      cases z
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hdiv : fractionalMonotoneBlockSensitivityFor (blockCompose f (iterComp f l)) z /
        (m_z : ℝ) ≤ maxOneSidedRatio (iterComp f l) * (1 + (2 : ℝ) ^ n / (m_z : ℝ)) := by
      rw [div_le_iff₀ hm_pos]
      calc fractionalMonotoneBlockSensitivityFor (blockCompose f (iterComp f l)) z
          ≤ maxOneSidedRatio (iterComp f l) * ((m_z : ℝ) + (2 : ℝ) ^ n) := hstep
        _ = maxOneSidedRatio (iterComp f l) * (1 + (2 : ℝ) ^ n / (m_z : ℝ)) * (m_z : ℝ) := by
            field_simp [hm_pos.ne']
    have hfrac_le : (2 : ℝ) ^ n / (m_z : ℝ) ≤ (2 : ℝ) ^ n /
        (min (monotoneBlockSensitivityFor (iterComp f (l + 1)) false)
          (monotoneBlockSensitivityFor (iterComp f (l + 1)) true) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hmin_pos hmin_le
    exact hdiv.trans (mul_le_mul_of_nonneg_left (by linarith) hR_pos.le)
  exact max_le (hbranch false) (hbranch true)

/-- For non-monotone `f` with `2 ≤ mbs(f)`, `maxOneSidedRatio (iterComp f l)` is uniformly bounded
for all `l ≥ 1` by `(n ^ (2 * n + 2) : ℝ) * Real.exp 2`. -/
private theorem maxOneSidedRatio_iterComp_le_of_two_le_mbs {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (hmbs2 : 2 ≤ monotoneBlockSensitivity f) :
    ∀ l : ℕ, 1 ≤ l →
      maxOneSidedRatio (iterComp f l) ≤
        ((n ^ (2 * n + 2) : ℕ) : ℝ) * Real.exp 2 := by
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hconst : ∀ x y : BitString 0, f x = f y := fun x y ↦ congrArg f (Subsingleton.elim x y)
    have hm0 := (monotoneBlockSensitivity_eq_zero_iff f).mpr hconst
    omega
  -- Trivial bound `maxOneSidedRatio (iterComp f l) ≤ n^l` for all `l ≥ 1`.
  have htriv : ∀ l : ℕ, 1 ≤ l → maxOneSidedRatio (iterComp f l) ≤ ((n ^ l : ℕ) : ℝ) := by
    intro l hl
    have hgl := isNonMonotoneBool_iterComp hf hl
    have hside : ∀ z : Bool, fractionalMonotoneBlockSensitivityFor (iterComp f l) z /
        (monotoneBlockSensitivityFor (iterComp f l) z : ℝ) ≤ ((n ^ l : ℕ) : ℝ) := by
      intro z
      have hm1 : (1 : ℝ) ≤ (monotoneBlockSensitivityFor (iterComp f l) z : ℝ) := by
        exact_mod_cast one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl z
      have hfm : fractionalMonotoneBlockSensitivityFor (iterComp f l) z ≤ ((n ^ l : ℕ) : ℝ) :=
        (fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity _ _).trans
          ((fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity _).trans
            (fractionalBlockSensitivity_le_card _))
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hm1)).mpr (hfm.trans (by nlinarith))
    exact max_le (hside false) (hside true)
  -- For `l ≥ 2 * n + 2`, induct using `1 + x ≤ exp(x)` and exponential growth of `mbs^z(f^l)`.
  set l₀ := 2 * n + 2
  have hind : ∀ k : ℕ,
      maxOneSidedRatio (iterComp f (l₀ + k)) ≤
        maxOneSidedRatio (iterComp f l₀) *
          Real.exp (∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := maxOneSidedRatio_iterComp_succ_le hf (l := l₀ + k) (by omega)
      have hpow0 := two_pow_div_two_le_monotoneBlockSensitivityFor_iterComp hf hmbs2
        (l₀ + k + 1) (by omega) false
      have hpow1 := two_pow_div_two_le_monotoneBlockSensitivityFor_iterComp hf hmbs2
        (l₀ + k + 1) (by omega) true
      have hmin_ge : 2 ^ ((l₀ + k + 1) / 2) ≤
          min (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) false)
            (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) true) :=
        le_min hpow0 hpow1
      have hexp_eq : (l₀ + k + 1) / 2 = n + (1 + (k + 1) / 2) := by omega
      have hfrac_le : (2 : ℝ) ^ n /
          (min (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) false)
            (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) true) : ℝ) ≤
          (2 : ℝ) ^ (-(1 + ((k + 1) / 2 : ℕ) : ℤ)) := by
        have hpos_pow : (0 : ℝ) < ((2 ^ ((l₀ + k + 1) / 2) : ℕ) : ℝ) := by positivity
        calc (2 : ℝ) ^ n /
              (min (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) false)
                (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) true) : ℝ)
            ≤ (2 : ℝ) ^ n / ((2 ^ ((l₀ + k + 1) / 2) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hpos_pow (by exact_mod_cast hmin_ge)
          _ = (2 : ℝ) ^ (-(1 + ((k + 1) / 2 : ℕ) : ℤ)) := by
              rw [hexp_eq, Nat.cast_pow, Nat.cast_ofNat, pow_add,
                show -(1 + ((k + 1) / 2 : ℕ) : ℤ) = -((1 + (k + 1) / 2 : ℕ) : ℤ) by push_cast; rfl,
                zpow_neg, zpow_natCast]
              field_simp
      have h1add : 1 + (2 : ℝ) ^ n /
          (min (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) false)
            (monotoneBlockSensitivityFor (iterComp f (l₀ + k + 1)) true) : ℝ) ≤
          Real.exp ((2 : ℝ) ^ (-(1 + ((k + 1) / 2 : ℕ) : ℤ))) := by
        linarith [hfrac_le, Real.add_one_le_exp ((2 : ℝ) ^ (-(1 + ((k + 1) / 2 : ℕ) : ℤ)))]
      have hR_nn : 0 ≤ maxOneSidedRatio (iterComp f (l₀ + k)) :=
        le_trans zero_le_one (one_le_maxOneSidedRatio (isNonMonotoneBool_iterComp hf (by omega)))
      calc maxOneSidedRatio (iterComp f (l₀ + (k + 1)))
          = maxOneSidedRatio (iterComp f ((l₀ + k) + 1)) := rfl
        _ ≤ maxOneSidedRatio (iterComp f (l₀ + k)) *
              Real.exp ((2 : ℝ) ^ (-(1 + ((k + 1) / 2 : ℕ) : ℤ))) :=
            hstep.trans (mul_le_mul_of_nonneg_left h1add hR_nn)
        _ ≤ (maxOneSidedRatio (iterComp f l₀) *
              Real.exp (∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ)))) *
              Real.exp ((2 : ℝ) ^ (-(1 + ((k + 1) / 2 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = maxOneSidedRatio (iterComp f l₀) *
              Real.exp (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ))) := by
            rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
  -- Bound the exponent sum `∑_{j < k} 2^{-(1 + ⌊(j+1)/2⌋)} ≤ 2`.
  have hsum_le2 : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ)) ≤ 2 := by
    intro k
    have hsub : Finset.range k ⊆ Finset.range (2 * (k + 1)) :=
      Finset.range_mono (by omega)
    have hnn : ∀ j, 0 ≤ (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ)) := fun j ↦ by positivity
    calc ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ))
        ≤ ∑ j ∈ Finset.range (2 * (k + 1)), (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
      _ = ∑ t ∈ Finset.range (k + 1),
            ((2 : ℝ) ^ (-(1 + ((2 * t + 1) / 2 : ℕ) : ℤ)) +
              (2 : ℝ) ^ (-(1 + ((2 * t + 2) / 2 : ℕ) : ℤ))) := by
          clear hsub
          induction k + 1 with
          | zero => simp
          | succ m ihm =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ihm, Finset.sum_range_succ, add_assoc]
      _ ≤ ∑ t ∈ Finset.range (k + 1), (2 : ℝ) * (2 : ℝ)⁻¹ ^ (t + 1) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have h1 : (2 * t + 1) / 2 = t := by omega
          have h2 : (2 * t + 2) / 2 = t + 1 := by omega
          rw [h1, h2,
            show -(1 + (t : ℕ) : ℤ) = -((t + 1 : ℕ) : ℤ) by push_cast; ring,
            show -(1 + ((t + 1 : ℕ) : ℕ) : ℤ) = -((t + 2 : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
          have hle : ((2 : ℝ)⁻¹) ^ (t + 2) ≤ ((2 : ℝ)⁻¹) ^ (t + 1) := by
            rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (t + 1)]
          linarith
      _ = 2 * ∑ t ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ (t + 1) := by rw [Finset.mul_sum]
      _ = ∑ t ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [pow_succ]; ring
      _ ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have hdiv : ((2 : ℝ)⁻¹ ^ (k + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
              2 - 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by ring
          have hnn' : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
          linarith
  -- Conclude for every `l ≥ 1`.
  intro l hl
  by_cases hle : l ≤ l₀
  · have hpow : n ^ l ≤ n ^ l₀ := Nat.pow_le_pow_right hn_pos hle
    calc maxOneSidedRatio (iterComp f l)
        ≤ ((n ^ l : ℕ) : ℝ) := htriv l hl
      _ ≤ ((n ^ l₀ : ℕ) : ℝ) := by exact_mod_cast hpow
      _ ≤ ((n ^ l₀ : ℕ) : ℝ) * Real.exp 2 := by
          have hexp1 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (n ^ l₀)]
  · have hlt : l₀ ≤ l := by omega
    have hl_eq : l = l₀ + (l - l₀) := by omega
    rw [hl_eq]
    have hR0_nn : 0 ≤ maxOneSidedRatio (iterComp f l₀) :=
      le_trans zero_le_one (one_le_maxOneSidedRatio (isNonMonotoneBool_iterComp hf (by omega)))
    calc maxOneSidedRatio (iterComp f (l₀ + (l - l₀)))
        ≤ maxOneSidedRatio (iterComp f l₀) *
            Real.exp (∑ j ∈ Finset.range (l - l₀), (2 : ℝ) ^ (-(1 + ((j + 1) / 2 : ℕ) : ℤ))) :=
          hind (l - l₀)
      _ ≤ maxOneSidedRatio (iterComp f l₀) * Real.exp 2 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum_le2 (l - l₀))) hR0_nn
      _ ≤ ((n ^ l₀ : ℕ) : ℝ) * Real.exp 2 :=
          mul_le_mul_of_nonneg_right (htriv l₀ (by omega)) (Real.exp_pos 2).le

/-- Uniform explicit ratio bound `ratioBound n` depending only on `n`. -/
noncomputable def ratioBound (n : ℕ) : ℝ :=
  (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 * (1 + (2 : ℝ) ^ n) + 1

/-- `1 ≤ ratioBound n` for all `n`. -/
theorem one_le_ratioBound (n : ℕ) : 1 ≤ ratioBound n := by
  dsimp only [ratioBound]
  have hnn : 0 ≤ (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 * (1 + (2 : ℝ) ^ n) := by
    positivity
  linarith

/-- **Theorem `thm: ratio`** (`arXiv:2406.07859`, Section 3.1 & Appendix B):
there exists a function `p : ℕ → ℝ` (explicitly `ratioBound n`) depending only on `n` such that
for EVERY Boolean function `f : {0, 1}^n → {0, 1}` and EVERY `l : ℕ`,
`fmbs(f^l) ≤ p(n) · mbs(f^l)`. -/
theorem fmbs_iterComp_le_ratioBound_mul_mbs_iterComp {n : ℕ} (f : BooleanFunction n) (l : ℕ) :
    fractionalMonotoneBlockSensitivity (iterComp f l) ≤
      ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ) := by
  have hp1 : 1 ≤ ratioBound n := one_le_ratioBound n
  by_cases hmon : IsMonotoneBool f
  · have hmonl : IsMonotoneBool (iterComp f l) := isMonotoneBool_iterComp hmon l
    have heq := (monotone_measures_eq_of_isMonotoneBool_or_isSymmetric (Or.inl hmonl)).2.1
    rw [← heq]
    nlinarith [Nat.cast_nonneg (α := ℝ) (monotoneBlockSensitivity (iterComp f l))]
  · have hf : IsNonMonotoneBool f := (isNonMonotoneBool_iff_not_isMonotoneBool f).mpr hmon
    by_cases hl0 : l = 0
    · subst hl0
      have hmono0 : Monotone (iterComp f 0) := fun x y hxy ↦ by
        rw [iterComp_zero, iterComp_zero]; exact hxy _
      have heq :=
        (monotone_measures_eq_of_isMonotoneBool_or_isSymmetric (Or.inl (Or.inl hmono0))).2.1
      rw [← heq]
      nlinarith [Nat.cast_nonneg (α := ℝ) (monotoneBlockSensitivity (iterComp f 0))]
    by_cases hl1 : l = 1
    · subst hl1
      by_cases hm1 : monotoneBlockSensitivity f ≤ 1
      · have hm1' : monotoneBlockSensitivity (iterComp f 1) ≤ 1 := by
          rw [iterComp_one_eq_reindex, monotoneBlockSensitivity_reindexFun]; exact hm1
        have hcc := monotoneCertificate_eq_monotoneBlockSensitivity_of_le_one hm1'
        have hle := fractionalMonotoneBlockSensitivity_le_monotoneCertificate (iterComp f 1)
        rw [hcc] at hle
        nlinarith [Nat.cast_nonneg (α := ℝ) (monotoneBlockSensitivity (iterComp f 1))]
      · have hm2 : 2 ≤ monotoneBlockSensitivity f := by omega
        have hR := maxOneSidedRatio_iterComp_le_of_two_le_mbs hf hm2 1 le_rfl
        have hR_le : maxOneSidedRatio (iterComp f 1) ≤ ratioBound n := by
          have hpow_le : n ^ (2 * n + 2) ≤ (n ^ 2) ^ (2 * n ^ 2 + 2) := by
            have hn1 : 1 ≤ n := by
              have hle : (monotoneBlockSensitivity f : ℝ) ≤ (n : ℝ) :=
                (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f).trans
                  ((fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity f).trans
                    (fractionalBlockSensitivity_le_card f))
              have hnat : monotoneBlockSensitivity f ≤ n := by exact_mod_cast hle
              omega
            calc n ^ (2 * n + 2) ≤ n ^ (2 * (2 * n ^ 2 + 2)) :=
                  Nat.pow_le_pow_right hn1 (by nlinarith)
              _ = (n ^ 2) ^ (2 * n ^ 2 + 2) := by rw [← pow_mul]
          have h1 : ((n ^ (2 * n + 2) : ℕ) : ℝ) * Real.exp 2 ≤
              (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_le) (Real.exp_pos 2).le
          have h2 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ n := by
            linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
          have hnn : 0 ≤ (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 := by positivity
          dsimp only [ratioBound]
          nlinarith [hR, h1, h2, hnn]
        have hgl := isNonMonotoneBool_iterComp hf (l := 1) le_rfl
        have hside : ∀ z : Bool, fractionalMonotoneBlockSensitivityFor (iterComp f 1) z ≤
            ratioBound n * (monotoneBlockSensitivity (iterComp f 1) : ℝ) := by
          intro z
          have hm_pos : (0 : ℝ) < (monotoneBlockSensitivityFor (iterComp f 1) z : ℝ) :=
            Nat.cast_pos.mpr (one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl z)
          have hmax : fractionalMonotoneBlockSensitivityFor (iterComp f 1) z /
              (monotoneBlockSensitivityFor (iterComp f 1) z : ℝ) ≤
              maxOneSidedRatio (iterComp f 1) := by
            cases z
            · exact le_max_left _ _
            · exact le_max_right _ _
          have hdiv := hmax.trans hR_le
          have hmul := (div_le_iff₀ hm_pos).mp hdiv
          have hm_le : (monotoneBlockSensitivityFor (iterComp f 1) z : ℝ) ≤
              (monotoneBlockSensitivity (iterComp f 1) : ℝ) := by
            exact_mod_cast monotoneBlockSensitivityFor_le_monotoneBlockSensitivity _ _
          exact hmul.trans (mul_le_mul_of_nonneg_left hm_le (by linarith))
        rw [fractionalMonotoneBlockSensitivity_eq_max]
        exact max_le (hside false) (hside true)
    -- General case `l ≥ 2`: reduce to `g := iterComp f 2` which ALWAYS has `2 ≤ mbs(g)`!
    have hl2 : 2 ≤ l := by omega
    let g := iterComp f 2
    have hg_non : IsNonMonotoneBool g := isNonMonotoneBool_iterComp hf (by omega)
    have hg_mbs2 : 2 ≤ monotoneBlockSensitivity g := two_le_monotoneBlockSensitivity_iterComp_two hf
    -- First bound `maxOneSidedRatio (iterComp f (2 * k))` for all `k ≥ 1`.
    have heven : ∀ k : ℕ, 1 ≤ k →
        maxOneSidedRatio (iterComp f (2 * k)) ≤
          (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 := by
      intro k hk
      obtain ⟨e, he⟩ := exists_equiv_iterComp_mul f 2 k
      have hReq : maxOneSidedRatio (iterComp g k) = maxOneSidedRatio (iterComp f (2 * k)) := by
        simp only [maxOneSidedRatio, g, he, fractionalMonotoneBlockSensitivityFor_reindexFun,
          monotoneBlockSensitivityFor_reindexFun]
      rw [← hReq]
      exact maxOneSidedRatio_iterComp_le_of_two_le_mbs hg_non hg_mbs2 k hk
    -- Deduce `maxOneSidedRatio (iterComp f l) ≤ ratioBound n` for both even and odd `l ≥ 2`.
    have hRl_le : maxOneSidedRatio (iterComp f l) ≤ ratioBound n := by
      by_cases hpar : l % 2 = 0
      · have hl_eq : l = 2 * (l / 2) := by omega
        have hReq : maxOneSidedRatio (iterComp f l) =
            maxOneSidedRatio (iterComp f (2 * (l / 2))) := by
          simp only [maxOneSidedRatio]
          rw [iterComp_congr f hl_eq, fractionalMonotoneBlockSensitivityFor_reindexFun,
            fractionalMonotoneBlockSensitivityFor_reindexFun,
            monotoneBlockSensitivityFor_reindexFun, monotoneBlockSensitivityFor_reindexFun]
        rw [hReq]
        have h1 := heven (l / 2) (by omega)
        have h2 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ n := by
          linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        have hnn : 0 ≤ (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 := by positivity
        dsimp only [ratioBound]
        nlinarith [h1, h2, hnn]
      · have hl_eq : l = 2 * (l / 2) + 1 := by omega
        have hReq : maxOneSidedRatio (iterComp f l) =
            maxOneSidedRatio (iterComp f (2 * (l / 2) + 1)) := by
          simp only [maxOneSidedRatio]
          rw [iterComp_congr f hl_eq, fractionalMonotoneBlockSensitivityFor_reindexFun,
            fractionalMonotoneBlockSensitivityFor_reindexFun,
            monotoneBlockSensitivityFor_reindexFun, monotoneBlockSensitivityFor_reindexFun]
        rw [hReq]
        have hstep := maxOneSidedRatio_iterComp_succ_le hf (l := 2 * (l / 2)) (by omega)
        have hmin1 : (1 : ℝ) ≤
            (min (monotoneBlockSensitivityFor (iterComp f (2 * (l / 2) + 1)) false)
              (monotoneBlockSensitivityFor (iterComp f (2 * (l / 2) + 1)) true) : ℝ) := by
          have hgl1 := isNonMonotoneBool_iterComp hf (l := 2 * (l / 2) + 1) (by omega)
          exact le_min
            (by exact_mod_cast one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl1 false)
            (by exact_mod_cast one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl1 true)
        have hdiv_le : (2 : ℝ) ^ n /
            (min (monotoneBlockSensitivityFor (iterComp f (2 * (l / 2) + 1)) false)
              (monotoneBlockSensitivityFor (iterComp f (2 * (l / 2) + 1)) true) : ℝ) ≤
            (2 : ℝ) ^ n := div_le_self (by positivity) hmin1
        have hR0 := heven (l / 2) (by omega)
        have hR_nn : 0 ≤ maxOneSidedRatio (iterComp f (2 * (l / 2))) :=
          le_trans zero_le_one (one_le_maxOneSidedRatio (isNonMonotoneBool_iterComp hf (by omega)))
        dsimp only [ratioBound]
        have hmul : maxOneSidedRatio (iterComp f (2 * (l / 2) + 1)) ≤
            (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 * (1 + (2 : ℝ) ^ n) := by
          calc maxOneSidedRatio (iterComp f (2 * (l / 2) + 1))
              ≤ maxOneSidedRatio (iterComp f (2 * (l / 2))) * (1 + (2 : ℝ) ^ n) :=
                hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hR_nn)
            _ ≤ (((n ^ 2) ^ (2 * n ^ 2 + 2) : ℕ) : ℝ) * Real.exp 2 * (1 + (2 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_right hR0 (by positivity)
        linarith
    have hgl := isNonMonotoneBool_iterComp hf (l := l) (by omega)
    have hside : ∀ z : Bool, fractionalMonotoneBlockSensitivityFor (iterComp f l) z ≤
        ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ) := by
      intro z
      have hm_pos : (0 : ℝ) < (monotoneBlockSensitivityFor (iterComp f l) z : ℝ) :=
        Nat.cast_pos.mpr (one_le_monotoneBlockSensitivityFor_of_nonMonotone hgl z)
      have hmax : fractionalMonotoneBlockSensitivityFor (iterComp f l) z /
          (monotoneBlockSensitivityFor (iterComp f l) z : ℝ) ≤
          maxOneSidedRatio (iterComp f l) := by
        cases z
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hdiv := hmax.trans hRl_le
      have hmul := (div_le_iff₀ hm_pos).mp hdiv
      have hm_le : (monotoneBlockSensitivityFor (iterComp f l) z : ℝ) ≤
          (monotoneBlockSensitivity (iterComp f l) : ℝ) := by
        exact_mod_cast monotoneBlockSensitivityFor_le_monotoneBlockSensitivity _ _
      exact hmul.trans (mul_le_mul_of_nonneg_left hm_le (by linarith))
    rw [fractionalMonotoneBlockSensitivity_eq_max]
    exact max_le (hside false) (hside true)

/-- Ratio form of **Theorem `thm: ratio`** (`arXiv:2406.07859`, Section 3.1):
for every nonconstant `f : {0, 1}^n → {0, 1}` and `l : ℕ`,
`fmbs(f^l) / mbs(f^l) ≤ ratioBound n`. -/
theorem fmbs_div_mbs_iterComp_le {n : ℕ} {f : BooleanFunction n} (l : ℕ)
    (hmbs : 0 < monotoneBlockSensitivity (iterComp f l)) :
    fractionalMonotoneBlockSensitivity (iterComp f l) /
        (monotoneBlockSensitivity (iterComp f l) : ℝ) ≤ ratioBound n :=
  (div_le_iff₀ (Nat.cast_pos.mpr hmbs)).mpr (fmbs_iterComp_le_ratioBound_mul_mbs_iterComp f l)

end Papers.arxiv_2406_07859

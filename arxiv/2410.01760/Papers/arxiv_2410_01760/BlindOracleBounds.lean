module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.ColoredEvictionGraph
public import Papers.arxiv_2410_01760.CombiningStoch
public import CslibFrontier.DataStructure.Paging.LRU
public import CslibFrontier.DataStructure.Paging.Marking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Cor_2` and Combined `BlindOracle` Upper Bounds

This module formalizes:
* **Corollary 6.7 (`Cor_2`, `main.tex:579–584`)**: for any `BlindOracle` execution `tr` on
  predictions `ω`, `OBJ_B ≤ 3 · OPT + 3 η / k`.
* **Section 3 combined bounds (`main.tex:204–215`)**: combining an online `DetStrategy`
  realization of `BlindOracle` with `Cslib.DataStructure.Paging.lruStrategy` (via
  `theorem_combining_deterministic`) and `Cslib.DataStructure.Paging.markingStrategy` (via
  `theorem_combining_stohastic`).

## Main definitions

* `Papers.arxiv_2410_01760.BlindOracleMem`: online memory state for `BlindOracle`.
* `Papers.arxiv_2410_01760.blindOracleStrategy`: online `DetStrategy (problem α k)` realizing
  `BlindOracle` given step-indexed predictions `ω : ℕ → ℝ`.

## Main results

* `Papers.arxiv_2410_01760.cor_2`: Corollary 6.7 (`OBJ_B ≤ 3 · OPT + 3 η / k`).
* `Papers.arxiv_2410_01760.blindOracle_min_bound`: combined `BlindOracle` bound
  `OBJ_B ≤ min(OPT + η, 3 · OPT + 3 η / k)`.
* `Papers.arxiv_2410_01760.blindOracle_combined_lru`,
  `Papers.arxiv_2410_01760.blindOracle_combined_marking`: Section 3 deterministic and randomized
  combined competitive bounds.
-/

open Cslib.DataStructure.Online Cslib.DataStructure.Paging
open scoped ENNReal

public section

namespace Papers.arxiv_2410_01760

section Cor2

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

/-! ### Corollary 6.7 (`Cor_2`) -/

/-- **Corollary 6.7 (`Cor_2`, `main.tex:579–584`)**:
For any cache capacity `k > 0`, predictions `ω : Fin T → ℝ`, and `BlindOracle` execution
`tr : CacheTrace k σ`,
`OBJ_B ≤ 3 · OPT + 3 · η / k`. -/
theorem cor_2 {ω : Fin T → ℝ} (hk : 0 < k) {tr : CacheTrace k σ} (hB : IsBlindOracle ω tr) :
    (tr.obj : ℝ) ≤ 3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  -- Degenerate case: at most `k` distinct pages requested, so no evictions occur and `tr.obj = opt`
  by_cases hdist : (Finset.univ.image σ).card ≤ k
  · have hobj_eq : tr.obj = opt hk σ := by
      have h1 := tr.evictionCount_add_min_distinct_eq_obj
      have h2 := (beladyTrace hk σ).evictionCount_add_min_distinct_eq_obj
      have htr0 : tr.evictionCount = 0 := by
        rw [CacheTrace.evictionCount_eq_card_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro t _
        rw [CacheTrace.isEvictStep_iff, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none]
        by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
        · obtain ⟨j, hj, hσj⟩ := hhit; exact (tr.step_hit t j hj hσj).1
        · have hsub : (tr.idxSet t.castSucc).image σ ⊂ Finset.univ.image σ := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.image_subset_image (Finset.subset_univ _), fun heq ↦ ?_⟩
            have hmem : σ t ∈ (tr.idxSet t.castSucc).image σ :=
              heq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
            obtain ⟨j, hj, hσj⟩ := Finset.mem_image.mp hmem
            exact hhit ⟨j, hj, hσj⟩
          have hcard_lt : (tr.idxSet t.castSucc).card < k := by
            calc (tr.idxSet t.castSucc).card
                = ((tr.idxSet t.castSucc).image σ).card :=
                  (Finset.card_image_of_injOn (tr.injOn_idxSet t.castSucc)).symm
              _ < (Finset.univ.image σ).card := Finset.card_lt_card hsub
              _ ≤ k := hdist
          push Not at hhit
          exact (tr.step_insert t hhit hcard_lt).1
      have hbel0 : (beladyTrace hk σ).evictionCount = 0 := by
        have hle := opt_le_obj hk tr
        rw [opt_eq] at hle; omega
      rw [opt_eq]; omega
    rw [hobj_eq]
    have hη := totalLoss_nonneg σ ω
    have : 0 ≤ 3 * totalLoss σ ω / (k : ℝ) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (opt hk σ)]
  -- Main case: `(Finset.univ.image σ).card > k`, so `evictionCount + k = OPT`!
  push Not at hdist
  have hopt_ev : (beladyTrace hk σ).evictionCount + k = opt hk σ := by
    rw [opt_eq]
    have h := (beladyTrace hk σ).evictionCount_add_min_distinct_eq_obj
    rwa [Nat.min_eq_left (Nat.le_of_lt hdist)] at h
  obtain ⟨H, hnov, hchron, hcol_le, hobj_le⟩ :=
    lemma_coloredErrorGraphExistence1_of_trace (beladyTrace hk σ) tr
  have hn_le : H.usedColors.card + k ≤ opt hk σ := by omega
  -- Helper: unique eviction time `evTime j` for every target `j` of an edge in `H`
  have hex_ev : ∀ j : Fin T, (∃ i, (i, j) ∈ H.edges) → ∃ t : Fin T, tr.evicted t = some j := by
    rintro j ⟨i, hij⟩
    obtain ⟨t, hev, _, _⟩ := H.edge_valid (i, j) hij
    exact ⟨t, hev⟩
  let evTime (j : Fin T) : ℕ :=
    if h : ∃ i, (i, j) ∈ H.edges then (Classical.choose (hex_ev j h)).val else 0
  have hevTime_spec : ∀ i j, (i, j) ∈ H.edges →
      ∃ t : Fin T, t.val = evTime j ∧ tr.evicted t = some j := by
    intro i j hij
    have h : ∃ i', (i', j) ∈ H.edges := ⟨i, hij⟩
    exact ⟨Classical.choose (hex_ev j h), by simp [evTime, h], Classical.choose_spec (hex_ev j h)⟩
  have hevTime_eq : ∀ {i j t : Fin T}, (i, j) ∈ H.edges → tr.evicted t = some j →
      evTime j = t.val := by
    intro i j t hij hev
    obtain ⟨t', ht', hev'⟩ := hevTime_spec i j hij
    rw [← ht', tr.eq_of_evicted_eq_some hev' hev]
  -- For each color `col ∈ H.usedColors`, let `Ecol col` be its target vertices and `Mcol col` its
  -- middle target vertices (removing the minimum and maximum `evTime` elements).
  let Ecol (col : ℕ) : Finset (Fin T) :=
    (H.edges.filter fun e ↦ H.color e = col).image Prod.snd
  let Mcol (col : ℕ) : Finset (Fin T) :=
    if hne : (Ecol col).Nonempty then
      let jMin := Classical.choose ((Ecol col).exists_min_image evTime hne)
      let jMax := Classical.choose ((Ecol col).exists_max_image evTime hne)
      ((Ecol col).erase jMin).erase jMax
    else ∅
  have hMcol_sub : ∀ col, Mcol col ⊆ Ecol col := by
    intro col
    dsimp only [Mcol]
    split_ifs with hne
    · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    · exact Finset.empty_subset _
  have hMcol_card : ∀ col, (Ecol col).card ≤ (Mcol col).card + 2 := by
    intro col
    dsimp only [Mcol]
    split_ifs with hne
    · set jMin := Classical.choose ((Ecol col).exists_min_image evTime hne)
      set jMax := Classical.choose ((Ecol col).exists_max_image evTime hne)
      have h2 := Finset.pred_card_le_card_erase (a := jMin) (s := Ecol col)
      have h3 := Finset.pred_card_le_card_erase (a := jMax) (s := (Ecol col).erase jMin)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  -- Properties of middle vertices `y ∈ Mcol col`: there exist `jMin, jMax ∈ Ecol col` bracketing
  -- `y`
  have hMcol_bounds : ∀ col y, y ∈ Mcol col →
      ∃ jMin jMax : Fin T, jMin ∈ Ecol col ∧ jMax ∈ Ecol col ∧
        jMin ≠ y ∧ jMax ≠ y ∧ evTime jMin < evTime y ∧ evTime y < evTime jMax ∧
        nextReq σ jMin ≤ evTime y ∧ nextReq σ y ≤ evTime jMax := by
    intro col y hy
    dsimp only [Mcol] at hy
    split_ifs at hy with hne
    · set jMin := Classical.choose ((Ecol col).exists_min_image evTime hne)
      set jMax := Classical.choose ((Ecol col).exists_max_image evTime hne)
      have hjMin_spec := Classical.choose_spec ((Ecol col).exists_min_image evTime hne)
      have hjMax_spec := Classical.choose_spec ((Ecol col).exists_max_image evTime hne)
      have hy_ne_max : y ≠ jMax := Finset.ne_of_mem_erase hy
      have hy_mem1 := Finset.mem_of_mem_erase hy
      have hy_ne_min : y ≠ jMin := Finset.ne_of_mem_erase hy_mem1
      have hy_E : y ∈ Ecol col := Finset.mem_of_mem_erase hy_mem1
      -- Extract edges for `jMin`, `y`, `jMax`
      obtain ⟨eMin, heMin, heMin_eq⟩ := Finset.mem_image.mp hjMin_spec.1
      obtain ⟨eY, heY, heY_eq⟩ := Finset.mem_image.mp hy_E
      obtain ⟨eMax, heMax, heMax_eq⟩ := Finset.mem_image.mp hjMax_spec.1
      obtain ⟨heMin_E, hcMin⟩ := Finset.mem_filter.mp heMin
      obtain ⟨heY_E, hcY⟩ := Finset.mem_filter.mp heY
      obtain ⟨heMax_E, hcMax⟩ := Finset.mem_filter.mp heMax
      have hnov1 := hnov eMin heMin_E eY heY_E
        (fun h ↦ hy_ne_min (heY_eq.symm.trans ((congrArg Prod.snd h).symm.trans heMin_eq)))
        (hcMin.trans hcY.symm)
      have hnov2 := hnov eY heY_E eMax heMax_E
        (fun h ↦ hy_ne_max (heY_eq.symm.trans ((congrArg Prod.snd h).trans heMax_eq)))
        (hcY.trans hcMax.symm)
      obtain ⟨tMin, htMin, hevMin⟩ := hevTime_spec eMin.1 eMin.2 heMin_E
      obtain ⟨tY, htY, hevY⟩ := hevTime_spec eY.1 eY.2 heY_E
      obtain ⟨tMax, htMax, hevMax⟩ := hevTime_spec eMax.1 eMax.2 heMax_E
      have hmin_le : evTime jMin ≤ evTime y := hjMin_spec.2 y hy_E
      have hmax_ge : evTime y ≤ evTime jMax := hjMax_spec.2 y hy_E
      change eMin.2 = jMin at heMin_eq
      change eMax.2 = jMax at heMax_eq
      rw [← heMin_eq, ← heY_eq] at hmin_le
      rw [← heY_eq, ← heMax_eq] at hmax_ge
      have hne_t1 : tMin ≠ tY := fun h ↦ hy_ne_min
        (heY_eq.symm.trans ((Option.some.inj (hevY.symm.trans (h ▸ hevMin))).trans heMin_eq))
      have hne_t2 : tY ≠ tMax := fun h ↦ hy_ne_max
        (heY_eq.symm.trans ((Option.some.inj (hevY.symm.trans (h ▸ hevMax))).trans heMax_eq))
      have hlt_t1 : tMin < tY := Fin.lt_def.mpr (by
        have : tMin.val ≠ tY.val := fun h ↦ hne_t1 (Fin.ext h); omega)
      have hlt_t2 : tY < tMax := Fin.lt_def.mpr (by
        have : tY.val ≠ tMax.val := fun h ↦ hne_t2 (Fin.ext h); omega)
      have hνMin_le : nextReq σ eMin.2 ≤ evTime eY.2 := by
        have := (hnov1 tMin tY hevMin hevY).1 hlt_t1; omega
      have hνY_le : nextReq σ eY.2 ≤ evTime eMax.2 := by
        have := (hnov2 tY tMax hevY hevMax).1 hlt_t2; omega
      rw [heMin_eq, heY_eq] at hνMin_le
      rw [heY_eq, heMax_eq] at hνY_le
      have hlt_val1 : evTime jMin < evTime y := by
        rw [← heMin_eq, ← heY_eq]; have := Fin.lt_def.mp hlt_t1; omega
      have hlt_val2 : evTime y < evTime jMax := by
        rw [← heY_eq, ← heMax_eq]; have := Fin.lt_def.mp hlt_t2; omega
      exact ⟨jMin, jMax, hjMin_spec.1, hjMax_spec.1, hy_ne_min.symm, hy_ne_max.symm,
        hlt_val1, hlt_val2, hνMin_le, hνY_le⟩
    · exact absurd hy (Finset.notMem_empty _)
  -- Pairwise disjointness of `Ecol col` across colors (since `H.inDegree_le_one`)
  have hEcol_disj : Set.PairwiseDisjoint (H.usedColors : Set ℕ) Ecol := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨e₂, he₂, h2⟩ := Finset.mem_image.mp hy₂
    obtain ⟨hE₁, hc₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨hE₂, hc₂⟩ := Finset.mem_filter.mp he₂
    have hsrc : e₁.1 = e₂.1 := H.inDegree_le_one e₁.1 e₂.1 e₁.2 hE₁ (h2.symm ▸ hE₂)
    have heq : e₁ = e₂ := Prod.ext hsrc h2.symm
    exact hne (hc₁.symm.trans ((congrArg H.color heq).trans hc₂))
  have hMcol_disj : Set.PairwiseDisjoint (H.usedColors : Set ℕ) Mcol :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ (hEcol_disj hc₁ hc₂ hne).mono (hMcol_sub c₁) (hMcol_sub c₂)
  -- Set `S` of all middle targets across all colors
  let S : Finset (Fin T) := H.usedColors.biUnion Mcol
  have hS_card : H.edges.card ≤ S.card + 2 * H.usedColors.card := by
    have hE_sum : ∑ col ∈ H.usedColors, (Ecol col).card = H.edges.card := by
      have hEcol_card : ∀ col, (Ecol col).card = (H.edges.filter fun e ↦ H.color e = col).card := by
        intro col
        refine Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ hsnd ↦ ?_
        have hE₁ := (Finset.mem_filter.mp h₁).1
        have hE₂ := (Finset.mem_filter.mp h₂).1
        exact Prod.ext (H.inDegree_le_one e₁.1 e₂.1 e₁.2 hE₁ (hsnd ▸ hE₂)) hsnd
      simp_rw [hEcol_card]
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨H.color e, H.color_mem e h, h, rfl⟩⟩
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hS_eq : S.card = ∑ col ∈ H.usedColors, (Mcol col).card := Finset.card_biUnion hMcol_disj
    rw [← hE_sum, hS_eq]
    calc ∑ col ∈ H.usedColors, (Ecol col).card
        ≤ ∑ col ∈ H.usedColors, ((Mcol col).card + 2) :=
          Finset.sum_le_sum fun col _ ↦ hMcol_card col
      _ = (∑ col ∈ H.usedColors, (Mcol col).card) + 2 * H.usedColors.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Every `y ∈ S` has `nextReq σ y < T` (since `nextReq σ y ≤ evTime jMax < T`)
  have hS_lt_T : ∀ y ∈ S, nextReq σ y < T := by
    intro y hy
    obtain ⟨col, _, hyM⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨_, jMax, _, hjMax, _, _, _, _, _, hle⟩ := hMcol_bounds col y hyM
    obtain ⟨eMax, heMax, rfl⟩ := Finset.mem_image.mp hjMax
    obtain ⟨tMax, htMax, _⟩ := hevTime_spec eMax.1 eMax.2 (Finset.mem_filter.mp heMax).1
    omega
  -- Step 1: Bound `∑ y ∈ S, (nextReq σ y - evTime y) ≤ totalLoss σ ω` by grouping by source `x`!
  let S_at (x : Fin T) : Finset (Fin T) := S.filter fun y ↦ (x, y) ∈ H.edges
  have hS_part : S = Finset.univ.biUnion S_at := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_at, Finset.mem_filter]
    constructor
    · intro hy
      obtain ⟨col, _, hyM⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hMcol_sub col hyM)
      exact ⟨e.1, hy, (Finset.mem_filter.mp he).1⟩
    · rintro ⟨_, hy, _⟩; exact hy
  have hS_at_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin T)) S_at := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y h₁ h₂
    exact hne (H.inDegree_le_one x₁ x₂ y (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have hL_at : ∀ x : Fin T,
      (∑ y ∈ S_at x, ((nextReq σ y - evTime y : ℕ) : ℝ)) ≤
        leftLoss σ ω x + ∑ y ∈ H.outNeighbors x, rightLoss σ ω y := by
    intro x
    by_cases hne : (H.outNeighbors x).Nonempty
    · -- Pick `y_* ∈ H.outNeighbors x` minimizing `nextReq σ`!
      obtain ⟨yStar, hyStar, hyStar_min⟩ := (H.outNeighbors x).exists_min_image (nextReq σ) hne
      have hyStar_E : (x, yStar) ∈ H.edges := H.mem_outNeighbors_iff.mp hyStar
      -- Intervals `Ico (evTime y) (nextReq σ y)` for `y ∈ S_at x` are pairwise disjoint and lie
      -- inside `Ico (nextReq σ yStar) (nextReq σ x)`!
      let I (y : Fin T) : Finset ℕ := Finset.Ico (evTime y) (nextReq σ y)
      have hI_sub : ∀ y ∈ S_at x, I y ⊆ Finset.Ico (nextReq σ yStar) (nextReq σ x) := by
        intro y hy
        obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
        obtain ⟨col, _, hyM⟩ := Finset.mem_biUnion.mp hyS
        obtain ⟨jMin, _, hjMin, _, _, _, _, _, hνMin_le, _⟩ := hMcol_bounds col y hyM
        obtain ⟨eMin, heMin, rfl⟩ := Finset.mem_image.mp hjMin
        obtain ⟨heMin_E, hcMin⟩ := Finset.mem_filter.mp heMin
        have hcol_xy : H.color (x, y) = col := by
          obtain ⟨eY, heY, heY2⟩ := Finset.mem_image.mp (hMcol_sub col hyM)
          obtain ⟨hEY, hcY⟩ := Finset.mem_filter.mp heY
          have hsrc := H.inDegree_le_one x eY.1 y hxy (heY2.symm ▸ hEY)
          have heq : (x, y) = eY := Prod.ext hsrc heY2.symm
          exact heq ▸ hcY
        have hsrc_min : eMin.1 = x :=
          H.same_source eMin heMin_E (x, y) hxy (hcMin.trans hcol_xy.symm)
        have hmin_out : eMin.2 ∈ H.outNeighbors x :=
          H.mem_outNeighbors_iff.mpr (hsrc_min ▸ heMin_E)
        have hνStar_le : nextReq σ yStar ≤ nextReq σ eMin.2 := hyStar_min eMin.2 hmin_out
        have hν_lt_x : nextReq σ y < nextReq σ x := H.nextReq_lt_of_mem hxy
        intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_Ico.mp hv
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hI_disj : Set.PairwiseDisjoint (S_at x : Set (Fin T)) I := by
        intro y₁ hy₁ y₂ hy₂ hne_y
        obtain ⟨hy₁S, hxy₁⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨hy₂S, hxy₂⟩ := Finset.mem_filter.mp hy₂
        obtain ⟨col₁, _, hy₁M⟩ := Finset.mem_biUnion.mp hy₁S
        obtain ⟨col₂, _, hy₂M⟩ := Finset.mem_biUnion.mp hy₂S
        have hcol₁ : H.color (x, y₁) = col₁ := by
          obtain ⟨e, he, he2⟩ := Finset.mem_image.mp (hMcol_sub col₁ hy₁M)
          obtain ⟨hE, hc⟩ := Finset.mem_filter.mp he
          have heq : (x, y₁) = e :=
            Prod.ext (H.inDegree_le_one x e.1 y₁ hxy₁ (he2.symm ▸ hE)) he2.symm
          exact heq ▸ hc
        have hcol₂ : H.color (x, y₂) = col₂ := by
          obtain ⟨e, he, he2⟩ := Finset.mem_image.mp (hMcol_sub col₂ hy₂M)
          obtain ⟨hE, hc⟩ := Finset.mem_filter.mp he
          have heq : (x, y₂) = e :=
            Prod.ext (H.inDegree_le_one x e.1 y₂ hxy₂ (he2.symm ▸ hE)) he2.symm
          exact heq ▸ hc
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨ha₁, hb₁⟩ := Finset.mem_Ico.mp hv₁
        obtain ⟨ha₂, hb₂⟩ := Finset.mem_Ico.mp hv₂
        rcases lt_trichotomy col₁ col₂ with hlt | heqc | hgt
        · obtain ⟨_, jMax₁, _, hjMax₁, _, _, _, _, _, hν₁_le⟩ := hMcol_bounds col₁ y₁ hy₁M
          obtain ⟨eMax₁, heMax₁, rfl⟩ := Finset.mem_image.mp hjMax₁
          obtain ⟨hEMax₁, hcMax₁⟩ := Finset.mem_filter.mp heMax₁
          have hsrcMax₁ : eMax₁.1 = x :=
            H.same_source eMax₁ hEMax₁ (x, y₁) hxy₁ (hcMax₁.trans hcol₁.symm)
          obtain ⟨tMax₁, htMax₁, hevMax₁⟩ := hevTime_spec eMax₁.1 eMax₁.2 hEMax₁
          obtain ⟨t₂, ht₂, hev₂⟩ := hevTime_spec x y₂ hxy₂
          have hchron' := hchron eMax₁ hEMax₁ (x, y₂) hxy₂ hsrcMax₁
            (by rw [hcMax₁, hcol₂]; exact hlt) tMax₁ t₂ hevMax₁ hev₂
          omega
        · have hnov' := hnov (x, y₁) hxy₁ (x, y₂) hxy₂ (fun h ↦ hne_y (congrArg Prod.snd h))
            (hcol₁.trans (heqc.trans hcol₂.symm))
          obtain ⟨t₁, ht₁, hev₁⟩ := hevTime_spec x y₁ hxy₁
          obtain ⟨t₂, ht₂, hev₂⟩ := hevTime_spec x y₂ hxy₂
          have hne_t : t₁ ≠ t₂ := fun h ↦
            hne_y (Option.some.inj (hev₁.symm.trans (h ▸ hev₂)))
          rcases lt_or_gt_of_ne hne_t with hlt_t | hgt_t
          · have h1 := (hnov' t₁ t₂ hev₁ hev₂).1 hlt_t; dsimp only at h1; omega
          · have h2 := (hnov' t₁ t₂ hev₁ hev₂).2 hgt_t; dsimp only at h2; omega
        · obtain ⟨_, jMax₂, _, hjMax₂, _, _, _, _, _, hν₂_le⟩ := hMcol_bounds col₂ y₂ hy₂M
          obtain ⟨eMax₂, heMax₂, rfl⟩ := Finset.mem_image.mp hjMax₂
          obtain ⟨hEMax₂, hcMax₂⟩ := Finset.mem_filter.mp heMax₂
          have hsrcMax₂ : eMax₂.1 = x :=
            H.same_source eMax₂ hEMax₂ (x, y₂) hxy₂ (hcMax₂.trans hcol₂.symm)
          obtain ⟨tMax₂, htMax₂, hevMax₂⟩ := hevTime_spec eMax₂.1 eMax₂.2 hEMax₂
          obtain ⟨t₁, ht₁, hev₁⟩ := hevTime_spec x y₁ hxy₁
          have hchron' := hchron eMax₂ hEMax₂ (x, y₁) hxy₁ hsrcMax₂
            (by rw [hcMax₂, hcol₁]; exact hgt) tMax₂ t₁ hevMax₂ hev₁
          omega
      have hsum_nat : ∑ y ∈ S_at x, (nextReq σ y - evTime y) ≤ nextReq σ x - nextReq σ yStar := by
        calc ∑ y ∈ S_at x, (nextReq σ y - evTime y)
            = ∑ y ∈ S_at x, (I y).card :=
              Finset.sum_congr rfl fun y _ ↦ (Nat.card_Ico _ _).symm
          _ = ((S_at x).biUnion I).card := (Finset.card_biUnion hI_disj).symm
          _ ≤ (Finset.Ico (nextReq σ yStar) (nextReq σ x)).card :=
              Finset.card_le_card (Finset.biUnion_subset.mpr hI_sub)
          _ = nextReq σ x - nextReq σ yStar := Nat.card_Ico _ _
      have hν_lt_star : nextReq σ yStar < nextReq σ x := H.nextReq_lt_of_mem hyStar_E
      have hsum_R : (∑ y ∈ S_at x, ((nextReq σ y - evTime y : ℕ) : ℝ)) ≤
          (nextReq σ x : ℝ) - (nextReq σ yStar : ℝ) := by
        rw [← Nat.cast_sum]
        have h1 : (∑ y ∈ S_at x, (nextReq σ y - evTime y)) + nextReq σ yStar ≤ nextReq σ x := by
          omega
        have h2 : ((∑ y ∈ S_at x, (nextReq σ y - evTime y) : ℕ) : ℝ) + (nextReq σ yStar : ℝ) ≤
            (nextReq σ x : ℝ) := by exact_mod_cast h1
        linarith
      obtain ⟨tStar, hevStar, hx_mem, _⟩ := H.edge_valid (x, yStar) hyStar_E
      have hω_le : ω x ≤ ω yStar := hB.le hevStar hx_mem
      have hlr : (nextReq σ x : ℝ) - (nextReq σ yStar : ℝ) ≤
          leftLoss σ ω x + rightLoss σ ω yStar := by
        have := sub_le_leftLoss σ ω x
        have := sub_le_rightLoss σ ω yStar
        linarith
      have hsr : rightLoss σ ω yStar ≤ ∑ y ∈ H.outNeighbors x, rightLoss σ ω y :=
        Finset.single_le_sum (fun y _ ↦ rightLoss_nonneg σ ω y) hyStar
      linarith
    · have hempty : S_at x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        exact hne ⟨y, H.mem_outNeighbors_iff.mpr (Finset.mem_filter.mp hy).2⟩
      rw [hempty, Finset.sum_empty]
      exact add_nonneg (leftLoss_nonneg σ ω x)
        (Finset.sum_nonneg fun y _ ↦ rightLoss_nonneg σ ω y)
  have hsum_L : (∑ y ∈ S, ((nextReq σ y - evTime y : ℕ) : ℝ)) ≤ totalLoss σ ω := by
    rw [hS_part, Finset.sum_biUnion hS_at_disj]
    calc ∑ x : Fin T, ∑ y ∈ S_at x, ((nextReq σ y - evTime y : ℕ) : ℝ)
        ≤ ∑ x : Fin T, (leftLoss σ ω x + ∑ y ∈ H.outNeighbors x, rightLoss σ ω y) :=
          Finset.sum_le_sum fun x _ ↦ hL_at x
      _ = (∑ x : Fin T, leftLoss σ ω x) +
            ∑ x : Fin T, ∑ y ∈ H.outNeighbors x, rightLoss σ ω y := Finset.sum_add_distrib
      _ ≤ (∑ x : Fin T, leftLoss σ ω x) + ∑ y : Fin T, rightLoss σ ω y := by
          refine add_le_add le_rfl ?_
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin T)) H.outNeighbors := by
            intro x₁ _ x₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy₁ hy₂
            exact hne (H.inDegree_le_one x₁ x₂ y (H.mem_outNeighbors_iff.mp hy₁)
              (H.mem_outNeighbors_iff.mp hy₂))
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg fun y ↦ rightLoss_nonneg σ ω y
      _ = totalLoss σ ω := by linarith [sum_rightLoss_add_sum_leftLoss σ ω]
  -- Step 2: In-cache inversions `M_cache y` for `y ∈ S`: `L(y) + M_cache(y) ≥ k`!
  let evFin (y : Fin T) : Fin T :=
    if h : ∃ i, (i, y) ∈ H.edges then Classical.choose (hex_ev y h) else y
  let McacheSet (y : Fin T) : Finset (Fin T) :=
    (tr.idxSet (evFin y).castSucc).filter fun y' ↦ nextReq σ y < nextReq σ y' ∧ ω y' ≤ ω y
  have hMcache_le_k : ∀ y ∈ S, (McacheSet y).card ≤ k := by
    intro y _
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (tr.card_idxSet_le _)
  have hL_add_M : ∀ y ∈ S, k ≤ (nextReq σ y - evTime y) + (McacheSet y).card := by
    intro y hy
    obtain ⟨col, _, hyM⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hMcol_sub col hyM)
    have hE := (Finset.mem_filter.mp he).1
    have hex : ∃ i, (i, e.2) ∈ H.edges := ⟨e.1, hE⟩
    set t := evFin e.2
    have ht_ev : tr.evicted t = some e.2 := by
      simpa only [t, evFin, hex, ↓reduceDIte] using Classical.choose_spec (hex_ev e.2 hex)
    have ht_val : evTime e.2 = t.val := hevTime_eq hE ht_ev
    have hfull : (tr.idxSet t.castSucc).card = k := (tr.evicted_eq_some_spec ht_ev).2.2.1
    have hy_in : e.2 ∈ tr.idxSet t.castSucc := (tr.evicted_eq_some_spec ht_ev).2.1
    -- Split `tr.idxSet t.castSucc` into `{y' | ν(y') ≤ ν(y)}` and `{y' | ν(y') > ν(y)}`
    let A := (tr.idxSet t.castSucc).filter fun y' ↦ nextReq σ y' ≤ nextReq σ e.2
    let B := (tr.idxSet t.castSucc).filter fun y' ↦ nextReq σ e.2 < nextReq σ y'
    have hAB : A.card + B.card = k := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro z hz₁ hz₂
        have h1 := (Finset.mem_filter.mp hz₁).2; have h2 := (Finset.mem_filter.mp hz₂).2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : A ∪ B = tr.idxSet t.castSucc := by
        ext z; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (nextReq σ z) (nextReq σ e.2) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [hu, hfull]
    -- Every `y' ∈ B` has `ω y' ≤ ω e.2` since `tr` is `BlindOracle` and evicted `e.2`!
    have hB_sub : B ⊆ McacheSet e.2 := by
      intro y' hy'
      obtain ⟨hy'_mem, hν_gt⟩ := Finset.mem_filter.mp hy'
      exact Finset.mem_filter.mpr ⟨hy'_mem, hν_gt, hB.le ht_ev hy'_mem⟩
    -- Every `y' ∈ A` has `t.val < nextReq σ y' ≤ nextReq σ e.2` and `nextReq σ` is injective on
    -- `A`!
    have hA_le : A.card ≤ nextReq σ e.2 - evTime e.2 := by
      have hν_y_lt : nextReq σ e.2 < T := hS_lt_T e.2 hy
      have hinj : Set.InjOn (nextReq σ) (A : Set (Fin T)) := by
        intro z₁ hz₁ z₂ hz₂ heq
        have hz₁_lt : nextReq σ z₁ < T := lt_of_le_of_lt (Finset.mem_filter.mp hz₁).2 hν_y_lt
        have hz₂_lt : nextReq σ z₂ < T := lt_of_le_of_lt (Finset.mem_filter.mp hz₂).2 hν_y_lt
        exact nextReq_injOn_lt σ hz₁_lt hz₂_lt heq
      have hsub_Ioc : A.image (nextReq σ) ⊆ Finset.Ioc t.val (nextReq σ e.2) := by
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hz_mem, hz_le⟩ := Finset.mem_filter.mp hz
        have hge := tr.le_nextReq_of_mem_idxSet t.castSucc hz_mem
        have hne_t : nextReq σ z ≠ t.val := by
          intro heq
          have hσz := sigma_nextReq (σ := σ) (t := z) (lt_of_le_of_lt hz_le hν_y_lt)
          have hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t :=
            ⟨z, hz_mem, by
              have hfin : (⟨nextReq σ z, lt_of_le_of_lt hz_le hν_y_lt⟩ : Fin T) = t :=
                Fin.ext heq
              exact hfin ▸ hσz.symm⟩
          obtain ⟨j, hj, hσj⟩ := hhit
          have hnone := (tr.step_hit t j hj hσj).1
          rw [ht_ev] at hnone; cases hnone
        simp only [Fin.val_castSucc] at hge
        exact Finset.mem_Ioc.mpr ⟨by omega, hz_le⟩
      calc A.card = (A.image (nextReq σ)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ioc t.val (nextReq σ e.2)).card := Finset.card_le_card hsub_Ioc
        _ = nextReq σ e.2 - t.val := Nat.card_Ioc _ _
        _ = nextReq σ e.2 - evTime e.2 := by rw [ht_val]
    have hB_le : B.card ≤ (McacheSet e.2).card := Finset.card_le_card hB_sub
    omega
  -- Step 3: Bound `∑ y ∈ S, (McacheSet y).card ≤ 2 * totalLoss σ ω + k^2` via `S_near` / `S_far`!
  let S_near := S.filter fun y ↦ T - nextReq σ y < k
  let S_far := S.filter fun y ↦ k ≤ T - nextReq σ y
  have hS_split : ∑ y ∈ S, ((McacheSet y).card : ℝ) =
      (∑ y ∈ S_near, ((McacheSet y).card : ℝ)) + ∑ y ∈ S_far, ((McacheSet y).card : ℝ) := by
    have hdisj : Disjoint S_near S_far := by
      rw [Finset.disjoint_left]; intro y h₁ h₂
      have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
    rw [← Finset.sum_union hdisj]
    congr 1; ext y; simp only [S_near, S_far, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; rcases lt_or_ge (T - nextReq σ y) k with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hnear_bound : ∑ y ∈ S_near, ((McacheSet y).card : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
    have hinj : Set.InjOn (nextReq σ) (S_near : Set (Fin T)) :=
      fun a ha b hb heq ↦ nextReq_injOn_lt σ (hS_lt_T a (Finset.mem_filter.mp ha).1)
        (hS_lt_T b (Finset.mem_filter.mp hb).1) heq
    have hsub_Ico : S_near.image (nextReq σ) ⊆ Finset.Ico (T - k) T := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have h1 := (Finset.mem_filter.mp hy).2
      have h2 := hS_lt_T y (Finset.mem_filter.mp hy).1
      exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
    have hcard_near : S_near.card ≤ k := by
      calc S_near.card = (S_near.image (nextReq σ)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico (T - k) T).card := Finset.card_le_card hsub_Ico
        _ = T - (T - k) := Nat.card_Ico _ _
        _ ≤ k := by omega
    calc ∑ y ∈ S_near, ((McacheSet y).card : ℝ)
        ≤ ∑ _y ∈ S_near, (k : ℝ) := Finset.sum_le_sum fun y hy ↦ by
          exact_mod_cast hMcache_le_k y (Finset.mem_filter.mp hy).1
      _ = (S_near.card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (k : ℝ) := by gcongr
  have hfar_bound : ∑ y ∈ S_far, ((McacheSet y).card : ℝ) ≤ 2 * totalLoss σ ω := by
    -- Split every in-cache inversion `(y, y')` (`y ∈ S_far, y' ∈ McacheSet y`) into
    -- Type 1 (`ν(y') - ν(y) ≤ 2 * rightLoss y`) and Type 2 (`ν(y') - ν(y) ≤ 2 * leftLoss y'`).
    let T1 (y : Fin T) := (McacheSet y).filter fun y' ↦
      ((nextReq σ y' : ℝ) - (nextReq σ y : ℝ)) ≤ 2 * rightLoss σ ω y
    let T2 (y : Fin T) := (McacheSet y).filter fun y' ↦
      ((nextReq σ y' : ℝ) - (nextReq σ y : ℝ)) ≤ 2 * leftLoss σ ω y'
    have hcover : ∀ y ∈ S_far, (McacheSet y).card ≤ (T1 y).card + (T2 y).card := by
      intro y _
      have hsub : McacheSet y ⊆ T1 y ∪ T2 y := by
        intro y' hy'
        obtain ⟨_, _, hω_le⟩ := Finset.mem_filter.mp hy'
        have hlr : (nextReq σ y' : ℝ) - (nextReq σ y : ℝ) ≤
            leftLoss σ ω y' + rightLoss σ ω y := by
          have := sub_le_leftLoss σ ω y'
          have := sub_le_rightLoss σ ω y
          linarith
        by_cases h1 : (nextReq σ y' : ℝ) - (nextReq σ y : ℝ) ≤ 2 * rightLoss σ ω y
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy', h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy', by linarith⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    -- Type 1 bound for fixed `y ∈ S_far`: `(T1 y).card ≤ 2 * rightLoss σ ω y`
    have hT1_le : ∀ y ∈ S_far, ((T1 y).card : ℝ) ≤ 2 * rightLoss σ ω y := by
      intro y hy
      have hyS := (Finset.mem_filter.mp hy).1
      have hfar := (Finset.mem_filter.mp hy).2
      have hνy_lt := hS_lt_T y hyS
      by_cases hbig : (T : ℝ) - (nextReq σ y : ℝ) ≤ 2 * rightLoss σ ω y
      · have h1 : ((T1 y).card : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (hMcache_le_k y hyS)
        have h2 : (k : ℝ) ≤ (T : ℝ) - (nextReq σ y : ℝ) := by
          have : k + nextReq σ y ≤ T := by omega
          have : (k : ℝ) + (nextReq σ y : ℝ) ≤ (T : ℝ) := by exact_mod_cast this
          linarith
        linarith
      · push Not at hbig
        -- Every `y' ∈ T1 y` has `nextReq σ y' < T`, so `nextReq σ` is injective on `T1 y`!
        have hlt_T : ∀ y' ∈ T1 y, nextReq σ y' < T := by
          intro y' hy'
          have hle := (Finset.mem_filter.mp hy').2
          have hleT : nextReq σ y' ≤ T := nextReq_le σ y'
          by_contra hge
          have heq : nextReq σ y' = T := by omega
          rw [heq] at hle; linarith
        have hinj : Set.InjOn (nextReq σ) (T1 y : Set (Fin T)) :=
          fun a ha b hb heq ↦ nextReq_injOn_lt σ (hlt_T a ha) (hlt_T b hb) heq
        let m := Nat.floor (2 * rightLoss σ ω y)
        have hm_le : (m : ℝ) ≤ 2 * rightLoss σ ω y :=
          Nat.floor_le (mul_nonneg (by norm_num) (rightLoss_nonneg σ ω y))
        have hsub : (T1 y).image (nextReq σ) ⊆ Finset.Ioc (nextReq σ y) (nextReq σ y + m) := by
          intro v hv
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hv
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy').1).2.1
          have h2 := (Finset.mem_filter.mp hy').2
          have hdiff_le : nextReq σ y' - nextReq σ y ≤ m := by
            refine Nat.le_floor ?_
            have hcast : ((nextReq σ y' - nextReq σ y : ℕ) : ℝ) =
                (nextReq σ y' : ℝ) - (nextReq σ y : ℝ) := Nat.cast_sub (Nat.le_of_lt h1)
            linarith
          exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
        have hcard_nat : (T1 y).card ≤ m := by
          calc (T1 y).card = ((T1 y).image (nextReq σ)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Ioc (nextReq σ y) (nextReq σ y + m)).card := Finset.card_le_card hsub
            _ = nextReq σ y + m - nextReq σ y := Nat.card_Ioc _ _
            _ = m := by omega
        exact (Nat.cast_le.mpr hcard_nat).trans hm_le
    -- Type 2 bound summed over `y ∈ S_far`: swap sums to fix `y' : Fin T`, `nextReq` is injective
    -- on `S_far`!
    have hT2_sum : ∑ y ∈ S_far, ((T2 y).card : ℝ) ≤ ∑ y' : Fin T, 2 * leftLoss σ ω y' := by
      have hswap : ∑ y ∈ S_far, (T2 y).card =
          ∑ y' : Fin T, (S_far.filter fun y ↦ y' ∈ T2 y).card := by
        simp_rw [Finset.card_eq_sum_ones]
        have h1 : ∀ y ∈ S_far, (∑ _y' ∈ T2 y, 1) = ∑ y' : Fin T, if y' ∈ T2 y then 1 else 0 := by
          intro y _; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [← Finset.sum_filter]
      rw [← Nat.cast_sum, hswap, Nat.cast_sum]
      refine Finset.sum_le_sum fun y' _ ↦ ?_
      let F := S_far.filter fun y ↦ y' ∈ T2 y
      have hinj : Set.InjOn (nextReq σ) (F : Set (Fin T)) :=
        fun a ha b hb heq ↦ nextReq_injOn_lt σ
          (hS_lt_T a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (hS_lt_T b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1) heq
      let m := Nat.floor (2 * leftLoss σ ω y')
      have hm_le : (m : ℝ) ≤ 2 * leftLoss σ ω y' :=
        Nat.floor_le (mul_nonneg (by norm_num) (leftLoss_nonneg σ ω y'))
      have hsub : F.image (nextReq σ) ⊆ Finset.Ico (nextReq σ y' - m) (nextReq σ y') := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hy'_T2 := (Finset.mem_filter.mp hy).2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy'_T2).1).2.1
        have h2 := (Finset.mem_filter.mp hy'_T2).2
        have hdiff_le : nextReq σ y' - nextReq σ y ≤ m := by
          refine Nat.le_floor ?_
          have hcast : ((nextReq σ y' - nextReq σ y : ℕ) : ℝ) =
              (nextReq σ y' : ℝ) - (nextReq σ y : ℝ) := Nat.cast_sub (Nat.le_of_lt h1)
          linarith
        exact Finset.mem_Ico.mpr ⟨by omega, h1⟩
      have hcard_nat : F.card ≤ m := by
        calc F.card = (F.image (nextReq σ)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico (nextReq σ y' - m) (nextReq σ y')).card := Finset.card_le_card hsub
          _ = nextReq σ y' - (nextReq σ y' - m) := Nat.card_Ico _ _
          _ ≤ m := by omega
      exact (Nat.cast_le.mpr hcard_nat).trans hm_le
    calc ∑ y ∈ S_far, ((McacheSet y).card : ℝ)
        ≤ ∑ y ∈ S_far, (((T1 y).card : ℝ) + ((T2 y).card : ℝ)) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          exact_mod_cast hcover y hy
      _ = (∑ y ∈ S_far, ((T1 y).card : ℝ)) + ∑ y ∈ S_far, ((T2 y).card : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ (∑ y ∈ S_far, 2 * rightLoss σ ω y) + ∑ y' : Fin T, 2 * leftLoss σ ω y' :=
          add_le_add (Finset.sum_le_sum hT1_le) hT2_sum
      _ ≤ (∑ y : Fin T, 2 * rightLoss σ ω y) + ∑ y' : Fin T, 2 * leftLoss σ ω y' := by
          refine add_le_add ?_ le_rfl
          exact Finset.sum_le_univ_sum_of_nonneg fun y ↦
            mul_nonneg (by norm_num) (rightLoss_nonneg σ ω y)
      _ = 2 * totalLoss σ ω := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, sum_rightLoss_add_sum_leftLoss]
  -- Step 4: Combine `k * |S| ≤ η + 2η + k²`, `|E| ≤ |S| + 2n`, and `n + k ≤ OPT`!
  have hkS : (k : ℝ) * (S.card : ℝ) ≤ 3 * totalLoss σ ω + (k : ℝ) * (k : ℝ) := by
    have h1 : (k : ℝ) * (S.card : ℝ) ≤
        (∑ y ∈ S, ((nextReq σ y - evTime y : ℕ) : ℝ)) + ∑ y ∈ S, ((McacheSet y).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc (k : ℝ) * (S.card : ℝ) = ∑ _y ∈ S, (k : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ S, (((nextReq σ y - evTime y : ℕ) : ℝ) + ((McacheSet y).card : ℝ)) :=
            Finset.sum_le_sum fun y hy ↦ by exact_mod_cast hL_add_M y hy
    linarith
  have hE_R : (H.edges.card : ℝ) ≤ (S.card : ℝ) + 2 * (H.usedColors.card : ℝ) := by
    exact_mod_cast hS_card
  have hn_R : (H.usedColors.card : ℝ) + (k : ℝ) ≤ (opt hk σ : ℝ) := by exact_mod_cast hn_le
  have hkE : (k : ℝ) * (H.edges.card : ℝ) ≤ 2 * (k : ℝ) * (opt hk σ : ℝ) + 3 * totalLoss σ ω := by
    nlinarith [hkR]
  have hE_div : (H.edges.card : ℝ) ≤ 2 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ) := by
    have hdiv : (k : ℝ) * (H.edges.card : ℝ) ≤
        (k : ℝ) * (2 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ)) := by
      have hr : (k : ℝ) * (2 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ)) =
          2 * (k : ℝ) * (opt hk σ : ℝ) + 3 * totalLoss σ ω := by
        field_simp [hkR.ne']
      linarith
    exact le_of_mul_le_mul_left hdiv hkR
  have hobj_R : (tr.obj : ℝ) ≤ (opt hk σ : ℝ) + (H.edges.card : ℝ) := by
    rw [opt_eq]; exact_mod_cast hobj_le
  linarith

/-- Combined `BlindOracle` bound (`main.tex:204–206`):
`OBJ_B ≤ min(OPT + η, 3 · OPT + 3 · η / k)`. -/
theorem blindOracle_min_bound {ω : Fin T → ℝ} (hk : 0 < k) {tr : CacheTrace k σ}
    (hB : IsBlindOracle ω tr) :
    (tr.obj : ℝ) ≤ min ((opt hk σ : ℝ) + totalLoss σ ω)
      (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ)) :=
  le_min (cor_1 hk hB) (cor_2 hk hB)

end Cor2

/-! ### Section 3: Online `BlindOracle` strategy and combined bounds with LRU / Marking -/

section CombinedBlindOracle

variable {α : Type} [DecidableEq α]

/-- Controller memory for an online `DetStrategy` realization of `BlindOracle` with step-indexed
predictions `ω : ℕ → ℝ`. -/
structure BlindOracleMem (α : Type) where
  /-- Current cache contents. -/
  cache : Finset α
  /-- Latest arrival index `t` recorded for each page currently in `cache`. -/
  lastSeen : α → ℕ
  /-- Current request step counter. -/
  step : ℕ

/-- Online deterministic `BlindOracle` paging strategy receiving prediction `ω t` at step `t`. -/
noncomputable def blindOracleStrategy (k : ℕ) (hk : 0 < k) (ω : ℕ → ℝ) :
    DetStrategy (problem α k) where
  Mem := BlindOracleMem α
  ValidMem m := m.cache.card ≤ k
  project m := m.cache
  init s₀ := ⟨s₀, fun _ ↦ 0, 0⟩
  step m p :=
    let ls' := Function.update m.lastSeen p m.step
    if p ∈ m.cache then ⟨m.cache, ls', m.step + 1⟩
    else if hlt : m.cache.card < k then ⟨insert p m.cache, ls', m.step + 1⟩
    else
      let hne : m.cache.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk (Nat.le_of_not_lt hlt))
      let ev := Classical.choose (m.cache.exists_max_image (fun q ↦ ω (m.lastSeen q)) hne)
      ⟨insert p (m.cache.erase ev), ls', m.step + 1⟩
  valid_init {s₀} hs₀ := ⟨hs₀, rfl⟩
  valid_step {m} p hm := by
    dsimp only
    split_ifs with hp hlt
    · exact ⟨hm, validStep_hit hm hp⟩
    · have hst := validStep_insert hlt hp
      exact ⟨hst.2.1, hst⟩
    · have hne : m.cache.Nonempty := Finset.card_pos.mp (by omega)
      set ev := Classical.choose (m.cache.exists_max_image (fun q ↦ ω (m.lastSeen q)) hne)
      have hev : ev ∈ m.cache := (Classical.choose_spec (m.cache.exists_max_image _ hne)).1
      have hst := validStep_replace hm hp hev
      exact ⟨hst.2.1, hst⟩

/-- Running `blindOracleStrategy k hk ωExt` on `List.ofFn σ` from `∅` produces a valid
`IsBlindOracle ω` trace with the exact same miss count. -/
theorem blindOracleStrategy_cost_le {k T : ℕ} (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    let ωExt : ℕ → ℝ := fun t ↦ if h : t < T then ω ⟨t, h⟩ else 0
    (((blindOracleStrategy (α := α) k hk ωExt).cost ∅ (List.ofFn σ) : ℕ) : ℝ) ≤
      min ((opt hk σ : ℝ) + totalLoss σ ω)
        (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ)) := by
  classical
  intro ωExt
  let S := blindOracleStrategy (α := α) k hk ωExt
  -- Build the matching `CacheTrace k σ` by simulating `S` step by step
  let runMem (m : Fin (T + 1)) : S.Mem :=
    Fin.induction (S.init ∅) (fun t mem ↦ S.step mem (σ t)) m
  have hrun_step : ∀ m : Fin (T + 1), (runMem m).step = m.val := by
    intro m; induction m using Fin.induction with
    | zero => rfl
    | succ t ih =>
      change (S.step (runMem t.castSucc) (σ t)).step = t.val + 1
      dsimp only [S, blindOracleStrategy]; split_ifs <;> simp [ih]
  let idxOf (m : Fin (T + 1)) : Finset (Fin T) :=
    Finset.univ.filter fun i : Fin T ↦ i.val < m.val ∧ σ i ∈ (runMem m).cache ∧
      (runMem m).lastSeen (σ i) = i.val
  have hmem_inv : ∀ m : Fin (T + 1),
      (runMem m).cache.card ≤ k ∧
      (∀ q ∈ (runMem m).cache, (runMem m).lastSeen q < m.val ∧
        ∃ h : (runMem m).lastSeen q < T, σ ⟨(runMem m).lastSeen q, h⟩ = q) ∧
      (idxOf m).image σ = (runMem m).cache := by
    intro m
    induction m using Fin.induction with
    | zero =>
      refine ⟨Nat.zero_le k, fun q hq ↦ absurd hq (Finset.notMem_empty q), ?_⟩
      ext q; simp [idxOf, runMem, S, blindOracleStrategy]
    | succ t ih =>
      obtain ⟨hcard, hls, himg⟩ := ih
      have hst : (runMem t.castSucc).step = t.val := hrun_step t.castSucc
      have hvalid := (S.valid_step (σ t) hcard).1
      have hsub_cache : (runMem t.succ).cache ⊆ insert (σ t) (runMem t.castSucc).cache := by
        change (S.step (runMem t.castSucc) (σ t)).cache ⊆ _
        dsimp only [S, blindOracleStrategy]
        split_ifs with hp hlt
        · exact Finset.subset_insert _ _
        · exact Finset.Subset.rfl
        · exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
      have hls_succ : (runMem t.succ).lastSeen =
          Function.update (runMem t.castSucc).lastSeen (σ t) t.val := by
        change (S.step (runMem t.castSucc) (σ t)).lastSeen = _
        dsimp only [S, blindOracleStrategy]; split_ifs <;> simp [hst]
      have hls' : ∀ q ∈ (runMem t.succ).cache, (runMem t.succ).lastSeen q < t.succ.val ∧
          ∃ h : (runMem t.succ).lastSeen q < T, σ ⟨(runMem t.succ).lastSeen q, h⟩ = q := by
        intro q hq
        rw [hls_succ]
        by_cases hqp : q = σ t
        · subst hqp; simp only [Function.update_self]; exact ⟨Nat.lt_succ_self _, t.isLt, by simp⟩
        · simp only [Function.update_of_ne hqp]
          have hq_prev := (Finset.mem_insert.mp (hsub_cache hq)).resolve_left hqp
          obtain ⟨h1, h2⟩ := hls q hq_prev
          exact ⟨lt_trans h1 (by simp), h2⟩
      refine ⟨hvalid, hls', ?_⟩
      ext q
      simp only [Finset.mem_image, idxOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨_, hq, _⟩, rfl⟩; exact hq
      · intro hq
        obtain ⟨h1, h2, h3⟩ := hls' q hq
        exact ⟨⟨(runMem t.succ).lastSeen q, h2⟩, ⟨h1, h3.symm ▸ hq, by rw [h3]⟩, h3⟩
  -- Build a `CacheTrace k σ` with `idxSet := idxOf` and `evicted := evOf`
  let evOf (t : Fin T) : Option (Fin T) :=
    if h1 : σ t ∈ (runMem t.castSucc).cache then none
    else if h2 : (runMem t.castSucc).cache.card < k then none
    else
      let hne : (runMem t.castSucc).cache.Nonempty := Finset.card_pos.mp (by omega)
      let ev := Classical.choose ((runMem t.castSucc).cache.exists_max_image
        (fun q ↦ ωExt ((runMem t.castSucc).lastSeen q)) hne)
      let hev : ev ∈ (runMem t.castSucc).cache :=
        (Classical.choose_spec ((runMem t.castSucc).cache.exists_max_image _ hne)).1
      some ⟨(runMem t.castSucc).lastSeen ev, ((hmem_inv t.castSucc).2.1 ev hev).2.1⟩
  have htr_inj : ∀ m : Fin (T + 1), Set.InjOn σ (idxOf m : Set (Fin T)) := by
    intro m i hi j hj hσij
    have h1 := (Finset.mem_filter.mp hi).2.2.2
    have h2 := (Finset.mem_filter.mp hj).2.2.2
    rw [hσij] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hcard_idx : ∀ m : Fin (T + 1), (idxOf m).card = (runMem m).cache.card := by
    intro m
    rw [← (hmem_inv m).2.2, Finset.card_image_of_injOn (htr_inj m)]
  let tr : CacheTrace k σ :=
    { idxSet := idxOf
      evicted := evOf
      idxSet_zero := by ext i; simp [idxOf]
      step_hit := fun t j hj hσj ↦ by
        have hmem_c : σ t ∈ (runMem t.castSucc).cache :=
          hσj ▸ (Finset.mem_filter.mp hj).2.2.1
        have hev_none : evOf t = none := by simp [evOf, hmem_c]
        have hcache_eq : (runMem t.succ).cache = (runMem t.castSucc).cache := by
          change (S.step (runMem t.castSucc) (σ t)).cache = _
          simp [S, blindOracleStrategy, hmem_c]
        have hls_eq : (runMem t.succ).lastSeen =
            Function.update (runMem t.castSucc).lastSeen (σ t) t.val := by
          change (S.step (runMem t.castSucc) (σ t)).lastSeen = _
          simp [S, blindOracleStrategy, hmem_c, hrun_step t.castSucc]
        refine ⟨hev_none, ?_⟩
        ext i
        simp only [idxOf, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, hcache_eq, hls_eq, Fin.val_succ, Fin.val_castSucc]
        by_cases hit : i = t
        · subst hit; simp [hmem_c]
        · by_cases hσi : σ i = σ t
          · have hij : i = j ↔ i.val = (runMem t.castSucc).lastSeen (σ t) := by
              have hj_ls := (Finset.mem_filter.mp hj).2.2.2
              rw [hσj] at hj_ls
              exact ⟨fun h ↦ h ▸ hj_ls.symm, fun h ↦ Fin.ext (h.trans hj_ls)⟩
            have hne_val : i.val ≠ t.val := fun h ↦ hit (Fin.ext h)
            simp only [hit, false_or, hσi, Function.update_self]
            constructor
            · rintro ⟨_, _, hEq⟩; exact absurd hEq.symm hne_val
            · rintro ⟨hne_j, _, _, hls_i⟩; exact absurd (hij.mpr hls_i.symm) hne_j
          · have hne_j : i ≠ j := fun h ↦ hσi (h ▸ hσj)
            have hne_val : i.val ≠ t.val := fun h ↦ hit (Fin.ext h)
            simp only [hit, false_or, Function.update_of_ne hσi]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨hne_j, by omega, h2, h3⟩
            · rintro ⟨_, h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      step_insert := fun t hhit hlt ↦ by
        have hnot_c : σ t ∉ (runMem t.castSucc).cache := by
          intro hm
          rw [← (hmem_inv t.castSucc).2.2] at hm
          obtain ⟨j, hj, hσj⟩ := Finset.mem_image.mp hm
          exact hhit j hj hσj
        have hlt_c : (runMem t.castSucc).cache.card < k := by rwa [← hcard_idx]
        have hev_none : evOf t = none := by simp [evOf, hnot_c, hlt_c]
        have hcache_eq : (runMem t.succ).cache = insert (σ t) (runMem t.castSucc).cache := by
          change (S.step (runMem t.castSucc) (σ t)).cache = _
          simp [S, blindOracleStrategy, hnot_c, hlt_c]
        have hls_eq : (runMem t.succ).lastSeen =
            Function.update (runMem t.castSucc).lastSeen (σ t) t.val := by
          change (S.step (runMem t.castSucc) (σ t)).lastSeen = _
          simp [S, blindOracleStrategy, hnot_c, hlt_c, hrun_step t.castSucc]
        refine ⟨hev_none, ?_⟩
        ext i
        simp only [idxOf, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          hcache_eq, hls_eq, Fin.val_succ, Fin.val_castSucc]
        by_cases hit : i = t
        · subst hit; simp
        · have hne_val : i.val ≠ t.val := fun h ↦ hit (Fin.ext h)
          by_cases hσi : σ i = σ t
          · simp only [hit, false_or, hσi, hnot_c, Function.update_self, false_and, and_false,
              iff_false, not_and]
            intro _ _ hEq; exact hne_val hEq.symm
          · simp only [hit, false_or, hσi, Function.update_of_ne hσi]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
            · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      step_evict := fun t hhit hge ↦ by
        have hnot_c : σ t ∉ (runMem t.castSucc).cache := by
          intro hm
          rw [← (hmem_inv t.castSucc).2.2] at hm
          obtain ⟨j, hj, hσj⟩ := Finset.mem_image.mp hm
          exact hhit j hj hσj
        have hnlt_c : ¬(runMem t.castSucc).cache.card < k := by rw [← hcard_idx]; omega
        have hne : (runMem t.castSucc).cache.Nonempty := Finset.card_pos.mp (by omega)
        set ev := Classical.choose ((runMem t.castSucc).cache.exists_max_image
          (fun q ↦ ωExt ((runMem t.castSucc).lastSeen q)) hne)
        have hev_c : ev ∈ (runMem t.castSucc).cache :=
          (Classical.choose_spec ((runMem t.castSucc).cache.exists_max_image _ hne)).1
        have hev_ls := (hmem_inv t.castSucc).2.1 ev hev_c
        let j : Fin T := ⟨(runMem t.castSucc).lastSeen ev, hev_ls.2.1⟩
        have hσj : σ j = ev := hev_ls.2.2
        have hj_mem : j ∈ idxOf t.castSucc :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev_ls.1, hσj ▸ hev_c, by rw [hσj]⟩
        have hev_eq : evOf t = some j := by simp [evOf, hnot_c, hnlt_c, ev, j]
        have hcache_eq : (runMem t.succ).cache =
            insert (σ t) ((runMem t.castSucc).cache.erase ev) := by
          change (S.step (runMem t.castSucc) (σ t)).cache = _
          simp [S, blindOracleStrategy, hnot_c, hnlt_c, ev]
        have hls_eq : (runMem t.succ).lastSeen =
            Function.update (runMem t.castSucc).lastSeen (σ t) t.val := by
          change (S.step (runMem t.castSucc) (σ t)).lastSeen = _
          simp [S, blindOracleStrategy, hnot_c, hnlt_c, hrun_step t.castSucc]
        refine ⟨j, hj_mem, hev_eq, ?_⟩
        ext i
        simp only [idxOf, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, hcache_eq, hls_eq, Fin.val_succ, Fin.val_castSucc]
        by_cases hit : i = t
        · subst hit; simp
        · have hne_val : i.val ≠ t.val := fun h ↦ hit (Fin.ext h)
          by_cases hσi : σ i = σ t
          · simp only [hit, false_or, hσi, hnot_c, Function.update_self, false_and, and_false,
              iff_false, not_and]
            intro _ _ hEq; exact hne_val hEq.symm
          · simp only [hit, false_or, hσi, Function.update_of_ne hσi]
            constructor
            · rintro ⟨h1, ⟨hne_ev, hi_c⟩, hls_i⟩
              exact ⟨fun heq ↦ hne_ev (heq ▸ hσj), by omega, hi_c, hls_i⟩
            · rintro ⟨hne_j, h1, hi_c, hls_i⟩
              refine ⟨by omega, ⟨fun hσev ↦ hne_j ?_, hi_c⟩, hls_i⟩
              exact htr_inj t.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hi_c, hls_i⟩)
                hj_mem (hσev.trans hσj.symm) }
  have hB : IsBlindOracle ω tr := by
    intro t j hev i hi
    have hnot_c : σ t ∉ (runMem t.castSucc).cache := by
      intro h; simp [tr, evOf, h] at hev
    have hnlt_c : ¬(runMem t.castSucc).cache.card < k := by
      intro h; simp [tr, evOf, hnot_c, h] at hev
    have hne : (runMem t.castSucc).cache.Nonempty := Finset.card_pos.mp (by omega)
    set ev := Classical.choose ((runMem t.castSucc).cache.exists_max_image
      (fun q ↦ ωExt ((runMem t.castSucc).lastSeen q)) hne)
    have hmax := (Classical.choose_spec ((runMem t.castSucc).cache.exists_max_image
      (fun q ↦ ωExt ((runMem t.castSucc).lastSeen q)) hne)).2
    have hev_c : ev ∈ (runMem t.castSucc).cache :=
      (Classical.choose_spec ((runMem t.castSucc).cache.exists_max_image
        (fun q ↦ ωExt ((runMem t.castSucc).lastSeen q)) hne)).1
    have hj_eq : j.val = (runMem t.castSucc).lastSeen ev := by
      have h1 : some ⟨(runMem t.castSucc).lastSeen ev, ((hmem_inv t.castSucc).2.1 ev hev_c).2.1⟩ =
          some j := by
        simpa [tr, evOf, hnot_c, hnlt_c, ev] using hev
      exact (congrArg Fin.val (Option.some.inj h1)).symm
    have hi_spec := Finset.mem_filter.mp hi
    have hle := hmax (σ i) hi_spec.2.2.1
    rw [hi_spec.2.2.2, ← hj_eq] at hle
    simpa [ωExt, i.isLt, j.isLt] using hle
  -- Show `S.cost ∅ (List.ofFn σ) = tr.obj`
  have hcost_eq : S.cost ∅ (List.ofFn σ) = tr.obj := by
    have hgen : ∀ (r m : ℕ) (hm : m ≤ T), T - m = r →
        S.costFrom (runMem ⟨m, Nat.lt_succ_of_le hm⟩)
          (List.ofFn fun i : Fin (T - m) ↦ σ ⟨m + i.val, by omega⟩) =
        (Finset.univ.filter fun t : Fin T ↦ m ≤ t.val ∧ tr.isMiss t).card := by
      intro r
      induction r with
      | zero =>
        intro m hm hrem
        have hTeq : m = T := by omega
        subst hTeq
        simp only [Nat.sub_self, List.ofFn_zero, DetStrategy.costFrom, DetStrategy.statesFrom,
          Problem.scheduleCost]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; have := t.isLt; omega
      | succ r ih =>
        intro m hm hrem
        have hm_lt : m < T := by omega
        let t : Fin T := ⟨m, hm_lt⟩
        have hlist : (List.ofFn fun i : Fin (T - m) ↦ σ ⟨m + i.val, by omega⟩) =
            σ t :: List.ofFn fun i : Fin (T - (m + 1)) ↦ σ ⟨(m + 1) + i.val, by omega⟩ := by
          refine List.ext_getElem ?_ ?_
          · simp; omega
          · intro n h1 h2
            cases n with
            | zero => simp [t]
            | succ n =>
              simp only [List.getElem_ofFn, List.getElem_cons_succ]
              congr 1; ext; dsimp; omega
        rw [hlist]
        have hstep_cost : S.costFrom (runMem t.castSucc)
            (σ t :: List.ofFn fun i : Fin (T - (m + 1)) ↦ σ ⟨(m + 1) + i.val, by omega⟩) =
            stepCost (runMem t.castSucc).cache (σ t) (runMem t.succ).cache +
              S.costFrom (runMem t.succ)
                (List.ofFn fun i : Fin (T - (m + 1)) ↦ σ ⟨(m + 1) + i.val, by omega⟩) := rfl
        have hcast_eq : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (T + 1)) = t.castSucc := rfl
        have hsucc_eq : t.succ = (⟨m + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (T + 1)) := rfl
        rw [hcast_eq, hstep_cost]
        have htail := ih (m + 1) (by omega) (by omega)
        rw [← hsucc_eq] at htail
        rw [htail]
        have hsc : stepCost (runMem t.castSucc).cache (σ t) (runMem t.succ).cache =
            if tr.isMiss t then 1 else 0 := by
          unfold stepCost
          have hmem_iff : σ t ∈ (runMem t.castSucc).cache ↔ ¬tr.isMiss t := by
            rw [← (hmem_inv t.castSucc).2.2, tr.isMiss_iff]
            simp [tr]
          by_cases h : tr.isMiss t
          · simp [h, hmem_iff]
          · simp [h, hmem_iff]
        rw [hsc]
        have hsplit : (Finset.univ.filter fun s : Fin T ↦ m ≤ s.val ∧ tr.isMiss s) =
            (if tr.isMiss t then {t} else ∅) ∪
              (Finset.univ.filter fun s : Fin T ↦ m + 1 ≤ s.val ∧ tr.isMiss s) := by
          ext s
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hst : s = t
          · rw [hst]; by_cases hm' : tr.isMiss t <;> simp [hm', t]
          · have hne : s.val ≠ m := fun h ↦ hst (Fin.ext h)
            by_cases hm' : tr.isMiss t <;> simp [hm', hst] <;> omega
        rw [hsplit, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro s hs₁ hs₂
          have hge := (Finset.mem_filter.mp hs₂).2.1
          split_ifs at hs₁ with hm'
          · simp only [Finset.mem_singleton] at hs₁; subst hs₁; simp [t] at hge
          · exact absurd hs₁ (Finset.notMem_empty s)
    have h0 := hgen T 0 (Nat.zero_le T) (Nat.sub_zero T)
    have hlist0 : (List.ofFn fun i : Fin (T - 0) ↦ σ ⟨0 + i.val, by omega⟩) = List.ofFn σ := by
      refine List.ext_getElem (by simp) fun n h1 h2 ↦ by simp
    rw [hlist0] at h0
    have hrun0 : runMem ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ = S.init ∅ := rfl
    have hcost0 : S.cost ∅ (List.ofFn σ) =
        S.costFrom (runMem ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩) (List.ofFn σ) := by
      rw [DetStrategy.cost, DetStrategy.costFrom, DetStrategy.states, hrun0,
        (S.valid_init (validCache_empty k)).2]
    rw [hcost0, h0, CacheTrace.obj_eq_card_filter]
    simp
  rw [hcost_eq]
  exact blindOracle_min_bound hk hB

/-- **Section 3 Deterministic Combined Bound (`main.tex:209`)**:
Combining `blindOracleStrategy` with `Cslib.DataStructure.Paging.lruStrategy` via Theorem 2.1
(`theorem_combining_deterministic`) yields a deterministic paging strategy `S` satisfying
`OBJ_S ≤ 2 · min(k · OPT, OPT + η, 3 · OPT + 3 η / k)`. -/
theorem blindOracle_combined_lru {k T : ℕ} (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    ∃ S : DetStrategy (problem α k),
      (S.cost ∅ (List.ofFn σ) : ℝ) ≤
        2 * min ((k : ℝ) * (opt hk σ : ℝ))
          (min ((opt hk σ : ℝ) + totalLoss σ ω)
            (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ))) := by
  let ωExt : ℕ → ℝ := fun t ↦ if h : t < T then ω ⟨t, h⟩ else 0
  obtain ⟨S, hS⟩ := theorem_combining_deterministic
    (lruStrategy (α := α) k hk) (blindOracleStrategy (α := α) k hk ωExt)
  refine ⟨S, ?_⟩
  have hcomb : (S.cost ∅ (List.ofFn σ) : ℝ) ≤
      2 * min ((lruStrategy (α := α) k hk).cost ∅ (List.ofFn σ) : ℝ)
        ((blindOracleStrategy (α := α) k hk ωExt).cost ∅ (List.ofFn σ) : ℝ) := by
    have h := hS ∅ (validCache_empty k) (List.ofFn σ)
    rcases le_total ((lruStrategy (α := α) k hk).cost ∅ (List.ofFn σ))
        ((blindOracleStrategy (α := α) k hk ωExt).cost ∅ (List.ofFn σ)) with hle | hle
    · have hleR : ((lruStrategy (α := α) k hk).cost ∅ (List.ofFn σ) : ℝ) ≤ _ :=
        Nat.cast_le.mpr hle
      rw [min_eq_left hle] at h; rw [min_eq_left hleR]; exact_mod_cast h
    · have hleR : ((blindOracleStrategy (α := α) k hk ωExt).cost ∅ (List.ofFn σ) : ℝ) ≤ _ :=
        Nat.cast_le.mpr hle
      rw [min_eq_right hle] at h; rw [min_eq_right hleR]; exact_mod_cast h
  have hlru : ((lruStrategy (α := α) k hk).cost ∅ (List.ofFn σ) : ℝ) ≤
      (k : ℝ) * (opt hk σ : ℝ) := by
    have hv := (beladyTrace hk σ).validSchedule_pages
    have hcomp := lruStrategy_isCompetitive (α := α) k hk ∅ (validCache_empty k) (List.ofFn σ) _ hv
    rw [(beladyTrace hk σ).scheduleCost_pages, ← opt_eq, Nat.add_zero] at hcomp
    exact_mod_cast hcomp
  have hbo := blindOracleStrategy_cost_le hk σ ω
  refine hcomb.trans ?_
  gcongr

/-- **Section 3 Randomized Combined Bound (`main.tex:213`, using FKLMSY `2 H_k`-competitive
`markingStrategy`)**:
Combining `blindOracleStrategy` with `Cslib.DataStructure.Paging.markingStrategy` via Theorem 2.2
(`theorem_combining_stohastic`) yields for every `γ ∈ (0, 1/4)` a behavioral randomized strategy
`B` with expected cost at most
`(1 + γ) · min(2 H_k · OPT, OPT + η, 3 · OPT + 3 η / k) + 4 γ⁻¹ k`. -/
theorem blindOracle_combined_marking {k T : ℕ} (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ < 1 / 4) :
    ∃ B : BehavioralStrategy (problem α k),
      B.expectedCost ∅ (List.ofFn σ) ≤
        ENNReal.ofReal ((1 + γ) *
          min (2 * (harmonic k : ℝ) * (opt hk σ : ℝ))
            (min ((opt hk σ : ℝ) + totalLoss σ ω)
              (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ)))) +
          ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ)) := by
  let ωExt : ℕ → ℝ := fun t ↦ if h : t < T then ω ⟨t, h⟩ else 0
  obtain ⟨B, hB⟩ := theorem_combining_stohastic
    (markingStrategy (α := α) k hk)
    (BehavioralStrategy.ofDetStrategy (blindOracleStrategy (α := α) k hk ωExt)) hγ0 hγ4
  refine ⟨B, ?_⟩
  have hcomb := hB ∅ (validCache_empty k) (List.ofFn σ)
  have hmark : (markingStrategy (α := α) k hk).expectedCost ∅ (List.ofFn σ) ≤
      ENNReal.ofReal (2 * (harmonic k : ℝ) * (opt hk σ : ℝ)) := by
    have hv := (beladyTrace hk σ).validSchedule_pages
    have hle := markingStrategy_expectedCost_le hk (validCache_empty k) hv
    rw [(beladyTrace hk σ).scheduleCost_pages, ← opt_eq] at hle
    have hhk : (0 : ℝ) ≤ (harmonic k : ℝ) := by
      have : (0 : ℚ) ≤ harmonic k := by
        unfold harmonic
        exact Finset.sum_nonneg fun i _ ↦ by positivity
      exact_mod_cast this
    refine hle.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hbo : (BehavioralStrategy.ofDetStrategy
      (blindOracleStrategy (α := α) k hk ωExt)).expectedCost ∅ (List.ofFn σ) ≤
      ENNReal.ofReal (min ((opt hk σ : ℝ) + totalLoss σ ω)
        (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ))) := by
    rw [BehavioralStrategy.expectedCost_ofDetStrategy _ (validCache_empty k),
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (blindOracleStrategy_cost_le hk σ ω)
  have hmin : min ((markingStrategy (α := α) k hk).expectedCost ∅ (List.ofFn σ))
      ((BehavioralStrategy.ofDetStrategy
        (blindOracleStrategy (α := α) k hk ωExt)).expectedCost ∅ (List.ofFn σ)) ≤
      ENNReal.ofReal (min (2 * (harmonic k : ℝ) * (opt hk σ : ℝ))
        (min ((opt hk σ : ℝ) + totalLoss σ ω)
          (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ)))) := by
    refine le_trans (min_le_min hmark hbo) ?_
    rcases le_total (2 * (harmonic k : ℝ) * (opt hk σ : ℝ))
        (min ((opt hk σ : ℝ) + totalLoss σ ω)
          (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω / (k : ℝ))) with h | h
    · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]
  refine hcomb.trans ?_
  calc ENNReal.ofReal (1 + γ) * min _ _ + ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ))
      ≤ ENNReal.ofReal (1 + γ) * ENNReal.ofReal _ + ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ)) := by
        gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by linarith)]

end CombinedBlindOracle

end Papers.arxiv_2410_01760

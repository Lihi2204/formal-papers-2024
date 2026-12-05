module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.BinPackingBase

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: `A`-Bin Structure (`arXiv:2411.04391`, §3)

This module builds the universal structural theorems for a minimal counterexample
`MinBinPackingCE` with `2/11 < v x ≤ 1/4`.

## Main definitions

* `Papers.arxiv_2411_04391.MinBinPackingCE.aItems`, `kA`, `aItem`, `optIdxOfA`, `Yi`, `Zi`,
  `Yset`, `Zset`, `nonAFfdIdx`, `nonAOptIdx`: decomposition into `A`-bins (`v a > 1/2`) and
  non-`A` bins.
* `Papers.arxiv_2411_04391.MinBinPackingCE.Kset`, `KbigSet`, `N1set`, `K3set`: four-way
  partition of `A`-bin indices.

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.aBin_card_ge_dominance` and
  `aBin_card_gt_dominance`: greedy matching dominance `|Z ∩ [t, ∞)| ≤ |Y ∩ [t, ∞)|` for every
  threshold `1/4 < t` (and strict `1/4 ≤ t`).
* `Papers.arxiv_2411_04391.MinBinPackingCE.k_blocking_theorem`: when `Kset` is nonempty, the
  last `K`-bin item `y*` satisfies `v u ≤ v y*` for all non-`A` FFD items `≤ 1/3`, `v b > 2 v x`
  for all non-`A` FFD items `> 1/3`, and bounds `|Kset|` via non-`K` `A`-bins and `[v y*, 1/3]`
  items in non-`A` OPT bins.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

/-! ### Universal `A`-bin structure and accounting identities -/

/-- Set of `A`-items (`v c > 1/2`). -/
noncomputable def aItems (ce : MinBinPackingCE) : Finset (Fin ce.m) :=
  Finset.univ.filter fun c ↦ (1 / 2 : ℝ) < ce.v c

/-- Number of `A`-items (`k_A`). -/
noncomputable def kA (ce : MinBinPackingCE) : ℕ := ce.aItems.card

theorem mem_aItems (ce : MinBinPackingCE) {c : Fin ce.m} :
    c ∈ ce.aItems ↔ (1 / 2 : ℝ) < ce.v c := by
  simp [aItems]

theorem x_notMem_aItems (ce : MinBinPackingCE) : ce.x ∉ ce.aItems := by
  rw [mem_aItems]; linarith [ce.vx_le_half]

/-- Any bin of cost `≤ 1` contains at most one `A`-item. -/
theorem card_inter_aItems_le_one (ce : MinBinPackingCE) {S : Finset (Fin ce.m)}
    (hS : bundleCost ce.v S ≤ 1) : (S ∩ ce.aItems).card ≤ 1 := by
  by_contra h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ ce.aItems).card)
  have hsub : ({a, b} : Finset (Fin ce.m)) ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (Finset.mem_inter.mp ha).1
    · exact Finset.mem_singleton.mp hu ▸ (Finset.mem_inter.mp hb).1
  have hle := (bundleCost_mono ce.hv.nonneg hsub).trans hS
  rw [bundleCost_insert _ (by simp [hab]), bundleCost_singleton] at hle
  linarith [(ce.mem_aItems.mp (Finset.mem_inter.mp ha).2),
    (ce.mem_aItems.mp (Finset.mem_inter.mp hb).2)]

theorem kA_le_d (ce : MinBinPackingCE) : ce.kA ≤ ce.d := by
  classical
  have h1 := ce.sum_univ_eq_sum_O (fun c ↦ if c ∈ ce.aItems then (1 : ℕ) else 0)
  rw [Finset.sum_boole, Nat.cast_id] at h1
  have hle : ce.kA ≤ ∑ k : Fin ce.d, 1 := by
    calc ce.kA = (Finset.univ.filter fun c ↦ c ∈ ce.aItems).card := by simp [kA]
      _ = ∑ k : Fin ce.d, ∑ c ∈ ce.O.bundle k, (if c ∈ ce.aItems then (1 : ℕ) else 0) := h1
      _ ≤ ∑ _k : Fin ce.d, 1 := Finset.sum_le_sum fun k _ ↦ by
          rw [Finset.sum_boole, Nat.cast_id]
          have : (ce.O.bundle k).filter (· ∈ ce.aItems) = ce.O.bundle k ∩ ce.aItems := by
            ext c; simp
          rw [this]
          exact ce.card_inter_aItems_le_one (ce.hO_cost k)
  simpa using hle

theorem kA_lt_n (ce : MinBinPackingCE) : ce.kA < ce.n :=
  lt_of_le_of_lt ce.kA_le_d ce.d_lt_n

/-- The `A`-items occupy precisely the first `kA` FFD bins (`0 ≤ j < kA`), with `v a_0 ≥ v a_1 ≥ …`.
-/
theorem aItems_in_first_kA (ce : MinBinPackingCE) :
    (∀ j : Fin ce.n, j.val < ce.kA → (ce.B j ∩ ce.aItems).card = 1) ∧
    (∀ j : Fin ce.n, ce.kA ≤ j.val → ce.B j ∩ ce.aItems = ∅) := by
  classical
  have hdown : ∀ i j : Fin ce.n, i < j → (ce.B j ∩ ce.aItems).Nonempty →
      (ce.B i ∩ ce.aItems).Nonempty := by
    intro i j hij ⟨a, ha⟩
    obtain ⟨haB, haA⟩ := Finset.mem_inter.mp ha
    obtain ⟨b, hbB, hba⟩ := ce.first_item_antitone hij haB
    exact ⟨b, Finset.mem_inter.mpr
      ⟨hbB, ce.mem_aItems.mpr (lt_of_lt_of_le (ce.mem_aItems.mp haA) hba)⟩⟩
  let S := Finset.univ.filter fun j : Fin ce.n ↦ (ce.B j ∩ ce.aItems).Nonempty
  have hS_card : S.card = ce.kA := by
    have h1 := ce.sum_univ_eq_sum_B (fun c ↦ if c ∈ ce.aItems then (1 : ℕ) else 0)
    rw [Finset.sum_boole, Nat.cast_id] at h1
    simp only [ce.x_notMem_aItems, ↓reduceIte, zero_add] at h1
    have hkA : ce.kA = ∑ j : Fin ce.n, (ce.B j ∩ ce.aItems).card := by
      calc ce.kA = (Finset.univ.filter fun c ↦ c ∈ ce.aItems).card := by simp [kA]
        _ = ∑ j : Fin ce.n, ∑ c ∈ ce.B j, (if c ∈ ce.aItems then (1 : ℕ) else 0) := h1
        _ = ∑ j : Fin ce.n, (ce.B j ∩ ce.aItems).card := Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]
            exact congrArg Finset.card (by ext c; simp)
    rw [hkA, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle := ce.card_inter_aItems_le_one (ce.B_cost_le j)
    split_ifs with h
    · have hpos := Finset.card_pos.mpr h; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
  have hS_eq : S = Finset.univ.filter fun j : Fin ce.n ↦ j.val < ce.kA := by
    have hsub : (Finset.univ.filter fun j : Fin ce.n ↦ j.val < ce.kA) ⊆ S := by
      intro j hj
      have hjlt : j.val < ce.kA := (Finset.mem_filter.mp hj).2
      by_contra hjnot
      have hsub_lt : S ⊆ Finset.univ.filter fun i : Fin ce.n ↦ i.val < j.val := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hlt
        · exact hjnot (Fin.ext heq ▸ hi)
        · exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            hdown j i hlt (Finset.mem_filter.mp hi).2⟩)
      have hcard_le := Finset.card_le_card hsub_lt
      have hcard_j : (Finset.univ.filter fun i : Fin ce.n ↦ i.val < j.val).card = j.val := by
        have : (Finset.univ.filter fun i : Fin ce.n ↦ i.val < j.val) =
            (Finset.range j.val).attach.image fun x ↦
              ⟨x.1, (Finset.mem_range.mp x.2).trans j.isLt⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ha
        rw [this, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      omega
    have hcard_lt : (Finset.univ.filter fun j : Fin ce.n ↦ j.val < ce.kA).card = ce.kA := by
      have : (Finset.univ.filter fun j : Fin ce.n ↦ j.val < ce.kA) =
          (Finset.range ce.kA).attach.image fun x ↦
            ⟨x.1, (Finset.mem_range.mp x.2).trans ce.kA_lt_n⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      rw [this, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hmem : j ∈ S := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hpos := Finset.card_pos.mpr (Finset.mem_filter.mp hmem).2
    have hle := ce.card_inter_aItems_le_one (ce.B_cost_le j)
    omega
  · by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      Finset.nonempty_iff_ne_empty.mpr hne⟩
    rw [hS_eq] at hmem
    exact absurd (Finset.mem_filter.mp hmem).2 (not_lt_of_ge hj)

/-- The `i`-th `A`-item (`i : Fin ce.kA`), sitting in FFD bin `i`. -/
noncomputable def aItem (ce : MinBinPackingCE) (i : Fin ce.kA) : Fin ce.m :=
  (Finset.card_pos.mp (by
    rw [ce.aItems_in_first_kA.1 ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ i.isLt]; omega)).choose

theorem aItem_mem_B (ce : MinBinPackingCE) (i : Fin ce.kA) :
    ce.aItem i ∈ ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ :=
  (Finset.mem_inter.mp (Finset.card_pos.mp (by
    rw [ce.aItems_in_first_kA.1 ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ i.isLt]; omega)).choose_spec).1

theorem aItem_mem_aItems (ce : MinBinPackingCE) (i : Fin ce.kA) : ce.aItem i ∈ ce.aItems :=
  (Finset.mem_inter.mp (Finset.card_pos.mp (by
    rw [ce.aItems_in_first_kA.1 ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ i.isLt]; omega)).choose_spec).2

theorem half_lt_v_aItem (ce : MinBinPackingCE) (i : Fin ce.kA) : (1 / 2 : ℝ) < ce.v (ce.aItem i) :=
  ce.mem_aItems.mp (ce.aItem_mem_aItems i)

theorem aItem_unique_in_B (ce : MinBinPackingCE) (i : Fin ce.kA) {c : Fin ce.m}
    (hcB : c ∈ ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩) (hcA : c ∈ ce.aItems) :
    c = ce.aItem i := by
  have hcard := ce.aItems_in_first_kA.1 ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ i.isLt
  exact Finset.card_le_one.mp (le_of_eq hcard)
    c (Finset.mem_inter.mpr ⟨hcB, hcA⟩)
    (ce.aItem i) (Finset.mem_inter.mpr ⟨ce.aItem_mem_B i, ce.aItem_mem_aItems i⟩)

theorem aItem_antitone (ce : MinBinPackingCE) {i j : Fin ce.kA} (hij : i ≤ j) :
    ce.v (ce.aItem j) ≤ ce.v (ce.aItem i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · obtain ⟨b, hbB, hba⟩ := ce.first_item_antitone
      (show (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) <
        ⟨j.val, j.isLt.trans ce.kA_lt_n⟩ from hlt)
      (ce.aItem_mem_B j)
    have hbA : b ∈ ce.aItems := ce.mem_aItems.mpr (lt_of_lt_of_le (ce.half_lt_v_aItem j) hba)
    rwa [ce.aItem_unique_in_B i hbB hbA] at hba

/-- The unique OPT bin index containing `ce.aItem i`. -/
noncomputable def optIdxOfA (ce : MinBinPackingCE) (i : Fin ce.kA) : Fin ce.d :=
  (ce.hO_comp (ce.aItem i)).choose

theorem aItem_mem_optOfA (ce : MinBinPackingCE) (i : Fin ce.kA) :
    ce.aItem i ∈ ce.O.bundle (ce.optIdxOfA i) :=
  (ce.hO_comp (ce.aItem i)).choose_spec

theorem optIdxOfA_injective (ce : MinBinPackingCE) : Function.Injective ce.optIdxOfA := by
  intro i j hEq
  have h1 := ce.aItem_mem_optOfA i
  have h2 := hEq ▸ ce.aItem_mem_optOfA j
  have hcard := ce.card_inter_aItems_le_one (ce.hO_cost (ce.optIdxOfA i))
  have ha_eq : ce.aItem i = ce.aItem j :=
    Finset.card_le_one.mp hcard
      (ce.aItem i) (Finset.mem_inter.mpr ⟨h1, ce.aItem_mem_aItems i⟩)
      (ce.aItem j) (Finset.mem_inter.mpr ⟨h2, ce.aItem_mem_aItems j⟩)
  by_contra hij
  exact Finset.disjoint_left.mp
    (ce.B_disjoint (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))))
    (ce.aItem_mem_B i) (ha_eq ▸ ce.aItem_mem_B j)

/-- Set of non-`A` items in FFD bin `i` (`Y_i`). -/
noncomputable def Yi (ce : MinBinPackingCE) (i : Fin ce.kA) : Finset (Fin ce.m) :=
  (ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩).erase (ce.aItem i)

/-- Set of non-`A` items in OPT bin `optIdxOfA i` (`Z_i`). -/
noncomputable def Zi (ce : MinBinPackingCE) (i : Fin ce.kA) : Finset (Fin ce.m) :=
  (ce.O.bundle (ce.optIdxOfA i)).erase (ce.aItem i)

/-- Union of all non-`A` items in FFD `A`-bins (`Y`). -/
noncomputable def Yset (ce : MinBinPackingCE) : Finset (Fin ce.m) :=
  Finset.univ.biUnion ce.Yi

/-- Union of all non-`A` items in OPT `A`-bins (`Z`). -/
noncomputable def Zset (ce : MinBinPackingCE) : Finset (Fin ce.m) :=
  Finset.univ.biUnion ce.Zi

/-- Non-`A` FFD bin indices (`kA ≤ j`). -/
noncomputable def nonAFfdIdx (ce : MinBinPackingCE) : Finset (Fin ce.n) :=
  Finset.univ.filter fun j ↦ ce.kA ≤ j.val

/-- Non-`A` OPT bin indices (`k ∉ range optIdxOfA`). -/
noncomputable def nonAOptIdx (ce : MinBinPackingCE) : Finset (Fin ce.d) :=
  Finset.univ.filter fun k ↦ ∀ i : Fin ce.kA, ce.optIdxOfA i ≠ k

theorem mem_Yi (ce : MinBinPackingCE) {i : Fin ce.kA} {u : Fin ce.m} :
    u ∈ ce.Yi i ↔ u ≠ ce.aItem i ∧ u ∈ ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ := by
  simp [Yi]

theorem mem_Zi (ce : MinBinPackingCE) {i : Fin ce.kA} {u : Fin ce.m} :
    u ∈ ce.Zi i ↔ u ≠ ce.aItem i ∧ u ∈ ce.O.bundle (ce.optIdxOfA i) := by
  simp [Zi]

theorem mem_Yset (ce : MinBinPackingCE) {u : Fin ce.m} :
    u ∈ ce.Yset ↔ ∃ i : Fin ce.kA, u ∈ ce.Yi i := by
  simp [Yset]

theorem mem_Zset (ce : MinBinPackingCE) {u : Fin ce.m} :
    u ∈ ce.Zset ↔ ∃ i : Fin ce.kA, u ∈ ce.Zi i := by
  simp [Zset]

theorem Yset_eq_biUnion (ce : MinBinPackingCE) :
    ce.Yset = Finset.univ.biUnion ce.Yi := by
  rfl

theorem Zset_eq_biUnion (ce : MinBinPackingCE) :
    ce.Zset = Finset.univ.biUnion ce.Zi := by
  rfl

theorem mem_nonAFfdIdx (ce : MinBinPackingCE) {j : Fin ce.n} :
    j ∈ ce.nonAFfdIdx ↔ ce.kA ≤ j.val := by
  simp [nonAFfdIdx]

theorem mem_nonAOptIdx (ce : MinBinPackingCE) {k : Fin ce.d} :
    k ∈ ce.nonAOptIdx ↔ ∀ i : Fin ce.kA, ce.optIdxOfA i ≠ k := by
  simp [nonAOptIdx]

theorem card_nonAFfdIdx (ce : MinBinPackingCE) : ce.nonAFfdIdx.card = ce.n - ce.kA := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ce.n))) (p := fun j ↦ j.val < ce.kA)
  have hlt : (Finset.univ.filter fun j : Fin ce.n ↦ j.val < ce.kA).card = ce.kA := by
    have : (Finset.univ.filter fun j : Fin ce.n ↦ j.val < ce.kA) =
        (Finset.range ce.kA).attach.image fun x ↦
          ⟨x.1, (Finset.mem_range.mp x.2).trans ce.kA_lt_n⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [this, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hge : (Finset.univ.filter fun j : Fin ce.n ↦ ¬ j.val < ce.kA) = ce.nonAFfdIdx := by
    ext j; simp [nonAFfdIdx]
  rw [hlt, hge] at h1
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem card_nonAOptIdx (ce : MinBinPackingCE) : ce.nonAOptIdx.card = ce.d - ce.kA := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ce.d))) (p := fun k ↦ ∃ i : Fin ce.kA, ce.optIdxOfA i = k)
  have hA : (Finset.univ.filter fun k : Fin ce.d ↦ ∃ i : Fin ce.kA, ce.optIdxOfA i = k).card =
      ce.kA := by
    have : (Finset.univ.filter fun k : Fin ce.d ↦ ∃ i : Fin ce.kA, ce.optIdxOfA i = k) =
        Finset.univ.image ce.optIdxOfA := by
      ext k; simp
    rw [this, Finset.card_image_of_injective _ ce.optIdxOfA_injective, Finset.card_univ,
      Fintype.card_fin]
  have hnotA : (Finset.univ.filter fun k : Fin ce.d ↦ ¬ ∃ i : Fin ce.kA, ce.optIdxOfA i = k) =
      ce.nonAOptIdx := by
    ext k; simp [nonAOptIdx]
  rw [hA, hnotA] at h1
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem mem_nonAFfd_le_half (ce : MinBinPackingCE) {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx)
    {c : Fin ce.m} (hc : c ∈ ce.B j) : ce.v c ≤ 1 / 2 := by
  by_contra hgt
  have hemp := ce.aItems_in_first_kA.2 j (Finset.mem_filter.mp hj).2
  exact Finset.notMem_empty c
    (hemp ▸ Finset.mem_inter.mpr ⟨hc, ce.mem_aItems.mpr (lt_of_not_ge hgt)⟩)

theorem mem_nonAOpt_le_half (ce : MinBinPackingCE) {k : Fin ce.d} (hk : k ∈ ce.nonAOptIdx)
    {c : Fin ce.m} (hc : c ∈ ce.O.bundle k) : ce.v c ≤ 1 / 2 := by
  by_contra hgt
  have hcA : c ∈ ce.aItems := ce.mem_aItems.mpr (lt_of_not_ge hgt)
  have hc_not_x : c ≠ ce.x := fun h ↦ ce.x_notMem_aItems (h ▸ hcA)
  obtain ⟨j, hj⟩ := ce.hcov c hc_not_x
  rw [← ce.B_eq j] at hj
  have hjlt : j.val < ce.kA := by
    by_contra hge
    have hemp := ce.aItems_in_first_kA.2 j (le_of_not_gt hge)
    exact Finset.notMem_empty c (hemp ▸ Finset.mem_inter.mpr ⟨hj, hcA⟩)
  let i : Fin ce.kA := ⟨j.val, hjlt⟩
  have hceq : c = ce.aItem i := ce.aItem_unique_in_B i hj hcA
  have hkeq : ce.optIdxOfA i = k := ce.O.eq_of_mem_bundle (ce.aItem_mem_optOfA i) (hceq ▸ hc)
  exact (Finset.mem_filter.mp hk).2 i hkeq

theorem Yi_disjoint (ce : MinBinPackingCE) {i j : Fin ce.kA} (hij : i ≠ j) :
    Disjoint (ce.Yi i) (ce.Yi j) :=
  (ce.B_disjoint (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))).mono
    (Finset.erase_subset _ _) (Finset.erase_subset _ _)

theorem Zi_disjoint (ce : MinBinPackingCE) {i j : Fin ce.kA} (hij : i ≠ j) :
    Disjoint (ce.Zi i) (ce.Zi j) :=
  (ce.O.pairwiseDisjoint (ce.optIdxOfA_injective.ne hij)).mono
    (Finset.erase_subset _ _) (Finset.erase_subset _ _)

theorem one_le_card_Yi (ce : MinBinPackingCE) (i : Fin ce.kA) : 1 ≤ (ce.Yi i).card := by
  have h2 := ce.two_le_card_B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩
  have h1 := Finset.card_erase_add_one (ce.aItem_mem_B i)
  change (ce.Yi i).card + 1 = _ at h1
  omega

theorem one_le_card_Zi (ce : MinBinPackingCE) (i : Fin ce.kA) : 1 ≤ (ce.Zi i).card := by
  have h2 := ce.two_le_card_O (ce.optIdxOfA i)
  have h1 := Finset.card_erase_add_one (ce.aItem_mem_optOfA i)
  change (ce.Zi i).card + 1 = _ at h1
  omega

/-- Because `2 / 11 < v x`, every `Y_i` and `Z_i` has cardinality `≤ 2`. -/
theorem card_le_two_of_aItem (ce : MinBinPackingCE) {S : Finset (Fin ce.m)} {a : Fin ce.m}
    (ha : a ∈ S) (hva : (1 / 2 : ℝ) < ce.v a) (hS : bundleCost ce.v S ≤ 1) :
    (S.erase a).card ≤ 2 := by
  by_contra h3
  have hge : (3 : ℝ) ≤ ((S.erase a).card : ℝ) := by exact_mod_cast (by omega : 3 ≤ _)
  have hlow : ((S.erase a).card : ℝ) * ce.v ce.x ≤ bundleCost ce.v (S.erase a) := by
    rw [bundleCost_eq_sum]
    calc ((S.erase a).card : ℝ) * ce.v ce.x
        = ∑ _c ∈ S.erase a, ce.v ce.x := by simp
      _ ≤ ∑ c ∈ S.erase a, ce.v c := Finset.sum_le_sum fun c _ ↦ ce.hx_min c
  have hsplit : bundleCost ce.v S = ce.v a + bundleCost ce.v (S.erase a) := by
    conv_lhs => rw [← Finset.insert_erase ha]
    rw [bundleCost_insert _ (Finset.notMem_erase a S)]
  nlinarith [ce.two_elevenths_lt_vx]

theorem card_Yi_le_two (ce : MinBinPackingCE) (i : Fin ce.kA) : (ce.Yi i).card ≤ 2 :=
  ce.card_le_two_of_aItem (ce.aItem_mem_B i) (ce.half_lt_v_aItem i) (ce.B_cost_le _)

theorem card_Zi_le_two (ce : MinBinPackingCE) (i : Fin ce.kA) : (ce.Zi i).card ≤ 2 :=
  ce.card_le_two_of_aItem (ce.aItem_mem_optOfA i) (ce.half_lt_v_aItem i) (ce.hO_cost _)

theorem mem_Yi_le_half (ce : MinBinPackingCE) (i : Fin ce.kA) {u : Fin ce.m} (hu : u ∈ ce.Yi i) :
    ce.v u ≤ 1 / 2 := by
  by_contra hgt
  have h1 := ce.aItem_unique_in_B i (Finset.mem_of_mem_erase hu)
    (ce.mem_aItems.mpr (lt_of_not_ge hgt))
  exact (Finset.mem_erase.mp hu).1 h1

theorem mem_Zi_le_half (ce : MinBinPackingCE) (i : Fin ce.kA) {u : Fin ce.m} (hu : u ∈ ce.Zi i) :
    ce.v u ≤ 1 / 2 := by
  by_contra hgt
  have hcard := ce.card_inter_aItems_le_one (ce.hO_cost (ce.optIdxOfA i))
  have hEq : u = ce.aItem i := Finset.card_le_one.mp hcard
    u (Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu, ce.mem_aItems.mpr (lt_of_not_ge hgt)⟩)
    (ce.aItem i) (Finset.mem_inter.mpr ⟨ce.aItem_mem_optOfA i, ce.aItem_mem_aItems i⟩)
  exact (Finset.mem_erase.mp hu).1 hEq

theorem mem_Zi_le_third_of_card_two (ce : MinBinPackingCE) (i : Fin ce.kA)
    (h2 : (ce.Zi i).card = 2) {u : Fin ce.m} (hu : u ∈ ce.Zi i) :
    ce.v u ≤ 1 / 3 := by
  have hrem_ne : ((ce.Zi i).erase u).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_erase_add_one hu; omega
  obtain ⟨w, hw⟩ := hrem_ne
  have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
  have hwZ : w ∈ ce.Zi i := Finset.mem_of_mem_erase hw
  have hsub : ({ce.aItem i, u, w} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA i) := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ce.aItem_mem_optOfA i
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Finset.mem_of_mem_erase hu
      · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hwZ
  have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i))
  have hau : ce.aItem i ≠ u := (Finset.mem_erase.mp hu).1.symm
  have haw : ce.aItem i ≠ w := (Finset.mem_erase.mp hwZ).1.symm
  rw [bundleCost_insert _ (by simp [hau, haw]),
    bundleCost_insert _ (by simp [Ne.symm hwu]), bundleCost_singleton] at hle
  linarith [ce.half_lt_v_aItem i, ce.hx_min w, ce.two_elevenths_lt_vx]

/-- Accounting identity on `I \ A`: any function summed over `Yset` + non-`A` FFD bins + `x` equals
the sum over `Zset` + non-`A` OPT bins. -/
theorem sum_nonA_ffd_eq_opt (ce : MinBinPackingCE) {α : Type*} [AddCommMonoid α]
    (f : Fin ce.m → α) :
    (∑ y ∈ ce.Yset, f y) + (∑ j ∈ ce.nonAFfdIdx, ∑ c ∈ ce.B j, f c) + f ce.x =
    (∑ z ∈ ce.Zset, f z) + (∑ k ∈ ce.nonAOptIdx, ∑ c ∈ ce.O.bundle k, f c) := by
  classical
  let g : Fin ce.m → α := fun c ↦ if c ∈ ce.aItems then 0 else f c
  have hL : ∑ c : Fin ce.m, g c =
      (∑ y ∈ ce.Yset, f y) + (∑ j ∈ ce.nonAFfdIdx, ∑ c ∈ ce.B j, f c) + f ce.x := by
    rw [ce.sum_univ_eq_sum_B g]
    have hgx : g ce.x = f ce.x := by simp [g, ce.x_notMem_aItems]
    rw [hgx, add_comm (f ce.x)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin ce.n ↦ j.val < ce.kA)]
    congr 1
    · rw [Yset, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Yi_disjoint hij)]
      refine Finset.sum_bij (fun (j : Fin ce.n) hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.val, i.isLt.trans ce.kA_lt_n⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        (fun j hj ↦ ?_)
      set i : Fin ce.kA := ⟨j.val, (Finset.mem_filter.mp hj).2⟩
      have hBeq : ce.B j = insert (ce.aItem i) (ce.Yi i) :=
        (Finset.insert_erase (ce.aItem_mem_B i)).symm
      have ha_not : ce.aItem i ∉ ce.Yi i := Finset.notMem_erase _ _
      rw [hBeq, Finset.sum_insert ha_not]
      have hga : g (ce.aItem i) = 0 := by simp [g, ce.aItem_mem_aItems i]
      rw [hga, zero_add]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_notA : u ∉ ce.aItems := by
        rw [mem_aItems]; linarith [ce.mem_Yi_le_half i hu]
      simp [g, hu_notA]
    · have hfilt : (Finset.univ.filter fun j : Fin ce.n ↦ ¬ j.val < ce.kA) = ce.nonAFfdIdx := by
        ext j; simp [nonAFfdIdx]
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun c hc ↦ ?_
      have hc_notA : c ∉ ce.aItems := by
        intro hcA
        have hemp := ce.aItems_in_first_kA.2 j (Finset.mem_filter.mp hj).2
        exact Finset.notMem_empty c (hemp ▸ Finset.mem_inter.mpr ⟨hc, hcA⟩)
      simp [g, hc_notA]
  have hR : ∑ c : Fin ce.m, g c =
      (∑ z ∈ ce.Zset, f z) + (∑ k ∈ ce.nonAOptIdx, ∑ c ∈ ce.O.bundle k, f c) := by
    rw [ce.sum_univ_eq_sum_O g]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin ce.d ↦ ∃ i : Fin ce.kA, ce.optIdxOfA i = k)]
    congr 1
    · rw [Zset, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij)]
      refine (Finset.sum_bij (fun (i : Fin ce.kA) _ ↦ ce.optIdxOfA i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
        (fun _ _ _ _ h ↦ ce.optIdxOfA_injective h)
        (fun k hk ↦ by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨i, Finset.mem_univ i, hi⟩)
        (fun i _ ↦ ?_)).symm
      have hOeq : ce.O.bundle (ce.optIdxOfA i) = insert (ce.aItem i) (ce.Zi i) :=
        (Finset.insert_erase (ce.aItem_mem_optOfA i)).symm
      have ha_not : ce.aItem i ∉ ce.Zi i := Finset.notMem_erase _ _
      rw [hOeq, Finset.sum_insert ha_not]
      have hga : g (ce.aItem i) = 0 := by simp [g, ce.aItem_mem_aItems i]
      rw [hga, zero_add]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_notA : u ∉ ce.aItems := by
        rw [mem_aItems]; linarith [ce.mem_Zi_le_half i hu]
      simp [g, hu_notA]
    · have hfilt : (Finset.univ.filter fun k : Fin ce.d ↦ ¬ ∃ i : Fin ce.kA, ce.optIdxOfA i = k) =
          ce.nonAOptIdx := by
        ext k; simp [nonAOptIdx]
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun c hc ↦ ?_
      have hc_notA : c ∉ ce.aItems := by
        rw [mem_aItems]; linarith [ce.mem_nonAOpt_le_half hk hc]
      simp [g, hc_notA]
  rw [← hL, hR]

/-- Size difference on `A`-bins: `∑_{z ∈ Z} v z - ∑_{y ∈ Y} v y ≤ kA * v x`. -/
theorem sum_Z_sub_sum_Y_le (ce : MinBinPackingCE) :
    (∑ z ∈ ce.Zset, ce.v z) - (∑ y ∈ ce.Yset, ce.v y) ≤ (ce.kA : ℝ) * ce.v ce.x := by
  rw [Zset, Yset, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij),
    Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Yi_disjoint hij), ← Finset.sum_sub_distrib]
  calc ∑ i : Fin ce.kA, ((∑ z ∈ ce.Zi i, ce.v z) - (∑ y ∈ ce.Yi i, ce.v y))
      ≤ ∑ _i : Fin ce.kA, ce.v ce.x := Finset.sum_le_sum fun i _ ↦ by
        have hB : ce.v (ce.aItem i) + ∑ y ∈ ce.Yi i, ce.v y =
            bundleCost ce.v (ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩) := by
          rw [bundleCost_eq_sum, ← Finset.insert_erase (ce.aItem_mem_B i),
            Finset.sum_insert (Finset.notMem_erase _ _)]
          rfl
        have hO : ce.v (ce.aItem i) + ∑ z ∈ ce.Zi i, ce.v z =
            bundleCost ce.v (ce.O.bundle (ce.optIdxOfA i)) := by
          rw [bundleCost_eq_sum, ← Finset.insert_erase (ce.aItem_mem_optOfA i),
            Finset.sum_insert (Finset.notMem_erase _ _)]
          rfl
        linarith [ce.B_cost_gt ⟨i.val, i.isLt.trans ce.kA_lt_n⟩, ce.hO_cost (ce.optIdxOfA i)]
    _ = (ce.kA : ℝ) * ce.v ce.x := by simp

/-! ### Greedy matching dominance on `A`-bins -/

/-- **Greedy Matching Dominance (`aBin_card_ge_dominance`)**:
For every threshold `t > 1 / 4`, the number of items `≥ t` in FFD's `A`-bins `Y` is at least the
number of items `≥ t` in OPT's `A`-bins `Z`. -/
theorem aBin_card_ge_dominance (ce : MinBinPackingCE) {t : ℝ} (ht : (1 / 4 : ℝ) < t) :
    (ce.Zset.filter fun z ↦ t ≤ ce.v z).card ≤ (ce.Yset.filter fun y ↦ t ≤ ce.v y).card := by
  classical
  have hZi_le1 : ∀ i : Fin ce.kA, ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card ≤ 1 := by
    intro i
    by_contra h2
    obtain ⟨u, hu, w, hw, huw⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card)
    have huZ := (Finset.mem_filter.mp hu).1
    have hwZ := (Finset.mem_filter.mp hw).1
    have hsub : ({ce.aItem i, u, w} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA i) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA i
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_of_mem_erase huZ
        · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hwZ
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i))
    rw [bundleCost_insert _
        (by simp [(Finset.mem_erase.mp huZ).1.symm, (Finset.mem_erase.mp hwZ).1.symm]),
      bundleCost_insert _ (by simp [huw]), bundleCost_singleton] at hle
    linarith [ce.half_lt_v_aItem i, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw).2]
  have hYi_le1 : ∀ i : Fin ce.kA, ((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card ≤ 1 := by
    intro i
    by_contra h2
    obtain ⟨u, hu, w, hw, huw⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card)
    have huY := (Finset.mem_filter.mp hu).1
    have hwY := (Finset.mem_filter.mp hw).1
    have hsub : ({ce.aItem i, u, w} : Finset (Fin ce.m)) ⊆
        ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_B i
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_of_mem_erase huY
        · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hwY
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.B_cost_le _)
    rw [bundleCost_insert _
        (by simp [(Finset.mem_erase.mp huY).1.symm, (Finset.mem_erase.mp hwY).1.symm]),
      bundleCost_insert _ (by simp [huw]), bundleCost_singleton] at hle
    linarith [ce.half_lt_v_aItem i, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw).2]
  -- Split at `i₀ = max' (IZ \ IY)`: items in `IZ` with `i ≤ i₀` must lie in `⋃_{j < i₀} Yi j`,
  -- while every `j ∈ IZ` with `i₀ < j` belongs to `IY` by maximality of `i₀`.
  let IY : Finset (Fin ce.kA) :=
    Finset.univ.filter fun i ↦ ((ce.Yi i).filter fun y ↦ t ≤ ce.v y).Nonempty
  let IZ : Finset (Fin ce.kA) :=
    Finset.univ.filter fun i ↦ ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).Nonempty
  have hcard_Y : (ce.Yset.filter fun y ↦ t ≤ ce.v y).card = IY.card := by
    have hEq : ce.Yset.filter (fun y ↦ t ≤ ce.v y) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦ (ce.Yi i).filter fun y ↦ t ≤ ce.v y := by
      ext u; simp [Yset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := hYi_le1 i
    split_ifs with h
    · have hpos := Finset.card_pos.mpr h; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
  have hcard_Z : (ce.Zset.filter fun z ↦ t ≤ ce.v z).card = IZ.card := by
    have hEq : ce.Zset.filter (fun z ↦ t ≤ ce.v z) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦ (ce.Zi i).filter fun z ↦ t ≤ ce.v z := by
      ext u; simp [Zset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := hZi_le1 i
    split_ifs with h
    · have hpos := Finset.card_pos.mpr h; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
  rw [hcard_Z, hcard_Y]
  by_cases hsub : IZ ⊆ IY
  · exact Finset.card_le_card hsub
  · have hne : (IZ \ IY).Nonempty := Finset.sdiff_nonempty.mpr hsub
    let i₀ : Fin ce.kA := (IZ \ IY).max' hne
    have hi₀_notY : i₀ ∉ IY := (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).2
    have hi₀_no_ge : ∀ y ∈ ce.Yi i₀, ce.v y < t := by
      intro y hy
      by_contra hge
      exact hi₀_notY (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨y, Finset.mem_filter.mpr ⟨hy, le_of_not_gt hge⟩⟩⟩)
    have hgt_i₀ : ∀ u : Fin ce.m, t ≤ ce.v u →
        (∀ r : Fin ce.n, r ≤ ⟨i₀.val, i₀.isLt.trans ce.kA_lt_n⟩ → u ∉ ce.B r) →
        1 < ce.v (ce.aItem i₀) + ce.v u := by
      intro u hu hnot
      have hrej := ce.ffd_reject_of_later hnot
      have hfilt_sub : (ce.B ⟨i₀.val, i₀.isLt.trans ce.kA_lt_n⟩).filter
          (fun d ↦ ce.v u ≤ ce.v d) ⊆ {ce.aItem i₀} := by
        intro d hd
        obtain ⟨hdB, hdu⟩ := Finset.mem_filter.mp hd
        rw [Finset.mem_singleton]
        by_contra hda
        have hdY : d ∈ ce.Yi i₀ := Finset.mem_erase.mpr ⟨hda, hdB⟩
        linarith [hi₀_no_ge d hdY]
      have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
      rw [bundleCost_singleton] at hle
      linarith
    have hleft : (IZ.filter fun i ↦ i ≤ i₀).card ≤ (IY.filter fun j ↦ j < i₀).card := by
      let Zleft :=
        (IZ.filter fun i ↦ i ≤ i₀).biUnion fun i ↦ (ce.Zi i).filter fun z ↦ t ≤ ce.v z
      let Yleft :=
        (IY.filter fun j ↦ j < i₀).biUnion fun j ↦ (ce.Yi j).filter fun y ↦ t ≤ ce.v y
      have hZleft_card : Zleft.card = (IZ.filter fun i ↦ i ≤ i₀).card := by
        rw [Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        calc ∑ i ∈ IZ.filter (· ≤ i₀), ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card
            = ∑ _i ∈ IZ.filter (· ≤ i₀), 1 := Finset.sum_congr rfl fun i hi ↦ by
              have hne_i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
              have hpos := Finset.card_pos.mpr hne_i
              have hle := hZi_le1 i
              omega
          _ = (IZ.filter (· ≤ i₀)).card := by simp
      have hYleft_card : Yleft.card = (IY.filter fun j ↦ j < i₀).card := by
        rw [Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        calc ∑ j ∈ IY.filter (· < i₀), ((ce.Yi j).filter fun y ↦ t ≤ ce.v y).card
            = ∑ _j ∈ IY.filter (· < i₀), 1 := Finset.sum_congr rfl fun j hj ↦ by
              have hne_j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
              have hpos := Finset.card_pos.mpr hne_j
              have hle := hYi_le1 j
              omega
          _ = (IY.filter (· < i₀)).card := by simp
      rw [← hZleft_card, ← hYleft_card]
      refine Finset.card_le_card fun z hz ↦ ?_
      obtain ⟨i, hi, hzZi⟩ := Finset.mem_biUnion.mp hz
      have hi_le : i ≤ i₀ := (Finset.mem_filter.mp hi).2
      obtain ⟨hzZ, hzt⟩ := Finset.mem_filter.mp hzZi
      have hfit_i₀ : ce.v (ce.aItem i₀) + ce.v z ≤ 1 := by
        have hsub : ({ce.aItem i, z} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA i) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact ce.aItem_mem_optOfA i
          · exact Finset.mem_singleton.mp hu ▸ Finset.mem_of_mem_erase hzZ
        have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i))
        rw [bundleCost_insert _ (by simp [(Finset.mem_erase.mp hzZ).1.symm]),
          bundleCost_singleton] at hle
        linarith [ce.aItem_antitone hi_le]
      have hex_r : ∃ r : Fin ce.n, r ≤ ⟨i₀.val, i₀.isLt.trans ce.kA_lt_n⟩ ∧ z ∈ ce.B r := by
        by_contra hno
        push Not at hno
        linarith [hgt_i₀ z hzt hno]
      obtain ⟨r, hr_le, hzr⟩ := hex_r
      have hr_lt : r.val < ce.kA := lt_of_le_of_lt hr_le i₀.isLt
      let j : Fin ce.kA := ⟨r.val, hr_lt⟩
      have hz_notA : z ≠ ce.aItem j := fun heq ↦ by
        have := ce.mem_Zi_le_half i hzZ
        linarith [ce.half_lt_v_aItem j, heq ▸ this]
      have hzYj : z ∈ ce.Yi j := Finset.mem_erase.mpr ⟨hz_notA, hzr⟩
      have hj_IY : j ∈ IY := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨z, Finset.mem_filter.mpr ⟨hzYj, hzt⟩⟩⟩
      have hj_lt : j < i₀ := lt_of_le_of_ne hr_le fun heq ↦ hi₀_notY (heq ▸ hj_IY)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_IY, hj_lt⟩,
        Finset.mem_filter.mpr ⟨hzYj, hzt⟩⟩
    have hright : (IZ.filter fun j ↦ i₀ < j).card ≤ (IY.filter fun j ↦ i₀ < j).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      obtain ⟨hjZ, hjgt⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨?_, hjgt⟩
      by_contra hjnotY
      have hle := Finset.le_max' (IZ \ IY) j (Finset.mem_sdiff.mpr ⟨hjZ, hjnotY⟩)
      exact not_lt_of_ge hle hjgt
    have hZ_split : IZ.card =
        (IZ.filter fun i ↦ i ≤ i₀).card + (IZ.filter fun j ↦ i₀ < j).card := by
      have := Finset.card_filter_add_card_filter_not (s := IZ) (p := fun i ↦ i ≤ i₀)
      simpa [not_le] using this.symm
    have hY_split : IY.card =
        (IY.filter fun j ↦ j < i₀).card + (IY.filter fun j ↦ i₀ < j).card := by
      have := Finset.card_filter_add_card_filter_not (s := IY) (p := fun j ↦ j < i₀)
      have hne_i₀ : IY.filter (fun j ↦ ¬ j < i₀) = IY.filter (fun j ↦ i₀ < j) := by
        ext j
        simp only [Finset.mem_filter, not_lt, and_congr_right_iff]
        intro hj
        exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hi₀_notY (heq ▸ hj), le_of_lt⟩
      rw [hne_i₀] at this
      exact this.symm
    omega

/-- Strict-threshold version of greedy matching dominance (`1 / 4 ≤ t`). -/
theorem aBin_card_gt_dominance (ce : MinBinPackingCE) {t : ℝ} (ht : (1 / 4 : ℝ) ≤ t) :
    (ce.Zset.filter fun z ↦ t < ce.v z).card ≤ (ce.Yset.filter fun y ↦ t < ce.v y).card := by
  classical
  let S := Finset.univ.filter fun u : Fin ce.m ↦ t < ce.v u
  by_cases hS : S.Nonempty
  · let t' : ℝ := (S.image ce.v).min' (hS.image ce.v)
    have ht'_gt : (1 / 4 : ℝ) < t' := by
      have hmem := Finset.min'_mem (S.image ce.v) (hS.image ce.v)
      obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hmem
      have := (Finset.mem_filter.mp hu).2
      linarith
    have heq_iff : ∀ u : Fin ce.m, t < ce.v u ↔ t' ≤ ce.v u := by
      intro u
      constructor
      · intro hu
        exact Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      · intro hu
        have hmem := Finset.min'_mem (S.image ce.v) (hS.image ce.v)
        obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hmem
        have := (Finset.mem_filter.mp hw).2
        linarith
    simpa only [heq_iff] using ce.aBin_card_ge_dominance ht'_gt
  · have hempZ : ce.Zset.filter (fun z ↦ t < ce.v z) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hz
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hS
      exact Finset.notMem_empty z (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
    rw [hempZ, Finset.card_empty]
    exact Nat.zero_le _

/-! ### The `K`-partition of `A`-bins and the `K`-blocking theorem (`y*`) -/

/-- `K`: `A`-bin indices with `|Y_i| = 1`, `|Z_i| = 2`, and `∀ y ∈ Y_i, v y ≤ 1/3`. -/
noncomputable def Kset (ce : MinBinPackingCE) : Finset (Fin ce.kA) :=
  Finset.univ.filter fun i ↦
    (ce.Yi i).card = 1 ∧ (ce.Zi i).card = 2 ∧ ∀ y ∈ ce.Yi i, ce.v y ≤ 1 / 3

/-- `K_big`: `A`-bin indices with `|Y_i| = 1`, `|Z_i| = 2`, and `∃ y ∈ Y_i, 1/3 < v y`. -/
noncomputable def KbigSet (ce : MinBinPackingCE) : Finset (Fin ce.kA) :=
  Finset.univ.filter fun i ↦
    (ce.Yi i).card = 1 ∧ (ce.Zi i).card = 2 ∧ ∃ y ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v y

/-- `N1`: `A`-bin indices with `|Z_i| = 1`. -/
noncomputable def N1set (ce : MinBinPackingCE) : Finset (Fin ce.kA) :=
  Finset.univ.filter fun i ↦ (ce.Zi i).card = 1

/-- `K3`: `A`-bin indices with `|Y_i| = 2` and `|Z_i| = 2`. -/
noncomputable def K3set (ce : MinBinPackingCE) : Finset (Fin ce.kA) :=
  Finset.univ.filter fun i ↦ (ce.Yi i).card = 2 ∧ (ce.Zi i).card = 2

theorem mem_Kset (ce : MinBinPackingCE) {i : Fin ce.kA} :
    i ∈ ce.Kset ↔ (ce.Yi i).card = 1 ∧ (ce.Zi i).card = 2 ∧ ∀ y ∈ ce.Yi i, ce.v y ≤ 1 / 3 := by
  simp [Kset]

theorem mem_KbigSet (ce : MinBinPackingCE) {i : Fin ce.kA} :
    i ∈ ce.KbigSet ↔
      (ce.Yi i).card = 1 ∧ (ce.Zi i).card = 2 ∧ ∃ y ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v y := by
  simp [KbigSet]

theorem mem_N1set (ce : MinBinPackingCE) {i : Fin ce.kA} :
    i ∈ ce.N1set ↔ (ce.Zi i).card = 1 := by
  simp [N1set]

theorem mem_K3set (ce : MinBinPackingCE) {i : Fin ce.kA} :
    i ∈ ce.K3set ↔ (ce.Yi i).card = 2 ∧ (ce.Zi i).card = 2 := by
  simp [K3set]

/-- Partition count identity: `kA = |K| + |K_big| + |N1| + |K3|`. -/
theorem kA_partition_card (ce : MinBinPackingCE) :
    ce.kA = ce.Kset.card + ce.KbigSet.card + ce.N1set.card + ce.K3set.card := by
  classical
  have hper : ∀ i : Fin ce.kA,
      (if i ∈ ce.Kset then 1 else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
      (if i ∈ ce.N1set then 1 else 0) + (if i ∈ ce.K3set then 1 else 0) = 1 := by
    intro i
    have hY1 := ce.one_le_card_Yi i
    have hY2 := ce.card_Yi_le_two i
    have hZ1 := ce.one_le_card_Zi i
    have hZ2 := ce.card_Zi_le_two i
    by_cases hZ : (ce.Zi i).card = 1
    · have hN : i ∈ ce.N1set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩
      have hK : i ∉ ce.Kset := fun h ↦ by have := (Finset.mem_filter.mp h).2.2.1; omega
      have hKb : i ∉ ce.KbigSet := fun h ↦ by have := (Finset.mem_filter.mp h).2.2.1; omega
      have hK3 : i ∉ ce.K3set := fun h ↦ by have := (Finset.mem_filter.mp h).2.2; omega
      simp only [hN, hK, hKb, hK3, ↓reduceIte]
    · have hN : i ∉ ce.N1set := fun h ↦ hZ (Finset.mem_filter.mp h).2
      have hZ2' : (ce.Zi i).card = 2 := by omega
      by_cases hY : (ce.Yi i).card = 2
      · have hK3 : i ∈ ce.K3set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY, hZ2'⟩
        have hK : i ∉ ce.Kset := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
        have hKb : i ∉ ce.KbigSet := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
        simp only [hN, hK, hKb, hK3, ↓reduceIte]
      · have hK3 : i ∉ ce.K3set := fun h ↦ hY (Finset.mem_filter.mp h).2.1
        have hY1' : (ce.Yi i).card = 1 := by omega
        by_cases hall : ∀ y ∈ ce.Yi i, ce.v y ≤ 1 / 3
        · have hK : i ∈ ce.Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY1', hZ2', hall⟩
          have hKb : i ∉ ce.KbigSet := fun h ↦ by
            obtain ⟨_, _, y, hy, hgt⟩ := (Finset.mem_filter.mp h).2; linarith [hall y hy]
          simp only [hN, hK, hKb, hK3, ↓reduceIte]
        · have hK : i ∉ ce.Kset := fun h ↦ hall (Finset.mem_filter.mp h).2.2.2
          have hex : ∃ y ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v y := by push Not at hall; exact hall
          have hKb : i ∈ ce.KbigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY1', hZ2', hex⟩
          simp only [hN, hK, hKb, hK3, ↓reduceIte]
  have hsum : ∑ i : Fin ce.kA,
      ((if i ∈ ce.Kset then (1 : ℕ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
       (if i ∈ ce.N1set then 1 else 0) + (if i ∈ ce.K3set then 1 else 0)) =
      ∑ _i : Fin ce.kA, 1 := Finset.sum_congr rfl fun i _ ↦ hper i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hboole : ∀ S : Finset (Fin ce.kA),
      ∑ i : Fin ce.kA, (if i ∈ S then (1 : ℕ) else 0) = S.card :=
    fun S ↦ by simp
  rw [hboole, hboole, hboole, hboole] at hsum
  exact hsum.symm

/-- `|Z| - |Y| ≤ |K| + |K_big|` (exact signed sum). -/
theorem card_Z_sub_Y_le (ce : MinBinPackingCE) :
    (ce.Zset.card : ℤ) - (ce.Yset.card : ℤ) ≤ (ce.Kset.card : ℤ) + (ce.KbigSet.card : ℤ) := by
  have hZ : ce.Zset.card = ∑ i : Fin ce.kA, (ce.Zi i).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ ce.Zi_disjoint hij
  have hY : ce.Yset.card = ∑ i : Fin ce.kA, (ce.Yi i).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ ce.Yi_disjoint hij
  have hper : ∀ i : Fin ce.kA,
      ((ce.Zi i).card : ℤ) - ((ce.Yi i).card : ℤ) ≤
      (if i ∈ ce.Kset then (1 : ℤ) else 0) + (if i ∈ ce.KbigSet then (1 : ℤ) else 0) := by
    intro i
    have hY1 := ce.one_le_card_Yi i
    have hY2 := ce.card_Yi_le_two i
    have hZ1 := ce.one_le_card_Zi i
    have hZ2 := ce.card_Zi_le_two i
    by_cases hc : (ce.Yi i).card = 1 ∧ (ce.Zi i).card = 2
    · by_cases hall : ∀ y ∈ ce.Yi i, ce.v y ≤ 1 / 3
      · have hK : i ∈ ce.Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2, hall⟩
        simp only [hK, ↓reduceIte]; split_ifs <;> omega
      · have hex : ∃ y ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v y := by push Not at hall; exact hall
        have hKb : i ∈ ce.KbigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2, hex⟩
        simp only [hKb, ↓reduceIte]; split_ifs <;> omega
    · split_ifs <;> omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  have hZc : (ce.Zset.card : ℤ) = ∑ i : Fin ce.kA, ((ce.Zi i).card : ℤ) := by
    rw [hZ]; push_cast; rfl
  have hYc : (ce.Yset.card : ℤ) = ∑ i : Fin ce.kA, ((ce.Yi i).card : ℤ) := by
    rw [hY]; push_cast; rfl
  rw [hZc, hYc]
  exact hsum

/-- Bound on `|Y_{> 1/3}| - |Z_{> 1/3}| ≥ |K_big| - |N1|` (and always `≥ 0` by
`aBin_card_gt_dominance`). -/
theorem card_Y_gt_third_sub_Z_ge (ce : MinBinPackingCE) :
    (ce.KbigSet.card : ℤ) - (ce.N1set.card : ℤ) ≤
    ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℤ) -
    ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℤ) := by
  have hY_ge : ce.KbigSet.card ≤ (ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
    have hEq : ce.Yset.filter (fun y ↦ (1 / 3 : ℝ) < ce.v y) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦
          (ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y := by
      ext u; simp [Yset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), KbigSet, Finset.card_filter]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · obtain ⟨y, hyY, hgt⟩ := h.2.2
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hgt⟩⟩
    · exact Nat.zero_le _
  have hZ_le : (ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤ ce.N1set.card := by
    have hEq : ce.Zset.filter (fun z ↦ (1 / 3 : ℝ) < ce.v z) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦
          (ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z := by
      ext u; simp [Zset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), N1set, Finset.card_filter]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · exact (Finset.card_filter_le _ _).trans (le_of_eq h)
    · have h2 : (ce.Zi i).card = 2 := by
        have := ce.one_le_card_Zi i; have := ce.card_Zi_le_two i; omega
      have hemp : (ce.Zi i).filter (fun z ↦ (1 / 3 : ℝ) < ce.v z) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun hz ↦ ce.mem_Zi_le_third_of_card_two i h2 hz
      rw [hemp, Finset.card_empty]
  omega

/-- **The `K`-Blocking & `y*` Theorem (`k_blocking_theorem`)**:
When `Kset.Nonempty`, picking `i* = Kset.max'` and the unique `y* ∈ Yi i*`:
1. `v (aItem i*) ≤ 1 - 2 * v x`, `1 - v x < v (aItem i*) + v y*`, and `v y* ≤ 1/3`,
2. Every non-`A` FFD bin item `b` with `1/3 < v b` satisfies `2 * v x < v b`,
3. Every non-`A` FFD bin item `u` with `v u ≤ 1/3` satisfies `v u ≤ v y*`,
4. Every `r ∈ Kset` has `v y* ≤ v y_r ≤ 1/3`,
5. `|Kset| ≤ (3 or 4) * |K3set| + (1 or 2) * |KbigSet| + 3 * |N1set| +
    ∑_{k ∈ nonAOptIdx} |O_k ∩ [v y*, 1/3]|`. -/
theorem k_blocking_theorem (ce : MinBinPackingCE) (hKne : ce.Kset.Nonempty) :
    let istar : Fin ce.kA := ce.Kset.max' hKne
    ∃ ystar : Fin ce.m,
      ce.Yi istar = {ystar} ∧
      ce.v (ce.aItem istar) ≤ 1 - 2 * ce.v ce.x ∧
      1 - ce.v ce.x < ce.v (ce.aItem istar) + ce.v ystar ∧
      ce.v ystar ≤ 1 / 3 ∧
      (∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b) ∧
      (∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar) ∧
      (∀ r ∈ ce.Kset, ∀ y ∈ ce.Yi r, ce.v ystar ≤ ce.v y ∧ ce.v y ≤ 1 / 3) ∧
      (ce.Kset.card ≤ (if (1 / 4 : ℝ) < ce.v ystar then 3 else 4) * ce.K3set.card +
        (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.KbigSet.card +
        3 * ce.N1set.card +
        ∑ k ∈ ce.nonAOptIdx,
          ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) := by
  classical
  intro istar
  have histar_K : istar ∈ ce.Kset := Finset.max'_mem ce.Kset hKne
  obtain ⟨hY1, hZ2, hYle⟩ := (Finset.mem_filter.mp histar_K).2
  obtain ⟨ystar, hystar_eq⟩ := Finset.card_eq_one.mp hY1
  have hystar_mem : ystar ∈ ce.Yi istar := hystar_eq ▸ Finset.mem_singleton_self ystar
  have hystar_le : ce.v ystar ≤ 1 / 3 := hYle ystar hystar_mem
  have ha_le : ce.v (ce.aItem istar) ≤ 1 - 2 * ce.v ce.x := by
    obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2
    have hz1Z : z₁ ∈ ce.Zi istar := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
    have hz2Z : z₂ ∈ ce.Zi istar :=
      hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hsub : ({ce.aItem istar, z₁, z₂} : Finset (Fin ce.m)) ⊆
        ce.O.bundle (ce.optIdxOfA istar) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA istar
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_of_mem_erase hz1Z
        · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hz2Z
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA istar))
    have ha1 : ce.aItem istar ≠ z₁ := (Finset.mem_erase.mp hz1Z).1.symm
    have ha2 : ce.aItem istar ≠ z₂ := (Finset.mem_erase.mp hz2Z).1.symm
    rw [bundleCost_insert _ (by simp [ha1, ha2]),
      bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
    linarith [ce.hx_min z₁, ce.hx_min z₂]
  have hBstar_gt : 1 - ce.v ce.x < ce.v (ce.aItem istar) + ce.v ystar := by
    have hgt := ce.B_cost_gt ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩
    have hBeq : ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ = {ce.aItem istar, ystar} := by
      rw [← Finset.insert_erase (ce.aItem_mem_B istar)]
      change insert (ce.aItem istar) (ce.Yi istar) = _
      rw [hystar_eq]
    rw [hBeq, bundleCost_insert _ (by simp [(Finset.mem_erase.mp hystar_mem).1.symm]),
      bundleCost_singleton] at hgt
    exact hgt
  have hBbin_gt : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b →
      2 * ce.v ce.x < ce.v b := by
    intro j hj b hb hbt
    have hlt_j : (⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j :=
      Fin.mk_lt_mk.mpr (lt_of_lt_of_le istar.isLt (Finset.mem_filter.mp hj).2)
    have hb_not : ∀ r : Fin ce.n, r ≤ ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ → b ∉ ce.B r :=
      fun r hri hbr ↦ Finset.disjoint_left.mp
        (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hlt_j))) hbr hb
    have hrej := ce.ffd_reject_of_later hb_not
    have hfilt_sub : (ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩).filter
        (fun d ↦ ce.v b ≤ ce.v d) ⊆ {ce.aItem istar} := by
      intro d hd
      obtain ⟨hdB, hdb⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_singleton]
      by_contra hda
      have hd_eq : d = ystar :=
        Finset.mem_singleton.mp (hystar_eq ▸ Finset.mem_erase.mpr ⟨hda, hdB⟩)
      subst hd_eq
      linarith
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle
    linarith
  have hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar := by
    intro j hj u hu hu3
    by_contra hgt
    have hu_gt : ce.v ystar < ce.v u := lt_of_not_ge hgt
    have hlt_j : (⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j :=
      Fin.mk_lt_mk.mpr (lt_of_lt_of_le istar.isLt (Finset.mem_filter.mp hj).2)
    have hu_not : ∀ r : Fin ce.n, r ≤ ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ → u ∉ ce.B r :=
      fun r hri hur ↦ Finset.disjoint_left.mp
        (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hlt_j))) hur hu
    have hrej := ce.ffd_reject_of_later hu_not
    have hfilt_sub : (ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩).filter
        (fun d ↦ ce.v u ≤ ce.v d) ⊆ {ce.aItem istar} := by
      intro d hd
      obtain ⟨hdB, hdu⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_singleton]
      by_contra hda
      have hd_eq : d = ystar :=
        Finset.mem_singleton.mp (hystar_eq ▸ Finset.mem_erase.mpr ⟨hda, hdB⟩)
      subst hd_eq
      linarith
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle
    linarith [ce.two_elevenths_lt_vx]
  have hK_ge : ∀ r ∈ ce.Kset, ∀ y ∈ ce.Yi r, ce.v ystar ≤ ce.v y ∧ ce.v y ≤ 1 / 3 := by
    intro r hr y hy
    have hy3 : ce.v y ≤ 1 / 3 := (Finset.mem_filter.mp hr).2.2.2 y hy
    refine ⟨?_, hy3⟩
    have hr_le : r ≤ istar := Finset.le_max' ce.Kset r hr
    rcases eq_or_lt_of_le hr_le with rfl | hlt
    · have hy_eq : y = ystar := Finset.mem_singleton.mp (hystar_eq ▸ hy)
      rw [hy_eq]
    · by_contra hylt
      have hy_lt : ce.v y < ce.v ystar := lt_of_not_ge hylt
      have hystar_not : ∀ s : Fin ce.n, s ≤ ⟨r.val, r.isLt.trans ce.kA_lt_n⟩ →
          ystar ∉ ce.B s :=
        fun s hsr hys ↦ Finset.disjoint_left.mp
          (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hsr hlt))) hys
          (Finset.mem_of_mem_erase hystar_mem)
      have hrej := ce.ffd_reject_of_later hystar_not
      have hYr_eq : ce.Yi r = {y} := by
        obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hr).2.1
        have hy_eq : y = y' := Finset.mem_singleton.mp (hy' ▸ hy)
        rw [hy', hy_eq]
      have hfilt_sub : (ce.B ⟨r.val, r.isLt.trans ce.kA_lt_n⟩).filter
          (fun d ↦ ce.v ystar ≤ ce.v d) ⊆ {ce.aItem r} := by
        intro d hd
        obtain ⟨hdB, hdy⟩ := Finset.mem_filter.mp hd
        rw [Finset.mem_singleton]
        by_contra hda
        have hd_eq : d = y :=
          Finset.mem_singleton.mp (hYr_eq ▸ Finset.mem_erase.mpr ⟨hda, hdB⟩)
        subst hd_eq
        linarith
      have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
      rw [bundleCost_singleton] at hle
      have har_le : ce.v (ce.aItem r) ≤ 1 - 2 * ce.v ce.x := by
        obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hr).2.2.1
        have hz1Z : z₁ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
        have hz2Z : z₂ ∈ ce.Zi r :=
          hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
        have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆
            ce.O.bundle (ce.optIdxOfA r) := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ce.aItem_mem_optOfA r
          · rcases Finset.mem_insert.mp hc with rfl | hc
            · exact Finset.mem_of_mem_erase hz1Z
            · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hz2Z
        have hle' := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
        have ha1 : ce.aItem r ≠ z₁ := (Finset.mem_erase.mp hz1Z).1.symm
        have ha2 : ce.aItem r ≠ z₂ := (Finset.mem_erase.mp hz2Z).1.symm
        rw [bundleCost_insert _ (by simp [ha1, ha2]),
          bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle'
        linarith [ce.hx_min z₁, ce.hx_min z₂]
      linarith [ce.two_elevenths_lt_vx]
  have hK_bound : ce.Kset.card ≤
      (if (1 / 4 : ℝ) < ce.v ystar then 3 else 4) * ce.K3set.card +
      (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.KbigSet.card +
      3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card := by
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    have hEq := ce.sum_nonA_ffd_eq_opt (fun u ↦ if inBand u then (1 : ℕ) else 0)
    have hLHS_ge : ce.Kset.card ≤ ∑ y ∈ ce.Yset, (if inBand y then (1 : ℕ) else 0) := by
      rw [Yset, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Yi_disjoint hij)]
      calc ce.Kset.card = ∑ i : Fin ce.kA, (if i ∈ ce.Kset then 1 else 0) := by simp
        _ ≤ ∑ i : Fin ce.kA, ∑ y ∈ ce.Yi i, (if inBand y then (1 : ℕ) else 0) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Finset.sum_boole, Nat.cast_id]
              split_ifs with hi
              · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2.1
                have hy_mem : y ∈ ce.Yi i := hy ▸ Finset.mem_singleton_self y
                exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy_mem, hK_ge i hi y hy_mem⟩⟩
              · exact Nat.zero_le _
    have hK_Z_le : ∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card ≤
        2 * ce.K3set.card + 2 * ce.N1set.card := by
      let K_hit := ce.Kset.filter fun r ↦ ((ce.Zi r).filter inBand).Nonempty
      have hcard_sum : ∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card ≤ K_hit.card := by
        rw [Finset.card_filter]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ istar := Finset.le_max' ce.Kset r hr
        have hZ2r : (ce.Zi r).card = 2 := (Finset.mem_filter.mp hr).2.2.1
        obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2r
        have hz1Z : z₁ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
        have hz2Z : z₂ ∈ ce.Zi r :=
          hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
        have hcost_r : ce.v (ce.aItem r) + ce.v z₁ + ce.v z₂ ≤ 1 := by
          have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆
              ce.O.bundle (ce.optIdxOfA r) := by
            intro c hc
            rcases Finset.mem_insert.mp hc with rfl | hc
            · exact ce.aItem_mem_optOfA r
            · rcases Finset.mem_insert.mp hc with rfl | hc
              · exact Finset.mem_of_mem_erase hz1Z
              · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hz2Z
          have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
          have ha1 : ce.aItem r ≠ z₁ := (Finset.mem_erase.mp hz1Z).1.symm
          have ha2 : ce.aItem r ≠ z₂ := (Finset.mem_erase.mp hz2Z).1.symm
          rw [bundleCost_insert _ (by simp [ha1, ha2]),
            bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
          linarith
        have hnot_both : ¬ (ce.v ystar ≤ ce.v z₁ ∧ ce.v ystar ≤ ce.v z₂) := by
          rintro ⟨h1, h2⟩
          linarith [ce.aItem_antitone hr_le, ce.hx_min ystar]
        split_ifs with hne_r
        · by_contra h2
          have heq2 : ((ce.Zi r).filter inBand).card = 2 := by
            have := Finset.card_filter_le (ce.Zi r) inBand; omega
          have hall : (ce.Zi r).filter inBand = ce.Zi r :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hz1_in : z₁ ∈ (ce.Zi r).filter inBand := by rw [hall, hZeq]; simp
          have hz2_in : z₂ ∈ (ce.Zi r).filter inBand := by rw [hall, hZeq]; simp
          exact hnot_both ⟨(Finset.mem_filter.mp hz1_in).2.1, (Finset.mem_filter.mp hz2_in).2.1⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_r, Finset.card_empty]
      let Yother := (ce.K3set ∪ ce.N1set).biUnion ce.Yi
      have hKhit_le : K_hit.card ≤ Yother.card := by
        have hex_sm : ∀ r ∈ K_hit, ∃ z ∈ ce.Zi r, z ∈ Yother := by
          intro r hr
          obtain ⟨hrK, z₁, hz₁⟩ := Finset.mem_filter.mp hr
          obtain ⟨hz₁Z, hz₁_ge, _⟩ := Finset.mem_filter.mp hz₁
          have hZ2r : (ce.Zi r).card = 2 := (Finset.mem_filter.mp hrK).2.2.1
          have hr_le : r ≤ istar := Finset.le_max' ce.Kset r hrK
          have hrem : ((ce.Zi r).erase z₁).card = 1 := by
            have := Finset.card_erase_add_one hz₁Z; omega
          obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hrem
          have hz₂Z : z₂ ∈ ce.Zi r :=
            Finset.mem_of_mem_erase (hz₂_eq ▸ Finset.mem_singleton_self z₂)
          have hz12 : z₁ ≠ z₂ :=
            (Finset.mem_erase.mp (hz₂_eq ▸ Finset.mem_singleton_self z₂)).1.symm
          have hcost_r : ce.v (ce.aItem r) + ce.v z₁ + ce.v z₂ ≤ 1 := by
            have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆
                ce.O.bundle (ce.optIdxOfA r) := by
              intro c hc
              rcases Finset.mem_insert.mp hc with rfl | hc
              · exact ce.aItem_mem_optOfA r
              · rcases Finset.mem_insert.mp hc with rfl | hc
                · exact Finset.mem_of_mem_erase hz₁Z
                · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hz₂Z
            have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
            rw [bundleCost_insert _
                (by simp [(Finset.mem_erase.mp hz₁Z).1.symm, (Finset.mem_erase.mp hz₂Z).1.symm]),
              bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
            linarith
          have hz₂_lt : ce.v z₂ < ce.v ystar := by
            by_contra hge
            linarith [ce.aItem_antitone hr_le, ce.hx_min ystar]
          have hex_s : ∃ s : Fin ce.n,
              s ≤ ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ ∧ z₂ ∈ ce.B s := by
            by_contra hno
            push Not at hno
            have hrej := ce.ffd_reject_of_later hno
            have hfilt_sub : (ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩).filter
                (fun d ↦ ce.v z₂ ≤ ce.v d) ⊆ ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ :=
              Finset.filter_subset _ _
            have hBeq : ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩ =
                {ce.aItem istar, ystar} := by
              rw [← Finset.insert_erase (ce.aItem_mem_B istar)]
              change insert (ce.aItem istar) (ce.Yi istar) = _
              rw [hystar_eq]
            have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
            have hBeq_cost : bundleCost ce.v (ce.B ⟨istar.val, istar.isLt.trans ce.kA_lt_n⟩) =
                ce.v (ce.aItem istar) + ce.v ystar := by
              rw [hBeq, bundleCost_insert _ (by simp [(Finset.mem_erase.mp hystar_mem).1.symm]),
                bundleCost_singleton]
            linarith [ce.aItem_antitone hr_le]
          obtain ⟨s, hs_le, hz₂B⟩ := hex_s
          let j : Fin ce.kA := ⟨s.val, lt_of_le_of_lt hs_le istar.isLt⟩
          have hz₂_notA : z₂ ≠ ce.aItem j := fun heq ↦ by
            have := ce.mem_Zi_le_half r hz₂Z
            linarith [ce.half_lt_v_aItem j, heq ▸ this]
          have hz₂Yj : z₂ ∈ ce.Yi j := Finset.mem_erase.mpr ⟨hz₂_notA, hz₂B⟩
          have hj_notK : j ∉ ce.Kset := fun hjK ↦ by
            linarith [(hK_ge j hjK z₂ hz₂Yj).1]
          have hj_notKb : j ∉ ce.KbigSet := fun hjKb ↦ by
            obtain ⟨hY1j, _, yj, hyj, hgtj⟩ := (Finset.mem_filter.mp hjKb).2
            have hyj_eq : yj = z₂ := Finset.card_le_one.mp (le_of_eq hY1j) yj hyj z₂ hz₂Yj
            subst hyj_eq
            linarith
          have hj_in : j ∈ ce.K3set ∪ ce.N1set := by
            have hY1j := ce.one_le_card_Yi j
            have hY2j := ce.card_Yi_le_two j
            have hZ1j := ce.one_le_card_Zi j
            have hZ2j := ce.card_Zi_le_two j
            simp only [Kset, KbigSet, K3set, N1set, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and] at hj_notK hj_notKb ⊢
            by_cases hZ1' : (ce.Zi j).card = 1
            · exact Or.inr hZ1'
            · have hZ2' : (ce.Zi j).card = 2 := by omega
              left
              refine ⟨?_, hZ2'⟩
              by_contra hYnot2
              have hY1' : (ce.Yi j).card = 1 := by omega
              by_cases hall : ∀ y ∈ ce.Yi j, ce.v y ≤ 1 / 3
              · exact hj_notK ⟨hY1', hZ2', hall⟩
              · push Not at hall; exact hj_notKb ⟨hY1', hZ2', hall⟩
          exact ⟨z₂, hz₂Z, Finset.mem_biUnion.mpr ⟨j, hj_in, hz₂Yj⟩⟩
        let f : Fin ce.kA → Fin ce.m := fun r ↦
          if h : r ∈ K_hit then (hex_sm r h).choose else ce.x
        refine Finset.card_le_card_of_injOn f (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_)
        · have hr' : r ∈ K_hit := hr
          change f r ∈ Yother
          simp only [f, hr', ↓reduceDIte]
          exact (hex_sm r hr').choose_spec.2
        · have hr₁' : r₁ ∈ K_hit := hr₁
          have hr₂' : r₂ ∈ K_hit := hr₂
          simp only [f, hr₁', hr₂', ↓reduceDIte] at hEq
          by_contra hne
          exact Finset.disjoint_left.mp (ce.Zi_disjoint hne)
            (hex_sm r₁ hr₁').choose_spec.1 (hEq ▸ (hex_sm r₂ hr₂').choose_spec.1)
      have hYother_le : Yother.card ≤ 2 * ce.K3set.card + 2 * ce.N1set.card := by
        calc Yother.card
            ≤ ∑ j ∈ ce.K3set ∪ ce.N1set, (ce.Yi j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ ce.K3set ∪ ce.N1set, 2 := Finset.sum_le_sum fun j _ ↦ ce.card_Yi_le_two j
          _ = 2 * (ce.K3set ∪ ce.N1set).card := by simp [mul_comm]
          _ ≤ 2 * (ce.K3set.card + ce.N1set.card) :=
              Nat.mul_le_mul_left 2 (Finset.card_union_le _ _)
          _ = 2 * ce.K3set.card + 2 * ce.N1set.card := by ring
      omega
    -- Bound `|(Zi i).filter inBand|` for `i ∈ K3set` and `i ∈ KbigSet`.
    have hZi_band_le : ∀ i : Fin ce.kA,
        ((ce.Zi i).filter inBand).card ≤ (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) := by
      intro i
      split_ifs with hgt4
      · by_contra h2
        obtain ⟨u, hu, w, hw, huw⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < ((ce.Zi i).filter inBand).card)
        have huZ := (Finset.mem_filter.mp hu).1
        have hwZ := (Finset.mem_filter.mp hw).1
        have hsub : ({ce.aItem i, u, w} : Finset (Fin ce.m)) ⊆
            ce.O.bundle (ce.optIdxOfA i) := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ce.aItem_mem_optOfA i
          · rcases Finset.mem_insert.mp hc with rfl | hc
            · exact Finset.mem_of_mem_erase huZ
            · exact Finset.mem_singleton.mp hc ▸ Finset.mem_of_mem_erase hwZ
        have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i))
        rw [bundleCost_insert _
            (by simp [(Finset.mem_erase.mp huZ).1.symm, (Finset.mem_erase.mp hwZ).1.symm]),
          bundleCost_insert _ (by simp [huw]), bundleCost_singleton] at hle
        linarith [ce.half_lt_v_aItem i, (Finset.mem_filter.mp hu).2.1,
          (Finset.mem_filter.mp hw).2.1]
      · exact (Finset.card_filter_le _ _).trans (ce.card_Zi_le_two i)
    have hZ_sum_le : ∑ z ∈ ce.Zset, (if inBand z then (1 : ℕ) else 0) ≤
        (if (1 / 4 : ℝ) < ce.v ystar then 3 else 4) * ce.K3set.card +
        (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.KbigSet.card +
        3 * ce.N1set.card := by
      rw [Zset, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij)]
      have hconv : ∀ i : Fin ce.kA,
          ∑ z ∈ ce.Zi i, (if inBand z then (1 : ℕ) else 0) = ((ce.Zi i).filter inBand).card := by
        intro i; rw [Finset.sum_boole, Nat.cast_id]
      simp_rw [hconv]
      have hsplit : ∑ i : Fin ce.kA, ((ce.Zi i).filter inBand).card ≤
          (∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card) +
          (∑ r ∈ ce.KbigSet, ((ce.Zi r).filter inBand).card) +
          (∑ r ∈ ce.N1set, ((ce.Zi r).filter inBand).card) +
          (∑ r ∈ ce.K3set, ((ce.Zi r).filter inBand).card) := by
        calc ∑ i : Fin ce.kA, ((ce.Zi i).filter inBand).card
            ≤ ∑ i : Fin ce.kA,
                ((if i ∈ ce.Kset then ((ce.Zi i).filter inBand).card else 0) +
                 (if i ∈ ce.KbigSet then ((ce.Zi i).filter inBand).card else 0) +
                 (if i ∈ ce.N1set then ((ce.Zi i).filter inBand).card else 0) +
                 (if i ∈ ce.K3set then ((ce.Zi i).filter inBand).card else 0)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hY1 := ce.one_le_card_Yi i
              have hY2 := ce.card_Yi_le_two i
              have hZ1 := ce.one_le_card_Zi i
              have hZ2 := ce.card_Zi_le_two i
              by_cases hZ : i ∈ ce.N1set
              · simp only [hZ, ↓reduceIte]; omega
              · have hZeq2 : (ce.Zi i).card = 2 := by
                  simp only [N1set, Finset.mem_filter, Finset.mem_univ, true_and] at hZ; omega
                by_cases hY : (ce.Yi i).card = 2
                · have hK3 : i ∈ ce.K3set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY, hZeq2⟩
                  simp only [hK3, ↓reduceIte]; omega
                · have hYeq1 : (ce.Yi i).card = 1 := by omega
                  by_cases hall : ∀ y ∈ ce.Yi i, ce.v y ≤ 1 / 3
                  · have hK : i ∈ ce.Kset :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYeq1, hZeq2, hall⟩
                    simp only [hK, ↓reduceIte]; omega
                  · push Not at hall
                    have hKb : i ∈ ce.KbigSet :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYeq1, hZeq2, hall⟩
                    simp only [hKb, ↓reduceIte]; omega
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      have hKb_le : ∑ r ∈ ce.KbigSet, ((ce.Zi r).filter inBand).card ≤
          (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.KbigSet.card := by
        calc ∑ r ∈ ce.KbigSet, ((ce.Zi r).filter inBand).card
            ≤ ∑ _r ∈ ce.KbigSet, (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) :=
              Finset.sum_le_sum fun r _ ↦ hZi_band_le r
          _ = (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.KbigSet.card := by
              simp [mul_comm]
      have hK3_le : ∑ r ∈ ce.K3set, ((ce.Zi r).filter inBand).card ≤
          (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.K3set.card := by
        calc ∑ r ∈ ce.K3set, ((ce.Zi r).filter inBand).card
            ≤ ∑ _r ∈ ce.K3set, (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) :=
              Finset.sum_le_sum fun r _ ↦ hZi_band_le r
          _ = (if (1 / 4 : ℝ) < ce.v ystar then 1 else 2) * ce.K3set.card := by
              simp [mul_comm]
      have hN1_le : ∑ r ∈ ce.N1set, ((ce.Zi r).filter inBand).card ≤ ce.N1set.card := by
        calc ∑ r ∈ ce.N1set, ((ce.Zi r).filter inBand).card
            ≤ ∑ _r ∈ ce.N1set, 1 := Finset.sum_le_sum fun r hr ↦ by
              have h1 : (ce.Zi r).card = 1 := (Finset.mem_filter.mp hr).2
              exact (Finset.card_filter_le _ _).trans (le_of_eq h1)
          _ = ce.N1set.card := by simp
      split_ifs at hKb_le hK3_le ⊢ <;> omega
    have hO_eq : ∑ k ∈ ce.nonAOptIdx, ∑ c ∈ ce.O.bundle k, (if inBand c then (1 : ℕ) else 0) =
        ∑ k ∈ ce.nonAOptIdx,
          ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
    omega
  exact ⟨ystar, hystar_eq, ha_le, hBstar_gt, hystar_le, hBbin_gt, hnonA_le, hK_ge, hK_bound⟩

end MinBinPackingCE

end Papers.arxiv_2411_04391

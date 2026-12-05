module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On a conjecture about pattern
   avoidance of cycle permutations", arXiv:2409.17482, https://arxiv.org/abs/2409.17482v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17482.CycleStructure

/-!
# Vanishing of Middle `A°_n(2431; 1324)|_2^2|_3^j` Strata (Lemma 2.4)

Proves `Lemma 2.4` of Pan (`arXiv:2409.17482v1`): for `n ≥ 5` and `3 < j < n`,
the intermediate stratum $\mathcal{A}^\circ_n(2431; 1324)|_2^2|_3^j$ is empty.

## Main declarations

- `Papers.arxiv_2409_17482.cyclicAvoidsAtTwoAtThree_eq_empty`: emptiness of
  `cyclicAvoidsAtTwoAtThree n perm2431 perm1324 j` for `n ≥ 5` and `3 < j < n` (`Lemma 2.4`).
- `Papers.arxiv_2409_17482.card_cyclicAvoidsAtTwoAtThree_eq_zero`: cardinality version
  `|(cyclicAvoidsAtTwoAtThree n perm2431 perm1324 j)| = 0`.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Lemma 2.4: `cyclicAvoidsAtTwoAtThree_eq_empty`,
  `card_cyclicAvoidsAtTwoAtThree_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma card_filter_range_fin' (n a m : ℕ) (ham : a + m ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < a + m).card = m := by
  rw [← Fintype.card_coe]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin m)
  exact
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨k.val - a, by have hk' := (Finset.mem_filter.mp hk).2; omega⟩
      invFun := fun t ↦
        ⟨⟨a + t.val, by have := t.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨Nat.le_add_right a t.val, by have := t.isLt; dsimp; omega⟩⟩⟩
      left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.ext (by
        have hk' := (Finset.mem_filter.mp hk).2; dsimp; omega))
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }

private lemma card_filter_ge_fin' (n a : ℕ) (han : a ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val).card = n - a := by
  have hsub :
      (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val) =
        Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < a + (n - a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨hk, by have := k.isLt; omega⟩, fun h ↦ h.1⟩
  rw [hsub]
  exact card_filter_range_fin' n a (n - a) (by omega)

private lemma lemma24_mid_gt_tail {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hmem := cyclicAvoidsAtTwo_subset (cyclicAvoidsAtTwoAtThree_subset hπ)
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hmem).isFullCycle (by omega)
    ∀ a b : Fin n, 2 ≤ a.val → a.val < j - 1 → j ≤ b.val → w b < w a := by
  intro hmem w a b ha2 haj hjb
  obtain ⟨_, hmem2, hpos3⟩ := mem_cyclicAvoidsAtTwoAtThree.mp hπ
  obtain ⟨_, hmem', hpos2⟩ := mem_cyclicAvoidsAtTwo.mp hmem2
  have hall := mem_cyclicAvoidsFinset.mp hmem'
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    standardCycleForm_mk_zero π hall.isFullCycle (by omega)
  by_contra hle
  have hne : w a ≠ w b := fun heq ↦ by have := congrArg Fin.val (w.injective heq); omega
  have hlt : w a < w b := lt_of_le_of_ne (not_lt.mp hle) hne
  have h1324 := (avoidsPattern_perm1324_iff w).mp (hall.2.2.2 ⟨0, by omega⟩)
  apply h1324 ⟨1, by omega⟩ a ⟨j - 1, by omega⟩ b
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr haj) (Fin.mk_lt_mk.mpr (by omega))
  have hwa_gt2 : 2 < (w a).val := by
    have ha0 : a ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have ha1 : a ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have ha2' : a ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hwa0 : w a ≠ ⟨0, by omega⟩ := fun h ↦ ha0 (w.injective (h.trans hw0.symm))
    have hwa1 : w a ≠ ⟨1, by omega⟩ := fun h ↦ ha1 (w.injective (h.trans hpos2.symm))
    have hwa2 : w a ≠ ⟨2, by omega⟩ := fun h ↦ ha2' (w.injective (h.trans hpos3.symm))
    by_contra hle2
    rcases (by omega : (w a).val = 0 ∨ (w a).val = 1 ∨ (w a).val = 2) with h0 | h1 | h2
    · exact hwa0 (Fin.ext h0)
    · exact hwa1 (Fin.ext h1)
    · exact hwa2 (Fin.ext h2)
  refine ⟨?_, ?_, hlt⟩
  · change (w ⟨1, by omega⟩).val < (w ⟨j - 1, by omega⟩).val
    rw [hpos2, hpos3]; exact Nat.one_lt_two
  · change (w ⟨j - 1, by omega⟩).val < (w a).val
    rw [hpos3]; exact hwa_gt2

private lemma lemma24_tail_ge3 {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hmem := cyclicAvoidsAtTwo_subset (cyclicAvoidsAtTwoAtThree_subset hπ)
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hmem).isFullCycle (by omega)
    ∀ k : Fin n, j ≤ k.val → 3 ≤ (w k).val := by
  intro hmem w k hkj
  obtain ⟨_, hmem2, hpos3⟩ := mem_cyclicAvoidsAtTwoAtThree.mp hπ
  obtain ⟨_, hmem', hpos2⟩ := mem_cyclicAvoidsAtTwo.mp hmem2
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    standardCycleForm_mk_zero π (mem_cyclicAvoidsFinset.mp hmem').isFullCycle (by omega)
  have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hk1 : k ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hk2 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hwk0 : w k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (w.injective (h.trans hw0.symm))
  have hwk1 : w k ≠ ⟨1, by omega⟩ := fun h ↦ hk1 (w.injective (h.trans hpos2.symm))
  have hwk2 : w k ≠ ⟨2, by omega⟩ := fun h ↦ hk2 (w.injective (h.trans hpos3.symm))
  by_contra hlt3
  rcases (by omega : (w k).val = 0 ∨ (w k).val = 1 ∨ (w k).val = 2) with h0 | h1 | h2
  · exact hwk0 (Fin.ext h0)
  · exact hwk1 (Fin.ext h1)
  · exact hwk2 (Fin.ext h2)

private lemma lemma24_tail_le {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hmem := cyclicAvoidsAtTwo_subset (cyclicAvoidsAtTwoAtThree_subset hπ)
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hmem).isFullCycle (by omega)
    ∀ k : Fin n, j ≤ k.val → (w k).val ≤ n - j + 2 := by
  intro hmem w k hkj
  have hmid_gt := lemma24_mid_gt_tail hn hj3 hjn hπ
  have hk_lt := k.isLt
  by_contra hgt
  have hwk_ge : n - j + 3 ≤ (w k).val := by omega
  let midIdx : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ 2 ≤ a.val ∧ a.val < j - 1
  have hk_not_mem : k ∉ midIdx := by
    simp only [midIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
    intro _; omega
  have hcard_mid : midIdx.card = j - 3 := by
    have hsub : midIdx = Finset.univ.filter fun a : Fin n ↦ 2 ≤ a.val ∧ a.val < 2 + (j - 3) := by
      ext a; simp only [midIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub]
    exact card_filter_range_fin' n 2 (j - 3) (by omega)
  have hcard_above : ((insert k midIdx).image w).card = j - 2 := by
    rw [Finset.card_image_of_injective _ w.injective,
      Finset.card_insert_of_notMem hk_not_mem, hcard_mid]
    omega
  have hsub_hi :
      (insert k midIdx).image w ⊆ Finset.univ.filter fun y : Fin n ↦ n - j + 3 ≤ y.val := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hwk_ge
    · rw [Finset.mem_filter] at hu'
      have hlt : (w k).val < (w u).val := hmid_gt u k hu'.2.1 hu'.2.2 hkj
      omega
  have hcard_hi : (Finset.univ.filter fun y : Fin n ↦ n - j + 3 ≤ y.val).card = j - 3 := by
    rw [card_filter_ge_fin' n (n - j + 3) (by omega)]; omega
  have hle := Finset.card_le_card hsub_hi
  omega

private lemma lemma24_mid_ge {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hmem := cyclicAvoidsAtTwo_subset (cyclicAvoidsAtTwoAtThree_subset hπ)
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hmem).isFullCycle (by omega)
    ∀ k : Fin n, 2 ≤ k.val → k.val < j - 1 → n - j + 3 ≤ (w k).val := by
  intro hmem w k hk2 hkj
  obtain ⟨_, hmem2, hpos3⟩ := mem_cyclicAvoidsAtTwoAtThree.mp hπ
  obtain ⟨_, hmem', hpos2⟩ := mem_cyclicAvoidsAtTwo.mp hmem2
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    standardCycleForm_mk_zero π (mem_cyclicAvoidsFinset.mp hmem').isFullCycle (by omega)
  have htail_ge3 := lemma24_tail_ge3 hn hj3 hjn hπ
  have htail_le := lemma24_tail_le hn hj3 hjn hπ
  let tailIdx : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ j ≤ k.val
  let tailVal : Finset (Fin n) :=
    Finset.univ.filter fun y : Fin n ↦ 3 ≤ y.val ∧ y.val ≤ n - j + 2
  have hwk_lt := (w k).isLt
  by_contra hlt
  have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hk1 : k ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hk2' : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hwk0 : w k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (w.injective (h.trans hw0.symm))
  have hwk1 : w k ≠ ⟨1, by omega⟩ := fun h ↦ hk1 (w.injective (h.trans hpos2.symm))
  have hwk2 : w k ≠ ⟨2, by omega⟩ := fun h ↦ hk2' (w.injective (h.trans hpos3.symm))
  have hwk_ge3 : 3 ≤ (w k).val := by
    by_contra hlt3
    rcases (by omega : (w k).val = 0 ∨ (w k).val = 1 ∨ (w k).val = 2) with h0 | h1 | h2
    · exact hwk0 (Fin.ext h0)
    · exact hwk1 (Fin.ext h1)
    · exact hwk2 (Fin.ext h2)
  have hwk_in : w k ∈ tailVal := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk_ge3, by omega⟩
  have hk_not_tail : k ∉ tailIdx := by
    simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
  have hsub_low : (insert k tailIdx).image w ⊆ tailVal := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hwk_in
    · rw [Finset.mem_filter] at hu'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail_ge3 u hu'.2, htail_le u hu'.2⟩
  have hcard_tailIdx : tailIdx.card = n - j := card_filter_ge_fin' n j (by omega)
  have hcard_tailVal : tailVal.card = n - j := by
    have hsub : tailVal = Finset.univ.filter fun y : Fin n ↦ 3 ≤ y.val ∧ y.val < 3 + (n - j) := by
      ext y; simp only [tailVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub]; exact card_filter_range_fin' n 3 (n - j) (by omega)
  have hle := Finset.card_le_card hsub_low
  rw [Finset.card_image_of_injective _ w.injective, Finset.card_insert_of_notMem hk_not_tail,
    hcard_tailIdx, hcard_tailVal] at hle
  omega

private lemma lemma24_tail_inc {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hmem := cyclicAvoidsAtTwo_subset (cyclicAvoidsAtTwoAtThree_subset hπ)
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hmem).isFullCycle (by omega)
    ∀ a b : Fin n, j ≤ a.val → a < b → w a < w b := by
  intro hmem w a b hja hab
  obtain ⟨_, hmem2, hpos3⟩ := mem_cyclicAvoidsAtTwoAtThree.mp hπ
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)
  have hw_avoid : ∀ s : Fin n,
      (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift π _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hmid_gt := lemma24_mid_gt_tail hn hj3 hjn hπ
  have htail_ge3 := lemma24_tail_ge3 hn hj3 hjn hπ
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hab' : a.val < b.val := hab
  by_contra hnot
  have hne : w a ≠ w b := fun heq ↦ hab.ne (w.injective heq)
  have hba : w b < w a := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hshift :=
    (avoidsPattern_perm1324_iff (w * finRotate n ^ ((⟨j - 1, by omega⟩ : Fin n) : ℕ))).mp
      (hw_avoid ⟨j - 1, by omega⟩)
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨a.val - (j - 1), by omega⟩
  let p2 : Fin n := ⟨b.val - (j - 1), by omega⟩
  let p3 : Fin n := ⟨n - j + 3, by omega⟩
  apply hshift p0 p1 p2 p3
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  have hv0 : (w * finRotate n ^ ((⟨j - 1, by omega⟩ : Fin n) : ℕ)) p0 = w ⟨j - 1, by omega⟩ := by
    rw [mul_finRotate_pow_apply w ⟨j - 1, by omega⟩ p0]
    congr 1; ext; dsimp [p0]
    rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [p0]; omega)]; simp
  have hv1 : (w * finRotate n ^ ((⟨j - 1, by omega⟩ : Fin n) : ℕ)) p1 = w a := by
    rw [mul_finRotate_pow_apply w ⟨j - 1, by omega⟩ p1]
    congr 1; ext; dsimp [p1]
    rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [p1]; omega)]; dsimp [p1]; omega
  have hv2 : (w * finRotate n ^ ((⟨j - 1, by omega⟩ : Fin n) : ℕ)) p2 = w b := by
    rw [mul_finRotate_pow_apply w ⟨j - 1, by omega⟩ p2]
    congr 1; ext; dsimp [p2]
    rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [p2]; omega)]; dsimp [p2]; omega
  have hv3 : (w * finRotate n ^ ((⟨j - 1, by omega⟩ : Fin n) : ℕ)) p3 = w ⟨2, by omega⟩ := by
    rw [mul_finRotate_pow_apply w ⟨j - 1, by omega⟩ p3]
    congr 1; ext; dsimp [p3]
    rw [Fin.val_add]; dsimp [p3]
    rw [show (n - j + 3) + (j - 1) = n + 2 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : 2 < n)]
  rw [hv0, hv1, hv2, hv3, hpos3]
  refine ⟨?_, hba, hmid_gt ⟨2, by omega⟩ a (by simp) (by dsimp; omega) hja⟩
  have hge3 : 3 ≤ (w b).val := htail_ge3 b (by omega)
  exact Fin.lt_def.mpr (Nat.lt_of_lt_of_le (by decide : 2 < 3) hge3)

private lemma lemma24_tail_endpoints {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hmem := cyclicAvoidsAtTwo_subset (cyclicAvoidsAtTwoAtThree_subset hπ)
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hmem).isFullCycle (by omega)
    w ⟨j, by omega⟩ = ⟨3, by omega⟩ ∧ w ⟨n - 1, by omega⟩ = ⟨n - j + 2, by omega⟩ := by
  intro hmem w
  have htail_ge3 := lemma24_tail_ge3 hn hj3 hjn hπ
  have htail_le := lemma24_tail_le hn hj3 hjn hπ
  have htail_inc := lemma24_tail_inc hn hj3 hjn hπ
  let tailIdx : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ j ≤ k.val
  let tailVal : Finset (Fin n) :=
    Finset.univ.filter fun y : Fin n ↦ 3 ≤ y.val ∧ y.val ≤ n - j + 2
  have himg_tail : tailIdx.image w = tailVal := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail_ge3 k hk.2, htail_le k hk.2⟩
    · rw [Finset.card_image_of_injective _ w.injective, card_filter_ge_fin' n j (by omega)]
      have hsub :
          tailVal = Finset.univ.filter fun y : Fin n ↦ 3 ≤ y.val ∧ y.val < 3 + (n - j) := by
        ext y; simp only [tailVal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
      rw [hsub, card_filter_range_fin' n 3 (n - j) (by omega)]
  refine ⟨?_, ?_⟩
  · have hmem3 : (⟨3, by omega⟩ : Fin n) ∈ tailVal :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    rw [← himg_tail] at hmem3
    rcases Finset.mem_image.mp hmem3 with ⟨k, hk, hwk⟩
    rw [Finset.mem_filter] at hk
    rcases eq_or_lt_of_le hk.2 with hkj | hkj
    · have : k = ⟨j, by omega⟩ := Fin.ext hkj.symm; rw [← this]; exact hwk
    · have hlt := htail_inc ⟨j, by omega⟩ k le_rfl (Fin.mk_lt_mk.mpr hkj)
      have hge3 : 3 ≤ (w ⟨j, by omega⟩).val := htail_ge3 ⟨j, by omega⟩ le_rfl
      have hval_lt : (w ⟨j, by omega⟩).val < (w k).val := hlt
      rw [hwk] at hval_lt; dsimp at hval_lt; omega
  · have hmem_top : (⟨n - j + 2, by omega⟩ : Fin n) ∈ tailVal :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    rw [← himg_tail] at hmem_top
    rcases Finset.mem_image.mp hmem_top with ⟨k, hk, hwk⟩
    rw [Finset.mem_filter] at hk
    have hk_lt := k.isLt
    rcases eq_or_lt_of_le (by omega : k.val ≤ n - 1) with hkn | hkn
    · have : k = ⟨n - 1, by omega⟩ := Fin.ext hkn; rw [← this]; exact hwk
    · have hlt := htail_inc k ⟨n - 1, by omega⟩ hk.2 (Fin.mk_lt_mk.mpr hkn)
      have hle_top : (w ⟨n - 1, by omega⟩).val ≤ n - j + 2 :=
        htail_le ⟨n - 1, by omega⟩ (by dsimp; omega)
      have hval_lt : (w k).val < (w ⟨n - 1, by omega⟩).val := hlt
      rw [hwk] at hval_lt; dsimp at hval_lt; omega

section Lemma24

/-- **Lemma 2.4**: For `n ≥ 5` and `3 < j < n`,
`cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j = ∅`. -/
theorem cyclicAvoidsAtTwoAtThree_eq_empty {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n) :
    cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j = ∅ := by
  ext π
  simp only [Finset.notMem_empty, iff_false]
  intro hπ
  obtain ⟨_, hmem2, hpos3⟩ := mem_cyclicAvoidsAtTwoAtThree.mp hπ
  obtain ⟨_, hmem, hpos2⟩ := mem_cyclicAvoidsAtTwo.mp hmem2
  have hall := mem_cyclicAvoidsFinset.mp hmem
  have hcyc := hall.isFullCycle
  let w := π.standardCycleForm hcyc (by omega)
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := standardCycleForm_mk_zero π hcyc (by omega)
  have hmid_ge := lemma24_mid_ge hn hj3 hjn hπ
  obtain ⟨hwj_eq3, hwn_eq⟩ := lemma24_tail_endpoints hn hj3 hjn hπ
  have hpi_w : ∀ t : Fin n, π (w t) = w (finRotate n t) := fun t ↦ by
    have h := DFunLike.congr_fun (cycleFormPerm_mul_finRotate π hcyc ⟨0, by omega⟩) t
    dsimp only [w]
    simpa only [Perm.mul_apply, standardCycleForm_def] using h.symm
  obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrot_lt : ∀ k : ℕ, ∀ hk : k + 1 < n, finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
    intro k hk; subst hm_eq
    ext; exact congrArg Fin.val (finRotate_of_lt (n := m) (k := k) (by omega))
  have hrot_last : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    subst hm_eq
    ext; exact congrArg Fin.val (finRotate_last (n := m))
  have hpi0 : π ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have h := hpi_w ⟨0, by omega⟩
    rw [hw0, hrot_lt 0 (by omega)] at h
    exact h.trans hpos2
  have hpi1 : π ⟨1, by omega⟩ = w ⟨2, by omega⟩ := by
    have h := hpi_w ⟨1, by omega⟩
    rw [hpos2, hrot_lt 1 (by omega)] at h
    exact h
  have hpi2 : π ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
    have h := hpi_w ⟨j - 1, by omega⟩
    rw [hpos3, hrot_lt (j - 1) (by omega),
      show (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)] at h
    exact h.trans hwj_eq3
  have hpi_end : π ⟨n - j + 2, by omega⟩ = ⟨0, by omega⟩ := by
    have h := hpi_w ⟨n - 1, by omega⟩
    rw [hwn_eq, hrot_last, hw0] at h
    exact h
  have h2431 := (avoidsPattern_perm2431_iff π).mp hall.avoidsPattern
  apply h2431 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨n - j + 2, by omega⟩
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  rw [hpi0, hpi1, hpi2, hpi_end]
  refine ⟨Fin.mk_lt_mk.mpr Nat.zero_lt_one, Fin.mk_lt_mk.mpr (by omega), ?_⟩
  have hmid : n - j + 3 ≤ (w ⟨2, by omega⟩).val :=
    hmid_ge ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  exact Fin.lt_def.mpr (by dsimp; omega)

/-- Cardinality form of **Lemma 2.4**: for `n ≥ 5` and `3 < j < n`,
`|(cyclicAvoidsAtTwoAtThree n perm2431 perm1324 j)| = 0`. -/
theorem card_cyclicAvoidsAtTwoAtThree_eq_zero {n j : ℕ} (hn : 5 ≤ n) (hj3 : 3 < j) (hjn : j < n) :
    (cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j).card = 0 := by
  rw [cyclicAvoidsAtTwoAtThree_eq_empty hn hj3 hjn, Finset.card_empty]

end Lemma24

end Papers.arxiv_2409_17482

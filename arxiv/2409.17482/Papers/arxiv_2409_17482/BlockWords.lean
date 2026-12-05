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
# Block-Deletion and Block-Expansion Cycle Words for Lemma 2.2

Defines the block-deletion map `shrinkCycleWord` and block-expansion map `expandCycleWord`
supporting `Lemma 2.2` of Pan (`arXiv:2409.17482v1`), establishes the exact
tail formula on $\mathcal{A}^\circ_n(2431; 1324)|_2^j$ (`val_tail_eq_of_mem_atTwo`), and proves
that `expandCycleWord` preserves avoidance of `1324` across all cyclic shifts.

## Main declarations

- `Papers.arxiv_2409_17482.shrinkCycleWord`: block deletion mapping
  `(0, c_2, ..., c_{j-1}, 1, 2, ..., m)` (`m = n - j + 1`) to `(0, c_2 - m, ..., c_{j-1} - m)`.
- `Papers.arxiv_2409_17482.expandCycleWord`: inverse block expansion embedding
  `Perm (Fin (j - 1))` (fixing `0`) into `Perm (Fin n)`.
- `Papers.arxiv_2409_17482.val_tail_eq_of_mem_atTwo`: Fact 2.1 consequence giving the exact tail
  `w k = k - (j - 1) + 1` for `j ≤ k`.
- `Papers.arxiv_2409_17482.expandCycleWord_avoids_perm1324`: `expandCycleWord` preserves
  `1324`-avoidance across all cyclic shifts.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Section 2 (Lemma 2.2 `\label{pan2-1}`, block word construction and cyclic `1324`-avoidance).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

section ShrinkAndExpand

/-- Block-deletion word map for Lemma 2.2 (`n ≥ 4`, `3 ≤ j ≤ n`, `m = n - j + 1`):
maps `w : Perm (Fin n)` with `w 0 = 0` and `w t ≥ m + 1` for `1 ≤ t < j - 1` to
`u : Perm (Fin (j - 1))` given by `u 0 = 0` and `u t = w t - m` for `1 ≤ t < j - 1`. -/
noncomputable def shrinkCycleWord {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (w : Perm (Fin n)) (_hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hge : ∀ t : Fin n, 1 ≤ t.val → t.val < j - 1 → n - j + 2 ≤ (w t).val) :
    Perm (Fin (j - 1)) :=
  let m : ℕ := n - j + 1
  have hlt_j : ∀ t : Fin (j - 1),
      (if t.val = 0 then 0 else (w ⟨t.val, by have := t.isLt; omega⟩).val - m) < j - 1 := by
    intro t
    have ht_lt := t.isLt
    split_ifs with h0
    · omega
    · have hw_lt := (w ⟨t.val, by omega⟩).isLt
      have hw_ge := hge ⟨t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      omega
  have hbij : Function.Bijective (fun t : Fin (j - 1) ↦
      (⟨if t.val = 0 then 0 else (w ⟨t.val, by have := t.isLt; omega⟩).val - m,
        hlt_j t⟩ : Fin (j - 1))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun t₁ t₂ heq ↦ ?_, rfl⟩
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    have hval := congrArg Fin.val heq
    dsimp only at hval
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · have hw2 := hge ⟨t₂.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp only [h1, ↓reduceIte, h2] at hval; omega
    · have hw1 := hge ⟨t₁.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp only [h1, ↓reduceIte, h2] at hval; omega
    · simp only [h1, ↓reduceIte, h2] at hval
      have hw1 := hge ⟨t₁.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hw2 := hge ⟨t₂.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hweq : w ⟨t₁.val, by omega⟩ = w ⟨t₂.val, by omega⟩ := Fin.ext (by dsimp at *; omega)
      have hinj := congrArg Fin.val (w.injective hweq)
      dsimp at hinj; exact Fin.ext hinj
  Equiv.ofBijective _ hbij

/-- `shrinkCycleWord` fixes `0`. -/
theorem shrinkCycleWord_zero {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hge : ∀ t : Fin n, 1 ≤ t.val → t.val < j - 1 → n - j + 2 ≤ (w t).val) :
    shrinkCycleWord hj hjn w hw0 hge ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [shrinkCycleWord]

/-- For `0 < t`, `(shrinkCycleWord hj hjn w hw0 hge t).val = (w t).val - (n - j + 1)`. -/
theorem shrinkCycleWord_pos {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hge : ∀ t : Fin n, 1 ≤ t.val → t.val < j - 1 → n - j + 2 ≤ (w t).val)
    (t : Fin (j - 1)) (ht : 0 < t.val) :
    (shrinkCycleWord hj hjn w hw0 hge t).val =
      (w ⟨t.val, by have := t.isLt; omega⟩).val - (n - j + 1) := by
  have hne : t.val ≠ 0 := by omega
  simp [shrinkCycleWord, hne]

/-- Inverse standard cycle form word for Lemma 2.2: embeds `u : Perm (Fin (j - 1))` with
`u 0 = 0` into `Perm (Fin n)` by `0 ↦ 0`, `t ↦ u t + m` (`1 ≤ t < j - 1`), `j - 1 ↦ 1`,
`t ↦ t - (j - 1) + 1` (`j ≤ t < n`). -/
noncomputable def expandCycleWord {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) : Perm (Fin n) :=
  let m : ℕ := n - j + 1
  let f : Fin n → ℕ := fun t ↦
    if t.val = 0 then 0
    else if h : t.val < j - 1 then (u ⟨t.val, h⟩).val + m
    else if t.val = j - 1 then 1
    else t.val - (j - 1) + 1
  have hf_lt : ∀ t : Fin n, f t < n := by
    intro t
    have ht := t.isLt
    dsimp only [f]
    split_ifs with h0 hlt heq
    · omega
    · have hu_lt := (u ⟨t.val, hlt⟩).isLt; omega
    · omega
    · omega
  have hu_pos : ∀ x : Fin (j - 1), 0 < x.val → 1 ≤ (u x).val := fun x hx ↦ by
    by_contra h0
    have hx0 : u x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hinv := congrArg Fin.val (u.injective (hx0.trans hu0.symm))
    dsimp at hinv; omega
  have hbij : Function.Bijective (fun t : Fin n ↦ (⟨f t, hf_lt t⟩ : Fin n)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun t₁ t₂ heq ↦ ?_, rfl⟩
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    by_cases h10 : t₁.val = 0 <;> by_cases h20 : t₂.val = 0
    · exact Fin.ext (h10.trans h20.symm)
    · rw [ite_eq_left h10, ite_eq_right h20] at hval
      by_cases h2lt : t₂.val < j - 1
      · rw [dite_eq_left h2lt] at hval
        dsimp [m] at hval; have := hu_pos ⟨t₂.val, h2lt⟩ (by dsimp; omega); omega
      · rw [dite_eq_right h2lt] at hval; split_ifs at hval
    · rw [ite_eq_right h10, ite_eq_left h20] at hval
      by_cases h1lt : t₁.val < j - 1
      · rw [dite_eq_left h1lt] at hval
        dsimp [m] at hval; have := hu_pos ⟨t₁.val, h1lt⟩ (by dsimp; omega); omega
      · rw [dite_eq_right h1lt] at hval; split_ifs at hval
    · rw [ite_eq_right h10, ite_eq_right h20] at hval
      by_cases h1lt : t₁.val < j - 1 <;> by_cases h2lt : t₂.val < j - 1
      · rw [dite_eq_left h1lt, dite_eq_left h2lt] at hval
        dsimp [m] at hval
        have hueq : u ⟨t₁.val, h1lt⟩ = u ⟨t₂.val, h2lt⟩ := Fin.ext (by omega)
        have hinj := congrArg Fin.val (u.injective hueq)
        exact Fin.ext hinj
      · rw [dite_eq_left h1lt, dite_eq_right h2lt] at hval
        dsimp [m] at hval; have := hu_pos ⟨t₁.val, h1lt⟩ (by dsimp; omega)
        split_ifs at hval <;> omega
      · rw [dite_eq_right h1lt, dite_eq_left h2lt] at hval
        dsimp [m] at hval; have := hu_pos ⟨t₂.val, h2lt⟩ (by dsimp; omega)
        split_ifs at hval <;> omega
      · rw [dite_eq_right h1lt, dite_eq_right h2lt] at hval
        split_ifs at hval <;> exact Fin.ext (by omega)
  Equiv.ofBijective _ hbij

/-- `expandCycleWord` fixes `0`. -/
theorem expandCycleWord_zero {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    expandCycleWord hj hjn u hu0 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [expandCycleWord]

/-- On `1 ≤ t < j - 1`, `expandCycleWord` shifts values of `u` up by `n - j + 1`. -/
theorem expandCycleWord_lt {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (t : Fin (j - 1)) (ht : 0 < t.val) :
    expandCycleWord hj hjn u hu0 ⟨t.val, by have := t.isLt; omega⟩ =
      ⟨(u t).val + (n - j + 1), by have := (u t).isLt; omega⟩ := by
  have ht_lt := t.isLt
  have hne0 : t.val ≠ 0 := by omega
  ext; simp [expandCycleWord, hne0, ht_lt]

/-- `expandCycleWord` maps `j - 1` to `1`. -/
theorem expandCycleWord_pred {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    expandCycleWord hj hjn u hu0 ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := by
  have hne0 : j - 1 ≠ 0 := by omega
  ext; simp [expandCycleWord, hne0]

/-- On `j ≤ t`, `expandCycleWord` places `t - (j - 1) + 1`. -/
theorem expandCycleWord_tail {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (t : Fin n) (ht : j ≤ t.val) :
    expandCycleWord hj hjn u hu0 t = ⟨t.val - (j - 1) + 1, by have := t.isLt; omega⟩ := by
  have ht_lt := t.isLt
  have hne0 : t.val ≠ 0 := by omega
  have hnotlt : ¬ (t.val < j - 1) := by omega
  have hneeq : t.val ≠ j - 1 := by omega
  ext; simp [expandCycleWord, hne0, hnotlt, hneeq]

end ShrinkAndExpand

section TailCharacterization

/-- Helper for Fact 2.1 tail values: when `w` is a member of `cyclicAvoidsAtTwo n 2431 1324 j`
with `3 ≤ j ≤ n`, `w k = k - (j - 1) + 1` for all `j ≤ k.val`. -/
theorem val_tail_eq_of_mem_atTwo {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
    let w := π.standardCycleForm hcyc (by omega)
    (∀ k : Fin n, 1 ≤ k.val → k.val < j - 1 → n - j + 2 ≤ (w k).val) ∧
      (∀ k : Fin n, j ≤ k.val → (w k).val = k.val - (j - 1) + 1) := by
  obtain ⟨_, hmem, hpos⟩ := mem_cyclicAvoidsAtTwo.mp hπ
  have hfact := fact_cyclicAvoids2431_1324_block_split (by omega) (by omega) hjn hmem hpos
  rcases hfact with ⟨_, _, hbefore, hafter_range, hafter_inc⟩
  have hcyc := (mem_cyclicAvoidsFinset.mp hmem).isFullCycle
  let w := π.standardCycleForm hcyc (by omega)
  have hc2_ne : w ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := fun h ↦ by
    have hinj := congrArg Fin.val (w.injective (h.trans hpos.symm))
    dsimp at hinj; omega
  have hafter_inc' := hafter_inc hc2_ne
  refine ⟨hbefore, fun k hkj ↦ ?_⟩
  let belowIdx : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ i.val < k.val
  let belowVal : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val < (w k).val
  have hsub : belowIdx.image w ⊆ belowVal := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, (hafter_range i hi.2.1).1, ?_⟩
    exact hafter_inc' i k hi.2.1 (Fin.mk_lt_mk.mpr hi.2.2)
  have hsub_rev : belowVal ⊆ belowIdx.image w := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hwk_le := (hafter_range k hkj).2
    have hwy_le : y.val ≤ n - j + 1 := by
      have hylt : y.val < (w k).val := hy.2.2
      dsimp only [w] at hylt; omega
    have hk_ne : w.symm y ≠ ⟨0, by omega⟩ := fun h ↦ by
      have hw0 := standardCycleForm_mk_zero π hcyc (by omega)
      have h0 : y = ⟨0, by omega⟩ := by rw [← w.apply_symm_apply y, h, hw0]
      have : y.val = 0 := congrArg Fin.val h0
      have : 2 ≤ y.val := hy.2.1; omega
    have hk_ne1 : w.symm y ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
      have h1 : y = ⟨1, by omega⟩ := by rw [← w.apply_symm_apply y, h, hpos]
      have : y.val = 1 := congrArg Fin.val h1
      have : 2 ≤ y.val := hy.2.1; omega
    have hidx_lt : (w.symm y).val < n := (w.symm y).isLt
    have hidx_ge : j ≤ (w.symm y).val := by
      by_contra hlt_j
      have hidx_ge1 : 1 ≤ (w.symm y).val := by
        rcases Nat.eq_zero_or_pos (w.symm y).val with h0 | hpos'
        · exact absurd (Fin.ext h0) hk_ne
        · exact hpos'
      have hidx_lt' : (w.symm y).val < j - 1 := by
        rcases eq_or_lt_of_le (by omega : (w.symm y).val ≤ j - 1) with heq | hlt
        · exact absurd (Fin.ext heq) hk_ne1
        · exact hlt
      have hbig : n - j + 2 ≤ (w (w.symm y)).val := hbefore (w.symm y) hidx_ge1 hidx_lt'
      rw [w.apply_symm_apply y] at hbig; omega
    have hidx_lt_k : (w.symm y).val < k.val := by
      by_contra hle_k
      rcases eq_or_lt_of_le (by omega : k.val ≤ (w.symm y).val) with heq | hgt_k
      · have : w.symm y = k := Fin.ext heq.symm
        have hy_eq : y = w k := by rw [← w.apply_symm_apply y, this]
        have : y.val = (w k).val := congrArg Fin.val hy_eq
        have : y.val < (w k).val := hy.2.2; omega
      · have hlt := hafter_inc' k (w.symm y) hkj (Fin.mk_lt_mk.mpr hgt_k)
        rw [w.apply_symm_apply y] at hlt
        have : (w k).val < y.val := hlt
        have : y.val < (w k).val := hy.2.2; omega
    exact Finset.mem_image.mpr
      ⟨w.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_ge, hidx_lt_k⟩,
        w.apply_symm_apply y⟩
  have heq_set : belowIdx.image w = belowVal := Finset.Subset.antisymm hsub hsub_rev
  have hcard_eq : belowIdx.card = belowVal.card := by
    rw [← Finset.card_image_of_injective belowIdx w.injective, heq_set]
  have hcard_idx : belowIdx.card = k.val - j := by
    rw [← Fintype.card_coe]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin (k.val - j))
    exact
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val - j, by have := (Finset.mem_filter.mp hi).2; omega⟩
        invFun := fun t ↦
          ⟨⟨j + t.val, by have := k.isLt; have := t.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := t.isLt; exact ⟨Nat.le_add_right j t.val, by dsimp; omega⟩⟩⟩
        left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
          have := (Finset.mem_filter.mp hi).2; dsimp; omega))
        right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  have hwk_ge2 := (hafter_range k hkj).1
  have hwk_lt := (w k).isLt
  have hcard_val : belowVal.card = (w k).val - 2 := by
    rw [← Fintype.card_coe]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin ((w k).val - 2))
    exact
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y.val - 2, by have := (Finset.mem_filter.mp hy).2; omega⟩
        invFun := fun t ↦
          ⟨⟨2 + t.val, by have := t.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := t.isLt; exact ⟨Nat.le_add_right 2 t.val, by dsimp; omega⟩⟩⟩
        left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Fin.ext (by
          have := (Finset.mem_filter.mp hy).2; dsimp; omega))
        right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  rw [hcard_idx, hcard_val] at hcard_eq
  dsimp only [w] at hcard_eq
  omega

end TailCharacterization

section ExpandAvoids1324

private lemma fin_val_add_eq {n : ℕ} (a s : Fin n) (h : a.val + s.val < n) :
    (a + s).val = a.val + s.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt h]

private lemma fin_val_add_wrap {n : ℕ} (a s : Fin n) (h : n ≤ a.val + s.val) :
    (a + s).val = a.val + s.val - n := by
  have := a.isLt; have := s.isLt
  rw [Fin.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

private lemma expandCycleWord_tail_val {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (p : Fin n) (hp : j - 1 ≤ p.val) :
    (expandCycleWord hj hjn u hu0 p).val = p.val - (j - 1) + 1 := by
  rcases eq_or_lt_of_le hp with heq | hgt
  · have hp_eq : p = ⟨j - 1, by omega⟩ := Fin.ext heq.symm
    rw [hp_eq, expandCycleWord_pred hj hjn u hu0]; dsimp; omega
  · rw [expandCycleWord_tail hj hjn u hu0 p (by omega)]

private lemma expandCycleWord_head_val {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (p : Fin n) (hp1 : 1 ≤ p.val) (hplt : p.val < j - 1) :
    n - j + 2 ≤ (expandCycleWord hj hjn u hu0 p).val ∧
      (expandCycleWord hj hjn u hu0 p).val =
        (u ⟨p.val, hplt⟩).val + (n - j + 1) := by
  have hpeq : p = ⟨(⟨p.val, hplt⟩ : Fin (j - 1)).val, by omega⟩ := Fin.ext rfl
  have he := expandCycleWord_lt hj hjn u hu0 ⟨p.val, hplt⟩ (by dsimp; omega)
  have hval : (expandCycleWord hj hjn u hu0 p).val = (u ⟨p.val, hplt⟩).val + (n - j + 1) := by
    rw [← hpeq] at he; exact congrArg Fin.val he
  have hu_pos : 1 ≤ (u ⟨p.val, hplt⟩).val := by
    by_contra h0
    have hu_zero : u ⟨p.val, hplt⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have := congrArg Fin.val (u.injective (hu_zero.trans hu0.symm))
    dsimp at this; omega
  exact ⟨by omega, hval⟩

private lemma expandCycleWord_avoids_1324_tail_case {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j)
    (hjn : j ≤ n) (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324)
    (s a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx_tail : j - 1 ≤ (a + s).val)
    (h1 : (expandCycleWord hj hjn u hu0 (a + s)).val <
      (expandCycleWord hj hjn u hu0 (c + s)).val)
    (h2 : (expandCycleWord hj hjn u hu0 (c + s)).val <
      (expandCycleWord hj hjn u hu0 (b + s)).val)
    (h3 : (expandCycleWord hj hjn u hu0 (b + s)).val <
      (expandCycleWord hj hjn u hu0 (d + s)).val) : False := by
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
  have hxs_lt := (a + s).isLt; have hys_lt := (b + s).isLt
  have hzs_lt := (c + s).isLt; have hts_lt := (d + s).isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hcd_v : c.val < d.val := hcd
  have hw0_val : ∀ p : Fin n, p.val = 0 → (expandCycleWord hj hjn u hu0 p).val = 0 := fun p hp ↦ by
    have : p = ⟨0, by omega⟩ := Fin.ext hp
    rw [this, expandCycleWord_zero hj hjn u hu0]
  have hx_val := expandCycleWord_tail_val hj hjn u hu0 (a + s) hx_tail
  have hy_ne0 : (b + s).val ≠ 0 := fun h0 ↦ by rw [hw0_val (b + s) h0] at h2; omega
  have hz_ne0 : (c + s).val ≠ 0 := fun h0 ↦ by rw [hw0_val (c + s) h0] at h1; omega
  have ht_ne0 : (d + s).val ≠ 0 := fun h0 ↦ by rw [hw0_val (d + s) h0] at h3; omega
  have hx_nowrap : a.val + s.val < n := by
    by_contra hwrap
    have hx_eq := fin_val_add_wrap a s (by omega)
    have hy_eq := fin_val_add_wrap b s (by omega)
    have hz_eq := fin_val_add_wrap c s (by omega)
    have hwy := expandCycleWord_tail_val hj hjn u hu0 (b + s) (by omega)
    have hwz := expandCycleWord_tail_val hj hjn u hu0 (c + s) (by omega)
    omega
  have hx_eq := fin_val_add_eq a s hx_nowrap
  have hy_wrap : n ≤ b.val + s.val := by
    by_contra hnow
    have hy_eq := fin_val_add_eq b s (by omega)
    have hwy := expandCycleWord_tail_val hj hjn u hu0 (b + s) (by omega)
    have hz_tail : j - 1 ≤ (c + s).val := by
      by_contra hlt
      have hwz := (expandCycleWord_head_val hj hjn u hu0 (c + s)
        (Nat.pos_of_ne_zero hz_ne0) (by omega)).1
      omega
    have hwz := expandCycleWord_tail_val hj hjn u hu0 (c + s) hz_tail
    have hz_wrap : n ≤ c.val + s.val := by
      by_contra hnowz
      have hz_eq := fin_val_add_eq c s (by omega)
      omega
    have hz_eq := fin_val_add_wrap c s hz_wrap
    omega
  have hy_eq := fin_val_add_wrap b s hy_wrap
  have hz_eq := fin_val_add_wrap c s (by omega)
  have ht_eq := fin_val_add_wrap d s (by omega)
  have ht_head : (d + s).val < j - 1 := by
    by_contra htail_t
    have hwt := expandCycleWord_tail_val hj hjn u hu0 (d + s) (by omega)
    by_cases hy_head : (b + s).val < j - 1
    · have hwy := (expandCycleWord_head_val hj hjn u hu0 (b + s)
        (Nat.pos_of_ne_zero hy_ne0) hy_head).1
      omega
    · have hwy := expandCycleWord_tail_val hj hjn u hu0 (b + s) (by omega)
      have hwz := expandCycleWord_tail_val hj hjn u hu0 (c + s) (by omega); omega
  have hy_head : (b + s).val < j - 1 := by omega
  have hz_head : (c + s).val < j - 1 := by omega
  have hwy := (expandCycleWord_head_val hj hjn u hu0 (b + s)
    (Nat.pos_of_ne_zero hy_ne0) hy_head).2
  have hwz := (expandCycleWord_head_val hj hjn u hu0 (c + s)
    (Nat.pos_of_ne_zero hz_ne0) hz_head).2
  have hwt := (expandCycleWord_head_val hj hjn u hu0 (d + s)
    (Nat.pos_of_ne_zero ht_ne0) ht_head).2
  have hu0_avoid := (avoidsPattern_perm1324_iff u).mp (by simpa using hu_avoid ⟨0, by omega⟩)
  apply hu0_avoid ⟨0, by omega⟩ ⟨(b + s).val, hy_head⟩ ⟨(c + s).val, hz_head⟩
    ⟨(d + s).val, ht_head⟩ (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨Fin.lt_def.mpr ?_, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  change (u ⟨0, by omega⟩).val < (u ⟨(c + s).val, hz_head⟩).val
  rw [hu0]
  by_contra h0
  have hu_z0 : u ⟨(c + s).val, hz_head⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp at h0 ⊢; omega)
  have := congrArg Fin.val (u.injective (hu_z0.trans hu0.symm))
  dsimp at this; omega

private lemma expandCycleWord_avoids_1324_head_case {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j)
    (hjn : j ≤ n) (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324)
    (s a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx_head : (a + s).val < j - 1) (hwy_head : (b + s).val < j - 1)
    (hwz_head : (c + s).val < j - 1) (hwt_head : (d + s).val < j - 1)
    (h1 : (expandCycleWord hj hjn u hu0 (a + s)).val <
      (expandCycleWord hj hjn u hu0 (c + s)).val)
    (h2 : (expandCycleWord hj hjn u hu0 (c + s)).val <
      (expandCycleWord hj hjn u hu0 (b + s)).val)
    (h3 : (expandCycleWord hj hjn u hu0 (b + s)).val <
      (expandCycleWord hj hjn u hu0 (d + s)).val) : False := by
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hcd_v : c.val < d.val := hcd
  have hw0_val : ∀ p : Fin n, p.val = 0 → (expandCycleWord hj hjn u hu0 p).val = 0 := fun p hp ↦ by
    have : p = ⟨0, by omega⟩ := Fin.ext hp
    rw [this, expandCycleWord_zero hj hjn u hu0]
  have hwu_val : ∀ (p : Fin n) (hp : p.val < j - 1),
      (p.val = 0 ∧ (expandCycleWord hj hjn u hu0 p).val = 0 ∧
        (u ⟨p.val, hp⟩).val = 0) ∨
      (1 ≤ p.val ∧ (expandCycleWord hj hjn u hu0 p).val =
        (u ⟨p.val, hp⟩).val + (n - j + 1)) := by
    intro p hp
    rcases Nat.eq_zero_or_pos p.val with h0 | hpos
    · left
      have hp0 : (⟨p.val, hp⟩ : Fin (j - 1)) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hp0, hu0]; exact ⟨h0, hw0_val p h0, rfl⟩
    · right; exact ⟨hpos, (expandCycleWord_head_val hj hjn u hu0 p hpos hp).2⟩
  have hu_lt_iff : ∀ p q : Fin n, ∀ hp : p.val < j - 1, ∀ hq : q.val < j - 1,
      (expandCycleWord hj hjn u hu0 p).val < (expandCycleWord hj hjn u hu0 q).val →
      u ⟨p.val, hp⟩ < u ⟨q.val, hq⟩ := by
    intro p q hp hq hlt
    rw [Fin.lt_def]
    rcases hwu_val p hp with ⟨_, hwp, hup⟩ | ⟨_, hwp⟩ <;>
    rcases hwu_val q hq with ⟨_, hwq, huq⟩ | ⟨_, hwq⟩
    · omega
    · have hupos : 0 < (u ⟨q.val, hq⟩).val := by
        by_contra h0
        have : u ⟨q.val, hq⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have := congrArg Fin.val (u.injective (this.trans hu0.symm))
        dsimp at this; omega
      omega
    · omega
    · omega
  by_cases hsame : (d.val + s.val < n) ∨ (n ≤ a.val + s.val)
  · have hxyzt : (a + s).val < (b + s).val ∧ (b + s).val < (c + s).val ∧
        (c + s).val < (d + s).val := by
      rcases hsame with hlt | hge
      · have hx_e := fin_val_add_eq a s (by omega)
        have hy_e := fin_val_add_eq b s (by omega)
        have hz_e := fin_val_add_eq c s (by omega)
        have ht_e := fin_val_add_eq d s (by omega)
        omega
      · have hx_e := fin_val_add_wrap a s hge
        have hy_e := fin_val_add_wrap b s (by omega)
        have hz_e := fin_val_add_wrap c s (by omega)
        have ht_e := fin_val_add_wrap d s (by omega)
        omega
    have hu0_avoid := (avoidsPattern_perm1324_iff (u * finRotate (j - 1) ^ 0)).mp
      (hu_avoid ⟨0, by omega⟩)
    apply hu0_avoid ⟨(a + s).val, hx_head⟩ ⟨(b + s).val, hwy_head⟩
      ⟨(c + s).val, hwz_head⟩ ⟨(d + s).val, hwt_head⟩
      (Fin.mk_lt_mk.mpr hxyzt.1) (Fin.mk_lt_mk.mpr hxyzt.2.1) (Fin.mk_lt_mk.mpr hxyzt.2.2)
    simp only [pow_zero, mul_one]
    exact ⟨hu_lt_iff (a + s) (c + s) hx_head hwz_head h1,
      hu_lt_iff (c + s) (b + s) hwz_head hwy_head h2,
      hu_lt_iff (b + s) (d + s) hwy_head hwt_head h3⟩
  · have ha_now : a.val + s.val < n := by omega
    have hx_eq := fin_val_add_eq a s ha_now
    have hs_lt : s.val < j - 1 := by omega
    have : NeZero (j - 1) := ⟨by omega⟩
    let s' : Fin (j - 1) := ⟨s.val, hs_lt⟩
    let x' : Fin (j - 1) := ⟨(a + s).val, hx_head⟩ - s'
    let y' : Fin (j - 1) := ⟨(b + s).val, hwy_head⟩ - s'
    let z' : Fin (j - 1) := ⟨(c + s).val, hwz_head⟩ - s'
    let t' : Fin (j - 1) := ⟨(d + s).val, hwt_head⟩ - s'
    have hsub_val : ∀ p : Fin n, ∀ hp : p.val < j - 1, ∀ q : Fin n, p = q + s →
        ((q.val + s.val < n → ((⟨p.val, hp⟩ - s' : Fin (j - 1))).val = q.val) ∧
         (n ≤ q.val + s.val → ((⟨p.val, hp⟩ - s' : Fin (j - 1))).val =
           (j - 1 + q.val) - n)) := by
      intro p hp q hpq
      have hq_lt := q.isLt
      constructor
      · intro hnow
        have hpv : p.val = q.val + s.val := by rw [hpq, fin_val_add_eq q s hnow]
        have heq : (⟨p.val, hp⟩ - s' : Fin (j - 1)) = ⟨q.val, by omega⟩ :=
          sub_eq_iff_eq_add.mpr (Fin.ext (by
            rw [Fin.val_add]; dsimp [s']; rw [Nat.mod_eq_of_lt (by omega)]; exact hpv))
        exact congrArg Fin.val heq
      · intro hwrap
        have hpv : p.val = q.val + s.val - n := by rw [hpq, fin_val_add_wrap q s hwrap]
        have heq : (⟨p.val, hp⟩ - s' : Fin (j - 1)) = ⟨(j - 1 + q.val) - n, by omega⟩ :=
          sub_eq_iff_eq_add.mpr (Fin.ext (by
            dsimp [s']; rw [Fin.val_add, show ((j - 1 + q.val) - n) + s.val =
              (j - 1) + (q.val + s.val - n) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]; exact hpv))
        exact congrArg Fin.val heq
    have hlt_sub : ∀ p₁ p₂ : Fin n, ∀ hp₁ : p₁.val < j - 1, ∀ hp₂ : p₂.val < j - 1,
        ∀ q₁ q₂ : Fin n, p₁ = q₁ + s → p₂ = q₂ + s → q₁.val < q₂.val →
        (⟨p₁.val, hp₁⟩ - s' : Fin (j - 1)) < (⟨p₂.val, hp₂⟩ - s' : Fin (j - 1)) := by
      intro p₁ p₂ hp₁ hp₂ q₁ q₂ h₁ h₂ hq12
      rw [Fin.lt_def]
      have h1' := hsub_val p₁ hp₁ q₁ h₁
      have h2' := hsub_val p₂ hp₂ q₂ h₂
      have hq1_lt := q₁.isLt; have hq2_lt := q₂.isLt
      by_cases hw1 : q₁.val + s.val < n <;> by_cases hw2 : q₂.val + s.val < n
      · rw [h1'.1 hw1, h2'.1 hw2]; exact hq12
      · rw [h1'.1 hw1, h2'.2 (by omega)]
        have hp1v : p₁.val = q₁.val + s.val := by rw [h₁, fin_val_add_eq q₁ s hw1]
        omega
      · omega
      · rw [h1'.2 (by omega), h2'.2 (by omega)]
        omega
    have hus := (avoidsPattern_perm1324_iff (u * finRotate (j - 1) ^ (s' : ℕ))).mp (hu_avoid s')
    apply hus x' y' z' t'
      (hlt_sub (a + s) (b + s) hx_head hwy_head a b rfl rfl hab_v)
      (hlt_sub (b + s) (c + s) hwy_head hwz_head b c rfl rfl hbc_v)
      (hlt_sub (c + s) (d + s) hwz_head hwt_head c d rfl rfl hcd_v)
    simp only [mul_finRotate_pow_apply]
    have hcancel : ∀ p : Fin (j - 1), (p - s') + s' = p := fun p ↦ sub_add_cancel p s'
    rw [hcancel, hcancel, hcancel, hcancel]
    exact ⟨hu_lt_iff (a + s) (c + s) hx_head hwz_head h1,
      hu_lt_iff (c + s) (b + s) hwz_head hwy_head h2,
      hu_lt_iff (b + s) (d + s) hwy_head hwt_head h3⟩

/-- Helper showing that if `u : Perm (Fin (j - 1))` avoids `1324` across all cyclic shifts,
then `w = expandCycleWord hj hjn u hu0` avoids `1324` across all cyclic shifts. -/
theorem expandCycleWord_avoids_perm1324 {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :
    let w := expandCycleWord hj hjn u hu0
    ∀ s : Fin n, (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := by
  intro w s
  rw [avoidsPattern_perm1324_iff]
  intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
  simp only [mul_finRotate_pow_apply] at h1 h2 h3
  have hw0_val : ∀ p : Fin n, p.val = 0 → (expandCycleWord hj hjn u hu0 p).val = 0 := fun p hp ↦ by
    have : p = ⟨0, by omega⟩ := Fin.ext hp
    rw [this, expandCycleWord_zero hj hjn u hu0]
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hcd_v : c.val < d.val := hcd
  have hxs_lt := (a + s).isLt; have hys_lt := (b + s).isLt
  have hzs_lt := (c + s).isLt; have hts_lt := (d + s).isLt
  have h1' : (expandCycleWord hj hjn u hu0 (a + s)).val <
      (expandCycleWord hj hjn u hu0 (c + s)).val := h1
  have h2' : (expandCycleWord hj hjn u hu0 (c + s)).val <
      (expandCycleWord hj hjn u hu0 (b + s)).val := h2
  have h3' : (expandCycleWord hj hjn u hu0 (b + s)).val <
      (expandCycleWord hj hjn u hu0 (d + s)).val := h3
  by_cases hx_tail : j - 1 ≤ (a + s).val
  · exact expandCycleWord_avoids_1324_tail_case hn hj hjn u hu0 hu_avoid s a b c d
      hab hbc hcd hx_tail h1' h2' h3'
  · have hx_head : (a + s).val < j - 1 := by omega
    have hwy_head : (b + s).val < j - 1 := by
      by_contra hy_tail
      have hwy := expandCycleWord_tail_val hj hjn u hu0 (b + s) (by omega)
      by_cases hx0 : (a + s).val = 0
      · have hx_nowrap : a.val + s.val < n := by
          by_contra hwrap
          have hx_eq := fin_val_add_wrap a s (by omega)
          have hy_eq := fin_val_add_wrap b s (by omega)
          have hz_eq := fin_val_add_wrap c s (by omega)
          have hwz := expandCycleWord_tail_val hj hjn u hu0 (c + s) (by omega)
          omega
        have hx_eq := fin_val_add_eq a s hx_nowrap
        have hs0 : s.val = 0 := by omega
        have hy_eq : (b + s).val = b.val := by
          rw [Fin.val_add, hs0, add_zero, Nat.mod_eq_of_lt hb_lt]
        have hz_eq : (c + s).val = c.val := by
          rw [Fin.val_add, hs0, add_zero, Nat.mod_eq_of_lt hc_lt]
        have hwz := expandCycleWord_tail_val hj hjn u hu0 (c + s) (by omega)
        omega
      · have hwx := (expandCycleWord_head_val hj hjn u hu0 (a + s)
          (Nat.pos_of_ne_zero hx0) hx_head).1
        omega
    have hwz_head : (c + s).val < j - 1 := by
      by_contra hz_tail
      have hwy_ge : 1 ≤ (b + s).val := by
        by_contra hy0
        have hy0' : (b + s).val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hy0)
        rw [hw0_val (b + s) hy0'] at h2'; omega
      have hwy := (expandCycleWord_head_val hj hjn u hu0 (b + s) hwy_ge hwy_head).1
      by_cases hz0 : (c + s).val = 0
      · rw [hw0_val (c + s) hz0] at h2'; omega
      · by_cases hx0 : (a + s).val = 0
        · have hx_nowrap : a.val + s.val < n := by
            by_contra hwrap
            have hx_eq := fin_val_add_wrap a s (by omega)
            have ht_eq := fin_val_add_wrap d s (by omega)
            have hz_eq := fin_val_add_wrap c s (by omega)
            have hwt := expandCycleWord_tail_val hj hjn u hu0 (d + s) (by omega)
            omega
          have hx_eq := fin_val_add_eq a s hx_nowrap
          have hs0 : s.val = 0 := by omega
          have hz_eq : (c + s).val = c.val := by
            rw [Fin.val_add, hs0, add_zero, Nat.mod_eq_of_lt hc_lt]
          have ht_eq : (d + s).val = d.val := by
            rw [Fin.val_add, hs0, add_zero, Nat.mod_eq_of_lt hd_lt]
          have hwt := expandCycleWord_tail_val hj hjn u hu0 (d + s) (by omega)
          omega
        · have hwx := (expandCycleWord_head_val hj hjn u hu0 (a + s)
            (Nat.pos_of_ne_zero hx0) hx_head).1
          have hwz := expandCycleWord_tail_val hj hjn u hu0 (c + s) (by omega)
          omega
    have hwt_head : (d + s).val < j - 1 := by
      by_contra ht_tail
      have hwy_ge : 1 ≤ (b + s).val := by
        by_contra hy0
        have hy0' : (b + s).val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hy0)
        rw [hw0_val (b + s) hy0'] at h2'; omega
      have hwy := (expandCycleWord_head_val hj hjn u hu0 (b + s) hwy_ge hwy_head).1
      have hwt := expandCycleWord_tail_val hj hjn u hu0 (d + s) (by omega)
      omega
    exact expandCycleWord_avoids_1324_head_case hn hj hjn u hu0 hu_avoid s a b c d
      hab hbc hcd hx_head hwy_head hwz_head hwt_head h1' h2' h3'

end ExpandAvoids1324

end Papers.arxiv_2409_17482

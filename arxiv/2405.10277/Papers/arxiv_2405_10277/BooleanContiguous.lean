module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10277.DownClosedGrid

/-!
# Contiguous Subsets of the Boolean Cube

Formalizes Section 4.1 (`Lem:number of small HW` and
`lem:first k strings-low hamming weight-binary case`) of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`).

## Main results

* `card_weightLe_le_cubeLexInit_of_isContiguous`: every contiguous `k`-set `S ⊆ {0, 1}^n` has
  `|S_{≤ d}| ≤ |M_2^n(k)_{≤ d}|` (`Lem:number of small HW`).
* `card_weightLe_le_weightLt_cubeLexInit_of_disjoint`: every contiguous `k`-set disjoint from
  `M_2^n(k)` has `|S_{≤ d}| ≤ |M_2^n(k)_{< d}|`
  (`lem:first k strings-low hamming weight-binary case`).
-/

public section

namespace Papers.arxiv_2405_10277

open Finset

section BooleanContiguous

private theorem fin2_val_lt {n : ℕ} (x : GridFin (fun _ : Fin n => 2)) (i : Fin n) :
    (x i).val < 2 :=
  (x i).isLt

private theorem card_fin2_grid (n : ℕ) :
    Fintype.card (GridFin (fun _ : Fin n => 2)) = 2 ^ n := by
  simp

private theorem card_weightLe_le_card {n : ℕ} (S : Finset (GridFin (fun _ : Fin n => 2))) (d : ℕ) :
    (weightLe S d).card ≤ S.card :=
  Finset.card_le_card fun _ hx => (mem_weightLe.mp hx).1

private theorem card_weightLe_add_not {n : ℕ} (S : Finset (GridFin (fun _ : Fin n => 2))) (d : ℕ) :
    (weightLe S d).card + (S.filter fun x => ¬ gridWeight x ≤ d).card = S.card := by
  have heq : weightLe S d = S.filter fun x => gridWeight x ≤ d := by
    ext x; simp [mem_weightLe]
  rw [heq]
  exact Finset.card_filter_add_card_filter_not _

private theorem card_weightLe_union_of_disjoint {n : ℕ}
    {A B : Finset (GridFin (fun _ : Fin n => 2))} (hdisj : Disjoint A B) (d : ℕ) :
    (weightLe (A ∪ B) d).card = (weightLe A d).card + (weightLe B d).card := by
  have hdisj' : Disjoint (weightLe A d) (weightLe B d) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj (mem_weightLe.mp h1).1 (mem_weightLe.mp h2).1
  rw [← Finset.card_union_of_disjoint hdisj']
  congr 1
  ext x
  simp only [Finset.mem_union, mem_weightLe]
  tauto

/-- Complement of a binary point on the last `r` coordinates (`γ(x, r)` in Section 4.1). -/
private def suffixFlip {n : ℕ} (r : ℕ) (x : GridFin (fun _ : Fin n => 2)) :
    GridFin (fun _ : Fin n => 2) :=
  fun i => if i.val < n - r then x i else ⟨1 - (x i).val, by dsimp; omega⟩

private theorem suffixFlip_mem_cubePrefix {n r : ℕ} {x : GridFin (fun _ : Fin n => 2)}
    (hx : x ∈ cubePrefix n 2 r) : suffixFlip r x ∈ cubePrefix n 2 r := by
  rw [mem_cubePrefix] at hx ⊢
  intro i hi
  simp only [suffixFlip, hi, ↓reduceIte]
  exact hx i hi

private theorem suffixFlip_invol {n : ℕ} (r : ℕ) (x : GridFin (fun _ : Fin n => 2)) :
    suffixFlip r (suffixFlip r x) = x := by
  ext i
  simp only [suffixFlip]
  split_ifs
  · rfl
  · have := fin2_val_lt x i; dsimp; omega

private theorem suffixFlip_injective {n : ℕ} (r : ℕ) :
    Function.Injective (suffixFlip (n := n) r) :=
  Function.LeftInverse.injective (suffixFlip_invol r)

private theorem toLex_suffixFlip_lt_iff {n r : ℕ} {x y : GridFin (fun _ : Fin n => 2)}
    (hx : x ∈ cubePrefix n 2 r) (hy : y ∈ cubePrefix n 2 r) :
    toLex (suffixFlip r x) < toLex (suffixFlip r y) ↔ toLex y < toLex x := by
  have hx0 := mem_cubePrefix.mp hx
  have hy0 := mem_cubePrefix.mp hy
  constructor
  · rintro ⟨i, hpre, hi⟩
    have hi_val : (suffixFlip r x i).val < (suffixFlip r y i).val := Fin.lt_def.mp hi
    have hi_ge : ¬ i.val < n - r := by
      intro hlt
      simp only [suffixFlip, hlt, ↓reduceIte] at hi_val
      rw [hx0 i hlt, hy0 i hlt] at hi_val
      omega
    refine ⟨i, fun j hji => ?_, ?_⟩
    · have h : suffixFlip r x j = suffixFlip r y j := hpre j hji
      by_cases hj : j.val < n - r
      · exact Fin.ext ((hy0 j hj).trans (hx0 j hj).symm)
      · simp only [suffixFlip, hj, ↓reduceIte, Fin.mk.injEq] at h
        have h1 := fin2_val_lt x j; have h2 := fin2_val_lt y j
        change y j = x j
        exact Fin.ext (by omega)
    · change (y i).val < (x i).val
      simp only [suffixFlip, hi_ge, ↓reduceIte] at hi_val
      have h1 := fin2_val_lt x i; have h2 := fin2_val_lt y i
      omega
  · rintro ⟨i, hpre, hi⟩
    have hi_val : (y i).val < (x i).val := Fin.lt_def.mp hi
    have hi_ge : ¬ i.val < n - r := by
      intro hlt
      rw [hx0 i hlt, hy0 i hlt] at hi_val
      omega
    refine ⟨i, fun j hji => ?_, ?_⟩
    · have h : y j = x j := hpre j hji
      change suffixFlip r x j = suffixFlip r y j
      simp [suffixFlip, h]
    · change (suffixFlip r x i).val < (suffixFlip r y i).val
      simp only [suffixFlip, hi_ge, ↓reduceIte]
      have h1 := fin2_val_lt x i; have h2 := fin2_val_lt y i
      omega

private theorem gridWeight_suffixFlip {n r : ℕ} (hr : r ≤ n)
    {x : GridFin (fun _ : Fin n => 2)} (hx : x ∈ cubePrefix n 2 r) :
    gridWeight (suffixFlip r x) + gridWeight x = r := by
  have hx0 := mem_cubePrefix.mp hx
  rw [gridWeight_eq_sum, gridWeight_eq_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < n - r)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - r),
      ((suffixFlip r x i).val + (x i).val) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hlt := (Finset.mem_filter.mp hi).2
      simp [suffixFlip, hlt, hx0 i hlt]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < n - r),
      ((suffixFlip r x i).val + (x i).val) = r := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < n - r),
        (suffixFlip r x i).val + (x i).val = 1 := fun i hi => by
      have hnot := (Finset.mem_filter.mp hi).2
      have hlt := fin2_val_lt x i
      simp only [suffixFlip, hnot, ↓reduceIte]; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
    refine (Finset.card_bij (fun i _ => i.val - (n - r)) ?_ ?_ ?_).trans (Finset.card_range r)
    · intro i hi
      have hnot := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have h1' := (Finset.mem_filter.mp hi₁).2
      have h2' := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      exact ⟨⟨n - r + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  omega

private theorem cubePrefix_two_eq_cubeLexInit {n r : ℕ} (hr : r ≤ n) :
    cubePrefix n 2 r = cubeLexInit n 2 (2 ^ r) := by
  refine Finset.eq_of_subset_of_card_le
    (cubePrefix_subset_cubeLexInit (by decide : 1 ≤ 2) hr le_rfl) ?_
  have hcard_p : (cubePrefix n 2 r).card = 2 ^ r := by
    have h := card_weightLe_cubePrefix_two (n := n) (t := r) (d := n) hr
    have hfull : weightLe (cubePrefix n 2 r) n = cubePrefix n 2 r := by
      ext x
      simp only [mem_weightLe, and_iff_left_iff_imp]
      intro _
      calc gridWeight x = ∑ i : Fin n, (x i).val := gridWeight_eq_sum x
        _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (fin2_val_lt x i)
        _ = n := by simp
    rw [hfull] at h
    rw [h, chooseLe_eq_sum]
    have hsum : ∑ j ∈ Finset.range (n + 1), Nat.choose r j =
        ∑ j ∈ Finset.range (r + 1), Nat.choose r j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) ?_
      intro j _ hj
      exact Nat.choose_eq_zero_of_lt (by simp at hj; omega)
    rw [hsum, Nat.sum_range_choose]
  rw [hcard_p, card_lexInit _ (by
    rw [card_fin2_grid]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr)]

private theorem isContiguous_of_rank_interval {n k : ℕ}
    {S : Finset (GridFin (fun _ : Fin n => 2))} (hS : IsContiguous S k) (hpos : 0 < k) :
    ∃ a : ℕ, a + k ≤ 2 ^ n ∧
      ∀ x : GridFin (fun _ : Fin n => 2),
        x ∈ S ↔ a ≤ gridLexRank (fun _ : Fin n => 2) x ∧
          gridLexRank (fun _ : Fin n => 2) x < a + k := by
  have hSc := (isContiguous_iff.mp hS).1
  have hSconv := (isContiguous_iff.mp hS).2
  have hne : S.Nonempty := Finset.card_pos.mp (hSc ▸ hpos)
  obtain ⟨xmin, hxmin, hmin⟩ := Finset.exists_min_image S (gridLexRank (fun _ : Fin n => 2)) hne
  obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image S (gridLexRank (fun _ : Fin n => 2)) hne
  set a := gridLexRank (fun _ : Fin n => 2) xmin
  set b := gridLexRank (fun _ : Fin n => 2) xmax
  have hS_eq : S = Finset.univ.filter fun x : GridFin (fun _ : Fin n => 2) =>
      a ≤ gridLexRank (fun _ : Fin n => 2) x ∧ gridLexRank (fun _ : Fin n => 2) x ≤ b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨hmin x hx, hmax x hx⟩
    · rintro ⟨h1, h2⟩
      exact hSconv hxmin hxmax (gridLexRank_le_iff.mp h1) (gridLexRank_le_iff.mp h2)
  have hcard_int : (Finset.univ.filter fun x : GridFin (fun _ : Fin n => 2) =>
      a ≤ gridLexRank (fun _ : Fin n => 2) x ∧ gridLexRank (fun _ : Fin n => 2) x ≤ b).card =
      b + 1 - a := by
    have hb_lt : b < Fintype.card (GridFin (fun _ : Fin n => 2)) := gridLexRank_lt_card _ xmax
    have hab : a ≤ b := hmin xmax hxmax
    refine (Finset.card_bij (fun x _ => gridLexRank (fun _ : Fin n => 2) x - a) ?_ ?_ ?_).trans
      (Finset.card_range _)
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      exact gridLexRank_injective _ (by omega)
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      have hlt : a + t < Fintype.card (GridFin (fun _ : Fin n => 2)) := by omega
      let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm ⟨a + t, hlt⟩)
      have hz : gridLexRank (fun _ : Fin n => 2) z = a + t := gridLexRank_orderIso_symm _ _
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩
  have hab : a ≤ b := hmin xmax hxmax
  have hb_eq : b + 1 = a + k := by
    rw [hS_eq, hcard_int] at hSc
    omega
  have hb_lt : b < 2 ^ n := by
    have := gridLexRank_lt_card (fun _ : Fin n => 2) xmax
    rwa [card_fin2_grid] at this
  refine ⟨a, by omega, fun x => ?_⟩
  rw [hS_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem bit_zero_iff_rank_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {x : GridFin (fun _ : Fin n => 2)} (hx : gridLexRank (fun _ : Fin n => 2) x < 2 ^ m) :
    (x ⟨n - m, by omega⟩).val = 0 ↔ gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1) := by
  let idx : Fin n := ⟨n - m, by omega⟩
  have hxm : x ∈ cubePrefix n 2 m := (cubePrefix_two_eq_cubeLexInit hmn) ▸ mem_lexInit.mpr hx
  rw [← mem_cubeLexInit (k := 2 ^ (m - 1)),
    ← cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega), mem_cubePrefix]
  constructor
  · intro h0 i hi
    rcases lt_or_eq_of_le (show i.val ≤ n - m by omega) with hlt | heq
    · exact mem_cubePrefix.mp hxm i hlt
    · have : i = idx := Fin.ext heq
      exact this ▸ h0
  · intro hall
    exact hall idx (by dsimp [idx]; omega)

private def clearBit {n : ℕ} (idx : Fin n) (x : GridFin (fun _ : Fin n => 2)) :
    GridFin (fun _ : Fin n => 2) :=
  fun i => if i = idx then ⟨0, by dsimp; omega⟩ else x i

private def setBit {n : ℕ} (idx : Fin n) (x : GridFin (fun _ : Fin n => 2)) :
    GridFin (fun _ : Fin n => 2) :=
  fun i => if i = idx then ⟨1, by dsimp; omega⟩ else x i

private theorem clearBit_rank_and_weight {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : GridFin (fun _ : Fin n => 2))
    (hxlo : 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) x)
    (hxhi : gridLexRank (fun _ : Fin n => 2) x < 2 ^ m) :
    let idx : Fin n := ⟨n - m, by omega⟩
    gridLexRank (fun _ : Fin n => 2) (clearBit idx x) + 2 ^ (m - 1) =
      gridLexRank (fun _ : Fin n => 2) x ∧
    gridWeight (clearBit idx x) + 1 = gridWeight x := by
  intro idx
  have hxm : x ∈ cubePrefix n 2 m := (cubePrefix_two_eq_cubeLexInit hmn) ▸ mem_lexInit.mpr hxhi
  have hxidx1 : (x idx).val = 1 := by
    have hne0 : (x idx).val ≠ 0 := fun h0 =>
      (not_lt_of_ge hxlo) ((bit_zero_iff_rank_lt hm hmn hxhi).mp h0)
    have := fin2_val_lt x idx; omega
  have hwt : gridWeight (clearBit idx x) + 1 = gridWeight x := by
    rw [gridWeight_eq_sum, gridWeight_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    have hrest : ∑ i ∈ Finset.univ.erase idx, (clearBit idx x i).val =
        ∑ i ∈ Finset.univ.erase idx, (x i).val :=
      Finset.sum_congr rfl fun i hi => by simp [clearBit, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [clearBit, ↓reduceIte, hxidx1]
    omega
  refine ⟨?_, hwt⟩
  have hfx_lt : gridLexRank (fun _ : Fin n => 2) (clearBit idx x) < 2 ^ (m - 1) := by
    have hfxm : clearBit idx x ∈ cubePrefix n 2 (m - 1) := by
      rw [mem_cubePrefix]
      intro i hi
      by_cases h : i = idx
      · simp [clearBit, h]
      · simp only [clearBit, h, ↓reduceIte]
        exact mem_cubePrefix.mp hxm i (by
          have : i.val ≠ n - m := fun heq => h (Fin.ext heq)
          omega)
    rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)] at hfxm
    exact mem_lexInit.mp hfxm
  have hcard_hi : (Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
      2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) z ∧
      gridLexRank (fun _ : Fin n => 2) z < gridLexRank (fun _ : Fin n => 2) x).card =
      gridLexRank (fun _ : Fin n => 2) (clearBit idx x) := by
    rw [← card_lexInit (fun _ : Fin n => 2) (le_of_lt (gridLexRank_lt_card _ (clearBit idx x)))]
    refine Finset.card_bij (fun z _ => clearBit idx z) ?_ ?_ ?_
    · intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      have hzidx1 : (z idx).val = 1 := by
        have hne0 : (z idx).val ≠ 0 := fun h0 =>
          (not_lt_of_ge hz'.1) ((bit_zero_iff_rank_lt hm hmn (lt_trans hz'.2 hxhi)).mp h0)
        have := fin2_val_lt z idx; omega
      rw [mem_lexInit, gridLexRank_lt_iff]
      obtain ⟨j, hpre, hj⟩ := gridLexRank_lt_iff.mp hz'.2
      refine ⟨j, fun l hl => ?_, ?_⟩
      · by_cases hl' : l = idx
        · simp [clearBit, hl']
        · have := hpre l hl; simpa [clearBit, hl'] using this
      · have hj_ne : j ≠ idx := by
          rintro rfl
          have hlt_j : (z idx).val < (x idx).val := Fin.lt_def.mp hj
          omega
        simpa [clearBit, hj_ne] using hj
    · intro z₁ hz₁ z₂ hz₂ h
      have hz₁' := (Finset.mem_filter.mp hz₁).2
      have hz₂' := (Finset.mem_filter.mp hz₂).2
      have h1 : (z₁ idx).val = 1 := by
        have hne0 : (z₁ idx).val ≠ 0 := fun h0 =>
          (not_lt_of_ge hz₁'.1) ((bit_zero_iff_rank_lt hm hmn (lt_trans hz₁'.2 hxhi)).mp h0)
        have := fin2_val_lt z₁ idx; omega
      have h2 : (z₂ idx).val = 1 := by
        have hne0 : (z₂ idx).val ≠ 0 := fun h0 =>
          (not_lt_of_ge hz₂'.1) ((bit_zero_iff_rank_lt hm hmn (lt_trans hz₂'.2 hxhi)).mp h0)
        have := fin2_val_lt z₂ idx; omega
      ext j
      by_cases hj : j = idx
      · subst hj; exact h1.trans h2.symm
      · have := congrArg Fin.val (congrFun h j); simpa [clearBit, hj] using this
    · intro y hy
      have hy_lt : gridLexRank (fun _ : Fin n => 2) y <
          gridLexRank (fun _ : Fin n => 2) (clearBit idx x) := mem_lexInit.mp hy
      have hym1 : y ∈ cubePrefix n 2 (m - 1) :=
        (cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)) ▸
          mem_lexInit.mpr (lt_trans hy_lt hfx_lt)
      have hay_m : setBit idx y ∈ cubePrefix n 2 m := by
        rw [mem_cubePrefix]
        intro i hi
        have hne : i ≠ idx := fun h => by subst h; dsimp [idx] at hi; omega
        simp only [setBit, hne, ↓reduceIte]
        exact mem_cubePrefix.mp hym1 i (by omega)
      have hay_lt_m : gridLexRank (fun _ : Fin n => 2) (setBit idx y) < 2 ^ m := by
        rw [cubePrefix_two_eq_cubeLexInit hmn] at hay_m
        exact mem_lexInit.mp hay_m
      have hay_ge : 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) (setBit idx y) := by
        by_contra hlt
        have h0 : (setBit idx y idx).val = 0 :=
          (bit_zero_iff_rank_lt hm hmn hay_lt_m).mpr (lt_of_not_ge hlt)
        simp [setBit] at h0
      have hay_lt_x : toLex (setBit idx y) < toLex x := by
        obtain ⟨j, hpre, hj⟩ := gridLexRank_lt_iff.mp hy_lt
        have hj_ne : j ≠ idx := by
          rintro rfl
          have hy0 : (y idx).val = 0 := mem_cubePrefix.mp hym1 idx (by dsimp [idx]; omega)
          have := Fin.lt_def.mp hj
          simp [clearBit, hy0] at this
        refine ⟨j, fun l hl => ?_, ?_⟩
        · by_cases hl' : l = idx
          · subst hl'; exact Fin.ext (by simp [setBit, hxidx1])
          · have := hpre l hl; simpa [setBit, clearBit, hl'] using this
        · simpa [setBit, clearBit, hj_ne] using hj
      refine ⟨setBit idx y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay_ge,
        gridLexRank_lt_iff.mpr hay_lt_x⟩, ?_⟩
      ext j
      by_cases hj : j = idx
      · subst hj
        have hy0 : (y idx).val = 0 := mem_cubePrefix.mp hym1 idx (by dsimp [idx]; omega)
        simp [clearBit, hy0]
      · simp [clearBit, setBit, hj]
  have hcard_total :
      (lexInit (fun _ : Fin n => 2) (gridLexRank (fun _ : Fin n => 2) x)).card =
        2 ^ (m - 1) + (Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
          2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) z ∧
          gridLexRank (fun _ : Fin n => 2) z < gridLexRank (fun _ : Fin n => 2) x).card := by
    have hdisj : Disjoint (lexInit (fun _ : Fin n => 2) (2 ^ (m - 1)))
        (Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
          2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) z ∧
          gridLexRank (fun _ : Fin n => 2) z < gridLexRank (fun _ : Fin n => 2) x) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have := mem_lexInit.mp h1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hunion : lexInit (fun _ : Fin n => 2) (gridLexRank (fun _ : Fin n => 2) x) =
        lexInit (fun _ : Fin n => 2) (2 ^ (m - 1)) ∪
        (Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
          2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) z ∧
          gridLexRank (fun _ : Fin n => 2) z < gridLexRank (fun _ : Fin n => 2) x) := by
      ext z
      simp only [mem_lexInit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hpow_le : 2 ^ (m - 1) ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
      rw [card_fin2_grid]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_lexInit _ hpow_le]
  rw [card_lexInit _ (le_of_lt (gridLexRank_lt_card _ x)), hcard_hi] at hcard_total
  omega

private theorem suffixFlip_tail_eq_cubeLexInit {n r a : ℕ} (hr : r ≤ n) (ha : a ≤ 2 ^ r)
    {S0 : Finset (GridFin (fun _ : Fin n => 2))}
    (hS0_iff : ∀ x, x ∈ S0 ↔ a ≤ gridLexRank (fun _ : Fin n => 2) x ∧
      gridLexRank (fun _ : Fin n => 2) x < 2 ^ r)
    (hS0_card : S0.card = 2 ^ r - a) :
    S0.image (suffixFlip r) = cubeLexInit n 2 (2 ^ r - a) := by
  classical
  have hS0_sub : S0 ⊆ cubePrefix n 2 r := by
    rw [cubePrefix_two_eq_cubeLexInit hr]
    intro x hx; exact mem_lexInit.mpr ((hS0_iff x).mp hx).2
  have hsub : S0.image (suffixFlip r) ⊆ cubeLexInit n 2 (2 ^ r - a) := by
    intro y hy
    obtain ⟨x, hxS0, rfl⟩ := Finset.mem_image.mp hy
    have hx_pref := hS0_sub hxS0
    have hfx_pref : suffixFlip r x ∈ cubePrefix n 2 r := suffixFlip_mem_cubePrefix hx_pref
    have hlow : (Finset.univ.filter fun u : GridFin (fun _ : Fin n => 2) =>
        toLex u < toLex (suffixFlip r x)) ⊆
        (Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
          gridLexRank (fun _ : Fin n => 2) x < gridLexRank (fun _ : Fin n => 2) z ∧
          gridLexRank (fun _ : Fin n => 2) z < 2 ^ r).image (suffixFlip r) := by
      intro u hu
      have hu_lt := (Finset.mem_filter.mp hu).2
      have hu_pref : u ∈ cubePrefix n 2 r := by
        rw [cubePrefix_two_eq_cubeLexInit hr] at hfx_pref ⊢
        exact mem_lexInit.mpr (lt_trans (gridLexRank_lt_iff.mpr hu_lt) (mem_lexInit.mp hfx_pref))
      have hfu_pref : suffixFlip r u ∈ cubePrefix n 2 r := suffixFlip_mem_cubePrefix hu_pref
      refine Finset.mem_image.mpr ⟨suffixFlip r u, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, ?_⟩, suffixFlip_invol r u⟩
      · rw [gridLexRank_lt_iff, ← toLex_suffixFlip_lt_iff hfu_pref hx_pref, suffixFlip_invol]
        exact hu_lt
      · rw [cubePrefix_two_eq_cubeLexInit hr] at hfu_pref
        exact mem_lexInit.mp hfu_pref
    have hrank_le : gridLexRank (fun _ : Fin n => 2) (suffixFlip r x) < 2 ^ r - a := by
      have hc := Finset.card_le_card hlow
      have h1 : (Finset.univ.filter fun u : GridFin (fun _ : Fin n => 2) =>
          toLex u < toLex (suffixFlip r x)).card =
          gridLexRank (fun _ : Fin n => 2) (suffixFlip r x) := by
        rw [← card_lexInit (fun _ : Fin n => 2) (le_of_lt (gridLexRank_lt_card _ _))]
        congr 1; ext u; simp [mem_lexInit, gridLexRank_lt_iff]
      have h2 : ((Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
          gridLexRank (fun _ : Fin n => 2) x < gridLexRank (fun _ : Fin n => 2) z ∧
          gridLexRank (fun _ : Fin n => 2) z < 2 ^ r).image (suffixFlip r)).card < 2 ^ r - a := by
        rw [Finset.card_image_of_injective _ (suffixFlip_injective r)]
        have hx' := (hS0_iff x).mp hxS0
        have hsub2 : (Finset.univ.filter fun z : GridFin (fun _ : Fin n => 2) =>
            gridLexRank (fun _ : Fin n => 2) x < gridLexRank (fun _ : Fin n => 2) z ∧
            gridLexRank (fun _ : Fin n => 2) z < 2 ^ r) ⊆ S0.erase x := by
          intro z hz
          have hz' := (Finset.mem_filter.mp hz).2
          exact Finset.mem_erase.mpr
            ⟨fun hzx => by subst hzx; omega, (hS0_iff z).mpr ⟨by omega, hz'.2⟩⟩
        have := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hxS0, hS0_card] at this
        omega
      omega
    exact mem_lexInit.mpr hrank_le
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hle_tot : 2 ^ r - a ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
    rw [card_fin2_grid]
    exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr)
  rw [Finset.card_image_of_injective _ (suffixFlip_injective r), hS0_card, card_lexInit _ hle_tot]

private theorem suffixFlip_sdiff_isContiguous {n r k k1 : ℕ} (hr : r ≤ n) (hk : k ≤ 2 ^ r)
    (hk1 : k1 ≤ k) :
    let T := cubeLexInit n 2 k \ cubeLexInit n 2 k1
    IsContiguous (T.image (suffixFlip r)) (k - k1) := by
  intro T
  have hT_sub : T ⊆ cubePrefix n 2 r := by
    rw [cubePrefix_two_eq_cubeLexInit hr]
    intro x hx
    exact mem_lexInit.mpr (lt_of_lt_of_le (mem_lexInit.mp (Finset.mem_sdiff.mp hx).1) hk)
  have hk_tot : k ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
    rw [card_fin2_grid]; exact hk.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr)
  have hT_card : T.card = k - k1 := by
    rw [Finset.card_sdiff_of_subset (lexInit_mono _ hk1), card_lexInit _ hk_tot,
      card_lexInit _ (hk1.trans hk_tot)]
  rw [isContiguous_iff]
  refine ⟨by rw [Finset.card_image_of_injective _ (suffixFlip_injective r), hT_card],
    fun u v w hu hv huw hwv => ?_⟩
  obtain ⟨x₁, hx₁T, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨x₂, hx₂T, rfl⟩ := Finset.mem_image.mp hv
  have hx₁p := hT_sub hx₁T
  have hx₂p := hT_sub hx₂T
  have hfx₂_pref : suffixFlip r x₂ ∈ cubePrefix n 2 r := suffixFlip_mem_cubePrefix hx₂p
  have hw_pref : w ∈ cubePrefix n 2 r := by
    rw [cubePrefix_two_eq_cubeLexInit hr] at hfx₂_pref ⊢
    exact mem_lexInit.mpr (lt_of_le_of_lt (gridLexRank_le_iff.mpr hwv) (mem_lexInit.mp hfx₂_pref))
  have hfw_pref : suffixFlip r w ∈ cubePrefix n 2 r := suffixFlip_mem_cubePrefix hw_pref
  have hle1 : toLex (suffixFlip r w) ≤ toLex x₁ := by
    rcases eq_or_lt_of_le (gridLexRank_le_iff.mpr huw) with heq | hlt
    · have hEq : suffixFlip r x₁ = w := gridLexRank_injective _ heq
      rw [← hEq, suffixFlip_invol]
    · have hlt' : toLex (suffixFlip r x₁) < toLex w := gridLexRank_lt_iff.mp hlt
      exact le_of_lt ((toLex_suffixFlip_lt_iff hx₁p hfw_pref).mp
        (by simpa [suffixFlip_invol] using hlt'))
  have hle2 : toLex x₂ ≤ toLex (suffixFlip r w) := by
    rcases eq_or_lt_of_le (gridLexRank_le_iff.mpr hwv) with heq | hlt
    · have hEq : w = suffixFlip r x₂ := gridLexRank_injective _ heq
      rw [hEq, suffixFlip_invol]
    · have hlt' : toLex w < toLex (suffixFlip r x₂) := gridLexRank_lt_iff.mp hlt
      exact le_of_lt ((toLex_suffixFlip_lt_iff hfw_pref hx₂p).mp
        (by simpa [suffixFlip_invol] using hlt'))
  have hfwT : suffixFlip r w ∈ T := by
    have h1 := Finset.mem_sdiff.mp hx₁T
    have h2 := Finset.mem_sdiff.mp hx₂T
    have hr1 := gridLexRank_le_iff.mpr hle1
    have hr2 := gridLexRank_le_iff.mpr hle2
    have h1a : gridLexRank (fun _ : Fin n => 2) x₁ < k := mem_lexInit.mp h1.1
    have h2b : ¬ gridLexRank (fun _ : Fin n => 2) x₂ < k1 := by
      simpa [mem_cubeLexInit] using h2.2
    exact Finset.mem_sdiff.mpr ⟨mem_lexInit.mpr (by omega), by
      simp only [mem_cubeLexInit]; omega⟩
  exact Finset.mem_image.mpr ⟨suffixFlip r w, hfwT, suffixFlip_invol r w⟩

/-- **Lemma 4.3** (`Lem:number of small HW`): among all contiguous `k`-sets `S ⊆ {0, 1}^n`, the
initial segment `M_2^n(k)` maximizes the number of strings of Hamming weight at most `d`. -/
theorem card_weightLe_le_cubeLexInit_of_isContiguous {n : ℕ} :
    ∀ k d : ℕ, ∀ S : Finset (GridFin (fun _ : Fin n => 2)),
      IsContiguous S k → (weightLe S d).card ≤ (weightLe (cubeLexInit n 2 k) d).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro d S hS
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (isContiguous_iff.mp hS).1
      rw [hS0]
      have h0 : weightLe (∅ : Finset (GridFin (fun _ : Fin n => 2))) d = ∅ := by
        ext x; simp [mem_weightLe]
      rw [h0]; simp
    · obtain ⟨a, ha_le, ha_iff⟩ := isContiguous_of_rank_interval hS hk_pos
      induction a using Nat.strong_induction_on generalizing S d with
      | ind a iha =>
        have hScard := (isContiguous_iff.mp hS).1
        have hk_tot : k ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
          rw [card_fin2_grid]; omega
        have ha_tot : a ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
          rw [card_fin2_grid]; omega
        by_cases ha0 : a = 0
        · subst ha0
          have hS_eq : S = cubeLexInit n 2 k := by
            ext x; simp [ha_iff]
          rw [hS_eq]
        · by_cases hoverlap : a < k
          · let S' := S \ cubeLexInit n 2 k
            have hS'_iff : ∀ x, x ∈ S' ↔ k ≤ gridLexRank (fun _ : Fin n => 2) x ∧
                gridLexRank (fun _ : Fin n => 2) x < a + k := by
              intro x; simp [S', ha_iff]; omega
            have hS'_card : S'.card = a := by
              have hcard_inter : (S ∩ cubeLexInit n 2 k).card = k - a := by
                have heq : S ∩ cubeLexInit n 2 k = cubeLexInit n 2 k \ cubeLexInit n 2 a := by
                  ext x; simp [ha_iff]; omega
                rw [heq, Finset.card_sdiff_of_subset (lexInit_mono _ (le_of_lt hoverlap)),
                  card_lexInit _ hk_tot, card_lexInit _ ha_tot]
              have hadd := Finset.card_sdiff_add_card_inter S (cubeLexInit n 2 k)
              change S'.card + (S ∩ cubeLexInit n 2 k).card = S.card at hadd
              rw [hScard, hcard_inter] at hadd
              omega
            have hS'_contig : IsContiguous S' a := isContiguous_iff.mpr
              ⟨hS'_card, fun x y z hx hy hxz hzy => by
                rw [hS'_iff] at hx hy ⊢
                have := gridLexRank_le_iff.mpr hxz; have := gridLexRank_le_iff.mpr hzy; omega⟩
            have hih := ihk a hoverlap d S' hS'_contig
            have hS_eq : S = (S ∩ cubeLexInit n 2 k) ∪ S' := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, S']; tauto
            have hM_eq : cubeLexInit n 2 k = (S ∩ cubeLexInit n 2 k) ∪ cubeLexInit n 2 a := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, ha_iff, mem_cubeLexInit]
              omega
            have hdisj1 : Disjoint (S ∩ cubeLexInit n 2 k) S' :=
              Finset.disjoint_left.mpr fun _ h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            have hdisj2 : Disjoint (S ∩ cubeLexInit n 2 k) (cubeLexInit n 2 a) :=
              Finset.disjoint_left.mpr fun x h1 h2 => by
                have := (ha_iff x).mp (Finset.mem_inter.mp h1).1
                have := mem_lexInit.mp h2; omega
            have h1 : (weightLe S d).card =
                (weightLe (S ∩ cubeLexInit n 2 k) d).card + (weightLe S' d).card := by
              conv_lhs => rw [hS_eq]
              exact card_weightLe_union_of_disjoint hdisj1 d
            have h2 : (weightLe (cubeLexInit n 2 k) d).card =
                (weightLe (S ∩ cubeLexInit n 2 k) d).card +
                  (weightLe (cubeLexInit n 2 a) d).card := by
              conv_lhs => rw [hM_eq]
              exact card_weightLe_union_of_disjoint hdisj2 d
            omega
          · have hka : k ≤ a := le_of_not_gt hoverlap
            set m := Nat.log 2 (a + k - 1) + 1
            have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
            have hm_le_n : m ≤ n := by
              have hlt : a + k - 1 < 2 ^ n := by omega
              have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
              omega
            have hpow_le_last : 2 ^ (m - 1) ≤ a + k - 1 := Nat.pow_log_le_self 2 (by omega)
            have hlast_lt_pow : a + k ≤ 2 ^ m := by
              have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a + k - 1)
              rw [Nat.succ_eq_add_one] at hlt
              change a + k - 1 < 2 ^ m at hlt
              omega
            have hm1_tot : 2 ^ (m - 1) ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
              rw [card_fin2_grid]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            by_cases hdm : m ≤ d
            · have hM_sub : cubeLexInit n 2 k ⊆ cubePrefix n 2 m := by
                rw [cubePrefix_two_eq_cubeLexInit hm_le_n]; exact lexInit_mono _ (by omega)
              have hM_full : weightLe (cubeLexInit n 2 k) d = cubeLexInit n 2 k := by
                ext x
                simp only [mem_weightLe, and_iff_left_iff_imp]
                intro hx
                have hw := gridWeight_suffixFlip hm_le_n (hM_sub hx)
                omega
              rw [hM_full, card_lexInit _ hk_tot, ← hScard]
              exact card_weightLe_le_card S d
            · have hdm' : d ≤ m - 1 := by omega
              by_cases hCase1 : 2 ^ (m - 1) ≤ a
              · let B := S.image (clearBit ⟨n - m, by omega⟩)
                have hB_iff : ∀ y, y ∈ B ↔ a - 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) y ∧
                    gridLexRank (fun _ : Fin n => 2) y < (a - 2 ^ (m - 1)) + k := by
                  intro y
                  constructor
                  · intro hy
                    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
                    have hx := (ha_iff x).mp hxS
                    have hf := (clearBit_rank_and_weight hm_pos hm_le_n x (by omega) (by omega)).1
                    omega
                  · rintro ⟨hy1, hy2⟩
                    have hylt : gridLexRank (fun _ : Fin n => 2) y + 2 ^ (m - 1) <
                        Fintype.card (GridFin (fun _ : Fin n => 2)) := by
                      rw [card_fin2_grid]; omega
                    let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm ⟨_, hylt⟩)
                    have hz_rank : gridLexRank (fun _ : Fin n => 2) z =
                        gridLexRank (fun _ : Fin n => 2) y + 2 ^ (m - 1) :=
                      gridLexRank_orderIso_symm _ _
                    have hzS : z ∈ S := (ha_iff z).mpr ⟨by omega, by omega⟩
                    have hfz := (clearBit_rank_and_weight hm_pos hm_le_n z (by omega) (by omega)).1
                    exact Finset.mem_image.mpr ⟨z, hzS, gridLexRank_injective _ (by omega)⟩
                have hB_card : B.card = k := by
                  rw [← hScard]
                  refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h => ?_
                  have h1 := (ha_iff x₁).mp hx₁; have h2 := (ha_iff x₂).mp hx₂
                  have hf1 := (clearBit_rank_and_weight hm_pos hm_le_n x₁ (by omega) (by omega)).1
                  have hf2 := (clearBit_rank_and_weight hm_pos hm_le_n x₂ (by omega) (by omega)).1
                  exact gridLexRank_injective _ (by rw [← hf1, ← hf2, h])
                have hB_contig : IsContiguous B k := isContiguous_iff.mpr
                  ⟨hB_card, fun x y z hx hy hxz hzy => by
                    rw [hB_iff] at hx hy ⊢
                    have := gridLexRank_le_iff.mpr hxz; have := gridLexRank_le_iff.mpr hzy; omega⟩
                have hSB_wt : (weightLe S d).card ≤ (weightLe B d).card := by
                  have hsub : (weightLe S d).image (clearBit ⟨n - m, by omega⟩) ⊆ weightLe B d := by
                    intro y hy
                    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
                    rw [mem_weightLe] at hx ⊢
                    have h1 := (ha_iff x).mp hx.1
                    have hwt := (clearBit_rank_and_weight hm_pos hm_le_n x (by omega) (by omega)).2
                    exact ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, by omega⟩
                  calc (weightLe S d).card =
                          ((weightLe S d).image (clearBit ⟨n - m, by omega⟩)).card := by
                        symm
                        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h => ?_
                        have h1 := (ha_iff x₁).mp (mem_weightLe.mp hx₁).1
                        have h2 := (ha_iff x₂).mp (mem_weightLe.mp hx₂).1
                        have hf1 :=
                          (clearBit_rank_and_weight hm_pos hm_le_n x₁ (by omega) (by omega)).1
                        have hf2 :=
                          (clearBit_rank_and_weight hm_pos hm_le_n x₂ (by omega) (by omega)).1
                        exact gridLexRank_injective _ (by rw [← hf1, ← hf2, h])
                    _ ≤ (weightLe B d).card := Finset.card_le_card hsub
                have hpow_pos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide : 0 < 2)
                have hihB := iha (a - 2 ^ (m - 1)) (by omega) d B hB_contig (by omega) hB_iff
                exact hSB_wt.trans hihB
              · have ha_lt_half : a < 2 ^ (m - 1) := lt_of_not_ge hCase1
                set k0 := 2 ^ (m - 1) - a
                set k1 := k - k0
                have hk0_pos : 0 < k0 := by omega
                have hk1_pos : 0 < k1 := by omega
                have hk0_lt : k0 < k := by omega
                have hk1_lt : k1 < k := by omega
                let S0 := S.filter fun x => gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1)
                let S1 := S.filter fun x => 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) x
                have hS0_iff : ∀ x, x ∈ S0 ↔ a ≤ gridLexRank (fun _ : Fin n => 2) x ∧
                    gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1) := by
                  intro x; simp [S0, ha_iff]; omega
                have hS1_iff : ∀ x, x ∈ S1 ↔ 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) x ∧
                    gridLexRank (fun _ : Fin n => 2) x < a + k := by
                  intro x; simp [S1, ha_iff]; omega
                have hS0_card : S0.card = k0 := by
                  have heq : S0 = lexInit (fun _ : Fin n => 2) (2 ^ (m - 1)) \
                      lexInit (fun _ : Fin n => 2) a := by
                    ext x; simp [hS0_iff, mem_lexInit]; omega
                  rw [heq, Finset.card_sdiff_of_subset (lexInit_mono _ (le_of_lt ha_lt_half)),
                    card_lexInit _ hm1_tot, card_lexInit _ ha_tot]
                have hS1_card : S1.card = k1 := by
                  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
                    (fun x => gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1))
                  have hS1_eq : S1 =
                      S.filter (fun x => ¬ gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1)) := by
                    ext x; simp [S1]
                  rw [← hS1_eq, hS0_card, hScard] at hsplit; omega
                have hS1_contig : IsContiguous S1 k1 := isContiguous_iff.mpr
                  ⟨hS1_card, fun x y z hx hy hxz hzy => by
                    rw [hS1_iff] at hx hy ⊢
                    have := gridLexRank_le_iff.mpr hxz; have := gridLexRank_le_iff.mpr hzy; omega⟩
                have hih1 := ihk k1 hk1_lt d S1 hS1_contig
                let T := cubeLexInit n 2 k \ cubeLexInit n 2 k1
                have hk_le_half : k ≤ 2 ^ (m - 1) := by omega
                have hT_card : T.card = k0 := by
                  have hk1_le : k1 ≤ k := by omega
                  rw [Finset.card_sdiff_of_subset (lexInit_mono _ hk1_le),
                    card_lexInit _ hk_tot, card_lexInit _ (hk1_le.trans hk_tot)]
                  omega
                have hT_sub_pref : T ⊆ cubePrefix n 2 (m - 1) := by
                  rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)]
                  intro x hx
                  have := mem_lexInit.mp (Finset.mem_sdiff.mp hx).1
                  exact mem_lexInit.mpr (by omega)
                have hS0_sub_pref : S0 ⊆ cubePrefix n 2 (m - 1) := by
                  rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)]
                  intro x hx; exact mem_lexInit.mpr ((hS0_iff x).mp hx).2
                let flipS0 := S0.image (suffixFlip (m - 1))
                let flipT := T.image (suffixFlip (m - 1))
                have hflipS0_eq : flipS0 = cubeLexInit n 2 k0 :=
                  suffixFlip_tail_eq_cubeLexInit (show m - 1 ≤ n by omega) (le_of_lt ha_lt_half)
                    hS0_iff hS0_card
                have hflipT_contig : IsContiguous flipT k0 := by
                  have h := suffixFlip_sdiff_isContiguous (show m - 1 ≤ n by omega) hk_le_half
                    (by omega : k1 ≤ k)
                  rwa [show k - k1 = k0 by omega] at h
                have hS0_le_T : (weightLe S0 d).card ≤ (weightLe T d).card := by
                  rcases eq_or_lt_of_le hdm' with rfl | hlt_dm
                  · have hT_full : weightLe T (m - 1) = T := by
                      ext x; simp only [mem_weightLe, and_iff_left_iff_imp]; intro hx
                      have h := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hT_sub_pref hx)
                      omega
                    rw [hT_full, hT_card, ← hS0_card]
                    exact card_weightLe_le_card S0 (m - 1)
                  · have hih_flip := ihk k0 hk0_lt (m - 2 - d) flipT hflipT_contig
                    have hcompl_wt : ∀ U : Finset (GridFin (fun _ : Fin n => 2)),
                        U ⊆ cubePrefix n 2 (m - 1) →
                        (weightLe U d).card +
                          (weightLe (U.image (suffixFlip (m - 1))) (m - 2 - d)).card = U.card := by
                      intro U hU
                      have hbij : (weightLe (U.image (suffixFlip (m - 1))) (m - 2 - d)).card =
                          (U.filter fun x => ¬ gridWeight x ≤ d).card := by
                        refine Finset.card_bij (fun y _ => suffixFlip (m - 1) y) ?_ ?_ ?_
                        · intro y hy
                          rw [mem_weightLe] at hy
                          obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy.1
                          rw [suffixFlip_invol]
                          have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hU hxU)
                          exact Finset.mem_filter.mpr ⟨hxU, by omega⟩
                        · intro _ _ _ _ h; exact suffixFlip_injective (m - 1) h
                        · intro x hx
                          have hx' := Finset.mem_filter.mp hx
                          have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hU hx'.1)
                          exact ⟨suffixFlip (m - 1) x, mem_weightLe.mpr
                            ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩, by omega⟩,
                            suffixFlip_invol (m - 1) x⟩
                      rw [hbij]
                      exact card_weightLe_add_not U d
                    have hcS0 : (weightLe S0 d).card + (weightLe flipS0 (m - 2 - d)).card =
                        S0.card := hcompl_wt S0 hS0_sub_pref
                    have hcT : (weightLe T d).card + (weightLe flipT (m - 2 - d)).card =
                        T.card := hcompl_wt T hT_sub_pref
                    rw [hflipS0_eq] at hcS0
                    omega
                have hS_split : (weightLe S d).card =
                    (weightLe S0 d).card + (weightLe S1 d).card := by
                  have hSu : S = S0 ∪ S1 := by
                    ext x; simp only [Finset.mem_union, hS0_iff, hS1_iff, ha_iff]; omega
                  have hSd : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h1 h2 => by
                    have := (hS0_iff x).mp h1; have := (hS1_iff x).mp h2; omega
                  conv_lhs => rw [hSu]
                  exact card_weightLe_union_of_disjoint hSd d
                have hM_split : (weightLe (cubeLexInit n 2 k) d).card =
                    (weightLe (cubeLexInit n 2 k1) d).card + (weightLe T d).card := by
                  have hMu : cubeLexInit n 2 k = cubeLexInit n 2 k1 ∪ T := by
                    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, T, mem_cubeLexInit]
                    omega
                  have hMd : Disjoint (cubeLexInit n 2 k1) T :=
                    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
                  conv_lhs => rw [hMu]
                  exact card_weightLe_union_of_disjoint hMd d
                omega

/-- **Lemma 4.4** (`lem:first k strings-low hamming weight-binary case`): if `S ⊆ {0, 1}^n` is a
contiguous `k`-set disjoint from `M_2^n(k)`, then `|S_{≤ d}| ≤ |M_2^n(k)_{< d}|` (equivalently
`|M_2^n(k)_{≤ d - 1}|` for `d ≥ 1`). -/
theorem card_weightLe_le_weightLt_cubeLexInit_of_disjoint {n : ℕ} :
    ∀ k d : ℕ, ∀ S : Finset (GridFin (fun _ : Fin n => 2)),
      IsContiguous S k → Disjoint S (cubeLexInit n 2 k) →
      (weightLe S d).card ≤ (weightLt (cubeLexInit n 2 k) d).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro d S hS hdisj
    have hScard := (isContiguous_iff.mp hS).1
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hScard
      rw [hS0]
      have h0 : weightLe (∅ : Finset (GridFin (fun _ : Fin n => 2))) d = ∅ := by
        ext x; simp [mem_weightLe]
      rw [h0]; simp
    · obtain ⟨a, ha_le, ha_iff⟩ := isContiguous_of_rank_interval hS hk_pos
      have hk_tot : k ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
        rw [card_fin2_grid]; omega
      have ha_tot : a ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
        rw [card_fin2_grid]; omega
      have hka : k ≤ a := by
        by_contra hlt
        rw [not_le] at hlt
        have ha_lt : a < Fintype.card (GridFin (fun _ : Fin n => 2)) := by
          rw [card_fin2_grid]; omega
        let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm ⟨a, ha_lt⟩)
        have hz : gridLexRank (fun _ : Fin n => 2) z = a := gridLexRank_orderIso_symm _ _
        exact Finset.disjoint_left.mp hdisj ((ha_iff z).mpr ⟨by omega, by omega⟩)
          (mem_lexInit.mpr (by omega))
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have hzero : weightLe S 0 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [mem_weightLe] at hx
          have hx0 : ∀ i : Fin n, (x i).val = 0 := fun i => by
            have := Finset.single_le_sum (f := fun j : Fin n => (x j).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hw0 : gridWeight x = 0 := Nat.eq_zero_of_le_zero hx.2
            rw [gridWeight_eq_sum] at hw0; omega
          have hrank0 : gridLexRank (fun _ : Fin n => 2) x = 0 := by
            by_contra hne0
            have hlt : 0 < gridLexRank (fun _ : Fin n => 2) x := Nat.pos_of_ne_zero hne0
            let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm
              ⟨0, lt_of_lt_of_le hlt (le_of_lt (gridLexRank_lt_card _ x))⟩)
            have hz0 : gridLexRank (fun _ : Fin n => 2) z = 0 := gridLexRank_orderIso_symm _ _
            have hz_lt : toLex z < toLex x := gridLexRank_lt_iff.mp (by omega)
            obtain ⟨i, _, hi⟩ := hz_lt
            have hlt_i : (z i).val < (x i).val := Fin.lt_def.mp hi
            rw [hx0 i] at hlt_i; omega
          have := (ha_iff x).mp hx.1
          omega
        rw [hzero]; simp
      · have hlt_eq : ∀ U : Finset (GridFin (fun _ : Fin n => 2)),
            weightLt U d = weightLe U (d - 1) := fun U => by
          ext x
          simp only [mem_weightLt, mem_weightLe]
          exact and_congr_right fun _ => by omega
        rw [hlt_eq]
        set m := Nat.log 2 (a + k - 1) + 1
        have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
        have hm_le_n : m ≤ n := by
          have hlt : a + k - 1 < 2 ^ n := by omega
          have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
          omega
        have hpow_le_last : 2 ^ (m - 1) ≤ a + k - 1 := Nat.pow_log_le_self 2 (by omega)
        have hlast_lt_pow : a + k ≤ 2 ^ m := by
          have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a + k - 1)
          rw [Nat.succ_eq_add_one] at hlt
          change a + k - 1 < 2 ^ m at hlt
          omega
        have hk_le_half : k ≤ 2 ^ (m - 1) := by
          have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
          omega
        have hm1_tot : 2 ^ (m - 1) ≤ Fintype.card (GridFin (fun _ : Fin n => 2)) := by
          rw [card_fin2_grid]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        -- Shared shift lemma for any contiguous subset in `[2^(m-1), 2^m)`.
        have hShiftBound : ∀ (U : Finset (GridFin (fun _ : Fin n => 2))) (ku : ℕ),
            IsContiguous U ku →
            (∀ x ∈ U, 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) x ∧
              gridLexRank (fun _ : Fin n => 2) x < 2 ^ m) →
            (weightLe U d).card ≤ (weightLe (cubeLexInit n 2 ku) (d - 1)).card := by
          intro U ku hU hU_range
          have hUcard := (isContiguous_iff.mp hU).1
          rcases Nat.eq_zero_or_pos ku with rfl | hku_pos
          · have hU0 : U = ∅ := Finset.card_eq_zero.mp hUcard
            rw [hU0]
            have h0 : weightLe (∅ : Finset (GridFin (fun _ : Fin n => 2))) d = ∅ := by
              ext x; simp [mem_weightLe]
            rw [h0]; simp
          · obtain ⟨au, hau_le, hau_iff⟩ := isContiguous_of_rank_interval hU hku_pos
            have hau_ge : 2 ^ (m - 1) ≤ au := by
              have hlt_n : au < Fintype.card (GridFin (fun _ : Fin n => 2)) := by
                rw [card_fin2_grid]; omega
              let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm ⟨au, hlt_n⟩)
              have hz : gridLexRank (fun _ : Fin n => 2) z = au := gridLexRank_orderIso_symm _ _
              exact hz ▸ (hU_range z ((hau_iff z).mpr ⟨by omega, by omega⟩)).1
            have hau_hi : au + ku ≤ 2 ^ m := by
              have hlt_n : au + ku - 1 < Fintype.card (GridFin (fun _ : Fin n => 2)) := by
                rw [card_fin2_grid]; omega
              let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm ⟨au + ku - 1, hlt_n⟩)
              have hz : gridLexRank (fun _ : Fin n => 2) z = au + ku - 1 :=
                gridLexRank_orderIso_symm _ _
              have := (hU_range z ((hau_iff z).mpr ⟨by omega, by omega⟩)).2
              omega
            let B := U.image (clearBit ⟨n - m, by omega⟩)
            have hB_iff : ∀ y, y ∈ B ↔ au - 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) y ∧
                gridLexRank (fun _ : Fin n => 2) y < (au - 2 ^ (m - 1)) + ku := by
              intro y
              constructor
              · intro hy
                obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy
                have hx := (hau_iff x).mp hxU
                have hf := (clearBit_rank_and_weight hm_pos hm_le_n x (by omega) (by omega)).1
                omega
              · rintro ⟨hy1, hy2⟩
                have hylt : gridLexRank (fun _ : Fin n => 2) y + 2 ^ (m - 1) <
                    Fintype.card (GridFin (fun _ : Fin n => 2)) := by
                  rw [card_fin2_grid]; omega
                let z := ofLex ((gridLexOrderIso (fun _ : Fin n => 2)).symm ⟨_, hylt⟩)
                have hz_rank : gridLexRank (fun _ : Fin n => 2) z =
                    gridLexRank (fun _ : Fin n => 2) y + 2 ^ (m - 1) :=
                  gridLexRank_orderIso_symm _ _
                have hzU : z ∈ U := (hau_iff z).mpr ⟨by omega, by omega⟩
                have hfz := (clearBit_rank_and_weight hm_pos hm_le_n z (by omega) (by omega)).1
                exact Finset.mem_image.mpr ⟨z, hzU, gridLexRank_injective _ (by omega)⟩
            have hB_card : B.card = ku := by
              rw [← hUcard]
              refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h => ?_
              have h1 := hU_range x₁ hx₁; have h2 := hU_range x₂ hx₂
              exact gridLexRank_injective _ (by
                rw [← (clearBit_rank_and_weight hm_pos hm_le_n x₁ h1.1 h1.2).1,
                  ← (clearBit_rank_and_weight hm_pos hm_le_n x₂ h2.1 h2.2).1, h])
            have hB_contig : IsContiguous B ku := isContiguous_iff.mpr
              ⟨hB_card, fun x y z hx hy hxz hzy => by
                rw [hB_iff] at hx hy ⊢
                have := gridLexRank_le_iff.mpr hxz; have := gridLexRank_le_iff.mpr hzy; omega⟩
            have hUB_wt : (weightLe U d).card = (weightLe B (d - 1)).card := by
              refine Finset.card_bij (fun x _ => clearBit ⟨n - m, by omega⟩ x) ?_ ?_ ?_
              · intro x hx
                rw [mem_weightLe] at hx ⊢
                have h1 := hU_range x hx.1
                have hw := (clearBit_rank_and_weight hm_pos hm_le_n x h1.1 h1.2).2
                exact ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, by omega⟩
              · intro x₁ hx₁ x₂ hx₂ h
                have h1 := hU_range x₁ (mem_weightLe.mp hx₁).1
                have h2 := hU_range x₂ (mem_weightLe.mp hx₂).1
                exact gridLexRank_injective _ (by
                  rw [← (clearBit_rank_and_weight hm_pos hm_le_n x₁ h1.1 h1.2).1,
                    ← (clearBit_rank_and_weight hm_pos hm_le_n x₂ h2.1 h2.2).1, h])
              · intro y hy
                rw [mem_weightLe] at hy
                obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy.1
                have h1 := hU_range x hxU
                have hw := (clearBit_rank_and_weight hm_pos hm_le_n x h1.1 h1.2).2
                exact ⟨x, mem_weightLe.mpr ⟨hxU, by omega⟩, rfl⟩
            rw [hUB_wt]
            exact card_weightLe_le_cubeLexInit_of_isContiguous ku (d - 1) B hB_contig
        by_cases hdm : m - 1 ≤ d
        · by_cases hdm_strict : m ≤ d
          · have hM_sub : cubeLexInit n 2 k ⊆ cubePrefix n 2 (m - 1) := by
              rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)]
              exact lexInit_mono _ hk_le_half
            have hM_full : weightLe (cubeLexInit n 2 k) (d - 1) = cubeLexInit n 2 k := by
              ext x; simp only [mem_weightLe, and_iff_left_iff_imp]; intro hx
              have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hM_sub hx)
              omega
            rw [hM_full, card_lexInit _ hk_tot, ← hScard]
            exact card_weightLe_le_card S d
          · have hd_eq : d = m - 1 := by omega
            by_cases hk_lt : k < 2 ^ (m - 1)
            · have hM_full : weightLe (cubeLexInit n 2 k) (d - 1) = cubeLexInit n 2 k := by
                ext x; simp only [mem_weightLe, and_iff_left_iff_imp]; intro hx
                have hxp : x ∈ cubePrefix n 2 (m - 1) :=
                  (cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)) ▸
                    lexInit_mono _ hk_le_half hx
                have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) hxp
                by_contra hgt
                have hflip0 : gridWeight (suffixFlip (m - 1) x) = 0 := by omega
                have hx_max : ∀ y ∈ cubePrefix n 2 (m - 1), toLex y ≤ toLex x := by
                  intro y hy
                  have hx_ones : ∀ i : Fin n, ¬ i.val < n - (m - 1) → (x i).val = 1 := by
                    intro i hi
                    have := Finset.single_le_sum (f := fun j : Fin n =>
                      (suffixFlip (m - 1) x j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    have h0 : (suffixFlip (m - 1) x i).val = 0 := by
                      rw [gridWeight_eq_sum] at hflip0; omega
                    simp only [suffixFlip, hi, ↓reduceIte] at h0
                    have := fin2_val_lt x i; omega
                  refine toLex_le_of_le fun i => ?_
                  by_cases hi : i.val < n - (m - 1)
                  · exact Fin.le_def.mpr (by rw [mem_cubePrefix.mp hy i hi]; exact Nat.zero_le _)
                  · exact Fin.le_def.mpr (by
                      rw [hx_ones i hi]; exact Nat.lt_succ_iff.mp (fin2_val_lt y i))
                have hsub : cubePrefix n 2 (m - 1) ⊆ lexInit (fun _ : Fin n => 2)
                    (gridLexRank (fun _ : Fin n => 2) x + 1) := fun y hy =>
                  mem_lexInit.mpr (Nat.lt_succ_of_le (gridLexRank_le_iff.mpr (hx_max y hy)))
                have hcard_le := Finset.card_le_card hsub
                rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega),
                  card_lexInit _ hm1_tot,
                  card_lexInit _ (Nat.succ_le_of_lt (gridLexRank_lt_card _ x))] at hcard_le
                have := mem_lexInit.mp hx
                omega
              rw [hM_full, card_lexInit _ hk_tot, ← hScard]
              exact card_weightLe_le_card S d
            · exact hShiftBound S k hS fun x hx => by have := (ha_iff x).mp hx; omega
        · have hdm2 : d ≤ m - 2 := by omega
          by_cases hCase1 : 2 ^ (m - 1) ≤ a
          · exact hShiftBound S k hS fun x hx => by have := (ha_iff x).mp hx; omega
          · have ha_lt_half : a < 2 ^ (m - 1) := lt_of_not_ge hCase1
            set k0 := 2 ^ (m - 1) - a
            set k1 := k - k0
            have hk0_pos : 0 < k0 := by omega
            have hk1_pos : 0 < k1 := by omega
            have hk0_lt : k0 < k := by omega
            let S0 := S.filter fun x => gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1)
            let S1 := S.filter fun x => 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) x
            have hS0_iff : ∀ x, x ∈ S0 ↔ a ≤ gridLexRank (fun _ : Fin n => 2) x ∧
                gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1) := by
              intro x; simp [S0, ha_iff]; omega
            have hS1_iff : ∀ x, x ∈ S1 ↔ 2 ^ (m - 1) ≤ gridLexRank (fun _ : Fin n => 2) x ∧
                gridLexRank (fun _ : Fin n => 2) x < a + k := by
              intro x; simp [S1, ha_iff]; omega
            have hS0_card : S0.card = k0 := by
              have heq : S0 = lexInit (fun _ : Fin n => 2) (2 ^ (m - 1)) \
                  lexInit (fun _ : Fin n => 2) a := by
                ext x; simp [hS0_iff, mem_lexInit]; omega
              rw [heq, Finset.card_sdiff_of_subset (lexInit_mono _ (le_of_lt ha_lt_half)),
                card_lexInit _ hm1_tot, card_lexInit _ ha_tot]
            have hS1_card : S1.card = k1 := by
              have hsplit := Finset.card_filter_add_card_filter_not (s := S)
                (fun x => gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1))
              have hS1_eq : S1 =
                  S.filter (fun x => ¬ gridLexRank (fun _ : Fin n => 2) x < 2 ^ (m - 1)) := by
                ext x; simp [S1]
              rw [← hS1_eq, hS0_card, hScard] at hsplit; omega
            have hS1_contig : IsContiguous S1 k1 := isContiguous_iff.mpr
              ⟨hS1_card, fun x y z hx hy hxz hzy => by
                rw [hS1_iff] at hx hy ⊢
                have := gridLexRank_le_iff.mpr hxz; have := gridLexRank_le_iff.mpr hzy; omega⟩
            have hS1_bound : (weightLe S1 d).card ≤ (weightLe (cubeLexInit n 2 k1) (d - 1)).card :=
              hShiftBound S1 k1 hS1_contig fun x hx => by have := (hS1_iff x).mp hx; omega
            let T := cubeLexInit n 2 k \ cubeLexInit n 2 k1
            have hk1_le : k1 ≤ k := by omega
            have hT_card : T.card = k0 := by
              rw [Finset.card_sdiff_of_subset (lexInit_mono _ hk1_le),
                card_lexInit _ hk_tot, card_lexInit _ (hk1_le.trans hk_tot)]
              omega
            have hT_sub_pref : T ⊆ cubePrefix n 2 (m - 1) := by
              rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)]
              intro x hx
              have := mem_lexInit.mp (Finset.mem_sdiff.mp hx).1
              exact mem_lexInit.mpr (by omega)
            have hS0_sub_pref : S0 ⊆ cubePrefix n 2 (m - 1) := by
              rw [cubePrefix_two_eq_cubeLexInit (show m - 1 ≤ n by omega)]
              intro x hx; exact mem_lexInit.mpr ((hS0_iff x).mp hx).2
            let flipS0 := S0.image (suffixFlip (m - 1))
            let flipT := T.image (suffixFlip (m - 1))
            have hflipS0_eq : flipS0 = cubeLexInit n 2 k0 :=
              suffixFlip_tail_eq_cubeLexInit (show m - 1 ≤ n by omega) (le_of_lt ha_lt_half)
                hS0_iff hS0_card
            have hflipT_contig : IsContiguous flipT k0 := by
              have h := suffixFlip_sdiff_isContiguous (show m - 1 ≤ n by omega) hk_le_half hk1_le
              rwa [show k - k1 = k0 by omega] at h
            have hflipT_disj : Disjoint flipT (cubeLexInit n 2 k0) := by
              rw [← hflipS0_eq, Finset.disjoint_left]
              intro y hyT hyS0
              obtain ⟨x₁, hx₁T, rfl⟩ := Finset.mem_image.mp hyT
              obtain ⟨x₂, hx₂S0, heq⟩ := Finset.mem_image.mp hyS0
              have hx_eq : x₁ = x₂ := suffixFlip_injective (m - 1) heq.symm
              have h1 := mem_lexInit.mp (Finset.mem_sdiff.mp hx₁T).1
              have h2 := ((hS0_iff x₂).mp hx₂S0).1
              rw [hx_eq] at h1; omega
            have hih_flip := ihk k0 hk0_lt (m - 1 - d) flipT hflipT_contig hflipT_disj
            have hcompl_S0 : (weightLe S0 d).card + (weightLt flipS0 (m - 1 - d)).card = k0 := by
              have hbij : (weightLt flipS0 (m - 1 - d)).card =
                  (S0.filter fun x => ¬ gridWeight x ≤ d).card := by
                refine Finset.card_bij (fun y _ => suffixFlip (m - 1) y) ?_ ?_ ?_
                · intro y hy
                  rw [mem_weightLt] at hy
                  obtain ⟨x, hxS0, rfl⟩ := Finset.mem_image.mp hy.1
                  rw [suffixFlip_invol]
                  have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hS0_sub_pref hxS0)
                  exact Finset.mem_filter.mpr ⟨hxS0, by omega⟩
                · intro _ _ _ _ h; exact suffixFlip_injective (m - 1) h
                · intro x hx
                  have hx' := Finset.mem_filter.mp hx
                  have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hS0_sub_pref hx'.1)
                  exact ⟨suffixFlip (m - 1) x, mem_weightLt.mpr
                    ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩, by omega⟩, suffixFlip_invol (m - 1) x⟩
              rw [hbij, ← hS0_card]
              exact card_weightLe_add_not S0 d
            have hcompl_T : (weightLe T (d - 1)).card + (weightLe flipT (m - 1 - d)).card = k0 := by
              have hbij : (weightLe flipT (m - 1 - d)).card =
                  (T.filter fun x => ¬ gridWeight x ≤ d - 1).card := by
                refine Finset.card_bij (fun y _ => suffixFlip (m - 1) y) ?_ ?_ ?_
                · intro y hy
                  rw [mem_weightLe] at hy
                  obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy.1
                  rw [suffixFlip_invol]
                  have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hT_sub_pref hxT)
                  exact Finset.mem_filter.mpr ⟨hxT, by omega⟩
                · intro _ _ _ _ h; exact suffixFlip_injective (m - 1) h
                · intro x hx
                  have hx' := Finset.mem_filter.mp hx
                  have hw := gridWeight_suffixFlip (show m - 1 ≤ n by omega) (hT_sub_pref hx'.1)
                  exact ⟨suffixFlip (m - 1) x, mem_weightLe.mpr
                    ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩, by omega⟩, suffixFlip_invol (m - 1) x⟩
              rw [hbij, ← hT_card]
              exact card_weightLe_add_not T (d - 1)
            rw [hflipS0_eq] at hcompl_S0
            have hS_split : (weightLe S d).card = (weightLe S0 d).card + (weightLe S1 d).card := by
              have hSu : S = S0 ∪ S1 := by
                ext x; simp only [Finset.mem_union, hS0_iff, hS1_iff, ha_iff]; omega
              have hSd : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h1 h2 => by
                have := (hS0_iff x).mp h1; have := (hS1_iff x).mp h2; omega
              conv_lhs => rw [hSu]
              exact card_weightLe_union_of_disjoint hSd d
            have hM_split : (weightLe (cubeLexInit n 2 k) (d - 1)).card =
                (weightLe (cubeLexInit n 2 k1) (d - 1)).card + (weightLe T (d - 1)).card := by
              have hMu : cubeLexInit n 2 k = cubeLexInit n 2 k1 ∪ T := by
                ext x; simp only [Finset.mem_union, Finset.mem_sdiff, T, mem_cubeLexInit]
                omega
              have hMd : Disjoint (cubeLexInit n 2 k1) T :=
                Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
              conv_lhs => rw [hMu]
              exact card_weightLe_union_of_disjoint hMd (d - 1)
            omega

end BooleanContiguous

end Papers.arxiv_2405_10277

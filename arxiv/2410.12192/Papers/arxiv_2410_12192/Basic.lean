module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.AntiHalesJewett
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Basic Definitions, Layer Slicing, and Color-Set Preliminaries

This module formalizes Section 1 and the introductory observations and layer-crossing lemma of
Section 2 of Michael Zheng's preprint *"Rainbow Combinatorial Lines in Hypercubes"*
(`arXiv:2410.12192`), together with the finite color-set and inclusion--exclusion helpers used in
the recursive bounds and `[3]^3` / `[3]^4` classifications.

## Main declarations

- `Papers.arxiv_2410_12192.hypercubeEquiv`: equivalence between `Fin n → Fin k` and the
  `{1, ..., k}`-indexed hypercube `Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}`.
- `Papers.arxiv_2410_12192.halesJewett_1963` and
  `Papers.arxiv_2410_12192.halesJewett_1963_iccOne`: Hales--Jewett's theorem on `Fin N → Fin k`
  and on `{1, ..., k}^N`.
- `Papers.arxiv_2410_12192.threeSquaredToNine`,
  `Papers.arxiv_2410_12192.threeSquaredToNine_ap_example`, and
  `Papers.arxiv_2410_12192.threeSquaredToNine_not_line`: bijection `[3]^2 ≃ [9]` sending
  `(1, 3), (2, 2), (3, 1)` to the arithmetic progression `{3, 5, 7}` which is not a combinatorial
  line.
- `Papers.arxiv_2410_12192.layerPoint`, `Papers.arxiv_2410_12192.hypercube_layer_partition`,
  `Papers.arxiv_2410_12192.antiHalesJewett_one_dim`, and
  `Papers.arxiv_2410_12192.line_meets_all_layers`: layer decomposition, `ah(k, 1) = k`, and
  the layer-crossing lemma.
- `Papers.arxiv_2410_12192.layerSlice`, `Papers.arxiv_2410_12192.layerColors`,
  `Papers.arxiv_2410_12192.layerExclColors`, and 3-set inclusion--exclusion helpers.

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Section 1 (`Anti_Hales_Jewett_Hypercubes.tex:32-54`): `hypercubeEquiv`,
  `antiHalesJewett_iccOne_iff`, `halesJewett_1963`, `halesJewett_1963_iccOne`,
  `threeSquaredToNine`.
- Unnumbered Section 2 observations and Lemma 2.4 (`Anti_Hales_Jewett_Hypercubes.tex:67-81`):
  `hypercube_layer_partition`, `antiHalesJewett_one_dim`, `line_meets_all_layers`.
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-! ### 1. Hypercubes, Combinatorial Lines, and Hales--Jewett (1963) -/

/-- Canonical equivalence between the `0`-indexed hypercube `Fin n → Fin k` and the
`{1, ..., k}`-indexed hypercube `Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}`. -/
def hypercubeEquiv (k n : ℕ) : (Fin n → Fin k) ≃ (Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}) :=
  Equiv.piCongrRight (fun _ ↦ Nat.finEquivIccOne k)

/-- Definitional equality for `hypercubeEquiv`. -/
theorem hypercubeEquiv_def (k n : ℕ) :
    hypercubeEquiv k n = Equiv.piCongrRight (fun _ ↦ Nat.finEquivIccOne k) := by
  unfold hypercubeEquiv; rfl

@[simp]
theorem hypercubeEquiv_apply (k n : ℕ) (v : Fin n → Fin k) (i : Fin n) :
    hypercubeEquiv k n v i = Nat.finEquivIccOne k (v i) := by
  rw [hypercubeEquiv_def]; rfl

@[simp]
theorem hypercubeEquiv_symm_apply (k n : ℕ)
    (v : Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}) (i : Fin n) :
    (hypercubeEquiv k n).symm v i = (Nat.finEquivIccOne k).symm (v i) := by
  rw [hypercubeEquiv_def]; rfl

/-- Bridge characterizing `IsAntiHalesJewett k n r` over `{1, ..., k}^n`. -/
theorem antiHalesJewett_iccOne_iff (k n r : ℕ) :
    IsAntiHalesJewett k n r ↔
      ∀ C : (Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}) → Fin r, Function.Surjective C →
        ∃ l : Line {x : ℕ // 1 ≤ x ∧ x ≤ k} (Fin n), l.IsRainbow C :=
  isAntiHalesJewett_iff_iccOne

/-- Hales--Jewett's theorem (1963): for every `k ≥ 1` and color count `r : ℕ`, there exists a
threshold dimension `N₀` such that for all `N ≥ N₀`, every `r`-coloring of `[k]^N` contains a
monochromatic combinatorial line. -/
theorem halesJewett_1963 (k r : ℕ) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C : (Fin N → Fin k) → Fin r,
      ∃ l : Line (Fin k) (Fin N), l.IsMono C :=
  Line.exists_fin_mono_line_ge k r hk

/-- Hales--Jewett's theorem (1963) stated on the `{1, ..., k}`-indexed hypercube `[k]^N`. -/
theorem halesJewett_1963_iccOne (k r : ℕ) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C : (Fin N → {x : ℕ // 1 ≤ x ∧ x ≤ k}) → Fin r,
      ∃ l : Line {x : ℕ // 1 ≤ x ∧ x ≤ k} (Fin N), l.IsMono C := by
  obtain ⟨N₀, hN₀⟩ := halesJewett_1963 k r hk
  refine ⟨N₀, fun N hN C ↦ ?_⟩
  obtain ⟨l, c, hc⟩ := hN₀ N hN (C ∘ hypercubeEquiv k N)
  refine ⟨l.map (Nat.finEquivIccOne k), c, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (Nat.finEquivIccOne k).surjective y
  have hmap : l.map (Nat.finEquivIccOne k) (Nat.finEquivIccOne k x) =
      hypercubeEquiv k N (l x) := by
    ext i
    simpa [Function.comp_def] using congrArg Subtype.val
      (congrFun (Line.map_apply (Nat.finEquivIccOne k) l x) i)
  rw [hmap]
  exact hc x

/-- The base-3 coordinate encoding `f(x, y) = 3 * (x - 1) + y` mapping `[3]^2` to `[9]`. -/
def threeSquaredToNine :
    (Fin 2 → {x : ℕ // 1 ≤ x ∧ x ≤ 3}) ≃ {x : ℕ // 1 ≤ x ∧ x ≤ 9} where
  toFun v := ⟨3 * ((v 0).1 - 1) + (v 1).1, by
    have h0 := (v 0).2
    have h1 := (v 1).2
    omega⟩
  invFun z := fun i ↦ if i = 0
    then ⟨(z.1 - 1) / 3 + 1, by have hz := z.2; omega⟩
    else ⟨(z.1 - 1) % 3 + 1, by have hz := z.2; omega⟩
  left_inv v := by
    ext i
    have h0 := (v 0).2
    have h1 := (v 1).2
    rcases i with ⟨_ | _ | m, hm⟩
    · simp only [Fin.zero_eta, ↓reduceIte]; omega
    · have hi : (⟨0 + 1, hm⟩ : Fin 2) = 1 := rfl
      rw [hi]
      simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      omega
    · omega
  right_inv z := by
    ext
    have hz := z.2
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    omega

/-- Definitional evaluation of `threeSquaredToNine`. -/
@[simp]
theorem threeSquaredToNine_apply (v : Fin 2 → {x : ℕ // 1 ≤ x ∧ x ≤ 3}) :
    (threeSquaredToNine v).1 = 3 * ((v 0).1 - 1) + (v 1).1 := by
  unfold threeSquaredToNine
  rfl

/-- Under `threeSquaredToNine`, the points `(1, 3)`, `(2, 2)`, `(3, 1)` map to the arithmetic
progression `3, 5, 7` in `{1, ..., 9}`. -/
theorem threeSquaredToNine_ap_example :
    let p1 : Fin 2 → {x : ℕ // 1 ≤ x ∧ x ≤ 3} :=
      fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨3, by omega⟩
    let p2 : Fin 2 → {x : ℕ // 1 ≤ x ∧ x ≤ 3} :=
      fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨2, by omega⟩
    let p3 : Fin 2 → {x : ℕ // 1 ≤ x ∧ x ≤ 3} :=
      fun i ↦ if i = 0 then ⟨3, by omega⟩ else ⟨1, by omega⟩
    (threeSquaredToNine p1).1 = 3 ∧
      (threeSquaredToNine p2).1 = 5 ∧
      (threeSquaredToNine p3).1 = 7 := by
  simp

/-- The triple `{(1, 3), (2, 2), (3, 1)}` mapped to `{3, 5, 7}` is not the image of any
combinatorial line in `[3]^2`. -/
theorem threeSquaredToNine_not_line :
    ¬ ∃ l : Line {x : ℕ // 1 ≤ x ∧ x ≤ 3} (Fin 2),
      Set.range (fun x ↦ (threeSquaredToNine (l x)).1) = ({3, 5, 7} : Set ℕ) := by
  rintro ⟨l, hl⟩
  have hmem : ∀ z ∈ ({3, 5, 7} : Set ℕ), ∃ x, (threeSquaredToNine (l x)).1 = z := by
    intro z hz
    rw [← hl] at hz
    exact hz
  obtain ⟨x1, hx1⟩ := hmem 3 (by simp)
  obtain ⟨x3, hx3⟩ := hmem 7 (by simp)
  simp only [threeSquaredToNine_apply] at hx1 hx3
  have h0_1 := (l x1 0).2
  have h1_1 := (l x1 1).2
  have h0_3 := (l x3 0).2
  have h1_3 := (l x3 1).2
  have hw0 : l.idxFun 0 = none :=
    Line.idxFun_eq_none_of_apply_coord_ne (l := l) (x₁ := x1) (x₂ := x3) (fun h ↦ by
      have hv := congrArg Subtype.val h
      omega)
  have hw1 : l.idxFun 1 = none :=
    Line.idxFun_eq_none_of_apply_coord_ne (l := l) (x₁ := x1) (x₂ := x3) (fun h ↦ by
      have hv := congrArg Subtype.val h
      omega)
  have h01 : l x1 0 = l x1 1 := by
    rw [l.apply_none x1 0 hw0, l.apply_none x1 1 hw1]
  have hv01 : (l x1 0).1 = (l x1 1).1 := congrArg Subtype.val h01
  omega

/-! ### 2. Layer Partition, Base Dimension, and Layer-Crossing Lemma -/

/-- The point of `Fin (n + 1) → α` in the `i`-th `t`-layer with projection `v : Fin n → α`. -/
def layerPoint {α : Type*} {n : ℕ} (t : Fin (n + 1)) (i : α) (v : Fin n → α) :
    Fin (n + 1) → α :=
  Fin.insertNth t i v

/-- Definitional equality for `layerPoint`. -/
theorem layerPoint_def {α : Type*} {n : ℕ} (t : Fin (n + 1)) (i : α) (v : Fin n → α) :
    layerPoint t i v = Fin.insertNth t i v := by
  unfold layerPoint; rfl

@[simp]
theorem layerPoint_coord {α : Type*} {n : ℕ} (t : Fin (n + 1)) (i : α) (v : Fin n → α) :
    layerPoint t i v t = i := by
  rw [layerPoint_def]
  exact Fin.insertNth_apply_same (α := fun _ ↦ α) t i v

@[simp]
theorem layerPoint_succAbove {α : Type*} {n : ℕ} (t : Fin (n + 1)) (i : α) (v : Fin n → α)
    (j : Fin n) : layerPoint t i v (t.succAbove j) = v j := by
  rw [layerPoint_def]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) t i v j

@[simp]
theorem removeNth_layerPoint {α : Type*} {n : ℕ} (t : Fin (n + 1)) (i : α) (v : Fin n → α) :
    Fin.removeNth t (layerPoint t i v) = v := by
  rw [layerPoint_def]
  exact Fin.removeNth_insertNth (α := fun _ ↦ α) t i v

theorem layerPoint_injective {α : Type*} {n : ℕ} (t : Fin (n + 1)) (i : α) :
    Function.Injective (layerPoint t i) := by
  intro v₁ v₂ h
  have := congrArg (Fin.removeNth t) h
  simpa using this

/-- Unnumbered Section 2 observation: along any coordinate `t : Fin (n + 1)`, the hypercube
`Fin (n + 1) → α` is partitioned into pairwise disjoint copies `Set.range (layerPoint t i)` of
`Fin n → α`. -/
theorem hypercube_layer_partition {α : Type*} {n : ℕ} (t : Fin (n + 1)) :
    (∀ i : α, Function.Injective (layerPoint t i)) ∧
    (∀ i j : α, i ≠ j → Disjoint (Set.range (layerPoint t i)) (Set.range (layerPoint t j))) ∧
    (⋃ i : α, Set.range (layerPoint t i)) = Set.univ := by
  refine ⟨layerPoint_injective t, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro w ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
    have hcoord := congrFun hv₂ t
    simp only [layerPoint_coord] at hcoord
    exact hij hcoord.symm
  · ext w
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨w t, Fin.removeNth t w, by
      rw [layerPoint_def]
      exact Fin.insertNth_self_removeNth t w⟩

/-- Unnumbered Section 2 observation: `ah(k, 1) = k` for all `k ≥ 1`. -/
theorem antiHalesJewett_one_dim {k : ℕ} (hk : 1 ≤ k) : antiHalesJewett k 1 = k :=
  antiHalesJewett_one_right hk

/-- Lemma 2.4: If a combinatorial line `l` in `Fin (n + 1) → α` contains points in distinct
`t`-layers `L_i` (`l x₁ t = i`) and `L_j` (`l x₂ t = j`) with `i ≠ j`, then `l` contains a point
in `L_h` for every `h : α` (namely `l h`, with `l h t = h`). -/
theorem line_meets_all_layers {α : Type*} {n : ℕ} (l : Line α (Fin (n + 1)))
    {t : Fin (n + 1)} {i j : α} (hij : i ≠ j) {x₁ x₂ : α}
    (hx₁ : l x₁ t = i) (hx₂ : l x₂ t = j) :
    ∀ h : α, l h ∈ Set.range (layerPoint t h) ∧ l h t = h := by
  have hne : l x₁ t ≠ l x₂ t := by rw [hx₁, hx₂]; exact hij
  obtain ⟨_, hlayer⟩ := l.exists_apply_coord_eq_of_ne hne
  intro h
  refine ⟨⟨Fin.removeNth t (l h), ?_⟩, Line.apply_coord_eq_of_ne hne h⟩
  rw [layerPoint_def]
  exact (hlayer h).symm

/-! ### 3. Layer Slices, Layer Color Sets, and Pillar Lemmas -/

/-- Restriction of a coloring `C : (Fin (n + 1) → α) → κ` to the `i`-th `t`-layer. -/
def layerSlice {α κ : Type*} {n : ℕ} (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) :
    (Fin n → α) → κ :=
  fun v ↦ C (layerPoint t i v)

/-- Definitional equality for `layerSlice`. -/
theorem layerSlice_def {α κ : Type*} {n : ℕ} (C : (Fin (n + 1) → α) → κ)
    (t : Fin (n + 1)) (i : α) :
    layerSlice C t i = fun v ↦ C (layerPoint t i v) := by
  unfold layerSlice; rfl

@[simp]
theorem layerSlice_apply {α κ : Type*} {n : ℕ} (C : (Fin (n + 1) → α) → κ)
    (t : Fin (n + 1)) (i : α) (v : Fin n → α) :
    layerSlice C t i v = C (Fin.insertNth t i v) := by
  rw [layerSlice_def]
  dsimp only
  rw [layerPoint_def]

theorem isRainbowFree_layerSlice {α κ : Type*} {n : ℕ} {C : (Fin (n + 1) → α) → κ}
    (hC : IsRainbowFree C) (t : Fin (n + 1)) (i : α) :
    IsRainbowFree (layerSlice C t i) := by
  simpa only [layerSlice_def, layerPoint_def] using hC.sliceLayer t i

/-- The finite set of colors appearing on the `i`-th `t`-layer of `C`. -/
def layerColors {α κ : Type*} [Fintype α] [DecidableEq κ] {n : ℕ}
    (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) : Finset κ :=
  Finset.univ.image (layerSlice C t i)

/-- Definitional equality for `layerColors`. -/
theorem layerColors_def {α κ : Type*} [Fintype α] [DecidableEq κ] {n : ℕ}
    (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) :
    layerColors C t i = Finset.univ.image (layerSlice C t i) := by
  unfold layerColors; rfl

@[simp]
theorem mem_layerColors_iff {α κ : Type*} [Fintype α] [DecidableEq κ] {n : ℕ}
    {C : (Fin (n + 1) → α) → κ} {t : Fin (n + 1)} {i : α} {c : κ} :
    c ∈ layerColors C t i ↔ ∃ v : Fin n → α, C (Fin.insertNth t i v) = c := by
  simp [layerColors_def]

theorem layerSlice_mem_layerColors {α κ : Type*} [Fintype α] [DecidableEq κ] {n : ℕ}
    (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) (v : Fin n → α) :
    C (Fin.insertNth t i v) ∈ layerColors C t i :=
  mem_layerColors_iff.mpr ⟨v, rfl⟩

/-- The union of `layerColors C t i` over all layers `i : α` equals the full image of `C`. -/
theorem layerColors_biUnion_eq_image {α κ : Type*} [Fintype α] [DecidableEq κ]
    {n : ℕ} (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) :
    Finset.univ.biUnion (fun i ↦ layerColors C t i) = Finset.univ.image C := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_layerColors_iff, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, v, rfl⟩
    exact ⟨Fin.insertNth t i v, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w t, Fin.removeNth t w, by rw [Fin.insertNth_self_removeNth]⟩

/-- For any rainbow-free coloring of `Fin (n + 1) → Fin k` (`1 ≤ k`), each `t`-layer uses
strictly fewer than `ah(k, n)` colors. -/
theorem layerColors_card_lt_antiHalesJewett {k n : ℕ} {κ : Type*} [DecidableEq κ]
    {C : (Fin (n + 1) → Fin k) → κ} (hC : IsRainbowFree C) (t : Fin (n + 1)) (i : Fin k) :
    (layerColors C t i).card < antiHalesJewett k n := by
  have hslice := isRainbowFree_layerSlice hC t i
  have hpos : 1 ≤ (layerColors C t i).card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr
      ⟨layerSlice C t i (fun _ ↦ i), mem_layerColors_iff.mpr ⟨fun _ ↦ i, rfl⟩⟩)
  exact (lt_antiHalesJewett_iff hpos).mpr fun h ↦
    let ⟨l, hl⟩ := h.exists_isRainbow_of_range_card rfl
    hslice l hl

/-- The set of colors appearing exclusively on the `i`-th `t`-layer of `C`. -/
def layerExclColors {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ] {n : ℕ}
    (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) : Finset κ :=
  (layerColors C t i).filter (fun c ↦ ∀ j : α, j ≠ i → c ∉ layerColors C t j)

/-- Definitional equality for `layerExclColors`. -/
theorem layerExclColors_def {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ] {n : ℕ}
    (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) :
    layerExclColors C t i =
      (layerColors C t i).filter (fun c ↦ ∀ j : α, j ≠ i → c ∉ layerColors C t j) := by
  unfold layerExclColors; rfl

@[simp]
theorem mem_layerExclColors_iff {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
    {n : ℕ} {C : (Fin (n + 1) → α) → κ} {t : Fin (n + 1)} {i : α} {c : κ} :
    c ∈ layerExclColors C t i ↔
      c ∈ layerColors C t i ∧ ∀ j : α, j ≠ i → c ∉ layerColors C t j := by
  rw [layerExclColors_def, Finset.mem_filter]

theorem layerExclColors_subset_layerColors {α κ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq κ] {n : ℕ} (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) :
    layerExclColors C t i ⊆ layerColors C t i := by
  intro c hc
  exact (mem_layerExclColors_iff.mp hc).1

theorem layerExclColors_disjoint_layerColors {α κ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq κ] {n : ℕ} (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) {i j : α}
    (hij : i ≠ j) : Disjoint (layerExclColors C t i) (layerColors C t j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  exact (mem_layerExclColors_iff.mp hci).2 j hij.symm hcj

theorem layerExclColors_disjoint {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
    {n : ℕ} (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) {i j : α} (hij : i ≠ j) :
    Disjoint (layerExclColors C t i) (layerExclColors C t j) :=
  (layerExclColors_disjoint_layerColors C t hij).mono_right
    (layerExclColors_subset_layerColors C t j)

/-- Partition of the total image of `C` into exclusive colors on layer `i` and colors appearing
on the remaining layers. -/
theorem card_image_eq_excl_add_otherLayers {α κ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq κ] {n : ℕ} (C : (Fin (n + 1) → α) → κ) (t : Fin (n + 1)) (i : α) :
    (Finset.univ.image C).card =
      (layerExclColors C t i).card +
        ((Finset.univ.filter (· ≠ i)).biUnion (fun j ↦ layerColors C t j)).card := by
  have hunion : Finset.univ.image C =
      layerExclColors C t i ∪
        (Finset.univ.filter (· ≠ i)).biUnion (fun j ↦ layerColors C t j) := by
    rw [← layerColors_biUnion_eq_image C t]
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      mem_layerExclColors_iff, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji
        by_cases hex : ∀ k ≠ j, c ∉ layerColors C t k
        · exact Or.inl ⟨hj, hex⟩
        · push Not at hex
          exact Or.inr hex
      · exact Or.inr ⟨j, hji, hj⟩
    · rintro (⟨hci, _⟩ | ⟨j, _, hcj⟩)
      · exact ⟨i, hci⟩
      · exact ⟨j, hcj⟩
  have hdisj : Disjoint (layerExclColors C t i)
      ((Finset.univ.filter (· ≠ i)).biUnion (fun j ↦ layerColors C t j)) := by
    rw [Finset.disjoint_left]
    intro c hci hother
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hother
    obtain ⟨j, hji, hcj⟩ := hother
    exact (mem_layerExclColors_iff.mp hci).2 j hji hcj
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- In a rainbow-free coloring of `Fin (n + 1) → Fin 3`, if the `i`-th point on the pillar line
through `v` carries a color exclusive to layer `i`, then the other two points on the pillar line
must share the exact same color. -/
theorem eq_otherLayers_of_mem_layerExclColors {κ : Type*} [DecidableEq κ] {n : ℕ}
    {C : (Fin (n + 1) → Fin 3) → κ} (hC : IsRainbowFree C) {t : Fin (n + 1)}
    {v : Fin n → Fin 3} {i j₁ j₂ : Fin 3} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hj₁₂ : j₁ ≠ j₂)
    (hex : C (Fin.insertNth t i v) ∈ layerExclColors C t i) :
    C (Fin.insertNth t j₁ v) = C (Fin.insertNth t j₂ v) := by
  by_contra hne
  have hinj : Function.Injective (fun x : Fin 3 ↦ C (Fin.insertNth t x v)) := by
    intro x₁ x₂ hx
    have hnot1 : ∀ y : Fin 3, y ≠ i → C (Fin.insertNth t i v) ≠ C (Fin.insertNth t y v) := by
      intro y hy heq
      have hm := (mem_layerExclColors_iff.mp hex).2 y hy
      exact hm (mem_layerColors_iff.mpr ⟨v, heq.symm⟩)
    rcases eq_or_ne x₁ i with hx₁ | hx₁ <;> rcases eq_or_ne x₂ i with hx₂ | hx₂
    · exact hx₁.trans hx₂.symm
    · rw [hx₁] at hx; exact absurd hx (hnot1 x₂ hx₂)
    · rw [hx₂] at hx; exact absurd hx.symm (hnot1 x₁ hx₁)
    · have hcase : ∀ y : Fin 3, y ≠ i → y = j₁ ∨ y = j₂ := fun y hy ↦ by omega
      rcases hcase x₁ hx₁ with h1 | h1 <;> rcases hcase x₂ hx₂ with h2 | h2
      · exact h1.trans h2.symm
      · rw [h1, h2] at hx; exact absurd hx hne
      · rw [h1, h2] at hx; exact absurd hx.symm hne
      · exact h1.trans h2.symm
  exact hC (Line.pillar t v) ((Line.isRainbow_pillar t v C).mpr hinj)

/-- Three-set union cardinality bound. -/
theorem card_union_three_le {κ : Type*} [DecidableEq κ] (A B C : Finset κ) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_le A B
  omega

/-- Three-set inclusion--exclusion identity in `ℕ` without subtraction truncation. -/
theorem card_union_three_add_inters {κ : Type*} [DecidableEq κ] (A B C : Finset κ) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have hinter : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [hdist] at h1
  rw [hinter] at h3
  omega

/-- Total union size expressed via exclusive colors on `A`, `B`, `C` plus pairwise-only and
triple-shared color counts (`Fin 3` layer decomposition). -/
theorem card_union_three_pairwise_decomp {κ : Type*} [DecidableEq κ] (A B C : Finset κ) :
    (A ∪ B ∪ C).card + ((A ∩ B) \ C).card + ((A ∩ C) \ B).card + ((B ∩ C) \ A).card +
        2 * (A ∩ B ∩ C).card =
      A.card + B.card + C.card := by
  have hmain := card_union_three_add_inters A B C
  have hsab : ((A ∩ B) \ C).card + (A ∩ B ∩ C).card = (A ∩ B).card := by
    have h := Finset.card_sdiff_add_card_inter (A ∩ B) C
    simpa only [Finset.inter_assoc] using h
  have hsac : ((A ∩ C) \ B).card + (A ∩ B ∩ C).card = (A ∩ C).card := by
    have h := Finset.card_sdiff_add_card_inter (A ∩ C) B
    have heq : A ∩ C ∩ B = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    simpa only [heq] using h
  have hsbc : ((B ∩ C) \ A).card + (A ∩ B ∩ C).card = (B ∩ C).card := by
    have h := Finset.card_sdiff_add_card_inter (B ∩ C) A
    have heq : B ∩ C ∩ A = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    simpa only [heq] using h
  omega

end Papers.arxiv_2410_12192

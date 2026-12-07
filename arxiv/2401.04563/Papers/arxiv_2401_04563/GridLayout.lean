module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgio Abelli, Maximilian Katzmann, Imran Khan, Olaf Maurer, Julius Pätzold, Paweł Pszona, and
Jan-David Salchow, "Joint Order Selection, Allocation, Batching and Picking for Large Scale
Warehouses", arXiv:2401.04563 (staged 2025-06-25), https://arxiv.org/abs/2401.04563. Original
paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2401_04563.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Cross-Aisle Grid Layout and Concrete JOSABPP Witnesses

Formalization of the two-dimensional three-cross-aisle zone layout from Section 5
("Generation of Instances") of `arXiv:2401.04563`, together
with metricity proofs and two non-degenerate intended-domain JOSABPP instances.

## Main declarations

- **Cross-aisle grid distance**: `Papers.arxiv_2401_04563.crossAisleDistInt`,
  `Papers.arxiv_2401_04563.crossAisleDist`, `Papers.arxiv_2401_04563.threeCrossAisleDist`,
  `Papers.arxiv_2401_04563.threeCrossAisleWarehouse`,
  `Papers.arxiv_2401_04563.threeCrossAisleWarehouse_isMetricZoneDist`.
- **Tour lower bound**: `Papers.arxiv_2401_04563.picklistCost_ge_roundTrip_of_mem`.
- **Sample multi-zone instance**: `Papers.arxiv_2401_04563.sampleGridJosabpp`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_coords_injective`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_hasSufficientInventory`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_hasNonemptyOrders`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_isMetricZoneDist`,
  `Papers.arxiv_2401_04563.sampleGridBatches`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_isFeasiblePlan`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_totalCost`,
  `Papers.arxiv_2401_04563.sampleGridJosabpp_pcpi`.
- **Order-selection gap witness**: `Papers.arxiv_2401_04563.orderSelectionGapJosabpp`,
  `Papers.arxiv_2401_04563.orderSelectionGapJosabpp_hasSufficientInventory`,
  `Papers.arxiv_2401_04563.orderSelectionGapJosabpp_hasNonemptyOrders`,
  `Papers.arxiv_2401_04563.orderSelectionGapJosabpp_isMetricZoneDist`,
  `Papers.arxiv_2401_04563.exists_feasible_orderSelectionGap_cost_two`,
  `Papers.arxiv_2401_04563.allOrders_orderSelectionGap_cost_ge`.

## Source correspondence

- `sections/experiments.tex`, Section 5 ("Generation of Instances"):
  `Papers.arxiv_2401_04563.crossAisleDistInt`, `Papers.arxiv_2401_04563.crossAisleDist`,
  `Papers.arxiv_2401_04563.threeCrossAisleDist`,
  `Papers.arxiv_2401_04563.threeCrossAisleWarehouse`,
  `Papers.arxiv_2401_04563.threeCrossAisleWarehouse_isMetricZoneDist`.
- `sections/experiments.tex`, Section 5 ("Impact of Order Selection", Table 5):
  `Papers.arxiv_2401_04563.orderSelectionGapJosabpp`,
  `Papers.arxiv_2401_04563.exists_feasible_orderSelectionGap_cost_two`,
  `Papers.arxiv_2401_04563.allOrders_orderSelectionGap_cost_ge`.
-/

public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators
open NNReal

/-! ### Cross-aisle grid distance and metricity -/

/-- Integer grid walking distance in a warehouse zone whose aisles (varying `.1` at fixed `.2`)
are freely walkable and whose cross-aisles (`c ∈ crossAisles`) allow movement across aisles. -/
@[expose]
def crossAisleDistInt (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty) (x y : ℤ × ℤ) : ℕ :=
  if x.2 = y.2 then (x.1 - y.1).natAbs
  else (x.2 - y.2).natAbs +
    (crossAisles.image (fun c ↦ (x.1 - c).natAbs + (c - y.1).natAbs)).min' (hc.image _)

/-- Definitional formula for `crossAisleDistInt`. -/
theorem crossAisleDistInt_def (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x y : ℤ × ℤ) :
    crossAisleDistInt crossAisles hc x y =
      if x.2 = y.2 then (x.1 - y.1).natAbs
      else (x.2 - y.2).natAbs +
        (crossAisles.image (fun c ↦ (x.1 - c).natAbs + (c - y.1).natAbs)).min' (hc.image _) :=
  rfl

private lemma crossAisleDistInt_of_eq (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    {x y : ℤ × ℤ} (hxy : x.2 = y.2) :
    crossAisleDistInt crossAisles hc x y = (x.1 - y.1).natAbs := by
  rw [crossAisleDistInt_def]
  split_ifs
  rfl

private lemma crossAisleDistInt_of_ne (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    {x y : ℤ × ℤ} (hxy : x.2 ≠ y.2) :
    crossAisleDistInt crossAisles hc x y =
      (x.2 - y.2).natAbs +
        (crossAisles.image (fun c ↦ (x.1 - c).natAbs + (c - y.1).natAbs)).min' (hc.image _) := by
  rw [crossAisleDistInt_def]
  split_ifs with heq
  · exact absurd heq hxy
  · rfl

@[simp, grind =]
theorem crossAisleDistInt_self (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x : ℤ × ℤ) : crossAisleDistInt crossAisles hc x x = 0 := by
  simp [crossAisleDistInt_def]

@[simp, grind =]
theorem crossAisleDistInt_eq_zero_iff (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x y : ℤ × ℤ) : crossAisleDistInt crossAisles hc x y = 0 ↔ x = y := by
  constructor
  · intro h
    rw [crossAisleDistInt_def] at h
    split_ifs at h with heq
    · have hx1 : x.1 = y.1 := by omega
      exact Prod.ext hx1 heq
    · have hpos : 0 < (x.2 - y.2).natAbs := by omega
      omega
  · rintro rfl
    exact crossAisleDistInt_self crossAisles hc x

/-- Symmetry of `crossAisleDistInt`. -/
theorem crossAisleDistInt_symm (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x y : ℤ × ℤ) :
    crossAisleDistInt crossAisles hc x y = crossAisleDistInt crossAisles hc y x := by
  rw [crossAisleDistInt_def, crossAisleDistInt_def]
  split_ifs with hxy hyx hyx
  · omega
  · exact absurd hxy.symm hyx
  · exact absurd hyx.symm hxy
  · have hfun :
        (fun c ↦ (x.1 - c).natAbs + (c - y.1).natAbs) =
          (fun c ↦ (y.1 - c).natAbs + (c - x.1).natAbs) :=
      funext fun c ↦ by omega
    have hy : (x.2 - y.2).natAbs = (y.2 - x.2).natAbs := by omega
    rw [hy, hfun]

/-- Upper bound for `crossAisleDistInt` via any cross-aisle `c ∈ crossAisles` when `x` and `y`
lie in distinct aisles. -/
theorem crossAisleDistInt_le_via (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    {x y : ℤ × ℤ} (hxy : x.2 ≠ y.2) {c : ℤ} (hc_mem : c ∈ crossAisles) :
    crossAisleDistInt crossAisles hc x y ≤
      (x.2 - y.2).natAbs + (x.1 - c).natAbs + (c - y.1).natAbs := by
  rw [crossAisleDistInt_of_ne crossAisles hc hxy]
  have hmin :
      (crossAisles.image (fun c' ↦ (x.1 - c').natAbs + (c' - y.1).natAbs)).min'
          (hc.image _) ≤
        (x.1 - c).natAbs + (c - y.1).natAbs :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc_mem)
  omega

private lemma exists_mem_min_crossAisle (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (a b : ℤ) :
    ∃ c ∈ crossAisles,
      (crossAisles.image (fun c' ↦ (a - c').natAbs + (c' - b).natAbs)).min' (hc.image _) =
        (a - c).natAbs + (c - b).natAbs := by
  have hmem := Finset.min'_mem
    (crossAisles.image (fun c' ↦ (a - c').natAbs + (c' - b).natAbs)) (hc.image _)
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨c, hc_mem, hc_eq.symm⟩

private lemma natAbs_sub_triangle (a b c : ℤ) :
    (a - c).natAbs ≤ (a - b).natAbs + (b - c).natAbs := by
  have h : a - c = (a - b) - (c - b) := by omega
  rw [h]
  have hle := Int.natAbs_sub_le (a - b) (c - b)
  omega

/-- Triangle inequality for `crossAisleDistInt`. -/
theorem crossAisleDistInt_triangle (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x y u : ℤ × ℤ) :
    crossAisleDistInt crossAisles hc x u ≤
      crossAisleDistInt crossAisles hc x y + crossAisleDistInt crossAisles hc y u := by
  by_cases hxu : x.2 = u.2
  · rw [crossAisleDistInt_of_eq crossAisles hc hxu]
    by_cases hxy : x.2 = y.2
    · have hyu : y.2 = u.2 := hxy.symm.trans hxu
      rw [crossAisleDistInt_of_eq crossAisles hc hxy, crossAisleDistInt_of_eq crossAisles hc hyu]
      exact natAbs_sub_triangle x.1 y.1 u.1
    · have hyu : y.2 ≠ u.2 := fun h ↦ hxy (hxu.trans h.symm)
      rw [crossAisleDistInt_of_ne crossAisles hc hxy, crossAisleDistInt_of_ne crossAisles hc hyu]
      obtain ⟨c₁, _, hc₁⟩ := exists_mem_min_crossAisle crossAisles hc x.1 y.1
      obtain ⟨c₂, _, hc₂⟩ := exists_mem_min_crossAisle crossAisles hc y.1 u.1
      rw [hc₁, hc₂]
      have h1 := natAbs_sub_triangle x.1 c₁ u.1
      have h2 := natAbs_sub_triangle c₁ y.1 u.1
      have h3 := natAbs_sub_triangle y.1 c₂ u.1
      omega
  · by_cases hxy : x.2 = y.2
    · have hyu : y.2 ≠ u.2 := fun h ↦ hxu (hxy.trans h)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_min_crossAisle crossAisles hc y.1 u.1
      have hxu_via := crossAisleDistInt_le_via crossAisles hc hxu hc_mem
      rw [crossAisleDistInt_of_eq crossAisles hc hxy,
        crossAisleDistInt_of_ne crossAisles hc hyu, hc_eq]
      have h1 := natAbs_sub_triangle x.1 y.1 c
      have hy : (x.2 - u.2).natAbs = (y.2 - u.2).natAbs := by omega
      omega
    · by_cases hyu : y.2 = u.2
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_min_crossAisle crossAisles hc x.1 y.1
        have hxu_via := crossAisleDistInt_le_via crossAisles hc hxu hc_mem
        rw [crossAisleDistInt_of_ne crossAisles hc hxy, hc_eq,
          crossAisleDistInt_of_eq crossAisles hc hyu]
        have h1 := natAbs_sub_triangle c y.1 u.1
        have hy : (x.2 - u.2).natAbs = (x.2 - y.2).natAbs := by omega
        omega
      · obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_mem_min_crossAisle crossAisles hc x.1 y.1
        obtain ⟨c₂, _, hc₂_eq⟩ := exists_mem_min_crossAisle crossAisles hc y.1 u.1
        have hxu_via := crossAisleDistInt_le_via crossAisles hc hxu hc₁_mem
        rw [crossAisleDistInt_of_ne crossAisles hc hxy, hc₁_eq,
          crossAisleDistInt_of_ne crossAisles hc hyu, hc₂_eq]
        have h2 := natAbs_sub_triangle x.2 y.2 u.2
        have h3 := natAbs_sub_triangle c₁ y.1 u.1
        have h4 := natAbs_sub_triangle y.1 c₂ u.1
        omega

/-- Nonnegative real grid walking distance within a zone with cross-aisles `crossAisles`. -/
@[expose]
def crossAisleDist (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty) (x y : ℤ × ℤ) : ℝ≥0 :=
  (crossAisleDistInt crossAisles hc x y : ℝ≥0)

/-- Definitional formula for `crossAisleDist`. -/
theorem crossAisleDist_def (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty) (x y : ℤ × ℤ) :
    crossAisleDist crossAisles hc x y = (crossAisleDistInt crossAisles hc x y : ℝ≥0) := rfl

@[simp, grind =]
theorem crossAisleDist_self (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty) (x : ℤ × ℤ) :
    crossAisleDist crossAisles hc x x = 0 := by
  simp [crossAisleDist_def]

@[simp, grind =]
theorem crossAisleDist_eq_zero_iff (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x y : ℤ × ℤ) :
    crossAisleDist crossAisles hc x y = 0 ↔ x = y := by
  simp [crossAisleDist_def]

/-- Symmetry of `crossAisleDist`. -/
theorem crossAisleDist_symm (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty) (x y : ℤ × ℤ) :
    crossAisleDist crossAisles hc x y = crossAisleDist crossAisles hc y x := by
  rw [crossAisleDist_def, crossAisleDist_def, crossAisleDistInt_symm]

/-- Triangle inequality for `crossAisleDist`. -/
theorem crossAisleDist_triangle (crossAisles : Finset ℤ) (hc : crossAisles.Nonempty)
    (x y u : ℤ × ℤ) :
    crossAisleDist crossAisles hc x u ≤
      crossAisleDist crossAisles hc x y + crossAisleDist crossAisles hc y u := by
  rw [crossAisleDist_def, crossAisleDist_def, crossAisleDist_def, ← Nat.cast_add]
  exact Nat.cast_le.mpr (crossAisleDistInt_triangle crossAisles hc x y u)

/-- Walking distance in the three-cross-aisle grid layout with cross-aisles at racks
`c₀`, `c₁`, and `c₂`. -/
@[expose] def threeCrossAisleDist (c₀ c₁ c₂ : ℤ) (x y : ℤ × ℤ) : ℝ≥0 :=
  crossAisleDist {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x y

/-- Definitional formula for `threeCrossAisleDist`. -/
theorem threeCrossAisleDist_def (c₀ c₁ c₂ : ℤ) (x y : ℤ × ℤ) :
    threeCrossAisleDist c₀ c₁ c₂ x y =
      crossAisleDist {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x y := rfl

@[simp, grind =]
theorem threeCrossAisleDist_self (c₀ c₁ c₂ : ℤ) (x : ℤ × ℤ) :
    threeCrossAisleDist c₀ c₁ c₂ x x = 0 :=
  crossAisleDist_self {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x

@[simp, grind =]
theorem threeCrossAisleDist_eq_zero_iff (c₀ c₁ c₂ : ℤ) (x y : ℤ × ℤ) :
    threeCrossAisleDist c₀ c₁ c₂ x y = 0 ↔ x = y :=
  crossAisleDist_eq_zero_iff {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x y

/-- Symmetry of `threeCrossAisleDist`. -/
theorem threeCrossAisleDist_symm (c₀ c₁ c₂ : ℤ) (x y : ℤ × ℤ) :
    threeCrossAisleDist c₀ c₁ c₂ x y = threeCrossAisleDist c₀ c₁ c₂ y x :=
  crossAisleDist_symm {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x y

/-- Triangle inequality for `threeCrossAisleDist`. -/
theorem threeCrossAisleDist_triangle (c₀ c₁ c₂ : ℤ) (x y u : ℤ × ℤ) :
    threeCrossAisleDist c₀ c₁ c₂ x u ≤
      threeCrossAisleDist c₀ c₁ c₂ x y + threeCrossAisleDist c₀ c₁ c₂ y u :=
  crossAisleDist_triangle {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x y u

private lemma crossAisleDistInt_three_of_ne {c₀ c₁ c₂ : ℤ} {x y : ℤ × ℤ} (hxy : x.2 ≠ y.2) :
    crossAisleDistInt {c₀, c₁, c₂} (Finset.insert_nonempty c₀ {c₁, c₂}) x y =
      (x.2 - y.2).natAbs +
        min ((x.1 - c₀).natAbs + (c₀ - y.1).natAbs)
          (min ((x.1 - c₁).natAbs + (c₁ - y.1).natAbs)
            ((x.1 - c₂).natAbs + (c₂ - y.1).natAbs)) := by
  rw [crossAisleDistInt_of_ne _ _ hxy]
  congr 1
  set f : ℤ → ℕ := fun c ↦ (x.1 - c).natAbs + (c - y.1).natAbs
  have hmem₀ : f c₀ ∈ ({c₀, c₁, c₂} : Finset ℤ).image f :=
    Finset.mem_image_of_mem f (Finset.mem_insert_self c₀ {c₁, c₂})
  have hmem₁ : f c₁ ∈ ({c₀, c₁, c₂} : Finset ℤ).image f :=
    Finset.mem_image_of_mem f (Finset.mem_insert_of_mem (Finset.mem_insert_self c₁ {c₂}))
  have hmem₂ : f c₂ ∈ ({c₀, c₁, c₂} : Finset ℤ).image f :=
    Finset.mem_image_of_mem f
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)))
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ _ (by
      rcases min_choice (f c₀) (min (f c₁) (f c₂)) with h0 | h12
      · rw [h0]; exact hmem₀
      · rw [h12]
        rcases min_choice (f c₁) (f c₂) with h1 | h2
        · rw [h1]; exact hmem₁
        · rw [h2]; exact hmem₂)
  · refine Finset.le_min' _ _ _ fun m hm ↦ ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact min_le_left _ _
    · rcases Finset.mem_insert.mp hc' with rfl | hc''
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [Finset.mem_singleton.mp hc'']
        exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- Real-valued walking distance along a single aisle in the three-cross-aisle grid. -/
theorem threeCrossAisleDist_of_eq {c₀ c₁ c₂ : ℤ} {x y : ℤ × ℤ} (hxy : x.2 = y.2) :
    (threeCrossAisleDist c₀ c₁ c₂ x y : ℝ) = ((x.1 - y.1).natAbs : ℝ) := by
  rw [threeCrossAisleDist_def, crossAisleDist_def, crossAisleDistInt_of_eq _ _ hxy]
  simp

/-- Real-valued walking distance between distinct aisles in the three-cross-aisle grid. -/
theorem threeCrossAisleDist_of_ne {c₀ c₁ c₂ : ℤ} {x y : ℤ × ℤ} (hxy : x.2 ≠ y.2) :
    (threeCrossAisleDist c₀ c₁ c₂ x y : ℝ) =
      (((x.2 - y.2).natAbs +
        min ((x.1 - c₀).natAbs + (c₀ - y.1).natAbs)
          (min ((x.1 - c₁).natAbs + (c₁ - y.1).natAbs)
            ((x.1 - c₂).natAbs + (c₂ - y.1).natAbs)) : ℕ) : ℝ) := by
  rw [threeCrossAisleDist_def, crossAisleDist_def, crossAisleDistInt_three_of_ne hxy]
  simp

/-- Warehouse instance equipped with the three-cross-aisle grid walking metric and conveyor
station `(0, 0)` in every zone. -/
@[expose] def threeCrossAisleWarehouse {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r})
    (orderArticles : Order → Multiset Article)
    (art : Item → Article)
    (loc : Item → WarehouseLocation Zone) :
    Warehouse Article Zone Order Item where
  vol := vol
  orderArticles := orderArticles
  art := art
  loc := loc
  depot _ := (0, 0)
  dist _ := threeCrossAisleDist c₀ c₁ c₂

@[simp, grind =]
theorem threeCrossAisleWarehouse_vol {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r}) (orderArticles : Order → Multiset Article)
    (art : Item → Article) (loc : Item → WarehouseLocation Zone) (a : Article) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).vol a = vol a := rfl

@[simp, grind =]
theorem threeCrossAisleWarehouse_orderArticles {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r}) (orderArticles : Order → Multiset Article)
    (art : Item → Article) (loc : Item → WarehouseLocation Zone) (o : Order) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).orderArticles o =
      orderArticles o := rfl

@[simp, grind =]
theorem threeCrossAisleWarehouse_art {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r}) (orderArticles : Order → Multiset Article)
    (art : Item → Article) (loc : Item → WarehouseLocation Zone) (i : Item) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).art i = art i := rfl

@[simp, grind =]
theorem threeCrossAisleWarehouse_loc {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r}) (orderArticles : Order → Multiset Article)
    (art : Item → Article) (loc : Item → WarehouseLocation Zone) (i : Item) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).loc i = loc i := rfl

@[simp, grind =]
theorem threeCrossAisleWarehouse_depot {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r}) (orderArticles : Order → Multiset Article)
    (art : Item → Article) (loc : Item → WarehouseLocation Zone) (z : Zone) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).depot z = (0, 0) := rfl

@[simp, grind =]
theorem threeCrossAisleWarehouse_dist {Article Zone Order Item : Type*} (c₀ c₁ c₂ : ℤ)
    (vol : Article → {r : ℝ // 0 < r}) (orderArticles : Order → Multiset Article)
    (art : Item → Article) (loc : Item → WarehouseLocation Zone) (z : Zone) (x y : ℤ × ℤ) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).dist z x y =
      threeCrossAisleDist c₀ c₁ c₂ x y := rfl

/-- Every three-cross-aisle warehouse satisfies the zone metricity axioms. -/
theorem threeCrossAisleWarehouse_isMetricZoneDist {Article Zone Order Item : Type*}
    (c₀ c₁ c₂ : ℤ) (vol : Article → {r : ℝ // 0 < r})
    (orderArticles : Order → Multiset Article)
    (art : Item → Article)
    (loc : Item → WarehouseLocation Zone) :
    (threeCrossAisleWarehouse c₀ c₁ c₂ vol orderArticles art loc).IsMetricZoneDist := by
  rw [Warehouse.isMetricZoneDist_iff]
  exact ⟨fun _ x ↦ threeCrossAisleDist_self c₀ c₁ c₂ x,
    fun _ x y ↦ threeCrossAisleDist_symm c₀ c₁ c₂ x y,
    fun _ x y u ↦ threeCrossAisleDist_triangle c₀ c₁ c₂ x y u⟩

/-! ### Tour lower bound via triangle inequality -/

private lemma walkChainCost_ge_direct {d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (htri : ∀ x y u, d x u ≤ d x y + d y u) (c prev : ℤ × ℤ) (ys : List (ℤ × ℤ)) :
    d prev c ≤ walkChainCost d c prev ys := by
  induction ys generalizing prev with
  | nil => rw [walkChainCost_nil]
  | cons y ys ih =>
    rw [walkChainCost_cons]
    have h1 := htri prev y c
    have h2 := ih y
    linarith

private lemma walkChainCost_ge_via_mem {d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (htri : ∀ x y u, d x u ≤ d x y + d y u) (c prev : ℤ × ℤ) {ys : List (ℤ × ℤ)} {w : ℤ × ℤ}
    (hw : w ∈ ys) :
    d prev w + d w c ≤ walkChainCost d c prev ys := by
  induction ys generalizing prev with
  | nil => simp at hw
  | cons y ys ih =>
    rw [walkChainCost_cons]
    rcases List.mem_cons.mp hw with rfl | hmem
    · have h1 := walkChainCost_ge_direct htri c w ys
      linarith
    · have h1 := htri prev y w
      have h2 := ih y hmem
      linarith

private lemma walkTourCost_ge_roundTrip {d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (htri : ∀ x y u, d x u ≤ d x y + d y u) (c : ℤ × ℤ) {xs : List (ℤ × ℤ)} {w : ℤ × ℤ}
    (hw : w ∈ xs) :
    d c w + d w c ≤ walkTourCost d c xs := by
  cases xs with
  | nil => simp at hw
  | cons x ys =>
    rw [walkTourCost_cons]
    rcases List.mem_cons.mp hw with rfl | hmem
    · have h1 := walkChainCost_ge_direct htri c w ys
      linarith
    · have h1 := htri c x w
      have h2 := walkChainCost_ge_via_mem htri c x hmem
      linarith

/-- Any picklist in a metric-distance warehouse whose items lie in zone `z` and which contains
item `i` has tour cost at least the round-trip distance between `W.depot z` and `W.coords i`. -/
theorem picklistCost_ge_roundTrip_of_mem {Article Zone Order Item : Type*}
    {W : Warehouse Article Zone Order Item} (hm : W.IsMetricZoneDist)
    {z : Zone} {p : List Item} (hz : ∀ j ∈ p, W.zoneOf j = z) {i : Item} (hi : i ∈ p) :
    W.distVal z (W.depot z) (W.coords i) + W.distVal z (W.coords i) (W.depot z) ≤
      picklistCost W p := by
  cases p with
  | nil => simp at hi
  | cons j js =>
    have hzj : W.zoneOf j = z := hz j List.mem_cons_self
    rw [picklistCost_cons, hzj]
    have htri : ∀ x y u, W.distVal z x u ≤ W.distVal z x y + W.distVal z y u := by
      intro x y u
      rw [Warehouse.distVal_def, Warehouse.distVal_def, Warehouse.distVal_def]
      exact_mod_cast ((Warehouse.isMetricZoneDist_iff W).mp hm).2.2 z x y u
    exact walkTourCost_ge_roundTrip htri (W.depot z) (List.mem_map_of_mem hi)

/-! ### Concrete multi-zone witness (`sampleGridJosabpp`) -/

/-- Concrete two-zone, two-article, two-order, four-item JOSABPP witness on the
three-cross-aisle grid (`c₀ = 0`, `c₁ = 50`, `c₂ = 100`) with duplicate articles in order `0`,
`itemGoal = 2`, `picklistVol = 3`, and `maxOrdersPerBatch = 2`. -/
@[expose] def sampleGridJosabpp : Josabpp (Fin 2) (Fin 2) (Fin 2) (Fin 4) where
  toWarehouse := threeCrossAisleWarehouse 0 50 100
    (fun a ↦ match a.1 with
      | 0 => ⟨1, zero_lt_one⟩
      | _ => ⟨2, by norm_num⟩)
    (fun o ↦ match o.1 with
      | 0 => {0, 0}
      | _ => {0, 1})
    (fun i ↦ match i.1 with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | _ => 1)
    (fun i ↦ match i.1 with
      | 0 => ⟨0, 1, 0⟩
      | 1 => ⟨0, 2, 0⟩
      | 2 => ⟨1, 50, 1⟩
      | _ => ⟨1, 52, 2⟩)
  itemGoal := 2
  picklistVol := ⟨3, by norm_num⟩
  maxOrdersPerBatch := 2

/-- The sample grid witness has distinct `(rack, aisle)` item coordinates across zones `0`
and `1`. -/
theorem sampleGridJosabpp_coords_injective :
    Function.Injective sampleGridJosabpp.toWarehouse.coords := by
  intro i j hij
  rw [Warehouse.coords_def, Warehouse.coords_def] at hij
  fin_cases i <;> fin_cases j <;> simp_all [sampleGridJosabpp]

/-- The sample grid witness satisfies `HasSufficientInventory`. -/
theorem sampleGridJosabpp_hasSufficientInventory :
    sampleGridJosabpp.toWarehouse.HasSufficientInventory := by
  rw [Warehouse.hasSufficientInventory_iff, Fin.sum_univ_two, Fin.sum_univ_four]
  rw [Multiset.le_iff_count]
  intro a
  fin_cases a <;> simp [sampleGridJosabpp]

/-- The sample grid witness satisfies `HasNonemptyOrders`. -/
theorem sampleGridJosabpp_hasNonemptyOrders :
    sampleGridJosabpp.toWarehouse.HasNonemptyOrders := by
  rw [Warehouse.hasNonemptyOrders_iff]
  intro o
  fin_cases o <;> simp [sampleGridJosabpp]

/-- The sample grid witness satisfies `IsMetricZoneDist`. -/
theorem sampleGridJosabpp_isMetricZoneDist :
    sampleGridJosabpp.toWarehouse.IsMetricZoneDist := by
  dsimp only [sampleGridJosabpp]
  exact threeCrossAisleWarehouse_isMetricZoneDist 0 50 100 _ _ _ _

/-- Explicit single-batch feasible plan `({0, 1}, {0, 1, 2, 3}, [⟨{0, 1}, {[0, 1], [2, 3]}⟩])`
covering both orders and both zones in `sampleGridJosabpp`. -/
@[expose] def sampleGridBatches : List (Batch (Fin 2) (Fin 4)) :=
  [⟨{0, 1}, {[0, 1], [2, 3]}⟩]

/-- Feasibility of the explicit plan `sampleGridBatches` for `sampleGridJosabpp`. -/
theorem sampleGridJosabpp_isFeasiblePlan :
    sampleGridJosabpp.IsFeasiblePlan {0, 1} {0, 1, 2, 3} sampleGridBatches := by
  rw [Josabpp.isFeasiblePlan_iff]
  have hpick_ne : ([0, 1] : List (Fin 4)) ≠ [2, 3] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_singleton _ _
  · ext o
    simp [sampleGridBatches, unionBatchOrders_cons, unionBatchOrders_nil]
  · intro b hb p hp
    simp only [sampleGridBatches, List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · intro b hb
    simp only [sampleGridBatches, List.mem_singleton] at hb
    subst hb
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · exact List.pairwise_singleton _ _
  · ext i
    simp [sampleGridBatches, unionBatchItems_cons, unionBatchItems_nil]
    tauto
  · intro b hb
    simp only [sampleGridBatches, List.mem_singleton] at hb
    subst hb
    rw [Batch.orderMultiset_def, Batch.picklistMultiset_def]
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_pair hpick_ne]
    ext a
    fin_cases a <;> simp [sampleGridJosabpp]
  · intro b hb p hp
    simp only [sampleGridBatches, List.mem_singleton] at hb
    subst hb
    rw [picklistSameZone_iff]
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          simp [Warehouse.zoneOf_def, sampleGridJosabpp]
  · intro b hb p hp
    simp only [sampleGridBatches, List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [picklistVolSum_cons, picklistVolSum_cons, picklistVolSum_nil, add_zero,
        Warehouse.volVal_def, Warehouse.volVal_def, Josabpp.picklistVolVal_def]
      norm_num [sampleGridJosabpp]
    · rw [picklistVolSum_cons, picklistVolSum_cons, picklistVolSum_nil, add_zero,
        Warehouse.volVal_def, Warehouse.volVal_def, Josabpp.picklistVolVal_def]
      norm_num [sampleGridJosabpp]
  · intro b hb
    simp only [sampleGridBatches, List.mem_singleton] at hb
    subst hb
    simp [sampleGridJosabpp]
  · decide

/-- Exact `totalCost` of `sampleGridBatches` on `sampleGridJosabpp`. -/
theorem sampleGridJosabpp_totalCost :
    totalCost sampleGridJosabpp.toWarehouse sampleGridBatches = 112 := by
  have hpick_ne : ([0, 1] : List (Fin 4)) ≠ [2, 3] := by decide
  rw [sampleGridBatches, totalCost_cons, totalCost_nil, add_zero, Batch.cost_def,
    Finset.sum_pair hpick_ne]
  have hz0 : sampleGridJosabpp.toWarehouse.zoneOf 0 = 0 := by
    rw [Warehouse.zoneOf_def]; rfl
  have hz2 : sampleGridJosabpp.toWarehouse.zoneOf 2 = 1 := by
    rw [Warehouse.zoneOf_def]; rfl
  have hc0 : sampleGridJosabpp.toWarehouse.coords 0 = (1, 0) := by
    rw [Warehouse.coords_def]; rfl
  have hc1 : sampleGridJosabpp.toWarehouse.coords 1 = (2, 0) := by
    rw [Warehouse.coords_def]; rfl
  have hc2 : sampleGridJosabpp.toWarehouse.coords 2 = (50, 1) := by
    rw [Warehouse.coords_def]; rfl
  have hc3 : sampleGridJosabpp.toWarehouse.coords 3 = (52, 2) := by
    rw [Warehouse.coords_def]; rfl
  have hd0 : sampleGridJosabpp.toWarehouse.depot 0 = (0, 0) := rfl
  have hd1 : sampleGridJosabpp.toWarehouse.depot 1 = (0, 0) := rfl
  have hp01 : picklistCost sampleGridJosabpp.toWarehouse [0, 1] = 4 := by
    rw [picklistCost_cons, hz0, hd0, List.map_cons, List.map_cons, List.map_nil, hc0, hc1,
      walkTourCost_cons, walkChainCost_cons, walkChainCost_nil,
      Warehouse.distVal_def, Warehouse.distVal_def, Warehouse.distVal_def]
    dsimp only [sampleGridJosabpp]
    rw [threeCrossAisleWarehouse_dist, threeCrossAisleWarehouse_dist,
      threeCrossAisleWarehouse_dist,
      threeCrossAisleDist_of_eq (by decide), threeCrossAisleDist_of_eq (by decide),
      threeCrossAisleDist_of_eq (by decide)]
    norm_num
  have hp23 : picklistCost sampleGridJosabpp.toWarehouse [2, 3] = 108 := by
    rw [picklistCost_cons, hz2, hd1, List.map_cons, List.map_cons, List.map_nil, hc2, hc3,
      walkTourCost_cons, walkChainCost_cons, walkChainCost_nil,
      Warehouse.distVal_def, Warehouse.distVal_def, Warehouse.distVal_def]
    dsimp only [sampleGridJosabpp]
    rw [threeCrossAisleWarehouse_dist, threeCrossAisleWarehouse_dist,
      threeCrossAisleWarehouse_dist,
      threeCrossAisleDist_of_ne (by decide), threeCrossAisleDist_of_ne (by decide),
      threeCrossAisleDist_of_ne (by decide)]
    norm_num
  rw [hp01, hp23]
  norm_num

/-- Exact picklist cost per item `pcpi` of `sampleGridBatches` on `sampleGridJosabpp`. -/
theorem sampleGridJosabpp_pcpi :
    pcpi sampleGridJosabpp.toWarehouse sampleGridBatches {0, 1, 2, 3} = 28 := by
  have hcard : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
  rw [pcpi_eq_div _ _ (by omega), sampleGridJosabpp_totalCost, hcard]
  norm_num

/-! ### Order-selection gap witness (`orderSelectionGapJosabpp`) -/

/-- Single-zone witness separating order-selection JOSABPP from all-orders JOSABPP on the
three-cross-aisle grid (`c₀ = 0`, `c₁ = 50`, `c₂ = 100`): item `0` lies adjacent to the depot at
`(0, 1, 0)`, while item `1` lies at `(0, 50, 99)`, with `itemGoal = 1`, `picklistVol = 2`, and
`maxOrdersPerBatch = 2`. -/
@[expose] def orderSelectionGapJosabpp : Josabpp (Fin 2) (Fin 1) (Fin 2) (Fin 2) where
  toWarehouse := threeCrossAisleWarehouse 0 50 100
    (fun _ ↦ ⟨1, zero_lt_one⟩)
    (fun o ↦ {o})
    (fun i ↦ i)
    (fun i ↦ match i.1 with
      | 0 => ⟨0, 1, 0⟩
      | _ => ⟨0, 50, 99⟩)
  itemGoal := 1
  picklistVol := ⟨2, by norm_num⟩
  maxOrdersPerBatch := 2

@[simp, grind =]
theorem orderSelectionGapJosabpp_volVal (a : Fin 2) :
    orderSelectionGapJosabpp.toWarehouse.volVal a = 1 := rfl

@[simp, grind =]
theorem orderSelectionGapJosabpp_orderArticles (o : Fin 2) :
    orderSelectionGapJosabpp.toWarehouse.orderArticles o = {o} := rfl

@[simp, grind =]
theorem orderSelectionGapJosabpp_art (i : Fin 2) :
    orderSelectionGapJosabpp.toWarehouse.art i = i := rfl

@[simp, grind =]
theorem orderSelectionGapJosabpp_zoneOf (i : Fin 2) :
    orderSelectionGapJosabpp.toWarehouse.zoneOf i = 0 :=
  Subsingleton.elim _ _

@[simp, grind =]
theorem orderSelectionGapJosabpp_itemGoal :
    orderSelectionGapJosabpp.itemGoal = 1 := rfl

@[simp, grind =]
theorem orderSelectionGapJosabpp_picklistVolVal :
    orderSelectionGapJosabpp.picklistVolVal = 2 := rfl

@[simp, grind =]
theorem orderSelectionGapJosabpp_maxOrdersPerBatch :
    orderSelectionGapJosabpp.maxOrdersPerBatch = 2 := rfl

/-- The order-selection gap witness satisfies `HasSufficientInventory`. -/
theorem orderSelectionGapJosabpp_hasSufficientInventory :
    orderSelectionGapJosabpp.toWarehouse.HasSufficientInventory := by
  rw [Warehouse.hasSufficientInventory_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [Multiset.le_iff_count]
  intro a
  fin_cases a <;> simp [orderSelectionGapJosabpp]

/-- The order-selection gap witness satisfies `HasNonemptyOrders`. -/
theorem orderSelectionGapJosabpp_hasNonemptyOrders :
    orderSelectionGapJosabpp.toWarehouse.HasNonemptyOrders := by
  rw [Warehouse.hasNonemptyOrders_iff]
  intro o
  fin_cases o <;> simp [orderSelectionGapJosabpp]

/-- The order-selection gap witness satisfies `IsMetricZoneDist`. -/
theorem orderSelectionGapJosabpp_isMetricZoneDist :
    orderSelectionGapJosabpp.toWarehouse.IsMetricZoneDist := by
  dsimp only [orderSelectionGapJosabpp]
  exact threeCrossAisleWarehouse_isMetricZoneDist 0 50 100 _ _ _ _

/-- With order selection (`itemGoal = 1`), `orderSelectionGapJosabpp` admits a feasible plan
achieving total cost `2` and `pcpi = 2`. -/
theorem exists_feasible_orderSelectionGap_cost_two :
    ∃ O I B,
      orderSelectionGapJosabpp.IsFeasiblePlan O I B ∧
      totalCost orderSelectionGapJosabpp.toWarehouse B = 2 ∧
      pcpi orderSelectionGapJosabpp.toWarehouse B I = 2 := by
  have hcost : totalCost orderSelectionGapJosabpp.toWarehouse [⟨{0}, {[0]}⟩] = 2 := by
    rw [totalCost_cons, totalCost_nil, add_zero, Batch.cost_def, Finset.sum_singleton,
      picklistCost_singleton]
    have hz : orderSelectionGapJosabpp.toWarehouse.zoneOf 0 = 0 := Subsingleton.elim _ _
    have hc : orderSelectionGapJosabpp.toWarehouse.coords 0 = (1, 0) := by
      rw [Warehouse.coords_def]; rfl
    have hd : orderSelectionGapJosabpp.toWarehouse.depot 0 = (0, 0) := rfl
    rw [hz, hc, hd, Warehouse.distVal_def, Warehouse.distVal_def]
    dsimp only [orderSelectionGapJosabpp]
    rw [threeCrossAisleWarehouse_dist, threeCrossAisleWarehouse_dist,
      threeCrossAisleDist_of_eq (by decide), threeCrossAisleDist_of_eq (by decide)]
    norm_num
  refine ⟨{0}, {0}, [⟨{0}, {[0]}⟩], ?_, hcost, ?_⟩
  · rw [Josabpp.isFeasiblePlan_iff]
    refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · ext o
      simp [unionBatchOrders_cons, unionBatchOrders_nil]
    · intro b hb p hp
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact ⟨by decide, by decide⟩
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [Finset.coe_singleton]
      exact Set.pairwise_singleton _ _
    · ext i
      simp [unionBatchItems_cons, unionBatchItems_nil]
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [Batch.orderMultiset_def, Batch.picklistMultiset_def]
      simp [orderSelectionGapJosabpp]
    · intro b hb p hp
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact picklistSameZone_singleton _ _
    · intro b hb p hp
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [Finset.mem_singleton] at hp
      subst hp
      rw [picklistVolSum_cons, picklistVolSum_nil, add_zero, Warehouse.volVal_def,
        Josabpp.picklistVolVal_def]
      norm_num [orderSelectionGapJosabpp]
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp [orderSelectionGapJosabpp]
    · decide
  · have hcard : ({0} : Finset (Fin 2)).card = 1 := Finset.card_singleton 0
    rw [pcpi_eq_div _ _ (by omega), hcost, hcard]
    norm_num

private lemma mem_multiset_sum_finset {α β : Type*} (s : Finset β)
    (f : β → Multiset α) {a : α} (ha : a ∈ ∑ x ∈ s, f x) :
    ∃ x ∈ s, a ∈ f x := by
  classical
  induction s using Finset.induction with
  | empty => simp at ha
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Multiset.mem_add] at ha
    rcases ha with ha_b | ha_s
    · exact ⟨b, Finset.mem_insert_self b s, ha_b⟩
    · obtain ⟨x, hx, hax⟩ := ih ha_s
      exact ⟨x, Finset.mem_insert_of_mem hx, hax⟩

private lemma list_sum_nonneg {α : Type*} (xs : List α) (f : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (hf x List.mem_cons_self)
      (ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))

private lemma list_le_sum_of_mem {α : Type*} (xs : List α) (f : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) {a : α} (ha : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hsum_nonneg := list_sum_nonneg xs f (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))
      linarith
    · have hx0 : 0 ≤ f x := hf x List.mem_cons_self
      have hih := ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) hmem
      linarith

/-- Without order selection (`IsAllOrdersFeasiblePlan`), every feasible plan for
`orderSelectionGapJosabpp` incurs `totalCost ≥ 298` and `pcpi ≥ 149`. -/
theorem allOrders_orderSelectionGap_cost_ge {O : Finset (Fin 2)} {I : Finset (Fin 2)}
    {B : List (Batch (Fin 2) (Fin 2))}
    (h : orderSelectionGapJosabpp.IsAllOrdersFeasiblePlan O I B) :
    298 ≤ totalCost orderSelectionGapJosabpp.toWarehouse B ∧
      149 ≤ pcpi orderSelectionGapJosabpp.toWarehouse B I := by
  rw [Josabpp.isAllOrdersFeasiblePlan_iff] at h
  rcases h with ⟨hfeas, hO⟩
  rw [Josabpp.isFeasiblePlan_iff] at hfeas
  rcases hfeas with ⟨_, hO_eq, _, _, _, _, hmatch, _, _, _, hgoal⟩
  have h1_mem_O : (1 : Fin 2) ∈ O := by
    rw [hO]
    exact Finset.mem_univ 1
  rw [hO_eq, mem_unionBatchOrders_iff] at h1_mem_O
  obtain ⟨b, hbB, h1_mem_b⟩ := h1_mem_O
  have h1_order : (1 : Fin 2) ∈ b.orderMultiset orderSelectionGapJosabpp.toWarehouse := by
    rw [Batch.orderMultiset_def]
    rw [← Finset.add_sum_erase b.orders _ h1_mem_b, Multiset.mem_add]
    left
    simp [orderSelectionGapJosabpp]
  rw [hmatch b hbB, Batch.picklistMultiset_def] at h1_order
  obtain ⟨p, hp_mem, h1_art⟩ := mem_multiset_sum_finset b.picklists _ h1_order
  simp only [Multiset.mem_coe, List.mem_map] at h1_art
  obtain ⟨i, hip, hi_art⟩ := h1_art
  have hi_eq : i = 1 := by simpa [orderSelectionGapJosabpp] using hi_art
  subst hi_eq
  have hz : ∀ j ∈ p, orderSelectionGapJosabpp.toWarehouse.zoneOf j = (0 : Fin 1) :=
    fun j _ ↦ Subsingleton.elim _ _
  have hp_ge := picklistCost_ge_roundTrip_of_mem orderSelectionGapJosabpp_isMetricZoneDist hz hip
  have hc1 : orderSelectionGapJosabpp.toWarehouse.coords 1 = (50, 99) := by
    rw [Warehouse.coords_def]; rfl
  have hd0 : orderSelectionGapJosabpp.toWarehouse.depot 0 = (0, 0) := rfl
  have hdist_go :
      orderSelectionGapJosabpp.toWarehouse.distVal 0 (0, 0) (50, 99) = 149 := by
    rw [Warehouse.distVal_def]
    dsimp only [orderSelectionGapJosabpp]
    rw [threeCrossAisleWarehouse_dist, threeCrossAisleDist_of_ne (by decide)]
    norm_num
  have hdist_ret :
      orderSelectionGapJosabpp.toWarehouse.distVal 0 (50, 99) (0, 0) = 149 := by
    rw [Warehouse.distVal_def]
    dsimp only [orderSelectionGapJosabpp]
    rw [threeCrossAisleWarehouse_dist, threeCrossAisleDist_of_ne (by decide)]
    norm_num
  rw [hc1, hd0, hdist_go, hdist_ret] at hp_ge
  have hb_ge : picklistCost orderSelectionGapJosabpp.toWarehouse p ≤
      b.cost orderSelectionGapJosabpp.toWarehouse := by
    rw [Batch.cost_def]
    exact Finset.single_le_sum (fun p' _ ↦ picklistCost_nonneg _ p') hp_mem
  have hB_ge : b.cost orderSelectionGapJosabpp.toWarehouse ≤
      totalCost orderSelectionGapJosabpp.toWarehouse B := by
    rw [totalCost_def]
    exact list_le_sum_of_mem B (Batch.cost orderSelectionGapJosabpp.toWarehouse)
      (fun b' _ ↦ Batch.cost_nonneg _ b') hbB
  have hcost_ge : 298 ≤ totalCost orderSelectionGapJosabpp.toWarehouse B := by linarith
  refine ⟨hcost_ge, ?_⟩
  have hI_pos : 0 < I.card := by
    have h1 : (1 : ℕ) ≤ I.card := by simpa [orderSelectionGapJosabpp] using hgoal
    omega
  have hI_le : (I.card : ℝ) ≤ 2 := by
    have hle : I.card ≤ 2 := by simpa using Finset.card_le_univ I
    exact_mod_cast hle
  have hI_pos_real : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_pos
  rw [pcpi_eq_div _ _ hI_pos, le_div_iff₀ hI_pos_real]
  nlinarith

end Papers.arxiv_2401_04563

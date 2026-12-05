module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Algorithms Compatible with Overlap-Greedy (Section 3)

Formalization of the lower bound in Section 3 (`main.tex:429-437`) of Steven van den Broek,
Wouter Meulemans, and Bettina Speckmann, *Greedy Monochromatic Island Partitions*
(`arXiv:2402.13340`): any algorithm returning an island partition compatible with an overlap-greedy
cover has approximation ratio `Ω(max {Opt_P, √n})`.

## Main definitions

* `Papers.arxiv_2402_13340.gridPoints`, `Papers.arxiv_2402_13340.gridColor`: the `k × (k + 1)`
  interleaved vertical-blue / horizontal-red grid instance with `n = 2k(k + 1)` points.

## Main results

* `Papers.arxiv_2402_13340.overlapGreedy_grid_exact`: every overlap-greedy run on the grid
  returns exactly the `k` vertical blue columns and `k` horizontal red rows.
* `Papers.arxiv_2402_13340.compatible_grid_card_ge`: any island partition compatible with the
  overlap-greedy cover has cardinality at least `2k + k^2`.
* `Papers.arxiv_2402_13340.optPartition_grid_eq`: `Opt_P = 2k + 1` on the grid instance.
* `Papers.arxiv_2402_13340.overlapGreedy_compatible_approxRatio_lower`: Section 3 lower bound
  lemma (`main.tex:429-431`) with explicit constant `1 / 6`.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Grid Construction -/

/-- Blue grid point `(2(i + 1), 2j + 1)` for `i ∈ {0, ..., k - 1}` and `j ∈ {0, ..., k}`. -/
noncomputable def gridBluePt {k : ℕ} (i : Fin k) (j : Fin (k + 1)) : Point :=
  pt (2 * ((i.val + 1 : ℕ) : ℝ)) (2 * (j.val : ℝ) + 1)

/-- Red grid point `(2i + 1, 2(j + 1))` for `j ∈ {0, ..., k - 1}` and `i ∈ {0, ..., k}`. -/
noncomputable def gridRedPt {k : ℕ} (j : Fin k) (i : Fin (k + 1)) : Point :=
  pt (2 * (i.val : ℝ) + 1) (2 * ((j.val + 1 : ℕ) : ℝ))

/-- Set of all blue points in the `k`-grid. -/
noncomputable def gridBlueSet (k : ℕ) : Finset Point :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin k × Fin (k + 1) ↦ gridBluePt p.1 p.2

/-- Set of all red points in the `k`-grid. -/
noncomputable def gridRedSet (k : ℕ) : Finset Point :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin k × Fin (k + 1) ↦ gridRedPt p.1 p.2

/-- The `k`-grid instance of `2k(k + 1)` colored points (Section 3, `main.tex:433`). -/
noncomputable def gridPoints (k : ℕ) : Finset Point :=
  gridBlueSet k ∪ gridRedSet k

/-- Coloring of the `k`-grid (`true` for blue, `false` for red). -/
noncomputable def gridColor (k : ℕ) (p : Point) : Bool :=
  @decide (p ∈ gridBlueSet k) (Classical.propDecidable _)

/-- The `i`-th full vertical blue column island of `k + 1` points. -/
noncomputable def blueCol (k : ℕ) (i : Fin k) : Finset Point :=
  Finset.univ.image (gridBluePt i)

/-- The `j`-th full horizontal red row island of `k + 1` points. -/
noncomputable def redRow (k : ℕ) (j : Fin k) : Finset Point :=
  Finset.univ.image (gridRedPt j)

/-- The `j`-th horizontal blue row island of `k` points (used in the optimal partition). -/
noncomputable def blueRow (k : ℕ) (j : Fin (k + 1)) : Finset Point :=
  Finset.univ.image fun i : Fin k ↦ gridBluePt i j

private lemma gridBluePt_inj {k : ℕ} {i₁ i₂ : Fin k} {j₁ j₂ : Fin (k + 1)}
    (h : gridBluePt i₁ j₁ = gridBluePt i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [gridBluePt, pt_inj] at h
  have hi : i₁.val = i₂.val := by
    have : ((i₁.val + 1 : ℕ) : ℝ) = ((i₂.val + 1 : ℕ) : ℝ) := by linarith
    have : i₁.val + 1 = i₂.val + 1 := Nat.cast_injective this
    omega
  have hj : j₁.val = j₂.val := by
    have : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith
    exact Nat.cast_injective this
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private lemma gridRedPt_inj {k : ℕ} {j₁ j₂ : Fin k} {i₁ i₂ : Fin (k + 1)}
    (h : gridRedPt j₁ i₁ = gridRedPt j₂ i₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  simp only [gridRedPt, pt_inj] at h
  have hi : i₁.val = i₂.val := by
    have : (i₁.val : ℝ) = (i₂.val : ℝ) := by linarith
    exact Nat.cast_injective this
  have hj : j₁.val = j₂.val := by
    have : ((j₁.val + 1 : ℕ) : ℝ) = ((j₂.val + 1 : ℕ) : ℝ) := by linarith
    have : j₁.val + 1 = j₂.val + 1 := Nat.cast_injective this
    omega
  exact ⟨Fin.ext hj, Fin.ext hi⟩

private lemma gridBluePt_ne_gridRedPt {k : ℕ} (i : Fin k) (j : Fin (k + 1))
    (j' : Fin k) (i' : Fin (k + 1)) : gridBluePt i j ≠ gridRedPt j' i' := by
  intro h
  have hx := congr_arg (fun p : Point ↦ p 0) h
  simp only [gridBluePt, gridRedPt, pt_zero] at hx
  have hnat : (2 * (i.val + 1) : ℕ) = 2 * i'.val + 1 := by
    exact Nat.cast_injective (R := ℝ) (by push_cast at hx ⊢; linarith)
  omega

private lemma disjoint_gridBlueSet_gridRedSet (k : ℕ) :
    Disjoint (gridBlueSet k) (gridRedSet k) := by
  rw [Finset.disjoint_left]
  intro p hpB hpR
  rcases Finset.mem_image.mp hpB with ⟨⟨i, j⟩, _, rfl⟩
  rcases Finset.mem_image.mp hpR with ⟨⟨j', i'⟩, _, heq⟩
  exact gridBluePt_ne_gridRedPt i j j' i' heq.symm

private lemma gridColor_blue {k : ℕ} {p : Point} (hp : p ∈ gridBlueSet k) :
    gridColor k p = true := by
  unfold gridColor; simp [hp]

private lemma gridColor_red {k : ℕ} {p : Point} (hp : p ∈ gridRedSet k) :
    gridColor k p = false := by
  unfold gridColor
  have hnot : p ∉ gridBlueSet k :=
    Finset.disjoint_right.mp (disjoint_gridBlueSet_gridRedSet k) hp
  simp [hnot]

private lemma card_gridBlueSet (k : ℕ) : (gridBlueSet k).card = k * (k + 1) := by
  unfold gridBlueSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    rcases gridBluePt_inj hab with ⟨h1, h2⟩
    exact Prod.ext h1 h2

private lemma card_gridRedSet (k : ℕ) : (gridRedSet k).card = k * (k + 1) := by
  unfold gridRedSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    rcases gridRedPt_inj hab with ⟨h1, h2⟩
    exact Prod.ext h1 h2

/-- The `k`-grid has exactly `2 * k * (k + 1)` points. -/
theorem card_gridPoints (k : ℕ) : (gridPoints k).card = 2 * k * (k + 1) := by
  unfold gridPoints
  rw [Finset.card_union_of_disjoint (disjoint_gridBlueSet_gridRedSet k),
    card_gridBlueSet, card_gridRedSet]
  ring

private lemma card_blueCol (k : ℕ) (i : Fin k) : (blueCol k i).card = k + 1 := by
  unfold blueCol
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact (gridBluePt_inj hab).2

private lemma card_redRow (k : ℕ) (j : Fin k) : (redRow k j).card = k + 1 := by
  unfold redRow
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact (gridRedPt_inj hab).2

private lemma card_blueRow (k : ℕ) (j : Fin (k + 1)) : (blueRow k j).card = k := by
  unfold blueRow
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact (gridBluePt_inj hab).1

private lemma convexHull_coord_eq {I : Finset Point} {coord : Fin 2} {c : ℝ}
    (h : ∀ p ∈ I, p coord = c) {x : Point} (hx : x ∈ convexHull ℝ (I : Set Point)) :
    x coord = c := by
  have hconv : Convex ℝ {p : Point | p coord = c} := by
    intro a ha b hb u v hu hv huv
    change (u • a + v • b) coord = c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ha, hb]
    linear_combination c * huv
  exact convexHull_min (fun p hp ↦ h p hp) hconv hx

private lemma isMonochromaticIsland_blueCol (k : ℕ) (i : Fin k) :
    IsMonochromaticIsland (gridPoints k) (gridColor k) (blueCol k i) := by
  rw [isMonochromaticIsland_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanGeometry.isIslandIn_iff_subset]
    refine ⟨fun p hp ↦ ?_, fun p hpS hpH ↦ ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩)
    · have hx : p 0 = 2 * ((i.val + 1 : ℕ) : ℝ) :=
        convexHull_coord_eq (coord := 0) (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩; simp [gridBluePt]) hpH
      rcases Finset.mem_union.mp hpS with hpB | hpR
      · rcases Finset.mem_image.mp hpB with ⟨⟨i', j'⟩, _, rfl⟩
        simp only [gridBluePt, pt_zero] at hx
        have hi : i' = i := Fin.ext (by
          have : i'.val + 1 = i.val + 1 := Nat.cast_injective (R := ℝ) (by linarith)
          omega)
        exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, by rw [hi]⟩
      · rcases Finset.mem_image.mp hpR with ⟨⟨j', i'⟩, _, rfl⟩
        simp only [gridRedPt, pt_zero] at hx
        have : (2 * i'.val + 1 : ℕ) = 2 * (i.val + 1) :=
          Nat.cast_injective (R := ℝ) (by push_cast at hx ⊢; linarith)
        omega
  · exact ⟨gridBluePt i ⟨0, Nat.succ_pos k⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  · rw [isMonochromatic_iff]
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j₂, _, rfl⟩
    rw [gridColor_blue (Finset.mem_image.mpr ⟨(i, j₁), by simp, rfl⟩),
      gridColor_blue (Finset.mem_image.mpr ⟨(i, j₂), by simp, rfl⟩)]

private lemma isMonochromaticIsland_redRow (k : ℕ) (j : Fin k) :
    IsMonochromaticIsland (gridPoints k) (gridColor k) (redRow k j) := by
  rw [isMonochromaticIsland_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanGeometry.isIslandIn_iff_subset]
    refine ⟨fun p hp ↦ ?_, fun p hpS hpH ↦ ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), by simp, rfl⟩)
    · have hy : p 1 = 2 * ((j.val + 1 : ℕ) : ℝ) :=
        convexHull_coord_eq (coord := 1) (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridRedPt]) hpH
      rcases Finset.mem_union.mp hpS with hpB | hpR
      · rcases Finset.mem_image.mp hpB with ⟨⟨i', j'⟩, _, rfl⟩
        simp only [gridBluePt, pt_one] at hy
        have : (2 * j'.val + 1 : ℕ) = 2 * (j.val + 1) :=
          Nat.cast_injective (R := ℝ) (by push_cast at hy ⊢; linarith)
        omega
      · rcases Finset.mem_image.mp hpR with ⟨⟨j', i'⟩, _, rfl⟩
        simp only [gridRedPt, pt_one] at hy
        have hj : j' = j := Fin.ext (by
          have : j'.val + 1 = j.val + 1 := Nat.cast_injective (R := ℝ) (by linarith)
          omega)
        exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, by rw [hj]⟩
  · exact ⟨gridRedPt j ⟨0, Nat.succ_pos k⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  · rw [isMonochromatic_iff]
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨i₂, _, rfl⟩
    rw [gridColor_red (Finset.mem_image.mpr ⟨(j, i₁), by simp, rfl⟩),
      gridColor_red (Finset.mem_image.mpr ⟨(j, i₂), by simp, rfl⟩)]

private lemma isMonochromaticIsland_blueRow {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    IsMonochromaticIsland (gridPoints k) (gridColor k) (blueRow k j) := by
  rw [isMonochromaticIsland_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanGeometry.isIslandIn_iff_subset]
    refine ⟨fun p hp ↦ ?_, fun p hpS hpH ↦ ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩)
    · have hy : p 1 = 2 * (j.val : ℝ) + 1 :=
        convexHull_coord_eq (coord := 1) (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridBluePt]) hpH
      rcases Finset.mem_union.mp hpS with hpB | hpR
      · rcases Finset.mem_image.mp hpB with ⟨⟨i', j'⟩, _, rfl⟩
        simp only [gridBluePt, pt_one] at hy
        have hj : j' = j := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
        exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, by rw [hj]⟩
      · rcases Finset.mem_image.mp hpR with ⟨⟨j', i'⟩, _, rfl⟩
        simp only [gridRedPt, pt_one] at hy
        have : (2 * (j'.val + 1) : ℕ) = 2 * j.val + 1 :=
          Nat.cast_injective (R := ℝ) (by push_cast at hy ⊢; linarith)
        omega
  · exact ⟨gridBluePt ⟨0, hk⟩ j, Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩
  · rw [isMonochromatic_iff]
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨i₂, _, rfl⟩
    rw [gridColor_blue (Finset.mem_image.mpr ⟨(i₁, j), by simp, rfl⟩),
      gridColor_blue (Finset.mem_image.mpr ⟨(i₂, j), by simp, rfl⟩)]

/-! ### Classification of Monochromatic Islands on the Grid -/

/-- Any triangle formed by two blue points in the same column `i₁` and one blue point in another
column `i₂ ≠ i₁` contains a red grid point in its convex hull. -/
private lemma exists_red_mem_convexHull_blue_triangle {k : ℕ}
    {i₁ i₂ : Fin k} (hi : i₁ ≠ i₂)
    {j₁ j₂ j' : Fin (k + 1)} (hj : j₁ < j₂) :
    ∃ r ∈ gridRedSet k,
      r ∈ convexHull ℝ ({gridBluePt i₁ j₁, gridBluePt i₁ j₂, gridBluePt i₂ j'} : Set Point) := by
  -- Note `(2(i₁+1), 2(j₁+1)+1)` lies on the segment `[gridBluePt i₁ j₁, gridBluePt i₁ j₂]`.
  have hj1_lt : j₁.val + 1 < k + 1 := by omega
  let j₁' : Fin (k + 1) := ⟨j₁.val + 1, hj1_lt⟩
  let A := gridBluePt i₁ j₁
  let B := gridBluePt i₁ j₂
  let B' := gridBluePt i₁ j₁'
  let C := gridBluePt i₂ j'
  have hB'_mem : B' ∈ convexHull ℝ ({A, B, C} : Set Point) := by
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set Point) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set Point) := subset_convexHull ℝ _ (by simp)
    have hdiff : (0 : ℝ) < (j₂.val : ℝ) - (j₁.val : ℝ) := by
      have : (j₁.val : ℝ) < (j₂.val : ℝ) := by exact_mod_cast hj
      linarith
    let w : ℝ := 1 / ((j₂.val : ℝ) - (j₁.val : ℝ))
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := by
      rw [div_le_one hdiff]
      have : j₁.val + 1 ≤ j₂.val := hj
      have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast this
      linarith
    have heq : B' = (1 - w) • A + w • B := by
      ext coord
      fin_cases coord
      · change B' 0 = ((1 - w) • A + w • B) 0
        simp only [B', A, B, gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
        ring
      · change B' 1 = ((1 - w) • A + w • B) 1
        simp only [B', A, B, j₁', gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one,
          Nat.cast_add, Nat.cast_one]
        have hne : (j₂.val : ℝ) - (j₁.val : ℝ) ≠ 0 := hdiff.ne'
        simp only [w]
        field_simp [hne]
        ring
    rw [heq]
    exact (convex_convexHull ℝ _ ) hA hB (by linarith) hw0 (by ring)
  -- Determine the integer column separation `d ≥ 1` and the adjacent red x-coordinate `ix`.
  have hsplit : ∃ (d : ℕ) (ix : Fin (k + 1)), 1 ≤ d ∧
      (2 * (ix.val : ℝ) + 1) =
        (1 - 1 / (2 * (d : ℝ))) * (2 * ((i₁.val + 1 : ℕ) : ℝ)) +
        (1 / (2 * (d : ℝ))) * (2 * ((i₂.val + 1 : ℕ) : ℝ)) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · refine ⟨i₂.val - i₁.val, ⟨i₁.val + 1, by omega⟩, by omega, ?_⟩
      have hd_cast : ((i₂.val - i₁.val : ℕ) : ℝ) = (i₂.val : ℝ) - (i₁.val : ℝ) :=
        Nat.cast_sub (le_of_lt hlt)
      have hd_ne : ((i₂.val - i₁.val : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : i₂.val - i₁.val ≠ 0)
      push_cast
      rw [hd_cast] at hd_ne ⊢
      field_simp [hd_ne]
      ring
    · refine ⟨i₁.val - i₂.val, ⟨i₁.val, by omega⟩, by omega, ?_⟩
      have hd_cast : ((i₁.val - i₂.val : ℕ) : ℝ) = (i₁.val : ℝ) - (i₂.val : ℝ) :=
        Nat.cast_sub (le_of_lt hgt)
      have hd_ne : ((i₁.val - i₂.val : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : i₁.val - i₂.val ≠ 0)
      push_cast
      rw [hd_cast] at hd_ne ⊢
      field_simp [hd_ne]
      ring
  obtain ⟨d, ix, hd1, hx_eq⟩ := hsplit
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let t : ℝ := 1 / (2 * (d : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    linarith
  let P_low := (1 - t) • A + t • C
  let P_high := (1 - t) • B' + t • C
  have hPlow : P_low ∈ convexHull ℝ ({A, B, C} : Set Point) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith) ht0 (by ring)
  have hPhigh : P_high ∈ convexHull ℝ ({A, B, C} : Set Point) :=
    (convex_convexHull ℝ _) hB'_mem
      (subset_convexHull ℝ _ (by simp)) (by linarith) ht0 (by ring)
  -- The integer numerator `N = d * P_low 1` lies in `[d, 2kd - d + 1]`.
  let N : ℕ := j₁.val * (2 * d - 1) + d + j'.val
  let m : ℕ := (N + 2 * d - 1) / (2 * d)
  have hN_ge : d ≤ N := by omega
  have hm_ge : 1 ≤ m := by
    have : 2 * d ≤ N + 2 * d - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr (by omega)
  have hm_le : m ≤ k := by
    have hj1_le : j₁.val + 1 ≤ k := by omega
    have hN_upper : N + 2 * d - 1 < 2 * d * (k + 1) := by
      have h1 : j₁.val * (2 * d - 1) ≤ (k - 1) * (2 * d - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (k - 1) * (2 * d - 1) + k + 3 * d - 1 = 2 * d * k + d := by
        have hk1 : 1 ≤ k := by omega
        have hd2 : 1 ≤ 2 * d := by omega
        have hsum1 : 1 ≤ (k - 1) * (2 * d - 1) + k + 3 * d := by omega
        zify [hk1, hd2, hsum1]
        ring
      have hj'_le : j'.val ≤ k := by omega
      have hN_def : N = j₁.val * (2 * d - 1) + d + j'.val := rfl
      have hmul : 2 * d * (k + 1) = 2 * d * k + 2 * d := by ring
      omega
    have hlt : m < k + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * d)).mpr (by linarith)
    omega
  have h2dm_le : 2 * d * m ≤ N + 2 * d - 1 := Nat.mul_div_le (N + 2 * d - 1) (2 * d)
  have hN_le_2dm : N ≤ 2 * d * m := by
    have hrem : 2 * d * m + (N + 2 * d - 1) % (2 * d) = N + 2 * d - 1 :=
      Nat.div_add_mod (N + 2 * d - 1) (2 * d)
    have hmod_lt : (N + 2 * d - 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    omega
  let jm : Fin k := ⟨m - 1, by omega⟩
  let r := gridRedPt jm ix
  refine ⟨r, Finset.mem_image.mpr ⟨(jm, ix), by simp, rfl⟩, ?_⟩
  -- Express `r` as a convex combination of `P_low` and `P_high`.
  have hPlow_0 : P_low 0 = 2 * (ix.val : ℝ) + 1 := by
    simp only [P_low, A, C, gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
    linarith [hx_eq]
  have hPhigh_0 : P_high 0 = 2 * (ix.val : ℝ) + 1 := by
    simp only [P_high, B', C, gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
    linarith [hx_eq]
  have hPlow_1 : P_low 1 = (N : ℝ) / (d : ℝ) := by
    simp only [P_low, A, C, gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, N, t]
    have h2d1 : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
    push_cast [h2d1]
    field_simp [hd_pos.ne']
    ring
  have hPhigh_1 : P_high 1 = ((N + 2 * d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    simp only [P_high, B', C, j₁', gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one,
      N, t]
    have h2d1 : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
    have hsub : ((j₁.val * (2 * d - 1) + d + j'.val + 2 * d - 1 : ℕ) : ℝ) =
        (j₁.val : ℝ) * (2 * (d : ℝ) - 1) + (d : ℝ) + (j'.val : ℝ) + 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast [h2d1]; ring
    rw [hsub]
    push_cast
    field_simp [hd_pos.ne']
    ring
  have hr_0 : r 0 = 2 * (ix.val : ℝ) + 1 := by simp [r, gridRedPt]
  have hr_1 : r 1 = 2 * (m : ℝ) := by
    simp only [r, jm, gridRedPt, pt_one]
    have : m - 1 + 1 = m := by omega
    rw [this]
  have hgap : (0 : ℝ) < P_high 1 - P_low 1 := by
    rw [hPhigh_1, hPlow_1, ← sub_div]
    apply div_pos _ hd_pos
    have : ((N + 2 * d - 1 : ℕ) : ℝ) - (N : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd1]
  let s : ℝ := (r 1 - P_low 1) / (P_high 1 - P_low 1)
  have hr_ge : P_low 1 ≤ r 1 := by
    rw [hPlow_1, hr_1, div_le_iff₀ hd_pos]
    have : (N : ℝ) ≤ (2 * d * m : ℕ) := by exact_mod_cast hN_le_2dm
    push_cast at this; linarith
  have hr_le : r 1 ≤ P_high 1 := by
    rw [hPhigh_1, hr_1, le_div_iff₀ hd_pos]
    have : (2 * d * m : ℕ) ≤ ((N + 2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast h2dm_le
    push_cast at this; linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hgap.le
  have hs1 : s ≤ 1 := (div_le_one hgap).mpr (by linarith)
  have hr_eq : r = (1 - s) • P_low + s • P_high := by
    ext coord
    fin_cases coord
    · change r 0 = ((1 - s) • P_low + s • P_high) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hr_0, hPlow_0, hPhigh_0]
      ring
    · change r 1 = ((1 - s) • P_low + s • P_high) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
      have hne : P_high 1 - P_low 1 ≠ 0 := hgap.ne'
      field_simp [hne]
      ring
  rw [hr_eq]
  exact (convex_convexHull ℝ _) hPlow hPhigh (by linarith) hs0 (by ring)

/-- Coordinate-swapping linear equivalence `(x, y) ↦ (y, x)` mapping red grid points to blue grid
points and vice versa. -/
private noncomputable def swapEquiv : Point ≃ₗ[ℝ] Point where
  toFun p := pt (p 1) (p 0)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun p := pt (p 1) (p 0)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

private lemma swapEquiv_gridBluePt {k : ℕ} (i : Fin k) (j : Fin (k + 1)) :
    swapEquiv (gridBluePt i j) = gridRedPt i j := by
  ext c; fin_cases c <;> simp [swapEquiv, gridBluePt, gridRedPt]

private lemma swapEquiv_gridRedPt {k : ℕ} (j : Fin k) (i : Fin (k + 1)) :
    swapEquiv (gridRedPt j i) = gridBluePt j i := by
  ext c; fin_cases c <;> simp [swapEquiv, gridBluePt, gridRedPt]

private lemma exists_blue_mem_convexHull_red_triangle {k : ℕ}
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂)
    {i₁ i₂ i' : Fin (k + 1)} (hi : i₁ < i₂) :
    ∃ b ∈ gridBlueSet k,
      b ∈ convexHull ℝ ({gridRedPt j₁ i₁, gridRedPt j₁ i₂, gridRedPt j₂ i'} : Set Point) := by
  obtain ⟨r, hrR, hrH⟩ := exists_red_mem_convexHull_blue_triangle hj hi
  rcases Finset.mem_image.mp hrR with ⟨⟨a, b⟩, _, rfl⟩
  refine ⟨gridBluePt a b, Finset.mem_image.mpr ⟨(a, b), by simp, rfl⟩, ?_⟩
  have himg := swapEquiv.toAffineMap.image_convexHull
    ({gridBluePt j₁ i₁, gridBluePt j₁ i₂, gridBluePt j₂ i'} : Set Point)
  have hmem : swapEquiv (gridRedPt a b) ∈ swapEquiv ''
      convexHull ℝ ({gridBluePt j₁ i₁, gridBluePt j₁ i₂, gridBluePt j₂ i'} : Set Point) :=
    ⟨gridRedPt a b, hrH, rfl⟩
  rw [swapEquiv_gridRedPt] at hmem
  have hset : swapEquiv '' ({gridBluePt j₁ i₁, gridBluePt j₁ i₂, gridBluePt j₂ i'} : Set Point) =
      {gridRedPt j₁ i₁, gridRedPt j₁ i₂, gridRedPt j₂ i'} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (swapEquiv_gridBluePt j₁ i₁).symm
      · exact Or.inr (Or.inl (swapEquiv_gridBluePt j₁ i₂).symm)
      · exact Or.inr (Or.inr (swapEquiv_gridBluePt j₂ i').symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨gridBluePt j₁ i₁, Or.inl rfl, swapEquiv_gridBluePt j₁ i₁⟩
      · exact ⟨gridBluePt j₁ i₂, Or.inr (Or.inl rfl), swapEquiv_gridBluePt j₁ i₂⟩
      · exact ⟨gridBluePt j₂ i', Or.inr (Or.inr rfl), swapEquiv_gridBluePt j₂ i'⟩
  have hmem' : gridBluePt a b ∈
      swapEquiv.toAffineMap '' convexHull ℝ
        ({gridBluePt j₁ i₁, gridBluePt j₁ i₂, gridBluePt j₂ i'} : Set Point) := by
    simpa using hmem
  rw [himg] at hmem'
  simpa [hset] using hmem'

/-- Every blue monochromatic island on the `k`-grid is either a subset of a single vertical blue
column or has cardinality at most `k`. -/
private lemma blue_island_classification {k : ℕ} {I : Finset Point}
    (hI : IsMonochromaticIsland (gridPoints k) (gridColor k) I)
    (hblue : ∀ p ∈ I, p ∈ gridBlueSet k) :
    (∃ i : Fin k, I ⊆ blueCol k i) ∨ I.card ≤ k := by
  by_cases hcol : ∃ i : Fin k, I ⊆ blueCol k i
  · exact Or.inl hcol
  · right
    -- Every blue point `p ∈ I` maps to its column index; show this map is injective on `I`.
    have huniq : ∀ p ∈ I, ∀ q ∈ I, p 0 = q 0 → p = q := by
      intro p hp q hq hxeq
      by_contra hpq
      rcases Finset.mem_image.mp (hblue p hp) with ⟨⟨i₁, j₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp (hblue q hq) with ⟨⟨i₂, j₂⟩, _, rfl⟩
      have hi12 : i₁ = i₂ := Fin.ext (by
        simp only [gridBluePt, pt_zero] at hxeq
        have : i₁.val + 1 = i₂.val + 1 := Nat.cast_injective (R := ℝ) (by linarith)
        omega)
      subst hi12
      have hjne : j₁ ≠ j₂ := fun h ↦ hpq (by rw [h])
      have hex_out : ∃ r ∈ I, r ∉ blueCol k i₁ := by
        by_contra hall
        push Not at hall
        exact hcol ⟨i₁, hall⟩
      obtain ⟨r, hrI, hrNot⟩ := hex_out
      rcases Finset.mem_image.mp (hblue r hrI) with ⟨⟨i₃, j₃⟩, _, rfl⟩
      have hi13 : i₁ ≠ i₃ := fun h ↦
        hrNot (Finset.mem_image.mpr ⟨j₃, Finset.mem_univ _, by rw [h]⟩)
      have htri : ∃ red ∈ gridRedSet k,
          red ∈ convexHull ℝ
            ({gridBluePt i₁ j₁, gridBluePt i₁ j₂, gridBluePt i₃ j₃} : Set Point) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
        · exact exists_red_mem_convexHull_blue_triangle hi13 hlt
        · obtain ⟨red, hredR, hredH⟩ := exists_red_mem_convexHull_blue_triangle hi13 hgt
          refine ⟨red, hredR, ?_⟩
          have hswap : ({gridBluePt i₁ j₂, gridBluePt i₁ j₁, gridBluePt i₃ j₃} : Set Point) =
              {gridBluePt i₁ j₁, gridBluePt i₁ j₂, gridBluePt i₃ j₃} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact hswap ▸ hredH
      obtain ⟨red, hredR, hredH⟩ := htri
      have hsub : ({gridBluePt i₁ j₁, gridBluePt i₁ j₂, gridBluePt i₃ j₃} : Set Point) ⊆
          (I : Set Point) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hredI : red ∈ I :=
        hI.mem_of_mem_convexHull (Finset.mem_union_right _ hredR) (convexHull_mono hsub hredH)
      exact Finset.disjoint_left.mp (disjoint_gridBlueSet_gridRedSet k) (hblue red hredI) hredR
    -- Inject `I` into `Finset.univ : Finset (Fin k)` via `p ↦ column index`.
    have hcard_img : (I.image fun p : Point ↦ p 0).card = I.card :=
      Finset.card_image_of_injOn fun p hp q hq h ↦ huniq p hp q hq h
    rw [← hcard_img]
    have hsub_x : I.image (fun p : Point ↦ p 0) ⊆
        Finset.univ.image (fun i : Fin k ↦ 2 * ((i.val + 1 : ℕ) : ℝ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hpI, rfl⟩
      rcases Finset.mem_image.mp (hblue p hpI) with ⟨⟨i, j⟩, _, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [gridBluePt]⟩
    exact (Finset.card_le_card hsub_x).trans (Finset.card_image_le.trans (by simp))

/-- Every red monochromatic island on the `k`-grid is either a subset of a single horizontal red
row or has cardinality at most `k`. -/
private lemma red_island_classification {k : ℕ} {I : Finset Point}
    (hI : IsMonochromaticIsland (gridPoints k) (gridColor k) I)
    (hred : ∀ p ∈ I, p ∈ gridRedSet k) :
    (∃ j : Fin k, I ⊆ redRow k j) ∨ I.card ≤ k := by
  by_cases hrow : ∃ j : Fin k, I ⊆ redRow k j
  · exact Or.inl hrow
  · right
    have huniq : ∀ p ∈ I, ∀ q ∈ I, p 1 = q 1 → p = q := by
      intro p hp q hq hyeq
      by_contra hpq
      rcases Finset.mem_image.mp (hred p hp) with ⟨⟨j₁, i₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp (hred q hq) with ⟨⟨j₂, i₂⟩, _, rfl⟩
      have hj12 : j₁ = j₂ := Fin.ext (by
        simp only [gridRedPt, pt_one] at hyeq
        have : j₁.val + 1 = j₂.val + 1 := Nat.cast_injective (R := ℝ) (by linarith)
        omega)
      subst hj12
      have hine : i₁ ≠ i₂ := fun h ↦ hpq (by rw [h])
      have hex_out : ∃ r ∈ I, r ∉ redRow k j₁ := by
        by_contra hall
        push Not at hall
        exact hrow ⟨j₁, hall⟩
      obtain ⟨r, hrI, hrNot⟩ := hex_out
      rcases Finset.mem_image.mp (hred r hrI) with ⟨⟨j₃, i₃⟩, _, rfl⟩
      have hj13 : j₁ ≠ j₃ := fun h ↦
        hrNot (Finset.mem_image.mpr ⟨i₃, Finset.mem_univ _, by rw [h]⟩)
      have htri : ∃ blue ∈ gridBlueSet k,
          blue ∈ convexHull ℝ
            ({gridRedPt j₁ i₁, gridRedPt j₁ i₂, gridRedPt j₃ i₃} : Set Point) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with hlt | hgt
        · exact exists_blue_mem_convexHull_red_triangle hj13 hlt
        · obtain ⟨blue, hblueB, hblueH⟩ := exists_blue_mem_convexHull_red_triangle hj13 hgt
          refine ⟨blue, hblueB, ?_⟩
          have hswap : ({gridRedPt j₁ i₂, gridRedPt j₁ i₁, gridRedPt j₃ i₃} : Set Point) =
              {gridRedPt j₁ i₁, gridRedPt j₁ i₂, gridRedPt j₃ i₃} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact hswap ▸ hblueH
      obtain ⟨blue, hblueB, hblueH⟩ := htri
      have hsub : ({gridRedPt j₁ i₁, gridRedPt j₁ i₂, gridRedPt j₃ i₃} : Set Point) ⊆
          (I : Set Point) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hblueI : blue ∈ I :=
        hI.mem_of_mem_convexHull (Finset.mem_union_left _ hblueB) (convexHull_mono hsub hblueH)
      exact Finset.disjoint_left.mp (disjoint_gridBlueSet_gridRedSet k) hblueB (hred blue hblueI)
    have hcard_img : (I.image fun p : Point ↦ p 1).card = I.card :=
      Finset.card_image_of_injOn fun p hp q hq h ↦ huniq p hp q hq h
    rw [← hcard_img]
    have hsub_y : I.image (fun p : Point ↦ p 1) ⊆
        Finset.univ.image (fun j : Fin k ↦ 2 * ((j.val + 1 : ℕ) : ℝ)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hpI, rfl⟩
      rcases Finset.mem_image.mp (hred p hpI) with ⟨⟨j, i⟩, _, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [gridRedPt]⟩
    exact (Finset.card_le_card hsub_y).trans (Finset.card_image_le.trans (by simp))

/-- Every monochromatic island on the `k`-grid has size at most `k + 1`, with equality iff it is
one of the `k` full vertical blue columns or `k` full horizontal red rows. -/
private lemma grid_island_card_le {k : ℕ} {I : Finset Point}
    (hI : IsMonochromaticIsland (gridPoints k) (gridColor k) I) :
    I.card ≤ k + 1 ∧
      (I.card = k + 1 ↔ (∃ i : Fin k, I = blueCol k i) ∨ (∃ j : Fin k, I = redRow k j)) := by
  obtain ⟨p₀, hp₀⟩ := hI.nonempty
  rcases Finset.mem_union.mp (hI.subset hp₀) with hp₀B | hp₀R
  · have hblue : ∀ p ∈ I, p ∈ gridBlueSet k := by
      intro p hp
      have hc : gridColor k p = true := by
        rw [hI.isMonochromatic.eq_of_mem hp hp₀, gridColor_blue hp₀B]
      rcases Finset.mem_union.mp (hI.subset hp) with hB | hR
      · exact hB
      · rw [gridColor_red hR] at hc; cases hc
    rcases blue_island_classification hI hblue with ⟨i, hsub⟩ | hle
    · have hle' : I.card ≤ k + 1 := (Finset.card_le_card hsub).trans (card_blueCol k i).le
      refine ⟨hle', ?_⟩
      constructor
      · intro heq
        left
        refine ⟨i, Finset.eq_of_subset_of_card_le hsub ?_⟩
        rw [card_blueCol, heq]
      · rintro (⟨i', rfl⟩ | ⟨j', rfl⟩)
        · exact card_blueCol k i'
        · exact card_redRow k j'
    · refine ⟨by omega, ?_⟩
      constructor
      · intro heq; omega
      · rintro (⟨i', rfl⟩ | ⟨j', rfl⟩)
        · rw [card_blueCol] at hle; omega
        · rw [card_redRow] at hle; omega
  · have hred : ∀ p ∈ I, p ∈ gridRedSet k := by
      intro p hp
      have hc : gridColor k p = false := by
        rw [hI.isMonochromatic.eq_of_mem hp hp₀, gridColor_red hp₀R]
      rcases Finset.mem_union.mp (hI.subset hp) with hB | hR
      · rw [gridColor_blue hB] at hc; cases hc
      · exact hR
    rcases red_island_classification hI hred with ⟨j, hsub⟩ | hle
    · have hle' : I.card ≤ k + 1 := (Finset.card_le_card hsub).trans (card_redRow k j).le
      refine ⟨hle', ?_⟩
      constructor
      · intro heq
        right
        refine ⟨j, Finset.eq_of_subset_of_card_le hsub ?_⟩
        rw [card_redRow, heq]
      · rintro (⟨i', rfl⟩ | ⟨j', rfl⟩)
        · exact card_blueCol k i'
        · exact card_redRow k j'
    · refine ⟨by omega, ?_⟩
      constructor
      · intro heq; omega
      · rintro (⟨i', rfl⟩ | ⟨j', rfl⟩)
        · rw [card_blueCol] at hle; omega
        · rw [card_redRow] at hle; omega

/-! ### Exact Overlap-Greedy Cover, Optimal Partition, and Compatible Lower Bound -/

/-- The `2k`-element cover consisting of the `k` vertical blue columns and `k` horizontal red
rows. -/
noncomputable def gridGreedyCover (k : ℕ) : Finset (Finset Point) :=
  (Finset.univ.image (blueCol k)) ∪ (Finset.univ.image (redRow k))

private lemma blueCol_disjoint_blueCol {k : ℕ} {i₁ i₂ : Fin k} (h : i₁ ≠ i₂) :
    Disjoint (blueCol k i₁) (blueCol k i₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, heq⟩
  exact h (gridBluePt_inj heq.symm).1

private lemma redRow_disjoint_redRow {k : ℕ} {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) :
    Disjoint (redRow k j₁) (redRow k j₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨i₂, _, heq⟩
  exact h (gridRedPt_inj heq.symm).1

private lemma blueCol_disjoint_redRow {k : ℕ} (i j : Fin k) :
    Disjoint (blueCol k i) (redRow k j) := by
  rw [Finset.disjoint_left]
  intro p hpB hpR
  rcases Finset.mem_image.mp hpB with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hpR with ⟨i₁, _, heq⟩
  exact gridBluePt_ne_gridRedPt i j₁ j i₁ heq.symm

private lemma card_gridGreedyCover (k : ℕ) : (gridGreedyCover k).card = 2 * k := by
  unfold gridGreedyCover
  have hdisj : Disjoint (Finset.univ.image (blueCol k)) (Finset.univ.image (redRow k)) := by
    rw [Finset.disjoint_left]
    intro I hB hR
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hR with ⟨j, _, heq⟩
    have hpt : gridBluePt i ⟨0, Nat.succ_pos k⟩ ∈ redRow k j := by
      rw [heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (blueCol_disjoint_redRow i j)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · simp [two_mul]
  · intro j₁ j₂ heq
    by_contra hne
    have hpt : gridRedPt j₁ ⟨0, Nat.succ_pos k⟩ ∈ redRow k j₂ := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (redRow_disjoint_redRow hne)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt
  · intro i₁ i₂ heq
    by_contra hne
    have hpt : gridBluePt i₁ ⟨0, Nat.succ_pos k⟩ ∈ blueCol k i₂ := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (blueCol_disjoint_blueCol hne)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt

private lemma gridGreedyCover_pairwise_disjoint (k : ℕ) :
    (gridGreedyCover k : Set (Finset Point)).Pairwise Disjoint := by
  intro I hI J hJ hIJ
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hI) with hIB | hIR <;>
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hJ) with hJB | hJR
  · rcases Finset.mem_image.mp hIB with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hJB with ⟨i₂, _, rfl⟩
    exact blueCol_disjoint_blueCol fun h ↦ hIJ (by rw [h])
  · rcases Finset.mem_image.mp hIB with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hJR with ⟨j, _, rfl⟩
    exact blueCol_disjoint_redRow i j
  · rcases Finset.mem_image.mp hIR with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hJB with ⟨i, _, rfl⟩
    exact (blueCol_disjoint_redRow i j).symm
  · rcases Finset.mem_image.mp hIR with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hJR with ⟨j₂, _, rfl⟩
    exact redRow_disjoint_redRow fun h ↦ hIJ (by rw [h])

/-- Every overlap-greedy run on the `k`-grid returns exactly `gridGreedyCover k`
(of length `2k`). -/
theorem overlapGreedy_grid_exact {k : ℕ} {L : List (Finset Point)}
    (hL : IsOverlapGreedyRun (gridPoints k) (gridColor k) L) :
    L.toFinset = gridGreedyCover k ∧ L.length = 2 * k := by
  have hL_nodup := hL.nodup
  rw [isOverlapGreedyRun_iff] at hL
  -- First prove by strong induction on `t < min L.length (2 * k)` that `L[t] ∈ gridGreedyCover k`.
  have hprefix : ∀ (t : ℕ) (ht : t < L.length), t < 2 * k → L[t] ∈ gridGreedyCover k := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht ht2k
      have hsub_prev : (L.take t).toFinset ⊆ gridGreedyCover k := by
        intro I hI
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
        simp only [List.length_take] at hj
        have hjt : j < t := lt_of_lt_of_le hj (Nat.min_le_left _ _)
        have hjL : j < L.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
        simpa [List.getElem_take] using ih j hjt hjL (hjt.trans ht2k)
      have hcard_prev : (L.take t).toFinset.card < (gridGreedyCover k).card := by
        rw [card_gridGreedyCover]
        calc (L.take t).toFinset.card ≤ (L.take t).length := List.toFinset_card_le _
          _ ≤ t := by simp
          _ < 2 * k := ht2k
      obtain ⟨G, hG_mem, hG_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_prev
      have hG_isl : IsMonochromaticIsland (gridPoints k) (gridColor k) G := by
        rcases Finset.mem_union.mp hG_mem with hB | hR
        · rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩; exact isMonochromaticIsland_blueCol k i
        · rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩; exact isMonochromaticIsland_redRow k j
      have hG_card : G.card = k + 1 := by
        rcases Finset.mem_union.mp hG_mem with hB | hR
        · rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩; exact card_blueCol k i
        · rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩; exact card_redRow k j
      have hG_disj : Disjoint G (coveredBefore L t) := by
        rw [Finset.disjoint_right]
        intro p hpC hpG
        rcases mem_coveredBefore_iff.mp hpC with ⟨j, hj, hpI⟩
        have hjt : j < t := lt_of_lt_of_le hj (Nat.min_le_left _ _)
        have hjL : j < L.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
        have hI_in_take : L[j] ∈ (L.take t).toFinset := by
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨j, by simp [hj], by simp [List.getElem_take]⟩
        have hI_mem : L[j] ∈ gridGreedyCover k := hsub_prev hI_in_take
        have hIG : L[j] ≠ G := fun h ↦ hG_not (h ▸ hI_in_take)
        exact Finset.disjoint_left.mp
          (gridGreedyCover_pairwise_disjoint k hG_mem hI_mem hIG.symm) hpG hpI
      have hG_uncov : G ∩ (gridPoints k \ coveredBefore L t) = G := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hG_isl.subset hp, Finset.disjoint_left.mp hG_disj hp⟩⟩
      have hle := ((hL.2.2 t ht).2 G hG_isl).1
      rw [hG_uncov, hG_card] at hle
      have hLt_isl := hL.1 _ (List.getElem_mem ht)
      have hLt_le := (grid_island_card_le hLt_isl).1
      have hLt_card_eq : (L[t]).card = k + 1 := by
        have h1 : (L[t] ∩ (gridPoints k \ coveredBefore L t)).card ≤ (L[t]).card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      rcases (grid_island_card_le hLt_isl).2.mp hLt_card_eq with ⟨i, heq⟩ | ⟨j, heq⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
  -- `L.length ≥ 2k` since every island has size `≤ k + 1` and `|gridPoints k| = 2k(k + 1)`.
  have hlen_ge : 2 * k ≤ L.length := by
    by_contra hlt
    push Not at hlt
    have hcard_le : (gridPoints k).card ≤ L.toFinset.card * (k + 1) := by
      rw [← hL.2.1]
      calc (L.toFinset.biUnion id).card
          ≤ ∑ I ∈ L.toFinset, I.card := Finset.card_biUnion_le
        _ ≤ ∑ _I ∈ L.toFinset, (k + 1) :=
            Finset.sum_le_sum fun I hI ↦
              (grid_island_card_le (hL.1 I (List.mem_toFinset.mp hI))).1
        _ = L.toFinset.card * (k + 1) := by simp
    rw [card_gridPoints, List.toFinset_card_of_nodup hL_nodup] at hcard_le
    have : L.length * (k + 1) < 2 * k * (k + 1) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos k)
    omega
  -- Hence the first `2 * k` elements of `L` are all distinct elements of `gridGreedyCover k`.
  have htake_eq : (L.take (2 * k)).toFinset = gridGreedyCover k := by
    apply Finset.eq_of_subset_of_card_le
    · intro I hI
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
      simp only [List.length_take] at hj
      have hj2k : j < 2 * k := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hjL : j < L.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      simpa [List.getElem_take] using hprefix j hjL hj2k
    · rw [card_gridGreedyCover, List.toFinset_card_of_nodup (hL_nodup.take)]
      simp [Nat.min_eq_left hlen_ge]
  -- And `coveredBefore L (2 * k) = gridPoints k`, so `L.length = 2 * k`.
  have hcov_all : coveredBefore L (2 * k) = gridPoints k := by
    ext p
    rw [mem_coveredBefore_iff]
    constructor
    · rintro ⟨j, hj, hpI⟩
      have hjL : j < L.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      exact (hL.1 _ (List.getElem_mem hjL)).subset hpI
    · intro hpS
      have hexI : ∃ I ∈ gridGreedyCover k, p ∈ I := by
        rcases Finset.mem_union.mp hpS with hpB | hpR
        · rcases Finset.mem_image.mp hpB with ⟨⟨i, j⟩, _, rfl⟩
          exact ⟨blueCol k i,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        · rcases Finset.mem_image.mp hpR with ⟨⟨j, i⟩, _, rfl⟩
          exact ⟨redRow k j,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩),
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      obtain ⟨I, hI_cov, hpI⟩ := hexI
      rw [← htake_eq, List.mem_toFinset, List.mem_iff_getElem] at hI_cov
      rcases hI_cov with ⟨j, hj, rfl⟩
      simp only [List.length_take] at hj
      refine ⟨j, hj, ?_⟩
      simpa [List.getElem_take] using hpI
  have hlen_eq : L.length = 2 * k := by
    by_contra hne
    have hgt : 2 * k < L.length := by omega
    obtain ⟨p, hp⟩ := (hL.2.2 (2 * k) hgt).1
    rw [hcov_all, Finset.sdiff_self, Finset.inter_empty] at hp
    exact Finset.notMem_empty p hp
  refine ⟨?_, hlen_eq⟩
  rw [← hlen_eq, List.take_length] at htake_eq
  exact htake_eq

/-- Exact optimal island partition cardinality on the `k`-grid: `Opt_P = 2k + 1` for `k ≥ 1`. -/
theorem optPartition_grid_eq {k : ℕ} (hk : 1 ≤ k) :
    optPartition (gridPoints k) (gridColor k) = 2 * k + 1 := by
  apply le_antisymm
  · -- Upper bound: `k` red rows + `k + 1` blue rows lie on `2k + 1` distinct horizontal lines.
    let P : Finset (Finset Point) :=
      (Finset.univ.image (redRow k)) ∪ (Finset.univ.image (blueRow k))
    have hP : IsIslandPartition (gridPoints k) (gridColor k) P := by
      rw [isIslandPartition_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro I hI
        rcases Finset.mem_union.mp hI with hR | hB
        · rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩; exact isMonochromaticIsland_redRow k j
        · rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩; exact isMonochromaticIsland_blueRow hk j
      · ext p
        simp only [P, Finset.mem_biUnion, id_eq, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨I, ⟨j, rfl⟩ | ⟨j, rfl⟩, hp⟩
          · exact (isMonochromaticIsland_redRow k j).subset hp
          · exact (isMonochromaticIsland_blueRow hk j).subset hp
        · intro hpS
          rcases Finset.mem_union.mp hpS with hpB | hpR
          · rcases Finset.mem_image.mp hpB with ⟨⟨i, j⟩, _, rfl⟩
            exact ⟨blueRow k j, Or.inr ⟨j, rfl⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          · rcases Finset.mem_image.mp hpR with ⟨⟨j, i⟩, _, rfl⟩
            exact ⟨redRow k j, Or.inl ⟨j, rfl⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      · intro I hI J hJ hIJ
        rw [Set.disjoint_left]
        intro x hxI hxJ
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hI) with hIR | hIB <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hJ) with hJR | hJB
        · rcases Finset.mem_image.mp hIR with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hJR with ⟨j₂, _, rfl⟩
          have hy₁ := convexHull_coord_eq (coord := 1) (c := 2 * ((j₁.val + 1 : ℕ) : ℝ))
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridRedPt]) hxI
          have hy₂ := convexHull_coord_eq (coord := 1) (c := 2 * ((j₂.val + 1 : ℕ) : ℝ))
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridRedPt]) hxJ
          have hj : j₁ = j₂ := Fin.ext (by
            have : j₁.val + 1 = j₂.val + 1 := Nat.cast_injective (R := ℝ) (by linarith)
            omega)
          exact hIJ (by rw [hj])
        · rcases Finset.mem_image.mp hIR with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hJB with ⟨j₂, _, rfl⟩
          have hy₁ := convexHull_coord_eq (coord := 1) (c := 2 * ((j₁.val + 1 : ℕ) : ℝ))
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridRedPt]) hxI
          have hy₂ := convexHull_coord_eq (coord := 1) (c := 2 * (j₂.val : ℝ) + 1)
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridBluePt]) hxJ
          have : (2 * (j₁.val + 1) : ℕ) = 2 * j₂.val + 1 :=
            Nat.cast_injective (R := ℝ) (by push_cast at hy₁ ⊢; linarith)
          omega
        · rcases Finset.mem_image.mp hIB with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hJR with ⟨j₂, _, rfl⟩
          have hy₁ := convexHull_coord_eq (coord := 1) (c := 2 * (j₁.val : ℝ) + 1)
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridBluePt]) hxI
          have hy₂ := convexHull_coord_eq (coord := 1) (c := 2 * ((j₂.val + 1 : ℕ) : ℝ))
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridRedPt]) hxJ
          have : (2 * (j₂.val + 1) : ℕ) = 2 * j₁.val + 1 :=
            Nat.cast_injective (R := ℝ) (by push_cast at hy₂ ⊢; linarith)
          omega
        · rcases Finset.mem_image.mp hIB with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hJB with ⟨j₂, _, rfl⟩
          have hy₁ := convexHull_coord_eq (coord := 1) (c := 2 * (j₁.val : ℝ) + 1)
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridBluePt]) hxI
          have hy₂ := convexHull_coord_eq (coord := 1) (c := 2 * (j₂.val : ℝ) + 1)
            (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; simp [gridBluePt]) hxJ
          have hj : j₁ = j₂ := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
          exact hIJ (by rw [hj])
    have hPcard : P.card ≤ 2 * k + 1 := by
      calc P.card ≤ (Finset.univ.image (redRow k)).card + (Finset.univ.image (blueRow k)).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin (k + 1))).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * k + 1 := by simp; omega
    exact (optPartition_le_card hP).trans hPcard
  · -- Lower bound: `P.card ≤ 2k` forces `P = gridGreedyCover k`, whose hulls meet at `(2, 2)`.
    obtain ⟨P, hP, hcard⟩ := exists_optPartition (gridPoints k) (gridColor k)
    rw [isIslandPartition_iff] at hP
    rw [← hcard]
    by_contra hlt
    push Not at hlt
    have hsum : 2 * k * (k + 1) ≤ ∑ I ∈ P, I.card := by
      rw [← card_gridPoints, ← hP.2.1]
      exact Finset.card_biUnion_le
    have hsum_le : ∑ I ∈ P, I.card ≤ P.card * (k + 1) := by
      calc ∑ I ∈ P, I.card ≤ ∑ _I ∈ P, (k + 1) :=
            Finset.sum_le_sum fun I hI ↦ (grid_island_card_le (hP.1 I hI)).1
        _ = P.card * (k + 1) := by simp
    have hP_eq : P.card = 2 * k := by
      have : 2 * k ≤ P.card := Nat.le_of_mul_le_mul_right (hsum.trans hsum_le) (Nat.succ_pos k)
      omega
    have hall_max : ∀ I ∈ P, I.card = k + 1 := by
      intro I hI
      by_contra hne
      have hltI : I.card < k + 1 := lt_of_le_of_ne (grid_island_card_le (hP.1 I hI)).1 hne
      have hstrict : ∑ J ∈ P, J.card < ∑ _J ∈ P, (k + 1) :=
        Finset.sum_lt_sum (fun J hJ ↦ (grid_island_card_le (hP.1 J hJ)).1) ⟨I, hI, hltI⟩
      simp only [Finset.sum_const, smul_eq_mul, hP_eq] at hstrict
      omega
    have hP_sub : P ⊆ gridGreedyCover k := by
      intro I hI
      rcases (grid_island_card_le (hP.1 I hI)).2.mp (hall_max I hI) with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hP_eq_cover : P = gridGreedyCover k :=
      Finset.eq_of_subset_of_card_le hP_sub (by rw [card_gridGreedyCover, hP_eq])
    -- `blueCol k 0` and `redRow k 0` are distinct elements of `P` whose hulls meet at `(2, 2)`.
    let i0 : Fin k := ⟨0, hk⟩
    have hB0 : blueCol k i0 ∈ P := by
      rw [hP_eq_cover]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
    have hR0 : redRow k i0 ∈ P := by
      rw [hP_eq_cover]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
    have hne : blueCol k i0 ≠ redRow k i0 := by
      intro heq
      have hpt : gridBluePt i0 ⟨0, Nat.succ_pos k⟩ ∈ redRow k i0 := by
        rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp (blueCol_disjoint_redRow i0 i0)
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt
    have hmidB : pt 2 2 ∈ convexHull ℝ (blueCol k i0 : Set Point) := by
      have h0 : gridBluePt i0 ⟨0, Nat.succ_pos k⟩ ∈ convexHull ℝ (blueCol k i0 : Set Point) :=
        subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have h1 : gridBluePt i0 ⟨1, by omega⟩ ∈ convexHull ℝ (blueCol k i0 : Set Point) :=
        subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have heq : pt 2 2 =
          (1 / 2 : ℝ) • gridBluePt i0 ⟨0, Nat.succ_pos k⟩ +
          (1 / 2 : ℝ) • gridBluePt i0 ⟨1, by omega⟩ := by
        ext c; fin_cases c <;> simp [gridBluePt, i0] <;> ring
      rw [heq]
      exact (convex_convexHull ℝ _) h0 h1 (by norm_num) (by norm_num) (by norm_num)
    have hmidR : pt 2 2 ∈ convexHull ℝ (redRow k i0 : Set Point) := by
      have h0 : gridRedPt i0 ⟨0, Nat.succ_pos k⟩ ∈ convexHull ℝ (redRow k i0 : Set Point) :=
        subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have h1 : gridRedPt i0 ⟨1, by omega⟩ ∈ convexHull ℝ (redRow k i0 : Set Point) :=
        subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have heq : pt 2 2 =
          (1 / 2 : ℝ) • gridRedPt i0 ⟨0, Nat.succ_pos k⟩ +
          (1 / 2 : ℝ) • gridRedPt i0 ⟨1, by omega⟩ := by
        ext c; fin_cases c <;> simp [gridRedPt, i0] <;> ring
      rw [heq]
      exact (convex_convexHull ℝ _) h0 h1 (by norm_num) (by norm_num) (by norm_num)
    exact Set.disjoint_left.mp (hP.2.2 hB0 hR0 hne) hmidB hmidR

/-- Counting helper: if an interval partition `blocks` of `Fin (k + 1)` separates `s` adjacent
pairs `(j, j + 1)`, then `blocks` has at least `1 + s` nonempty blocks. -/
private lemma card_blocks_ge_one_add_cuts {k : ℕ} {α : Type*} [DecidableEq α]
    (blocks : Finset (Finset α)) (f : Fin (k + 1) → α)
    (hcov : ∀ j : Fin (k + 1), ∃ B ∈ blocks, f j ∈ B)
    (hdisj : (blocks : Set (Finset α)).Pairwise Disjoint)
    (hinterval : ∀ B ∈ blocks, ∀ (a b c : Fin (k + 1)),
      a ≤ c → c ≤ b → f a ∈ B → f b ∈ B → f c ∈ B) :
    1 + (Finset.univ.filter fun j : Fin k ↦
        ∀ B ∈ blocks, ¬ (f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B)).card ≤
      blocks.card := by
  classical
  let used := blocks.filter fun B ↦ (Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B).Nonempty
  have hused_le : used.card ≤ blocks.card := Finset.card_le_card (Finset.filter_subset _ _)
  let stay := Finset.univ.filter fun j : Fin k ↦
    ∃ B ∈ blocks, f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B
  let cuts := Finset.univ.filter fun j : Fin k ↦
    ∀ B ∈ blocks, ¬ (f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B)
  have hstay_cuts : stay.card + cuts.card = k := by
    have hdisj_sc : Disjoint stay cuts := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases (Finset.mem_filter.mp hj1).2 with ⟨B, hB, h1, h2⟩
      exact (Finset.mem_filter.mp hj2).2 B hB ⟨h1, h2⟩
    have hunion_sc : stay ∪ cuts = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        stay, cuts]
      by_cases h : ∃ B ∈ blocks, f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B
      · exact Or.inl h
      · exact Or.inr fun B hB hpair ↦ h ⟨B, hB, hpair⟩
    rw [← Finset.card_union_of_disjoint hdisj_sc, hunion_sc, Finset.card_univ, Fintype.card_fin]
  -- For any nonempty interval `T ⊆ Fin (k + 1)`, every `x ∈ T.erase (T.max' hT)` has `x + 1 ∈ T`,
  -- so `T.card ≤ stays_B.card + 1`.
  have hper_block : ∀ B ∈ used,
      (Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B).card ≤
      (Finset.univ.filter fun j : Fin k ↦
        f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B).card + 1 := by
    intro B hB
    set T := Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B
    have hTne : T.Nonempty := (Finset.mem_filter.mp hB).2
    have hB_blk : B ∈ blocks := (Finset.mem_filter.mp hB).1
    let m := T.max' hTne
    have hm_in : f m ∈ B := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    have hsub : T.erase m ⊆
        (Finset.univ.filter fun j : Fin k ↦
          f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B).image
          (fun j : Fin k ↦ (⟨j.val, by omega⟩ : Fin (k + 1))) := by
      intro x hx
      obtain ⟨hxm, hxT⟩ := Finset.mem_erase.mp hx
      have hx_le : x ≤ m := Finset.le_max' T x hxT
      have hx_lt : x.val < m.val := lt_of_le_of_ne hx_le (fun h ↦ hxm (Fin.ext h))
      have hxk : x.val < k := by omega
      refine Finset.mem_image.mpr ⟨⟨x.val, hxk⟩, ?_, by ext; rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxT).2, ?_⟩
      exact hinterval B hB_blk x m ⟨x.val + 1, by omega⟩
        (by simp [Fin.le_def]) (by simp [Fin.le_def]; omega)
        (Finset.mem_filter.mp hxT).2 hm_in
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne)] at hle
    have hpos : 1 ≤ T.card := hTne.card_pos
    omega
  -- `∑ B ∈ used, stays_B.card = stay.card` since the per-block stay sets are pairwise disjoint!
  have hstay_eq : ∑ B ∈ used,
      (Finset.univ.filter fun j : Fin k ↦
        f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B).card = stay.card := by
    have hpw : (used : Set (Finset α)).PairwiseDisjoint fun B ↦
        Finset.univ.filter fun j : Fin k ↦
          f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)).1 hne)
        (Finset.mem_filter.mp hj₁).2.1 (Finset.mem_filter.mp hj₂).2.1
    rw [← Finset.card_biUnion hpw]
    congr 1
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, used, stay]
    constructor
    · rintro ⟨B, ⟨hB, _⟩, h1, h2⟩
      exact ⟨B, hB, h1, h2⟩
    · rintro ⟨B, hB, h1, h2⟩
      exact ⟨B, ⟨hB, ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩⟩, h1, h2⟩
  -- `∑ B ∈ used, (filter (in B)).card = k + 1` (blocks are pairwise disjoint and cover `range f`).
  have hsum_pts : ∑ B ∈ used, (Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B).card = k + 1 := by
    have hpw : (used : Set (Finset α)).PairwiseDisjoint fun B ↦
        Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)).1 hne)
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    rw [← Finset.card_biUnion hpw]
    have hunion : (used.biUnion fun B ↦ Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B) =
        Finset.univ := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, used]
      obtain ⟨B, hB, hjB⟩ := hcov j
      exact ⟨B, ⟨hB, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB⟩⟩⟩, hjB⟩
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_ineq : k + 1 ≤ stay.card + used.card := by
    calc k + 1
        = ∑ B ∈ used, (Finset.univ.filter fun j : Fin (k + 1) ↦ f j ∈ B).card := hsum_pts.symm
      _ ≤ ∑ B ∈ used, ((Finset.univ.filter fun j : Fin k ↦
            f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B).card + 1) :=
            Finset.sum_le_sum hper_block
      _ = (∑ B ∈ used, (Finset.univ.filter fun j : Fin k ↦
            f ⟨j.val, by omega⟩ ∈ B ∧ f ⟨j.val + 1, by omega⟩ ∈ B).card) +
            ∑ _B ∈ used, 1 := Finset.sum_add_distrib
      _ = stay.card + used.card := by simp [hstay_eq]
  change 1 + cuts.card ≤ blocks.card
  omega

/-- Any island partition `P'` compatible with an overlap-greedy cover `L` on the `k`-grid has
cardinality at least `2k + k^2` (Section 3, `main.tex:433`). -/
theorem compatible_grid_card_ge {k : ℕ} {L : List (Finset Point)}
    (hL : IsOverlapGreedyRun (gridPoints k) (gridColor k) L)
    {P' : Finset (Finset Point)}
    (hP' : IsIslandPartition (gridPoints k) (gridColor k) P')
    (hcompat : AreCompatibleIslands (fun i : Fin L.length ↦ L[i.val]) P') :
    2 * k + k ^ 2 ≤ P'.card := by
  classical
  rw [isIslandPartition_iff] at hP'
  obtain ⟨hcover, _hlen⟩ := overlapGreedy_grid_exact hL
  rw [areCompatibleIslands_iff] at hcompat
  obtain ⟨ℱ, hℱ_union, hℱ_disj, hℱ_fam⟩ := hcompat
  rw [areCompatibleFamilies_iff] at hℱ_fam
  obtain ⟨hℱ_cov, hℱ_sub, _⟩ := hℱ_fam
  -- Map each `i` to the index `idxB i` of `blueCol k i` and `j` to `idxR j` of `redRow k j`.
  have hmem_L : ∀ I ∈ gridGreedyCover k, ∃ t : Fin L.length, L[t.val] = I := by
    intro I hI
    rw [← hcover, List.mem_toFinset, List.mem_iff_getElem] at hI
    rcases hI with ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  choose idxB hidxB using fun i : Fin k ↦
    hmem_L (blueCol k i)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  choose idxR hidxR using fun j : Fin k ↦
    hmem_L (redRow k j)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  -- All `2k` indices `idxB i` and `idxR j` are pairwise distinct.
  have hidxB_inj : Function.Injective idxB := by
    intro i₁ i₂ h
    have heq : blueCol k i₁ = blueCol k i₂ := by rw [← hidxB i₁, ← hidxB i₂, h]
    by_contra hne
    have hpt : gridBluePt i₁ ⟨0, Nat.succ_pos k⟩ ∈ blueCol k i₂ := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (blueCol_disjoint_blueCol hne)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt
  have hidxR_inj : Function.Injective idxR := by
    intro j₁ j₂ h
    have heq : redRow k j₁ = redRow k j₂ := by rw [← hidxR j₁, ← hidxR j₂, h]
    by_contra hne
    have hpt : gridRedPt j₁ ⟨0, Nat.succ_pos k⟩ ∈ redRow k j₂ := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (redRow_disjoint_redRow hne)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt
  have hidx_ne : ∀ i j : Fin k, idxB i ≠ idxR j := by
    intro i j h
    have heq : blueCol k i = redRow k j := by rw [← hidxB i, ← hidxR j, h]
    have hpt : gridBluePt i ⟨0, Nat.succ_pos k⟩ ∈ redRow k j := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (blueCol_disjoint_redRow i j)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hpt
  -- Because the `2k` islands of `gridGreedyCover k` are pairwise disjoint, each `ℱ (idxB i)` covers
  -- all of `blueCol k i` and each `ℱ (idxR j)` covers all of `redRow k j`.
  have hcovB : ∀ (i : Fin k) (j : Fin (k + 1)), ∃ B ∈ ℱ (idxB i), gridBluePt i j ∈ B := by
    intro i j
    have hp_in : gridBluePt i j ∈ Finset.univ.biUnion (fun t : Fin L.length ↦ L[t.val]) := by
      refine Finset.mem_biUnion.mpr ⟨idxB i, Finset.mem_univ _, ?_⟩
      rw [hidxB i]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    rw [← hℱ_cov] at hp_in
    rcases Finset.mem_biUnion.mp hp_in with ⟨t, _, hp_t⟩
    have ht_eq : t = idxB i := by
      by_contra hne
      have hpt_Lt : gridBluePt i j ∈ L[t.val] := hℱ_sub t hp_t
      have hLt_mem : L[t.val] ∈ gridGreedyCover k := by
        rw [← hcover]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
      have hBi_mem : blueCol k i ∈ gridGreedyCover k :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hne_set : L[t.val] ≠ blueCol k i := by
        rw [← hidxB i]
        intro heq
        exact hne (Fin.ext (List.nodup_iff_injective_getElem.mp hL.nodup heq |> congr_arg Fin.val))
      exact Finset.disjoint_left.mp
        (gridGreedyCover_pairwise_disjoint k hLt_mem hBi_mem hne_set) hpt_Lt
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    subst ht_eq
    rcases Finset.mem_biUnion.mp hp_t with ⟨B, hB, hpB⟩
    exact ⟨B, hB, hpB⟩
  have hcovR : ∀ (j : Fin k) (i : Fin (k + 1)), ∃ B ∈ ℱ (idxR j), gridRedPt j i ∈ B := by
    intro j i
    have hp_in : gridRedPt j i ∈ Finset.univ.biUnion (fun t : Fin L.length ↦ L[t.val]) := by
      refine Finset.mem_biUnion.mpr ⟨idxR j, Finset.mem_univ _, ?_⟩
      rw [hidxR j]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [← hℱ_cov] at hp_in
    rcases Finset.mem_biUnion.mp hp_in with ⟨t, _, hp_t⟩
    have ht_eq : t = idxR j := by
      by_contra hne
      have hpt_Lt : gridRedPt j i ∈ L[t.val] := hℱ_sub t hp_t
      have hLt_mem : L[t.val] ∈ gridGreedyCover k := by
        rw [← hcover]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
      have hRj_mem : redRow k j ∈ gridGreedyCover k :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hne_set : L[t.val] ≠ redRow k j := by
        rw [← hidxR j]
        intro heq
        exact hne (Fin.ext (List.nodup_iff_injective_getElem.mp hL.nodup heq |> congr_arg Fin.val))
      exact Finset.disjoint_left.mp
        (gridGreedyCover_pairwise_disjoint k hLt_mem hRj_mem hne_set) hpt_Lt
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    subst ht_eq
    rcases Finset.mem_biUnion.mp hp_t with ⟨B, hB, hpB⟩
    exact ⟨B, hB, hpB⟩
  -- For any `t`, blocks in `ℱ t` are pairwise disjoint as finsets (since their convex hulls are).
  have hdisj_family : ∀ t : Fin L.length, (ℱ t : Set (Finset Point)).Pairwise Disjoint := by
    intro t A hA B hB hAB
    have hA' : A ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hA⟩
    have hB' : B ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hB⟩
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact Set.disjoint_left.mp (hP'.2.2 hA' hB' hAB)
      (subset_convexHull ℝ _ hpA) (subset_convexHull ℝ _ hpB)
  -- At every crossing `(i, j)`, either the blue vertical edge or the red horizontal edge is cut;
  -- otherwise both convex hulls contain `(2(i + 1), 2(j + 1))`.
  have hcross : ∀ (i j : Fin k),
      (∀ B ∈ ℱ (idxB i), ¬ (gridBluePt i ⟨j.val, by omega⟩ ∈ B ∧
          gridBluePt i ⟨j.val + 1, by omega⟩ ∈ B)) ∨
      (∀ R ∈ ℱ (idxR j), ¬ (gridRedPt j ⟨i.val, by omega⟩ ∈ R ∧
          gridRedPt j ⟨i.val + 1, by omega⟩ ∈ R)) := by
    intro i j
    by_contra h
    push Not at h
    rcases h with ⟨⟨B, hB, hB1, hB2⟩, ⟨R, hR, hR1, hR2⟩⟩
    have hBR_ne : B ≠ R := fun heq ↦
      Finset.disjoint_left.mp (hℱ_disj (hidx_ne i j)) hB (heq ▸ hR)
    have hB_mem : B ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨idxB i, Finset.mem_univ _, hB⟩
    have hR_mem : R ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨idxR j, Finset.mem_univ _, hR⟩
    let mid := pt (2 * ((i.val + 1 : ℕ) : ℝ)) (2 * ((j.val + 1 : ℕ) : ℝ))
    have hmidB : mid ∈ convexHull ℝ (B : Set Point) := by
      have heq : mid =
          (1 / 2 : ℝ) • gridBluePt i ⟨j.val, by omega⟩ +
          (1 / 2 : ℝ) • gridBluePt i ⟨j.val + 1, by omega⟩ := by
        ext c; fin_cases c <;> simp [mid, gridBluePt] <;> ring
      rw [heq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hB1) (subset_convexHull ℝ _ hB2)
        (by norm_num) (by norm_num) (by norm_num)
    have hmidR : mid ∈ convexHull ℝ (R : Set Point) := by
      have heq : mid =
          (1 / 2 : ℝ) • gridRedPt j ⟨i.val, by omega⟩ +
          (1 / 2 : ℝ) • gridRedPt j ⟨i.val + 1, by omega⟩ := by
        ext c; fin_cases c <;> simp [mid, gridRedPt] <;> ring
      rw [heq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hR1) (subset_convexHull ℝ _ hR2)
        (by norm_num) (by norm_num) (by norm_num)
    exact Set.disjoint_left.mp (hP'.2.2 hB_mem hR_mem hBR_ne) hmidB hmidR
  -- Apply `card_blocks_ge_one_add_cuts` to each blue column and red row.
  let cutsB (i : Fin k) := (Finset.univ.filter fun j : Fin k ↦
    ∀ B ∈ ℱ (idxB i), ¬ (gridBluePt i ⟨j.val, by omega⟩ ∈ B ∧
      gridBluePt i ⟨j.val + 1, by omega⟩ ∈ B)).card
  let cutsR (j : Fin k) := (Finset.univ.filter fun i : Fin k ↦
    ∀ R ∈ ℱ (idxR j), ¬ (gridRedPt j ⟨i.val, by omega⟩ ∈ R ∧
      gridRedPt j ⟨i.val + 1, by omega⟩ ∈ R)).card
  -- Every block in `ℱ (idxB i)` or `ℱ (idxR j)` is an interval along its line.
  have hB_interval : ∀ i : Fin k, ∀ B ∈ ℱ (idxB i), ∀ (a b c : Fin (k + 1)),
      a ≤ c → c ≤ b → gridBluePt i a ∈ B → gridBluePt i b ∈ B → gridBluePt i c ∈ B := by
    intro i B hB a b c hac hcb ha hb
    rcases eq_or_lt_of_le (hac.trans hcb) with hab | hab
    · have : c = a := le_antisymm (hcb.trans_eq hab.symm) hac
      rwa [this]
    · obtain ⟨B', hB', hcB'⟩ := hcovB i c
      have hB_mem : B ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨idxB i, Finset.mem_univ _, hB⟩
      have hB'_mem : B' ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨idxB i, Finset.mem_univ _, hB'⟩
      have hc_hull : gridBluePt i c ∈ convexHull ℝ (B : Set Point) := by
        have hdiff : (0 : ℝ) < (b.val : ℝ) - (a.val : ℝ) := by
          have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
          linarith
        let w : ℝ := ((c.val : ℝ) - (a.val : ℝ)) / ((b.val : ℝ) - (a.val : ℝ))
        have hw0 : 0 ≤ w := div_nonneg (by
          have : (a.val : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hac
          linarith) hdiff.le
        have hw1 : w ≤ 1 := (div_le_one hdiff).mpr (by
          have : (c.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hcb
          linarith)
        have heq : gridBluePt i c = (1 - w) • gridBluePt i a + w • gridBluePt i b := by
          ext coord
          fin_cases coord
          · change gridBluePt i c 0 = ((1 - w) • gridBluePt i a + w • gridBluePt i b) 0
            simp only [gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
            ring
          · change gridBluePt i c 1 = ((1 - w) • gridBluePt i a + w • gridBluePt i b) 1
            simp only [gridBluePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, w]
            field_simp [hdiff.ne']
            ring
        rw [heq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
          (by linarith) hw0 (by ring)
      have hBB' : B = B' := by
        by_contra hne
        exact Set.disjoint_left.mp (hP'.2.2 hB_mem hB'_mem hne) hc_hull
          (subset_convexHull ℝ _ hcB')
      rwa [hBB']
  have hR_interval : ∀ j : Fin k, ∀ R ∈ ℱ (idxR j), ∀ (a b c : Fin (k + 1)),
      a ≤ c → c ≤ b → gridRedPt j a ∈ R → gridRedPt j b ∈ R → gridRedPt j c ∈ R := by
    intro j R hR a b c hac hcb ha hb
    rcases eq_or_lt_of_le (hac.trans hcb) with hab | hab
    · have : c = a := le_antisymm (hcb.trans_eq hab.symm) hac
      rwa [this]
    · obtain ⟨R', hR', hcR'⟩ := hcovR j c
      have hR_mem : R ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨idxR j, Finset.mem_univ _, hR⟩
      have hR'_mem : R' ∈ P' := hℱ_union ▸ Finset.mem_biUnion.mpr ⟨idxR j, Finset.mem_univ _, hR'⟩
      have hc_hull : gridRedPt j c ∈ convexHull ℝ (R : Set Point) := by
        have hdiff : (0 : ℝ) < (b.val : ℝ) - (a.val : ℝ) := by
          have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
          linarith
        let w : ℝ := ((c.val : ℝ) - (a.val : ℝ)) / ((b.val : ℝ) - (a.val : ℝ))
        have hw0 : 0 ≤ w := div_nonneg (by
          have : (a.val : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hac
          linarith) hdiff.le
        have hw1 : w ≤ 1 := (div_le_one hdiff).mpr (by
          have : (c.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hcb
          linarith)
        have heq : gridRedPt j c = (1 - w) • gridRedPt j a + w • gridRedPt j b := by
          ext coord
          fin_cases coord
          · change gridRedPt j c 0 = ((1 - w) • gridRedPt j a + w • gridRedPt j b) 0
            simp only [gridRedPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, w]
            field_simp [hdiff.ne']
            ring
          · change gridRedPt j c 1 = ((1 - w) • gridRedPt j a + w • gridRedPt j b) 1
            simp only [gridRedPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
            ring
        rw [heq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
          (by linarith) hw0 (by ring)
      have hRR' : R = R' := by
        by_contra hne
        exact Set.disjoint_left.mp (hP'.2.2 hR_mem hR'_mem hne) hc_hull
          (subset_convexHull ℝ _ hcR')
      rwa [hRR']
  have hB_bound : ∀ i : Fin k, 1 + cutsB i ≤ (ℱ (idxB i)).card := fun i ↦
    card_blocks_ge_one_add_cuts (ℱ (idxB i)) (gridBluePt i)
      (hcovB i) (hdisj_family (idxB i)) (hB_interval i)
  have hR_bound : ∀ j : Fin k, 1 + cutsR j ≤ (ℱ (idxR j)).card := fun j ↦
    card_blocks_ge_one_add_cuts (ℱ (idxR j)) (gridRedPt j)
      (hcovR j) (hdisj_family (idxR j)) (hR_interval j)
  -- Total cuts across all `k^2` crossings is at least `k^2`.
  have hcuts_sum : k ^ 2 ≤ (∑ i : Fin k, cutsB i) + (∑ j : Fin k, cutsR j) := by
    have hpair : ∀ p : Fin k × Fin k,
        1 ≤ (if ∀ B ∈ ℱ (idxB p.1), ¬ (gridBluePt p.1 ⟨p.2.val, by omega⟩ ∈ B ∧
                gridBluePt p.1 ⟨p.2.val + 1, by omega⟩ ∈ B) then 1 else 0) +
            (if ∀ R ∈ ℱ (idxR p.2), ¬ (gridRedPt p.2 ⟨p.1.val, by omega⟩ ∈ R ∧
                gridRedPt p.2 ⟨p.1.val + 1, by omega⟩ ∈ R) then 1 else 0) := by
      intro ⟨i, j⟩
      rcases hcross i j with h1 | h2
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]; omega
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]; omega
    calc k ^ 2 = ∑ _p : Fin k × Fin k, 1 := by simp [sq]
      _ ≤ ∑ p : Fin k × Fin k,
            ((if ∀ B ∈ ℱ (idxB p.1), ¬ (gridBluePt p.1 ⟨p.2.val, by omega⟩ ∈ B ∧
                gridBluePt p.1 ⟨p.2.val + 1, by omega⟩ ∈ B) then 1 else 0) +
             (if ∀ R ∈ ℱ (idxR p.2), ¬ (gridRedPt p.2 ⟨p.1.val, by omega⟩ ∈ R ∧
                gridRedPt p.2 ⟨p.1.val + 1, by omega⟩ ∈ R) then 1 else 0)) :=
          Finset.sum_le_sum fun p _ ↦ hpair p
      _ = (∑ p : Fin k × Fin k,
            if ∀ B ∈ ℱ (idxB p.1), ¬ (gridBluePt p.1 ⟨p.2.val, by omega⟩ ∈ B ∧
                gridBluePt p.1 ⟨p.2.val + 1, by omega⟩ ∈ B) then 1 else 0) +
          (∑ p : Fin k × Fin k,
            if ∀ R ∈ ℱ (idxR p.2), ¬ (gridRedPt p.2 ⟨p.1.val, by omega⟩ ∈ R ∧
                gridRedPt p.2 ⟨p.1.val + 1, by omega⟩ ∈ R) then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin k, cutsB i) + (∑ j : Fin k, cutsR j) := by
          congr 1
          · rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [cutsB]; rw [Finset.card_filter]
          · rw [Fintype.sum_prod_type_right]
            exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [cutsR]; rw [Finset.card_filter]
  -- Sum `(ℱ t).card` over all `t : Fin L.length`.
  have hP'_card : (∑ i : Fin k, (ℱ (idxB i)).card) + (∑ j : Fin k, (ℱ (idxR j)).card) ≤
      P'.card := by
    rw [← hℱ_union, Finset.card_biUnion (fun a _ b _ hab ↦ hℱ_disj hab)]
    let sB := Finset.univ.image idxB
    let sR := Finset.univ.image idxR
    have hdisj_s : Disjoint sB sR := by
      rw [Finset.disjoint_left]
      intro t htB htR
      rcases Finset.mem_image.mp htB with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp htR with ⟨j, _, heq⟩
      exact hidx_ne i j heq.symm
    calc (∑ i : Fin k, (ℱ (idxB i)).card) + (∑ j : Fin k, (ℱ (idxR j)).card)
        = (∑ t ∈ sB, (ℱ t).card) + (∑ t ∈ sR, (ℱ t).card) := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hidxB_inj h),
              Finset.sum_image (fun a _ b _ h ↦ hidxR_inj h)]
      _ = ∑ t ∈ sB ∪ sR, (ℱ t).card := (Finset.sum_union hdisj_s).symm
      _ ≤ ∑ t ∈ Finset.univ, (ℱ t).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsumB : k + ∑ i : Fin k, cutsB i ≤ ∑ i : Fin k, (ℱ (idxB i)).card := by
    calc k + ∑ i : Fin k, cutsB i
        = ∑ i : Fin k, (1 + cutsB i) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ i : Fin k, (ℱ (idxB i)).card := Finset.sum_le_sum fun i _ ↦ hB_bound i
  have hsumR : k + ∑ j : Fin k, cutsR j ≤ ∑ j : Fin k, (ℱ (idxR j)).card := by
    calc k + ∑ j : Fin k, cutsR j
        = ∑ j : Fin k, (1 + cutsR j) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ j : Fin k, (ℱ (idxR j)).card := Finset.sum_le_sum fun j _ ↦ hR_bound j
  omega

/-- **Section 3 Lower Bound Lemma** (`main.tex:429-431`): Any algorithm that returns islands
compatible with those returned by overlap-greedy has approximation ratio `Ω(max {Opt_P, √n})`.
Concretely, for every `k ≥ 1`, on the `k`-grid instance of `n = 2k(k + 1)` points, every
compatible island partition `P'` satisfies
`P'.card / Opt_P ≥ (1 / 6) * max Opt_P (√n)`. -/
theorem overlapGreedy_compatible_approxRatio_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      let S := gridPoints k
      let col := gridColor k
      ∀ (L : List (Finset Point)), IsOverlapGreedyRun S col L →
        ∀ (P' : Finset (Finset Point)), IsIslandPartition S col P' →
          AreCompatibleIslands (fun i : Fin L.length ↦ L[i.val]) P' →
            c * max (optPartition S col : ℝ) (Real.sqrt (S.card : ℝ)) ≤
              (P'.card : ℝ) / (optPartition S col : ℝ) := by
  refine ⟨1 / 6, by norm_num, fun k hk L hL P' hP' hcompat ↦ ?_⟩
  have hopt : optPartition (gridPoints k) (gridColor k) = 2 * k + 1 := optPartition_grid_eq hk
  have hP'_ge : 2 * k + k ^ 2 ≤ P'.card := compatible_grid_card_ge hL hP' hcompat
  have hcardS : (gridPoints k).card = 2 * k * (k + 1) := card_gridPoints k
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hopt_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) := by linarith
  have hP'_real : (2 * (k : ℝ) + (k : ℝ) ^ 2) ≤ (P'.card : ℝ) := by exact_mod_cast hP'_ge
  rw [hopt, hcardS]
  push_cast
  have hratio : (k : ℝ) / 2 ≤ (P'.card : ℝ) / (2 * (k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hopt_pos]
    nlinarith
  have hmax1 : (1 / 6 : ℝ) * (2 * (k : ℝ) + 1) ≤ (k : ℝ) / 2 := by linarith
  have hmax2 : (1 / 6 : ℝ) * Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) ≤ (k : ℝ) / 2 := by
    have hsq : Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) ≤ 2 * (k : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    linarith
  have hmax : (1 / 6 : ℝ) * max (2 * (k : ℝ) + 1) (Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1))) ≤
      (k : ℝ) / 2 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    exact max_le hmax1 hmax2
  exact hmax.trans hratio

end Papers.arxiv_2402_13340

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Cutting-and-Stacking Tower Geometry on $(0, \infty)$

Defines the $\sigma$-finite space `(PhaseSpace, phaseVol) = ((0, ∞), volume.comap Subtype.val)`
and general cutting-and-stacking tower parameters `RankOneParams` together with inductive tower
geometry (`height`, `floorLen`, `floorStart`, `totalLen`, `floorSet`, `floorSetIoi`, `towerSet`),
pairwise floor disjointness, stage exhaustion, and multi-stage column decomposition.

## Main declarations

- `Papers.«arxiv-2410.11787».PhaseSpace`, `Papers.«arxiv-2410.11787».phaseVol`,
  `Papers.«arxiv-2410.11787».phaseVol_preimage_Ioc`, `Papers.«arxiv-2410.11787».phaseVol_univ`:
  the $\sigma$-finite Lebesgue space `((0, ∞), volume.comap Subtype.val)`.
- `Papers.«arxiv-2410.11787».RankOneParams`: cutting and spacer parameters `(r, s)` with top-spacer
  and total-length divergence conditions.
- `Papers.«arxiv-2410.11787».RankOneParams.pairwiseDisjoint_floorSetIoi`,
  `Papers.«arxiv-2410.11787».RankOneParams.iUnion_towerSet_eq_univ`,
  `Papers.«arxiv-2410.11787».RankOneParams.floorSetIoi_sub_floorSetIoi`: pairwise disjointness of
  stage floors, tower exhaustion of `(0, ∞)`, and exact multi-stage refinement.

## Source correspondence

Corresponds to Section 2 (`\bf Rank-one constructions. \rm`) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Phase Space and Interval Grid Helpers -/

/-- The $\sigma$-finite phase space $(0, \infty) \subseteq \mathbb{R}$. -/
abbrev PhaseSpace : Type := Set.Ioi (0 : ℝ)

private lemma measurableEmbedding_phaseSpace :
    MeasurableEmbedding (Subtype.val : PhaseSpace → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

/-- Lebesgue measure restricted to $(0, \infty)$ as a measure on `PhaseSpace`. -/
def phaseVol : Measure PhaseSpace := Measure.comap Subtype.val volume

/-- `phaseVol` of any set equals the Lebesgue volume of its image in `(0, ∞)`. -/
theorem phaseVol_apply (s : Set PhaseSpace) :
    phaseVol s = volume ((Subtype.val : PhaseSpace → ℝ) '' s) := by
  rw [phaseVol, measurableEmbedding_phaseSpace.comap_apply]

instance instNullSingletonClassPhaseVol : NullSingletonClass phaseVol := by
  refine ⟨fun x ↦ ?_⟩
  rw [phaseVol, measurableEmbedding_phaseSpace.comap_apply, Set.image_singleton,
    Real.volume_singleton]

/-- Measure of the subtype preimage of `Set.Ioc a b` inside `PhaseSpace` when `0 ≤ a ≤ b`. -/
theorem phaseVol_preimage_Ioc {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    phaseVol ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [phaseVol, measurableEmbedding_phaseSpace.comap_apply, Subtype.image_preimage_coe]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc a b = Set.Ioc a b :=
    Set.inter_eq_right.mpr fun _ hx ↦ lt_of_le_of_lt ha hx.1
  rw [hinter, Real.volume_Ioc]

instance instSigmaFinitePhaseVol : SigmaFinite phaseVol := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (n : ℝ)
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by
      rw [phaseVol_preimage_Ioc le_rfl (Nat.cast_nonneg n)]
      exact ENNReal.ofReal_lt_top
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      exact ⟨n, x.2, hn⟩ }⟩⟩

/-- Total `phaseVol` of `PhaseSpace` is `⊤`. -/
theorem phaseVol_univ : phaseVol Set.univ = ⊤ := by
  rw [phaseVol, measurableEmbedding_phaseSpace.comap_apply, Subtype.coe_image_univ,
    Real.volume_Ioi]

private lemma pairwiseDisjoint_Ioc_grid (a δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    (Finset.range N : Set ℕ).PairwiseDisjoint
      (fun m ↦ Set.Ioc (a + (m : ℝ) * δ) (a + ((m + 1 : ℕ) : ℝ) * δ)) := by
  intro m₁ _ m₂ _ hne
  change Disjoint _ _
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle : ((m₁ + 1 : ℕ) : ℝ) ≤ m₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((m₁ + 1 : ℕ) : ℝ) * δ ≤ (m₂ : ℝ) * δ := mul_le_mul_of_nonneg_right hle hδ.le
    linarith [hx₁.2, hx₂.1]
  · rw [Set.disjoint_right]
    intro x hx₂ hx₁
    have hle : ((m₂ + 1 : ℕ) : ℝ) ≤ m₁ := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((m₂ + 1 : ℕ) : ℝ) * δ ≤ (m₁ : ℝ) * δ := mul_le_mul_of_nonneg_right hle hδ.le
    linarith [hx₂.2, hx₁.1]

private lemma biUnion_Ioc_grid (a δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    (⋃ m ∈ Finset.range N, Set.Ioc (a + (m : ℝ) * δ) (a + ((m + 1 : ℕ) : ℝ) * δ)) =
      Set.Ioc a (a + (N : ℝ) * δ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.range_add_one, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, ih,
      Set.union_comm]
    have h1 : a ≤ a + (n : ℝ) * δ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.le)
    have h2 : a + (n : ℝ) * δ ≤ a + ((n + 1 : ℕ) : ℝ) * δ := by
      push_cast; nlinarith
    exact Set.Ioc_union_Ioc_eq_Ioc h1 h2

/-! ### 2. Stage Geometry of Cutting-and-Stacking Towers -/

/-- Column starting index in stage `j + 1` for column `c` when stage `j` has height `h` and
cutting multiplicity `r`. -/
@[expose] def colStartNat (h r : ℕ) (s : Fin r → ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => colStartNat h r s c + h + if hc : c < r then s ⟨c, hc⟩ else 0

lemma colStartNat_succ (h r : ℕ) (s : Fin r → ℕ) (c : ℕ) :
    colStartNat h r s (c + 1) = colStartNat h r s c + h + if hc : c < r then s ⟨c, hc⟩ else 0 :=
  rfl

/-- Cumulative spacer count before column `c` for cutting multiplicity `r`. -/
@[expose] def spacerOffsetNat (r : ℕ) (s : Fin r → ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => spacerOffsetNat r s c + if hc : c < r then s ⟨c, hc⟩ else 0

private lemma colStartNat_eq (h r : ℕ) (s : Fin r → ℕ) (c : ℕ) :
    colStartNat h r s c = c * h + spacerOffsetNat r s c := by
  induction c with
  | zero => simp [colStartNat, spacerOffsetNat]
  | succ c ih =>
    simp only [colStartNat, spacerOffsetNat, ih, Nat.succ_mul]
    omega

private lemma spacerOffsetNat_eq_sum (r : ℕ) (s : Fin r → ℕ) :
    spacerOffsetNat r s r = ∑ c : Fin r, s c := by
  have hgen : ∀ k ≤ r,
      spacerOffsetNat r s k = ∑ c : Fin r, if (c : ℕ) < k then s c else 0 := by
    intro k hk
    induction k with
    | zero => simp [spacerOffsetNat]
    | succ k ih =>
      rw [spacerOffsetNat, dite_eq_left (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
      have hterm : ∀ c : Fin r,
          (if (c : ℕ) < k + 1 then s c else 0) =
            (if (c : ℕ) < k then s c else 0) + if (c : ℕ) = k then s c else 0 := fun c ↦ by
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro c _ hc
        have hne : (c : ℕ) ≠ k := fun h ↦ hc (Fin.ext h)
        simp [hne]
      · intro hk_mem
        exact absurd (Finset.mem_univ _) hk_mem
  simpa using hgen r le_rfl

lemma colStartNat_mono_of_pos {h : ℕ} (hh : 0 < h) (r : ℕ) (s : Fin r → ℕ) :
    StrictMono (colStartNat h r s) := by
  refine strictMono_nat_of_lt_succ fun c ↦ ?_
  rw [colStartNat]
  omega

private lemma colStartNat_top_eq (h r : ℕ) (s : Fin r → ℕ) :
    colStartNat h r s r = r * h + ∑ c : Fin r, s c := by
  rw [colStartNat_eq, spacerOffsetNat_eq_sum]

/-- Geometric data of a single tower stage `j`. -/
structure StageGeom where
  /-- Number of floors in tower `j`. -/
  height : ℕ
  /-- Common Lebesgue length of each floor in tower `j`. -/
  floorLen : ℝ
  /-- Left endpoint of floor `i` (`0` for `i ≥ height`). -/
  floorStart : ℕ → ℝ
  /-- Right endpoint `height * floorLen` of tower `j`. -/
  totalLen : ℝ

/-- Floor starting position helper for the next tower stage. -/
@[expose] def nextFloorStart (h : ℕ) (L M : ℝ) (r : ℕ) (s : Fin r → ℕ) (prevStart : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  if hk : k < colStartNat h r s r then
    let c := Nat.find (⟨r - 1, by
      have hr : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        subst hr_eq
        simp [colStartNat] at hk
      rw [Nat.sub_add_cancel hr]
      exact hk⟩ : ∃ c, k < colStartNat h r s (c + 1))
    let d := k - colStartNat h r s c
    let L' := L / (r : ℝ)
    if d < h then prevStart d + (c : ℝ) * L'
    else M + ((spacerOffsetNat r s c + (d - h) : ℕ) : ℝ) * L'
  else 0

private lemma nextFloorStart_col {h : ℕ} (hh : 0 < h) {r : ℕ} (s : Fin r → ℕ)
    (L M : ℝ) (prevStart : ℕ → ℝ) (c : Fin r) {i : ℕ} (hi : i < h) :
    nextFloorStart h L M r s prevStart (colStartNat h r s c + i) =
      prevStart i + (c : ℝ) * (L / (r : ℝ)) := by
  have hmono := colStartNat_mono_of_pos hh r s
  have hlt_succ : colStartNat h r s c + i < colStartNat h r s (c + 1) := by
    rw [colStartNat, dite_eq_left c.2]
    simp only [Fin.eta]
    omega
  have hlt_top : colStartNat h r s c + i < colStartNat h r s r :=
    lt_of_lt_of_le hlt_succ (hmono.monotone c.2)
  rw [nextFloorStart, dite_eq_left hlt_top]
  let P : ℕ → Prop := fun c' ↦ colStartNat h r s c + i < colStartNat h r s (c' + 1)
  have hex : ∃ c', P c' := by
    refine ⟨r - 1, ?_⟩
    dsimp only [P]
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact c.elim0)]
    exact hlt_top
  have hfind : Nat.find hex = (c : ℕ) := by
    rw [Nat.find_eq_iff]
    refine ⟨hlt_succ, fun c' hc' hlt' ↦ ?_⟩
    have hle : colStartNat h r s (c' + 1) ≤ colStartNat h r s c := hmono.monotone hc'
    omega
  change (if (colStartNat h r s c + i - colStartNat h r s (Nat.find hex)) < h then _ else _) = _
  rw [hfind, Nat.add_sub_cancel_left]
  split_ifs
  · rfl

private lemma nextFloorStart_spacer {h : ℕ} (hh : 0 < h) {r : ℕ} (s : Fin r → ℕ)
    (L M : ℝ) (prevStart : ℕ → ℝ) (c : Fin r) {u : ℕ} (hu : u < s c) :
    nextFloorStart h L M r s prevStart (colStartNat h r s c + h + u) =
      M + ((spacerOffsetNat r s c + u : ℕ) : ℝ) * (L / (r : ℝ)) := by
  have hmono := colStartNat_mono_of_pos hh r s
  have hlt_succ : colStartNat h r s c + h + u < colStartNat h r s (c + 1) := by
    rw [colStartNat, dite_eq_left c.2]
    simp only [Fin.eta]
    omega
  have hlt_top : colStartNat h r s c + h + u < colStartNat h r s r :=
    lt_of_lt_of_le hlt_succ (hmono.monotone c.2)
  rw [nextFloorStart, dite_eq_left hlt_top]
  let P : ℕ → Prop := fun c' ↦ colStartNat h r s c + h + u < colStartNat h r s (c' + 1)
  have hex : ∃ c', P c' := by
    refine ⟨r - 1, ?_⟩
    dsimp only [P]
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact c.elim0)]
    exact hlt_top
  have hfind : Nat.find hex = (c : ℕ) := by
    rw [Nat.find_eq_iff]
    refine ⟨hlt_succ, fun c' hc' hlt' ↦ ?_⟩
    have hle : colStartNat h r s (c' + 1) ≤ colStartNat h r s c := hmono.monotone hc'
    omega
  have hd : colStartNat h r s c + h + u - colStartNat h r s c = h + u := by omega
  change (if (colStartNat h r s c + h + u - colStartNat h r s (Nat.find hex)) < h then _ else _) = _
  rw [hfind, hd]
  split_ifs with hlt_h
  · omega
  · rw [Nat.add_sub_cancel_left]

/-- Single recursion step for tower stage geometry. -/
@[expose] def nextStageGeom (r_j : ℕ) (s_j : Fin r_j → ℕ) (g : StageGeom) : StageGeom :=
  let h' := r_j * g.height + ∑ c : Fin r_j, s_j c
  let L' := g.floorLen / (r_j : ℝ)
  let M' := g.totalLen + ((∑ c : Fin r_j, s_j c : ℕ) : ℝ) * L'
  ⟨h', L', nextFloorStart g.height g.floorLen g.totalLen r_j s_j g.floorStart, M'⟩

/-- Recursive stage geometry sequence induced by cutting/spacer parameters `(r, s)`. -/
@[expose] def stageRec (r : ℕ → ℕ) (s : ∀ j, Fin (r j) → ℕ) : ℕ → StageGeom :=
  Nat.rec ⟨1, 1, fun _ ↦ 0, 1⟩ fun j g ↦ nextStageGeom (r j) (s j) g

/-- Cutting-and-stacking parameters defining a rank-one automorphism on `(0, ∞)`. -/
structure RankOneParams where
  /-- Number of columns cut at each stage `j` (at least `2`). -/
  r : ℕ → ℕ
  /-- At least two columns at every stage. -/
  hr : ∀ j, 2 ≤ r j
  /-- Number of spacers stacked above each column `c` at stage `j`. -/
  s : ∀ j, Fin (r j) → ℕ
  /-- At least one spacer above the final column so the top floor lies outside the prior tower. -/
  hs_top :
    ∀ j, 1 ≤ s j ⟨r j - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two (hr j)) Nat.zero_lt_one⟩
  /-- Total tower length diverges to `+∞` so the towers exhaust `(0, ∞)`. -/
  htend : Tendsto (fun j ↦ (stageRec r s j).totalLen) atTop atTop

namespace RankOneParams

variable (p : RankOneParams)

/-- Recursive stage geometry sequence of `p`. -/
@[expose] def stage (j : ℕ) : StageGeom := stageRec p.r p.s j

/-- Number of floors at stage `j`. -/
@[expose] def height (j : ℕ) : ℕ := (p.stage j).height

/-- Length of each floor at stage `j`. -/
@[expose] def floorLen (j : ℕ) : ℝ := (p.stage j).floorLen

/-- Left endpoint of floor `i` at stage `j`. -/
@[expose] def floorStart (j i : ℕ) : ℝ := (p.stage j).floorStart i

/-- Total length of tower `j`. -/
@[expose] def totalLen (j : ℕ) : ℝ := (p.stage j).totalLen

/-- Half-open interval `Set.Ioc` of floor `i` at stage `j` in `ℝ`. -/
@[expose] def floorSet (j i : ℕ) : Set ℝ :=
  Set.Ioc (p.floorStart j i) (p.floorStart j i + p.floorLen j)

lemma floorSet_def (j i : ℕ) :
    p.floorSet j i = Set.Ioc (p.floorStart j i) (p.floorStart j i + p.floorLen j) := rfl

@[simp] lemma mem_floorSet_iff {j i : ℕ} {x : ℝ} :
    x ∈ p.floorSet j i ↔ p.floorStart j i < x ∧ x ≤ p.floorStart j i + p.floorLen j := Iff.rfl

/-- Measurable subset of `PhaseSpace` corresponding to floor `i` at stage `j`. -/
@[expose] def floorSetIoi (j i : ℕ) : Set PhaseSpace :=
  (Subtype.val : PhaseSpace → ℝ) ⁻¹' p.floorSet j i

lemma floorSetIoi_def (j i : ℕ) :
    p.floorSetIoi j i = (Subtype.val : PhaseSpace → ℝ) ⁻¹' p.floorSet j i := rfl

@[simp] lemma mem_floorSetIoi_iff {j i : ℕ} {x : PhaseSpace} :
    x ∈ p.floorSetIoi j i ↔
      p.floorStart j i < (x : ℝ) ∧ (x : ℝ) ≤ p.floorStart j i + p.floorLen j := Iff.rfl

/-- Measurable subset of `PhaseSpace` corresponding to the stage-`j` tower `(0, totalLen j]`. -/
@[expose] def towerSet (j : ℕ) : Set PhaseSpace :=
  (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (p.totalLen j)

lemma towerSet_def (j : ℕ) :
    p.towerSet j = (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (p.totalLen j) := rfl

@[simp] lemma mem_towerSet_iff {j : ℕ} {x : PhaseSpace} :
    x ∈ p.towerSet j ↔ 0 < (x : ℝ) ∧ (x : ℝ) ≤ p.totalLen j := Iff.rfl

@[simp] theorem height_zero : p.height 0 = 1 := rfl
@[simp] theorem floorLen_zero : p.floorLen 0 = 1 := rfl
@[simp] theorem floorStart_zero (i : ℕ) : p.floorStart 0 i = 0 := rfl
@[simp] theorem totalLen_zero : p.totalLen 0 = 1 := rfl

theorem height_succ (j : ℕ) :
    p.height (j + 1) = p.r j * p.height j + ∑ c : Fin (p.r j), p.s j c := rfl

theorem floorLen_succ (j : ℕ) :
    p.floorLen (j + 1) = p.floorLen j / (p.r j : ℝ) := rfl

theorem totalLen_succ (j : ℕ) :
    p.totalLen (j + 1) =
      p.totalLen j + ((∑ c : Fin (p.r j), p.s j c : ℕ) : ℝ) * p.floorLen (j + 1) :=
  rfl

/-- Column starting floor index in stage `j + 1` for column `c`. -/
@[expose] def colStart (j c : ℕ) : ℕ := colStartNat (p.height j) (p.r j) (p.s j) c

lemma colStart_def (j c : ℕ) :
    p.colStart j c = colStartNat (p.height j) (p.r j) (p.s j) c := rfl

lemma colStart_zero (j : ℕ) : p.colStart j 0 = 0 := rfl

lemma colStart_succ (j c : ℕ) :
    p.colStart j (c + 1) = p.colStart j c + p.height j +
      if hc : c < p.r j then p.s j ⟨c, hc⟩ else 0 := rfl

/-- Cumulative spacer count before column `c` at stage `j`. -/
@[expose] def spacerOffset (j c : ℕ) : ℕ := spacerOffsetNat (p.r j) (p.s j) c

theorem colStart_top (j : ℕ) : p.colStart j (p.r j) = p.height (j + 1) :=
  colStartNat_top_eq (p.height j) (p.r j) (p.s j)

private structure StageInv (j : ℕ) : Prop where
  hpos : 0 < p.height j
  Lpos : 0 < p.floorLen j
  start0 : p.floorStart j 0 = 0
  total_eq : p.totalLen j = (p.height j : ℝ) * p.floorLen j
  bounds : ∀ i < p.height j, 0 ≤ p.floorStart j i ∧ p.floorStart j i + p.floorLen j ≤ p.totalLen j
  disj : (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint (p.floorSet j)
  union : (⋃ i ∈ Finset.range (p.height j), p.floorSet j i) = Set.Ioc 0 (p.totalLen j)

private lemma stageInv_zero : StageInv p 0 where
  hpos := zero_lt_one
  Lpos := zero_lt_one
  start0 := rfl
  total_eq := by simp
  bounds i hi := by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simp
  disj i₁ h₁ i₂ h₂ hne := by
    rw [Finset.coe_range, Set.mem_Iio, height_zero] at h₁ h₂
    omega
  union := by simp [floorSet]

private lemma stageInv_succ (j : ℕ) (ih : StageInv p j) : StageInv p (j + 1) := by
  have hr_pos : 0 < p.r j := lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
  have hL' : 0 < p.floorLen (j + 1) :=
    div_pos ih.Lpos (Nat.cast_pos.mpr hr_pos)
  have hh' : 0 < p.height (j + 1) := by
    rw [height_succ]
    exact Nat.add_pos_left (Nat.mul_pos hr_pos ih.hpos) _
  have hcol_start : ∀ (c : Fin (p.r j)) {i : ℕ} (hi : i < p.height j),
      p.floorStart (j + 1) (p.colStart j c + i) = p.floorStart j i + (c : ℝ) * p.floorLen (j + 1) :=
    fun c i hi ↦ nextFloorStart_col ih.hpos (p.s j) (p.floorLen j) (p.totalLen j)
      (p.floorStart j) c hi
  have hsp_start : ∀ (c : Fin (p.r j)) {u : ℕ} (hu : u < p.s j c),
      p.floorStart (j + 1) (p.colStart j c + p.height j + u) =
        p.totalLen j + ((p.spacerOffset j c + u : ℕ) : ℝ) * p.floorLen (j + 1) :=
    fun c u hu ↦ nextFloorStart_spacer ih.hpos (p.s j) (p.floorLen j) (p.totalLen j)
      (p.floorStart j) c hu
  have hstart0 : p.floorStart (j + 1) 0 = 0 := by
    have h0 := hcol_start ⟨0, hr_pos⟩ ih.hpos
    simpa [colStart, colStartNat, ih.start0] using h0
  have htot : p.totalLen (j + 1) = (p.height (j + 1) : ℝ) * p.floorLen (j + 1) := by
    rw [totalLen_succ, height_succ, ih.total_eq]
    have hLr : (p.r j : ℝ) * p.floorLen (j + 1) = p.floorLen j := by
      rw [floorLen_succ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr_pos.ne')]
    push_cast
    nlinarith
  have hdecomp : ∀ k < p.height (j + 1),
      (∃ (c : Fin (p.r j)) (i : ℕ), i < p.height j ∧ k = p.colStart j c + i) ∨
      (∃ (c : Fin (p.r j)) (u : ℕ), u < p.s j c ∧ k = p.colStart j c + p.height j + u) := by
    have hpref : ∀ m ≤ p.r j, ∀ k < p.colStart j m,
        (∃ (c : Fin (p.r j)) (i : ℕ), i < p.height j ∧ k = p.colStart j c + i) ∨
        (∃ (c : Fin (p.r j)) (u : ℕ), u < p.s j c ∧ k = p.colStart j c + p.height j + u) := by
      intro m hm k hk
      induction m with
      | zero => simp [colStart, colStartNat] at hk
      | succ m ih_m =>
        have hm_lt : m < p.r j := hm
        have hstep : p.colStart j (m + 1) = p.colStart j m + p.height j + p.s j ⟨m, hm_lt⟩ := by
          simp [colStart, colStartNat, hm_lt]
        rcases lt_or_ge k (p.colStart j m) with h1 | h1
        · exact ih_m (Nat.le_of_succ_le hm) h1
        · rcases lt_or_ge k (p.colStart j m + p.height j) with h2 | h2
          · refine Or.inl ⟨⟨m, hm_lt⟩, k - p.colStart j m, by omega, ?_⟩
            dsimp only; omega
          · refine Or.inr ⟨⟨m, hm_lt⟩, k - p.colStart j m - p.height j, by omega, ?_⟩
            dsimp only; omega
    intro k hk
    exact hpref (p.r j) le_rfl k (p.colStart_top j ▸ hk)
  have hbounds : ∀ k < p.height (j + 1),
      0 ≤ p.floorStart (j + 1) k ∧
        p.floorStart (j + 1) k + p.floorLen (j + 1) ≤ p.totalLen (j + 1) := by
    intro k hk
    have hM_le : p.totalLen j ≤ p.totalLen (j + 1) := by
      rw [totalLen_succ]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL'.le)
    rcases hdecomp k hk with ⟨c, i, hi, rfl⟩ | ⟨c, u, hu, rfl⟩
    · rw [hcol_start c hi]
      obtain ⟨h0i, htopi⟩ := ih.bounds i hi
      have hc0 : (0 : ℝ) ≤ (c : ℝ) * p.floorLen (j + 1) :=
        mul_nonneg (Nat.cast_nonneg _) hL'.le
      have hcr : ((c : ℕ) + 1 : ℝ) * p.floorLen (j + 1) ≤ p.floorLen j := by
        have hcle : ((c : ℕ) + 1 : ℝ) ≤ p.r j := by exact_mod_cast c.2
        calc ((c : ℕ) + 1 : ℝ) * p.floorLen (j + 1)
            ≤ (p.r j : ℝ) * p.floorLen (j + 1) := mul_le_mul_of_nonneg_right hcle hL'.le
          _ = p.floorLen j := by
            rw [floorLen_succ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr_pos.ne')]
      refine ⟨add_nonneg h0i hc0, ?_⟩
      linarith
    · rw [hsp_start c hu]
      have hM0 : 0 ≤ p.totalLen j := by
        rw [ih.total_eq]; exact mul_nonneg (Nat.cast_nonneg _) ih.Lpos.le
      have hoff : p.spacerOffset j c + u + 1 ≤ ∑ c' : Fin (p.r j), p.s j c' := by
        have hmono_off : Monotone (p.spacerOffset j) := monotone_nat_of_le_succ fun m ↦ by
          simp [spacerOffset, spacerOffsetNat]
        have h1 : p.spacerOffset j c + u + 1 ≤ p.spacerOffset j (c + 1) := by
          simp [spacerOffset, spacerOffsetNat, c.2]; omega
        have h2 : p.spacerOffset j (c + 1) ≤ p.spacerOffset j (p.r j) := hmono_off c.2
        have h3 : p.spacerOffset j (p.r j) = ∑ c' : Fin (p.r j), p.s j c' :=
          spacerOffsetNat_eq_sum (p.r j) (p.s j)
        omega
      have hoff_r : ((p.spacerOffset j c + u + 1 : ℕ) : ℝ) * p.floorLen (j + 1) ≤
          ((∑ c' : Fin (p.r j), p.s j c' : ℕ) : ℝ) * p.floorLen (j + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hoff) hL'.le
      push_cast at hoff_r
      refine ⟨add_nonneg hM0 (mul_nonneg (Nat.cast_nonneg _) hL'.le), ?_⟩
      rw [totalLen_succ]
      push_cast
      linarith
  have hdisj : (Finset.range (p.height (j + 1)) : Set ℕ).PairwiseDisjoint (p.floorSet (j + 1)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have hsub_col : ∀ (c : Fin (p.r j)) {i : ℕ} (hi : i < p.height j),
        p.floorSet (j + 1) (p.colStart j c + i) ⊆ p.floorSet j i := by
      intro c i hi x hx
      rw [floorSet, hcol_start c hi, Set.mem_Ioc] at hx
      rw [floorSet, Set.mem_Ioc]
      have hcr : ((c : ℕ) + 1 : ℝ) * p.floorLen (j + 1) ≤ p.floorLen j := by
        have hcle : ((c : ℕ) + 1 : ℝ) ≤ p.r j := by exact_mod_cast c.2
        calc ((c : ℕ) + 1 : ℝ) * p.floorLen (j + 1)
            ≤ (p.r j : ℝ) * p.floorLen (j + 1) := mul_le_mul_of_nonneg_right hcle hL'.le
          _ = p.floorLen j := by
            rw [floorLen_succ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr_pos.ne')]
      have hc0 : (0 : ℝ) ≤ (c : ℝ) * p.floorLen (j + 1) := mul_nonneg (Nat.cast_nonneg _) hL'.le
      exact ⟨by linarith, by linarith⟩
    have hsub_sp : ∀ (c : Fin (p.r j)) {u : ℕ} (hu : u < p.s j c),
        p.floorSet (j + 1) (p.colStart j c + p.height j + u) ⊆
          Set.Ioc (p.totalLen j) (p.totalLen (j + 1)) := by
      intro c u hu x hx
      have hb := hbounds (p.colStart j c + p.height j + u)
        (by rw [← p.colStart_top]
            have := colStartNat_mono_of_pos ih.hpos (p.r j) (p.s j)
            have hlt1 : p.colStart j c + p.height j + u < p.colStart j (c + 1) := by
              simp [colStart, colStartNat, c.2]; omega
            exact lt_of_lt_of_le hlt1 (this.monotone c.2))
      rw [floorSet, Set.mem_Ioc] at hx
      rw [hsp_start c hu] at hx hb
      have hnonneg : (0 : ℝ) ≤ ((p.spacerOffset j c + u : ℕ) : ℝ) * p.floorLen (j + 1) :=
        mul_nonneg (Nat.cast_nonneg _) hL'.le
      exact ⟨by linarith, hx.2.trans hb.2⟩
    rcases hdecomp k₁ hk₁ with ⟨c₁, i₁, hi₁, rfl⟩ | ⟨c₁, u₁, hu₁, rfl⟩ <;>
      rcases hdecomp k₂ hk₂ with ⟨c₂, i₂, hi₂, rfl⟩ | ⟨c₂, u₂, hu₂, rfl⟩
    · by_cases hi : i₁ = i₂
      · subst hi
        have hc_ne : (c₁ : ℕ) ≠ (c₂ : ℕ) := fun h ↦ hne (by rw [h])
        have hgrid := pairwiseDisjoint_Ioc_grid (p.floorStart j i₁) (p.floorLen (j + 1)) hL'
          (p.r j) (Finset.mem_coe.mpr (Finset.mem_range.mpr c₁.2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr c₂.2)) hc_ne
        have h1 : p.floorSet (j + 1) (p.colStart j c₁ + i₁) =
            Set.Ioc (p.floorStart j i₁ + ((c₁ : ℕ) : ℝ) * p.floorLen (j + 1))
              (p.floorStart j i₁ + (((c₁ : ℕ) + 1 : ℕ) : ℝ) * p.floorLen (j + 1)) := by
          simp only [floorSet, hcol_start c₁ hi₁]; push_cast
          simp only [add_mul, one_mul, add_assoc]
        have h2 : p.floorSet (j + 1) (p.colStart j c₂ + i₁) =
            Set.Ioc (p.floorStart j i₁ + ((c₂ : ℕ) : ℝ) * p.floorLen (j + 1))
              (p.floorStart j i₁ + (((c₂ : ℕ) + 1 : ℕ) : ℝ) * p.floorLen (j + 1)) := by
          simp only [floorSet, hcol_start c₂ hi₁]; push_cast
          simp only [add_mul, one_mul, add_assoc]
        change Disjoint _ _
        rw [h1, h2]
        exact hgrid
      · exact (ih.disj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂)) hi).mono
          (hsub_col c₁ hi₁) (hsub_col c₂ hi₂)
    · have h1 : p.floorSet (j + 1) (p.colStart j c₁ + i₁) ⊆ Set.Ioc 0 (p.totalLen j) :=
        (hsub_col c₁ hi₁).trans (ih.union ▸ Set.subset_biUnion_of_mem (Finset.mem_range.mpr hi₁))
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [(h1 hx₁).2, (hsub_sp c₂ hu₂ hx₂).1]
    · have h2 : p.floorSet (j + 1) (p.colStart j c₂ + i₂) ⊆ Set.Ioc 0 (p.totalLen j) :=
        (hsub_col c₂ hi₂).trans (ih.union ▸ Set.subset_biUnion_of_mem (Finset.mem_range.mpr hi₂))
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [(hsub_sp c₁ hu₁ hx₁).1, (h2 hx₂).2]
    · have hoff_ne : p.spacerOffset j c₁ + u₁ ≠ p.spacerOffset j c₂ + u₂ := by
        clear hk₁ hk₂
        intro heq
        wlog hlt : (c₁ : ℕ) < (c₂ : ℕ) generalizing c₁ u₁ hu₁ c₂ u₂ hu₂
        · rcases eq_or_lt_of_le (not_lt.mp hlt) with hc_eq | hgt
          · have hc_fin : c₁ = c₂ := Fin.ext hc_eq.symm
            subst hc_fin
            have hu_eq : u₁ = u₂ := by omega
            subst hu_eq
            exact hne rfl
          · exact this c₂ u₂ hu₂ c₁ u₁ hu₁ hne.symm heq.symm hgt
        have hmono_off : Monotone (p.spacerOffset j) := monotone_nat_of_le_succ fun m ↦ by
          simp [spacerOffset, spacerOffsetNat]
        have h1 : p.spacerOffset j c₁ + u₁ < p.spacerOffset j (c₁ + 1) := by
          simp [spacerOffset, spacerOffsetNat, c₁.2]; omega
        have h2 : p.spacerOffset j (c₁ + 1) ≤ p.spacerOffset j c₂ := hmono_off hlt
        omega
      have hS := spacerOffsetNat_eq_sum (p.r j) (p.s j)
      have hltS₁ : p.spacerOffset j c₁ + u₁ < ∑ c, p.s j c := by
        have hmono_off : Monotone (p.spacerOffset j) := monotone_nat_of_le_succ fun m ↦ by
          simp [spacerOffset, spacerOffsetNat]
        have h1 : p.spacerOffset j c₁ + u₁ < p.spacerOffset j (c₁ + 1) := by
          simp [spacerOffset, spacerOffsetNat, c₁.2]; omega
        exact lt_of_lt_of_le h1 ((hmono_off c₁.2).trans_eq hS)
      have hltS₂ : p.spacerOffset j c₂ + u₂ < ∑ c, p.s j c := by
        have hmono_off : Monotone (p.spacerOffset j) := monotone_nat_of_le_succ fun m ↦ by
          simp [spacerOffset, spacerOffsetNat]
        have h1 : p.spacerOffset j c₂ + u₂ < p.spacerOffset j (c₂ + 1) := by
          simp [spacerOffset, spacerOffsetNat, c₂.2]; omega
        exact lt_of_lt_of_le h1 ((hmono_off c₂.2).trans_eq hS)
      have hgrid := pairwiseDisjoint_Ioc_grid (p.totalLen j) (p.floorLen (j + 1)) hL'
        (∑ c, p.s j c) (Finset.mem_coe.mpr (Finset.mem_range.mpr hltS₁))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hltS₂)) hoff_ne
      have h1 : p.floorSet (j + 1) (p.colStart j c₁ + p.height j + u₁) =
          Set.Ioc (p.totalLen j + ((p.spacerOffset j c₁ + u₁ : ℕ) : ℝ) * p.floorLen (j + 1))
            (p.totalLen j + (((p.spacerOffset j c₁ + u₁ + 1 : ℕ) : ℝ) * p.floorLen (j + 1))) := by
        simp only [floorSet, hsp_start c₁ hu₁]; push_cast; simp only [add_mul, one_mul, add_assoc]
      have h2 : p.floorSet (j + 1) (p.colStart j c₂ + p.height j + u₂) =
          Set.Ioc (p.totalLen j + ((p.spacerOffset j c₂ + u₂ : ℕ) : ℝ) * p.floorLen (j + 1))
            (p.totalLen j + (((p.spacerOffset j c₂ + u₂ + 1 : ℕ) : ℝ) * p.floorLen (j + 1))) := by
        simp only [floorSet, hsp_start c₂ hu₂]; push_cast; simp only [add_mul, one_mul, add_assoc]
      change Disjoint _ _
      rw [h1, h2]
      exact hgrid
  have hunion : (⋃ k ∈ Finset.range (p.height (j + 1)), p.floorSet (j + 1) k) =
      Set.Ioc 0 (p.totalLen (j + 1)) := by
    have hprefix : ∀ m ≤ p.r j,
        (⋃ k ∈ Finset.range (p.colStart j m), p.floorSet (j + 1) k) =
          (⋃ i ∈ Finset.range (p.height j),
            Set.Ioc (p.floorStart j i) (p.floorStart j i + (m : ℝ) * p.floorLen (j + 1))) ∪
          Set.Ioc (p.totalLen j)
            (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1)) := by
      intro m hm
      induction m with
      | zero => simp [colStart, colStartNat, spacerOffset, spacerOffsetNat]
      | succ m ih_m =>
        have hm_lt : m < p.r j := hm
        have hcol_succ :
            p.colStart j (m + 1) = (p.colStart j m + p.height j) + p.s j ⟨m, hm_lt⟩ := by
          simp [colStart, colStartNat, hm_lt]
        have hoff_succ : p.spacerOffset j (m + 1) = p.spacerOffset j m + p.s j ⟨m, hm_lt⟩ := by
          simp [spacerOffset, spacerOffsetNat, hm_lt]
        have hsplit1 : (⋃ k ∈ Finset.range (p.colStart j m + p.height j), p.floorSet (j + 1) k) =
            (⋃ k ∈ Finset.range (p.colStart j m), p.floorSet (j + 1) k) ∪
              (⋃ i ∈ Finset.range (p.height j),
                Set.Ioc (p.floorStart j i + (m : ℝ) * p.floorLen (j + 1))
                  (p.floorStart j i + ((m + 1 : ℕ) : ℝ) * p.floorLen (j + 1))) := by
          have hfin : Finset.range (p.colStart j m + p.height j) =
              Finset.range (p.colStart j m) ∪
                (Finset.range (p.height j)).map ⟨(p.colStart j m + ·), add_right_injective _⟩ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            refine ⟨fun hk ↦ ?_, ?_⟩
            · by_cases hlt : k < p.colStart j m
              · exact Or.inl hlt
              · exact Or.inr ⟨k - p.colStart j m, by omega, by omega⟩
            · rintro (hlt | ⟨x, hx, rfl⟩) <;> omega
          rw [hfin]
          simp only [Finset.mem_union, Set.iUnion_or, Set.iUnion_union_distrib, Finset.mem_map,
            Function.Embedding.coeFn_mk, Set.iUnion_exists, Set.biUnion_and',
            Set.iUnion_iUnion_eq_right]
          congr 1
          refine Set.iUnion₂_congr fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          simp only [floorSet, hcol_start ⟨m, hm_lt⟩ hi]
          push_cast
          simp only [add_mul, one_mul, add_assoc]
        have hsplit2 : (⋃ k ∈ Finset.range (p.colStart j (m + 1)), p.floorSet (j + 1) k) =
            (⋃ k ∈ Finset.range (p.colStart j m + p.height j), p.floorSet (j + 1) k) ∪
              Set.Ioc (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1))
                (p.totalLen j + (p.spacerOffset j (m + 1) : ℝ) * p.floorLen (j + 1)) := by
          have hfin : Finset.range (p.colStart j (m + 1)) =
              Finset.range (p.colStart j m + p.height j) ∪
                (Finset.range (p.s j ⟨m, hm_lt⟩)).map
                  ⟨(p.colStart j m + p.height j + ·), add_right_injective _⟩ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map,
              Function.Embedding.coeFn_mk, hcol_succ]
            refine ⟨fun hk ↦ ?_, ?_⟩
            · by_cases hlt : k < p.colStart j m + p.height j
              · exact Or.inl hlt
              · exact Or.inr ⟨k - (p.colStart j m + p.height j), by omega, by omega⟩
            · rintro (hlt | ⟨x, hx, rfl⟩) <;> omega
          rw [hfin]
          simp only [Finset.mem_union, Set.iUnion_or, Set.iUnion_union_distrib, Finset.mem_map,
            Function.Embedding.coeFn_mk, Set.iUnion_exists, Set.biUnion_and',
            Set.iUnion_iUnion_eq_right]
          congr 1
          have hgrid := biUnion_Ioc_grid
            (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1))
            (p.floorLen (j + 1)) hL' (p.s j ⟨m, hm_lt⟩)
          have hcongr : (⋃ u ∈ Finset.range (p.s j ⟨m, hm_lt⟩),
              p.floorSet (j + 1) (p.colStart j m + p.height j + u)) =
              (⋃ u ∈ Finset.range (p.s j ⟨m, hm_lt⟩),
                Set.Ioc (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1) +
                  (u : ℝ) * p.floorLen (j + 1))
                (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1) +
                  ((u + 1 : ℕ) : ℝ) * p.floorLen (j + 1))) := by
            refine Set.iUnion₂_congr fun u hu ↦ ?_
            rw [Finset.mem_range] at hu
            simp only [floorSet, hsp_start ⟨m, hm_lt⟩ hu]
            push_cast
            ring_nf
          rw [hcongr, hgrid, hoff_succ]
          push_cast
          ring_nf
        rw [hsplit2, hsplit1, ih_m (Nat.le_of_succ_le hm)]
        have htower_merge :
            ((⋃ i ∈ Finset.range (p.height j),
              Set.Ioc (p.floorStart j i) (p.floorStart j i + (m : ℝ) * p.floorLen (j + 1))) ∪
            (⋃ i ∈ Finset.range (p.height j),
              Set.Ioc (p.floorStart j i + (m : ℝ) * p.floorLen (j + 1))
                (p.floorStart j i + ((m + 1 : ℕ) : ℝ) * p.floorLen (j + 1)))) =
            (⋃ i ∈ Finset.range (p.height j),
              Set.Ioc (p.floorStart j i)
                (p.floorStart j i + ((m + 1 : ℕ) : ℝ) * p.floorLen (j + 1))) := by
          rw [← Set.iUnion_union_distrib]
          refine Set.iUnion_congr fun i ↦ ?_
          by_cases hi : i ∈ Finset.range (p.height j)
          · simp only [hi, Set.iUnion_true]
            have h1 : p.floorStart j i ≤ p.floorStart j i + (m : ℝ) * p.floorLen (j + 1) :=
              le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL'.le)
            have h2 : p.floorStart j i + (m : ℝ) * p.floorLen (j + 1) ≤
                p.floorStart j i + ((m + 1 : ℕ) : ℝ) * p.floorLen (j + 1) := by
              push_cast; nlinarith
            exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
          · simp [hi]
        have hsp_merge :
            (Set.Ioc (p.totalLen j) (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1)) ∪
              Set.Ioc (p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1))
                (p.totalLen j + (p.spacerOffset j (m + 1) : ℝ) * p.floorLen (j + 1))) =
            Set.Ioc (p.totalLen j)
              (p.totalLen j + (p.spacerOffset j (m + 1) : ℝ) * p.floorLen (j + 1)) := by
          have h1 : p.totalLen j ≤ p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1) :=
            le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL'.le)
          have h2 : p.totalLen j + (p.spacerOffset j m : ℝ) * p.floorLen (j + 1) ≤
              p.totalLen j + (p.spacerOffset j (m + 1) : ℝ) * p.floorLen (j + 1) := by
            rw [hoff_succ]; push_cast; nlinarith [hL'.le]
          exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
        rw [← htower_merge, ← hsp_merge]
        ext x
        simp only [Set.mem_union]
        tauto
    have hfull := hprefix (p.r j) le_rfl
    rw [p.colStart_top] at hfull
    have hLr : (p.r j : ℝ) * p.floorLen (j + 1) = p.floorLen j := by
      rw [floorLen_succ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr_pos.ne')]
    have hoff_top : p.spacerOffset j (p.r j) = ∑ c : Fin (p.r j), p.s j c :=
      spacerOffsetNat_eq_sum (p.r j) (p.s j)
    rw [hLr, hoff_top] at hfull
    have hunion_j : (⋃ i ∈ Finset.range (p.height j), p.floorSet j i) = Set.Ioc 0 (p.totalLen j) :=
      ih.union
    unfold floorSet at hunion_j
    change _ = Set.Ioc 0 (p.totalLen (j + 1))
    rw [hfull, hunion_j, ← totalLen_succ]
    have hM0 : 0 ≤ p.totalLen j := by
      rw [ih.total_eq]; exact mul_nonneg (Nat.cast_nonneg _) ih.Lpos.le
    have hMM' : p.totalLen j ≤ p.totalLen (j + 1) := by
      rw [totalLen_succ]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL'.le)
    exact Set.Ioc_union_Ioc_eq_Ioc hM0 hMM'
  exact ⟨hh', hL', hstart0, htot, hbounds, hdisj, hunion⟩

private lemma stageInv_all (j : ℕ) : StageInv p j := by
  induction j with
  | zero => exact stageInv_zero p
  | succ j ih => exact stageInv_succ p j ih

theorem height_pos (j : ℕ) : 0 < p.height j := (p.stageInv_all j).hpos
theorem floorLen_pos (j : ℕ) : 0 < p.floorLen j := (p.stageInv_all j).Lpos
theorem floorStart_zero_idx (j : ℕ) : p.floorStart j 0 = 0 := (p.stageInv_all j).start0
theorem totalLen_eq (j : ℕ) : p.totalLen j = (p.height j : ℝ) * p.floorLen j :=
  (p.stageInv_all j).total_eq
theorem floorStart_nonneg (j : ℕ) {i : ℕ} (hi : i < p.height j) : 0 ≤ p.floorStart j i :=
  ((p.stageInv_all j).bounds i hi).1
theorem floorStart_add_floorLen_le (j : ℕ) {i : ℕ} (hi : i < p.height j) :
    p.floorStart j i + p.floorLen j ≤ p.totalLen j :=
  ((p.stageInv_all j).bounds i hi).2
theorem pairwiseDisjoint_floorSet (j : ℕ) :
    (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint (p.floorSet j) :=
  (p.stageInv_all j).disj
theorem biUnion_floorSet (j : ℕ) :
    (⋃ i ∈ Finset.range (p.height j), p.floorSet j i) = Set.Ioc 0 (p.totalLen j) :=
  (p.stageInv_all j).union

theorem totalLen_nonneg (j : ℕ) : 0 ≤ p.totalLen j := by
  rw [p.totalLen_eq]; exact mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos j).le

theorem floorSet_subset_tower (j : ℕ) {i : ℕ} (hi : i < p.height j) :
    p.floorSet j i ⊆ Set.Ioc 0 (p.totalLen j) :=
  p.biUnion_floorSet j ▸ Set.subset_biUnion_of_mem (Finset.mem_range.mpr hi)

theorem floorSet_zero_eq (j : ℕ) : p.floorSet j 0 = Set.Ioc 0 (p.floorLen j) := by
  simp [floorSet, p.floorStart_zero_idx j]

theorem floorLen_le_two_pow (j : ℕ) : p.floorLen j ≤ (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [floorLen_succ, pow_succ]
    have hr2 : (2 : ℝ) ≤ (p.r j : ℝ) := by exact_mod_cast p.hr j
    have hdiv : p.floorLen j / (p.r j : ℝ) ≤ p.floorLen j / 2 :=
      div_le_div_of_nonneg_left (p.floorLen_pos j).le (by norm_num) hr2
    linarith

theorem tendsto_floorLen : Tendsto p.floorLen atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun j ↦ (p.floorLen_pos j).le) p.floorLen_le_two_pow

theorem floorStart_col (j : ℕ) (c : Fin (p.r j)) {i : ℕ} (hi : i < p.height j) :
    p.floorStart (j + 1) (p.colStart j c + i) =
      p.floorStart j i + (c : ℝ) * p.floorLen (j + 1) :=
  nextFloorStart_col (p.height_pos j) (p.s j) (p.floorLen j) (p.totalLen j)
    (p.floorStart j) c hi

theorem floorStart_spacer (j : ℕ) (c : Fin (p.r j)) {u : ℕ} (hu : u < p.s j c) :
    p.floorStart (j + 1) (p.colStart j c + p.height j + u) =
      p.totalLen j + ((p.spacerOffset j c + u : ℕ) : ℝ) * p.floorLen (j + 1) :=
  nextFloorStart_spacer (p.height_pos j) (p.s j) (p.floorLen j) (p.totalLen j)
    (p.floorStart j) c hu

theorem floorSet_eq_biUnion_cols (j : ℕ) {i : ℕ} (hi : i < p.height j) :
    p.floorSet j i = ⋃ c ∈ Finset.range (p.r j), p.floorSet (j + 1) (p.colStart j c + i) := by
  have hr_pos : 0 < p.r j := lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
  have hgrid := biUnion_Ioc_grid (p.floorStart j i) (p.floorLen (j + 1))
    (p.floorLen_pos (j + 1)) (p.r j)
  have hLr : (p.r j : ℝ) * p.floorLen (j + 1) = p.floorLen j := by
    rw [floorLen_succ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr_pos.ne')]
  rw [hLr] at hgrid
  rw [floorSet, ← hgrid]
  refine Set.iUnion₂_congr fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  simp only [floorSet, p.floorStart_col j ⟨c, hc⟩ hi]
  push_cast
  simp only [add_mul, one_mul, add_assoc]

theorem floorSetIoi_eq_biUnion_cols (j : ℕ) {i : ℕ} (hi : i < p.height j) :
    p.floorSetIoi j i =
      ⋃ c ∈ Finset.range (p.r j), p.floorSetIoi (j + 1) (p.colStart j c + i) := by
  simp only [floorSetIoi, p.floorSet_eq_biUnion_cols j hi, Set.preimage_iUnion]

theorem measurableSet_floorSetIoi (j i : ℕ) : MeasurableSet (p.floorSetIoi j i) :=
  measurableSet_Ioc.preimage measurable_subtype_coe

theorem volume_floorSetIoi (j i : ℕ) :
    phaseVol (p.floorSetIoi j i) = ENNReal.ofReal (p.floorLen j) := by
  rcases lt_or_ge i (p.height j) with hi | hi
  · have hpos := p.floorLen_pos j
    simpa [floorSetIoi, floorSet] using
      phaseVol_preimage_Ioc (p.floorStart_nonneg j hi) (le_add_of_nonneg_right hpos.le)
  · have h0 : p.floorStart j i = 0 := by
      cases j with
      | zero => rfl
      | succ j' =>
        change nextFloorStart (p.height j') (p.floorLen j') (p.totalLen j')
          (p.r j') (p.s j') (p.floorStart j') i = 0
        have htop : p.colStart j' (p.r j') = p.height (j' + 1) := p.colStart_top j'
        rw [nextFloorStart]
        split_ifs with hk
        · change i < p.colStart j' (p.r j') at hk
          omega
        · rfl
    simpa [floorSetIoi, floorSet, h0] using phaseVol_preimage_Ioc le_rfl (p.floorLen_pos j).le

theorem pairwiseDisjoint_floorSetIoi (j : ℕ) :
    (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) :=
  fun _ h₁ _ h₂ hne ↦ (p.pairwiseDisjoint_floorSet j h₁ h₂ hne).preimage Subtype.val

theorem biUnion_floorSetIoi (j : ℕ) :
    (⋃ i ∈ Finset.range (p.height j), p.floorSetIoi j i) = p.towerSet j := by
  simp only [floorSetIoi, towerSet, ← Set.preimage_iUnion, p.biUnion_floorSet]

theorem measurableSet_towerSet (j : ℕ) : MeasurableSet (p.towerSet j) :=
  measurableSet_Ioc.preimage measurable_subtype_coe

theorem iUnion_towerSet_eq_univ : (⋃ j : ℕ, p.towerSet j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, towerSet, Set.mem_preimage, Set.mem_Ioc, Set.mem_univ, iff_true]
  obtain ⟨j, hj⟩ := (p.htend.eventually (eventually_ge_atTop (x : ℝ))).exists
  exact ⟨j, x.2, hj⟩

theorem colStart_add_lt_top (j : ℕ) (c : Fin (p.r j)) {i : ℕ} (hi : i < p.height j) :
    p.colStart j c + i + 1 < p.height (j + 1) := by
  have hr_pos : 0 < p.r j := lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
  have hmono : Monotone (p.colStart j) :=
    (colStartNat_mono_of_pos (p.height_pos j) (p.r j) (p.s j)).monotone
  have hle_last : (c : ℕ) ≤ p.r j - 1 := Nat.le_pred_of_lt c.2
  have h1 : p.colStart j c + i + 1 ≤ p.colStart j (p.r j - 1) + p.height j := by
    have := hmono hle_last
    omega
  have htop := p.hs_top j
  have h2 : p.colStart j (p.r j - 1) + p.height j < p.colStart j (p.r j) := by
    have hr1 : p.r j - 1 + 1 = p.r j := Nat.sub_add_cancel hr_pos
    have hlt1 : p.r j - 1 < p.r j := Nat.sub_lt hr_pos Nat.zero_lt_one
    have hcol :
        p.colStart j (p.r j) = p.colStart j (p.r j - 1) + p.height j + p.s j ⟨p.r j - 1, hlt1⟩ :=
      by
      conv_lhs => rw [← hr1]
      simp [colStart, colStartNat, hlt1]
    omega
  rw [← p.colStart_top]
  omega

theorem floorSetIoi_subset_tower (j : ℕ) {i : ℕ} (hi : i < p.height j) :
    p.floorSetIoi j i ⊆ p.towerSet j :=
  fun _ hx ↦ p.floorSet_subset_tower j hi hx

theorem floorSetIoi_zero_eq (j : ℕ) :
    p.floorSetIoi j 0 = (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (p.floorLen j) := by
  ext x
  simp [floorSetIoi, p.floorSet_zero_eq j]

theorem floorSetIoi_sub_floorSetIoi {j' : ℕ} (j : ℕ) (hle : j ≤ j') :
    ∀ {i : ℕ}, i < p.height j → ∃ S : Finset ℕ,
      (∀ k ∈ S, k < p.height j') ∧
      p.floorSetIoi j i = ⋃ k ∈ S, p.floorSetIoi j' k := by
  induction j', hle using Nat.le_induction with
  | base =>
    intro i hi
    exact ⟨{i}, fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact hi, by simp⟩
  | succ m hm ih =>
    intro i hi
    obtain ⟨S, hS_lt, hS_eq⟩ := ih hi
    classical
    refine ⟨S.biUnion fun k ↦ (Finset.range (p.r m)).image fun c ↦ p.colStart m c + k,
      fun u hu ↦ ?_, ?_⟩
    · rw [Finset.mem_biUnion] at hu
      obtain ⟨k, hkS, hu_img⟩ := hu
      rw [Finset.mem_image] at hu_img
      obtain ⟨c, hc, rfl⟩ := hu_img
      rw [Finset.mem_range] at hc
      have hlt := p.colStart_add_lt_top m ⟨c, hc⟩ (hS_lt k hkS)
      exact Nat.lt_of_succ_lt hlt
    · rw [hS_eq]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
        exists_prop]
      constructor
      · rintro ⟨k, hkS, hxk⟩
        have hcol := p.floorSetIoi_eq_biUnion_cols m (hS_lt k hkS)
        rw [hcol, Set.mem_iUnion₂] at hxk
        obtain ⟨c, hc, hxc⟩ := hxk
        rw [Finset.mem_range] at hc
        exact ⟨p.colStart m c + k, ⟨k, hkS, c, hc, rfl⟩, hxc⟩
      · rintro ⟨u, ⟨k, hkS, c, hc, rfl⟩, hxc⟩
        have hcol := p.floorSetIoi_eq_biUnion_cols m (hS_lt k hkS)
        exact ⟨k, hkS, hcol ▸ Set.mem_iUnion₂.mpr ⟨c, Finset.mem_range.mpr hc, hxc⟩⟩


end RankOneParams

end Papers.arxiv_2410_11787

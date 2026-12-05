module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Schmidt, Anita Schöbel, "Planning and
   Optimizing Transit Lines", arXiv:2405.10074, https://arxiv.org/abs/2405.10074v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.ScalarPartialMin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2405_10074.AggregationAndCapacity
public import Papers.arxiv_2405_10074.CostAndFrequencies
public import Papers.arxiv_2405_10074.Defs
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensions and Parametric Line Planning (`arXiv:2405.10074`, Sections 5.1, 5.2, 5.4)

This module formalizes Sections 5.1, 5.2, and 5.4 of Schmidt and Schöbel, *Planning and Optimizing
Transit Lines* (`arXiv:2405.10074`), together with an end-to-end joint instantiation on the
4-station corridor network:

- **Skip-stop problem (Section 5.1)**:
  - Stop skipping / edge merging (`originalWalk`, `skippedWalk`), arc-count reduction
    `skippedWalk_length_add_one`, and strict travel-time reduction `skippedWalk_lineLength_lt`
    when the shortcut link saves driving/stopping time.
  - Red/green alternating station cover `IsSkipStopCover`, station partition into shared transfer
    hubs `bothStations` and exclusive sets `redOnlyStations`, `greenOnlyStations`
    (`skipStop_station_trichotomy`), and the OD direct-vs.-1-transfer dichotomy
    (`skipStop_direct_or_transfer`).
- **Seasonal and multi-period demand (Section 5.2)**:
  - Season-weighted expected objective `seasonalExpectedEval` and the Amiripour et al. seasonal
    robustness theorem `seasonalExpectedEval_le_of_minimizer`.
  - Euclidean frequency-vector dissimilarity `freqVectorDiff` on `PiLp 2`, its metric properties
    (`freqVectorDiff_nonneg`, `freqVectorDiff_symm`, `freqVectorDiff_triangle`,
    `freqVectorDiff_eq_zero_iff`), multi-period consistency `IsMultiPeriodConsistent`, and
    collapse to a single line concept when `threshold ≤ 0` (`multiPeriod_eq_of_threshold_nonpos`).
- **Parametric transit line planning — Mohring's square-root formula (Section 5.4)**:
  - Steady-state operator plus waiting cost `mohringCost`, lower bound `mohringCost_ge_sqrt`,
    `√Q`-proportional optimal frequency and exact attainment `mohringCost_eq_sqrt_at_opt`, and
    uniqueness of the minimizer `mohringCost_unique_minimizer`.
- **End-to-end intended-domain verification**: `corridor_end_to_end_joint_witness` simultaneously
  instantiating `IsFrequencyFeasible`, `IsCostOptimal`, `IsLineCapacityFeasible` (via CGN walks),
  `IsLinkCapacityFeasible`, `IsSkipStopCover`, `IsMultiPeriodConsistent`, and Mohring optimality
  on `corridorPTN` and `corridorLinePool`.

## Main declarations

- `Papers.arxiv_2405_10074.originalWalk`, `Papers.arxiv_2405_10074.skippedWalk`,
  `Papers.arxiv_2405_10074.skippedWalk_length_add_one`,
  `Papers.arxiv_2405_10074.skippedWalk_lineLength_lt`,
  `Papers.arxiv_2405_10074.IsSkipStopCover`, `Papers.arxiv_2405_10074.bothStations`,
  `Papers.arxiv_2405_10074.redOnlyStations`, `Papers.arxiv_2405_10074.greenOnlyStations`,
  `Papers.arxiv_2405_10074.skipStop_station_trichotomy`,
  `Papers.arxiv_2405_10074.skipStop_direct_or_transfer`
- `Papers.arxiv_2405_10074.seasonalExpectedEval`,
  `Papers.arxiv_2405_10074.seasonalExpectedEval_le_of_minimizer`,
  `Papers.arxiv_2405_10074.freqVectorDiff`,
  `Papers.arxiv_2405_10074.freqVectorDiff_nonneg`,
  `Papers.arxiv_2405_10074.freqVectorDiff_symm`,
  `Papers.arxiv_2405_10074.freqVectorDiff_triangle`,
  `Papers.arxiv_2405_10074.freqVectorDiff_eq_zero_iff`,
  `Papers.arxiv_2405_10074.IsMultiPeriodConsistent`,
  `Papers.arxiv_2405_10074.multiPeriod_eq_of_threshold_nonpos`
- `Papers.arxiv_2405_10074.mohringCost`,
  `Papers.arxiv_2405_10074.mohringCost_ge_sqrt`,
  `Papers.arxiv_2405_10074.mohringCost_eq_sqrt_at_opt`,
  `Papers.arxiv_2405_10074.mohringCost_unique_minimizer`
- `Papers.arxiv_2405_10074.corridor_end_to_end_joint_witness`

## Source correspondence

- `transit.tex`:
  - Section 5.1
  - Section 5.2 (seasonal and multi-period demand)
  - Section 5.4 (`\label{section-parametric}`, Mohring's square-root formula)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10074

open Finset

universe u v w

/-! ### Section 5.1: The skip-stop problem -/

section SkipStop

/-- Directed walk traversing prefix `p₁`, consecutive links `e₁ : Arc u v` and `e₂ : Arc v w`
through intermediate stop `v`, and suffix `p₂`. -/
def originalWalk {V : Type u} {Arc : V → V → Type v} {s u v w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁ : Arc u v) (e₂ : Arc v w)
    (p₂ : TauCeti.ArrowWalk Arc w t) : TauCeti.ArrowWalk Arc s t :=
  ((p₁.cons e₁).cons e₂).comp p₂

theorem originalWalk_def {V : Type u} {Arc : V → V → Type v} {s u v w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁ : Arc u v) (e₂ : Arc v w)
    (p₂ : TauCeti.ArrowWalk Arc w t) :
    originalWalk p₁ e₁ e₂ p₂ = ((p₁.cons e₁).cons e₂).comp p₂ :=
  rfl

/-- Directed walk obtained by skipping intermediate stop `v`, replacing consecutive links
`e₁ : Arc u v` and `e₂ : Arc v w` with shortcut link `e₁₂ : Arc u w`. -/
def skippedWalk {V : Type u} {Arc : V → V → Type v} {s u w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁₂ : Arc u w)
    (p₂ : TauCeti.ArrowWalk Arc w t) : TauCeti.ArrowWalk Arc s t :=
  (p₁.cons e₁₂).comp p₂

theorem skippedWalk_def {V : Type u} {Arc : V → V → Type v} {s u w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁₂ : Arc u w)
    (p₂ : TauCeti.ArrowWalk Arc w t) :
    skippedWalk p₁ e₁₂ p₂ = (p₁.cons e₁₂).comp p₂ :=
  rfl

/-- Merging two consecutive links `(u, v)` and `(v, w)` into a shortcut link `(u, w)` decreases
the number of traversed links by `1`. -/
theorem skippedWalk_length_add_one {V : Type u} {Arc : V → V → Type v} {s u v w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁ : Arc u v) (e₂ : Arc v w) (e₁₂ : Arc u w)
    (p₂ : TauCeti.ArrowWalk Arc w t) :
    (skippedWalk p₁ e₁₂ p₂).length + 1 = (originalWalk p₁ e₁ e₂ p₂).length := by
  rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows]
  simp [skippedWalk_def, originalWalk_def]
  ring

/-- Travel-time balance for stop skipping: the length of the skipped line plus
`ptn.linkWeight e₁ + ptn.linkWeight e₂` equals the length of the original line plus
`ptn.linkWeight e₁₂`. -/
theorem skippedWalk_lineLength_add_eq {V : Type u} {Arc : V → V → Type v}
    (ptn : PublicTransportNetwork V Arc) {s u v w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁ : Arc u v) (e₂ : Arc v w) (e₁₂ : Arc u w)
    (p₂ : TauCeti.ArrowWalk Arc w t) :
    (⟨s, t, skippedWalk p₁ e₁₂ p₂⟩ : TransitLine Arc).length ptn +
        (ptn.linkWeight e₁ + ptn.linkWeight e₂) =
      (⟨s, t, originalWalk p₁ e₁ e₂ p₂⟩ : TransitLine Arc).length ptn +
        ptn.linkWeight e₁₂ := by
  simp only [TransitLine.length_def, skippedWalk_def, originalWalk_def,
    TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  ring

/-- **Skip-Stop Travel-Time Reduction**: when the shortcut link `e₁₂ : Arc u w` has strictly
smaller weight than `e₁ : Arc u v` plus `e₂ : Arc v w`, skipping stop `v` strictly decreases
the transit line's travel time. -/
theorem skippedWalk_lineLength_lt {V : Type u} {Arc : V → V → Type v}
    (ptn : PublicTransportNetwork V Arc) {s u v w t : V}
    (p₁ : TauCeti.ArrowWalk Arc s u) (e₁ : Arc u v) (e₂ : Arc v w) (e₁₂ : Arc u w)
    (p₂ : TauCeti.ArrowWalk Arc w t)
    (hsave : ptn.linkWeight e₁₂ < ptn.linkWeight e₁ + ptn.linkWeight e₂) :
    (⟨s, t, skippedWalk p₁ e₁₂ p₂⟩ : TransitLine Arc).length ptn <
      (⟨s, t, originalWalk p₁ e₁ e₂ p₂⟩ : TransitLine Arc).length ptn := by
  linarith [skippedWalk_lineLength_add_eq ptn p₁ e₁ e₂ e₁₂ p₂]

/-- Variant of `skippedWalk_lineLength_lt` for a given transit line `l` whose walk decomposes as
`originalWalk p₁ e₁ e₂ p₂`. -/
theorem skippedWalk_transitLine_length_lt {V : Type u} {Arc : V → V → Type v}
    (ptn : PublicTransportNetwork V Arc) (l : TransitLine Arc) {u v w : V}
    (p₁ : TauCeti.ArrowWalk Arc l.origin u) (e₁ : Arc u v) (e₂ : Arc v w) (e₁₂ : Arc u w)
    (p₂ : TauCeti.ArrowWalk Arc w l.destination)
    (hl : l.walk = originalWalk p₁ e₁ e₂ p₂)
    (hsave : ptn.linkWeight e₁₂ < ptn.linkWeight e₁ + ptn.linkWeight e₂) :
    (⟨l.origin, l.destination, skippedWalk p₁ e₁₂ p₂⟩ : TransitLine Arc).length ptn <
      l.length ptn := by
  rcases l with ⟨s, t, walk⟩
  dsimp only at p₁ p₂ hl ⊢
  subst hl
  exact skippedWalk_lineLength_lt ptn p₁ e₁ e₂ e₁₂ p₂ hsave

/-- Skip-stop station cover condition `V^{red} ∪ V^{green} = V`: every station is served by at
least one of the two alternating lines. -/
def IsSkipStopCover {V : Type u} [Fintype V] [DecidableEq V]
    (red green : Finset V) : Prop :=
  red ∪ green = Finset.univ

theorem isSkipStopCover_def {V : Type u} [Fintype V] [DecidableEq V]
    (red green : Finset V) :
    IsSkipStopCover red green ↔ red ∪ green = Finset.univ :=
  Iff.rfl

/-- Stations served by both the red and green lines (`A/B` transfer hubs). -/
def bothStations {V : Type u} [DecidableEq V] (red green : Finset V) : Finset V :=
  red ∩ green

/-- Stations served exclusively by the red line. -/
def redOnlyStations {V : Type u} [DecidableEq V] (red green : Finset V) : Finset V :=
  red \ green

/-- Stations served exclusively by the green line. -/
def greenOnlyStations {V : Type u} [DecidableEq V] (red green : Finset V) : Finset V :=
  green \ red

@[simp]
theorem mem_bothStations_iff {V : Type u} [DecidableEq V]
    (red green : Finset V) (v : V) :
    v ∈ bothStations red green ↔ v ∈ red ∧ v ∈ green :=
  Finset.mem_inter

@[simp]
theorem mem_redOnlyStations_iff {V : Type u} [DecidableEq V]
    (red green : Finset V) (v : V) :
    v ∈ redOnlyStations red green ↔ v ∈ red ∧ v ∉ green :=
  Finset.mem_sdiff

@[simp]
theorem mem_greenOnlyStations_iff {V : Type u} [DecidableEq V]
    (red green : Finset V) (v : V) :
    v ∈ greenOnlyStations red green ↔ v ∈ green ∧ v ∉ red :=
  Finset.mem_sdiff

theorem disjoint_bothStations_redOnlyStations {V : Type u} [DecidableEq V]
    (red green : Finset V) :
    Disjoint (bothStations red green) (redOnlyStations red green) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2

theorem disjoint_bothStations_greenOnlyStations {V : Type u} [DecidableEq V]
    (red green : Finset V) :
    Disjoint (bothStations red green) (greenOnlyStations red green) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1

theorem disjoint_redOnlyStations_greenOnlyStations {V : Type u} [DecidableEq V]
    (red green : Finset V) :
    Disjoint (redOnlyStations red green) (greenOnlyStations red green) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1

/-- **Skip-Stop Station Trichotomy**: under a skip-stop cover `V^{red} ∪ V^{green} = V`, every
station `v : V` belongs to `bothStations red green`, `redOnlyStations red green`, or
`greenOnlyStations red green`, and these three station sets are pairwise disjoint. -/
theorem skipStop_station_trichotomy {V : Type u} [Fintype V] [DecidableEq V]
    {red green : Finset V} (hcov : IsSkipStopCover red green) (v : V) :
    (v ∈ bothStations red green ∨ v ∈ redOnlyStations red green ∨
      v ∈ greenOnlyStations red green) ∧
      Disjoint (bothStations red green) (redOnlyStations red green) ∧
      Disjoint (bothStations red green) (greenOnlyStations red green) ∧
      Disjoint (redOnlyStations red green) (greenOnlyStations red green) := by
  refine ⟨?_, disjoint_bothStations_redOnlyStations red green,
    disjoint_bothStations_greenOnlyStations red green,
    disjoint_redOnlyStations_greenOnlyStations red green⟩
  have huniv : v ∈ red ∪ green := by
    rw [isSkipStopCover_def] at hcov
    rw [hcov]
    exact Finset.mem_univ v
  rcases Finset.mem_union.mp huniv with hr | hg
  · by_cases hg' : v ∈ green
    · exact Or.inl (Finset.mem_inter.mpr ⟨hr, hg'⟩)
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hr, hg'⟩))
  · by_cases hr' : v ∈ red
    · exact Or.inl (Finset.mem_inter.mpr ⟨hr', hg⟩)
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hg, hr'⟩))

private theorem pair_subset_of_mem {V : Type u} [DecidableEq V]
    {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ({a, b} : Finset V) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- **Skip-Stop Direct-or-Transfer Dichotomy**: under `IsSkipStopCover red green`, for any
origin-destination pair `(s, t) : V × V`:
- either `{s, t} ⊆ red` or `{s, t} ⊆ green` (direct single-line service),
- or `s` and `t` lie in opposite exclusive station sets (`redOnlyStations` vs.
  `greenOnlyStations`), in which case neither `red` nor `green` contains both `s` and `t`,
  and every shared hub `h ∈ bothStations red green` provides a 1-transfer connection serving
  `{s, h}` and `{h, t}` directly on the two lines. -/
theorem skipStop_direct_or_transfer {V : Type u} [Fintype V] [DecidableEq V]
    {red green : Finset V} (hcov : IsSkipStopCover red green) (s t : V) :
    ({s, t} ⊆ red ∨ {s, t} ⊆ green) ∨
      (((s ∈ redOnlyStations red green ∧ t ∈ greenOnlyStations red green) ∨
        (s ∈ greenOnlyStations red green ∧ t ∈ redOnlyStations red green)) ∧
        ¬ ({s, t} ⊆ red) ∧ ¬ ({s, t} ⊆ green) ∧
        ∀ h ∈ bothStations red green,
          ({s, h} ⊆ red ∧ {h, t} ⊆ green) ∨ ({s, h} ⊆ green ∧ {h, t} ⊆ red)) := by
  have hs_univ : s ∈ red ∪ green := by
    rw [isSkipStopCover_def] at hcov
    rw [hcov]
    exact Finset.mem_univ s
  have ht_univ : t ∈ red ∪ green := by
    rw [isSkipStopCover_def] at hcov
    rw [hcov]
    exact Finset.mem_univ t
  rcases Finset.mem_union.mp hs_univ with hsR | hsG <;>
    rcases Finset.mem_union.mp ht_univ with htR | htG
  · exact Or.inl (Or.inl (pair_subset_of_mem hsR htR))
  · by_cases hsG : s ∈ green
    · exact Or.inl (Or.inr (pair_subset_of_mem hsG htG))
    · by_cases htR : t ∈ red
      · exact Or.inl (Or.inl (pair_subset_of_mem hsR htR))
      · refine Or.inr ⟨Or.inl ⟨Finset.mem_sdiff.mpr ⟨hsR, hsG⟩,
          Finset.mem_sdiff.mpr ⟨htG, htR⟩⟩, ?_, ?_, ?_⟩
        · intro hsub
          exact htR (hsub (by simp))
        · intro hsub
          exact hsG (hsub (by simp))
        · intro h hh
          rcases Finset.mem_inter.mp hh with ⟨hhR, hhG⟩
          exact Or.inl ⟨pair_subset_of_mem hsR hhR, pair_subset_of_mem hhG htG⟩
  · by_cases hsR : s ∈ red
    · exact Or.inl (Or.inl (pair_subset_of_mem hsR htR))
    · by_cases htG : t ∈ green
      · exact Or.inl (Or.inr (pair_subset_of_mem hsG htG))
      · refine Or.inr ⟨Or.inr ⟨Finset.mem_sdiff.mpr ⟨hsG, hsR⟩,
          Finset.mem_sdiff.mpr ⟨htR, htG⟩⟩, ?_, ?_, ?_⟩
        · intro hsub
          exact hsR (hsub (by simp))
        · intro hsub
          exact htG (hsub (by simp))
        · intro h hh
          rcases Finset.mem_inter.mp hh with ⟨hhR, hhG⟩
          exact Or.inr ⟨pair_subset_of_mem hsG hhG, pair_subset_of_mem hhR htR⟩
  · exact Or.inl (Or.inr (pair_subset_of_mem hsG htG))

end SkipStop

/-! ### Section 5.2: Transit network design with seasonal demand -/

section SeasonalAndMultiPeriod

/-- Season-weighted expected evaluation `∑_{j=1}^K α_j * F_j(c)` of a line concept `c : C`
across `K` demand seasons with weights `α : Fin K → ℝ` and seasonal objectives
`F : Fin K → C → ℝ`. -/
def seasonalExpectedEval {K : ℕ} {C : Type*} (α : Fin K → ℝ) (F : Fin K → C → ℝ)
    (c : C) : ℝ :=
  ∑ j, α j * F j c

theorem seasonalExpectedEval_def {K : ℕ} {C : Type*} (α : Fin K → ℝ)
    (F : Fin K → C → ℝ) (c : C) :
    seasonalExpectedEval α F c = ∑ j, α j * F j c :=
  rfl

/-- **Amiripour et al. Seasonal Robustness Theorem**: if `c_r` minimizes `seasonalExpectedEval α F`
over a feasible set `S : Set C`, and for each season `i : Fin K`, `c_i ∈ S`, then `c_r` achieves at
most the expected seasonal evaluation of every seasonal solution `c_i`. -/
theorem seasonalExpectedEval_le_of_minimizer {K : ℕ} {C : Type*}
    (α : Fin K → ℝ) (F : Fin K → C → ℝ) (S : Set C) (c_r : C)
    (hmin : IsMinOn (seasonalExpectedEval α F) S c_r)
    (c : Fin K → C) (hc : ∀ i, c i ∈ S) :
    ∀ i : Fin K, seasonalExpectedEval α F c_r ≤ seasonalExpectedEval α F (c i) :=
  fun i ↦ hmin (hc i)

/-- **Seasonal Optimality Sandwich**: when season weights satisfy `0 ≤ α j`, each single-season
solution `c j` minimizes `F j` over `S`, and `c_r ∈ S` minimizes `seasonalExpectedEval α F`
over `S`, the expected evaluation of `c_r` lies between the weighted sum of single-season
optima and the expected evaluation of any single-season optimum `c i`. -/
theorem seasonalExpectedEval_sandwich {K : ℕ} {C : Type*}
    (α : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j) (F : Fin K → C → ℝ) (S : Set C)
    (c_r : C) (hc_r : c_r ∈ S) (hmin : IsMinOn (seasonalExpectedEval α F) S c_r)
    (c : Fin K → C) (hc : ∀ i, c i ∈ S) (hopt : ∀ j, IsMinOn (F j) S (c j)) :
    ∀ i : Fin K,
      (∑ j, α j * F j (c j)) ≤ seasonalExpectedEval α F c_r ∧
        seasonalExpectedEval α F c_r ≤ seasonalExpectedEval α F (c i) := by
  intro i
  refine ⟨?_, seasonalExpectedEval_le_of_minimizer α F S c_r hmin c hc i⟩
  rw [seasonalExpectedEval_def]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hopt j hc_r) (hα j)

/-- Euclidean dissimilarity `‖f - g‖₂` between two line-frequency vectors `f, g : L → ℝ`. -/
noncomputable def freqVectorDiff {L : Type w} [Fintype L] (f g : L → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fun l ↦ f l - g l)‖

theorem freqVectorDiff_def {L : Type w} [Fintype L] (f g : L → ℝ) :
    freqVectorDiff f g = ‖WithLp.toLp 2 (fun l ↦ f l - g l)‖ :=
  rfl

/-- Explicit Euclidean coordinate representation `freqVectorDiff f g = √(∑ l, (f l - g l) ^ 2)`. -/
theorem freqVectorDiff_eq_sqrt_sum {L : Type w} [Fintype L] (f g : L → ℝ) :
    freqVectorDiff f g = Real.sqrt (∑ l : L, (f l - g l) ^ 2) := by
  rw [freqVectorDiff_def, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

/-- Euclidean dissimilarity `freqVectorDiff f g` is nonnegative. -/
theorem freqVectorDiff_nonneg {L : Type w} [Fintype L] (f g : L → ℝ) :
    0 ≤ freqVectorDiff f g :=
  norm_nonneg _

/-- Euclidean dissimilarity `freqVectorDiff` is symmetric. -/
theorem freqVectorDiff_symm {L : Type w} [Fintype L] (f g : L → ℝ) :
    freqVectorDiff f g = freqVectorDiff g f := by
  rw [freqVectorDiff_def, freqVectorDiff_def]
  have hneg : WithLp.toLp 2 (fun l ↦ f l - g l) = -WithLp.toLp 2 (fun l ↦ g l - f l) := by
    ext l
    simp
  rw [hneg, norm_neg]

/-- Euclidean dissimilarity `freqVectorDiff` satisfies the triangle inequality. -/
theorem freqVectorDiff_triangle {L : Type w} [Fintype L] (f g h : L → ℝ) :
    freqVectorDiff f h ≤ freqVectorDiff f g + freqVectorDiff g h := by
  simp only [freqVectorDiff_def]
  have hadd : WithLp.toLp 2 (fun l ↦ f l - h l) =
      WithLp.toLp 2 (fun l ↦ f l - g l) + WithLp.toLp 2 (fun l ↦ g l - h l) := by
    ext l
    simp
  rw [hadd]
  exact norm_add_le _ _

@[simp]
theorem freqVectorDiff_eq_zero_iff {L : Type w} [Fintype L] (f g : L → ℝ) :
    freqVectorDiff f g = 0 ↔ f = g := by
  rw [freqVectorDiff_def, norm_eq_zero, WithLp.toLp_eq_zero]
  simp [funext_iff, sub_eq_zero]

/-- Multi-period consistency constraint `diff(f^j, f^k) ≤ threshold` across all demand seasons
`j, k : Fin K`. -/
def IsMultiPeriodConsistent {K : ℕ} {L : Type w} [Fintype L]
    (f : Fin K → L → ℝ) (threshold : ℝ) : Prop :=
  ∀ j k, freqVectorDiff (f j) (f k) ≤ threshold

theorem isMultiPeriodConsistent_def {K : ℕ} {L : Type w} [Fintype L]
    (f : Fin K → L → ℝ) (threshold : ℝ) :
    IsMultiPeriodConsistent f threshold ↔ ∀ j k, freqVectorDiff (f j) (f k) ≤ threshold :=
  Iff.rfl

/-- **Collapse to Single-Line-Concept Extreme**: when `threshold ≤ 0`, multi-period consistency
forces a single identical frequency vector `f^j = f^k` across all demand seasons. -/
theorem multiPeriod_eq_of_threshold_nonpos {K : ℕ} {L : Type w} [Fintype L]
    {f : Fin K → L → ℝ} {threshold : ℝ}
    (hth : threshold ≤ 0) (hcons : IsMultiPeriodConsistent f threshold) :
    ∀ j k, f j = f k := by
  intro j k
  rw [← freqVectorDiff_eq_zero_iff]
  exact le_antisymm ((hcons j k).trans hth) (freqVectorDiff_nonneg (f j) (f k))

end SeasonalAndMultiPeriod

/-! ### Section 5.3: Integrated planning via eigenmodel iteration -/

section EigenmodelConvergence

private theorem iterate_mem_of_mapsTo {X : Type*} {S : Finset X} {improve : X → X}
    (hS : ∀ x ∈ S, improve x ∈ S) {x₀ : X} (hx₀ : x₀ ∈ S) :
    ∀ k : ℕ, improve^[k] x₀ ∈ S
  | 0 => hx₀
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hS _ (iterate_mem_of_mapsTo hS hx₀ k)

private theorem iterate_eq_of_fixedPoint {X : Type*} {improve : X → X} {z : X}
    (hz : improve z = z) : ∀ m : ℕ, improve^[m] z = z
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', iterate_eq_of_fixedPoint hz m, hz]

private theorem iterate_obj_lt_of_not_fixedPoint {X : Type*} {S : Finset X} {obj : X → ℝ}
    {improve : X → X} (hS : ∀ x ∈ S, improve x ∈ S)
    (hdec : ∀ x ∈ S, improve x ≠ x → obj (improve x) < obj x)
    {x₀ : X} (hx₀ : x₀ ∈ S) {i : ℕ} (hnot : improve (improve^[i] x₀) ≠ improve^[i] x₀) :
    ∀ d : ℕ, obj (improve^[i + (d + 1)] x₀) < obj (improve^[i] x₀)
  | 0 => by
      have h1 : i + (0 + 1) = i + 1 := rfl
      rw [h1, Function.iterate_succ_apply']
      exact hdec _ (iterate_mem_of_mapsTo hS hx₀ i) hnot
  | d + 1 => by
      have ih := iterate_obj_lt_of_not_fixedPoint hS hdec hx₀ hnot d
      have hmem : improve^[i + (d + 1)] x₀ ∈ S :=
        iterate_mem_of_mapsTo hS hx₀ (i + (d + 1))
      have hle : obj (improve (improve^[i + (d + 1)] x₀)) ≤ obj (improve^[i + (d + 1)] x₀) := by
        by_cases hfix : improve (improve^[i + (d + 1)] x₀) = improve^[i + (d + 1)] x₀
        · rw [hfix]
        · exact le_of_lt (hdec _ hmem hfix)
      have hsucc : i + (d + 1 + 1) = (i + (d + 1)) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply']
      exact lt_of_le_of_lt hle ih

private theorem iterate_obj_le {X : Type*} {S : Finset X} {obj : X → ℝ}
    {improve : X → X} (hS : ∀ x ∈ S, improve x ∈ S)
    (hdec : ∀ x ∈ S, improve x ≠ x → obj (improve x) < obj x)
    {x₀ : X} (hx₀ : x₀ ∈ S) :
    ∀ k : ℕ, obj (improve^[k] x₀) ≤ obj x₀
  | 0 => le_rfl
  | k + 1 => by
      have hmem : improve^[k] x₀ ∈ S := iterate_mem_of_mapsTo hS hx₀ k
      have hstep : obj (improve (improve^[k] x₀)) ≤ obj (improve^[k] x₀) := by
        by_cases hfix : improve (improve^[k] x₀) = improve^[k] x₀
        · rw [hfix]
        · exact le_of_lt (hdec _ hmem hfix)
      rw [Function.iterate_succ_apply']
      exact le_trans hstep (iterate_obj_le hS hdec hx₀ k)

/-- **Eigenmodel Finite-Step Convergence (`arXiv:2405.10074`, Section 5.3)**: on any finite
feasible state space `S : Finset X`, an iterative improvement operator `improve : X → X` that
preserves `S` and strictly decreases objective `obj : X → ℝ` whenever `improve x ≠ x` converges
from any starting state `x₀ ∈ S` to a fixed point (local optimum) in at most `S.card` steps. -/
theorem exists_fixedPoint_le_card_of_strict_descent {X : Type*}
    {S : Finset X} {obj : X → ℝ} {improve : X → X}
    (hS : ∀ x ∈ S, improve x ∈ S)
    (hdec : ∀ x ∈ S, improve x ≠ x → obj (improve x) < obj x)
    {x₀ : X} (hx₀ : x₀ ∈ S) :
    ∃ k ≤ S.card,
      improve (improve^[k] x₀) = improve^[k] x₀ ∧
      improve^[k] x₀ ∈ S ∧
      obj (improve^[k] x₀) ≤ obj x₀ := by
  have hmaps : ∀ k ∈ Finset.range (S.card + 1), improve^[k] x₀ ∈ S :=
    fun k _ ↦ iterate_mem_of_mapsTo hS hx₀ k
  have hcard : S.card < (Finset.range (S.card + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_self S.card
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hi_le : i ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj_le : j ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨i, hi_le, ?_, iterate_mem_of_mapsTo hS hx₀ i, iterate_obj_le hS hdec hx₀ i⟩
    by_contra hnot
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have hltObj := iterate_obj_lt_of_not_fixedPoint hS hdec hx₀ hnot d
    rw [heq] at hltObj
    exact lt_irrefl _ hltObj
  · refine ⟨j, hj_le, ?_, iterate_mem_of_mapsTo hS hx₀ j, iterate_obj_le hS hdec hx₀ j⟩
    by_contra hnot
    obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
    have hltObj := iterate_obj_lt_of_not_fixedPoint hS hdec hx₀ hnot d
    rw [← heq] at hltObj
    exact lt_irrefl _ hltObj

end EigenmodelConvergence

/-! ### Section 5.4: Parametric transit line planning -/

section ParametricMohring

/-- Total operator and passenger waiting cost `c * f + (w * Q * T) / (2 * f)` in Mohring's
steady-state route model. -/
noncomputable def mohringCost (c w Q T f : ℝ) : ℝ :=
  c * f + (w * Q * T) / (2 * f)

theorem mohringCost_def (c w Q T f : ℝ) :
    mohringCost c w Q T f = c * f + (w * Q * T) / (2 * f) :=
  rfl

/-- **Mohring's Square-Root Lower Bound**: for positive operating cost `c > 0`, waiting weight
`w > 0`, passenger demand `Q > 0`, planning period `T > 0`, and positive frequency `f > 0`,
the total cost is bounded below by `√(2 * c * w * Q * T)`. -/
theorem mohringCost_ge_sqrt {c w Q T f : ℝ}
    (hc : 0 < c) (hw : 0 < w) (hQ : 0 < Q) (hT : 0 < T) (hf : 0 < f) :
    Real.sqrt (2 * c * w * Q * T) ≤ mohringCost c w Q T f := by
  have hmul : Real.sqrt (2 * w * Q * T) * Real.sqrt c ≤
      f * c + (Real.sqrt (2 * w * Q * T)) ^ 2 / (4 * f) :=
    mul_sqrt_le_add_div hc.le hf
  have hsqrt_lhs : Real.sqrt (2 * w * Q * T) * Real.sqrt c =
      Real.sqrt (2 * c * w * Q * T) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  have hsq : (Real.sqrt (2 * w * Q * T)) ^ 2 = 2 * w * Q * T :=
    Real.sq_sqrt (by positivity)
  have hrhs : f * c + (Real.sqrt (2 * w * Q * T)) ^ 2 / (4 * f) =
      mohringCost c w Q T f := by
    rw [hsq, mohringCost_def]
    field_simp [hf.ne']
    ring
  linarith

/-- **Mohring's Square-Root Formula**: for `0 < c`, `0 < w`, `0 < Q`, and `0 < T`, the optimal
frequency `f_opt := √((w * Q * T) / (2 * c))` is strictly positive, scales proportionally to
`√Q` (`f_opt = √((w * T) / (2 * c)) * √Q`), and attains the minimum cost
`mohringCost c w Q T f_opt = √(2 * c * w * Q * T)`. -/
theorem mohringCost_eq_sqrt_at_opt {c w Q T : ℝ}
    (hc : 0 < c) (hw : 0 < w) (hQ : 0 < Q) (hT : 0 < T) :
    0 < Real.sqrt ((w * Q * T) / (2 * c)) ∧
      Real.sqrt ((w * Q * T) / (2 * c)) =
        Real.sqrt ((w * T) / (2 * c)) * Real.sqrt Q ∧
      mohringCost c w Q T (Real.sqrt ((w * Q * T) / (2 * c))) =
        Real.sqrt (2 * c * w * Q * T) := by
  have hfopt_pos : 0 < Real.sqrt ((w * Q * T) / (2 * c)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hprop : Real.sqrt ((w * Q * T) / (2 * c)) =
      Real.sqrt ((w * T) / (2 * c)) * Real.sqrt Q := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  refine ⟨hfopt_pos, hprop, ?_⟩
  have hb_pos : 0 < Real.sqrt (2 * w * Q * T) := Real.sqrt_pos.mpr (by positivity)
  have hatt := mul_sqrt_eq_add_div_of_pos hb_pos hc
  have htau : Real.sqrt (2 * w * Q * T) / (2 * Real.sqrt c) =
      Real.sqrt ((w * Q * T) / (2 * c)) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hc.le]
    field_simp [hc.ne']
  have hsqrt_lhs : Real.sqrt (2 * w * Q * T) * Real.sqrt c =
      Real.sqrt (2 * c * w * Q * T) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  have hsq : (Real.sqrt (2 * w * Q * T)) ^ 2 = 2 * w * Q * T :=
    Real.sq_sqrt (by positivity)
  rw [htau, hsqrt_lhs, hsq] at hatt
  calc
    mohringCost c w Q T (Real.sqrt ((w * Q * T) / (2 * c)))
        = Real.sqrt ((w * Q * T) / (2 * c)) * c +
            (2 * w * Q * T) / (4 * Real.sqrt ((w * Q * T) / (2 * c))) := by
          rw [mohringCost_def]
          field_simp [hfopt_pos.ne']
          ring
    _ = Real.sqrt (2 * c * w * Q * T) := hatt.symm

/-- **Uniqueness of Mohring's Optimal Frequency**: for `0 < c`, `0 < w`, `0 < Q`, `0 < T`, and
`0 < f`, `mohringCost c w Q T f = √(2 * c * w * Q * T)` holds if and only if
`f = √((w * Q * T) / (2 * c))`. -/
theorem mohringCost_unique_minimizer {c w Q T f : ℝ}
    (hc : 0 < c) (hw : 0 < w) (hQ : 0 < Q) (hT : 0 < T) (hf : 0 < f) :
    mohringCost c w Q T f = Real.sqrt (2 * c * w * Q * T) ↔
      f = Real.sqrt ((w * Q * T) / (2 * c)) := by
  have hatt := (mohringCost_eq_sqrt_at_opt hc hw hQ hT).2.2
  constructor
  · intro hcost
    set fopt := Real.sqrt ((w * Q * T) / (2 * c))
    have hfopt_sq : fopt ^ 2 = (w * Q * T) / (2 * c) :=
      Real.sq_sqrt (by positivity)
    have hsqrt_eq : Real.sqrt (2 * c * w * Q * T) = 2 * c * fopt := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hfopt_sq]
      field_simp [hc.ne']
    have hdiff : c * (f - fopt) ^ 2 / f = 0 := by
      have hid : c * (f - fopt) ^ 2 / f =
          mohringCost c w Q T f - Real.sqrt (2 * c * w * Q * T) := by
        rw [mohringCost_def, hsqrt_eq]
        have hwqt : w * Q * T = 2 * c * fopt ^ 2 := by
          rw [hfopt_sq]
          field_simp [hc.ne']
        rw [hwqt]
        field_simp [hf.ne']
        ring
      rw [hid, hcost, sub_self]
    have hmul_zero : c * (f - fopt) ^ 2 = 0 := (div_eq_zero_iff.mp hdiff).resolve_right hf.ne'
    have hsq_zero : (f - fopt) ^ 2 = 0 := (mul_eq_zero.mp hmul_zero).resolve_left hc.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    exact hatt

end ParametricMohring

/-! ### End-to-End Intended-Domain Joint Non-Vacuity Theorem -/

section EndToEndWitness

/-- Real-valued OD demand matrix on the 4-station corridor: `120` passengers from `0` to `2` and
`60` passengers from `1` to `3`. -/
def corridorRealOD : ODMatrix (Fin 4) ℝ where
  demand
    | 0, 2 => 120
    | 1, 3 => 60
    | _, _ => 0

/-- Active OD pairs of `corridorRealOD` are precisely `(0, 2)` and `(1, 3)`. -/
theorem corridorRealOD_activePairs_eq :
    corridorRealOD.activePairs = {(0, 2), (1, 3)} := by
  ext ⟨s, t⟩
  rw [ODMatrix.mem_activePairs_iff, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Prod.mk.injEq]
  fin_cases s <;> fin_cases t <;> simp [corridorRealOD]

/-- Homogeneous vehicle capacity `60` passengers per departure across all three corridor lines. -/
def corridorCap : Fin 3 → ℝ :=
  fun _ ↦ 60

/-- Explicit walk specification for local corridor line `0` (`0 → 1 → 2`). -/
theorem corridorLine0_eq :
    corridorLinePool.line 0 =
      { origin := 0
        destination := 2
        walk := ((TauCeti.ArrowWalk.nil 0).cons .step01).cons .step12 } :=
  rfl

/-- Explicit walk specification for local corridor line `1` (`1 → 2 → 3`). -/
theorem corridorLine1_eq :
    corridorLinePool.line 1 =
      { origin := 1
        destination := 3
        walk := ((TauCeti.ArrowWalk.nil 1).cons .step12).cons .step23 } :=
  rfl

/-- Corridor frequency `corridorFreq 0 = 2`. -/
theorem corridorFreq_zero : corridorFreq 0 = 2 := rfl

/-- Corridor frequency `corridorFreq 1 = 1`. -/
theorem corridorFreq_one : corridorFreq 1 = 1 := rfl

/-- Corridor frequency `corridorFreq 2 = 0`. -/
theorem corridorFreq_two : corridorFreq 2 = 0 := rfl

/-- Station `0` lies on local corridor line `0`. -/
theorem corridorLine0_containsStation_0 :
    (corridorLinePool.line 0).ContainsStation 0 := by
  rw [TransitLine.containsStation_def, corridorLine0_eq]
  simp

/-- Station `2` lies on local corridor line `0`. -/
theorem corridorLine0_containsStation_2 :
    (corridorLinePool.line 0).ContainsStation 2 := by
  rw [TransitLine.containsStation_def, corridorLine0_eq]
  simp

/-- Link `(0, 1)` lies on local corridor line `0`. -/
theorem corridorLine0_containsArc_01 :
    (corridorLinePool.line 0).ContainsArc ⟨0, 1, .step01⟩ := by
  rw [TransitLine.containsArc_def, corridorLine0_eq]
  simp

/-- Link `(1, 2)` lies on local corridor line `0`. -/
theorem corridorLine0_containsArc_12 :
    (corridorLinePool.line 0).ContainsArc ⟨1, 2, .step12⟩ := by
  rw [TransitLine.containsArc_def, corridorLine0_eq]
  simp

/-- Station `1` lies on local corridor line `1`. -/
theorem corridorLine1_containsStation_1 :
    (corridorLinePool.line 1).ContainsStation 1 := by
  rw [TransitLine.containsStation_def, corridorLine1_eq]
  simp

/-- Station `3` lies on local corridor line `1`. -/
theorem corridorLine1_containsStation_3 :
    (corridorLinePool.line 1).ContainsStation 3 := by
  rw [TransitLine.containsStation_def, corridorLine1_eq]
  simp

/-- Link `(1, 2)` lies on local corridor line `1`. -/
theorem corridorLine1_containsArc_12 :
    (corridorLinePool.line 1).ContainsArc ⟨1, 2, .step12⟩ := by
  rw [TransitLine.containsArc_def, corridorLine1_eq]
  simp

/-- Link `(2, 3)` lies on local corridor line `1`. -/
theorem corridorLine1_containsArc_23 :
    (corridorLinePool.line 1).ContainsArc ⟨2, 3, .step23⟩ := by
  rw [TransitLine.containsArc_def, corridorLine1_eq]
  simp

/-- CGN walk from station `0` to station `2` using local corridor line `0`. -/
def corridorCGNWalk02 :
    TauCeti.ArrowWalk (CGNArc corridorLinePool) (.terminal 0) (.terminal 2) :=
  ((((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (CGNArc.board 0 0 corridorLine0_containsStation_0)).cons
    (CGNArc.drive 0 .step01 corridorLine0_containsArc_01)).cons
    (CGNArc.drive 0 .step12 corridorLine0_containsArc_12)).cons
    (CGNArc.alight 2 0 corridorLine0_containsStation_2)

/-- CGN walk from station `1` to station `3` using local corridor line `1`. -/
def corridorCGNWalk13 :
    TauCeti.ArrowWalk (CGNArc corridorLinePool) (.terminal 1) (.terminal 3) :=
  ((((TauCeti.ArrowWalk.nil (.terminal 1)).cons
    (CGNArc.board 1 1 corridorLine1_containsStation_1)).cons
    (CGNArc.drive 1 .step12 corridorLine1_containsArc_12)).cons
    (CGNArc.drive 1 .step23 corridorLine1_containsArc_23)).cons
    (CGNArc.alight 3 1 corridorLine1_containsStation_3)

/-- CGN passenger routing for active OD pairs on the 4-station corridor. -/
def corridorCGNRoute (s t : Fin 4) (h : (s, t) ∈ corridorRealOD.activePairs) :
    TauCeti.ArrowWalk (CGNArc corridorLinePool) (.terminal s) (.terminal t) :=
  if h02 : s = 0 ∧ t = 2 then
    h02.1 ▸ h02.2 ▸ corridorCGNWalk02
  else if h13 : s = 1 ∧ t = 3 then
    h13.1 ▸ h13.2 ▸ corridorCGNWalk13
  else
    False.elim (by
      rw [corridorRealOD_activePairs_eq, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq] at h
      rcases h with h1 | h2
      · exact h02 h1
      · exact h13 h2)

/-- PTN passenger routing induced by `cgnWalkToPTN` on the 4-station corridor. -/
def corridorPTNRoute (s t : Fin 4) (h : (s, t) ∈ corridorRealOD.activePairs) :
    TauCeti.ArrowWalk CorridorArc s t :=
  cgnWalkToPTN (corridorCGNRoute s t h)

private theorem corridorCGNRoute_02
    (h : ((0 : Fin 4), (2 : Fin 4)) ∈ corridorRealOD.activePairs) :
    cgnDriveArcs (corridorCGNRoute 0 2 h) =
      [(⟨0, 1, .step01⟩, 0), (⟨1, 2, .step12⟩, 0)] :=
  rfl

private theorem corridorCGNRoute_13
    (h : ((1 : Fin 4), (3 : Fin 4)) ∈ corridorRealOD.activePairs) :
    cgnDriveArcs (corridorCGNRoute 1 3 h) =
      [(⟨1, 2, .step12⟩, 1), (⟨2, 3, .step23⟩, 1)] :=
  rfl

private theorem sum_attach_pair {α : Type*} {β : Type*} [DecidableEq α] [AddCommMonoid β]
    {s : Finset α} {a b : α} (hab : a ≠ b) (hs : s = {a, b})
    (g : {x : α // x ∈ s} → β) :
    ∑ x ∈ s.attach, g x =
      g ⟨a, hs ▸ Finset.mem_insert_self a {b}⟩ +
        g ⟨b, hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  subst hs
  let a0 : {x : α // x ∈ ({a, b} : Finset α)} := ⟨a, Finset.mem_insert_self a {b}⟩
  let b0 : {x : α // x ∈ ({a, b} : Finset α)} :=
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hab0 : a0 ≠ b0 := fun h ↦ hab (congrArg Subtype.val h)
  have huniv : ({a, b} : Finset α).attach = {a0, b0} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [huniv, Finset.sum_pair hab0]

private lemma corridorFreq_eq_ite (l : Fin 3) :
    corridorFreq l = if l.1 = 0 then 2 else if l.1 = 1 then 1 else 0 := by
  fin_cases l
  · exact corridorFreq_zero
  · exact corridorFreq_one
  · exact corridorFreq_two

/-- Line-based capacity feasibility of `corridorCGNRoute` on the 4-station corridor. -/
theorem corridor_isLineCapacityFeasible :
    IsLineCapacityFeasible corridorLinePool corridorCap corridorFreq
      corridorRealOD corridorCGNRoute := by
  intro ⟨u, v, e⟩ l
  have hne : ((0 : Fin 4), (2 : Fin 4)) ≠ (1, 3) := by decide
  rw [sum_attach_pair hne corridorRealOD_activePairs_eq,
    corridorCGNRoute_02, corridorCGNRoute_13]
  cases e <;> fin_cases l
  all_goals
    simp only [corridorCap, corridorRealOD, corridorFreq_eq_ite,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sigma.mk.injEq, Fin.isValue,
      Fin.reduceEq]
    norm_num

/-- Link-based capacity feasibility of `corridorPTNRoute` on the 4-station corridor. -/
theorem corridor_isLinkCapacityFeasible :
    IsLinkCapacityFeasible corridorLinePool corridorCap corridorFreq
      corridorRealOD corridorPTNRoute :=
  isLinkCapacityFeasible_of_cgnWalkToPTN corridor_isLineCapacityFeasible
    (fun _ ↦ by norm_num [corridorCap]) (fun _ _ _ ↦ rfl)

/-- Red-line station subset `{0, 1, 2}` served by local line `0` on the 4-station corridor. -/
def corridorRedStations : Finset (Fin 4) :=
  {0, 1, 2}

/-- Green-line station subset `{1, 2, 3}` served by local line `1` on the 4-station corridor. -/
def corridorGreenStations : Finset (Fin 4) :=
  {1, 2, 3}

/-- The red and green station subsets cover all four stations of the corridor network. -/
theorem corridor_isSkipStopCover :
    IsSkipStopCover corridorRedStations corridorGreenStations := by
  rw [isSkipStopCover_def]
  decide

/-- Two-season frequency schedule `(f^0, f^1)` on the 4-station corridor: peak season
`f^0 = (2, 1, 0)` (`corridorFreq`) and off-peak season `f^1 = (1, 1, 0)`. -/
def corridorSeasonalFreq : Fin 2 → Fin 3 → ℝ
  | 0, l => (corridorFreq l : ℝ)
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 0

/-- The two-season corridor schedule `corridorSeasonalFreq` is consistent with threshold `1`. -/
theorem corridorSeasonalFreq_consistent :
    IsMultiPeriodConsistent corridorSeasonalFreq 1 := by
  intro j k
  fin_cases j <;> fin_cases k <;> rw [freqVectorDiff_eq_sqrt_sum]
  · simp [corridorSeasonalFreq]
  · have hsum :
        ∑ l : Fin 3, (corridorSeasonalFreq 0 l - corridorSeasonalFreq 1 l) ^ 2 = 1 := by
      simp [Fin.sum_univ_three, corridorSeasonalFreq,
        corridorFreq_zero, corridorFreq_one, corridorFreq_two]
      norm_num
    change Real.sqrt
      (∑ l : Fin 3, (corridorSeasonalFreq 0 l - corridorSeasonalFreq 1 l) ^ 2) ≤ 1
    rw [hsum, Real.sqrt_one]
  · have hsum :
        ∑ l : Fin 3, (corridorSeasonalFreq 1 l - corridorSeasonalFreq 0 l) ^ 2 = 1 := by
      simp [Fin.sum_univ_three, corridorSeasonalFreq,
        corridorFreq_zero, corridorFreq_one, corridorFreq_two]
      norm_num
    change Real.sqrt
      (∑ l : Fin 3, (corridorSeasonalFreq 1 l - corridorSeasonalFreq 0 l) ^ 2) ≤ 1
    rw [hsum, Real.sqrt_one]
  · simp [corridorSeasonalFreq]

/-- **End-to-End Intended-Domain Joint Non-Vacuity Theorem**: on the concrete 4-station corridor
network `corridorPTN` and 3-line pool `corridorLinePool`, positive link weights, simple lines,
frequency feasibility, variable-cost optimality, line-based capacity feasibility (via CGN walks),
link-based capacity feasibility, a nontrivial red/green skip-stop station cover with transfer hubs
`{1, 2}`, multi-period frequency consistency, and Mohring square-root optimality hold
simultaneously. -/
theorem corridor_end_to_end_joint_witness :
    corridorPTN.PosWeights ∧
      corridorLinePool.IsSimple ∧
      IsFrequencyFeasible corridorLinePool corridorLo corridorHi corridorFreq ∧
      IsCostOptimal corridorLinePool corridorLo corridorHi corridorLineCost corridorFreq ∧
      IsLineCapacityFeasible corridorLinePool corridorCap corridorFreq
        corridorRealOD corridorCGNRoute ∧
      IsLinkCapacityFeasible corridorLinePool corridorCap corridorFreq
        corridorRealOD corridorPTNRoute ∧
      IsSkipStopCover corridorRedStations corridorGreenStations ∧
      bothStations corridorRedStations corridorGreenStations = {1, 2} ∧
      IsMultiPeriodConsistent corridorSeasonalFreq 1 ∧
      mohringCost 10 (1 / 10) 120 60 6 =
        Real.sqrt (2 * 10 * (1 / 10) * 120 * 60) := by
  refine ⟨corridorPTN_posWeights, corridorLinePool_isSimple,
    corridorFreq_isFrequencyFeasible, corridorFreq_isCostOptimal,
    corridor_isLineCapacityFeasible, corridor_isLinkCapacityFeasible,
    corridor_isSkipStopCover, by decide, corridorSeasonalFreq_consistent, ?_⟩
  have hm := (mohringCost_eq_sqrt_at_opt (c := 10) (w := 1 / 10) (Q := 120) (T := 60)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hopt : Real.sqrt (((1 / 10 : ℝ) * 120 * 60) / (2 * 10)) = 6 := by
    have hval : ((1 / 10 : ℝ) * 120 * 60) / (2 * 10) = 6 ^ 2 := by norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  rwa [hopt] at hm

end EndToEndWitness

end Papers.arxiv_2405_10074

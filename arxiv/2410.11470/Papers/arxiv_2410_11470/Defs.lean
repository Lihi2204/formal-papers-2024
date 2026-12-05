module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Dynamic $k$-Center Clustering (`arXiv:2410.11470`)

This module defines the metric $k$-center objective, threshold graphs, bicriteria approximations,
dynamic point-set update sequences, finite-set diameters, and partial $k$-clustering diameters
from Section 1.2 (Preliminaries and Notations) and Section 3.3.1 of Bhattacharya, Costa,
Farokhnejad, Lattanzi, and Parotsidis, *Almost Optimal Fully Dynamic $k$-Center Clustering with
Recourse* (`arXiv:2410.11470`).

## Main definitions

* `Papers.arxiv_2410_11470.pointDist`: distance `d(x, S)` from a point to a finite center set,
  bridging `Cslib.Algorithms.Lean.KCenter.centerDist`.
* `Papers.arxiv_2410_11470.clusterCost`: the $k$-center objective `cl(S, W)`.
* `Papers.arxiv_2410_11470.optKCenter`: optimal $k$-center cost `Opt_k(W)` with centers in `W`.
* `Papers.arxiv_2410_11470.optKCenterAmbient`: optimal $k$-center cost with centers in an
  ambient space `U`.
* `Papers.arxiv_2410_11470.thresholdGraph`: the $\lambda$-threshold graph `G_λ`
  (`def:threshold-Graph`).
* `Papers.arxiv_2410_11470.IsBicriteriaApprox`: $(\alpha, \beta)$-bicriteria approximation.
* `Papers.arxiv_2410_11470.DynamicUpdate`, `applyUpdate`, `ValidUpdate`, `spaceAt`: fully
  dynamic point insertions and deletions.
* `Papers.arxiv_2410_11470.finsetDiam`, `IsPartialCover`, `muCover`: diameter and the partial
  cover radius $\mu_k^\beta(W)$ used in the analysis of `Sparsifier`.

## Main results

* `clusterCost_eq_cslib_radius` and `optKCenter_eq_cslib_optRadius`: exact equivalence with
  `Cslib.Algorithms.Lean.KCenter.radius` and `Cslib.Algorithms.Lean.KCenter.optRadius`.
* `clusterCost_le_coe_iff`, `exists_optKCenter`, `optKCenter_antitone`, `muCover_le_iff`,
  `exists_optimal_muCover`: core semantic API lemmas.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped ENNReal NNReal symmDiff

section MetricKCenter

variable {V : Type*} [PseudoMetricSpace V]

/-- Order isomorphism between `WithTop ℝ≥0` (the codomain of `Cslib.Algorithms.Lean.KCenter`) and
`ℝ≥0∞`. -/
def withTopNNRealToENNReal : WithTop ℝ≥0 ≃o ℝ≥0∞ :=
  OrderIso.refl _

/-- Distance `d(x, S) = min_{y ∈ S} d(x, y)` in `ℝ≥0∞`, built directly on
`Cslib.Algorithms.Lean.KCenter.centerDist`. Equal to `⊤` when `S = ∅`. -/
noncomputable def pointDist (S : Finset V) (x : V) : ℝ≥0∞ :=
  withTopNNRealToENNReal (Cslib.Algorithms.Lean.KCenter.centerDist (nndist : V → V → ℝ≥0) S x)

theorem pointDist_eq_centerDist (S : Finset V) (x : V) :
    pointDist S x =
      withTopNNRealToENNReal
        (Cslib.Algorithms.Lean.KCenter.centerDist (nndist : V → V → ℝ≥0) S x) := by
  rfl

theorem pointDist_le_coe_iff {S : Finset V} {x : V} {r : ℝ≥0} :
    pointDist S x ≤ (r : ℝ≥0∞) ↔ ∃ y ∈ S, nndist x y ≤ r := by
  have hr : (r : ℝ≥0∞) = withTopNNRealToENNReal (r : WithTop ℝ≥0) := rfl
  rw [pointDist_eq_centerDist, hr, withTopNNRealToENNReal.le_iff_le]
  exact Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff

theorem coe_lt_pointDist_iff {S : Finset V} {x : V} {r : ℝ≥0} :
    (r : ℝ≥0∞) < pointDist S x ↔ ∀ y ∈ S, r < nndist x y := by
  have hr : (r : ℝ≥0∞) = withTopNNRealToENNReal (r : WithTop ℝ≥0) := rfl
  rw [pointDist_eq_centerDist, hr, withTopNNRealToENNReal.lt_iff_lt]
  exact Cslib.Algorithms.Lean.KCenter.coe_lt_centerDist_iff

theorem pointDist_le_of_mem {S : Finset V} {x y : V} (hy : y ∈ S) :
    pointDist S x ≤ (nndist x y : ℝ≥0∞) :=
  pointDist_le_coe_iff.2 ⟨y, hy, le_rfl⟩

theorem pointDist_eq_zero_of_mem {S : Finset V} {x : V} (hx : x ∈ S) :
    pointDist S x = 0 := by
  refine le_antisymm ?_ bot_le
  have h := pointDist_le_of_mem (x := x) hx
  rwa [nndist_self, ENNReal.coe_zero] at h

theorem pointDist_anti {S T : Finset V} (h : S ⊆ T) (x : V) :
    pointDist T x ≤ pointDist S x := by
  rw [pointDist_eq_centerDist, pointDist_eq_centerDist, withTopNNRealToENNReal.le_iff_le]
  exact Cslib.Algorithms.Lean.KCenter.centerDist_anti h x

@[simp]
theorem pointDist_empty (x : V) : pointDist (∅ : Finset V) x = ⊤ := by
  rw [pointDist_eq_centerDist, Cslib.Algorithms.Lean.KCenter.centerDist_empty]
  rfl

@[simp]
theorem pointDist_singleton (y x : V) :
    pointDist ({y} : Finset V) x = (nndist x y : ℝ≥0∞) := by
  rw [pointDist_eq_centerDist, Cslib.Algorithms.Lean.KCenter.centerDist_singleton]
  rfl

theorem exists_mem_eq_pointDist {S : Finset V} (hS : S.Nonempty) (x : V) :
    ∃ y ∈ S, (nndist x y : ℝ≥0∞) = pointDist S x := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S (fun z => nndist x z) hS
  refine ⟨y, hy, le_antisymm ?_ (pointDist_le_of_mem hy)⟩
  by_contra hlt
  push Not at hlt
  have h1 : Cslib.Algorithms.Lean.KCenter.centerDist (nndist : V → V → ℝ≥0) S x <
      (nndist x y : WithTop ℝ≥0) := by
    have hr : (nndist x y : ℝ≥0∞) = withTopNNRealToENNReal (nndist x y : WithTop ℝ≥0) := rfl
    rwa [pointDist_eq_centerDist, hr, withTopNNRealToENNReal.lt_iff_lt] at hlt
  obtain ⟨w, hw, hwy⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_lt_coe_iff.1 h1
  exact (not_le_of_gt hwy) (hmin w hw)

theorem pointDist_lt_top {S : Finset V} (hS : S.Nonempty) (x : V) :
    pointDist S x < ⊤ := by
  obtain ⟨y, hy⟩ := hS
  exact (pointDist_le_of_mem hy).trans_lt ENNReal.coe_lt_top

/-- The closed metric ball `B(x, r) = {y ∈ W | d(x, y) ≤ r}` restricted to a finite set `W`. -/
noncomputable def closedBallFinset (W : Finset V) (x : V) (r : ℝ≥0) : Finset V := by
  classical
  exact W.filter fun y => nndist x y ≤ r

theorem mem_closedBallFinset_iff {W : Finset V} {x y : V} {r : ℝ≥0} :
    y ∈ closedBallFinset W x r ↔ y ∈ W ∧ nndist x y ≤ r := by
  classical
  simp [closedBallFinset]

/-- The $k$-center clustering cost `cl(S, W) = max_{x ∈ W} d(x, S)` in `ℝ≥0∞`.
Equal to `0` when `W = ∅`, and `⊤` when `W.Nonempty` and `S = ∅`. -/
noncomputable def clusterCost (S W : Finset V) : ℝ≥0∞ :=
  W.sup (pointDist S)

theorem clusterCost_le_iff {S W : Finset V} {r : ℝ≥0∞} :
    clusterCost S W ≤ r ↔ ∀ x ∈ W, pointDist S x ≤ r :=
  Finset.sup_le_iff

theorem clusterCost_le_coe_iff {S W : Finset V} {r : ℝ≥0} :
    clusterCost S W ≤ (r : ℝ≥0∞) ↔ ∀ x ∈ W, ∃ y ∈ S, nndist x y ≤ r := by
  simp only [clusterCost_le_iff, pointDist_le_coe_iff]

theorem pointDist_le_clusterCost {S W : Finset V} {x : V} (hx : x ∈ W) :
    pointDist S x ≤ clusterCost S W :=
  Finset.le_sup (f := pointDist S) hx

theorem clusterCost_anti_left {S T W : Finset V} (h : S ⊆ T) :
    clusterCost T W ≤ clusterCost S W :=
  clusterCost_le_iff.2 fun x hx => (pointDist_anti h x).trans (pointDist_le_clusterCost hx)

theorem clusterCost_mono_right {S W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) :
    clusterCost S W₁ ≤ clusterCost S W₂ :=
  Finset.sup_mono h

@[simp]
theorem clusterCost_empty_right (S : Finset V) : clusterCost S ∅ = 0 := by
  simp [clusterCost]

theorem clusterCost_empty_left {W : Finset V} (hW : W.Nonempty) :
    clusterCost ∅ W = ⊤ := by
  obtain ⟨x, hx⟩ := hW
  exact top_unique ((pointDist_empty x).symm.le.trans (pointDist_le_clusterCost hx))

theorem clusterCost_self (W : Finset V) : clusterCost W W = 0 := by
  refine le_antisymm ?_ bot_le
  exact clusterCost_le_iff.2 fun x hx => (pointDist_eq_zero_of_mem hx).le

theorem clusterCost_lt_top {S W : Finset V} (hS : S.Nonempty) :
    clusterCost S W < ⊤ := by
  by_cases hW : W.Nonempty
  · exact (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun x _ => pointDist_lt_top hS x
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW, clusterCost_empty_right]
    exact ENNReal.zero_lt_top

theorem exists_clusterCost_eq_coe {S W : Finset V} (hS : S.Nonempty) :
    ∃ r : ℝ≥0, clusterCost S W = (r : ℝ≥0∞) := by
  have hlt := clusterCost_lt_top (W := W) hS
  exact ⟨(clusterCost S W).toNNReal, (ENNReal.coe_toNNReal hlt.ne).symm⟩

/-- Exact equivalence between `clusterCost` and `Cslib.Algorithms.Lean.KCenter.radius` on a
nonempty finite subset `W`. -/
theorem clusterCost_eq_cslib_radius {W : Finset V} (hW : W.Nonempty) (S : Finset ↥W) :
    have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    clusterCost (S.map (Function.Embedding.subtype (· ∈ W))) W =
      withTopNNRealToENNReal
        (Cslib.Algorithms.Lean.KCenter.radius
          (fun x y : ↥W => nndist x.1 y.1) S) := by
  classical
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  refine le_antisymm ?_ ?_
  · rw [clusterCost_le_iff]
    intro x hx
    have h1 := Cslib.Algorithms.Lean.KCenter.centerDist_le_radius
      (d := fun a b : ↥W => nndist a.1 b.1) (S := S) ⟨x, hx⟩
    have h2 : pointDist (S.map (Function.Embedding.subtype (· ∈ W))) x =
        withTopNNRealToENNReal
          (Cslib.Algorithms.Lean.KCenter.centerDist (fun a b : ↥W => nndist a.1 b.1) S ⟨x, hx⟩) :=
      by
      rw [pointDist_eq_centerDist]
      congr 1
      simp only [Cslib.Algorithms.Lean.KCenter.centerDist, Finset.inf_map]
      rfl
    rw [h2]
    exact withTopNNRealToENNReal.monotone h1
  · cases hR : Cslib.Algorithms.Lean.KCenter.radius (fun x y : ↥W => nndist x.1 y.1) S with
    | top =>
      have hS : S = ∅ := by
        by_contra hne
        have hlt := Cslib.Algorithms.Lean.KCenter.radius_lt_top
          (d := fun x y : ↥W => nndist x.1 y.1) (Finset.nonempty_iff_ne_empty.2 hne)
        rw [hR] at hlt
        exact lt_irrefl _ hlt
      subst hS
      simp [clusterCost_empty_left hW, withTopNNRealToENNReal]
    | coe r =>
      change (r : ℝ≥0∞) ≤ clusterCost _ W
      by_contra hlt
      push Not at hlt
      have hlt_top : clusterCost (S.map (Function.Embedding.subtype (· ∈ W))) W < ⊤ :=
        hlt.trans ENNReal.coe_lt_top
      set c := (clusterCost (S.map (Function.Embedding.subtype (· ∈ W))) W).toNNReal
      have hc : (c : ℝ≥0∞) = clusterCost (S.map (Function.Embedding.subtype (· ∈ W))) W :=
        ENNReal.coe_toNNReal hlt_top.ne
      have hcr : c < r := by
        rw [← ENNReal.coe_lt_coe, hc]
        exact hlt
      have hrad : Cslib.Algorithms.Lean.KCenter.radius (fun x y : ↥W => nndist x.1 y.1) S ≤
          (c : WithTop ℝ≥0) := by
        rw [Cslib.Algorithms.Lean.KCenter.radius_le_coe_iff]
        intro ⟨x, hx⟩
        obtain ⟨y, hy, hxy⟩ := clusterCost_le_coe_iff.1 hc.ge x hx
        obtain ⟨⟨y', hy'⟩, hyS, rfl⟩ := Finset.mem_map.1 hy
        exact ⟨⟨y', hy'⟩, hyS, hxy⟩
      rw [hR] at hrad
      exact (not_le_of_gt hcr) (WithTop.coe_le_coe.1 hrad)

/-- Optimal $k$-center cost `Opt_k(W) = min_{S ⊆ W, |S| ≤ k} cl(S, W)` in `ℝ≥0∞`. -/
noncomputable def optKCenter (k : ℕ) (W : Finset V) : ℝ≥0∞ :=
  (W.powerset.filter fun S => S.card ≤ k).inf fun S => clusterCost S W

theorem optKCenter_le_clusterCost {k : ℕ} {S W : Finset V} (hSW : S ⊆ W) (hcard : S.card ≤ k) :
    optKCenter k W ≤ clusterCost S W :=
  Finset.inf_le (f := fun T => clusterCost T W)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSW, hcard⟩)

theorem exists_optKCenter (k : ℕ) (W : Finset V) :
    ∃ S : Finset V, S ⊆ W ∧ S.card ≤ k ∧ clusterCost S W = optKCenter k W := by
  have hne : (W.powerset.filter fun S => S.card ≤ k).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset W, Nat.zero_le k⟩⟩
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_inf _ hne (fun T => clusterCost T W)
  obtain ⟨hSW, hcard⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 hSW, hcard, hEq.symm⟩

theorem optKCenter_le_iff {k : ℕ} {W : Finset V} {r : ℝ≥0∞} :
    optKCenter k W ≤ r ↔ ∃ S : Finset V, S ⊆ W ∧ S.card ≤ k ∧ clusterCost S W ≤ r := by
  constructor
  · intro h
    obtain ⟨S, hSW, hcard, hEq⟩ := exists_optKCenter k W
    exact ⟨S, hSW, hcard, hEq ▸ h⟩
  · rintro ⟨S, hSW, hcard, hle⟩
    exact (optKCenter_le_clusterCost hSW hcard).trans hle

theorem le_optKCenter_iff {k : ℕ} {W : Finset V} {r : ℝ≥0∞} :
    r ≤ optKCenter k W ↔ ∀ S : Finset V, S ⊆ W → S.card ≤ k → r ≤ clusterCost S W := by
  simp only [optKCenter, Finset.le_inf_iff, Finset.mem_filter, Finset.mem_powerset, and_imp]

theorem optKCenter_antitone {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (W : Finset V) :
    optKCenter k₂ W ≤ optKCenter k₁ W :=
  le_optKCenter_iff.2 fun _ hSW hcard => optKCenter_le_clusterCost hSW (hcard.trans h)

@[simp]
theorem optKCenter_empty (k : ℕ) : optKCenter k (∅ : Finset V) = 0 := by
  refine le_antisymm ?_ bot_le
  exact (optKCenter_le_clusterCost (S := ∅) (Finset.Subset.refl ∅) (Nat.zero_le k)).trans_eq
    (clusterCost_empty_right ∅)

theorem optKCenter_lt_top {k : ℕ} (hk : 1 ≤ k) (W : Finset V) :
    optKCenter k W < ⊤ := by
  by_cases hW : W.Nonempty
  · obtain ⟨x, hx⟩ := hW
    exact (optKCenter_le_clusterCost (S := {x}) (Finset.singleton_subset_iff.2 hx)
      (by simpa using hk)).trans_lt (clusterCost_lt_top (Finset.singleton_nonempty x))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW, optKCenter_empty]
    exact ENNReal.zero_lt_top

/-- Exact equivalence between `optKCenter` and `Cslib.Algorithms.Lean.KCenter.optRadius` on a
nonempty finite subset `W`. -/
theorem optKCenter_eq_cslib_optRadius (k : ℕ) {W : Finset V} (hW : W.Nonempty) :
    have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    optKCenter k W =
      withTopNNRealToENNReal
        (Cslib.Algorithms.Lean.KCenter.optRadius
          (fun x y : ↥W => nndist x.1 y.1) k) := by
  classical
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSopt⟩ :=
      Cslib.Algorithms.Lean.KCenter.exists_radius_eq_optRadius
        (fun x y : ↥W => nndist x.1 y.1) k
    rw [← hSopt, ← clusterCost_eq_cslib_radius hW S]
    refine optKCenter_le_clusterCost ?_ (by simpa using hScard)
    intro x hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.1 hx
    exact hy
  · obtain ⟨S, hSW, hScard, hSopt⟩ := exists_optKCenter k W
    rw [← hSopt]
    let f : ↥S ↪ ↥W :=
      ⟨fun x => ⟨x.1, hSW x.2⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥W → V) h)⟩
    let S' : Finset ↥W := S.attach.map f
    have hmap : S'.map (Function.Embedding.subtype (· ∈ W)) = S := by
      ext x
      simp only [S', f, Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨a, ha, ⟨b, hb, hEq⟩, hxa⟩
        have hba : b = a := congrArg Subtype.val hEq
        have hax : a = x := hxa
        exact hax ▸ hba ▸ hb
      · intro hx
        exact ⟨x, hSW hx, ⟨x, hx, rfl⟩, rfl⟩
    have hcard' : S'.card ≤ k := by
      simpa [S'] using hScard
    rw [← hmap, clusterCost_eq_cslib_radius hW S']
    exact withTopNNRealToENNReal.monotone
      (Cslib.Algorithms.Lean.KCenter.optRadius_le_radius hcard')

/-- Optimal $k$-center cost `Opt_k^U(W)` where centers may be chosen from an ambient finite space
`U` (possibly outside `W`), as used in Remark (Appendix C) and ambient-center lazy updates. -/
noncomputable def optKCenterAmbient (k : ℕ) (U W : Finset V) : ℝ≥0∞ :=
  (U.powerset.filter fun S => S.card ≤ k).inf fun S => clusterCost S W

theorem optKCenterAmbient_le_clusterCost {k : ℕ} {S U W : Finset V}
    (hSU : S ⊆ U) (hcard : S.card ≤ k) :
    optKCenterAmbient k U W ≤ clusterCost S W :=
  Finset.inf_le (f := fun T => clusterCost T W)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSU, hcard⟩)

theorem exists_optKCenterAmbient (k : ℕ) (U W : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ k ∧ clusterCost S W = optKCenterAmbient k U W := by
  have hne : (U.powerset.filter fun S => S.card ≤ k).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset U, Nat.zero_le k⟩⟩
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_inf _ hne (fun T => clusterCost T W)
  obtain ⟨hSU, hcard⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 hSU, hcard, hEq.symm⟩

theorem optKCenterAmbient_le_optKCenter {k : ℕ} {U W : Finset V} (hWU : W ⊆ U) :
    optKCenterAmbient k U W ≤ optKCenter k W := by
  obtain ⟨S, hSW, hcard, hEq⟩ := exists_optKCenter k W
  exact hEq ▸ optKCenterAmbient_le_clusterCost (hSW.trans hWU) hcard

/-- Lower and upper distance bounds `0 < dMin ≤ dMax` on all distinct pairs in `W`, giving aspect
ratio `Δ = dMax / dMin`. -/
structure HasBoundedDistances (W : Finset V) (dMin dMax : ℝ≥0) : Prop where
  /-- The minimum distance lower bound is strictly positive. -/
  dMin_pos : 0 < dMin
  /-- The minimum bound does not exceed the maximum bound. -/
  dMin_le_dMax : dMin ≤ dMax
  /-- Distinct points in `W` have distance at least `dMin`. -/
  dMin_le : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → dMin ≤ nndist x y
  /-- All pairs in `W` have distance at most `dMax`. -/
  le_dMax : ∀ x ∈ W, ∀ y ∈ W, nndist x y ≤ dMax

end MetricKCenter

section ThresholdAndBicriteria

/-- The $\lambda$-threshold graph `G_λ = (V, E_λ)` (`def:threshold-Graph`), where distinct points
`x, y` are adjacent iff `d(x, y) ≤ λ`. -/
def thresholdGraph (V : Type*) [PseudoMetricSpace V] (lam : ℝ≥0) : SimpleGraph V where
  Adj x y := x ≠ y ∧ nndist x y ≤ lam
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [nndist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {V : Type*} [PseudoMetricSpace V]

theorem thresholdGraph_adj_iff {lam : ℝ≥0} {x y : V} :
    (thresholdGraph V lam).Adj x y ↔ x ≠ y ∧ nndist x y ≤ lam :=
  Iff.rfl

theorem thresholdGraph_mono {lam₁ lam₂ : ℝ≥0} (h : lam₁ ≤ lam₂) :
    thresholdGraph V lam₁ ≤ thresholdGraph V lam₂ :=
  fun _ _ hadj => ⟨hadj.1, hadj.2.trans h⟩

/-- Bicriteria $(\alpha, \beta)$-approximation to metric $k$-center (Section 1.2):
`U ⊆ W`, `cl(U, W) ≤ α * Opt_k(W)`, and `|U| ≤ β * k`. -/
structure IsBicriteriaApprox (k : ℕ) (α β : ℝ≥0) (U W : Finset V) : Prop where
  /-- The bicriteria center set is contained in `W`. -/
  subset : U ⊆ W
  /-- The $k$-center cost is at most `α * Opt_k(W)`. -/
  cost_le : clusterCost U W ≤ (α : ℝ≥0∞) * optKCenter k W
  /-- The number of centers is at most `β * k`. -/
  card_le : (U.card : ℝ) ≤ (β : ℝ) * (k : ℝ)

end ThresholdAndBicriteria

section DynamicUpdates

/-- A single dynamic update on a point set: inserting or deleting a point. -/
inductive DynamicUpdate (V : Type*)
  /-- Insert a point `x` into the active point set. -/
  | insert (x : V)
  /-- Delete a point `x` from the active point set. -/
  | delete (x : V)
  deriving DecidableEq

/-- Apply a single insertion or deletion to a finite point set. -/
def applyUpdate {V : Type*} [DecidableEq V] (W : Finset V) : DynamicUpdate V → Finset V
  | .insert x => insert x W
  | .delete x => W.erase x

@[simp]
theorem applyUpdate_insert {V : Type*} [DecidableEq V] (W : Finset V) (x : V) :
    applyUpdate W (.insert x) = insert x W := by rfl

@[simp]
theorem applyUpdate_delete {V : Type*} [DecidableEq V] (W : Finset V) (x : V) :
    applyUpdate W (.delete x) = W.erase x := by rfl

/-- A dynamic update is valid on `W` if an inserted point is not already present and a deleted
point is currently present. -/
def ValidUpdate {V : Type*} (W : Finset V) : DynamicUpdate V → Prop
  | .insert x => x ∉ W
  | .delete x => x ∈ W

@[simp]
theorem validUpdate_insert_iff {V : Type*} (W : Finset V) (x : V) :
    ValidUpdate W (.insert x) ↔ x ∉ W := by rfl

@[simp]
theorem validUpdate_delete_iff {V : Type*} (W : Finset V) (x : V) :
    ValidUpdate W (.delete x) ↔ x ∈ W := by rfl

theorem card_symmDiff_applyUpdate {V : Type*} [DecidableEq V] {W : Finset V}
    {u : DynamicUpdate V} (hu : ValidUpdate W u) :
    (W ∆ applyUpdate W u).card = 1 := by
  cases u with
  | insert x =>
    have hx : x ∉ W := hu
    have hEq : W ∆ insert x W = {x} := by
      ext y
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]
    simp [applyUpdate, hEq]
  | delete x =>
    have hx : x ∈ W := hu
    have hEq : W ∆ W.erase x = {x} := by
      ext y
      simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]
    simp [applyUpdate, hEq]

/-- The active point set after applying the first `t` updates of `σ` starting from `W₀`. -/
def spaceAt {V : Type*} [DecidableEq V] (W₀ : Finset V) (σ : List (DynamicUpdate V)) (t : ℕ) :
    Finset V :=
  (σ.take t).foldl applyUpdate W₀

@[simp]
theorem spaceAt_zero {V : Type*} [DecidableEq V] (W₀ : Finset V) (σ : List (DynamicUpdate V)) :
    spaceAt W₀ σ 0 = W₀ := by
  simp [spaceAt]

theorem spaceAt_succ {V : Type*} [DecidableEq V] (W₀ : Finset V) (σ : List (DynamicUpdate V))
    {t : ℕ} (ht : t < σ.length) :
    spaceAt W₀ σ (t + 1) = applyUpdate (spaceAt W₀ σ t) σ[t] := by
  unfold spaceAt
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem spaceAt_cons {V : Type*} [DecidableEq V] (W₀ : Finset V)
    (u : DynamicUpdate V) (us : List (DynamicUpdate V)) (t : ℕ) :
    spaceAt W₀ (u :: us) (t + 1) = spaceAt (applyUpdate W₀ u) us t := by
  simp [spaceAt, List.take_succ_cons, List.foldl_cons]

theorem spaceAt_take {V : Type*} [DecidableEq V] (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) (m t : ℕ) :
    spaceAt W₀ (σ.take m) t = spaceAt W₀ σ (min t m) := by
  simp [spaceAt, List.take_take]

/-- Every update in `σ` is valid at the moment it is applied, starting from `W₀`. -/
def ValidUpdateSeq {V : Type*} [DecidableEq V] (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) : Prop :=
  ∀ (t : ℕ) (ht : t < σ.length), ValidUpdate (spaceAt W₀ σ t) σ[t]

theorem validUpdateSeq_iff {V : Type*} [DecidableEq V] (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) :
    ValidUpdateSeq W₀ σ ↔
      ∀ (t : ℕ) (ht : t < σ.length), ValidUpdate (spaceAt W₀ σ t) σ[t] :=
  Iff.rfl

/-- Extracting step-`t` update validity from `ValidUpdateSeq`. -/
theorem ValidUpdateSeq.valid_at {V : Type*} [DecidableEq V] {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} (h : ValidUpdateSeq W₀ σ) {t : ℕ} (ht : t < σ.length) :
    ValidUpdate (spaceAt W₀ σ t) σ[t] :=
  h t ht

/-- Dropping the first update of a valid update sequence yields a valid update sequence starting
from `applyUpdate W₀ u`. -/
theorem ValidUpdateSeq.tail {V : Type*} [DecidableEq V] {W₀ : Finset V}
    {u : DynamicUpdate V} {us : List (DynamicUpdate V)} (h : ValidUpdateSeq W₀ (u :: us)) :
    ValidUpdateSeq (applyUpdate W₀ u) us := by
  intro t ht
  have h1 := h (t + 1) (by simpa using ht)
  have hsp : spaceAt W₀ (u :: us) (t + 1) = spaceAt (applyUpdate W₀ u) us t := by
    simp [spaceAt, List.take_succ_cons, List.foldl_cons]
  rw [hsp] at h1
  simpa using h1

/-- The finite ground universe of all points in `W₀` or touched by `σ`. -/
def updateUniverse {V : Type*} [DecidableEq V] (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) : Finset V :=
  σ.foldl (fun acc u => match u with | .insert x => insert x acc | .delete x => insert x acc) W₀

theorem subset_updateUniverse_of_step {V : Type*} [DecidableEq V] (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) (t : ℕ) :
    spaceAt W₀ σ t ⊆ updateUniverse W₀ σ := by
  have hgen : ∀ (l : List (DynamicUpdate V)) (A B : Finset V), A ⊆ B →
      l.foldl applyUpdate A ⊆
        l.foldl (fun acc u => match u with | .insert x => insert x acc | .delete x => insert x acc)
          B := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons u rest ih =>
      intro A B hAB
      apply ih
      cases u with
      | insert x => exact Finset.insert_subset_insert x hAB
      | delete x => exact (Finset.erase_subset x A).trans (hAB.trans (Finset.subset_insert x B))
  have hmono : ∀ (l : List (DynamicUpdate V)) (B : Finset V),
      B ⊆ l.foldl
        (fun acc u => match u with | .insert x => insert x acc | .delete x => insert x acc) B := by
    intro l
    induction l with
    | nil => intro B; exact Finset.Subset.refl B
    | cons u rest ih =>
      intro B
      cases u with
      | insert x => exact (Finset.subset_insert x B).trans (ih _)
      | delete x => exact (Finset.subset_insert x B).trans (ih _)
  have hsplit : σ = σ.take t ++ σ.drop t := (List.take_append_drop t σ).symm
  rw [spaceAt, updateUniverse]
  conv_rhs => rw [hsplit, List.foldl_append]
  exact (hgen (σ.take t) W₀ W₀ (Finset.Subset.refl W₀)).trans (hmono (σ.drop t) _)

theorem updateUniverse_subset_of_forall {V : Type*} [DecidableEq V] {W₀ U : Finset V}
    {σ : List (DynamicUpdate V)} (hW₀ : W₀ ⊆ U)
    (hσ : ∀ u ∈ σ, match u with | .insert x => x ∈ U | .delete x => x ∈ U) :
    updateUniverse W₀ σ ⊆ U := by
  unfold updateUniverse
  induction σ generalizing W₀ with
  | nil => simpa using hW₀
  | cons u us ih =>
    simp only [List.foldl_cons]
    refine ih ?_ (fun v hv => hσ v (List.mem_cons_of_mem u hv))
    cases u with
    | insert x => exact Finset.insert_subset (hσ (.insert x) List.mem_cons_self) hW₀
    | delete x => exact Finset.insert_subset (hσ (.delete x) List.mem_cons_self) hW₀

end DynamicUpdates

section PartialCoverDiameter

variable {V : Type*} [PseudoMetricSpace V]

/-- Diameter `diam(C) = max_{x, y ∈ C} d(x, y)` of a finite point set in `ℝ≥0`
(equal to `0` when `|C| ≤ 1`). -/
noncomputable def finsetDiam (C : Finset V) : ℝ≥0 :=
  (C ×ˢ C).sup fun p => nndist p.1 p.2

theorem finsetDiam_le_iff {C : Finset V} {r : ℝ≥0} :
    finsetDiam C ≤ r ↔ ∀ x ∈ C, ∀ y ∈ C, nndist x y ≤ r := by
  simp only [finsetDiam, Finset.sup_le_iff, Finset.mem_product, Prod.forall, and_imp]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

theorem nndist_le_finsetDiam {C : Finset V} {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    nndist x y ≤ finsetDiam C :=
  finsetDiam_le_iff.1 le_rfl x hx y hy

theorem finsetDiam_mono {C₁ C₂ : Finset V} (h : C₁ ⊆ C₂) :
    finsetDiam C₁ ≤ finsetDiam C₂ :=
  finsetDiam_le_iff.2 fun _ hx _ hy => nndist_le_finsetDiam (h hx) (h hy)

@[simp]
theorem finsetDiam_empty : finsetDiam (∅ : Finset V) = 0 := by
  simp [finsetDiam]

@[simp]
theorem finsetDiam_singleton (x : V) : finsetDiam ({x} : Finset V) = 0 := by
  refine le_antisymm ?_ bot_le
  exact finsetDiam_le_iff.2 fun a ha b hb => by
    simp only [Finset.mem_singleton] at ha hb
    subst ha; subst hb; simp

/-- A family `C : Fin k → Finset V` of `k` pairwise disjoint subsets of `W` covering at least a
`β`-fraction of `W` (Section 3.3.1). -/
structure IsPartialCover (k : ℕ) (β : ℝ≥0) (W : Finset V) (C : Fin k → Finset V) : Prop where
  /-- Each cluster is a subset of `W`. -/
  subset : ∀ i : Fin k, C i ⊆ W
  /-- The clusters are pairwise disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (C i) (C j)
  /-- Together the clusters cover at least `β * |W|` points. -/
  cover_ge : (β : ℝ) * (W.card : ℝ) ≤ ∑ i : Fin k, ((C i).card : ℝ)

/-- Maximum diameter across a `k`-tuple of clusters. -/
noncomputable def familyMaxDiam {k : ℕ} (C : Fin k → Finset V) : ℝ≥0 :=
  Finset.univ.sup fun i => finsetDiam (C i)

theorem familyMaxDiam_le_iff {k : ℕ} {C : Fin k → Finset V} {r : ℝ≥0} :
    familyMaxDiam C ≤ r ↔ ∀ i : Fin k, finsetDiam (C i) ≤ r := by
  simp [familyMaxDiam]

/-- All pairwise distances realized within `W`, together with `0`. Every `familyMaxDiam C` for
clusters inside `W` belongs to this finite set. -/
noncomputable def pairDists (W : Finset V) : Finset ℝ≥0 := by
  classical
  exact insert 0 ((W ×ˢ W).image fun p => nndist p.1 p.2)

private theorem finsetDiam_mem_pairDists {C W : Finset V} (hCW : C ⊆ W) :
    finsetDiam C ∈ pairDists W := by
  classical
  by_cases hC : (C ×ˢ C).Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup (C ×ˢ C) hC fun q => nndist q.1 q.2
    have hEq : finsetDiam C = nndist p.1 p.2 := hmax
    rw [hEq, pairDists]
    exact Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨p, Finset.mem_product.2 ⟨hCW (Finset.mem_product.1 hp).1,
        hCW (Finset.mem_product.1 hp).2⟩, rfl⟩)
  · have hEq : finsetDiam C = 0 := by
      simp [finsetDiam, Finset.not_nonempty_iff_eq_empty.1 hC]
    rw [hEq, pairDists]
    exact Finset.mem_insert_self 0 _

private theorem familyMaxDiam_mem_pairDists {k : ℕ} {W : Finset V} {C : Fin k → Finset V}
    (hsub : ∀ i, C i ⊆ W) :
    familyMaxDiam C ∈ pairDists W := by
  classical
  by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
  · obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hk fun j => finsetDiam (C j)
    have hEq : familyMaxDiam C = finsetDiam (C i) := hmax
    rw [hEq]
    exact finsetDiam_mem_pairDists (hsub i)
  · have hEq : familyMaxDiam C = 0 := by
      simp [familyMaxDiam, Finset.not_nonempty_iff_eq_empty.1 hk]
    rw [hEq, pairDists]
    exact Finset.mem_insert_self 0 _

/-- Partial $k$-clustering diameter `\mu_k^\beta(W)` (Section 3.3.1): the minimum over all
`IsPartialCover k β W C` of `max_{i ∈ Fin k} diam(C i)`. Returns `0` in the degenerate case where
no valid partial cover exists. -/
noncomputable def muCover (k : ℕ) (β : ℝ≥0) (W : Finset V) : ℝ≥0 := by
  classical
  let valid : Finset ℝ≥0 :=
    (pairDists W).filter fun r => ∃ C : Fin k → Finset V,
      IsPartialCover k β W C ∧ familyMaxDiam C ≤ r
  exact if hne : valid.Nonempty then valid.min' hne else 0

omit [PseudoMetricSpace V] in
theorem exists_isPartialCover_of_pos {k : ℕ} {β : ℝ≥0} (hk : 1 ≤ k) (hβ : β ≤ 1) (W : Finset V) :
    ∃ C : Fin k → Finset V, IsPartialCover k β W C := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  refine ⟨fun i => if i = i0 then W else ∅, ?_, ?_, ?_⟩
  · intro i
    split_ifs <;> simp
  · intro i j hij
    by_cases hi : i = i0
    · subst hi
      simp [hij.symm]
    · simp [hi]
  · have hsum : (∑ i : Fin k, ((if i = i0 then W else ∅).card : ℝ)) = (W.card : ℝ) := by
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum]
    have hβ' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
    nlinarith [Nat.cast_nonneg (α := ℝ) W.card]

theorem muCover_le_familyMaxDiam {k : ℕ} {β : ℝ≥0} {W : Finset V} {C : Fin k → Finset V}
    (hC : IsPartialCover k β W C) :
    muCover k β W ≤ familyMaxDiam C := by
  classical
  let valid : Finset ℝ≥0 :=
    (pairDists W).filter fun r => ∃ C' : Fin k → Finset V,
      IsPartialCover k β W C' ∧ familyMaxDiam C' ≤ r
  have hmem : familyMaxDiam C ∈ valid :=
    Finset.mem_filter.2 ⟨familyMaxDiam_mem_pairDists hC.subset, ⟨C, hC, le_rfl⟩⟩
  have hne : valid.Nonempty := ⟨familyMaxDiam C, hmem⟩
  have hEq : muCover k β W = valid.min' hne := by
    simp [muCover, valid, hne]
  rw [hEq]
  exact Finset.min'_le valid (familyMaxDiam C) hmem

theorem exists_optimal_muCover {k : ℕ} {β : ℝ≥0} (hk : 1 ≤ k) (hβ : β ≤ 1) (W : Finset V) :
    ∃ C : Fin k → Finset V, IsPartialCover k β W C ∧ familyMaxDiam C = muCover k β W := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_isPartialCover_of_pos hk hβ W
  let valid : Finset ℝ≥0 :=
    (pairDists W).filter fun r => ∃ C' : Fin k → Finset V,
      IsPartialCover k β W C' ∧ familyMaxDiam C' ≤ r
  have hne : valid.Nonempty :=
    ⟨familyMaxDiam C₀,
      Finset.mem_filter.2 ⟨familyMaxDiam_mem_pairDists hC₀.subset, ⟨C₀, hC₀, le_rfl⟩⟩⟩
  have hEq : muCover k β W = valid.min' hne := by
    simp [muCover, valid, hne]
  have hmem : muCover k β W ∈ valid := hEq ▸ Finset.min'_mem valid hne
  obtain ⟨C, hC, hle⟩ := (Finset.mem_filter.1 hmem).2
  exact ⟨C, hC, le_antisymm hle (muCover_le_familyMaxDiam hC)⟩

theorem muCover_le_iff {k : ℕ} {β : ℝ≥0} (hk : 1 ≤ k) (hβ : β ≤ 1) {W : Finset V} {r : ℝ≥0} :
    muCover k β W ≤ r ↔
      ∃ C : Fin k → Finset V, IsPartialCover k β W C ∧ ∀ i : Fin k, finsetDiam (C i) ≤ r := by
  constructor
  · intro h
    obtain ⟨C, hC, hEq⟩ := exists_optimal_muCover hk hβ W
    exact ⟨C, hC, familyMaxDiam_le_iff.1 (hEq.le.trans h)⟩
  · rintro ⟨C, hC, hdiam⟩
    exact (muCover_le_familyMaxDiam hC).trans (familyMaxDiam_le_iff.2 hdiam)

end PartialCoverDiameter

end Papers.arxiv_2410_11470

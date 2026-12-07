module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v1, https://arxiv.org/abs/2407.05889v1, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Basic
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2407_05889.GreedyState

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Concentration of 1D Random Geometric Graphs Between Path Powers

This module establishes the sorted 1D deterministic geometry and concentration results for
one-dimensional random geometric graphs `SimpleGraph.geometricGraph` over `unitInterval`
(`main.tex`, line 133):

1. **Sorted 1D deterministic geometry**:
   - `Papers.arxiv_2407_05889.monotone_comp_sort`, `Papers.arxiv_2407_05889.comap_sort_adj_iff`,
     `Papers.arxiv_2407_05889.hasLeftUmbrella_geometricGraph_comap_sort`: sorting vertices by
     their `unitInterval` coordinates equips `(geometricGraph Ψ r).comap (Tuple.sort Ψ)` with the
     left-umbrella property (`HasLeftUmbrella`).
   - `Papers.arxiv_2407_05889.graphPower_le_geometricGraph_comap_sort_of_grid` and
     `Papers.arxiv_2407_05889.geometricGraph_comap_sort_le_graphPower_of_grid`: deterministic
     interval-grid criteria sandwiching `(geometricGraph Ψ r).comap (Tuple.sort Ψ)` between path
     powers.
   - `Papers.arxiv_2407_05889.coe_ceil_le_effectiveMinDegree_iff_real`: equivalence between
     `(⌈t⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G` and `min t deg_G ≤ deg_H` for positive real `t`.
2. **Unit-interval Chernoff and grid concentration tools**:
   - `Papers.arxiv_2407_05889.prob_card_pred_le`, `Papers.arxiv_2407_05889.prob_card_pred_ge`,
     `Papers.arxiv_2407_05889.rgg_lowerGrid_Ioo_bad_exists`,
     `Papers.arxiv_2407_05889.rgg_upperGrid_Icc_bad_exists`, and asymptotic helper lemmas.
3. **Concentration (`main.tex:133`)**:
   - `Papers.arxiv_2407_05889.rgg_graphPower_sandwich_aas` and
     `Papers.arxiv_2407_05889.rgg_graphPower_sandwich_measure_aas`: for every `ε > 0`, there exists
     `C > 0` such that whenever `r n ≥ C * log n / n`, a.a.s.
     `(pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤ (geometricGraph Ψ (r n)).comap perm ≤
     (pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊` (where `perm := Tuple.sort Ψ`).

## Main declarations

* `Papers.arxiv_2407_05889.monotone_comp_sort`, `Papers.arxiv_2407_05889.comap_sort_adj_iff`,
  `Papers.arxiv_2407_05889.hasLeftUmbrella_geometricGraph_comap_sort`,
  `Papers.arxiv_2407_05889.card_filter_lt_eq_val`,
  `Papers.arxiv_2407_05889.card_filter_gt_sub_le`,
  `Papers.arxiv_2407_05889.graphPower_le_geometricGraph_comap_sort_of_grid`,
  `Papers.arxiv_2407_05889.geometricGraph_comap_sort_le_graphPower_of_grid`,
  `Papers.arxiv_2407_05889.coe_ceil_le_effectiveMinDegree_iff_real`.
* `Papers.arxiv_2407_05889.measurableSet_card_filter_pred_le`,
  `Papers.arxiv_2407_05889.measurableSet_le_card_filter_pred`,
  `Papers.arxiv_2407_05889.unitInterval_real_Ioo_eq`,
  `Papers.arxiv_2407_05889.unitInterval_real_Icc_eq`,
  `Papers.arxiv_2407_05889.unitInterval_real_Ico_eq`,
  `Papers.arxiv_2407_05889.unitInterval_real_Ioc_eq`,
  `Papers.arxiv_2407_05889.prob_card_pred_le`, `Papers.arxiv_2407_05889.prob_card_pred_ge`,
  `Papers.arxiv_2407_05889.tendsto_exp_neg_mul_zero`,
  `Papers.arxiv_2407_05889.tendsto_measureReal_one_of_bad`,
  `Papers.arxiv_2407_05889.rgg_lowerGrid_Ioo_bad_exists`,
  `Papers.arxiv_2407_05889.rgg_upperGrid_Icc_bad_exists`.
* `Papers.arxiv_2407_05889.rgg_graphPower_sandwich_aas`,
  `Papers.arxiv_2407_05889.rgg_graphPower_sandwich_measure_aas`.

## Source correspondence

* `main.tex`, lines 130–133.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ENNReal

namespace Papers.arxiv_2407_05889

section Geometry

open SimpleGraph

/-! ### 1. Sorted 1D Deterministic Geometry -/

/-- The coordinate tuple `Ψ ∘ Tuple.sort Ψ` is monotone on `Fin n`. -/
lemma monotone_comp_sort {n : ℕ} (Ψ : Fin n → I) :
    Monotone (fun i : Fin n ↦ (Ψ (Tuple.sort Ψ i) : ℝ)) :=
  fun _ _ hij ↦ Subtype.coe_le_coe.mpr (Tuple.monotone_sort Ψ hij)

/-- Sorted adjacency characterization for `(geometricGraph Ψ r).comap (Tuple.sort Ψ)`. -/
lemma comap_sort_adj_iff {n : ℕ} (Ψ : Fin n → I) (r : ℝ) {i j : Fin n} (hij : i < j) :
    ((geometricGraph Ψ r).comap (Tuple.sort Ψ)).Adj i j ↔
      (Ψ (Tuple.sort Ψ j) : ℝ) - (Ψ (Tuple.sort Ψ i) : ℝ) ≤ r := by
  rw [comap_adj, geometricGraph_adj, Subtype.dist_eq, Real.dist_eq]
  have hle : (Ψ (Tuple.sort Ψ i) : ℝ) ≤ (Ψ (Tuple.sort Ψ j) : ℝ) :=
    monotone_comp_sort Ψ hij.le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact and_iff_right ((Tuple.sort Ψ).injective.ne hij.ne)

/-- Sorting `Fin n` by `Tuple.sort Ψ` gives `(geometricGraph Ψ r).comap (Tuple.sort Ψ)` the
left-umbrella property (`HasLeftUmbrella`). -/
theorem hasLeftUmbrella_geometricGraph_comap_sort {n : ℕ} (Ψ : Fin n → I) (r : ℝ) :
    HasLeftUmbrella ((geometricGraph Ψ r).comap (Tuple.sort Ψ)) := by
  rw [hasLeftUmbrella_iff]
  intro w i z hwi hiz hwz
  rw [comap_sort_adj_iff Ψ r (hwi.trans hiz)] at hwz
  rw [comap_sort_adj_iff Ψ r hwi]
  have hiz_le : (Ψ (Tuple.sort Ψ i) : ℝ) ≤ (Ψ (Tuple.sort Ψ z) : ℝ) :=
    monotone_comp_sort Ψ hiz.le
  linarith

/-- Cardinality of `{w : Fin n | w < i}` is `i.val`. -/
lemma card_filter_lt_eq_val {n : ℕ} (i : Fin n) :
    #{w : Fin n | w < i} = i.val := by
  have hle : #{w : Fin n | w < i} = Fintype.card (Fin i.val) := by
    refine Finset.card_bij (fun w hw ↦ ⟨w.val, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, j.isLt.trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr j.isLt⟩, rfl⟩)
  simpa using hle

/-- Cardinality of `{m : Fin n | n - ℓ < m.val}` is `ℓ - 1` when `1 ≤ ℓ ≤ n`. -/
lemma card_filter_gt_sub_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : ℓ ≤ n) :
    #{m : Fin n | n - ℓ < m.val} = ℓ - 1 := by
  have hle : #{m : Fin n | n - ℓ < m.val} = Fintype.card (Fin (ℓ - 1)) := by
    refine Finset.card_bij (fun m hm ↦ ⟨m.val - (n - ℓ + 1), by
      have hm1 := (Finset.mem_filter.mp hm).2
      have hm2 := m.isLt
      omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        rw [Finset.mem_filter] at ha hb
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j _ ↦ ⟨⟨n - ℓ + 1 + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
  simpa using hle

private lemma card_filter_Ioo_le_sub_sub_one {n : ℕ} (Ψ : Fin n → I) {i j : Fin n}
    {a b : ℝ} (ha : (Ψ (Tuple.sort Ψ i) : ℝ) ≤ a) (hb : b ≤ (Ψ (Tuple.sort Ψ j) : ℝ)) :
    #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioo a b} ≤ j.val - i.val - 1 := by
  have hle : #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioo a b} ≤ #(Finset.Ioo i.val j.val) := by
    refine Finset.card_le_card_of_injOn (fun m ↦ ((Tuple.sort Ψ).symm m).val)
      (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_)
    · rw [mem_coe, mem_filter] at hm
      set m' : Fin n := (Tuple.sort Ψ).symm m
      have hxm : (Ψ m : ℝ) = (Ψ (Tuple.sort Ψ m') : ℝ) := by simp [m']
      have hi_lt : i < m' := by
        by_contra! hle
        have h1 : (Ψ (Tuple.sort Ψ m') : ℝ) ≤ (Ψ (Tuple.sort Ψ i) : ℝ) :=
          monotone_comp_sort Ψ hle
        linarith [hm.2.1]
      have hm_lt : m' < j := by
        by_contra! hle
        have h1 : (Ψ (Tuple.sort Ψ j) : ℝ) ≤ (Ψ (Tuple.sort Ψ m') : ℝ) :=
          monotone_comp_sort Ψ hle
        linarith [hm.2.2]
      exact mem_coe.mpr (Finset.mem_Ioo.mpr ⟨hi_lt, hm_lt⟩)
    · exact (Tuple.sort Ψ).symm.injective (Fin.ext h)
  rwa [Nat.card_Ioo] at hle

private lemma sub_add_one_le_card_filter_Icc {n : ℕ} (Ψ : Fin n → I) {i j : Fin n}
    {a b : ℝ} (ha : a ≤ (Ψ (Tuple.sort Ψ i) : ℝ)) (hb : (Ψ (Tuple.sort Ψ j) : ℝ) ≤ b) :
    j.val + 1 - i.val ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} := by
  have hle : #(Finset.Icc i j) ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} := by
    refine Finset.card_le_card_of_injOn (fun m' ↦ Tuple.sort Ψ m')
      (fun m' hm' ↦ ?_) (fun m₁ _ m₂ _ h ↦ (Tuple.sort Ψ).injective h)
    rw [mem_coe, Finset.mem_Icc] at hm'
    have h1 := monotone_comp_sort Ψ hm'.1
    have h2 := monotone_comp_sort Ψ hm'.2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨ha.trans h1, h2.trans hb⟩⟩)
  rwa [Fin.card_Icc] at hle

/-- Deterministic interval-grid criterion for
`(pathGraph n).graphPower k₁ ≤ G.comap (Tuple.sort Ψ)`: if every open grid interval
`(t * η, t * η + L) ⊆ (0, 1]` with `1 ≤ t` and `η + L ≤ r` contains at least `k₁` sampled
points, then every pair at index distance `≤ k₁` is adjacent. -/
theorem graphPower_le_geometricGraph_comap_sort_of_grid {n k₁ : ℕ} (Ψ : Fin n → I)
    {r η L : ℝ} (hη : 0 < η) (hsum : η + L ≤ r)
    (hgrid : ∀ t : ℕ, 1 ≤ t → (t : ℝ) * η + L ≤ 1 →
      k₁ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioo ((t : ℝ) * η) ((t : ℝ) * η + L)}) :
    (pathGraph n).graphPower k₁ ≤ (geometricGraph Ψ r).comap (Tuple.sort Ψ) := by
  intro i j hij
  rw [graphPower_pathGraph_adj] at hij
  rcases hij with ⟨hne, hdist⟩
  wlog hij_lt : i < j generalizing i j
  · have hji_lt : j < i := lt_of_le_of_ne (not_lt.mp hij_lt) hne.symm
    exact (this hne.symm (by omega) hji_lt).symm
  rw [comap_sort_adj_iff Ψ r hij_lt]
  by_contra! hgt
  set xi : ℝ := (Ψ (Tuple.sort Ψ i) : ℝ)
  set xj : ℝ := (Ψ (Tuple.sort Ψ j) : ℝ)
  have hxi0 : 0 ≤ xi := (Ψ (Tuple.sort Ψ i)).2.1
  have hxj1 : xj ≤ 1 := (Ψ (Tuple.sort Ψ j)).2.2
  set t : ℕ := ⌊xi / η⌋₊ + 1
  have ht1 : 1 ≤ t := Nat.le_add_left 1 _
  have hti : xi < (t : ℝ) * η := by
    have hlt := Nat.lt_floor_add_one (xi / η)
    push_cast [t]
    exact (div_lt_iff₀ hη).mp hlt
  have hti_ub : (t : ℝ) * η ≤ xi + η := by
    have hfl := Nat.floor_le (div_nonneg hxi0 hη.le)
    push_cast [t]
    nlinarith [(le_div_iff₀ hη).mp hfl]
  have htb_lt : (t : ℝ) * η + L < xj := by linarith
  have htb1 : (t : ℝ) * η + L ≤ 1 := htb_lt.le.trans hxj1
  have hcnt := hgrid t ht1 htb1
  have hle_sub := card_filter_Ioo_le_sub_sub_one Ψ hti.le htb_lt.le
  have hi_lt_j : i.val < j.val := hij_lt
  omega

/-- Deterministic interval-grid criterion for
`G.comap (Tuple.sort Ψ) ≤ (pathGraph n).graphPower k₂`: if every closed grid interval
`[t * η, t * η + L] ⊆ [0, 1]` and `[1 - L, 1]` (with `r + η ≤ L < 1`) contains at most `k₂ + 1`
sampled points, then every edge spans index distance `≤ k₂`. -/
theorem geometricGraph_comap_sort_le_graphPower_of_grid {n k₂ : ℕ} (Ψ : Fin n → I)
    {r η L : ℝ} (hη : 0 < η) (hL_ge : r + η ≤ L)
    (hgrid : ∀ t : ℕ, (t : ℝ) * η + L ≤ 1 →
      #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc ((t : ℝ) * η) ((t : ℝ) * η + L)} ≤ k₂ + 1)
    (hright : #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 - L) 1} ≤ k₂ + 1) :
    (geometricGraph Ψ r).comap (Tuple.sort Ψ) ≤ (pathGraph n).graphPower k₂ := by
  intro i j hij
  have hne : i ≠ j := ((geometricGraph Ψ r).comap (Tuple.sort Ψ)).ne_of_adj hij
  wlog hij_lt : i < j generalizing i j
  · have hji_lt : j < i := lt_of_le_of_ne (not_lt.mp hij_lt) hne.symm
    exact (this hij.symm hne.symm hji_lt).symm
  rw [comap_sort_adj_iff Ψ r hij_lt] at hij
  rw [graphPower_pathGraph_adj]
  refine ⟨hne, ?_⟩
  set xi : ℝ := (Ψ (Tuple.sort Ψ i) : ℝ)
  set xj : ℝ := (Ψ (Tuple.sort Ψ j) : ℝ)
  have hxi0 : 0 ≤ xi := (Ψ (Tuple.sort Ψ i)).2.1
  have hxj1 : xj ≤ 1 := (Ψ (Tuple.sort Ψ j)).2.2
  set t : ℕ := ⌊xi / η⌋₊
  have hti_lo : (t : ℝ) * η ≤ xi := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hxi0 hη.le))
  have hti_hi : xi < (t : ℝ) * η + η := by
    have hlt := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (xi / η))
    dsimp [t]
    linarith
  have hcard : j.val + 1 - i.val ≤ k₂ + 1 := by
    by_cases ht1 : (t : ℝ) * η + L ≤ 1
    · have hxj_ub : xj ≤ (t : ℝ) * η + L := by linarith
      exact (sub_add_one_le_card_filter_Icc Ψ hti_lo hxj_ub).trans (hgrid t ht1)
    · have hxi_lb : 1 - L ≤ xi := by linarith
      exact (sub_add_one_le_card_filter_Icc Ψ hxi_lb hxj1).trans hright
  have hi_lt_j : i.val < j.val := hij_lt
  omega

/-- Real-threshold equivalence for `effectiveMinDegree`: for `0 < t`,
`(⌈t⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G` holds iff `H ≤ G` and every vertex `v` satisfies
`min t (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard`. -/
theorem coe_ceil_le_effectiveMinDegree_iff_real {V : Type*} [Finite V]
    (H G : SimpleGraph V) {t : ℝ} (ht : 0 < t) :
    (⌈t⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G ↔
      H ≤ G ∧ ∀ v : V, min t ((G.neighborSet v).ncard : ℝ) ≤ ((H.neighborSet v).ncard : ℝ) := by
  rw [coe_le_effectiveMinDegree_iff_of_pos (Nat.ceil_pos.mpr ht), hasEffectiveMinDegree_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  constructor
  · intro h
    rcases le_total ⌈t⌉₊ (G.neighborSet v).ncard with h1 | h1
    · rw [min_eq_left h1] at h
      exact min_le_of_left_le ((Nat.le_ceil t).trans (Nat.cast_le.mpr h))
    · rw [min_eq_right h1] at h
      exact min_le_of_right_le (Nat.cast_le.mpr h)
  · intro h
    rcases min_le_iff.mp h with h1 | h1
    · exact (min_le_left _ _).trans (Nat.ceil_le.mpr h1)
    · exact (min_le_right _ _).trans (Nat.cast_le.mp h1)

end Geometry

/-! ### 2. Unit-Interval Probability Helpers and Asymptotics -/

private lemma measurable_card_filter_pred_unit {n : ℕ} (p : I → Prop) [DecidablePred p]
    (hp : MeasurableSet {x : I | p x}) :
    Measurable fun Ψ : Fin n → I ↦ (#{i : Fin n | p (Ψ i)} : ℝ) := by
  have hsum : (fun Ψ : Fin n → I ↦ (#{i : Fin n | p (Ψ i)} : ℝ)) =
      fun Ψ ↦ ∑ i : Fin n, if p (Ψ i) then (1 : ℝ) else 0 := by
    funext Ψ; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (hp.preimage (measurable_pi_apply i)) measurable_const measurable_const

/-- Measurability of the lower-tail point-count event on `unitInterval`. -/
lemma measurableSet_card_filter_pred_le {n : ℕ} (p : I → Prop) [DecidablePred p]
    (hp : MeasurableSet {x : I | p x}) (B : ℝ) :
    MeasurableSet {Ψ : Fin n → I | (#{i : Fin n | p (Ψ i)} : ℝ) ≤ B} :=
  measurableSet_le (measurable_card_filter_pred_unit p hp) measurable_const

/-- Measurability of the upper-tail point-count event on `unitInterval`. -/
lemma measurableSet_le_card_filter_pred {n : ℕ} (p : I → Prop) [DecidablePred p]
    (hp : MeasurableSet {x : I | p x}) (B : ℝ) :
    MeasurableSet {Ψ : Fin n → I | B ≤ (#{i : Fin n | p (Ψ i)} : ℝ)} :=
  measurableSet_le measurable_const (measurable_card_filter_pred_unit p hp)

/-- Real volume of an open subinterval of `unitInterval`. -/
lemma unitInterval_real_Ioo_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure I).real {x : I | (x : ℝ) ∈ Set.Ioo a b} = b - a := by
  let a' : I := ⟨a, ha, hab.trans hb⟩
  let b' : I := ⟨b, ha.trans hab, hb⟩
  have hset : {x : I | (x : ℝ) ∈ Set.Ioo a b} = Set.Ioo a' b' := rfl
  rw [hset, measureReal_def, unitInterval.volume_Ioo]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

/-- Real volume of a closed subinterval of `unitInterval`. -/
lemma unitInterval_real_Icc_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure I).real {x : I | (x : ℝ) ∈ Set.Icc a b} = b - a := by
  let a' : I := ⟨a, ha, hab.trans hb⟩
  let b' : I := ⟨b, ha.trans hab, hb⟩
  have hset : {x : I | (x : ℝ) ∈ Set.Icc a b} = Set.Icc a' b' := rfl
  rw [hset, measureReal_def, unitInterval.volume_Icc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

/-- Real volume of a left-closed, right-open subinterval of `unitInterval`. -/
lemma unitInterval_real_Ico_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure I).real {x : I | (x : ℝ) ∈ Set.Ico a b} = b - a := by
  let a' : I := ⟨a, ha, hab.trans hb⟩
  let b' : I := ⟨b, ha.trans hab, hb⟩
  have hset : {x : I | (x : ℝ) ∈ Set.Ico a b} = Set.Ico a' b' := rfl
  rw [hset, measureReal_def, unitInterval.volume_Ico]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

/-- Real volume of a left-open, right-closed subinterval of `unitInterval`. -/
lemma unitInterval_real_Ioc_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure I).real {x : I | (x : ℝ) ∈ Set.Ioc a b} = b - a := by
  let a' : I := ⟨a, ha, hab.trans hb⟩
  let b' : I := ⟨b, ha.trans hab, hb⟩
  have hset : {x : I | (x : ℝ) ∈ Set.Ioc a b} = Set.Ioc a' b' := rfl
  rw [hset, measureReal_def, unitInterval.volume_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

/-- Predicate-indexed Chernoff lower tail on `uniformSampleMeasure (Fin n) (volume : Measure I)`. -/
lemma prob_card_pred_le {n : ℕ} (p : I → Prop) [DecidablePred p]
    (hp : MeasurableSet {x : I | p x}) {δ : ℝ} (hδ : 0 ≤ δ) :
    (uniformSampleMeasure (Fin n) (volume : Measure I)).real
      {Ψ : Fin n → I | (#{i : Fin n | p (Ψ i)} : ℝ) ≤
        (1 - δ) * (n * (volume : Measure I).real {x : I | p x})} ≤
      Real.exp (-(n * (volume : Measure I).real {x : I | p x}) * δ ^ 2 / 2) := by
  have h := measureReal_card_filter_mem_le_one_sub_mul_le_exp (ι := Fin n) (volume : Measure I)
    (s := {x : I | p x}) (hs := hp) hδ
  simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using h

/-- Predicate-indexed Chernoff upper tail on `uniformSampleMeasure (Fin n) (volume : Measure I)`. -/
lemma prob_card_pred_ge {n : ℕ} (p : I → Prop) [DecidablePred p]
    (hp : MeasurableSet {x : I | p x}) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformSampleMeasure (Fin n) (volume : Measure I)).real
      {Ψ : Fin n → I | (1 + δ) * (n * (volume : Measure I).real {x : I | p x}) ≤
        (#{i : Fin n | p (Ψ i)} : ℝ)} ≤
      Real.exp (-(n * (volume : Measure I).real {x : I | p x}) * δ ^ 2 / 3) := by
  have h := measureReal_card_filter_mem_ge_one_add_mul_le_exp_div_three (ι := Fin n)
    (volume : Measure I) (s := {x : I | p x}) (hs := hp) hδ0 hδ1
  simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using h

private lemma tendsto_grid_bound_zero (c₁ c₂ C : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hC1 : 1 ≤ c₁ * C) (hC2 : 2 ≤ c₂ * C) (r : ℕ → ℝ)
    (hr : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) :
    Filter.Tendsto (fun n : ℕ ↦ ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n))
      Filter.atTop (nhds 0) := by
  have hC : 0 < C := by nlinarith
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hn1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hupper : ∀ᶠ n : ℕ in Filter.atTop,
      ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n) ≤ 3 / (n : ℝ) := by
    filter_upwards [hr, hlog1, hn1] with n hrn hln hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnr : C * Real.log n ≤ n * r n := by
      have := mul_le_mul_of_nonneg_left hrn hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hr_pos : 0 < r n := lt_of_lt_of_le (by positivity) hrn
    have hfl_le : (⌊1 / (c₁ * r n)⌋₊ : ℝ) ≤ n := by
      refine (Nat.floor_le (by positivity)).trans ?_
      have h1_le : 1 ≤ c₁ * (n * r n) := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_le : Real.exp (-c₂ * n * r n) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      have h2log : 2 * Real.log n ≤ c₂ * n * r n := by nlinarith
      calc
        Real.exp (-c₂ * n * r n) ≤ Real.exp (-(2 * Real.log n)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp ((2 : ℕ) * Real.log n))⁻¹ := by rw [Real.exp_neg]; norm_num
        _ = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.exp_nat_mul, Real.exp_log hn_pos]
    calc
      ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n)
        ≤ (3 * (n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by
          have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
      _ = 3 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hupper
  exact Filter.Eventually.of_forall fun n ↦ mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Exponential decay `Real.exp (-c * n * r n) → 0` whenever `r n ≥ C * Real.log n / n` with
`c > 0`, `C > 0`. -/
lemma tendsto_exp_neg_mul_zero (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (r : ℕ → ℝ)
    (hr : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * n * r n)) Filter.atTop (nhds 0) := by
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hn1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hupper : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-c * n * r n) ≤ Real.exp (-(c * C) * Real.log n) := by
    filter_upwards [hr, hlog1, hn1] with n hrn _ hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnr : C * Real.log n ≤ n * r n := by
      have := mul_le_mul_of_nonneg_left hrn hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * C) * Real.log n))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hupper
  exact Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le

/-- Derives `Measure.real (good n) → 1` from a measurable bad event `(bad n)ᶜ ⊆ good n` with
`Measure.real (bad n) → 0`. -/
lemma tendsto_measureReal_one_of_bad {good bad : ∀ n : ℕ, Set (Fin n → I)}
    (hmeas : ∀ᶠ n in Filter.atTop, MeasurableSet (bad n))
    (hsub : ∀ᶠ n in Filter.atTop, (bad n)ᶜ ⊆ good n)
    (hzero : Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (good n))
      Filter.atTop (nhds 1) := by
  have hlo : ∀ᶠ n : ℕ in Filter.atTop,
      1 - (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n) ≤
        (uniformSampleMeasure (Fin n) (volume : Measure I)).real (good n) := by
    filter_upwards [hmeas, hsub] with n hm hs
    rw [← probReal_compl_eq_one_sub hm]
    exact measureReal_mono hs
  have hhi : ∀ᶠ n : ℕ in Filter.atTop,
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real (good n) ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ measureReal_le_one
  have hlim1 : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds hlo hhi

private lemma tendsto_measure_one_of_tendsto_measureReal {S : ∀ n : ℕ, Set (Fin n → I)}
    (h : Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (S n))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n : ℕ ↦ uniformSampleMeasure (Fin n) (volume : Measure I) (S n))
      Filter.atTop (nhds (1 : ℝ≥0∞)) := by
  have heq : (fun n : ℕ ↦ uniformSampleMeasure (Fin n) (volume : Measure I) (S n)) =
      fun n ↦ ENNReal.ofReal
        ((uniformSampleMeasure (Fin n) (volume : Measure I)).real (S n)) := by
    funext n
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq]
  have hcomp : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal
        ((uniformSampleMeasure (Fin n) (volume : Measure I)).real (S n)))
      Filter.atTop (nhds (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h
  simpa using hcomp

/-! ### 3. Generic Grid Concentration & Path-Power Sandwich (`main.tex:133`) -/

/-- Generic lower-tail open-interval grid concentration theorem: given step factor `c₁`, length
factor `L_fac`, tolerance `δ`, and `C` satisfying `1 ≤ c₁ * C` and `2 ≤ (L_fac * δ^2 / 2) * C`,
there exists a measurable bad event sequence with probability tending to `0` outside which every
open grid interval `(t * c₁ * r n, t * c₁ * r n + L_fac * r n) ⊆ (0, 1]` holds more than
`(1 - δ) * n * L_fac * r n` sampled points. -/
theorem rgg_lowerGrid_Ioo_bad_exists {c₁ L_fac δ C : ℝ} (hc₁ : 0 < c₁) (hL : 0 < L_fac)
    (hδ : 0 ≤ δ) (hC1 : 1 ≤ c₁ * C) (hC2 : 2 ≤ (L_fac * δ ^ 2 / 2) * C)
    (r : ℕ → ℝ) (hr : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) :
    ∃ bad : ∀ n : ℕ, Set (Fin n → I),
      (∀ n : ℕ, MeasurableSet (bad n)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
        Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, ∀ Ψ ∉ bad n, 0 < r n → L_fac * r n ≤ 1 →
        ∀ t : ℕ, 1 ≤ t → (t : ℝ) * (c₁ * r n) + L_fac * r n ≤ 1 →
          (1 - δ) * (n * (L_fac * r n)) <
            (#{i : Fin n | (Ψ i : ℝ) ∈
              Set.Ioo ((t : ℝ) * (c₁ * r n)) ((t : ℝ) * (c₁ * r n) + L_fac * r n)} : ℝ)) := by
  let c₂ : ℝ := L_fac * δ ^ 2 / 2
  have hc₂ : 0 < c₂ := by
    have hC : 0 < C := by nlinarith
    by_contra! hle
    have hmul : c₂ * C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hC.le
    dsimp [c₂] at hmul
    linarith
  let T (n : ℕ) : Finset ℕ := (Finset.Icc 1 ⌊1 / (c₁ * r n)⌋₊).filter
    fun t : ℕ ↦ (t : ℝ) * (c₁ * r n) + L_fac * r n ≤ 1
  let B (n t : ℕ) : Set (Fin n → I) :=
    {Ψ | (#{i : Fin n | (Ψ i : ℝ) ∈
      Set.Ioo ((t : ℝ) * (c₁ * r n)) ((t : ℝ) * (c₁ * r n) + L_fac * r n)} : ℝ) ≤
      (1 - δ) * (n * (L_fac * r n))}
  let bad (n : ℕ) : Set (Fin n → I) :=
    if 0 < r n ∧ L_fac * r n ≤ 1 then ⋃ t ∈ T n, B n t else ∅
  refine ⟨bad, ?_, ?_, ?_⟩
  · intro n
    dsimp only [bad]; split_ifs
    · refine Finset.measurableSet_biUnion (T n) fun t _ ↦ ?_
      exact measurableSet_card_filter_pred_le _
        (measurableSet_Ioo.preimage measurable_subtype_coe) _
    · exact MeasurableSet.empty
  · have hupper : ∀ n : ℕ,
        (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n) ≤
          ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n) := fun n ↦ by
      dsimp only [bad]; split_ifs with h
      · have hbi : (uniformSampleMeasure (Fin n) (volume : Measure I)).real (⋃ t ∈ T n, B n t) ≤
            ∑ t ∈ T n, (uniformSampleMeasure (Fin n) (volume : Measure I)).real (B n t) :=
          measureReal_biUnion_finset_le (T n) (B n)
        have hterm : ∀ t ∈ T n, (uniformSampleMeasure (Fin n) (volume : Measure I)).real (B n t) ≤
            Real.exp (-c₂ * n * r n) := fun t ht ↦ by
          have ht_ub : (t : ℝ) * (c₁ * r n) + L_fac * r n ≤ 1 := (Finset.mem_filter.mp ht).2
          let p : I → Prop := fun x ↦
            (x : ℝ) ∈ Set.Ioo ((t : ℝ) * (c₁ * r n)) ((t : ℝ) * (c₁ * r n) + L_fac * r n)
          have hp : MeasurableSet {x : I | p x} :=
            measurableSet_Ioo.preimage measurable_subtype_coe
          have hvol : (volume : Measure I).real {x : I | p x} = L_fac * r n := by
            have h0 : 0 ≤ (t : ℝ) * (c₁ * r n) := mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg hc₁.le h.1.le)
            have hle : (t : ℝ) * (c₁ * r n) ≤ (t : ℝ) * (c₁ * r n) + L_fac * r n :=
              le_add_of_nonneg_right (mul_nonneg hL.le h.1.le)
            simpa [p, add_sub_cancel_left] using unitInterval_real_Ioo_eq h0 hle ht_ub
          have hch := prob_card_pred_le (n := n) p hp hδ
          rw [hvol] at hch
          have hexp : Real.exp (-(n * (L_fac * r n)) * δ ^ 2 / 2) =
              Real.exp (-c₂ * n * r n) := by congr 1; dsimp [c₂]; ring
          rwa [hexp] at hch
        have hcard : ((T n).card : ℝ) ≤ (⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2 := by
          have h1 : (T n).card ≤ ⌊1 / (c₁ * r n)⌋₊ :=
            (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
          have h2 : ((T n).card : ℝ) ≤ ⌊1 / (c₁ * r n)⌋₊ := by exact_mod_cast h1
          linarith
        calc
          (uniformSampleMeasure (Fin n) (volume : Measure I)).real (⋃ t ∈ T n, B n t)
            ≤ ∑ _t ∈ T n, Real.exp (-c₂ * n * r n) := hbi.trans (Finset.sum_le_sum hterm)
          _ = ((T n).card : ℝ) * Real.exp (-c₂ * n * r n) := by simp
          _ ≤ ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n) :=
              mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      · rw [measureReal_empty]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_grid_bound_zero c₁ c₂ C hc₁ hc₂ hC1 hC2 r hr)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall hupper)
  · intro n Ψ hΨ hr_pos hL1 t ht1 htub
    simp only [bad, B, hr_pos, hL1, and_self, ↓reduceIte, Set.mem_iUnion, exists_prop,
      Set.mem_ofPred_eq, not_exists, not_and, not_le] at hΨ
    have htm : t ≤ ⌊1 / (c₁ * r n)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (mul_pos hc₁ hr_pos)]
      nlinarith [mul_pos hL hr_pos]
    exact hΨ t (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htm⟩, htub⟩)

/-- Generic upper-tail closed-interval grid concentration theorem: given step factor `c₁`, length
factor `L_fac`, tolerance `δ ∈ [0, 1]`, and `C` satisfying `1 ≤ c₁ * C` and
`2 ≤ (L_fac * δ^2 / 3) * C`, there exists a measurable bad event sequence with probability tending
to `0` outside which every closed grid interval `[t * c₁ * r n, t * c₁ * r n + L_fac * r n]` and
`[1 - L_fac * r n, 1]` holds fewer than `(1 + δ) * n * L_fac * r n` sampled points. -/
theorem rgg_upperGrid_Icc_bad_exists {c₁ L_fac δ C : ℝ} (hc₁ : 0 < c₁) (hL : 0 < L_fac)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC1 : 1 ≤ c₁ * C) (hC2 : 2 ≤ (L_fac * δ ^ 2 / 3) * C)
    (r : ℕ → ℝ) (hr : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) :
    ∃ bad : ∀ n : ℕ, Set (Fin n → I),
      (∀ n : ℕ, MeasurableSet (bad n)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
        Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, ∀ Ψ ∉ bad n, 0 < r n → L_fac * r n ≤ 1 →
        (∀ t : ℕ, (t : ℝ) * (c₁ * r n) + L_fac * r n ≤ 1 →
          (#{i : Fin n | (Ψ i : ℝ) ∈
            Set.Icc ((t : ℝ) * (c₁ * r n)) ((t : ℝ) * (c₁ * r n) + L_fac * r n)} : ℝ) <
            (1 + δ) * (n * (L_fac * r n))) ∧
        (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Icc (1 - L_fac * r n) 1} : ℝ) <
          (1 + δ) * (n * (L_fac * r n))) := by
  let c₂ : ℝ := L_fac * δ ^ 2 / 3
  have hc₂ : 0 < c₂ := by
    have hC : 0 < C := by nlinarith
    by_contra! hle
    have hmul : c₂ * C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hC.le
    dsimp [c₂] at hmul
    linarith
  let T (n : ℕ) : Finset ℕ := (Finset.range (⌊1 / (c₁ * r n)⌋₊ + 1)).filter
    fun t : ℕ ↦ (t : ℝ) * (c₁ * r n) + L_fac * r n ≤ 1
  let B (n t : ℕ) : Set (Fin n → I) :=
    {Ψ | (1 + δ) * (n * (L_fac * r n)) ≤
      (#{i : Fin n | (Ψ i : ℝ) ∈
        Set.Icc ((t : ℝ) * (c₁ * r n)) ((t : ℝ) * (c₁ * r n) + L_fac * r n)} : ℝ)}
  let Br (n : ℕ) : Set (Fin n → I) :=
    {Ψ | (1 + δ) * (n * (L_fac * r n)) ≤
      (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Icc (1 - L_fac * r n) 1} : ℝ)}
  let bad (n : ℕ) : Set (Fin n → I) :=
    if 0 < r n ∧ L_fac * r n ≤ 1 then (⋃ t ∈ T n, B n t) ∪ Br n else ∅
  refine ⟨bad, ?_, ?_, ?_⟩
  · intro n
    dsimp only [bad]; split_ifs
    · exact (Finset.measurableSet_biUnion (T n) fun t _ ↦
        measurableSet_le_card_filter_pred _
          (measurableSet_Icc.preimage measurable_subtype_coe) _).union
        (measurableSet_le_card_filter_pred _ (measurableSet_Icc.preimage measurable_subtype_coe) _)
    · exact MeasurableSet.empty
  · have hupper : ∀ n : ℕ,
        (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n) ≤
          ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n) := fun n ↦ by
      dsimp only [bad]; split_ifs with h
      · have hu := measureReal_union_le (μ := uniformSampleMeasure (Fin n) (volume : Measure I))
          (⋃ t ∈ T n, B n t) (Br n)
        have hbi : (uniformSampleMeasure (Fin n) (volume : Measure I)).real (⋃ t ∈ T n, B n t) ≤
            ∑ t ∈ T n, (uniformSampleMeasure (Fin n) (volume : Measure I)).real (B n t) :=
          measureReal_biUnion_finset_le (T n) (B n)
        have hterm : ∀ t ∈ T n, (uniformSampleMeasure (Fin n) (volume : Measure I)).real (B n t) ≤
            Real.exp (-c₂ * n * r n) := fun t ht ↦ by
          have ht_ub : (t : ℝ) * (c₁ * r n) + L_fac * r n ≤ 1 := (Finset.mem_filter.mp ht).2
          let p : I → Prop := fun x ↦
            (x : ℝ) ∈ Set.Icc ((t : ℝ) * (c₁ * r n)) ((t : ℝ) * (c₁ * r n) + L_fac * r n)
          have hp : MeasurableSet {x : I | p x} :=
            measurableSet_Icc.preimage measurable_subtype_coe
          have hvol : (volume : Measure I).real {x : I | p x} = L_fac * r n := by
            have h0 : 0 ≤ (t : ℝ) * (c₁ * r n) := mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg hc₁.le h.1.le)
            have hle : (t : ℝ) * (c₁ * r n) ≤ (t : ℝ) * (c₁ * r n) + L_fac * r n :=
              le_add_of_nonneg_right (mul_nonneg hL.le h.1.le)
            simpa [p, add_sub_cancel_left] using unitInterval_real_Icc_eq h0 hle ht_ub
          have hch := prob_card_pred_ge (n := n) p hp hδ0 hδ1
          rw [hvol] at hch
          have hexp : Real.exp (-(n * (L_fac * r n)) * δ ^ 2 / 3) =
              Real.exp (-c₂ * n * r n) := by congr 1; dsimp [c₂]; ring
          rwa [hexp] at hch
        have hBr : (uniformSampleMeasure (Fin n) (volume : Measure I)).real (Br n) ≤
            Real.exp (-c₂ * n * r n) := by
          let pr : I → Prop := fun x ↦ (x : ℝ) ∈ Set.Icc (1 - L_fac * r n) 1
          have hpr : MeasurableSet {x : I | pr x} :=
            measurableSet_Icc.preimage measurable_subtype_coe
          have hvol : (volume : Measure I).real {x : I | pr x} = L_fac * r n := by
            have h0 : 0 ≤ 1 - L_fac * r n := by linarith [h.2]
            have hle : 1 - L_fac * r n ≤ 1 := by linarith [mul_pos hL h.1]
            have hvol0 := unitInterval_real_Icc_eq h0 hle le_rfl
            simpa [pr] using hvol0
          have hch := prob_card_pred_ge (n := n) pr hpr hδ0 hδ1
          rw [hvol] at hch
          have hexp : Real.exp (-(n * (L_fac * r n)) * δ ^ 2 / 3) =
              Real.exp (-c₂ * n * r n) := by congr 1; dsimp [c₂]; ring
          rwa [hexp] at hch
        have hcard : ((T n).card : ℝ) + 1 ≤ (⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2 := by
          have h1 : (T n).card ≤ ⌊1 / (c₁ * r n)⌋₊ + 1 :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
          have h2 : ((T n).card : ℝ) ≤ (⌊1 / (c₁ * r n)⌋₊ : ℝ) + 1 := by exact_mod_cast h1
          linarith
        calc
          (uniformSampleMeasure (Fin n) (volume : Measure I)).real ((⋃ t ∈ T n, B n t) ∪ Br n)
            ≤ ∑ _t ∈ T n, Real.exp (-c₂ * n * r n) + Real.exp (-c₂ * n * r n) := by
              linarith [Finset.sum_le_sum hterm]
          _ = (((T n).card : ℝ) + 1) * Real.exp (-c₂ * n * r n) := by simp; ring
          _ ≤ ((⌊1 / (c₁ * r n)⌋₊ : ℝ) + 2) * Real.exp (-c₂ * n * r n) :=
              mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      · rw [measureReal_empty]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_grid_bound_zero c₁ c₂ C hc₁ hc₂ hC1 hC2 r hr)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall hupper)
  · intro n Ψ hΨ hr_pos hL1
    simp only [bad, B, Br, hr_pos, hL1, and_self, ↓reduceIte, Set.mem_union, Set.mem_iUnion,
      exists_prop, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hΨ
    refine ⟨fun t htub ↦ ?_, hΨ.2⟩
    have htm : t ≤ ⌊1 / (c₁ * r n)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (mul_pos hc₁ hr_pos)]
      nlinarith [mul_pos hL hr_pos]
    exact hΨ.1 t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htub⟩)

private lemma rgg_sandwich_core {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let perm := Tuple.sort Ψ
            (SimpleGraph.pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤
              (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
            (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
              (SimpleGraph.pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊})
        Filter.atTop (nhds 1) := by
  let c₁_lo : ℝ := ε / 6
  let L_lo_fac : ℝ := 1 - ε / 6
  let δ_lo : ℝ := (ε / 6) / L_lo_fac
  let c₂_lo : ℝ := L_lo_fac * δ_lo ^ 2 / 2
  let c₁_hi : ℝ := ε / 12
  let L_hi_fac : ℝ := 1 + ε / 12
  let δ_hi : ℝ := ε / 12
  let c₂_hi : ℝ := L_hi_fac * δ_hi ^ 2 / 3
  have hc₁_lo : 0 < c₁_lo := by positivity
  have hL_lo : 0 < L_lo_fac := by dsimp [L_lo_fac]; linarith
  have hδ_lo : 0 < δ_lo := div_pos hc₁_lo hL_lo
  have hc₂_lo : 0 < c₂_lo := by positivity
  have hc₁_hi : 0 < c₁_hi := by positivity
  have hL_hi : 0 < L_hi_fac := by dsimp [L_hi_fac]; linarith
  have hδ_hi0 : 0 < δ_hi := by positivity
  have hδ_hi1 : δ_hi ≤ 1 := by dsimp [δ_hi]; linarith
  have hc₂_hi : 0 < c₂_hi := by positivity
  let C : ℝ := max (max (1 / c₁_lo) (2 / c₂_lo)) (max (1 / c₁_hi) (2 / c₂_hi))
  have hC1_lo : 1 ≤ c₁_lo * C :=
    (div_le_iff₀' hc₁_lo).mp ((le_max_left _ _).trans (le_max_left _ _))
  have hC2_lo : 2 ≤ c₂_lo * C :=
    (div_le_iff₀' hc₂_lo).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hC1_hi : 1 ≤ c₁_hi * C :=
    (div_le_iff₀' hc₁_hi).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hC2_hi : 2 ≤ c₂_hi * C :=
    (div_le_iff₀' hc₂_hi).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hC_pos : 0 < C := by nlinarith
  refine ⟨C, hC_pos, fun r hr ↦ ?_⟩
  obtain ⟨bad_lo, hml, hzl, hsl⟩ := rgg_lowerGrid_Ioo_bad_exists hc₁_lo hL_lo hδ_lo.le
    hC1_lo hC2_lo r hr
  obtain ⟨bad_hi, hmh, hzh, hsh⟩ := rgg_upperGrid_Icc_bad_exists hc₁_hi hL_hi hδ_hi0.le hδ_hi1
    hC1_hi hC2_hi r hr
  let bad (n : ℕ) : Set (Fin n → I) := bad_lo n ∪ bad_hi n
  have hlog_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hn1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hsub : ∀ᶠ n in Filter.atTop, (bad n)ᶜ ⊆
      {Ψ : Fin n → I |
        let perm := Tuple.sort Ψ
        (SimpleGraph.pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤
          (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
        (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
          (SimpleGraph.pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊} := by
    filter_upwards [hr, hlog_pos, hn1] with n hrn hln hn Ψ hΨ
    have hn_pos : (0 : ℝ) < n := by positivity
    have hr_pos : 0 < r n := lt_of_lt_of_le (by positivity) hrn
    have hnot_lo : Ψ ∉ bad_lo n := fun h ↦ hΨ (.inl h)
    have hnot_hi : Ψ ∉ bad_hi n := fun h ↦ hΨ (.inr h)
    refine ⟨?_, ?_⟩
    · by_cases hr1 : r n < 1
      · refine graphPower_le_geometricGraph_comap_sort_of_grid Ψ
          (η := c₁_lo * r n) (L := L_lo_fac * r n) (mul_pos hc₁_lo hr_pos)
          (by dsimp [c₁_lo, L_lo_fac]; linarith) fun t ht1 htub ↦ ?_
        have hL_ub : L_lo_fac * r n ≤ 1 := by dsimp [L_lo_fac]; nlinarith
        have hcnt := hsl n Ψ hnot_lo hr_pos hL_ub t ht1 htub
        have hprod : (1 - δ_lo) * (n * (L_lo_fac * r n)) = (1 - ε / 3) * n * r n := by
          have h6 : 6 - ε ≠ 0 := by linarith
          dsimp [δ_lo, L_lo_fac]; field_simp [hL_lo.ne', h6]; ring
        rw [hprod] at hcnt
        exact Nat.floor_le_of_le hcnt.le
      · have hr_ge1 : 1 ≤ r n := not_lt.mp hr1
        intro i j hij
        rw [SimpleGraph.graphPower_pathGraph_adj] at hij
        rw [SimpleGraph.comap_adj, SimpleGraph.geometricGraph_adj]
        refine ⟨(Tuple.sort Ψ).injective.ne hij.1, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq]
        rcases (Ψ (Tuple.sort Ψ i)).2 with ⟨hi0, hi1⟩
        rcases (Ψ (Tuple.sort Ψ j)).2 with ⟨hj0, hj1⟩
        exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans hr_ge1
    · by_cases hr_hi : (1 + ε / 3) * r n < 1
      · have hL_ub : L_hi_fac * r n < 1 := by dsimp [L_hi_fac]; nlinarith
        have hmul_le : (1 + δ_hi) * (n * (L_hi_fac * r n)) ≤ (1 + ε / 3) * n * r n := by
          have hcoef : (1 + δ_hi) * L_hi_fac ≤ 1 + ε / 3 := by
            dsimp [δ_hi, L_hi_fac]; nlinarith
          have hnr : 0 ≤ (n : ℝ) * r n := mul_nonneg hn_pos.le hr_pos.le
          calc
            (1 + δ_hi) * (n * (L_hi_fac * r n)) = ((1 + δ_hi) * L_hi_fac) * ((n : ℝ) * r n) :=
              by ring
            _ ≤ (1 + ε / 3) * ((n : ℝ) * r n) := mul_le_mul_of_nonneg_right hcoef hnr
            _ = (1 + ε / 3) * n * r n := by ring
        have hspec := hsh n Ψ hnot_hi hr_pos hL_ub.le
        refine geometricGraph_comap_sort_le_graphPower_of_grid Ψ
          (η := c₁_hi * r n) (L := L_hi_fac * r n) (mul_pos hc₁_hi hr_pos)
          (by dsimp [c₁_hi, L_hi_fac]; linarith) ?_ ?_
        · intro t htub
          have hlt2 : (#{i : Fin n | (Ψ i : ℝ) ∈
              Set.Icc ((t : ℝ) * (c₁_hi * r n))
                ((t : ℝ) * (c₁_hi * r n) + L_hi_fac * r n)} : ℝ) <
              (1 + ε / 3) * n * r n := (hspec.1 t htub).trans_le hmul_le
          have hfl : #{i : Fin n | (Ψ i : ℝ) ∈
              Set.Icc ((t : ℝ) * (c₁_hi * r n))
                ((t : ℝ) * (c₁_hi * r n) + L_hi_fac * r n)} ≤
              ⌊(1 + ε / 3) * n * r n⌋₊ :=
            Nat.lt_succ_iff.mp (by exact_mod_cast hlt2.trans (Nat.lt_floor_add_one _))
          omega
        · have hlt2 : (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Icc (1 - L_hi_fac * r n) 1} : ℝ) <
              (1 + ε / 3) * n * r n := hspec.2.trans_le hmul_le
          have hfl : #{i : Fin n | (Ψ i : ℝ) ∈ Set.Icc (1 - L_hi_fac * r n) 1} ≤
              ⌊(1 + ε / 3) * n * r n⌋₊ :=
            Nat.lt_succ_iff.mp (by exact_mod_cast hlt2.trans (Nat.lt_floor_add_one _))
          omega
      · have hr_ge : 1 ≤ (1 + ε / 3) * r n := not_lt.mp hr_hi
        have hk2 : n - 1 ≤ ⌊(1 + ε / 3) * n * r n⌋₊ := by
          refine Nat.le_floor ?_
          calc
            ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
            _ ≤ (1 + ε / 3) * r n * n := by nlinarith
            _ = (1 + ε / 3) * n * r n := by ring
        intro i j hij
        have hne : i ≠ j :=
          ((SimpleGraph.geometricGraph Ψ (r n)).comap (Tuple.sort Ψ)).ne_of_adj hij
        rw [SimpleGraph.graphPower_pathGraph_adj]
        have hi := i.isLt
        have hj := j.isLt
        exact ⟨hne, by omega⟩
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hzl.add hzh) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall fun n ↦ measureReal_union_le (bad_lo n) (bad_hi n))
  exact tendsto_measureReal_one_of_bad
    (Filter.Eventually.of_forall fun n ↦ (hml n).union (hmh n)) hsub hzero

/-- **1D RGG concentration (`main.tex:133`, `Measure.real` version)**: for every `ε > 0`, there
exists `C > 0` such that whenever `r n ≥ C * Real.log n / n` eventually, a.a.s.
`(pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤ (geometricGraph Ψ (r n)).comap perm ≤
(pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊` where `perm := Tuple.sort Ψ`. -/
theorem rgg_graphPower_sandwich_aas {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let perm := Tuple.sort Ψ
            (SimpleGraph.pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤
              (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
            (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
              (SimpleGraph.pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊})
        Filter.atTop (nhds 1) := by
  let ε' : ℝ := min ε 1
  obtain ⟨C, hC, hcore⟩ := rgg_sandwich_core (lt_min hε one_pos) (min_le_right ε 1)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hlog_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0
  have hlo : ∀ᶠ n : ℕ in Filter.atTop,
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let perm := Tuple.sort Ψ
          (SimpleGraph.pathGraph n).graphPower ⌊(1 - ε' / 3) * n * r n⌋₊ ≤
            (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
          (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
            (SimpleGraph.pathGraph n).graphPower ⌊(1 + ε' / 3) * n * r n⌋₊} ≤
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let perm := Tuple.sort Ψ
          (SimpleGraph.pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤
            (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
          (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
            (SimpleGraph.pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊} := by
    filter_upwards [hr, hlog_nn] with n hrn hln
    have hnr : 0 ≤ (n : ℝ) * r n := by
      have : 0 ≤ C * Real.log n / n := by positivity
      exact mul_nonneg (Nat.cast_nonneg n) (this.trans hrn)
    refine measureReal_mono fun Ψ ⟨h1, h2⟩ ↦ ?_
    have hk1 : ⌊(1 - ε / 3) * n * r n⌋₊ ≤ ⌊(1 - ε' / 3) * n * r n⌋₊ := by
      refine Nat.floor_mono ?_
      have hmul : (1 - ε / 3) * ((n : ℝ) * r n) ≤ (1 - ε' / 3) * ((n : ℝ) * r n) :=
        mul_le_mul_of_nonneg_right (by linarith) hnr
      linarith
    have hk2 : ⌊(1 + ε' / 3) * n * r n⌋₊ ≤ ⌊(1 + ε / 3) * n * r n⌋₊ := by
      refine Nat.floor_mono ?_
      have hmul : (1 + ε' / 3) * ((n : ℝ) * r n) ≤ (1 + ε / 3) * ((n : ℝ) * r n) :=
        mul_le_mul_of_nonneg_right (by linarith) hnr
      linarith
    exact ⟨(SimpleGraph.graphPower_mono le_rfl hk1).trans h1,
      h2.trans (SimpleGraph.graphPower_mono le_rfl hk2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hcore r hr) tendsto_const_nhds
    hlo (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **1D RGG concentration (`main.tex:133`, `ℝ≥0∞` measure version)**. -/
theorem rgg_graphPower_sandwich_measure_aas {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ uniformSampleMeasure (Fin n) (volume : Measure I)
          {Ψ : Fin n → I |
            let perm := Tuple.sort Ψ
            (SimpleGraph.pathGraph n).graphPower ⌊(1 - ε / 3) * n * r n⌋₊ ≤
              (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
            (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
              (SimpleGraph.pathGraph n).graphPower ⌊(1 + ε / 3) * n * r n⌋₊})
        Filter.atTop (nhds (1 : ℝ≥0∞)) := by
  obtain ⟨C, hC, hreal⟩ := rgg_graphPower_sandwich_aas hε
  exact ⟨C, hC, fun r hr ↦ tendsto_measure_one_of_tendsto_measureReal (hreal r hr)⟩

end Papers.arxiv_2407_05889

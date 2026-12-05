module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2409_11614.QuadtreeMerge

import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2409_11614.Existence

/-!
# Shifted Quadtree Algorithm and Deterministic Charging Analysis

This module formalizes the bottom-up shifted quadtree construction (`main.tex:266-298`) and the
deterministic charging bound (`main.tex:348-373`) of Akitaya, Biniaz, Demaine, Kleist, Stock, and
Tóth, *Minimum Plane Bichromatic Spanning Trees* (`arXiv:2409.11614`).

## Main definitions

* `quadtreeTree`: bottom-up plane properly colored spanning tree produced by the shifted quadtree
  algorithm at depth `k` for shift `(x, y)` (`main.tex:268-297`).

## Main results

* `isPlaneProperSpanningTree_quadtreeTree`: for every shift $(x, y) \in [0, 1]^2$, `quadtreeTree`
  is a plane properly colored spanning tree (`main.tex:297`).
* `measurable_graphWeight_quadtreeTree`: the tree weight is Borel measurable as a function of the
  shift $(x, y) \in \mathbb{R}^2$.
* `graphWeight_quadtreeTree_le_tight`, `graphWeight_quadtreeTree_le`: deterministic charging bound
  $|T| \le \sqrt{2}\,\mathrm{OPT} + 2\sqrt{2}\,\mathrm{OPT}' \le
  \sqrt{2}\,\mathrm{OPT} + 4\sqrt{2}\,\mathrm{OPT}'$ (`main.tex:348-371`).
-/

public section

open SimpleGraph Set

namespace Papers.arxiv_2409_11614

/-! ### Private Cell-Indexing and Bottom-Up Quadtree Tower Helpers -/

section QuadtreeHelpers

private noncomputable def cellIdx1D (d : ℕ) (s t : ℝ) : ℕ :=
  min (2 ^ d - 1) ⌊(t - s) * (2 : ℝ) ^ d / 2⌋₊

private lemma cellIdx1D_lt (d : ℕ) (s t : ℝ) : cellIdx1D d s t < 2 ^ d := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)

private lemma nat_floor_two_mul_div_two (x : ℝ) : ⌊2 * x⌋₊ / 2 = ⌊x⌋₊ := by
  by_cases hx : 0 ≤ x
  · apply le_antisymm
    · have h1 : 2 * x < (2 * (⌊x⌋₊ + 1) : ℕ) := by
        push_cast; linarith [Nat.lt_floor_add_one x]
      have h2 : ⌊2 * x⌋₊ < 2 * (⌊x⌋₊ + 1) := (Nat.floor_lt (by linarith)).mpr h1
      omega
    · have h1 : ((2 * ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x := by
        push_cast; linarith [Nat.floor_le hx]
      have h2 : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.le_floor h1
      omega
  · push Not at hx
    rw [Nat.floor_of_nonpos hx.le, Nat.floor_of_nonpos (by linarith)]

private lemma cellIdx1D_div_two (d : ℕ) (s t : ℝ) :
    cellIdx1D (d + 1) s t / 2 = cellIdx1D d s t := by
  have hpow : (t - s) * (2 : ℝ) ^ (d + 1) / 2 = 2 * ((t - s) * (2 : ℝ) ^ d / 2) := by
    rw [pow_succ]; ring
  have hpow_div : (2 ^ (d + 1) - 1) / 2 = 2 ^ d - 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]; omega
  unfold cellIdx1D
  rw [hpow]
  by_cases h : ⌊2 * ((t - s) * (2 : ℝ) ^ d / 2)⌋₊ ≤ 2 ^ (d + 1) - 1
  · rw [min_eq_right h, nat_floor_two_mul_div_two]
    have hle : ⌊(t - s) * (2 : ℝ) ^ d / 2⌋₊ ≤ 2 ^ d - 1 := by
      rw [← nat_floor_two_mul_div_two, ← hpow_div]
      exact Nat.div_le_div_right h
    rw [min_eq_right hle]
  · push Not at h
    rw [min_eq_left h.le, hpow_div]
    have hge : 2 ^ d - 1 ≤ ⌊(t - s) * (2 : ℝ) ^ d / 2⌋₊ := by
      rw [← nat_floor_two_mul_div_two, ← hpow_div]
      exact Nat.div_le_div_right h.le
    rw [min_eq_left hge]

private lemma cellIdx1D_div_pow (d r : ℕ) (s t : ℝ) :
    cellIdx1D (d + r) s t / 2 ^ r = cellIdx1D d s t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show d + (r + 1) = (d + r) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
      cellIdx1D_div_two, ih]

private lemma cellIdx1D_lower {d : ℕ} {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    s + (cellIdx1D d s t : ℝ) * (2 / (2 : ℝ) ^ d) ≤ t := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hts : 0 ≤ t - s := by linarith [hs.2, ht.1]
  have hle_nat : cellIdx1D d s t ≤ ⌊(t - s) * (2 : ℝ) ^ d / 2⌋₊ := min_le_right _ _
  have hle_r : (cellIdx1D d s t : ℝ) ≤ (t - s) * (2 : ℝ) ^ d / 2 :=
    le_trans (by exact_mod_cast hle_nat) (Nat.floor_le (by positivity))
  have hmul : (cellIdx1D d s t : ℝ) * (2 / (2 : ℝ) ^ d) ≤ t - s := by
    have h1 := mul_le_mul_of_nonneg_right hle_r (show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ d by positivity)
    have h2 : (t - s) * (2 : ℝ) ^ d / 2 * (2 / (2 : ℝ) ^ d) = t - s := by
      field_simp [hpos.ne']
    linarith
  linarith

private lemma cellIdx1D_upper_lt {d : ℕ} {s t : ℝ} (hlt : cellIdx1D d s t + 1 < 2 ^ d) :
    t < s + ((cellIdx1D d s t : ℝ) + 1) * (2 / (2 : ℝ) ^ d) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hlt_sub : cellIdx1D d s t < 2 ^ d - 1 := by omega
  have heq : cellIdx1D d s t = ⌊(t - s) * (2 : ℝ) ^ d / 2⌋₊ := by
    unfold cellIdx1D at hlt_sub ⊢
    by_cases h : 2 ^ d - 1 ≤ ⌊(t - s) * (2 : ℝ) ^ d / 2⌋₊
    · rw [min_eq_left h] at hlt_sub; omega
    · push Not at h; exact min_eq_right h.le
  have hfl : (t - s) * (2 : ℝ) ^ d / 2 < (cellIdx1D d s t : ℝ) + 1 := by
    rw [heq]; exact Nat.lt_floor_add_one _
  have hmul := mul_lt_mul_of_pos_right hfl (show (0 : ℝ) < 2 / (2 : ℝ) ^ d by positivity)
  have h2 : (t - s) * (2 : ℝ) ^ d / 2 * (2 / (2 : ℝ) ^ d) = t - s := by
    field_simp [hpos.ne']
  linarith

private lemma cellIdx1D_upper_le {d : ℕ} {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    t ≤ s + ((cellIdx1D d s t : ℝ) + 1) * (2 / (2 : ℝ) ^ d) := by
  by_cases hlt : cellIdx1D d s t + 1 < 2 ^ d
  · exact (cellIdx1D_upper_lt hlt).le
  · have hbound := cellIdx1D_lt d s t
    have heq : cellIdx1D d s t + 1 = 2 ^ d := by omega
    have hcast : ((cellIdx1D d s t : ℝ) + 1) = (2 : ℝ) ^ d := by exact_mod_cast heq
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [hcast]
    have hmul : (2 : ℝ) ^ d * (2 / (2 : ℝ) ^ d) = 2 := by field_simp [hpos.ne']
    linarith [hs.1, ht.2]

private lemma cellIdx1D_lt_imp_lt {d : ℕ} {s a b : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (1 : ℝ) 2) (hlt : cellIdx1D d s a < cellIdx1D d s b) :
    a < b := by
  have hb_lt : cellIdx1D d s b < 2 ^ d := cellIdx1D_lt d s b
  have ha_hi := cellIdx1D_upper_lt (d := d) (s := s) (t := a) (by omega)
  have hb_lo := cellIdx1D_lower (d := d) hs hb
  have hle : ((cellIdx1D d s a : ℝ) + 1) ≤ (cellIdx1D d s b : ℝ) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ d := by positivity
  nlinarith

private lemma dist_le_of_same_cell {d : ℕ} {sx sy : ℝ}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hsx : sx ∈ Set.Icc (0 : ℝ) 1) (hsy : sy ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : p 0 ∈ Set.Icc (1 : ℝ) 2) (hp1 : p 1 ∈ Set.Icc (1 : ℝ) 2)
    (hq0 : q 0 ∈ Set.Icc (1 : ℝ) 2) (hq1 : q 1 ∈ Set.Icc (1 : ℝ) 2)
    (hx : cellIdx1D d sx (p 0) = cellIdx1D d sx (q 0))
    (hy : cellIdx1D d sy (p 1) = cellIdx1D d sy (q 1)) :
    dist p q ≤ Real.sqrt 2 * (2 / (2 : ℝ) ^ d) := by
  let h : ℝ := 2 / (2 : ℝ) ^ d
  have hh : 0 ≤ h := by positivity
  have hpx_lo := cellIdx1D_lower (d := d) hsx hp0
  have hpx_hi := cellIdx1D_upper_le (d := d) hsx hp0
  have hqx_lo := cellIdx1D_lower (d := d) hsx hq0
  have hqx_hi := cellIdx1D_upper_le (d := d) hsx hq0
  rw [← hx] at hqx_lo hqx_hi
  have hdx : (p 0 - q 0) ^ 2 ≤ h ^ 2 := by
    have h1 : p 0 - q 0 ≤ h := by dsimp [h]; linarith
    have h2 : -h ≤ p 0 - q 0 := by dsimp [h]; linarith
    nlinarith
  have hpy_lo := cellIdx1D_lower (d := d) hsy hp1
  have hpy_hi := cellIdx1D_upper_le (d := d) hsy hp1
  have hqy_lo := cellIdx1D_lower (d := d) hsy hq1
  have hqy_hi := cellIdx1D_upper_le (d := d) hsy hq1
  rw [← hy] at hqy_lo hqy_hi
  have hdy : (p 1 - q 1) ^ 2 ≤ h ^ 2 := by
    have h1 : p 1 - q 1 ≤ h := by dsimp [h]; linarith
    have h2 : -h ≤ p 1 - q 1 := by dsimp [h]; linarith
    nlinarith
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have hrhs_sq : (Real.sqrt 2 * h) ^ 2 = 2 * h ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq_le : dist p q ^ 2 ≤ (Real.sqrt 2 * h) ^ 2 := by linarith
  have hnn : 0 ≤ Real.sqrt 2 * h := by positivity
  nlinarith [sq_nonneg (Real.sqrt 2 * h - dist p q), dist_nonneg (x := p) (y := q)]

private lemma hitsGrid1D_of_cellIdx1D_ne {i : ℕ} {s a b : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hb : b ∈ Set.Icc (1 : ℝ) 2)
    (hne : cellIdx1D (i + 1) s a ≠ cellIdx1D (i + 1) s b) :
    hitsGrid1D i s a b := by
  have hstep : (2 : ℝ) / (2 : ℝ) ^ (i + 1) = (1 : ℝ) / (2 : ℝ) ^ i := by
    rw [pow_succ]; field_simp
  have hlt_case : ∀ {u v : ℝ}, u ∈ Set.Icc (1 : ℝ) 2 → v ∈ Set.Icc (1 : ℝ) 2 →
      cellIdx1D (i + 1) s u < cellIdx1D (i + 1) s v → hitsGrid1D i s u v := by
    intro u v _ hv hlt
    have hv_lt : cellIdx1D (i + 1) s v < 2 ^ (i + 1) := cellIdx1D_lt _ _ _
    have hu_hi := cellIdx1D_upper_lt (d := i + 1) (s := s) (t := u) (by omega)
    have hv_lo := cellIdx1D_lower (d := i + 1) hs hv
    rw [hstep] at hu_hi hv_lo
    let c : ℕ := cellIdx1D (i + 1) s u + 1
    have hc_le : (c : ℝ) ≤ (cellIdx1D (i + 1) s v : ℝ) := by exact_mod_cast hlt
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ i := by positivity
    have h1 : u < s + (c : ℝ) / (2 : ℝ) ^ i := by
      have : ((cellIdx1D (i + 1) s u : ℝ) + 1) * (1 / (2 : ℝ) ^ i) =
          (c : ℝ) / (2 : ℝ) ^ i := by simp [c]; ring
      linarith
    have h2 : s + (c : ℝ) / (2 : ℝ) ^ i ≤ v := by
      have : (c : ℝ) / (2 : ℝ) ^ i ≤ (cellIdx1D (i + 1) s v : ℝ) * (1 / (2 : ℝ) ^ i) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hc_le hpos
      linarith
    refine hitsGrid1D_iff.mpr ⟨(c : ℤ), ?_, ?_⟩
    · exact le_trans (min_le_left _ _) (by simpa using h1.le)
    · exact le_trans (by simpa using h2) (le_max_right _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case ha hb hlt
  · exact hitsGrid1D_comm.mpr (hlt_case hb ha hgt)

private lemma measurable_cellIdx1D (d : ℕ) (t : ℝ) : Measurable (fun s : ℝ ↦ cellIdx1D d s t) := by
  unfold cellIdx1D
  have h1 : Measurable (fun s : ℝ ↦ (t - s) * (2 : ℝ) ^ d / 2) :=
    ((measurable_const.sub measurable_id).mul_const _).div_const _
  exact measurable_const.min (Nat.measurable_floor.comp h1)

private def IsAxisConsistent {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) {N : ℕ}
    (cellMap : V → Fin N × Fin N) : Prop :=
  (∀ u v : V, (cellMap u).1 < (cellMap v).1 → pos u 0 < pos v 0) ∧
  (∀ u v : V, (cellMap u).2 < (cellMap v).2 → pos u 1 < pos v 1)

private def cellVerts {V : Type*} [Fintype V] (k r : ℕ)
    (cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) (cx cy : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦
    (cellMap v).1.1 / 2 ^ r = cx ∧ (cellMap v).2.1 / 2 ^ r = cy

private def IsLevelForest {V κ : Type*} [Fintype V]
    (pos : V → EuclideanSpace ℝ (Fin 2)) (c : V → κ) (k r : ℕ)
    (cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) (F : SimpleGraph V) : Prop :=
  (∀ u v : V, F.Adj u v →
    (cellMap u).1.1 / 2 ^ r = (cellMap v).1.1 / 2 ^ r ∧
    (cellMap u).2.1 / 2 ^ r = (cellMap v).2.1 / 2 ^ r) ∧
  (∀ cx cy : ℕ,
    (HasTwoColors (fun u : cellVerts k r cellMap cx cy ↦ c u.1) →
      IsPlaneProperSpanningTree
        (fun u : cellVerts k r cellMap cx cy ↦ pos u.1)
        (fun u : cellVerts k r cellMap cx cy ↦ c u.1)
        (F.induce (cellVerts k r cellMap cx cy : Set V))) ∧
    (¬ HasTwoColors (fun u : cellVerts k r cellMap cx cy ↦ c u.1) →
      ∀ u ∈ cellVerts k r cellMap cx cy, ∀ v ∈ cellVerts k r cellMap cx cy, ¬ F.Adj u v))

private lemma exists_leaf_levelForest {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (k : ℕ)
    (cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) :
    ∃ F : SimpleGraph V, IsLevelForest pos c k 0 cellMap F := by
  classical
  let cellGraph : ℕ → ℕ → SimpleGraph V := fun cx cy ↦
    if hcol : HasTwoColors (fun u : cellVerts k 0 cellMap cx cy ↦ c u.1) then
      liftSubgraph (exists_planeProperSpanningTree
        (inGeneralPosition_subtype hp (cellVerts k 0 cellMap cx cy)) hcol).choose
    else ⊥
  let F : SimpleGraph V :=
    { Adj := fun u v ↦
        (cellMap u).1.1 = (cellMap v).1.1 ∧ (cellMap u).2.1 = (cellMap v).2.1 ∧
          (cellGraph (cellMap u).1.1 (cellMap u).2.1).Adj u v
      symm := ⟨fun u v ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, by rw [← h1, ← h2]; exact h3.symm⟩⟩
      loopless := ⟨fun u ⟨_, _, h3⟩ ↦ (cellGraph _ _).loopless.irrefl u h3⟩ }
  refine ⟨F, fun u v ⟨h1, h2, _⟩ ↦ ⟨by simpa using h1, by simpa using h2⟩, fun cx cy ↦ ?_⟩
  have hind : F.induce (cellVerts k 0 cellMap cx cy : Set V) =
      (cellGraph cx cy).induce (cellVerts k 0 cellMap cx cy : Set V) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨hux, huy⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvx, hvy⟩ := (Finset.mem_filter.mp hv).2
    simp only [Nat.pow_zero, Nat.div_one] at hux huy hvx hvy
    simp [F, hux, huy, hvx, hvy]
  refine ⟨fun hcol ↦ ?_, fun hncol u hu _ _ hadj ↦ ?_⟩
  · rw [hind]
    dsimp only [cellGraph]
    rw [dite_eq_left_of_eq_true (eq_true hcol), induce_liftSubgraph]
    exact (exists_planeProperSpanningTree
      (inGeneralPosition_subtype hp (cellVerts k 0 cellMap cx cy)) hcol).choose_spec
  · obtain ⟨hux, huy⟩ := (Finset.mem_filter.mp hu).2
    simp only [Nat.pow_zero, Nat.div_one] at hux huy
    have h3 := hadj.2.2
    rw [hux, huy] at h3
    dsimp only [cellGraph] at h3
    rw [dite_eq_right_of_eq_false (eq_false hncol)] at h3
    exact h3.elim

private lemma exists_merge_step_cell {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (k r : ℕ)
    (cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)))
    (hcons : IsAxisConsistent pos cellMap)
    (F : SimpleGraph V) (hF : IsLevelForest pos c k r cellMap F) (cx cy : ℕ) :
    ∃ G : SimpleGraph V,
      (∀ u ∈ cellVerts k (r + 1) cellMap cx cy, ∀ v ∈ cellVerts k (r + 1) cellMap cx cy,
        F.Adj u v → G.Adj u v) ∧
      (∀ u v, G.Adj u v →
        u ∈ cellVerts k (r + 1) cellMap cx cy ∧ v ∈ cellVerts k (r + 1) cellMap cx cy) ∧
      (HasTwoColors (fun u : cellVerts k (r + 1) cellMap cx cy ↦ c u.1) →
        IsPlaneProperSpanningTree
          (fun u : cellVerts k (r + 1) cellMap cx cy ↦ pos u.1)
          (fun u : cellVerts k (r + 1) cellMap cx cy ↦ c u.1)
          (G.induce (cellVerts k (r + 1) cellMap cx cy : Set V))) ∧
      (¬ HasTwoColors (fun u : cellVerts k (r + 1) cellMap cx cy ↦ c u.1) → G = ⊥) := by
  classical
  let BL := cellVerts k r cellMap (2 * cx) (2 * cy)
  let BR := cellVerts k r cellMap (2 * cx + 1) (2 * cy)
  let TL := cellVerts k r cellMap (2 * cx) (2 * cy + 1)
  let TR := cellVerts k r cellMap (2 * cx + 1) (2 * cy + 1)
  let P := cellVerts k (r + 1) cellMap cx cy
  have hP_eq : P = (BL ∪ BR) ∪ (TL ∪ TR) := by
    ext v
    simp only [P, BL, BR, TL, TR, cellVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hx : (cellMap v).1.1 / 2 ^ (r + 1) = ((cellMap v).1.1 / 2 ^ r) / 2 := by
      rw [Nat.pow_succ 2 r, ← Nat.div_div_eq_div_mul]
    have hy : (cellMap v).2.1 / 2 ^ (r + 1) = ((cellMap v).2.1 / 2 ^ r) / 2 := by
      rw [Nat.pow_succ 2 r, ← Nat.div_div_eq_div_mul]
    rw [hx, hy]
    omega
  let restr : Finset V → SimpleGraph V := fun S ↦ liftSubgraph (F.induce (S : Set V))
  have hrestr_supp : ∀ S u v, (restr S).Adj u v → u ∈ S ∧ v ∈ S :=
    fun _ _ _ h ↦ by rcases liftSubgraph_adj.mp h with ⟨hu, hv, _⟩; exact ⟨hu, hv⟩
  have hrestr_inv : ∀ ax0 ay0,
      (HasTwoColors (fun u : cellVerts k r cellMap ax0 ay0 ↦ c u.1) →
        IsPlaneProperSpanningTree (fun u : cellVerts k r cellMap ax0 ay0 ↦ pos u.1)
          (fun u : cellVerts k r cellMap ax0 ay0 ↦ c u.1)
          ((restr (cellVerts k r cellMap ax0 ay0)).induce
            (cellVerts k r cellMap ax0 ay0 : Set V))) ∧
      (¬ HasTwoColors (fun u : cellVerts k r cellMap ax0 ay0 ↦ c u.1) →
        restr (cellVerts k r cellMap ax0 ay0) = ⊥) := by
    intro ax0 ay0
    refine ⟨fun hcol ↦ ?_, fun hncol ↦ ?_⟩
    · rw [induce_liftSubgraph]; exact (hF.2 ax0 ay0).1 hcol
    · ext u v
      simp only [restr, liftSubgraph_adj, SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨hu, hv, hadj⟩
      exact (hF.2 ax0 ay0).2 hncol u hu v hv hadj
  have hmerge_row : ∀ ry : ℕ,
      let L := cellVerts k r cellMap (2 * cx) ry
      let R := cellVerts k r cellMap (2 * cx + 1) ry
      ∃ G : SimpleGraph V,
        restr L ⊔ restr R ≤ G ∧
        (∀ u v, G.Adj u v → u ∈ L ∪ R ∧ v ∈ L ∪ R) ∧
        (HasTwoColors (fun u : ↥(L ∪ R) ↦ c u.1) →
          IsPlaneProperSpanningTree (fun u : ↥(L ∪ R) ↦ pos u.1) (fun u : ↥(L ∪ R) ↦ c u.1)
            (G.induce ((L ∪ R : Finset V) : Set V))) ∧
        (¬ HasTwoColors (fun u : ↥(L ∪ R) ↦ c u.1) → G = ⊥) := by
    intro ry L R
    by_cases hcol : HasTwoColors (fun u : ↥(L ∪ R) ↦ c u.1)
    · have hsep_x : ∀ u ∈ L, ∀ v ∈ R, pos u 0 < pos v 0 := by
        intro u hu v hv
        have h1 : (cellMap u).1.1 / 2 ^ r = 2 * cx := (Finset.mem_filter.mp hu).2.1
        have h2 : (cellMap v).1.1 / 2 ^ r = 2 * cx + 1 := (Finset.mem_filter.mp hv).2.1
        have hlt : (cellMap u).1 < (cellMap v).1 := by
          apply Fin.lt_def.mpr
          by_contra hge; push Not at hge
          have := Nat.div_le_div_right (c := 2 ^ r) hge
          omega
        exact hcons.1 u v hlt
      obtain ⟨G, hle, hsupp, htree⟩ := exists_axisSeparated_merge hp 0 L R (restr L) (restr R)
        hsep_x (hrestr_supp L) (hrestr_supp R) (hrestr_inv _ _) (hrestr_inv _ _) hcol
      exact ⟨G, hle, hsupp, fun _ ↦ htree, fun hn ↦ (hn hcol).elim⟩
    · have hL_nc : ¬ HasTwoColors (fun u : L ↦ c u.1) := by
        intro hL
        obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hL
        exact hcol (hasTwoColors_iff.mpr
          ⟨⟨u.1, Finset.mem_union_left _ u.2⟩, ⟨v.1, Finset.mem_union_left _ v.2⟩, huv⟩)
      have hR_nc : ¬ HasTwoColors (fun u : R ↦ c u.1) := by
        intro hR
        obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hR
        exact hcol (hasTwoColors_iff.mpr
          ⟨⟨u.1, Finset.mem_union_right _ u.2⟩, ⟨v.1, Finset.mem_union_right _ v.2⟩, huv⟩)
      have hL_bot : restr L = ⊥ := (hrestr_inv _ _).2 hL_nc
      have hR_bot : restr R = ⊥ := (hrestr_inv _ _).2 hR_nc
      exact ⟨⊥, by simp [hL_bot, hR_bot], fun _ _ h ↦ h.elim, fun h ↦ (hcol h).elim, fun _ ↦ rfl⟩
  obtain ⟨GBot, hBot_le, hBot_supp, hBot_tree, hBot_bot⟩ := hmerge_row (2 * cy)
  obtain ⟨GTop, hTop_le, hTop_supp, hTop_tree, hTop_bot⟩ := hmerge_row (2 * cy + 1)
  have hF_in_union : ∀ u ∈ P, ∀ v ∈ P, F.Adj u v → (GBot ⊔ GTop).Adj u v := by
    intro u hu v _ hadj
    obtain ⟨hx_eq, hy_eq⟩ := hF.1 u v hadj
    rw [hP_eq] at hu
    rcases Finset.mem_union.mp hu with huB | huT
    · rcases Finset.mem_union.mp huB with huBL | huBR
      · have hvBL : v ∈ BL := by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp huBL).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq.symm.trans h1, hy_eq.symm.trans h2⟩
        exact Or.inl (hBot_le (Or.inl (liftSubgraph_adj.mpr ⟨huBL, hvBL, hadj⟩)))
      · have hvBR : v ∈ BR := by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp huBR).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq.symm.trans h1, hy_eq.symm.trans h2⟩
        exact Or.inl (hBot_le (Or.inr (liftSubgraph_adj.mpr ⟨huBR, hvBR, hadj⟩)))
    · rcases Finset.mem_union.mp huT with huTL | huTR
      · have hvTL : v ∈ TL := by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp huTL).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq.symm.trans h1, hy_eq.symm.trans h2⟩
        exact Or.inr (hTop_le (Or.inl (liftSubgraph_adj.mpr ⟨huTL, hvTL, hadj⟩)))
      · have hvTR : v ∈ TR := by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp huTR).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq.symm.trans h1, hy_eq.symm.trans h2⟩
        exact Or.inr (hTop_le (Or.inr (liftSubgraph_adj.mpr ⟨huTR, hvTR, hadj⟩)))
  by_cases hP_col : HasTwoColors (fun u : P ↦ c u.1)
  · have hP_col' : HasTwoColors (fun u : ↥((BL ∪ BR) ∪ (TL ∪ TR)) ↦ c u.1) := by
      obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hP_col
      exact hasTwoColors_iff.mpr ⟨⟨u.1, hP_eq ▸ u.2⟩, ⟨v.1, hP_eq ▸ v.2⟩, huv⟩
    have hsep_y : ∀ u ∈ BL ∪ BR, ∀ v ∈ TL ∪ TR, pos u 1 < pos v 1 := by
      intro u hu v hv
      have h1 : (cellMap u).2.1 / 2 ^ r = 2 * cy := by
        rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).2.2
      have h2 : (cellMap v).2.1 / 2 ^ r = 2 * cy + 1 := by
        rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).2.2
      have hlt : (cellMap u).2 < (cellMap v).2 := by
        apply Fin.lt_def.mpr
        by_contra hge; push Not at hge
        have := Nat.div_le_div_right (c := 2 ^ r) hge
        omega
      exact hcons.2 u v hlt
    obtain ⟨G, hG_le, hG_supp, hG_tree⟩ := exists_axisSeparated_merge hp 1 (BL ∪ BR) (TL ∪ TR)
      GBot GTop hsep_y hBot_supp hTop_supp ⟨hBot_tree, hBot_bot⟩ ⟨hTop_tree, hTop_bot⟩ hP_col'
    have hG_tree' : IsPlaneProperSpanningTree (fun u : P ↦ pos u.1) (fun u : P ↦ c u.1)
        (G.induce (P : Set V)) := by
      have hcongr : ∀ {S₁ S₂ : Finset V} (h : S₁ = S₂),
          IsPlaneProperSpanningTree (fun u : S₁ ↦ pos u.1) (fun u : S₁ ↦ c u.1)
            (G.induce (S₁ : Set V)) →
          IsPlaneProperSpanningTree (fun u : S₂ ↦ pos u.1) (fun u : S₂ ↦ c u.1)
            (G.induce (S₂ : Set V)) := fun h hT ↦ by subst h; exact hT
      exact hcongr hP_eq.symm hG_tree
    refine ⟨G, fun u hu v hv hadj ↦ hG_le (hF_in_union u hu v hv hadj),
      fun u v huv ↦ by change u ∈ P ∧ v ∈ P; rw [hP_eq]; exact hG_supp u v huv,
      fun _ ↦ hG_tree', fun hn ↦ (hn hP_col).elim⟩
  · have hBot_nc : ¬ HasTwoColors (fun u : ↥(BL ∪ BR) ↦ c u.1) := by
      intro hB
      obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hB
      exact hP_col (hasTwoColors_iff.mpr
        ⟨⟨u.1, by rw [hP_eq]; exact Finset.mem_union_left _ u.2⟩,
         ⟨v.1, by rw [hP_eq]; exact Finset.mem_union_left _ v.2⟩, huv⟩)
    have hTop_nc : ¬ HasTwoColors (fun u : ↥(TL ∪ TR) ↦ c u.1) := by
      intro hT
      obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hT
      exact hP_col (hasTwoColors_iff.mpr
        ⟨⟨u.1, by rw [hP_eq]; exact Finset.mem_union_right _ u.2⟩,
         ⟨v.1, by rw [hP_eq]; exact Finset.mem_union_right _ v.2⟩, huv⟩)
    have hBb := hBot_bot hBot_nc
    have hTb := hTop_bot hTop_nc
    refine ⟨⊥, fun u hu v hv hadj ↦ ?_, fun _ _ h ↦ h.elim, fun h ↦ (hP_col h).elim, fun _ ↦ rfl⟩
    have := hF_in_union u hu v hv hadj
    simp [hBb, hTb] at this

private lemma exists_merge_levelForest {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (k r : ℕ)
    (cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)))
    (hcons : IsAxisConsistent pos cellMap)
    (F : SimpleGraph V) (hF : IsLevelForest pos c k r cellMap F) :
    ∃ F' : SimpleGraph V, F ≤ F' ∧ IsLevelForest pos c k (r + 1) cellMap F' := by
  classical
  let cellG : ℕ → ℕ → SimpleGraph V := fun cx cy ↦
    (exists_merge_step_cell hp k r cellMap hcons F hF cx cy).choose
  have hcellG_spec : ∀ cx cy,
      (∀ u ∈ cellVerts k (r + 1) cellMap cx cy, ∀ v ∈ cellVerts k (r + 1) cellMap cx cy,
        F.Adj u v → (cellG cx cy).Adj u v) ∧
      (∀ u v, (cellG cx cy).Adj u v →
        u ∈ cellVerts k (r + 1) cellMap cx cy ∧ v ∈ cellVerts k (r + 1) cellMap cx cy) ∧
      (HasTwoColors (fun u : cellVerts k (r + 1) cellMap cx cy ↦ c u.1) →
        IsPlaneProperSpanningTree
          (fun u : cellVerts k (r + 1) cellMap cx cy ↦ pos u.1)
          (fun u : cellVerts k (r + 1) cellMap cx cy ↦ c u.1)
          ((cellG cx cy).induce (cellVerts k (r + 1) cellMap cx cy : Set V))) ∧
      (¬ HasTwoColors (fun u : cellVerts k (r + 1) cellMap cx cy ↦ c u.1) → cellG cx cy = ⊥) :=
    fun cx cy ↦ (exists_merge_step_cell hp k r cellMap hcons F hF cx cy).choose_spec
  let F' : SimpleGraph V :=
    { Adj := fun u v ↦
        (cellMap u).1.1 / 2 ^ (r + 1) = (cellMap v).1.1 / 2 ^ (r + 1) ∧
        (cellMap u).2.1 / 2 ^ (r + 1) = (cellMap v).2.1 / 2 ^ (r + 1) ∧
        (cellG ((cellMap u).1.1 / 2 ^ (r + 1)) ((cellMap u).2.1 / 2 ^ (r + 1))).Adj u v
      symm := ⟨fun u v ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, by rw [← h1, ← h2]; exact h3.symm⟩⟩
      loopless := ⟨fun u ⟨_, _, h3⟩ ↦ (cellG _ _).loopless.irrefl u h3⟩ }
  refine ⟨F', ?_, fun u v ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun cx cy ↦ ?_⟩
  · intro u v hadj
    obtain ⟨hx, hy⟩ := hF.1 u v hadj
    have hx' : (cellMap u).1.1 / 2 ^ (r + 1) = (cellMap v).1.1 / 2 ^ (r + 1) := by
      rw [Nat.pow_succ 2 r, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hx]
    have hy' : (cellMap u).2.1 / 2 ^ (r + 1) = (cellMap v).2.1 / 2 ^ (r + 1) := by
      rw [Nat.pow_succ 2 r, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hy]
    refine ⟨hx', hy', (hcellG_spec _ _).1 u ?_ v ?_ hadj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.symm, hy'.symm⟩
  · have hind : F'.induce (cellVerts k (r + 1) cellMap cx cy : Set V) =
        (cellG cx cy).induce (cellVerts k (r + 1) cellMap cx cy : Set V) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨hux, huy⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hvx, hvy⟩ := (Finset.mem_filter.mp hv).2
      simp [F', hux, huy, hvx, hvy]
    refine ⟨fun hcol ↦ by rw [hind]; exact (hcellG_spec cx cy).2.2.1 hcol,
      fun hncol u hu _ _ hadj ↦ ?_⟩
    obtain ⟨hux, huy⟩ := (Finset.mem_filter.mp hu).2
    have h3 := hadj.2.2
    rw [hux, huy, (hcellG_spec cx cy).2.2.2 hncol] at h3
    exact h3.elim

private noncomputable def quadtreeTower {V κ : Type*} [Fintype V]
    (pos : V → EuclideanSpace ℝ (Fin 2)) (c : V → κ) (k : ℕ)
    (cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) : ℕ → SimpleGraph V
  | 0 => by
    classical
    exact if hp : EuclideanSpace.InGeneralPosition pos then
      (exists_leaf_levelForest (c := c) hp k cellMap).choose
    else ⊥
  | r + 1 => by
    classical
    let F := quadtreeTower pos c k cellMap r
    exact if h : EuclideanSpace.InGeneralPosition pos ∧ IsAxisConsistent pos cellMap ∧
        IsLevelForest pos c k r cellMap F then
      (exists_merge_levelForest h.1 k r cellMap h.2.1 F h.2.2).choose
    else F

private lemma quadtreeTower_isLevelForest {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (k : ℕ)
    {cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))}
    (hcons : IsAxisConsistent pos cellMap) (r : ℕ) :
    IsLevelForest pos c k r cellMap (quadtreeTower pos c k cellMap r) := by
  induction r with
  | zero =>
    dsimp only [quadtreeTower]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact (exists_leaf_levelForest (c := c) hp k cellMap).choose_spec
  | succ r ih =>
    dsimp only [quadtreeTower]
    have hcond : EuclideanSpace.InGeneralPosition pos ∧ IsAxisConsistent pos cellMap ∧
        IsLevelForest pos c k r cellMap (quadtreeTower pos c k cellMap r) := ⟨hp, hcons, ih⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact (exists_merge_levelForest hp k r cellMap hcons _ ih).choose_spec.2

private lemma quadtreeTower_mono {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (k : ℕ)
    {cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))}
    (hcons : IsAxisConsistent pos cellMap) (r : ℕ) :
    quadtreeTower pos c k cellMap r ≤ quadtreeTower pos c k cellMap (r + 1) := by
  have ih := quadtreeTower_isLevelForest (c := c) hp k hcons r
  dsimp only [quadtreeTower]
  have hcond : EuclideanSpace.InGeneralPosition pos ∧ IsAxisConsistent pos cellMap ∧
      IsLevelForest pos c k r cellMap (quadtreeTower pos c k cellMap r) := ⟨hp, hcons, ih⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact (exists_merge_levelForest hp k r cellMap hcons _ ih).choose_spec.1

private lemma quadtreeTower_le_of_le {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (k : ℕ)
    {cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))}
    (hcons : IsAxisConsistent pos cellMap) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    quadtreeTower pos c k cellMap r₁ ≤ quadtreeTower pos c k cellMap r₂ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (quadtreeTower_mono hp k hcons _)

private noncomputable def leafCellMap {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (shift : ℝ × ℝ) (v : V) : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) :=
  (⟨cellIdx1D (k + 1) shift.1 (pos v 0), cellIdx1D_lt (k + 1) shift.1 (pos v 0)⟩,
   ⟨cellIdx1D (k + 1) shift.2 (pos v 1), cellIdx1D_lt (k + 1) shift.2 (pos v 1)⟩)

private lemma leafCellMap_axisConsistent {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    (hnorm : IsNormalizedPos pos) (k : ℕ) {shift : ℝ × ℝ}
    (hsx : shift.1 ∈ Set.Icc (0 : ℝ) 1) (hsy : shift.2 ∈ Set.Icc (0 : ℝ) 1) :
    IsAxisConsistent pos (leafCellMap pos k shift) :=
  ⟨fun _ v hlt ↦ cellIdx1D_lt_imp_lt hsx ((isNormalizedPos_iff.mp hnorm).1 v).1 hlt,
   fun _ v hlt ↦ cellIdx1D_lt_imp_lt hsy ((isNormalizedPos_iff.mp hnorm).1 v).2 hlt⟩

private lemma card_edgeFinset_le_levelForest {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    {k r : ℕ} {cellMap : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))}
    {F T_opt : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel T_opt.Adj]
    (hF : IsLevelForest pos c k r cellMap F) (hT_opt : IsProperSpanningTree c T_opt) :
    (by
      classical
      exact (T_opt.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ (cellMap u).1.1 / 2 ^ r = (cellMap v).1.1 / 2 ^ r ∧
            (cellMap u).2.1 / 2 ^ r = (cellMap v).2.1 / 2 ^ r,
          fun _ _ ↦ propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩⟩ e).card) ≤ F.edgeFinset.card := by
  classical
  let cells : Finset (ℕ × ℕ) :=
    Finset.univ.image fun v : V ↦ ((cellMap v).1.1 / 2 ^ r, (cellMap v).2.1 / 2 ^ r)
  let inCell : (G : SimpleGraph V) → [DecidableRel G.Adj] → ℕ × ℕ → Finset (Sym2 V) :=
    fun G _ p ↦ G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ u ∈ cellVerts k r cellMap p.1 p.2 ∧ v ∈ cellVerts k r cellMap p.1 p.2,
        fun _ _ ↦ propext and_comm⟩ e
  let T_in := T_opt.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ (cellMap u).1.1 / 2 ^ r = (cellMap v).1.1 / 2 ^ r ∧
        (cellMap u).2.1 / 2 ^ r = (cellMap v).2.1 / 2 ^ r,
      fun _ _ ↦ propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩⟩ e
  have hT_part : T_in = cells.biUnion (inCell T_opt) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [T_in, cells, inCell, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Sym2.lift_mk, cellVerts]
    constructor
    · rintro ⟨he, hx, hy⟩
      exact ⟨((cellMap u).1.1 / 2 ^ r, (cellMap u).2.1 / 2 ^ r), ⟨u, rfl⟩, he,
        ⟨rfl, rfl⟩, hx.symm, hy.symm⟩
    · rintro ⟨⟨cx, cy⟩, _, he, ⟨hux, huy⟩, hvx, hvy⟩
      exact ⟨he, hux.trans hvx.symm, huy.trans hvy.symm⟩
  have hF_part : F.edgeFinset = cells.biUnion (inCell F) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [cells, inCell, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Sym2.lift_mk, cellVerts]
    constructor
    · intro he
      have hadj : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      obtain ⟨hx, hy⟩ := hF.1 u v hadj
      exact ⟨((cellMap u).1.1 / 2 ^ r, (cellMap u).2.1 / 2 ^ r), ⟨u, rfl⟩, he,
        ⟨rfl, rfl⟩, hx.symm, hy.symm⟩
    · rintro ⟨_, _, he, _⟩
      exact he
  have hdisj_in : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (cells : Set (ℕ × ℕ)).PairwiseDisjoint (inCell G) := by
    intro G _ p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    simp only [inCell, Finset.mem_filter, Sym2.lift_mk, cellVerts, Finset.mem_univ, true_and]
      at he₁ he₂
    exact hne (Prod.ext (he₁.2.1.1.symm.trans he₂.2.1.1) (he₁.2.1.2.symm.trans he₂.2.1.2))
  change T_in.card ≤ F.edgeFinset.card
  rw [hT_part, hF_part, Finset.card_biUnion (hdisj_in T_opt), Finset.card_biUnion (hdisj_in F)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  let C := cellVerts k r cellMap p.1 p.2
  have hcard_eq : ∀ G : SimpleGraph V, [DecidableRel G.Adj] →
      (inCell G p).card = (G.induce (C : Set V)).edgeFinset.card := by
    intro G _
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      simp only [inCell, Finset.mem_filter, Sym2.map_mk, Sym2.lift_mk,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨he, u.2, v.2⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      simp only [inCell, Finset.mem_filter, Sym2.lift_mk, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he
      refine ⟨s(⟨u, he.2.1⟩, ⟨v, he.2.2⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
      exact he.1
  rw [hcard_eq T_opt, hcard_eq F]
  by_cases hcol : HasTwoColors (fun u : C ↦ c u.1)
  · have hF_tree : (F.induce (C : Set V)).IsTree :=
      (isProperSpanningTree_iff.mp (isPlaneProperSpanningTree_iff.mp ((hF.2 p.1 p.2).1 hcol)).1).1
    have hF_card := hF_tree.card_edgeFinset
    have hC_ne : Nonempty C := hcol.nonempty
    have hT_acyc : (T_opt.induce (C : Set V)).IsAcyclic := by
      intro x w hw
      let f : T_opt.induce (C : Set V) →g T_opt := ⟨Subtype.val, fun h ↦ h⟩
      exact hT_opt.isTree.isAcyclic (w.map f) (hw.map Subtype.val_injective)
    have hT_card := card_edgeFinset_add_one_le_of_isAcyclic hT_acyc
    omega
  · have hT_zero : (T_opt.induce (C : Set V)).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      exact hcol (hasTwoColors_iff.mpr ⟨u, v, hT_opt.isProperlyColored.ne_color he⟩)
    rw [hT_zero, Finset.card_empty]
    exact Nat.zero_le _

end QuadtreeHelpers

/-! ### Main Quadtree Construction and Deterministic Charging Bound -/

section QuadtreeMain

variable {V κ : Type*}

/-- The bottom-up shifted quadtree tree on `V` at depth `k` for shift `shift = (x, y)`
(`main.tex:268-297`). -/
noncomputable def quadtreeTree [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2)) (c : V → κ)
    (k : ℕ) (shift : ℝ × ℝ) : SimpleGraph V :=
  quadtreeTower pos c k (leafCellMap pos k shift) (k + 1)

/-- For every normalized general-position point set with at least two colors and every shift
$(x, y) \in [0, 1]^2$, the shifted quadtree algorithm outputs a plane properly colored spanning
tree (`main.tex:297`). -/
theorem isPlaneProperSpanningTree_quadtreeTree [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hnorm : IsNormalizedPos pos) (hp : EuclideanSpace.InGeneralPosition pos)
    (hcol : HasTwoColors c) (k : ℕ) {shift : ℝ × ℝ}
    (hsx : shift.1 ∈ Set.Icc (0 : ℝ) 1) (hsy : shift.2 ∈ Set.Icc (0 : ℝ) 1) :
    IsPlaneProperSpanningTree pos c (quadtreeTree pos c k shift) := by
  have hcons := leafCellMap_axisConsistent hnorm k hsx hsy
  have hlev := quadtreeTower_isLevelForest (c := c) hp k hcons (k + 1)
  have hroot : cellVerts k (k + 1) (leafCellMap pos k shift) 0 0 = Finset.univ := by
    ext v
    simp only [cellVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨Nat.div_eq_of_lt (leafCellMap pos k shift v).1.2,
      Nat.div_eq_of_lt (leafCellMap pos k shift v).2.2⟩
  have hcol_root :
      HasTwoColors (fun u : cellVerts k (k + 1) (leafCellMap pos k shift) 0 0 ↦ c u.1) := by
    obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hcol
    exact hasTwoColors_iff.mpr ⟨⟨u, by rw [hroot]; exact Finset.mem_univ u⟩,
      ⟨v, by rw [hroot]; exact Finset.mem_univ v⟩, huv⟩
  have htree_root := (hlev.2 0 0).1 hcol_root
  let T := quadtreeTree pos c k shift
  have hparts := isPlaneProperSpanningTree_iff.mp htree_root
  have hst := isProperSpanningTree_iff.mp hparts.1
  let e : V ≃ cellVerts k (k + 1) (leafCellMap pos k shift) 0 0 :=
    { toFun := fun v ↦ ⟨v, by rw [hroot]; exact Finset.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : T ≃g T.induce (cellVerts k (k + 1) (leafCellMap pos k shift) 0 0 : Set V) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hT_conn : T.Connected := by
    have : Nonempty V := hcol.nonempty
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hst.1.connected (e x) (e y)
    exact ⟨p.map iso.symm.toHom⟩
  have hT_acyc : T.IsAcyclic := by
    intro v p hp_cyc
    exact hst.1.isAcyclic (p.map iso.toHom) (hp_cyc.map iso.injective)
  have hT_proper : IsProperlyColored c T := isProperlyColored_iff.mpr fun u v huv ↦
    hst.2.ne_color (u := e u) (v := e v) huv
  have hT_plane : IsPlane pos T := by
    rw [isPlane_iff]
    intro e₁ e₂ he₁ he₂ hcr
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [SimpleGraph.mem_edgeSet] at he₁ he₂
    have hcr' : EdgesCross (fun u : cellVerts k (k + 1) (leafCellMap pos k shift) 0 0 ↦ pos u.1)
        s(e u₁, e v₁) s(e u₂, e v₂) := by
      obtain ⟨hne, p, hp₁, hp₂⟩ := edgesCross_iff.mp hcr
      rw [edgeOpenSegment_mk] at hp₁ hp₂
      refine edgesCross_iff.mpr ⟨?_, p, by rw [edgeOpenSegment_mk]; exact hp₁,
        by rw [edgeOpenSegment_mk]; exact hp₂⟩
      intro heq; apply hne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [e.injective h1, e.injective h2]
      · rw [e.injective h1, e.injective h2, Sym2.eq_swap]
    exact (isPlane_iff.mp hparts.2) he₁ he₂ hcr'
  exact isPlaneProperSpanningTree_iff.mpr
    ⟨isProperSpanningTree_iff.mpr ⟨⟨hT_conn, hT_acyc⟩, hT_proper⟩, hT_plane⟩

/-- The weight of `quadtreeTree` is Borel measurable in the shift $(x, y) \in \mathbb{R}^2$. -/
theorem measurable_graphWeight_quadtreeTree [Fintype V]
    (pos : V → EuclideanSpace ℝ (Fin 2)) (c : V → κ) (k : ℕ) :
    Measurable (fun shift : ℝ × ℝ ↦ graphWeight pos (quadtreeTree pos c k shift)) := by
  classical
  let g : (V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) → ℝ :=
    fun m ↦ graphWeight pos (quadtreeTower pos c k m (k + 1))
  change Measurable (fun shift : ℝ × ℝ ↦ g (leafCellMap pos k shift))
  intro s _
  have hpre : (fun shift : ℝ × ℝ ↦ g (leafCellMap pos k shift)) ⁻¹' s =
      ⋃ (m : V → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) (_ : g m ∈ s),
        {shift : ℝ × ℝ | leafCellMap pos k shift = m} := by
    ext shift
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hs ↦ ⟨leafCellMap pos k shift, hs, rfl⟩, fun ⟨m, hm, heq⟩ ↦ heq ▸ hm⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hfib : {shift : ℝ × ℝ | leafCellMap pos k shift = m} =
      ⋂ v : V,
        ((fun shift : ℝ × ℝ ↦ cellIdx1D (k + 1) shift.1 (pos v 0)) ⁻¹' {(m v).1.1}) ∩
        ((fun shift : ℝ × ℝ ↦ cellIdx1D (k + 1) shift.2 (pos v 1)) ⁻¹' {(m v).2.1}) := by
    ext shift
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, Prod.ext_iff, Fin.ext_iff, leafCellMap]
  rw [hfib]
  refine MeasurableSet.iInter fun v ↦ ?_
  have hx : Measurable (fun shift : ℝ × ℝ ↦ cellIdx1D (k + 1) shift.1 (pos v 0)) :=
    (measurable_cellIdx1D (k + 1) (pos v 0)).comp measurable_fst
  have hy : Measurable (fun shift : ℝ × ℝ ↦ cellIdx1D (k + 1) shift.2 (pos v 1)) :=
    (measurable_cellIdx1D (k + 1) (pos v 1)).comp measurable_snd
  exact (hx (MeasurableSet.singleton _)).inter (hy (MeasurableSet.singleton _))

/-- **Tight Deterministic Charging Bound (`main.tex:348-371`)**:
For any normalized general-position point set of size $n \le 2^k$, any shift
$(x, y) \in [0, 1]^2$, and any properly colored spanning tree $T_{\mathrm{opt}}$,
the shifted quadtree tree satisfies
$$|T| \le \sqrt{2}\,|T_{\mathrm{opt}}| + 2\sqrt{2}\,\mathrm{OPT}'(T_{\mathrm{opt}}, k, (x, y)).$$
-/
theorem graphWeight_quadtreeTree_le_tight [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ} {T_opt : SimpleGraph V}
    (hnorm : IsNormalizedPos pos) (hp : EuclideanSpace.InGeneralPosition pos)
    (hcol : HasTwoColors c) {k : ℕ} (hk : Fintype.card V ≤ 2 ^ k)
    {shift : ℝ × ℝ} (hsx : shift.1 ∈ Set.Icc (0 : ℝ) 1) (hsy : shift.2 ∈ Set.Icc (0 : ℝ) 1)
    (hT_opt : IsProperSpanningTree c T_opt) :
    graphWeight pos (quadtreeTree pos c k shift) ≤
      Real.sqrt 2 * graphWeight pos T_opt + 2 * Real.sqrt 2 * optPrime pos T_opt k shift := by
  classical
  let cellMap := leafCellMap pos k shift
  let F : ℕ → SimpleGraph V := quadtreeTower pos c k cellMap
  have hcons := leafCellMap_axisConsistent hnorm k hsx hsy
  have hlev : ∀ r, IsLevelForest pos c k r cellMap (F r) :=
    quadtreeTower_isLevelForest (c := c) hp k hcons
  have hmono : ∀ r, F r ≤ F (r + 1) := quadtreeTower_mono (c := c) hp k hcons
  have hle_top : ∀ r ≤ k + 1, F r ≤ F (k + 1) :=
    fun r hr ↦ quadtreeTower_le_of_le (c := c) hp k hcons hr
  have hT_tree : (F (k + 1)).IsTree :=
    (isProperSpanningTree_iff.mp
      (isPlaneProperSpanningTree_iff.mp
        (isPlaneProperSpanningTree_quadtreeTree hnorm hp hcol k hsx hsy)).1).1
  have hcard_eq : (F (k + 1)).edgeFinset.card = T_opt.edgeFinset.card := by
    have h1 := hT_tree.card_edgeFinset
    have h2 := hT_opt.isTree.card_edgeFinset
    omega
  have hopt_ge_one : (1 : ℝ) ≤ graphWeight pos T_opt :=
    one_le_graphWeight_of_isNormalizedPos hnorm hT_opt.isTree.connected
  -- Telescoping decomposition of `graphWeight pos (F (k + 1))`.
  have htele : graphWeight pos (F (k + 1)) =
      graphWeight pos (F 0) +
        ∑ r ∈ Finset.range (k + 1), (graphWeight pos (F (r + 1)) - graphWeight pos (F r)) := by
    have hsub := Finset.sum_range_sub (fun r ↦ graphWeight pos (F r)) (k + 1)
    linarith
  -- Step 1: Leaf-level bound `graphWeight pos (F 0) ≤ √2 * OPT`.
  have hleaf : graphWeight pos (F 0) ≤ Real.sqrt 2 * graphWeight pos T_opt := by
    rw [graphWeight_eq_sum pos (F 0)]
    have hedge_le : ∀ e ∈ (F 0).edgeFinset, edgeLength pos e ≤ Real.sqrt 2 / (2 : ℝ) ^ k := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨hx, hy⟩ := (hlev 0).1 u v he
      simp only [Nat.pow_zero, Nat.div_one, cellMap, leafCellMap] at hx hy
      have hnorm1 := (isNormalizedPos_iff.mp hnorm).1
      have hd := dist_le_of_same_cell (d := k + 1) hsx hsy
        (hnorm1 u).1 (hnorm1 u).2 (hnorm1 v).1 (hnorm1 v).2 hx hy
      rw [edgeLength_mk]
      have hpow : Real.sqrt 2 * (2 / (2 : ℝ) ^ (k + 1)) = Real.sqrt 2 / (2 : ℝ) ^ k := by
        rw [pow_succ]; field_simp
      linarith
    have hsum_le : ∑ e ∈ (F 0).edgeFinset, edgeLength pos e ≤
        ((F 0).edgeFinset.card : ℝ) * (Real.sqrt 2 / (2 : ℝ) ^ k) := by
      calc
        ∑ e ∈ (F 0).edgeFinset, edgeLength pos e
            ≤ ∑ _e ∈ (F 0).edgeFinset, (Real.sqrt 2 / (2 : ℝ) ^ k) :=
          Finset.sum_le_sum hedge_le
        _ = ((F 0).edgeFinset.card : ℝ) * (Real.sqrt 2 / (2 : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard0 : (F 0).edgeFinset.card ≤ 2 ^ k := by
      have hsub : (F 0).edgeFinset ⊆ (F (k + 1)).edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono (hle_top 0 (Nat.zero_le _)) he
      have hle1 : (F 0).edgeFinset.card ≤ (F (k + 1)).edgeFinset.card := Finset.card_le_card hsub
      have hle2 := hT_tree.card_edgeFinset
      omega
    have hcard0_r : ((F 0).edgeFinset.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hcard0
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hsq2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    calc
      ∑ e ∈ (F 0).edgeFinset, edgeLength pos e
          ≤ ((F 0).edgeFinset.card : ℝ) * (Real.sqrt 2 / (2 : ℝ) ^ k) := hsum_le
      _ ≤ (2 : ℝ) ^ k * (Real.sqrt 2 / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hcard0_r (by positivity)
      _ = Real.sqrt 2 := by field_simp [hpos_pow.ne']
      _ ≤ Real.sqrt 2 * graphWeight pos T_opt := by nlinarith
  -- Step 2: Per-level charging bound for each `r < k + 1`.
  have hstep : ∀ r ∈ Finset.range (k + 1),
      graphWeight pos (F (r + 1)) - graphWeight pos (F r) ≤
        2 * Real.sqrt 2 * optPrimeLevel pos T_opt (k - r) shift := by
    intro r hr
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub_r : (F r).edgeFinset ⊆ (F (r + 1)).edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono (hmono r) he
    have hdiff_eq : graphWeight pos (F (r + 1)) - graphWeight pos (F r) =
        ∑ e ∈ (F (r + 1)).edgeFinset \ (F r).edgeFinset, edgeLength pos e := by
      rw [graphWeight_eq_sum pos (F (r + 1)), graphWeight_eq_sum pos (F r),
        ← Finset.sum_sdiff hsub_r]
      ring
    rw [hdiff_eq]
    have hedge_len : ∀ e ∈ (F (r + 1)).edgeFinset \ (F r).edgeFinset,
        edgeLength pos e ≤ Real.sqrt 2 * (2 / (2 : ℝ) ^ (k - r)) := by
      intro e he
      have he1 : e ∈ (F (r + 1)).edgeFinset := (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1
      obtain ⟨hx, hy⟩ := (hlev (r + 1)).1 u v he1
      have hkr : (k - r) + (r + 1) = k + 1 := by omega
      have hx' : cellIdx1D (k - r) shift.1 (pos u 0) = cellIdx1D (k - r) shift.1 (pos v 0) := by
        have h1 := cellIdx1D_div_pow (k - r) (r + 1) shift.1 (pos u 0)
        have h2 := cellIdx1D_div_pow (k - r) (r + 1) shift.1 (pos v 0)
        rw [hkr] at h1 h2
        simpa [cellMap, leafCellMap, h1, h2] using hx
      have hy' : cellIdx1D (k - r) shift.2 (pos u 1) = cellIdx1D (k - r) shift.2 (pos v 1) := by
        have h1 := cellIdx1D_div_pow (k - r) (r + 1) shift.2 (pos u 1)
        have h2 := cellIdx1D_div_pow (k - r) (r + 1) shift.2 (pos v 1)
        rw [hkr] at h1 h2
        simpa [cellMap, leafCellMap, h1, h2] using hy
      rw [edgeLength_mk]
      have hnorm1 := (isNormalizedPos_iff.mp hnorm).1
      exact dist_le_of_same_cell hsx hsy (hnorm1 u).1 (hnorm1 u).2
        (hnorm1 v).1 (hnorm1 v).2 hx' hy'
    have hsum_diff : ∑ e ∈ (F (r + 1)).edgeFinset \ (F r).edgeFinset, edgeLength pos e ≤
        (((F (r + 1)).edgeFinset \ (F r).edgeFinset).card : ℝ) *
          (Real.sqrt 2 * (2 / (2 : ℝ) ^ (k - r))) := by
      calc
        ∑ e ∈ (F (r + 1)).edgeFinset \ (F r).edgeFinset, edgeLength pos e
            ≤ ∑ _e ∈ (F (r + 1)).edgeFinset \ (F r).edgeFinset,
                (Real.sqrt 2 * (2 / (2 : ℝ) ^ (k - r))) :=
          Finset.sum_le_sum hedge_len
        _ = (((F (r + 1)).edgeFinset \ (F r).edgeFinset).card : ℝ) *
              (Real.sqrt 2 * (2 / (2 : ℝ) ^ (k - r))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    -- Count bound: new edges ≤ edges of `T_opt` crossing level-(k - r) grid lines.
    let sameR : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ (cellMap u).1.1 / 2 ^ r = (cellMap v).1.1 / 2 ^ r ∧
          (cellMap u).2.1 / 2 ^ r = (cellMap v).2.1 / 2 ^ r,
        fun _ _ ↦ propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩⟩
    have hcard_in : (T_opt.edgeFinset.filter sameR).card ≤ (F r).edgeFinset.card :=
      card_edgeFinset_le_levelForest (hlev r) hT_opt
    have hcard_split : (T_opt.edgeFinset.filter sameR).card +
        (T_opt.edgeFinset.filter (fun e ↦ ¬ sameR e)).card = T_opt.edgeFinset.card := by
      have hsdiff : T_opt.edgeFinset.filter (fun e ↦ ¬ sameR e) =
          T_opt.edgeFinset \ T_opt.edgeFinset.filter sameR := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, not_and]
        tauto
      rw [hsdiff, add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcard_top : (F (r + 1)).edgeFinset.card ≤ T_opt.edgeFinset.card := by
      rw [← hcard_eq]
      apply Finset.card_le_card
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono (hle_top (r + 1) (by omega)) he
    have hcard_diff_le : ((F (r + 1)).edgeFinset \ (F r).edgeFinset).card ≤
        (T_opt.edgeFinset.filter (fun e ↦ ¬ sameR e)).card := by
      rw [Finset.card_sdiff_of_subset hsub_r]
      omega
    have hcross_sub : T_opt.edgeFinset.filter (fun e ↦ ¬ sameR e) ⊆
        T_opt.edgeFinset.filter (edgeIntersectsLevelGrid pos (k - r) shift) := by
      intro e he
      obtain ⟨heT, hnot⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨heT, ?_⟩
      induction e using Sym2.ind with | _ u v =>
      rw [edgeIntersectsLevelGrid_mk, intersectsLevelGrid_iff]
      simp only [sameR, Sym2.lift_mk, not_and_or] at hnot
      have hkr1 : ((k - r) + 1) + r = k + 1 := by omega
      rcases hnot with hx | hy
      · left
        have hne : cellIdx1D ((k - r) + 1) shift.1 (pos u 0) ≠
            cellIdx1D ((k - r) + 1) shift.1 (pos v 0) := by
          have h1 := cellIdx1D_div_pow ((k - r) + 1) r shift.1 (pos u 0)
          have h2 := cellIdx1D_div_pow ((k - r) + 1) r shift.1 (pos v 0)
          rw [hkr1] at h1 h2
          simpa [cellMap, leafCellMap, h1, h2] using hx
        exact hitsGrid1D_of_cellIdx1D_ne hsx ((isNormalizedPos_iff.mp hnorm).1 u).1
          ((isNormalizedPos_iff.mp hnorm).1 v).1 hne
      · right
        have hne : cellIdx1D ((k - r) + 1) shift.2 (pos u 1) ≠
            cellIdx1D ((k - r) + 1) shift.2 (pos v 1) := by
          have h1 := cellIdx1D_div_pow ((k - r) + 1) r shift.2 (pos u 1)
          have h2 := cellIdx1D_div_pow ((k - r) + 1) r shift.2 (pos v 1)
          rw [hkr1] at h1 h2
          simpa [cellMap, leafCellMap, h1, h2] using hy
        exact hitsGrid1D_of_cellIdx1D_ne hsy ((isNormalizedPos_iff.mp hnorm).1 u).2
          ((isNormalizedPos_iff.mp hnorm).1 v).2 hne
    have hcard_cross : ((F (r + 1)).edgeFinset \ (F r).edgeFinset).card ≤
        (T_opt.edgeFinset.filter (edgeIntersectsLevelGrid pos (k - r) shift)).card :=
      hcard_diff_le.trans (Finset.card_le_card hcross_sub)
    have hopt_lvl : optPrimeLevel pos T_opt (k - r) shift =
        ((T_opt.edgeFinset.filter (edgeIntersectsLevelGrid pos (k - r) shift)).card : ℝ) *
          ((1 : ℝ) / (2 : ℝ) ^ (k - r)) := by
      rw [optPrimeLevel_eq pos T_opt (k - r) shift, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
    have hcard_cross_r : (((F (r + 1)).edgeFinset \ (F r).edgeFinset).card : ℝ) ≤
        ((T_opt.edgeFinset.filter (edgeIntersectsLevelGrid pos (k - r) shift)).card : ℝ) := by
      exact_mod_cast hcard_cross
    calc
      ∑ e ∈ (F (r + 1)).edgeFinset \ (F r).edgeFinset, edgeLength pos e
          ≤ (((F (r + 1)).edgeFinset \ (F r).edgeFinset).card : ℝ) *
              (Real.sqrt 2 * (2 / (2 : ℝ) ^ (k - r))) := hsum_diff
      _ ≤ ((T_opt.edgeFinset.filter (edgeIntersectsLevelGrid pos (k - r) shift)).card : ℝ) *
            (Real.sqrt 2 * (2 / (2 : ℝ) ^ (k - r))) :=
        mul_le_mul_of_nonneg_right hcard_cross_r (by positivity)
      _ = 2 * Real.sqrt 2 * optPrimeLevel pos T_opt (k - r) shift := by
        rw [hopt_lvl]; ring
  -- Step 3: Sum over all levels `r = 0, ..., k` using `Finset.sum_range_reflect`.
  have hsum_steps : ∑ r ∈ Finset.range (k + 1),
        (graphWeight pos (F (r + 1)) - graphWeight pos (F r)) ≤
      2 * Real.sqrt 2 * optPrime pos T_opt k shift := by
    calc
      ∑ r ∈ Finset.range (k + 1), (graphWeight pos (F (r + 1)) - graphWeight pos (F r))
          ≤ ∑ r ∈ Finset.range (k + 1),
              (2 * Real.sqrt 2 * optPrimeLevel pos T_opt (k - r) shift) :=
        Finset.sum_le_sum hstep
      _ = 2 * Real.sqrt 2 *
            ∑ r ∈ Finset.range (k + 1), optPrimeLevel pos T_opt (k - r) shift := by
        rw [← Finset.mul_sum]
      _ = 2 * Real.sqrt 2 * optPrime pos T_opt k shift := by
        rw [optPrime_eq]
        congr 1
        simpa [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun i ↦ optPrimeLevel pos T_opt i shift) (k + 1)
  change graphWeight pos (F (k + 1)) ≤ _
  linarith

/-- **Deterministic Charging Bound (`main.tex:371`)**:
$|T| \le \sqrt{2}\,|T_{\mathrm{opt}}| + 4\sqrt{2}\,\mathrm{OPT}'(T_{\mathrm{opt}}, k, (x, y))$.
-/
theorem graphWeight_quadtreeTree_le [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ} {T_opt : SimpleGraph V}
    (hnorm : IsNormalizedPos pos) (hp : EuclideanSpace.InGeneralPosition pos)
    (hcol : HasTwoColors c) {k : ℕ} (hk : Fintype.card V ≤ 2 ^ k)
    {shift : ℝ × ℝ} (hsx : shift.1 ∈ Set.Icc (0 : ℝ) 1) (hsy : shift.2 ∈ Set.Icc (0 : ℝ) 1)
    (hT_opt : IsProperSpanningTree c T_opt) :
    graphWeight pos (quadtreeTree pos c k shift) ≤
      Real.sqrt 2 * graphWeight pos T_opt + 4 * Real.sqrt 2 * optPrime pos T_opt k shift := by
  have h1 := graphWeight_quadtreeTree_le_tight hnorm hp hcol hk hsx hsy hT_opt
  have h2 := optPrime_nonneg pos T_opt k shift
  have h3 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

end QuadtreeMain

end Papers.arxiv_2409_11614

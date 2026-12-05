module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.CurveArrangement
public import Papers.arxiv_2402_17322.DavenportSchinzel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant

/-!
# Elementary Subdivision and Combinatorial Run Counting for Curve Outer Faces

This module provides the foundational definitions and combinatorial lemmas supporting the
Guibas–Sharir–Sifrony outer-face complexity theorem (`OuterFaceComplexity.lean`):

## Main definitions

- `curveArrVerts`: finite set of all endpoints and pairwise intersections of a family of
  `s`-intersecting `PlanarCurve`s.
- `CurveSubarc`: a directed subarc on a host curve `idx` over `[a, b] ⊆ [0, 1]`.
- `elemPts`, `elemG`, `elemA`, `elemB`, `elemArc`: the elementary arc subdivision of a finite
  family of `s`-intersecting `PlanarCurve`s at all arrangement vertices.

## Main results

- `dsMax_mul_le_two_mul`: super-linear scaling `λ_t(k) * n ≤ 2 * λ_t(n) * k` for `1 ≤ k ≤ n`.
- `card_curveArrVerts_le`: `|curveArrVerts| ≤ 2|S| + s|S|²`.
- `isArcArrangement_elemArc` and `unionObjects_elemArc`: elementary subarcs form an
  `IsArcArrangement` with the same union as `S`.
- `exists_maximal_runs`, `sum_active_eq_sum_runs`, `card_separated_le_count_dedupAdj`,
  `sum_count_eq_length`, `exists_alt_indices`: combinatorial run-counting lemmas linking maximal
  active boundary runs to `dedupAdj` letter counts.
- `windingSum_constant_on_component_of_div_zero`: any vertex-balanced finite set of `PlanarCurve`s
  has constant total `windingNumber` on every connected component of the complement of its trace.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Metric Set Topology
open TauCeti TauCeti.Contour

/-! ### Davenport–Schinzel scaling helper -/

section DSScaling

/-- Super-linear scaling of Davenport–Schinzel bounds:
for `1 ≤ t` and `1 ≤ k ≤ n`, `λ_t(k) * n ≤ 2 * λ_t(n) * k`. -/
theorem dsMax_mul_le_two_mul {t k n : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkn : k ≤ n) :
    dsMax t k * n ≤ 2 * dsMax t n * k := by
  set q := n / k
  have hq_pos : 1 ≤ q := Nat.div_pos hkn hk
  have hqk_le : q * k ≤ n := Nat.div_mul_le_self n k
  have hn_lt : n < (q + 1) * k := by
    have h1 : n < q * k + k := Nat.lt_div_mul_add (a := n) hk
    have h2 : q * k + k = (q + 1) * k := by ring
    omega
  have hmul_le : q * dsMax t k ≤ dsMax t (q * k) := by
    clear hq_pos hqk_le hn_lt hkn
    induction q with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans (dsMax_add_le ht (m * k) k)
  have hmono : dsMax t (q * k) ≤ dsMax t n := dsMax_mono_right t hqk_le
  have hq_ds : q * dsMax t k ≤ dsMax t n := hmul_le.trans hmono
  have hn_le_2qk : n ≤ 2 * q * k := by nlinarith
  calc dsMax t k * n
      ≤ dsMax t k * (2 * q * k) := Nat.mul_le_mul_left _ hn_le_2qk
    _ = 2 * (q * dsMax t k) * k := by ring
    _ ≤ 2 * dsMax t n * k := by nlinarith

end DSScaling

/-! ### Arrangement vertices and directed curve subarcs -/

section CurveArrDefs

/-- The finite set of arrangement vertices of a finite family of `PlanarCurve`s with
`PairwiseInterBound s S curve`: all curve endpoints and all pairwise intersections. -/
noncomputable def curveArrVerts {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) : Finset ℂ := by
  classical
  exact S.biUnion (fun i ↦ {(curve i).gamma 0, (curve i).gamma 1}) ∪
    S.biUnion fun i ↦ S.biUnion fun j ↦
      if h : i ∈ S ∧ j ∈ S ∧ i ≠ j then
        ((pairwiseInterBound_iff.mp hpw i h.1 j h.2.1 h.2.2).1).toFinset
      else ∅

/-- Membership characterization for `curveArrVerts`. -/
theorem mem_curveArrVerts_iff {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {z : ℂ} :
    z ∈ curveArrVerts S curve hpw ↔
      (∃ i ∈ S, z = (curve i).gamma 0 ∨ z = (curve i).gamma 1) ∨
      (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ z ∈ (curve i).toSet ∩ (curve j).toSet) := by
  classical
  unfold curveArrVerts
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h1 | ⟨i, hi, j, hj, h2⟩)
    · exact Or.inl h1
    · right
      by_cases h : i ∈ S ∧ j ∈ S ∧ i ≠ j
      · rw [dite_eq_left h, Set.Finite.mem_toFinset] at h2
        exact ⟨i, hi, j, hj, h.2.2, h2⟩
      · rw [dite_eq_right h] at h2; exact (Finset.notMem_empty _ h2).elim
  · rintro (h1 | ⟨i, hi, j, hj, hij, hz⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨i, hi, j, hj, ?_⟩
      have h : i ∈ S ∧ j ∈ S ∧ i ≠ j := ⟨hi, hj, hij⟩
      rw [dite_eq_left h, Set.Finite.mem_toFinset]
      exact hz

/-- Upper bound on the number of curve arrangement vertices: `≤ 2|S| + s|S|²`. -/
theorem card_curveArrVerts_le {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) :
    (curveArrVerts S curve hpw).card ≤ 2 * S.card + s * S.card ^ 2 := by
  classical
  unfold curveArrVerts
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · calc (S.biUnion fun i ↦ ({(curve i).gamma 0, (curve i).gamma 1} : Finset ℂ)).card
        ≤ ∑ i ∈ S, ({(curve i).gamma 0, (curve i).gamma 1} : Finset ℂ).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
      _ = 2 * S.card := by simp [mul_comm]
  · let inner (i j : ι) : Finset ℂ :=
      if h : i ∈ S ∧ j ∈ S ∧ i ≠ j then
        ((pairwiseInterBound_iff.mp hpw i h.1 j h.2.1 h.2.2).1).toFinset
      else ∅
    have hcard_inner : ∀ i j, (inner i j).card ≤ s := fun i j ↦ by
      dsimp only [inner]
      split_ifs with h
      · rw [← Set.ncard_eq_toFinset_card _
          (pairwiseInterBound_iff.mp hpw i h.1 j h.2.1 h.2.2).1]
        exact (pairwiseInterBound_iff.mp hpw i h.1 j h.2.1 h.2.2).2
      · simp
    calc (S.biUnion fun i ↦ S.biUnion fun j ↦ inner i j).card
        ≤ ∑ i ∈ S, (S.biUnion fun j ↦ inner i j).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (inner i j).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, s :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcard_inner i j
      _ = s * S.card ^ 2 := by simp [sq]; ring

/-- A directed subarc chord on a host curve `idx` between parameter endpoints `a < b`, traversed
forward (`dir = true`) or backward (`dir = false`). -/
@[ext]
structure CurveSubarc (ι : Type*) where
  /-- Index of the host curve. -/
  idx : ι
  /-- Orientation along the host curve (`true` = forward `[a, b]`, `false` = reversed `[b, a]`). -/
  dir : Bool
  /-- Lower parameter endpoint in `[0, 1]`. -/
  a : ℝ
  /-- Upper parameter endpoint in `[0, 1]`. -/
  b : ℝ
  /-- `0 ≤ a`. -/
  ha : 0 ≤ a
  /-- `a < b`. -/
  hab : a < b
  /-- `b ≤ 1`. -/
  hb : b ≤ 1

namespace CurveSubarc

/-- View a directed `CurveSubarc` as a `PlanarCurve`. -/
def toPlanarCurve {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) : PlanarCurve :=
  if ch.dir then (curve ch.idx).subarc ch.ha ch.hab ch.hb
  else ((curve ch.idx).subarc ch.ha ch.hab ch.hb).reverse

/-- Start point of a directed `CurveSubarc`. -/
def src {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) : ℂ :=
  (ch.toPlanarCurve curve).gamma 0

/-- End point of a directed `CurveSubarc`. -/
def dst {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) : ℂ :=
  (ch.toPlanarCurve curve).gamma 1

/-- The trace of a `CurveSubarc` is a subset of its host curve trace. -/
theorem toSet_subset {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    (ch.toPlanarCurve curve).toSet ⊆ (curve ch.idx).toSet := by
  unfold toPlanarCurve
  have hsub : ((curve ch.idx).subarc ch.ha ch.hab ch.hb).toSet ⊆ (curve ch.idx).toSet := by
    rw [PlanarCurve.subarc_toSet, PlanarCurve.toSet_eq]
    exact Set.image_mono (Set.Icc_subset_Icc ch.ha ch.hb)
  cases ch.dir
  · simpa using hsub
  · simpa using hsub

/-- Formula for `ch.src curve`. -/
theorem src_eq {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    ch.src curve = if ch.dir then (curve ch.idx).gamma ch.a else (curve ch.idx).gamma ch.b := by
  unfold src toPlanarCurve
  cases ch.dir <;> simp

/-- Formula for `ch.dst curve`. -/
theorem dst_eq {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    ch.dst curve = if ch.dir then (curve ch.idx).gamma ch.b else (curve ch.idx).gamma ch.a := by
  unfold dst toPlanarCurve
  cases ch.dir <;> simp

/-- Definitional expansion of `CurveSubarc.toPlanarCurve`. -/
theorem toPlanarCurve_eq {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    ch.toPlanarCurve curve =
      if ch.dir then (curve ch.idx).subarc ch.ha ch.hab ch.hb
      else ((curve ch.idx).subarc ch.ha ch.hab ch.hb).reverse := by
  rfl

/-- The starting point of `ch.toPlanarCurve curve` is `ch.src curve`. -/
theorem gamma_zero_eq_src {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    (ch.toPlanarCurve curve).gamma 0 = ch.src curve := by
  rfl

/-- The ending point of `ch.toPlanarCurve curve` is `ch.dst curve`. -/
theorem gamma_one_eq_dst {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    (ch.toPlanarCurve curve).gamma 1 = ch.dst curve := by
  rfl

end CurveSubarc

/-- Every non-empty open parameter interval `(a, b) ⊆ [0, 1]` on a `PlanarCurve` contains a
regular point `u ∈ (a, b)` where `c.gamma` has a nonzero derivative `v`. -/
theorem PlanarCurve.exists_regular_pt_on_Ioo (c : PlanarCurve) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ (u : ℝ) (v : ℂ), u ∈ Set.Ioo a b ∧ v ≠ 0 ∧ HasDerivAt c.gamma v u := by
  let sub := c.subarc ha hab hb
  obtain ⟨s₀, hs₀, w₀, hw₀, hd₀⟩ := sub.exists_regular_pt
  let u : ℝ := AffineMap.lineMap a b s₀
  have hu_oo : u ∈ Set.Ioo a b := by
    simp only [u, AffineMap.lineMap_apply_ring']
    exact ⟨by nlinarith [hs₀.1, hab], by nlinarith [hs₀.2, hab]⟩
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (b - a)⁻¹ u := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id u).sub_const a).div_const (b - a)
  have hval : (u - a) / (b - a) = s₀ := by
    simp only [u, AffineMap.lineMap_apply_ring']
    field_simp [hlen.ne']; ring
  have hd_s : HasDerivAt sub.gamma w₀ ((u - a) / (b - a)) := by rwa [hval]
  have hcomp := hd_s.scomp u hlin
  have heq : (sub.gamma ∘ fun x : ℝ ↦ (x - a) / (b - a)) = c.gamma := by
    ext x
    simp only [Function.comp_apply, sub, PlanarCurve.subarc_gamma, AffineMap.lineMap_apply_ring']
    congr 1; field_simp [hlen.ne']; ring
  rw [heq] at hcomp
  exact ⟨u, (b - a)⁻¹ • w₀, hu_oo, smul_ne_zero (inv_ne_zero hlen.ne') hw₀, hcomp⟩

end CurveArrDefs

/-! ### Elementary subdivision at arrangement vertices -/

section ElemSubdiv

private theorem finite_preimage_Icc_curve {c : PlanarCurve} {V : Set ℂ} (hV : V.Finite) :
    ({t ∈ Set.Icc (0 : ℝ) 1 | c.gamma t ∈ V}).Finite := by
  have hinj : Function.Injective (fun t : Set.Icc (0 : ℝ) 1 ↦ c.gamma t.1) :=
    fun a b h ↦ Subtype.ext (c.inj a.2 b.2 h)
  have h1 : ((fun t : Set.Icc (0 : ℝ) 1 ↦ c.gamma t.1) ⁻¹' V).Finite := hV.preimage hinj.injOn
  exact (h1.image Subtype.val).subset fun t ht ↦ ⟨⟨t, ht.1⟩, ht.2, rfl⟩

/-- Sorted list of parameter values in `[0, 1]` on curve `i` mapping into `curveArrVerts`. -/
noncomputable def elemPts {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (i : ι) : List ℝ :=
  (finite_preimage_Icc_curve (c := curve i)
    (curveArrVerts S curve hpw).finite_toSet).toFinset.sort (· ≤ ·)

/-- Membership in `elemPts` characterizes preimages of `curveArrVerts` in `[0, 1]`. -/
theorem mem_elemPts_iff {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (i : ι) {t : ℝ} :
    t ∈ elemPts S curve hpw i ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ (curve i).gamma t ∈ curveArrVerts S curve hpw := by
  unfold elemPts
  rw [Finset.mem_sort, Set.Finite.mem_toFinset]
  rfl

/-- Every `i ∈ S` has at least two arrangement-vertex parameter values (`0` and `1`). -/
theorem elemPts_length_ge_two {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {i : ι} (hi : i ∈ S) :
    2 ≤ (elemPts S curve hpw i).length := by
  let pf := (finite_preimage_Icc_curve (c := curve i)
    (curveArrVerts S curve hpw).finite_toSet).toFinset
  have h0 : (0 : ℝ) ∈ pf := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨le_rfl, zero_le_one⟩, (mem_curveArrVerts_iff hpw).mpr (Or.inl ⟨i, hi, Or.inl rfl⟩)⟩
  have h1 : (1 : ℝ) ∈ pf := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨zero_le_one, le_rfl⟩, (mem_curveArrVerts_iff hpw).mpr (Or.inl ⟨i, hi, Or.inr rfl⟩)⟩
  have hcard : 2 ≤ pf.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ pf := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0
      · rw [Finset.mem_singleton.mp hx']; exact h1
    calc 2 = ({(0 : ℝ), 1} : Finset ℝ).card := by norm_num
      _ ≤ pf.card := Finset.card_le_card hsub
  simpa [elemPts, pf] using hcard

/-- Entries of `elemPts` are strictly increasing. -/
theorem elemPts_strict {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (i : ι) {a b : ℕ}
    (ha : a < (elemPts S curve hpw i).length) (hb : b < (elemPts S curve hpw i).length)
    (hab : a < b) :
    (elemPts S curve hpw i)[a]'ha < (elemPts S curve hpw i)[b]'hb := by
  let pf := (finite_preimage_Icc_curve (c := curve i)
    (curveArrVerts S curve hpw).finite_toSet).toFinset
  change (pf.sort (· ≤ ·))[a]'ha < (pf.sort (· ≤ ·))[b]'hb
  have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort pf (· ≤ ·)) a b ha hb hab
  have hne : (pf.sort (· ≤ ·))[a]'ha ≠ (pf.sort (· ≤ ·))[b]'hb := fun h ↦
    hab.ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup pf (· ≤ ·))).mp h)
  exact lt_of_le_of_ne hle hne

/-- Every entry of `elemPts` lies in `[0, 1]` and maps into `curveArrVerts`. -/
theorem elemPts_mem_Icc {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (i : ι) {a : ℕ}
    (ha : a < (elemPts S curve hpw i).length) :
    (elemPts S curve hpw i)[a]'ha ∈ Set.Icc (0 : ℝ) 1 ∧
      (curve i).gamma ((elemPts S curve hpw i)[a]'ha) ∈ curveArrVerts S curve hpw :=
  (mem_elemPts_iff hpw i).mp (List.getElem_mem ha)

/-- The first entry of `elemPts S curve hpw i` (`i ∈ S`) is `0`. -/
theorem elemPts_first {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {i : ι} (hi : i ∈ S)
    (h0 : 0 < (elemPts S curve hpw i).length) :
    (elemPts S curve hpw i)[0]'h0 = 0 := by
  have hm0 : (0 : ℝ) ∈ elemPts S curve hpw i :=
    (mem_elemPts_iff hpw i).mpr
      ⟨⟨le_rfl, zero_le_one⟩, (mem_curveArrVerts_iff hpw).mpr (Or.inl ⟨i, hi, Or.inl rfl⟩)⟩
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm0
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hkeq
  · have hlt := elemPts_strict hpw i h0 hk hkpos
    have hge := (elemPts_mem_Icc hpw i h0).1.1
    linarith

/-- The last entry of `elemPts S curve hpw i` (`i ∈ S`) is `1`. -/
theorem elemPts_last {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {i : ι} (hi : i ∈ S)
    (hl : (elemPts S curve hpw i).length - 1 < (elemPts S curve hpw i).length) :
    (elemPts S curve hpw i)[(elemPts S curve hpw i).length - 1]'hl = 1 := by
  have hm1 : (1 : ℝ) ∈ elemPts S curve hpw i :=
    (mem_elemPts_iff hpw i).mpr
      ⟨⟨zero_le_one, le_rfl⟩, (mem_curveArrVerts_iff hpw).mpr (Or.inl ⟨i, hi, Or.inr rfl⟩)⟩
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm1
  rcases eq_or_lt_of_le (Nat.le_pred_of_lt hk) with rfl | hklt
  · exact hkeq
  · have hlt := elemPts_strict hpw i hk hl hklt
    have hle := (elemPts_mem_Icc hpw i hl).1.2
    linarith

/-- Index set of elementary subarcs `(i, k)` with `i ∈ S` and `k + 1 < (elemPts i).length`. -/
@[expose] noncomputable def elemG {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) : Finset (ι × ℕ) := by
  classical
  exact S.biUnion fun i ↦ (Finset.range ((elemPts S curve hpw i).length - 1)).image (i, ·)

/-- Membership characterization for `elemG`. -/
theorem mem_elemG_iff {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ} :
    e ∈ elemG S curve hpw ↔ e.1 ∈ S ∧ e.2 + 1 < (elemPts S curve hpw e.1).length := by
  classical
  rcases e with ⟨i, k⟩
  simp only [elemG, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', k', hk', rfl, rfl⟩
    have := elemPts_length_ge_two hpw hi'
    exact ⟨hi', by omega⟩
  · rintro ⟨hi, hk⟩
    exact ⟨i, hi, k, by omega, rfl, rfl⟩

/-- Summation over `elemG S curve hpw` decomposes as a nested sum over curves `i ∈ S` and
elementary subarc indices `k < (elemPts S curve hpw i).length - 1`. -/
theorem sum_elemG {ι M : Type*} [AddCommMonoid M] {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (f : ι × ℕ → M) :
    ∑ e ∈ elemG S curve hpw, f e =
      ∑ i ∈ S, ∑ k ∈ Finset.range ((elemPts S curve hpw i).length - 1), f (i, k) := by
  classical
  rw [elemG, Finset.sum_biUnion (by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, -, heq⟩ := Finset.mem_image.mp h2
    exact hne (congrArg Prod.fst heq).symm)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.snd h)]

/-- Lower parameter endpoint of elementary subarc `e`. -/
@[expose] noncomputable def elemA {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (e : ι × ℕ) : ℝ :=
  if h : e.2 + 1 < (elemPts S curve hpw e.1).length then
    (elemPts S curve hpw e.1)[e.2]'(by omega)
  else 0

/-- Upper parameter endpoint of elementary subarc `e`. -/
@[expose] noncomputable def elemB {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (e : ι × ℕ) : ℝ :=
  if h : e.2 + 1 < (elemPts S curve hpw e.1).length then
    (elemPts S curve hpw e.1)[e.2 + 1]'h
  else 1

/-- Lower parameter endpoint of a valid elementary subarc `e`. -/
theorem elemA_of_lt {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ}
    (hk : e.2 + 1 < (elemPts S curve hpw e.1).length) :
    elemA S curve hpw e = (elemPts S curve hpw e.1)[e.2]'(by omega) := by
  simp only [elemA, dite_eq_left hk]

/-- Upper parameter endpoint of a valid elementary subarc `e`. -/
theorem elemB_of_lt {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ}
    (hk : e.2 + 1 < (elemPts S curve hpw e.1).length) :
    elemB S curve hpw e = (elemPts S curve hpw e.1)[e.2 + 1]'hk := by
  simp only [elemB, dite_eq_left hk]

/-- Lower parameter endpoint of a valid elementary subarc `(i, k)`. -/
theorem elemA_pair_of_lt {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {i : ι} {k : ℕ}
    (hk : k + 1 < (elemPts S curve hpw i).length) :
    elemA S curve hpw (i, k) = (elemPts S curve hpw i)[k]'(by omega) :=
  elemA_of_lt hpw (e := (i, k)) hk

/-- Upper parameter endpoint of a valid elementary subarc `(i, k)`. -/
theorem elemB_pair_of_lt {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {i : ι} {k : ℕ}
    (hk : k + 1 < (elemPts S curve hpw i).length) :
    elemB S curve hpw (i, k) = (elemPts S curve hpw i)[k + 1]'hk :=
  elemB_of_lt hpw (e := (i, k)) hk

/-- Valid parameter bounds `0 ≤ elemA e < elemB e ≤ 1` for every `e ∈ elemG`. -/
theorem elem_valid {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ} (he : e ∈ elemG S curve hpw) :
    0 ≤ elemA S curve hpw e ∧ elemA S curve hpw e < elemB S curve hpw e ∧
      elemB S curve hpw e ≤ 1 := by
  have hk := (mem_elemG_iff hpw).mp he
  simp only [elemA, elemB, dite_eq_left hk.2]
  exact ⟨(elemPts_mem_Icc hpw e.1 (by omega)).1.1,
    elemPts_strict hpw e.1 (by omega) hk.2 (Nat.lt_succ_self _),
    (elemPts_mem_Icc hpw e.1 hk.2).1.2⟩

/-- Elementary `PlanarCurve` subarc indexed by `e ∈ elemG`. -/
@[expose] noncomputable def elemArc {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (e : ι × ℕ) : PlanarCurve := by
  classical
  exact if h : e ∈ elemG S curve hpw then
    (curve e.1).subarc (elem_valid hpw h).1 (elem_valid hpw h).2.1 (elem_valid hpw h).2.2
  else curve e.1

/-- Subarc formula for `elemArc e` when `e ∈ elemG`. -/
theorem elemArc_of_mem {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ} (he : e ∈ elemG S curve hpw) :
    elemArc S curve hpw e =
      (curve e.1).subarc (elem_valid hpw he).1 (elem_valid hpw he).2.1 (elem_valid hpw he).2.2 := by
  classical
  simp only [elemArc, dite_eq_left he]

/-- Gamma formula for `elemArc e` when `e ∈ elemG`. -/
theorem elemArc_gamma {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ} (he : e ∈ elemG S curve hpw)
    (t : ℝ) :
    (elemArc S curve hpw e).gamma t =
      (curve e.1).gamma (AffineMap.lineMap (elemA S curve hpw e) (elemB S curve hpw e) t) := by
  classical
  simp only [elemArc, dite_eq_left he, PlanarCurve.subarc_gamma]

/-- Trace of `elemArc e` when `e ∈ elemG`. -/
theorem elemArc_toSet {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ} (he : e ∈ elemG S curve hpw) :
    (elemArc S curve hpw e).toSet =
      (curve e.1).gamma '' Set.Icc (elemA S curve hpw e) (elemB S curve hpw e) := by
  classical
  simp only [elemArc, dite_eq_left he, PlanarCurve.subarc_toSet]

/-- Open interior of `elemArc e` when `e ∈ elemG`. -/
theorem elemArc_openInterior {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} (hpw : PairwiseInterBound s S curve) {e : ι × ℕ} (he : e ∈ elemG S curve hpw) :
    (elemArc S curve hpw e).openInterior =
      (curve e.1).gamma '' Set.Ioo (elemA S curve hpw e) (elemB S curve hpw e) := by
  classical
  simp only [elemArc, dite_eq_left he, PlanarCurve.subarc_openInterior]

/-- The union of all elementary subarcs equals the union of the original family `S`. -/
theorem unionObjects_elemArc {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) :
    unionObjects (fun e ↦ (elemArc S curve hpw e).toSet) (elemG S curve hpw) =
      unionObjects (fun i ↦ (curve i).toSet) S := by
  classical
  ext z
  simp only [mem_unionObjects_iff]
  constructor
  · rintro ⟨e, he, hze⟩
    rw [elemArc_toSet hpw he] at hze
    obtain ⟨t, ht, rfl⟩ := hze
    have hv := elem_valid hpw he
    exact ⟨e.1, ((mem_elemG_iff hpw).mp he).1,
      (curve e.1).toSet_eq ▸ ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩, rfl⟩⟩
  · rintro ⟨i, hi, hzi⟩
    rw [PlanarCurve.toSet_eq] at hzi
    obtain ⟨t, ht, rfl⟩ := hzi
    set pts := elemPts S curve hpw i with hpts_def
    have hlen2 : 2 ≤ pts.length := elemPts_length_ge_two hpw hi
    have hlen2' : 2 ≤ (elemPts S curve hpw i).length := hlen2
    have hex_k : ∃ (k : ℕ) (hk : k + 1 < pts.length),
        pts[k]'(by omega) ≤ t ∧ t ≤ pts[k + 1]'hk := by
      let J : Finset ℕ := (Finset.range (pts.length - 1)).filter fun k ↦
        if hk : k < pts.length then pts[k]'hk ≤ t else False
      have hJ_ne : J.Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [dite_eq_left (by omega : 0 < pts.length)]
        have h0 : pts[0]'(by omega) = 0 := elemPts_first hpw hi (by omega)
        rw [h0]; exact ht.1
      let k := J.max' hJ_ne
      have hk_mem := Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)
      have hk_lt : k + 1 < pts.length := by
        have := Finset.mem_range.mp hk_mem.1; omega
      have hk_le : pts[k]'(by omega) ≤ t := by
        have h2 := hk_mem.2
        rw [dite_eq_left (by omega : k < pts.length)] at h2
        exact h2
      refine ⟨k, hk_lt, hk_le, ?_⟩
      by_cases hk_last : k + 1 = pts.length - 1
      · have hlast : pts[pts.length - 1]'(by omega) = 1 := elemPts_last hpw hi (by omega)
        have : pts[k + 1]'hk_lt = 1 := by
          simpa [hk_last] using hlast
        rw [this]; exact ht.2
      · by_contra hgt
        push Not at hgt
        have hmem_succ : k + 1 ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by
            rw [dite_eq_left hk_lt]; exact hgt.le⟩
        have := Finset.le_max' J (k + 1) hmem_succ
        omega
    obtain ⟨k, hk_lt, h1, h2⟩ := hex_k
    have he : (i, k) ∈ elemG S curve hpw := (mem_elemG_iff hpw).mpr ⟨hi, hk_lt⟩
    refine ⟨(i, k), he, ?_⟩
    rw [elemArc_toSet hpw he]
    exact ⟨t, ⟨by simpa [elemA, dite_eq_left hk_lt, pts] using h1,
      by simpa [elemB, dite_eq_left hk_lt, pts] using h2⟩, rfl⟩

/-- The elementary subarcs form an `IsArcArrangement`: open interiors are pairwise disjoint from
all other elementary subarc traces. -/
theorem isArcArrangement_elemArc {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) :
    IsArcArrangement (elemG S curve hpw) (elemArc S curve hpw) := by
  rw [isArcArrangement_iff]
  intro e₁ he₁ e₂ he₂ hne
  rw [elemArc_openInterior hpw he₁, elemArc_toSet hpw he₂, Set.disjoint_left]
  rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hteq⟩
  have hv₁ := elem_valid hpw he₁
  have hv₂ := elem_valid hpw he₂
  have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hv₁.1.trans ht₁.1.le, ht₁.2.le.trans hv₁.2.2⟩
  have ht₂_icc : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hv₂.1.trans ht₂.1, ht₂.2.trans hv₂.2.2⟩
  by_cases hsame : e₁.1 = e₂.1
  · rcases e₁ with ⟨i, k₁⟩; rcases e₂ with ⟨i₂, k₂⟩; dsimp only at hsame; subst hsame
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    have ht_eq : t₁ = t₂ := (curve i).inj ht₁_icc ht₂_icc hteq.symm
    subst ht_eq
    have hk1 : k₁ + 1 < (elemPts S curve hpw i).length := ((mem_elemG_iff hpw).mp he₁).2
    have hk2 : k₂ + 1 < (elemPts S curve hpw i).length := ((mem_elemG_iff hpw).mp he₂).2
    simp only [elemA, elemB, dite_eq_left hk1, dite_eq_left hk2] at ht₁ ht₂
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hle : (elemPts S curve hpw i)[k₁ + 1]'hk1 ≤ (elemPts S curve hpw i)[k₂]'(by omega) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · subst heq; exact le_rfl
        · exact (elemPts_strict hpw i hk1 (by omega) hlt').le
      linarith [ht₁.2, ht₂.1]
    · have hle : (elemPts S curve hpw i)[k₂ + 1]'hk2 ≤ (elemPts S curve hpw i)[k₁]'(by omega) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · subst heq; exact le_rfl
        · exact (elemPts_strict hpw i hk2 (by omega) hlt').le
      linarith [ht₁.1, ht₂.2]
  · have hz_in_V : (curve e₁.1).gamma t₁ ∈ curveArrVerts S curve hpw :=
      (mem_curveArrVerts_iff hpw).mpr (Or.inr
        ⟨e₁.1, ((mem_elemG_iff hpw).mp he₁).1, e₂.1, ((mem_elemG_iff hpw).mp he₂).1, hsame,
          (curve e₁.1).toSet_eq ▸ ⟨t₁, ht₁_icc, rfl⟩,
          (curve e₂.1).toSet_eq ▸ ⟨t₂, ht₂_icc, hteq⟩⟩)
    have ht₁_mem : t₁ ∈ elemPts S curve hpw e₁.1 :=
      (mem_elemPts_iff hpw e₁.1).mpr ⟨ht₁_icc, hz_in_V⟩
    obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp ht₁_mem
    have hk1 := ((mem_elemG_iff hpw).mp he₁).2
    simp only [elemA, elemB, dite_eq_left hk1] at ht₁
    rcases lt_trichotomy r e₁.2 with hlt | rfl | hgt
    · linarith [elemPts_strict hpw e₁.1 hr (by omega) hlt, ht₁.1]
    · linarith [ht₁.1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt'
      · linarith [ht₁.2]
      · linarith [elemPts_strict hpw e₁.1 hk1 hr hgt', ht₁.2]

end ElemSubdiv

/-! ### Combinatorial run partitioning and `dedupAdj` counting lemmas -/

section RunCounting

/-- Partition the `true` positions of `P : Fin L → Bool` into strictly separated maximal contiguous
intervals `(a, b)`. -/
theorem exists_maximal_runs : ∀ {L : ℕ} (P : Fin L → Bool),
    ∃ runs : List (ℕ × ℕ),
      (∀ r ∈ runs, r.1 ≤ r.2 ∧ r.2 < L ∧
        ∀ k (hk : k < L), r.1 ≤ k → k ≤ r.2 → P ⟨k, hk⟩ = true) ∧
      (∀ i (hi : i + 1 < runs.length),
        (runs[i]'(by omega)).2 + 1 < (runs[i + 1]'hi).1 ∧
        ∀ hlt : (runs[i]'(by omega)).2 + 1 < L,
          P ⟨(runs[i]'(by omega)).2 + 1, hlt⟩ = false) ∧
      (∀ k : Fin L, P k = true ↔ ∃ r ∈ runs, r.1 ≤ k.1 ∧ k.1 ≤ r.2)
  | 0, _ => ⟨[], by simp, by simp, fun k ↦ Fin.elim0 k⟩
  | L + 1, P => by
    obtain ⟨runs, hmem, hsep, hiff⟩ := exists_maximal_runs (fun k : Fin L ↦ P ⟨k.1, by omega⟩)
    by_cases hlast : P ⟨L, Nat.lt_succ_self L⟩ = true
    · by_cases hne : runs ≠ []
      · have hpos : 0 < runs.length := List.length_pos_of_ne_nil hne
        let pref := runs.take (runs.length - 1)
        let last := runs[runs.length - 1]'(by omega)
        have hruns_eq : runs = pref ++ [last] := by
          have h1 := List.take_append_drop (runs.length - 1) runs
          have hdrop : runs.drop (runs.length - 1) = [last] := by
            refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
            have hj0 : j = 0 := by simp at hj2; omega
            subst hj0; simp [last]
          rw [← hdrop]; exact h1.symm
        have hlast_mem : last ∈ runs := List.getElem_mem (by omega)
        have hlast_spec := hmem last hlast_mem
        by_cases hadj : last.2 + 1 = L
        · refine ⟨pref ++ [(last.1, L)], ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hp | hs
            · have hm := hmem r (List.mem_of_mem_take hp)
              exact ⟨hm.1, by omega, fun k hk h1 h2 ↦ hm.2.2 k (by omega) h1 h2⟩
            · rw [List.mem_singleton.mp hs]
              refine ⟨by omega, Nat.lt_succ_self L, fun k hk h1 h2 ↦ ?_⟩
              rcases eq_or_lt_of_le h2 with rfl | hlt
              · exact hlast
              · exact hlast_spec.2.2 k (by omega) h1 (by omega)
          · intro i hi
            have hplen : pref.length = runs.length - 1 := by simp [pref]
            simp only [List.length_append, List.length_singleton, hplen] at hi
            have hi_runs : i + 1 < runs.length := by omega
            have hsi := hsep i hi_runs
            have hnext_lt : (runs[i]'(by omega)).2 + 1 < L := by
              have h1 := hmem (runs[i + 1]'hi_runs) (List.getElem_mem hi_runs)
              have h2 := hsi.1
              omega
            by_cases hi1 : i + 1 < pref.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
              simpa [pref] using ⟨hsi.1, fun _ ↦ hsi.2 hnext_lt⟩
            · have hieq : i + 1 = runs.length - 1 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hz : i + 1 - pref.length = 0 := by omega
              simp only [hz, List.getElem_singleton, pref, List.getElem_take]
              have hlast_eq : (runs[i + 1]'hi_runs).1 = last.1 := by simp [last, hieq]
              exact ⟨hlast_eq ▸ hsi.1, fun _ ↦ hsi.2 hnext_lt⟩
          · intro k
            by_cases hkL : k.1 = L
            · have hk_eq : k = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hkL
              rw [hk_eq, hlast]
              exact ⟨fun _ ↦ ⟨(last.1, L), List.mem_append_right _ List.mem_cons_self,
                by omega, le_rfl⟩, fun _ ↦ rfl⟩
            · have hk_lt : k.1 < L := by omega
              rw [show P k = P ⟨k.1, by omega⟩ from rfl, hiff ⟨k.1, hk_lt⟩]
              constructor
              · rintro ⟨r, hr, h1, h2⟩
                rw [hruns_eq] at hr
                rcases List.mem_append.mp hr with hp | hs
                · exact ⟨r, List.mem_append_left _ hp, h1, h2⟩
                · rw [List.mem_singleton.mp hs] at h1 h2
                  exact ⟨(last.1, L), List.mem_append_right _ List.mem_cons_self, h1, by omega⟩
              · rintro ⟨r, hr, h1, h2⟩
                rcases List.mem_append.mp hr with hp | hs
                · exact ⟨r, List.mem_of_mem_take hp, h1, h2⟩
                · rw [List.mem_singleton.mp hs] at h1 h2
                  exact ⟨last, hlast_mem, h1, by omega⟩
        · refine ⟨runs ++ [(L, L)], ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with h1 | h2
            · have hm := hmem r h1
              exact ⟨hm.1, by omega, fun k hk a b ↦ hm.2.2 k (by omega) a b⟩
            · rw [List.mem_singleton.mp h2]
              refine ⟨le_rfl, Nat.lt_succ_self L, fun k hk a b ↦ ?_⟩
              have hkeq : k = L := by omega
              subst hkeq; exact hlast
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hi1 : i + 1 < runs.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
              have hsi := hsep i hi1
              have hnext_lt : (runs[i]'(by omega)).2 + 1 < L := by
                have h1 := hmem (runs[i + 1]'hi1) (List.getElem_mem hi1)
                have h2 := hsi.1
                omega
              exact ⟨hsi.1, fun _ ↦ hsi.2 hnext_lt⟩
            · have hieq : i = runs.length - 1 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hz : i + 1 - runs.length = 0 := by omega
              simp only [hz, List.getElem_singleton]
              have hget_last : runs[i]'(by omega) = last := by simp [last, hieq]
              rw [hget_last]
              refine ⟨by omega, fun _ ↦ ?_⟩
              by_contra htr
              have htr' : P ⟨last.2 + 1, by omega⟩ = true := by
                cases h : P ⟨last.2 + 1, by omega⟩ <;> simp_all
              obtain ⟨r, hr, hr1, hr2⟩ := (hiff ⟨last.2 + 1, by omega⟩).mp htr'
              dsimp only at hr1 hr2
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
              have hj_lt : j < runs.length - 1 := by
                rcases eq_or_lt_of_le (Nat.le_pred_of_lt hj) with heq | hlt
                · have : runs[j]'hj = last := by simp [last, heq]
                  rw [this] at hr2; omega
                · exact hlt
              have hmono : ∀ a b (ha : a < runs.length) (hb : b < runs.length), a < b →
                  (runs[a]'ha).2 < (runs[b]'hb).2 := by
                intro a b ha hb hab
                induction b with
                | zero => omega
                | succ b ihb =>
                  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
                  · have h1 := (hsep a hb).1
                    have h2 := (hmem (runs[a + 1]'hb) (List.getElem_mem hb)).1
                    omega
                  · have h1 := ihb (by omega) hlt
                    have h2 := (hsep b hb).1
                    have h3 := (hmem (runs[b + 1]'hb) (List.getElem_mem hb)).1
                    omega
              have := hmono j (runs.length - 1) hj (by omega) hj_lt
              change (runs[j]'hj).2 < last.2 at this
              omega
          · intro k
            by_cases hkL : k.1 = L
            · have hk_eq : k = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hkL
              rw [hk_eq, hlast]
              exact ⟨fun _ ↦ ⟨(L, L), List.mem_append_right _ List.mem_cons_self, le_rfl, le_rfl⟩,
                fun _ ↦ rfl⟩
            · have hk_lt : k.1 < L := by omega
              rw [show P k = P ⟨k.1, by omega⟩ from rfl, hiff ⟨k.1, hk_lt⟩]
              constructor
              · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, List.mem_append_left _ hr, h1, h2⟩
              · rintro ⟨r, hr, h1, h2⟩
                rcases List.mem_append.mp hr with hp | hs
                · exact ⟨r, hp, h1, h2⟩
                · rw [List.mem_singleton.mp hs] at h1; omega
      · push Not at hne
        subst hne
        refine ⟨[(L, L)], ?_, by simp, fun k ↦ ?_⟩
        · intro r hr; rw [List.mem_singleton.mp hr]
          refine ⟨le_rfl, Nat.lt_succ_self L, fun k hk h1 h2 ↦ ?_⟩
          have : k = L := by omega
          subst this; exact hlast
        · by_cases hkL : k.1 = L
          · have hk_eq : k = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hkL
            rw [hk_eq, hlast]; simp
          · have hfalse : P ⟨k.1, by omega⟩ = false := by
              cases h : P ⟨k.1, by omega⟩
              · rfl
              · obtain ⟨r, hr, -⟩ := (hiff ⟨k.1, by omega⟩).mp h; cases hr
            change P ⟨k.1, by omega⟩ = true ↔ _
            rw [hfalse]; simp; omega
    · refine ⟨runs, ?_, ?_, ?_⟩
      · intro r hr
        have hm := hmem r hr
        exact ⟨hm.1, by omega, fun k hk h1 h2 ↦ hm.2.2 k (by omega) h1 h2⟩
      · intro i hi
        have hsi := hsep i hi
        have hnext_lt : (runs[i]'(by omega)).2 + 1 < L := by
          have h1 := hmem (runs[i + 1]'hi) (List.getElem_mem hi)
          have h2 := hsi.1
          omega
        exact ⟨hsi.1, fun _ ↦ hsi.2 hnext_lt⟩
      · intro k
        by_cases hkL : k.1 = L
        · have hk_eq : k = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hkL
          rw [hk_eq]
          refine ⟨fun h ↦ absurd h hlast, fun ⟨r, hr, _, h2⟩ ↦ ?_⟩
          have := (hmem r hr).2.1; omega
        · exact hiff ⟨k.1, by omega⟩

/-- Sum over active indices equals the sum over maximal contiguous runs. -/
theorem sum_active_eq_sum_runs {L : ℕ} {M : Type*} [AddCommMonoid M]
    (P : Fin L → Bool) (runs : List (ℕ × ℕ))
    (hmem : ∀ r ∈ runs, r.1 ≤ r.2 ∧ r.2 < L)
    (hsep : ∀ i (hi : i + 1 < runs.length), (runs[i]'(by omega)).2 + 1 < (runs[i + 1]'hi).1)
    (hiff : ∀ k : Fin L, P k = true ↔ ∃ r ∈ runs, r.1 ≤ k.1 ∧ k.1 ≤ r.2)
    (h : Fin L → M) :
    (∑ k : Fin L, if P k = true then h k else 0) =
      (runs.map fun r ↦ ∑ k : Fin L with r.1 ≤ k.1 ∧ k.1 ≤ r.2, h k).sum := by
  classical
  have hmono : ∀ a b (ha : a < runs.length) (hb : b < runs.length), a < b →
      (runs[a]'ha).2 < (runs[b]'hb).1 := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ihb =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact Nat.lt_of_succ_lt (hsep a hb)
      · have h1 := ihb (by omega) hlt
        have h2 := (hmem (runs[b]'(by omega)) (List.getElem_mem _)).1
        have h3 := hsep b hb
        omega
  have hnd : runs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hmono a.1 b.1 a.2 b.2 hlt
      have h1 := (hmem (runs[a.1]'a.2) (List.getElem_mem _)).1
      rw [hab] at this h1; omega
    · have := hmono b.1 a.1 b.2 a.2 hgt
      have h1 := (hmem (runs[b.1]'b.2) (List.getElem_mem _)).1
      rw [← hab] at this h1; omega
  have hpw_disj : ∀ r₁ ∈ runs, ∀ r₂ ∈ runs, r₁ ≠ r₂ →
      Disjoint (Finset.univ.filter fun k : Fin L ↦ r₁.1 ≤ k.1 ∧ k.1 ≤ r₁.2)
        (Finset.univ.filter fun k : Fin L ↦ r₂.1 ≤ k.1 ∧ k.1 ≤ r₂.2) := by
    intro r₁ hr₁ r₂ hr₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hr₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hr₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have := hmono i₁ i₂ hi₁ hi₂ hlt; omega
    · have := hmono i₂ i₁ hi₂ hi₁ hgt; omega
  rw [← Finset.sum_filter, ← List.sum_toFinset _ hnd, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset]
    exact hiff k
  · intro r₁ hr₁ r₂ hr₂ hne
    exact hpw_disj r₁ (List.mem_toFinset.mp hr₁) r₂ (List.mem_toFinset.mp hr₂) hne

/-- If `idxs` is a strictly increasing list of positions in `W` all holding letter `x`, with a
non-`x` letter strictly between every consecutive pair, then
`idxs.length ≤ (dedupAdj W).count x`. -/
theorem card_separated_le_count_dedupAdj {α : Type*} [DecidableEq α] :
    ∀ (W : List α) (x : α) (idxs : List (Fin W.length)),
      idxs.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ j ∈ idxs, W[j.1]'j.2 = x) →
      (∀ k (hk : k + 1 < idxs.length),
        ∃ m : Fin W.length, (idxs[k]'(by omega)).1 < m.1 ∧ m.1 < (idxs[k + 1]'hk).1 ∧
          W[m.1]'m.2 ≠ x) →
      idxs.length ≤ (dedupAdj W).count x
  | [], _, idxs, _, _, _ => by
    cases idxs with
    | nil => simp
    | cons j _ => exact Fin.elim0 j
  | [a], x, idxs, hinc, hval, _ => by
    cases idxs with
    | nil => simp
    | cons j js =>
      cases js with
      | nil =>
        have hjlt : j.1 < 1 := j.2
        have h0 : j.1 = 0 := by omega
        have hax : a = x := by
          have := hval j List.mem_cons_self; simpa [h0] using this
        subst hax; simp
      | cons j₂ _ =>
        have hlt := (List.pairwise_cons.mp hinc).1 j₂ List.mem_cons_self
        have hj1 : j.1 < 1 := j.2
        have hj2 : j₂.1 < 1 := j₂.2
        omega
  | a :: b :: t, x, idxs, hinc, hval, hsep => by
    have hshift_tail : ∀ (rest : List (Fin (a :: b :: t).length)),
        rest.Pairwise (fun u v ↦ u.1 < v.1) →
        (∀ j ∈ rest, 0 < j.1) →
        (∀ j ∈ rest, (a :: b :: t)[j.1]'j.2 = x) →
        (∀ k (hk : k + 1 < rest.length),
          ∃ m : Fin (a :: b :: t).length, (rest[k]'(by omega)).1 < m.1 ∧
            m.1 < (rest[k + 1]'hk).1 ∧ (a :: b :: t)[m.1]'m.2 ≠ x) →
        rest.length ≤ (dedupAdj (b :: t)).count x := by
      intro rest hri hrpos hrval hrsep
      let rest' : List (Fin (b :: t).length) :=
        rest.attach.map fun ⟨j, hj⟩ ↦ ⟨j.1 - 1, by
          have := hrpos j hj
          have hj2 := j.2
          simp only [List.length_cons] at hj2 ⊢
          omega⟩
      have hlen' : rest'.length = rest.length := by simp [rest']
      rw [← hlen']
      refine card_separated_le_count_dedupAdj (b :: t) x rest' ?_ ?_ ?_
      · rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        have hp' : p < rest.length := by omega
        have hq' : q < rest.length := by omega
        have hlt := List.pairwise_iff_getElem.mp hri p q hp' hq' hpq
        have hpos_p := hrpos _ (List.getElem_mem hp')
        have hpos_q := hrpos _ (List.getElem_mem hq')
        simp only [rest', List.getElem_map, List.getElem_attach]
        omega
      · intro j hj
        obtain ⟨⟨j₀, hj₀⟩, -, rfl⟩ := List.mem_map.mp hj
        have hpos := hrpos j₀ hj₀
        have hv := hrval j₀ hj₀
        rcases j₀ with ⟨n, hn⟩
        cases n with
        | zero => simp at hpos
        | succ m => simpa using hv
      · intro k hk
        rw [hlen'] at hk
        obtain ⟨m, hm1, hm2, hmv⟩ := hrsep k hk
        have hm_pos : 0 < m.1 := by
          have := hrpos _ (List.getElem_mem (by omega : k < rest.length)); omega
        refine ⟨⟨m.1 - 1, by
          have hm2' := m.2
          simp only [List.length_cons] at hm2' ⊢
          omega⟩, ?_, ?_, ?_⟩
        · simp only [rest', List.getElem_map, List.getElem_attach]
          have hpos_k := hrpos _ (List.getElem_mem (by omega : k < rest.length)); omega
        · simp only [rest', List.getElem_map, List.getElem_attach]
          have hpos_k1 := hrpos _ (List.getElem_mem hk); omega
        · rcases m with ⟨n, hn⟩
          cases n with
          | zero => simp at hm_pos
          | succ m' => simpa using hmv
    rw [dedupAdj_cons_cons]
    split_ifs with hab
    · cases idxs with
      | nil => simp
      | cons j₀ rest =>
        by_cases hj0 : j₀.1 = 0
        · have hax : a = x := by have := hval j₀ List.mem_cons_self; simpa [hj0] using this
          have hrest_ge2 : ∀ j ∈ rest, 2 ≤ j.1 := by
            intro j hj
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hj
            have hlt0 := (List.pairwise_cons.mp hinc).1 (rest[r]'hr) (List.getElem_mem hr)
            by_cases hr0 : r = 0
            · subst hr0
              obtain ⟨m, hm1, hm2, hmv⟩ := hsep 0 (by simp; omega)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, hj0] at hm1 hm2
              by_contra hlt2
              have hm1' : m.1 = 1 := by omega
              have hval1 : (a :: b :: t)[m.1]'m.2 = x := by simp [hm1', ← hab, hax]
              exact hmv hval1
            · have h0_lt := List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hinc).2
                0 r (by omega) hr (by omega)
              have h0_gt := (List.pairwise_cons.mp hinc).1 (rest[0]'(by omega))
                (List.getElem_mem _)
              omega
          let rest' : List (Fin (b :: t).length) :=
            ⟨0, Nat.zero_lt_succ _⟩ ::
              rest.attach.map fun ⟨j, hj⟩ ↦ ⟨j.1 - 1, by
                have := hrest_ge2 j hj
                have hj2 := j.2
                simp only [List.length_cons] at hj2 ⊢
                omega⟩
          have hlen' : rest'.length = (j₀ :: rest).length := by simp [rest']
          rw [← hlen']
          refine card_separated_le_count_dedupAdj (b :: t) x rest' ?_ ?_ ?_
          · rw [List.pairwise_cons]
            refine ⟨fun u hu ↦ ?_, ?_⟩
            · obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.mp hu
              have := hrest_ge2 j hj; dsimp only; omega
            · rw [List.pairwise_iff_getElem]
              intro p q hp hq hpq
              simp only [List.length_map, List.length_attach] at hp hq
              have hlt := List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hinc).2 p q hp hq hpq
              have hp2 := hrest_ge2 _ (List.getElem_mem hp)
              have hq2 := hrest_ge2 _ (List.getElem_mem hq)
              simp only [List.getElem_map, List.getElem_attach]; omega
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp [← hab, hax]
            · obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.mp hu'
              have h2 := hrest_ge2 j hj
              have hv := hval j (List.mem_cons_of_mem j₀ hj)
              rcases j with ⟨n, hn⟩
              cases n with
              | zero => simp at h2
              | succ m => simpa using hv
          · intro k hk
            cases k with
            | zero =>
              obtain ⟨m, hm1, hm2, hmv⟩ := hsep 0 (by simp [rest'] at hk; simp; omega)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, hj0] at hm1 hm2
              have hm_ge2 : 2 ≤ m.1 := by
                by_contra hlt2
                have hm1' : m.1 = 1 := by omega
                exact hmv (by simp [hm1', ← hab, hax])
              refine ⟨⟨m.1 - 1, by
                have hm2' := m.2
                simp only [List.length_cons] at hm2' ⊢
                omega⟩, by simp [rest']; omega, ?_, ?_⟩
              · simp only [rest', List.getElem_cons_succ, List.getElem_map, List.getElem_attach]
                omega
              · rcases m with ⟨n, hn⟩
                cases n with
                | zero => simp at hm_ge2
                | succ m' => simpa using hmv
            | succ k' =>
              have hk' : k' + 1 < rest.length := by simp [rest'] at hk; omega
              obtain ⟨m, hm1, hm2, hmv⟩ := hsep (k' + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hm1 hm2
              have hm_ge2 : 2 ≤ m.1 := by
                have := hrest_ge2 _ (List.getElem_mem (by omega : k' < rest.length)); omega
              refine ⟨⟨m.1 - 1, by
                have hm2' := m.2
                simp only [List.length_cons] at hm2' ⊢
                omega⟩, ?_, ?_, ?_⟩
              · simp only [rest', List.getElem_cons_succ, List.getElem_map, List.getElem_attach]
                omega
              · simp only [rest', List.getElem_cons_succ, List.getElem_map, List.getElem_attach]
                omega
              · rcases m with ⟨n, hn⟩
                cases n with
                | zero => simp at hm_ge2
                | succ m' => simpa using hmv
        · refine hshift_tail (j₀ :: rest) hinc (fun j hj ↦ ?_) hval hsep
          rcases List.mem_cons.mp hj with rfl | hj'
          · omega
          · have := (List.pairwise_cons.mp hinc).1 j hj'; omega
    · cases idxs with
      | nil => simp
      | cons j₀ rest =>
        by_cases hj0 : j₀.1 = 0
        · have hax : a = x := by have := hval j₀ List.mem_cons_self; simpa [hj0] using this
          have hrest_le := hshift_tail rest (List.pairwise_cons.mp hinc).2
            (fun j hj ↦ by have := (List.pairwise_cons.mp hinc).1 j hj; omega)
            (fun j hj ↦ hval j (List.mem_cons_of_mem j₀ hj))
            (fun k hk ↦ by
              obtain ⟨m, hm1, hm2, hmv⟩ := hsep (k + 1) (by simp; omega)
              exact ⟨m, by simpa using hm1, by simpa using hm2, hmv⟩)
          simp only [List.length_cons, List.count_cons, hax, beq_self_eq_true, ↓reduceIte]
          omega
        · have hall_le := hshift_tail (j₀ :: rest) hinc
            (fun j hj ↦ by
              rcases List.mem_cons.mp hj with rfl | hj'
              · omega
              · have := (List.pairwise_cons.mp hinc).1 j hj'; omega) hval hsep
          simp only [List.count_cons]
          omega

/-- Sum of letter counts over a finite superset alphabet equals list length. -/
theorem sum_count_eq_length {α : Type*} [DecidableEq α] (L : List α) (A : Finset α)
    (hsub : ∀ x ∈ L, x ∈ A) :
    ∑ x ∈ A, L.count x = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have haA : a ∈ A := hsub a List.mem_cons_self
    have iht := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem a hx))
    simp only [List.count_cons, List.length_cons]
    rw [Finset.sum_add_distrib, iht]
    have h1 : (∑ x ∈ A, if (a == x) = true then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; simp [Ne.symm hxa]
      · intro h; exact absurd haA h
    omega

/-- Extract a list of `L` strictly increasing indices from `List.Sublist (alternatingWord X Y L) W`.
-/
theorem exists_alt_indices {α : Type*} :
    ∀ {W : List α} {X Y : α} {L : ℕ},
      List.Sublist (alternatingWord X Y L) W →
      ∃ idx : Fin L → Fin W.length,
        (∀ a b : Fin L, a.1 < b.1 → (idx a).1 < (idx b).1) ∧
        (∀ a : Fin L, W[(idx a).1]'(idx a).2 = if a.1 % 2 = 0 then X else Y)
  | _, _, _, 0, _ => ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | [], _, _, _ + 1, h => by
    rw [alternatingWord_succ] at h
    cases h
  | w :: ws, X, Y, L + 1, h => by
    rw [alternatingWord_succ] at h
    cases h with
    | cons _ htail =>
      rw [← alternatingWord_succ] at htail
      obtain ⟨idx, hinc, hval⟩ := exists_alt_indices htail
      refine ⟨fun a ↦ ⟨(idx a).1 + 1, Nat.succ_lt_succ (idx a).2⟩,
        fun a b hab ↦ Nat.succ_lt_succ (hinc a b hab), fun a ↦ hval a⟩
    | cons_cons _ htail =>
      obtain ⟨idx, hinc, hval⟩ := exists_alt_indices htail
      refine ⟨fun a ↦ if ha : a.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else ⟨(idx ⟨a.1 - 1, by omega⟩).1 + 1, Nat.succ_lt_succ (idx _).2⟩, ?_, ?_⟩
      · intro a b hab
        dsimp only
        split_ifs with ha hb
        · omega
        · dsimp only; omega
        · omega
        · exact Nat.succ_lt_succ
            (hinc ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp only; omega))
      · intro a
        dsimp only
        by_cases ha : a.1 = 0
        · simp [ha]
        · simp only [dite_eq_right ha]
          have hv := hval ⟨a.1 - 1, by omega⟩
          simp only [List.getElem_cons_succ]
          by_cases he : a.1 % 2 = 0
          · have hne : (a.1 - 1) % 2 ≠ 0 := by omega
            simpa [he, hne] using hv
          · have he' : (a.1 - 1) % 2 = 0 := by omega
            simpa [he, he'] using hv

end RunCounting

/-! ### Local constancy of vertex-balanced arc winding sums -/

section BalancedWinding

/-- Any vertex-balanced finite family of `PlanarCurve`s has constant total `windingNumber` on
every connected component of the complement of its union trace. -/
theorem windingSum_constant_on_component_of_div_zero {ι : Type*} :
    ∀ (n : ℕ) (E : Finset ι), E.card = n →
      ∀ (arc : ι → PlanarCurve),
        (∀ v : ℂ, ∑ e ∈ E,
          ((if (arc e).gamma 0 = v then (1 : ℤ) else 0) -
           (if (arc e).gamma 1 = v then 1 else 0)) = 0) →
        ∀ {z₁ z₂ : ℂ}, z₁ ∉ unionObjects (fun e ↦ (arc e).toSet) E →
          z₂ ∈ connectedComponentIn (unionObjects (fun e ↦ (arc e).toSet) E)ᶜ z₁ →
          ∑ e ∈ E, windingNumber (arc e).gamma 0 1 z₁ =
            ∑ e ∈ E, windingNumber (arc e).gamma 0 1 z₂ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hcard arc hdiv z₁ z₂ hz₁ hconn
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    · -- Every edge `e ∈ E` has a successor edge `e' ∈ E` with `src e' = dst e`.
      have hex_next : ∀ e ∈ E, ∃ e' ∈ E, (arc e').gamma 0 = (arc e).gamma 1 := by
        intro e he
        let v := (arc e).gamma 1
        have hdv := hdiv v
        rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hdv
        have hceq : (E.filter fun x ↦ (arc x).gamma 0 = v).card =
            (E.filter fun x ↦ (arc x).gamma 1 = v).card :=
          Int.ofNat.inj (sub_eq_zero.mp hdv)
        have hpos : 0 < (E.filter fun x ↦ (arc x).gamma 0 = v).card := by
          rw [hceq]
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
        exact ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
      obtain ⟨e₀, he₀⟩ := hne
      let nextE (e : ι) : ι := if h : e ∈ E then Classical.choose (hex_next e h) else e
      let seq : ℕ → ι := fun k ↦ Nat.rec e₀ (fun _ cur ↦ nextE cur) k
      have hseq_mem : ∀ k : ℕ, seq k ∈ E := fun k ↦ by
        induction k with
        | zero => exact he₀
        | succ k ihk =>
          change nextE (seq k) ∈ E
          simp only [nextE, dite_eq_left ihk]
          exact (Classical.choose_spec (hex_next (seq k) ihk)).1
      have hseq_link : ∀ k : ℕ, (arc (seq (k + 1))).gamma 0 = (arc (seq k)).gamma 1 := fun k ↦ by
        change (arc (nextE (seq k))).gamma 0 = (arc (seq k)).gamma 1
        simp only [nextE, dite_eq_left (hseq_mem k)]
        exact (Classical.choose_spec (hex_next (seq k) (hseq_mem k))).2
      have hex_rep : ∃ j : ℕ, ∃ i < j, seq i = seq j := by
        have hlt : Fintype.card ↥E < Fintype.card (Fin (E.card + 1)) := by simp
        obtain ⟨a, b, hab, heq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (E.card + 1) ↦
            (⟨seq k.1, hseq_mem k.1⟩ : ↥E)) hlt
        have hseq_eq : seq a.1 = seq b.1 := congrArg Subtype.val heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h2
        · exact ⟨b.1, a.1, h1, hseq_eq⟩
        · exact ⟨a.1, b.1, h2, hseq_eq.symm⟩
      have : DecidablePred (fun j ↦ ∃ i < j, seq i = seq j) := Classical.decPred _
      let j₀ : ℕ := Nat.find hex_rep
      obtain ⟨i₀, hi₀j₀, hseq_ij⟩ := Nat.find_spec hex_rep
      have hj₀_min : ∀ j < j₀, ∀ i < j, seq i ≠ seq j := fun j hj i hij h ↦
        Nat.find_min hex_rep hj ⟨i, hij, h⟩
      let L : ℕ := j₀ - i₀
      have hL_pos : 0 < L := by omega
      let C : List ι := (List.range L).map fun r ↦ seq (i₀ + r)
      have hC_len : C.length = L := by simp [C]
      have hC_ne : C ≠ [] := by intro h; rw [h] at hC_len; simp at hC_len; omega
      have hC_mem : ∀ e ∈ C, e ∈ E := by
        intro e he
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp he
        exact hseq_mem (i₀ + r)
      have hC_nd : C.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        dsimp only at hab
        have haL : a.1 < L := by rw [← hC_len]; exact a.2
        have hbL : b.1 < L := by rw [← hC_len]; exact b.2
        simp only [C, List.getElem_map, List.getElem_range] at hab
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
        · exact hj₀_min (i₀ + b.1) (by omega) (i₀ + a.1) (by omega) hab
        · exact hj₀_min (i₀ + a.1) (by omega) (i₀ + b.1) (by omega) hab.symm
      have hC_ch : IsCurveChain (C.map arc) := by
        rw [isCurveChain_iff]
        intro k hk
        have hkL : k + 1 < L := by simpa [C] using hk
        simp only [C, List.getElem_map, List.getElem_range]
        rw [show i₀ + (k + 1) = (i₀ + k) + 1 by omega]
        exact (hseq_link (i₀ + k)).symm
      have hC_closed :
          concatCurve (C.map arc) 0 = concatCurve (C.map arc) ((C.map arc).length : ℝ) := by
        have hne' : C.map arc ≠ [] := mt List.map_eq_nil_iff.mp hC_ne
        rw [concatCurve_zero hne', concatCurve_length hC_ch hne']
        simp only [List.getElem_map, C, List.length_map, List.length_range, List.getElem_range,
          add_zero]
        have h1 : i₀ + (L - 1) + 1 = j₀ := by omega
        rw [← hseq_link (i₀ + (L - 1)), h1, hseq_ij]
      have hC_sub_E : C.toFinset ⊆ E := fun e he ↦ hC_mem e (List.mem_toFinset.mp he)
      have hC_trace_sub :
          concatCurve (C.map arc) '' uIcc 0 ((C.map arc).length : ℝ) ⊆
            unionObjects (fun e ↦ (arc e).toSet) E := by
        rw [image_concatCurve hC_ch (mt List.map_eq_nil_iff.mp hC_ne)]
        rintro z hz
        rw [Set.mem_iUnion] at hz
        obtain ⟨c, hz⟩ := hz
        rw [Set.mem_iUnion] at hz
        obtain ⟨hc, hzc⟩ := hz
        obtain ⟨e, heC, rfl⟩ := List.mem_map.mp hc
        exact mem_unionObjects_iff.mpr ⟨e, hC_mem e heC, hzc⟩
      have hconn_C : z₂ ∈ connectedComponentIn
          (concatCurve (C.map arc) '' uIcc 0 ((C.map arc).length : ℝ))ᶜ z₁ :=
        connectedComponentIn_mono z₁ (Set.compl_subset_compl.mpr hC_trace_sub) hconn
      have hwind_C_eq :
          windingNumber (concatCurve (C.map arc)) 0 ((C.map arc).length : ℝ) z₁ =
            windingNumber (concatCurve (C.map arc)) 0 ((C.map arc).length : ℝ) z₂ :=
        ((ac_concatCurve hC_ch).windingNumber_eq_of_mem_connectedComponentIn hC_closed hconn_C).symm
      have hz₂_notE : z₂ ∉ unionObjects (fun e ↦ (arc e).toSet) E :=
        connectedComponentIn_subset _ z₁ hconn
      have hsum_C_eq : ∀ z, z ∉ unionObjects (fun e ↦ (arc e).toSet) E →
          ∑ e ∈ C.toFinset, windingNumber (arc e).gamma 0 1 z =
            windingNumber (concatCurve (C.map arc)) 0 ((C.map arc).length : ℝ) z := fun z hz ↦ by
        rw [windingNumber_concatCurve hC_ch fun c hc ↦ by
          obtain ⟨e, heC, rfl⟩ := List.mem_map.mp hc
          exact fun h ↦ hz (mem_unionObjects_iff.mpr ⟨e, hC_mem e heC, h⟩)]
        rw [List.sum_toFinset _ hC_nd]
        simp only [List.map_map]; rfl
      have hC_eq_z : ∑ e ∈ C.toFinset, windingNumber (arc e).gamma 0 1 z₁ =
          ∑ e ∈ C.toFinset, windingNumber (arc e).gamma 0 1 z₂ := by
        rw [hsum_C_eq z₁ hz₁, hsum_C_eq z₂ hz₂_notE, hwind_C_eq]
      -- `C.toFinset` is vertex-balanced, hence so is `E \ C.toFinset`!
      have hdiv_C : ∀ v : ℂ, ∑ e ∈ C.toFinset,
          ((if (arc e).gamma 0 = v then (1 : ℤ) else 0) -
           (if (arc e).gamma 1 = v then 1 else 0)) = 0 := fun v ↦ by
        rw [List.sum_toFinset _ hC_nd]
        let f : ℂ → ℤ := fun w ↦ if w = v then 1 else 0
        have hmap : (C.map fun e ↦ f ((arc e).gamma 0) - f ((arc e).gamma 1)).sum =
            ∑ r : Fin L, (f ((arc (seq (i₀ + r.1))).gamma 0) -
              f ((arc (seq (i₀ + r.1 + 1))).gamma 0)) := by
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [C]) fun k hk1 hk2 ↦ ?_
          simp only [C, List.getElem_map, List.getElem_range, List.getElem_ofFn, hseq_link]
        change (C.map fun e ↦ f ((arc e).gamma 0) - f ((arc e).gamma 1)).sum = 0
        rw [hmap, Finset.sum_sub_distrib]
        have hshift : ∑ r : Fin L, f ((arc (seq (i₀ + r.1 + 1))).gamma 0) =
            ∑ r : Fin L, f ((arc (seq (i₀ + r.1))).gamma 0) := by
          let σ : Fin L ≃ Fin L :=
            { toFun := fun r ↦ ⟨(r.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
              invFun := fun r ↦ ⟨(r.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
              left_inv := fun r ↦ Fin.ext (by
                dsimp only
                by_cases hr : r.1 + 1 < L
                · rw [Nat.mod_eq_of_lt hr, show r.1 + 1 + L - 1 = r.1 + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
                · have hr' : r.1 + 1 = L := by omega
                  rw [hr', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
              right_inv := fun r ↦ Fin.ext (by
                dsimp only
                by_cases hr : r.1 = 0
                · rw [hr, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
                    show L - 1 + 1 = L by omega, Nat.mod_self]
                · rw [show r.1 + L - 1 = (r.1 - 1) + L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : r.1 - 1 < L),
                    show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]) }
          refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
          change f ((arc (seq (i₀ + r.1 + 1))).gamma 0) =
            f ((arc (seq (i₀ + (r.1 + 1) % L))).gamma 0)
          by_cases hr : r.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hr, Nat.add_assoc]
          · have hr' : r.1 + 1 = L := by omega
            rw [hr', Nat.mod_self, add_zero]
            have : i₀ + r.1 + 1 = j₀ := by omega
            rw [this, hseq_ij]
        rw [hshift, sub_self]
      let E' := E \ C.toFinset
      have hdiv_E' : ∀ v : ℂ, ∑ e ∈ E',
          ((if (arc e).gamma 0 = v then (1 : ℤ) else 0) -
           (if (arc e).gamma 1 = v then 1 else 0)) = 0 := fun v ↦ by
        have hadd := Finset.sum_sdiff hC_sub_E (f := fun e ↦
          (if (arc e).gamma 0 = v then (1 : ℤ) else 0) - (if (arc e).gamma 1 = v then 1 else 0))
        rw [hdiv_C v, hdiv v, add_zero] at hadd
        exact hadd
      have hC_card_pos : 0 < C.toFinset.card :=
        Finset.card_pos.mpr ⟨seq i₀, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨0, List.mem_range.mpr hL_pos, by simp⟩)⟩
      have hE'_lt : E'.card < n := by
        have hle := Finset.card_le_card hC_sub_E
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub_E]; omega
      have hE'_sub : unionObjects (fun e ↦ (arc e).toSet) E' ⊆
          unionObjects (fun e ↦ (arc e).toSet) E := unionObjects_mono Finset.sdiff_subset
      have hE'_eq_z := ih E'.card hE'_lt E' rfl arc hdiv_E'
        (fun h ↦ hz₁ (hE'_sub h))
        (connectedComponentIn_mono z₁ (Set.compl_subset_compl.mpr hE'_sub) hconn)
      rw [← Finset.sum_sdiff hC_sub_E, ← Finset.sum_sdiff hC_sub_E, hC_eq_z, hE'_eq_z]

end BalancedWinding

end Papers.arxiv_2402_17322

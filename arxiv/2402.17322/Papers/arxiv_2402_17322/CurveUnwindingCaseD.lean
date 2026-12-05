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

public import Papers.arxiv_2402_17322.CurveCycleOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case-D Consecutive-Digon Peeling for Curve Cycle Unwinding (Appendix B)

This module isolates the consecutive-intersection peeling engine (`unwind_caseD`) used in the
Appendix B curve-cycle unwinding theorem (`CurveUnwinding.lean`) of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`, `main.tex:532-539`).

## Main definitions

- `NoRepVert`, `NoNonConsecInter`, `DistinctConsecHosts`: structural invariants of a cycle with
  distinct vertices, disjoint non-consecutive arcs, and distinct consecutive host curves.
- `consecExcess`: total excess pairwise intersections across consecutive arc pairs.

## Main results

- `unwind_caseD`: unwinds any length-`m ≥ 3` cycle satisfying `NoRepVert`, `NoNonConsecInter`, and
  `DistinctConsecHosts` by peeling simple digons while strictly decreasing `consecExcess`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Metric Set

section CurveUnwindingCaseD

/-- No repeated start vertices along `C`. -/
def NoRepVert {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) : Prop :=
  (C.map (·.src curve)).Nodup

/-- Characterization of `NoRepVert`. -/
theorem noRepVert_iff {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) :
    NoRepVert curve C ↔ (C.map (·.src curve)).Nodup := Iff.rfl

/-- Every pair of non-consecutive arcs in `C` is disjoint. -/
def NoNonConsecInter {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) :
    Prop :=
  ∀ i (hi : i < C.length), ∀ j (hj : j < C.length),
    i ≠ j → (i + 1) % C.length ≠ j → (j + 1) % C.length ≠ i →
    Disjoint ((C[i]'hi).toPlanarCurve curve).toSet ((C[j]'hj).toPlanarCurve curve).toSet

/-- Characterization of `NoNonConsecInter`. -/
theorem noNonConsecInter_iff {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) :
    NoNonConsecInter curve C ↔
      ∀ i (hi : i < C.length), ∀ j (hj : j < C.length),
        i ≠ j → (i + 1) % C.length ≠ j → (j + 1) % C.length ≠ i →
        Disjoint ((C[i]'hi).toPlanarCurve curve).toSet ((C[j]'hj).toPlanarCurve curve).toSet :=
  Iff.rfl

/-- Every consecutive pair of arcs in `C` comes from distinct host curves. -/
def DistinctConsecHosts {ι : Type*} (C : List (CurveSubarc ι)) : Prop :=
  ∀ i (hi : i < C.length),
    (C[i]'hi).idx ≠ (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).idx

/-- Characterization of `DistinctConsecHosts`. -/
theorem distinctConsecHosts_iff {ι : Type*} (C : List (CurveSubarc ι)) :
    DistinctConsecHosts C ↔
      ∀ i (hi : i < C.length),
        (C[i]'hi).idx ≠ (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).idx :=
  Iff.rfl

/-- Excess intersection potential across consecutive arc pairs of `C`. -/
noncomputable def consecExcess {ι : Type*} (curve : ι → PlanarCurve)
    (C : List (CurveSubarc ι)) : ℕ :=
  ∑ i : Fin C.length,
    ((((C[i.1]'i.2).toPlanarCurve curve).toSet ∩
      ((C[(i.1 + 1) % C.length]'(Nat.mod_lt _
        (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))).toPlanarCurve
        curve).toSet).ncard - 1)

/-- Cyclic rotation preserves `NoRepVert`. -/
theorem noRepVert_rotate {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (h : NoRepVert curve C) (k : ℕ) :
    NoRepVert curve (C.rotate k) := by
  unfold NoRepVert at h ⊢
  exact ((List.rotate_perm C k).map _).nodup_iff.mpr h

private theorem noNonConsecInter_rotate {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (h : NoNonConsecInter curve C) (k : ℕ) :
    NoNonConsecInter curve (C.rotate k) := by
  intro i hi j hj hij h1 h2
  have hlen : (C.rotate k).length = C.length := List.length_rotate C k
  have hpos : 0 < C.length := by omega
  rw [List.getElem_rotate, List.getElem_rotate]
  have hi' : (i + k) % C.length < C.length := Nat.mod_lt _ hpos
  have hj' : (j + k) % C.length < C.length := Nat.mod_lt _ hpos
  have hsimp : ∀ x, x < C.length →
      ((x + k) % C.length + (C.length - k % C.length)) % C.length = x := fun x hx ↦ by
    have hdiv := Nat.div_add_mod k C.length
    have hmul : (k / C.length + 1) * C.length = C.length * (k / C.length) + C.length := by ring
    have hlt : k % C.length < C.length := Nat.mod_lt k hpos
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show x + k + (C.length - k % C.length) = x + (k / C.length + 1) * C.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  refine h ((i + k) % C.length) hi' ((j + k) % C.length) hj' ?_ ?_ ?_
  · intro heq
    have : ((i + k) % C.length + (C.length - k % C.length)) % C.length =
        ((j + k) % C.length + (C.length - k % C.length)) % C.length := by rw [heq]
    rw [hsimp i (by omega), hsimp j (by omega)] at this
    exact hij this
  · intro heq
    have hmod : ((i + k) % C.length + 1) % C.length = ((i + 1) % C.length + k) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i + 1) % C.length),
        Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hmod] at heq
    have hthis : (((i + 1) % C.length + k) % C.length + (C.length - k % C.length)) % C.length =
        ((j + k) % C.length + (C.length - k % C.length)) % C.length := by rw [heq]
    rw [hsimp _ (Nat.mod_lt _ hpos), hsimp j (by omega)] at hthis
    rw [hlen] at h1
    exact h1 hthis
  · intro heq
    have hmod : ((j + k) % C.length + 1) % C.length = ((j + 1) % C.length + k) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((j + 1) % C.length),
        Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hmod] at heq
    have hthis : (((j + 1) % C.length + k) % C.length + (C.length - k % C.length)) % C.length =
        ((i + k) % C.length + (C.length - k % C.length)) % C.length := by rw [heq]
    rw [hsimp _ (Nat.mod_lt _ hpos), hsimp i (by omega)] at hthis
    rw [hlen] at h2
    exact h2 hthis

private theorem distinctConsecHosts_rotate {ι : Type*} {C : List (CurveSubarc ι)}
    (h : DistinctConsecHosts C) (k : ℕ) : DistinctConsecHosts (C.rotate k) := by
  intro i hi
  have hlen : (C.rotate k).length = C.length := List.length_rotate C k
  have hpos : 0 < C.length := by omega
  rw [List.getElem_rotate, List.getElem_rotate]
  have hhd := h ((i + k) % C.length) (Nat.mod_lt _ hpos)
  have hmod : ((i + 1) % (C.rotate k).length + k) % C.length =
      ((i + k) % C.length + 1) % C.length := by
    rw [hlen, Nat.add_mod ((i + 1) % C.length), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((i + k) % C.length), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  simp only [hmod]
  exact hhd

private theorem consecExcess_rotate {ι : Type*} (curve : ι → PlanarCurve)
    (C : List (CurveSubarc ι)) (k : ℕ) :
    consecExcess curve (C.rotate k) = consecExcess curve C := by
  by_cases h0 : C.length = 0
  · have hnil : C = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp [consecExcess]
  · have hpos : 0 < C.length := Nat.pos_of_ne_zero h0
    have hlen : (C.rotate k).length = C.length := List.length_rotate C k
    have hdiv := Nat.div_add_mod k C.length
    have hmul : (k / C.length + 1) * C.length = C.length * (k / C.length) + C.length := by ring
    have hlt : k % C.length < C.length := Nat.mod_lt k hpos
    let σ : Fin (C.rotate k).length ≃ Fin C.length :=
      { toFun := fun i ↦ ⟨(i.1 + k) % C.length, Nat.mod_lt _ hpos⟩
        invFun := fun j ↦
          ⟨(j.1 + (C.length - k % C.length)) % C.length, by rw [hlen]; exact Nat.mod_lt _ hpos⟩
        left_inv := fun i ↦ Fin.ext (by
          dsimp only
          have hi : i.1 < C.length := by omega
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.1 + k + (C.length - k % C.length) = i.1 + (k / C.length + 1) * C.length by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi])
        right_inv := fun j ↦ Fin.ext (by
          dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.1 + (C.length - k % C.length) + k = j.1 + (k / C.length + 1) * C.length by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]) }
    unfold consecExcess
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
    set n := i.1
    have hmod : ((n + 1) % (C.rotate k).length + k) % C.length =
        ((n + k) % C.length + 1) % C.length := by
      rw [hlen, Nat.add_mod ((n + 1) % C.length), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((n + k) % C.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simp only [List.getElem_rotate, σ, Equiv.coe_fn_mk]
    change (((C[(n + k) % C.length]'(Nat.mod_lt _ hpos)).toPlanarCurve curve).toSet ∩
      ((C[((n + 1) % (C.rotate k).length + k) % C.length]'(Nat.mod_lt _ hpos)).toPlanarCurve
        curve).toSet).ncard - 1 =
      (((C[(n + k) % C.length]'(Nat.mod_lt _ hpos)).toPlanarCurve curve).toSet ∩
      ((C[((n + k) % C.length + 1) % C.length]'(Nat.mod_lt _ hpos)).toPlanarCurve
        curve).toSet).ncard - 1
    simp only [hmod]

/-- Excess consecutive intersections are bounded by `C.length * s`. -/
theorem consecExcess_le {ι : Type*} {s : ℕ} {𝒪 : Finset ι} {curve : ι → PlanarCurve}
    (hpw : PairwiseInterBound s 𝒪 curve) {C : List (CurveSubarc ι)}
    (hC_mem : ∀ e ∈ C, e.idx ∈ 𝒪) (hC : DistinctConsecHosts C) :
    consecExcess curve C ≤ C.length * s := by
  unfold consecExcess
  calc ∑ i : Fin C.length,
        ((((C[i.1]'i.2).toPlanarCurve curve).toSet ∩
          ((C[(i.1 + 1) % C.length]'(Nat.mod_lt _
            (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))).toPlanarCurve curve).toSet).ncard - 1)
      ≤ ∑ _i : Fin C.length, s := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos : 0 < C.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        have hj : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ hpos
        obtain ⟨hfin, hcard⟩ := (pairwiseInterBound_iff.mp hpw)
          (C[i.1]'i.2).idx (hC_mem _ (List.getElem_mem i.2))
          (C[(i.1 + 1) % C.length]'hj).idx (hC_mem _ (List.getElem_mem hj))
          (hC i.1 i.2)
        have hle := (Set.ncard_le_ncard
          (Set.inter_subset_inter (CurveSubarc.toSet_subset curve _)
            (CurveSubarc.toSet_subset curve _)) hfin).trans hcard
        omega
    _ = C.length * s := by simp

private theorem consecExcess_term_le {ι : Type*} (curve : ι → PlanarCurve)
    (C : List (CurveSubarc ι)) (i : ℕ) (hi : i < C.length) :
    (((C[i]'hi).toPlanarCurve curve).toSet ∩
      ((C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve curve).toSet).ncard - 1 ≤
      consecExcess curve C := by
  unfold consecExcess
  exact Finset.single_le_sum
    (f := fun j : Fin C.length ↦
      (((C[j.1]'j.2).toPlanarCurve curve).toSet ∩
        ((C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve curve).toSet).ncard - 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin C.length))

/-- If `C` has distinct vertices, disjoint non-consecutive arcs, distinct consecutive hosts, and
zero excess consecutive intersections, then `C` is already a simple Jordan curve cycle. -/
private theorem isSimpleCurveCycle_of_consecExcess_zero {ι : Type*} {s : ℕ} {𝒪 : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s 𝒪 curve) {C : List (CurveSubarc ι)}
    (hC_mem : ∀ e ∈ C, e.idx ∈ 𝒪) (hcl : IsClosedCurveCycle curve C)
    (hA : NoRepVert curve C) (hB : NoNonConsecInter curve C) (hC : DistinctConsecHosts C)
    (hzero : consecExcess curve C = 0) :
    IsSimpleCurveCycle curve C := by
  rw [isSimpleCurveCycle_iff]
  refine ⟨hcl, hA, fun i hi j hj hij ↦ ?_⟩
  have hpos : 0 < C.length := by omega
  by_cases h1 : (i + 1) % C.length = j
  · subst h1
    have hterm : (((C[i]'hi).toPlanarCurve curve).toSet ∩
        ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).toSet).ncard - 1 = 0 := by
      have hle := consecExcess_term_le curve C i hi
      omega
    obtain ⟨hfin_h, _⟩ := (pairwiseInterBound_iff.mp hpw)
      (C[i]'hi).idx (hC_mem _ (List.getElem_mem hi))
      (C[(i + 1) % C.length]'hj).idx (hC_mem _ (List.getElem_mem hj)) (hC i hi)
    have hfin : (((C[i]'hi).toPlanarCurve curve).toSet ∩
        ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).toSet).Finite :=
      hfin_h.subset (Set.inter_subset_inter (CurveSubarc.toSet_subset curve _)
        (CurveSubarc.toSet_subset curve _))
    have hlink := isClosedCurveCycle_link hcl i hi
    have hdst_mem : (C[i]'hi).dst curve ∈ ((C[i]'hi).toPlanarCurve curve).toSet ∩
        ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).toSet := by
      refine ⟨?_, ?_⟩
      · rw [← CurveSubarc.gamma_one_eq_dst]; exact ((C[i]'hi).toPlanarCurve curve).end_mem_toSet
      · rw [hlink, ← CurveSubarc.gamma_zero_eq_src]
        exact ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).start_mem_toSet
    rw [Set.disjoint_left]
    intro z hz_oo hz_next
    have hz_mem : z ∈ ((C[i]'hi).toPlanarCurve curve).toSet ∩
        ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).toSet :=
      ⟨((C[i]'hi).toPlanarCurve curve).openInterior_subset_toSet hz_oo, hz_next⟩
    have hne : z ≠ (C[i]'hi).dst curve := fun heq ↦ by
      rw [← CurveSubarc.gamma_one_eq_dst] at heq
      exact ((C[i]'hi).toPlanarCurve curve).end_notMem_openInterior (heq ▸ hz_oo)
    have hsub : ({z, (C[i]'hi).dst curve} : Set ℂ) ⊆ ((C[i]'hi).toPlanarCurve curve).toSet ∩
        ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).toSet :=
      Set.pair_subset hz_mem hdst_mem
    have h2 : 2 ≤ (((C[i]'hi).toPlanarCurve curve).toSet ∩
        ((C[(i + 1) % C.length]'hj).toPlanarCurve curve).toSet).ncard := by
      have hp := Set.ncard_pair hne
      linarith [Set.ncard_le_ncard hsub hfin]
    omega
  · by_cases h2 : (j + 1) % C.length = i
    · have hj_eq : C[(j + 1) % C.length]'(Nat.mod_lt _ hpos) = C[i]'hi := by congr 1
      have hterm : (((C[j]'hj).toPlanarCurve curve).toSet ∩
          ((C[i]'hi).toPlanarCurve curve).toSet).ncard - 1 = 0 := by
        have hle := consecExcess_term_le curve C j hj
        rw [hj_eq] at hle
        omega
      obtain ⟨hfin_h, _⟩ := (pairwiseInterBound_iff.mp hpw)
        (C[j]'hj).idx (hC_mem _ (List.getElem_mem hj))
        (C[(j + 1) % C.length]'(Nat.mod_lt _ hpos)).idx
        (hC_mem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hC j hj)
      rw [hj_eq] at hfin_h
      have hfin : (((C[j]'hj).toPlanarCurve curve).toSet ∩
          ((C[i]'hi).toPlanarCurve curve).toSet).Finite :=
        hfin_h.subset (Set.inter_subset_inter (CurveSubarc.toSet_subset curve _)
          (CurveSubarc.toSet_subset curve _))
      have hlink := isClosedCurveCycle_link hcl j hj
      rw [hj_eq] at hlink
      have hsrc_mem : (C[i]'hi).src curve ∈ ((C[j]'hj).toPlanarCurve curve).toSet ∩
          ((C[i]'hi).toPlanarCurve curve).toSet := by
        refine ⟨?_, ?_⟩
        · rw [← hlink, ← CurveSubarc.gamma_one_eq_dst]
          exact ((C[j]'hj).toPlanarCurve curve).end_mem_toSet
        · rw [← CurveSubarc.gamma_zero_eq_src]
          exact ((C[i]'hi).toPlanarCurve curve).start_mem_toSet
      rw [Set.disjoint_left]
      intro z hz_oo hz_prev
      have hz_mem : z ∈ ((C[j]'hj).toPlanarCurve curve).toSet ∩
          ((C[i]'hi).toPlanarCurve curve).toSet :=
        ⟨hz_prev, ((C[i]'hi).toPlanarCurve curve).openInterior_subset_toSet hz_oo⟩
      have hne : z ≠ (C[i]'hi).src curve := fun heq ↦ by
        rw [← CurveSubarc.gamma_zero_eq_src] at heq
        exact ((C[i]'hi).toPlanarCurve curve).start_notMem_openInterior (heq ▸ hz_oo)
      have hsub : ({z, (C[i]'hi).src curve} : Set ℂ) ⊆ ((C[j]'hj).toPlanarCurve curve).toSet ∩
          ((C[i]'hi).toPlanarCurve curve).toSet :=
        Set.pair_subset hz_mem hsrc_mem
      have h2' : 2 ≤ (((C[j]'hj).toPlanarCurve curve).toSet ∩
          ((C[i]'hi).toPlanarCurve curve).toSet).ncard := by
        have hp := Set.ncard_pair hne
        linarith [Set.ncard_le_ncard hsub hfin]
      omega
    · exact Set.disjoint_of_subset ((C[i]'hi).toPlanarCurve curve).openInterior_subset_toSet
        Subset.rfl (hB i hi j hj hij h1 h2)

/-- **Case D unwinding**: a closed cycle of length `m ≥ 3` with distinct vertices, disjoint
non-consecutive arcs, and distinct consecutive hosts unwinds by peeling simple digons at excess
consecutive intersections in at most `2 * N + (if m = 3 then 2 + 2 * (s + 1) else m)` total edges,
where `consecExcess curve C ≤ N`. -/
theorem unwind_caseD {ι : Type*} {s : ℕ} {𝒪 : Finset ι} {curve : ι → PlanarCurve}
    (hpw : PairwiseInterBound s 𝒪 curve) (N : ℕ) :
    ∀ (C : List (CurveSubarc ι)),
      3 ≤ C.length →
      (∀ e ∈ C, e.idx ∈ 𝒪) →
      IsClosedCurveCycle curve C →
      NoRepVert curve C →
      NoNonConsecInter curve C →
      DistinctConsecHosts C →
      consecExcess curve C ≤ N →
      ∃ Ps : List (List (CurveSubarc ι)),
        (∀ P ∈ Ps, IsSimpleCurveCycle curve P) ∧
        (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve C) ∧
        (∀ P ∈ Ps, ∀ e ∈ P, e.idx ∈ C.map CurveSubarc.idx) ∧
        (∀ z, z ∉ curveCycleTrace curve C →
          curveCycleWind curve C z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) ∧
        (Ps.map List.length).sum ≤
          2 * N + (if C.length = 3 then 2 + 2 * (s + 1) else C.length) := by
  classical
  induction N with
  | zero =>
    intro C hm hC_mem hcl hA hB hC hle
    have hsimp := isSimpleCurveCycle_of_consecExcess_zero hpw hC_mem hcl hA hB hC
      (Nat.eq_zero_of_le_zero hle)
    refine ⟨[C], ?_, ?_, ?_, ?_, ?_⟩
    · intro P hP; rw [List.mem_singleton.mp hP]; exact hsimp
    · intro P hP; rw [List.mem_singleton.mp hP]
    · intro P hP e he; rw [List.mem_singleton.mp hP] at he
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    · intro z _; simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      split_ifs with h3 <;> omega
  | succ N ih =>
    intro C hm hC_mem hcl hA hB hC hle
    by_cases hzero : consecExcess curve C = 0
    · obtain ⟨Ps, h1, h2, h3, h4, h5⟩ := ih C hm hC_mem hcl hA hB hC (by omega)
      exact ⟨Ps, h1, h2, h3, h4, by omega⟩
    · -- Some consecutive pair `i₀` has excess `≥ 1`, i.e., `ncard ≥ 2`.
      have hex_i : ∃ i : Fin C.length,
          2 ≤ (((C[i.1]'i.2).toPlanarCurve curve).toSet ∩
            ((C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
              curve).toSet).ncard := by
        by_contra hall
        push Not at hall
        apply hzero
        unfold consecExcess
        exact Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      obtain ⟨i₀, hi₀_card⟩ := hex_i
      -- Rotate `C` by `i₀` so the excess pair is `(R[0], R[1])`.
      let R := C.rotate i₀.1
      obtain ⟨hR_cl, hR_tr, hR_wind, hR_mem_C⟩ := isClosedCurveCycle_rotate hcl i₀.1
      change IsClosedCurveCycle curve R at hR_cl
      change curveCycleTrace curve R = curveCycleTrace curve C at hR_tr
      change ∀ z, curveCycleWind curve R z = curveCycleWind curve C z at hR_wind
      change ∀ e ∈ R, e ∈ C at hR_mem_C
      have hR_len : R.length = C.length := List.length_rotate C i₀.1
      have hR_mem : ∀ e ∈ R, e.idx ∈ 𝒪 := fun e he ↦ hC_mem e (hR_mem_C e he)
      have hR_A : NoRepVert curve R := noRepVert_rotate hA i₀.1
      have hR_B : NoNonConsecInter curve R := noNonConsecInter_rotate hB i₀.1
      have hR_C : DistinctConsecHosts R := distinctConsecHosts_rotate hC i₀.1
      have hR_ex : consecExcess curve R = consecExcess curve C := consecExcess_rotate curve C i₀.1
      -- Decompose `R = a :: b :: rest` (`rest.length ≥ 1`).
      rcases R_eq : R with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · have : R.length = 0 := by rw [R_eq]; rfl
        omega
      · have : R.length = 1 := by rw [R_eq]; rfl
        omega
      have hrest_ne : rest ≠ [] := by
        intro hnil; rw [R_eq, hnil] at hR_len; simp at hR_len; omega
      have ha_eq : R[0]'(by omega) = a := by simp [R_eq]
      have hb_eq : R[1]'(by omega) = b := by simp [R_eq]
      have hab_card : 2 ≤
        ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).ncard := by
        have h0 : R[0]'(by omega) = C[i₀.1]'i₀.2 := by
          dsimp only [R]; rw [List.getElem_rotate]; simp [Nat.mod_eq_of_lt i₀.2]
        have h1 : R[1]'(by omega) = C[(i₀.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
          dsimp only [R]; rw [List.getElem_rotate]
          congr 1; rw [add_comm]
        rw [← ha_eq, ← hb_eq, h0, h1]
        exact hi₀_card
      have hab_idx : a.idx ≠ b.idx := by
        have h := hR_C 0 (by omega)
        simp only [ha_eq, zero_add, Nat.mod_eq_of_lt (show 1 < R.length by omega), hb_eq] at h
        exact h
      have hab_link : a.dst curve = b.src curve := by
        have h := isClosedCurveCycle_link hR_cl 0 (by omega)
        simp only [ha_eq, zero_add, Nat.mod_eq_of_lt (show 1 < R.length by omega), hb_eq] at h
        exact h
      have hfin_ab : ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).Finite := by
        obtain ⟨hf, _⟩ := (pairwiseInterBound_iff.mp hpw) a.idx
          (hR_mem a (by rw [R_eq]; simp)) b.idx (hR_mem b (by rw [R_eq]; simp)) hab_idx
        exact hf.subset (Set.inter_subset_inter (CurveSubarc.toSet_subset curve a)
          (CurveSubarc.toSet_subset curve b))
      -- Helper to lift any unwinding of `R` back to `C`.
      have hlift : ∀ Ps : List (List (CurveSubarc ι)),
          (∀ P ∈ Ps, IsSimpleCurveCycle curve P) →
          (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve R) →
          (∀ P ∈ Ps, ∀ e ∈ P, e.idx ∈ R.map CurveSubarc.idx) →
          (∀ z, z ∉ curveCycleTrace curve R →
            curveCycleWind curve R z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) →
          (Ps.map List.length).sum ≤
            2 * (N + 1) + (if C.length = 3 then 2 + 2 * (s + 1) else C.length) →
          ∃ Ps' : List (List (CurveSubarc ι)),
            (∀ P ∈ Ps', IsSimpleCurveCycle curve P) ∧
            (∀ P ∈ Ps', curveCycleTrace curve P ⊆ curveCycleTrace curve C) ∧
            (∀ P ∈ Ps', ∀ e ∈ P, e.idx ∈ C.map CurveSubarc.idx) ∧
            (∀ z, z ∉ curveCycleTrace curve C →
              curveCycleWind curve C z = (Ps'.map fun P ↦ curveCycleWind curve P z).sum) ∧
            (Ps'.map List.length).sum ≤
              2 * (N + 1) + (if C.length = 3 then 2 + 2 * (s + 1) else C.length) := by
        intro Ps h1 h2 h3 h4 h5
        refine ⟨Ps, h1, fun P hP ↦ (h2 P hP).trans hR_tr.subset, fun P hP e he ↦ ?_,
          fun z hz ↦ by rw [← hR_wind z]; exact h4 z (by rwa [hR_tr]), h5⟩
        obtain ⟨e', he', heq⟩ := List.mem_map.mp (h3 P hP e he)
        exact List.mem_map.mpr ⟨e', hR_mem_C e' he', heq⟩
      -- Inspect interior intersections `Ia = { u ∈ (0, 1) | a(u) ∈ b.toSet }`.
      let Ia : Set ℝ := {u ∈ Set.Ioo (0 : ℝ) 1 |
        (a.toPlanarCurve curve).gamma u ∈ (b.toPlanarCurve curve).toSet}
      have hIa_fin : Ia.Finite :=
        Set.Finite.of_finite_image
          (hfin_ab.subset fun z hz ↦ by
            obtain ⟨u, hu, rfl⟩ := hz
            exact ⟨(a.toPlanarCurve curve).openInterior_subset_toSet
              ((a.toPlanarCurve curve).mem_openInterior hu.1), hu.2⟩)
          ((a.toPlanarCurve curve).inj.mono fun u hu ↦ Set.Ioo_subset_Icc_self hu.1)
      by_cases hIa_ne : Ia.Nonempty
      · -- Pick the LARGEST `uStar ∈ Ia ⊆ (0, 1)`.
        let uStar := hIa_fin.toFinset.max' (Set.Finite.toFinset_nonempty _ |>.mpr hIa_ne)
        have huStar_mem : uStar ∈ Ia := (Set.Finite.mem_toFinset hIa_fin).mp
          (Finset.max'_mem _ _)
        have huStar_max : ∀ u ∈ Ia, u ≤ uStar := fun u hu ↦
          Finset.le_max' _ _ ((Set.Finite.mem_toFinset hIa_fin).mpr hu)
        have htA_oo : hostParam a uStar ∈ Set.Ioo a.a a.b := hostParam_mem_Ioo a huStar_mem.1
        obtain ⟨aL, aR, haL_idx, haR_idx, haL_src, haL_dst, haR_src, haR_dst, haL_sub, haR_sub,
          haLR_inter, ha_wind⟩ := split_curveSubarc curve a htA_oo
        have hz_eq : (curve a.idx).gamma (hostParam a uStar) =
            (a.toPlanarCurve curve).gamma uStar :=
          (toPlanarCurve_gamma_eq_hostParam curve a uStar).symm
        have haR_oo_disj_b : Disjoint (aR.toPlanarCurve curve).openInterior
            (b.toPlanarCurve curve).toSet :=
          split_right_openInterior_disjoint_of_max curve a huStar_mem.1
            (fun u hu hmem ↦ huStar_max u ⟨hu, hmem⟩) haR_idx haR_src haR_dst
        have hz_b : (a.toPlanarCurve curve).gamma uStar ∈ (b.toPlanarCurve curve).toSet :=
          huStar_mem.2
        rw [PlanarCurve.toSet_eq] at hz_b
        obtain ⟨vStar, hvStar_icc, hvStar_eq⟩ := hz_b
        have hvStar_pos : 0 < vStar := lt_of_le_of_ne hvStar_icc.1 fun h0 ↦ by
          have hpt : (a.toPlanarCurve curve).gamma uStar = (a.toPlanarCurve curve).gamma 1 := by
            rw [← hvStar_eq, ← h0, CurveSubarc.gamma_zero_eq_src, ← hab_link,
              ← CurveSubarc.gamma_one_eq_dst]
          exact (a.toPlanarCurve curve).end_notMem_openInterior
            (hpt ▸ (a.toPlanarCurve curve).mem_openInterior huStar_mem.1)
        by_cases hvStar1 : vStar = 1
        · -- `z* = b.dst = R[2].src`, which forces `R.length = 3` (`rest = [c]`).
          have hlen3 : C.length = 3 := by
            by_contra hne3
            have h4 : 4 ≤ R.length := by omega
            have hdisj02 := hR_B 0 (by omega) 2 (by omega) (by omega)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            have hlink12 := isClosedCurveCycle_link hR_cl 1 (by omega)
            simp only [hb_eq, Nat.mod_eq_of_lt (show 2 < R.length by omega)] at hlink12
            have hz_in_0 : (a.toPlanarCurve curve).gamma uStar ∈
                ((R[0]'(by omega)).toPlanarCurve curve).toSet := by
              rw [ha_eq]
              exact (a.toPlanarCurve curve).openInterior_subset_toSet
                ((a.toPlanarCurve curve).mem_openInterior huStar_mem.1)
            have hz_in_2 : (a.toPlanarCurve curve).gamma uStar ∈
                ((R[2]'(by omega)).toPlanarCurve curve).toSet := by
              rw [← hvStar_eq, hvStar1, CurveSubarc.gamma_one_eq_dst, hlink12,
                ← CurveSubarc.gamma_zero_eq_src]
              exact ((R[2]'(by omega)).toPlanarCurve curve).start_mem_toSet
            exact Set.disjoint_left.mp hdisj02 hz_in_0 hz_in_2
          rcases rest_eq : rest with _ | ⟨c, rest'⟩
          · exact absurd rest_eq hrest_ne
          have hrest'_nil : rest' = [] := by
            have : R.length = 3 + rest'.length := by rw [R_eq, rest_eq]; simp; omega
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hrest'_nil
          have hbc : b.dst curve = c.src curve := by
            have h := isClosedCurveCycle_link hR_cl 1 (by omega)
            simp only [R_eq, rest_eq, List.length_cons, List.length_nil,
              Nat.mod_eq_of_lt (show 2 < 3 by omega), List.getElem_cons_succ,
              List.getElem_cons_zero] at h
            exact h
          have hca : c.dst curve = a.src curve := by
            have h := hR_cl.close (by omega)
            simp only [R_eq, rest_eq, List.length_cons, List.length_nil,
              List.getElem_cons_succ, List.getElem_cons_zero] at h
            exact h
          have hz_eq_bdst : (curve a.idx).gamma (hostParam a uStar) = b.dst curve := by
            rw [hz_eq, ← hvStar_eq, hvStar1, CurveSubarc.gamma_one_eq_dst]
          -- Simple digon `D₁ = [aR, b]` + digon `D₂ = [aL, c]` (unwound via `unwind_digon`).
          have hD1_cl : IsClosedCurveCycle curve [aR, b] := by
            rw [isClosedCurveCycle_iff]; refine ⟨by simp, ?_, ?_⟩
            · rw [isCurveChain_iff]; intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
                CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
              rw [haR_dst, hab_link]
            · intro _; simp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
                List.getElem_cons_zero]
              rw [haR_src, hz_eq_bdst]
          have hD1_simp : IsSimpleCurveCycle curve [aR, b] :=
            isSimpleCurveCycle_digon_of_disjoint hD1_cl haR_oo_disj_b
          have hD2_cl : IsClosedCurveCycle curve [aL, c] := by
            rw [isClosedCurveCycle_iff]; refine ⟨by simp, ?_, ?_⟩
            · rw [isCurveChain_iff]; intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
                CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
              rw [haL_dst, hz_eq_bdst, hbc]
            · intro _; simp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
                List.getElem_cons_zero]
              rw [haL_src, hca]
          obtain ⟨Ps₂, hPs₂_simp, hPs₂_tr, hPs₂_idx, hPs₂_wind, hPs₂_len⟩ :=
            unwind_digon hpw aL c (haL_idx ▸ hR_mem a (by rw [R_eq]; simp))
              (hR_mem c (by rw [R_eq, rest_eq]; simp)) hD2_cl
          refine hlift ([aR, b] :: Ps₂) ?_ ?_ ?_ ?_ ?_
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact hD1_simp
            · exact hPs₂_simp P hP'
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · intro z hz
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
              rcases List.mem_cons.mp he with rfl | he'
              · exact mem_curveCycleTrace_iff.mpr ⟨a, by rw [R_eq]; simp, haR_sub hze⟩
              · rw [List.mem_singleton.mp he'] at hze
                exact mem_curveCycleTrace_iff.mpr ⟨b, by rw [R_eq]; simp, hze⟩
            · exact (hPs₂_tr P hP').trans fun z hz ↦ by
                obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
                rcases List.mem_cons.mp he with rfl | he'
                · exact mem_curveCycleTrace_iff.mpr ⟨a, by rw [R_eq]; simp, haL_sub hze⟩
                · rw [List.mem_singleton.mp he'] at hze
                  exact mem_curveCycleTrace_iff.mpr ⟨c, by rw [R_eq, rest_eq]; simp, hze⟩
          · intro P hP e he
            rcases List.mem_cons.mp hP with rfl | hP'
            · rcases List.mem_cons.mp he with rfl | he'
              · rw [haR_idx, R_eq]; simp
              · rw [List.mem_singleton.mp he', R_eq]; simp
            · have hi := hPs₂_idx P hP' e he
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
                haL_idx] at hi
              rcases hi with h | h <;> (rw [h, R_eq, rest_eq]; simp)
          · intro z hz
            have hza : z ∉ (a.toPlanarCurve curve).toSet := fun h ↦
              hz (mem_curveCycleTrace_iff.mpr ⟨a, by rw [R_eq]; simp, h⟩)
            have hzc : z ∉ (c.toPlanarCurve curve).toSet := fun h ↦
              hz (mem_curveCycleTrace_iff.mpr ⟨c, by rw [R_eq, rest_eq]; simp, h⟩)
            have hzD2 : z ∉ curveCycleTrace curve [aL, c] := fun h ↦ by
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp h
              rcases List.mem_cons.mp he with rfl | he'
              · exact hza (haL_sub hze)
              · rw [List.mem_singleton.mp he'] at hze; exact hzc hze
            have hw2 := hPs₂_wind z hzD2
            simp only [List.map_cons, List.sum_cons]
            rw [← hw2, R_eq, rest_eq]
            simp only [curveCycleWind_cons, curveCycleWind_nil, add_zero]
            rw [ha_wind z hza]; ring
          · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, hlen3,
              ↓reduceIte]
            omega
        · -- `uStar ∈ (0, 1)` AND `vStar ∈ (0, 1)`: peel simple digon `[aR, bL]` and recurse on
          -- `R' = aL :: bR :: rest` with strictly smaller `consecExcess`!
          have hvStar_oo : vStar ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨hvStar_pos, lt_of_le_of_ne hvStar_icc.2 hvStar1⟩
          have htB_oo : hostParam b vStar ∈ Set.Ioo b.a b.b := hostParam_mem_Ioo b hvStar_oo
          obtain ⟨bL, bR, hbL_idx, hbR_idx, hbL_src, hbL_dst, hbR_src, hbR_dst, hbL_sub, hbR_sub,
            _, hb_wind⟩ := split_curveSubarc curve b htB_oo
          have hzb_eq : (curve b.idx).gamma (hostParam b vStar) =
              (a.toPlanarCurve curve).gamma uStar := by
            rw [← toPlanarCurve_gamma_eq_hostParam curve b vStar, hvStar_eq]
          -- Simple digon `D₁ = [aR, bL]`.
          have hD1_cl : IsClosedCurveCycle curve [aR, bL] := by
            rw [isClosedCurveCycle_iff]; refine ⟨by simp, ?_, ?_⟩
            · rw [isCurveChain_iff]; intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
                CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
              rw [haR_dst, hbL_src, hab_link]
            · intro _; simp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
                List.getElem_cons_zero]
              rw [hbL_dst, haR_src, hzb_eq, hz_eq]
          have hD1_simp : IsSimpleCurveCycle curve [aR, bL] :=
            isSimpleCurveCycle_digon_of_disjoint hD1_cl
              (Set.disjoint_of_subset Subset.rfl hbL_sub haR_oo_disj_b)
          -- Remaining cycle `R' = aL :: bR :: rest` of the same length `C.length`.
          let R' : List (CurveSubarc ι) := aL :: bR :: rest
          have hR'_len : R'.length = R.length := by rw [R_eq]; rfl
          have hR'_sub : ∀ k (hk : k < R'.length),
              ((R'[k]'hk).toPlanarCurve curve).toSet ⊆
                ((R[k]'(by omega)).toPlanarCurve curve).toSet := by
            intro k hk
            rcases k with _ | _ | k'
            · simp only [R', R_eq, List.getElem_cons_zero]; exact haL_sub
            · simp only [R', R_eq, List.getElem_cons_succ, List.getElem_cons_zero]; exact hbR_sub
            · simp only [R', R_eq, List.getElem_cons_succ]; exact Subset.rfl
          have hR'_idx_eq : ∀ k (hk : k < R'.length), (R'[k]'hk).idx = (R[k]'(by omega)).idx := by
            intro k hk
            rcases k with _ | _ | k'
            · simp only [R', R_eq, List.getElem_cons_zero]; exact haL_idx
            · simp only [R', R_eq, List.getElem_cons_succ, List.getElem_cons_zero]; exact hbR_idx
            · simp only [R', R_eq, List.getElem_cons_succ]
          have hR'_mem : ∀ e ∈ R', e.idx ∈ 𝒪 := fun e he ↦ by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
            rw [hR'_idx_eq k hk]; exact hR_mem _ (List.getElem_mem (by omega))
          have hR'_cl : IsClosedCurveCycle curve R' := by
            rw [isClosedCurveCycle_iff]; refine ⟨by simp [R'], ?_, ?_⟩
            · rw [isCurveChain_iff]; intro k hk
              have hk' : k + 1 < R'.length := by simpa using hk
              simp only [List.getElem_map, CurveSubarc.gamma_one_eq_dst,
                CurveSubarc.gamma_zero_eq_src]
              rcases k with _ | _ | k'
              · simp only [R', List.getElem_cons_zero, List.getElem_cons_succ]
                rw [haL_dst, hbR_src, hz_eq, hzb_eq]
              · simp only [R', List.getElem_cons_succ, List.getElem_cons_zero]
                have h := isClosedCurveCycle_link hR_cl 1 (by omega)
                simp only [Nat.mod_eq_of_lt (show 1 + 1 < R.length by omega)] at h
                simp only [R_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h
                rw [hbR_dst]; exact h
              · have h := isClosedCurveCycle_link hR_cl (k' + 2) (by omega)
                simp only [Nat.mod_eq_of_lt (show k' + 2 + 1 < R.length by omega)] at h
                simpa [R', R_eq] using h
            · intro _
              have h := hR_cl.close (by omega)
              rcases hrest_eq : rest with _ | ⟨c, cs⟩
              · exact absurd hrest_eq hrest_ne
              have hlen1 : R'.length - 1 = cs.length + 2 := by simp [R', hrest_eq]
              have hlen2 : R.length - 1 = cs.length + 2 := by rw [R_eq, hrest_eq]; simp
              simp only [hlen1]
              simp only [R', hrest_eq, List.getElem_cons_succ, List.getElem_cons_zero]
              simp only [hlen2] at h
              simp only [R_eq, hrest_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h
              rw [haL_src]; exact h
          have hR'_A : NoRepVert curve R' := by
            unfold NoRepVert
            rw [List.nodup_iff_injective_getElem]
            intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
            simp only [List.length_map] at hk₁ hk₂
            simp only [List.getElem_map] at heq
            suffices k₁ = k₂ by exact Fin.ext this
            have hsrc_ne1 : ∀ k (hk : k < R'.length), k ≠ 1 →
                (R'[k]'hk).src curve = (R[k]'(by omega)).src curve := by
              intro k hk hk1
              rcases k with _ | _ | k'
              · simp only [R', R_eq, List.getElem_cons_zero]; exact haL_src
              · exact absurd rfl hk1
              · simp only [R', R_eq, List.getElem_cons_succ]
            have hz_ne_other : ∀ k (hk : k < R'.length), k ≠ 1 →
                (R'[1]'(by omega)).src curve ≠ (R'[k]'hk).src curve := by
              intro k hk hk1 hsame
              rw [hsrc_ne1 k hk hk1] at hsame
              have h1src : (R'[1]'(by omega)).src curve = (a.toPlanarCurve curve).gamma uStar := by
                simp only [R', List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hbR_src, hzb_eq]
              rw [h1src] at hsame
              rcases k with _ | _ | _ | k''
              · rw [ha_eq, ← CurveSubarc.gamma_zero_eq_src] at hsame
                exact (a.toPlanarCurve curve).start_notMem_openInterior
                  (hsame ▸ (a.toPlanarCurve curve).mem_openInterior huStar_mem.1)
              · exact absurd rfl hk1
              · have hlink12 := isClosedCurveCycle_link hR_cl 1 (by omega)
                simp only [hb_eq, Nat.mod_eq_of_lt (show 2 < R.length by omega)] at hlink12
                rw [← hlink12, ← CurveSubarc.gamma_one_eq_dst] at hsame
                exact (b.toPlanarCurve curve).end_notMem_openInterior
                  ((hvStar_eq.trans hsame) ▸ (b.toPlanarCurve curve).mem_openInterior hvStar_oo)
              · -- `k = k'' + 3`: `1` and `k` are non-consecutive in `R`!
                have hdisj := hR_B 1 (by omega) (k'' + 3) (by omega) (by omega)
                  (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  (by
                    by_cases hlast : k'' + 3 + 1 < R.length
                    · rw [Nat.mod_eq_of_lt hlast]; omega
                    · have : k'' + 3 + 1 = R.length := by omega
                      rw [this, Nat.mod_self]; omega)
                have hz_in_1 : (a.toPlanarCurve curve).gamma uStar ∈
                    ((R[1]'(by omega)).toPlanarCurve curve).toSet := by
                  rw [hb_eq]; exact huStar_mem.2
                have hz_in_k : (a.toPlanarCurve curve).gamma uStar ∈
                    ((R[k'' + 3]'(by omega)).toPlanarCurve curve).toSet := by
                  rw [hsame, ← CurveSubarc.gamma_zero_eq_src]
                  exact ((R[k'' + 3]'(by omega)).toPlanarCurve curve).start_mem_toSet
                exact Set.disjoint_left.mp hdisj hz_in_1 hz_in_k
            by_cases hk1 : k₁ = 1
            · subst hk1
              by_contra hne
              exact hz_ne_other k₂ hk₂ (Ne.symm hne) heq
            · by_cases hk2 : k₂ = 1
              · subst hk2
                exact absurd heq.symm (hz_ne_other k₁ hk₁ hk1)
              · rw [hsrc_ne1 k₁ hk₁ hk1, hsrc_ne1 k₂ hk₂ hk2] at heq
                have hinj := List.nodup_iff_injective_getElem.mp hR_A
                have hfin := hinj (a₁ := ⟨k₁, by simp; omega⟩) (a₂ := ⟨k₂, by simp; omega⟩)
                  (by simpa using heq)
                exact congrArg Fin.val hfin
          have hR'_B : NoNonConsecInter curve R' := by
            intro i hi j hj hij h1 h2
            rw [hR'_len] at h1 h2
            exact Set.disjoint_of_subset (hR'_sub i hi) (hR'_sub j hj)
              (hR_B i (by omega) j (by omega) hij h1 h2)
          have hR'_C : DistinctConsecHosts R' := by
            intro i hi
            rw [hR'_idx_eq i hi, hR'_idx_eq _ (Nat.mod_lt _ (by omega))]
            simp only [hR'_len]
            exact hR_C i (by omega)
          -- Potential `consecExcess curve R' < consecExcess curve R` strictly!
          have hR'_ex_lt : consecExcess curve R' < consecExcess curve R := by
            unfold consecExcess
            let eFin : Fin R'.length ≃ Fin R.length := finCongr hR'_len
            have hsum_eq :
                (∑ i : Fin R'.length,
                  ((((R'[i.1]'i.2).toPlanarCurve curve).toSet ∩
                    ((R'[(i.1 + 1) % R'.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                      curve).toSet).ncard - 1)) =
                ∑ j : Fin R.length,
                  ((((R'[j.1]'(by omega)).toPlanarCurve curve).toSet ∩
                    ((R'[(j.1 + 1) % R'.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                      curve).toSet).ncard - 1) :=
              Fintype.sum_equiv eFin _ _ (fun _ ↦ rfl)
            rw [hsum_eq]
            have hle_each : ∀ j : Fin R.length,
                ((((R'[j.1]'(by omega)).toPlanarCurve curve).toSet ∩
                  ((R'[(j.1 + 1) % R'.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                  curve).toSet).ncard
                  - 1) ≤
                ((((R[j.1]'j.2).toPlanarCurve curve).toSet ∩
                  ((R[(j.1 + 1) % R.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                    curve).toSet).ncard
                  - 1) := by
              intro j
              have hj1 : (j.1 + 1) % R.length < R.length := Nat.mod_lt _ (by omega)
              obtain ⟨hf, _⟩ := (pairwiseInterBound_iff.mp hpw)
                (R[j.1]'j.2).idx (hR_mem _ (List.getElem_mem j.2))
                (R[(j.1 + 1) % R.length]'hj1).idx (hR_mem _ (List.getElem_mem hj1)) (hR_C j.1 j.2)
              have hfin_j : (((R[j.1]'j.2).toPlanarCurve curve).toSet ∩
                  ((R[(j.1 + 1) % R.length]'hj1).toPlanarCurve curve).toSet).Finite :=
                hf.subset (Set.inter_subset_inter (CurveSubarc.toSet_subset curve _)
                  (CurveSubarc.toSet_subset curve _))
              have hsub_j : ((R'[j.1]'(by omega)).toPlanarCurve curve).toSet ∩
                  ((R'[(j.1 + 1) % R'.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                    curve).toSet ⊆
                  ((R[j.1]'j.2).toPlanarCurve curve).toSet ∩
                  ((R[(j.1 + 1) % R.length]'hj1).toPlanarCurve curve).toSet := by
                have hmod : (j.1 + 1) % R'.length = (j.1 + 1) % R.length := by rw [hR'_len]
                simp only [hmod]
                exact Set.inter_subset_inter (hR'_sub j.1 (by omega))
                  (hR'_sub ((j.1 + 1) % R.length) (by omega))
              exact Nat.sub_le_sub_right (Set.ncard_le_ncard hsub_j hfin_j) 1
            have hlt_zero :
                ((((R'[0]'(by omega)).toPlanarCurve curve).toSet ∩
                  ((R'[(0 + 1) % R'.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                    curve).toSet).ncard
                  - 1) <
                ((((R[0]'(by omega)).toPlanarCurve curve).toSet ∩
                  ((R[(0 + 1) % R.length]'(Nat.mod_lt _ (by omega))).toPlanarCurve
                    curve).toSet).ncard
                  - 1) := by
              simp only [zero_add, Nat.mod_eq_of_lt (show 1 < R'.length by omega),
                Nat.mod_eq_of_lt (show 1 < R.length by omega)]
              simp only [R', R_eq, List.getElem_cons_zero, List.getElem_cons_succ]
              have hlt_nc :
                  ((aL.toPlanarCurve curve).toSet ∩ (bR.toPlanarCurve curve).toSet).ncard <
                  ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).ncard := by
                refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
                  ⟨Set.inter_subset_inter haL_sub hbR_sub, fun heq ↦ ?_⟩) hfin_ab
                have hmem : a.dst curve ∈
                    (a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet := by
                  refine ⟨?_, ?_⟩
                  · rw [← CurveSubarc.gamma_one_eq_dst]
                    exact (a.toPlanarCurve curve).end_mem_toSet
                  · rw [hab_link, ← CurveSubarc.gamma_zero_eq_src]
                    exact (b.toPlanarCurve curve).start_mem_toSet
                rw [← heq] at hmem
                have hm_aR : a.dst curve ∈ (aR.toPlanarCurve curve).toSet := by
                  rw [← haR_dst, ← CurveSubarc.gamma_one_eq_dst]
                  exact (aR.toPlanarCurve curve).end_mem_toSet
                have hpt_mem : a.dst curve ∈
                    ({(curve a.idx).gamma (hostParam a uStar)} : Set ℂ) :=
                  haLR_inter ▸ ⟨hmem.1, hm_aR⟩
                have hpt : (a.toPlanarCurve curve).gamma 1 =
                    (a.toPlanarCurve curve).gamma uStar := by
                  rw [CurveSubarc.gamma_one_eq_dst, Set.mem_singleton_iff.mp hpt_mem, hz_eq]
                exact (a.toPlanarCurve curve).end_notMem_openInterior
                  (hpt ▸ (a.toPlanarCurve curve).mem_openInterior huStar_mem.1)
              omega
            exact Finset.sum_lt_sum (fun j _ ↦ hle_each j) ⟨⟨0, by omega⟩, Finset.mem_univ _,
              hlt_zero⟩
          obtain ⟨Ps₂, hPs₂_simp, hPs₂_tr, hPs₂_idx, hPs₂_wind, hPs₂_len⟩ :=
            ih R' (by omega) hR'_mem hR'_cl hR'_A hR'_B hR'_C (by omega)
          refine hlift ([aR, bL] :: Ps₂) ?_ ?_ ?_ ?_ ?_
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact hD1_simp
            · exact hPs₂_simp P hP'
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · intro z hz
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
              rcases List.mem_cons.mp he with rfl | he'
              · exact mem_curveCycleTrace_iff.mpr ⟨a, by rw [R_eq]; simp, haR_sub hze⟩
              · rw [List.mem_singleton.mp he'] at hze
                exact mem_curveCycleTrace_iff.mpr ⟨b, by rw [R_eq]; simp, hbL_sub hze⟩
            · exact (hPs₂_tr P hP').trans fun z hz ↦ by
                obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
                exact mem_curveCycleTrace_iff.mpr
                  ⟨R[k]'(by omega), List.getElem_mem (by omega), hR'_sub k hk hze⟩
          · intro P hP e he
            rcases List.mem_cons.mp hP with rfl | hP'
            · rcases List.mem_cons.mp he with rfl | he'
              · rw [haR_idx, R_eq]; simp
              · rw [List.mem_singleton.mp he', hbL_idx, R_eq]; simp
            · obtain ⟨e', he', heq⟩ := List.mem_map.mp (hPs₂_idx P hP' e he)
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he'
              rw [hR'_idx_eq k hk] at heq
              exact List.mem_map.mpr ⟨R[k]'(by omega), List.getElem_mem (by omega), heq⟩
          · intro z hz
            have hza : z ∉ (a.toPlanarCurve curve).toSet := fun h ↦
              hz (mem_curveCycleTrace_iff.mpr ⟨a, by rw [R_eq]; simp, h⟩)
            have hzb : z ∉ (b.toPlanarCurve curve).toSet := fun h ↦
              hz (mem_curveCycleTrace_iff.mpr ⟨b, by rw [R_eq]; simp, h⟩)
            have hzR' : z ∉ curveCycleTrace curve R' := fun h ↦ by
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp h
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
              exact hz (mem_curveCycleTrace_iff.mpr
                ⟨R[k]'(by omega), List.getElem_mem (by omega), hR'_sub k hk hze⟩)
            have hw2 := hPs₂_wind z hzR'
            simp only [List.map_cons, List.sum_cons]
            rw [← hw2]
            have hR_eq' : curveCycleWind curve R z =
                arcIntWind (a.toPlanarCurve curve).gamma 0 1 z +
                arcIntWind (b.toPlanarCurve curve).gamma 0 1 z +
                curveCycleWind curve rest z := by
              rw [R_eq]; simp only [curveCycleWind_cons]; ring
            have hR'_eq' : curveCycleWind curve R' z =
                arcIntWind (aL.toPlanarCurve curve).gamma 0 1 z +
                arcIntWind (bR.toPlanarCurve curve).gamma 0 1 z +
                curveCycleWind curve rest z := by
              dsimp only [R']; simp only [curveCycleWind_cons]; ring
            have hD1_eq' : curveCycleWind curve [aR, bL] z =
                arcIntWind (aR.toPlanarCurve curve).gamma 0 1 z +
                arcIntWind (bL.toPlanarCurve curve).gamma 0 1 z := by
              simp only [curveCycleWind_cons, curveCycleWind_nil, add_zero]
            rw [hR_eq', hR'_eq', hD1_eq', ha_wind z hza, hb_wind z hzb]; ring
          · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
            rw [hR'_len, hR_len] at hPs₂_len
            omega
      · -- `Ia = ∅`, so `a.openInterior` is disjoint from `b.toSet`, and `a.src ∈ b.toSet`!
        have ha_oo_disj_b : Disjoint (a.toPlanarCurve curve).openInterior
            (b.toPlanarCurve curve).toSet := by
          rw [Set.disjoint_left]
          intro z hz_oo hz_b
          obtain ⟨u, hu, rfl⟩ := (PlanarCurve.mem_openInterior_iff _ _).mp hz_oo
          exact hIa_ne ⟨u, hu, hz_b⟩
        have ha_src_in_b : a.src curve ∈ (b.toPlanarCurve curve).toSet := by
          have hex : ∃ z ∈ (a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet,
              z ≠ a.dst curve := by
            by_contra hall
            push Not at hall
            have hsub : (a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet ⊆
                {a.dst curve} := fun z hz ↦ Set.mem_singleton_iff.mpr (hall z hz)
            have h1 : ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).ncard ≤ 1 :=
              (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
            omega
          obtain ⟨z, ⟨hza, hzb⟩, hne⟩ := hex
          rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hza
          rcases hza with hz_oo | hz_end
          · exact absurd hzb (Set.disjoint_left.mp ha_oo_disj_b hz_oo)
          · rcases hz_end with rfl | rfl
            · rwa [CurveSubarc.gamma_zero_eq_src] at hzb
            · rw [CurveSubarc.gamma_one_eq_dst] at hne
              exact absurd rfl hne
        -- This forces `C.length = 3` (`rest = [c]`).
        have hlen3 : C.length = 3 := by
          by_contra hne3
          have h4 : 4 ≤ R.length := by omega
          have hdisj := hR_B 1 (by omega) (R.length - 1) (by omega) (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]; omega)
          have hlast_link := hR_cl.close (by omega)
          rw [ha_eq] at hlast_link
          have hz_last : a.src curve ∈
              ((R[R.length - 1]'(by omega)).toPlanarCurve curve).toSet := by
            rw [← hlast_link, ← CurveSubarc.gamma_one_eq_dst]
            exact ((R[R.length - 1]'(by omega)).toPlanarCurve curve).end_mem_toSet
          exact Set.disjoint_left.mp hdisj (hb_eq ▸ ha_src_in_b) hz_last
        rcases rest_eq : rest with _ | ⟨c, rest'⟩
        · exact absurd rest_eq hrest_ne
        have hrest'_nil : rest' = [] := by
          have : R.length = 3 + rest'.length := by rw [R_eq, rest_eq]; simp; omega
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest'_nil
        have hbc : b.dst curve = c.src curve := by
          have h := isClosedCurveCycle_link hR_cl 1 (by omega)
          simp only [R_eq, rest_eq, List.length_cons, List.length_nil,
            Nat.mod_eq_of_lt (show 2 < 3 by omega), List.getElem_cons_succ,
            List.getElem_cons_zero] at h
          exact h
        have hca : c.dst curve = a.src curve := by
          have h := hR_cl.close (by omega)
          simp only [R_eq, rest_eq, List.length_cons, List.length_nil,
            List.getElem_cons_succ, List.getElem_cons_zero] at h
          exact h
        rw [PlanarCurve.toSet_eq] at ha_src_in_b
        obtain ⟨vStar, hvStar_icc, hvStar_eq⟩ := ha_src_in_b
        have hvStar_oo : vStar ∈ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hvStar_icc.1 fun h0 ↦ ?_,
            lt_of_le_of_ne hvStar_icc.2 fun h1 ↦ ?_⟩
          · rw [← h0, CurveSubarc.gamma_zero_eq_src, ← hab_link,
              ← CurveSubarc.gamma_one_eq_dst, ← CurveSubarc.gamma_zero_eq_src] at hvStar_eq
            exact (a.toPlanarCurve curve).start_ne_end hvStar_eq.symm
          · rw [h1, CurveSubarc.gamma_one_eq_dst, hbc, ← hca,
              ← CurveSubarc.gamma_zero_eq_src, ← CurveSubarc.gamma_one_eq_dst] at hvStar_eq
            exact (c.toPlanarCurve curve).start_ne_end hvStar_eq
        have htB_oo : hostParam b vStar ∈ Set.Ioo b.a b.b := hostParam_mem_Ioo b hvStar_oo
        obtain ⟨bL, bR, hbL_idx, hbR_idx, hbL_src, hbL_dst, hbR_src, hbR_dst, hbL_sub, hbR_sub,
          _, hb_wind⟩ := split_curveSubarc curve b htB_oo
        have hzb_eq : (curve b.idx).gamma (hostParam b vStar) = a.src curve := by
          rw [← toPlanarCurve_gamma_eq_hostParam curve b vStar, hvStar_eq]
        -- Simple digon `D₁ = [a, bL]` + digon `D₂ = [bR, c]` (unwound via `unwind_digon`).
        have hD1_cl : IsClosedCurveCycle curve [a, bL] := by
          rw [isClosedCurveCycle_iff]; refine ⟨by simp, ?_, ?_⟩
          · rw [isCurveChain_iff]; intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
              CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
            rw [hbL_src, hab_link]
          · intro _; simp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
              List.getElem_cons_zero]
            rw [hbL_dst, hzb_eq]
        have hD1_simp : IsSimpleCurveCycle curve [a, bL] :=
          isSimpleCurveCycle_digon_of_disjoint hD1_cl
            (Set.disjoint_of_subset Subset.rfl hbL_sub ha_oo_disj_b)
        have hD2_cl : IsClosedCurveCycle curve [bR, c] := by
          rw [isClosedCurveCycle_iff]; refine ⟨by simp, ?_, ?_⟩
          · rw [isCurveChain_iff]; intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
              CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
            rw [hbR_dst, hbc]
          · intro _; simp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
              List.getElem_cons_zero]
            rw [hbR_src, hzb_eq, hca]
        obtain ⟨Ps₂, hPs₂_simp, hPs₂_tr, hPs₂_idx, hPs₂_wind, hPs₂_len⟩ :=
          unwind_digon hpw bR c (hbR_idx ▸ hR_mem b (by rw [R_eq]; simp))
            (hR_mem c (by rw [R_eq, rest_eq]; simp)) hD2_cl
        refine hlift ([a, bL] :: Ps₂) ?_ ?_ ?_ ?_ ?_
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hP'
          · exact hD1_simp
          · exact hPs₂_simp P hP'
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hP'
          · intro z hz
            obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
            rcases List.mem_cons.mp he with he_eq | he'
            · rw [he_eq] at hze
              exact mem_curveCycleTrace_iff.mpr ⟨a, by rw [R_eq]; simp, hze⟩
            · rw [List.mem_singleton.mp he'] at hze
              exact mem_curveCycleTrace_iff.mpr ⟨b, by rw [R_eq]; simp, hbL_sub hze⟩
          · exact (hPs₂_tr P hP').trans fun z hz ↦ by
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
              rcases List.mem_cons.mp he with rfl | he'
              · exact mem_curveCycleTrace_iff.mpr ⟨b, by rw [R_eq]; simp, hbR_sub hze⟩
              · rw [List.mem_singleton.mp he'] at hze
                exact mem_curveCycleTrace_iff.mpr ⟨c, by rw [R_eq, rest_eq]; simp, hze⟩
        · intro P hP e he
          rcases List.mem_cons.mp hP with rfl | hP'
          · rcases List.mem_cons.mp he with rfl | he'
            · rw [R_eq]; simp
            · rw [List.mem_singleton.mp he', hbL_idx, R_eq]; simp
          · have hi := hPs₂_idx P hP' e he
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
              hbR_idx] at hi
            rcases hi with h | h <;> (rw [h, R_eq, rest_eq]; simp)
        · intro z hz
          have hzb : z ∉ (b.toPlanarCurve curve).toSet := fun h ↦
            hz (mem_curveCycleTrace_iff.mpr ⟨b, by rw [R_eq]; simp, h⟩)
          have hzc : z ∉ (c.toPlanarCurve curve).toSet := fun h ↦
            hz (mem_curveCycleTrace_iff.mpr ⟨c, by rw [R_eq, rest_eq]; simp, h⟩)
          have hzD2 : z ∉ curveCycleTrace curve [bR, c] := fun h ↦ by
            obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp h
            rcases List.mem_cons.mp he with rfl | he'
            · exact hzb (hbR_sub hze)
            · rw [List.mem_singleton.mp he'] at hze; exact hzc hze
          have hw2 := hPs₂_wind z hzD2
          simp only [List.map_cons, List.sum_cons]
          rw [← hw2, R_eq, rest_eq]
          simp only [curveCycleWind_cons, curveCycleWind_nil, add_zero]
          rw [hb_wind z hzb]; ring
        · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, hlen3,
            ↓reduceIte]
          omega

end CurveUnwindingCaseD

end Papers.arxiv_2402_17322

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.LocalPartition
public import Papers.arxiv_2402_15837.SortedSubset
public import Papers.arxiv_2402_15837.SubproblemGrid
import Mathlib.Data.Fintype.Pi

/-!
# Edge Reconstruction from Valid Signature Pairs (Section 3.3, Observation 14 Converse)

This module formalizes the constructive converse of **Observation 14 (`obs-sgnf`,
`main.tex:565, 576-589`)**: given any valid signature pair `(f, g)` on a well-structured
subproblem `Q`, `reconstructFromValidPair` constructs in `O_{d,ε}(|Q|)` time a duplicate-free
local edge list `E_loc` of length `≤ |Q|` whose image `E ⊆ E(Q)` satisfies `f_E ≤ f` and `g_E ≤ g`.

## Main definitions

- `cellEquiv`: canonical bijection `(Fin d → Fin r) ≃ Fin (r ^ d)`.
- `distinctColorPairs`: ordered distinct-color cell pairs `(a, b)` with `a < b`.
- `reconstructFromValidPair`: `O_{d,ε}(|Q|)` edge reconstruction algorithm from `(f, g)`.

## Main results

- `reconstructFromValidPair_spec` (**Observation 14**, converse direction).
-/

public section

namespace Papers.arxiv_2402_15837

open Cslib.Algorithms.Lean
open scoped ENNReal BigOperators

section PairReconstruction

/-- Emit up to `k` edges between two disjoint cells with representatives `repA, repB` and
uncovered vertex queues `la, lb`, returning `(emitted, la', lb')`. Every emitted edge covers at
least one previously uncovered vertex. -/
private def pairEmit {m : ℕ} (repA repB : Fin m) :
    ℕ → List (Fin m) → List (Fin m) →
    List (Fin m × Fin m) × List (Fin m) × List (Fin m)
  | 0, la, lb => ([], la, lb)
  | k + 1, x :: xs, y :: ys =>
    let r := pairEmit repA repB k xs ys
    ((x, y) :: r.1, r.2.1, r.2.2)
  | k + 1, x :: xs, [] =>
    let r := pairEmit repA repB k xs []
    ((x, repB) :: r.1, r.2.1, r.2.2)
  | k + 1, [], y :: ys =>
    let r := pairEmit repA repB k [] ys
    ((repA, y) :: r.1, r.2.1, r.2.2)
  | _ + 1, [], [] => ([], [], [])

private theorem pairEmit_mem_uncov {m : ℕ} (repA repB : Fin m) (k : ℕ)
    (la lb : List (Fin m)) :
    ∀ e ∈ (pairEmit repA repB k la lb).1, e.1 ∈ la ∨ e.2 ∈ lb := by
  induction k generalizing la lb with
  | zero => intro e he; cases he
  | succ k ih =>
    cases la with
    | nil =>
      cases lb with
      | nil => intro e he; cases he
      | cons y ys =>
        intro e he
        simp only [pairEmit, List.mem_cons] at he
        rcases he with rfl | htail
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih [] ys e htail with h1 | h2
          · cases h1
          · exact Or.inr (List.mem_cons_of_mem y h2)
    | cons x xs =>
      cases lb with
      | nil =>
        intro e he
        simp only [pairEmit, List.mem_cons] at he
        rcases he with rfl | htail
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ih xs [] e htail with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem x h1)
          · cases h2
      | cons y ys =>
        intro e he
        simp only [pairEmit, List.mem_cons] at he
        rcases he with rfl | htail
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ih xs ys e htail with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem x h1)
          · exact Or.inr (List.mem_cons_of_mem y h2)

private theorem pairEmit_spec {m K : ℕ} (cellOf : Fin m → Fin K)
    {a b : Fin K} (hab : a ≠ b)
    (repA repB : Fin m) (hrepA : cellOf repA = a) (hrepB : cellOf repB = b)
    (k : ℕ) (la lb : List (Fin m))
    (hnda : la.Nodup) (hndb : lb.Nodup)
    (hca : ∀ u ∈ la, cellOf u = a) (hcb : ∀ v ∈ lb, cellOf v = b) :
    let r := pairEmit repA repB k la lb
    let es := r.1
    let la' := r.2.1
    let lb' := r.2.2
    es.length ≤ k ∧
    es.length + la'.length + lb'.length ≤ la.length + lb.length ∧
    la'.length = la.length - k ∧
    lb'.length = lb.length - k ∧
    (∀ u ∈ la', u ∈ la) ∧
    (∀ v ∈ lb', v ∈ lb) ∧
    la'.Nodup ∧
    lb'.Nodup ∧
    (∀ u ∈ la, u ∉ la' → ∃ e ∈ es, e.1 = u) ∧
    (∀ v ∈ lb, v ∉ lb' → ∃ e ∈ es, e.2 = v) ∧
    (∀ e ∈ es, cellOf e.1 = a ∧ cellOf e.2 = b) ∧
    IsNodupLocalEdges es := by
  induction k generalizing la lb with
  | zero =>
    refine ⟨le_rfl, by simp [pairEmit], by simp [pairEmit], by simp [pairEmit], fun _ h => h,
      fun _ h => h, hnda, hndb, fun u hu hnu => absurd hu hnu, fun v hv hnv => absurd hv hnv,
      (fun _ h => by cases h), by simp [pairEmit, isNodupLocalEdges_iff]⟩
  | succ k ih =>
    cases la with
    | nil =>
      cases lb with
      | nil =>
        refine ⟨Nat.zero_le _, by simp [pairEmit], by simp [pairEmit], by simp [pairEmit],
          fun _ h => h, fun _ h => h, List.nodup_nil, List.nodup_nil, (fun _ h => by cases h),
          (fun _ h => by cases h), (fun _ h => by cases h),
          by simp [pairEmit, isNodupLocalEdges_iff]⟩
      | cons y ys =>
        rw [List.nodup_cons] at hndb
        have hih := ih [] ys List.nodup_nil hndb.2 (fun _ h => by cases h)
          (fun v hv => hcb v (List.mem_cons_of_mem y hv))
        have hcy : cellOf y = b := hcb y (List.mem_cons_self ..)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [pairEmit, List.length_cons]; have := hih.1; omega
        · simp only [pairEmit, List.length_cons, List.length_nil]
          have := hih.2.1; simp only [List.length_nil] at this; omega
        · simp only [pairEmit, List.length_nil]
          have := hih.2.2.1; simp only [List.length_nil] at this; omega
        · simp only [pairEmit, List.length_cons]; have := hih.2.2.2.1; omega
        · intro u hu; exact hih.2.2.2.2.1 u hu
        · intro v hv; exact List.mem_cons_of_mem y (hih.2.2.2.2.2.1 v hv)
        · exact hih.2.2.2.2.2.2.1
        · exact hih.2.2.2.2.2.2.2.1
        · intro _ h; cases h
        · intro v hv hnv
          rw [List.mem_cons] at hv
          rcases hv with rfl | hvys
          · exact ⟨(repA, v), by simp [pairEmit], rfl⟩
          · obtain ⟨e, he, he2⟩ := hih.2.2.2.2.2.2.2.2.2.1 v hvys hnv
            exact ⟨e, by simp [pairEmit, he], he2⟩
        · intro e he
          simp only [pairEmit, List.mem_cons] at he
          rcases he with rfl | htail
          · exact ⟨hrepA, hcy⟩
          · exact hih.2.2.2.2.2.2.2.2.2.2.1 e htail
        · rw [isNodupLocalEdges_iff]
          simp only [pairEmit, List.map_cons, List.nodup_cons]
          refine ⟨?_, isNodupLocalEdges_iff.mp hih.2.2.2.2.2.2.2.2.2.2.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨e, he, heq⟩ := hmem
          have hce := hih.2.2.2.2.2.2.2.2.2.2.1 e he
          have hmem_u := pairEmit_mem_uncov repA repB k [] ys e he
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rcases hmem_u with h1 | h2
            · cases h1
            · exact hndb.1 h2
          · exact hab (hce.1.symm.trans hcy)
    | cons x xs =>
      cases lb with
      | nil =>
        rw [List.nodup_cons] at hnda
        have hih := ih xs [] hnda.2 List.nodup_nil
          (fun u hu => hca u (List.mem_cons_of_mem x hu)) (fun _ h => by cases h)
        have hcx : cellOf x = a := hca x (List.mem_cons_self ..)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [pairEmit, List.length_cons]; have := hih.1; omega
        · simp only [pairEmit, List.length_cons, List.length_nil]
          have := hih.2.1; simp only [List.length_nil] at this; omega
        · simp only [pairEmit, List.length_cons]; have := hih.2.2.1; omega
        · simp only [pairEmit, List.length_nil]
          have := hih.2.2.2.1; simp only [List.length_nil] at this; omega
        · intro u hu; exact List.mem_cons_of_mem x (hih.2.2.2.2.1 u hu)
        · intro v hv; exact hih.2.2.2.2.2.1 v hv
        · exact hih.2.2.2.2.2.2.1
        · exact hih.2.2.2.2.2.2.2.1
        · intro u hu hnu
          rw [List.mem_cons] at hu
          rcases hu with rfl | huxs
          · exact ⟨(u, repB), by simp [pairEmit], rfl⟩
          · obtain ⟨e, he, he1⟩ := hih.2.2.2.2.2.2.2.2.1 u huxs hnu
            exact ⟨e, by simp [pairEmit, he], he1⟩
        · intro _ h; cases h
        · intro e he
          simp only [pairEmit, List.mem_cons] at he
          rcases he with rfl | htail
          · exact ⟨hcx, hrepB⟩
          · exact hih.2.2.2.2.2.2.2.2.2.2.1 e htail
        · rw [isNodupLocalEdges_iff]
          simp only [pairEmit, List.map_cons, List.nodup_cons]
          refine ⟨?_, isNodupLocalEdges_iff.mp hih.2.2.2.2.2.2.2.2.2.2.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨e, he, heq⟩ := hmem
          have hce := hih.2.2.2.2.2.2.2.2.2.2.1 e he
          have hmem_u := pairEmit_mem_uncov repA repB k xs [] e he
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · rcases hmem_u with h1 | h2
            · exact hnda.1 h1
            · cases h2
          · exact hab (hcx.symm.trans hce.2)
      | cons y ys =>
        rw [List.nodup_cons] at hnda hndb
        have hih := ih xs ys hnda.2 hndb.2
          (fun u hu => hca u (List.mem_cons_of_mem x hu))
          (fun v hv => hcb v (List.mem_cons_of_mem y hv))
        have hcx : cellOf x = a := hca x (List.mem_cons_self ..)
        have hcy : cellOf y = b := hcb y (List.mem_cons_self ..)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [pairEmit, List.length_cons]; have := hih.1; omega
        · simp only [pairEmit, List.length_cons]; have := hih.2.1; omega
        · simp only [pairEmit, List.length_cons]; have := hih.2.2.1; omega
        · simp only [pairEmit, List.length_cons]; have := hih.2.2.2.1; omega
        · intro u hu; exact List.mem_cons_of_mem x (hih.2.2.2.2.1 u hu)
        · intro v hv; exact List.mem_cons_of_mem y (hih.2.2.2.2.2.1 v hv)
        · exact hih.2.2.2.2.2.2.1
        · exact hih.2.2.2.2.2.2.2.1
        · intro u hu hnu
          rw [List.mem_cons] at hu
          rcases hu with rfl | huxs
          · exact ⟨(u, y), by simp [pairEmit], rfl⟩
          · obtain ⟨e, he, he1⟩ := hih.2.2.2.2.2.2.2.2.1 u huxs hnu
            exact ⟨e, by simp [pairEmit, he], he1⟩
        · intro v hv hnv
          rw [List.mem_cons] at hv
          rcases hv with rfl | hvys
          · exact ⟨(x, v), by simp [pairEmit], rfl⟩
          · obtain ⟨e, he, he2⟩ := hih.2.2.2.2.2.2.2.2.2.1 v hvys hnv
            exact ⟨e, by simp [pairEmit, he], he2⟩
        · intro e he
          simp only [pairEmit, List.mem_cons] at he
          rcases he with rfl | htail
          · exact ⟨hcx, hcy⟩
          · exact hih.2.2.2.2.2.2.2.2.2.2.1 e htail
        · rw [isNodupLocalEdges_iff]
          simp only [pairEmit, List.map_cons, List.nodup_cons]
          refine ⟨?_, isNodupLocalEdges_iff.mp hih.2.2.2.2.2.2.2.2.2.2.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨e, he, heq⟩ := hmem
          have hce := hih.2.2.2.2.2.2.2.2.2.2.1 e he
          have hmem_u := pairEmit_mem_uncov repA repB k xs ys e he
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · rcases hmem_u with h1 | h2
            · exact hnda.1 h1
            · exact hndb.1 h2
          · exact hab (hce.1.symm.trans hcy)

/-- Queue-based `O(|pairs| + m)` edge builder over unordered distinct-color cell pairs. -/
public def buildEdgesFromPairs {m K : ℕ} (reps : Fin K → Fin m)
    (budget : Fin K → Fin K → ℕ) :
    List (Fin K × Fin K) → Array (List (Fin m)) → List (Fin m × Fin m) →
    TimeM ℕ (List (Fin m × Fin m) × Array (List (Fin m)))
  | [], uncov, acc => pure (acc, uncov)
  | (a, b) :: rest, uncov, acc => do
    let la := uncov.getD a.1 []
    let lb := uncov.getD b.1 []
    let (es, la', lb') := pairEmit (reps a) (reps b) (budget a b) la lb
    TimeM.tick (es.length + 1)
    let uncov' := (uncov.setIfInBounds a.1 la').setIfInBounds b.1 lb'
    buildEdgesFromPairs reps budget rest uncov' (es ++ acc)

private theorem buildEdgesFromPairs_size {m K : ℕ} (reps : Fin K → Fin m)
    (budget : Fin K → Fin K → ℕ) (pairs : List (Fin K × Fin K))
    (uncov : Array (List (Fin m))) (acc : List (Fin m × Fin m)) :
    (buildEdgesFromPairs reps budget pairs uncov acc).ret.2.size = uncov.size := by
  induction pairs generalizing uncov acc with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [buildEdgesFromPairs, TimeM.ret_bind]
    rw [ih]
    simp

private theorem buildEdgesFromPairs_acc_subset {m K : ℕ} (reps : Fin K → Fin m)
    (budget : Fin K → Fin K → ℕ) (pairs : List (Fin K × Fin K))
    (uncov : Array (List (Fin m))) (acc : List (Fin m × Fin m)) :
    ∀ e ∈ acc, e ∈ (buildEdgesFromPairs reps budget pairs uncov acc).ret.1 := by
  induction pairs generalizing uncov acc with
  | nil => intro e he; exact he
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro e he
    simp only [buildEdgesFromPairs, TimeM.ret_bind]
    exact ih _ _ e (List.mem_append_right _ he)

private theorem buildEdgesFromPairs_filter_disj {m K : ℕ} (cellOf : Fin m → Fin K)
    (reps : Fin K → Fin m) (hreps : ∀ i : Fin K, cellOf (reps i) = i)
    (budget : Fin K → Fin K → ℕ)
    {a b : Fin K} (pairs : List (Fin K × Fin K))
    (hlt_p : ∀ ab ∈ pairs, ab.1.1 < ab.2.1)
    (hdisj : ∀ ab ∈ pairs, ¬((ab.1 = a ∧ ab.2 = b) ∨ (ab.1 = b ∧ ab.2 = a)))
    (uncov : Array (List (Fin m))) (hsz : uncov.size = K)
    (huncov_nd : ∀ i : Fin K, (uncov[i.1]'(by omega)).Nodup)
    (huncov_c : ∀ i : Fin K, ∀ u ∈ uncov[i.1]'(by omega), cellOf u = i)
    (acc : List (Fin m × Fin m)) :
    ((buildEdgesFromPairs reps budget pairs uncov acc).ret.1.filter fun e =>
      decide ((cellOf e.1 = a ∧ cellOf e.2 = b) ∨ (cellOf e.1 = b ∧ cellOf e.2 = a))) =
    (acc.filter fun e =>
      decide ((cellOf e.1 = a ∧ cellOf e.2 = b) ∨ (cellOf e.1 = b ∧ cellOf e.2 = a))) := by
  induction pairs generalizing uncov acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    have hxy_lt : x.1 < y.1 := hlt_p (x, y) (List.mem_cons_self ..)
    have hxy : x ≠ y := fun h => by subst h; omega
    have hget_x : uncov.getD x.1 [] = uncov[x.1]'(by omega) := by simp [Array.getD, hsz]
    have hget_y : uncov.getD y.1 [] = uncov[y.1]'(by omega) := by simp [Array.getD, hsz]
    let pe := pairEmit (reps x) (reps y) (budget x y) (uncov[x.1]'(by omega))
      (uncov[y.1]'(by omega))
    have hpe := pairEmit_spec cellOf hxy (reps x) (reps y) (hreps x) (hreps y)
      (budget x y) (uncov[x.1]'(by omega)) (uncov[y.1]'(by omega))
      (huncov_nd x) (huncov_nd y) (huncov_c x) (huncov_c y)
    let uncov' := (uncov.setIfInBounds x.1 pe.2.1).setIfInBounds y.1 pe.2.2
    have hsz' : uncov'.size = K := by simp [uncov', hsz]
    have hx_ne_y : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    have huncov'_x : uncov'[x.1]'(by omega) = pe.2.1 := by
      simp only [uncov']
      rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_right hx_ne_y.symm,
        Array.getElem_setIfInBounds (by omega), ite_eq_left rfl]
    have huncov'_y : uncov'[y.1]'(by omega) = pe.2.2 := by
      simp only [uncov']
      rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_left rfl]
    have huncov'_other : ∀ i : Fin K, i ≠ x → i ≠ y →
        uncov'[i.1]'(by omega) = uncov[i.1]'(by omega) := fun i hix hiy => by
      have h1 : y.1 ≠ i.1 := fun h => hiy (Fin.ext h.symm)
      have h2 : x.1 ≠ i.1 := fun h => hix (Fin.ext h.symm)
      simp only [uncov']
      rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_right h1,
        Array.getElem_setIfInBounds (by omega), ite_eq_right h2]
    have huncov'_nd : ∀ i : Fin K, (uncov'[i.1]'(by omega)).Nodup := fun i => by
      by_cases hix : i = x
      · subst i; rw [huncov'_x]; exact hpe.2.2.2.2.2.2.1
      · by_cases hiy : i = y
        · subst i; rw [huncov'_y]; exact hpe.2.2.2.2.2.2.2.1
        · rw [huncov'_other i hix hiy]; exact huncov_nd i
    have huncov'_c : ∀ i : Fin K, ∀ u ∈ uncov'[i.1]'(by omega), cellOf u = i := fun i u hu => by
      by_cases hix : i = x
      · subst i; rw [huncov'_x] at hu; exact huncov_c x u (hpe.2.2.2.2.1 u hu)
      · by_cases hiy : i = y
        · subst i; rw [huncov'_y] at hu; exact huncov_c y u (hpe.2.2.2.2.2.1 u hu)
        · rw [huncov'_other i hix hiy] at hu; exact huncov_c i u hu
    have hstep : (buildEdgesFromPairs reps budget ((x, y) :: rest) uncov acc).ret.1 =
        (buildEdgesFromPairs reps budget rest uncov' (pe.1 ++ acc)).ret.1 := by
      simp only [buildEdgesFromPairs, TimeM.ret_bind, hget_x, hget_y, pe, uncov']
    rw [hstep, ih (fun q hq => hlt_p q (List.mem_cons_of_mem _ hq))
      (fun q hq => hdisj q (List.mem_cons_of_mem _ hq)) uncov' hsz' huncov'_nd huncov'_c
      (pe.1 ++ acc), List.filter_append]
    have hnone : pe.1.filter (fun e => decide ((cellOf e.1 = a ∧ cellOf e.2 = b) ∨
        (cellOf e.1 = b ∧ cellOf e.2 = a))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have hce := hpe.2.2.2.2.2.2.2.2.2.2.1 e he
      have hne := hdisj (x, y) (List.mem_cons_self ..)
      simp only [decide_eq_true_eq]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (Or.inl ⟨hce.1.symm.trans h1, hce.2.symm.trans h2⟩)
      · exact hne (Or.inr ⟨hce.1.symm.trans h1, hce.2.symm.trans h2⟩)
    rw [hnone, List.nil_append]

private theorem sum_set_two {K : ℕ} {α : Type*} (arr : Array (List α)) (hsz : arr.size = K)
    {a b : Fin K} (hab : a ≠ b) (la' lb' : List α) :
    let arr' := (arr.setIfInBounds a.1 la').setIfInBounds b.1 lb'
    (∑ i : Fin K, (arr'[i.1]'(by simp [arr', hsz])).length) +
      (arr[a.1]'(by omega)).length + (arr[b.1]'(by omega)).length =
    (∑ i : Fin K, (arr[i.1]'(by omega)).length) + la'.length + lb'.length := by
  have ha_ne_b : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  let arr' := (arr.setIfInBounds a.1 la').setIfInBounds b.1 lb'
  have hsz' : arr'.size = K := by simp [arr', hsz]
  have hget_a : arr'[a.1]'(by omega) = la' := by
    simp only [arr']
    rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_right ha_ne_b.symm,
      Array.getElem_setIfInBounds (by omega), ite_eq_left rfl]
  have hget_b : arr'[b.1]'(by omega) = lb' := by
    simp only [arr']
    rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_left rfl]
  have hget_other : ∀ i : Fin K, i ≠ a → i ≠ b →
      arr'[i.1]'(by omega) = arr[i.1]'(by omega) := fun i hia hib => by
    have h1 : b.1 ≠ i.1 := fun h => hib (Fin.ext h.symm)
    have h2 : a.1 ≠ i.1 := fun h => hia (Fin.ext h.symm)
    simp only [arr']
    rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_right h1,
      Array.getElem_setIfInBounds (by omega), ite_eq_right h2]
  have hsplit : ∀ (f : Fin K → ℕ),
      ∑ i : Fin K, f i = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := fun f => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ f hb_mem]
    omega
  dsimp only
  rw [hsplit (fun i => (arr'[i.1]'(by omega)).length),
    hsplit (fun i => (arr[i.1]'(by omega)).length), hget_a, hget_b]
  have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, (arr'[i.1]'(by omega)).length =
      ∑ i ∈ (Finset.univ.erase a).erase b, (arr[i.1]'(by omega)).length := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hget_other i hia hib]
  rw [hrest]
  omega

/-- Full specification of `buildEdgesFromPairs` using the potential `Φ(uncov) = ∑ |uncov[i]|`. -/
private theorem buildEdgesFromPairs_spec {m K : ℕ} (cellOf : Fin m → Fin K)
    (reps : Fin K → Fin m) (hreps : ∀ i : Fin K, cellOf (reps i) = i)
    (budget : Fin K → Fin K → ℕ)
    (pairs : List (Fin K × Fin K)) (hnd_p : pairs.Nodup)
    (hlt_p : ∀ ab ∈ pairs, ab.1.1 < ab.2.1)
    (uncov : Array (List (Fin m))) (hsz : uncov.size = K)
    (huncov_nd : ∀ i : Fin K, (uncov[i.1]'(by omega)).Nodup)
    (huncov_c : ∀ i : Fin K, ∀ u ∈ uncov[i.1]'(by omega), cellOf u = i)
    (acc : List (Fin m × Fin m)) (hacc_nd : IsNodupLocalEdges acc)
    (hacc_disj : ∀ e ∈ acc, ∀ ab ∈ pairs,
      ¬((cellOf e.1 = ab.1 ∧ cellOf e.2 = ab.2) ∨ (cellOf e.1 = ab.2 ∧ cellOf e.2 = ab.1))) :
    let res := buildEdgesFromPairs reps budget pairs uncov acc
    res.time + ∑ i : Fin K,
        (res.ret.2[i.1]'(by rw [buildEdgesFromPairs_size, hsz]; exact i.2)).length ≤
      pairs.length + ∑ i : Fin K, (uncov[i.1]'(by omega)).length ∧
    res.ret.1.length +
      ∑ i : Fin K, (res.ret.2[i.1]'(by rw [buildEdgesFromPairs_size, hsz]; exact i.2)).length ≤
      acc.length + ∑ i : Fin K, (uncov[i.1]'(by omega)).length ∧
    IsNodupLocalEdges res.ret.1 ∧
    (∀ i : Fin K,
      (res.ret.2[i.1]'(by rw [buildEdgesFromPairs_size, hsz]; exact i.2)).length =
        (uncov[i.1]'(by omega)).length -
          (pairs.map fun ab => if ab.1 = i ∨ ab.2 = i then budget ab.1 ab.2 else 0).sum) ∧
    (∀ i : Fin K, ∀ u ∈ uncov[i.1]'(by omega),
      u ∉ res.ret.2[i.1]'(by rw [buildEdgesFromPairs_size, hsz]; exact i.2) →
        ∃ e ∈ res.ret.1, e.1 = u ∨ e.2 = u) ∧
    (∀ e ∈ res.ret.1, e ∈ acc ∨ (cellOf e.1, cellOf e.2) ∈ pairs) ∧
    (∀ ab ∈ pairs,
      (res.ret.1.filter fun e =>
        decide ((cellOf e.1 = ab.1 ∧ cellOf e.2 = ab.2) ∨
          (cellOf e.1 = ab.2 ∧ cellOf e.2 = ab.1))).length ≤ budget ab.1 ab.2) := by
  induction pairs generalizing uncov acc with
  | nil =>
    refine ⟨by simp [buildEdgesFromPairs], by simp [buildEdgesFromPairs], hacc_nd,
      fun i => by simp [buildEdgesFromPairs], fun i u hu hnu => absurd hu hnu,
      fun e he => Or.inl he, fun _ h => by cases h⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rw [List.nodup_cons] at hnd_p
    have hab_lt : a.1 < b.1 := hlt_p (a, b) (List.mem_cons_self ..)
    have hab : a ≠ b := fun h => by subst h; omega
    have ha_ne_b : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hlt_rest : ∀ p ∈ rest, p.1.1 < p.2.1 := fun p hp =>
      hlt_p p (List.mem_cons_of_mem _ hp)
    have hget_a : uncov.getD a.1 [] = uncov[a.1]'(by omega) := by simp [Array.getD, hsz]
    have hget_b : uncov.getD b.1 [] = uncov[b.1]'(by omega) := by simp [Array.getD, hsz]
    let la := uncov[a.1]'(by omega)
    let lb := uncov[b.1]'(by omega)
    let pe := pairEmit (reps a) (reps b) (budget a b) la lb
    let es := pe.1
    let la' := pe.2.1
    let lb' := pe.2.2
    have hpe := pairEmit_spec cellOf hab (reps a) (reps b) (hreps a) (hreps b)
      (budget a b) la lb (huncov_nd a) (huncov_nd b) (huncov_c a) (huncov_c b)
    let uncov' := (uncov.setIfInBounds a.1 la').setIfInBounds b.1 lb'
    have hsz' : uncov'.size = K := by simp [uncov', hsz]
    have huncov'_a : uncov'[a.1]'(by omega) = la' := by
      simp only [uncov']
      rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_right ha_ne_b.symm,
        Array.getElem_setIfInBounds (by omega), ite_eq_left rfl]
    have huncov'_b : uncov'[b.1]'(by omega) = lb' := by
      simp only [uncov']
      rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_left rfl]
    have huncov'_other : ∀ i : Fin K, i ≠ a → i ≠ b →
        uncov'[i.1]'(by omega) = uncov[i.1]'(by omega) := fun i hia hib => by
      have h1 : b.1 ≠ i.1 := fun h => hib (Fin.ext h.symm)
      have h2 : a.1 ≠ i.1 := fun h => hia (Fin.ext h.symm)
      simp only [uncov']
      rw [Array.getElem_setIfInBounds (by simp [hsz]), ite_eq_right h1,
        Array.getElem_setIfInBounds (by omega), ite_eq_right h2]
    have huncov'_nd : ∀ i : Fin K, (uncov'[i.1]'(by omega)).Nodup := fun i => by
      by_cases hia : i = a
      · subst i; rw [huncov'_a]; exact hpe.2.2.2.2.2.2.1
      · by_cases hib : i = b
        · subst i; rw [huncov'_b]; exact hpe.2.2.2.2.2.2.2.1
        · rw [huncov'_other i hia hib]; exact huncov_nd i
    have huncov'_c : ∀ i : Fin K, ∀ u ∈ uncov'[i.1]'(by omega), cellOf u = i := fun i u hu => by
      by_cases hia : i = a
      · subst i; rw [huncov'_a] at hu; exact huncov_c a u (hpe.2.2.2.2.1 u hu)
      · by_cases hib : i = b
        · subst i; rw [huncov'_b] at hu; exact huncov_c b u (hpe.2.2.2.2.2.1 u hu)
        · rw [huncov'_other i hia hib] at hu; exact huncov_c i u hu
    have hacc'_nd : IsNodupLocalEdges (es ++ acc) := by
      rw [isNodupLocalEdges_iff, List.map_append, List.nodup_append]
      refine ⟨isNodupLocalEdges_iff.mp hpe.2.2.2.2.2.2.2.2.2.2.2,
        isNodupLocalEdges_iff.mp hacc_nd, fun x hx y hy hxy => ?_⟩
      rw [List.mem_map] at hx hy
      obtain ⟨e₁, he₁, rfl⟩ := hx
      obtain ⟨e₂, he₂, rfl⟩ := hy
      have hce₁ := hpe.2.2.2.2.2.2.2.2.2.2.1 e₁ he₁
      rw [Sym2.eq_iff] at hxy
      have hdisj := hacc_disj e₂ he₂ (a, b) (List.mem_cons_self ..)
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdisj (Or.inl ⟨by rw [← h1]; exact hce₁.1, by rw [← h2]; exact hce₁.2⟩)
      · exact hdisj (Or.inr ⟨by rw [← h2]; exact hce₁.2, by rw [← h1]; exact hce₁.1⟩)
    have hacc'_disj : ∀ e ∈ es ++ acc, ∀ p ∈ rest,
        ¬((cellOf e.1 = p.1 ∧ cellOf e.2 = p.2) ∨ (cellOf e.1 = p.2 ∧ cellOf e.2 = p.1)) := by
      intro e he p hp
      rw [List.mem_append] at he
      rcases he with hes | hacc_e
      · have hce := hpe.2.2.2.2.2.2.2.2.2.2.1 e hes
        have hplt : p.1.1 < p.2.1 := hlt_rest p hp
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hp_eq : (a, b) = p := Prod.ext (hce.1.symm.trans h1) (hce.2.symm.trans h2)
          exact hnd_p.1 (hp_eq ▸ hp)
        · have : a.1 = p.2.1 := congrArg Fin.val (hce.1.symm.trans h1)
          have : b.1 = p.1.1 := congrArg Fin.val (hce.2.symm.trans h2)
          omega
      · exact hacc_disj e hacc_e p (List.mem_cons_of_mem _ hp)
    have hih := ih hnd_p.2 hlt_rest uncov' hsz' huncov'_nd huncov'_c (es ++ acc) hacc'_nd
      hacc'_disj
    have hpot : es.length + ∑ i : Fin K, (uncov'[i.1]'(by omega)).length ≤
        ∑ i : Fin K, (uncov[i.1]'(by omega)).length := by
      have hsum2 := sum_set_two uncov hsz hab la' lb'
      have hpe2 := hpe.2.1
      change es.length + la'.length + lb'.length ≤ la.length + lb.length at hpe2
      dsimp only at hsum2
      change (∑ i : Fin K, (uncov'[i.1]'(by omega)).length) + la.length + lb.length =
        (∑ i : Fin K, (uncov[i.1]'(by omega)).length) + la'.length + lb'.length at hsum2
      omega
    have hstep_eq : buildEdgesFromPairs reps budget ((a, b) :: rest) uncov acc =
        (do
          TimeM.tick (es.length + 1)
          buildEdgesFromPairs reps budget rest uncov' (es ++ acc)) := by
      simp only [buildEdgesFromPairs, hget_a, hget_b, la, lb, pe, es, la', lb', uncov']
    have hEq_arr : ∀ i : Fin K,
        (buildEdgesFromPairs reps budget ((a, b) :: rest) uncov acc).ret.2[i.1]'(by
          rw [buildEdgesFromPairs_size, hsz]; exact i.2) =
        (buildEdgesFromPairs reps budget rest uncov' (es ++ acc)).ret.2[i.1]'(by
          rw [buildEdgesFromPairs_size, hsz']; exact i.2) := fun i => by
      have : ∀ (x y : Array (List (Fin m))) (h : x = y) (hx : i.1 < x.size) (hy : i.1 < y.size),
          x[i.1]'hx = y[i.1]'hy := fun _ _ h _ _ => by subst h; rfl
      exact this _ _ (by rw [hstep_eq, TimeM.ret_bind]) _ _
    have htime_step : (buildEdgesFromPairs reps budget ((a, b) :: rest) uncov acc).time =
        es.length + 1 + (buildEdgesFromPairs reps budget rest uncov' (es ++ acc)).time := by
      rw [hstep_eq, TimeM.time_bind, TimeM.time_tick]
    have hret1_step : (buildEdgesFromPairs reps budget ((a, b) :: rest) uncov acc).ret.1 =
        (buildEdgesFromPairs reps budget rest uncov' (es ++ acc)).ret.1 := by
      rw [hstep_eq, TimeM.ret_bind]
    have hsum_arr : ∑ i : Fin K,
        ((buildEdgesFromPairs reps budget ((a, b) :: rest) uncov acc).ret.2[i.1]'(by
          rw [buildEdgesFromPairs_size, hsz]; exact i.2)).length =
        ∑ i : Fin K, ((buildEdgesFromPairs reps budget rest uncov' (es ++ acc)).ret.2[i.1]'(by
          rw [buildEdgesFromPairs_size, hsz']; exact i.2)).length :=
      Finset.sum_congr rfl fun i _ => congrArg List.length (hEq_arr i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htime_step, hsum_arr, List.length_cons]
      have h1 := hih.1
      omega
    · rw [hret1_step, hsum_arr]
      have h2 := hih.2.1
      rw [List.length_append] at h2
      omega
    · rw [hret1_step]; exact hih.2.2.1
    · intro i
      rw [hEq_arr i, hih.2.2.2.1 i]
      simp only [List.map_cons, List.sum_cons]
      by_cases hia : i = a
      · subst hia
        rw [huncov'_a, hpe.2.2.1]
        simp only [true_or, ite_true, la]
        omega
      · by_cases hib : i = b
        · subst hib
          rw [huncov'_b, hpe.2.2.2.1]
          simp only [or_true, ite_true, lb]
          omega
        · rw [huncov'_other i hia hib]
          have hno : ¬(a = i ∨ b = i) := fun h => by rcases h with rfl | rfl <;> contradiction
          simp only [hno, ite_false, zero_add]
    · intro i u hu hnu
      rw [hEq_arr i] at hnu
      rw [hstep_eq, TimeM.ret_bind]
      by_cases hu' : u ∈ uncov'[i.1]'(by omega)
      · exact hih.2.2.2.2.1 i u hu' hnu
      · by_cases hia : i = a
        · subst hia
          rw [huncov'_a] at hu'
          obtain ⟨e, he, he1⟩ := hpe.2.2.2.2.2.2.2.2.1 u hu hu'
          exact ⟨e, buildEdgesFromPairs_acc_subset _ _ _ _ _ e (List.mem_append_left _ he),
            Or.inl he1⟩
        · by_cases hib : i = b
          · subst hib
            rw [huncov'_b] at hu'
            obtain ⟨e, he, he2⟩ := hpe.2.2.2.2.2.2.2.2.2.1 u hu hu'
            exact ⟨e, buildEdgesFromPairs_acc_subset _ _ _ _ _ e (List.mem_append_left _ he),
              Or.inr he2⟩
          · rw [huncov'_other i hia hib] at hu'; exact absurd hu hu'
    · intro e he
      rw [hstep_eq, TimeM.ret_bind] at he
      rcases hih.2.2.2.2.2.1 e he with h1 | h2
      · rw [List.mem_append] at h1
        rcases h1 with hes | hacc_e
        · have hce := hpe.2.2.2.2.2.2.2.2.2.2.1 e hes
          exact Or.inr (by rw [hce.1, hce.2]; exact List.mem_cons_self ..)
        · exact Or.inl hacc_e
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro p hp
      rw [hstep_eq, TimeM.ret_bind]
      rw [List.mem_cons] at hp
      rcases hp with rfl | hprest
      · have hrest_disj : ∀ q ∈ rest, ¬((q.1 = a ∧ q.2 = b) ∨ (q.1 = b ∧ q.2 = a)) := by
          intro q hq
          have hqlt := hlt_rest q hq
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hq_eq : q = (a, b) := Prod.ext h1 h2
            exact hnd_p.1 (hq_eq ▸ hq)
          · have : q.1.1 = b.1 := congrArg Fin.val h1
            have : q.2.1 = a.1 := congrArg Fin.val h2
            omega
        rw [buildEdgesFromPairs_filter_disj cellOf reps hreps budget rest hlt_rest hrest_disj
          uncov' hsz' huncov'_nd huncov'_c (es ++ acc), List.filter_append]
        have hacc_nil : (acc.filter fun e => decide ((cellOf e.1 = a ∧ cellOf e.2 = b) ∨
            (cellOf e.1 = b ∧ cellOf e.2 = a))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          simp only [decide_eq_true_eq]
          exact hacc_disj e he (a, b) (List.mem_cons_self ..)
        rw [hacc_nil, List.append_nil]
        exact (List.length_filter_le _ _).trans hpe.1
      · exact hih.2.2.2.2.2.2 p hprest

end PairReconstruction

section SubproblemAlgorithm

variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Canonical bijection `(Fin d → Fin r) ≃ Fin (r ^ d)`. -/
public noncomputable def cellEquiv (d r : ℕ) : (Fin d → Fin r) ≃ Fin (r ^ d) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])

/-- All unordered distinct-color pairs `(a, b)` in `Fin K` with `a < b`. -/
public noncomputable def distinctColorPairs {K : ℕ} {C : Type*} (col : Fin K → C) :
    List (Fin K × Fin K) := by
  classical
  exact (List.finRange K).flatMap fun a =>
    ((List.finRange K).filter fun b => decide (a.1 < b.1 ∧ col a ≠ col b)).map fun b => (a, b)

theorem mem_distinctColorPairs_iff {K : ℕ} {C : Type*} (col : Fin K → C)
    (a b : Fin K) :
    (a, b) ∈ distinctColorPairs col ↔ a.1 < b.1 ∧ col a ≠ col b := by
  classical
  simp [distinctColorPairs]

theorem distinctColorPairs_nodup {K : ℕ} {C : Type*} (col : Fin K → C) :
    (distinctColorPairs col).Nodup := by
  classical
  unfold distinctColorPairs
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · exact ((List.nodup_finRange K).filter _).map fun b₁ b₂ h => (Prod.mk.inj h).2
  · refine (List.nodup_finRange K).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro p hp₁ hp₂
    rw [List.mem_map] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, heq⟩ := hp₂
    exact hne (Prod.mk.inj heq).1.symm

theorem distinctColorPairs_length_le {K : ℕ} {C : Type*} (col : Fin K → C) :
    (distinctColorPairs col).length ≤ K * K := by
  classical
  unfold distinctColorPairs
  rw [List.length_flatMap]
  have hle : ∀ a ∈ List.finRange K,
      (((List.finRange K).filter fun b => decide (a.1 < b.1 ∧ col a ≠ col b)).map
        fun b => (a, b)).length ≤ K := fun a _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  calc ((List.finRange K).map fun a =>
        (((List.finRange K).filter fun b => decide (a.1 < b.1 ∧ col a ≠ col b)).map
          fun b => (a, b)).length).sum
      ≤ ((List.finRange K).map fun _ => K).sum := by
        have hgen : ∀ (L : List (Fin K)) (f g : Fin K → ℕ),
            (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
          intro L f g h
          induction L with
          | nil => simp
          | cons x tl ihl =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := h x (List.mem_cons_self ..)
            have h2 := ihl (fun y hy => h y (List.mem_cons_of_mem _ hy))
            omega
        exact hgen _ _ _ hle
    _ = K * K := by simp [List.sum_replicate]

/-- **Observation 14 converse algorithm (`obs-sgnf`, `main.tex:565, 576-589`)**:
Given a nonempty `SortedSubset` `sub` and any signature pair `(f, g)`, builds a duplicate-free
list of at most `|Q|` local edges in `O_{d,ε}(|Q|)` time. -/
public noncomputable def reconstructFromValidPair (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (ε : ℝ) (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (hm : 0 < sub.size)
    (f : (Fin d → Fin (subprobGridSteps d ε)) → (Fin d → Fin (subprobGridSteps d ε)) → ℕ) :
    TimeM ℕ (List (Fin sub.size × Fin sub.size)) := do
  let Q := sub.toFinset I hn
  let w := subprobBoxWidth d ε (minPen Q pen)
  let r := subprobGridSteps d ε
  let hr := subprobGridSteps_pos d ε
  let eqv := cellEquiv d r
  let cellArr ← scatterList (fun u : Fin sub.size =>
    eqv (subprobCellIdx Q w r hr (localPt I hn sub hsz u))) id (List.finRange sub.size)
  TimeM.tick (r ^ d)
  let active : List (Fin (r ^ d)) :=
    (List.finRange (r ^ d)).filter fun idx => !(cellArr.getD idx.1 []).isEmpty
  let K := active.length
  let ptsOf (a : Fin K) : List (Fin sub.size) := cellArr.getD (active[a.1]'a.2).1 []
  let repOf (a : Fin K) : Fin sub.size := (ptsOf a).headD ⟨0, hm⟩
  let cellOf (a : Fin K) : Fin d → Fin r := eqv.symm (active[a.1]'a.2)
  let colOf (a : Fin K) : C := I.cl (localPt I hn sub hsz (repOf a))
  let pairs := distinctColorPairs colOf
  TimeM.tick (K * K)
  let res ← buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
    (Array.ofFn ptsOf) []
  pure res.1

/-- **Observation 14 converse (`obs-sgnf`, `main.tex:565, 576-589`)**:
For any valid pair `(f, g)` on `Q = sub.toFinset I hn`, `reconstructFromValidPair` computes in
`≤ 2 * r^d + 2 * r^(2d) + 2 * |Q|` ticks a duplicate-free list `E_loc` of `≤ |Q|` edges whose
image `E ⊆ E(Q)` satisfies `f_E(c, c') ≤ f(c, c')` and `g_E(c) ≤ g(c)`. -/
theorem reconstructFromValidPair_spec (I : IndexedPointSet d p C) (hn : I.size = n)
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfn : HasForeignNeighbor I.toFinset I.cl)
    (hδ0 : 0 ≤ δ) (hpen : IsApproxPenalty I.toFinset I.cl δ pen)
    (sub : SortedSubset d n) (hsub : IsValidSortedSubset I hn pen sub)
    (hm : 0 < sub.size)
    (hbox : boxSide (sub.toFinset I hn) ≤ subprobBoxWidth d ε (minPen (sub.toFinset I hn) pen))
    (f : (Fin d → Fin (subprobGridSteps d ε)) → (Fin d → Fin (subprobGridSteps d ε)) → ℕ)
    (g : (Fin d → Fin (subprobGridSteps d ε)) → ℕ)
    (hvalid : IsValidPair (sub.toFinset I hn) I.cl
      (subprobBoxWidth d ε (minPen (sub.toFinset I hn) pen)) (subprobGridSteps d ε)
      (subprobGridSteps_pos d ε) f g) :
    let Q := sub.toFinset I hn
    let w := subprobBoxWidth d ε (minPen Q pen)
    let r := subprobGridSteps d ε
    let hr := subprobGridSteps_pos d ε
    let res := reconstructFromValidPair I hn pen ε sub hsub.size_eq hm f
    let E := edgesOfLocalList I hn sub hsub.size_eq res.ret
    res.time ≤ 2 * r ^ d + 2 * (r ^ d) ^ 2 + 2 * sub.size ∧
    res.ret.length ≤ sub.size ∧
    IsNodupLocalEdges res.ret ∧
    E ⊆ edgeSet Q I.cl ∧
    (∀ c ∈ nonemptyCells Q w r hr, ∀ c' ∈ nonemptyCells Q w r hr,
      edgeCountBetween Q w r hr E c c' ≤ f c c') ∧
    (∀ c ∈ nonemptyCells Q w r hr, unmatchedInCell Q w r hr E c ≤ g c) := by
  classical
  let Q := sub.toFinset I hn
  let w := subprobBoxWidth d ε (minPen Q pen)
  let r := subprobGridSteps d ε
  have hr : 0 < r := subprobGridSteps_pos d ε
  have hQne : Q.Nonempty := ⟨localPt I hn sub hsub.size_eq ⟨0, hm⟩, localPt_mem_toFinset hsub _⟩
  have hQS : Q ⊆ I.toFinset := sub.toFinset_subset I hn
  let eqv := cellEquiv d r
  let cellIdxOf (u : Fin sub.size) : Fin (r ^ d) :=
    eqv (subprobCellIdx Q w r hr (localPt I hn sub hsub.size_eq u))
  let scatRes := scatterList cellIdxOf id (List.finRange sub.size)
  have hscat_sz : scatRes.ret.size = r ^ d := (scatterList_spec cellIdxOf id _).1
  have hscat_eq : ∀ idx : Fin (r ^ d),
      scatRes.ret[idx.1]'(by omega) =
        (List.finRange sub.size).filter fun u => cellIdxOf u == idx := fun idx => by
    have h := (scatterList_spec cellIdxOf id (List.finRange sub.size)).2 idx
    rw [h, List.map_id]
  have hscat_getD : ∀ idx : Fin (r ^ d),
      scatRes.ret.getD idx.1 [] = scatRes.ret[idx.1]'(by omega) := fun idx => by
    simp [Array.getD, hscat_sz]
  let active : List (Fin (r ^ d)) :=
    (List.finRange (r ^ d)).filter fun idx => !(scatRes.ret.getD idx.1 []).isEmpty
  have hact_nd : active.Nodup := (List.nodup_finRange (r ^ d)).filter _
  let K := active.length
  have hK_le : K ≤ r ^ d := (List.length_filter_le _ _).trans (by simp)
  let ptsOf (a : Fin K) : List (Fin sub.size) := scatRes.ret.getD (active[a.1]'a.2).1 []
  let repOf (a : Fin K) : Fin sub.size := (ptsOf a).headD ⟨0, hm⟩
  let cellOf (a : Fin K) : Fin d → Fin r := eqv.symm (active[a.1]'a.2)
  let colOf (a : Fin K) : C := I.cl (localPt I hn sub hsub.size_eq (repOf a))
  let pairs := distinctColorPairs colOf
  have hpts_mem : ∀ (a : Fin K) (u : Fin sub.size),
      u ∈ ptsOf a ↔ subprobCellIdx Q w r hr (localPt I hn sub hsub.size_eq u) = cellOf a := by
    intro a u
    simp only [ptsOf, hscat_getD, hscat_eq, List.mem_filter, List.mem_finRange, true_and,
      beq_iff_eq, cellIdxOf, cellOf]
    exact eqv.eq_symm_apply.symm
  have hpts_nd : ∀ a : Fin K, (ptsOf a).Nodup := fun a => by
    simp only [ptsOf, hscat_getD, hscat_eq]
    exact (List.nodup_finRange sub.size).filter _
  have hpts_ne : ∀ a : Fin K, ptsOf a ≠ [] := fun a => by
    have hmem : active[a.1]'a.2 ∈ active := List.getElem_mem a.2
    simp only [active, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hmem
    exact hmem
  have hrep_mem : ∀ a : Fin K, repOf a ∈ ptsOf a := fun a => by
    cases h : ptsOf a with
    | nil => exact absurd h (hpts_ne a)
    | cons x xs => simp [repOf, h]
  have hcell_inj : Function.Injective cellOf := fun a₁ a₂ h => by
    have h1 : active[a₁.1]'a₁.2 = active[a₂.1]'a₂.2 := eqv.symm.injective h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hact_nd).mp h1)
  have hcell_mem_ne : ∀ a : Fin K, cellOf a ∈ nonemptyCells Q w r hr := fun a => by
    rw [mem_nonemptyCells_iff]
    refine ⟨localPt I hn sub hsub.size_eq (repOf a), (mem_cellPoints_iff hr).mpr
      ⟨localPt_mem_toFinset hsub _, (hpts_mem a (repOf a)).mp (hrep_mem a)⟩⟩
  have hcell_surj : ∀ c ∈ nonemptyCells Q w r hr, ∃ a : Fin K, cellOf a = c := by
    intro c hc
    obtain ⟨x, hx⟩ := (mem_nonemptyCells_iff hr).mp hc
    rw [mem_cellPoints_iff] at hx
    obtain ⟨u, hu_eq⟩ := (hsub.mem_toFinset_iff x).mp hx.1
    have hu_pt : localPt I hn sub hsub.size_eq u = x := by rw [localPt_eq]; exact hu_eq
    have hidx_ne : scatRes.ret.getD (eqv c).1 [] ≠ [] := by
      have hu_in : u ∈ scatRes.ret.getD (eqv c).1 [] := by
        rw [hscat_getD, hscat_eq, List.mem_filter]
        refine ⟨List.mem_finRange u, beq_iff_eq.mpr ?_⟩
        simp only [cellIdxOf, hu_pt, hx.2]
      intro h; rw [h] at hu_in; cases hu_in
    have hmem_act : eqv c ∈ active := by
      simp only [active, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      exact hidx_ne
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_act
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [cellOf, hget, Equiv.symm_apply_apply]
  have hcol_eq : ∀ a : Fin K,
      colOf a = cellColor Q I.cl w r hr (cellOf a) (hcell_mem_ne a) := fun a => by
    have hmem : localPt I hn sub hsub.size_eq (repOf a) ∈ cellPoints Q w r hr (cellOf a) :=
      (mem_cellPoints_iff hr).mpr ⟨localPt_mem_toFinset hsub _,
        (hpts_mem a (repOf a)).mp (hrep_mem a)⟩
    exact cl_eq_cellColor hd hε hε1 hfn hδ0 hpen hQS hQne hbox (hcell_mem_ne a) hmem
  -- Map each local point `u : Fin sub.size` to its active cell index `aOf u : Fin K`.
  have haOf_ex : ∀ u : Fin sub.size, ∃ a : Fin K, u ∈ ptsOf a := fun u => by
    have hc : subprobCellIdx Q w r hr (localPt I hn sub hsub.size_eq u) ∈ nonemptyCells Q w r hr :=
      (mem_nonemptyCells_iff hr).mpr ⟨localPt I hn sub hsub.size_eq u,
        (mem_cellPoints_iff hr).mpr ⟨localPt_mem_toFinset hsub u, rfl⟩⟩
    obtain ⟨a, ha⟩ := hcell_surj _ hc
    exact ⟨a, (hpts_mem a u).mpr ha.symm⟩
  let aOf (u : Fin sub.size) : Fin K := (haOf_ex u).choose
  have haOf_iff : ∀ (u : Fin sub.size) (a : Fin K), aOf u = a ↔ u ∈ ptsOf a := fun u a => by
    constructor
    · rintro rfl; exact (haOf_ex u).choose_spec
    · intro hu
      have h1 := (hpts_mem (aOf u) u).mp (haOf_ex u).choose_spec
      have h2 := (hpts_mem a u).mp hu
      exact hcell_inj (h1.symm.trans h2)
  have hsum_pts : ∑ a : Fin K, (ptsOf a).length = sub.size := by
    have hcard_eq : ∀ a : Fin K, (ptsOf a).length = (Finset.univ.filter fun u => aOf u = a).card :=
      fun a => by
        rw [← List.toFinset_card_of_nodup (hpts_nd a)]
        congr 1
        ext u
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, haOf_iff]
    simp_rw [hcard_eq]
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin sub.size)))
      (t := (Finset.univ : Finset (Fin K))) (f := aOf) (fun _ _ => Finset.mem_univ _)
    simpa using hpart.symm
  have hbuild := buildEdgesFromPairs_spec aOf repOf
    (fun a => (haOf_iff (repOf a) a).mpr (hrep_mem a))
    (fun a b => f (cellOf a) (cellOf b))
    pairs (distinctColorPairs_nodup colOf)
    (fun ab hab => ((mem_distinctColorPairs_iff colOf ab.1 ab.2).mp hab).1)
    (Array.ofFn ptsOf) (Array.size_ofFn)
    (fun a => by simp only [Array.getElem_ofFn]; exact hpts_nd a)
    (fun a u hu => by simp only [Array.getElem_ofFn] at hu; exact (haOf_iff u a).mpr hu)
    [] (by simp [isNodupLocalEdges_iff]) (fun _ h => by cases h)
  have hsum_ofFn : ∑ a : Fin K, ((Array.ofFn ptsOf)[a.1]'(by simp)).length = sub.size := by
    simpa [Array.getElem_ofFn] using hsum_pts
  have hrec_eq : reconstructFromValidPair I hn pen ε sub hsub.size_eq hm f =
      (do
        let _ ← scatRes
        TimeM.tick (r ^ d)
        TimeM.tick (K * K)
        let res ← buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
          (Array.ofFn ptsOf) []
        pure res.1) := by
    unfold reconstructFromValidPair
    rfl
  let E_loc := (buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
    (Array.ofFn ptsOf) []).ret.1
  have hret_eq : (reconstructFromValidPair I hn pen ε sub hsub.size_eq hm f).ret = E_loc := by
    rw [hrec_eq]; simp [E_loc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrec_eq]
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have h1 : scatRes.time = r ^ d + sub.size := by
      simp [scatRes, scatterList_time]
    have h2 : (buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
        (Array.ofFn ptsOf) []).time ≤ pairs.length + sub.size := by
      have := hbuild.1; rw [hsum_ofFn] at this; omega
    have h3 : pairs.length ≤ K * K := distinctColorPairs_length_le colOf
    have h4 : K * K ≤ (r ^ d) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hK_le hK_le
    change scatRes.time + (r ^ d + (K * K +
      (buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
        (Array.ofFn ptsOf) []).time)) ≤ 2 * r ^ d + 2 * (r ^ d) ^ 2 + 2 * sub.size
    omega
  · rw [hret_eq]
    have := hbuild.2.1; rw [hsum_ofFn, List.length_nil, zero_add] at this
    change E_loc.length + _ ≤ sub.size at this; omega
  · rw [hret_eq]; exact hbuild.2.2.1
  · rw [hret_eq]
    intro e he
    rw [mem_edgesOfLocalList_iff] at he
    obtain ⟨uv, huv, rfl⟩ := he
    rw [mem_edgeSet_iff]
    refine ⟨localPt_mem_toFinset hsub uv.1, localPt_mem_toFinset hsub uv.2, ?_⟩
    rcases hbuild.2.2.2.2.2.1 uv huv with hnil | hmem_p
    · cases hnil
    · have hne_col : colOf (aOf uv.1) ≠ colOf (aOf uv.2) :=
        ((mem_distinctColorPairs_iff colOf _ _).mp hmem_p).2
      have hcl1 : I.cl (localPt I hn sub hsub.size_eq uv.1) = colOf (aOf uv.1) := by
        rw [hcol_eq (aOf uv.1)]
        exact cl_eq_cellColor hd hε hε1 hfn hδ0 hpen hQS hQne hbox (hcell_mem_ne _)
          ((mem_cellPoints_iff hr).mpr ⟨localPt_mem_toFinset hsub _,
            (hpts_mem _ _).mp ((haOf_iff uv.1 (aOf uv.1)).mp rfl)⟩)
      have hcl2 : I.cl (localPt I hn sub hsub.size_eq uv.2) = colOf (aOf uv.2) := by
        rw [hcol_eq (aOf uv.2)]
        exact cl_eq_cellColor hd hε hε1 hfn hδ0 hpen hQS hQne hbox (hcell_mem_ne _)
          ((mem_cellPoints_iff hr).mpr ⟨localPt_mem_toFinset hsub _,
            (hpts_mem _ _).mp ((haOf_iff uv.2 (aOf uv.2)).mp rfl)⟩)
      rw [hcl1, hcl2]; exact hne_col
  · intro c hc c' hc'
    rw [hret_eq]
    obtain ⟨a, rfl⟩ := hcell_surj c hc
    obtain ⟨b, rfl⟩ := hcell_surj c' hc'
    let pred (uv : Fin sub.size × Fin sub.size) : Bool :=
      decide ((aOf uv.1 = a ∧ aOf uv.2 = b) ∨ (aOf uv.1 = b ∧ aOf uv.2 = a))
    have hsub_card : edgeCountBetween Q w r hr (edgesOfLocalList I hn sub hsub.size_eq E_loc)
        (cellOf a) (cellOf b) ≤ (E_loc.filter pred).length := by
      have hsub_fin : ∀ e ∈ edgesOfLocalList I hn sub hsub.size_eq E_loc,
          (∃ x ∈ cellPoints Q w r hr (cellOf a), ∃ y ∈ cellPoints Q w r hr (cellOf b),
            e = s(x, y)) →
          e ∈ ((E_loc.filter pred).map fun uv =>
            s(localPt I hn sub hsub.size_eq uv.1,
              localPt I hn sub hsub.size_eq uv.2)).toFinset := by
        rintro e heE ⟨x, hx, y, hy, rfl⟩
        obtain ⟨uv, huv, heq⟩ := (mem_edgesOfLocalList_iff I hn sub hsub.size_eq E_loc _).mp heE
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨uv, List.mem_filter.mpr ⟨huv, ?_⟩, heq⟩
        rw [Sym2.eq_iff] at heq
        have hxa : subprobCellIdx Q w r hr x = cellOf a := ((mem_cellPoints_iff hr).mp hx).2
        have hyb : subprobCellIdx Q w r hr y = cellOf b := ((mem_cellPoints_iff hr).mp hy).2
        simp only [pred, decide_eq_true_eq]
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(haOf_iff uv.1 a).mpr ((hpts_mem a uv.1).mpr (by rw [h1, hxa])),
            (haOf_iff uv.2 b).mpr ((hpts_mem b uv.2).mpr (by rw [h2, hyb]))⟩
        · exact Or.inr ⟨(haOf_iff uv.1 b).mpr ((hpts_mem b uv.1).mpr (by rw [h1, hyb])),
            (haOf_iff uv.2 a).mpr ((hpts_mem a uv.2).mpr (by rw [h2, hxa]))⟩
      calc edgeCountBetween Q w r hr (edgesOfLocalList I hn sub hsub.size_eq E_loc)
              (cellOf a) (cellOf b)
          ≤ (((E_loc.filter pred).map fun uv =>
              s(localPt I hn sub hsub.size_eq uv.1,
                localPt I hn sub hsub.size_eq uv.2)).toFinset).card :=
            edgeCountBetween_le_of_subset hr hsub_fin
        _ ≤ ((E_loc.filter pred).map fun uv =>
              s(localPt I hn sub hsub.size_eq uv.1, localPt I hn sub hsub.size_eq uv.2)).length :=
            List.toFinset_card_le _
        _ = (E_loc.filter pred).length := List.length_map _
    apply hsub_card.trans
    by_cases hcol : colOf a = colOf b
    · have hnil : E_loc.filter pred = [] := by
        rw [List.filter_eq_nil_iff]
        intro uv huv
        rcases hbuild.2.2.2.2.2.1 uv huv with hnil' | hp
        · cases hnil'
        · have hne := ((mem_distinctColorPairs_iff colOf _ _).mp hp).2
          simp only [pred, decide_eq_true_eq]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] at hne
          · exact hne hcol
          · exact hne hcol.symm
      rw [hnil]; simp
    · rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · have hp : (a, b) ∈ pairs := (mem_distinctColorPairs_iff colOf a b).mpr ⟨hlt, hcol⟩
        exact hbuild.2.2.2.2.2.2 (a, b) hp
      · exact absurd (congrArg colOf (Fin.ext heq)) hcol
      · have hp : (b, a) ∈ pairs :=
          (mem_distinctColorPairs_iff colOf b a).mpr ⟨hgt, Ne.symm hcol⟩
        have hpred_sym : (E_loc.filter pred) =
            (E_loc.filter fun uv => decide ((aOf uv.1 = b ∧ aOf uv.2 = a) ∨
              (aOf uv.1 = a ∧ aOf uv.2 = b))) := by
          congr 1; funext uv; simp only [pred]; exact Bool.eq_iff_iff.mpr (by simp [or_comm])
        rw [hpred_sym, (hvalid.1 (cellOf a) hc (cellOf b) hc').1]
        exact hbuild.2.2.2.2.2.2 (b, a) hp
  · intro c hc
    rw [hret_eq]
    obtain ⟨a, rfl⟩ := hcell_surj c hc
    have hfinal_sz :
        (buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
          (Array.ofFn ptsOf) []).ret.2.size = K := by
      rw [buildEdgesFromPairs_size, Array.size_ofFn]
    let finalUncov :=
      (buildEdgesFromPairs repOf (fun a b => f (cellOf a) (cellOf b)) pairs
        (Array.ofFn ptsOf) []).ret.2[a.1]'(by omega)
    have hsub_u : (cellPoints Q w r hr (cellOf a) \
        endpoints (edgesOfLocalList I hn sub hsub.size_eq E_loc)) ⊆
        (finalUncov.map (localPt I hn sub hsub.size_eq)).toFinset := by
      intro x hx
      obtain ⟨hxc, hxnotE⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxQ, hxidx⟩ := (mem_cellPoints_iff hr).mp hxc
      obtain ⟨u, hu_eq⟩ := (hsub.mem_toFinset_iff x).mp hxQ
      have hu_pt : localPt I hn sub hsub.size_eq u = x := by rw [localPt_eq]; exact hu_eq
      have hu_in : u ∈ (Array.ofFn ptsOf)[a.1]'(by simp) := by
        simp only [Array.getElem_ofFn, hpts_mem, hu_pt, hxidx]
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨u, ?_, hu_pt⟩
      by_contra hnu
      obtain ⟨uv, huv, h1 | h2⟩ := hbuild.2.2.2.2.1 a u hu_in hnu
      · apply hxnotE
        rw [mem_endpoints_iff]
        refine ⟨s(localPt I hn sub hsub.size_eq uv.1, localPt I hn sub hsub.size_eq uv.2),
          (mem_edgesOfLocalList_iff I hn sub hsub.size_eq E_loc _).mpr ⟨uv, huv, rfl⟩, ?_⟩
        rw [h1, hu_pt]; exact Sym2.mem_mk_left _ _
      · apply hxnotE
        rw [mem_endpoints_iff]
        refine ⟨s(localPt I hn sub hsub.size_eq uv.1, localPt I hn sub hsub.size_eq uv.2),
          (mem_edgesOfLocalList_iff I hn sub hsub.size_eq E_loc _).mpr ⟨uv, huv, rfl⟩, ?_⟩
        rw [h2, hu_pt]; exact Sym2.mem_mk_right _ _
    have hunm_le : unmatchedInCell Q w r hr (edgesOfLocalList I hn sub hsub.size_eq E_loc)
        (cellOf a) ≤ finalUncov.length := by
      calc unmatchedInCell Q w r hr (edgesOfLocalList I hn sub hsub.size_eq E_loc) (cellOf a)
          ≤ ((finalUncov.map (localPt I hn sub hsub.size_eq)).toFinset).card :=
            unmatchedInCell_le_of_subset hr hsub_u
        _ ≤ (finalUncov.map (localPt I hn sub hsub.size_eq)).length := List.toFinset_card_le _
        _ = finalUncov.length := List.length_map _
    have hpts_card : (ptsOf a).length = (cellPoints Q w r hr (cellOf a)).card := by
      have himg : (ptsOf a).toFinset.image (localPt I hn sub hsub.size_eq) =
          cellPoints Q w r hr (cellOf a) := by
        ext x
        simp only [Finset.mem_image, List.mem_toFinset, hpts_mem, mem_cellPoints_iff]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨localPt_mem_toFinset hsub u, hu⟩
        · rintro ⟨hxQ, hxidx⟩
          obtain ⟨u, hu_eq⟩ := (hsub.mem_toFinset_iff x).mp hxQ
          have hu_pt : localPt I hn sub hsub.size_eq u = x := by rw [localPt_eq]; exact hu_eq
          exact ⟨u, by rwa [hu_pt], hu_pt⟩
      rw [← himg, Finset.card_image_of_injective _ (localPt_injective hsub),
        List.toFinset_card_of_nodup (hpts_nd a)]
    have hsum_deg : (pairs.map fun ab =>
        if ab.1 = a ∨ ab.2 = a then f (cellOf ab.1) (cellOf ab.2) else 0).sum =
        ∑ c' ∈ nonemptyCells Q w r hr, f (cellOf a) c' := by
      have hlist_to_fin : (pairs.map fun ab =>
          if ab.1 = a ∨ ab.2 = a then f (cellOf ab.1) (cellOf ab.2) else 0).sum =
          ∑ ab ∈ pairs.toFinset,
            if ab.1 = a ∨ ab.2 = a then f (cellOf ab.1) (cellOf ab.2) else 0 := by
        rw [← List.sum_toFinset _ (distinctColorPairs_nodup colOf)]
      rw [hlist_to_fin]
      -- Split `∑ c' ∈ nonemptyCells` via bijection `b : Fin K ↦ cellOf b`.
      have hbi : (∑ c' ∈ nonemptyCells Q w r hr, f (cellOf a) c') =
          ∑ b : Fin K, f (cellOf a) (cellOf b) := by
        symm
        refine Finset.sum_bij (fun b _ => cellOf b) (fun b _ => hcell_mem_ne b)
          (fun b₁ _ b₂ _ h => hcell_inj h) (fun c' hc' => by
            obtain ⟨b, rfl⟩ := hcell_surj c' hc'; exact ⟨b, Finset.mem_univ b, rfl⟩)
          (fun _ _ => rfl)
      rw [hbi]
      let activeB := (Finset.univ : Finset (Fin K)).filter fun b => colOf a ≠ colOf b
      have hsum_actB : ∑ b : Fin K, f (cellOf a) (cellOf b) =
          ∑ b ∈ activeB, f (cellOf a) (cellOf b) := by
        rw [← Finset.sum_subset (Finset.subset_univ activeB)]
        intro b _ hb
        simp only [activeB, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
        exact (hvalid.1 (cellOf a) hc (cellOf b) (hcell_mem_ne b)).2.1
          (by rw [← hcol_eq a, ← hcol_eq b, hb])
      let incP := pairs.toFinset.filter fun ab => ab.1 = a ∨ ab.2 = a
      have hsum_inc : (∑ ab ∈ pairs.toFinset,
          if ab.1 = a ∨ ab.2 = a then f (cellOf ab.1) (cellOf ab.2) else 0) =
          ∑ ab ∈ incP, f (cellOf ab.1) (cellOf ab.2) := by
        rw [Finset.sum_filter]
      rw [hsum_actB, hsum_inc]
      refine Finset.sum_bij (fun ab _ => if ab.1 = a then ab.2 else ab.1)
        (fun ab hab => by
          obtain ⟨hp, hor⟩ := Finset.mem_filter.mp hab
          have hmem := (mem_distinctColorPairs_iff colOf ab.1 ab.2).mp (List.mem_toFinset.mp hp)
          simp only [activeB, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hor with rfl | rfl
          · simp [hmem.2]
          · have hne : ab.1 ≠ ab.2 := fun h => by
              have : ab.1.1 = ab.2.1 := congrArg Fin.val h; omega
            simp [hne, Ne.symm hmem.2])
        (fun ab₁ h₁ ab₂ h₂ heq => by
          obtain ⟨hp₁, hor₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hp₂, hor₂⟩ := Finset.mem_filter.mp h₂
          have h1 :=
            ((mem_distinctColorPairs_iff colOf ab₁.1 ab₁.2).mp (List.mem_toFinset.mp hp₁)).1
          have h2 :=
            ((mem_distinctColorPairs_iff colOf ab₂.1 ab₂.2).mp (List.mem_toFinset.mp hp₂)).1
          rcases hor₁ with h₁a | h₁b <;> rcases hor₂ with h₂a | h₂b
          · simp only [h₁a, h₂a, ite_true] at heq
            exact Prod.ext (h₁a.trans h₂a.symm) heq
          · have hne₂ : ab₂.1 ≠ a := fun h => by rw [h, h₂b] at h2; omega
            simp only [h₁a, ite_true, hne₂, ite_false] at heq
            rw [h₁a] at h1; rw [h₂b, ← heq] at h2; omega
          · have hne₁ : ab₁.1 ≠ a := fun h => by rw [h, h₁b] at h1; omega
            simp only [hne₁, ite_false, h₂a, ite_true] at heq
            rw [h₁b] at h1; rw [h₂a, heq.symm] at h2; omega
          · have hne₁ : ab₁.1 ≠ a := fun h => by rw [h, h₁b] at h1; omega
            have hne₂ : ab₂.1 ≠ a := fun h => by rw [h, h₂b] at h2; omega
            simp only [hne₁, hne₂, ite_false] at heq
            exact Prod.ext heq (h₁b.trans h₂b.symm))
        (fun b hb => by
          have hcol : colOf a ≠ colOf b := (Finset.mem_filter.mp hb).2
          rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
          · refine ⟨(a, b), Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr ((mem_distinctColorPairs_iff colOf a b).mpr ⟨hlt, hcol⟩),
               Or.inl rfl⟩, by simp⟩
          · exact absurd (congrArg colOf (Fin.ext heq)) hcol
          · refine ⟨(b, a), Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr ((mem_distinctColorPairs_iff colOf b a).mpr ⟨hgt,
                Ne.symm hcol⟩),
               Or.inr rfl⟩, by
              have hba : b ≠ a := fun h => by subst h; omega
              simp [hba]⟩)
        (fun ab hab => by
          obtain ⟨hp, hor⟩ := Finset.mem_filter.mp hab
          have h1 := ((mem_distinctColorPairs_iff colOf ab.1 ab.2).mp (List.mem_toFinset.mp hp)).1
          rcases hor with h1a | h1b
          · simp [h1a]
          · have hne : ab.1 ≠ a := fun h => by rw [h, h1b] at h1; omega
            rw [ite_eq_right hne, ← h1b]
            exact (hvalid.1 (cellOf ab.1) (hcell_mem_ne _) (cellOf ab.2) (hcell_mem_ne _)).1)
    have hlen_f := hbuild.2.2.2.1 a
    change finalUncov.length = ((Array.ofFn ptsOf)[a.1]'(by simp)).length - _ at hlen_f
    simp only [Array.getElem_ofFn] at hlen_f
    rw [hpts_card, hsum_deg] at hlen_f
    have hval_a := hvalid.2 (cellOf a) hc
    change (cellPoints Q w r hr (cellOf a)).card ≤
      g (cellOf a) + ∑ c' ∈ nonemptyCells Q w r hr, f (cellOf a) c' at hval_a
    change unmatchedInCell Q w r hr (edgesOfLocalList I hn sub hsub.size_eq E_loc) (cellOf a) ≤
      g (cellOf a)
    omega


end SubproblemAlgorithm

end Papers.arxiv_2402_15837

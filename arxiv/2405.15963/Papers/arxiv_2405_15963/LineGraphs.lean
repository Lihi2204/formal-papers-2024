module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2405_15963.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# Collections of Lines (Disjoint Paths) and Their MinLA Characterization

This module formalizes collections of disjoint lines (paths) `IsLineGraph` and proves their
exact path decomposition and Minimum Linear Arrangement (MinLA) characterization for
`arXiv:2405.15963`.

## Main definitions

* `Papers.arxiv_2405_15963.IsLineGraph`: acyclic simple graphs of maximum degree at most `2`
  (disjoint unions of paths).
* `Papers.arxiv_2405_15963.IsPathOrder`: a duplicate-free enumeration of a connected component
  whose edges are precisely the consecutive pairs.

## Main results

* `exists_path_order_of_component`: every connected component of a line graph admits a path
  enumeration.
* `isMinLA_lineGraph_iff`: a permutation is a MinLA of a line graph iff every edge has stretch `1`.
* `isMinLA_lineGraph_of_le`: monotonicity of MinLA along subgraphs of line graphs.
* `isMinLA_lineGraph_path_positions`, `isMinLA_lineGraph_contiguous`: every path component occupies
  a contiguous interval in one of its two orientations.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.ListUpdate

/-- A graph `G` is a collection of disjoint lines (paths) iff it is acyclic and every vertex has
degree at most `2`. -/
def IsLineGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.IsAcyclic ∧ ∀ v : Fin n, vertexDegree G v ≤ 2

/-- Characterization of `IsLineGraph`. -/
theorem isLineGraph_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsLineGraph G ↔ G.IsAcyclic ∧ ∀ v : Fin n, vertexDegree G v ≤ 2 :=
  Iff.rfl

/-- The empty graph is a collection of disjoint lines. -/
theorem isLineGraph_bot {n : ℕ} : IsLineGraph (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨?_, fun v ↦ by simp⟩
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact hadj

/-- A list `L` is a path ordering of component `C` in `G` if it enumerates `C` without duplicates
such that edges within `C` are precisely the consecutive pairs of `L`. -/
def IsPathOrder {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (L : List (Fin n)) : Prop :=
  L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ C) ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
    (∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      ∃ (i : ℕ) (hi : i + 1 < L.length),
        (L[i]'(by omega) = u ∧ L[i + 1]'hi = v) ∨ (L[i]'(by omega) = v ∧ L[i + 1]'hi = u))

/-- Characterization of `IsPathOrder`. -/
theorem isPathOrder_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {L : List (Fin n)} :
    IsPathOrder G C L ↔
      L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ C) ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
        (∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
          ∃ (i : ℕ) (hi : i + 1 < L.length),
            (L[i]'(by omega) = u ∧ L[i + 1]'hi = v) ∨
              (L[i]'(by omega) = v ∧ L[i + 1]'hi = u)) :=
  Iff.rfl

/-- Reversing a path ordering yields a path ordering. -/
theorem IsPathOrder.reverse {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {L : List (Fin n)} (h : IsPathOrder G C L) : IsPathOrder G C L.reverse := by
  obtain ⟨hnd, hmem, hadj, honly⟩ := h
  refine ⟨List.nodup_reverse.mpr hnd, fun x ↦ by simp only [List.mem_reverse, hmem], ?_, ?_⟩
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
    have hstep := hadj (L.length - 1 - (i + 1)) (by omega)
    have hconv : L[L.length - 1 - (i + 1) + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by
      congr 1
    rw [hconv] at hstep
    exact hstep.symm
  · intro u hu v hv huv
    obtain ⟨i, hi, hpair⟩ := honly u hu v hv huv
    refine ⟨L.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
    have h1 : L.reverse[L.length - 2 - i]'(by rw [List.length_reverse]; omega) =
        L[i + 1]'hi := by
      rw [List.getElem_reverse]; congr 1; omega
    have h2 : L.reverse[L.length - 2 - i + 1]'(by rw [List.length_reverse]; omega) =
        L[i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [h1, h2]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- Helper: build a graph walk of length `m` along consecutive entries of a list `M`. -/
private def buildWalkAux {n : ℕ} {G : SimpleGraph (Fin n)} (M : List (Fin n))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < M.length), G.Adj (M[i]'(by omega)) (M[i + 1]'hi)) :
    ∀ (m a : ℕ) (ha : a + m < M.length), G.Walk (M[a]'(by omega)) (M[a + m]'ha)
  | 0, _, _ => SimpleGraph.Walk.nil
  | m + 1, a, ha =>
    (SimpleGraph.Walk.cons (hadj a (by omega))
      (buildWalkAux M hadj m (a + 1) (by omega))).copy rfl (by congr 1; omega)

/-- Any finite non-backtracking walk in an acyclic graph has no repeated vertices. -/
private theorem nodup_of_acyclic_no_backtrack {n : ℕ} {G : SimpleGraph (Fin n)}
    (hacyc : G.IsAcyclic) (M : List (Fin n))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < M.length), G.Adj (M[i]'(by omega)) (M[i + 1]'hi))
    (hnobt : ∀ (i : ℕ) (hi : i + 2 < M.length), M[i + 2]'hi ≠ M[i]'(by omega)) :
    M.Nodup := by
  classical
  by_contra hnd
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, ∃ hi : i + d < M.length,
      M[i]'(by omega) = M[i + d]'hi := by
    rw [List.nodup_iff_injective_getElem, Function.Injective] at hnd
    push Not at hnd
    obtain ⟨i, j, heq, hne⟩ := hnd
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · refine ⟨j.val - i.val, by omega, i.val, by omega, ?_⟩
      have hidx : i.val + (j.val - i.val) = j.val := by omega
      simpa only [hidx] using heq
    · refine ⟨i.val - j.val, by omega, j.val, by omega, ?_⟩
      have hidx : j.val + (i.val - j.val) = i.val := by omega
      simpa only [hidx] using heq.symm
  set d := Nat.find hex_rep with hd_def
  obtain ⟨hd_pos, i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex_rep
  simp only [← hd_def] at hd_pos hi₀_lt hi₀_eq
  have hd_min : ∀ d' < d, 0 < d' → ∀ i (hi : i + d' < M.length),
      M[i]'(by omega) ≠ M[i + d']'hi := fun d' hlt hpos i hi heq ↦
    Nat.find_min hex_rep hlt ⟨hpos, i, hi, heq⟩
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt
    have : d = 1 ∨ d = 2 := by omega
    rcases this with hd1 | hd2
    · have hi1 : i₀ + 1 < M.length := by omega
      have heq1 : M[i₀]'(by omega) = M[i₀ + 1]'hi1 := by
        convert hi₀_eq using 2; omega
      exact (hadj i₀ hi1).ne heq1
    · have hi2 : i₀ + 2 < M.length := by omega
      have heq2 : M[i₀]'(by omega) = M[i₀ + 2]'hi2 := by
        convert hi₀_eq using 2; omega
      exact hnobt i₀ hi2 heq2.symm
  have hbw_len : ∀ m a ha, (buildWalkAux M hadj m a ha).length = m := by
    intro m'
    induction m' with
    | zero => intro _ _; rfl
    | succ m' ih => intro a' ha'; simp [buildWalkAux, ih]
  have hbw_sup : ∀ m a ha, (buildWalkAux M hadj m a ha).support =
      (List.range (m + 1)).attach.map (fun ⟨r, hr⟩ ↦
        M[a + r]'(by rw [List.mem_range] at hr; omega)) := by
    intro m'
    induction m' with
    | zero => intro a' ha'; simp [buildWalkAux]
    | succ m' ih =>
      intro a' ha'
      simp only [buildWalkAux, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
        ih (a' + 1) (by omega)]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        cases idx with
        | zero => simp
        | succ idx =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
            List.getElem_range]
          congr 1; omega
  have hbw_edges : ∀ m a ha, (buildWalkAux M hadj m a ha).edges =
      (List.range m).attach.map (fun ⟨r, hr⟩ ↦
        s(M[a + r]'(by rw [List.mem_range] at hr; omega),
          M[a + r + 1]'(by rw [List.mem_range] at hr; omega))) := by
    intro m'
    induction m' with
    | zero => intro a' ha'; simp [buildWalkAux]
    | succ m' ih =>
      intro a' ha'
      simp only [buildWalkAux, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons,
        ih (a' + 1) (by omega)]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        cases idx with
        | zero => simp
        | succ idx =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
            List.getElem_range]
          have h1' : a' + 1 + idx = a' + (idx + 1) := by omega
          have h2' : a' + 1 + idx + 1 = a' + (idx + 1) + 1 := by omega
          congr 1 <;> congr 1
  let w : G.Walk (M[i₀]'(by omega)) (M[i₀]'(by omega)) :=
    (buildWalkAux M hadj d i₀ hi₀_lt).copy rfl hi₀_eq.symm
  have hw_cycle : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_copy, hbw_edges]
      rw [List.nodup_iff_injective_getElem]
      intro x y heq
      have hx : x.val < d := by simpa using x.isLt
      have hy : y.val < d := by simpa using y.isLt
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range] at heq
      by_contra hne
      have hval_ne : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
      wlog hxy : x.val < y.val generalizing x y
      · exact this (x := y) (y := x) hy hx heq.symm (Ne.symm hne) (Ne.symm hval_ne)
          (lt_of_le_of_ne (not_lt.mp hxy) (Ne.symm hval_ne))
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hd_min (y.val - x.val) (by omega) (by omega) (i₀ + x.val) (by omega) (by
          convert h1 using 2; omega)
      · by_cases hxy1 : x.val + 1 = y.val
        · exact hnobt (i₀ + x.val) (by omega) (by convert h1.symm using 2; omega)
        · exact hd_min (y.val - (x.val + 1)) (by omega) (by omega) (i₀ + x.val + 1) (by omega) (by
            convert h2 using 2; omega)
    · intro hnil
      have h0 : w.length = 0 := by rw [hnil]; rfl
      simp only [w, SimpleGraph.Walk.length_copy, hbw_len] at h0
      omega
    · rw [SimpleGraph.Walk.support_copy, hbw_sup, List.nodup_iff_injective_getElem]
      intro x y heq
      have hx : x.val < d := by simpa using x.isLt
      have hy : y.val < d := by simpa using y.isLt
      simp only [List.getElem_tail, List.getElem_map, List.getElem_attach,
        List.getElem_range] at heq
      by_contra hne
      have hval_ne : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
      wlog hxy : x.val < y.val generalizing x y
      · exact this (x := y) (y := x) hy hx heq.symm (Ne.symm hne) (Ne.symm hval_ne)
          (lt_of_le_of_ne (not_lt.mp hxy) (Ne.symm hval_ne))
      exact hd_min (y.val - x.val) (by omega) (by omega) (i₀ + (x.val + 1)) (by omega) (by
        convert heq using 2; omega)
  exact hacyc w hw_cycle

/-- Helper: iterate a non-backtracking step function inside a degree-2 component. -/
private noncomputable def walkStepAux {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (v₀ : Fin n) (hv₀ : v₀ ∈ C)
    (hex_next : ∀ (prev cur : Fin n), cur ∈ C → ∃ nxt ∈ C, G.Adj cur nxt ∧ nxt ≠ prev) :
    ℕ → { p : Fin n × Fin n // p.1 ∈ C ∧ p.2 ∈ C ∧ G.Adj p.1 p.2 }
  | 0 =>
    let h := hex_next v₀ v₀ hv₀
    ⟨(v₀, h.choose), hv₀, h.choose_spec.1, h.choose_spec.2.1⟩
  | k + 1 =>
    let prev := walkStepAux v₀ hv₀ hex_next k
    let h := hex_next prev.1.1 prev.1.2 prev.2.2.1
    ⟨(prev.1.2, h.choose), prev.2.2.1, h.choose_spec.1, h.choose_spec.2.1⟩

/-- Helper: greedily extend a non-backtracking path in a graph of max degree `≤ 2`. -/
private def buildPathAux {n : ℕ} (nextVert : Fin n → Fin n → Option (Fin n)) :
    ℕ → Fin n → Fin n → List (Fin n)
  | 0, _, cur => [cur]
  | k + 1, prev, cur =>
    match nextVert prev cur with
    | none => [cur]
    | some nxt => cur :: buildPathAux nextVert k cur nxt

/-- Every connected component of a line graph admits a path ordering. -/
theorem exists_path_order_of_component {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {C : Finset (Fin n)} (hC : C ∈ components G) :
    ∃ L : List (Fin n), IsPathOrder G C L := by
  classical
  have hC_closed : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C := by
    intro u hu w huw
    obtain ⟨r, rfl⟩ := mem_components_iff.mp hC
    exact mem_compFinset.mpr ((mem_compFinset.mp hu).trans huw.reachable)
  -- Step 1: find an endpoint `a ∈ C` with `degree a ≤ 1`.
  have hdeg_le2 : ∀ v : Fin n, G.degree v ≤ 2 := fun v ↦ by
    rw [← vertexDegree_eq_degree G v]; exact hG.2 v
  have hex_end : ∃ a ∈ C, G.degree a ≤ 1 := by
    by_contra hno
    push Not at hno
    have hdeg2 : ∀ v ∈ C, G.degree v = 2 := fun v hv ↦ le_antisymm (hdeg_le2 v) (hno v hv)
    obtain ⟨v₀, hv₀⟩ := nonempty_of_mem_components hC
    have hex_next : ∀ (prev cur : Fin n), cur ∈ C → ∃ nxt ∈ C, G.Adj cur nxt ∧ nxt ≠ prev := by
      intro prev cur hcur
      have hcard : (G.neighborFinset cur).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 cur hcur
      have hcard_erase : 1 ≤ ((G.neighborFinset cur).erase prev).card := by
        by_cases hp : prev ∈ G.neighborFinset cur
        · rw [Finset.card_erase_of_mem hp]; omega
        · rw [Finset.erase_eq_of_notMem hp]; omega
      obtain ⟨nxt, hnxt⟩ :=
        Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset cur).erase prev).card)
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hnxt
      exact ⟨nxt, hC_closed cur hcur nxt hnxt.2, hnxt.2, hnxt.1⟩
    let seq : ℕ → Fin n := fun k ↦ (walkStepAux v₀ hv₀ hex_next k).1.1
    let M : List (Fin n) := List.ofFn fun i : Fin (n + 1) ↦ seq i.val
    have hM_nd : M.Nodup := by
      refine nodup_of_acyclic_no_backtrack hG.1 M ?_ ?_
      · intro i hi
        simp only [M, List.length_ofFn] at hi
        simp only [M, List.getElem_ofFn, seq, walkStepAux]
        exact (walkStepAux v₀ hv₀ hex_next i).2.2.2
      · intro i hi
        simp only [M, List.length_ofFn] at hi
        simp only [M, List.getElem_ofFn, seq, walkStepAux]
        exact (hex_next (walkStepAux v₀ hv₀ hex_next i).1.1
          (walkStepAux v₀ hv₀ hex_next i).1.2
          (walkStepAux v₀ hv₀ hex_next i).2.2.1).choose_spec.2.2
    have hcard : M.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hM_nd]
      exact (Finset.card_le_univ M.toFinset).trans_eq (Fintype.card_fin n)
    simp only [M, List.length_ofFn] at hcard
    omega
  obtain ⟨a, haC, ha_deg⟩ := hex_end
  -- Step 2: walk greedily from `a`.
  let nextVert (prev cur : Fin n) : Option (Fin n) :=
    ((G.neighborFinset cur).erase prev).toList.head?
  have hnext_spec : ∀ prev cur nxt, nextVert prev cur = some nxt →
      G.Adj cur nxt ∧ nxt ≠ prev := by
    intro prev cur nxt h
    have hmem : nxt ∈ ((G.neighborFinset cur).erase prev).toList := List.mem_of_head? h
    rw [Finset.mem_toList, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hmem
    exact ⟨hmem.2, hmem.1⟩
  have hnext_none : ∀ prev cur, nextVert prev cur = none →
      ∀ w, G.Adj cur w → w = prev := by
    intro prev cur h w hadj
    by_contra hne
    have hmem : w ∈ ((G.neighborFinset cur).erase prev).toList := by
      rw [Finset.mem_toList, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hne, hadj⟩
    cases hlist : ((G.neighborFinset cur).erase prev).toList with
    | nil => rw [hlist] at hmem; cases hmem
    | cons _ _ =>
      simp only [nextVert, hlist, List.head?_cons] at h
      cases h
  have hbp_head : ∀ k prev cur, (buildPathAux nextVert k prev cur).head? = some cur := by
    intro k prev cur
    cases k with
    | zero => rfl
    | succ k => simp only [buildPathAux]; cases nextVert prev cur <;> rfl
  have hbp_mem_C : ∀ k prev cur, cur ∈ C → ∀ x ∈ buildPathAux nextVert k prev cur, x ∈ C := by
    intro k
    induction k with
    | zero =>
      intro _ cur hcur x hx
      simp only [buildPathAux, List.mem_singleton] at hx
      exact hx ▸ hcur
    | succ k ih =>
      intro prev cur hcur x hx
      simp only [buildPathAux] at hx
      cases h : nextVert prev cur with
      | none =>
        rw [h] at hx; simp only [List.mem_singleton] at hx; exact hx ▸ hcur
      | some nxt =>
        rw [h] at hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hcur
        · exact ih cur nxt (hC_closed cur hcur nxt (hnext_spec prev cur nxt h).1) x hxt
  have hbp_adj : ∀ k prev cur (i : ℕ) (hi : i + 1 < (buildPathAux nextVert k prev cur).length),
      G.Adj ((buildPathAux nextVert k prev cur)[i]'(by omega))
        ((buildPathAux nextVert k prev cur)[i + 1]'hi) := by
    intro k
    induction k with
    | zero => intro _ _ i hi; simp [buildPathAux] at hi
    | succ k ih =>
      intro prev cur i hi
      cases h : nextVert prev cur with
      | none => simp [buildPathAux, h] at hi
      | some nxt =>
        simp only [buildPathAux, h] at hi ⊢
        cases i with
        | zero =>
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp (hbp_head k cur nxt)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, htl]
          exact (hnext_spec prev cur nxt h).1
        | succ i =>
          exact ih cur nxt i (by simp only [List.length_cons] at hi; omega)
  have hbp_nobt : ∀ k prev cur,
      (∀ (i : ℕ) (hi : i + 2 < (buildPathAux nextVert k prev cur).length),
        (buildPathAux nextVert k prev cur)[i + 2]'hi ≠
          (buildPathAux nextVert k prev cur)[i]'(by omega)) ∧
      (∀ (h1 : 1 < (buildPathAux nextVert k prev cur).length),
        (buildPathAux nextVert k prev cur)[1]'h1 ≠ prev) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact ⟨fun i hi ↦ by simp [buildPathAux] at hi, fun h1 ↦ by simp [buildPathAux] at h1⟩
    | succ k ih =>
      intro prev cur
      constructor
      · intro i hi
        cases h : nextVert prev cur with
        | none => simp [buildPathAux, h] at hi
        | some nxt =>
          simp only [buildPathAux, h] at hi ⊢
          cases i with
          | zero => exact (ih cur nxt).2 (by simp only [List.length_cons] at hi; omega)
          | succ i => exact (ih cur nxt).1 i (by simp only [List.length_cons] at hi; omega)
      · intro h1
        cases h : nextVert prev cur with
        | none => simp [buildPathAux, h] at h1
        | some nxt =>
          simp only [buildPathAux, h] at h1 ⊢
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp (hbp_head k cur nxt)
          simp only [List.getElem_cons_succ, htl, List.getElem_cons_zero]
          exact (hnext_spec prev cur nxt h).2
  let L : List (Fin n) := buildPathAux nextVert C.card a a
  have hL_nodup : L.Nodup :=
    nodup_of_acyclic_no_backtrack hG.1 L (hbp_adj C.card a a) (hbp_nobt C.card a a).1
  have hL_sub_C : ∀ x ∈ L, x ∈ C := hbp_mem_C C.card a a haC
  have hL_len_le : L.length ≤ C.card := by
    rw [← List.toFinset_card_of_nodup hL_nodup]
    exact Finset.card_le_card fun x hx ↦ hL_sub_C x (List.mem_toFinset.mp hx)
  have hbp_stop : ∀ k prev cur, (G.Adj cur prev ∨ (cur = prev ∧ G.degree cur ≤ 1)) →
      (buildPathAux nextVert k prev cur).length ≤ k →
      ∀ (i : ℕ) (hi : i < (buildPathAux nextVert k prev cur).length),
        ∀ w, G.Adj ((buildPathAux nextVert k prev cur)[i]'hi) w →
          (i = 0 ∧ w = prev) ∨
          (∃ hi' : 0 < i, w = (buildPathAux nextVert k prev cur)[i - 1]'(by omega)) ∨
          (∃ hi' : i + 1 < (buildPathAux nextVert k prev cur).length,
            w = (buildPathAux nextVert k prev cur)[i + 1]'hi') := by
    intro k
    induction k with
    | zero => intro _ _ _ hle; simp [buildPathAux] at hle
    | succ k ih =>
      intro prev cur hpc hle i hi w hadj
      cases h : nextVert prev cur with
      | none =>
        simp only [buildPathAux, h, List.length_singleton] at hi hadj ⊢
        have hi0 : i = 0 := by omega
        subst hi0
        exact Or.inl ⟨rfl, hnext_none prev cur h w hadj⟩
      | some nxt =>
        simp only [buildPathAux, h] at hle hi hadj ⊢
        have hnxt := hnext_spec prev cur nxt h
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hadj
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp (hbp_head k cur nxt)
          by_cases hwp : w = prev
          · exact Or.inl ⟨rfl, hwp⟩
          · right; right
            refine ⟨by simp [htl], ?_⟩
            simp only [List.getElem_cons_succ, htl, List.getElem_cons_zero]
            rcases hpc with hprev_adj | ⟨_, hdeg1⟩
            · have hsub : ({prev, nxt} : Finset (Fin n)) ⊆ G.neighborFinset cur := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]
                rcases hz with rfl | rfl
                · exact hprev_adj
                · exact hnxt.1
              have hcard2 : ({prev, nxt} : Finset (Fin n)).card = 2 :=
                Finset.card_pair hnxt.2.symm
              have hcard_le : (G.neighborFinset cur).card ≤ 2 := by
                rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_le2 cur
              have heq_set := Finset.eq_of_subset_of_card_le hsub (by omega)
              have hw_in : w ∈ ({prev, nxt} : Finset (Fin n)) :=
                heq_set ▸ (SimpleGraph.mem_neighborFinset G cur w).mpr hadj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              exact hw_in.resolve_left hwp
            · have hsub : ({nxt} : Finset (Fin n)) ⊆ G.neighborFinset cur := by
                intro z hz
                rw [Finset.mem_singleton.mp hz]
                exact (SimpleGraph.mem_neighborFinset G cur nxt).mpr hnxt.1
              have hcard_le : (G.neighborFinset cur).card ≤ 1 := by
                rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg1
              have heq_set := Finset.eq_of_subset_of_card_le hsub (by simp; omega)
              have hw_in : w ∈ ({nxt} : Finset (Fin n)) :=
                heq_set ▸ (SimpleGraph.mem_neighborFinset G cur w).mpr hadj
              exact Finset.mem_singleton.mp hw_in
        | succ i =>
          simp only [List.getElem_cons_succ] at hadj
          have hrec := ih cur nxt (Or.inl hnxt.1.symm) (by simpa [List.length_cons] using hle)
            i (by simpa [List.length_cons] using hi) w hadj
          rcases hrec with ⟨hi0, rfl⟩ | ⟨hpos, hw⟩ | ⟨hi', hw⟩
          · subst hi0; right; left; exact ⟨Nat.succ_pos 0, rfl⟩
          · right; left
            refine ⟨Nat.succ_pos i, ?_⟩
            have hi_sub : i - 1 < (buildPathAux nextVert k cur nxt).length := by
              simp only [List.length_cons] at hi; omega
            have hidx : (cur :: buildPathAux nextVert k cur nxt)[i + 1 - 1]'(by
                simp only [List.length_cons] at hi ⊢; omega) =
                (buildPathAux nextVert k cur nxt)[i - 1]'hi_sub := by
              cases i with
              | zero => omega
              | succ _ => rfl
            rw [hidx]; exact hw
          · right; right
            refine ⟨by simp [List.length_cons]; omega, ?_⟩
            simpa only [List.getElem_cons_succ] using hw
  have hL_adj_mem : ∀ (i : ℕ) (hi : i < L.length) (w : Fin n), G.Adj (L[i]'hi) w →
      (∃ _ : 0 < i, w = L[i - 1]'(by omega)) ∨
      (∃ hi' : i + 1 < L.length, w = L[i + 1]'hi') := by
    intro i hi w hadj
    have hstop := hbp_stop C.card a a (Or.inr ⟨rfl, ha_deg⟩) hL_len_le i hi w hadj
    rcases hstop with ⟨hi0, hwa⟩ | hleft | hright
    · subst hi0
      have hhd := hbp_head C.card a a
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hhd
      have hL0 : L[0]'hi = a := by simp [L, htl]
      rw [hL0, hwa] at hadj
      exact absurd rfl (G.ne_of_adj hadj)
    · exact Or.inl hleft
    · exact Or.inr hright
  have hL_closed : ∀ u ∈ L, ∀ w, G.Adj u w → w ∈ L := by
    intro u hu w hadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    rcases hL_adj_mem i hi w hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact List.getElem_mem _
    · exact List.getElem_mem _
  have hwalk_in_L : ∀ {u v : Fin n} (_ : G.Walk u v), u ∈ L → v ∈ L := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro hu; exact ih (hL_closed _ hu _ hadj)
  have hC_sub_L : ∀ x ∈ C, x ∈ L := by
    intro x hx
    have ha_in_L : a ∈ L := List.mem_of_head? (hbp_head C.card a a)
    have hreach : G.Reachable a x := by
      obtain ⟨r, rfl⟩ := mem_components_iff.mp hC
      exact (mem_compFinset.mp haC).symm.trans (mem_compFinset.mp hx)
    obtain ⟨p⟩ := hreach
    exact hwalk_in_L p ha_in_L
  refine ⟨L, hL_nodup, fun x ↦ ⟨hL_sub_C x, hC_sub_L x⟩, hbp_adj C.card a a, ?_⟩
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hC_sub_L u hu)
  rcases hL_adj_mem i hi v huv with ⟨hpos, rfl⟩ | ⟨hi', rfl⟩
  · refine ⟨i - 1, by omega, Or.inr ⟨rfl, ?_⟩⟩
    congr 1; omega
  · exact ⟨i, hi', Or.inl ⟨rfl, rfl⟩⟩

/-- Every line graph admits a permutation in which every edge has stretch `1`. -/
theorem exists_unit_stretch_perm_of_isLineGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsLineGraph G) :
    ∃ π : Equiv.Perm (Fin n), ∀ u v : Fin n, G.Adj u v → edgeStretch π u v = 1 := by
  classical
  let pathOf : Finset (Fin n) → List (Fin n) := fun C ↦
    if hC : C ∈ components G then (exists_path_order_of_component hG hC).choose else []
  have hpathOf_spec : ∀ C (hC : C ∈ components G), IsPathOrder G C (pathOf C) := by
    intro C hC
    simp only [pathOf, hC, ↓reduceDIte]
    exact (exists_path_order_of_component hG hC).choose_spec
  let l : List (Fin n) := (components G).toList.flatMap pathOf
  have hl : IsArrangement l := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun C hC ↦ (hpathOf_spec C (Finset.mem_toList.mp hC)).1, ?_⟩
      refine (Finset.nodup_toList (components G)).imp_of_mem ?_
      intro C₁ C₂ h₁ h₂ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      have h1' := (hpathOf_spec C₁ (Finset.mem_toList.mp h₁)).2.1 a |>.mp ha
      have h2' := (hpathOf_spec C₂ (Finset.mem_toList.mp h₂)).2.1 a |>.mp hb
      exact Finset.disjoint_left.mp
        (disjoint_of_mem_components (Finset.mem_toList.mp h₁) (Finset.mem_toList.mp h₂) hne)
        h1' h2'
    · rw [List.mem_flatMap]
      refine ⟨compFinset G x, Finset.mem_toList.mpr (compFinset_mem_components G x), ?_⟩
      exact (hpathOf_spec _ (compFinset_mem_components G x)).2.1 x |>.mpr (self_mem_compFinset G x)
  refine ⟨listToPerm l hl, fun u v huv ↦ ?_⟩
  set C := compFinset G u
  have hC : C ∈ components G := compFinset_mem_components G u
  have huC : u ∈ C := self_mem_compFinset G u
  have hvC : v ∈ C := mem_compFinset.mpr huv.reachable
  obtain ⟨hnd, hmem, _, honly⟩ := hpathOf_spec C hC
  obtain ⟨i, hi, hpair⟩ := honly u huC v hvC huv
  have hC_mem : C ∈ (components G).toList := Finset.mem_toList.mpr hC
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hC_mem
  have hflat : l = pre.flatMap pathOf ++ pathOf C ++ suf.flatMap pathOf := by
    simp only [l, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hdisj_pre : ∀ w ∈ C, w ∉ pre.flatMap pathOf := by
    intro w hw hwp
    rw [List.mem_flatMap] at hwp
    obtain ⟨C', hC'p, hwC'⟩ := hwp
    have hC'_mem : C' ∈ (components G).toList := by rw [hsplit]; simp [hC'p]
    have hne : C' ≠ C := by
      have hnd_comp := Finset.nodup_toList (components G)
      rw [hsplit, List.nodup_append] at hnd_comp
      intro heq
      exact hnd_comp.2.2 C' hC'p C (List.mem_cons_self ..) heq
    have hwC'' : w ∈ C' := (hpathOf_spec C' (Finset.mem_toList.mp hC'_mem)).2.1 w |>.mp hwC'
    exact Finset.disjoint_left.mp
      (disjoint_of_mem_components (Finset.mem_toList.mp hC'_mem) hC hne) hwC'' hw
  have hidx_eq : ∀ (k : ℕ) (hk : k < (pathOf C).length),
      l.idxOf ((pathOf C)[k]'hk) = (pre.flatMap pathOf).length + k := by
    intro k hk
    have hwC : (pathOf C)[k]'hk ∈ C := (hmem _).mp (List.getElem_mem hk)
    rw [hflat, List.append_assoc, List.idxOf_append_of_notMem (hdisj_pre _ hwC),
      List.idxOf_append_of_mem (List.getElem_mem hk), List.Nodup.idxOf_getElem hnd k hk]
  have hiu := hidx_eq i (by omega)
  have hiv := hidx_eq (i + 1) hi
  rw [edgeStretch_eq_one_iff]
  simp only [listToPerm_apply_val]
  rcases hpair with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
  · rw [← hu_eq, ← hv_eq, hiu, hiv]; omega
  · rw [← hv_eq, ← hu_eq, hiu, hiv]; omega

/-- **MinLA characterization for line graphs**: a permutation `π` is a MinLA of a line graph `G`
if and only if every edge of `G` has stretch `1` in `π`. -/
theorem isMinLA_lineGraph_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (π : Equiv.Perm (Fin n)) :
    IsMinLA G π ↔ ∀ u v : Fin n, G.Adj u v → edgeStretch π u v = 1 := by
  classical
  have hge_edge : ∀ σ : Equiv.Perm (Fin n), ∀ e ∈ G.edgeFinset,
      1 ≤ Sym2.lift ⟨edgeStretch σ, edgeStretch_comm σ⟩ e := by
    intro σ e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact edgeStretch_pos_of_ne σ he.ne
  have hcost_ge : ∀ σ : Equiv.Perm (Fin n), G.edgeFinset.card ≤ laCost G σ := by
    intro σ
    rw [laCost_eq G σ]
    calc G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, 1 := by simp
      _ ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeStretch σ, edgeStretch_comm σ⟩ e :=
        Finset.sum_le_sum (hge_edge σ)
  have hcost_eq_iff : ∀ σ : Equiv.Perm (Fin n),
      laCost G σ = G.edgeFinset.card ↔ ∀ u v : Fin n, G.Adj u v → edgeStretch σ u v = 1 := by
    intro σ
    constructor
    · intro heq u v huv
      have he_mem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hge1 := hge_edge σ s(u, v) he_mem
      by_contra hne
      have hlt : 1 < Sym2.lift ⟨edgeStretch σ, edgeStretch_comm σ⟩ s(u, v) :=
        lt_of_le_of_ne hge1 (Ne.symm hne)
      have hsum_lt : ∑ _e ∈ G.edgeFinset, 1 < laCost G σ := by
        rw [laCost_eq G σ]
        exact Finset.sum_lt_sum (hge_edge σ) ⟨s(u, v), he_mem, hlt⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_lt
      omega
    · intro hall
      rw [laCost_eq G σ]
      calc ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeStretch σ, edgeStretch_comm σ⟩ e
          = ∑ _e ∈ G.edgeFinset, 1 := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            induction e using Sym2.ind with
            | _ u v => exact hall u v (SimpleGraph.mem_edgeFinset.mp he)
        _ = G.edgeFinset.card := by simp
  obtain ⟨π₀, hπ₀⟩ := exists_unit_stretch_perm_of_isLineGraph hG
  have hπ₀_cost : laCost G π₀ = G.edgeFinset.card := (hcost_eq_iff π₀).mpr hπ₀
  rw [isMinLA_iff]
  constructor
  · intro hmin
    have hle1 := hmin π₀
    have hle2 := hcost_ge π
    exact (hcost_eq_iff π).mp (le_antisymm (hle1.trans_eq hπ₀_cost) hle2)
  · intro hall σ
    rw [(hcost_eq_iff π).mpr hall]
    exact hcost_ge σ

/-- Monotonicity of MinLA for line graphs: any MinLA of a supergraph `G'` is also a MinLA of `G`. -/
theorem isMinLA_lineGraph_of_le {n : ℕ} {G G' : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (hG' : IsLineGraph G') (hle : G ≤ G') {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G' π) :
    IsMinLA G π := by
  rw [isMinLA_lineGraph_iff hG]
  rw [isMinLA_lineGraph_iff hG'] at hπ
  exact fun u v huv ↦ hπ u v (hle huv)

/-- In a MinLA `π` of a line graph `G`, every path ordering `L` of a component `C` sits at
consecutive positions in either strictly increasing (`+1`) or strictly decreasing (`-1`) order. -/
theorem isMinLA_lineGraph_path_positions {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G π) {C : Finset (Fin n)} {L : List (Fin n)}
    (hL : IsPathOrder G C L) :
    (∀ (i : ℕ) (hi : i < L.length), (π (L[i]'hi)).val = (π (L[0]'(by omega))).val + i) ∨
    (∀ (i : ℕ) (hi : i < L.length), (π (L[i]'hi)).val + i = (π (L[0]'(by omega))).val) := by
  rw [isMinLA_lineGraph_iff hG] at hπ
  obtain ⟨hnd, _, hadj, _⟩ := hL
  by_cases hlen : L.length ≤ 1
  · left
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  · have h1_lt : 1 < L.length := by omega
    have hstep0 : edgeStretch π (L[0]'(by omega)) (L[1]'h1_lt) = 1 := hπ _ _ (hadj 0 h1_lt)
    rw [edgeStretch_eq_one_iff] at hstep0
    rcases hstep0 with hinc | hdec
    · left
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => exact hinc.symm
        | j + 2 =>
          have hj1 : j + 1 < L.length := by omega
          have hj0 : j < L.length := by omega
          have hprev := ih (j + 1) (by omega) hj1
          have hpp := ih j (by omega) hj0
          have hadj_i : edgeStretch π (L[j + 1]'hj1) (L[j + 2]'hi) = 1 :=
            hπ _ _ (hadj (j + 1) hi)
          rw [edgeStretch_eq_one_iff] at hadj_i
          have hne_prev : (π (L[j + 2]'hi)).val ≠ (π (L[j]'hj0)).val := by
            intro heq
            have hEq : L[j + 2]'hi = L[j]'hj0 := π.injective (Fin.ext heq)
            have hinj : (⟨j + 2, hi⟩ : Fin L.length) = ⟨j, hj0⟩ :=
              List.nodup_iff_injective_getElem.mp hnd hEq
            have := congr_arg Fin.val hinj
            dsimp only at this
            omega
          omega
    · right
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => exact hdec
        | j + 2 =>
          have hj1 : j + 1 < L.length := by omega
          have hj0 : j < L.length := by omega
          have hprev := ih (j + 1) (by omega) hj1
          have hpp := ih j (by omega) hj0
          have hadj_i : edgeStretch π (L[j + 1]'hj1) (L[j + 2]'hi) = 1 :=
            hπ _ _ (hadj (j + 1) hi)
          rw [edgeStretch_eq_one_iff] at hadj_i
          have hne_prev : (π (L[j + 2]'hi)).val ≠ (π (L[j]'hj0)).val := by
            intro heq
            have hEq : L[j + 2]'hi = L[j]'hj0 := π.injective (Fin.ext heq)
            have hinj : (⟨j + 2, hi⟩ : Fin L.length) = ⟨j, hj0⟩ :=
              List.nodup_iff_injective_getElem.mp hnd hEq
            have := congr_arg Fin.val hinj
            dsimp only at this
            omega
          omega

/-- Every connected component of a line graph occupies a contiguous block in any MinLA `π`. -/
theorem isMinLA_lineGraph_contiguous {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G π) {C : Finset (Fin n)} (hC : C ∈ components G) :
    IsContiguous π C := by
  obtain ⟨L, hL⟩ := exists_path_order_of_component hG hC
  have hpos := isMinLA_lineGraph_path_positions hG hπ hL
  rw [isContiguous_iff]
  intro x hx y hy z hxz hzy
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp (hL.2.1 x |>.mpr hx)
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp (hL.2.1 y |>.mpr hy)
  have hxz' : (π (L[ix]'hix)).val < (π z).val := hxz
  have hzy' : (π z).val < (π (L[iy]'hiy)).val := hzy
  rcases hpos with hinc | hdec
  · have hpx := hinc ix hix
    have hpy := hinc iy hiy
    set k : ℕ := (π z).val - (π (L[0]'(by omega))).val
    have hk_lt : k < L.length := by omega
    have hpk := hinc k hk_lt
    have hz_eq : z = L[k]'hk_lt := π.injective (Fin.ext (by omega))
    exact hz_eq ▸ (hL.2.1 _).mp (List.getElem_mem hk_lt)
  · have hpx := hdec ix hix
    have hpy := hdec iy hiy
    set k : ℕ := (π (L[0]'(by omega))).val - (π z).val
    have hk_lt : k < L.length := by omega
    have hpk := hdec k hk_lt
    have hz_eq : z = L[k]'hk_lt := π.injective (Fin.ext (by omega))
    exact hz_eq ▸ (hL.2.1 _).mp (List.getElem_mem hk_lt)

/-- An endpoint (`vertexDegree ≤ 1`) of a path component sits at either the first or last position
of any path ordering of its component. -/
theorem endpoint_is_first_or_last {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {L : List (Fin n)} (hL : IsPathOrder G C L) {x : Fin n} (hx : x ∈ C)
    (hdeg : vertexDegree G x ≤ 1) :
    ∃ (i : ℕ) (hi : i < L.length), L[i]'hi = x ∧ (i = 0 ∨ i + 1 = L.length) := by
  classical
  obtain ⟨hnd, hmem, hadj, _⟩ := hL
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem x |>.mpr hx)
  refine ⟨i, hi, rfl, ?_⟩
  by_contra hmid
  push Not at hmid
  obtain ⟨hi0, hilast⟩ := hmid
  have hprev_lt : i - 1 + 1 < L.length := by omega
  have hnext_lt : i + 1 < L.length := by omega
  have hadj_prev : G.Adj (L[i]'hi) (L[i - 1]'(by omega)) := by
    have h := hadj (i - 1) hprev_lt
    have heq : L[i - 1 + 1]'hprev_lt = L[i]'hi := by congr 1; omega
    rw [heq] at h
    exact h.symm
  have hadj_next : G.Adj (L[i]'hi) (L[i + 1]'hnext_lt) := hadj i hnext_lt
  have hne : L[i - 1]'(by omega) ≠ L[i + 1]'hnext_lt := by
    intro heq
    have hinj : (⟨i - 1, by omega⟩ : Fin L.length) = ⟨i + 1, hnext_lt⟩ :=
      List.nodup_iff_injective_getElem.mp hnd heq
    have := congr_arg Fin.val hinj
    dsimp only at this
    omega
  have hsub : ({L[i - 1]'(by omega), L[i + 1]'hnext_lt} : Finset (Fin n)) ⊆
      G.neighborFinset (L[i]'hi) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hadj_prev
    · exact hadj_next
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree,
    ← vertexDegree_eq_degree G (L[i]'hi)] at hcard
  omega

end Papers.arxiv_2405_15963

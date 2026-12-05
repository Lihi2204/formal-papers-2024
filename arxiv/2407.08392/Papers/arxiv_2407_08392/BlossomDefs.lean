module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
public import Papers.arxiv_2407_08392.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Blossom Trees, Primal-Dual Weak Duality, and Rerooting (`arXiv:2407.08392`)

Foundational data structures and duality theorems for our self-contained `O(N⁴)` formalization of
Edmonds' primal-dual minimum-weight perfect matching algorithm ([Edmonds 1965]), used in Step 2(d)
of Algorithm 1 (`arXiv:2407.08392`, Section 3.1).

## Main definitions

* `Papers.arxiv_2407_08392.Blossom`: nested odd-cycle blossom tree over `Fin N`.
* `Papers.arxiv_2407_08392.Blossom.verts`, `Blossom.vertSet`, `Blossom.base`,
  `Blossom.oddSets`, `Blossom.nodeCount`, `Blossom.internalMatching`, `Blossom.cycleEdgesAll`.
* `Papers.arxiv_2407_08392.Blossom.IsValid`: structural validity of a blossom tree.
* `Papers.arxiv_2407_08392.inCut`, `Papers.arxiv_2407_08392.cutCount`,
  `Papers.arxiv_2407_08392.dualLHS`, `Papers.arxiv_2407_08392.dualObj`,
  `Papers.arxiv_2407_08392.effY`: cut-form odd-set dual potentials and objective.
* `Papers.arxiv_2407_08392.IsPerfectMatching`: perfect matching on `Fin N`.
* `Papers.arxiv_2407_08392.Blossom.reroot`: `O(|B|²)` time-tracked blossom rerooting.

## Main results

* `dual_le_edgeListCost_of_isPerfectMatching`: weak LP duality for cut-form odd-set duals.
* `isMinWeightPerfectMatching_of_complementary_slackness`: complementary slackness certifies
  minimum-weight perfect matching optimality.
* `Blossom.IsValid.nodeCount_two_mul_add_one_le`: laminar blossom bound `2 * nodeCount + 1 ≤ |B|`.
* `Blossom.IsValid.cutCount_internalMatching`: exact cut cardinality of `internalMatching` on
  every sub-blossom odd set.
* `Blossom.reroot_spec`, `Blossom.reroot_time_le`: correctness and `O(|B|²)` complexity of
  `Blossom.reroot`.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Odd-index extraction helper -/

/-- Extract the elements at odd indices `1, 3, 5, ...` of a list. -/
@[expose] def oddIndexList {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: oddIndexList rest

@[simp] theorem oddIndexList_nil {α : Type*} : oddIndexList ([] : List α) = [] := rfl

@[simp] theorem oddIndexList_singleton {α : Type*} (x : α) : oddIndexList [x] = [] := rfl

@[simp] theorem oddIndexList_cons_cons {α : Type*} (x y : α) (rest : List α) :
    oddIndexList (x :: y :: rest) = y :: oddIndexList rest := rfl

theorem oddIndexList_cons_eq {α : Type*} (x y : α) (L : List α) :
    oddIndexList (x :: L) = oddIndexList (y :: L) := by
  cases L <;> rfl

theorem length_oddIndexList {α : Type*} (L : List α) :
    (oddIndexList L).length = L.length / 2 := by
  match L with
  | [] => simp
  | [_] => simp
  | _ :: _ :: rest =>
    simp only [oddIndexList_cons_cons, List.length_cons, length_oddIndexList rest]
    omega

theorem mem_oddIndexList_iff {α : Type*} {L : List α} {x : α} :
    x ∈ oddIndexList L ↔ ∃ i : ℕ, ∃ h : 2 * i + 1 < L.length, L[2 * i + 1]'h = x := by
  match L with
  | [] => simp
  | [_] =>
    simp only [oddIndexList_singleton, List.not_mem_nil, List.length_singleton, false_iff,
      not_exists]
    intro i hi; omega
  | a :: b :: rest =>
    simp only [oddIndexList_cons_cons, List.mem_cons, mem_oddIndexList_iff (L := rest)]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simp only [List.length_cons]; omega, rfl⟩
    · rintro ⟨i, hi, hget⟩
      cases i with
      | zero => left; exact hget.symm
      | succ j =>
        right
        refine ⟨j, by simp only [List.length_cons] at hi; omega, ?_⟩
        simpa [Nat.mul_succ] using hget

theorem oddIndexList_subset {α : Type*} {L : List α} {x : α} (hx : x ∈ oddIndexList L) :
    x ∈ L := by
  obtain ⟨i, hi, rfl⟩ := mem_oddIndexList_iff.mp hx
  exact List.getElem_mem hi

theorem getElem_oddIndexList {α : Type*} (L : List α) (i : ℕ)
    (hi : i < (oddIndexList L).length) :
    (oddIndexList L)[i]'hi = L[2 * i + 1]'(by rw [length_oddIndexList] at hi; omega) := by
  match L, i with
  | a :: b :: rest, 0 => rfl
  | a :: b :: rest, j + 1 =>
    simp only [oddIndexList_cons_cons, List.getElem_cons_succ]
    rw [getElem_oddIndexList rest j]
    rfl

/-! ### Cuts, odd-set dual potentials, and weak LP duality -/

/-- Whether an undirected edge `(u, v)` crosses the cut `δ(S)`. -/
@[expose] def inCut {N : ℕ} (S : Finset (Fin N)) (u v : Fin N) : Bool :=
  (decide (u ∈ S)) != (decide (v ∈ S))

theorem inCut_comm {N : ℕ} (S : Finset (Fin N)) (u v : Fin N) :
    inCut S u v = inCut S v u := by
  simp only [inCut]
  cases decide (u ∈ S) <;> cases decide (v ∈ S) <;> rfl

theorem inCut_eq_true_iff {N : ℕ} {S : Finset (Fin N)} {u v : Fin N} :
    inCut S u v = true ↔ (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := by
  simp only [inCut, bne_iff_ne, ne_eq, decide_eq_decide]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

theorem inCut_eq_false_of_mem {N : ℕ} {S : Finset (Fin N)} {u v : Fin N}
    (hu : u ∈ S) (hv : v ∈ S) : inCut S u v = false := by
  simp [inCut, hu, hv]

theorem inCut_eq_false_of_not_mem {N : ℕ} {S : Finset (Fin N)} {u v : Fin N}
    (hu : u ∉ S) (hv : v ∉ S) : inCut S u v = false := by
  simp [inCut, hu, hv]

theorem inCut_eq_true_of_mem_left {N : ℕ} {S : Finset (Fin N)} {u v : Fin N}
    (hu : u ∈ S) (hv : v ∉ S) : inCut S u v = true :=
  inCut_eq_true_iff.mpr (Or.inl ⟨hu, hv⟩)

theorem inCut_eq_true_of_mem_right {N : ℕ} {S : Finset (Fin N)} {u v : Fin N}
    (hu : u ∉ S) (hv : v ∈ S) : inCut S u v = true :=
  inCut_eq_true_iff.mpr (Or.inr ⟨hu, hv⟩)

/-- Number of edges of `M` crossing the cut `δ(S)`. -/
@[expose] def cutCount {N : ℕ} (M : List (Fin N × Fin N)) (S : Finset (Fin N)) : ℕ :=
  M.countP fun e => inCut S e.1 e.2

@[simp] theorem cutCount_nil {N : ℕ} (S : Finset (Fin N)) :
    cutCount ([] : List (Fin N × Fin N)) S = 0 := rfl

@[simp] theorem cutCount_cons {N : ℕ} (e : Fin N × Fin N) (M : List (Fin N × Fin N))
    (S : Finset (Fin N)) :
    cutCount (e :: M) S = (if inCut S e.1 e.2 then 1 else 0) + cutCount M S := by
  simp only [cutCount, List.countP_cons]
  split <;> omega

theorem cutCount_append {N : ℕ} (M₁ M₂ : List (Fin N × Fin N)) (S : Finset (Fin N)) :
    cutCount (M₁ ++ M₂) S = cutCount M₁ S + cutCount M₂ S :=
  List.countP_append

theorem cutCount_perm {N : ℕ} {M₁ M₂ : List (Fin N × Fin N)} (h : M₁.Perm M₂)
    (S : Finset (Fin N)) : cutCount M₁ S = cutCount M₂ S :=
  h.countP_eq _

theorem cutCount_eq_zero_of_forall {N : ℕ} {M : List (Fin N × Fin N)} {S : Finset (Fin N)}
    (h : ∀ e ∈ M, inCut S e.1 e.2 = false) : cutCount M S = 0 := by
  simp only [cutCount, List.countP_eq_zero]
  intro e he
  simp [h e he]

/-- Cut-form dual left-hand side for edge `(u, v)`:
`y(u) + y(v) + ∑_{(S, z) ∈ 𝒪 : (u, v) ∈ δ(S)} z`. -/
@[expose] def dualLHS {N : ℕ} (y : Fin N → ℝ) (𝒪 : List (Finset (Fin N) × ℝ))
    (u v : Fin N) : ℝ :=
  y u + y v + (𝒪.map fun p => if inCut p.1 u v then p.2 else 0).sum

/-- Cut-form dual objective: `∑_v y(v) + ∑_{(S, z) ∈ 𝒪} z`. -/
@[expose] def dualObj {N : ℕ} (y : Fin N → ℝ) (𝒪 : List (Finset (Fin N) × ℝ)) : ℝ :=
  (∑ v : Fin N, y v) + (𝒪.map Prod.snd).sum

/-- Effective vertex potential `y(u) + ∑_{(S, z) ∈ 𝒪 : u ∈ S} z`. -/
@[expose] def effY {N : ℕ} (y : Fin N → ℝ) (𝒪 : List (Finset (Fin N) × ℝ)) (u : Fin N) : ℝ :=
  y u + (𝒪.map fun p => if u ∈ p.1 then p.2 else 0).sum

theorem dualLHS_comm {N : ℕ} (y : Fin N → ℝ) (𝒪 : List (Finset (Fin N) × ℝ)) (u v : Fin N) :
    dualLHS y 𝒪 u v = dualLHS y 𝒪 v u := by
  simp only [dualLHS, add_comm (y u) (y v), inCut_comm]

theorem dualLHS_perm {N : ℕ} (y : Fin N → ℝ) {𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ)}
    (h : 𝒪₁.Perm 𝒪₂) (u v : Fin N) : dualLHS y 𝒪₁ u v = dualLHS y 𝒪₂ u v := by
  simp only [dualLHS]; congr 1; exact (h.map _).sum_eq

theorem effY_perm {N : ℕ} (y : Fin N → ℝ) {𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ)}
    (h : 𝒪₁.Perm 𝒪₂) (u : Fin N) : effY y 𝒪₁ u = effY y 𝒪₂ u := by
  simp only [effY]; congr 1; exact (h.map _).sum_eq

theorem dualObj_perm {N : ℕ} (y : Fin N → ℝ) {𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ)}
    (h : 𝒪₁.Perm 𝒪₂) : dualObj y 𝒪₁ = dualObj y 𝒪₂ := by
  simp only [dualObj]; congr 1; exact (h.map _).sum_eq

@[simp] theorem effY_nil {N : ℕ} (y : Fin N → ℝ) (u : Fin N) : effY y [] u = y u := by
  simp [effY]

@[simp] theorem dualLHS_nil {N : ℕ} (y : Fin N → ℝ) (u v : Fin N) :
    dualLHS y [] u v = y u + y v := by simp [dualLHS]

@[simp] theorem dualLHS_cons_zero {N : ℕ} (y : Fin N → ℝ) (S : Finset (Fin N))
    (𝒪 : List (Finset (Fin N) × ℝ)) (u v : Fin N) :
    dualLHS y ((S, 0) :: 𝒪) u v = dualLHS y 𝒪 u v := by simp [dualLHS]

theorem dualLHS_congr {N : ℕ} {y₁ y₂ : Fin N → ℝ} {𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ)}
    {u v : Fin N} (hyu : y₁ u = y₂ u) (hyv : y₁ v = y₂ v)
    (h𝒪 : (𝒪₁.map fun p => if inCut p.1 u v then p.2 else 0).sum =
      (𝒪₂.map fun p => if inCut p.1 u v then p.2 else 0).sum) :
    dualLHS y₁ 𝒪₁ u v = dualLHS y₂ 𝒪₂ u v := by simp only [dualLHS, hyu, hyv, h𝒪]

theorem effY_congr_add {N : ℕ} {y₁ y₂ : Fin N → ℝ} {𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ)}
    {u : Fin N} {a b : ℝ} (hy : y₁ u = y₂ u + a)
    (h𝒪 : (𝒪₁.map fun p => if u ∈ p.1 then p.2 else 0).sum =
      (𝒪₂.map fun p => if u ∈ p.1 then p.2 else 0).sum + b) :
    effY y₁ 𝒪₁ u = effY y₂ 𝒪₂ u + (a + b) := by unfold effY; linarith

theorem effY_append_eq_left {N : ℕ} (y : Fin N → ℝ) (𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ))
    {u : Fin N} (h : ∀ p ∈ 𝒪₂, u ∉ p.1) : effY y (𝒪₁ ++ 𝒪₂) u = effY y 𝒪₁ u := by
  have h0 : (𝒪₂.map fun p => if u ∈ p.1 then p.2 else 0).sum = 0 :=
    List.sum_eq_zero fun r hr => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; simp [h p hp]
  simp [effY, h0]

theorem effY_append_eq_right {N : ℕ} (y : Fin N → ℝ) (𝒪₁ 𝒪₂ : List (Finset (Fin N) × ℝ))
    {u : Fin N} (h : ∀ p ∈ 𝒪₁, u ∉ p.1) : effY y (𝒪₁ ++ 𝒪₂) u = effY y 𝒪₂ u := by
  have h0 : (𝒪₁.map fun p => if u ∈ p.1 then p.2 else 0).sum = 0 :=
    List.sum_eq_zero fun r hr => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; simp [h p hp]
  simp [effY, h0]

theorem dualLHS_eq_effY_add_effY {N : ℕ} (y : Fin N → ℝ) (𝒪 : List (Finset (Fin N) × ℝ))
    {u v : Fin N} (hdisj : ∀ p ∈ 𝒪, ¬ (u ∈ p.1 ∧ v ∈ p.1)) :
    dualLHS y 𝒪 u v = effY y 𝒪 u + effY y 𝒪 v := by
  simp only [dualLHS, effY]
  suffices h : (𝒪.map fun p => if inCut p.1 u v then p.2 else 0).sum =
      (𝒪.map fun p => if u ∈ p.1 then p.2 else 0).sum +
      (𝒪.map fun p => if v ∈ p.1 then p.2 else 0).sum by linarith
  induction 𝒪 with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ih' := ih fun q hq => hdisj q (List.mem_cons_of_mem _ hq)
    by_cases hu : u ∈ p.1 <;> by_cases hv : v ∈ p.1
    · exact absurd ⟨hu, hv⟩ (hdisj p (by simp))
    · simp only [inCut_eq_true_of_mem_left hu hv, hu, hv, ↓reduceIte, ih']; ring
    · simp only [inCut_eq_true_of_mem_right hu hv, hu, hv, ↓reduceIte, ih']; ring
    · simp only [inCut_eq_false_of_not_mem hu hv, Bool.false_eq_true, hu, hv, ↓reduceIte, ih']; ring

/-- A perfect matching on `Fin N` is an edge list whose endpoints form a permutation of
`List.finRange N`. -/
@[expose] def IsPerfectMatching {N : ℕ} (M : List (Fin N × Fin N)) : Prop :=
  (endpoints M).Perm (List.finRange N)

theorem isPerfectMatching_of_perm {N : ℕ} {M : List (Fin N × Fin N)}
    (h : (endpoints M).Perm (List.finRange N)) : IsPerfectMatching M := h

theorem IsPerfectMatching.nodup_endpoints {N : ℕ} {M : List (Fin N × Fin N)}
    (hM : IsPerfectMatching M) : (endpoints M).Nodup :=
  hM.nodup_iff.mpr (List.nodup_finRange N)

theorem IsPerfectMatching.ne_of_mem {N : ℕ} {M : List (Fin N × Fin N)}
    (hM : IsPerfectMatching M) {e : Fin N × Fin N} (he : e ∈ M) : e.1 ≠ e.2 := by
  have hnd := hM.nodup_endpoints
  clear hM
  induction M with
  | nil => simp at he
  | cons a rest ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · intro hEq; exact hnd.1 (Or.inl hEq)
    · exact ih he' hnd.2.2

theorem sum_endpoints_eq_sum_univ {N : ℕ} {M : List (Fin N × Fin N)}
    (hM : IsPerfectMatching M) (y : Fin N → ℝ) :
    (M.map fun e => y e.1 + y e.2).sum = ∑ v : Fin N, y v := by
  have h1 : ∀ L : List (Fin N × Fin N),
      (L.map fun e => y e.1 + y e.2).sum = ((endpoints L).map y).sum := by
    intro L
    induction L with
    | nil => simp [endpoints]
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, endpoints, ih]
      ring
  rw [h1 M, (hM.map y).sum_eq]
  rw [← List.sum_toFinset y (List.nodup_finRange N)]
  congr 1
  ext v
  simp

theorem odd_cutCount_of_isPerfectMatching {N : ℕ} {M : List (Fin N × Fin N)}
    (hM : IsPerfectMatching M) {S : Finset (Fin N)} (hodd : Odd S.card) :
    Odd (cutCount M S) := by
  have hcnt : ((endpoints M).countP fun v => decide (v ∈ S)) = S.card := by
    rw [hM.countP_eq, List.countP_eq_length_filter]
    have h2 : ((List.finRange N).filter fun v => decide (v ∈ S)).toFinset = S := by
      ext v
      simp
    conv_rhs => rw [← h2]
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  have hparity : ∀ L : List (Fin N × Fin N),
      (endpoints L).countP (fun v => decide (v ∈ S)) =
      2 * (L.countP fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)) + cutCount L S := by
    intro L
    induction L with
    | nil => simp [endpoints, cutCount]
    | cons e rest ih =>
      simp only [endpoints, List.countP_cons, cutCount_cons, ih]
      by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [inCut, h1, h2] <;> omega
  have hEq := hparity M
  rw [hcnt] at hEq
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k - (M.countP fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)), ?_⟩
  omega

theorem one_le_cutCount_of_isPerfectMatching {N : ℕ} {M : List (Fin N × Fin N)}
    (hM : IsPerfectMatching M) {S : Finset (Fin N)} (hodd : Odd S.card) :
    1 ≤ cutCount M S := by
  obtain ⟨k, hk⟩ := odd_cutCount_of_isPerfectMatching hM hodd
  omega

private theorem sum_cut_swap {N : ℕ} (M : List (Fin N × Fin N))
    (𝒪 : List (Finset (Fin N) × ℝ)) :
    (M.map fun e => (𝒪.map fun p => if inCut p.1 e.1 e.2 then p.2 else 0).sum).sum =
    (𝒪.map fun p => (cutCount M p.1 : ℝ) * p.2).sum := by
  induction M with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction 𝒪 with
    | nil => rfl
    | cons p restO ih =>
      rw [List.map_cons, List.sum_cons, cutCount_nil]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ih
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction 𝒪 with
    | nil => simp
    | cons p restO ihO =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihO, cutCount_cons e rest p.1]
      cases inCut p.1 e.1 e.2 <;> simp <;> ring

private theorem sum_dualLHS_split {N : ℕ} (y : Fin N → ℝ) (𝒪 : List (Finset (Fin N) × ℝ))
    (M : List (Fin N × Fin N)) :
    edgeListCost (dualLHS y 𝒪) M =
    (M.map fun e => y e.1 + y e.2).sum +
    (M.map fun e => (𝒪.map fun p => if inCut p.1 e.1 e.2 then p.2 else 0).sum).sum := by
  induction M with
  | nil => simp
  | cons e rest ih =>
    simp only [edgeListCost_cons, List.map_cons, List.sum_cons, ih]
    unfold dualLHS
    ring

/-- **Weak LP duality** for cut-form odd-set duals `(y, 𝒪)`. -/
theorem dual_le_edgeListCost_of_isPerfectMatching {N : ℕ} {w : Fin N → Fin N → ℝ}
    {y : Fin N → ℝ} {𝒪 : List (Finset (Fin N) × ℝ)}
    (hfeas : ∀ u v : Fin N, u ≠ v → dualLHS y 𝒪 u v ≤ w u v)
    (hodd : ∀ p ∈ 𝒪, 0 ≤ p.2 ∧ Odd p.1.card)
    {M : List (Fin N × Fin N)} (hM : IsPerfectMatching M) :
    dualObj y 𝒪 ≤ edgeListCost w M := by
  have h1 : edgeListCost (dualLHS y 𝒪) M ≤ edgeListCost w M :=
    edgeListCost_mono fun e he => hfeas e.1 e.2 (hM.ne_of_mem he)
  have h3 : (𝒪.map Prod.snd).sum ≤ (𝒪.map fun p => (cutCount M p.1 : ℝ) * p.2).sum := by
    apply List.sum_le_sum; intro p hp
    have ⟨hz, hpo⟩ := hodd p hp
    have hge : (1 : ℝ) ≤ (cutCount M p.1 : ℝ) := by
      exact_mod_cast one_le_cutCount_of_isPerfectMatching hM hpo
    nlinarith
  rw [sum_dualLHS_split, sum_endpoints_eq_sum_univ hM y, sum_cut_swap] at h1
  unfold dualObj; linarith

/-- **Complementary slackness**: a perfect matching `M*` of tight edges with `cutCount M* S = 1`
for every `(S, z) ∈ 𝒪` is a minimum-weight perfect matching. -/
theorem isMinWeightPerfectMatching_of_complementary_slackness {N : ℕ} {w : Fin N → Fin N → ℝ}
    {y : Fin N → ℝ} {𝒪 : List (Finset (Fin N) × ℝ)}
    (hfeas : ∀ u v : Fin N, u ≠ v → dualLHS y 𝒪 u v ≤ w u v)
    (hodd : ∀ p ∈ 𝒪, 0 ≤ p.2 ∧ Odd p.1.card)
    {Mstar : List (Fin N × Fin N)} (hMstar : IsPerfectMatching Mstar)
    (htight : ∀ e ∈ Mstar, dualLHS y 𝒪 e.1 e.2 = w e.1 e.2)
    (hcut : ∀ p ∈ 𝒪, cutCount Mstar p.1 = 1) :
    ∀ M : List (Fin N × Fin N), IsPerfectMatching M →
      edgeListCost w Mstar ≤ edgeListCost w M := by
  intro M hM
  have heq : edgeListCost w Mstar = dualObj y 𝒪 := by
    have h1 : edgeListCost w Mstar = edgeListCost (dualLHS y 𝒪) Mstar :=
      edgeListCost_congr fun e he => (htight e he).symm
    have h3 : (𝒪.map fun p => (cutCount Mstar p.1 : ℝ) * p.2).sum = (𝒪.map Prod.snd).sum := by
      congr 1; exact List.map_congr_left fun p hp => by rw [hcut p hp]; simp
    rw [h1, sum_dualLHS_split, sum_endpoints_eq_sum_univ hMstar y, sum_cut_swap, h3]; rfl
  rw [heq]; exact dual_le_edgeListCost_of_isPerfectMatching hfeas hodd hM

/-! ### Blossom trees and structural invariants -/

/-- Nested odd-cycle blossom tree over `Fin N`. -/
inductive Blossom (N : ℕ) where
  | leaf (v : Fin N)
  | node (dual : ℝ) (subs : List (Blossom N)) (links : List (Fin N × Fin N))

namespace Blossom

/-- All vertices contained in a blossom tree, in left-to-right order. -/
@[expose] def verts {N : ℕ} : Blossom N → List (Fin N)
  | leaf v => [v]
  | node _ subs _ => subs.flatMap verts

/-- Vertex set of a blossom tree. -/
@[expose] def vertSet {N : ℕ} (B : Blossom N) : Finset (Fin N) :=
  B.verts.toFinset

/-- Base vertex of a blossom tree (the base of its first sub-blossom `subs[0]`). -/
@[expose] def base {N : ℕ} [NeZero N] : Blossom N → Fin N
  | leaf v => v
  | node _ (s :: _) _ => s.base
  | node _ [] _ => 0

/-- All nontrivial odd-set dual pairs `(V(B'), z_{B'})` inside a blossom tree. -/
@[expose] def oddSets {N : ℕ} : Blossom N → List (Finset (Fin N) × ℝ)
  | leaf _ => []
  | node z subs links =>
      (vertSet (node z subs links), z) :: subs.flatMap oddSets

/-- Number of internal (`node`) blossoms in a blossom tree. -/
@[expose] def nodeCount {N : ℕ} : Blossom N → ℕ
  | leaf _ => 0
  | node _ subs _ => 1 + (subs.map nodeCount).sum

/-- Internal matching edges inside a blossom tree (pairing `subs[2i+1]` with `subs[2i+2]`
recursively, leaving `base B` exposed). -/
@[expose] def internalMatching {N : ℕ} : Blossom N → List (Fin N × Fin N)
  | leaf _ => []
  | node _ subs links => oddIndexList links ++ subs.flatMap internalMatching

/-- All blossom cycle edges appearing anywhere inside a blossom tree. -/
@[expose] def cycleEdgesAll {N : ℕ} : Blossom N → List (Fin N × Fin N)
  | leaf _ => []
  | node _ subs links => links ++ subs.flatMap cycleEdgesAll

/-- Structural validity of a blossom tree:
nonnegative duals, odd cycle length `≥ 3`, pairwise disjoint sub-blossoms, cyclic link incidence,
and odd-index base alignment. -/
inductive IsValid {N : ℕ} [NeZero N] : Blossom N → Prop where
  | leaf (v : Fin N) : IsValid (leaf v)
  | node {z : ℝ} {subs : List (Blossom N)} {links : List (Fin N × Fin N)}
      (hz : 0 ≤ z)
      (h3 : 3 ≤ subs.length)
      (hodd : Odd subs.length)
      (hlen : links.length = subs.length)
      (hsub : ∀ s ∈ subs, IsValid s)
      (hnd : (subs.flatMap verts).Nodup)
      (hinc : ∀ i (hi : i < subs.length) (hli : i < links.length),
        (links[i]'hli).1 ∈ (subs[i]'hi).verts ∧
        (links[i]'hli).2 ∈ (subs[(i + 1) % subs.length]'(Nat.mod_lt _ (by omega))).verts)
      (halign : ∀ i (hi1 : 2 * i + 1 < subs.length) (hi2 : 2 * i + 2 < subs.length)
        (hli : 2 * i + 1 < links.length),
        (links[2 * i + 1]'hli).1 = (subs[2 * i + 1]'hi1).base ∧
        (links[2 * i + 1]'hli).2 = (subs[2 * i + 2]'hi2).base) :
      IsValid (node z subs links)

@[simp] theorem verts_leaf {N : ℕ} (v : Fin N) : (leaf v).verts = [v] := by
  rw [verts]

@[simp] theorem verts_node {N : ℕ} (z : ℝ) (subs : List (Blossom N))
    (links : List (Fin N × Fin N)) :
    (Blossom.node z subs links).verts = subs.flatMap verts := by
  rw [verts]

@[simp] theorem base_leaf {N : ℕ} [NeZero N] (v : Fin N) : (leaf v).base = v := rfl

@[simp] theorem oddSets_leaf {N : ℕ} (v : Fin N) : (leaf v).oddSets = [] := by
  rw [oddSets]

@[simp] theorem oddSets_node {N : ℕ} (z : ℝ) (subs : List (Blossom N))
    (links : List (Fin N × Fin N)) :
    (Blossom.node z subs links).oddSets =
      (vertSet (Blossom.node z subs links), z) :: subs.flatMap oddSets := by
  rw [oddSets]

@[simp] theorem nodeCount_leaf {N : ℕ} (v : Fin N) : (leaf v).nodeCount = 0 := by
  rw [nodeCount]

@[simp] theorem nodeCount_node {N : ℕ} (z : ℝ) (subs : List (Blossom N))
    (links : List (Fin N × Fin N)) :
    (Blossom.node z subs links).nodeCount = 1 + (subs.map nodeCount).sum := by
  rw [nodeCount]

@[simp] theorem internalMatching_leaf {N : ℕ} (v : Fin N) :
    (leaf v).internalMatching = [] := by
  rw [internalMatching]

@[simp] theorem internalMatching_node {N : ℕ} (z : ℝ) (subs : List (Blossom N))
    (links : List (Fin N × Fin N)) :
    (Blossom.node z subs links).internalMatching =
      oddIndexList links ++ subs.flatMap internalMatching := by
  rw [internalMatching]

@[simp] theorem cycleEdgesAll_leaf {N : ℕ} (v : Fin N) : (leaf v).cycleEdgesAll = [] := by
  rw [cycleEdgesAll]

@[simp] theorem cycleEdgesAll_node {N : ℕ} (z : ℝ) (subs : List (Blossom N))
    (links : List (Fin N × Fin N)) :
    (Blossom.node z subs links).cycleEdgesAll = links ++ subs.flatMap cycleEdgesAll := by
  rw [cycleEdgesAll]

theorem mem_vertSet_iff {N : ℕ} {B : Blossom N} {v : Fin N} :
    v ∈ B.vertSet ↔ v ∈ B.verts := List.mem_toFinset

theorem IsValid.nodup_verts {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid) :
    B.verts.Nodup := by
  cases hB with
  | leaf v => simp
  | node _ _ _ _ _ hnd _ _ => rw [verts_node]; exact hnd

theorem IsValid.base_mem_verts {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid) :
    B.base ∈ B.verts := by
  induction hB with
  | leaf v => simp
  | @node z subs links _ h3 _ _ _ _ _ _ ih =>
    cases subs with
    | nil => simp at h3
    | cons s rest =>
      simp only [base, verts_node, List.flatMap_cons, List.mem_append]
      exact Or.inl (ih s (by simp))

theorem IsValid.pos_length_verts {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid) :
    1 ≤ B.verts.length :=
  List.length_pos_of_mem hB.base_mem_verts

private theorem odd_sum_of_odd_len_odd_elems {L : List ℕ} (hlen : Odd L.length)
    (helem : ∀ x ∈ L, Odd x) : Odd L.sum := by
  match L with
  | [] => simp at hlen
  | [x] =>
    simpa using helem x (by simp)
  | x :: y :: rest =>
    have hrest : Odd rest.length := by
      obtain ⟨k, hk⟩ := hlen
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    have ih := odd_sum_of_odd_len_odd_elems hrest (fun z hz => helem z (by simp [hz]))
    obtain ⟨a, ha⟩ := helem x (by simp)
    obtain ⟨b, hb⟩ := helem y (by simp)
    obtain ⟨c, hc⟩ := ih
    refine ⟨a + b + c + 1, ?_⟩
    simp only [List.sum_cons]
    omega

theorem IsValid.odd_length_verts {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid) :
    Odd B.verts.length := by
  induction hB with
  | leaf v => exact ⟨0, by simp⟩
  | @node z subs links _ _ hodd _ _ _ _ _ ih =>
    rw [verts_node, List.length_flatMap]
    apply odd_sum_of_odd_len_odd_elems
    · simpa using hodd
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact ih s hs

theorem IsValid.nodeCount_two_mul_add_one_le {N : ℕ} [NeZero N] {B : Blossom N}
    (hB : B.IsValid) : 2 * B.nodeCount + 1 ≤ B.verts.length := by
  induction hB with
  | leaf v => simp
  | @node z subs links _ h3 _ _ _ _ _ _ ih =>
    simp only [nodeCount, verts_node, List.length_flatMap]
    have hsum : ∀ L : List (Blossom N), (∀ s ∈ L, 2 * s.nodeCount + 1 ≤ s.verts.length) →
        2 * (L.map nodeCount).sum + L.length ≤ (L.map (fun s => s.verts.length)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons s rest ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hL s (by simp)
        have h2 := ihr (fun t ht => hL t (List.mem_cons_of_mem _ ht))
        omega
    have hbound := hsum subs ih
    omega

theorem IsValid.oddSets_props {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid) :
    ∀ p ∈ B.oddSets, 0 ≤ p.2 ∧ Odd p.1.card ∧ 3 ≤ p.1.card ∧ p.1 ⊆ B.vertSet := by
  induction hB with
  | leaf v => simp
  | @node z subs links hz h3 hodd hlen hsub hnd hinc halign ih =>
    intro p hp
    simp only [oddSets_node, List.mem_cons, List.mem_flatMap] at hp
    have hvalid : (Blossom.node z subs links).IsValid :=
      IsValid.node hz h3 hodd hlen hsub hnd hinc halign
    rcases hp with rfl | ⟨s, hs, hps⟩
    · refine ⟨hz, ?_, ?_, Finset.Subset.refl _⟩
      · simp only [vertSet, verts_node, List.toFinset_card_of_nodup hnd]
        simpa [verts_node] using hvalid.odd_length_verts
      · simp only [vertSet, verts_node, List.toFinset_card_of_nodup hnd, List.length_flatMap]
        have hlen_le : ∀ L : List (Blossom N), (∀ s ∈ L, s.IsValid) →
            L.length ≤ (L.map fun s => s.verts.length).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons t rest ihr =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have ht := (hL t (by simp)).pos_length_verts
            have hr := ihr (fun u hu => hL u (List.mem_cons_of_mem _ hu))
            omega
        have := hlen_le subs hsub
        omega
    · obtain ⟨hz', hodd', h3', hsub'⟩ := ih s hs p hps
      refine ⟨hz', hodd', h3', hsub'.trans ?_⟩
      intro v hv
      rw [mem_vertSet_iff] at hv ⊢
      rw [verts_node]
      exact List.mem_flatMap.mpr ⟨s, hs, hv⟩

theorem IsValid.internalMatching_subset_cycleEdgesAll {N : ℕ} [NeZero N] {B : Blossom N}
    (hB : B.IsValid) {e : Fin N × Fin N} (he : e ∈ B.internalMatching) :
    e ∈ B.cycleEdgesAll := by
  induction hB with
  | leaf v => simp at he
  | @node z subs links _ _ _ _ _ _ _ _ ih =>
    simp only [internalMatching, List.mem_append, List.mem_flatMap] at he
    simp only [cycleEdgesAll, List.mem_append, List.mem_flatMap]
    rcases he with hl | ⟨s, hs, hes⟩
    · exact Or.inl (oddIndexList_subset hl)
    · exact Or.inr ⟨s, hs, ih s hs hes⟩

private theorem nodup_flatMap_disjoint_getElem {α β : Type*} {f : α → List β} {L : List α}
    (hnd : (L.flatMap f).Nodup) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    {x : β} (hxi : x ∈ f (L[i]'hi)) (hxj : x ∈ f (L[j]'hj)) : False := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j' =>
        simp only [List.getElem_cons_zero] at hxi
        simp only [List.getElem_cons_succ] at hxj
        exact hnd.2.2 x hxi x (List.mem_flatMap.mpr ⟨rest[j']'(by simp at hj; omega),
          List.getElem_mem _, hxj⟩) rfl
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ] at hxi
        simp only [List.getElem_cons_zero] at hxj
        exact hnd.2.2 x hxj x (List.mem_flatMap.mpr ⟨rest[i']'(by simp at hi; omega),
          List.getElem_mem _, hxi⟩) rfl
      | succ j' =>
        exact ih hnd.2.1 (by simp at hi; omega) (by simp at hj; omega) (by omega) hxi hxj

theorem IsValid.ne_of_mem_cycleEdgesAll {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid)
    {e : Fin N × Fin N} (he : e ∈ B.cycleEdgesAll) : e.1 ≠ e.2 := by
  induction hB with
  | leaf v => simp at he
  | @node z subs links _ h3 _ hlen _ hnd hinc _ ih =>
    simp only [cycleEdgesAll, List.mem_append, List.mem_flatMap] at he
    rcases he with hl | ⟨s, hs, hes⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      have hi' : i < subs.length := by omega
      obtain ⟨h1, h2⟩ := hinc i hi' hi
      intro hEq
      have hne : i ≠ (i + 1) % subs.length := by
        by_cases hlast : i + 1 = subs.length
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact nodup_flatMap_disjoint_getElem hnd hi' (Nat.mod_lt _ (by omega)) hne h1 (hEq ▸ h2)
    · exact ih s hs hes

theorem IsValid.mem_verts_of_mem_cycleEdgesAll {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid)
    {e : Fin N × Fin N} (he : e ∈ B.cycleEdgesAll) : e.1 ∈ B.verts ∧ e.2 ∈ B.verts := by
  induction hB with
  | leaf v => simp at he
  | @node z subs links _ h3 _ hlen _ _ hinc _ ih =>
    simp only [cycleEdgesAll_node, List.mem_append, List.mem_flatMap] at he
    rw [verts_node]
    rcases he with hl | ⟨s, hs, hes⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      have hi' : i < subs.length := by omega
      obtain ⟨h1, h2⟩ := hinc i hi' hi
      exact ⟨List.mem_flatMap.mpr ⟨subs[i]'hi', List.getElem_mem _, h1⟩,
        List.mem_flatMap.mpr ⟨subs[(i + 1) % subs.length]'(Nat.mod_lt _ (by omega)),
          List.getElem_mem _, h2⟩⟩
    · obtain ⟨h1, h2⟩ := ih s hs hes
      exact ⟨List.mem_flatMap.mpr ⟨s, hs, h1⟩, List.mem_flatMap.mpr ⟨s, hs, h2⟩⟩

private theorem endpoints_flatMap {α : Type*} {β : Type*} (f : α → List (β × β)) (L : List α) :
    endpoints (L.flatMap f) = L.flatMap (fun a => endpoints (f a)) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, endpoints_append, ih]

private theorem perm_base_cons_endpoints_pair {N : ℕ} [NeZero N]
    (subs : List (Blossom N)) (links : List (Fin N × Fin N))
    (hodd : Odd subs.length) (hlen : links.length = subs.length)
    (hsub : ∀ s ∈ subs, (s.base :: endpoints s.internalMatching).Perm s.verts)
    (halign : ∀ i (hi1 : 2 * i + 1 < subs.length) (hi2 : 2 * i + 2 < subs.length)
      (hli : 2 * i + 1 < links.length),
      (links[2 * i + 1]'hli).1 = (subs[2 * i + 1]'hi1).base ∧
      (links[2 * i + 1]'hli).2 = (subs[2 * i + 2]'hi2).base) :
    ((subs.head (by obtain ⟨m, hm⟩ := hodd; intro h; simp [h] at hm)).base ::
      endpoints (oddIndexList links) ++ subs.flatMap (fun s => endpoints s.internalMatching)).Perm
      (subs.flatMap verts) := by
  match subs, links with
  | [], _ => obtain ⟨m, hm⟩ := hodd; simp at hm
  | [s], [l] =>
    simpa [endpoints] using hsub s (by simp)
  | [s], [] => simp at hlen
  | [s], _ :: _ :: _ => simp at hlen
  | [_, _], _ => obtain ⟨m, hm⟩ := hodd; simp only [List.length_cons, List.length_nil] at hm; omega
  | s₀ :: s₁ :: s₂ :: restS, l₀ :: l₁ :: l₂ :: restL =>
    have hodd' : Odd (s₀ :: restS).length := by
      obtain ⟨m, hm⟩ := hodd
      simp only [List.length_cons] at hm ⊢
      exact ⟨m - 1, by omega⟩
    have hlen' : (l₂ :: restL).length = (s₀ :: restS).length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have h0 := halign 0 (by simp) (by simp) (by simp)
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] at h0
    have halign' : ∀ i (hi1 : 2 * i + 1 < (s₀ :: restS).length)
        (hi2 : 2 * i + 2 < (s₀ :: restS).length) (hli : 2 * i + 1 < (l₂ :: restL).length),
        ((l₂ :: restL)[2 * i + 1]'hli).1 = ((s₀ :: restS)[2 * i + 1]'hi1).base ∧
        ((l₂ :: restL)[2 * i + 1]'hli).2 = ((s₀ :: restS)[2 * i + 2]'hi2).base := by
      intro i hi1 hi2 hli
      have h' := halign (i + 1) (by simp only [List.length_cons] at hi1 ⊢; omega)
        (by simp only [List.length_cons] at hi2 ⊢; omega)
        (by simp only [List.length_cons] at hli ⊢; omega)
      simpa [Nat.mul_succ] using h'
    have ih := perm_base_cons_endpoints_pair (s₀ :: restS) (l₂ :: restL) hodd' hlen'
      (fun s hs => hsub s (by
        rcases List.mem_cons.mp hs with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
      halign'
    have hs1 := hsub s₁ (by simp)
    have hs2 := hsub s₂ (by simp)
    simp only [List.head_cons, oddIndexList_cons_cons, endpoints, List.flatMap_cons,
      List.cons_append] at ih ⊢
    rw [h0.1, h0.2]
    have hstep1 :
        (s₀.base :: s₁.base :: s₂.base :: (endpoints (oddIndexList (l₂ :: restL)) ++
          (endpoints s₀.internalMatching ++
           (endpoints s₁.internalMatching ++
            (endpoints s₂.internalMatching ++
             restS.flatMap (fun s => endpoints s.internalMatching)))))).Perm
        ((s₀.base :: (endpoints (oddIndexList (l₂ :: restL)) ++
          (endpoints s₀.internalMatching ++
            restS.flatMap (fun s => endpoints s.internalMatching)))) ++
          ((s₁.base :: endpoints s₁.internalMatching) ++
           (s₂.base :: endpoints s₂.internalMatching))) := by
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_cons, List.count_append]
      omega
    have hstep2 := ih.append (hs1.append hs2)
    have hstep3 :
        ((s₀.verts ++ restS.flatMap verts) ++ (s₁.verts ++ s₂.verts)).Perm
        (s₀.verts ++ (s₁.verts ++ (s₂.verts ++ restS.flatMap verts))) := by
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append]
      omega
    exact (hstep1.trans hstep2).trans hstep3
  | _ :: _ :: _ :: _, [] => simp at hlen
  | _ :: _ :: _ :: _, [_] => simp at hlen
  | _ :: _ :: _ :: _, [_, _] => simp at hlen

/-- For every valid blossom `B`, `B.internalMatching` matches all vertices of `B` except
`B.base`. -/
theorem IsValid.endpoints_internalMatching_perm {N : ℕ} [NeZero N] {B : Blossom N}
    (hB : B.IsValid) : (B.base :: endpoints B.internalMatching).Perm B.verts := by
  induction hB with
  | leaf v => simp [endpoints]
  | @node z subs links _ h3 hodd hlen _ _ _ halign ih =>
    have hsubs_ne : subs ≠ [] := by intro h; simp [h] at h3
    have hbase : (Blossom.node z subs links).base = (subs.head hsubs_ne).base := by
      cases subs with
      | nil => exact absurd rfl hsubs_ne
      | cons s rest => rfl
    rw [hbase, internalMatching_node, endpoints_append, endpoints_flatMap, verts_node]
    exact perm_base_cons_endpoints_pair subs links hodd hlen ih halign

/-- Exact cut cardinality of `B.internalMatching` on every sub-blossom odd set `(S, z) ∈ B.oddSets`:
`0` if `B.base ∈ S` (so the external edge incident to `B.base` crosses `S`), and `1` otherwise. -/
theorem IsValid.cutCount_internalMatching {N : ℕ} [NeZero N] {B : Blossom N}
    (hB : B.IsValid) {p : Finset (Fin N) × ℝ} (hp : p ∈ B.oddSets) :
    cutCount B.internalMatching p.1 = if B.base ∈ p.1 then 0 else 1 := by
  induction hB with
  | leaf v => simp at hp
  | @node z subs links hz h3 hodd hlen hsub hnd hinc halign ih =>
    simp only [oddSets_node, List.mem_cons, List.mem_flatMap] at hp
    have hvalid : (Blossom.node z subs links).IsValid :=
      IsValid.node hz h3 hodd hlen hsub hnd hinc halign
    rcases hp with rfl | ⟨s, hs, hps⟩
    · have hmem : (Blossom.node z subs links).base ∈ (Blossom.node z subs links).vertSet :=
        mem_vertSet_iff.mpr hvalid.base_mem_verts
      simp only [hmem, ↓reduceIte]
      apply cutCount_eq_zero_of_forall
      intro e he
      have hce := hvalid.internalMatching_subset_cycleEdgesAll he
      have ⟨h1, h2⟩ := hvalid.mem_verts_of_mem_cycleEdgesAll hce
      exact inCut_eq_false_of_mem (mem_vertSet_iff.mpr h1) (mem_vertSet_iff.mpr h2)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have hsub_k := hsub (subs[k]'hk) (List.getElem_mem hk)
      have hp_sub : p.1 ⊆ (subs[k]'hk).vertSet := (hsub_k.oddSets_props p hps).2.2.2
      have hih := ih (subs[k]'hk) (List.getElem_mem hk) hps
      rw [internalMatching_node, cutCount_append]
      have hflat : cutCount (subs.flatMap internalMatching) p.1 =
          cutCount (subs[k]'hk).internalMatching p.1 := by
        have hsum : ∀ (L : List (Blossom N)),
            cutCount (L.flatMap internalMatching) p.1 =
            (L.map fun t => cutCount t.internalMatching p.1).sum := by
          intro L; induction L with
          | nil => simp
          | cons t rest ihr => simp [List.flatMap_cons, cutCount_append, ihr]
        rw [hsum]
        have hzero : ∀ j (hj : j < subs.length), j ≠ k →
            cutCount (subs[j]'hj).internalMatching p.1 = 0 := by
          intro j hj hjk
          apply cutCount_eq_zero_of_forall
          intro e he
          have hsub_j := hsub (subs[j]'hj) (List.getElem_mem hj)
          have hce := hsub_j.internalMatching_subset_cycleEdgesAll he
          have ⟨h1, h2⟩ := hsub_j.mem_verts_of_mem_cycleEdgesAll hce
          have hn1 : e.1 ∉ p.1 := fun hm =>
            nodup_flatMap_disjoint_getElem hnd hj hk hjk h1 (mem_vertSet_iff.mp (hp_sub hm))
          have hn2 : e.2 ∉ p.1 := fun hm =>
            nodup_flatMap_disjoint_getElem hnd hj hk hjk h2 (mem_vertSet_iff.mp (hp_sub hm))
          exact inCut_eq_false_of_not_mem hn1 hn2
        have hsingle : ∀ {α : Type} (f : α → ℕ) (L : List α) (idx : ℕ) (hidx : idx < L.length),
            (∀ j (hj : j < L.length), j ≠ idx → f (L[j]'hj) = 0) →
            (L.map f).sum = f (L[idx]'hidx) := by
          intro α f L
          induction L with
          | nil => intro _ h; simp at h
          | cons a rest ihr =>
            intro idx hidx hz'
            cases idx with
            | zero =>
              simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero]
              have hrest0 : (rest.map f).sum = 0 := by
                apply List.sum_eq_zero
                intro y hy
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
                exact hz' (j + 1) (by simp; omega) (by omega)
              omega
            | succ idx' =>
              simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
              have ha0 : f a = 0 := hz' 0 (by simp) (by omega)
              rw [ha0, zero_add]
              exact ihr idx' (by simp at hidx; omega)
                (fun j hj hne => hz' (j + 1) (by simp; omega) (by omega))
        exact hsingle (fun t : Blossom N => cutCount t.internalMatching p.1) subs k hk hzero
      rw [hflat, hih]
      have hoddCut : cutCount (oddIndexList links) p.1 =
          if k = 0 then 0 else if (subs[k]'hk).base ∈ p.1 then 1 else 0 := by
        have hsum_odd : cutCount (oddIndexList links) p.1 =
            ∑ i : Fin (oddIndexList links).length,
              if inCut p.1 ((oddIndexList links)[i.1]'i.2).1 ((oddIndexList links)[i.1]'i.2).2
              then 1 else 0 := by
          unfold cutCount
          rw [List.countP_eq_length_filter]
          have hgen : ∀ (L : List (Fin N × Fin N)),
              (L.filter fun e => inCut p.1 e.1 e.2).length =
              ∑ i : Fin L.length, if inCut p.1 (L[i.1]'i.2).1 (L[i.1]'i.2).2 then 1 else 0 := by
            intro L
            induction L with
            | nil => simp
            | cons e rest ihr =>
              refine Eq.trans ?_ (Fin.sum_univ_succ (n := rest.length)
                (f := fun i : Fin (rest.length + 1) =>
                  if inCut p.1 ((e :: rest)[i.1]'i.2).1 ((e :: rest)[i.1]'i.2).2 then 1
                  else 0)).symm
              simp only [List.filter_cons, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
                List.getElem_cons_succ, ← ihr]
              by_cases h : inCut p.1 e.1 e.2 = true <;> simp [h, Nat.add_comm]
          exact hgen (oddIndexList links)
        rw [hsum_odd]
        have hlen_odd : (oddIndexList links).length = subs.length / 2 := by
          rw [length_oddIndexList, hlen]
        have hterm : ∀ i : Fin (oddIndexList links).length,
            (if inCut p.1 ((oddIndexList links)[i.1]'i.2).1 ((oddIndexList links)[i.1]'i.2).2
             then (1 : ℕ) else 0) =
            if (2 * i.1 + 1 = k ∨ 2 * i.1 + 2 = k) ∧ (subs[k]'hk).base ∈ p.1 then 1 else 0 := by
          intro i
          rw [getElem_oddIndexList links i.1 i.2]
          have hi1 : 2 * i.1 + 1 < subs.length := by omega
          have hi2 : 2 * i.1 + 2 < subs.length := by
            obtain ⟨m, hm⟩ := hodd; omega
          have hli : 2 * i.1 + 1 < links.length := by omega
          obtain ⟨ha1, ha2⟩ := halign i.1 hi1 hi2 hli
          rw [ha1, ha2]
          by_cases hk1 : 2 * i.1 + 1 = k
          · subst hk1
            have hnot2 : (subs[2 * i.1 + 2]'hi2).base ∉ p.1 := fun hm =>
              nodup_flatMap_disjoint_getElem hnd hi2 hi1 (by omega)
                (hsub _ (List.getElem_mem hi2)).base_mem_verts (mem_vertSet_iff.mp (hp_sub hm))
            by_cases hb : (subs[2 * i.1 + 1]'hi1).base ∈ p.1 <;> simp [inCut, hb, hnot2]
          · by_cases hk2 : 2 * i.1 + 2 = k
            · subst hk2
              have hnot1 : (subs[2 * i.1 + 1]'hi1).base ∉ p.1 := fun hm =>
                nodup_flatMap_disjoint_getElem hnd hi1 hi2 (by omega)
                  (hsub _ (List.getElem_mem hi1)).base_mem_verts (mem_vertSet_iff.mp (hp_sub hm))
              by_cases hb : (subs[2 * i.1 + 2]'hi2).base ∈ p.1 <;> simp [inCut, hb, hnot1]
            · have hnot1 : (subs[2 * i.1 + 1]'hi1).base ∉ p.1 := fun hm =>
                nodup_flatMap_disjoint_getElem hnd hi1 hk hk1
                  (hsub _ (List.getElem_mem hi1)).base_mem_verts (mem_vertSet_iff.mp (hp_sub hm))
              have hnot2 : (subs[2 * i.1 + 2]'hi2).base ∉ p.1 := fun hm =>
                nodup_flatMap_disjoint_getElem hnd hi2 hk hk2
                  (hsub _ (List.getElem_mem hi2)).base_mem_verts (mem_vertSet_iff.mp (hp_sub hm))
              simp [inCut, hnot1, hnot2, hk1, hk2]
        simp_rw [hterm]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _; split <;> omega
        · simp only [hk0, ↓reduceIte]
          have hi_lt : (k - 1) / 2 < (oddIndexList links).length := by
            rw [hlen_odd]; obtain ⟨m, hm⟩ := hodd; omega
          rw [Finset.sum_eq_single ⟨(k - 1) / 2, hi_lt⟩]
          · have hor : 2 * ((k - 1) / 2) + 1 = k ∨ 2 * ((k - 1) / 2) + 2 = k := by omega
            simp [hor]
          · intro i _ hine
            have hne : i.1 ≠ (k - 1) / 2 := fun h => hine (Fin.ext h)
            have hnot : ¬ (2 * i.1 + 1 = k ∨ 2 * i.1 + 2 = k) := by omega
            simp [hnot]
          · simp
      rw [hoddCut]
      have hbase0 : (Blossom.node z subs links).base = (subs[0]'(by omega)).base := by
        cases subs with
        | nil => simp at h3
        | cons _ _ => rfl
      rw [hbase0]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have hnot0 : (subs[0]'(by omega)).base ∉ p.1 := fun hm =>
          nodup_flatMap_disjoint_getElem hnd (by omega) hk (Ne.symm hk0)
            (hsub _ (List.getElem_mem (by omega))).base_mem_verts (mem_vertSet_iff.mp (hp_sub hm))
        simp only [hnot0, ↓reduceIte]
        by_cases hb : (subs[k]'hk).base ∈ p.1 <;> simp [hb]

/-! ### `O(|B|²)` Blossom rerooting in `TimeM ℕ` -/

/-- Scan `subs` to find the index of the sub-blossom containing `v` (returning `0` if absent). -/
def findSubIdx {N : ℕ} (subs : List (Blossom N)) (v : Fin N) : TimeM ℕ ℕ :=
  match subs with
  | [] => pure 0
  | s :: rest =>
      TimeM.tick (s.verts.length + 1) >>= fun _ =>
      if v ∈ s.verts then pure 0
      else do
        let j ← findSubIdx rest v
        pure (j + 1)

theorem findSubIdx_spec {N : ℕ} {subs : List (Blossom N)} {v : Fin N}
    (hv : v ∈ subs.flatMap verts) :
    ∃ h : (findSubIdx subs v).ret < subs.length,
      v ∈ (subs[(findSubIdx subs v).ret]'h).verts := by
  induction subs with
  | nil => simp at hv
  | cons s rest ih =>
    simp only [findSubIdx, TimeM.ret_bind]
    by_cases hvs : v ∈ s.verts
    · simp only [hvs, ↓reduceIte, TimeM.ret_pure]
      exact ⟨by simp, hvs⟩
    · simp only [hvs, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hvr : v ∈ rest.flatMap verts := by
        simp only [List.flatMap_cons, List.mem_append] at hv
        exact hv.resolve_left hvs
      obtain ⟨hj, hmem⟩ := ih hvr
      exact ⟨by simp; omega, hmem⟩

theorem findSubIdx_time_le {N : ℕ} (subs : List (Blossom N)) (v : Fin N) :
    (findSubIdx subs v).time ≤ (subs.flatMap verts).length + subs.length := by
  induction subs with
  | nil => simp [findSubIdx]
  | cons s rest ih =>
    simp only [findSubIdx, TimeM.time_bind, TimeM.time_tick, List.flatMap_cons,
      List.length_append, List.length_cons]
    split
    · simp; omega
    · simp only [TimeM.time_bind, TimeM.time_pure]
      omega

/-- Auxiliary pairwise rerooting on the even-length tail `(subs'.tail, links'.tail)`. -/
private def rerootTail {N : ℕ}
    (f : (s : Blossom N) → Fin N → TimeM ℕ (Blossom N)) :
    List (Blossom N) → List (Fin N × Fin N) → TimeM ℕ (List (Blossom N))
  | s₁ :: s₂ :: restS, e₁ :: _ :: restL => do
      let s₁' ← f s₁ e₁.1
      let s₂' ← f s₂ e₁.2
      let rest' ← rerootTail f restS restL
      pure (s₁' :: s₂' :: rest')
  | s₁ :: s₂ :: restS, [e₁] => do
      let s₁' ← f s₁ e₁.1
      let s₂' ← f s₂ e₁.2
      pure (s₁' :: s₂' :: restS)
  | subsRest, _ => pure subsRest

private theorem sizeOf_lt_node_of_mem {N : ℕ} {z : ℝ} {subs : List (Blossom N)}
    {links : List (Fin N × Fin N)} {s : Blossom N} (hs : s ∈ subs) :
    sizeOf s < sizeOf (Blossom.node z subs links) := by
  have h1 := List.sizeOf_lt_of_mem hs
  simp only [Blossom.node.sizeOf_spec]
  omega

/-- Auxiliary pairwise rerooting carrying membership proofs for structural termination. -/
private def rerootTailAttach {N : ℕ} {subs : List (Blossom N)}
    (f : (s : Blossom N) → s ∈ subs → Fin N → TimeM ℕ (Blossom N)) :
    (L : List (Blossom N)) → (∀ s ∈ L, s ∈ subs) → List (Fin N × Fin N) →
      TimeM ℕ (List (Blossom N))
  | s₁ :: s₂ :: restS, hmem, e₁ :: _ :: restL => do
      let s₁' ← f s₁ (hmem s₁ (by simp)) e₁.1
      let s₂' ← f s₂ (hmem s₂ (by simp)) e₁.2
      let rest' ← rerootTailAttach f restS
        (fun s hs => hmem s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) restL
      pure (s₁' :: s₂' :: rest')
  | s₁ :: s₂ :: restS, hmem, [e₁] => do
      let s₁' ← f s₁ (hmem s₁ (by simp)) e₁.1
      let s₂' ← f s₂ (hmem s₂ (by simp)) e₁.2
      pure (s₁' :: s₂' :: restS)
  | subsRest, _, _ => pure subsRest

/-- Reroot a blossom tree `B` so that `v ∈ B.verts` becomes its new `base`, rotating and
recursively rerooting sub-blossoms in `O(|B|²)` ticks. -/
def reroot {N : ℕ} (B : Blossom N) (v : Fin N) : TimeM ℕ (Blossom N) :=
  match B with
  | leaf u => TimeM.tick 1 >>= fun _ => pure (leaf u)
  | node z subs links => do
      let j ← findSubIdx subs v
      let _ ← TimeM.tick (2 * subs.length)
      match hs' : subs.rotate j, links.rotate j with
      | s₀ :: restS, l₀ :: restL =>
          have hs0 : s₀ ∈ subs := by
            have : s₀ ∈ subs.rotate j := by rw [hs']; simp
            exact List.mem_rotate.mp this
          have hrest : ∀ s ∈ restS, s ∈ subs := by
            intro s hs
            have : s ∈ subs.rotate j := by rw [hs']; exact List.mem_cons_of_mem _ hs
            exact List.mem_rotate.mp this
          let s₀' ← reroot s₀ v
          let rest' ← rerootTailAttach (subs := subs)
            (fun s _ w => reroot s w) restS hrest restL
          pure (node z (s₀' :: rest') (l₀ :: restL))
      | subs', links' => pure (node z subs' links')
termination_by sizeOf B
decreasing_by
  · exact sizeOf_lt_node_of_mem hs0
  · exact sizeOf_lt_node_of_mem (by assumption)

private theorem rerootTailAttach_eq_rerootTail {N : ℕ} {subs : List (Blossom N)}
    (g : Blossom N → Fin N → TimeM ℕ (Blossom N))
    (L : List (Blossom N)) (hmem : ∀ s ∈ L, s ∈ subs) (E : List (Fin N × Fin N)) :
    rerootTailAttach (fun s _ w => g s w) L hmem E = rerootTail g L E := by
  match L, E with
  | s₁ :: s₂ :: restS, e₁ :: e₂ :: restL =>
    simp only [rerootTailAttach, rerootTail]
    congr 1; funext s₁'; congr 1; funext s₂'; congr 1
    rw [rerootTailAttach_eq_rerootTail]
  | s₁ :: s₂ :: restS, [e₁] => rfl
  | s₁ :: s₂ :: restS, [] => rfl
  | [], _ => rfl
  | [_], _ => rfl

/-- Specification bundle preserved by `Blossom.reroot`. -/
structure RerootSpec {N : ℕ} [NeZero N] (B B' : Blossom N) (v : Fin N) : Prop where
  valid : B'.IsValid
  base_eq : B'.base = v
  verts_perm : B'.verts.Perm B.verts
  oddSets_perm : B'.oddSets.Perm B.oddSets
  cycleEdges_perm : B'.cycleEdgesAll.Perm B.cycleEdgesAll
  nodeCount_eq : B'.nodeCount = B.nodeCount

private theorem sq_sum_sub_sum_sq {L : List ℕ} (h3 : 3 ≤ L.length) (hpos : ∀ x ∈ L, 1 ≤ x) :
    2 * L.sum + (L.map fun x => x * x).sum ≤ L.sum * L.sum := by
  have hgen : ∀ (M : List ℕ), (∀ x ∈ M, 1 ≤ x) →
      (M.length - 1) * M.sum + (M.map fun x => x * x).sum ≤ M.sum * M.sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons a rest ih =>
      simp only [List.length_cons, List.sum_cons, List.map_cons]
      have ha : 1 ≤ a := hM a (by simp)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hM x (List.mem_cons_of_mem _ hx)
      have hlen_le : rest.length ≤ rest.sum := by
        clear ih ha hM
        induction rest with
        | nil => simp
        | cons b tl ihr =>
          simp only [List.length_cons, List.sum_cons]
          have hb := hrest b (by simp)
          have htl := ihr (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
          omega
      have ih' := ih hrest
      have hmul1 : rest.length * a ≤ a * rest.sum := by
        rw [Nat.mul_comm rest.length a]
        exact Nat.mul_le_mul_left a hlen_le
      have hmul2 : rest.sum ≤ a * rest.sum := by
        simpa using Nat.mul_le_mul_right rest.sum ha
      cases rest with
      | nil => simp
      | cons b tl =>
        simp only [List.length_cons, List.sum_cons, Nat.add_sub_cancel] at ih' hmul1 hmul2 ⊢
        have hstep : (tl.length + 1) * (a + (b + tl.sum)) =
            (tl.length + 1) * a + tl.length * (b + tl.sum) + (b + tl.sum) := by ring
        have hsq : (a + (b + tl.sum)) * (a + (b + tl.sum)) =
            a * a + 2 * (a * (b + tl.sum)) + (b + tl.sum) * (b + tl.sum) := by ring
        linarith
  have h1 := hgen L hpos
  have h2 : 2 * L.sum ≤ (L.length - 1) * L.sum :=
    Nat.mul_le_mul_right L.sum (by omega)
  omega

private theorem rerootTail_spec_aux {N : ℕ} [NeZero N]
    (g : Blossom N → Fin N → TimeM ℕ (Blossom N))
    (L : List (Blossom N)) (E : List (Fin N × Fin N))
    (heven : Even L.length) (hlen : E.length = L.length)
    (hinc : ∀ i (hi : 2 * i + 1 < L.length),
      (E[2 * i]'(by omega)).1 ∈ (L[2 * i]'(by omega)).verts ∧
      (E[2 * i]'(by omega)).2 ∈ (L[2 * i + 1]'hi).verts)
    (hg : ∀ s ∈ L, ∀ w ∈ s.verts,
      RerootSpec s (g s w).ret w ∧ (g s w).time ≤ 4 * (s.verts.length * s.verts.length)) :
    let res := rerootTail g L E
    ∃ hlen' : res.ret.length = L.length,
      (∀ i (hi : i < L.length),
        ((res.ret[i]'(hlen' ▸ hi)).IsValid) ∧
        (res.ret[i]'(hlen' ▸ hi)).verts.Perm (L[i]'hi).verts ∧
        (res.ret[i]'(hlen' ▸ hi)).oddSets.Perm (L[i]'hi).oddSets ∧
        (res.ret[i]'(hlen' ▸ hi)).cycleEdgesAll.Perm (L[i]'hi).cycleEdgesAll ∧
        (res.ret[i]'(hlen' ▸ hi)).nodeCount = (L[i]'hi).nodeCount) ∧
      (∀ i (hi : 2 * i + 1 < L.length),
        (E[2 * i]'(by omega)).1 = (res.ret[2 * i]'(by omega)).base ∧
        (E[2 * i]'(by omega)).2 = (res.ret[2 * i + 1]'(by omega)).base) ∧
      res.time ≤ 4 * (L.map fun s => s.verts.length * s.verts.length).sum := by
  match L, E with
  | [], [] =>
    exact ⟨rfl, fun _ hi => by simp at hi, fun _ hi => by simp at hi, by simp [rerootTail]⟩
  | [], _ :: _ => simp at hlen
  | [_], _ =>
    obtain ⟨m, hm⟩ := heven
    simp only [List.length_singleton] at hm
    omega
  | s₁ :: s₂ :: restS, e₁ :: e₂ :: restL =>
    have heven' : Even restS.length := by
      obtain ⟨m, hm⟩ := heven; simp only [List.length_cons] at hm; exact ⟨m - 1, by omega⟩
    have hlen' : restL.length = restS.length := by simp only [List.length_cons] at hlen; omega
    have h0 := hinc 0 (by simp)
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h0
    have hs1 := hg s₁ (by simp) e₁.1 h0.1
    have hs2 := hg s₂ (by simp) e₁.2 h0.2
    have hinc' : ∀ i (hi : 2 * i + 1 < restS.length),
        (restL[2 * i]'(by omega)).1 ∈ (restS[2 * i]'(by omega)).verts ∧
        (restL[2 * i]'(by omega)).2 ∈ (restS[2 * i + 1]'hi).verts := by
      intro i hi
      have h' := hinc (i + 1) (by simp only [List.length_cons]; omega)
      simpa [Nat.mul_succ] using h'
    have hg' : ∀ s ∈ restS, ∀ w ∈ s.verts,
        RerootSpec s (g s w).ret w ∧ (g s w).time ≤ 4 * (s.verts.length * s.verts.length) :=
      fun s hs => hg s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
    obtain ⟨ihLen, ihElem, ihBase, ihTime⟩ :=
      rerootTail_spec_aux g restS restL heven' hlen' hinc' hg'
    simp only [rerootTail, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    refine ⟨by simp [ihLen], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        exact ⟨hs1.1.valid, hs1.1.verts_perm, hs1.1.oddSets_perm, hs1.1.cycleEdges_perm,
          hs1.1.nodeCount_eq⟩
      | succ j =>
        cases j with
        | zero =>
          exact ⟨hs2.1.valid, hs2.1.verts_perm, hs2.1.oddSets_perm, hs2.1.cycleEdges_perm,
            hs2.1.nodeCount_eq⟩
        | succ k =>
          exact ihElem k (by simp only [List.length_cons] at hi; omega)
    · intro i hi
      cases i with
      | zero =>
        exact ⟨hs1.1.base_eq.symm, hs2.1.base_eq.symm⟩
      | succ j =>
        have h' := ihBase j (by simp only [List.length_cons] at hi; omega)
        simpa [Nat.mul_succ] using h'
    · simp only [List.map_cons, List.sum_cons]
      have h1 := hs1.2
      have h2 := hs2.2
      omega
  | s₁ :: s₂ :: restS, [e₁] =>
    simp only [List.length_cons, List.length_nil] at hlen; omega
  | s₁ :: s₂ :: restS, [] =>
    simp at hlen

private theorem flatMap_perm_of_getElem_perm {α β : Type*} (f : α → List β)
    {L₁ L₂ : List α} (hlen : L₁.length = L₂.length)
    (h : ∀ i (hi : i < L₁.length), (f (L₁[i]'hi)).Perm (f (L₂[i]'(hlen ▸ hi)))) :
    (L₁.flatMap f).Perm (L₂.flatMap f) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp at hlen
  | cons a r₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b r₂ =>
      simp only [List.flatMap_cons]
      apply List.Perm.append
      · exact h 0 (by simp)
      · have hlen' : r₁.length = r₂.length := by
          simp only [List.length_cons] at hlen; omega
        exact ih hlen' (fun i hi => h (i + 1) (by simp; omega))

private theorem map_sum_eq_of_getElem_eq {α : Type*} (f : α → ℕ)
    {L₁ L₂ : List α} (hlen : L₁.length = L₂.length)
    (h : ∀ i (hi : i < L₁.length), f (L₁[i]'hi) = f (L₂[i]'(hlen ▸ hi))) :
    (L₁.map f).sum = (L₂.map f).sum := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a r₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b r₂ =>
      simp only [List.map_cons, List.sum_cons]
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hlen' : r₁.length = r₂.length := by
        simp only [List.length_cons] at hlen; omega
      rw [h0, ih hlen' (fun i hi => h (i + 1) (by simp; omega))]

/-- Combined correctness and `O(|B|²)` complexity theorem for `Blossom.reroot`. -/
theorem reroot_spec_and_time {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid)
    {v : Fin N} (hv : v ∈ B.verts) :
    RerootSpec B (reroot B v).ret v ∧
      (reroot B v).time ≤ 4 * (B.verts.length * B.verts.length) := by
  induction hB generalizing v with
  | leaf u =>
    simp only [verts_leaf, List.mem_singleton] at hv
    subst hv
    simp only [reroot, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure]
    exact ⟨⟨IsValid.leaf v, rfl, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, rfl⟩,
      by simp⟩
  | @node z subs links hz h3 hodd hlen hsub hnd hinc halign ih =>
    rw [verts_node] at hv
    have hfind := findSubIdx_spec (subs := subs) (v := v) hv
    obtain ⟨hj_lt, hv_j⟩ := hfind
    set j := (findSubIdx subs v).ret with hj_def
    set subs' := subs.rotate j with hsubs'_def
    set links' := links.rotate j with hlinks'_def
    have hlen_s' : subs'.length = subs.length := List.length_rotate subs j
    have hlen_l' : links'.length = subs.length := by rw [hlinks'_def, List.length_rotate, hlen]
    have hsubs'_ne : subs' ≠ [] := by intro h; rw [h] at hlen_s'; simp at hlen_s'; omega
    have hlinks'_ne : links' ≠ [] := by intro h; rw [h] at hlen_l'; simp at hlen_l'; omega
    cases hs' : subs' with
    | nil => exact absurd hs' hsubs'_ne
    | cons s₀ restS =>
      cases hl' : links' with
      | nil => exact absurd hl' hlinks'_ne
      | cons l₀ restL =>
        have hs0_eq : s₀ = subs[j]'hj_lt := by
          have h0 := List.getElem_rotate subs j 0 (by rw [List.length_rotate]; omega)
          simp only [← hsubs'_def, hs', List.getElem_cons_zero, Nat.zero_add,
            Nat.mod_eq_of_lt hj_lt] at h0
          exact h0
        have hs0_mem : s₀ ∈ subs := hs0_eq ▸ List.getElem_mem hj_lt
        have hinc' : ∀ i (hi : i < subs'.length),
            (links'[i]'(by omega)).1 ∈ (subs'[i]'hi).verts ∧
            (links'[i]'(by omega)).2 ∈
              (subs'[(i + 1) % subs'.length]'(Nat.mod_lt _ (by omega))).verts := by
          intro i hi
          have h1 := List.getElem_rotate links j i (by rw [List.length_rotate]; omega)
          have h2 := List.getElem_rotate subs j i (by rw [List.length_rotate]; omega)
          have h3' := List.getElem_rotate subs j ((i + 1) % (subs.rotate j).length)
            (Nat.mod_lt _ (by rw [List.length_rotate]; omega))
          simp only [hlinks'_def, hsubs'_def, h1, h2, h3']
          have hmod1 : (i + j) % links.length = (i + j) % subs.length := by rw [hlen]
          have hmod2 : ((i + 1) % (subs.rotate j).length + j) % subs.length =
              ((i + j) % subs.length + 1) % subs.length := by
            rw [List.length_rotate, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod ((i + j) % _), Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          have h_orig := hinc ((i + j) % subs.length) (Nat.mod_lt _ (by omega))
            (by rw [hlen]; exact Nat.mod_lt _ (by omega))
          simpa only [hmod1, hmod2] using h_orig
        have hrec0 := ih s₀ hs0_mem (hs0_eq ▸ hv_j)
        have hrest_mem : ∀ s ∈ restS, s ∈ subs := by
          intro s hs
          have : s ∈ subs.rotate j := by rw [← hsubs'_def, hs']; exact List.mem_cons_of_mem _ hs
          exact List.mem_rotate.mp this
        have hrec_rest : ∀ s ∈ restS, ∀ w ∈ s.verts,
            RerootSpec s (reroot s w).ret w ∧
              (reroot s w).time ≤ 4 * (s.verts.length * s.verts.length) :=
          fun s hs w hw => ih s (hrest_mem s hs) hw
        have heven_rest : Even restS.length := by
          have : restS.length + 1 = subs.length := by
            have := congrArg List.length hs'; simp only [List.length_cons] at this; omega
          obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
        have hlen_rest : restL.length = restS.length := by
          have h1 := congrArg List.length hs'
          have h2 := congrArg List.length hl'
          simp only [List.length_cons] at h1 h2; omega
        have hinc_rest : ∀ i (hi : 2 * i + 1 < restS.length),
            (restL[2 * i]'(by omega)).1 ∈ (restS[2 * i]'(by omega)).verts ∧
            (restL[2 * i]'(by omega)).2 ∈ (restS[2 * i + 1]'hi).verts := by
          intro i hi
          have h' := hinc' (2 * i + 1) (by
            have := congrArg List.length hs'; simp only [List.length_cons] at this; omega)
          have hmod : (2 * i + 1 + 1) % subs'.length = 2 * i + 2 := by
            have := congrArg List.length hs'; simp only [List.length_cons] at this
            exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod] at h'
          simpa only [hs', hl', List.getElem_cons_succ] using h'
        obtain ⟨htLen, htElem, htBase, htTime⟩ :=
          rerootTail_spec_aux reroot restS restL heven_rest hlen_rest hinc_rest hrec_rest
        have hunfold : reroot (Blossom.node z subs links) v =
            (findSubIdx subs v >>= fun j₀ =>
             TimeM.tick (2 * subs.length) >>= fun _ =>
             match subs.rotate j₀, links.rotate j₀ with
             | a :: rS, b :: rL =>
                 reroot a v >>= fun a' =>
                 rerootTail reroot rS rL >>= fun r' =>
                 pure (Blossom.node z (a' :: r') (b :: rL))
             | sR, lR => pure (Blossom.node z sR lR)) := by
          conv_lhs => rw [reroot]
          congr 1; funext j₀; congr 1; funext _
          split
          · next a rS b rL heq1 heq2 =>
            simp only [heq1, heq2, rerootTailAttach_eq_rerootTail]
          · next hnot =>
            cases h1 : subs.rotate j₀ with
            | nil => rfl
            | cons a rS =>
              cases h2 : links.rotate j₀ with
              | nil => rfl
              | cons b rL => exact False.elim (hnot a rS b rL h1 h2)
        rw [hunfold]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, ← hj_def, ← hsubs'_def,
          ← hlinks'_def, hs', hl', TimeM.ret_pure, TimeM.time_pure]
        set s₀' := (reroot s₀ v).ret
        set rest' := (rerootTail reroot restS restL).ret
        set newSubs := s₀' :: rest'
        have hnewLen : newSubs.length = subs'.length := by
          simp only [newSubs, hs', List.length_cons, htLen]
        have hnewElem : ∀ i (hi : i < newSubs.length),
            (newSubs[i]'hi).IsValid ∧
            (newSubs[i]'hi).verts.Perm (subs'[i]'(hnewLen ▸ hi)).verts ∧
            (newSubs[i]'hi).oddSets.Perm (subs'[i]'(hnewLen ▸ hi)).oddSets ∧
            (newSubs[i]'hi).cycleEdgesAll.Perm (subs'[i]'(hnewLen ▸ hi)).cycleEdgesAll ∧
            (newSubs[i]'hi).nodeCount = (subs'[i]'(hnewLen ▸ hi)).nodeCount := by
          intro i hi
          cases i with
          | zero =>
            simp only [newSubs, hs', List.getElem_cons_zero]
            exact ⟨hrec0.1.valid, hrec0.1.verts_perm, hrec0.1.oddSets_perm,
              hrec0.1.cycleEdges_perm, hrec0.1.nodeCount_eq⟩
          | succ k =>
            have hk : k < restS.length := by
              simp only [newSubs, List.length_cons] at hi; omega
            simp only [newSubs, hs', List.getElem_cons_succ]
            exact htElem k hk
        have hverts_perm_rot : (newSubs.flatMap verts).Perm (subs'.flatMap verts) :=
          flatMap_perm_of_getElem_perm verts hnewLen (fun i hi => (hnewElem i hi).2.1)
        have hrot_subs_perm : subs'.Perm subs := List.rotate_perm subs j
        have hrot_links_perm : links'.Perm links := List.rotate_perm links j
        have hverts_perm : (newSubs.flatMap verts).Perm (subs.flatMap verts) :=
          hverts_perm_rot.trans (hrot_subs_perm.flatMap (fun _ _ => List.Perm.refl _))
        have hvertSet_eq : (Blossom.node z newSubs (l₀ :: restL)).vertSet =
            (Blossom.node z subs links).vertSet := by
          ext x
          simp only [mem_vertSet_iff, verts_node]
          exact hverts_perm.mem_iff
        have hoddSets_perm : (Blossom.node z newSubs (l₀ :: restL)).oddSets.Perm
            (Blossom.node z subs links).oddSets := by
          simp only [oddSets_node, hvertSet_eq]
          apply List.Perm.cons
          exact (flatMap_perm_of_getElem_perm oddSets hnewLen
            (fun i hi => (hnewElem i hi).2.2.1)).trans
              (hrot_subs_perm.flatMap (fun _ _ => List.Perm.refl _))
        have hcycle_perm : (Blossom.node z newSubs (l₀ :: restL)).cycleEdgesAll.Perm
            (Blossom.node z subs links).cycleEdgesAll := by
          simp only [cycleEdgesAll_node, ← hl']
          apply List.Perm.append hrot_links_perm
          exact (flatMap_perm_of_getElem_perm cycleEdgesAll hnewLen
            (fun i hi => (hnewElem i hi).2.2.2.1)).trans
              (hrot_subs_perm.flatMap (fun _ _ => List.Perm.refl _))
        have hnodeCount : (Blossom.node z newSubs (l₀ :: restL)).nodeCount =
            (Blossom.node z subs links).nodeCount := by
          simp only [nodeCount_node]
          congr 1
          rw [map_sum_eq_of_getElem_eq nodeCount hnewLen
            (fun i hi => (hnewElem i hi).2.2.2.2)]
          exact (hrot_subs_perm.map nodeCount).sum_eq
        have hvalid_new : (Blossom.node z newSubs (l₀ :: restL)).IsValid := by
          refine IsValid.node hz (by omega) (by rwa [hnewLen, hlen_s']) ?_ ?_ ?_ ?_ ?_
          · rw [← hl', hlen_l', hnewLen, hlen_s']
          · intro s hs
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
            exact (hnewElem i hi).1
          · exact hverts_perm.nodup_iff.mpr hnd
          · intro i hi hli
            have hi' : i < subs'.length := hnewLen ▸ hi
            have h_i := hinc' i hi'
            have hp1 := (hnewElem i hi).2.1
            have hnext : (i + 1) % newSubs.length = (i + 1) % subs'.length := by rw [hnewLen]
            have hp2 := (hnewElem ((i + 1) % newSubs.length) (Nat.mod_lt _ (by omega))).2.1
            refine ⟨hp1.mem_iff.mpr ?_, hp2.mem_iff.mpr ?_⟩
            · simpa only [← hl'] using h_i.1
            · simpa only [← hl', hnext] using h_i.2
          · intro i hi1 hi2 hli
            have hi_r : 2 * i + 1 < restS.length := by
              simp only [newSubs, List.length_cons] at hi2; omega
            have hb := htBase i hi_r
            have h1 : (l₀ :: restL)[2 * i + 1]'hli = restL[2 * i]'(by omega) := rfl
            have h2 : newSubs[2 * i + 1]'hi1 = rest'[2 * i]'(by omega) := rfl
            have h3'' : newSubs[2 * i + 2]'hi2 = rest'[2 * i + 1]'(by omega) := rfl
            rw [h1, h2, h3'']
            exact hb
        refine ⟨⟨hvalid_new, hrec0.1.base_eq, by simpa only [verts_node] using hverts_perm,
          hoddSets_perm, hcycle_perm, hnodeCount⟩, ?_⟩
        have hfind_t := findSubIdx_time_le subs v
        have hsum_sq :
            (s₀.verts.length * s₀.verts.length) +
              (restS.map fun s => s.verts.length * s.verts.length).sum =
            (subs.map fun s => s.verts.length * s.verts.length).sum := by
          have : (subs'.map fun s => s.verts.length * s.verts.length).sum =
              (subs.map fun s => s.verts.length * s.verts.length).sum :=
            (hrot_subs_perm.map _).sum_eq
          rw [← this, hs']; rfl
        have hsubs_le_verts : subs.length ≤ (subs.flatMap verts).length := by
          rw [List.length_flatMap]
          have hgen : ∀ L : List (Blossom N), (∀ s ∈ L, s.IsValid) →
              L.length ≤ (L.map fun s => s.verts.length).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons t tl ihr =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have ht := (hL t (by simp)).pos_length_verts
              have htl := ihr (fun u hu => hL u (List.mem_cons_of_mem _ hu))
              omega
          exact hgen subs hsub
        have hsq := sq_sum_sub_sum_sq (L := subs.map fun s => s.verts.length)
          (by simpa using h3)
          (fun x hx => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
            exact (hsub s hs).pos_length_verts)
        have hmap_comp : ((subs.map fun s => s.verts.length).map fun x => x * x) =
            subs.map fun s => s.verts.length * s.verts.length := by
          rw [List.map_map]; rfl
        rw [hmap_comp, ← List.length_flatMap] at hsq
        have h0_t := hrec0.2
        simp only [verts_node]
        omega

theorem reroot_spec {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid)
    {v : Fin N} (hv : v ∈ B.verts) : RerootSpec B (reroot B v).ret v :=
  (reroot_spec_and_time hB hv).1

theorem reroot_time_le {N : ℕ} [NeZero N] {B : Blossom N} (hB : B.IsValid)
    {v : Fin N} (hv : v ∈ B.verts) :
    (reroot B v).time ≤ 4 * (B.verts.length * B.verts.length) :=
  (reroot_spec_and_time hB hv).2

end Blossom

end Papers.arxiv_2407_08392

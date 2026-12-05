module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Exact Algorithm and FPTAS for Orthogonal $k$-Watchmen Routes

This module formalizes the combinatorial dynamic programming exact algorithm, its pseudopolynomial
running time analysis, and the bucketed fully polynomial-time approximation scheme (FPTAS) from
Section 3 of `arXiv:2405.21034` (*Multirobot Watchman Routes in a Simple Polygon*, Joseph S. B.
Mitchell and Linh Nguyen, `main.tex:102-151`):

- **All-Pairs Shortest Paths precomputation (`hananAPSP_query_cost`, `hananAPSP_correct`)**:
  connects the Hanan grid graph distance matrix to `Cslib.Query.floydWarshall`
  (`Cslib.Query.cost_floydWarshall`, `Cslib.Query.isShortestDistances_floydWarshall`).
- **Greedy projection optimality (`greedyChainLen_le_contactChainLen`)**: under the orthogonal
  cut-projection additivity identity `dist u p = dist u (proj u j) + dist (proj u j) p`, greedy
  shortest-path contact points on ordered essential cuts achieve minimum closed-tour length among
  all contact-point choices.
- **Exact DP recursion (`dpTable`, Eq. (1) / `eqn:recursion_DP`)**: computable Boolean tabulation
  over `(c_j, p_1, l_1, ..., p_k, l_k)` with exact soundness and completeness
  (`dpTable_true_iff_exists_assignment`), exact optimality (`exactDP_optimal`), and exact table
  and transition counts bounded by `O(n^{2k+3} L^k)` and `O(n^{3k+3} D^k)`.
- **Lower/upper bound (`single_tour_div_k_le_opt`, `opt_le_single_tour`, `inq:lower_bound`)**:
  `L / k ≤ OPT_k ≤ L`.
- **Bucketed FPTAS (`fptasDP`, `fptasDP_approx_le`, `fptasDP_ops_bound`)**: rounding edge
  weights into `⌈n k / ε⌉` intervals yields a `(1 + ε)`-approximation in
  `O(n^{2k+3} (n k / ε)^k)` transitions.
-/

public section

namespace Papers.arxiv_2405_21034

open Finset

/-! ### Finite Orthogonal Cut-Projection Instance -/

/-- A discretized Hanan-grid essential-cut instance for the anchored $k$-Watchmen Routes problem
in a simple orthogonal polygon with integer coordinates.

The vertices `Fin V` index the relevant Hanan grid points (the anchor `sIdx` together with all
Hanan grid points on the `m` ordered essential cuts `c_0, ..., c_{m-1}`), `dist` is the exact
integer L1 geodesic distance inside the polygon, and `proj u j` is the unique closest point on
cut `c_j` from `u`. -/
@[ext]
structure HananCutInstance where
  /-- Number of Hanan grid vertices considered (anchor plus cut grid points). -/
  numPts : ℕ
  /-- Number of essential cuts $m$ ordered around $\partial P$. -/
  numCuts : ℕ
  /-- Index of the boundary starting point $s$. -/
  sIdx : Fin numPts
  /-- Hanan grid points belonging to each essential cut $c_j$. -/
  cutPts : Fin numCuts → Finset (Fin numPts)
  /-- Exact integer L1 geodesic distance $|L1_P(u, v)|$ between Hanan grid points. -/
  dist : Fin numPts → Fin numPts → ℕ
  /-- Unique L1 geodesic projection of a grid point `u` onto essential cut `c_j`. -/
  proj : Fin numPts → Fin numCuts → Fin numPts
  /-- Zero self-distance. -/
  dist_self : ∀ u, dist u u = 0
  /-- Symmetry of L1 geodesic distance. -/
  dist_symm : ∀ u v, dist u v = dist v u
  /-- Triangle inequality for L1 geodesic distance. -/
  dist_triangle : ∀ u v w, dist u w ≤ dist u v + dist v w
  /-- The projection `proj u j` lies on cut `c_j`. -/
  proj_mem : ∀ u j, proj u j ∈ cutPts j
  /-- Orthogonal projection additivity (`main.tex:99`): every contact point `p` on cut `c_j`
  satisfies $|L1_P(u, p)| = |L1_P(u, \mathrm{proj}(u, j))| + |L1_P(\mathrm{proj}(u, j), p)|$. -/
  dist_proj_add : ∀ u j p, p ∈ cutPts j →
    dist u p = dist u (proj u j) + dist (proj u j) p

namespace HananCutInstance

variable (I : HananCutInstance)

/-! ### Greedy Projection Optimality on Ordered Cut Sequences -/

/-- Endpoint and accumulated open-path length obtained by starting at `u` and greedily projecting
onto each cut in an ordered list `cs` of essential cuts. -/
def greedyWalk (u : Fin I.numPts) : List (Fin I.numCuts) → Fin I.numPts × ℕ
  | [] => (u, 0)
  | j :: rest =>
    let p' := I.proj u j
    let res := greedyWalk p' rest
    (res.1, I.dist u p' + res.2)

/-- Empty greedy walk stays at `u` with length `0`. -/
theorem greedyWalk_nil (u : Fin I.numPts) : I.greedyWalk u [] = (u, 0) := by rfl

/-- Step equation for `greedyWalk`. -/
theorem greedyWalk_cons (u : Fin I.numPts) (j : Fin I.numCuts)
    (rest : List (Fin I.numCuts)) :
    I.greedyWalk u (j :: rest) =
      ((I.greedyWalk (I.proj u j) rest).1,
       I.dist u (I.proj u j) + (I.greedyWalk (I.proj u j) rest).2) := by rfl

/-- Open-path length of visiting a list of arbitrary contact points `(j, p)` starting from `u`. -/
def contactWalkLen (u : Fin I.numPts) : List (Fin I.numCuts × Fin I.numPts) → ℕ
  | [] => 0
  | (_, p) :: rest => I.dist u p + contactWalkLen p rest

/-- Endpoint of visiting a list of contact points starting from `u`. -/
def contactWalkEnd (u : Fin I.numPts) : List (Fin I.numCuts × Fin I.numPts) → Fin I.numPts
  | [] => u
  | (_, p) :: rest => contactWalkEnd p rest

/-- Closed-tour length of greedily visiting `cs` from `s` and returning to `s`. -/
def greedyTourLen (cs : List (Fin I.numCuts)) : ℕ :=
  let res := I.greedyWalk I.sIdx cs
  res.2 + I.dist res.1 I.sIdx

/-- Empty greedy tour has length `0`. -/
theorem greedyTourLen_nil : I.greedyTourLen [] = 0 := by
  simp [greedyTourLen, greedyWalk, I.dist_self]

/-- Nonempty greedy tour length equals open walk length plus return distance to `sIdx`. -/
theorem greedyTourLen_eq_add_return (cs : List (Fin I.numCuts)) :
    I.greedyTourLen cs = (I.greedyWalk I.sIdx cs).2 + I.dist (I.greedyWalk I.sIdx cs).1 I.sIdx := by
  rfl

/-- Closed-tour length of visiting arbitrary contact points `cps` from `s` and returning to `s`. -/
def contactTourLen (cps : List (Fin I.numCuts × Fin I.numPts)) : ℕ :=
  I.contactWalkLen I.sIdx cps + I.dist (I.contactWalkEnd I.sIdx cps) I.sIdx

private lemma greedyWalk_append_singleton (u : Fin I.numPts) (cs : List (Fin I.numCuts))
    (j : Fin I.numCuts) :
    let res := I.greedyWalk u cs
    I.greedyWalk u (cs ++ [j]) = (I.proj res.1 j, res.2 + I.dist res.1 (I.proj res.1 j)) := by
  induction cs generalizing u with
  | nil => simp [greedyWalk]
  | cons c rest ih =>
    simp only [List.cons_append, greedyWalk]
    have h := ih (I.proj u c)
    simp only [h, Prod.mk.injEq, true_and]
    omega

/-- **Inductive Greedy Projection Lemma (`main.tex:99`)**: for any starting point `u`, final target
`t`, and list of valid contact points on cuts `cps`, greedily choosing the closest point `proj` at
each cut yields a walk to `t` no longer than the walk through `cps`. -/
theorem greedyWalk_le_contactWalk (u t : Fin I.numPts)
    (cps : List (Fin I.numCuts × Fin I.numPts))
    (hvalid : ∀ e ∈ cps, e.2 ∈ I.cutPts e.1) :
    let res := I.greedyWalk u (cps.map Prod.fst)
    res.2 + I.dist res.1 t ≤ I.contactWalkLen u cps + I.dist (I.contactWalkEnd u cps) t := by
  induction cps generalizing u with
  | nil => simp [greedyWalk, contactWalkLen, contactWalkEnd]
  | cons e rest ih =>
    rcases e with ⟨j, p⟩
    have hp : p ∈ I.cutPts j := hvalid (j, p) List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e'.2 ∈ I.cutPts e'.1 :=
      fun e' he' ↦ hvalid e' (List.mem_cons_of_mem _ he')
    simp only [List.map_cons, greedyWalk, contactWalkLen, contactWalkEnd]
    set p' := I.proj u j
    have hproj_eq : I.dist u p = I.dist u p' + I.dist p' p := I.dist_proj_add u j p hp
    cases rest with
    | nil =>
      simp only [List.map_nil, greedyWalk, contactWalkLen, contactWalkEnd, add_zero]
      have htri : I.dist p' t ≤ I.dist p' p + I.dist p t := I.dist_triangle p' p t
      omega
    | cons e₂ rest' =>
      rcases e₂ with ⟨j₂, p₂⟩
      have hp₂ : p₂ ∈ I.cutPts j₂ := hrest (j₂, p₂) List.mem_cons_self
      have hih := ih p' hrest
      simp only [List.map_cons, contactWalkLen, contactWalkEnd] at hih ⊢
      have htri : I.dist p' p₂ ≤ I.dist p' p + I.dist p p₂ := I.dist_triangle p' p p₂
      omega

/-- Greedily projecting onto each cut in `cps.map Prod.fst` yields a closed tour from `s` to `s`
no longer than visiting the arbitrary contact points `cps`. -/
theorem greedyTourLen_le_contactTourLen (cps : List (Fin I.numCuts × Fin I.numPts))
    (hvalid : ∀ e ∈ cps, e.2 ∈ I.cutPts e.1) :
    I.greedyTourLen (cps.map Prod.fst) ≤ I.contactTourLen cps :=
  I.greedyWalk_le_contactWalk I.sIdx I.sIdx cps hvalid

/-! ### Cut Assignments and $k$-Watchman Objective -/

/-- Ordered list of cuts in `{0, ..., j - 1}` assigned to watchman `i` under an assignment
`assign : Fin j → Fin k`. -/
def assignedCuts {k j : ℕ} (hj : j ≤ I.numCuts) (assign : Fin j → Fin k) (i : Fin k) :
    List (Fin I.numCuts) :=
  ((List.finRange j).filter fun r ↦ assign r == i).map fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.2 hj⟩

private lemma assignedCuts_zero {k : ℕ} (h0 : 0 ≤ I.numCuts) (assign : Fin 0 → Fin k) (i : Fin k) :
    I.assignedCuts h0 assign i = [] := by
  simp [assignedCuts]

private lemma finRange_succ_eq_append (j : ℕ) :
    List.finRange (j + 1) = (List.finRange j).map Fin.castSucc ++ [Fin.last j] := by
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    simp only [List.length_finRange] at hn₁
    by_cases hlt : n < j
    · have hlen : n < (List.map Fin.castSucc (List.finRange j)).length := by
        simp only [List.length_map, List.length_finRange]
        exact hlt
      rw [List.getElem_append_left hlen]
      simp
    · have hne : n = j := by omega
      subst hne
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_finRange]
      rfl

private lemma assignedCuts_succ_eq {k j : ℕ} (hj : j + 1 ≤ I.numCuts)
    (assign : Fin (j + 1) → Fin k) (i : Fin k) :
    let assign' : Fin j → Fin k := fun r ↦ assign r.castSucc
    let cLast : Fin I.numCuts := ⟨j, hj⟩
    I.assignedCuts hj assign i =
      if assign (Fin.last j) = i then
        I.assignedCuts (Nat.le_of_succ_le hj) assign' i ++ [cLast]
      else
        I.assignedCuts (Nat.le_of_succ_le hj) assign' i := by
  dsimp only
  unfold assignedCuts
  rw [finRange_succ_eq_append, List.filter_append, List.map_append]
  have hfilt :
      ((List.finRange j).map Fin.castSucc).filter (fun r ↦ assign r == i) =
        ((List.finRange j).filter (fun r ↦ assign r.castSucc == i)).map Fin.castSucc := by
    rw [List.filter_map]
    rfl
  rw [hfilt, List.map_map]
  have hcomp :
      ((fun r : Fin (j + 1) ↦ (⟨r.1, Nat.lt_of_lt_of_le r.2 hj⟩ : Fin I.numCuts)) ∘
        Fin.castSucc) =
      (fun r : Fin j ↦ (⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_of_succ_le hj)⟩ : Fin I.numCuts)) :=
    rfl
  rw [hcomp]
  by_cases h : assign (Fin.last j) = i
  · simp [h]
  · simp [h]

/-- Endpoint and open-path length of watchman `i` after processing the first `j` cuts under
`assign`. -/
def assignState {k j : ℕ} (hj : j ≤ I.numCuts) (assign : Fin j → Fin k) (i : Fin k) :
    Fin I.numPts × ℕ :=
  I.greedyWalk I.sIdx (I.assignedCuts hj assign i)

/-- Closed-tour length of watchman `i` under a complete assignment `assign : Fin m → Fin k`. -/
def assignTourLen {k : ℕ} (assign : Fin I.numCuts → Fin k) (i : Fin k) : ℕ :=
  I.greedyTourLen (I.assignedCuts le_rfl assign i)

/-- Maximum closed-tour length $\max_i |\gamma_i|$ under a complete cut assignment `assign`. -/
def assignMaxLen {k : ℕ} (assign : Fin I.numCuts → Fin k) : ℕ :=
  Finset.univ.sup fun i : Fin k ↦ I.assignTourLen assign i

/-- Expressing `assignMaxLen` as the supremum of `greedyTourLen` over robots' filtered cut lists. -/
theorem assignMaxLen_eq_sup_greedyTourLen {k : ℕ} (assign : Fin I.numCuts → Fin k) :
    I.assignMaxLen assign =
      Finset.univ.sup fun i : Fin k ↦
        I.greedyTourLen ((List.finRange I.numCuts).filter fun r ↦ assign r == i) := by
  unfold assignMaxLen assignTourLen assignedCuts
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  congr 1
  simp

/-- Minimum possible max-tour length over all $k$-watchman cut assignments (with `0 < k`). -/
def optMaxLen (k : ℕ) (hk : 0 < k) : ℕ :=
  Finset.univ.inf' ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
    (fun assign : Fin I.numCuts → Fin k ↦ I.assignMaxLen assign)

/-- Shortest single-watchman tour length $L$ visiting all `m` essential cuts in order. -/
def singleOptLen : ℕ :=
  I.greedyTourLen (List.finRange I.numCuts)

/-- `singleOptLen` equals `assignMaxLen` of the unique `1`-watchman assignment. -/
theorem singleOptLen_eq_assignMaxLen_one :
    I.singleOptLen = I.assignMaxLen (fun _ : Fin I.numCuts ↦ (0 : Fin 1)) := by
  rw [assignMaxLen_eq_sup_greedyTourLen]
  simp [singleOptLen]

/-- Every cut assignment achieves max-tour length at least `I.optMaxLen k hk`. -/
theorem optMaxLen_le {k : ℕ} (hk : 0 < k) (assign : Fin I.numCuts → Fin k) :
    I.optMaxLen k hk ≤ I.assignMaxLen assign :=
  Finset.inf'_le (f := fun a : Fin I.numCuts → Fin k ↦ I.assignMaxLen a) (Finset.mem_univ assign)

/-- There exists an optimal cut assignment achieving `I.optMaxLen k hk`. -/
theorem exists_opt_assignment {k : ℕ} (hk : 0 < k) :
    ∃ assign : Fin I.numCuts → Fin k, I.assignMaxLen assign = I.optMaxLen k hk := by
  have : Nonempty (Fin I.numCuts → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  obtain ⟨assign, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : Fin I.numCuts → Fin k ↦ I.assignMaxLen a)
  exact ⟨assign, hmin.symm⟩

/-- One watchman following the single optimal route and `k - 1` stationary watchmen gives
$\mathrm{OPT}_k \le L$ (`main.tex:127, 132`, upper bound of `inq:lower_bound`). -/
theorem optMaxLen_le_singleOptLen {k : ℕ} (hk : 0 < k) :
    I.optMaxLen k hk ≤ I.singleOptLen := by
  let assign0 : Fin I.numCuts → Fin k := fun _ ↦ ⟨0, hk⟩
  refine (I.optMaxLen_le hk assign0).trans ?_
  unfold assignMaxLen
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hi : i = ⟨0, hk⟩
  · subst hi
    have hcuts : I.assignedCuts le_rfl assign0 ⟨0, hk⟩ = List.finRange I.numCuts := by
      simp [assignedCuts, assign0]
    simp [assignTourLen, singleOptLen, hcuts]
  · have hcuts : I.assignedCuts le_rfl assign0 i = [] := by
      unfold assignedCuts
      have hne : ∀ r : Fin I.numCuts, (assign0 r == i) = false := by
        intro r; simp [assign0, Ne.symm hi]
      simp [hne]
    simp [assignTourLen, hcuts, greedyTourLen, greedyWalk, I.dist_self]

/-! ### Exact Dynamic Programming Recursion (`main.tex:102-128`, Eq. (1)) -/

/-- A DP state for `k` watchmen with length cap `B`: each watchman `i` holds a current Hanan grid
point `p_i : Fin I.numPts` and accumulated path length `l_i ≤ B`. -/
abbrev DPConfig (k B : ℕ) : Type :=
  Fin k → Fin I.numPts × Fin (B + 1)

/-- The computable dynamic programming table implementing Equation (1) (`eqn:recursion_DP`,
`main.tex:117-121`):
`dpTable k B j hj cfg = true` iff there exists a collection of `k` greedy-projected paths from `s`
collectively visiting cuts `0, ..., j - 1` ending at `(cfg i).1` with exact length `(cfg i).2`. -/
def dpTable (k B : ℕ) : (j : ℕ) → j ≤ I.numCuts → I.DPConfig k B → Bool
  | 0, _, cfg =>
    decide (∀ i : Fin k, cfg i = (I.sIdx, ⟨0, Nat.zero_lt_succ B⟩))
  | j + 1, hj, cfg =>
    let cutJ : Fin I.numCuts := ⟨j, hj⟩
    (List.finRange k).any fun i ↦
      (List.finRange I.numPts).any fun p' ↦
        let p := I.proj p' cutJ
        let d := I.dist p' p
        decide ((cfg i).1 = p ∧ d ≤ (cfg i).2.1) &&
          dpTable k B j (Nat.le_of_succ_le hj)
            (Function.update cfg i (p', ⟨(cfg i).2.1 - d, by omega⟩))

/-- **Exact Soundness and Completeness of the DP Recursion (`main.tex:122-126`)**:
`dpTable k B j hj cfg = true` if and only if there is a cut assignment `assign : Fin j → Fin k`
whose greedy-projected paths match `cfg` on every watchman `i`. -/
theorem dpTable_true_iff_exists_assignment (k B : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ I.numCuts) (cfg : I.DPConfig k B),
      I.dpTable k B j hj cfg = true ↔
        ∃ assign : Fin j → Fin k,
          ∀ i : Fin k, (cfg i).1 = (I.assignState hj assign i).1 ∧
            (cfg i).2.1 = (I.assignState hj assign i).2
  | 0, hj, cfg => by
    simp only [dpTable, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i ↦ ?_⟩
      simp [h i, assignState, I.assignedCuts_zero hj, greedyWalk]
    · rintro ⟨assign, h⟩ i
      have hi := h i
      simp only [assignState, I.assignedCuts_zero hj, greedyWalk] at hi
      exact Prod.ext hi.1 (Fin.ext hi.2)
  | j + 1, hj, cfg => by
    simp only [dpTable, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, p', ⟨hp, hd⟩, hprev⟩
      rw [dpTable_true_iff_exists_assignment k B j (Nat.le_of_succ_le hj)] at hprev
      obtain ⟨assign', hassign'⟩ := hprev
      let assign : Fin (j + 1) → Fin k := Fin.snoc assign' i
      refine ⟨assign, fun r ↦ ?_⟩
      have hcuts := I.assignedCuts_succ_eq hj assign r
      have hcast : (fun x : Fin j ↦ assign x.castSucc) = assign' := by
        funext x; simp [assign]
      have hlast : assign (Fin.last j) = i := by simp [assign]
      rw [hcast, hlast] at hcuts
      by_cases hri : r = i
      · subst hri
        simp only [assignState, hcuts, ↓reduceIte]
        rw [I.greedyWalk_append_singleton]
        have hi' := hassign' r
        simp only [Function.update_self] at hi'
        have hp'eq : (I.assignState (Nat.le_of_succ_le hj) assign' r).1 = p' := hi'.1.symm
        have hl'eq : (I.assignState (Nat.le_of_succ_le hj) assign' r).2 =
            (cfg r).2.1 - I.dist p' (I.proj p' ⟨j, hj⟩) := hi'.2.symm
        simp only [assignState] at hp'eq hl'eq
        rw [hp'eq, hl'eq]
        exact ⟨hp, by omega⟩
      · simp only [assignState, hcuts, Ne.symm hri, ↓reduceIte]
        have hr' := hassign' r
        simp only [Function.update_of_ne hri, assignState] at hr'
        exact hr'
    · rintro ⟨assign, hassign⟩
      let i : Fin k := assign (Fin.last j)
      let assign' : Fin j → Fin k := fun x ↦ assign x.castSucc
      let st' := I.assignState (Nat.le_of_succ_le hj) assign' i
      have hhi := hassign i
      have hcuts_i := I.assignedCuts_succ_eq hj assign i
      have heq_i : assign (Fin.last j) = i := rfl
      simp only [assignState, hcuts_i, heq_i, ↓reduceIte] at hhi
      rw [I.greedyWalk_append_singleton] at hhi
      have hle_d : I.dist st'.1 (I.proj st'.1 ⟨j, hj⟩) ≤ (cfg i).2.1 :=
        hhi.2 ▸ Nat.le_add_left _ _
      refine ⟨i, st'.1, ⟨hhi.1, hle_d⟩, ?_⟩
      rw [dpTable_true_iff_exists_assignment k B j (Nat.le_of_succ_le hj)]
      refine ⟨assign', fun r ↦ ?_⟩
      by_cases hri : r = i
      · subst hri
        simp only [Function.update_self]
        refine ⟨rfl, ?_⟩
        change (cfg i).2.1 - I.dist st'.1 (I.proj st'.1 ⟨j, hj⟩) = st'.2
        rw [hhi.2]
        exact Nat.add_sub_cancel _ _
      · simp only [Function.update_of_ne hri]
        have hr := hassign r
        have hcuts := I.assignedCuts_succ_eq hj assign r
        have hne : assign (Fin.last j) ≠ r := Ne.symm hri
        simpa [assignState, hcuts, hne] using hr

/-- Total closed-tour max-length extracted from a final DP configuration `cfg` by returning each
watchman from `(cfg i).1` back to `s` (`main.tex:121`). -/
def dpConfigCost {k B : ℕ} (cfg : I.DPConfig k B) : ℕ :=
  Finset.univ.sup fun i : Fin k ↦ (cfg i).2.1 + I.dist (cfg i).1 I.sIdx

/-- **Exact Optimality of the DP Algorithm (`main.tex:121-127`)**: whenever the length cap `B` is
at least `I.optMaxLen k hk` (in particular for `B = I.singleOptLen` or `B = n * D`), the minimum
of `dpConfigCost` over all true final states `dpTable k B m le_rfl cfg = true` is attained and
equals `I.optMaxLen k hk`. -/
theorem exactDP_optimal {k B : ℕ} (hk : 0 < k) (hB : I.optMaxLen k hk ≤ B) :
    (∃ cfg : I.DPConfig k B, I.dpTable k B I.numCuts le_rfl cfg = true ∧
      I.dpConfigCost cfg = I.optMaxLen k hk) ∧
    (∀ cfg : I.DPConfig k B, I.dpTable k B I.numCuts le_rfl cfg = true →
      I.optMaxLen k hk ≤ I.dpConfigCost cfg) := by
  constructor
  · obtain ⟨assign, hopt⟩ := I.exists_opt_assignment hk
    have hle : ∀ i : Fin k, (I.assignState le_rfl assign i).2 ≤ B := by
      intro i
      have h1 : (I.assignState le_rfl assign i).2 ≤ I.assignTourLen assign i := by
        simp [assignState, assignTourLen, greedyTourLen]
      have h2 : I.assignTourLen assign i ≤ I.assignMaxLen assign :=
        Finset.le_sup (f := fun j ↦ I.assignTourLen assign j) (Finset.mem_univ i)
      omega
    let cfg : I.DPConfig k B := fun i ↦
      ((I.assignState le_rfl assign i).1, ⟨(I.assignState le_rfl assign i).2,
        Nat.lt_succ_of_le (hle i)⟩)
    refine ⟨cfg, ?_, ?_⟩
    · rw [I.dpTable_true_iff_exists_assignment k B I.numCuts le_rfl cfg]
      exact ⟨assign, fun _ ↦ ⟨rfl, rfl⟩⟩
    · rw [← hopt]
      rfl
  · intro cfg htrue
    rw [I.dpTable_true_iff_exists_assignment k B I.numCuts le_rfl cfg] at htrue
    obtain ⟨assign, hassign⟩ := htrue
    refine (I.optMaxLen_le hk assign).trans ?_
    unfold assignMaxLen dpConfigCost
    refine Finset.sup_le fun i _ ↦ ?_
    obtain ⟨hp, hl⟩ := hassign i
    have htour : I.assignTourLen assign i = (cfg i).2.1 + I.dist (cfg i).1 I.sIdx := by
      simp only [assignTourLen, greedyTourLen, assignState] at hp hl ⊢
      rw [hp, hl]
    rw [htour]
    exact Finset.le_sup (f := fun j ↦ (cfg j).2.1 + I.dist (cfg j).1 I.sIdx) (Finset.mem_univ i)

/-! ### Pseudopolynomial Operation Count Bounds (`main.tex:127`) -/

/-- Total number of table-transition evaluations performed by `dpTable k B` across all `m` cut
layers, all `numPts^k * (B + 1)^k` configurations per layer, and all `k * numPts` transitions per
configuration. -/
def dpTransitionOps (k B : ℕ) : ℕ :=
  I.numCuts * (I.numPts ^ k * (B + 1) ^ k) * (k * I.numPts)

/-- **Tighter Pseudopolynomial Time Bound (`main.tex:127`)**: if `numCuts ≤ n` and `numPts ≤ n^2`,
then `dpTransitionOps k B ≤ k * n^(2*k + 3) * (B + 1)^k` (giving $O(n^{2k+3} L^k)$ when $B = L$).
-/
theorem dpTransitionOps_le_bound {k B n : ℕ} (hm : I.numCuts ≤ n) (hV : I.numPts ≤ n ^ 2) :
    I.dpTransitionOps k B ≤ k * n ^ (2 * k + 3) * (B + 1) ^ k := by
  unfold dpTransitionOps
  have h1 : I.numPts ^ k ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hV k
  have h2 : I.numCuts * (I.numPts ^ k * (B + 1) ^ k) * (k * I.numPts) ≤
      n * ((n ^ 2) ^ k * (B + 1) ^ k) * (k * n ^ 2) := by
    gcongr
  calc I.numCuts * (I.numPts ^ k * (B + 1) ^ k) * (k * I.numPts)
      ≤ n * ((n ^ 2) ^ k * (B + 1) ^ k) * (k * n ^ 2) := h2
    _ = k * n ^ (2 * k + 3) * (B + 1) ^ k := by
        rw [← pow_mul]
        ring

/-- **Edge-Length Pseudopolynomial Time Bound (`main.tex:127`)**: when `B ≤ n * D` and `1 ≤ n`,
`dpTransitionOps k B ≤ k * n^(3*k + 3) * (D + 1)^k` (giving $O(n^{3k+3} D^k)$). -/
theorem dpTransitionOps_le_edgeBound {k B n D : ℕ} (hn : 1 ≤ n) (hm : I.numCuts ≤ n)
    (hV : I.numPts ≤ n ^ 2) (hB : B ≤ n * D) :
    I.dpTransitionOps k B ≤ k * n ^ (3 * k + 3) * (D + 1) ^ k := by
  have hB1 : B + 1 ≤ n * (D + 1) := by nlinarith
  have hpow : (B + 1) ^ k ≤ (n * (D + 1)) ^ k := Nat.pow_le_pow_left hB1 k
  calc I.dpTransitionOps k B
      ≤ k * n ^ (2 * k + 3) * (B + 1) ^ k := I.dpTransitionOps_le_bound hm hV
    _ ≤ k * n ^ (2 * k + 3) * (n * (D + 1)) ^ k := by gcongr
    _ = k * n ^ (3 * k + 3) * (D + 1) ^ k := by
        rw [mul_pow]
        ring

/-! ### Bucketed FPTAS for L1 Anchored $k$-WRP (`main.tex:129-146`) -/

/-- Number of uniform rounding buckets $M = \lceil n k / \varepsilon \rceil$ for the FPTAS
(`main.tex:135`). -/
noncomputable def fptasBuckets (n k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((n * k : ℝ) / ε)

/-- Lower bound `(n * k) / ε ≤ fptasBuckets n k ε`. -/
theorem div_le_fptasBuckets (n k : ℕ) (ε : ℝ) :
    (n * k : ℝ) / ε ≤ (fptasBuckets n k ε : ℝ) :=
  Nat.le_ceil _

/-- Width $\Delta = L / M$ of each rounding bucket. -/
noncomputable def fptasStep (L : ℕ) (n k : ℕ) (ε : ℝ) : ℝ :=
  (L : ℝ) / (fptasBuckets n k ε : ℝ)

/-- Rounded-down integer hop weight $\lfloor \mathrm{dist}(u, v) / \Delta \rfloor$ in units of
$\Delta$ (`main.tex:135`). -/
noncomputable def roundedHop (L n k : ℕ) (ε : ℝ) (u v : Fin I.numPts) : ℕ :=
  Nat.floor ((I.dist u v : ℝ) / fptasStep L n k ε)

/-- Rounded-down open walk length in bucket units along an ordered cut list `cs`. -/
noncomputable def roundedWalkLen (L n k : ℕ) (ε : ℝ) (u : Fin I.numPts) :
    List (Fin I.numCuts) → ℕ
  | [] => 0
  | j :: rest =>
    let p' := I.proj u j
    I.roundedHop L n k ε u p' + roundedWalkLen L n k ε p' rest

/-- Rounded-down closed-tour length $d(\gamma_i)$ in bucket units for a cut list `cs`. -/
noncomputable def roundedTourBuckets (L n k : ℕ) (ε : ℝ) (cs : List (Fin I.numCuts)) : ℕ :=
  I.roundedWalkLen L n k ε I.sIdx cs +
    I.roundedHop L n k ε (I.greedyWalk I.sIdx cs).1 I.sIdx

/-- Rounded-down closed-tour length $d(\gamma_i)$ scaled back to $\mathbb{R}$. -/
noncomputable def roundedTourReal (L n k : ℕ) (ε : ℝ) (cs : List (Fin I.numCuts)) : ℝ :=
  (I.roundedTourBuckets L n k ε cs : ℝ) * fptasStep L n k ε

/-- Maximum rounded-down closed-tour length across `k` watchmen under assignment `assign`. -/
noncomputable def assignMaxRounded {k : ℕ} (L n : ℕ) (ε : ℝ)
    (assign : Fin I.numCuts → Fin k) : ℕ :=
  Finset.univ.sup fun i : Fin k ↦ I.roundedTourBuckets L n k ε (I.assignedCuts le_rfl assign i)

/-- The bucketed DP table on rounded integer weights `roundedHop L n k ε` with bucket cap
`M = fptasBuckets n k ε` (`main.tex:135`). -/
noncomputable def fptasDPTable (L n k : ℕ) (ε : ℝ) :
    (j : ℕ) → j ≤ I.numCuts → I.DPConfig k (fptasBuckets n k ε) → Bool
  | 0, _, cfg =>
    decide (∀ i : Fin k, cfg i = (I.sIdx, ⟨0, Nat.zero_lt_succ _⟩))
  | j + 1, hj, cfg =>
    let cutJ : Fin I.numCuts := ⟨j, hj⟩
    (List.finRange k).any fun i ↦
      (List.finRange I.numPts).any fun p' ↦
        let p := I.proj p' cutJ
        let d := I.roundedHop L n k ε p' p
        decide ((cfg i).1 = p ∧ d ≤ (cfg i).2.1) &&
          fptasDPTable L n k ε j (Nat.le_of_succ_le hj)
            (Function.update cfg i (p', ⟨(cfg i).2.1 - d, by omega⟩))

private lemma roundedWalkLen_append_singleton (L n k : ℕ) (ε : ℝ) (u : Fin I.numPts)
    (cs : List (Fin I.numCuts)) (j : Fin I.numCuts) :
    I.roundedWalkLen L n k ε u (cs ++ [j]) =
      I.roundedWalkLen L n k ε u cs +
        I.roundedHop L n k ε (I.greedyWalk u cs).1 (I.proj (I.greedyWalk u cs).1 j) := by
  induction cs generalizing u with
  | nil => simp [roundedWalkLen, greedyWalk]
  | cons c rest ih =>
    simp only [List.cons_append, roundedWalkLen, greedyWalk]
    rw [ih (I.proj u c), add_assoc]

/-- Exact soundness and completeness of the bucketed FPTAS DP table. -/
theorem fptasDPTable_true_iff (L n k : ℕ) (ε : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ I.numCuts) (cfg : I.DPConfig k (fptasBuckets n k ε)),
      I.fptasDPTable L n k ε j hj cfg = true ↔
        ∃ assign : Fin j → Fin k,
          ∀ i : Fin k, (cfg i).1 = (I.assignState hj assign i).1 ∧
            (cfg i).2.1 = I.roundedWalkLen L n k ε I.sIdx (I.assignedCuts hj assign i)
  | 0, hj, cfg => by
    simp only [fptasDPTable, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i ↦ ?_⟩
      simp [h i, assignState, I.assignedCuts_zero hj, greedyWalk, roundedWalkLen]
    · rintro ⟨assign, h⟩ i
      have hi := h i
      simp only [assignState, I.assignedCuts_zero hj, greedyWalk, roundedWalkLen] at hi
      exact Prod.ext hi.1 (Fin.ext hi.2)
  | j + 1, hj, cfg => by
    simp only [fptasDPTable, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, p', ⟨hp, hd⟩, hprev⟩
      rw [fptasDPTable_true_iff L n k ε j (Nat.le_of_succ_le hj)] at hprev
      obtain ⟨assign', hassign'⟩ := hprev
      let assign : Fin (j + 1) → Fin k := Fin.snoc assign' i
      refine ⟨assign, fun r ↦ ?_⟩
      have hcuts := I.assignedCuts_succ_eq hj assign r
      have hcast : (fun x : Fin j ↦ assign x.castSucc) = assign' := by
        funext x; simp [assign]
      have hlast : assign (Fin.last j) = i := by simp [assign]
      rw [hcast, hlast] at hcuts
      by_cases hri : r = i
      · subst hri
        simp only [assignState, hcuts, ↓reduceIte]
        rw [I.greedyWalk_append_singleton, I.roundedWalkLen_append_singleton]
        have hi' := hassign' r
        simp only [Function.update_self, assignState] at hi'
        rw [← hi'.1, ← hi'.2]
        exact ⟨hp, by omega⟩
      · simp only [assignState, hcuts, Ne.symm hri, ↓reduceIte]
        have hr' := hassign' r
        simp only [Function.update_of_ne hri, assignState] at hr'
        exact hr'
    · rintro ⟨assign, hassign⟩
      let i : Fin k := assign (Fin.last j)
      let assign' : Fin j → Fin k := fun x ↦ assign x.castSucc
      let st' := I.assignState (Nat.le_of_succ_le hj) assign' i
      have hhi := hassign i
      have hcuts_i := I.assignedCuts_succ_eq hj assign i
      have heq_i : assign (Fin.last j) = i := rfl
      simp only [assignState, hcuts_i, heq_i, ↓reduceIte] at hhi
      rw [I.greedyWalk_append_singleton, I.roundedWalkLen_append_singleton] at hhi
      have hle_d : I.roundedHop L n k ε st'.1 (I.proj st'.1 ⟨j, hj⟩) ≤ (cfg i).2.1 :=
        hhi.2 ▸ Nat.le_add_left _ _
      refine ⟨i, st'.1, ⟨hhi.1, hle_d⟩, ?_⟩
      rw [fptasDPTable_true_iff L n k ε j (Nat.le_of_succ_le hj)]
      refine ⟨assign', fun r ↦ ?_⟩
      by_cases hri : r = i
      · subst hri
        simp only [Function.update_self]
        refine ⟨rfl, ?_⟩
        rw [hhi.2]
        exact Nat.add_sub_cancel _ _
      · simp only [Function.update_of_ne hri]
        have hr := hassign r
        have hcuts := I.assignedCuts_succ_eq hj assign r
        have hne : assign (Fin.last j) ≠ r := Ne.symm hri
        simpa [assignState, hcuts, hne] using hr

private lemma roundedHop_mul_step_le {L n k : ℕ} {ε : ℝ} (hstep : 0 < fptasStep L n k ε)
    (u v : Fin I.numPts) :
    (I.roundedHop L n k ε u v : ℝ) * fptasStep L n k ε ≤ (I.dist u v : ℝ) := by
  unfold roundedHop
  have hle : (Nat.floor ((I.dist u v : ℝ) / fptasStep L n k ε) : ℝ) ≤
      (I.dist u v : ℝ) / fptasStep L n k ε :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hstep.le)
  exact (le_div_iff₀ hstep).mp hle

private lemma dist_sub_roundedHop_le {L n k : ℕ} {ε : ℝ} (hstep : 0 < fptasStep L n k ε)
    (u v : Fin I.numPts) :
    (I.dist u v : ℝ) - (I.roundedHop L n k ε u v : ℝ) * fptasStep L n k ε ≤
      fptasStep L n k ε := by
  unfold roundedHop
  have hlt : (I.dist u v : ℝ) / fptasStep L n k ε <
      (Nat.floor ((I.dist u v : ℝ) / fptasStep L n k ε) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : (I.dist u v : ℝ) <
      ((Nat.floor ((I.dist u v : ℝ) / fptasStep L n k ε) : ℝ) + 1) * fptasStep L n k ε :=
    (div_lt_iff₀ hstep).mp hlt
  linarith

private lemma roundedWalkLen_bounds {L n k : ℕ} {ε : ℝ} (hstep : 0 < fptasStep L n k ε)
    (u : Fin I.numPts) (cs : List (Fin I.numCuts)) :
    (I.roundedWalkLen L n k ε u cs : ℝ) * fptasStep L n k ε ≤ ((I.greedyWalk u cs).2 : ℝ) ∧
    ((I.greedyWalk u cs).2 : ℝ) - (I.roundedWalkLen L n k ε u cs : ℝ) * fptasStep L n k ε ≤
      (cs.length : ℝ) * fptasStep L n k ε := by
  induction cs generalizing u with
  | nil => simp [roundedWalkLen, greedyWalk]
  | cons j rest ih =>
    simp only [roundedWalkLen, greedyWalk, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := I.roundedHop_mul_step_le hstep u (I.proj u j)
    have h2 := I.dist_sub_roundedHop_le hstep u (I.proj u j)
    obtain ⟨ih1, ih2⟩ := ih (I.proj u j)
    constructor <;> nlinarith

/-- Rounding down preserves an upper bound (`main.tex:137`, first inequality of `inq:definition`)
and loses at most `(cs.length + 1) * Δ` (`main.tex:139-142`, `inq:rounding`). -/
theorem roundedTourReal_bounds {L n k : ℕ} {ε : ℝ} (hstep : 0 < fptasStep L n k ε)
    (cs : List (Fin I.numCuts)) :
    I.roundedTourReal L n k ε cs ≤ (I.greedyTourLen cs : ℝ) ∧
    (I.greedyTourLen cs : ℝ) - I.roundedTourReal L n k ε cs ≤
      ((cs.length + 1 : ℕ) : ℝ) * fptasStep L n k ε := by
  unfold roundedTourReal roundedTourBuckets greedyTourLen
  obtain ⟨h1, h2⟩ := I.roundedWalkLen_bounds hstep I.sIdx cs
  have h3 := I.roundedHop_mul_step_le hstep (I.greedyWalk I.sIdx cs).1 I.sIdx
  have h4 := I.dist_sub_roundedHop_le hstep (I.greedyWalk I.sIdx cs).1 I.sIdx
  push_cast
  constructor <;> linarith

/-- **FPTAS Approximation Theorem for Anchored Orthogonal $k$-WRP (`main.tex:129-146`)**:
Let `L` satisfy the watchman lower bound `L / k ≤ OPT_k` (`inq:lower_bound`) and upper bound
`OPT_k ≤ L` (with `0 < L`, `0 < k`, `0 < ε`, and `numCuts + 1 ≤ n`). Let `assign'` be an optimal
assignment for the rounded DP (`assignMaxRounded L n ε assign' ≤ assignMaxRounded L n ε assign`
for all `assign`). Then:
1. `(assignMaxLen assign' : ℝ) ≤ (1 + ε) * (optMaxLen k hk : ℝ)`,
2. Every optimal unrounded assignment is feasible inside the bucket cap `M = ⌈n k / ε⌉` of
   `fptasDPTable`, and
3. The bucketed DP transition count is `≤ k * n^(2*k + 3) * (⌈n k / ε⌉ + 1)^k`. -/
theorem fptasDP_approx_and_bound {L n k : ℕ} {ε : ℝ}
    (hk : 0 < k) (hn : I.numCuts + 1 ≤ n) (hLpos : 0 < L) (hε : 0 < ε)
    (hlower : (L : ℝ) ≤ (k : ℝ) * (I.optMaxLen k hk : ℝ))
    (hupper : I.optMaxLen k hk ≤ L)
    (assign' : Fin I.numCuts → Fin k)
    (hopt' : ∀ assign : Fin I.numCuts → Fin k,
      I.assignMaxRounded L n ε assign' ≤ I.assignMaxRounded L n ε assign) :
    (I.assignMaxLen assign' : ℝ) ≤ (1 + ε) * (I.optMaxLen k hk : ℝ) ∧
    (∃ cfg : I.DPConfig k (fptasBuckets n k ε),
      I.fptasDPTable L n k ε I.numCuts le_rfl cfg = true ∧
      ∀ i : Fin k, (cfg i).1 = (I.assignState le_rfl assign' i).1 ∧
        (cfg i).2.1 = I.roundedWalkLen L n k ε I.sIdx (I.assignedCuts le_rfl assign' i)) := by
  have hn_pos : 0 < n := by omega
  have hnk_pos : (0 : ℝ) < (n * k : ℝ) := by positivity
  have hM_ge : (n * k : ℝ) / ε ≤ (fptasBuckets n k ε : ℝ) := Nat.le_ceil _
  have hM_pos : (0 : ℝ) < (fptasBuckets n k ε : ℝ) := lt_of_lt_of_le (div_pos hnk_pos hε) hM_ge
  have hstep_pos : 0 < fptasStep L n k ε := div_pos (Nat.cast_pos.mpr hLpos) hM_pos
  have hstep_le : fptasStep L n k ε ≤ ε * (L : ℝ) / (n * k : ℝ) := by
    unfold fptasStep
    rw [div_le_div_iff₀ hM_pos hnk_pos]
    have hmul : (n * k : ℝ) ≤ (fptasBuckets n k ε : ℝ) * ε := (div_le_iff₀ hε).mp hM_ge
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  obtain ⟨assignOpt, hassignOpt⟩ := I.exists_opt_assignment hk
  have h_def_ineq :
      (I.assignMaxRounded L n ε assign' : ℝ) * fptasStep L n k ε ≤ (I.optMaxLen k hk : ℝ) := by
    have h1 : (I.assignMaxRounded L n ε assign' : ℝ) ≤
        (I.assignMaxRounded L n ε assignOpt : ℝ) := by
      exact_mod_cast hopt' assignOpt
    have h2 : (I.assignMaxRounded L n ε assignOpt : ℝ) * fptasStep L n k ε ≤
        (I.assignMaxLen assignOpt : ℝ) := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin k)))
        Finset.univ_nonempty
        (fun j ↦ I.roundedTourBuckets L n k ε (I.assignedCuts le_rfl assignOpt j))
      change ((Finset.univ.sup fun j ↦ I.roundedTourBuckets L n k ε
        (I.assignedCuts le_rfl assignOpt j) : ℕ) : ℝ) * fptasStep L n k ε ≤ _
      rw [hi]
      have hrb := (I.roundedTourReal_bounds hstep_pos (I.assignedCuts le_rfl assignOpt i)).1
      have hsup : I.assignTourLen assignOpt i ≤ I.assignMaxLen assignOpt :=
        Finset.le_sup (f := fun j ↦ I.assignTourLen assignOpt j) (Finset.mem_univ i)
      have hsupR : (I.assignTourLen assignOpt i : ℝ) ≤ (I.assignMaxLen assignOpt : ℝ) := by
        exact_mod_cast hsup
      exact hrb.trans hsupR
    rw [hassignOpt] at h2
    exact (mul_le_mul_of_nonneg_right h1 hstep_pos.le).trans h2
  have h_approx : (I.assignMaxLen assign' : ℝ) ≤ (1 + ε) * (I.optMaxLen k hk : ℝ) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin k)))
      Finset.univ_nonempty (fun j ↦ I.assignTourLen assign' j)
    unfold assignMaxLen
    rw [hi]
    have hlen_cuts : (I.assignedCuts le_rfl assign' i).length ≤ I.numCuts := by
      unfold assignedCuts
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hcs_le_n : ((I.assignedCuts le_rfl assign' i).length + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : (I.assignedCuts le_rfl assign' i).length + 1 ≤ n)
    have hround := (I.roundedTourReal_bounds hstep_pos (I.assignedCuts le_rfl assign' i)).2
    have hrb_le_max :
        I.roundedTourReal L n k ε (I.assignedCuts le_rfl assign' i) ≤
          (I.assignMaxRounded L n ε assign' : ℝ) * fptasStep L n k ε := by
      unfold roundedTourReal assignMaxRounded
      refine mul_le_mul_of_nonneg_right ?_ hstep_pos.le
      exact_mod_cast Finset.le_sup
        (f := fun j ↦ I.roundedTourBuckets L n k ε (I.assignedCuts le_rfl assign' j))
        (Finset.mem_univ i)
    have herr :
        ((I.assignedCuts le_rfl assign' i).length + 1 : ℝ) * fptasStep L n k ε ≤
          ε * (I.optMaxLen k hk : ℝ) := by
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      calc ((I.assignedCuts le_rfl assign' i).length + 1 : ℝ) * fptasStep L n k ε
          ≤ (n : ℝ) * fptasStep L n k ε := mul_le_mul_of_nonneg_right hcs_le_n hstep_pos.le
        _ ≤ (n : ℝ) * (ε * (L : ℝ) / (n * k : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep_le hn_posR.le
        _ = ε * ((L : ℝ) / (k : ℝ)) := by field_simp
        _ ≤ ε * (I.optMaxLen k hk : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            exact (div_le_iff₀ hk_posR).mpr (by linarith)
    push_cast at hround
    change (I.greedyTourLen (I.assignedCuts le_rfl assign' i) : ℝ) ≤ _
    linarith
  have h_feas :
      ∃ cfg : I.DPConfig k (fptasBuckets n k ε),
        I.fptasDPTable L n k ε I.numCuts le_rfl cfg = true ∧
        ∀ i : Fin k, (cfg i).1 = (I.assignState le_rfl assign' i).1 ∧
          (cfg i).2.1 = I.roundedWalkLen L n k ε I.sIdx (I.assignedCuts le_rfl assign' i) := by
    have hM_bound : ∀ i : Fin k,
        I.roundedWalkLen L n k ε I.sIdx (I.assignedCuts le_rfl assign' i) ≤ fptasBuckets n k ε := by
      intro i
      have h1 : I.roundedWalkLen L n k ε I.sIdx (I.assignedCuts le_rfl assign' i) ≤
          I.roundedTourBuckets L n k ε (I.assignedCuts le_rfl assign' i) := Nat.le_add_right _ _
      have h2 : I.roundedTourBuckets L n k ε (I.assignedCuts le_rfl assign' i) ≤
          I.assignMaxRounded L n ε assign' :=
        Finset.le_sup
          (f := fun j ↦ I.roundedTourBuckets L n k ε (I.assignedCuts le_rfl assign' j))
          (Finset.mem_univ i)
      have hupperR : (I.optMaxLen k hk : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hupper
      have h3 : (I.assignMaxRounded L n ε assign' : ℝ) * fptasStep L n k ε ≤ (L : ℝ) :=
        h_def_ineq.trans hupperR
      have h4 : (I.assignMaxRounded L n ε assign' : ℝ) ≤ (fptasBuckets n k ε : ℝ) := by
        unfold fptasStep at h3
        have hmul := (mul_le_mul_iff_left₀ hM_pos).mpr h3
        have hsimp : (I.assignMaxRounded L n ε assign' : ℝ) *
            ((L : ℝ) / (fptasBuckets n k ε : ℝ)) * (fptasBuckets n k ε : ℝ) =
            (I.assignMaxRounded L n ε assign' : ℝ) * (L : ℝ) := by
          field_simp
        rw [hsimp, mul_comm (L : ℝ)] at hmul
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
        exact le_of_mul_le_mul_right hmul hLposR
      have h4nat : I.assignMaxRounded L n ε assign' ≤ fptasBuckets n k ε := by
        exact_mod_cast h4
      omega
    let cfg : I.DPConfig k (fptasBuckets n k ε) := fun i ↦
      ((I.assignState le_rfl assign' i).1,
        ⟨I.roundedWalkLen L n k ε I.sIdx (I.assignedCuts le_rfl assign' i),
          Nat.lt_succ_of_le (hM_bound i)⟩)
    refine ⟨cfg, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    rw [I.fptasDPTable_true_iff L n k ε I.numCuts le_rfl cfg]
    exact ⟨assign', fun _ ↦ ⟨rfl, rfl⟩⟩
  exact ⟨h_approx, h_feas⟩

/-- **FPTAS Transition Count Bound (`main.tex:145`)**: the bucketed DP executes at most
`k * n^(2*k + 3) * (⌈n k / ε⌉ + 1)^k` transitions (`O(n^(2k+3) (n k / ε)^k)`). -/
theorem fptasDP_ops_bound {n k : ℕ} {ε : ℝ} (hm : I.numCuts ≤ n) (hV : I.numPts ≤ n ^ 2) :
    I.dpTransitionOps k (fptasBuckets n k ε) ≤
      k * n ^ (2 * k + 3) * (fptasBuckets n k ε + 1) ^ k :=
  I.dpTransitionOps_le_bound hm hV

/-! ### All-Pairs Shortest Paths Precomputation via `Cslib.Query.floydWarshall` -/

/-- Exact arithmetic query count of precomputing All-Pairs Shortest Paths on a `G`-vertex Hanan
grid graph via `Cslib.Query.floydWarshall` (`main.tex:127`). -/
theorem hananAPSP_query_cost {G : ℕ}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery (MinTropical (WithTop ℕ)) ι → ι)
    (cAdd cMul : ℕ) (W : Matrix (Fin G) (Fin G) (MinTropical (WithTop ℕ))) :
    (Cslib.Query.floydWarshall G W).cost oracle (Cslib.Query.ArithQuery.weight cAdd cMul) =
      G ^ 3 * (cAdd + cMul) :=
  Cslib.Query.cost_floydWarshall oracle cAdd cMul G W

/-- Correctness of precomputing Hanan-grid shortest distances via `Cslib.Query.floydWarshall` for
any nonnegative edge-weight matrix `W`. -/
theorem hananAPSP_correct {G : ℕ}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery (MinTropical (WithTop ℕ)) ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b) (hmul : ∀ a b, oracle (.mul a b) = a * b)
    (W : Matrix (Fin G) (Fin G) (MinTropical (WithTop ℕ)))
    (hW : Cslib.Algorithms.ShortestPaths.NoNegCycle W) :
    Cslib.Algorithms.ShortestPaths.IsShortestDistances W
      ((Cslib.Query.floydWarshall G W).eval oracle) :=
  Cslib.Query.isShortestDistances_floydWarshall oracle hadd hmul hW

end HananCutInstance

end Papers.arxiv_2405_21034

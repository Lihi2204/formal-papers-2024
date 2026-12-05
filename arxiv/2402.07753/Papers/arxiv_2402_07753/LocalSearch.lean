module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fonseca Faraj, Ernestine Großmann,
   Felix Joos, Thomas Möller, Christian Schulz, "Engineering Weighted Connectivity Augmentation
   Algorithms", arXiv:2402.07753, https://arxiv.org/abs/2402.07753. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07753.LinearTimeCheck

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Search `LS(k)` and Theorem 4

This module formalizes Section 4.3 (Algorithm 3 `LS(k)` and Theorem 4 `thm:ls`,
`main.tex`, lines 420–459 and 557–566) of Faraj, Großmann, Joos,
Möller, and Schulz, *Engineering Weighted Connectivity Augmentation Algorithms*
(`arXiv:2402.07753`):

- Alternating-path swap candidates `IsAlternatingPath`, `IsSwapCandidate`, and
  `swapCandidatesFinset`, together with the exact combinatorial candidate-count bound
  `card_swapCandidates_le` (`main.tex:565`):
  `|X| = O(|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉))`.
- Per-swap `O(|V_c|)` validity checking `swapValidCheck` via `twoRoundCactusFlow` + `resSearch`
  (`swapValidCheck_correct`, `swapValidCheck_steps_le`, `main.tex:559`).
- Multi-forest link-set reduction `reduceLinkSet` (`main.tex:451`) using `Kruskal.kruskalGraph`.
- Executable Algorithm 3 (`lsRun`, implementing the intended update `S' ← swap(S', L_in, L_out)`
  at `main.tex:438`) with unconditional termination, validity preservation, cost monotonicity,
  local optimality, and parameterized step bound `lsRun_spec`.
- Compiling counterexample `ls_recomputations_exceed_card_verts` on the 5-vertex cycle cactus
  `C_5` (`|V_c| = 5`, `k_conn = 2`) with distinct positive weights and `t = 2` disjoint MSTs,
  proving that every tie-breaking execution of `LS(3)` performs `6 > 5 = |V_c|` re-computations
  of `X` (disproving the intermediate proof claim *"at most `|V_c|` re-computations of `X`"* at
  `main.tex:564`).
- Sharp repairs of Theorem 4 (`thm:ls`) via `Cslib.CostIsBigO`:
  - Parameterized general-weight complexity `ls_general_costIsBigO` and
    `ls_boundedSwaps_costIsBigO` (recovering Theorem 4 whenever the swap count is `O(|V_c|)`).
  - Unconditional unit-weight (uniform positive cost, as in Figure 2) Theorem 4
    `ls_unitCost_costIsBigO`, together with the explicit `LS(3)` and `LS(5)` corollaries
    `ls3_unitCost_costIsBigO` and `ls5_unitCost_costIsBigO` (`main.tex:559`).
-/

namespace Papers.arxiv_2402_07753

open Cslib.WeightedCut Cslib.Algorithms.Lean.MaxFlow

public section

/-! ### Alternating Paths and Swap Candidates (`main.tex:453-458`) -/

section AlternatingPaths

variable {V : Type*}

/-- Consecutive undirected edges traversed by a vertex sequence `p : List V`. -/
@[expose] def pathEdges : List V → List (Sym2 V)
  | u :: v :: rest => s(u, v) :: pathEdges (v :: rest)
  | _ => []

/-- Length of `pathEdges p` is `p.length - 1`. -/
theorem pathEdges_length (p : List V) : (pathEdges p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v tl =>
      simp only [pathEdges, List.length_cons] at ih ⊢
      omega

/-- Every edge of `pathEdges p` has both endpoints in `p`. -/
theorem mem_of_mem_pathEdges {p : List V} {e : Sym2 V} (he : e ∈ pathEdges p) {x : V}
    (hx : x ∈ e) : x ∈ p := by
  induction p with
  | nil => simp [pathEdges] at he
  | cons u rest ih =>
    cases rest with
    | nil => simp [pathEdges] at he
    | cons v tl =>
      simp only [pathEdges, List.mem_cons] at he
      rcases he with rfl | htail
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem u List.mem_cons_self
      · exact List.mem_cons_of_mem u (ih htail)

/-- If `p` is duplicate-free, then `pathEdges p` has no duplicate edges. -/
theorem nodup_pathEdges {p : List V} (hnd : p.Nodup) : (pathEdges p).Nodup := by
  induction p with
  | nil => simp [pathEdges]
  | cons u rest ih =>
    cases rest with
    | nil => simp [pathEdges]
    | cons v tl =>
      rw [List.nodup_cons] at hnd
      simp only [pathEdges, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      have hu : u ∈ v :: tl := mem_of_mem_pathEdges hmem (Sym2.mem_mk_left u v)
      exact hnd.1 hu

/-- Unfolding `pathEdges` on a list of at least two vertices. -/
theorem pathEdges_cons_cons (u v : V) (rest : List V) :
    pathEdges (u :: v :: rest) = s(u, v) :: pathEdges (v :: rest) := by
  rfl

/-- `pathEdges` of a single-vertex list is empty. -/
theorem pathEdges_singleton (u : V) : pathEdges [u] = [] := by
  rfl

variable [DecidableEq V]

/-- Predicate asserting that an edge list alternates between `S` (when the flag is `true`) and
`L' \ S` (when the flag is `false`). -/
def IsAltEdgeSeq (L' S : Finset (Sym2 V)) : Bool → List (Sym2 V) → Prop
  | _, [] => True
  | true, e :: es => e ∈ S ∧ IsAltEdgeSeq L' S false es
  | false, e :: es => e ∈ L' \ S ∧ IsAltEdgeSeq L' S true es

/-- Base case of `IsAltEdgeSeq`: the empty edge list alternates vacuously. -/
theorem isAltEdgeSeq_nil (L' S : Finset (Sym2 V)) (b : Bool) :
    IsAltEdgeSeq L' S b [] := by
  cases b <;> trivial

/-- Step characterization of `IsAltEdgeSeq`. -/
theorem isAltEdgeSeq_cons (L' S : Finset (Sym2 V)) (b : Bool) (e : Sym2 V)
    (es : List (Sym2 V)) :
    IsAltEdgeSeq L' S b (e :: es) ↔
      e ∈ (if b then S else L' \ S) ∧ IsAltEdgeSeq L' S (!b) es := by
  cases b <;> simp [IsAltEdgeSeq]

/-- Every edge in an alternating edge sequence lies in `L' ∪ S`. -/
theorem mem_union_of_isAltEdgeSeq {L' S : Finset (Sym2 V)} {b : Bool} {es : List (Sym2 V)}
    (h : IsAltEdgeSeq L' S b es) {e : Sym2 V} (he : e ∈ es) : e ∈ L' ∪ S := by
  induction es generalizing b with
  | nil => simp at he
  | cons x xs ih =>
    rw [isAltEdgeSeq_cons] at h
    rcases List.mem_cons.mp he with rfl | hxs
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff] at h
        exact Finset.mem_union_left S h.1.1
      · simp only [↓reduceIte] at h
        exact Finset.mem_union_right L' h.1
    · exact ih h.2 hxs

/-- An alternating simple path of length `1 ≤ ℓ ≤ k` between `L' \ S` and `S` (`main.tex:455`). -/
structure IsAlternatingPath (L' S : Finset (Sym2 V)) (k : ℕ) (p : List V) : Prop where
  /-- The path visits each vertex at most once. -/
  nodup : p.Nodup
  /-- The path contains at least one edge. -/
  len_pos : 1 ≤ (pathEdges p).length
  /-- The path contains at most `k` edges. -/
  len_le : (pathEdges p).length ≤ k
  /-- Edges alternate between `S` and `L' \ S`. -/
  alt : ∃ b : Bool, IsAltEdgeSeq L' S b (pathEdges p)

/-- Incoming links `L_in` of an alternating path `p` (edges not currently in `S`). -/
@[expose] def swapIn (S : Finset (Sym2 V)) (p : List V) : Finset (Sym2 V) :=
  (pathEdges p).toFinset.filter (· ∉ S)

/-- Outgoing links `L_out` of an alternating path `p` (edges currently in `S`). -/
@[expose] def swapOut (S : Finset (Sym2 V)) (p : List V) : Finset (Sym2 V) :=
  (pathEdges p).toFinset.filter (· ∈ S)

/-- Membership characterization of `swapOut`. -/
theorem mem_swapOut_iff (S : Finset (Sym2 V)) (p : List V) (e : Sym2 V) :
    e ∈ swapOut S p ↔ e ∈ pathEdges p ∧ e ∈ S := by
  simp [swapOut]

/-- Apply a swap `(Lin, Lout)` to a solution `S`: `S' = (S \ Lout) ∪ Lin` (`main.tex:453`). -/
@[expose] def applySwap (S Lin Lout : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (S \ Lout) ∪ Lin

/-- `swapIn S p` is contained in `L' \ S` for every alternating path `p`. -/
theorem swapIn_subset {L' S : Finset (Sym2 V)} {k : ℕ} {p : List V}
    (hp : IsAlternatingPath L' S k p) : swapIn S p ⊆ L' \ S := by
  intro e he
  simp only [swapIn, Finset.mem_filter, List.mem_toFinset] at he
  obtain ⟨b, hb⟩ := hp.alt
  have hu := mem_union_of_isAltEdgeSeq hb he.1
  rw [Finset.mem_sdiff]
  refine ⟨?_, he.2⟩
  rcases Finset.mem_union.mp hu with hL | hS
  · exact hL
  · exact absurd hS he.2

/-- `swapOut S p` is contained in `S`. -/
theorem swapOut_subset (S : Finset (Sym2 V)) (p : List V) : swapOut S p ⊆ S := by
  intro e he
  simp only [swapOut, Finset.mem_filter] at he
  exact he.2

/-- `swapIn S p` and `S` are disjoint. -/
theorem disjoint_swapIn_self (S : Finset (Sym2 V)) (p : List V) : Disjoint (swapIn S p) S := by
  rw [Finset.disjoint_left]
  intro e he
  simp only [swapIn, Finset.mem_filter] at he
  exact he.2

/-- Total number of swapped links equals the path edge length. -/
theorem card_swapIn_add_card_swapOut {p : List V} (S : Finset (Sym2 V)) (hnd : p.Nodup) :
    (swapIn S p).card + (swapOut S p).card = (pathEdges p).length := by
  unfold swapIn swapOut
  have hdisj : Disjoint ((pathEdges p).toFinset.filter (· ∉ S))
      ((pathEdges p).toFinset.filter (· ∈ S)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  have hunion : ((pathEdges p).toFinset.filter (· ∉ S)) ∪
      ((pathEdges p).toFinset.filter (· ∈ S)) = (pathEdges p).toFinset := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : e ∈ S <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    List.toFinset_card_of_nodup (nodup_pathEdges hnd)]

/-- Cost change `c(Lin) - c(Lout)` of a swap `(Lin, Lout)` (`main.tex:456`). -/
def swapCostDiff (cost : Sym2 V → ℝ) (Lin Lout : Finset (Sym2 V)) : ℝ :=
  setCost cost Lin - setCost cost Lout

omit [DecidableEq V] in
/-- Evaluation formula for `swapCostDiff`. -/
theorem swapCostDiff_eq (cost : Sym2 V → ℝ) (Lin Lout : Finset (Sym2 V)) :
    swapCostDiff cost Lin Lout = setCost cost Lin - setCost cost Lout := by
  rfl

/-- Strict cost-improvement condition `c(Lin) - c(Lout) < 0` (`main.tex:456`). -/
def IsImprovingSwap (cost : Sym2 V → ℝ) (Lin Lout : Finset (Sym2 V)) : Prop :=
  swapCostDiff cost Lin Lout < 0

omit [DecidableEq V] in
/-- Characterization of `IsImprovingSwap`. -/
theorem isImprovingSwap_iff (cost : Sym2 V → ℝ) (Lin Lout : Finset (Sym2 V)) :
    IsImprovingSwap cost Lin Lout ↔ setCost cost Lin < setCost cost Lout := by
  unfold IsImprovingSwap swapCostDiff
  exact sub_neg

/-- Cost update formula `c((S \ Lout) ∪ Lin) = c(S) + (c(Lin) - c(Lout))`. -/
theorem setCost_applySwap (cost : Sym2 V → ℝ) {S Lin Lout : Finset (Sym2 V)}
    (hLout : Lout ⊆ S) (hdisj : Disjoint Lin S) :
    setCost cost (applySwap S Lin Lout) = setCost cost S + swapCostDiff cost Lin Lout := by
  unfold applySwap swapCostDiff
  rw [setCost_eq_sum, setCost_eq_sum, setCost_eq_sum, setCost_eq_sum]
  have hdisj' : Disjoint (S \ Lout) Lin :=
    Disjoint.symm (Disjoint.mono_right Finset.sdiff_subset hdisj)
  rw [Finset.sum_union hdisj', Finset.sum_sdiff_eq_sub hLout]
  ring

/-- Non-triviality condition (`main.tex:457`): for every endpoint `v` of an edge in `Lout`, the
singleton `{v}` is not a minimum cut after applying the swap. -/
def IsNonTrivialSwap [Fintype V] (C : SimpleGraph V) (k_conn : ℕ)
    (S Lin Lout : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ Lout, ∀ v ∈ e,
    2 * k_conn < cutWeight (addLinkWeights (cactusWeightDoubled C k_conn)
      (applySwap S Lin Lout) 2) {v}

/-- Every valid WCAP swap automatically satisfies the non-triviality condition. -/
theorem isNonTrivialSwap_of_isValidWCAP [Fintype V] (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} (hC : IsCactus C) (k_conn : ℕ) {Lc S Lin Lout : Finset (Sym2 V)}
    (hval : IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S Lin Lout) 2) :
    IsNonTrivialSwap C k_conn S Lin Lout := by
  intro e _ v _
  have hne : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
  have hnu : ({v} : Finset V) ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ] at hcard
    omega
  have hge := minCut_le_cutWeight (addLinkWeights (cactusWeightDoubled C k_conn)
    (applySwap S Lin Lout) 2) ⟨hne, hnu⟩
  have hgt := hval.minCut_lt
  rw [minCut_cactusWeightDoubled hC hVc k_conn] at hgt
  omega

/-- Full swap-candidate specification for `getSwapCandidates` (`main.tex:453-458`). -/
structure IsSwapCandidate [Fintype V] (C : SimpleGraph V) (k_conn : ℕ)
    (L' S : Finset (Sym2 V)) (cost : Sym2 V → ℝ) (k : ℕ)
    (Lin Lout : Finset (Sym2 V)) : Prop where
  /-- Generated by an alternating simple path of length `1 ≤ ℓ ≤ k`. -/
  exists_path : ∃ p : List V, IsAlternatingPath L' S k p ∧ swapIn S p = Lin ∧ swapOut S p = Lout
  /-- Strictly decreases total cost. -/
  improving : IsImprovingSwap cost Lin Lout
  /-- Satisfies the singleton non-triviality pruning test. -/
  nonTrivial : IsNonTrivialSwap C k_conn S Lin Lout

/-- Under nonnegative link costs on `L'`, every swap candidate removes at least one link
(`Lout.Nonempty`). -/
theorem IsSwapCandidate.out_nonempty [Fintype V] {C : SimpleGraph V} {k_conn : ℕ}
    {L' S : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k : ℕ} {Lin Lout : Finset (Sym2 V)}
    (hcost : ∀ l ∈ L', 0 ≤ cost l)
    (hc : IsSwapCandidate C k_conn L' S cost k Lin Lout) : Lout.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨p, hp, rfl, hOut⟩ := hc.exists_path
  have hLin_sub : swapIn S p ⊆ L' := (swapIn_subset hp).trans Finset.sdiff_subset
  have hnonneg : 0 ≤ setCost cost (swapIn S p) := by
    rw [setCost_eq_sum]
    exact Finset.sum_nonneg fun e he => hcost e (hLin_sub he)
  have himp : setCost cost (swapIn S p) - setCost cost Lout < 0 := hc.improving
  rw [hemp] at himp
  rw [setCost_eq_sum cost ∅, Finset.sum_empty] at himp
  linarith

end AlternatingPaths

/-! ### Exact Combinatorial Bound on `|X|` (`main.tex:565`) -/

section CandidateCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edges `(u, v)` corresponding to undirected edges in `S`. -/
def dirEdges (S : Finset (Sym2 V)) : Finset (V × V) :=
  Finset.univ.filter fun uv => s(uv.1, uv.2) ∈ S

/-- Neighbor set of vertex `v` in an undirected link set `E`. -/
def linkNeighbors (E : Finset (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter fun w => s(v, w) ∈ E

/-- Maximum degree `Δ` of the multigraph/simple-link graph `(V, E)` (`main.tex:565`). -/
def maxLinkDegree (E : Finset (Sym2 V)) : ℕ :=
  Finset.univ.sup fun v => (linkNeighbors E v).card

/-- Every vertex has at most `maxLinkDegree E` neighbors in `E`. -/
theorem card_linkNeighbors_le_maxLinkDegree (E : Finset (Sym2 V)) (v : V) :
    (linkNeighbors E v).card ≤ maxLinkDegree E :=
  Finset.le_sup (f := fun x => (linkNeighbors E x).card) (Finset.mem_univ v)

/-- Monotonicity of `maxLinkDegree` under edge-set inclusion. -/
theorem maxLinkDegree_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    maxLinkDegree E₁ ≤ maxLinkDegree E₂ := by
  unfold maxLinkDegree
  apply Finset.sup_le
  intro v _
  have hsub : linkNeighbors E₁ v ⊆ linkNeighbors E₂ v := by
    intro w hw
    simp only [linkNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact h hw
  exact (Finset.card_le_card hsub).trans (card_linkNeighbors_le_maxLinkDegree E₂ v)

/-- Each undirected edge contributes at most two directed orientations. -/
theorem card_dirEdges_le (S : Finset (Sym2 V)) : (dirEdges S).card ≤ 2 * S.card := by
  classical
  have hsub : dirEdges S ⊆ S.biUnion fun e => {(e.out.1, e.out.2), (e.out.2, e.out.1)} := by
    intro uv huv
    simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    rw [Finset.mem_biUnion]
    refine ⟨s(uv.1, uv.2), huv, ?_⟩
    have hpair : s((s(uv.1, uv.2) : Sym2 V).out.1, (s(uv.1, uv.2) : Sym2 V).out.2) =
        s(uv.1, uv.2) := Quot.out_eq s(uv.1, uv.2)
    rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [Prod.ext_iff, h1, h2]
    · simp [Prod.ext_iff, h1, h2]
  calc
    (dirEdges S).card
        ≤ (S.biUnion fun e => {(e.out.1, e.out.2), (e.out.2, e.out.1)}).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ e ∈ S, ({(e.out.1, e.out.2), (e.out.2, e.out.1)} : Finset (V × V)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- Finite set of all simple alternating paths of exact edge length `ℓ` starting in `S`
(`b = true`) or `L' \ S` (`b = false`). -/
def altPathsOfLen (L' S : Finset (Sym2 V)) : Bool → ℕ → Finset (List V)
  | _, 0 => Finset.univ.image fun v => [v]
  | b, ℓ + 1 =>
    (altPathsOfLen L' S (!b) ℓ).biUnion fun rest =>
      match rest with
      | [] => ∅
      | w :: _ =>
        ((Finset.univ : Finset V).filter fun v =>
          v ∉ rest ∧ s(v, w) ∈ (if b then S else L' \ S)).image fun v => v :: rest

/-- Exact membership characterization of `altPathsOfLen`. -/
theorem mem_altPathsOfLen (L' S : Finset (Sym2 V)) :
    ∀ (ℓ : ℕ) (b : Bool) (p : List V),
      p ∈ altPathsOfLen L' S b ℓ ↔
        p.Nodup ∧ p.length = ℓ + 1 ∧ IsAltEdgeSeq L' S b (pathEdges p) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b p
    simp only [altPathsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨List.nodup_singleton v, rfl, by simp [pathEdges, IsAltEdgeSeq]⟩
    · rintro ⟨_, hlen, _⟩
      cases p with
      | nil => simp at hlen
      | cons v tl =>
        cases tl with
        | nil => exact ⟨v, rfl⟩
        | cons _ _ => simp at hlen
  | succ ℓ ih =>
    intro b p
    simp only [altPathsOfLen, Finset.mem_biUnion]
    constructor
    · rintro ⟨rest, hrest, hp⟩
      rw [ih (!b) rest] at hrest
      cases rest with
      | nil => simp at hp
      | cons w tl =>
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨v, ⟨hv_not, hvw⟩, rfl⟩
        refine ⟨List.nodup_cons.mpr ⟨hv_not, hrest.1⟩, ?_, ?_⟩
        · simp [hrest.2.1]
        · simp only [pathEdges, isAltEdgeSeq_cons]
          exact ⟨hvw, hrest.2.2⟩
    · rintro ⟨hnd, hlen, halt⟩
      cases p with
      | nil => simp at hlen
      | cons v rest =>
        cases rest with
        | nil => simp at hlen
        | cons w tl =>
          rw [List.nodup_cons] at hnd
          simp only [pathEdges, isAltEdgeSeq_cons] at halt
          refine ⟨w :: tl, ?_, ?_⟩
          · rw [ih (!b) (w :: tl)]
            exact ⟨hnd.2, by simpa using hlen, halt.2⟩
          · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨v, ⟨hnd.1, halt.1⟩, rfl⟩

/-- Length-1 paths starting in `S` have cardinality at most `|dirEdges S|`. -/
private theorem card_altPaths_true_one_le (L' S : Finset (Sym2 V)) :
    (altPathsOfLen L' S true 1).card ≤ (dirEdges S).card := by
  have hsub : altPathsOfLen L' S true 1 ⊆ (dirEdges S).image fun uv => [uv.1, uv.2] := by
    intro p hp
    rw [mem_altPathsOfLen] at hp
    rcases hp with ⟨_, hlen, halt⟩
    match p, hlen with
    | [u, v], _ =>
      simp only [pathEdges, IsAltEdgeSeq] at halt
      rw [Finset.mem_image]
      exact ⟨(u, v), by simp [dirEdges, halt.1], rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Length-2 paths starting in `S` have cardinality at most `|dirEdges S| · Δ`. -/
private theorem card_altPaths_true_two_le (L' S : Finset (Sym2 V)) :
    (altPathsOfLen L' S true 2).card ≤ (dirEdges S).card * maxLinkDegree (L' ∪ S) := by
  have hsub : altPathsOfLen L' S true 2 ⊆
      (dirEdges S).biUnion fun uv =>
        (linkNeighbors (L' ∪ S) uv.2).image fun w => [uv.1, uv.2, w] := by
    intro p hp
    rw [mem_altPathsOfLen] at hp
    rcases hp with ⟨_, hlen, halt⟩
    match p, hlen with
    | [u, v, w], _ =>
      simp only [pathEdges, IsAltEdgeSeq, Finset.mem_sdiff] at halt
      rw [Finset.mem_biUnion]
      refine ⟨(u, v), by simp [dirEdges, halt.1], ?_⟩
      rw [Finset.mem_image]
      exact ⟨w, by simp [linkNeighbors, halt.2.1.1], rfl⟩
  calc
    (altPathsOfLen L' S true 2).card
        ≤ ((dirEdges S).biUnion fun uv =>
            (linkNeighbors (L' ∪ S) uv.2).image fun w => [uv.1, uv.2, w]).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ uv ∈ dirEdges S,
          ((linkNeighbors (L' ∪ S) uv.2).image fun w => [uv.1, uv.2, w]).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _uv ∈ dirEdges S, maxLinkDegree (L' ∪ S) :=
          Finset.sum_le_sum fun uv _ =>
            Finset.card_image_le.trans (card_linkNeighbors_le_maxLinkDegree (L' ∪ S) uv.2)
    _ = (dirEdges S).card * maxLinkDegree (L' ∪ S) := by simp

/-- Step-by-2 recurrence for paths starting in `S`: each interior `L' \ S` edge adds zero new
branching because its endpoints are fixed by the adjacent `S`-edges (`main.tex:565`). -/
private theorem card_altPaths_true_add_two_le (L' S : Finset (Sym2 V)) (ℓ : ℕ) :
    (altPathsOfLen L' S true (ℓ + 2)).card ≤
      (dirEdges S).card * (altPathsOfLen L' S true ℓ).card := by
  have hsub : altPathsOfLen L' S true (ℓ + 2) ⊆
      (dirEdges S ×ˢ altPathsOfLen L' S true ℓ).image fun x => x.1.1 :: x.1.2 :: x.2 := by
    intro p hp
    rw [mem_altPathsOfLen] at hp
    rcases hp with ⟨hnd, hlen, halt⟩
    match p, hlen with
    | u :: v :: w :: tl, hlen =>
      rw [List.nodup_cons, List.nodup_cons] at hnd
      simp only [pathEdges, IsAltEdgeSeq] at halt
      rw [Finset.mem_image]
      refine ⟨((u, v), w :: tl), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · simp [dirEdges, halt.1]
      · rw [mem_altPathsOfLen]
        exact ⟨hnd.2.2, by simpa using hlen, halt.2.2⟩
  calc
    (altPathsOfLen L' S true (ℓ + 2)).card
        ≤ ((dirEdges S ×ˢ altPathsOfLen L' S true ℓ).image
            fun x => x.1.1 :: x.1.2 :: x.2).card :=
          Finset.card_le_card hsub
    _ ≤ (dirEdges S ×ˢ altPathsOfLen L' S true ℓ).card := Finset.card_image_le
    _ = (dirEdges S).card * (altPathsOfLen L' S true ℓ).card := Finset.card_product _ _

/-- Prepending a boundary `L' \ S` edge multiplies the path count by at most `Δ`. -/
private theorem card_altPaths_false_succ_le (L' S : Finset (Sym2 V)) (ℓ : ℕ) :
    (altPathsOfLen L' S false (ℓ + 1)).card ≤
      maxLinkDegree (L' ∪ S) * (altPathsOfLen L' S true ℓ).card := by
  have h1 : (altPathsOfLen L' S false (ℓ + 1)).card ≤
      ∑ rest ∈ altPathsOfLen L' S true ℓ,
        (match rest with
        | [] => (∅ : Finset (List V))
        | w :: _ =>
          ((Finset.univ : Finset V).filter fun v =>
            v ∉ rest ∧ s(v, w) ∈ L' \ S).image fun v => v :: rest).card := by
    simpa [altPathsOfLen] using (Finset.card_biUnion_le (s := altPathsOfLen L' S true ℓ)
      (t := fun rest => match rest with
        | [] => (∅ : Finset (List V))
        | w :: _ =>
          ((Finset.univ : Finset V).filter fun v =>
            v ∉ rest ∧ s(v, w) ∈ L' \ S).image fun v => v :: rest))
  have h2 : ∀ rest ∈ altPathsOfLen L' S true ℓ,
      (match rest with
        | [] => (∅ : Finset (List V))
        | w :: _ =>
          ((Finset.univ : Finset V).filter fun v =>
            v ∉ rest ∧ s(v, w) ∈ L' \ S).image fun v => v :: rest).card ≤
        maxLinkDegree (L' ∪ S) := by
    intro rest _
    cases rest with
    | nil => simp
    | cons w tl =>
      refine Finset.card_image_le.trans ?_
      have hsub : ((Finset.univ : Finset V).filter fun v =>
          v ∉ w :: tl ∧ s(v, w) ∈ L' \ S) ⊆ linkNeighbors (L' ∪ S) w := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          linkNeighbors] at hv ⊢
        rw [Sym2.eq_swap]
        exact Finset.mem_union_left S hv.2.1
      exact (Finset.card_le_card hsub).trans (card_linkNeighbors_le_maxLinkDegree (L' ∪ S) w)
  calc
    (altPathsOfLen L' S false (ℓ + 1)).card
        ≤ ∑ _rest ∈ altPathsOfLen L' S true ℓ, maxLinkDegree (L' ∪ S) :=
          h1.trans (Finset.sum_le_sum h2)
    _ = maxLinkDegree (L' ∪ S) * (altPathsOfLen L' S true ℓ).card := by
          simp [Nat.mul_comm]

/-- Closed-form bound for `altPathsOfLen L' S true ℓ`:
- odd `ℓ = 2m + 1`: `≤ (2 |S|)^(m + 1)`;
- even `ℓ = 2m` (`m ≥ 1`): `≤ (2 |S|)^m · Δ`. -/
private theorem card_altPaths_true_odd_le (L' S : Finset (Sym2 V)) (m : ℕ) :
    (altPathsOfLen L' S true (2 * m + 1)).card ≤ (2 * S.card) ^ (m + 1) := by
  induction m with
  | zero =>
    simpa using (card_altPaths_true_one_le L' S).trans (card_dirEdges_le S)
  | succ m ih =>
    have hstep := card_altPaths_true_add_two_le L' S (2 * m + 1)
    have hdir := card_dirEdges_le S
    have hmul : (dirEdges S).card * (altPathsOfLen L' S true (2 * m + 1)).card ≤
        (2 * S.card) * (2 * S.card) ^ (m + 1) :=
      Nat.mul_le_mul hdir ih
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [heq]
    calc
      (altPathsOfLen L' S true (2 * m + 1 + 2)).card
          ≤ (2 * S.card) * (2 * S.card) ^ (m + 1) := hstep.trans hmul
      _ = (2 * S.card) ^ (m + 2) := by ring

private theorem card_altPaths_true_even_le (L' S : Finset (Sym2 V)) (m : ℕ) :
    (altPathsOfLen L' S true (2 * m + 2)).card ≤
      (2 * S.card) ^ (m + 1) * maxLinkDegree (L' ∪ S) := by
  induction m with
  | zero =>
    have h1 := card_altPaths_true_two_le L' S
    have hdir := card_dirEdges_le S
    simpa using h1.trans (Nat.mul_le_mul_right _ hdir)
  | succ m ih =>
    have hstep := card_altPaths_true_add_two_le L' S (2 * m + 2)
    have hdir := card_dirEdges_le S
    have hmul : (dirEdges S).card * (altPathsOfLen L' S true (2 * m + 2)).card ≤
        (2 * S.card) * ((2 * S.card) ^ (m + 1) * maxLinkDegree (L' ∪ S)) :=
      Nat.mul_le_mul hdir ih
    have heq : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
    rw [heq]
    calc
      (altPathsOfLen L' S true (2 * m + 2 + 2)).card
          ≤ (2 * S.card) * ((2 * S.card) ^ (m + 1) * maxLinkDegree (L' ∪ S)) := hstep.trans hmul
      _ = (2 * S.card) ^ (m + 2) * maxLinkDegree (L' ∪ S) := by ring

/-- Finite set of all alternating simple paths of length `1 ≤ ℓ ≤ k` containing at least one edge
of `S`. -/
def allAltPaths (L' S : Finset (Sym2 V)) (k : ℕ) : Finset (List V) :=
  (Finset.Icc 1 k).biUnion fun ℓ =>
    altPathsOfLen L' S true ℓ ∪ (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅)

/-- Finite candidate set `X = getSwapCandidates(L', S)` (`main.tex:432, 453-458`). -/
noncomputable def swapCandidatesFinset (C : SimpleGraph V) (k_conn : ℕ)
    (L' S : Finset (Sym2 V)) (cost : Sym2 V → ℝ) (k : ℕ) :
    Finset (Finset (Sym2 V) × Finset (Sym2 V)) := by
  classical
  exact ((allAltPaths L' S k).image fun p => (swapIn S p, swapOut S p)).filter fun pair =>
    IsImprovingSwap cost pair.1 pair.2 ∧ IsNonTrivialSwap C k_conn S pair.1 pair.2

/-- Under nonnegative link costs on `L'`, `swapCandidatesFinset` contains exactly the pairs
satisfying `IsSwapCandidate`. -/
theorem mem_swapCandidatesFinset {C : SimpleGraph V} {k_conn : ℕ}
    {L' S : Finset (Sym2 V)} {cost : Sym2 V → ℝ} (hcost : ∀ l ∈ L', 0 ≤ cost l) {k : ℕ}
    {Lin Lout : Finset (Sym2 V)} :
    (Lin, Lout) ∈ swapCandidatesFinset C k_conn L' S cost k ↔
      IsSwapCandidate C k_conn L' S cost k Lin Lout := by
  classical
  unfold swapCandidatesFinset
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp_mem, hp_eq⟩, himp, hnt⟩
    rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
    unfold allAltPaths at hp_mem
    rw [Finset.mem_biUnion] at hp_mem
    rcases hp_mem with ⟨ℓ, hℓ, hpℓ⟩
    rw [Finset.mem_Icc] at hℓ
    rw [Finset.mem_union] at hpℓ
    have hp_alt : IsAlternatingPath L' S k p := by
      rcases hpℓ with htrue | hfalse
      · rw [mem_altPathsOfLen] at htrue
        exact ⟨htrue.1, by rw [pathEdges_length, htrue.2.1]; omega,
          by rw [pathEdges_length, htrue.2.1]; omega, ⟨true, htrue.2.2⟩⟩
      · split_ifs at hfalse with h2
        · rw [mem_altPathsOfLen] at hfalse
          exact ⟨hfalse.1, by rw [pathEdges_length, hfalse.2.1]; omega,
            by rw [pathEdges_length, hfalse.2.1]; omega, ⟨false, hfalse.2.2⟩⟩
        · simp at hfalse
    exact ⟨⟨p, hp_alt, rfl, rfl⟩, himp, hnt⟩
  · intro hc
    have hout_ne := hc.out_nonempty hcost
    obtain ⟨p, hp, rfl, rfl⟩ := hc.exists_path
    refine ⟨⟨p, ?_, rfl⟩, hc.improving, hc.nonTrivial⟩
    set ℓ := (pathEdges p).length
    have hℓ_pos : 1 ≤ ℓ := hp.len_pos
    have hℓ_le : ℓ ≤ k := hp.len_le
    have hplen : p.length = ℓ + 1 := by
      have hpe := pathEdges_length p
      have hge2 : 1 ≤ p.length := by
        cases p with
        | nil => simp [ℓ, pathEdges] at hℓ_pos
        | cons _ _ => simp
      omega
    unfold allAltPaths
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ_pos, hℓ_le⟩, Finset.mem_union.mpr ?_⟩
    obtain ⟨b, hb⟩ := hp.alt
    cases b with
    | true =>
      left
      exact (mem_altPathsOfLen L' S ℓ true p).mpr ⟨hp.nodup, hplen, hb⟩
    | false =>
      right
      have h2 : 2 ≤ ℓ := by
        by_contra hlt
        have hℓ1 : ℓ = 1 := by omega
        have hplen2 : p.length = 2 := by omega
        match p, hplen2 with
        | [u, v], _ =>
          simp only [pathEdges, IsAltEdgeSeq, Finset.mem_sdiff] at hb
          obtain ⟨e, he⟩ := hout_ne
          simp only [swapOut, pathEdges, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false] at he
          exact hb.1.2 (he.1 ▸ he.2)
      simp only [h2, ↓reduceIte]
      exact (mem_altPathsOfLen L' S ℓ false p).mpr ⟨hp.nodup, hplen, hb⟩

/-- **Theorem 4 candidate-set bound (`main.tex:565`)**: whenever `|S| ≤ cS · |V_c|` with `1 ≤ cS`,
the swap-candidate set `X` has size `O(|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉))`, with explicit
constant `2 · k · (2 · cS)^(⌈k/2⌉)`. -/
theorem card_swapCandidates_le {C : SimpleGraph V} {k_conn : ℕ}
    {L' S : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k cS : ℕ}
    (hcS : 1 ≤ cS) (hS_card : S.card ≤ cS * Fintype.card V) :
    (swapCandidatesFinset C k_conn L' S cost k).card ≤
      (2 * k * (2 * cS) ^ ((k + 1) / 2)) *
        (Fintype.card V ^ (k / 2) * maxLinkDegree (L' ∪ S) ^ 2 +
          Fintype.card V ^ ((k + 1) / 2)) := by
  classical
  set n := Fintype.card V
  set Δ := maxLinkDegree (L' ∪ S)
  set B := (2 * cS) ^ ((k + 1) / 2) * (n ^ (k / 2) * Δ ^ 2 + n ^ ((k + 1) / 2))
  have hle_paths : (swapCandidatesFinset C k_conn L' S cost k).card ≤
      (allAltPaths L' S k).card := by
    unfold swapCandidatesFinset
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  by_cases hn0 : n = 0
  · have hemp : allAltPaths L' S k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      unfold allAltPaths at hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨ℓ, hℓ, hpℓ⟩
      have hlen : p.length = ℓ + 1 := by
        rw [Finset.mem_union] at hpℓ
        rcases hpℓ with h1 | h2
        · exact ((mem_altPathsOfLen L' S ℓ true p).mp h1).2.1
        · split_ifs at h2 with h2'
          · exact ((mem_altPathsOfLen L' S ℓ false p).mp h2).2.1
          · simp at h2
      cases p with
      | nil => simp at hlen
      | cons v _ =>
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
    rw [hemp, Finset.card_empty] at hle_paths
    exact hle_paths.trans (Nat.zero_le _)
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h2S : 2 * S.card ≤ (2 * cS) * n := by
    calc
      2 * S.card ≤ 2 * (cS * n) := Nat.mul_le_mul_left 2 hS_card
      _ = (2 * cS) * n := by ring
  have h2cS_pos : 1 ≤ 2 * cS := by omega
  have hΔ_sq : Δ ≤ Δ ^ 2 := by
    rw [sq]
    cases Δ with
    | zero => simp
    | succ d => exact Nat.le_mul_self (d + 1)
  have hpow_le : ∀ m, m ≤ (k + 1) / 2 → (2 * S.card) ^ m ≤ (2 * cS) ^ ((k + 1) / 2) * n ^ m := by
    intro m hm
    calc
      (2 * S.card) ^ m ≤ ((2 * cS) * n) ^ m := Nat.pow_le_pow_left h2S m
      _ = (2 * cS) ^ m * n ^ m := Nat.mul_pow _ _ _
      _ ≤ (2 * cS) ^ ((k + 1) / 2) * n ^ m :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h2cS_pos hm)
  have hterm : ∀ ℓ ∈ Finset.Icc 1 k,
      (altPathsOfLen L' S true ℓ ∪ (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅)).card ≤
        2 * B := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have htrue_le : (altPathsOfLen L' S true ℓ).card ≤ B := by
      rcases Nat.even_or_odd ℓ with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_pos : 1 ≤ m := by omega
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
        have hℓ_eq : ℓ = 2 * r + 2 := by omega
        rw [hℓ_eq]
        have hr_le : r + 1 ≤ k / 2 := by omega
        have hr_le' : r + 1 ≤ (k + 1) / 2 := by omega
        calc
          (altPathsOfLen L' S true (2 * r + 2)).card
              ≤ (2 * S.card) ^ (r + 1) * Δ := card_altPaths_true_even_le L' S r
          _ ≤ ((2 * cS) ^ ((k + 1) / 2) * n ^ (r + 1)) * Δ ^ 2 :=
                Nat.mul_le_mul (hpow_le (r + 1) hr_le') hΔ_sq
          _ ≤ ((2 * cS) ^ ((k + 1) / 2) * n ^ (k / 2)) * Δ ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos hr_le))
          _ = (2 * cS) ^ ((k + 1) / 2) * (n ^ (k / 2) * Δ ^ 2) := by ring
          _ ≤ B := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      · rw [hm]
        have hm_le : m + 1 ≤ (k + 1) / 2 := by omega
        calc
          (altPathsOfLen L' S true (2 * m + 1)).card
              ≤ (2 * S.card) ^ (m + 1) := card_altPaths_true_odd_le L' S m
          _ ≤ (2 * cS) ^ ((k + 1) / 2) * n ^ (m + 1) := hpow_le (m + 1) hm_le
          _ ≤ (2 * cS) ^ ((k + 1) / 2) * n ^ ((k + 1) / 2) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos hm_le)
          _ ≤ B := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hfalse_le : (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅).card ≤ B := by
      split_ifs with h2
      · rcases Nat.even_or_odd ℓ with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_pos : 1 ≤ m := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
          have hℓ_eq : ℓ = (2 * r + 1) + 1 := by omega
          rw [hℓ_eq]
          have hr_le : r + 1 ≤ k / 2 := by omega
          have hr_le' : r + 1 ≤ (k + 1) / 2 := by omega
          calc
            (altPathsOfLen L' S false (2 * r + 1 + 1)).card
                ≤ Δ * (altPathsOfLen L' S true (2 * r + 1)).card :=
                  card_altPaths_false_succ_le L' S (2 * r + 1)
            _ ≤ Δ * (2 * S.card) ^ (r + 1) :=
                  Nat.mul_le_mul_left Δ (card_altPaths_true_odd_le L' S r)
            _ ≤ Δ ^ 2 * ((2 * cS) ^ ((k + 1) / 2) * n ^ (r + 1)) :=
                  Nat.mul_le_mul hΔ_sq (hpow_le (r + 1) hr_le')
            _ ≤ Δ ^ 2 * ((2 * cS) ^ ((k + 1) / 2) * n ^ (k / 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos hr_le))
            _ = (2 * cS) ^ ((k + 1) / 2) * (n ^ (k / 2) * Δ ^ 2) := by ring
            _ ≤ B := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        · have hm_pos : 1 ≤ m := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
          have hℓ_eq : ℓ = (2 * r + 2) + 1 := by omega
          rw [hℓ_eq]
          have hr_le : r + 1 ≤ k / 2 := by omega
          have hr_le' : r + 1 ≤ (k + 1) / 2 := by omega
          calc
            (altPathsOfLen L' S false (2 * r + 2 + 1)).card
                ≤ Δ * (altPathsOfLen L' S true (2 * r + 2)).card :=
                  card_altPaths_false_succ_le L' S (2 * r + 2)
            _ ≤ Δ * ((2 * S.card) ^ (r + 1) * Δ) :=
                  Nat.mul_le_mul_left Δ (card_altPaths_true_even_le L' S r)
            _ = (2 * S.card) ^ (r + 1) * Δ ^ 2 := by ring
            _ ≤ ((2 * cS) ^ ((k + 1) / 2) * n ^ (r + 1)) * Δ ^ 2 :=
                  Nat.mul_le_mul_right _ (hpow_le (r + 1) hr_le')
            _ ≤ ((2 * cS) ^ ((k + 1) / 2) * n ^ (k / 2)) * Δ ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos hr_le))
            _ = (2 * cS) ^ ((k + 1) / 2) * (n ^ (k / 2) * Δ ^ 2) := by ring
            _ ≤ B := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      · simp
    calc
      (altPathsOfLen L' S true ℓ ∪ (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅)).card
          ≤ (altPathsOfLen L' S true ℓ).card +
              (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅).card := Finset.card_union_le _ _
      _ ≤ 2 * B := by omega
  have hall : (allAltPaths L' S k).card ≤ k * (2 * B) := by
    unfold allAltPaths
    calc
      ((Finset.Icc 1 k).biUnion fun ℓ =>
          altPathsOfLen L' S true ℓ ∪ (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅)).card
          ≤ ∑ ℓ ∈ Finset.Icc 1 k,
              (altPathsOfLen L' S true ℓ ∪
                (if 2 ≤ ℓ then altPathsOfLen L' S false ℓ else ∅)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ ∈ Finset.Icc 1 k, (2 * B) := Finset.sum_le_sum hterm
      _ = k * (2 * B) := by simp
  calc
    (swapCandidatesFinset C k_conn L' S cost k).card
        ≤ k * (2 * B) := hle_paths.trans hall
    _ = (2 * k * (2 * cS) ^ ((k + 1) / 2)) * (n ^ (k / 2) * Δ ^ 2 + n ^ ((k + 1) / 2)) := by
          dsimp only [B]; ring

end CandidateCount

/-! ### Per-Swap `O(|V_c|)` Validity Check (`main.tex:559`) -/

section SwapValidCheck

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Check `2 * k_conn < minCutBetween (C ∪ S') u v` for a single removed link `l = s(u, v)`
using `twoRoundCactusFlow` and one `resSearch` on `C ⊔ linkSimpleGraph S'`. -/
noncomputable def swapLinkCheck (C : SimpleGraph V) [DecidableRel C.Adj] (k_conn : ℕ)
    (S' : Finset (Sym2 V)) (l : Sym2 V) : Bool × ℕ := by
  classical
  exact
    let u := l.out.1
    let v := l.out.2
    let resC := twoRoundCactusFlow C k_conn u v (simpleGraphAdj C)
    let f' := liftFlowToAug resC.1 S'
    let r₃ := resSearch (cactusAugNetwork C k_conn S' u v)
      (simpleGraphAdj (C ⊔ linkSimpleGraph S')) f'
    (r₃.1.isSome, resC.2 + r₃.2)

/-- Sequential `swapLinkCheck` across all links in `Lout`. -/
noncomputable def swapValidCheckList (C : SimpleGraph V) [DecidableRel C.Adj] (k_conn : ℕ)
    (S' : Finset (Sym2 V)) : List (Sym2 V) → Bool × ℕ
  | [] => (true, 0)
  | l :: ls =>
    let r₁ := swapLinkCheck C k_conn S' l
    let r₂ := swapValidCheckList C k_conn S' ls
    (r₁.1 && r₂.1, r₁.2 + r₂.2)

/-- **Instrumented `isSwapValid` (`main.tex:437, 559`)**: check whether `applySwap S Lin Lout` is a
valid WCAP augmentation by running `twoRoundCactusFlow` + one residual search on
`C ⊔ linkSimpleGraph (applySwap S Lin Lout)` for each removed link `l ∈ Lout`. -/
noncomputable def swapValidCheck (C : SimpleGraph V) [DecidableRel C.Adj] (k_conn : ℕ)
    (S Lin Lout : Finset (Sym2 V)) : Bool × ℕ :=
  swapValidCheckList C k_conn (applySwap S Lin Lout) Lout.toList

private theorem swapLinkCheck_spec {C : SimpleGraph V} [DecidableRel C.Adj] (hC : IsCactus C)
    {k_conn : ℕ} (hk : 0 < k_conn) (S' : Finset (Sym2 V)) {l : Sym2 V} (hnd : ¬ l.IsDiag) :
    ((swapLinkCheck C k_conn S' l).1 = true ↔
      2 * k_conn < minCutBetween (addLinkWeights (cactusWeightDoubled C k_conn) S' 2)
        l.out.1 l.out.2) ∧
    (swapLinkCheck C k_conn S' l).2 ≤ 14 * Fintype.card V + 2 * S'.card := by
  classical
  have hne : l.out.1 ≠ l.out.2 := by
    intro h
    apply hnd
    rw [← Quot.out_eq l, Sym2.mk_isDiag_iff]
    exact h
  unfold swapLinkCheck
  dsimp only
  have hadjC := adjListValid_cactusNetwork C k_conn l.out.1 l.out.2
  have hadjC' := adjListValid_cactusAugNetwork C k_conn S' l.out.1 l.out.2
  obtain ⟨hf_val, hstepsC⟩ := twoRoundCactusFlow_spec hC hk hne hadjC
  set resC := twoRoundCactusFlow C k_conn l.out.1 l.out.2 (simpleGraphAdj C)
  set f' := liftFlowToAug resC.1 S'
  obtain ⟨hsnd3, hcmp3, hsteps3⟩ := resSearch_spec hadjC' f'
  constructor
  · rw [← exists_augPath_after_cactus_flow_iff_minCutBetween_gt hne hf_val S']
    cases hr3 : (resSearch (cactusAugNetwork C k_conn S' l.out.1 l.out.2)
        (simpleGraphAdj (C ⊔ linkSimpleGraph S')) f').1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact hcmp3 hr3
    | some p =>
      simp only [Option.isSome_some, true_iff]
      exact ⟨p, hsnd3 p hr3⟩
  · have hszC : adjSize (simpleGraphAdj C) ≤ 3 * Fintype.card V := by
      rw [adjSize_simpleGraphAdj]
      have h := hC.two_mul_card_edgeFinset_le
      omega
    have hszC' : adjSize (simpleGraphAdj (C ⊔ linkSimpleGraph S')) ≤
        3 * Fintype.card V + 2 * S'.card := by
      rw [adjSize_simpleGraphAdj]
      have hsub : (C ⊔ linkSimpleGraph S').edgeFinset ⊆ C.edgeFinset ∪ S' := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        rw [Finset.mem_union, SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ x y =>
          rcases he with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ((linkSimpleGraph_adj S' x y).mp h2).1
      have hle_raw := (Finset.card_le_card hsub).trans (Finset.card_union_le C.edgeFinset S')
      have h := hC.two_mul_card_edgeFinset_le
      refine (Nat.mul_le_mul_left 2 ?_).trans (by omega : 2 * (C.edgeFinset.card + S'.card) ≤ _)
      convert hle_raw
    omega

/-- **Correctness and linear step bound of `swapValidCheck` (`main.tex:559`)**:
1. `(swapValidCheck C k_conn S Lin Lout).1 = true` iff `applySwap S Lin Lout` is a valid WCAP
   augmentation of `C`.
2. `(swapValidCheck C k_conn S Lin Lout).2 ≤ Lout.card * (14 * |V| + 2 * (|S| + |Lin|))`. -/
theorem swapValidCheck_spec (hVc : 2 ≤ Fintype.card V) {C : SimpleGraph V} [DecidableRel C.Adj]
    (hC : IsCactus C) {k_conn : ℕ} (hk : 0 < k_conn) {Lc S Lin Lout : Finset (Sym2 V)}
    (hS : IsValidWCAP (cactusWeightDoubled C k_conn) Lc S 2)
    (hLout : Lout ⊆ S) (hLin : Lin ⊆ Lc) (hnd_in : ∀ l ∈ Lin, ¬ l.IsDiag) :
    ((swapValidCheck C k_conn S Lin Lout).1 = true ↔
      IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S Lin Lout) 2) ∧
    (swapValidCheck C k_conn S Lin Lout).2 ≤
      Lout.card * (14 * Fintype.card V + 2 * (S.card + Lin.card)) := by
  set S' := applySwap S Lin Lout
  have hS'_card : S'.card ≤ S.card + Lin.card := by
    calc
      S'.card ≤ (S \ Lout).card + Lin.card := Finset.card_union_le _ _
      _ ≤ S.card + Lin.card := Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _
  have hlist : ∀ ls : List (Sym2 V), (∀ l ∈ ls, l ∈ Lout) →
      ((swapValidCheckList C k_conn S' ls).1 = true ↔
        ∀ l ∈ ls, 2 * k_conn <
          minCutBetween (addLinkWeights (cactusWeightDoubled C k_conn) S' 2) l.out.1 l.out.2) ∧
      (swapValidCheckList C k_conn S' ls).2 ≤
        ls.length * (14 * Fintype.card V + 2 * S'.card) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      simp [swapValidCheckList]
    | cons l ls ih =>
      intro hmem
      have hl : l ∈ Lout := hmem l List.mem_cons_self
      have hnd : ¬ l.IsDiag := hS.no_diag l (hLout hl)
      obtain ⟨hc1, hs1⟩ := swapLinkCheck_spec hC hk S' hnd
      obtain ⟨hc2, hs2⟩ := ih fun e he => hmem e (List.mem_cons_of_mem l he)
      simp only [swapValidCheckList, Bool.and_eq_true, List.length_cons]
      constructor
      · rw [hc1, hc2]
        constructor
        · rintro ⟨h1, h2⟩ e he
          rcases List.mem_cons.mp he with rfl | he_tl
          · exact h1
          · exact h2 e he_tl
        · intro hall
          exact ⟨hall l List.mem_cons_self, fun e he => hall e (List.mem_cons_of_mem l he)⟩
      · have : (ls.length + 1) * (14 * Fintype.card V + 2 * S'.card) =
            (14 * Fintype.card V + 2 * S'.card) +
              ls.length * (14 * Fintype.card V + 2 * S'.card) := by ring
        omega
  obtain ⟨hc, hs⟩ := hlist Lout.toList fun l hl => Finset.mem_toList.mp hl
  unfold swapValidCheck
  refine ⟨?_, ?_⟩
  · have hswap := isSwapValid_iff_forall_minCutBetween_gt hVc hC k_conn hS hLout hLin hnd_in
    dsimp only at hswap
    change IsValidWCAP (cactusWeightDoubled C k_conn) Lc S' 2 ↔
      ∀ u v, s(u, v) ∈ Lout →
        2 * k_conn < minCutBetween (addLinkWeights (cactusWeightDoubled C k_conn) S' 2) u v at hswap
    change (swapValidCheckList C k_conn S' Lout.toList).1 = true ↔
      IsValidWCAP (cactusWeightDoubled C k_conn) Lc S' 2
    rw [hc, hswap]
    have hmg := isMultigraph_addLinkWeights (isMultigraph_cactusWeightDoubled C k_conn) S' 2
    constructor
    · intro h u v huv
      have h1 := h s(u, v) (Finset.mem_toList.mpr huv)
      have hpair : s((s(u, v) : Sym2 V).out.1, (s(u, v) : Sym2 V).out.2) = s(u, v) :=
        Quot.out_eq s(u, v)
      rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rwa [ha, hb] at h1
      · rw [ha, hb] at h1
        rwa [minCutBetween_comm hmg] at h1
    · intro h l hl
      have hl' : l ∈ Lout := Finset.mem_toList.mp hl
      have hpair : s(l.out.1, l.out.2) = l := Quot.out_eq l
      exact h l.out.1 l.out.2 (by rwa [hpair])
  · rw [Finset.length_toList] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (by omega))

end SwapValidCheck

/-! ### Multi-Forest Link Reduction and Algorithm 3 (`LS(k)`) -/

section LocalSearchAlgorithm

/-- **Link-set reduction `reduceLinkSet` (`main.tex:451`)**: iteratively extract `t` edge-disjoint
minimum spanning forests of `C_L` via Kruskal's algorithm and take their union. -/
noncomputable def reduceLinkSet {n : ℕ} :
    ℕ → Finset (Sym2 (Fin n)) → (Sym2 (Fin n) → ℝ) → Finset (Sym2 (Fin n))
  | 0, _, _ => ∅
  | t + 1, Lrem, cost => by
    classical
    let F := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lrem) cost)
    exact F.edgeFinset ∪ reduceLinkSet t (Lrem \ F.edgeFinset) cost

/-- `reduceLinkSet t Lc cost` is a subset of `Lc`. -/
theorem reduceLinkSet_subset {n : ℕ} (t : ℕ) :
    ∀ (Lc : Finset (Sym2 (Fin n))) (cost : Sym2 (Fin n) → ℝ), reduceLinkSet t Lc cost ⊆ Lc := by
  induction t with
  | zero => intro _ _; exact Finset.empty_subset _
  | succ t ih =>
    intro Lc cost
    classical
    unfold reduceLinkSet
    dsimp only
    apply Finset.union_subset
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      have hle :=
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph_maximal_isAcyclic (linkSimpleGraph Lc) cost).1.1
      induction e using Sym2.ind with
      | _ u v =>
        exact ((linkSimpleGraph_adj Lc u v).mp (hle he)).1
    · exact (ih (Lc \ _) cost).trans Finset.sdiff_subset

/-- The union of `t` disjoint minimum spanning forests contains at most `t * n` links
(`main.tex:451`). -/
theorem reduceLinkSet_card_le {n : ℕ} (t : ℕ) :
    ∀ (Lc : Finset (Sym2 (Fin n))) (cost : Sym2 (Fin n) → ℝ),
      (reduceLinkSet t Lc cost).card ≤ t * n := by
  induction t with
  | zero => intro _ _; simp [reduceLinkSet]
  | succ t ih =>
    intro Lc cost
    classical
    unfold reduceLinkSet
    dsimp only
    set F := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost)
    have hacyc : F.IsAcyclic :=
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph_maximal_isAcyclic (linkSimpleGraph Lc) cost).1.2
    have hF_card : F.edgeFinset.card ≤ n := by
      have h := isAcyclic_card_edgeFinset_le hacyc
      rw [Fintype.card_fin] at h
      exact h.trans (Nat.sub_le n 1)
    have htail := ih (Lc \ F.edgeFinset) cost
    calc
      (F.edgeFinset ∪ reduceLinkSet t (Lc \ F.edgeFinset) cost).card
          ≤ F.edgeFinset.card + (reduceLinkSet t (Lc \ F.edgeFinset) cost).card :=
            Finset.card_union_le _ _
      _ ≤ n + t * n := Nat.add_le_add hF_card htail
      _ = (t + 1) * n := by ring

/-- Base case of `reduceLinkSet`: taking `0` spanning forests returns `∅`. -/
theorem reduceLinkSet_zero {n : ℕ} (Lc : Finset (Sym2 (Fin n))) (cost : Sym2 (Fin n) → ℝ) :
    reduceLinkSet 0 Lc cost = ∅ := by
  rfl

/-- Recursive step of `reduceLinkSet`: union of the first Kruskal MSF with `reduceLinkSet t` on
the remaining links. -/
theorem reduceLinkSet_succ {n : ℕ} (t : ℕ) (Lc : Finset (Sym2 (Fin n)))
    (cost : Sym2 (Fin n) → ℝ)
    [hdec : DecidableRel (linkSimpleGraph Lc).Adj]
    [hfin : Fintype ↑(Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost)).edgeSet] :
    let F := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost)
    reduceLinkSet (t + 1) Lc cost = F.edgeFinset ∪ reduceLinkSet t (Lc \ F.edgeFinset) cost := by
  dsimp only
  conv_lhs => rw [reduceLinkSet]
  convert rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate that `(Lin, Lout)` is a valid swap candidate minimizing `swapCostDiff` among all
valid swap candidates in `X` (`main.tex:435-437`). -/
structure IsBestValidSwap (C : SimpleGraph V) (k_conn : ℕ) (Lc L' S : Finset (Sym2 V))
    (cost : Sym2 V → ℝ) (k : ℕ) (Lin Lout : Finset (Sym2 V)) : Prop where
  /-- `(Lin, Lout)` is a swap candidate in `X`. -/
  cand : IsSwapCandidate C k_conn L' S cost k Lin Lout
  /-- Applying the swap yields a valid WCAP augmentation. -/
  valid : IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S Lin Lout) 2
  /-- Minimizes `swapCostDiff` among all valid swap candidates in `X`. -/
  minimal : ∀ Lin' Lout',
    IsSwapCandidate C k_conn L' S cost k Lin' Lout' →
    IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S Lin' Lout') 2 →
    swapCostDiff cost Lin Lout ≤ swapCostDiff cost Lin' Lout'

/-- Tie-breaking-independent relational trace of Algorithm 3 (`LS(k)`, `main.tex:434-440`):
either no valid improving swap exists (`stop`), or a best valid swap `(Lin, Lout)` is applied
and the search continues from `applySwap S Lin Lout`. -/
inductive LSExecution (C : SimpleGraph V) (k_conn : ℕ) (Lc L' : Finset (Sym2 V))
    (cost : Sym2 V → ℝ) (k : ℕ) : Finset (Sym2 V) → Finset (Sym2 V) → ℕ → Prop
  | stop {S : Finset (Sym2 V)}
      (hnone : ∀ Lin Lout, IsSwapCandidate C k_conn L' S cost k Lin Lout →
        ¬ IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S Lin Lout) 2) :
      LSExecution C k_conn Lc L' cost k S S 0
  | step {S Sfinal Lin Lout : Finset (Sym2 V)} {r : ℕ}
      (hbest : IsBestValidSwap C k_conn Lc L' S cost k Lin Lout)
      (hrest : LSExecution C k_conn Lc L' cost k (applySwap S Lin Lout) Sfinal r) :
      LSExecution C k_conn Lc L' cost k S Sfinal (r + 1)

/-- Scan a cost-sorted candidate list, calling `swapValidCheck` on each candidate until the first
valid swap is found (`main.tex:434-438`). Returns `(chosenSwap?, totalSteps)`. -/
noncomputable def lsScanCandidates (C : SimpleGraph V) [DecidableRel C.Adj] (k_conn : ℕ)
    (S : Finset (Sym2 V)) :
    List (Finset (Sym2 V) × Finset (Sym2 V)) →
      Option (Finset (Sym2 V) × Finset (Sym2 V)) × ℕ
  | [] => (none, 0)
  | (Lin, Lout) :: rest =>
    let chk := swapValidCheck C k_conn S Lin Lout
    if chk.1 then (some (Lin, Lout), chk.2)
    else
      let tail := lsScanCandidates C k_conn S rest
      (tail.1, chk.2 + tail.2)

/-- Cost-sorted candidate list for Algorithm 3 (`bestCandidate` order). -/
noncomputable def sortedCandidates (C : SimpleGraph V) (k_conn : ℕ) (L' S : Finset (Sym2 V))
    (cost : Sym2 V → ℝ) (k : ℕ) : List (Finset (Sym2 V) × Finset (Sym2 V)) := by
  classical
  exact (swapCandidatesFinset C k_conn L' S cost k).toList.mergeSort fun a b =>
    decide (swapCostDiff cost a.1 a.2 ≤ swapCostDiff cost b.1 b.2)

/-- Fuel-bounded loop of Algorithm 3 (`LS(k)`, `main.tex:434-440`), implementing the intended
assignment `S' ← swap(S', L_in, L_out)` at line 438. Returns `(S_final, numSwaps, totalSteps)`. -/
noncomputable def lsLoop (C : SimpleGraph V) [DecidableRel C.Adj] (k_conn : ℕ)
    (L' : Finset (Sym2 V)) (cost : Sym2 V → ℝ) (k : ℕ) :
    ℕ → Finset (Sym2 V) → Finset (Sym2 V) × ℕ × ℕ
  | 0, S => (S, 0, 0)
  | fuel + 1, S =>
    let cands := sortedCandidates C k_conn L' S cost k
    let res := lsScanCandidates C k_conn S cands
    match res.1 with
    | none => (S, 0, res.2)
    | some (Lin, Lout) =>
      let S' := applySwap S Lin Lout
      let tail := lsLoop C k_conn L' cost k fuel S'
      (tail.1, tail.2.1 + 1, res.2 + tail.2.2)

/-- **Algorithm 3 (`LS(k)`, `main.tex:424-441`)**: runs `lsLoop` with fuel `2^|L' ∪ S₀| + 1`,
which is unconditionally sufficient to reach local optimality without ever exhausting fuel.
Returns `(S_final, numSwaps, totalValidityCheckSteps)`. -/
noncomputable def lsRun (C : SimpleGraph V) [DecidableRel C.Adj] (k_conn : ℕ)
    (L' : Finset (Sym2 V)) (cost : Sym2 V → ℝ) (k : ℕ) (S₀ : Finset (Sym2 V)) :
    Finset (Sym2 V) × ℕ × ℕ :=
  lsLoop C k_conn L' cost k (2 ^ (L' ∪ S₀).card + 1) S₀

private theorem lsScanCandidates_spec (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} [DecidableRel C.Adj] (hC : IsCactus C) {k_conn : ℕ} (hk : 0 < k_conn)
    {Lc L' S : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k : ℕ}
    (hS : IsValidWCAP (cactusWeightDoubled C k_conn) Lc S 2)
    (hL'_sub : L' ⊆ Lc) (hL'_nd : ∀ l ∈ L', ¬ l.IsDiag) :
    ∀ (xs : List (Finset (Sym2 V) × Finset (Sym2 V))),
      (∀ p ∈ xs, IsSwapCandidate C k_conn L' S cost k p.1 p.2) →
      xs.Pairwise (fun a b => swapCostDiff cost a.1 a.2 ≤ swapCostDiff cost b.1 b.2) →
      let out := lsScanCandidates C k_conn S xs
      (out.1 = none →
        ∀ p ∈ xs, ¬ IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S p.1 p.2) 2) ∧
      (∀ Lin Lout, out.1 = some (Lin, Lout) →
        (Lin, Lout) ∈ xs ∧
        IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S Lin Lout) 2 ∧
        ∀ p ∈ xs, IsValidWCAP (cactusWeightDoubled C k_conn) Lc (applySwap S p.1 p.2) 2 →
          swapCostDiff cost Lin Lout ≤ swapCostDiff cost p.1 p.2) ∧
      out.2 ≤ xs.length * (k * (14 * Fintype.card V + 2 * (S.card + k))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _
    simp [lsScanCandidates]
  | cons hd tl ih =>
    intro hcands hpair
    rcases hd with ⟨Lin, Lout⟩
    have hhd : IsSwapCandidate C k_conn L' S cost k Lin Lout := hcands _ List.mem_cons_self
    obtain ⟨p, hp, hpIn, hpOut⟩ := hhd.exists_path
    have hLout_sub : Lout ⊆ S := hpOut ▸ swapOut_subset S p
    have hLin_subL' : Lin ⊆ L' := hpIn ▸ (swapIn_subset hp).trans Finset.sdiff_subset
    have hLin_sub : Lin ⊆ Lc := hLin_subL'.trans hL'_sub
    have hLin_nd : ∀ l ∈ Lin, ¬ l.IsDiag := fun l hl => hL'_nd l (hLin_subL' hl)
    have hcard_sum : Lin.card + Lout.card ≤ k := by
      rw [← hpIn, ← hpOut, card_swapIn_add_card_swapOut S hp.nodup]
      exact hp.len_le
    obtain ⟨hchk_corr, hchk_steps⟩ := swapValidCheck_spec hVc hC hk hS hLout_sub hLin_sub hLin_nd
    have hchk_le : (swapValidCheck C k_conn S Lin Lout).2 ≤
        k * (14 * Fintype.card V + 2 * (S.card + k)) := by
      calc
        (swapValidCheck C k_conn S Lin Lout).2
            ≤ Lout.card * (14 * Fintype.card V + 2 * (S.card + Lin.card)) := hchk_steps
        _ ≤ k * (14 * Fintype.card V + 2 * (S.card + k)) :=
              Nat.mul_le_mul (by omega) (by omega)
    rw [List.pairwise_cons] at hpair
    obtain ⟨htl_none, htl_some, htl_steps⟩ :=
      ih (fun q hq => hcands q (List.mem_cons_of_mem _ hq)) hpair.2
    dsimp only [lsScanCandidates]
    split_ifs with hvalid
    · refine ⟨by simp, ?_, ?_⟩
      · intro a b hab
        simp only [Option.some.injEq, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        refine ⟨List.mem_cons_self, hchk_corr.mp hvalid, ?_⟩
        intro q hq _
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact le_rfl
        · exact hpair.1 q hq_tl
      · simp only [List.length_cons]
        have : (tl.length + 1) * (k * (14 * Fintype.card V + 2 * (S.card + k))) =
            k * (14 * Fintype.card V + 2 * (S.card + k)) +
              tl.length * (k * (14 * Fintype.card V + 2 * (S.card + k))) := by ring
        omega
    · refine ⟨?_, ?_, ?_⟩
      · intro hnone q hq
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact fun hv => hvalid (hchk_corr.mpr hv)
        · exact htl_none hnone q hq_tl
      · intro a b hab
        obtain ⟨hmem, hval, hmin⟩ := htl_some a b hab
        refine ⟨List.mem_cons_of_mem _ hmem, hval, ?_⟩
        intro q hq hqval
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact absurd (hchk_corr.mpr hqval) hvalid
        · exact hmin q hq_tl hqval
      · simp only [List.length_cons]
        have : (tl.length + 1) * (k * (14 * Fintype.card V + 2 * (S.card + k))) =
            k * (14 * Fintype.card V + 2 * (S.card + k)) +
              tl.length * (k * (14 * Fintype.card V + 2 * (S.card + k))) := by ring
        omega

private theorem sortedCandidates_props {C : SimpleGraph V} {k_conn : ℕ}
    {L' S : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k : ℕ} :
    (∀ p, p ∈ sortedCandidates C k_conn L' S cost k ↔
      p ∈ swapCandidatesFinset C k_conn L' S cost k) ∧
    (sortedCandidates C k_conn L' S cost k).length =
      (swapCandidatesFinset C k_conn L' S cost k).card ∧
    (sortedCandidates C k_conn L' S cost k).Pairwise
      (fun a b => swapCostDiff cost a.1 a.2 ≤ swapCostDiff cost b.1 b.2) := by
  classical
  unfold sortedCandidates
  set le_fn : (Finset (Sym2 V) × Finset (Sym2 V)) →
      (Finset (Sym2 V) × Finset (Sym2 V)) → Bool :=
    fun a b => decide (swapCostDiff cost a.1 a.2 ≤ swapCostDiff cost b.1 b.2)
  have hperm := List.mergeSort_perm (swapCandidatesFinset C k_conn L' S cost k).toList le_fn
  have htrans : ∀ a b c, le_fn a b = true → le_fn b c = true → le_fn a c = true := by
    intro a b c hab hbc
    simp only [le_fn, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htotal : ∀ a b, (le_fn a b || le_fn b a) = true := by
    intro a b
    simp only [le_fn, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpair := List.pairwise_mergeSort (le := le_fn) htrans htotal
    (swapCandidatesFinset C k_conn L' S cost k).toList
  refine ⟨fun p => ?_, ?_, ?_⟩
  · rw [hperm.mem_iff, Finset.mem_toList]
  · rw [hperm.length_eq, Finset.length_toList]
  · exact hpair.imp fun h => by simpa [le_fn] using h

private theorem lsLoop_spec (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} [DecidableRel C.Adj] (hC : IsCactus C) {k_conn : ℕ} (hk : 0 < k_conn)
    {Lc L' : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k cB : ℕ}
    (hcost : ∀ l ∈ L', 0 ≤ cost l) (hL'_sub : L' ⊆ Lc) (hL'_nd : ∀ l ∈ L', ¬ l.IsDiag)
    (hcB : 1 ≤ cB) :
    ∀ (fuel : ℕ) (S₀ S : Finset (Sym2 V)),
      S ⊆ L' ∪ S₀ →
      (L' ∪ S₀).card ≤ cB * Fintype.card V →
      IsValidWCAP (cactusWeightDoubled C k_conn) Lc S 2 →
      ((L' ∪ S₀).powerset.filter fun T => setCost cost T < setCost cost S).card < fuel →
      let out := lsLoop C k_conn L' cost k fuel S
      out.1 ⊆ L' ∪ S₀ ∧
      IsValidWCAP (cactusWeightDoubled C k_conn) Lc out.1 2 ∧
      setCost cost out.1 ≤ setCost cost S ∧
      LSExecution C k_conn Lc L' cost k S out.1 out.2.1 ∧
      out.2.2 ≤ (out.2.1 + 1) *
        ((2 * k * (2 * cB) ^ ((k + 1) / 2)) *
          (Fintype.card V ^ (k / 2) * maxLinkDegree (L' ∪ S₀) ^ 2 +
            Fintype.card V ^ ((k + 1) / 2))) *
        (k * (14 * Fintype.card V + 2 * (cB * Fintype.card V + k))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S₀ S _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro S₀ S hS_sub hU_le hS_val hfuel
    set n := Fintype.card V
    set Δ₀ := maxLinkDegree (L' ∪ S₀)
    set Xbound := (2 * k * (2 * cB) ^ ((k + 1) / 2)) *
      (n ^ (k / 2) * Δ₀ ^ 2 + n ^ ((k + 1) / 2))
    set Cbound := k * (14 * n + 2 * (cB * n + k))
    have hS_card : S.card ≤ cB * n := (Finset.card_le_card hS_sub).trans hU_le
    have hdeg_le : maxLinkDegree (L' ∪ S) ≤ Δ₀ :=
      maxLinkDegree_mono (Finset.union_subset Finset.subset_union_left hS_sub)
    obtain ⟨hmem_sc, hlen_sc, hpair_sc⟩ :=
      sortedCandidates_props (C := C) (k_conn := k_conn) (L' := L') (S := S) (cost := cost) (k := k)
    have hcands_sc : ∀ q ∈ sortedCandidates C k_conn L' S cost k,
        IsSwapCandidate C k_conn L' S cost k q.1 q.2 := fun q hq =>
      (mem_swapCandidatesFinset hcost).mp ((hmem_sc q).mp hq)
    obtain ⟨hnone, hsome, hsteps⟩ :=
      lsScanCandidates_spec hVc hC hk hS_val hL'_sub hL'_nd _ hcands_sc hpair_sc
    have hX_le : (sortedCandidates C k_conn L' S cost k).length ≤ Xbound := by
      rw [hlen_sc]
      have h1 := card_swapCandidates_le (C := C) (k_conn := k_conn) (L' := L') (S := S)
        (cost := cost) (k := k) hcB hS_card
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg_le 2)) _))
    have hscan_le : (lsScanCandidates C k_conn S (sortedCandidates C k_conn L' S cost k)).2 ≤
        Xbound * Cbound := by
      calc
        (lsScanCandidates C k_conn S (sortedCandidates C k_conn L' S cost k)).2
            ≤ (sortedCandidates C k_conn L' S cost k).length *
                (k * (14 * n + 2 * (S.card + k))) := hsteps
        _ ≤ Xbound * Cbound := Nat.mul_le_mul hX_le (Nat.mul_le_mul_left _ (by omega))
    unfold lsLoop
    dsimp only
    cases hres : (lsScanCandidates C k_conn S (sortedCandidates C k_conn L' S cost k)).1 with
    | none =>
      refine ⟨hS_sub, hS_val, le_rfl, LSExecution.stop ?_, ?_⟩
      · intro Lin Lout hcand
        exact hnone hres (Lin, Lout) ((hmem_sc _).mpr ((mem_swapCandidatesFinset hcost).mpr hcand))
      · simpa using hscan_le
    | some pair =>
      rcases pair with ⟨Lin, Lout⟩
      dsimp only
      obtain ⟨hmem_pair, hval', hmin⟩ := hsome Lin Lout hres
      have hcand_pair : IsSwapCandidate C k_conn L' S cost k Lin Lout :=
        hcands_sc (Lin, Lout) hmem_pair
      obtain ⟨p, hp, hpIn, hpOut⟩ := hcand_pair.exists_path
      have hLout_sub : Lout ⊆ S := hpOut ▸ swapOut_subset S p
      have hLin_subL' : Lin ⊆ L' := hpIn ▸ (swapIn_subset hp).trans Finset.sdiff_subset
      have hdisj : Disjoint Lin S := hpIn ▸ disjoint_swapIn_self S p
      set S' := applySwap S Lin Lout
      have hS'_sub : S' ⊆ L' ∪ S₀ := by
        unfold S' applySwap
        exact Finset.union_subset (Finset.sdiff_subset.trans hS_sub)
          (hLin_subL'.trans Finset.subset_union_left)
      have hcost_lt : setCost cost S' < setCost cost S := by
        rw [setCost_applySwap cost hLout_sub hdisj]
        have himp : swapCostDiff cost Lin Lout < 0 := hcand_pair.improving
        linarith
      have hstrict :
          ((L' ∪ S₀).powerset.filter fun T => setCost cost T < setCost cost S').card <
          ((L' ∪ S₀).powerset.filter fun T => setCost cost T < setCost cost S).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨S', ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hS'_sub, hcost_lt⟩
          · simp
        · intro T hT
          simp only [Finset.mem_filter] at hT ⊢
          exact ⟨hT.1, hT.2.trans hcost_lt⟩
      have hfuel' :
          ((L' ∪ S₀).powerset.filter fun T => setCost cost T < setCost cost S').card < fuel := by
        omega
      obtain ⟨hsub_f, hval_f, hcost_f, hexec_f, hsteps_f⟩ :=
        ih S₀ S' hS'_sub hU_le hval' hfuel'
      have hbest : IsBestValidSwap C k_conn Lc L' S cost k Lin Lout := by
        refine ⟨hcand_pair, hval', fun a b hab hval_ab => ?_⟩
        exact hmin (a, b) ((hmem_sc _).mpr ((mem_swapCandidatesFinset hcost).mpr hab)) hval_ab
      refine ⟨hsub_f, hval_f, hcost_f.trans hcost_lt.le, LSExecution.step hbest hexec_f, ?_⟩
      set r := (lsLoop C k_conn L' cost k fuel S').2.1
      change (lsLoop C k_conn L' cost k fuel S').2.2 ≤ (r + 1) * Xbound * Cbound at hsteps_f
      have hmul : (r + 1 + 1) * Xbound * Cbound = Xbound * Cbound + (r + 1) * Xbound * Cbound := by
        ring
      omega

/-- **Algorithm 3 (`LS(k)`) full correctness, termination, and parameterized complexity
(`main.tex:424-441, 560-566`)**:
Given a valid initial solution `S₀` with `|L' ∪ S₀| ≤ cB · |V_c|` (`1 ≤ cB`), `lsRun` terminates
with `(S_final, R, steps)` such that:
1. `S_final ⊆ L' ∪ S₀` is a valid WCAP augmentation of `C`,
2. `setCost cost S_final ≤ setCost cost S₀`,
3. `LSExecution C k_conn Lc L' cost k S₀ S_final R` holds (local optimality at `S_final` via `R`
   best-valid improving swaps),
4. `steps ≤ (R + 1) · (2k (2cB)^(⌈k/2⌉)) · (|V|^(⌊k/2⌋) Δ² + |V|^(⌈k/2⌉)) ·
   k(14|V| + 2(cB|V| + k))`. -/
theorem lsRun_spec (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} [DecidableRel C.Adj] (hC : IsCactus C) {k_conn : ℕ} (hk : 0 < k_conn)
    {Lc L' S₀ : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k cB : ℕ}
    (hcost : ∀ l ∈ L', 0 ≤ cost l) (hL'_sub : L' ⊆ Lc) (hL'_nd : ∀ l ∈ L', ¬ l.IsDiag)
    (hcB : 1 ≤ cB) (hU_le : (L' ∪ S₀).card ≤ cB * Fintype.card V)
    (hS₀ : IsValidWCAP (cactusWeightDoubled C k_conn) Lc S₀ 2) :
    let out := lsRun C k_conn L' cost k S₀
    out.1 ⊆ L' ∪ S₀ ∧
    IsValidWCAP (cactusWeightDoubled C k_conn) Lc out.1 2 ∧
    setCost cost out.1 ≤ setCost cost S₀ ∧
    LSExecution C k_conn Lc L' cost k S₀ out.1 out.2.1 ∧
    out.2.2 ≤ (out.2.1 + 1) *
      ((2 * k * (2 * cB) ^ ((k + 1) / 2)) *
        (Fintype.card V ^ (k / 2) * maxLinkDegree (L' ∪ S₀) ^ 2 +
          Fintype.card V ^ ((k + 1) / 2))) *
      (k * (14 * Fintype.card V + 2 * (cB * Fintype.card V + k))) := by
  have hfuel :
      ((L' ∪ S₀).powerset.filter fun T => setCost cost T < setCost cost S₀).card <
        2 ^ (L' ∪ S₀).card + 1 := by
    have h1 := Finset.card_filter_le (L' ∪ S₀).powerset (fun T => setCost cost T < setCost cost S₀)
    rw [Finset.card_powerset] at h1
    omega
  exact lsLoop_spec hVc hC hk hcost hL'_sub hL'_nd hcB
    (2 ^ (L' ∪ S₀).card + 1) S₀ S₀ Finset.subset_union_right hU_le hS₀ hfuel

/-- **Uniform / unit-weight swap bound**: when every link in `L' ∪ S₀` has the same positive cost
`c₀ > 0`, every improving swap strictly decreases `|S|`, so any `LS(k)` execution performs at most
`|S₀|` swaps (and hence at most `|V_c|` swaps whenever `|S₀| ≤ |V_c|`). -/
theorem lsExecution_unitCost_swaps_le {C : SimpleGraph V} {k_conn : ℕ}
    {Lc L' : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {k : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {S₀ S Sfinal : Finset (Sym2 V)} {R : ℕ}
    (hconst : ∀ l ∈ L' ∪ S₀, cost l = c₀)
    (hS_sub : S ⊆ L' ∪ S₀)
    (hexec : LSExecution C k_conn Lc L' cost k S Sfinal R) :
    R ≤ S.card := by
  induction hexec with
  | stop _ => exact Nat.zero_le _
  | @step S Sfinal Lin Lout r hbest hrest ih =>
    obtain ⟨p, hp, hpIn, hpOut⟩ := hbest.cand.exists_path
    have hLout_sub : Lout ⊆ S := hpOut ▸ swapOut_subset S p
    have hLin_subL' : Lin ⊆ L' := hpIn ▸ (swapIn_subset hp).trans Finset.sdiff_subset
    have hdisj : Disjoint Lin S := hpIn ▸ disjoint_swapIn_self S p
    have hS'_sub : applySwap S Lin Lout ⊆ L' ∪ S₀ :=
      Finset.union_subset (Finset.sdiff_subset.trans hS_sub)
        (hLin_subL'.trans Finset.subset_union_left)
    have hcost_Lin : setCost cost Lin = (Lin.card : ℝ) * c₀ := by
      rw [setCost_eq_sum]
      rw [Finset.sum_congr rfl fun e he => hconst e (Finset.mem_union_left S₀ (hLin_subL' he))]
      simp
    have hcost_Lout : setCost cost Lout = (Lout.card : ℝ) * c₀ := by
      rw [setCost_eq_sum]
      rw [Finset.sum_congr rfl fun e he => hconst e (hS_sub (hLout_sub he))]
      simp
    have himp : (Lin.card : ℝ) * c₀ - (Lout.card : ℝ) * c₀ < 0 := by
      rw [← hcost_Lin, ← hcost_Lout]
      exact hbest.cand.improving
    have hcard_lt : Lin.card < Lout.card := by
      have : (Lin.card : ℝ) < (Lout.card : ℝ) := by nlinarith
      exact_mod_cast this
    have hcard_S' : (applySwap S Lin Lout).card < S.card := by
      unfold applySwap
      have hdisj' : Disjoint (S \ Lout) Lin :=
        Disjoint.symm (Disjoint.mono_right Finset.sdiff_subset hdisj)
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hLout_sub]
      have hle := Finset.card_le_card hLout_sub
      omega
    have hr := ih hS'_sub
    omega

end LocalSearchAlgorithm

end

end Papers.arxiv_2402_07753

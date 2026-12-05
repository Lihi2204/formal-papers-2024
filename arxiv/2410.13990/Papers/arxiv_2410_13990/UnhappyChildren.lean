module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva G. Goedhart, Yusuf Gurtas, Pamela E.
   Harris, "A tree approach to the happy function", arXiv:2410.13990v1,
   https://arxiv.org/abs/2410.13990v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13990.TreeChildren
public import Papers.arxiv_2410_13990.UnhappyCycles

/-!
# Child Counts in Finite Unhappy Component Graphs and Singleton-Cycle Trees

This module bridges the $k$-digit preimage formula `happyChildrenFormula` to the finite $k$-digit
pruned unhappy component graphs $\mathcal{C}_{e,b}^k[C]$ and singleton-cycle unhappy trees
$\mathcal{C}_{e,b}^k[X]$:

1. **Extension of `happyChildrenFormula` to $\mathcal{C}_{e,b}^k[C]$
   (`card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem`,
   `card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem`,
   `card_finiteUnhappyChildrenFinset_eq_if`, `card_finiteUnhappyChildrenFinset_eq_sub`,
   `card_finiteUnhappyChildrenFinset_ne_happyChildrenFormula_of_mem`)**: for $e > 0$, $b > 1$, and
   a canonical unhappy root cycle $C$ with all cycle vertices below $b^k$, every non-cycle vertex
   $m \notin C$ has `(finiteUnhappyChildrenFinset e b k C m).card` equal to
   `happyChildrenFormula e b k m.1`, whereas every cycle vertex $m \in C$ has a unique predecessor
   inside $C$ under $S_{e,b}$ so `(finiteUnhappyChildrenFinset e b k C m).card + 1` equals
   `happyChildrenFormula e b k m.1`.
2. **Rooted-tree children in singleton-cycle unhappy trees $\mathcal{C}_{e,b}^k[X]$
   (`finiteUnhappySingletonRoot`, `dist_finiteUnhappySingletonRoot_eq_unhappyHeight`,
   `isChild_finiteUnhappyCompGraph_of_length_one_iff`,
   `childrenFinset_finiteUnhappyCompGraph_of_length_one`,
   `card_childrenFinset_finiteUnhappyCompGraph_of_length_one`)**: when $C = [X]$ has length $1$
   and $X < b^k$, geodesic distance in $\mathcal{C}_{e,b}^k[X]$ from the root $X$ equals
   `unhappyHeight`, and the rooted-tree `SimpleGraph.IsTree.childrenFinset` on
   `isTree_finiteUnhappyCompGraph_of_length_one` coincides identically with
   `finiteUnhappyChildrenFinset`.
3. **Concrete cycle-vertex and non-cycle-vertex evaluations on $\mathcal{C}_{2,7}^3[10]$
   (`tenUnhappyVertex273`, `twentyTwoUnhappyVertex273`, `card_children_ten_in_two_seven_three`,
   `map_val_children_ten_in_two_seven_three`, `card_children_twentyTwo_in_two_seven_three`,
   `map_val_children_twentyTwo_in_two_seven_three`, `card_tree_children_in_two_seven_three`)**: at
   the fixed-point cycle root $10 = (13)_7$, there are $5$ tree children ($22, 52, 70, 148, 154$)
   while `happyChildrenFormula 2 7 3 10 = 6`; at the non-cycle level-$1$ vertex $22 = (31)_7$, both
   the child count and `happyChildrenFormula 2 7 3 22` equal $3$ ($122, 164, 170$).

## Main declarations

* `card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem`,
  `card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem`,
  `happyChildrenFormula_pos_of_mem`,
  `card_finiteUnhappyChildrenFinset_ne_happyChildrenFormula_of_mem`,
  `card_finiteUnhappyChildrenFinset_eq_if`, `card_finiteUnhappyChildrenFinset_eq_sub`.
* `finiteUnhappySingletonRoot`, `dist_finiteUnhappySingletonRoot_eq_unhappyHeight`,
  `isChild_finiteUnhappyCompGraph_of_length_one_iff`,
  `childrenFinset_finiteUnhappyCompGraph_of_length_one`,
  `card_childrenFinset_finiteUnhappyCompGraph_of_length_one`.
* `tenUnhappyVertex273`, `happyFn_two_seven_22`, `twentyTwoUnhappyVertex273`,
  `twentyTwo_mem_children_ten_in_two_seven_three`, `card_children_ten_in_two_seven_three`,
  `map_val_children_ten_in_two_seven_three`, `card_children_twentyTwo_in_two_seven_three`,
  `map_val_children_twentyTwo_in_two_seven_three`, `card_tree_children_in_two_seven_three`.

## Source correspondence

* `arxiv_version.tex`, Section 4, Remark (lines 431–434):
  `card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem`,
  `card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem`,
  `card_finiteUnhappyChildrenFinset_eq_if`, `card_finiteUnhappyChildrenFinset_eq_sub`,
  `dist_finiteUnhappySingletonRoot_eq_unhappyHeight`,
  `childrenFinset_finiteUnhappyCompGraph_of_length_one`, and
  `card_childrenFinset_finiteUnhappyCompGraph_of_length_one`.
* `arxiv_version.tex`, Section 4.1 (Figure 5, lines 449–455): `tenUnhappyVertex273`,
  `twentyTwoUnhappyVertex273`, `card_children_ten_in_two_seven_three`,
  `map_val_children_ten_in_two_seven_three`, `card_children_twentyTwo_in_two_seven_three`, and
  `map_val_children_twentyTwo_in_two_seven_three`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13990

open SimpleGraph

/-! ### 1. Extension of `happyChildrenFormula` to finite unhappy component graphs -/

/-- For every $e > 0$, $b > 1$, canonical unhappy root cycle $C$, and non-cycle vertex $m \notin C$
in $\mathcal{C}_{e,b}^k[C]$, the number of non-cycle children of $m$ equals
`happyChildrenFormula e b k m.1`. -/
theorem card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem {e b k : ℕ}
    (he : 0 < e) (hb : 1 < b) {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (m : FiniteUnhappyCompVertex e b k C) (hm : m.1 ∉ C) :
    (finiteUnhappyChildrenFinset e b k C m).card = happyChildrenFormula e b k m.1 := by
  rw [card_finiteUnhappyChildrenFinset_of_notMem hb hC m hm, ← kDigitPreimageCard_def,
    kDigitPreimageCard_eq_happyChildrenFormula he hb m.2.pos k]

/-- For every $e > 0$, $b > 1$, canonical unhappy root cycle $C$ with all cycle elements below
$b^k$, and cycle vertex $m \in C$ in $\mathcal{C}_{e,b}^k[C]$, the number of non-cycle children of
$m$ plus $1$ (accounting for the unique cycle predecessor of $m$) equals
`happyChildrenFormula e b k m.1`. -/
theorem card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem {e b k : ℕ}
    (he : 0 < e) (hb : 1 < b) {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hCk : ∀ r ∈ C, r < b ^ k) (m : FiniteUnhappyCompVertex e b k C) (hm : m.1 ∈ C) :
    (finiteUnhappyChildrenFinset e b k C m).card + 1 = happyChildrenFormula e b k m.1 := by
  rw [card_finiteUnhappyChildrenFinset_add_one_of_mem hb hC hCk m hm, ← kDigitPreimageCard_def,
    kDigitPreimageCard_eq_happyChildrenFormula he hb m.2.pos k]

/-- At every cycle vertex $m \in C$ of a canonical unhappy root cycle $C$ with all elements below
$b^k$ ($e > 0$, $b > 1$), `happyChildrenFormula e b k m` is strictly positive because $m$ has a
cycle predecessor in $[1, b^k)$. -/
theorem happyChildrenFormula_pos_of_mem {e b k : ℕ} (he : 0 < e) (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) {m : ℕ} (hm : m ∈ C) :
    0 < happyChildrenFormula e b k m := by
  let v : FiniteUnhappyCompVertex e b k C := ⟨m, isFiniteUnhappyCompVertex_of_mem hb hC hCk hm⟩
  have h := card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem
    he hb hC hCk v hm
  dsimp [v] at h
  omega

/-- At every cycle vertex $m \in C$ of $\mathcal{C}_{e,b}^k[C]$ ($e > 0$, $b > 1$, with all cycle
elements below $b^k$), the non-cycle child count strictly differs from
`happyChildrenFormula e b k m.1`. -/
theorem card_finiteUnhappyChildrenFinset_ne_happyChildrenFormula_of_mem {e b k : ℕ}
    (he : 0 < e) (hb : 1 < b) {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hCk : ∀ r ∈ C, r < b ^ k) (m : FiniteUnhappyCompVertex e b k C) (hm : m.1 ∈ C) :
    (finiteUnhappyChildrenFinset e b k C m).card ≠ happyChildrenFormula e b k m.1 := by
  have h := card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem
    he hb hC hCk m hm
  omega

/-- Unified piecewise formula for the number of non-cycle children of any vertex $m$ in
$\mathcal{C}_{e,b}^k[C]$ ($e > 0$, $b > 1$, with all cycle elements below $b^k$):
`happyChildrenFormula e b k m.1 - 1` when $m \in C$, and `happyChildrenFormula e b k m.1` when
$m \notin C$. -/
theorem card_finiteUnhappyChildrenFinset_eq_if {e b k : ℕ} (he : 0 < e) (hb : 1 < b)
    {C : List ℕ} (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k)
    (m : FiniteUnhappyCompVertex e b k C) :
    (finiteUnhappyChildrenFinset e b k C m).card =
      if m.1 ∈ C then happyChildrenFormula e b k m.1 - 1 else happyChildrenFormula e b k m.1 := by
  split_ifs with hm
  · have h := card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem
      he hb hC hCk m hm
    omega
  · exact card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem he hb hC m hm

/-- Unified subtraction formula for the non-cycle child count of any vertex $m$ in
$\mathcal{C}_{e,b}^k[C]$ ($e > 0$, $b > 1$, with all cycle elements below $b^k$). -/
theorem card_finiteUnhappyChildrenFinset_eq_sub {e b k : ℕ} (he : 0 < e) (hb : 1 < b)
    {C : List ℕ} (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k)
    (m : FiniteUnhappyCompVertex e b k C) :
    (finiteUnhappyChildrenFinset e b k C m).card =
      happyChildrenFormula e b k m.1 - if m.1 ∈ C then 1 else 0 := by
  rw [card_finiteUnhappyChildrenFinset_eq_if he hb hC hCk m]
  split_ifs <;> simp

/-! ### 2. Rooted-tree `childrenFinset` bridge for singleton-cycle unhappy trees -/

/-- The root vertex $X$ of the finite $k$-digit pruned singleton-cycle unhappy tree
$\mathcal{C}_{e,b}^k[X]$ ($b > 1$, $X < b^k$). -/
def finiteUnhappySingletonRoot {e b k X : ℕ} (hb : 1 < b) (hC : IsUnhappyRootCycle e b [X])
    (hXk : X < b ^ k) : FiniteUnhappyCompVertex e b k [X] :=
  ⟨X, isFiniteUnhappyCompVertex_of_mem hb hC
    (fun _ hr ↦ (List.mem_singleton.mp hr) ▸ hXk) (List.mem_singleton.mpr rfl)⟩

/-- Definitional expansion of `finiteUnhappySingletonRoot`. -/
theorem finiteUnhappySingletonRoot_def {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k) :
    finiteUnhappySingletonRoot hb hC hXk =
      ⟨X, isFiniteUnhappyCompVertex_of_mem hb hC
        (fun _ hr ↦ (List.mem_singleton.mp hr) ▸ hXk) (List.mem_singleton.mpr rfl)⟩ :=
  rfl

@[simp, grind =]
theorem val_finiteUnhappySingletonRoot {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k) :
    (finiteUnhappySingletonRoot hb hC hXk).1 = X :=
  rfl

private lemma unhappyHeight_eq_zero_of_mem_cycle {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n) (hmem : n ∈ C) :
    unhappyHeight e b n = 0 := by
  obtain ⟨hn_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  exact (unhappyHeight_eq_zero_iff hb hn_unh).mpr (by rw [hcyc]; exact hmem)

private lemma unhappyHeight_eq_succ_of_notMem_cycle {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n) (hnot : n ∉ C) :
    unhappyHeight e b n = unhappyHeight e b (happyFn e b n) + 1 := by
  obtain ⟨hn_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  exact unhappyHeight_eq_succ hb hn_unh (by rw [hcyc]; exact hnot)

private lemma unhappyHeight_le_succ_of_adj {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {u z : FiniteUnhappyCompVertex e b k C}
    (hadj : (finiteUnhappyCompGraph e b k C).Adj u z) :
    unhappyHeight e b z.1 ≤ unhappyHeight e b u.1 + 1 := by
  rw [finiteUnhappyCompGraph_adj] at hadj
  obtain ⟨_, hfn | hfn⟩ := hadj
  · by_cases hu : u.1 ∈ C
    · have hz : z.1 ∈ C := hfn ▸ hC.happyFn_mem_of_mem hu
      rw [unhappyHeight_eq_zero_of_mem_cycle hb hC z.2.basin hz]
      exact Nat.zero_le _
    · have hstep := unhappyHeight_eq_succ_of_notMem_cycle hb hC u.2.basin hu
      rw [hfn] at hstep
      omega
  · by_cases hz : z.1 ∈ C
    · rw [unhappyHeight_eq_zero_of_mem_cycle hb hC z.2.basin hz]
      exact Nat.zero_le _
    · have hstep := unhappyHeight_eq_succ_of_notMem_cycle hb hC z.2.basin hz
      rw [hfn] at hstep
      omega

private lemma unhappyHeight_le_add_walk_length {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) :
    ∀ {u v : FiniteUnhappyCompVertex e b k C} (w : (finiteUnhappyCompGraph e b k C).Walk u v),
      unhappyHeight e b v.1 ≤ unhappyHeight e b u.1 + w.length
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
    have h1 := unhappyHeight_le_succ_of_adj hb hC hadj
    have h2 := unhappyHeight_le_add_walk_length hb hC w
    rw [Walk.length_cons]
    omega

private lemma dist_finiteUnhappySingletonRoot_le_of_eq {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k) :
    ∀ (n : ℕ) (v : FiniteUnhappyCompVertex e b k [X]),
      unhappyHeight e b v.1 = n →
      (finiteUnhappyCompGraph e b k [X]).dist (finiteUnhappySingletonRoot hb hC hXk) v ≤ n
  | 0, v, hv0 => by
    have hv_mem : v.1 ∈ [X] := by
      by_contra hv_not
      have hstep := unhappyHeight_eq_succ_of_notMem_cycle hb hC v.2.basin hv_not
      omega
    have hv_eq : v = finiteUnhappySingletonRoot hb hC hXk :=
      Subtype.ext (List.mem_singleton.mp hv_mem)
    rw [hv_eq]
    simp
  | n + 1, v, hvn => by
    have hv_not : v.1 ∉ [X] := fun hv_mem ↦ by
      have h0 := unhappyHeight_eq_zero_of_mem_cycle hb hC v.2.basin hv_mem
      omega
    have hCk : ∀ r ∈ [X], r < b ^ k := fun _ hr ↦ (List.mem_singleton.mp hr) ▸ hXk
    let p : FiniteUnhappyCompVertex e b k [X] := ⟨happyFn e b v.1, v.2.happyFn hb hC hCk⟩
    have hstep : unhappyHeight e b v.1 = unhappyHeight e b p.1 + 1 :=
      unhappyHeight_eq_succ_of_notMem_cycle hb hC v.2.basin hv_not
    have hp_ht : unhappyHeight e b p.1 = n := by omega
    have hadj : (finiteUnhappyCompGraph e b k [X]).Adj p v := by
      rw [finiteUnhappyCompGraph_adj]
      refine ⟨fun hpv ↦ ?_, Or.inr rfl⟩
      have heq : p.1 = v.1 := congrArg Subtype.val hpv
      rw [heq, hvn] at hp_ht
      omega
    let hT := isTree_finiteUnhappyCompGraph_of_length_one hb hC hXk
    let w := (hT.uniquePath (finiteUnhappySingletonRoot hb hC hXk) p).concat hadj
    have hlen : w.length =
        (finiteUnhappyCompGraph e b k [X]).dist (finiteUnhappySingletonRoot hb hC hXk) p + 1 := by
      rw [Walk.length_concat, hT.uniquePath_length_eq_dist]
    have hdist_le : (finiteUnhappyCompGraph e b k [X]).dist
        (finiteUnhappySingletonRoot hb hC hXk) v ≤ w.length :=
      SimpleGraph.dist_le w
    have hih := dist_finiteUnhappySingletonRoot_le_of_eq hb hC hXk n p hp_ht
    omega

/-- In the finite singleton-cycle unhappy tree $\mathcal{C}_{e,b}^k[X]$ ($b > 1$, $X < b^k$), the
graph distance from the root $X$ to any vertex $v$ equals `unhappyHeight e b v.1`. -/
theorem dist_finiteUnhappySingletonRoot_eq_unhappyHeight {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k)
    (v : FiniteUnhappyCompVertex e b k [X]) :
    (finiteUnhappyCompGraph e b k [X]).dist (finiteUnhappySingletonRoot hb hC hXk) v =
      unhappyHeight e b v.1 := by
  apply le_antisymm
  · exact dist_finiteUnhappySingletonRoot_le_of_eq hb hC hXk _ v rfl
  · let hT := isTree_finiteUnhappyCompGraph_of_length_one hb hC hXk
    let rootX := finiteUnhappySingletonRoot hb hC hXk
    have hroot0 : unhappyHeight e b rootX.1 = 0 :=
      unhappyHeight_eq_zero_of_mem_cycle hb hC rootX.2.basin
        (by rw [val_finiteUnhappySingletonRoot]; exact List.mem_singleton.mpr rfl)
    have hle := unhappyHeight_le_add_walk_length hb hC (hT.uniquePath rootX v)
    rw [hroot0, zero_add, hT.uniquePath_length_eq_dist] at hle
    exact hle

/-- In the singleton-cycle unhappy tree $\mathcal{C}_{e,b}^k[X]$ ($b > 1$, $X < b^k$) rooted at
$X$, vertex $x$ is a rooted-tree child of $m$ if and only if $x \notin [X]$ and
$S_{e,b}(x) = m$. -/
theorem isChild_finiteUnhappyCompGraph_of_length_one_iff {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k)
    (m x : FiniteUnhappyCompVertex e b k [X]) :
    (isTree_finiteUnhappyCompGraph_of_length_one hb hC hXk).IsChild
        (finiteUnhappySingletonRoot hb hC hXk) m x ↔
      x.1 ∉ [X] ∧ happyFn e b x.1 = m.1 := by
  rw [(isTree_finiteUnhappyCompGraph_of_length_one hb hC hXk).isChild_iff_adj_and_dist_eq,
    dist_finiteUnhappySingletonRoot_eq_unhappyHeight hb hC hXk x,
    dist_finiteUnhappySingletonRoot_eq_unhappyHeight hb hC hXk m,
    finiteUnhappyCompGraph_adj]
  constructor
  · rintro ⟨⟨_, hfn | hfn⟩, hht⟩
    · exfalso
      by_cases hm : m.1 ∈ [X]
      · have hx : x.1 ∈ [X] := hfn ▸ hC.happyFn_mem_of_mem hm
        rw [unhappyHeight_eq_zero_of_mem_cycle hb hC x.2.basin hx] at hht
        omega
      · have hstep := unhappyHeight_eq_succ_of_notMem_cycle hb hC m.2.basin hm
        rw [hfn] at hstep
        omega
    · refine ⟨fun hx ↦ ?_, hfn⟩
      rw [unhappyHeight_eq_zero_of_mem_cycle hb hC x.2.basin hx] at hht
      omega
  · rintro ⟨hx_not, hfn⟩
    have hstep := unhappyHeight_eq_succ_of_notMem_cycle hb hC x.2.basin hx_not
    rw [hfn] at hstep
    refine ⟨⟨fun hmx ↦ ?_, Or.inr hfn⟩, hstep⟩
    have hval : m.1 = x.1 := congrArg Subtype.val hmx
    rw [hval] at hstep
    omega

/-- For any singleton unhappy cycle $C = [X]$ with $b > 1$ and $X < b^k$, the rooted-tree
`childrenFinset` of $\mathcal{C}_{e,b}^k[X]$ rooted at $X$ coincides with
`finiteUnhappyChildrenFinset e b k [X]`. -/
@[simp, grind =]
theorem childrenFinset_finiteUnhappyCompGraph_of_length_one {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k)
    (m : FiniteUnhappyCompVertex e b k [X]) :
    (isTree_finiteUnhappyCompGraph_of_length_one hb hC hXk).childrenFinset
        (finiteUnhappySingletonRoot hb hC hXk) m =
      finiteUnhappyChildrenFinset e b k [X] m := by
  ext x
  rw [IsTree.mem_childrenFinset_iff, isChild_finiteUnhappyCompGraph_of_length_one_iff,
    mem_finiteUnhappyChildrenFinset]

/-- Exact rooted-tree child-count formula on the singleton-cycle unhappy tree
$\mathcal{C}_{e,b}^k[X]$ ($e > 0$, $b > 1$, $X < b^k$): `happyChildrenFormula e b k X - 1` at the
root $X$, and `happyChildrenFormula e b k m.1` at every non-root vertex $m \ne X$. -/
theorem card_childrenFinset_finiteUnhappyCompGraph_of_length_one {e b k X : ℕ}
    (he : 0 < e) (hb : 1 < b) (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k)
    (m : FiniteUnhappyCompVertex e b k [X]) :
    ((isTree_finiteUnhappyCompGraph_of_length_one hb hC hXk).childrenFinset
        (finiteUnhappySingletonRoot hb hC hXk) m).card =
      if m.1 = X then happyChildrenFormula e b k X - 1
      else happyChildrenFormula e b k m.1 := by
  rw [childrenFinset_finiteUnhappyCompGraph_of_length_one hb hC hXk m,
    card_finiteUnhappyChildrenFinset_eq_if he hb hC
      (fun _ hr ↦ (List.mem_singleton.mp hr) ▸ hXk) m]
  simp only [List.mem_singleton]
  split_ifs with hm
  · rw [hm]
  · rfl

/-! ### 3. Concrete cycle and non-cycle evaluations on $\mathcal{C}_{2,7}^3[10]$ -/

/-- The fixed-point cycle root vertex $10 = (13)_7$ in $\mathcal{C}_{2,7}^3[10]$. -/
def tenUnhappyVertex273 : FiniteUnhappyCompVertex 2 7 3 [10] :=
  finiteUnhappySingletonRoot (by omega) isUnhappyRootCycle_two_seven_10 (by omega)

/-- Definitional expansion of `tenUnhappyVertex273`. -/
theorem tenUnhappyVertex273_def :
    tenUnhappyVertex273 =
      finiteUnhappySingletonRoot (by omega) isUnhappyRootCycle_two_seven_10 (by omega) :=
  rfl

@[simp, grind =]
theorem val_tenUnhappyVertex273 : tenUnhappyVertex273.1 = 10 :=
  rfl

/-- In base $7$ with exponent $2$, $22 = (31)_7$ satisfies $S_{2,7}(22) = 3^2 + 1^2 = 10$. -/
theorem happyFn_two_seven_22 : happyFn 2 7 22 = 10 := by
  rw [show (22 : ℕ) = 1 + 7 * 3 by omega,
    happyFn_two_digits (by omega) (by omega) (by omega) (by omega)]
  omega

/-- The integer $22 = (31)_7$ belongs to the finite unhappy component graph
$\mathcal{C}_{2,7}^3[10]$. -/
theorem isFiniteUnhappyCompVertex_two_seven_three_22 :
    IsFiniteUnhappyCompVertex 2 7 3 [10] 22 :=
  isFiniteUnhappyCompVertex_of_happyFn (by omega) isUnhappyRootCycle_two_seven_10
    (by omega) (by omega) (by rw [happyFn_two_seven_22]; exact tenUnhappyVertex273.2)

/-- The non-cycle level-$1$ vertex $22 = (31)_7$ in $\mathcal{C}_{2,7}^3[10]$. -/
def twentyTwoUnhappyVertex273 : FiniteUnhappyCompVertex 2 7 3 [10] :=
  ⟨22, isFiniteUnhappyCompVertex_two_seven_three_22⟩

/-- Definitional expansion of `twentyTwoUnhappyVertex273`. -/
theorem twentyTwoUnhappyVertex273_def :
    twentyTwoUnhappyVertex273 = ⟨22, isFiniteUnhappyCompVertex_two_seven_three_22⟩ :=
  rfl

@[simp, grind =]
theorem val_twentyTwoUnhappyVertex273 : twentyTwoUnhappyVertex273.1 = 22 :=
  rfl

/-- Vertex $22 = (31)_7$ is a non-cycle child of the root $10$ in $\mathcal{C}_{2,7}^3[10]$. -/
theorem twentyTwo_mem_children_ten_in_two_seven_three :
    twentyTwoUnhappyVertex273 ∈ finiteUnhappyChildrenFinset 2 7 3 [10] tenUnhappyVertex273 := by
  rw [mem_finiteUnhappyChildrenFinset, val_twentyTwoUnhappyVertex273, val_tenUnhappyVertex273]
  exact ⟨by simp, happyFn_two_seven_22⟩

/-- Cycle-vertex discrepancy witness on $\mathcal{C}_{2,7}^3[10]$ (`e = 2 > 1`, `b = 7 > 1`,
`k = 3 ≥ 1`): the fixed-point cycle root $10 = (13)_7$ has $5$ non-cycle children, whereas
`happyChildrenFormula 2 7 3 10` evaluates to $6$ (also counting the fixed point $10$ itself). -/
theorem card_children_ten_in_two_seven_three :
    (finiteUnhappyChildrenFinset 2 7 3 [10] tenUnhappyVertex273).card = 5 ∧
      happyChildrenFormula 2 7 3 10 = 6 ∧
      (finiteUnhappyChildrenFinset 2 7 3 [10] tenUnhappyVertex273).card ≠
        happyChildrenFormula 2 7 3 10 := by
  have hform : happyChildrenFormula 2 7 3 10 = 6 := by decide
  have hadd := card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem
    (e := 2) (b := 7) (k := 3) (by omega) (by omega) isUnhappyRootCycle_two_seven_10
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; omega)
    tenUnhappyVertex273 (by simp)
  rw [val_tenUnhappyVertex273, hform] at hadd
  exact ⟨by omega, hform, by omega⟩

/-- Non-cycle verification on $\mathcal{C}_{2,7}^3[10]$: at the level-$1$ vertex $22 = (31)_7$
outside the cycle $[10]$, the child count equals `happyChildrenFormula 2 7 3 22 = 3` without
adjustment. -/
theorem card_children_twentyTwo_in_two_seven_three :
    (finiteUnhappyChildrenFinset 2 7 3 [10] twentyTwoUnhappyVertex273).card =
        happyChildrenFormula 2 7 3 22 ∧
      happyChildrenFormula 2 7 3 22 = 3 := by
  have hcard := card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem
    (e := 2) (b := 7) (k := 3) (by omega) (by omega) isUnhappyRootCycle_two_seven_10
    twentyTwoUnhappyVertex273 (by simp)
  rw [val_twentyTwoUnhappyVertex273] at hcard
  exact ⟨hcard, by decide⟩

private lemma happyFn_three_digits {e b d₀ d₁ d₂ : ℕ} (he : 0 < e) (hb : 1 < b)
    (hd₀ : d₀ < b) (hd₁ : d₁ < b) (hd₂ : d₂ < b) :
    happyFn e b (d₀ + b * (d₁ + b * d₂)) = d₀ ^ e + d₁ ^ e + d₂ ^ e := by
  rw [happyFn_add_mul he hb hd₀, happyFn_two_digits he hb hd₁ hd₂, add_assoc]

private lemma happyFn_two_seven_of_three_digits {n d₀ d₁ d₂ : ℕ}
    (hn : n = d₀ + 7 * (d₁ + 7 * d₂)) (hd₀ : d₀ < 7) (hd₁ : d₁ < 7) (hd₂ : d₂ < 7) :
    happyFn 2 7 n = d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 := by
  rw [hn, happyFn_three_digits (by omega) (by omega) hd₀ hd₁ hd₂]

private lemma mem_map_val_children_two_seven_three {m : FiniteUnhappyCompVertex 2 7 3 [10]}
    {x d₀ d₁ d₂ : ℕ} (hx0 : 0 < x) (hxk : x < 7 ^ 3) (hx10 : x ≠ 10)
    (hdig : x = d₀ + 7 * (d₁ + 7 * d₂)) (hd₀ : d₀ < 7) (hd₁ : d₁ < 7) (hd₂ : d₂ < 7)
    (hsum : d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 = m.1) :
    x ∈ (finiteUnhappyChildrenFinset 2 7 3 [10] m).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  have hfn : happyFn 2 7 x = m.1 :=
    (happyFn_two_seven_of_three_digits hdig hd₀ hd₁ hd₂).trans hsum
  refine Finset.mem_map.mpr ⟨⟨x, isFiniteUnhappyCompVertex_of_happyFn (by omega)
    isUnhappyRootCycle_two_seven_10 hx0 hxk (hfn.symm ▸ m.2)⟩, ?_, rfl⟩
  exact (mem_finiteUnhappyChildrenFinset 2 7 3 [10] m _).mpr
    ⟨by simpa using hx10, hfn⟩

/-- Explicit enumeration of the $5$ children of $10$ in $\mathcal{C}_{2,7}^3[10]$: the $5$
non-root permutations $\{22, 52, 70, 148, 154\}$ of $(0, 1, 3)_7$. -/
theorem map_val_children_ten_in_two_seven_three :
    (finiteUnhappyChildrenFinset 2 7 3 [10] tenUnhappyVertex273).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      {22, 52, 70, 148, 154} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact mem_map_val_children_two_seven_three (d₀ := 1) (d₁ := 3) (d₂ := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    · exact mem_map_val_children_two_seven_three (d₀ := 3) (d₁ := 0) (d₂ := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    · exact mem_map_val_children_two_seven_three (d₀ := 0) (d₁ := 3) (d₂ := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    · exact mem_map_val_children_two_seven_three (d₀ := 1) (d₁ := 0) (d₂ := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    · exact mem_map_val_children_two_seven_three (d₀ := 0) (d₁ := 1) (d₂ := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
  · rw [Finset.card_map, card_children_ten_in_two_seven_three.1]
    decide

/-- Explicit enumeration of the $3$ children of $22$ in $\mathcal{C}_{2,7}^3[10]$: the $3$
permutations $\{122, 164, 170\}$ of $(2, 3, 3)_7$. -/
theorem map_val_children_twentyTwo_in_two_seven_three :
    (finiteUnhappyChildrenFinset 2 7 3 [10] twentyTwoUnhappyVertex273).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      {122, 164, 170} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_map_val_children_two_seven_three (d₀ := 3) (d₁ := 3) (d₂ := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    · exact mem_map_val_children_two_seven_three (d₀ := 3) (d₁ := 2) (d₂ := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    · exact mem_map_val_children_two_seven_three (d₀ := 2) (d₁ := 3) (d₂ := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
  · rw [Finset.card_map, card_children_twentyTwo_in_two_seven_three.1,
      card_children_twentyTwo_in_two_seven_three.2]
    decide

/-- Rooted-tree `childrenFinset` counts for `isTree_finiteUnhappyCompGraph_two_seven_10` rooted at
`tenUnhappyVertex273`: $5$ children at the cycle root $10$ and $3$ children at the non-cycle child
$22$. -/
theorem card_tree_children_in_two_seven_three :
    (isTree_finiteUnhappyCompGraph_two_seven_10.childrenFinset
        tenUnhappyVertex273 tenUnhappyVertex273).card = 5 ∧
      (isTree_finiteUnhappyCompGraph_two_seven_10.childrenFinset
        tenUnhappyVertex273 twentyTwoUnhappyVertex273).card = 3 := by
  have h1 : isTree_finiteUnhappyCompGraph_two_seven_10.childrenFinset
      tenUnhappyVertex273 tenUnhappyVertex273 =
      finiteUnhappyChildrenFinset 2 7 3 [10] tenUnhappyVertex273 :=
    childrenFinset_finiteUnhappyCompGraph_of_length_one (by omega)
      isUnhappyRootCycle_two_seven_10 (by omega) tenUnhappyVertex273
  have h2 : isTree_finiteUnhappyCompGraph_two_seven_10.childrenFinset
      tenUnhappyVertex273 twentyTwoUnhappyVertex273 =
      finiteUnhappyChildrenFinset 2 7 3 [10] twentyTwoUnhappyVertex273 :=
    childrenFinset_finiteUnhappyCompGraph_of_length_one (by omega)
      isUnhappyRootCycle_two_seven_10 (by omega) twentyTwoUnhappyVertex273
  rw [h1, h2]
  exact ⟨card_children_ten_in_two_seven_three.1,
    card_children_twentyTwo_in_two_seven_three.1.trans
      card_children_twentyTwo_in_two_seven_three.2⟩

end Papers.arxiv_2410_13990

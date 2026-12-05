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

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2410_13990.HappyFunction

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card

/-!
# The Infinite Happy Tree, Edge Addresses, and Finite Pruned Happy Trees

This module formalizes the tree approach to $e$-power $b$-happy numbers on canonical
`SimpleGraph` carriers:

1. **The infinite happy tree $\mathcal{T}_{e,b}$ (`HappyVertex`, `happyRoot`, `happyTree`,
   `isTree_happyTree`)**: vertices are the $e$-power $b$-happy numbers, rooted at $1$, with
   undirected edges joining distinct vertices $u \ne v$ whenever $S_{e,b}(u) = v$ or
   $S_{e,b}(v) = u$. For every base $b > 1$, $\mathcal{T}_{e,b}$ is a tree whose root-geodesic
   distance equals `happyHeight`, whose unique path from $v$ to the root traverses the exact
   $S_{e,b}$-orbit of $v$, whose parent map agrees with $S_{e,b}$ away from $1$, and whose children
   of $p$ are precisely the happy numbers $c \ne 1$ satisfying $S_{e,b}(c) = p$.
2. **Structural infinitude and absence of leaves (`setOf_happyHeight_eq_zero`,
   `infinite_setOf_happyHeight_eq`, `infinite_happyTree_level`, `infinite_children_happyTree`,
   `not_isMAry_happyTree`, `hasNoTerminalVertices_happyTree`, `nonempty_children_happyTree`)**:
   for $e > 0$ and $b > 1$, height $0$ consists solely of $\{1\}$, every positive height level is
   infinite, every vertex has infinitely many children (so $\mathcal{T}_{e,b}$ is not $m$-ary for
   any $m$), and $\mathcal{T}_{e,b}$ has no terminal vertices.
3. **Ordered child edge labels, addresses, vertex values, and the base-$30$ height-$61$ witness
   $2005$ (`happyEdgeLabel`, `happyAddress`, `happyVertexValue`, `happyHeight_two_thirty_2005`,
   `happyAddress_two_thirty_2005`, `happyVertexValue_two_thirty_2005`)**: $1$-indexed rank labels
   among siblings ordered in base $10$, unique root-to-vertex edge-label addresses of length equal
   to `happyHeight`, non-injectivity of address length on positive heights, vertex values summing
   the address, and verified evaluations for $965$, $1052$, and the $61$-step orbit of $2005$ in
   $\mathcal{T}_{2,30}$ via a general bounded $3$-digit quadratic preimage count.
4. **Finite $k$-digit pruned happy trees $\mathcal{T}_{e,b}^k$ (`IsFiniteHappyVertex`,
   `FiniteHappyVertex`, `finiteHappyRoot`, `finiteHappyTree`, `isTree_finiteHappyTree`,
   `card_childrenFinset_finiteHappyTree`)**: pruning $\mathcal{T}_{e,b}$ to happy numbers whose
   orbit to $1$ uses at most $k$ base-$b$ digits yields a finite decidable tree embedding into
   $\mathcal{T}_{e,b}$, preserving heights as root distances and identifying the children count of
   $m$ with the cardinality of $\{x \in [2, b^k) \mid S_{e,b}(x) = m\}$.

## Main declarations

* `HappyVertex`, `happyRoot`, `happyTree`, `isTree_happyTree`, `dist_happyRoot_eq_happyHeight`,
  `isChild_happyTree_iff`, `val_treeParent_happyTree`, `length_uniquePath_happyRoot`,
  `val_getVert_uniquePath_happyRoot`, `map_val_support_uniquePath_happyRoot`.
* `exists_one_lt_happyFn_eq`, `exists_happyHeight_eq`, `setOf_happyHeight_eq_zero`,
  `infinite_setOf_happyHeight_eq`, `infinite_happyTree_level`, `infinite_children_happyTree`,
  `not_isMAry_happyTree`, `nonempty_children_happyTree`, `hasNoTerminalVertices_happyTree`.
* `happyEdgeLabel`, `happyEdgeLabel_lt_happyEdgeLabel`,
  `card_filter_happyFn_two_eq_of_le_mul_sq`, `happyEdgeLabel_two_thirty_965`,
  `happyEdgeLabel_two_thirty_1052`, `happyAddressAux`, `happyAddress`, `length_happyAddress`,
  `happyAddress_injective_on_happy`, `exists_ne_happyAddress_length_eq`, `happyVertexValue`.
* `happyOrbitSeq2005`, `happyOrbitSeq2005_step`, `happyFn_two_thirty_iterate_61_2005`,
  `isHappyNumber_two_thirty_2005`, `happyHeight_two_thirty_2005`, `happyAddress_two_thirty_2005`,
  `happyVertexValue_two_thirty_2005`.
* `IsFiniteHappyVertex`, `finiteHappyVertexFinset`, `isFiniteHappyVertex_one`,
  `isFiniteHappyVertex_of_happyFn`, `isFiniteHappyVertex_iff_lt_pow`,
  `isFiniteHappyVertex_two_iff`, `FiniteHappyVertex`, `finiteHappyRoot`, `finiteHappyTree`,
  `finiteHappyTreeEmbedding`, `isTree_finiteHappyTree`, `dist_finiteHappyRoot_eq_happyHeight`,
  `isChild_finiteHappyTree_iff`, `card_childrenFinset_finiteHappyTree`.

## Source correspondence

* `arxiv_version.tex`, Section 3 (lines 224–241): `HappyVertex`, `happyRoot`, `happyTree`,
  `isTree_happyTree`, `dist_happyRoot_eq_happyHeight`, `isChild_happyTree_iff`,
  `val_treeParent_happyTree`, `length_uniquePath_happyRoot`, and
  `val_getVert_uniquePath_happyRoot`.
* `arxiv_version.tex`, Section 3, Example 3.1 (lines 249–258, 268–285): `happyEdgeLabel`,
  `happyEdgeLabel_two_thirty_965`, `happyEdgeLabel_two_thirty_1052`, `happyAddress`,
  `length_happyAddress`, `happyAddress_injective_on_happy`, `exists_ne_happyAddress_length_eq`,
  `happyVertexValue`, `happyOrbitSeq2005`, `isHappyNumber_two_thirty_2005`,
  `happyHeight_two_thirty_2005`, `happyAddress_two_thirty_2005`, and
  `happyVertexValue_two_thirty_2005`.
* `arxiv_version.tex`, Section 3 (lines 260–265): `setOf_happyHeight_eq_zero`,
  `infinite_setOf_happyHeight_eq`, `infinite_happyTree_level`, `infinite_children_happyTree`,
  `not_isMAry_happyTree`, `nonempty_children_happyTree`, and `hasNoTerminalVertices_happyTree`.
* `arxiv_version.tex`, Section 3.1 (lines 286–293): `IsFiniteHappyVertex`, `FiniteHappyVertex`,
  `finiteHappyRoot`, `finiteHappyTree`, `isTree_finiteHappyTree`,
  `dist_finiteHappyRoot_eq_happyHeight`, `isChild_finiteHappyTree_iff`,
  `card_childrenFinset_finiteHappyTree`, and `card_finiteHappyVertex_two`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13990

open SimpleGraph

/-! ### The infinite happy tree $\mathcal{T}_{e,b}$ -/

/-- The vertex type of the infinite happy tree $\mathcal{T}_{e,b}$, consisting of all $e$-power
$b$-happy numbers. -/
abbrev HappyVertex (e b : ℕ) : Type :=
  {n : ℕ // IsHappyNumber e b n}

/-- The root vertex $1$ of the infinite happy tree $\mathcal{T}_{e,b}$ for any base $b > 1$. -/
def happyRoot (e : ℕ) {b : ℕ} (hb : 1 < b) : HappyVertex e b :=
  ⟨1, isHappyNumber_one e hb⟩

/-- Definitional expansion of `happyRoot`. -/
theorem happyRoot_def (e : ℕ) {b : ℕ} (hb : 1 < b) :
    happyRoot e hb = ⟨1, isHappyNumber_one e hb⟩ :=
  rfl

@[simp, grind =]
theorem val_happyRoot (e : ℕ) {b : ℕ} (hb : 1 < b) : (happyRoot e hb).1 = 1 :=
  rfl

theorem eq_happyRoot_iff {e b : ℕ} (hb : 1 < b) {v : HappyVertex e b} :
    v = happyRoot e hb ↔ v.1 = 1 :=
  Subtype.ext_iff

/-- The infinite happy tree $\mathcal{T}_{e,b}$ on $e$-power $b$-happy numbers, where two distinct
vertices are adjacent if and only if one maps to the other under $S_{e,b}$. -/
def happyTree (e b : ℕ) : SimpleGraph (HappyVertex e b) where
  Adj u v := u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `happyTree`. -/
theorem happyTree_adj_def (e b : ℕ) (u v : HappyVertex e b) :
    (happyTree e b).Adj u v ↔ u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) :=
  Iff.rfl

@[simp, grind =]
theorem happyTree_adj (e b : ℕ) (u v : HappyVertex e b) :
    (happyTree e b).Adj u v ↔ u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) :=
  Iff.rfl

/-- Adjacency in `happyTree e b` is computably decidable. -/
instance instDecidableRelHappyTreeAdj (e b : ℕ) : DecidableRel (happyTree e b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)))

private lemma happyHeight_step_of_ne_of_happyFn_eq {e b x y : ℕ} (hb : 1 < b)
    (hx : IsHappyNumber e b x) (hne : x ≠ y) (hfn : happyFn e b x = y) :
    1 < x ∧ happyHeight e b x = happyHeight e b y + 1 := by
  have hxpos : 0 < x := hx.pos
  have hx1 : 1 < x := by
    by_contra hle
    have hx_eq : x = 1 := by omega
    subst hx_eq
    exact hne (by rw [← hfn, happyFn_one e hb])
  refine ⟨hx1, ?_⟩
  rw [← hfn]
  exact happyHeight_eq_succ hb hx hx1

private lemma happyTree_adj_eq_happyFn_of_happyHeight_le {e b : ℕ} (hb : 1 < b)
    {u w : HappyVertex e b} (hadj : (happyTree e b).Adj u w)
    (hle : happyHeight e b w.1 ≤ happyHeight e b u.1) :
    w.1 = happyFn e b u.1 := by
  obtain ⟨hne, hfn | hfn⟩ := hadj
  · exact hfn.symm
  · have hstep := happyHeight_step_of_ne_of_happyFn_eq hb w.2 (Subtype.ext_iff.not.mp hne.symm) hfn
    omega

private lemma happyVertex_step_adj (e : ℕ) {b : ℕ} (hb : 1 < b) (m : ℕ) (v : HappyVertex e b)
    (hm : (happyFn e b)^[m + 1] v.1 = 1) (hmin : ∀ j < m + 1, (happyFn e b)^[j] v.1 ≠ 1) :
    (happyTree e b).Adj v ⟨happyFn e b v.1, (isHappyNumber_happyFn_iff hb v.2.pos).mpr v.2⟩ := by
  refine ⟨?_, Or.inl rfl⟩
  intro heq
  have hv1 : v.1 ≠ 1 := by simpa using hmin 0 (Nat.zero_lt_succ m)
  have hfix : happyFn e b v.1 = v.1 := (congrArg Subtype.val heq).symm
  have hiter : (happyFn e b)^[m + 1] v.1 = v.1 := Function.iterate_fixed hfix (m + 1)
  exact hv1 (hiter.symm.trans hm)

private def happyOrbitWalkAux (e : ℕ) {b : ℕ} (hb : 1 < b) :
    ∀ (m : ℕ) (v : HappyVertex e b),
      (happyFn e b)^[m] v.1 = 1 → (∀ j < m, (happyFn e b)^[j] v.1 ≠ 1) →
      (happyTree e b).Walk v (happyRoot e hb)
  | 0, v, hm, _ =>
    Walk.nil.copy rfl (Subtype.ext (by simpa using hm))
  | m + 1, v, hm, hmin =>
    Walk.cons (happyVertex_step_adj e hb m v hm hmin)
      (happyOrbitWalkAux e hb m
        ⟨happyFn e b v.1, (isHappyNumber_happyFn_iff hb v.2.pos).mpr v.2⟩
        (by simpa [Function.iterate_succ_apply] using hm)
        (fun j hj ↦ by
          simpa [Function.iterate_succ_apply] using hmin (j + 1) (Nat.succ_lt_succ hj)))

private lemma length_happyOrbitWalkAux (e : ℕ) {b : ℕ} (hb : 1 < b) :
    ∀ (m : ℕ) (v : HappyVertex e b) (hm : (happyFn e b)^[m] v.1 = 1)
      (hmin : ∀ j < m, (happyFn e b)^[j] v.1 ≠ 1),
      (happyOrbitWalkAux e hb m v hm hmin).length = m
  | 0, _, _, _ => by simp [happyOrbitWalkAux]
  | m + 1, v, hm, hmin => by
    rw [happyOrbitWalkAux, Walk.length_cons, length_happyOrbitWalkAux e hb m]

private lemma val_getVert_happyOrbitWalkAux (e : ℕ) {b : ℕ} (hb : 1 < b) :
    ∀ (m : ℕ) (v : HappyVertex e b) (hm : (happyFn e b)^[m] v.1 = 1)
      (hmin : ∀ j < m, (happyFn e b)^[j] v.1 ≠ 1) {j : ℕ} (_ : j ≤ m),
      ((happyOrbitWalkAux e hb m v hm hmin).getVert j).1 = (happyFn e b)^[j] v.1
  | 0, v, hm, _, j, hj => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [happyOrbitWalkAux]
  | m + 1, _, _, _, 0, _ => by
    simp [happyOrbitWalkAux]
  | m + 1, v, hm, hmin, j + 1, hj => by
    rw [happyOrbitWalkAux, Walk.getVert_cons_succ,
      val_getVert_happyOrbitWalkAux e hb m _ _ _ (Nat.le_of_succ_le_succ hj),
      Function.iterate_succ_apply]

private lemma iterate_ne_of_lt_of_ne_one {e b n i₁ i₂ : ℕ} (hb : 1 < b)
    (hn : IsHappyNumber e b n) (hlt : i₁ < i₂) (hne1 : (happyFn e b)^[i₁] n ≠ 1) :
    (happyFn e b)^[i₁] n ≠ (happyFn e b)^[i₂] n := by
  intro heq
  let x := (happyFn e b)^[i₁] n
  have hx_happy : IsHappyNumber e b x := (isHappyNumber_iterate_iff hb hn.pos i₁).mpr hn
  have hx_gt1 : 1 < x := by
    have := hx_happy.pos
    omega
  have hper : IsPeriodicHappyPoint e b x :=
    ⟨hx_gt1, i₂ - i₁, by omega, by
      dsimp [x]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm]⟩
  exact (hper.isUnhappyNumber hb).not_isHappyNumber hx_happy

private lemma isPath_happyOrbitWalkAux (e : ℕ) {b : ℕ} (hb : 1 < b) :
    ∀ (m : ℕ) (v : HappyVertex e b) (hm : (happyFn e b)^[m] v.1 = 1)
      (hmin : ∀ j < m, (happyFn e b)^[j] v.1 ≠ 1),
      (happyOrbitWalkAux e hb m v hm hmin).IsPath
  | 0, _, _, _ => by
    rw [happyOrbitWalkAux]
    simp
  | m + 1, v, hm, hmin => by
    rw [happyOrbitWalkAux, Walk.cons_isPath_iff]
    refine ⟨isPath_happyOrbitWalkAux e hb m _ _ _, fun hmem ↦ ?_⟩
    obtain ⟨j, hj_eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rw [length_happyOrbitWalkAux] at hj
    have hper_eq : v.1 = (happyFn e b)^[j + 1] v.1 := by
      have h1 := (congrArg Subtype.val hj_eq).symm
      rw [val_getVert_happyOrbitWalkAux e hb m _ _ _ hj] at h1
      rwa [Function.iterate_succ_apply]
    exact iterate_ne_of_lt_of_ne_one hb v.2 (Nat.succ_pos j)
      (hmin 0 (Nat.zero_lt_succ m)) hper_eq

private noncomputable def happyOrbitPath (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    (happyTree e b).Walk v (happyRoot e hb) :=
  happyOrbitWalkAux e hb (happyHeight e b v.1) v
    (happyFn_iterate_happyHeight v.2)
    (fun _ hj ↦ iterate_ne_one_of_lt_happyHeight hj)

private lemma isPath_happyOrbitPath (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    (happyOrbitPath e hb v).IsPath :=
  isPath_happyOrbitWalkAux e hb _ _ _ _

private lemma length_happyOrbitPath (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    (happyOrbitPath e hb v).length = happyHeight e b v.1 :=
  length_happyOrbitWalkAux e hb _ _ _ _

private lemma val_getVert_happyOrbitPath (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b)
    {j : ℕ} (hj : j ≤ happyHeight e b v.1) :
    ((happyOrbitPath e hb v).getVert j).1 = (happyFn e b)^[j] v.1 :=
  val_getVert_happyOrbitWalkAux e hb _ _ _ _ hj

/-- For every base $b > 1$ and exponent $e$, the infinite happy graph $\mathcal{T}_{e,b}$ is a
tree. -/
theorem isTree_happyTree (e : ℕ) {b : ℕ} (hb : 1 < b) : (happyTree e b).IsTree where
  connected :=
    { preconnected := fun u w ↦
        ⟨(happyOrbitPath e hb u).append (happyOrbitPath e hb w).reverse⟩
      nonempty := ⟨happyRoot e hb⟩ }
  isAcyclic := by
    classical
    intro w c hc
    obtain ⟨u, hu_mem, humax⟩ :=
      c.support.toFinset.exists_max_image (fun z : HappyVertex e b ↦ happyHeight e b z.1)
        ⟨w, List.mem_toFinset.mpr c.start_mem_support⟩
    have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
    let p := c.rotate u hu
    have hp : p.IsCycle := hc.rotate hu
    have hsnd_mem : p.snd ∈ c.support :=
      (c.mem_support_rotate_iff u hu).mp (p.getVert_mem_support 1)
    have hpen_mem : p.penultimate ∈ c.support :=
      (c.mem_support_rotate_iff u hu).mp (p.getVert_mem_support (p.length - 1))
    have hsnd_eq : p.snd.1 = happyFn e b u.1 :=
      happyTree_adj_eq_happyFn_of_happyHeight_le hb (p.adj_snd hp.not_nil)
        (humax p.snd (List.mem_toFinset.mpr hsnd_mem))
    have hpen_eq : p.penultimate.1 = happyFn e b u.1 :=
      happyTree_adj_eq_happyFn_of_happyHeight_le hb (p.adj_penultimate hp.not_nil).symm
        (humax p.penultimate (List.mem_toFinset.mpr hpen_mem))
    exact hp.snd_ne_penultimate (Subtype.ext (hsnd_eq.trans hpen_eq.symm))

private lemma happyOrbitPath_eq_uniquePath (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    happyOrbitPath e hb v = (isTree_happyTree e hb).uniquePath v (happyRoot e hb) :=
  (isTree_happyTree e hb).uniquePath_eq_of_isPath (isPath_happyOrbitPath e hb v)

/-- The unique simple path in $\mathcal{T}_{e,b}$ from $v$ to the root $1$ has length equal to the
happy height of $v$. -/
theorem length_uniquePath_happyRoot (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    ((isTree_happyTree e hb).uniquePath v (happyRoot e hb)).length = happyHeight e b v.1 := by
  rw [← happyOrbitPath_eq_uniquePath e hb v, length_happyOrbitPath]

/-- Along the unique path in $\mathcal{T}_{e,b}$ from $v$ to the root $1$, the $j$-th vertex equals
the $j$-th iterate $S_{e,b}^j(v)$ for every $j \le \mathrm{happyHeight}(e, b, v)$. -/
theorem val_getVert_uniquePath_happyRoot (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b)
    {j : ℕ} (hj : j ≤ happyHeight e b v.1) :
    (((isTree_happyTree e hb).uniquePath v (happyRoot e hb)).getVert j).1 =
      (happyFn e b)^[j] v.1 := by
  rw [← happyOrbitPath_eq_uniquePath e hb v]
  exact val_getVert_happyOrbitPath e hb v hj

private lemma support_eq_map_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      p.support = (List.range (p.length + 1)).map p.getVert
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    rw [Walk.support_cons, Walk.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact support_eq_map_getVert q

/-- The support of the unique path in $\mathcal{T}_{e,b}$ from $v$ to the root $1$ lists the exact
forward $S_{e,b}$-orbit $[v, S_{e,b}(v), \dots, S_{e,b}^h(v) = 1]$. -/
theorem map_val_support_uniquePath_happyRoot (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    ((isTree_happyTree e hb).uniquePath v (happyRoot e hb)).support.map Subtype.val =
      (List.range (happyHeight e b v.1 + 1)).map (fun j ↦ (happyFn e b)^[j] v.1) := by
  rw [support_eq_map_getVert, List.map_map, length_uniquePath_happyRoot]
  refine List.map_congr_left fun j hj ↦ ?_
  exact val_getVert_uniquePath_happyRoot e hb v (Nat.lt_succ_iff.mp (List.mem_range.mp hj))

/-- Geodesic distance in $\mathcal{T}_{e,b}$ from $v$ to the root $1$ equals `happyHeight e b v`. -/
theorem dist_happyRoot_right (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    (happyTree e b).dist v (happyRoot e hb) = happyHeight e b v.1 := by
  rw [← (isTree_happyTree e hb).uniquePath_length_eq_dist, length_uniquePath_happyRoot]

/-- Geodesic distance in $\mathcal{T}_{e,b}$ from the root $1$ to $v$ equals `happyHeight e b v`. -/
theorem dist_happyRoot_eq_happyHeight (e : ℕ) {b : ℕ} (hb : 1 < b) (v : HappyVertex e b) :
    (happyTree e b).dist (happyRoot e hb) v = happyHeight e b v.1 := by
  rw [dist_comm, dist_happyRoot_right]

/-- In $\mathcal{T}_{e,b}$ rooted at $1$, vertex $c$ is a child of $p$ if and only if $c \ne 1$ and
$S_{e,b}(c) = p$. -/
theorem isChild_happyTree_iff (e : ℕ) {b : ℕ} (hb : 1 < b) (p c : HappyVertex e b) :
    (isTree_happyTree e hb).IsChild (happyRoot e hb) p c ↔
      c.1 ≠ 1 ∧ happyFn e b c.1 = p.1 := by
  rw [(isTree_happyTree e hb).isChild_iff_adj_and_dist_eq,
    dist_happyRoot_eq_happyHeight, dist_happyRoot_eq_happyHeight, happyTree_adj]
  constructor
  · rintro ⟨⟨hne, hfn | hfn⟩, hht⟩
    · have hstep := happyHeight_step_of_ne_of_happyFn_eq hb p.2 (Subtype.ext_iff.not.mp hne) hfn
      omega
    · refine ⟨?_, hfn⟩
      intro hc1
      rw [hc1, happyHeight_one] at hht
      omega
  · rintro ⟨hc1, hfn⟩
    have hc_gt : 1 < c.1 := by
      have hpos := c.2.pos
      omega
    have hht : happyHeight e b c.1 = happyHeight e b p.1 + 1 := by
      rw [← hfn]
      exact happyHeight_eq_succ hb c.2 hc_gt
    have hne : p ≠ c := by
      intro heq
      rw [heq] at hht
      omega
    exact ⟨⟨hne, Or.inr hfn⟩, hht⟩

/-- Away from the root $1$, the rooted-tree parent in $\mathcal{T}_{e,b}$ evaluates to $S_{e,b}$. -/
theorem val_treeParent_happyTree (e : ℕ) {b : ℕ} (hb : 1 < b) {v : HappyVertex e b}
    (hv : v ≠ happyRoot e hb) :
    ((isTree_happyTree e hb).treeParent (happyRoot e hb) v).1 = happyFn e b v.1 := by
  let p : HappyVertex e b := ⟨happyFn e b v.1, (isHappyNumber_happyFn_iff hb v.2.pos).mpr v.2⟩
  have hv1 : v.1 ≠ 1 := (eq_happyRoot_iff hb).not.mp hv
  have hchild : (isTree_happyTree e hb).IsChild (happyRoot e hb) p v :=
    (isChild_happyTree_iff e hb p v).mpr ⟨hv1, rfl⟩
  rw [(isTree_happyTree e hb).isAncestor_treeParent_of_isChild hchild]

/-! ### Infinitude of positive height levels, non-$m$-arity, and absence of leaves -/

/-- For $e > 0$ and $b > 1$, every positive integer $m$ has a preimage $x > 1$ under $S_{e,b}$. -/
theorem exists_one_lt_happyFn_eq {e b m : ℕ} (he : 0 < e) (hb : 1 < b) (hm : 0 < m) :
    ∃ x : ℕ, 1 < x ∧ happyFn e b x = m := by
  rcases eq_or_ne m 1 with rfl | hm1
  · exact ⟨b, hb, by simpa using happyFn_pow_base he hb 1⟩
  · have hm2 : 2 ≤ m := by omega
    refine ⟨Nat.ofDigits b (List.replicate m 1), ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [List.replicate_succ, List.replicate_succ, Nat.ofDigits_cons, Nat.ofDigits_cons]
      have hge : 1 ≤ 1 + b * Nat.ofDigits b (List.replicate k 1) := by omega
      nlinarith
    · rw [happyFn_ofDigits he hb]
      · simp
      · intro d hd
        rw [List.eq_of_mem_replicate hd]
        exact hb

/-- For $e > 0$ and $b > 1$, there exists an $e$-power $b$-happy number of every height
$h \in \mathbb{N}$. -/
theorem exists_happyHeight_eq {e b : ℕ} (he : 0 < e) (hb : 1 < b) (h : ℕ) :
    ∃ n : ℕ, IsHappyNumber e b n ∧ happyHeight e b n = h := by
  induction h with
  | zero => exact ⟨1, isHappyNumber_one e hb, happyHeight_one e b⟩
  | succ h ih =>
    obtain ⟨m, hm_happy, hm_ht⟩ := ih
    obtain ⟨x, hx1, hxfn⟩ := exists_one_lt_happyFn_eq he hb hm_happy.pos
    have hx_happy : IsHappyNumber e b x :=
      (isHappyNumber_happyFn_iff hb (by omega)).mp (hxfn.symm ▸ hm_happy)
    refine ⟨x, hx_happy, ?_⟩
    rw [happyHeight_eq_succ hb hx_happy hx1, hxfn, hm_ht]

/-- For $b > 1$, the set of $e$-power $b$-happy numbers of height $0$ is the singleton $\{1\}$. -/
theorem setOf_happyHeight_eq_zero {e b : ℕ} (hb : 1 < b) :
    {n : ℕ | IsHappyNumber e b n ∧ happyHeight e b n = 0} = {1} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hn, h0⟩ ↦ (happyHeight_eq_zero_iff hn).mp h0,
    fun h ↦ h ▸ ⟨isHappyNumber_one e hb, happyHeight_one e b⟩⟩

private lemma mul_pow_base_injective {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    Function.Injective (fun r : ℕ ↦ n * b ^ r) := by
  intro r₁ r₂ heq
  exact Nat.pow_right_injective hb (Nat.mul_left_cancel hn heq)

/-- For $e > 0$, $b > 1$, and any positive height $h > 0$, there are infinitely many $e$-power
$b$-happy numbers of height $h$. -/
theorem infinite_setOf_happyHeight_eq {e b h : ℕ} (he : 0 < e) (hb : 1 < b) (hh : 0 < h) :
    {n : ℕ | IsHappyNumber e b n ∧ happyHeight e b n = h}.Infinite := by
  obtain ⟨n₀, hn₀, hht₀⟩ := exists_happyHeight_eq he hb h
  have hn₀_gt : 1 < n₀ := by
    have hpos := hn₀.pos
    have hne1 : n₀ ≠ 1 := by
      rintro rfl
      rw [happyHeight_one] at hht₀
      omega
    omega
  refine (Set.infinite_range_of_injective (mul_pow_base_injective hb hn₀.pos)).mono ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨isHappyNumber_mul_pow_base he hb hn₀ r,
    (happyHeight_mul_pow_base he hb hn₀ hn₀_gt).trans hht₀⟩

/-- For $e > 0$, $b > 1$, and $h > 0$, level $h$ of the happy tree $\mathcal{T}_{e,b}$ contains
infinitely many vertices. -/
theorem infinite_happyTree_level {e b h : ℕ} (he : 0 < e) (hb : 1 < b) (hh : 0 < h) :
    {v : HappyVertex e b | (happyTree e b).dist (happyRoot e hb) v = h}.Infinite := by
  refine Set.Infinite.of_image Subtype.val ((infinite_setOf_happyHeight_eq he hb hh).mono ?_)
  rintro n ⟨hn, hht⟩
  exact ⟨⟨n, hn⟩, by simpa [dist_happyRoot_eq_happyHeight] using hht, rfl⟩

/-- For $e > 0$ and $b > 1$, every vertex of $\mathcal{T}_{e,b}$ has infinitely many children. -/
theorem infinite_children_happyTree {e b : ℕ} (he : 0 < e) (hb : 1 < b) (v : HappyVertex e b) :
    ((isTree_happyTree e hb).children (happyRoot e hb) v).Infinite := by
  obtain ⟨c₀, hc₀_gt, hc₀_fn⟩ := exists_one_lt_happyFn_eq he hb v.2.pos
  have hc₀_happy : IsHappyNumber e b c₀ :=
    (isHappyNumber_happyFn_iff hb (by omega)).mp (hc₀_fn.symm ▸ v.2)
  let g : ℕ → HappyVertex e b := fun r ↦
    ⟨c₀ * b ^ r, isHappyNumber_mul_pow_base he hb hc₀_happy r⟩
  have hinj : Function.Injective g := fun r₁ r₂ heq ↦
    mul_pow_base_injective hb (by omega) (congrArg Subtype.val heq)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨r, rfl⟩
  rw [IsTree.mem_children_iff, isChild_happyTree_iff]
  have hpow : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
  exact ⟨by dsimp [g]; nlinarith, (happyFn_mul_pow_base he hb r).trans hc₀_fn⟩

/-- For $e > 0$ and $b > 1$, the happy tree $\mathcal{T}_{e,b}$ is not an $m$-ary tree for any
natural number $m$: the children count of any vertex is unbounded by $m$. -/
theorem not_isMAry_happyTree {e b : ℕ} (he : 0 < e) (hb : 1 < b) (m : ℕ) :
    ¬ ∀ v : HappyVertex e b,
      ((isTree_happyTree e hb).children (happyRoot e hb) v).encard ≤ m := by
  intro hall
  have hle := hall (happyRoot e hb)
  rw [(infinite_children_happyTree he hb (happyRoot e hb)).encard_eq] at hle
  exact ENat.natCast_ne_top m (top_le_iff.mp hle)

/-- For $e > 0$ and $b > 1$, every vertex of $\mathcal{T}_{e,b}$ has at least one child. -/
theorem nonempty_children_happyTree {e b : ℕ} (he : 0 < e) (hb : 1 < b) (v : HappyVertex e b) :
    ((isTree_happyTree e hb).children (happyRoot e hb) v).Nonempty :=
  (infinite_children_happyTree he hb v).nonempty

/-- For $e > 0$ and $b > 1$, the infinite happy tree $\mathcal{T}_{e,b}$ has no terminal (leaf)
vertices. -/
theorem hasNoTerminalVertices_happyTree {e b : ℕ} (he : 0 < e) (hb : 1 < b) :
    (happyTree e b).HasNoTerminalVertices := by
  have hnt : Nontrivial (HappyVertex e b) :=
    ⟨happyRoot e hb, ⟨b, isHappyNumber_base he hb⟩, fun heq ↦ by
      have := congrArg Subtype.val heq
      dsimp at this
      omega⟩
  rw [(isTree_happyTree e hb).hasNoTerminalVertices_iff_children (happyRoot e hb)]
  exact ⟨(infinite_children_happyTree he hb (happyRoot e hb)).nontrivial,
    fun w _ ↦ nonempty_children_happyTree he hb w⟩

/-! ### Edge labels, addresses, and vertex values -/

/-- The $1$-indexed left-to-right sibling rank of $n$ among all integers $y \ge 2$ sharing the same
parent $S_{e,b}(y) = S_{e,b}(n)$ (defaulting to $0$ for $n \le 1$). -/
def happyEdgeLabel (e b n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else ((Finset.Ico 2 n).filter (fun y ↦ happyFn e b y = happyFn e b n)).card + 1

/-- Definitional expansion of `happyEdgeLabel`. -/
theorem happyEdgeLabel_def (e b n : ℕ) :
    happyEdgeLabel e b n =
      if n ≤ 1 then 0
      else ((Finset.Ico 2 n).filter (fun y ↦ happyFn e b y = happyFn e b n)).card + 1 :=
  rfl

@[simp, grind =]
theorem happyEdgeLabel_zero (e b : ℕ) : happyEdgeLabel e b 0 = 0 :=
  rfl

@[simp, grind =]
theorem happyEdgeLabel_one (e b : ℕ) : happyEdgeLabel e b 1 = 0 :=
  rfl

theorem happyEdgeLabel_of_one_lt {e b n : ℕ} (hn : 1 < n) :
    happyEdgeLabel e b n =
      ((Finset.Ico 2 n).filter (fun y ↦ happyFn e b y = happyFn e b n)).card + 1 := by
  have hnot : ¬ n ≤ 1 := by omega
  simp [happyEdgeLabel_def, hnot]

/-- Every integer $n > 1$ has strictly positive edge label. -/
theorem happyEdgeLabel_pos_of_one_lt {e b n : ℕ} (hn : 1 < n) : 0 < happyEdgeLabel e b n := by
  rw [happyEdgeLabel_of_one_lt hn]
  exact Nat.succ_pos _

/-- Sibling edge labels are strictly increasing with respect to the natural base-$10$ order on
children of the same parent. -/
theorem happyEdgeLabel_lt_happyEdgeLabel {e b c₁ c₂ : ℕ} (hc₁ : 1 < c₁) (hlt : c₁ < c₂)
    (hfn : happyFn e b c₁ = happyFn e b c₂) :
    happyEdgeLabel e b c₁ < happyEdgeLabel e b c₂ := by
  rw [happyEdgeLabel_of_one_lt hc₁, happyEdgeLabel_of_one_lt (lt_trans hc₁ hlt)]
  refine Nat.succ_lt_succ (Finset.card_lt_card ?_)
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c₁, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hlt⟩, hfn⟩
    · simp
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy ⊢
    exact ⟨⟨hy.1.1, lt_trans hy.1.2 hlt⟩, hy.2.trans hfn⟩

/-- Among integers $> 1$ with the same parent under $S_{e,b}$, the edge label uniquely determines
the child. -/
theorem eq_of_happyEdgeLabel_eq_of_happyFn_eq {e b c₁ c₂ : ℕ} (hc₁ : 1 < c₁) (hc₂ : 1 < c₂)
    (hfn : happyFn e b c₁ = happyFn e b c₂) (hlab : happyEdgeLabel e b c₁ = happyEdgeLabel e b c₂) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact absurd hlab (happyEdgeLabel_lt_happyEdgeLabel hc₁ hlt hfn).ne
  · rfl
  · exact absurd hlab.symm (happyEdgeLabel_lt_happyEdgeLabel hc₂ hgt hfn.symm).ne

private lemma base_three_digits_unique {b a₀ a₁ a₂ c₀ c₁ c₂ : ℕ}
    (ha₀ : a₀ < b) (ha₁ : a₁ < b) (hc₀ : c₀ < b) (hc₁ : c₁ < b)
    (heq : a₀ + b * (a₁ + b * a₂) = c₀ + b * (c₁ + b * c₂)) :
    a₀ = c₀ ∧ a₁ = c₁ ∧ a₂ = c₂ := by
  have hb0 : 0 < b := by omega
  have hmod₀ : (a₀ + b * (a₁ + b * a₂)) % b = (c₀ + b * (c₁ + b * c₂)) % b :=
    congrArg (· % b) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha₀, Nat.mod_eq_of_lt hc₀] at hmod₀
  have hdiv₀ : (a₀ + b * (a₁ + b * a₂)) / b = (c₀ + b * (c₁ + b * c₂)) / b :=
    congrArg (· / b) heq
  rw [Nat.add_mul_div_left _ _ hb0, Nat.add_mul_div_left _ _ hb0,
    Nat.div_eq_zero_iff.mpr (Or.inr ha₀), Nat.div_eq_zero_iff.mpr (Or.inr hc₀),
    zero_add, zero_add] at hdiv₀
  have hmod₁ : (a₁ + b * a₂) % b = (c₁ + b * c₂) % b := congrArg (· % b) hdiv₀
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt hc₁] at hmod₁
  have hdiv₁ : (a₁ + b * a₂) / b = (c₁ + b * c₂) / b := congrArg (· / b) hdiv₀
  rw [Nat.add_mul_div_left _ _ hb0, Nat.add_mul_div_left _ _ hb0,
    Nat.div_eq_zero_iff.mpr (Or.inr ha₁), Nat.div_eq_zero_iff.mpr (Or.inr hc₁),
    zero_add, zero_add] at hdiv₁
  exact ⟨hmod₀, hmod₁, hdiv₁⟩

/-- For any base $b > 1$, leading-digit bound $c \le b$, cutoff $n \le c b^2$, and target $p$, the
number of quadratic happy preimages $y \in [2, n)$ with $S_{2,b}(y) = p$ equals the number of
most-significant digit pairs $(d_2, d_1) \in [0, c) \times [0, b)$ whose residual $p - (d_2^2 +
d_1^2)$ is a square $d_0^2$ with $d_0 < b$ and $2 \le d_0 + b(d_1 + b d_2) < n$. -/
theorem card_filter_happyFn_two_eq_of_le_mul_sq {b c n : ℕ} (hb : 1 < b) (hc : c ≤ b)
    (hn : n ≤ c * b ^ 2) (p : ℕ) :
    ((Finset.Ico 2 n).filter (fun y ↦ happyFn 2 b y = p)).card =
      ((Finset.range c ×ˢ Finset.range b).filter fun x ↦
        let r := p - (x.1 ^ 2 + x.2 ^ 2)
        let d₀ := Nat.sqrt r
        x.1 ^ 2 + x.2 ^ 2 ≤ p ∧ d₀ < b ∧ d₀ ^ 2 = r ∧
          2 ≤ d₀ + b * (x.2 + b * x.1) ∧ d₀ + b * (x.2 + b * x.1) < n).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ Nat.sqrt (p - (x.1 ^ 2 + x.2 ^ 2)) + b * (x.2 + b * x.1))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hx ⊢
    obtain ⟨⟨hx1, hx2⟩, hle, hd₀b, hd₀sq, hge2, hltn⟩ := hx
    refine ⟨⟨hge2, hltn⟩, ?_⟩
    rw [happyFn_add_mul (by omega) hb hd₀b,
      happyFn_two_digits (by omega) hb hx2 (lt_of_lt_of_le hx1 hc), hd₀sq]
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
    have huniq := base_three_digits_unique hx₁.2.2.1 hx₁.1.2 hx₂.2.2.1 hx₂.1.2 heq
    exact Prod.ext huniq.2.2 huniq.2.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    obtain ⟨⟨hy2, hyn⟩, hyfn⟩ := hy
    let d₀ := y % b
    let d₁ := (y / b) % b
    let d₂ := y / b / b
    have hb0 : 0 < b := by omega
    have hd₀ : d₀ < b := Nat.mod_lt y hb0
    have hd₁ : d₁ < b := Nat.mod_lt (y / b) hb0
    have hd₂ : d₂ < c := by
      have hlt : y < b * (b * c) := by
        calc y < n := hyn
          _ ≤ c * b ^ 2 := hn
          _ = b * (b * c) := by ring
      have hdiv1 : y / b < b * c := Nat.div_lt_of_lt_mul hlt
      exact Nat.div_lt_of_lt_mul hdiv1
    have hy_decomp : d₀ + b * (d₁ + b * d₂) = y := by
      calc d₀ + b * (d₁ + b * d₂)
          = y % b + b * ((y / b) % b + b * (y / b / b)) := rfl
        _ = y % b + b * (y / b) := by rw [Nat.mod_add_div]
        _ = y := Nat.mod_add_div y b
    have hsum_sq : d₀ ^ 2 + (d₁ ^ 2 + d₂ ^ 2) = p := by
      rw [← happyFn_two_digits (by omega) hb hd₁ (lt_of_lt_of_le hd₂ hc),
        ← happyFn_add_mul (by omega) hb hd₀, hy_decomp, hyfn]
    have hle_p : d₂ ^ 2 + d₁ ^ 2 ≤ p := by omega
    have hr_eq : p - (d₂ ^ 2 + d₁ ^ 2) = d₀ ^ 2 := by omega
    have hsqrt_eq : Nat.sqrt (p - (d₂ ^ 2 + d₁ ^ 2)) = d₀ := by
      rw [hr_eq, sq, Nat.sqrt_eq]
    refine ⟨(d₂, d₁), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hd₂, hd₁⟩, hle_p, ?_, ?_, ?_, ?_⟩
      · rwa [hsqrt_eq]
      · rw [hsqrt_eq, hr_eq]
      · rwa [hsqrt_eq, hy_decomp]
      · rwa [hsqrt_eq, hy_decomp]
    · dsimp only
      rw [hsqrt_eq, hy_decomp]

private def binSqrt : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, r =>
    let mid := lo + 2 ^ k
    if mid * mid ≤ r then binSqrt k mid r else binSqrt k lo r

private lemma binSqrt_spec :
    ∀ (k lo r : ℕ), lo * lo ≤ r → r < (lo + 2 ^ k) * (lo + 2 ^ k) →
      binSqrt k lo r * binSqrt k lo r ≤ r ∧
        r < (binSqrt k lo r + 1) * (binSqrt k lo r + 1)
  | 0, lo, r, hlo, hhi => by
    simpa [binSqrt] using ⟨hlo, hhi⟩
  | k + 1, lo, r, hlo, hhi => by
    rw [binSqrt]
    have hpow : lo + 2 ^ (k + 1) = lo + 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    split_ifs with hmid
    · exact binSqrt_spec k (lo + 2 ^ k) r hmid (by rwa [← hpow])
    · exact binSqrt_spec k lo r hlo (by simpa using hmid)

private lemma binSqrt_eq_sqrt {k r : ℕ} (hr : r < 2 ^ k * 2 ^ k) :
    binSqrt k 0 r = Nat.sqrt r := by
  obtain ⟨hle, hlt⟩ := binSqrt_spec k 0 r (Nat.zero_le r) (by simpa using hr)
  exact le_antisymm (Nat.le_sqrt.mpr hle) (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hlt))

private def fastQuadEdgeLabel (s c b n p : ℕ) : ℕ :=
  ((List.product (List.range c) (List.range b)).countP fun x ↦
    let r := p - (x.1 ^ 2 + x.2 ^ 2)
    let d₀ := binSqrt s 0 r
    decide (x.1 ^ 2 + x.2 ^ 2 ≤ p ∧ d₀ < b ∧ d₀ ^ 2 = r ∧
      2 ≤ d₀ + b * (x.2 + b * x.1) ∧ d₀ + b * (x.2 + b * x.1) < n)) + 1

private lemma happyEdgeLabel_two_eq_fastQuadEdgeLabel {s b c n p : ℕ}
    (hb : 1 < b) (hc : c ≤ b) (hn1 : 1 < n) (hn : n ≤ c * b ^ 2)
    (hfn : happyFn 2 b n = p) (hp : p < 2 ^ s * 2 ^ s) :
    happyEdgeLabel 2 b n = fastQuadEdgeLabel s c b n p := by
  rw [happyEdgeLabel_of_one_lt hn1, hfn, card_filter_happyFn_two_eq_of_le_mul_sq hb hc hn p,
    fastQuadEdgeLabel]
  congr 1
  have htoFinset : (List.product (List.range c) (List.range b)).toFinset =
      Finset.range c ×ˢ Finset.range b := by
    ext ⟨x, y⟩
    simp
  have hnodup : (List.product (List.range c) (List.range b)).Nodup :=
    List.Nodup.product List.nodup_range List.nodup_range
  rw [← htoFinset, hnodup.card_eq_countP]
  refine List.countP_congr fun x _ ↦ ?_
  have hr : p - (x.1 ^ 2 + x.2 ^ 2) < 2 ^ s * 2 ^ s := lt_of_le_of_lt (Nat.sub_le _ _) hp
  simp [binSqrt_eq_sqrt hr]

/-- In $\mathcal{T}_{2,30}$, the vertex $965 = (1, 2, 5)_{30}$ is the smallest child of $30$, so its
edge label is $1$. -/
theorem happyEdgeLabel_two_thirty_965 : happyEdgeLabel 2 30 965 = 1 := by
  rw [happyEdgeLabel_two_eq_fastQuadEdgeLabel (s := 6) (c := 3) (p := 30)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)]
  decide

/-- In $\mathcal{T}_{2,30}$, the vertex $1052 = (1, 5, 2)_{30}$ is the second child of $30$, so its
edge label is $2$. -/
theorem happyEdgeLabel_two_thirty_1052 : happyEdgeLabel 2 30 1052 = 2 := by
  rw [happyEdgeLabel_two_eq_fastQuadEdgeLabel (s := 6) (c := 3) (p := 30)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)]
  decide

/-- Fuel-bounded auxiliary recursion accumulating the root-to-vertex edge-label address along
iterates of $S_{e,b}$. -/
def happyAddressAux (e b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n =>
    if n ≤ 1 then []
    else happyAddressAux e b k (happyFn e b n) ++ [happyEdgeLabel e b n]

@[simp, grind =]
theorem happyAddressAux_zero (e b n : ℕ) : happyAddressAux e b 0 n = [] :=
  rfl

theorem happyAddressAux_succ (e b k n : ℕ) :
    happyAddressAux e b (k + 1) n =
      if n ≤ 1 then []
      else happyAddressAux e b k (happyFn e b n) ++ [happyEdgeLabel e b n] :=
  rfl

/-- The root-to-vertex edge-label address of $n$ in $\mathcal{T}_{e,b}$, ordered from the edge
incident to the root $1$ up to the edge entering $n$. -/
noncomputable def happyAddress (e b n : ℕ) : List ℕ :=
  happyAddressAux e b (happyHeight e b n) n

/-- Definitional expansion of `happyAddress`. -/
theorem happyAddress_def (e b n : ℕ) :
    happyAddress e b n = happyAddressAux e b (happyHeight e b n) n :=
  rfl

/-- Whenever $S_{e,b}^h(n) = 1$ with all strictly earlier iterates $> 1$ (and $n > 0$),
`happyAddress e b n` coincides with the computable $h$-step evaluation `happyAddressAux e b h n`. -/
theorem happyAddress_eq_happyAddressAux_of_iterate {e b n h : ℕ} (hb : 1 < b) (hn0 : 0 < n)
    (hh : (happyFn e b)^[h] n = 1) (hmin : ∀ j < h, 1 < (happyFn e b)^[j] n) :
    happyAddress e b n = happyAddressAux e b h n := by
  have hn : IsHappyNumber e b n := (isHappyNumber_iff_exists_iterate hb).mpr ⟨hn0, h, hh⟩
  have hht : happyHeight e b n = h :=
    (happyHeight_eq_iff hn).mpr ⟨hh, fun j hj ↦ (hmin j hj).ne'⟩
  rw [happyAddress_def, hht]

@[simp, grind =]
theorem happyAddress_one (e b : ℕ) : happyAddress e b 1 = [] := by
  rw [happyAddress_def, happyHeight_one, happyAddressAux_zero]

/-- For $b > 1$ and any happy number $n > 1$, the address of $n$ appends `happyEdgeLabel e b n` to
the address of its parent $S_{e,b}(n)$. -/
theorem happyAddress_of_one_lt {e b n : ℕ} (hb : 1 < b) (hn : IsHappyNumber e b n) (h1 : 1 < n) :
    happyAddress e b n = happyAddress e b (happyFn e b n) ++ [happyEdgeLabel e b n] := by
  have hnot : ¬ n ≤ 1 := by omega
  rw [happyAddress_def, happyHeight_eq_succ hb hn h1, happyAddressAux_succ]
  simp [hnot, ← happyAddress_def]

/-- The length of the address of a happy number $n$ in $\mathcal{T}_{e,b}$ equals its height
`happyHeight e b n`. -/
theorem length_happyAddress {e b n : ℕ} (hb : 1 < b) (hn : IsHappyNumber e b n) :
    (happyAddress e b n).length = happyHeight e b n := by
  generalize h_eq : happyHeight e b n = h
  induction h generalizing n with
  | zero =>
    obtain rfl : n = 1 := (happyHeight_eq_zero_iff hn).mp h_eq
    simp
  | succ h ih =>
    have h1 : 1 < n := by
      have hpos := hn.pos
      have hne1 : n ≠ 1 := fun heq ↦ by simp [heq] at h_eq
      omega
    have hfn : IsHappyNumber e b (happyFn e b n) := (isHappyNumber_happyFn_iff hb hn.pos).mpr hn
    have hht_fn : happyHeight e b (happyFn e b n) = h := by
      have hsucc := happyHeight_eq_succ hb hn h1
      omega
    rw [happyAddress_of_one_lt hb hn h1, List.length_append, List.length_singleton,
      ih hfn hht_fn]

/-- Every edge label appearing in the address of a happy number $n$ is strictly positive. -/
theorem pos_of_mem_happyAddress {e b n a : ℕ} (hb : 1 < b) (hn : IsHappyNumber e b n)
    (ha : a ∈ happyAddress e b n) : 0 < a := by
  generalize h_eq : happyHeight e b n = h
  induction h generalizing n with
  | zero =>
    obtain rfl : n = 1 := (happyHeight_eq_zero_iff hn).mp h_eq
    simp at ha
  | succ h ih =>
    have h1 : 1 < n := by
      have hpos := hn.pos
      have hne1 : n ≠ 1 := fun heq ↦ by simp [heq] at h_eq
      omega
    have hfn : IsHappyNumber e b (happyFn e b n) := (isHappyNumber_happyFn_iff hb hn.pos).mpr hn
    have hht_fn : happyHeight e b (happyFn e b n) = h := by
      have hsucc := happyHeight_eq_succ hb hn h1
      omega
    rw [happyAddress_of_one_lt hb hn h1, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih hfn ha hht_fn
    · exact happyEdgeLabel_pos_of_one_lt h1

private lemma happyAddress_inj_of_height_eq {e b : ℕ} (hb : 1 < b) :
    ∀ (h : ℕ) {n₁ n₂ : ℕ},
      IsHappyNumber e b n₁ → IsHappyNumber e b n₂ →
      happyHeight e b n₁ = h → happyHeight e b n₂ = h →
      happyAddress e b n₁ = happyAddress e b n₂ → n₁ = n₂
  | 0, _, _, hn₁, hn₂, hh₁, hh₂, _ =>
    ((happyHeight_eq_zero_iff hn₁).mp hh₁).trans ((happyHeight_eq_zero_iff hn₂).mp hh₂).symm
  | h + 1, n₁, n₂, hn₁, hn₂, hh₁, hh₂, heq => by
    have hn₁_gt : 1 < n₁ := by
      have hpos := hn₁.pos
      have hne : n₁ ≠ 1 := fun hc ↦ by simp [hc] at hh₁
      omega
    have hn₂_gt : 1 < n₂ := by
      have hpos := hn₂.pos
      have hne : n₂ ≠ 1 := fun hc ↦ by simp [hc] at hh₂
      omega
    rw [happyAddress_of_one_lt hb hn₁ hn₁_gt, happyAddress_of_one_lt hb hn₂ hn₂_gt] at heq
    have hinj := List.append_inj' heq rfl
    have hfn₁ : IsHappyNumber e b (happyFn e b n₁) :=
      (isHappyNumber_happyFn_iff hb hn₁.pos).mpr hn₁
    have hfn₂ : IsHappyNumber e b (happyFn e b n₂) :=
      (isHappyNumber_happyFn_iff hb hn₂.pos).mpr hn₂
    have hht_fn₁ : happyHeight e b (happyFn e b n₁) = h := by
      have := happyHeight_eq_succ hb hn₁ hn₁_gt
      omega
    have hht_fn₂ : happyHeight e b (happyFn e b n₂) = h := by
      have := happyHeight_eq_succ hb hn₂ hn₂_gt
      omega
    have hparent_eq : happyFn e b n₁ = happyFn e b n₂ :=
      happyAddress_inj_of_height_eq hb h hfn₁ hfn₂ hht_fn₁ hht_fn₂ hinj.1
    have hlabel_eq : happyEdgeLabel e b n₁ = happyEdgeLabel e b n₂ := by
      simpa using hinj.2
    exact eq_of_happyEdgeLabel_eq_of_happyFn_eq hn₁_gt hn₂_gt hparent_eq hlabel_eq

/-- The root-to-vertex address uniquely identifies every $e$-power $b$-happy number when $b > 1$. -/
theorem happyAddress_injective_on_happy {e b : ℕ} (hb : 1 < b) :
    Set.InjOn (happyAddress e b) {n : ℕ | IsHappyNumber e b n} := by
  intro n₁ hn₁ n₂ hn₂ heq
  simp only [Set.mem_ofPred_eq] at hn₁ hn₂
  have hht₂ : happyHeight e b n₂ = happyHeight e b n₁ := by
    rw [← length_happyAddress hb hn₁, ← length_happyAddress hb hn₂, heq]
  exact happyAddress_inj_of_height_eq hb (happyHeight e b n₁) hn₁ hn₂ rfl hht₂ heq

/-- For $e > 0$, $b > 1$, and any positive height $h > 0$, address length does not uniquely identify
a happy number: there exist distinct $e$-power $b$-happy numbers whose addresses both have length
$h$. -/
theorem exists_ne_happyAddress_length_eq {e b h : ℕ} (he : 0 < e) (hb : 1 < b) (hh : 0 < h) :
    ∃ n₁ n₂ : ℕ, IsHappyNumber e b n₁ ∧ IsHappyNumber e b n₂ ∧ n₁ ≠ n₂ ∧
      (happyAddress e b n₁).length = h ∧ (happyAddress e b n₂).length = h := by
  obtain ⟨n₁, ⟨hn₁, hht₁⟩, n₂, ⟨hn₂, hht₂⟩, hne⟩ :=
    (infinite_setOf_happyHeight_eq he hb hh).nontrivial
  exact ⟨n₁, n₂, hn₁, hn₂, hne,
    (length_happyAddress hb hn₁).trans hht₁,
    (length_happyAddress hb hn₂).trans hht₂⟩

/-- The value of a vertex $n$ in $\mathcal{T}_{e,b}$, defined as the sum of the edge labels along
its unique path to the root $1$. -/
noncomputable def happyVertexValue (e b n : ℕ) : ℕ :=
  (happyAddress e b n).sum

/-- Definitional expansion of `happyVertexValue`. -/
theorem happyVertexValue_def (e b n : ℕ) : happyVertexValue e b n = (happyAddress e b n).sum :=
  rfl

@[simp, grind =]
theorem happyVertexValue_one (e b : ℕ) : happyVertexValue e b 1 = 0 := by
  simp [happyVertexValue_def]

/-- For $b > 1$ and any happy number $n > 1$, the vertex value of $n$ equals the vertex value of its
parent $S_{e,b}(n)$ plus `happyEdgeLabel e b n`. -/
theorem happyVertexValue_of_one_lt {e b n : ℕ} (hb : 1 < b) (hn : IsHappyNumber e b n)
    (h1 : 1 < n) :
    happyVertexValue e b n = happyVertexValue e b (happyFn e b n) + happyEdgeLabel e b n := by
  rw [happyVertexValue_def, happyAddress_of_one_lt hb hn h1, List.sum_append, List.sum_singleton,
    ← happyVertexValue_def]

/-- For $b > 1$, the vertex value of any happy number $n$ is at least its height. -/
theorem happyHeight_le_happyVertexValue {e b n : ℕ} (hb : 1 < b) (hn : IsHappyNumber e b n) :
    happyHeight e b n ≤ happyVertexValue e b n := by
  rw [← length_happyAddress hb hn, happyVertexValue_def]
  have hall : ∀ a ∈ happyAddress e b n, 1 ≤ a := fun a ha ↦ pos_of_mem_happyAddress hb hn ha
  simpa using List.length_le_sum_of_one_le (happyAddress e b n) hall

/-! ### Concrete verification of the height-$61$ orbit of $2005$ in $\mathcal{T}_{2,30}$ -/

/-- The ascending $62$-term root-to-vertex sequence from $1$ to $2005$ in $\mathcal{T}_{2,30}$. -/
def happyOrbitSeq2005 : List ℕ :=
  [1, 30, 965, 797, 356, 490, 637, 441, 630, 985, 389, 520, 554, 173, 73, 243, 1241, 629, 85,
   272, 136, 306, 1037, 884, 850, 821, 445, 81, 9, 962, 881, 505, 261, 976, 740, 676, 26, 905,
   269, 400, 20, 122, 41, 125, 305, 137, 1090, 829, 820, 386, 169, 365, 433, 522, 291, 1301,
   776, 326, 1097, 509, 665, 2005]

private lemma length_happyOrbitSeq2005 : happyOrbitSeq2005.length = 62 :=
  rfl

/-- Every consecutive pair in `happyOrbitSeq2005` satisfies $S_{2,30}(x_{i+1}) = x_i$. -/
theorem happyOrbitSeq2005_step :
    ∀ i : Fin 61,
      happyFn 2 30 (happyOrbitSeq2005[i.val + 1]'(by rw [length_happyOrbitSeq2005]; omega)) =
        happyOrbitSeq2005[i.val]'(by rw [length_happyOrbitSeq2005]; omega) := by
  decide

private lemma happyOrbitSeq2005_bounds :
    ∀ i : Fin 61,
      1 < happyOrbitSeq2005[i.val + 1]'(by rw [length_happyOrbitSeq2005]; omega) ∧
        happyOrbitSeq2005[i.val + 1]'(by rw [length_happyOrbitSeq2005]; omega) ≤ 2005 := by
  decide

private lemma happyFn_iterate_happyOrbitSeq2005 :
    ∀ (k i : ℕ) (hik : k ≤ i) (hi : i < 62),
      (happyFn 2 30)^[k] (happyOrbitSeq2005[i]'(by rw [length_happyOrbitSeq2005]; exact hi)) =
        happyOrbitSeq2005[i - k]'(by rw [length_happyOrbitSeq2005]; omega)
  | 0, i, _, hi => rfl
  | k + 1, i, hik, hi => by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hm : m < 61 := by omega
    rw [Function.iterate_succ_apply, happyOrbitSeq2005_step ⟨m, hm⟩]
    simpa [Nat.succ_sub_succ_eq_sub] using
      happyFn_iterate_happyOrbitSeq2005 k m (by omega) (by omega)

private lemma happyOrbitSeq2005_zero (h : 0 < happyOrbitSeq2005.length) :
    happyOrbitSeq2005[0]'h = 1 :=
  rfl

private lemma happyOrbitSeq2005_last (h : 61 < happyOrbitSeq2005.length) :
    happyOrbitSeq2005[61]'h = 2005 :=
  rfl

/-- Iterating $S_{2,30}$ sixty-one times on $2005$ reaches $1$. -/
theorem happyFn_two_thirty_iterate_61_2005 : (happyFn 2 30)^[61] 2005 = 1 :=
  happyFn_iterate_happyOrbitSeq2005 61 61 le_rfl (by omega)

/-- The integer $2005$ is a $2$-power $30$-happy number. -/
theorem isHappyNumber_two_thirty_2005 : IsHappyNumber 2 30 2005 :=
  ⟨by omega, 61, by omega, happyFn_two_thirty_iterate_61_2005⟩

/-- In base $30$ with exponent $2$, the happy number $2005$ has height $61$. -/
theorem happyHeight_two_thirty_2005 : happyHeight 2 30 2005 = 61 := by
  refine (happyHeight_eq_iff isHappyNumber_two_thirty_2005).mpr
    ⟨happyFn_two_thirty_iterate_61_2005, fun j hj ↦ ?_⟩
  have hiter : (happyFn 2 30)^[j] 2005 =
      happyOrbitSeq2005[(60 - j) + 1]'(by rw [length_happyOrbitSeq2005]; omega) := by
    have h1 := happyFn_iterate_happyOrbitSeq2005 j 61 (by omega) (by omega)
    rw [happyOrbitSeq2005_last] at h1
    have hidx : 61 - j = (60 - j) + 1 := by omega
    simpa [hidx] using h1
  rw [hiter]
  exact (happyOrbitSeq2005_bounds ⟨60 - j, by omega⟩).1.ne'

private lemma isHappyNumber_happyOrbitSeq2005 (i : ℕ) (hi : i < 62) :
    IsHappyNumber 2 30 (happyOrbitSeq2005[i]'(by rw [length_happyOrbitSeq2005]; exact hi)) := by
  refine (isHappyNumber_iff_exists_iterate (by omega)).mpr ⟨?_, i, ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · rw [happyOrbitSeq2005_zero]
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hgt := (happyOrbitSeq2005_bounds ⟨m, by omega⟩).1
      dsimp only at hgt
      omega
  · have hiter := happyFn_iterate_happyOrbitSeq2005 i i le_rfl hi
    simpa [happyOrbitSeq2005_zero] using hiter

private lemma happyAddress_happyOrbitSeq2005 :
    ∀ (i : ℕ) (hi : i < 62),
      happyAddress 2 30 (happyOrbitSeq2005[i]'(by rw [length_happyOrbitSeq2005]; exact hi)) =
        (List.range i).map (fun j ↦
          fastQuadEdgeLabel 6 3 30 (happyOrbitSeq2005.getD (j + 1) 0)
            (happyOrbitSeq2005.getD j 0))
  | 0, _ => happyAddress_one 2 30
  | i + 1, hi => by
    have hi61 : i < 61 := by omega
    have hn_happy := isHappyNumber_happyOrbitSeq2005 (i + 1) hi
    have hn_bounds := happyOrbitSeq2005_bounds ⟨i, hi61⟩
    have hstep := happyOrbitSeq2005_step ⟨i, hi61⟩
    have hp_le : happyOrbitSeq2005[i]'(by rw [length_happyOrbitSeq2005]; omega) ≤ 2005 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [happyOrbitSeq2005_zero]
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        exact (happyOrbitSeq2005_bounds ⟨m, by omega⟩).2
    have hget1 : happyOrbitSeq2005.getD (i + 1) 0 =
        happyOrbitSeq2005[i + 1]'(by rw [length_happyOrbitSeq2005]; exact hi) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_happyOrbitSeq2005]; exact hi), Option.getD_some]
    have hget0 : happyOrbitSeq2005.getD i 0 =
        happyOrbitSeq2005[i]'(by rw [length_happyOrbitSeq2005]; omega) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_happyOrbitSeq2005]; omega), Option.getD_some]
    rw [happyAddress_of_one_lt (by omega) hn_happy hn_bounds.1, hstep,
      happyAddress_happyOrbitSeq2005 i (by omega), List.range_succ, List.map_append,
      List.map_singleton, hget1, hget0,
      happyEdgeLabel_two_eq_fastQuadEdgeLabel (s := 6) (c := 3)
        (by omega) (by omega) hn_bounds.1 (hn_bounds.2.trans (by omega)) hstep
        (lt_of_le_of_lt hp_le (by omega))]

/-- Exact $61$-step root-to-vertex edge-label address of $2005$ in $\mathcal{T}_{2,30}$. -/
theorem happyAddress_two_thirty_2005 :
    happyAddress 2 30 2005 =
      [1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 3, 1, 1, 2, 1, 1, 1, 4, 1, 2, 3, 4, 4, 5, 1, 1, 1, 3,
       2, 1, 1, 3, 2, 3, 1, 3, 1, 2, 1, 2, 1, 1, 3, 1, 3, 2, 2, 2, 1, 3, 3, 2, 1, 3, 1, 1, 2,
       1, 2, 1] := by
  have heq := happyAddress_happyOrbitSeq2005 61 (by omega)
  change happyAddress 2 30 2005 = _ at heq
  rw [heq]
  decide

/-- The vertex value of $2005$ in $\mathcal{T}_{2,30}$ is $113$. -/
theorem happyVertexValue_two_thirty_2005 : happyVertexValue 2 30 2005 = 113 := by
  rw [happyVertexValue_def, happyAddress_two_thirty_2005]
  decide

/-! ### Finite $k$-digit pruned happy trees $\mathcal{T}_{e,b}^k$ -/

/-- A positive integer $n$ is a vertex of the finite $k$-digit pruned happy tree
$\mathcal{T}_{e,b}^k$ if $n$ is $e$-power $b$-happy and every iterate along its path to the root $1$
has at most $k$ base-$b$ digits (i.e., is strictly less than $b^k$). -/
def IsFiniteHappyVertex (e b k n : ℕ) : Prop :=
  IsHappyNumber e b n ∧ ∀ j ≤ happyHeight e b n, (happyFn e b)^[j] n < b ^ k

/-- Definitional expansion of `IsFiniteHappyVertex`. -/
theorem isFiniteHappyVertex_def (e b k n : ℕ) :
    IsFiniteHappyVertex e b k n ↔
      IsHappyNumber e b n ∧ ∀ j ≤ happyHeight e b n, (happyFn e b)^[j] n < b ^ k :=
  Iff.rfl

theorem IsFiniteHappyVertex.isHappyNumber {e b k n : ℕ} (h : IsFiniteHappyVertex e b k n) :
    IsHappyNumber e b n :=
  h.1

theorem IsFiniteHappyVertex.pos {e b k n : ℕ} (h : IsFiniteHappyVertex e b k n) : 0 < n :=
  h.1.pos

theorem IsFiniteHappyVertex.lt_pow {e b k n : ℕ} (h : IsFiniteHappyVertex e b k n) :
    n < b ^ k := by
  simpa using h.2 0 (Nat.zero_le _)

@[simp, grind .]
theorem not_isFiniteHappyVertex_zero (e b k : ℕ) : ¬ IsFiniteHappyVertex e b k 0 :=
  fun h ↦ not_isHappyNumber_zero e b h.1

private lemma one_lt_base_and_pos_of_pos_of_lt_pow {b k n : ℕ} (hn0 : 0 < n) (hnk : n < b ^ k) :
    1 < b ∧ 0 < k := by
  have h1 : 1 < b ^ k := by omega
  have hk0 : 0 < k := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp at h1
    · omega
  have hb1 : 1 < b := by
    rcases b with _ | _ | b
    · rw [zero_pow hk0.ne'] at h1
      omega
    · simp at h1
    · omega
  exact ⟨hb1, hk0⟩

/-- Bounded-quantifier characterization of `IsFiniteHappyVertex`: since all iterates along the
path to $1$ are pairwise distinct positive integers below $b^k$, the height is bounded by $b^k$. -/
theorem isFiniteHappyVertex_iff_exists_le_pow (e b k n : ℕ) :
    IsFiniteHappyVertex e b k n ↔
      1 < b ∧ 0 < n ∧ ∃ m ≤ b ^ k,
        (happyFn e b)^[m] n = 1 ∧ ∀ j ≤ m, (happyFn e b)^[j] n < b ^ k := by
  constructor
  · intro h
    obtain ⟨hb, _⟩ := one_lt_base_and_pos_of_pos_of_lt_pow h.pos h.lt_pow
    let m := happyHeight e b n
    have hm_le : m ≤ b ^ k := by
      let f : Fin (m + 1) → Fin (b ^ k) := fun i ↦
        ⟨(happyFn e b)^[i.1] n, h.2 i.1 (Nat.lt_succ_iff.mp i.2)⟩
      have hinj : Function.Injective f := by
        intro i₁ i₂ heq
        have hval : (happyFn e b)^[i₁.1] n = (happyFn e b)^[i₂.1] n := congrArg Fin.val heq
        rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq_val | hgt
        · exact absurd hval (iterate_ne_of_lt_of_ne_one hb h.1 hlt
            (iterate_ne_one_of_lt_happyHeight (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp i₂.2))))
        · exact Fin.ext heq_val
        · exact absurd hval.symm (iterate_ne_of_lt_of_ne_one hb h.1 hgt
            (iterate_ne_one_of_lt_happyHeight (lt_of_lt_of_le hgt (Nat.lt_succ_iff.mp i₁.2))))
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard
      omega
    exact ⟨hb, h.pos, m, hm_le, happyFn_iterate_happyHeight h.1, h.2⟩
  · rintro ⟨hb, hn0, m, _, hm1, hall⟩
    have hn : IsHappyNumber e b n := (isHappyNumber_iff_exists_iterate hb).mpr ⟨hn0, m, hm1⟩
    have hht_le : happyHeight e b n ≤ m := happyHeight_le_of_iterate_eq_one hm1
    exact ⟨hn, fun j hj ↦ hall j (hj.trans hht_le)⟩

/-- Membership in `IsFiniteHappyVertex e b k` is computably decidable. -/
instance instDecidablePredIsFiniteHappyVertex (e b k : ℕ) :
    DecidablePred (IsFiniteHappyVertex e b k) := fun n ↦
  decidable_of_iff'
    (1 < b ∧ 0 < n ∧ ∃ m ∈ Finset.Iic (b ^ k),
      (happyFn e b)^[m] n = 1 ∧ ∀ j ∈ Finset.Iic m, (happyFn e b)^[j] n < b ^ k)
    (by
      rw [isFiniteHappyVertex_iff_exists_le_pow]
      simp [Finset.mem_Iic])

/-- The computable finite set of natural numbers belonging to $\mathcal{T}_{e,b}^k$. -/
def finiteHappyVertexFinset (e b k : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (b ^ k)).filter (IsFiniteHappyVertex e b k)

@[simp, grind =]
theorem mem_finiteHappyVertexFinset {e b k n : ℕ} :
    n ∈ finiteHappyVertexFinset e b k ↔ IsFiniteHappyVertex e b k n := by
  simp only [finiteHappyVertexFinset, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.pos, h.lt_pow⟩, h⟩⟩

/-- For $b > 1$ and $k > 0$, the root $1$ belongs to $\mathcal{T}_{e,b}^k$. -/
theorem isFiniteHappyVertex_one {e b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    IsFiniteHappyVertex e b k 1 := by
  refine ⟨isHappyNumber_one e hb, fun j hj ↦ ?_⟩
  rw [happyHeight_one] at hj
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
  simpa using Nat.one_lt_pow hk.ne' hb

/-- For $b > 1$, the vertex predicate `IsFiniteHappyVertex e b k` is closed under $S_{e,b}$. -/
theorem IsFiniteHappyVertex.happyFn {e b k n : ℕ} (hb : 1 < b) (h : IsFiniteHappyVertex e b k n) :
    IsFiniteHappyVertex e b k (Papers.arxiv_2410_13990.happyFn e b n) := by
  rcases eq_or_ne n 1 with rfl | hne1
  · rwa [happyFn_one e hb]
  · have h1 : 1 < n := by
      have := h.pos
      omega
    have hfn_happy : IsHappyNumber e b (Papers.arxiv_2410_13990.happyFn e b n) :=
      (isHappyNumber_happyFn_iff hb h.pos).mpr h.1
    refine ⟨hfn_happy, fun j hj ↦ ?_⟩
    have hht : happyHeight e b n = happyHeight e b (Papers.arxiv_2410_13990.happyFn e b n) + 1 :=
      happyHeight_eq_succ hb h.1 h1
    simpa [Function.iterate_succ_apply] using h.2 (j + 1) (by omega)

/-- Any positive $n < b^k$ whose image $S_{e,b}(n)$ lies in $\mathcal{T}_{e,b}^k$ also lies in
$\mathcal{T}_{e,b}^k$ ($b > 1$). -/
theorem isFiniteHappyVertex_of_happyFn {e b k n : ℕ} (hb : 1 < b) (hn0 : 0 < n) (hnk : n < b ^ k)
    (hp : IsFiniteHappyVertex e b k (happyFn e b n)) :
    IsFiniteHappyVertex e b k n := by
  have hn : IsHappyNumber e b n := (isHappyNumber_happyFn_iff hb hn0).mp hp.1
  rcases eq_or_ne n 1 with rfl | hne1
  · obtain ⟨_, hk⟩ := one_lt_base_and_pos_of_pos_of_lt_pow hn0 hnk
    exact isFiniteHappyVertex_one hb hk
  · have h1 : 1 < n := by omega
    refine ⟨hn, fun j hj ↦ ?_⟩
    rcases j with _ | j
    · simpa using hnk
    · have hht : happyHeight e b n = happyHeight e b (happyFn e b n) + 1 :=
        happyHeight_eq_succ hb hn h1
      rw [Function.iterate_succ_apply]
      exact hp.2 j (by omega)

/-- Whenever $k (b - 1)^e < b^k$ ($b > 1$), `{1, ..., b^k - 1}` is forward-invariant under
$S_{e,b}$, so `IsFiniteHappyVertex e b k n` simplifies to `IsHappyNumber e b n ∧ n < b ^ k`. -/
theorem isFiniteHappyVertex_iff_lt_pow {e b k n : ℕ} (hb : 1 < b)
    (hk_closed : k * (b - 1) ^ e < b ^ k) :
    IsFiniteHappyVertex e b k n ↔ IsHappyNumber e b n ∧ n < b ^ k := by
  refine ⟨fun h ↦ ⟨h.1, h.lt_pow⟩, fun ⟨hn, hnk⟩ ↦ ⟨hn, ?_⟩⟩
  have hall : ∀ j : ℕ, (happyFn e b)^[j] n < b ^ k := by
    intro j
    induction j with
    | zero => simpa using hnk
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact lt_of_le_of_lt (happyFn_le_mul_pred_pow_of_lt_pow hb ih) hk_closed
  exact fun j _ ↦ hall j

/-- In binary ($b = 2$), for every $e > 0$ and $k \in \mathbb{N}$, the vertices of
$\mathcal{T}_{e,2}^k$ are precisely the integers $0 < n < 2^k$. -/
theorem isFiniteHappyVertex_two_iff {e k n : ℕ} (he : 0 < e) :
    IsFiniteHappyVertex e 2 k n ↔ 0 < n ∧ n < 2 ^ k := by
  have hk_closed : k * (2 - 1) ^ e < 2 ^ k := by
    simpa using Nat.lt_two_pow_self (n := k)
  rw [isFiniteHappyVertex_iff_lt_pow one_lt_two hk_closed]
  exact ⟨fun ⟨hn, hlt⟩ ↦ ⟨hn.pos, hlt⟩, fun ⟨hn0, hlt⟩ ↦ ⟨isHappyNumber_two he hn0, hlt⟩⟩

/-- The vertex type of the finite $k$-digit pruned happy tree $\mathcal{T}_{e,b}^k$. -/
abbrev FiniteHappyVertex (e b k : ℕ) : Type :=
  {n : ℕ // IsFiniteHappyVertex e b k n}

/-- Canonical `Fintype` instance on `FiniteHappyVertex e b k` backed by
`finiteHappyVertexFinset e b k`. -/
instance instFintypeFiniteHappyVertex (e b k : ℕ) : Fintype (FiniteHappyVertex e b k) where
  elems := (finiteHappyVertexFinset e b k).attach.map
    ⟨fun x : {n : ℕ // n ∈ finiteHappyVertexFinset e b k} ↦
      (⟨x.1, mem_finiteHappyVertexFinset.mp x.2⟩ : FiniteHappyVertex e b k),
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  complete v := Finset.mem_map.mpr
    ⟨⟨v.1, mem_finiteHappyVertexFinset.mpr v.2⟩, Finset.mem_attach _ _, rfl⟩

/-- The cardinality of `FiniteHappyVertex e b k` equals `(finiteHappyVertexFinset e b k).card`. -/
theorem card_finiteHappyVertex_eq_card_finset (e b k : ℕ) :
    Fintype.card (FiniteHappyVertex e b k) = (finiteHappyVertexFinset e b k).card := by
  change ((finiteHappyVertexFinset e b k).attach.map _).card = _
  rw [Finset.card_map, Finset.card_attach]

/-- For every $e > 0$ and $k \in \mathbb{N}$, the binary finite happy vertex set has cardinality
$2^k - 1$. -/
theorem card_finiteHappyVertex_two {e : ℕ} (he : 0 < e) (k : ℕ) :
    Fintype.card (FiniteHappyVertex e 2 k) = 2 ^ k - 1 := by
  rw [card_finiteHappyVertex_eq_card_finset]
  have hfin : finiteHappyVertexFinset e 2 k = Finset.Ico 1 (2 ^ k) := by
    ext n
    simp only [mem_finiteHappyVertexFinset, isFiniteHappyVertex_two_iff he, Finset.mem_Ico]
    omega
  rw [hfin, Nat.card_Ico]

/-- The root vertex $1$ of the finite $k$-digit pruned happy tree $\mathcal{T}_{e,b}^k$ for $b > 1$
and $k > 0$. -/
def finiteHappyRoot (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) : FiniteHappyVertex e b k :=
  ⟨1, isFiniteHappyVertex_one hb hk⟩

/-- Definitional expansion of `finiteHappyRoot`. -/
theorem finiteHappyRoot_def (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    finiteHappyRoot e hb hk = ⟨1, isFiniteHappyVertex_one hb hk⟩ :=
  rfl

@[simp, grind =]
theorem val_finiteHappyRoot (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    (finiteHappyRoot e hb hk).1 = 1 :=
  rfl

/-- The finite $k$-digit pruned happy tree $\mathcal{T}_{e,b}^k$, induced on
`FiniteHappyVertex e b k`. -/
def finiteHappyTree (e b k : ℕ) : SimpleGraph (FiniteHappyVertex e b k) where
  Adj u v := u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `finiteHappyTree`. -/
theorem finiteHappyTree_adj_def (e b k : ℕ) (u v : FiniteHappyVertex e b k) :
    (finiteHappyTree e b k).Adj u v ↔ u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) :=
  Iff.rfl

@[simp, grind =]
theorem finiteHappyTree_adj (e b k : ℕ) (u v : FiniteHappyVertex e b k) :
    (finiteHappyTree e b k).Adj u v ↔ u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) :=
  Iff.rfl

/-- Adjacency in `finiteHappyTree e b k` is computably decidable. -/
instance instDecidableRelFiniteHappyTreeAdj (e b k : ℕ) :
    DecidableRel (finiteHappyTree e b k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)))

/-- Canonical induced-subgraph embedding of the finite pruned tree $\mathcal{T}_{e,b}^k$ into the
infinite happy tree $\mathcal{T}_{e,b}$. -/
def finiteHappyTreeEmbedding (e b k : ℕ) : finiteHappyTree e b k ↪g happyTree e b where
  toFun v := (⟨v.1, v.2.isHappyNumber⟩ : HappyVertex e b)
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' {u v} := by
    simp only [happyTree_adj, finiteHappyTree_adj, ne_eq, Subtype.ext_iff]
    rfl

@[simp, grind =]
theorem val_finiteHappyTreeEmbedding (e b k : ℕ) (v : FiniteHappyVertex e b k) :
    (finiteHappyTreeEmbedding e b k v).1 = v.1 :=
  rfl

private lemma finiteHappyVertex_step_adj (e : ℕ) {b k : ℕ} (hb : 1 < b) (m : ℕ)
    (v : FiniteHappyVertex e b k)
    (hm : (happyFn e b)^[m + 1] v.1 = 1) (hmin : ∀ j < m + 1, (happyFn e b)^[j] v.1 ≠ 1) :
    (finiteHappyTree e b k).Adj v ⟨happyFn e b v.1, v.2.happyFn hb⟩ := by
  refine ⟨?_, Or.inl rfl⟩
  intro heq
  have hv1 : v.1 ≠ 1 := by simpa using hmin 0 (Nat.zero_lt_succ m)
  have hfix : happyFn e b v.1 = v.1 := (congrArg Subtype.val heq).symm
  have hiter : (happyFn e b)^[m + 1] v.1 = v.1 := Function.iterate_fixed hfix (m + 1)
  exact hv1 (hiter.symm.trans hm)

private def finiteHappyOrbitWalkAux (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    ∀ (m : ℕ) (v : FiniteHappyVertex e b k),
      (happyFn e b)^[m] v.1 = 1 → (∀ j < m, (happyFn e b)^[j] v.1 ≠ 1) →
      (finiteHappyTree e b k).Walk v (finiteHappyRoot e hb hk)
  | 0, v, hm, _ =>
    Walk.nil.copy rfl (Subtype.ext (by simpa using hm))
  | m + 1, v, hm, hmin =>
    Walk.cons (finiteHappyVertex_step_adj e hb m v hm hmin)
      (finiteHappyOrbitWalkAux e hb hk m ⟨happyFn e b v.1, v.2.happyFn hb⟩
        (by simpa [Function.iterate_succ_apply] using hm)
        (fun j hj ↦ by
          simpa [Function.iterate_succ_apply] using hmin (j + 1) (Nat.succ_lt_succ hj)))

private lemma length_finiteHappyOrbitWalkAux (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    ∀ (m : ℕ) (v : FiniteHappyVertex e b k) (hm : (happyFn e b)^[m] v.1 = 1)
      (hmin : ∀ j < m, (happyFn e b)^[j] v.1 ≠ 1),
      (finiteHappyOrbitWalkAux e hb hk m v hm hmin).length = m
  | 0, _, _, _ => by simp [finiteHappyOrbitWalkAux]
  | m + 1, v, hm, hmin => by
    rw [finiteHappyOrbitWalkAux, Walk.length_cons, length_finiteHappyOrbitWalkAux e hb hk m]

private lemma val_getVert_finiteHappyOrbitWalkAux (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    ∀ (m : ℕ) (v : FiniteHappyVertex e b k) (hm : (happyFn e b)^[m] v.1 = 1)
      (hmin : ∀ j < m, (happyFn e b)^[j] v.1 ≠ 1) {j : ℕ} (_ : j ≤ m),
      ((finiteHappyOrbitWalkAux e hb hk m v hm hmin).getVert j).1 = (happyFn e b)^[j] v.1
  | 0, _, _, _, j, hj => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [finiteHappyOrbitWalkAux]
  | m + 1, _, _, _, 0, _ => by
    simp [finiteHappyOrbitWalkAux]
  | m + 1, v, hm, hmin, j + 1, hj => by
    rw [finiteHappyOrbitWalkAux, Walk.getVert_cons_succ,
      val_getVert_finiteHappyOrbitWalkAux e hb hk m _ _ _ (Nat.le_of_succ_le_succ hj),
      Function.iterate_succ_apply]

private lemma isPath_finiteHappyOrbitWalkAux (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    ∀ (m : ℕ) (v : FiniteHappyVertex e b k) (hm : (happyFn e b)^[m] v.1 = 1)
      (hmin : ∀ j < m, (happyFn e b)^[j] v.1 ≠ 1),
      (finiteHappyOrbitWalkAux e hb hk m v hm hmin).IsPath
  | 0, _, _, _ => by
    rw [finiteHappyOrbitWalkAux]
    simp
  | m + 1, v, hm, hmin => by
    rw [finiteHappyOrbitWalkAux, Walk.cons_isPath_iff]
    refine ⟨isPath_finiteHappyOrbitWalkAux e hb hk m _ _ _, fun hmem ↦ ?_⟩
    obtain ⟨j, hj_eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rw [length_finiteHappyOrbitWalkAux] at hj
    have hper_eq : v.1 = (happyFn e b)^[j + 1] v.1 := by
      have h1 := (congrArg Subtype.val hj_eq).symm
      rw [val_getVert_finiteHappyOrbitWalkAux e hb hk m _ _ _ hj] at h1
      rwa [Function.iterate_succ_apply]
    exact iterate_ne_of_lt_of_ne_one hb v.2.1 (Nat.succ_pos j)
      (hmin 0 (Nat.zero_lt_succ m)) hper_eq

private noncomputable def finiteHappyOrbitPath (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (v : FiniteHappyVertex e b k) :
    (finiteHappyTree e b k).Walk v (finiteHappyRoot e hb hk) :=
  finiteHappyOrbitWalkAux e hb hk (happyHeight e b v.1) v
    (happyFn_iterate_happyHeight v.2.1)
    (fun _ hj ↦ iterate_ne_one_of_lt_happyHeight hj)

/-- For every base $b > 1$, digit bound $k > 0$, and exponent $e$, the finite pruned happy graph
$\mathcal{T}_{e,b}^k$ is a tree. -/
theorem isTree_finiteHappyTree (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    (finiteHappyTree e b k).IsTree where
  connected :=
    { preconnected := fun u w ↦
        ⟨(finiteHappyOrbitPath e hb hk u).append (finiteHappyOrbitPath e hb hk w).reverse⟩
      nonempty := ⟨finiteHappyRoot e hb hk⟩ }
  isAcyclic := (isTree_happyTree e hb).isAcyclic.embedding (finiteHappyTreeEmbedding e b k)

/-- Geodesic distance in $\mathcal{T}_{e,b}^k$ from $v$ to the root $1$ equals
`happyHeight e b v`. -/
theorem dist_finiteHappyRoot_right (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (v : FiniteHappyVertex e b k) :
    (finiteHappyTree e b k).dist v (finiteHappyRoot e hb hk) = happyHeight e b v.1 := by
  have heq : finiteHappyOrbitPath e hb hk v =
      (isTree_finiteHappyTree e hb hk).uniquePath v (finiteHappyRoot e hb hk) :=
    (isTree_finiteHappyTree e hb hk).uniquePath_eq_of_isPath
      (isPath_finiteHappyOrbitWalkAux e hb hk _ _ _ _)
  rw [← (isTree_finiteHappyTree e hb hk).uniquePath_length_eq_dist, ← heq]
  exact length_finiteHappyOrbitWalkAux e hb hk _ _ _ _

/-- Geodesic distance in $\mathcal{T}_{e,b}^k$ from the root $1$ to $v$ equals
`happyHeight e b v`. -/
theorem dist_finiteHappyRoot_eq_happyHeight (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (v : FiniteHappyVertex e b k) :
    (finiteHappyTree e b k).dist (finiteHappyRoot e hb hk) v = happyHeight e b v.1 := by
  rw [dist_comm, dist_finiteHappyRoot_right]

/-- In $\mathcal{T}_{e,b}^k$ rooted at $1$, vertex $c$ is a child of $p$ if and only if $c \ne 1$
and $S_{e,b}(c) = p$. -/
theorem isChild_finiteHappyTree_iff (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (p c : FiniteHappyVertex e b k) :
    (isTree_finiteHappyTree e hb hk).IsChild (finiteHappyRoot e hb hk) p c ↔
      c.1 ≠ 1 ∧ happyFn e b c.1 = p.1 := by
  rw [(isTree_finiteHappyTree e hb hk).isChild_iff_adj_and_dist_eq,
    dist_finiteHappyRoot_eq_happyHeight, dist_finiteHappyRoot_eq_happyHeight,
    ← (finiteHappyTreeEmbedding e b k).map_adj_iff,
    ← val_finiteHappyTreeEmbedding e b k p, ← val_finiteHappyTreeEmbedding e b k c,
    ← dist_happyRoot_eq_happyHeight e hb, ← dist_happyRoot_eq_happyHeight e hb,
    ← (isTree_happyTree e hb).isChild_iff_adj_and_dist_eq, isChild_happyTree_iff,
    val_finiteHappyTreeEmbedding, val_finiteHappyTreeEmbedding]

/-- Away from the root $1$, the rooted-tree parent in $\mathcal{T}_{e,b}^k$ evaluates to
$S_{e,b}$. -/
theorem val_treeParent_finiteHappyTree (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    {v : FiniteHappyVertex e b k} (hv : v ≠ finiteHappyRoot e hb hk) :
    ((isTree_finiteHappyTree e hb hk).treeParent (finiteHappyRoot e hb hk) v).1 =
      happyFn e b v.1 := by
  let p : FiniteHappyVertex e b k := ⟨happyFn e b v.1, v.2.happyFn hb⟩
  have hv1 : v.1 ≠ 1 := fun hc ↦ hv (Subtype.ext hc)
  have hchild : (isTree_finiteHappyTree e hb hk).IsChild (finiteHappyRoot e hb hk) p v :=
    (isChild_finiteHappyTree_iff e hb hk p v).mpr ⟨hv1, rfl⟩
  rw [(isTree_finiteHappyTree e hb hk).isAncestor_treeParent_of_isChild hchild]

/-- Mapping the finite set of children of $m$ in $\mathcal{T}_{e,b}^k$ to $\mathbb{N}$ yields
precisely the preimages $\{x \in [2, b^k) \mid S_{e,b}(x) = m\}$. -/
theorem map_val_childrenFinset_finiteHappyTree (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (m : FiniteHappyVertex e b k) :
    ((isTree_finiteHappyTree e hb hk).childrenFinset (finiteHappyRoot e hb hk) m).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      (Finset.Ico 2 (b ^ k)).filter (fun x ↦ happyFn e b x = m.1) := by
  ext x
  simp only [Finset.mem_map, IsTree.mem_childrenFinset_iff, isChild_finiteHappyTree_iff,
    Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨c, ⟨hc1, hcfn⟩, rfl⟩
    have hc_pos := c.2.pos
    exact ⟨⟨by omega, c.2.lt_pow⟩, hcfn⟩
  · rintro ⟨⟨hx2, hxk⟩, hxfn⟩
    have hx_fin : IsFiniteHappyVertex e b k x :=
      isFiniteHappyVertex_of_happyFn hb (by omega) hxk (hxfn.symm ▸ m.2)
    exact ⟨⟨x, hx_fin⟩, ⟨by dsimp; omega, hxfn⟩, rfl⟩

/-- In the finite $k$-digit pruned happy tree $\mathcal{T}_{e,b}^k$ ($b > 1$, $k > 0$), the number
of children of any vertex $m$ equals $|\{x \in [2, b^k) \mid S_{e,b}(x) = m\}|$. -/
theorem card_childrenFinset_finiteHappyTree (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (m : FiniteHappyVertex e b k) :
    ((isTree_finiteHappyTree e hb hk).childrenFinset (finiteHappyRoot e hb hk) m).card =
      ((Finset.Ico 2 (b ^ k)).filter (fun x ↦ happyFn e b x = m.1)).card := by
  rw [← map_val_childrenFinset_finiteHappyTree e hb hk m, Finset.card_map]

end Papers.arxiv_2410_13990

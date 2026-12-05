module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11195.BipartitePeeling

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Local Density Theorem for Even-Cycle-Free Graphs

This file completes the proof of Theorem 2 (`lem:density`, `main.tex:104-108`) of Fraigniaud,
Luce, Magniez, and Todinca, *Deterministic Even-Cycle Detection in Broadcast CONGEST*
(`arXiv:2412.11195`).

Using the path-consistent virtual broadcast (`inEdges`, `outEdges`, `coreEdges`) coupled with the
bipartite peeling operator from `BipartitePeeling.lean`, we prove:

* Repaired Lemma 5 (`lem:path_to_z`, `exists_path_of_mem_inEdges`): every edge `e = {x, y}` in
  `in_i(u)` traces back along a simple path `(u_0, …, u_i)` from `x` to `u` with
  `e ∈ out_j(y, u_j)` for all `j < i`.
* Repaired Fact 5 (`mem_inEdges_along_path`): path-consistent propagation along any simple path
  starting in `X`.
* Lemma 6 (`lem:cycle`, `exists_even_cycle_of_nonempty_core`): any nonempty `Core_i(u)`
  (`1 ≤ i ≤ k - 1`) yields a `2k`-cycle in `G`.
* Repaired Lemma 7 (`lem:ker`, `exists_nonempty_core`): if `|E_H| > (2k)^ℓ · n`, then
  `Core_i(u)` is nonempty for some `i ∈ {1, …, ℓ}` and `u ∈ V`.
* Theorem 2 (`lem:density`, `exists_even_cycle_of_sum_reachable_degree_gt`): if
  `∑ u ∈ R_ℓ(v), deg(u) > 6 · (2k)^ℓ · n` for some `v ∈ V` and `ℓ ∈ {1, …, k - 1}`, then `G`
  contains a `2k`-cycle.

See `SourceNotes.lean` for compiling counterexamples to the literal wording of Lemma 5 (under
Eq. (3)) and the `i ∈ {1, …, ℓ - 1}` index range of Lemma 7 at `ℓ = 1`.

## Main definitions

* `Papers.arxiv_2412_11195.inEdges`, `outEdges`, `coreX`, `coreY`, `coreEdges`:
  path-consistent virtual broadcast sets and core graphs.

## Main results

* `Papers.arxiv_2412_11195.exists_path_of_mem_inEdges`: repaired Lemma 5 (`lem:path_to_z`).
* `Papers.arxiv_2412_11195.mem_inEdges_along_path`: repaired Fact 5 (`fact:OUT_to_IN`).
* `Papers.arxiv_2412_11195.exists_even_cycle_of_nonempty_core`: Lemma 6 (`lem:cycle`).
* `Papers.arxiv_2412_11195.exists_nonempty_core`: repaired Lemma 7 (`lem:ker`).
* `Papers.arxiv_2412_11195.exists_even_cycle_of_sum_reachable_degree_gt`: Theorem 2
  (`lem:density`).
-/

public section

namespace Papers.arxiv_2412_11195

open SimpleGraph

/-! ### Path-consistent virtual edge-broadcast (`inEdges`, `outEdges`, `coreEdges`) -/

private theorem isBipEdgeSet_H {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) (hdisj : Disjoint X Y)
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V)) :
    IsBipEdgeSet X Y H.edgeFinset := by
  refine ⟨hdisj, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    rcases hbip.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

section VirtualBroadcast

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
  (X Y : Finset V) (k : ℕ)

/-- Path-consistent virtual broadcast recursion returning `(inEdges i u, outEdges i u)` for each
round `i` and vertex `u`. At `i = 0`, `in_0(u) = out_0(u) = E_H(u)` if `u ∈ X` and `∅` otherwise.
At `i + 1`, an edge `e = s(x, y) ∈ E_H` (`x ∈ X, y ∈ Y`) enters `in_{i+1}(u)` iff there exists a
simple path `p` of length `i + 1` from `x` to `u` in `G` with `e ∈ out_j(p.getVert j)` for all
`j < i + 1`; `out_{i+1}(u)` is then produced by `peelBipartite k X Y ((2*k)^(i+1))`. -/
noncomputable def virtualStep : ℕ → (V → Finset (Sym2 V) × Finset (Sym2 V))
  | 0 => fun u =>
      let init := if u ∈ X then incEdges H.edgeFinset u else ∅
      (init, init)
  | i + 1 =>
      fun u => by
        classical
        let Ein := H.edgeFinset.filter fun e =>
          ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y) ∧
            ∃ p : G.Walk x u, p.IsPath ∧ p.length = i + 1 ∧
              ∀ (j : ℕ), j < i + 1 → e ∈ (virtualStep j (p.getVert j)).2
        exact (Ein, (peelBipartite k X Y ((2 * k) ^ (i + 1)) Ein).Facc)

/-- Path-consistent received edge set `in_i(u)`. -/
noncomputable def inEdges (i : ℕ) (u : V) : Finset (Sym2 V) :=
  (virtualStep G H X Y k i u).1

/-- Path-consistent forwarded edge set `out_i(u)`. -/
noncomputable def outEdges (i : ℕ) (u : V) : Finset (Sym2 V) :=
  (virtualStep G H X Y k i u).2

/-- Surviving `X`-vertices of `Core_i(u)`. -/
noncomputable def coreX (i : ℕ) (u : V) : Finset V :=
  (peelBipartite k X Y ((2 * k) ^ i) (inEdges G H X Y k i u)).SX

/-- Surviving `Y`-vertices of `Core_i(u)`. -/
noncomputable def coreY (i : ℕ) (u : V) : Finset V :=
  (peelBipartite k X Y ((2 * k) ^ i) (inEdges G H X Y k i u)).SY

/-- Surviving edges of `Core_i(u)`. -/
noncomputable def coreEdges (i : ℕ) (u : V) : Finset (Sym2 V) :=
  peelCoreEdges k X Y ((2 * k) ^ i) (inEdges G H X Y k i u)

/-- Base-round identity for `outEdges` (`eq:OUT_init`). -/
theorem outEdges_zero (u : V) :
    outEdges G H X Y k 0 u = if u ∈ X then incEdges H.edgeFinset u else ∅ := by
  unfold outEdges virtualStep
  rfl

/-- Base-round identity for `inEdges`. -/
theorem inEdges_zero (u : V) :
    inEdges G H X Y k 0 u = if u ∈ X then incEdges H.edgeFinset u else ∅ := by
  unfold inEdges virtualStep
  rfl

/-- Membership characterization of `inEdges` at round `i + 1`. -/
theorem mem_inEdges_succ {i : ℕ} {u : V} {e : Sym2 V} :
    e ∈ inEdges G H X Y k (i + 1) u ↔
      e ∈ H.edgeFinset ∧ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y) ∧
        ∃ p : G.Walk x u, p.IsPath ∧ p.length = i + 1 ∧
          ∀ j : ℕ, j < i + 1 → e ∈ outEdges G H X Y k j (p.getVert j) := by
  classical
  unfold inEdges outEdges
  simp only [virtualStep, Finset.mem_filter]

/-- Recursive identity for `outEdges` at round `i + 1`. -/
theorem outEdges_succ (i : ℕ) (u : V) :
    outEdges G H X Y k (i + 1) u =
      (peelBipartite k X Y ((2 * k) ^ (i + 1)) (inEdges G H X Y k (i + 1) u)).Facc := by
  unfold outEdges inEdges virtualStep
  rfl

private theorem inEdges_subset_H (i : ℕ) (u : V) :
    inEdges G H X Y k i u ⊆ H.edgeFinset := by
  cases i with
  | zero =>
    rw [inEdges_zero]
    split_ifs
    · exact incEdges_subset _ _
    · exact Finset.empty_subset _
  | succ i =>
    intro e he
    exact ((mem_inEdges_succ G H X Y k).mp he).1

private theorem isBipEdgeSet_inEdges (hdisj : Disjoint X Y)
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V)) (i : ℕ) (u : V) :
    IsBipEdgeSet X Y (inEdges G H X Y k i u) :=
  ⟨hdisj, fun e he => (isBipEdgeSet_H H X Y hdisj hbip).mem_edges e
    (inEdges_subset_H G H X Y k i u he)⟩

/-- Repaired Lemma 5 (`lem:path_to_z`, `main.tex:550-552`): for every `i`, `u ∈ V`, and
`e = s(x, y) ∈ in_i(u)` with `x ∈ X, y ∈ Y`, there is a simple path `p` of length `i` from `x` to
`u` in `G` such that `e ∈ out_j(y, p.getVert j)` for all `j < i`. -/
theorem exists_path_of_mem_inEdges (hdisj : Disjoint X Y)
    {i : ℕ} {u x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    (he : s(x, y) ∈ inEdges G H X Y k i u) :
    ∃ p : G.Walk x u, p.IsPath ∧ p.length = i ∧
      ∀ j : ℕ, j < i → s(x, y) ∈ incEdges (outEdges G H X Y k j (p.getVert j)) y := by
  cases i with
  | zero =>
    rw [inEdges_zero] at he
    split_ifs at he with huX
    · rcases mem_incEdges.mp he with ⟨_, hue⟩
      have hxu : x = u := by
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · rfl
        · exact absurd huX (Finset.disjoint_right.mp hdisj hy)
      subst hxu
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · exact absurd he (Finset.notMem_empty _)
  | succ i =>
    rcases (mem_inEdges_succ G H X Y k).mp he with ⟨_, x', hx', y', hy', heq, p, hp, hlen, hout⟩
    obtain ⟨rfl, rfl⟩ := mem_sym2_endpoints_of_bip hdisj hx hy' heq
    exact ⟨p, hp, hlen, fun j hj => mem_incEdges.mpr ⟨hout j hj, Sym2.mem_mk_right x y⟩⟩

/-- Path-consistent propagation along any simple path starting in `X` (repaired Fact 5):
if `p` is a simple path of length `ℓ` from `x ∈ X` to `v` and `e = s(x, y) ∈ H.edgeFinset`
survives `out_j(p.getVert j)` for all `j < i` (`1 ≤ i ≤ ℓ`), then `e ∈ in_i(p.getVert i)`. -/
theorem mem_inEdges_along_path {x v : V} {ℓ i : ℕ} {p : G.Walk x v}
    (hp : p.IsPath) (hlen : p.length = ℓ) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ)
    {y : V} (hx : x ∈ X) (hy : y ∈ Y) (heH : s(x, y) ∈ H.edgeFinset)
    (hout : ∀ j : ℕ, j < i → s(x, y) ∈ outEdges G H X Y k j (p.getVert j)) :
    s(x, y) ∈ inEdges G H X Y k i (p.getVert i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [mem_inEdges_succ]
  refine ⟨heH, x, hx, y, hy, rfl, p.take (m + 1), hp.take (m + 1), ?_, ?_⟩
  · rw [Walk.take_length, Nat.min_eq_left (by omega)]
  · intro j hj
    rw [Walk.take_getVert, Nat.min_eq_right (Nat.le_of_lt hj)]
    exact hout j hj

end VirtualBroadcast

/-! ### Helper lemmas for Lemma 6 (`lem:cycle`) and Lemma 7 (`lem:ker`) -/

private theorem card_bip_edges_eq_sum_left {V : Type*} [DecidableEq V]
    {X Y : Finset V} {E : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y E) :
    E.card = ∑ x ∈ X, (incEdges E x).card := by
  have hpart : E = X.biUnion (fun x => incEdges E x) := by
    ext e
    simp only [Finset.mem_biUnion, mem_incEdges]
    constructor
    · intro he
      obtain ⟨x, hx, y, _, rfl⟩ := hbip.mem_edges e he
      exact ⟨x, hx, he, Sym2.mem_mk_left x y⟩
    · rintro ⟨_, _, he, _⟩
      exact he
  have hpw : Set.PairwiseDisjoint (X : Set V) (fun x => incEdges E x) := by
    intro x1 hx1 x2 hx2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases mem_incEdges.mp he1 with ⟨heE, hx1e⟩
    rcases mem_incEdges.mp he2 with ⟨_, hx2e⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hbip.mem_edges e heE
    have h1 : x1 = x := by
      rcases Sym2.mem_iff.mp hx1e with rfl | rfl
      · rfl
      · exact absurd hx1 (Finset.disjoint_right.mp hbip.disjoint hy)
    have h2 : x2 = x := by
      rcases Sym2.mem_iff.mp hx2e with rfl | rfl
      · rfl
      · exact absurd hx2 (Finset.disjoint_right.mp hbip.disjoint hy)
    exact hne (h1.trans h2.symm)
  conv_lhs => rw [hpart]
  exact Finset.card_biUnion hpw

private theorem card_bip_edges_eq_sum_right {V : Type*} [DecidableEq V]
    {X Y : Finset V} {E : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y E) :
    E.card = ∑ y ∈ Y, (incEdges E y).card := by
  have hbip' : IsBipEdgeSet Y X E :=
    ⟨hbip.disjoint.symm, fun e he => by
      obtain ⟨x, hx, y, hy, rfl⟩ := hbip.mem_edges e he
      exact ⟨y, hy, x, hx, Sym2.eq_swap⟩⟩
  exact card_bip_edges_eq_sum_left hbip'

private theorem telescoping_geom_bound {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) :
    (2 * k - 1) * (∑ j ∈ Finset.Ico 1 i, (2 * k) ^ j) = (2 * k) ^ i - 2 * k := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hIco : Finset.Ico 1 (i + 2) = insert (i + 1) (Finset.Ico 1 (i + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : i + 1 ∉ Finset.Ico 1 (i + 1) := by simp
      rw [hIco, Finset.sum_insert hnotmem, Nat.mul_add, ih (by omega)]
      have hge : 2 * k ≤ (2 * k) ^ (i + 1) := by
        calc 2 * k = (2 * k) ^ 1 := (pow_one _).symm
          _ ≤ (2 * k) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : (2 * k - 1) * (2 * k) ^ (i + 1) + (2 * k) ^ (i + 1) = (2 * k) ^ (i + 2) := by
        calc (2 * k - 1) * (2 * k) ^ (i + 1) + (2 * k) ^ (i + 1)
            = ((2 * k - 1) + 1) * (2 * k) ^ (i + 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (2 * k) * (2 * k) ^ (i + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = (2 * k) ^ (i + 1) * (2 * k) := Nat.mul_comm _ _
          _ = (2 * k) ^ (i + 2) := rfl
      change (2 * k - 1) * (2 * k) ^ (i + 1) + ((2 * k) ^ (i + 1) - 2 * k) =
        (2 * k) ^ (i + 2) - 2 * k
      omega

private theorem pow_two_mul_ge_self {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) :
    k ≤ (2 * k) ^ i := by
  calc k ≤ 2 * k := by omega
    _ = (2 * k) ^ 1 := (pow_one _).symm
    _ ≤ (2 * k) ^ i := Nat.pow_le_pow_right (by omega) hi

/-- In a bipartite edge set `C` between disjoint sets `A` and `B`, the number of `B`-neighbors
of `a ∈ A` is at least `(incEdges C a).card`. -/
private theorem card_bip_nbrs_ge {V : Type*} [DecidableEq V]
    {A B : Finset V} {C : Finset (Sym2 V)}
    (hdisj : Disjoint A B) (hC : ∀ e ∈ C, ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))
    {a : V} (ha : a ∈ A) :
    (incEdges C a).card ≤ (B.filter fun b => s(a, b) ∈ C).card := by
  have hsub : incEdges C a ⊆ (B.filter fun b => s(a, b) ∈ C).image (fun b => s(a, b)) := by
    intro e he
    rcases mem_incEdges.mp he with ⟨heC, hae⟩
    obtain ⟨a', ha', b', hb', rfl⟩ := hC e heC
    have ha_eq : a = a' := by
      rcases Sym2.mem_iff.mp hae with rfl | rfl
      · rfl
      · exact absurd ha (Finset.disjoint_right.mp hdisj hb')
    subst ha_eq
    exact Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr ⟨hb', heC⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem build_core_alt_path {V : Type*} [DecidableEq V]
    {X Y CX CY : Finset V} {C : Finset (Sym2 V)} {k : ℕ}
    (hdisj : Disjoint X Y) (hCX : CX ⊆ X) (hCY : CY ⊆ Y)
    (hC_bip : ∀ e ∈ C, ∃ x ∈ CX, ∃ y ∈ CY, e = s(x, y))
    (hdegX : ∀ x ∈ CX, k ≤ (incEdges C x).card)
    (hdegY : ∀ y ∈ CY, k ≤ (incEdges C y).card)
    {x0 : V} (hx0 : x0 ∈ CX) {Ptail : Finset V} (hx0_not : x0 ∉ Ptail)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : Ptail.card + m ≤ k) :
    ∃ L : List V,
      L.length = 2 * m ∧ L.Nodup ∧ L.head? = some x0 ∧
      (∃ ylast ∈ CY, L.getLast? = some ylast) ∧
      Disjoint L.toFinset Ptail ∧
      (L.toFinset.filter (· ∈ X)).card = m ∧
      ∀ (t : ℕ) (ht : t + 1 < L.length), s(L[t]'(by omega), L[t + 1]'ht) ∈ C := by
  have hdisjC : Disjoint CX CY := hdisj.mono hCX hCY
  have hC_bip_sym : ∀ e ∈ C, ∃ y ∈ CY, ∃ x ∈ CX, e = s(y, x) := by
    intro e he
    obtain ⟨x, hx, y, hy, rfl⟩ := hC_bip e he
    exact ⟨y, hy, x, hx, Sym2.eq_swap⟩
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      let nbrs : Finset V := CY.filter fun y => s(x0, y) ∈ C
      have hcard_nbrs : k ≤ nbrs.card :=
        (hdegX x0 hx0).trans (card_bip_nbrs_ge hdisjC hC_bip hx0)
      have hpos : 0 < (nbrs \ Ptail).card := by
        have := Finset.card_sdiff_add_card_inter nbrs Ptail
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrs) (s₂ := Ptail))
        omega
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_sdiff.mp hy1 with ⟨hy1nbr, hy1notP⟩
      rcases Finset.mem_filter.mp hy1nbr with ⟨hy1CY, he1⟩
      have hne : x0 ≠ y1 := fun h =>
        Finset.disjoint_left.mp hdisj (hCX hx0) (h ▸ hCY hy1CY)
      refine ⟨[x0, y1], rfl, by simp [hne], rfl, ⟨y1, hy1CY, rfl⟩, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro w hw
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hw
        rcases hw with rfl | rfl
        · exact hx0_not
        · exact hy1notP
      · have hfilt : ([x0, y1].toFinset.filter (· ∈ X)) = {x0} := by
          ext w
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_filter,
            Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hwX⟩
            · rfl
            · exact absurd hwX (Finset.disjoint_right.mp hdisj (hCY hy1CY))
          · rintro rfl
            exact ⟨Or.inl rfl, hCX hx0⟩
        rw [hfilt, Finset.card_singleton]
      · intro t ht
        have ht0 : t = 0 := by simp at ht; omega
        subst ht0
        exact he1
    | succ m =>
      obtain ⟨L, hLlen, hLnodup, hLhead, ⟨ylast, hylastCY, hLlast⟩, hLdisj, hLXcard, hLadj⟩ :=
        ih (by omega) (by omega)
      have hLne : L ≠ [] := by intro h; simp [h] at hLlen
      let nbrsY : Finset V := CX.filter fun x => s(ylast, x) ∈ C
      have hcard_nbrsY : k ≤ nbrsY.card :=
        (hdegY ylast hylastCY).trans (card_bip_nbrs_ge hdisjC.symm hC_bip_sym hylastCY)
      let forbX : Finset V := Ptail ∪ L.toFinset.filter (· ∈ X)
      have hforbX_lt : forbX.card < nbrsY.card := by
        have h1 : forbX.card ≤ Ptail.card + (L.toFinset.filter (· ∈ X)).card :=
          Finset.card_union_le _ _
        omega
      have hposX : 0 < (nbrsY \ forbX).card := by
        have := Finset.card_sdiff_add_card_inter nbrsY forbX
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrsY) (s₂ := forbX))
        omega
      obtain ⟨xnext, hxnext⟩ := Finset.card_pos.mp hposX
      rcases Finset.mem_sdiff.mp hxnext with ⟨hxnextNbr, hxnextNotForb⟩
      rcases Finset.mem_filter.mp hxnextNbr with ⟨hxnextCX, heYX⟩
      have hxnextNotP : xnext ∉ Ptail := fun h => hxnextNotForb (Finset.mem_union_left _ h)
      have hxnextNotL : xnext ∉ L := fun h =>
        hxnextNotForb (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, hCX hxnextCX⟩))
      let nbrsX : Finset V := CY.filter fun y => s(xnext, y) ∈ C
      have hcard_nbrsX : k ≤ nbrsX.card :=
        (hdegX xnext hxnextCX).trans (card_bip_nbrs_ge hdisjC hC_bip hxnextCX)
      have hLYcard : (L.toFinset.filter (· ∈ Y)).card ≤ m + 1 := by
        have hdisjXY : Disjoint (L.toFinset.filter (· ∈ X)) (L.toFinset.filter (· ∈ Y)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
        have hsub : (L.toFinset.filter (· ∈ X)) ∪ (L.toFinset.filter (· ∈ Y)) ⊆ L.toFinset :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjXY, List.toFinset_card_of_nodup hLnodup,
          hLlen, hLXcard] at hle
        omega
      let forbY : Finset V := Ptail ∪ L.toFinset.filter (· ∈ Y)
      have hforbY_lt : forbY.card < nbrsX.card := by
        have h1 : forbY.card ≤ Ptail.card + (L.toFinset.filter (· ∈ Y)).card :=
          Finset.card_union_le _ _
        omega
      have hposY : 0 < (nbrsX \ forbY).card := by
        have := Finset.card_sdiff_add_card_inter nbrsX forbY
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrsX) (s₂ := forbY))
        omega
      obtain ⟨ynext, hynext⟩ := Finset.card_pos.mp hposY
      rcases Finset.mem_sdiff.mp hynext with ⟨hynextNbr, hynextNotForb⟩
      rcases Finset.mem_filter.mp hynextNbr with ⟨hynextCY, heX'Y'⟩
      have hynextNotP : ynext ∉ Ptail := fun h => hynextNotForb (Finset.mem_union_left _ h)
      have hynextNotL : ynext ∉ L := fun h =>
        hynextNotForb (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, hCY hynextCY⟩))
      have hne_next : xnext ≠ ynext := fun h =>
        Finset.disjoint_left.mp hdisj (hCX hxnextCX) (h ▸ hCY hynextCY)
      refine ⟨L ++ [xnext, ynext], ?_, ?_, ?_, ⟨ynext, hynextCY, ?_⟩, ?_, ?_, ?_⟩
      · simp [hLlen]; omega
      · rw [List.nodup_append]
        refine ⟨hLnodup, by simp [hne_next], fun a ha b hb => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact fun h => hxnextNotL (h ▸ ha)
        · exact fun h => hynextNotL (h ▸ ha)
      · rw [List.head?_append_of_ne_nil _ hLne, hLhead]
      · simp
      · rw [Finset.disjoint_left]
        intro w hw
        rw [List.mem_toFinset, List.mem_append] at hw
        rcases hw with hwL | hw2
        · exact Finset.disjoint_left.mp hLdisj (List.mem_toFinset.mpr hwL)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
          rcases hw2 with rfl | rfl
          · exact hxnextNotP
          · exact hynextNotP
      · have hfilt : (L ++ [xnext, ynext]).toFinset.filter (· ∈ X) =
            insert xnext (L.toFinset.filter (· ∈ X)) := by
          ext w
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
            or_false]
          constructor
          · rintro ⟨hwL | rfl | rfl, hwX⟩
            · exact Or.inr ⟨hwL, hwX⟩
            · exact Or.inl rfl
            · exact absurd hwX (Finset.disjoint_right.mp hdisj (hCY hynextCY))
          · rintro (rfl | ⟨hwL, hwX⟩)
            · exact ⟨Or.inr (Or.inl rfl), hCX hxnextCX⟩
            · exact ⟨Or.inl hwL, hwX⟩
        rw [hfilt, Finset.card_insert_of_notMem, hLXcard]
        intro hmem
        exact hxnextNotL (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
      · intro t ht
        have htlen : t + 1 < L.length + 2 := by simpa using ht
        by_cases h1 : t + 1 < L.length
        · have hget1 : (L ++ [xnext, ynext])[t]'(by omega) = L[t]'(by omega) :=
            List.getElem_append_left (by omega)
          have hget2 : (L ++ [xnext, ynext])[t + 1]'ht = L[t + 1]'h1 :=
            List.getElem_append_left h1
          rw [hget1, hget2]
          exact hLadj t h1
        · by_cases h2 : t + 1 = L.length
          · have hget1 : (L ++ [xnext, ynext])[t]'(by omega) = L[L.length - 1]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              congr 1; omega
            have hget2 : (L ++ [xnext, ynext])[t + 1]'ht = xnext := by
              rw [List.getElem_append_right (by omega)]
              simp [h2]
            have hlast_eq : L[L.length - 1]'(by omega) = ylast := by
              have := @List.getLast?_eq_getElem? _ L
              rw [hLlast, List.getElem?_eq_getElem (by omega)] at this
              exact Option.some.inj this.symm
            rw [hget1, hget2, hlast_eq]
            exact heYX
          · have ht_eq : t = L.length := by omega
            have hget1 : (L ++ [xnext, ynext])[t]'(by omega) = xnext := by
              rw [List.getElem_append_right (by omega)]
              simp [ht_eq]
            have hget2 : (L ++ [xnext, ynext])[t + 1]'ht = ynext := by
              rw [List.getElem_append_right (by omega)]
              simp [ht_eq]
            rw [hget1, hget2]
            exact heX'Y'

/-! ### Lemma 6 (`lem:cycle`), Repaired Lemma 7 (`lem:ker`), and Theorem 2 (`lem:density`) -/

section CoreAndDensity

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
  (X Y : Finset V) (k : ℕ)

/-- Lemma 6 (`lem:cycle`, `main.tex:613-686`): if `Core_i(u)` has at least one edge for some
`1 ≤ i ≤ k - 1` and `u ∈ V`, then `G` contains a `2k`-cycle (`cycleGraph (2 * k) ⊑ G`). -/
theorem exists_even_cycle_of_nonempty_core (hHG : H ≤ G) (hdisj : Disjoint X Y)
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (hk : 2 ≤ k) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1) {u : V}
    (hcore : (coreEdges G H X Y k i u).Nonempty) :
    cycleGraph (2 * k) ⊑ G := by
  classical
  have hthresh_pos : 0 < (2 * k) ^ i := pow_pos (by omega) i
  have hk_thresh : k ≤ (2 * k) ^ i := pow_two_mul_ge_self hk hi1
  have hbipIn := isBipEdgeSet_inEdges G H X Y k hdisj hbip i u
  have hdeg := peelBipartite_core_deg_ge k X Y ((2 * k) ^ i) (inEdges G H X Y k i u)
  set C := coreEdges G H X Y k i u
  set CX := coreX G H X Y k i u
  set CY := coreY G H X Y k i u
  have hCX_X : CX ⊆ X := peelBipartite_SX_subset hthresh_pos hk_thresh hbipIn
  have hCY_Y : CY ⊆ Y := peelBipartite_SY_subset hthresh_pos hk_thresh hbipIn
  have hC_sub_in : C ⊆ inEdges G H X Y k i u :=
    peelCoreEdges_subset_in k X Y ((2 * k) ^ i) (inEdges G H X Y k i u)
  have hC_bip : ∀ e ∈ C, ∃ x ∈ CX, ∃ y ∈ CY, e = s(x, y) := fun _ he =>
    peelCoreEdges_mem_bip he
  -- Step 1: pick an edge s(x0, y0) ∈ C and obtain a simple path P from x0 to u of length i
  obtain ⟨e0, he0C⟩ := hcore
  obtain ⟨x0, hx0CX, y0, hy0CY, he0eq⟩ := hC_bip e0 he0C
  subst he0eq
  obtain ⟨p, hpPath, hplen, _⟩ :=
    exists_path_of_mem_inEdges G H X Y k hdisj (hCX_X hx0CX) (hCY_Y hy0CY) (hC_sub_in he0C)
  let Ptail : Finset V := p.support.tail.toFinset
  have hPtail_card : Ptail.card = i := by
    have hnodup_tail : p.support.tail.Nodup := hpPath.support_nodup.tail
    rw [List.toFinset_card_of_nodup hnodup_tail, List.length_tail, Walk.length_support, hplen]
    omega
  have hx0_not_Ptail : x0 ∉ Ptail := by
    rw [List.mem_toFinset]
    have hcons : p.support = x0 :: p.support.tail := by
      cases p with
      | nil => rfl
      | cons _ _ => rfl
    have hnodup := hpPath.support_nodup
    rw [hcons, List.nodup_cons] at hnodup
    exact hnodup.1
  -- Step 2: build the alternating path P' of length 2*(k-i)-1 (2*(k-i) vertices) in Core_i(u)
  obtain ⟨L', hL'len, hL'nodup, hL'head, ⟨ylast, hylastCY, hL'last⟩, hL'disj, hL'Xcard, hL'adj⟩ :=
    build_core_alt_path hdisj hCX_X hCY_Y hC_bip hdeg.1 hdeg.2 hx0CX hx0_not_Ptail
      (m := k - i) (by omega) (by omega)
  -- Step 3: bound forbidden edges A and X_bad to find e' = s(xlast, ylast) ∈ in_i(ylast, u)
  let Uused : Finset V := Ptail ∪ L'.toFinset
  have hUused_card : Uused.card ≤ 2 * k - i := by
    calc Uused.card ≤ Ptail.card + L'.toFinset.card := Finset.card_union_le _ _
      _ = i + 2 * (k - i) := by rw [hPtail_card, List.toFinset_card_of_nodup hL'nodup, hL'len]
      _ = 2 * k - i := by omega
  let A : Finset (Sym2 V) :=
    Uused.biUnion fun w =>
      (Finset.Ico 1 i).biUnion fun j => incEdges (outEdges G H X Y k j w) ylast
  let B : Finset (Sym2 V) :=
    (Uused.filter (· ∈ X)).image fun x => s(x, ylast)
  have hA_card : A.card ≤ (2 * k) ^ i - 2 * k := by
    have hinner : ∀ w ∈ Uused,
        ((Finset.Ico 1 i).biUnion fun j => incEdges (outEdges G H X Y k j w) ylast).card ≤
          ∑ j ∈ Finset.Ico 1 i, (2 * k) ^ j := by
      intro w _
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j hj => ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [outEdges_succ]
      have hlt := peelBipartite_out_card_lt (k := k)
        (pow_pos (by omega : 0 < 2 * k) (j' + 1))
        (pow_two_mul_ge_self hk (by omega))
        (isBipEdgeSet_inEdges G H X Y k hdisj hbip (j' + 1) w)
        (hCY_Y hylastCY)
      exact Nat.le_of_lt hlt
    calc A.card
        ≤ ∑ w ∈ Uused,
            ((Finset.Ico 1 i).biUnion fun j => incEdges (outEdges G H X Y k j w) ylast).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ Uused, ∑ j ∈ Finset.Ico 1 i, (2 * k) ^ j := Finset.sum_le_sum hinner
      _ = Uused.card * ∑ j ∈ Finset.Ico 1 i, (2 * k) ^ j := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * k - 1) * ∑ j ∈ Finset.Ico 1 i, (2 * k) ^ j :=
          Nat.mul_le_mul_right _ (hUused_card.trans (by omega))
      _ = (2 * k) ^ i - 2 * k := telescoping_geom_bound hk hi1
  have hB_card : B.card ≤ k := by
    calc B.card ≤ (Uused.filter (· ∈ X)).card := Finset.card_image_le
      _ ≤ (Ptail.filter (· ∈ X)).card + (L'.toFinset.filter (· ∈ X)).card := by
          rw [Finset.filter_union]
          exact Finset.card_union_le _ _
      _ ≤ Ptail.card + (k - i) :=
          Nat.add_le_add (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
      _ = k := by rw [hPtail_card]; omega
  have hdeg_ylast : (2 * k) ^ i ≤ (incEdges (inEdges G H X Y k i u) ylast).card :=
    peelBipartite_deg_in_ge hthresh_pos hk_thresh hbipIn hylastCY
  have hAB_lt : (A ∪ B).card < (incEdges (inEdges G H X Y k i u) ylast).card := by
    have hpow_ge : 2 * k ≤ (2 * k) ^ i := by
      calc 2 * k = (2 * k) ^ 1 := (pow_one _).symm
        _ ≤ (2 * k) ^ i := Nat.pow_le_pow_right (by omega) hi1
    have h1 := Finset.card_union_le A B
    omega
  have hdiff_pos : 0 < (incEdges (inEdges G H X Y k i u) ylast \ (A ∪ B)).card := by
    have := Finset.card_sdiff_add_card_inter (incEdges (inEdges G H X Y k i u) ylast) (A ∪ B)
    have := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := incEdges (inEdges G H X Y k i u) ylast) (s₂ := A ∪ B))
    omega
  obtain ⟨e', he'diff⟩ := Finset.card_pos.mp hdiff_pos
  rcases Finset.mem_sdiff.mp he'diff with ⟨he'inc, he'notAB⟩
  rcases mem_incEdges.mp he'inc with ⟨he'in, hylaste'⟩
  obtain ⟨xlast, hxlastX, y', hy'Y, he'eq⟩ := hbipIn.mem_edges e' he'in
  have hy'_eq : ylast = y' := by
    rw [he'eq] at hylaste'
    rcases Sym2.mem_iff.mp hylaste' with rfl | rfl
    · exact absurd hxlastX (Finset.disjoint_right.mp hdisj (hCY_Y hylastCY))
    · rfl
  subst hy'_eq
  subst he'eq
  have hxlast_not_U : xlast ∉ Uused := by
    intro hxU
    apply he'notAB
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨xlast, Finset.mem_filter.mpr ⟨hxU, hxlastX⟩, rfl⟩)
  have he'_not_out : ∀ w ∈ Uused, ∀ j ∈ Finset.Ico 1 i,
      s(xlast, ylast) ∉ incEdges (outEdges G H X Y k j w) ylast := by
    intro w hw j hj hmem
    apply he'notAB
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨w, hw, Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩⟩)
  -- Step 4: trace simple path P'' from xlast to u and assemble the 2k-cycle
  obtain ⟨p'', hp''Path, hp''len, hp''out⟩ :=
    exists_path_of_mem_inEdges G H X Y k hdisj hxlastX (hCY_Y hylastCY) he'in
  let LP : List V := p.support.reverse.dropLast
  let LP'' : List V := p''.support.dropLast
  let Clist : List V := LP ++ L' ++ LP''
  have hLP_len : LP.length = i := by
    simp [LP, Walk.length_support, hplen]
  have hLP''_len : LP''.length = i := by
    simp [LP'', Walk.length_support, hp''len]
  have hClen : Clist.length = 2 * k := by
    simp only [Clist, List.length_append, hLP_len, hL'len, hLP''_len]
    omega
  have hLP_mem : ∀ w, w ∈ LP ↔ w ∈ Ptail := by
    intro w
    have hcons : p.support = x0 :: p.support.tail := by
      cases p with
      | nil => rfl
      | cons _ _ => rfl
    have hrev : p.support.reverse = p.support.tail.reverse ++ [x0] := by
      conv_lhs => rw [hcons]
      rw [List.reverse_cons]
    have hdrop : LP = p.support.tail.reverse := by
      change p.support.reverse.dropLast = _
      rw [hrev, List.dropLast_concat]
    simp [hdrop, Ptail]
  have hLP''_get : ∀ (j : ℕ) (hj : j < i), LP''[j]'(by omega) = p''.getVert j := by
    intro j hj
    have hj' : j < p''.support.length := by rw [Walk.length_support, hp''len]; omega
    have hdrop_len : j < p''.support.dropLast.length := by
      rw [List.length_dropLast, Walk.length_support, hp''len]; omega
    calc LP''[j]'(by omega)
        = p''.support[j]'hj' := List.getElem_dropLast hdrop_len
      _ = p''.getVert j := (Walk.getVert_eq_support_getElem p'' (by omega)).symm
  have hLP''_disj_U : ∀ w ∈ LP'', w ∉ Uused := by
    intro w hw hwU
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    have hji : j < i := by omega
    rw [hLP''_get j hji] at hwU
    cases j with
    | zero =>
      rw [Walk.getVert_zero] at hwU
      exact hxlast_not_U hwU
    | succ j =>
      exact he'_not_out (p''.getVert (j + 1)) hwU (j + 1)
        (Finset.mem_Ico.mpr ⟨by omega, hji⟩) (hp''out (j + 1) hji)
  have hCnodup : Clist.Nodup := by
    have hLPnodup : LP.Nodup :=
      (List.nodup_reverse.mpr hpPath.support_nodup).sublist (List.dropLast_sublist _)
    have hLP''nodup : LP''.Nodup :=
      hp''Path.support_nodup.sublist (List.dropLast_sublist _)
    have h12 : (LP ++ L').Nodup := by
      rw [List.nodup_append]
      refine ⟨hLPnodup, hL'nodup, fun a ha b hb hEq => ?_⟩
      subst hEq
      exact Finset.disjoint_left.mp hL'disj (List.mem_toFinset.mpr hb) ((hLP_mem a).mp ha)
    rw [List.nodup_append]
    refine ⟨h12, hLP''nodup, fun a ha b hb hEq => ?_⟩
    subst hEq
    apply hLP''_disj_U a hb
    rw [List.mem_append] at ha
    rcases ha with ha1 | ha2
    · exact Finset.mem_union_left _ ((hLP_mem a).mp ha1)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha2)
  have hLP_get : ∀ (j : ℕ) (hj : j < i), LP[j]'(by omega) = p.getVert (i - j) := by
    intro j hj
    have hj_rev : j < p.support.reverse.length := by
      rw [List.length_reverse, Walk.length_support, hplen]; omega
    have hdrop_len : j < p.support.reverse.dropLast.length := by
      rw [List.length_dropLast, List.length_reverse, Walk.length_support, hplen]; omega
    calc LP[j]'(by omega)
        = p.support.reverse[j]'hj_rev := List.getElem_dropLast hdrop_len
      _ = p.support[p.support.length - 1 - j]'(by rw [Walk.length_support, hplen]; omega) :=
          List.getElem_reverse _
      _ = p.support[i - j]'(by rw [Walk.length_support, hplen]; omega) := by
          congr 1; rw [Walk.length_support, hplen]; omega
      _ = p.getVert (i - j) := (Walk.getVert_eq_support_getElem p (by omega)).symm
  have hL'_0 : L'[0]'(by omega) = x0 := by
    have := @List.head?_eq_getElem? _ L'
    rw [hL'head, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this.symm
  have hL'_last : L'[2 * (k - i) - 1]'(by omega) = ylast := by
    have := @List.getLast?_eq_getElem? _ L'
    rw [hL'last, hL'len, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this.symm
  have hadj_C : ∀ (t : ℕ) (ht : t + 1 < Clist.length),
      G.Adj (Clist[t]'(by omega)) (Clist[t + 1]'ht) := by
    intro t ht
    by_cases h1 : t + 1 < i
    · have g1 : Clist[t]'(by omega) = p.getVert (i - t) := by
        rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
          List.getElem_append_left (by omega)]
        exact hLP_get t (by omega)
      have g2 : Clist[t + 1]'ht = p.getVert (i - (t + 1)) := by
        rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
          List.getElem_append_left (by omega)]
        exact hLP_get (t + 1) h1
      rw [g1, g2]
      have hidx : i - (t + 1) + 1 = i - t := by omega
      rw [← hidx]
      exact (Walk.adj_getVert_succ p (by omega)).symm
    · by_cases h2 : t + 1 = i
      · have g1 : Clist[t]'(by omega) = p.getVert 1 := by
          rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
            List.getElem_append_left (by omega), hLP_get t (by omega)]
          congr 1; omega
        have g2 : Clist[t + 1]'ht = x0 := by
          rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
            List.getElem_append_right (by omega)]
          simpa [hLP_len, h2] using hL'_0
        rw [g1, g2]
        have hadj0 := Walk.adj_getVert_succ p (by omega : 0 < p.length)
        rw [Walk.getVert_zero] at hadj0
        exact hadj0.symm
      · by_cases h3 : t + 1 < i + 2 * (k - i)
        · have g1 : Clist[t]'(by omega) = L'[t - i]'(by omega) := by
            rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
              List.getElem_append_right (by omega)]
            simp [hLP_len]
          have g2 : Clist[t + 1]'ht = L'[t - i + 1]'(by omega) := by
            rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
              List.getElem_append_right (by omega)]
            simp only [hLP_len]
            congr 1; omega
          rw [g1, g2]
          have heC := hL'adj (t - i) (by omega)
          have heH : s(L'[t - i]'(by omega), L'[t - i + 1]'(by omega)) ∈ H.edgeFinset :=
            inEdges_subset_H G H X Y k i u (hC_sub_in heC)
          exact hHG (SimpleGraph.mem_edgeFinset.mp heH)
        · by_cases h4 : t + 1 = i + 2 * (k - i)
          · have g1 : Clist[t]'(by omega) = ylast := by
              rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
                List.getElem_append_right (by omega)]
              simp only [hLP_len]
              have hidx : t - i = 2 * (k - i) - 1 := by omega
              simpa [hidx] using hL'_last
            have g2 : Clist[t + 1]'ht = xlast := by
              rw [List.getElem_append_right (by simp [hLP_len, hL'len]; omega)]
              have hidx : t + 1 - (LP ++ L').length = 0 := by
                simp [hLP_len, hL'len]; omega
              calc LP''[t + 1 - (LP ++ L').length]'(by simp [hLP_len, hL'len, hLP''_len]; omega)
                  = LP''[0]'(by omega) := by congr 1
                _ = p''.getVert 0 := hLP''_get 0 hi1
                _ = xlast := Walk.getVert_zero p''
            rw [g1, g2]
            have heH : s(xlast, ylast) ∈ H.edgeFinset := inEdges_subset_H G H X Y k i u he'in
            exact (hHG (SimpleGraph.mem_edgeFinset.mp heH)).symm
          · have g1 : Clist[t]'(by omega) = p''.getVert (t - (i + 2 * (k - i))) := by
              rw [List.getElem_append_right (by simp [hLP_len, hL'len]; omega)]
              have hidx : t - (LP ++ L').length = t - (i + 2 * (k - i)) := by
                simp [hLP_len, hL'len]
              calc LP''[t - (LP ++ L').length]'(by simp [hLP_len, hL'len, hLP''_len]; omega)
                  = LP''[t - (i + 2 * (k - i))]'(by omega) := by congr 1
                _ = p''.getVert (t - (i + 2 * (k - i))) := hLP''_get _ (by omega)
            have g2 : Clist[t + 1]'ht = p''.getVert (t - (i + 2 * (k - i)) + 1) := by
              rw [List.getElem_append_right (by simp [hLP_len, hL'len]; omega)]
              have hidx : t + 1 - (LP ++ L').length = t - (i + 2 * (k - i)) + 1 := by
                simp [hLP_len, hL'len]; omega
              calc LP''[t + 1 - (LP ++ L').length]'(by simp [hLP_len, hL'len, hLP''_len]; omega)
                  = LP''[t - (i + 2 * (k - i)) + 1]'(by omega) := by congr 1
                _ = p''.getVert (t - (i + 2 * (k - i)) + 1) := hLP''_get _ (by omega)
            rw [g1, g2]
            exact Walk.adj_getVert_succ p'' (by omega)
  have hwrap_C : G.Adj (Clist[Clist.length - 1]'(by omega)) (Clist[0]'(by omega)) := by
    have g1 : Clist[Clist.length - 1]'(by omega) = p''.getVert (i - 1) := by
      rw [List.getElem_append_right (by simp [hClen, hLP_len, hL'len]; omega)]
      have hidx : Clist.length - 1 - (LP ++ L').length = i - 1 := by
        simp [hClen, hLP_len, hL'len]; omega
      calc LP''[Clist.length - 1 - (LP ++ L').length]'(by
            simp [hClen, hLP_len, hL'len, hLP''_len]; omega)
          = LP''[i - 1]'(by omega) := by congr 1
        _ = p''.getVert (i - 1) := hLP''_get (i - 1) (by omega)
    have g2 : Clist[0]'(by omega) = p''.getVert i := by
      rw [List.getElem_append_left (by simp [hLP_len, hL'len]; omega),
        List.getElem_append_left (by omega), hLP_get 0 hi1, Nat.sub_zero]
      have h1 : p.getVert i = u := by rw [← hplen, Walk.getVert_length]
      have h2 : p''.getVert i = u := by rw [← hp''len, Walk.getVert_length]
      exact h1.trans h2.symm
    rw [g1, g2]
    have hidx : (i - 1) + 1 = i := by omega
    rw [← hidx]
    exact Walk.adj_getVert_succ p'' (by omega)
  have hcopy := cycleGraph_isContained_of_list (by omega : 3 ≤ Clist.length) hCnodup hadj_C hwrap_C
  rwa [hClen] at hcopy

/-- Repaired Lemma 7 (`lem:ker`, `main.tex:689-714`, over `1 ≤ i ≤ ℓ`): under the dense bipartite
subgraph hypothesis `H.edgeFinset.card > (2k)^ℓ · n` with `X ⊆ R_ℓ(v)`, there exist
`i ∈ {1, …, ℓ}` and `u ∈ V` such that `coreEdges G H X Y k i u` is nonempty. -/
theorem exists_nonempty_core (hdisj : Disjoint X Y)
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (hk : 2 ≤ k) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) {v : V}
    (hXR : X ⊆ reachableByPath G ℓ v)
    (hdense : (2 * k) ^ ℓ * Fintype.card V < H.edgeFinset.card) :
    ∃ i ∈ Finset.Icc 1 ℓ, ∃ u : V, (coreEdges G H X Y k i u).Nonempty := by
  classical
  by_contra hnone
  push Not at hnone
  have hcore_empty : ∀ i ∈ Finset.Icc 1 ℓ, ∀ u : V, coreEdges G H X Y k i u = ∅ := hnone
  have hsurv : ∀ x ∈ X,
      (incEdges H.edgeFinset x).card ≤
        (incEdges (outEdges G H X Y k ℓ v) x).card + ℓ * (k - 1) := by
    intro x hx
    have hxR : x ∈ reachableByPath G ℓ v := hXR hx
    rw [mem_reachableByPath_comm, mem_reachableByPath] at hxR
    obtain ⟨p, hpPath, hplen⟩ := hxR
    let S : ℕ → Finset (Sym2 V) := fun i =>
      (incEdges H.edgeFinset x).filter fun e =>
        ∀ j ≤ i, e ∈ outEdges G H X Y k j (p.getVert j)
    have hS0 : S 0 = incEdges H.edgeFinset x := by
      ext e
      simp only [S, Finset.mem_filter, Nat.le_zero]
      constructor
      · exact fun h => h.1
      · intro he
        refine ⟨he, fun j hj => ?_⟩
        subst hj
        rw [Walk.getVert_zero, outEdges_zero]
        simp only [hx, ↓reduceIte]
        exact he
    have hS_step : ∀ i < ℓ, (S i).card ≤ (S (i + 1)).card + (k - 1) := by
      intro i hi
      have hSi_sub_in : S i ⊆ incEdges (inEdges G H X Y k (i + 1) (p.getVert (i + 1))) x := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heInc, hall⟩
        rcases mem_incEdges.mp heInc with ⟨heH, hxe⟩
        obtain ⟨x', hx', y', hy', rfl⟩ := (isBipEdgeSet_H H X Y hdisj hbip).mem_edges e heH
        have hx_eq : x = x' := by
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · rfl
          · exact absurd hx (Finset.disjoint_right.mp hdisj hy')
        subst hx_eq
        refine mem_incEdges.mpr ⟨?_, Sym2.mem_mk_left x y'⟩
        exact mem_inEdges_along_path G H X Y k hpPath hplen (by omega) (by omega) hx hy' heH
          fun j hj => hall j (by omega)
      have hSi1_sub : S (i + 1) ⊆ S i := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heInc, hall⟩
        exact Finset.mem_filter.mpr ⟨heInc, fun j hj => hall j (by omega)⟩
      have hdiff_sub : S i \ S (i + 1) ⊆
          incEdges (inEdges G H X Y k (i + 1) (p.getVert (i + 1))) x \
            outEdges G H X Y k (i + 1) (p.getVert (i + 1)) := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heSi, heNotSi1⟩
        refine Finset.mem_sdiff.mpr ⟨hSi_sub_in heSi, fun hout => heNotSi1 ?_⟩
        rcases Finset.mem_filter.mp heSi with ⟨heInc, hall⟩
        refine Finset.mem_filter.mpr ⟨heInc, fun j hj => ?_⟩
        by_cases hj' : j ≤ i
        · exact hall j hj'
        · have heq : j = i + 1 := by omega
          subst heq
          exact hout
      have hpeel := peelBipartite_in_sdiff_out_card_le (k := k)
        (pow_pos (by omega : 0 < 2 * k) (i + 1))
        (pow_two_mul_ge_self hk (by omega))
        (isBipEdgeSet_inEdges G H X Y k hdisj hbip (i + 1) (p.getVert (i + 1))) hx
      have hce : peelCoreEdges k X Y ((2 * k) ^ (i + 1))
          (inEdges G H X Y k (i + 1) (p.getVert (i + 1))) = ∅ :=
        hcore_empty (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (p.getVert (i + 1))
      rw [hce, incEdges_empty, Finset.card_empty, zero_add] at hpeel
      have hcard_diff : (S i \ S (i + 1)).card ≤ k - 1 :=
        (Finset.card_le_card hdiff_sub).trans (by simpa [outEdges_succ] using hpeel)
      have hle_sub := Finset.card_le_card hSi1_sub
      have hsdiff := Finset.card_sdiff_of_subset hSi1_sub
      omega
    have hS_ind : ∀ m ≤ ℓ, (incEdges H.edgeFinset x).card ≤ (S m).card + m * (k - 1) := by
      intro m hm
      induction m with
      | zero => rw [hS0]; simp
      | succ m ihm =>
        have h1 := ihm (by omega)
        have h2 := hS_step m (by omega)
        have h3 : (m + 1) * (k - 1) = m * (k - 1) + (k - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    have hSℓ_sub : S ℓ ⊆ incEdges (outEdges G H X Y k ℓ v) x := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heInc, hall⟩
      have hout := hall ℓ le_rfl
      have hv : p.getVert ℓ = v := by rw [← hplen, Walk.getVert_length]
      rw [hv] at hout
      exact mem_incEdges.mpr ⟨hout, (mem_incEdges.mp heInc).2⟩
    calc (incEdges H.edgeFinset x).card
        ≤ (S ℓ).card + ℓ * (k - 1) := hS_ind ℓ le_rfl
      _ ≤ (incEdges (outEdges G H X Y k ℓ v) x).card + ℓ * (k - 1) :=
          Nat.add_le_add_right (Finset.card_le_card hSℓ_sub) _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hout_sub_in : outEdges G H X Y k (m + 1) v ⊆ inEdges G H X Y k (m + 1) v := by
    rw [outEdges_succ]
    exact peelBipartite_Facc_subset (k := k) (pow_pos (by omega : 0 < 2 * k) (m + 1))
      (pow_two_mul_ge_self hk (by omega))
      (isBipEdgeSet_inEdges G H X Y k hdisj hbip (m + 1) v)
  have hbip_out : IsBipEdgeSet X Y (outEdges G H X Y k (m + 1) v) :=
    ⟨hdisj, fun e he => (isBipEdgeSet_inEdges G H X Y k hdisj hbip (m + 1) v).mem_edges e
      (hout_sub_in he)⟩
  have hsum_H : H.edgeFinset.card ≤
      (outEdges G H X Y k (m + 1) v).card + (m + 1) * (k - 1) * X.card := by
    calc H.edgeFinset.card
        = ∑ x ∈ X, (incEdges H.edgeFinset x).card :=
          card_bip_edges_eq_sum_left (isBipEdgeSet_H H X Y hdisj hbip)
      _ ≤ ∑ x ∈ X, ((incEdges (outEdges G H X Y k (m + 1) v) x).card + (m + 1) * (k - 1)) :=
          Finset.sum_le_sum hsurv
      _ = (∑ x ∈ X, (incEdges (outEdges G H X Y k (m + 1) v) x).card) +
            ∑ _x ∈ X, (m + 1) * (k - 1) := Finset.sum_add_distrib
      _ = (outEdges G H X Y k (m + 1) v).card + (m + 1) * (k - 1) * X.card := by
          rw [← card_bip_edges_eq_sum_left hbip_out, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hout_le : (outEdges G H X Y k (m + 1) v).card ≤ (2 * k) ^ (m + 1) * Y.card := by
    rw [card_bip_edges_eq_sum_right hbip_out]
    calc ∑ y ∈ Y, (incEdges (outEdges G H X Y k (m + 1) v) y).card
        ≤ ∑ _y ∈ Y, (2 * k) ^ (m + 1) := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [outEdges_succ]
          exact Nat.le_of_lt (peelBipartite_out_card_lt (k := k)
            (pow_pos (by omega : 0 < 2 * k) (m + 1))
            (pow_two_mul_ge_self hk (by omega))
            (isBipEdgeSet_inEdges G H X Y k hdisj hbip (m + 1) v) hy)
      _ = (2 * k) ^ (m + 1) * Y.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hℓk_le : (m + 1) * (k - 1) ≤ (2 * k) ^ (m + 1) := by
    cases m with
    | zero => simp; omega
    | succ m =>
      calc (m + 1 + 1) * (k - 1)
          ≤ (2 * k) * (2 * k) := Nat.mul_le_mul (by omega) (by omega)
        _ = (2 * k) ^ 2 := by rw [Nat.pow_two]
        _ ≤ (2 * k) ^ (m + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hXY_card : X.card + Y.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hcontra : H.edgeFinset.card ≤ (2 * k) ^ (m + 1) * Fintype.card V := by
    calc H.edgeFinset.card
        ≤ (2 * k) ^ (m + 1) * Y.card + (2 * k) ^ (m + 1) * X.card := by
          have := Nat.mul_le_mul_right X.card hℓk_le
          omega
      _ = (2 * k) ^ (m + 1) * (Y.card + X.card) := by rw [Nat.mul_add]
      _ ≤ (2 * k) ^ (m + 1) * Fintype.card V := Nat.mul_le_mul_left _ (by omega)
  have hdense' : (2 * k) ^ (m + 1) * Fintype.card V < H.edgeFinset.card := hdense
  omega

end CoreAndDensity

/-- Theorem 2 (`lem:density`, `main.tex:104-108`): let `G = (V, E)` be a finite `n`-node graph,
`k ≥ 2`, `v ∈ V`, and `ℓ ∈ {1, …, k - 1}`. If `∑ u ∈ R_ℓ(v), deg(u) > 6 · (2k)^ℓ · n`, then `G`
contains a `2k`-cycle (`cycleGraph (2 * k) ⊑ G`). -/
theorem exists_even_cycle_of_sum_reachable_degree_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) {v : V}
    (hsum : 6 * (2 * k) ^ ℓ * Fintype.card V < ∑ u ∈ reachableByPath G ℓ v, G.degree u) :
    cycleGraph (2 * k) ⊑ G := by
  classical
  obtain ⟨H, hHdec, X, Y, hHG, hdisj, hXR, hbip, h6E⟩ :=
    exists_dense_bipartite_subgraph G (reachableByPath G ℓ v)
  have hdense : (2 * k) ^ ℓ * Fintype.card V < H.edgeFinset.card := by
    rw [Nat.mul_assoc] at hsum
    omega
  obtain ⟨i, hi, u, hcore⟩ :=
    exists_nonempty_core G H X Y k hdisj hbip hk hℓ1 hℓk hXR hdense
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiℓ⟩
  exact exists_even_cycle_of_nonempty_core G H X Y k hHG hdisj hbip hk hi1 (hiℓ.trans hℓk) hcore

end Papers.arxiv_2412_11195

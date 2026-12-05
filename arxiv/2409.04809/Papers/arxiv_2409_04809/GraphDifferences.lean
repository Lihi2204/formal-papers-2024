module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.OrderedGirthRamsey
public import Papers.arxiv_2409_04809.ThetaGraph
public import Papers.arxiv_2409_04809.LocalRamsey

import Papers.arxiv_2409_04809.Defs
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Order.Nat

/-!
# Power Vertex Sets, Graph Difference Sets, and Path/Cycle Helpers

Foundational construction and base-$m$ / walk lemmas for Section 3 of
Reiher–Rödl–Schacht (`arXiv:2409.04809`):

1. **Power vertex sets and graph difference sets**:
   on $V_m = \{m^n : n \in \mathbb{N}\}$ (`powSet m`), define `diffSetOfGraph G` as the set of
   positive differences $b - a$ over edges $ab \in E(G)$ with $a < b$, together with the
   bijection `diffToEdgeEquiv` between `diffSetOfGraph G` and `G.edgeSet` for $m \ge 2$.
2. **Walk lifting and short-cycle chordlessness**:
   `liftWalkToOrderedEmbedding`, `exists_cycle_of_minDegree_two`,
   `isChordless_of_cycle_length_eq_two_mul`, and `list_pairwise_le_of_monotone`.

## Main declarations

* `powSet`, `powSet_def`, `mem_powSet`, `powSet_infinite`.
* `diffSetOfGraph`, `diffSetOfGraph_def`, `mem_diffSetOfGraph`.
* `powOrderIso`, `expOfPow`, `loVert`, `hiVert`, `loExp`, `hiExp`, `diffToEdgeEquiv`.
* `liftWalkToOrderedEmbedding`, `exists_cycle_of_minDegree_two`,
  `isChordless_of_cycle_length_eq_two_mul`, `list_pairwise_le_of_monotone`.

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Section 3 (`\label{sec:proof}`, lines 839–905): all declarations in this module.
-/

public section

namespace Papers.arxiv_2409_04809

open Finset SimpleGraph

/-! ### Part 1: Power vertex sets and graph difference sets -/

/-- The set $\{m^n : n \in \mathbb{N}\}$ of natural-number powers of `m`. -/
@[expose] def powSet (m : ℕ) : Set ℕ := Set.range (fun n : ℕ ↦ m ^ n)

/-- Definitional expansion of `powSet`. -/
theorem powSet_def (m : ℕ) : powSet m = Set.range (fun n : ℕ ↦ m ^ n) := rfl

@[simp]
theorem mem_powSet {m x : ℕ} : x ∈ powSet m ↔ ∃ n : ℕ, m ^ n = x := Iff.rfl

/-- For `2 ≤ m`, the power set `powSet m` is infinite. -/
theorem powSet_infinite {m : ℕ} (hm : 2 ≤ m) : (powSet m).Infinite :=
  Set.infinite_range_of_injective (Nat.pow_right_injective hm)

/-- The difference set $\{b - a : ab \in E(G) \text{ and } a < b\}$ of a simple graph `G`
on a subset `V ⊆ ℕ`. -/
@[expose] def diffSetOfGraph {V : Set ℕ} (G : SimpleGraph V) : Set ℕ :=
  { d : ℕ | ∃ (a b : V), G.Adj a b ∧ (a : ℕ) < (b : ℕ) ∧ d = (b : ℕ) - (a : ℕ) }

/-- Definitional expansion of `diffSetOfGraph`. -/
theorem diffSetOfGraph_def {V : Set ℕ} (G : SimpleGraph V) :
    diffSetOfGraph G =
      { d : ℕ | ∃ (a b : V), G.Adj a b ∧ (a : ℕ) < (b : ℕ) ∧ d = (b : ℕ) - (a : ℕ) } := rfl

@[simp]
theorem mem_diffSetOfGraph {V : Set ℕ} {G : SimpleGraph V} {d : ℕ} :
    d ∈ diffSetOfGraph G ↔ ∃ (a b : V), G.Adj a b ∧ (a : ℕ) < (b : ℕ) ∧ d = (b : ℕ) - (a : ℕ) :=
  Iff.rfl

/-! ### Base-`m` and edge-encoding helpers -/

/-- Order isomorphism `ℕ ≃o powSet m` sending `n` to `m ^ n` for `2 ≤ m`. -/
@[expose] noncomputable def powOrderIso {m : ℕ} (hm : 2 ≤ m) : ℕ ≃o powSet m :=
  StrictMono.orderIsoOfSurjective (fun n : ℕ ↦ (⟨m ^ n, ⟨n, rfl⟩⟩ : powSet m))
    (fun _ _ hab ↦ Subtype.mk_lt_mk.mpr (Nat.pow_lt_pow_right (by omega) hab))
    (fun ⟨_, n, rfl⟩ ↦ ⟨n, rfl⟩)

/-- Base-`m` logarithm on `powSet m`. -/
@[expose] noncomputable def expOfPow {m : ℕ} (hm : 2 ≤ m) (a : powSet m) : ℕ :=
  (powOrderIso hm).symm a

lemma pow_expOfPow {m : ℕ} (hm : 2 ≤ m) (a : powSet m) :
    m ^ (expOfPow hm a) = (a : ℕ) :=
  congrArg Subtype.val ((powOrderIso hm).apply_symm_apply a)

lemma expOfPow_lt_iff {m : ℕ} (hm : 2 ≤ m) {a b : powSet m} :
    expOfPow hm a < expOfPow hm b ↔ (a : ℕ) < (b : ℕ) := by
  simp [expOfPow]

lemma expOfPow_injective {m : ℕ} (hm : 2 ≤ m) : Function.Injective (expOfPow hm) :=
  (powOrderIso hm).symm.injective

/-- Absolute difference `|b - a|` of an unordered pair `s(a, b)` in `V ⊆ ℕ`. -/
@[expose] def edgeDiff {V : Set ℕ} (e : Sym2 V) : ℕ :=
  e.lift ⟨fun (a b : V) ↦ Int.natAbs ((b : ℤ) - (a : ℤ)),
    fun a b ↦ (congrArg Int.natAbs (neg_sub (a : ℤ) (b : ℤ))).symm.trans
      (Int.natAbs_neg ((a : ℤ) - (b : ℤ)))⟩

lemma edgeDiff_mk_of_lt {V : Set ℕ} {a b : V} (hab : (a : ℕ) < (b : ℕ)) :
    edgeDiff s(a, b) = (b : ℕ) - (a : ℕ) := by
  simp only [edgeDiff, Sym2.lift_mk]
  omega

/-- Chosen ordered edge endpoints `(a, b)` with `a < b` and `b - a = d`
for `d ∈ diffSetOfGraph G`. -/
@[expose] noncomputable def edgeEndpoints {m : ℕ}
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    { p : powSet m × powSet m //
      G.Adj p.1 p.2 ∧ (p.1 : ℕ) < (p.2 : ℕ) ∧ (d : ℕ) = (p.2 : ℕ) - (p.1 : ℕ) } :=
  ⟨⟨(mem_diffSetOfGraph.mp d.2).choose, (mem_diffSetOfGraph.mp d.2).choose_spec.choose⟩,
    (mem_diffSetOfGraph.mp d.2).choose_spec.choose_spec⟩

/-- Lower endpoint of the unique edge representing `d ∈ diffSetOfGraph G`. -/
@[expose] noncomputable def loVert {m : ℕ}
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) : powSet m :=
  (edgeEndpoints d).1.1

/-- Upper endpoint of the unique edge representing `d ∈ diffSetOfGraph G`. -/
@[expose] noncomputable def hiVert {m : ℕ}
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) : powSet m :=
  (edgeEndpoints d).1.2

lemma adj_loVert_hiVert {m : ℕ}
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    G.Adj (loVert d) (hiVert d) :=
  (edgeEndpoints d).2.1

lemma loVert_lt_hiVert {m : ℕ}
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    ((loVert d : powSet m) : ℕ) < ((hiVert d : powSet m) : ℕ) :=
  (edgeEndpoints d).2.2.1

lemma hiVert_sub_loVert {m : ℕ}
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    (d : ℕ) = ((hiVert d : powSet m) : ℕ) - ((loVert d : powSet m) : ℕ) :=
  (edgeEndpoints d).2.2.2

lemma pos_of_mem_diffSetOfGraph {V : Set ℕ} {G : SimpleGraph V} {d : ℕ}
    (hd : d ∈ diffSetOfGraph G) : 0 < d := by
  obtain ⟨a, b, _, hab, rfl⟩ := mem_diffSetOfGraph.mp hd
  omega

/-- Exponent of `loVert d`. -/
@[expose] noncomputable def loExp {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) : ℕ :=
  expOfPow hm (loVert d)

/-- Exponent of `hiVert d`. -/
@[expose] noncomputable def hiExp {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) : ℕ :=
  expOfPow hm (hiVert d)

lemma loExp_lt_hiExp {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    loExp hm d < hiExp hm d :=
  (expOfPow_lt_iff hm).mpr (loVert_lt_hiVert d)

lemma diff_eq_pow_sub_pow {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    (d : ℕ) = m ^ (hiExp hm d) - m ^ (loExp hm d) := by
  rw [hiVert_sub_loVert d, loExp, hiExp, pow_expOfPow hm, pow_expOfPow hm]

lemma diff_int_eq_pow_sub_pow {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G) :
    ((d : ℕ) : ℤ) = (m : ℤ) ^ (hiExp hm d) - (m : ℤ) ^ (loExp hm d) := by
  have hnat := diff_eq_pow_sub_pow hm d
  have hle : m ^ (loExp hm d) ≤ m ^ (hiExp hm d) :=
    Nat.pow_le_pow_right (by omega) (le_of_lt (loExp_lt_hiExp hm d))
  have hcast : ((d : ℕ) : ℤ) = ((m ^ (hiExp hm d) - m ^ (loExp hm d) : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow] at hcast

lemma endpoints_unique_of_diff {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (d : diffSetOfGraph G)
    {a b : powSet m} (hab : (a : ℕ) < (b : ℕ)) (hd : (d : ℕ) = (b : ℕ) - (a : ℕ)) :
    a = loVert d ∧ b = hiVert d := by
  have heq : m ^ (expOfPow hm b) - m ^ (expOfPow hm a) =
      m ^ (hiExp hm d) - m ^ (loExp hm d) := by
    rw [pow_expOfPow hm, pow_expOfPow hm, ← hd, diff_eq_pow_sub_pow hm d]
  obtain ⟨h1, h2⟩ := nat_pow_sub_pow_inj hm
    ((expOfPow_lt_iff hm).mpr hab) (loExp_lt_hiExp hm d) heq
  exact ⟨expOfPow_injective hm h1, expOfPow_injective hm h2⟩

lemma edge_eq_iff_diff_eq {m : ℕ}
    {G : SimpleGraph (powSet m)} (d₁ d₂ : diffSetOfGraph G) :
    s(loVert d₁, hiVert d₁) = s(loVert d₂, hiVert d₂) ↔ d₁ = d₂ := by
  constructor
  · intro h
    have hdiff : edgeDiff s(loVert d₁, hiVert d₁) =
        edgeDiff s(loVert d₂, hiVert d₂) := congrArg edgeDiff h
    rw [edgeDiff_mk_of_lt (loVert_lt_hiVert d₁), edgeDiff_mk_of_lt (loVert_lt_hiVert d₂),
      ← hiVert_sub_loVert d₁, ← hiVert_sub_loVert d₂] at hdiff
    exact Subtype.ext hdiff
  · rintro rfl; rfl

lemma edgeDiff_mem_diffSetOfGraph {m : ℕ}
    {G : SimpleGraph (powSet m)} {ed : Sym2 (powSet m)} (hed : ed ∈ G.edgeSet) :
    edgeDiff ed ∈ diffSetOfGraph G := by
  revert hed
  induction ed using Sym2.ind with
  | _ a b =>
    intro hed
    rcases lt_or_gt_of_ne hed.ne with hlt | hgt
    · exact ⟨a, b, hed, hlt, edgeDiff_mk_of_lt hlt⟩
    · exact ⟨b, a, hed.symm, hgt, by rw [Sym2.eq_swap]; exact edgeDiff_mk_of_lt hgt⟩

lemma diffToEdgeEquiv_right_inv {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (powSet m)} (e : G.edgeSet) :
    (⟨s(loVert ⟨edgeDiff e.1, edgeDiff_mem_diffSetOfGraph e.2⟩,
       hiVert ⟨edgeDiff e.1, edgeDiff_mem_diffSetOfGraph e.2⟩),
      adj_loVert_hiVert _⟩ : G.edgeSet) = e := by
  rcases e with ⟨ed, hed⟩
  apply Subtype.ext
  dsimp only
  revert hed
  induction ed using Sym2.ind with
  | _ a b =>
    intro hed
    rcases lt_or_gt_of_ne hed.ne with hlt | hgt
    · have hmem : edgeDiff s(a, b) ∈ diffSetOfGraph G :=
        ⟨a, b, hed, hlt, edgeDiff_mk_of_lt hlt⟩
      obtain ⟨ha, hb⟩ := endpoints_unique_of_diff hm ⟨edgeDiff s(a, b), hmem⟩ hlt
        (edgeDiff_mk_of_lt hlt)
      rw [← ha, ← hb]
    · have heq_diff : edgeDiff s(a, b) = (a : ℕ) - (b : ℕ) := by
        rw [Sym2.eq_swap]; exact edgeDiff_mk_of_lt hgt
      have hmem : edgeDiff s(a, b) ∈ diffSetOfGraph G := ⟨b, a, hed.symm, hgt, heq_diff⟩
      obtain ⟨hb, ha⟩ := endpoints_unique_of_diff hm ⟨edgeDiff s(a, b), hmem⟩ hgt heq_diff
      rw [← ha, ← hb, Sym2.eq_swap]

/-- Bijection between `diffSetOfGraph G` and `G.edgeSet` on `powSet m` for `2 ≤ m`. -/
@[expose] noncomputable def diffToEdgeEquiv {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph (powSet m)) : diffSetOfGraph G ≃ G.edgeSet where
  toFun d := ⟨s(loVert d, hiVert d), adj_loVert_hiVert d⟩
  invFun e := ⟨edgeDiff e.1, edgeDiff_mem_diffSetOfGraph e.2⟩
  left_inv d := by
    apply Subtype.ext
    dsimp only
    rw [edgeDiff_mk_of_lt (loVert_lt_hiVert d), ← hiVert_sub_loVert d]
  right_inv e := diffToEdgeEquiv_right_inv hm e

lemma diffToEdgeEquiv_apply {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph (powSet m)) (d : diffSetOfGraph G) :
    diffToEdgeEquiv hm G d = ⟨s(loVert d, hiVert d), adj_loVert_hiVert d⟩ := rfl

/-! ### Graph, path, and cycle helpers -/

lemma thetaPathEdge_eq {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (i : Fin k) :
    thetaPathEdge k l hk j i =
      s(thetaPathVertex k l hk j i.castSucc, thetaPathVertex k l hk j i.succ) := rfl

lemma thetaPathEdges_eq {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) :
    thetaPathEdges k l hk j = Finset.univ.image (thetaPathEdge k l hk j) := rfl

/-- Lift a walk whose edges lie in `f.toSubgraph` back along an `OrderedEmbedding`. -/
lemma liftWalkToOrderedEmbedding {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {H : SimpleGraph V} (f : OrderedEmbedding F H)
    {a b : V} (p : H.Walk a b) (hall : ∀ ed ∈ p.edges, ed ∈ f.toSubgraph.edgeSet)
    (ha : a ∈ Set.range f) :
    ∃ (u v : W) (p' : F.Walk u v) (hu : f u = a) (hv : f v = b),
      (p'.map f.toRelEmbedding.toRelHom).copy hu hv = p := by
  induction p with
  | nil =>
    obtain ⟨u, rfl⟩ := ha
    exact ⟨u, u, .nil, rfl, rfl, rfl⟩
  | @cons a c d hadj q ih =>
    have he0 : s(a, c) ∈ f.toSubgraph.edgeSet := hall s(a, c) (by simp)
    rcases Subgraph.mem_edgeSet.mp he0 with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
    have huv : F.Adj u v := f.map_adj_iff.mp (hu ▸ hv ▸ hadj)
    obtain ⟨v', w, q', hv', hw, hq'⟩ :=
      ih (fun ed hed ↦ hall ed (List.mem_cons_of_mem _ hed)) ⟨v, hv⟩
    have hv_eq : v' = v := f.injective (hv'.trans hv.symm)
    subst hv_eq
    refine ⟨u, w, .cons huv q', hu, hw, ?_⟩
    subst hu hv' hw
    simpa using hq'

/-- Every nonempty finite subgraph of minimum degree at least `2` contains a cycle. -/
lemma exists_cycle_of_minDegree_two {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hfin : M.verts.Finite) (hne : M.verts.Nonempty)
    (hdeg : ∀ v ∈ M.verts, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ M.Adj v w₁ ∧ M.Adj v w₂) :
    ∃ (u₀ : V) (C : G.Walk u₀ u₀), C.IsCycle ∧ ∀ e ∈ C.edges, e ∈ M.edgeSet := by
  classical
  have : Fintype M.verts := hfin.fintype
  let lengths : Finset ℕ := (Finset.range (Fintype.card M.verts + 1)).filter fun n ↦
    ∃ (a b : M.verts) (p : M.coe.Walk a b), p.IsPath ∧ p.length = n
  have hlen_ne : lengths.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hne
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      ⟨u₀, hu₀⟩, ⟨u₀, hu₀⟩, .nil, Walk.IsPath.nil, rfl⟩⟩
  let nmax := lengths.max' hlen_ne
  obtain ⟨a, b, p, hp, hplen⟩ :=
    (Finset.mem_filter.mp (lengths.max'_mem hlen_ne)).2
  have hmax : ∀ {a' b' : M.verts} (q : M.coe.Walk a' b'), q.IsPath → q.length ≤ nmax := by
    intro a' b' q hq
    have hlt_card : q.length < Fintype.card M.verts + 1 := by
      have hnd := hq.support_nodup.length_le_card
      rw [Walk.length_support] at hnd
      omega
    exact lengths.le_max' q.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_card, a', b', q, hq, rfl⟩)
  obtain ⟨w₁, w₂, hwne, hadj₁, hadj₂⟩ := hdeg b.1 b.2
  let w₁' : M.verts := ⟨w₁, M.edge_vert hadj₁.symm⟩
  let w₂' : M.verts := ⟨w₂, M.edge_vert hadj₂.symm⟩
  have hadj₁' : M.coe.Adj b w₁' := hadj₁
  have hadj₂' : M.coe.Adj b w₂' := hadj₂
  have hwne' : w₁' ≠ w₂' := fun h ↦ hwne (congrArg Subtype.val h)
  have hex_w_aux : ∀ {x y : M.verts} (r : M.coe.Walk x y) {u₁ u₂ : M.verts},
      u₁ ≠ u₂ → M.coe.Adj y u₁ → M.coe.Adj y u₂ →
      ∃ w : M.verts, M.coe.Adj y w ∧
        (∀ (q : M.coe.Walk x w) (hstep : M.coe.Adj w y), r ≠ q.concat hstep) := by
    intro x y r
    induction r with
    | nil =>
      intro u₁ _ _ hadj₁ _
      exact ⟨u₁, hadj₁, fun q hstep heq ↦ by
        have := congrArg Walk.length heq; simp at this⟩
    | @cons x z y hadj_xz r' ih =>
      intro u₁ u₂ hne h₁ h₂
      cases r' with
      | nil =>
        by_cases hu : u₁ = x
        · refine ⟨u₂, h₂, fun q hstep heq ↦ hne (hu.trans ?_)⟩
          cases q with
          | nil => rfl
          | cons _ q₁ => have := congrArg Walk.length heq; simp at this
        · refine ⟨u₁, h₁, fun q hstep heq ↦ hu ?_⟩
          cases q with
          | nil => rfl
          | cons _ q₁ => have := congrArg Walk.length heq; simp at this
      | @cons _ w' _ hadj_zw' r'' =>
        obtain ⟨w, hadj_w, hnot_w⟩ := ih hne h₁ h₂
        refine ⟨w, hadj_w, fun q hstep heq ↦ ?_⟩
        cases q with
        | nil => have := congrArg Walk.length heq; simp at this
        | @cons _ x' _ hadj_xx' q' =>
          rw [Walk.concat_cons] at heq
          injection heq with _ hz_eq _ hp_eq
          subst hz_eq
          exact hnot_w q' hstep (eq_of_heq hp_eq)
  obtain ⟨w, hadj_bw, hnot_pen⟩ := hex_w_aux p hwne' hadj₁' hadj₂'
  have hw_mem : w ∈ p.support := by
    by_contra hw_not
    have hext : (p.concat hadj_bw).IsPath := hp.concat hw_not hadj_bw
    have hle := hmax (p.concat hadj_bw) hext
    rw [Walk.length_concat, hplen] at hle
    omega
  let q := p.dropUntil w hw_mem
  have hq_path : q.IsPath := hp.dropUntil hw_mem
  have hqw_ne : w ≠ b := hadj_bw.ne.symm
  have hq_len : 2 ≤ q.length := by
    have hq_pos : 0 < q.length := Nat.pos_of_ne_zero fun h0 ↦
      hqw_ne (Walk.eq_of_length_eq_zero h0)
    by_contra hlt2
    have hq1 : q.length = 1 := by omega
    have hex1 : ∃ hadj_wb : M.coe.Adj w b, q = hadj_wb.toWalk := by
      generalize hq_def : q = q₁ at hq1
      cases q₁ with
      | nil => simp at hq1
      | @cons _ z _ hadj_wz r =>
        cases r with
        | nil => exact ⟨hadj_wz, rfl⟩
        | cons _ _ => simp at hq1
    rcases hex1 with ⟨hadj_wb, hq_eq⟩
    have hconcat : (p.takeUntil w hw_mem).concat hadj_wb = p := by
      rw [Walk.concat_eq_append]
      change (p.takeUntil w hw_mem).append hadj_wb.toWalk = p
      rw [← hq_eq]
      exact p.take_spec hw_mem
    exact hnot_pen (p.takeUntil w hw_mem) hadj_wb hconcat.symm
  let cycM : M.coe.Walk w w := q.append hadj_bw.toWalk
  have hstep_path : hadj_bw.toWalk.IsPath := by
    rw [Walk.isPath_def]; simp [hadj_bw.ne]
  have hdisj : q.support.tail.Disjoint hadj_bw.toWalk.support.tail := by
    intro x hx1 hx2
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_singleton] at hx2
    subst hx2
    have hnd := hq_path.support_nodup
    rw [← List.cons_head_tail q.support_ne_nil, q.head_support, List.nodup_cons] at hnd
    exact hnd.1 hx1
  have hcycM : cycM.IsCycle :=
    hq_path.isCycle_append hstep_path hdisj (Or.inl (by omega))
  refine ⟨w.1, cycM.map M.hom, hcycM.map Subtype.val_injective, fun e he ↦ ?_⟩
  have he' : e ∈ List.map (Sym2.map M.hom) cycM.edges :=
    (Walk.edges_map M.hom cycM) ▸ he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
  induction e₀ using Sym2.ind with
  | _ x y =>
    have hxy : M.coe.Adj x y := cycM.adj_of_mem_edges he₀
    exact Subgraph.mem_edgeSet.mpr hxy

/-- Under `HasUniqueShortCycleThetaCopy G k l (2 * k)`, every cycle of length `2 * k`
is chordless. -/
lemma isChordless_of_cycle_length_eq_two_mul {V : Type*} [Preorder V]
    {G : SimpleGraph V} {k l : ℕ}
    (hcyc : HasUniqueShortCycleThetaCopy G k l (2 * k))
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (hlen : C.length = 2 * k) :
    C.IsChordless := by
  classical
  by_contra hchord
  rw [Walk.isChordless_iff_forall_mem_edges] at hchord
  push Not at hchord
  obtain ⟨u₁, v₁, hu₁, hv₁, hadj₁, hnot_mem⟩ := hchord
  have hne : u₁ ≠ v₁ := hadj₁.ne
  let c := C.rotate u₁ hu₁
  have hc : c.IsCycle := hC.rotate hu₁
  have hv₁c : v₁ ∈ c.support := (C.mem_support_rotate_iff u₁ hu₁).mpr hv₁
  let p₁ := c.takeUntil v₁ hv₁c
  have hp₁ : p₁.IsPath := hc.isPath_takeUntil hv₁c
  have hp₁_ne0 : p₁.length ≠ 0 := fun h0 ↦ by
    generalize hp1_def : p₁ = q at h0
    cases q with
    | nil => exact hne rfl
    | cons _ _ => simp at h0
  have hp₁_ne1 : p₁.length ≠ 1 := fun h1 ↦ by
    have hadj_e : s(u₁, v₁) ∈ p₁.edges := by
      generalize hp1_def : p₁ = q at h1 ⊢
      cases q with
      | nil => simp at h1
      | cons _ q' =>
        cases q' with
        | nil => simp
        | cons _ _ => simp at h1
    exact hnot_mem ((C.rotate_edges u₁ hu₁).mem_iff.mp
      (Walk.edges_takeUntil_subset_edges c hv₁c hadj_e))
  have hp₁_lt : p₁.length + 1 < c.length := by
    have hlt1 : p₁.length < c.length := Walk.length_takeUntil_lt_length hv₁c hne.symm
    refine lt_of_le_of_ne (by omega) fun heq ↦ hnot_mem ((C.rotate_edges u₁ hu₁).mem_iff.mp ?_)
    rw [Walk.mk_mem_edges_iff_exists]
    refine ⟨p₁.length, hlt1, ?_⟩
    have h1 : c.getVert p₁.length = v₁ := Walk.getVert_length_takeUntil hv₁c
    have h2 : c.getVert (p₁.length + 1) = u₁ := by rw [heq, Walk.getVert_length]
    rw [h1, h2, Sym2.eq_swap]
  have hstep_path : hadj₁.symm.toWalk.IsPath := by
    rw [Walk.isPath_def]; simp [hne.symm]
  have hdisj : p₁.support.tail.Disjoint hadj₁.symm.toWalk.support.tail := by
    intro x hx1 hx2
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_singleton] at hx2
    subst hx2
    have hnd := hp₁.support_nodup
    rw [← List.cons_head_tail p₁.support_ne_nil, p₁.head_support, List.nodup_cons] at hnd
    exact hnd.1 hx1
  let cyc : G.Walk u₁ u₁ := p₁.append hadj₁.symm.toWalk
  have hcyc_w : cyc.IsCycle :=
    hp₁.isCycle_append hstep_path hdisj (Or.inl (by omega))
  have h2k := hcyc.girth_ge le_rfl cyc hcyc_w
  have hclen : c.length = C.length := C.length_rotate u₁ hu₁
  simp only [cyc, Walk.length_append, Adj.length_toWalk] at h2k
  omega

lemma list_pairwise_le_of_monotone {s : ℕ} {x : Fin s → ℕ} (hx : Monotone x) :
    (List.ofFn x).Pairwise (· ≤ ·) :=
  List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
    simp only [List.getElem_ofFn]; exact hx (Fin.mk_le_mk.mpr (le_of_lt hij))

end Papers.arxiv_2409_04809

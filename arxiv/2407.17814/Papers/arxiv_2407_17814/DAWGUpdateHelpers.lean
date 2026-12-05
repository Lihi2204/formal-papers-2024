module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.DAWG
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Online Multi-String DAWG Update Helpers: Loops 1 & 3 and Equivalence-Class Updates

This module supplies the suffix-link iteration, fuel-termination (`slinkRank`), Loop-1
(`addNewEdgesAux_spec`), Loop-3 (`redirectEdgesAux_spec`), and unified single-character `EndPos`
equivalence-class characterization lemmas (`new_class_spec`, `split_class_spec`,
`unsplit_class_spec`) used by `DAWGUpdate.lean` to prove Blumer et al.'s (1987) online DAWG update
(Theorem 2 of `arXiv:2407.17814`, `main.tex:548–554`).

## Main definitions

* `iterSlink`: `k`-fold suffix-link iteration on `ConcreteDAWG`.
* `slinkRank`: number of vertices with `len ≤ len u`, witnessing loop termination.

## Main results

* `addNewEdgesAux_spec`, `redirectEdgesAux_spec`: exact loop invariants, costs, and size updates.
* `new_class_spec`, `split_class_spec`, `unsplit_class_spec`: unified `EndPos`, `Long`, `short`,
  and `slink` update equations under `S_prev ++ [p] → S_prev ++ [p ++ [a]]`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.DataStructure

/-! ## Section 1: Suffix-Link Iteration, Fuel Termination & Potential Lemmas -/

section SlinkChainHelpers

variable {α : Type} [LinearOrder α]

/-- `k`-fold suffix-link walk in `ConcreteDAWG`. -/
def iterSlink (d : ConcreteDAWG α) (k : ℕ) (o : Option ℕ) : Option ℕ :=
  Nat.iterate (fun x => x.bind d.slink) k o

omit [LinearOrder α] in
/-- `0`-step suffix-link walk is the identity. -/
theorem iterSlink_zero (d : ConcreteDAWG α) (o : Option ℕ) : iterSlink d 0 o = o := by rfl

omit [LinearOrder α] in
/-- `(k + 1)`-step suffix-link walk unfolds one step at the start. -/
theorem iterSlink_succ (d : ConcreteDAWG α) (k : ℕ) (o : Option ℕ) :
    iterSlink d (k + 1) o = iterSlink d k (o.bind d.slink) :=
  Function.iterate_succ_apply _ k o

omit [LinearOrder α] in
/-- Composition law for `iterSlink`. -/
theorem iterSlink_add (d : ConcreteDAWG α) (k₁ k₂ : ℕ) (o : Option ℕ) :
    iterSlink d (k₁ + k₂) o = iterSlink d k₂ (iterSlink d k₁ o) := by
  unfold iterSlink
  rw [Nat.add_comm, Function.iterate_add_apply]

omit [LinearOrder α] in
/-- Iterating suffix links from `none` stays `none`. -/
theorem iterSlink_none (d : ConcreteDAWG α) (k : ℕ) : iterSlink d k none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterSlink_succ, Option.bind_none]; exact ih

/-- Each `slink` hop strictly decreases `d.len`, so `d.len w + k ≤ d.len u`. -/
theorem iterSlink_len_add_le {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) :
    ∀ k u w, u < d.numNodes → iterSlink d k (some u) = some w →
      w < d.numNodes ∧ d.len w + k ≤ d.len u := by
  intro k
  induction k with
  | zero =>
    intro u w hu heq
    simp only [iterSlink_zero, Option.some.injEq] at heq
    subst heq; exact ⟨hu, le_rfl⟩
  | succ k ih =>
    intro u w hu heq
    rw [iterSlink_succ, Option.bind_some] at heq
    cases hsl : d.slink u with
    | none => rw [hsl, iterSlink_none] at heq; simp at heq
    | some p =>
      rw [hsl] at heq
      obtain ⟨hp, hlt⟩ := hV.slink_len_lt hS hu hsl
      obtain ⟨hw, hle⟩ := ih p w hp heq
      exact ⟨hw, by omega⟩

/-- Intermediate vertex along a valid `k`-step `slink` walk at step `c ≤ k`. -/
theorem iterSlink_some_of_le {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {k c u w : ℕ}
    (hu : u < d.numNodes) (hck : c ≤ k) (hk : iterSlink d k (some u) = some w) :
    ∃ wc < d.numNodes, iterSlink d c (some u) = some wc ∧ d.len w + (k - c) ≤ d.len wc := by
  have hsplit : k = c + (k - c) := by omega
  rw [hsplit, iterSlink_add] at hk
  cases hc : iterSlink d c (some u) with
  | none => rw [hc, iterSlink_none] at hk; simp at hk
  | some wc =>
    rw [hc] at hk
    have hwc := (iterSlink_len_add_le hS hV c u wc hu hc).1
    obtain ⟨_, hle⟩ := iterSlink_len_add_le hS hV (k - c) wc w hwc hk
    exact ⟨wc, hwc, rfl, hle⟩

/-- Every vertex reached along `iterSlink` contains `φ u` as a subset. -/
theorem iterSlink_subset {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {k u w : ℕ}
    (hu : u < d.numNodes) (hk : iterSlink d k (some u) = some w) :
    w < d.numNodes ∧ φ u ⊆ φ w := by
  obtain ⟨hw, hle⟩ := iterSlink_len_add_le hS hV k u w hu hk
  exact ⟨hw, (hV.slink_reach_iff_subset hS hu hw).mpr ⟨k, by omega, hk⟩⟩

/-- Number of allocated vertices with `d.len v ≤ d.len u`, bounding remaining `slink` hops. -/
def slinkRank (d : ConcreteDAWG α) (u : ℕ) : ℕ :=
  ((Finset.range d.numNodes).filter fun v => d.len v ≤ d.len u).card

omit [LinearOrder α] in
/-- `slinkRank` is always bounded by `d.numNodes`. -/
theorem slinkRank_le_numNodes (d : ConcreteDAWG α) (u : ℕ) :
    slinkRank d u ≤ d.numNodes := by
  calc
    slinkRank d u ≤ (Finset.range d.numNodes).card := Finset.card_filter_le _ _
    _ = d.numNodes := Finset.card_range _

omit [LinearOrder α] in
/-- Strictly smaller `d.len` gives strictly smaller `slinkRank`. -/
theorem slinkRank_lt_of_len_lt (d : ConcreteDAWG α) {u p : ℕ}
    (hu : u < d.numNodes) (hlt : d.len p < d.len u) :
    slinkRank d p < slinkRank d u := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, le_rfl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvr, hvl⟩
    exact Finset.mem_filter.mpr ⟨hvr, by omega⟩

/-- Concrete `slinkLen` matches `|Long(dawgSlink S (φ v))|` for all allocated vertices. -/
theorem slinkLen_eq_dawgSlink {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {v : ℕ} (hv : v < d.numNodes) :
    d.slinkLen v = (dawgLongOf S (dawgSlink S (φ v))).length := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [ConcreteDAWG.slinkLen_none hV.slink_root, hV.root_eq, dawgSlink_root,
      dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS, List.length_nil]
  · obtain ⟨p, hp, hsl, hφp⟩ := hV.slink_spec v hv hv0
    rw [ConcreteDAWG.slinkLen_some hsl, hV.len_eq p hp, hφp]

/-- Concrete `slink2Len` matches `|Long(dawgSlink² S (φ v))|` for all allocated vertices. -/
theorem slink2Len_eq_dawgSlink2 {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {v : ℕ} (hv : v < d.numNodes) :
    d.slink2Len v = (dawgLongOf S (dawgSlink S (dawgSlink S (φ v)))).length := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [ConcreteDAWG.slink2Len_none hV.slink_root, hV.root_eq, dawgSlink_root, dawgSlink_root,
      dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS, List.length_nil]
  · obtain ⟨p, hp, hsl, hφp⟩ := hV.slink_spec v hv hv0
    rw [ConcreteDAWG.slink2Len_some hsl, slinkLen_eq_dawgSlink hS hV hp, hφp]

/-- `slinkLen v ≤ len v` for every allocated vertex. -/
theorem slinkLen_le_len {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {v : ℕ} (hv : v < d.numNodes) :
    d.slinkLen v ≤ d.len v := by
  cases hsl : d.slink v with
  | none => rw [ConcreteDAWG.slinkLen_none hsl]; exact Nat.zero_le _
  | some p => rw [ConcreteDAWG.slinkLen_some hsl]; exact Nat.le_of_lt (hV.slink_len_lt hS hv hsl).2

/-- `slink2Len v ≤ slinkLen v` for every allocated vertex. -/
theorem slink2Len_le_slinkLen {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {v : ℕ} (hv : v < d.numNodes) :
    d.slink2Len v ≤ d.slinkLen v := by
  cases hsl : d.slink v with
  | none => rw [ConcreteDAWG.slink2Len_none hsl, ConcreteDAWG.slinkLen_none hsl]
  | some p =>
    rw [ConcreteDAWG.slink2Len_some hsl, ConcreteDAWG.slinkLen_some hsl]
    have hp := (hV.slink_len_lt hS hv hsl).1
    exact slinkLen_le_len hS hV hp

/-- 1-step suffix-link length bound along every concrete DAWG edge. -/
theorem slinkLen_edge_le {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {u q : ℕ} {a : α}
    (hu : u < d.numNodes) (hlk : BTree.lookup a (d.trans u) = some q) :
    d.slinkLen q ≤ d.slinkLen u + 1 := by
  obtain ⟨hq, he⟩ := (hV.trans_spec u hu a q).mp hlk
  rw [slinkLen_eq_dawgSlink hS hV hq, slinkLen_eq_dawgSlink hS hV hu]
  exact dawgSlink_edge_length_le hS he

/-- 2-step suffix-link length bound along every concrete DAWG edge. -/
theorem slink2Len_edge_le {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {u q : ℕ} {a : α}
    (hu : u < d.numNodes) (hlk : BTree.lookup a (d.trans u) = some q) :
    d.slink2Len q ≤ d.slink2Len u + 1 := by
  obtain ⟨hq, he⟩ := (hV.trans_spec u hu a q).mp hlk
  rw [slink2Len_eq_dawgSlink2 hS hV hq, slink2Len_eq_dawgSlink2 hS hV hu]
  exact dawgSlink2_edge_length_le hS he

/-- Inclusion `φ u ⊆ φ v` implies `d.len v ≤ d.len u`. -/
theorem slink_mono_of_subset {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {u v : ℕ} (hu : u < d.numNodes)
    (hv : v < d.numNodes) (hsub : φ u ⊆ φ v) :
    d.len v ≤ d.len u := by
  obtain ⟨k, _, hk⟩ := (hV.slink_reach_iff_subset hS hu hv).mp hsub
  have := (iterSlink_len_add_le hS hV k u v hu hk).2
  omega

/-- Monotonicity of outgoing `a`-edges along `EndPos` inclusion: if `φ u ⊆ φ v` and `u` has an
`a`-edge to `q`, then `v` also has an `a`-edge to some `r` with `φ q ⊆ φ r`. -/
theorem trans_of_subset {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {u v q : ℕ} {a : α}
    (hu : u < d.numNodes) (hv : v < d.numNodes) (hsub : φ u ⊆ φ v)
    (hlk : BTree.lookup a (d.trans u) = some q) :
    ∃ r < d.numNodes, BTree.lookup a (d.trans v) = some r ∧ φ q ⊆ φ r := by
  obtain ⟨hq, he⟩ := (hV.trans_spec u hu a q).mp hlk
  obtain ⟨x, hx, hxa, hφu, hφq⟩ := mem_dawgEdges_iff.mp he
  obtain ⟨y, hy, hφv⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
  have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hx)
  have hLy := mem_dawgClass_iff.mp (dawgLong_mem_class hy)
  have hlen_le : (dawgLong S y).length ≤ (dawgLong S x).length := by
    have h1 := slink_mono_of_subset hS hV hu hv hsub
    rwa [hV.len_eq u hu, hV.len_eq v hv, ← hφu, ← hφv, dawgLongOf_endPos hx,
      dawgLongOf_endPos hy] at h1
  have hsuf : dawgLong S y <:+ dawgLong S x :=
    suffix_of_endPos_subset_of_le hS hLx.1 (by rw [hLx.2, hLy.2, hφu, hφv]; exact hsub) hlen_le
  have hLx_a_ep : endPos S (dawgLong S x ++ [a]) = φ q :=
    (endPos_append_singleton_eq hLx.2 a).trans hφq
  have hLx_a_sub : IsSubstr S (dawgLong S x ++ [a]) :=
    (endPos_nonempty_iff hS).mp (hLx_a_ep.symm ▸ hφq ▸ (endPos_nonempty_iff hS).mpr hxa)
  have hLy_a_suf : dawgLong S y ++ [a] <:+ dawgLong S x ++ [a] := by
    rcases hsuf with ⟨pref, hp⟩; exact ⟨pref, by rw [← hp, List.append_assoc]⟩
  have hLy_a_sub : IsSubstr S (dawgLong S y ++ [a]) := by
    rcases isSubstr_iff.mp hLx_a_sub with h0 | ⟨s, hs, hinf⟩
    · simp at h0
    · exact isSubstr_of_infix hs (hLy_a_suf.isInfix.trans hinf)
  obtain ⟨r, hr, hφr⟩ := hV.φ_surj (endPos S (dawgLong S y ++ [a]))
    (mem_dawgNodes_iff.mpr ⟨_, hLy_a_sub, rfl⟩)
  refine ⟨r, hr, (hV.trans_spec v hv a r).mpr ⟨hr, mem_dawgEdges_iff.mpr
    ⟨dawgLong S y, hLy.1, hLy_a_sub, hLy.2.trans hφv, hφr.symm⟩⟩, ?_⟩
  rw [← hLx_a_ep, hφr]
  exact endPos_subset_of_suffix hLy_a_suf

end SlinkChainHelpers

/-! ## Section 2: Exact Specifications of Loop 1 (`addNewEdgesAux`) & Loop 3 (`redirectEdgesAux`) -/

section LoopSpecs

variable {α : Type} [LinearOrder α] [Fintype α]

/-- Loop 1 (`addNewEdgesAux`) exact invariant: starting from `u < d_orig.numNodes`, walks `slink`
adding `(a, cur)` to every ancestor lacking an `a`-edge until reaching either `none` or the first
ancestor `pNode` that already has an `a`-edge. -/
theorem addNewEdgesAux_spec {S : List (List α)} (hS : S ≠ [])
    {d_orig : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d_orig.ValidWith S φ)
    (a : α) (cur : ℕ) (hcur : d_orig.numNodes ≤ cur) :
    ∀ (fuel : ℕ) (d_cur : ConcreteDAWG α) (curOpt : Option ℕ) (added cost : ℕ),
      d_cur.numNodes = cur + 1 →
      (∀ x < d_orig.numNodes, d_cur.len x = d_orig.len x) →
      (∀ x < d_orig.numNodes, d_cur.slink x = d_orig.slink x) →
      (∀ x, x < d_cur.numNodes → BTree.IsWF 2 (d_cur.trans x)) →
      (∀ u, curOpt = some u → u < d_orig.numNodes ∧ slinkRank d_orig u ≤ fuel ∧
        ∀ x < d_orig.numNodes, d_orig.len x ≤ d_orig.len u → d_cur.trans x = d_orig.trans x) →
      let (d1, stopOpt, added', cost') :=
        ConcreteDAWG.addNewEdgesAux a cur fuel d_cur curOpt added cost
      let k := added' - added
      let L := Nat.log 2 (Fintype.card α) + 1
      added ≤ added' ∧
      d1.numNodes = d_cur.numNodes ∧
      d1.len = d_cur.len ∧
      d1.slink = d_cur.slink ∧
      d1.numEdges = d_cur.numEdges + k ∧
      cost' ≤ cost + k * (8 * L + 2) + (4 * L + 1) ∧
      stopOpt = iterSlink d_orig k curOpt ∧
      (∀ v, BTree.IsWF 2 (d_cur.trans v) → BTree.IsWF 2 (d1.trans v)) ∧
      (∀ x, (∃ j < k, iterSlink d_orig j curOpt = some x) →
        x < d_orig.numNodes ∧ BTree.lookup a (d_orig.trans x) = none ∧
        d1.trans x = BTree.insert 2 a cur (d_orig.trans x)) ∧
      (∀ x, ¬ (∃ j < k, iterSlink d_orig j curOpt = some x) → d1.trans x = d_cur.trans x) ∧
      (∀ pNode, stopOpt = some pNode →
        pNode < d_orig.numNodes ∧ (BTree.lookup a (d_orig.trans pNode)).isSome) ∧
      (∑ v ∈ Finset.range d1.numNodes, (d1.trans v).size =
        (∑ v ∈ Finset.range d_cur.numNodes, (d_cur.trans v).size) + k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d_cur curOpt added cost _ _ _ _ hsome
    cases curOpt with
    | none =>
      simp only [ConcreteDAWG.addNewEdgesAux_zero, Nat.sub_self, Nat.add_zero, Nat.zero_mul,
        iterSlink_zero, Nat.not_lt_zero, false_and, exists_false, not_false_eq_true, implies_true,
        reduceCtorEq, false_implies, true_and, and_true, imp_self, le_refl]
      omega
    | some u =>
      obtain ⟨hu, hrank, _⟩ := hsome u rfl
      have hpos : 0 < slinkRank d_orig u := Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, le_rfl⟩⟩
      omega
  | succ fuel ih =>
    intro d_cur curOpt added cost hnum hlen hsl hwf hsome
    cases curOpt with
    | none =>
      simp only [ConcreteDAWG.addNewEdgesAux_succ_none, Nat.sub_self, Nat.add_zero, Nat.zero_mul,
        iterSlink_zero, Nat.not_lt_zero, false_and, exists_false, not_false_eq_true, implies_true,
        reduceCtorEq, false_implies, true_and, and_true, imp_self, le_refl]
      omega
    | some u =>
      obtain ⟨hu, hrank, hagree⟩ := hsome u rfl
      have htu : d_cur.trans u = d_orig.trans u := hagree u hu le_rfl
      have hqCost : (BTree.lookupQ a (d_cur.trans u)).countQueries BTree.orderOracle ≤
          4 * (Nat.log 2 (Fintype.card α) + 1) :=
        btree_lookupQ_cost_le (hwf u (by omega)) a
      simp only [ConcreteDAWG.addNewEdgesAux_succ_some]
      cases hlk : BTree.lookup a (d_cur.trans u) with
      | some t =>
        have hlk0 : BTree.lookup a (d_orig.trans u) = some t := htu ▸ hlk
        simp only [Nat.sub_self, Nat.add_zero, Nat.zero_mul, iterSlink_zero, Nat.not_lt_zero,
          false_and, exists_false, false_implies, not_false_eq_true, implies_true,
          Option.some.injEq, forall_eq', true_and, and_true, imp_self, le_refl]
        exact ⟨by omega, hu, by simp [hlk0]⟩
      | none =>
        have hlk0 : BTree.lookup a (d_orig.trans u) = none := htu ▸ hlk
        have hiCost : (BTree.insertQ 2 a cur (d_cur.trans u)).countQueries BTree.orderOracle ≤
            4 * (Nat.log 2 (Fintype.card α) + 1) :=
          btree_insertQ_cost_le (hwf u (by omega)) a cur
        set d' : ConcreteDAWG α := {
          d_cur with
          trans := fun x => if x = u then BTree.insert 2 a cur (d_cur.trans u) else d_cur.trans x
          numEdges := d_cur.numEdges + 1
        }
        have hwf' : ∀ x, x < d'.numNodes → BTree.IsWF 2 (d'.trans x) := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu; simp only [d', ↓reduceIte]; exact (hwf x hx).insert a cur
          · simp only [d', hxu, ↓reduceIte]; exact hwf x hx
        have hsum_step : ∑ v ∈ Finset.range d'.numNodes, (d'.trans v).size =
            (∑ v ∈ Finset.range d_cur.numNodes, (d_cur.trans v).size) + 1 := by
          have hu_mem : u ∈ Finset.range d_cur.numNodes := Finset.mem_range.mpr (by omega)
          have h1 := Finset.add_sum_erase (Finset.range d_cur.numNodes)
            (fun v => (d'.trans v).size) hu_mem
          have h2 := Finset.add_sum_erase (Finset.range d_cur.numNodes)
            (fun v => (d_cur.trans v).size) hu_mem
          have hrest : ∑ v ∈ (Finset.range d_cur.numNodes).erase u, (d'.trans v).size =
              ∑ v ∈ (Finset.range d_cur.numNodes).erase u, (d_cur.trans v).size := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v ≠ u := (Finset.mem_erase.mp hv).1
            simp [d', hne]
          have hsz : (d'.trans u).size = (d_cur.trans u).size + 1 := by
            simp only [d', ↓reduceIte, BTree.size_insert (hwf u (by omega)) a cur, hlk,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          change ∑ v ∈ Finset.range d_cur.numNodes, (d'.trans v).size = _
          rw [← h1, ← h2, hrest, hsz]; omega
        have hsl_u : d_cur.slink u = d_orig.slink u := hsl u hu
        have hsome' : ∀ p, d_cur.slink u = some p → p < d_orig.numNodes ∧
            slinkRank d_orig p ≤ fuel ∧
            ∀ x < d_orig.numNodes, d_orig.len x ≤ d_orig.len p →
              d'.trans x = d_orig.trans x := by
          intro p hp_eq
          rw [hsl_u] at hp_eq
          obtain ⟨hp, hlt⟩ := hV.slink_len_lt hS hu hp_eq
          refine ⟨hp, ?_, fun x hx hxl => ?_⟩
          · have hr := slinkRank_lt_of_len_lt d_orig hu hlt; omega
          · have hne : x ≠ u := fun h => by subst h; omega
            simp only [d', hne, ↓reduceIte]
            exact hagree x hx (by omega)
        have hrec := ih d' (d_cur.slink u) (added + 1)
          (cost + (BTree.lookupQ a (d_cur.trans u)).countQueries BTree.orderOracle +
            (BTree.insertQ 2 a cur (d_cur.trans u)).countQueries BTree.orderOracle + 2)
          hnum hlen hsl hwf' hsome'
        rcases hcall : ConcreteDAWG.addNewEdgesAux a cur fuel d' (d_cur.slink u) (added + 1)
          (cost + (BTree.lookupQ a (d_cur.trans u)).countQueries BTree.orderOracle +
            (BTree.insertQ 2 a cur (d_cur.trans u)).countQueries BTree.orderOracle + 2) with
          ⟨d1, stopOpt, added', cost'⟩
        rw [hcall] at hrec
        dsimp only at hrec ⊢
        obtain ⟨hadd_le, hnum1, hlen1, hsl1, hed1, hcost1, hstop1, hwf1, hvis1, hnvis1, hst1,
          hsum1⟩ := hrec
        have hk_eq : added' - added = (added' - (added + 1)) + 1 := by omega
        have hu_nvis : ¬ (∃ j < added' - (added + 1),
            iterSlink d_orig j (d_cur.slink u) = some u) := by
          rintro ⟨j, _, hj⟩
          rw [hsl_u] at hj
          cases hsl0 : d_orig.slink u with
          | none => rw [hsl0, iterSlink_none] at hj; simp at hj
          | some p =>
            rw [hsl0] at hj
            obtain ⟨hp, hlt⟩ := hV.slink_len_lt hS hu hsl0
            have hle := (iterSlink_len_add_le hS hV j p u hp hj).2
            omega
        have hvis_iff : ∀ x, (∃ j < added' - added, iterSlink d_orig j (some u) = some x) ↔
            x = u ∨ (∃ j < added' - (added + 1), iterSlink d_orig j (d_cur.slink u) = some x) := by
          intro x
          constructor
          · rintro ⟨j, hj, hjeq⟩
            cases j with
            | zero =>
              simp only [iterSlink_zero, Option.some.injEq] at hjeq
              exact Or.inl hjeq.symm
            | succ j' =>
              right
              rw [iterSlink_succ, Option.bind_some, ← hsl_u] at hjeq
              exact ⟨j', by omega, hjeq⟩
          · rintro (rfl | ⟨j, hj, hjeq⟩)
            · exact ⟨0, by omega, rfl⟩
            · refine ⟨j + 1, by omega, ?_⟩
              rw [iterSlink_succ, Option.bind_some, ← hsl_u]; exact hjeq
        refine ⟨by omega, hnum1, hlen1, hsl1, ?_, ?_, ?_, ?_, ?_, ?_, hst1, ?_⟩
        · simp only [d'] at hed1; omega
        · rw [hk_eq]
          nlinarith
        · rw [hstop1, hk_eq, Nat.add_comm, iterSlink_succ, Option.bind_some, hsl_u]
        · intro v hv_wf
          apply hwf1 v
          by_cases hvu : v = u
          · subst hvu; simp only [d', ↓reduceIte]; exact hv_wf.insert a cur
          · simp only [d', hvu, ↓reduceIte]; exact hv_wf
        · intro x hx
          rcases (hvis_iff x).mp hx with rfl | hx'
          · refine ⟨hu, hlk0, ?_⟩
            rw [hnvis1 x hu_nvis]; simp [d', htu]
          · exact hvis1 x hx'
        · intro x hnx
          have hne : x ≠ u := fun h => hnx ((hvis_iff x).mpr (Or.inl h))
          have hnx' : ¬ (∃ j < added' - (added + 1),
              iterSlink d_orig j (d_cur.slink u) = some x) :=
            fun h => hnx ((hvis_iff x).mpr (Or.inr h))
          rw [hnvis1 x hnx']; simp [d', hne]
        · rw [hsum1, hsum_step]; omega

/-- Loop 3 (`redirectEdgesAux`) exact invariant: starting from `u < d_orig.numNodes`, redirects
`(a, q) ↦ (a, clone)` along the `slink`-chain while `lookup a = some q`, preserving `numEdges`,
well-formedness, and sum of B-tree sizes, and recording exact cost and last redirected node. -/
theorem redirectEdgesAux_spec {S : List (List α)} (hS : S ≠ [])
    {d_orig : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d_orig.ValidWith S φ)
    (a : α) (q clone : ℕ) (hq_lt : q < d_orig.numNodes) :
    ∀ (fuel : ℕ) (d_cur : ConcreteDAWG α) (curOpt : Option ℕ) (redir cost : ℕ),
      d_orig.numNodes ≤ d_cur.numNodes →
      (∀ x < d_orig.numNodes, d_cur.len x = d_orig.len x) →
      (∀ x < d_orig.numNodes, x ≠ q → d_cur.slink x = d_orig.slink x) →
      (∀ x, x < d_cur.numNodes → BTree.IsWF 2 (d_cur.trans x)) →
      (∀ u, curOpt = some u → u < d_orig.numNodes ∧ d_orig.len u < d_orig.len q ∧
        slinkRank d_orig u ≤ fuel ∧
        ∀ x < d_orig.numNodes, d_orig.len x ≤ d_orig.len u → d_cur.trans x = d_orig.trans x) →
      let (d1, redir', cost') :=
        ConcreteDAWG.redirectEdgesAux a q clone fuel d_cur curOpt redir cost
      let r := redir' - redir
      let L := Nat.log 2 (Fintype.card α) + 1
      redir ≤ redir' ∧
      d1.numNodes = d_cur.numNodes ∧
      d1.len = d_cur.len ∧
      d1.slink = d_cur.slink ∧
      d1.numEdges = d_cur.numEdges ∧
      cost' ≤ cost + r * (8 * L + 2) + (4 * L + 1) ∧
      (∀ v, BTree.IsWF 2 (d_cur.trans v) → BTree.IsWF 2 (d1.trans v)) ∧
      (∀ x, (∃ j < r, iterSlink d_orig j curOpt = some x) →
        x < d_orig.numNodes ∧ BTree.lookup a (d_orig.trans x) = some q ∧
        d1.trans x = BTree.insert 2 a clone (d_orig.trans x)) ∧
      (∀ x, ¬ (∃ j < r, iterSlink d_orig j curOpt = some x) → d1.trans x = d_cur.trans x) ∧
      (∀ w, iterSlink d_orig r curOpt = some w →
        w < d_orig.numNodes ∧ BTree.lookup a (d_orig.trans w) ≠ some q) ∧
      (∀ j < r, ∃ x, iterSlink d_orig j curOpt = some x) ∧
      (∑ v ∈ Finset.range d1.numNodes, (d1.trans v).size =
        ∑ v ∈ Finset.range d_cur.numNodes, (d_cur.trans v).size) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d_cur curOpt redir cost _ _ _ _ hsome
    cases curOpt with
    | none =>
      simp only [ConcreteDAWG.redirectEdgesAux_zero, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
        iterSlink_zero, Nat.not_lt_zero, false_and, exists_false, not_false_eq_true, implies_true,
        reduceCtorEq, false_implies, true_and, and_true, imp_self, le_refl]
      omega
    | some u =>
      obtain ⟨hu, _, hrank, _⟩ := hsome u rfl
      have hpos : 0 < slinkRank d_orig u := Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, le_rfl⟩⟩
      omega
  | succ fuel ih =>
    intro d_cur curOpt redir cost hnum hlen hsl hwf hsome
    cases curOpt with
    | none =>
      simp only [ConcreteDAWG.redirectEdgesAux_succ_none, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
        iterSlink_zero, Nat.not_lt_zero, false_and, exists_false, not_false_eq_true, implies_true,
        reduceCtorEq, false_implies, true_and, and_true, imp_self, le_refl]
      omega
    | some u =>
      obtain ⟨hu, hlt_q, hrank, hagree⟩ := hsome u rfl
      have hu_ne_q : u ≠ q := fun h => by subst h; omega
      have htu : d_cur.trans u = d_orig.trans u := hagree u hu le_rfl
      have hqCost : (BTree.lookupQ a (d_cur.trans u)).countQueries BTree.orderOracle ≤
          4 * (Nat.log 2 (Fintype.card α) + 1) :=
        btree_lookupQ_cost_le (hwf u (by omega)) a
      simp only [ConcreteDAWG.redirectEdgesAux_succ_some]
      cases hlk : BTree.lookup a (d_cur.trans u) with
      | none =>
        have hlk0 : BTree.lookup a (d_orig.trans u) = none := htu ▸ hlk
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, iterSlink_zero, Nat.not_lt_zero,
          false_and, exists_false, false_implies, not_false_eq_true, implies_true,
          Option.some.injEq, forall_eq', true_and, and_true, imp_self, le_refl]
        exact ⟨by omega, hu, by simp [hlk0]⟩
      | some t =>
        have hlk0 : BTree.lookup a (d_orig.trans u) = some t := htu ▸ hlk
        by_cases htq : t = q
        · subst htq
          simp only [↓reduceIte]
          have hiCost : (BTree.insertQ 2 a clone (d_cur.trans u)).countQueries BTree.orderOracle ≤
              4 * (Nat.log 2 (Fintype.card α) + 1) :=
            btree_insertQ_cost_le (hwf u (by omega)) a clone
          set d' : ConcreteDAWG α := {
            d_cur with
            trans := fun x =>
              if x = u then BTree.insert 2 a clone (d_cur.trans u) else d_cur.trans x
          }
          have hwf' : ∀ x, x < d'.numNodes → BTree.IsWF 2 (d'.trans x) := by
            intro x hx
            by_cases hxu : x = u
            · subst hxu; simp only [d', ↓reduceIte]; exact (hwf x hx).insert a clone
            · simp only [d', hxu, ↓reduceIte]; exact hwf x hx
          have hsum_step : ∑ v ∈ Finset.range d'.numNodes, (d'.trans v).size =
              ∑ v ∈ Finset.range d_cur.numNodes, (d_cur.trans v).size := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hvu : v = u
            · subst hvu
              simp only [d', ↓reduceIte, BTree.size_insert (hwf v (by omega)) a clone, hlk,
                Option.isSome_some, ↓reduceIte]
            · simp [d', hvu]
          have hsl_u : d_cur.slink u = d_orig.slink u := hsl u hu hu_ne_q
          have hsome' : ∀ p, d_cur.slink u = some p → p < d_orig.numNodes ∧
              d_orig.len p < d_orig.len t ∧ slinkRank d_orig p ≤ fuel ∧
              ∀ x < d_orig.numNodes, d_orig.len x ≤ d_orig.len p → d'.trans x = d_orig.trans x := by
            intro p hp_eq
            rw [hsl_u] at hp_eq
            obtain ⟨hp, hlt⟩ := hV.slink_len_lt hS hu hp_eq
            refine ⟨hp, by omega, ?_, fun x hx hxl => ?_⟩
            · have hr := slinkRank_lt_of_len_lt d_orig hu hlt; omega
            · have hne : x ≠ u := fun h => by subst h; omega
              simp only [d', hne, ↓reduceIte]
              exact hagree x hx (by omega)
          have hrec := ih d' (d_cur.slink u) (redir + 1)
            (cost + (BTree.lookupQ a (d_cur.trans u)).countQueries BTree.orderOracle +
              (BTree.insertQ 2 a clone (d_cur.trans u)).countQueries BTree.orderOracle + 2)
            hnum hlen hsl hwf' hsome'
          rcases hcall : ConcreteDAWG.redirectEdgesAux a t clone fuel d' (d_cur.slink u)
            (redir + 1)
            (cost + (BTree.lookupQ a (d_cur.trans u)).countQueries BTree.orderOracle +
              (BTree.insertQ 2 a clone (d_cur.trans u)).countQueries BTree.orderOracle + 2) with
            ⟨d1, redir', cost'⟩
          rw [hcall] at hrec
          dsimp only at hrec ⊢
          obtain ⟨hred_le, hnum1, hlen1, hsl1, hed1, hcost1, hwf1, hvis1, hnvis1, hstop1,
            hsome_j1, hsum1⟩ := hrec
          have hr_eq : redir' - redir = (redir' - (redir + 1)) + 1 := by omega
          have hu_nvis : ¬ (∃ j < redir' - (redir + 1),
              iterSlink d_orig j (d_cur.slink u) = some u) := by
            rintro ⟨j, _, hj⟩
            rw [hsl_u] at hj
            cases hsl0 : d_orig.slink u with
            | none => rw [hsl0, iterSlink_none] at hj; simp at hj
            | some p =>
              rw [hsl0] at hj
              obtain ⟨hp, hlt⟩ := hV.slink_len_lt hS hu hsl0
              have hle := (iterSlink_len_add_le hS hV j p u hp hj).2
              omega
          have hvis_iff : ∀ x, (∃ j < redir' - redir, iterSlink d_orig j (some u) = some x) ↔
              x = u ∨ (∃ j < redir' - (redir + 1),
                iterSlink d_orig j (d_cur.slink u) = some x) := by
            intro x
            constructor
            · rintro ⟨j, hj, hjeq⟩
              cases j with
              | zero =>
                simp only [iterSlink_zero, Option.some.injEq] at hjeq
                exact Or.inl hjeq.symm
              | succ j' =>
                right
                rw [iterSlink_succ, Option.bind_some, ← hsl_u] at hjeq
                exact ⟨j', by omega, hjeq⟩
            · rintro (rfl | ⟨j, hj, hjeq⟩)
              · exact ⟨0, by omega, rfl⟩
              · refine ⟨j + 1, by omega, ?_⟩
                rw [iterSlink_succ, Option.bind_some, ← hsl_u]; exact hjeq
          refine ⟨by omega, hnum1, hlen1, hsl1, hed1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hr_eq]; nlinarith
          · intro v hv_wf
            apply hwf1 v
            by_cases hvu : v = u
            · subst hvu; simp only [d', ↓reduceIte]; exact hv_wf.insert a clone
            · simp only [d', hvu, ↓reduceIte]; exact hv_wf
          · intro x hx
            rcases (hvis_iff x).mp hx with rfl | hx'
            · refine ⟨hu, hlk0, ?_⟩
              rw [hnvis1 x hu_nvis]; simp [d', htu]
            · exact hvis1 x hx'
          · intro x hnx
            have hne : x ≠ u := fun h => hnx ((hvis_iff x).mpr (Or.inl h))
            have hnx' : ¬ (∃ j < redir' - (redir + 1),
                iterSlink d_orig j (d_cur.slink u) = some x) :=
              fun h => hnx ((hvis_iff x).mpr (Or.inr h))
            rw [hnvis1 x hnx']; simp [d', hne]
          · intro w hw
            rw [hr_eq, iterSlink_succ, Option.bind_some, ← hsl_u] at hw
            exact hstop1 w hw
          · intro j hj
            cases j with
            | zero => exact ⟨u, rfl⟩
            | succ j' =>
              obtain ⟨x, hx⟩ := hsome_j1 j' (by omega)
              exact ⟨x, by rw [iterSlink_succ, Option.bind_some, ← hsl_u]; exact hx⟩
          · rw [hsum1, hsum_step]
        · simp only [htq, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, iterSlink_zero,
            Nat.not_lt_zero, false_and, exists_false, false_implies, not_false_eq_true,
            implies_true, Option.some.injEq, forall_eq', true_and, and_true, imp_self, le_refl]
          exact ⟨by omega, hu, by simp [hlk0, htq]⟩

end LoopSpecs

/-! ## Section 3: Unified `endPos` Equivalence-Class Update Lemmas -/

section UnifiedClassUpdate

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Given `S = S_prev ++ [p]`, `S' = S_prev ++ [p ++ [a]]`, and the longest suffix `y` of
`pa = p ++ [a]` that already lies in `Substr S`:
every `w ∈ Substr S` is a suffix of `pa` iff it is a suffix of `y`. -/
theorem suffix_pa_iff_suffix_y {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    {w : List α} (hw : IsSubstr (S_prev ++ [p]) w) :
    w <:+ p ++ [a] ↔ w <:+ y := by
  constructor
  · intro hwp
    have hle := hy_max w hw hwp
    rcases hwp with ⟨pw, hpw⟩
    rcases hy_suf with ⟨py, hpy⟩
    have hEq : pw ++ w = py ++ y := hpw.trans hpy.symm
    have hrev : w.reverse ++ pw.reverse = y.reverse ++ py.reverse := by
      simpa [List.reverse_append] using congrArg List.reverse hEq
    have htake := congrArg (List.take w.length) hrev
    rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at htake
    exact List.reverse_prefix.mp ⟨y.reverse.drop w.length, by rw [htake, List.take_append_drop]⟩
  · intro hwy; exact hwy.trans hy_suf

/-- For any `S`-substring `w` with `endPos S w ≠ endPos S y`, `w <:+ pa ↔ endPos S y ⊆ endPos S w`
(so no class other than `endPos S y` ever splits). -/
theorem suffix_pa_iff_subset_of_ne {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    {w : List α} (hw : IsSubstr (S_prev ++ [p]) w)
    (hne : endPos (S_prev ++ [p]) w ≠ endPos (S_prev ++ [p]) y) :
    w <:+ p ++ [a] ↔ endPos (S_prev ++ [p]) y ⊆ endPos (S_prev ++ [p]) w := by
  have hS_ne : S_prev ++ [p] ≠ [] := by simp
  rw [suffix_pa_iff_suffix_y hy_suf hy_max hw]
  constructor
  · intro hwy; exact endPos_subset_of_suffix hwy
  · intro hsub
    have hlt := length_lt_of_endPos_ssubset hS_ne hy_sub hsub hne
    exact suffix_of_endPos_subset_of_le hS_ne hy_sub hsub (Nat.le_of_lt hlt)

/-- Inside the class `endPos S y`, a member `w` is a suffix of `pa` iff `w.length ≤ y.length`. -/
theorem suffix_pa_iff_len_le_of_eq {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    {w : List α} (hw : IsSubstr (S_prev ++ [p]) w)
    (heq : endPos (S_prev ++ [p]) w = endPos (S_prev ++ [p]) y) :
    w <:+ p ++ [a] ↔ w.length ≤ y.length := by
  have hS_ne : S_prev ++ [p] ≠ [] := by simp
  constructor
  · intro hwp; exact hy_max w hw hwp
  · intro hle; exact suffix_of_endPos_eq_of_le_length hS_ne hy_sub heq hy_suf hle

/-- Every brand-new substring `w ∈ Substr S' \ Substr S` has `endPos S' w = {e_new}`,
`w <:+ pa`, and `y.length < w.length`. -/
theorem new_substr_endPos {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    {w : List α} (hw' : IsSubstr (S_prev ++ [p ++ [a]]) w) (hnw : ¬ IsSubstr (S_prev ++ [p]) w) :
    w <:+ p ++ [a] ∧ y.length < w.length ∧
    endPos (S_prev ++ [p ++ [a]]) w = {(S_prev.length, p.length + 1)} := by
  have hS_ne : S_prev ++ [p] ≠ [] := by simp
  have hwp : w <:+ p ++ [a] := (isSubstr_extendChar_iff S_prev p a w).mp hw' |>.resolve_left hnw
  have hep0 : endPos (S_prev ++ [p]) w = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    exact fun h => hnw ((endPos_nonempty_iff hS_ne).mp h)
  have hgt : y.length < w.length := by
    by_contra hle
    push Not at hle
    rcases hwp with ⟨pw, hpw⟩
    rcases hy_suf with ⟨py, hpy⟩
    have hEq : pw ++ w = py ++ y := hpw.trans hpy.symm
    have hrev : w.reverse ++ pw.reverse = y.reverse ++ py.reverse := by
      simpa [List.reverse_append] using congrArg List.reverse hEq
    have htake := congrArg (List.take w.length) hrev
    rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at htake
    have hwy : w <:+ y :=
      List.reverse_prefix.mp ⟨y.reverse.drop w.length, by rw [htake, List.take_append_drop]⟩
    apply hnw
    rcases isSubstr_iff.mp hy_sub with rfl | ⟨s, hs, hinf⟩
    · exact (List.suffix_nil.mp hwy) ▸ isSubstr_nil _
    · exact isSubstr_of_infix hs (hwy.isInfix.trans hinf)
  exact ⟨hwp, hgt, by simp [endPos_extendChar, hwp, hep0]⟩

/-- When `pa ∉ Substr S` (`y.length < pa.length`), `{e_new}` is a brand-new class with
`dawgLongOf S' {e_new} = pa` and `dawgSlink S' {e_new} = insert e_new (endPos S y)`. -/
theorem new_class_spec {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    (hpa_new : ¬ IsSubstr (S_prev ++ [p]) (p ++ [a])) :
    let S' := S_prev ++ [p ++ [a]]
    let e_new := (S_prev.length, p.length + 1)
    {e_new} ∈ dawgNodes S' ∧
    endPos S' (p ++ [a]) = {e_new} ∧
    dawgLongOf S' {e_new} = p ++ [a] ∧
    dawgSlink S' {e_new} = insert e_new (endPos (S_prev ++ [p]) y) := by
  intro S' e_new
  have hS'_ne : S' ≠ [] := by simp [S']
  have hpa_sub : IsSubstr S' (p ++ [a]) :=
    isSubstr_of_infix (by simp [S']) List.infix_rfl
  obtain ⟨_, hylt, hpa_ep⟩ := new_substr_endPos hy_sub hy_suf hpa_sub hpa_new
  have hmem : {e_new} ∈ dawgNodes S' := mem_dawgNodes_iff.mpr ⟨p ++ [a], hpa_sub, hpa_ep⟩
  have hlong : dawgLongOf S' {e_new} = p ++ [a] := by
    rw [← hpa_ep, dawgLongOf_endPos hpa_sub]
    exact (obs_LPT hS'_ne (by simp [S']) List.prefix_rfl).symm
  -- Show `dawgShort S' (p ++ [a])` has length `y.length + 1` and tail `y`.
  have hpa_len : (p ++ [a]).length = p.length + 1 := by simp
  let z := (p ++ [a]).drop (p.length + 1 - (y.length + 1))
  have hz_suf : z <:+ p ++ [a] := List.drop_suffix _ _
  have hz_len : z.length = y.length + 1 := by simp [z]; omega
  have hz_sub' : IsSubstr S' z := (isSubstr_extendChar_iff S_prev p a z).mpr (Or.inr hz_suf)
  have hz_not : ¬ IsSubstr (S_prev ++ [p]) z := fun h => by
    have := hy_max z h hz_suf; omega
  have hz_ep : endPos S' z = {e_new} := (new_substr_endPos hy_sub hy_suf hz_sub' hz_not).2.2
  have hsh_cls := mem_dawgClass_iff.mp (dawgShort_mem_class (S := S') hpa_sub)
  have hsh_not : ¬ IsSubstr (S_prev ++ [p]) (dawgShort S' (p ++ [a])) := by
    intro hS_in
    have hS_ne : S_prev ++ [p] ≠ [] := by simp
    have hne := (endPos_nonempty_iff hS_ne).mpr hS_in
    have her := erase_endPos_extendChar S_prev p a (dawgShort S' (p ++ [a]))
    rw [hsh_cls.2, hpa_ep, Finset.erase_singleton] at her
    exact hne.ne_empty her.symm
  obtain ⟨hsh_suf, hsh_gt, _⟩ := new_substr_endPos hy_sub hy_suf hsh_cls.1 hsh_not
  have hsh_le : (dawgShort S' (p ++ [a])).length ≤ y.length + 1 := by
    rw [← hz_len]
    exact dawgShort_length_le hz_sub' (hz_ep.trans hpa_ep.symm)
  have hsh_eq_len : (dawgShort S' (p ++ [a])).length = y.length + 1 := by omega
  have htail_suf : (dawgShort S' (p ++ [a])).tail <:+ p ++ [a] :=
    (List.tail_suffix _).trans hsh_suf
  have htail_len : (dawgShort S' (p ++ [a])).tail.length = y.length := by
    cases h : dawgShort S' (p ++ [a]) with
    | nil => simp [h] at hsh_eq_len
    | cons _ _ => simp [h] at hsh_eq_len ⊢; omega
  have htail_eq_y : (dawgShort S' (p ++ [a])).tail = y := by
    rcases htail_suf with ⟨p1, hp1⟩
    rcases hy_suf with ⟨p2, hp2⟩
    have hEq : p1 ++ (dawgShort S' (p ++ [a])).tail = p2 ++ y := hp1.trans hp2.symm
    have hlen_p : p1.length = p2.length := by
      have := congrArg List.length hEq; simp [htail_len] at this; omega
    exact List.append_inj_right hEq hlen_p
  have hslink : dawgSlink S' {e_new} = insert e_new (endPos (S_prev ++ [p]) y) := by
    rw [← hpa_ep, dawgSlink_eq, dawgShortOf_endPos hpa_sub, htail_eq_y, endPos_extendChar]
    simp [hy_suf, e_new]
  exact ⟨hmem, hpa_ep, hlong, hslink⟩

/-- When `y.length < (dawgLong S y).length`, `endPos S y` splits into:
- `clone = insert e_new (endPos S y)` with `Long = y`,
  `slink = insert e_new (dawgSlink S (endPos S y))`;
- `q_kept = endPos S y` with `Long = dawgLong S y` (unchanged) and `slink = clone`. -/
theorem split_class_spec {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    (hsplit : y.length < (dawgLong (S_prev ++ [p]) y).length) :
    let S := S_prev ++ [p]
    let S' := S_prev ++ [p ++ [a]]
    let e_new := (S_prev.length, p.length + 1)
    let q_ep := endPos S y
    let cl_ep := insert e_new q_ep
    q_ep ∈ dawgNodes S' ∧
    cl_ep ∈ dawgNodes S' ∧
    dawgLongOf S' q_ep = dawgLong S y ∧
    dawgLongOf S' cl_ep = y ∧
    dawgSlink S' q_ep = cl_ep ∧
    dawgSlink S' cl_ep = insert e_new (dawgSlink S q_ep) := by
  intro S S' e_new q_ep cl_ep
  have hS_ne : S ≠ [] := by simp [S]
  have hS'_ne : S' ≠ [] := by simp [S']
  have hLy_cls := mem_dawgClass_iff.mp (dawgLong_mem_class (S := S) hy_sub)
  have hLy_sub' : IsSubstr S' (dawgLong S y) :=
    (isSubstr_extendChar_iff S_prev p a _).mpr (Or.inl hLy_cls.1)
  have hLy_nsuf : ¬ dawgLong S y <:+ p ++ [a] := fun h => by
    have := hy_max _ hLy_cls.1 h; dsimp only [S] at this; omega
  have hLy_ep' : endPos S' (dawgLong S y) = q_ep := by
    rw [endPos_extendChar]; simp [hLy_nsuf, hLy_cls.2, q_ep, S]
  have hy_sub' : IsSubstr S' y := (isSubstr_extendChar_iff S_prev p a y).mpr (Or.inl hy_sub)
  have hy_ep' : endPos S' y = cl_ep := by
    rw [endPos_extendChar]; simp [hy_suf, cl_ep, q_ep, e_new, S]
  have hq_mem : q_ep ∈ dawgNodes S' := mem_dawgNodes_iff.mpr ⟨dawgLong S y, hLy_sub', hLy_ep'⟩
  have hcl_mem : cl_ep ∈ dawgNodes S' := mem_dawgNodes_iff.mpr ⟨y, hy_sub', hy_ep'⟩
  -- Every member of `q_ep` in `S'` lies in `Substr S` with `endPos S x = q_ep` and `|y| < |x|`.
  have hq_char : ∀ x, IsSubstr S' x → endPos S' x = q_ep →
      IsSubstr S x ∧ endPos S x = q_ep ∧ y.length < x.length := by
    intro x hx' hxe
    have hxS : IsSubstr S x := by
      by_contra hn
      have h1 := (new_substr_endPos hy_sub hy_suf hx' hn).2.2
      rw [h1] at hxe
      have he_in : e_new ∈ q_ep := hxe ▸ Finset.mem_singleton_self _
      exact notMem_endPos_newPos S_prev p y he_in
    have hnsuf : ¬ x <:+ p ++ [a] := by
      intro hs
      have he_in : e_new ∈ endPos S' x := by
        rw [endPos_extendChar]; simp [hs, e_new]
      rw [hxe] at he_in
      exact notMem_endPos_newPos S_prev p y he_in
    have hepS : endPos S x = q_ep := by
      rw [endPos_extendChar] at hxe; simpa [hnsuf, S] using hxe
    have hgt : y.length < x.length := by
      by_contra hle; push Not at hle
      exact hnsuf ((suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hxS hepS).mpr hle)
    exact ⟨hxS, hepS, hgt⟩
  -- Every member of `cl_ep` in `S'` lies in `Substr S` with `endPos S x = q_ep` and `|x| ≤ |y|`.
  have hcl_char : ∀ x, IsSubstr S' x → endPos S' x = cl_ep →
      IsSubstr S x ∧ endPos S x = q_ep ∧ x.length ≤ y.length := by
    intro x hx' hxe
    have hepS : endPos S x = q_ep := by
      have h1 := erase_endPos_extendChar S_prev p a x
      rw [hxe, Finset.erase_insert (notMem_endPos_newPos S_prev p y)] at h1
      exact h1.symm
    have hxS : IsSubstr S x :=
      (endPos_nonempty_iff hS_ne).mp (hepS.symm ▸ (endPos_nonempty_iff hS_ne).mpr hy_sub)
    have hsuf : x <:+ p ++ [a] := by
      by_contra hns
      rw [endPos_extendChar] at hxe; simp only [hns, ↓reduceIte] at hxe
      have he_in : e_new ∈ endPos S x := hxe.symm ▸ Finset.mem_insert_self _ _
      exact notMem_endPos_newPos S_prev p x he_in
    exact ⟨hxS, hepS, hy_max x hxS hsuf⟩
  -- `Long(q_ep) = dawgLong S y`.
  have hq_long : dawgLongOf S' q_ep = dawgLong S y := by
    rw [← hLy_ep', dawgLongOf_endPos hLy_sub']
    symm
    refine eq_dawgLong_of_max hS'_ne hLy_sub' rfl fun x hx' hxe => ?_
    obtain ⟨hxS, hepS, _⟩ := hq_char x hx' (hxe.trans hLy_ep')
    exact length_le_dawgLong hxS hepS
  -- `Long(cl_ep) = y`.
  have hcl_long : dawgLongOf S' cl_ep = y := by
    rw [← hy_ep', dawgLongOf_endPos hy_sub']
    symm
    refine eq_dawgLong_of_max hS'_ne hy_sub' rfl fun x hx' hxe => ?_
    exact (hcl_char x hx' (hxe.trans hy_ep')).2.2
  -- `slink(q_ep) = cl_ep`.
  have hy_suf_Ly : y <:+ dawgLong S y :=
    suffix_of_endPos_subset_of_le hS_ne hLy_cls.1 (by rw [hLy_cls.2]) (Nat.le_of_lt hsplit)
  let z := (dawgLong S y).drop ((dawgLong S y).length - (y.length + 1))
  have hz_suf : z <:+ dawgLong S y := List.drop_suffix _ _
  have hz_len : z.length = y.length + 1 := by
    simp only [z, List.length_drop]; dsimp only [S] at hsplit ⊢; omega
  have hz_subS : IsSubstr S z := by
    rcases isSubstr_iff.mp hLy_cls.1 with h0 | ⟨s, hs, hinf⟩
    · dsimp only [S] at h0; rw [h0] at hsplit; simp at hsplit
    · exact isSubstr_of_infix hs (hz_suf.isInfix.trans hinf)
  have hy_suf_z : y <:+ z := by
    rcases hy_suf_Ly with ⟨py, hpy⟩
    rcases hz_suf with ⟨pz, hpz⟩
    have hEq : py ++ y = pz ++ z := hpy.trans hpz.symm
    have hrev : y.reverse ++ py.reverse = z.reverse ++ pz.reverse := by
      simpa [List.reverse_append] using congrArg List.reverse hEq
    have htake := congrArg (List.take y.length) hrev
    rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at htake
    exact List.reverse_prefix.mp ⟨z.reverse.drop y.length, by rw [htake, List.take_append_drop]⟩
  have hz_epS : endPos S z = q_ep :=
    Finset.Subset.antisymm (endPos_subset_of_suffix hy_suf_z)
      (by change endPos S y ⊆ endPos S z; rw [← hLy_cls.2]; exact endPos_subset_of_suffix hz_suf)
  have hz_sub' : IsSubstr S' z := (isSubstr_extendChar_iff S_prev p a z).mpr (Or.inl hz_subS)
  have hz_nsuf : ¬ z <:+ p ++ [a] := fun h => by have := hy_max z hz_subS h; omega
  have hz_ep' : endPos S' z = q_ep := by rw [endPos_extendChar]; simp [hz_nsuf, hz_epS, S]
  have hsh_q_cls := mem_dawgClass_iff.mp (dawgShort_mem_class (S := S') hLy_sub')
  obtain ⟨hsh_q_S, hsh_q_epS, hsh_q_gt⟩ := hq_char _ hsh_q_cls.1 (hsh_q_cls.2.trans hLy_ep')
  have hsh_q_le : (dawgShort S' (dawgLong S y)).length ≤ y.length + 1 := by
    rw [← hz_len]
    exact dawgShort_length_le hz_sub' (hz_ep'.trans hLy_ep'.symm)
  have hsh_q_len : (dawgShort S' (dawgLong S y)).length = y.length + 1 := by omega
  have hsh_q_suf : dawgShort S' (dawgLong S y) <:+ dawgLong S y :=
    suffix_of_endPos_subset_of_le hS_ne hLy_cls.1 (by rw [hLy_cls.2, hsh_q_epS])
      (by dsimp only [S] at hsplit hsh_q_len ⊢; omega)
  have hsh_q_tail_eq : (dawgShort S' (dawgLong S y)).tail = y := by
    have ht_suf : (dawgShort S' (dawgLong S y)).tail <:+ dawgLong S y :=
      (List.tail_suffix _).trans hsh_q_suf
    have ht_len : (dawgShort S' (dawgLong S y)).tail.length = y.length := by
      cases h : dawgShort S' (dawgLong S y) with
      | nil => simp [h] at hsh_q_len
      | cons _ _ => simp [h] at hsh_q_len ⊢; omega
    rcases ht_suf with ⟨p1, hp1⟩
    rcases hy_suf_Ly with ⟨p2, hp2⟩
    have hEq := hp1.trans hp2.symm
    have hlp : p1.length = p2.length := by
      have := congrArg List.length hEq; simp [ht_len] at this; omega
    exact List.append_inj_right hEq hlp
  have hq_slink : dawgSlink S' q_ep = cl_ep := by
    rw [← hLy_ep', dawgSlink_eq, dawgShortOf_endPos hLy_sub', hsh_q_tail_eq, hy_ep']
  -- `slink(cl_ep) = insert e_new (dawgSlink S q_ep)`.
  have hcl_slink : dawgSlink S' cl_ep = insert e_new (dawgSlink S q_ep) := by
    have hsh_cl_cls := mem_dawgClass_iff.mp (dawgShort_mem_class (S := S') hy_sub')
    have hsh_y_cls := mem_dawgClass_iff.mp (dawgShort_mem_class (S := S) hy_sub)
    have hsh_y_le : (dawgShort S y).length ≤ y.length := dawgShort_length_le hy_sub rfl
    have hsh_y_sub' : IsSubstr S' (dawgShort S y) :=
      (isSubstr_extendChar_iff S_prev p a _).mpr (Or.inl hsh_y_cls.1)
    have hsh_y_suf : dawgShort S y <:+ p ++ [a] :=
      (suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hsh_y_cls.1 hsh_y_cls.2).mpr hsh_y_le
    have hsh_y_ep' : endPos S' (dawgShort S y) = cl_ep := by
      rw [endPos_extendChar]; simp [hsh_y_suf, hsh_y_cls.2, cl_ep, q_ep, e_new, S]
    obtain ⟨hsh_cl_S, hsh_cl_epS, hsh_cl_le⟩ := hcl_char _ hsh_cl_cls.1 (hsh_cl_cls.2.trans hy_ep')
    have hlen_eq : (dawgShort S' y).length = (dawgShort S y).length := Nat.le_antisymm
      (dawgShort_length_le hsh_y_sub' (hsh_y_ep'.trans hy_ep'.symm))
      (dawgShort_length_le hsh_cl_S hsh_cl_epS)
    have hsh_eq : dawgShort S' y = dawgShort S y := by
      have h1 : dawgShort S' y <:+ y :=
        suffix_of_endPos_eq_of_le_length hS_ne hy_sub hsh_cl_epS List.suffix_rfl hsh_cl_le
      have h2 : dawgShort S y <:+ y :=
        suffix_of_endPos_eq_of_le_length hS_ne hy_sub hsh_y_cls.2 List.suffix_rfl hsh_y_le
      rcases h1 with ⟨p1, hp1⟩
      rcases h2 with ⟨p2, hp2⟩
      have hEq := hp1.trans hp2.symm
      have hlp : p1.length = p2.length := by
        have := congrArg List.length hEq; simp [hlen_eq] at this; omega
      exact List.append_inj_right hEq hlp
    have htail_suf : (dawgShort S y).tail <:+ p ++ [a] := (List.tail_suffix _).trans hsh_y_suf
    rw [← hy_ep', dawgSlink_eq, dawgShortOf_endPos hy_sub', hsh_eq, endPos_extendChar]
    simp only [htail_suf, ↓reduceIte, dawgSlink_eq, q_ep]
    rw [dawgShortOf_endPos hy_sub]
  exact ⟨hq_mem, hcl_mem, hq_long, hcl_long, hq_slink, hcl_slink⟩

/-- For any `S`-class `v ∈ dawgNodes S` that does NOT split (`v ≠ endPos S y`, or
`v = endPos S y` with `|dawgLong S y| = |y|`), its lifted class `ψ(v)` preserves `dawgLongOf`,
`dawgShortOf`, and `dawgSlink`. -/
theorem unsplit_class_spec {S_prev : List (List α)} {p y : List α} {a : α}
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    {v : Finset (ℕ × ℕ)} (hv : v ∈ dawgNodes (S_prev ++ [p]))
    (hnsplit : v ≠ endPos (S_prev ++ [p]) y ∨ (dawgLong (S_prev ++ [p]) y).length = y.length) :
    let S := S_prev ++ [p]
    let S' := S_prev ++ [p ++ [a]]
    let e_new := (S_prev.length, p.length + 1)
    let ψ (u : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
      if endPos S y ⊆ u then insert e_new u else u
    ψ v ∈ dawgNodes S' ∧
    (∀ w, IsSubstr S w → endPos S w = v → endPos S' w = ψ v) ∧
    dawgLongOf S' (ψ v) = dawgLongOf S v ∧
    dawgShortOf S' (ψ v) = dawgShortOf S v ∧
    (v ≠ endPos S [] →
      (dawgSlink S v ≠ endPos S y ∨ (dawgLong S y).length = y.length) →
      dawgSlink S' (ψ v) = ψ (dawgSlink S v)) ∧
    (v ≠ endPos S [] → dawgSlink S v = endPos S y → y.length < (dawgLong S y).length →
      dawgSlink S' (ψ v) = endPos S y) := by
  intro S S' e_new ψ
  have hS_ne : S ≠ [] := by simp [S]
  have hS'_ne : S' ≠ [] := by simp [S']
  obtain ⟨w0, hw0_sub, hw0_ep⟩ := mem_dawgNodes_iff.mp hv
  have hep_map : ∀ w, IsSubstr S w → endPos S w = v → endPos S' w = ψ v := by
    intro w hw hwe
    rw [endPos_extendChar, hwe]
    dsimp only [ψ]
    rcases hnsplit with hne | hlen_eq
    · have hsuf_iff : w <:+ p ++ [a] ↔ endPos S y ⊆ v := by
        rw [← hwe]; exact suffix_pa_iff_subset_of_ne hy_sub hy_suf hy_max hw (hwe.symm ▸ hne)
      by_cases hsub : endPos S y ⊆ v
      · simp [hsub, hsuf_iff.mpr hsub, e_new]
      · simp [hsub, show ¬ w <:+ p ++ [a] from fun h => hsub (hsuf_iff.mp h)]
    · by_cases hveq : v = endPos S y
      · have hle : w.length ≤ y.length := by
          rw [← hlen_eq]; exact length_le_dawgLong hw (hwe.trans hveq)
        have hwp : w <:+ p ++ [a] :=
          (suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hw (hwe.trans hveq)).mpr hle
        simp [hveq, hwp, e_new]
      · have hsuf_iff : w <:+ p ++ [a] ↔ endPos S y ⊆ v := by
          rw [← hwe]; exact suffix_pa_iff_subset_of_ne hy_sub hy_suf hy_max hw (hwe.symm ▸ hveq)
        by_cases hsub : endPos S y ⊆ v
        · simp [hsub, hsuf_iff.mpr hsub, e_new]
        · simp [hsub, show ¬ w <:+ p ++ [a] from fun h => hsub (hsuf_iff.mp h)]
  have hw0_sub' : IsSubstr S' w0 := (isSubstr_extendChar_iff S_prev p a w0).mpr (Or.inl hw0_sub)
  have hw0_ep' : endPos S' w0 = ψ v := hep_map w0 hw0_sub hw0_ep
  have hmem' : ψ v ∈ dawgNodes S' := mem_dawgNodes_iff.mpr ⟨w0, hw0_sub', hw0_ep'⟩
  have hclass_eq : dawgClass S' w0 = dawgClass S w0 := by
    ext x
    simp only [mem_dawgClass_iff]
    constructor
    · rintro ⟨hx', hxe⟩
      have hxS : IsSubstr S x := by
        by_contra hn
        have h1 := (new_substr_endPos hy_sub hy_suf hx' hn).2.2
        have h2 := erase_endPos_extendChar S_prev p a x
        rw [h1, Finset.erase_singleton] at h2
        have h3 := erase_endPos_extendChar S_prev p a w0
        rw [← hxe, h1, Finset.erase_singleton] at h3
        exact ((endPos_nonempty_iff hS_ne).mpr hw0_sub).ne_empty h3.symm
      have hepS : endPos S x = endPos S w0 :=
        (endPos_extendChar_eq_iff S_prev p a x w0).mp hxe |>.1
      exact ⟨hxS, hepS⟩
    · rintro ⟨hxS, hxe⟩
      refine ⟨(isSubstr_extendChar_iff S_prev p a x).mpr (Or.inl hxS), ?_⟩
      rw [hep_map x hxS (hxe.trans hw0_ep), hw0_ep']
  have hlong_eq : dawgLongOf S' (ψ v) = dawgLongOf S v := by
    rw [← hw0_ep', ← hw0_ep, dawgLongOf_endPos hw0_sub', dawgLongOf_endPos hw0_sub]
    exact dawgLong_eq_of_class_eq hclass_eq
  have hshort_eq : dawgShortOf S' (ψ v) = dawgShortOf S v := by
    rw [← hw0_ep', ← hw0_ep, dawgShortOf_endPos hw0_sub', dawgShortOf_endPos hw0_sub]
    exact dawgShort_eq_of_class_eq hclass_eq
  have hsh_subS : IsSubstr S (dawgShortOf S v).tail := by
    rw [← hw0_ep, dawgShortOf_endPos hw0_sub]
    have hm := (mem_dawgClass_iff.mp (dawgShort_mem_class hw0_sub)).1
    rcases isSubstr_iff.mp hm with h0 | ⟨s, hs, hinf⟩
    · rw [h0]; exact isSubstr_nil S
    · exact isSubstr_of_infix hs ((List.tail_suffix _).isInfix.trans hinf)
  refine ⟨hmem', hep_map, hlong_eq, hshort_eq, ?_, ?_⟩
  · intro hv0 hcase
    rw [dawgSlink_eq, hshort_eq, endPos_extendChar]
    have hsl_ep : endPos S (dawgShortOf S v).tail = dawgSlink S v := (dawgSlink_eq S v).symm
    rw [hsl_ep]
    dsimp only [ψ]
    rcases hcase with hne_sl | hlen_eq
    · have hsuf_iff : (dawgShortOf S v).tail <:+ p ++ [a] ↔ endPos S y ⊆ dawgSlink S v := by
        rw [← hsl_ep]
        exact suffix_pa_iff_subset_of_ne hy_sub hy_suf hy_max hsh_subS (hsl_ep.symm ▸ hne_sl)
      by_cases hsub : endPos S y ⊆ dawgSlink S v
      · simp [hsub, hsuf_iff.mpr hsub, e_new]
      · simp [hsub, show ¬ (dawgShortOf S v).tail <:+ p ++ [a] from fun h => hsub (hsuf_iff.mp h)]
    · by_cases hsl_eq : dawgSlink S v = endPos S y
      · have hle : (dawgShortOf S v).tail.length ≤ y.length := by
          rw [← hlen_eq]; exact length_le_dawgLong hsh_subS (hsl_ep.trans hsl_eq)
        have hwp : (dawgShortOf S v).tail <:+ p ++ [a] :=
          (suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hsh_subS (hsl_ep.trans hsl_eq)).mpr hle
        simp [hsl_eq, hwp, e_new]
      · have hsuf_iff : (dawgShortOf S v).tail <:+ p ++ [a] ↔ endPos S y ⊆ dawgSlink S v := by
          rw [← hsl_ep]
          exact suffix_pa_iff_subset_of_ne hy_sub hy_suf hy_max hsh_subS (hsl_ep.symm ▸ hsl_eq)
        by_cases hsub : endPos S y ⊆ dawgSlink S v
        · simp [hsub, hsuf_iff.mpr hsub, e_new]
        · simp [hsub, show ¬ (dawgShortOf S v).tail <:+ p ++ [a] from fun h => hsub (hsuf_iff.mp h)]
  · intro hv0 hsl_eq hlt
    rw [dawgSlink_eq, hshort_eq, endPos_extendChar]
    have hsl_ep : endPos S (dawgShortOf S v).tail = endPos S y :=
      (dawgSlink_eq S v).symm.trans hsl_eq
    have hlen_gt : y.length < (dawgShortOf S v).tail.length := by
      have h1 := (dawgSlink_long_length hS_ne hv hv0).2
      rw [hsl_eq, dawgLongOf_endPos hy_sub] at h1
      cases hsh : dawgShortOf S v with
      | nil => rw [hsh] at h1; simp at h1
      | cons _ _ => rw [hsh] at h1; simp at h1 ⊢; dsimp only [S] at hlt; omega
    have hnsuf : ¬ (dawgShortOf S v).tail <:+ p ++ [a] := fun h => by
      have := hy_max _ hsh_subS h; omega
    simp only [hnsuf, ↓reduceIte]
    exact hsl_ep

end UnifiedClassUpdate


end Papers.arxiv_2407_17814

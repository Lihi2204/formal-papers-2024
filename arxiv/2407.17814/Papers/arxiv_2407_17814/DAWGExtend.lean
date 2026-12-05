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

public import Papers.arxiv_2407_17814.DAWGUpdateHelpers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Unified Single-Character DAWG Validity Builders (No-Split & Split Cases)

This module proves the two unified single-character validity theorems `validWith_extend_noSplit`
(covering Blumer et al. Subcases A1, B0, and B1) and `validWith_extend_split` (covering Subcases
A2 and B2, including the periodic self-extension case where Loop 1 adds an edge to `q` before `q`
is cloned) on top of `DAWGUpdateHelpers.lean`.

## Main results

* `validWith_extend_noSplit`: preserves `ConcreteDAWG.ValidWith` and `dawgLongOf` on all existing
  vertices when no old equivalence class splits.
* `validWith_extend_split`: preserves `ConcreteDAWG.ValidWith` and `dawgLongOf` on all existing
  vertices when vertex `q` splits into `(q, clone)`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.DataStructure

/-! ## Section 4: `extendChar_spec` Across All Five Blumer et al. Subcases -/

section ExtendCharSpec

variable {α : Type} [LinearOrder α]

/-- Helper: a vertex whose `endPos` class in `S' = S_prev ++ [p ++ [a]]` is the singleton
`{(S_prev.length, p.length + 1)}` has no outgoing DAWG edges in `S'`. -/
private theorem not_mem_dawgEdges_of_singleton_endPos {S_prev : List (List α)} {p : List α}
    {a b : α} {v' : Finset (ℕ × ℕ)} :
    ({(S_prev.length, p.length + 1)}, b, v') ∉ dawgEdges (S_prev ++ [p ++ [a]]) := by
  set S' := S_prev ++ [p ++ [a]]
  have hS'_ne : S' ≠ [] := by simp [S']
  intro he
  obtain ⟨x, _, hxb', hxe, _⟩ := mem_dawgEdges_iff.mp he
  obtain ⟨pos, hmem_e⟩ := (endPos_nonempty_iff hS'_ne).mpr hxb'
  obtain ⟨hi, hj, hsuf⟩ := mem_endPos_iff.mp hmem_e
  have hj1 : 1 ≤ pos.2 := by
    have h := hsuf.length_le
    rw [List.length_take, Nat.min_eq_left hj] at h; simp at h; omega
  have hx_in : (pos.1, pos.2 - 1) ∈ endPos S' x := by
    rcases hsuf with ⟨pref, hp⟩
    have htake : S'[pos.1].take pos.2 =
        S'[pos.1].take (pos.2 - 1) ++ [S'[pos.1][pos.2 - 1]'(by omega)] := by
      have h1 := List.take_succ_eq_append_getElem (l := S'[pos.1]) (i := pos.2 - 1) (by omega)
      rwa [show pos.2 - 1 + 1 = pos.2 by omega] at h1
    rw [htake, ← List.append_assoc] at hp
    exact mem_endPos_iff.mpr ⟨hi, by dsimp; omega, ⟨pref, List.append_inj_left' hp rfl⟩⟩
  rw [hxe, Finset.mem_singleton, Prod.mk.injEq] at hx_in
  have hp1 : pos.1 = S_prev.length := hx_in.1
  have hp2 : pos.2 - 1 = p.length + 1 := hx_in.2
  simp only [S', hp1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
    List.length_append, List.length_singleton] at hj
  omega

/-- Helper: in `S' = S_prev ++ [p ++ [a]]`, an edge `(u', b, v')` exists iff either it comes from
an `S`-edge `(x, b, x ++ [b])` (`x ++ [b] ∈ Substr S`) OR `b = a` and `x ++ [a]` is a brand-new
suffix of `p ++ [a]` (so `x <:+ p`, `x ++ [a] ∉ Substr S`, `v' = {e_new}`). -/
theorem mem_dawgEdges_extendChar_iff {S_prev : List (List α)} {p : List α} {a b : α}
    {u' v' : Finset (ℕ × ℕ)} :
    (u', b, v') ∈ dawgEdges (S_prev ++ [p ++ [a]]) ↔
      (∃ x, IsSubstr (S_prev ++ [p]) x ∧ IsSubstr (S_prev ++ [p]) (x ++ [b]) ∧
        endPos (S_prev ++ [p ++ [a]]) x = u' ∧ endPos (S_prev ++ [p ++ [a]]) (x ++ [b]) = v') ∨
      (b = a ∧ ∃ x, x <:+ p ∧ ¬ IsSubstr (S_prev ++ [p]) (x ++ [a]) ∧
        endPos (S_prev ++ [p ++ [a]]) x = u' ∧ v' = {(S_prev.length, p.length + 1)}) := by
  set S := S_prev ++ [p]
  set S' := S_prev ++ [p ++ [a]]
  have hS_ne : S ≠ [] := by simp [S]
  rw [mem_dawgEdges_iff]
  constructor
  · rintro ⟨x, hx', hxb', rfl, rfl⟩
    have hxS : IsSubstr S x := by
      rcases (isSubstr_extendChar_iff S_prev p a (x ++ [b])).mp hxb' with hxbS | hxb_suf
      · rcases isSubstr_iff.mp hxbS with h0 | ⟨s, hs, hinf⟩
        · simp at h0
        · exact isSubstr_of_infix hs ((List.prefix_append x [b]).isInfix.trans hinf)
      · rcases hxb_suf with ⟨pref, hp⟩
        rw [← List.append_assoc] at hp
        have hx_suf : x <:+ p := ⟨pref, List.append_inj_left' hp rfl⟩
        exact isSubstr_of_infix (by simp [S]) hx_suf.isInfix
    by_cases hxbS : IsSubstr S (x ++ [b])
    · exact Or.inl ⟨x, hxS, hxbS, rfl, rfl⟩
    · have hxb_suf : x ++ [b] <:+ p ++ [a] :=
        ((isSubstr_extendChar_iff S_prev p a (x ++ [b])).mp hxb').resolve_left hxbS
      rcases hxb_suf with ⟨pref, hp⟩
      rw [← List.append_assoc] at hp
      have hba : b = a := List.singleton_inj.mp (List.append_inj_right' hp rfl)
      subst hba
      have hx_suf : x <:+ p := ⟨pref, List.append_inj_left' hp rfl⟩
      have hep0 : endPos S (x ++ [b]) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        exact fun h => hxbS ((endPos_nonempty_iff hS_ne).mp h)
      have hveq : endPos S' (x ++ [b]) = {(S_prev.length, p.length + 1)} := by
        have hxs : x ++ [b] <:+ p ++ [b] := ⟨pref, by rw [← List.append_assoc]; exact hp⟩
        rw [show S' = S_prev ++ [p ++ [b]] from rfl, endPos_extendChar]
        simp only [hxs, ↓reduceIte]
        rw [show endPos (S_prev ++ [p]) (x ++ [b]) = ∅ from hep0]
        rfl
      exact Or.inr ⟨rfl, x, hx_suf, hxbS, rfl, hveq⟩
  · rintro (⟨x, hxS, hxbS, rfl, rfl⟩ | ⟨rfl, x, hx_suf, hxn, rfl, rfl⟩)
    · exact ⟨x, (isSubstr_extendChar_iff S_prev p a x).mpr (Or.inl hxS),
        (isSubstr_extendChar_iff S_prev p a _).mpr (Or.inl hxbS), rfl, rfl⟩
    · have hxS : IsSubstr S x := isSubstr_of_infix (by simp [S]) hx_suf.isInfix
      have hxb_suf : x ++ [b] <:+ p ++ [b] := by
        rcases hx_suf with ⟨pref, hp⟩; exact ⟨pref, by rw [← hp, List.append_assoc]⟩
      have hep0 : endPos S (x ++ [b]) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        exact fun h => hxn ((endPos_nonempty_iff hS_ne).mp h)
      refine ⟨x, (isSubstr_extendChar_iff S_prev p b x).mpr (Or.inl hxS),
        (isSubstr_extendChar_iff S_prev p b _).mpr (Or.inr hxb_suf), rfl, ?_⟩
      rw [endPos_extendChar]
      simp only [hxb_suf, ↓reduceIte]
      rw [show endPos (S_prev ++ [p]) (x ++ [b]) = ∅ from hep0]
      rfl

/-- Helper: when `hV : d.ValidWith (S_prev ++ [p]) φ` and `φ last = endPos S p`, a node
`u < d.numNodes` represents a suffix `x <:+ p` iff `φ last ⊆ φ u`, and for such `u`,
`lookup a (d.trans u) = none` iff `dawgLongOf S (φ u) ++ [a] ∉ Substr S` iff every `x ∈ φ u`
has `x ++ [a] ∉ Substr S`. -/
theorem last_subset_iff_suffix_p {S_prev : List (List α)} {p : List α}
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)}
    (hV : d.ValidWith (S_prev ++ [p]) φ) {last u : ℕ}
    (hlast : last < d.numNodes) (hu : u < d.numNodes)
    (hφlast : φ last = endPos (S_prev ++ [p]) p) :
    φ last ⊆ φ u ↔ dawgLongOf (S_prev ++ [p]) (φ u) <:+ p := by
  set S := S_prev ++ [p]
  have hS_ne : S ≠ [] := by simp [S]
  have hp_sub : IsSubstr S p := isSubstr_of_infix (by simp [S]) List.infix_rfl
  have hp_long : dawgLong S p = p := (obs_LPT hS_ne (by simp [S]) List.prefix_rfl).symm
  obtain ⟨x, hx, hφu⟩ := mem_dawgNodes_iff.mp (hV.φ_mem u hu)
  have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hx)
  rw [← hφu, dawgLongOf_endPos hx, hφlast]
  constructor
  · intro hsub
    have hle : (dawgLong S x).length ≤ p.length := by
      have h1 := slink_mono_of_subset hS_ne hV hlast hu (by rwa [hφlast, ← hφu])
      rw [hV.len_eq last hlast, hV.len_eq u hu, hφlast, ← hφu, dawgLongOf_endPos hp_sub,
        dawgLongOf_endPos hx, hp_long] at h1
      exact h1
    exact suffix_of_endPos_subset_of_le hS_ne hp_sub (by rw [hLx.2]; exact hsub) hle
  · intro hsuf
    rw [← hLx.2]
    exact endPos_subset_of_suffix hsuf

/-- Helper: when `d.trans u` has `lookup a = none`, NO `x` in `φ u` has `x ++ [a] ∈ Substr S`. -/
theorem lookup_none_iff_not_substr_append {S : List (List α)} (hS : S ≠ [])
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ)
    {u : ℕ} (hu : u < d.numNodes) {a : α} {x : List α} (hx : IsSubstr S x)
    (hφu : endPos S x = φ u) :
    BTree.lookup a (d.trans u) = none ↔ ¬ IsSubstr S (x ++ [a]) := by
  constructor
  · intro hnone hxa
    obtain ⟨w, hw, hφw⟩ := hV.φ_surj (endPos S (x ++ [a])) (mem_dawgNodes_iff.mpr ⟨_, hxa, rfl⟩)
    have hlk : BTree.lookup a (d.trans u) = some w :=
      (hV.trans_spec u hu a w).mpr ⟨hw, mem_dawgEdges_iff.mpr ⟨x, hx, hxa, hφu, hφw.symm⟩⟩
    rw [hnone] at hlk; simp at hlk
  · intro hnot
    cases hlk : BTree.lookup a (d.trans u) with
    | none => rfl
    | some w =>
      obtain ⟨_, he⟩ := (hV.trans_spec u hu a w).mp hlk
      obtain ⟨x', hx', hx'a, h1, _⟩ := mem_dawgEdges_iff.mp he
      have hep : endPos S (x ++ [a]) = endPos S (x' ++ [a]) :=
        endPos_append_singleton_eq (hφu.trans h1.symm) a
      exact absurd ((endPos_nonempty_iff hS).mp (hep.symm ▸ (endPos_nonempty_iff hS).mpr hx'a)) hnot

/-- Helper: `lookup a (d.trans u) = some w` determines `endPos S (x ++ [a]) = φ w`. -/
theorem lookup_some_endPos {S : List (List α)} (hS : S ≠ [])
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ)
    {u w : ℕ} (hu : u < d.numNodes) {a : α} (hlk : BTree.lookup a (d.trans u) = some w)
    {x : List α} (hφu : endPos S x = φ u) :
    w < d.numNodes ∧ IsSubstr S (x ++ [a]) ∧ endPos S (x ++ [a]) = φ w := by
  obtain ⟨hw, he⟩ := (hV.trans_spec u hu a w).mp hlk
  obtain ⟨x', _, hx'a, h1, h2⟩ := mem_dawgEdges_iff.mp he
  have hep : endPos S (x ++ [a]) = φ w :=
    (endPos_append_singleton_eq (hφu.trans h1.symm) a).trans h2
  exact ⟨hw, (endPos_nonempty_iff hS).mp (hep.symm ▸ h2 ▸ (endPos_nonempty_iff hS).mpr hx'a), hep⟩

/-- Unified **no-split** validity theorem covering Subcases **A1**, **B0**, and **B1**:
no old equivalence class splits; optionally 1 new node `cur = d.numNodes` is added when
`pa ∉ Substr S`. -/
theorem validWith_extend_noSplit {S_prev : List (List α)} {p y : List α} {a : α}
    {d d' : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)}
    (hV : d.ValidWith (S_prev ++ [p]) φ)
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    {q : ℕ} (hq : q < d.numNodes) (hφq : φ q = endPos (S_prev ++ [p]) y)
    (hno_split : (dawgLong (S_prev ++ [p]) y).length = y.length)
    (hasNew : Bool) (hnew_iff : hasNew = true ↔ ¬ IsSubstr (S_prev ++ [p]) (p ++ [a]))
    (hnum : d'.numNodes = if hasNew then d.numNodes + 1 else d.numNodes)
    (hlen_old : ∀ v < d.numNodes, d'.len v = d.len v)
    (hlen_new : hasNew = true → d'.len d.numNodes = p.length + 1)
    (hsl_old : ∀ v < d.numNodes, d'.slink v = d.slink v)
    (hsl_new : hasNew = true → d'.slink d.numNodes = some q)
    (hwf' : ∀ v < d'.numNodes, BTree.IsWF 2 (d'.trans v))
    (htr_new : hasNew = true → d'.trans d.numNodes = .leaf)
    (htr_old : ∀ u < d.numNodes, ∀ b,
      BTree.lookup b (d'.trans u) =
        if hasNew = true ∧ b = a ∧ endPos (S_prev ++ [p]) p ⊆ φ u ∧
            BTree.lookup a (d.trans u) = none then
          some d.numNodes
        else BTree.lookup b (d.trans u))
    (hsum_ed : d'.numEdges = ∑ v ∈ Finset.range d'.numNodes, (d'.trans v).size) :
    let S' := S_prev ++ [p ++ [a]]
    let e_new := (S_prev.length, p.length + 1)
    let φ' : ℕ → Finset (ℕ × ℕ) := fun v =>
      if v < d.numNodes then
        if endPos (S_prev ++ [p]) y ⊆ φ v then insert e_new (φ v) else φ v
      else {e_new}
    d'.ValidWith S' φ' ∧
    (∀ v < d.numNodes, dawgLongOf S' (φ' v) = dawgLongOf (S_prev ++ [p]) (φ v)) := by
  intro S' e_new φ'
  set S := S_prev ++ [p]
  have hS_ne : S ≠ [] := by simp [S]
  have hS'_ne : S' ≠ [] := by simp [S']
  have hroot_sub : endPos S y ⊆ endPos S [] := endPos_subset_of_suffix List.nil_suffix
  have hnum_ge : d.numNodes ≤ d'.numNodes := by
    cases hasNew <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnum <;> omega
  have hnew_of_ge : ∀ v, v < d'.numNodes → ¬ v < d.numNodes →
      hasNew = true ∧ v = d.numNodes := by
    intro v hv hlt
    cases h : hasNew
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hnum; omega
    · simp only [h, ↓reduceIte] at hnum; exact ⟨rfl, by omega⟩
  have hφ'_old : ∀ v < d.numNodes,
      φ' v = if endPos S y ⊆ φ v then insert e_new (φ v) else φ v := by
    intro v hv; simp [φ', hv, S]
  have hφ'_new : φ' d.numNodes = {e_new} := by simp [φ']
  have hlong_old : ∀ v < d.numNodes, dawgLongOf S' (φ' v) = dawgLongOf S (φ v) := by
    intro v hv
    rw [hφ'_old v hv]
    exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hv) (Or.inr hno_split)).2.2.1
  have hφ'_mem : ∀ v < d'.numNodes, φ' v ∈ dawgNodes S' := by
    intro v hv
    by_cases hlt : v < d.numNodes
    · rw [hφ'_old v hlt]
      exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hlt) (Or.inr hno_split)).1
    · obtain ⟨hnew, rfl⟩ := hnew_of_ge v hv hlt
      rw [hφ'_new]
      exact (new_class_spec hy_sub hy_suf hy_max (hnew_iff.mp hnew)).1
  have hφ'_inj : ∀ u < d'.numNodes, ∀ v < d'.numNodes, φ' u = φ' v → u = v := by
    intro u hu v hv heq
    have her : ∀ x < d'.numNodes, (φ' x).erase e_new = if x < d.numNodes then φ x else ∅ := by
      intro x hx
      by_cases hlt : x < d.numNodes
      · rw [hφ'_old x hlt]; simp only [hlt, ↓reduceIte]
        obtain ⟨w, _, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem x hlt)
        have hnot : e_new ∉ φ x := hφw ▸ notMem_endPos_newPos S_prev p w
        split_ifs
        · exact Finset.erase_insert hnot
        · exact Finset.erase_eq_of_notMem hnot
      · obtain ⟨_, rfl⟩ := hnew_of_ge x hx hlt
        simp [φ', Finset.erase_singleton]
    have her_eq := congrArg (fun s => Finset.erase s e_new) heq
    rw [her u hu, her v hv] at her_eq
    by_cases hu_old : u < d.numNodes <;> by_cases hv_old : v < d.numNodes
    · simp only [hu_old, hv_old, ↓reduceIte] at her_eq
      exact hV.φ_inj u hu_old v hv_old her_eq
    · simp only [hu_old, hv_old, ↓reduceIte] at her_eq
      obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem u hu_old)
      exact absurd (hφw.trans her_eq) ((endPos_nonempty_iff hS_ne).mpr hw).ne_empty
    · simp only [hu_old, hv_old, ↓reduceIte] at her_eq
      obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv_old)
      exact absurd (hφw.trans her_eq.symm) ((endPos_nonempty_iff hS_ne).mpr hw).ne_empty
    · obtain ⟨_, rfl⟩ := hnew_of_ge u hu hu_old
      obtain ⟨_, hveq⟩ := hnew_of_ge v hv hv_old
      exact hveq.symm
  have hφ'_surj : ∀ w ∈ dawgNodes S', ∃ v < d'.numNodes, φ' v = w := by
    intro w hw
    obtain ⟨x, hx', rfl⟩ := mem_dawgNodes_iff.mp hw
    by_cases hxS : IsSubstr S x
    · obtain ⟨v, hv, hφv⟩ := hV.φ_surj (endPos S x) (mem_dawgNodes_iff.mpr ⟨x, hxS, rfl⟩)
      refine ⟨v, lt_of_lt_of_le hv hnum_ge, ?_⟩
      rw [hφ'_old v hv]
      exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hv) (Or.inr hno_split)).2.1
        x hxS hφv.symm).symm
    · have hpa_new : ¬ IsSubstr S (p ++ [a]) := by
        intro hpaS
        have hxs : x <:+ p ++ [a] :=
          ((isSubstr_extendChar_iff S_prev p a x).mp hx').resolve_left hxS
        rcases isSubstr_iff.mp hpaS with h0 | ⟨s, hs, hinf⟩
        · simp at h0
        · exact hxS (isSubstr_of_infix hs (hxs.isInfix.trans hinf))
      have hnew : hasNew = true := hnew_iff.mpr hpa_new
      refine ⟨d.numNodes, by simp [hnew] at hnum; omega, ?_⟩
      rw [hφ'_new]
      exact (new_substr_endPos hy_sub hy_suf hx' hxS).2.2.symm
  have htr_spec : ∀ u < d'.numNodes, ∀ b w,
      BTree.lookup b (d'.trans u) = some w ↔ w < d'.numNodes ∧ (φ' u, b, φ' w) ∈ dawgEdges S' := by
    intro u hu b w
    by_cases hu_old : u < d.numNodes
    · rw [htr_old u hu_old b]
      by_cases hcond : hasNew = true ∧ b = a ∧ endPos S p ⊆ φ u ∧ BTree.lookup a (d.trans u) = none
      · obtain ⟨hnew, rfl, hsub_p, hnone⟩ := hcond
        simp only [hnew, hsub_p, hnone, and_self, ↓reduceIte, Option.some.injEq]
        have hcur_lt : d.numNodes < d'.numNodes := by simp [hnew] at hnum; omega
        constructor
        · rintro rfl
          refine ⟨hcur_lt, mem_dawgEdges_extendChar_iff.mpr (Or.inr ⟨rfl, ?_⟩)⟩
          obtain ⟨x, hxS, hφu⟩ := mem_dawgNodes_iff.mp (hV.φ_mem u hu_old)
          have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hxS)
          have hLx_ep : endPos S (dawgLong S x) = φ u := hLx.2.trans hφu
          have hLx_suf : dawgLong S x <:+ p := by
            have hp_sub : IsSubstr S p := isSubstr_of_infix (by simp [S]) List.infix_rfl
            have hp_long : dawgLong S p = p := (obs_LPT hS_ne (by simp [S]) List.prefix_rfl).symm
            have hle : (dawgLong S x).length ≤ p.length := by
              obtain ⟨last, hlast, hφl⟩ := hV.φ_surj (endPos S p)
                (mem_dawgNodes_iff.mpr ⟨p, hp_sub, rfl⟩)
              have h1 := slink_mono_of_subset hS_ne hV hlast hu_old (hφl.symm ▸ hsub_p)
              rw [hV.len_eq last hlast, hV.len_eq u hu_old, hφl, ← hφu, dawgLongOf_endPos hp_sub,
                dawgLongOf_endPos hxS, hp_long] at h1
              exact h1
            exact suffix_of_endPos_subset_of_le hS_ne hp_sub (hLx_ep.symm ▸ hsub_p) hle
          have hnot_sub : ¬ IsSubstr S (dawgLong S x ++ [b]) :=
            (lookup_none_iff_not_substr_append hS_ne hV hu_old hLx.1 hLx_ep).mp hnone
          have hLx_ep' : endPos S' (dawgLong S x) = φ' u := by
            rw [hφ'_old u hu_old]
            exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u hu_old)
              (Or.inr hno_split)).2.1 _ hLx.1 hLx_ep
          exact ⟨dawgLong S x, hLx_suf, hnot_sub, hLx_ep', hφ'_new⟩
        · rintro ⟨hw_lt, he⟩
          rcases mem_dawgEdges_extendChar_iff.mp he with
              ⟨x, hxS, hxbS, hxe, _⟩ | ⟨_, _, _, _, _, hveq⟩
          · obtain ⟨u', hu', hφu'⟩ := hV.φ_surj (endPos S x) (mem_dawgNodes_iff.mpr ⟨x, hxS, rfl⟩)
            have h1 : φ' u' = φ' u := by
              rw [hφ'_old u' hu']
              exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u' hu')
                (Or.inr hno_split)).2.1 x hxS hφu'.symm).symm.trans hxe
            have hu_eq : u' = u := hφ'_inj u' (lt_of_lt_of_le hu' hnum_ge) u hu h1
            subst hu_eq
            exact absurd hxbS
              ((lookup_none_iff_not_substr_append hS_ne hV hu' hxS hφu'.symm).mp hnone)
          · exact hφ'_inj d.numNodes hcur_lt w hw_lt (hφ'_new.trans hveq.symm)
      · simp only [hcond, ↓reduceIte]
        constructor
        · intro hlk
          obtain ⟨hw_old, heS⟩ := (hV.trans_spec u hu_old b w).mp hlk
          obtain ⟨x, hxS, hxbS, h1, h2⟩ := mem_dawgEdges_iff.mp heS
          refine ⟨lt_of_lt_of_le hw_old hnum_ge,
            mem_dawgEdges_extendChar_iff.mpr (Or.inl ?_)⟩
          refine ⟨x, hxS, hxbS, ?_, ?_⟩
          · rw [hφ'_old u hu_old]
            exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u hu_old)
              (Or.inr hno_split)).2.1 x hxS h1
          · rw [hφ'_old w hw_old]
            exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem w hw_old)
              (Or.inr hno_split)).2.1 (x ++ [b]) hxbS h2
        · rintro ⟨hw_lt, he⟩
          rcases mem_dawgEdges_extendChar_iff.mp he with
              ⟨x, hxS, hxbS, hxe, hxbe⟩ | ⟨rfl, x, hx_suf, hxn, hxe, hveq⟩
          · obtain ⟨u', hu', hφu'⟩ := hV.φ_surj (endPos S x) (mem_dawgNodes_iff.mpr ⟨x, hxS, rfl⟩)
            have h1 : φ' u' = φ' u := by
              rw [hφ'_old u' hu']
              exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u' hu')
                (Or.inr hno_split)).2.1 x hxS hφu'.symm).symm.trans hxe
            have hu_eq : u' = u := hφ'_inj u' (lt_of_lt_of_le hu' hnum_ge) u hu h1
            subst hu_eq
            obtain ⟨w', hw', hφw'⟩ := hV.φ_surj (endPos S (x ++ [b]))
              (mem_dawgNodes_iff.mpr ⟨_, hxbS, rfl⟩)
            have h2 : φ' w' = φ' w := by
              rw [hφ'_old w' hw']
              exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem w' hw')
                (Or.inr hno_split)).2.1 (x ++ [b]) hxbS hφw'.symm).symm.trans hxbe
            have hw_eq : w' = w := hφ'_inj w' (lt_of_lt_of_le hw' hnum_ge) w hw_lt h2
            subst hw_eq
            exact (hV.trans_spec u' hu' b w').mpr ⟨hw',
              mem_dawgEdges_iff.mpr ⟨x, hxS, hxbS, hφu'.symm, hφw'.symm⟩⟩
          · obtain ⟨hxS⟩ : Nonempty (IsSubstr S x) :=
              ⟨isSubstr_of_infix (by simp [S]) hx_suf.isInfix⟩
            obtain ⟨u', hu', hφu'⟩ := hV.φ_surj (endPos S x) (mem_dawgNodes_iff.mpr ⟨x, hxS, rfl⟩)
            have h1 : φ' u' = φ' u := by
              rw [hφ'_old u' hu']
              exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u' hu')
                (Or.inr hno_split)).2.1 x hxS hφu'.symm).symm.trans hxe
            have hu_eq : u' = u := hφ'_inj u' (lt_of_lt_of_le hu' hnum_ge) u hu h1
            subst hu_eq
            have hpa_new : ¬ IsSubstr S (p ++ [b]) := by
              intro hpaS
              have hsuf_b : x ++ [b] <:+ p ++ [b] := by
                rcases hx_suf with ⟨pref, hp⟩; exact ⟨pref, by rw [← hp, List.append_assoc]⟩
              rcases isSubstr_iff.mp hpaS with h0 | ⟨s, hs, hinf⟩
              · simp at h0
              · exact hxn (isSubstr_of_infix hs (hsuf_b.isInfix.trans hinf))
            have hsub_p : endPos S p ⊆ φ u' := hφu'.symm ▸ endPos_subset_of_suffix hx_suf
            have hnone : BTree.lookup b (d.trans u') = none :=
              (lookup_none_iff_not_substr_append hS_ne hV hu' hxS hφu'.symm).mpr hxn
            exact absurd ⟨hnew_iff.mpr hpa_new, rfl, hsub_p, hnone⟩ hcond
    · obtain ⟨hnew, rfl⟩ := hnew_of_ge u hu hu_old
      rw [htr_new hnew, BTree.lookup_leaf]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ he
      rw [hφ'_new] at he
      exact not_mem_dawgEdges_of_singleton_endPos he
  have hV' : d'.ValidWith S' φ' := {
    numNodes_pos := lt_of_lt_of_le hV.numNodes_pos hnum_ge
    root_eq := by
      rw [hφ'_old 0 hV.numNodes_pos, hV.root_eq, endPos_extendChar]
      simp [hroot_sub, e_new, S]
    len_eq := fun v hv => by
      by_cases hlt : v < d.numNodes
      · rw [hlen_old v hlt, hlong_old v hlt]; exact hV.len_eq v hlt
      · obtain ⟨hnew, rfl⟩ := hnew_of_ge v hv hlt
        rw [hlen_new hnew, hφ'_new, (new_class_spec hy_sub hy_suf hy_max (hnew_iff.mp hnew)).2.2.1]
        simp
    φ_mem := hφ'_mem
    φ_inj := hφ'_inj
    φ_surj := hφ'_surj
    trans_wf := hwf'
    trans_spec := htr_spec
    slink_root := by rw [hsl_old 0 hV.numNodes_pos]; exact hV.slink_root
    slink_spec := fun v hv hv0 => by
      by_cases hlt : v < d.numNodes
      · obtain ⟨p0, hp0, hsl0, hφp0⟩ := hV.slink_spec v hlt hv0
        refine ⟨p0, lt_of_lt_of_le hp0 hnum_ge, by rw [hsl_old v hlt]; exact hsl0, ?_⟩
        rw [hφ'_old p0 hp0, hφ'_old v hlt, hφp0]
        have hφv0 : φ v ≠ endPos S [] := fun h =>
          hv0 (hV.φ_inj v hlt 0 hV.numNodes_pos (h.trans hV.root_eq.symm))
        exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hlt)
          (Or.inr hno_split)).2.2.2.2.1 hφv0 (Or.inr hno_split)).symm
      · obtain ⟨hnew, rfl⟩ := hnew_of_ge v hv hlt
        refine ⟨q, lt_of_lt_of_le hq hnum_ge, hsl_new hnew, ?_⟩
        rw [hφ'_old q hq, hφq, hφ'_new,
          (new_class_spec hy_sub hy_suf hy_max (hnew_iff.mp hnew)).2.2.2]
        simp [e_new, S]
    numEdges_eq := by
      rw [hsum_ed]
      exact ConcreteDAWG.sum_trans_size_eq_card_dawgEdges hφ'_inj hφ'_surj hwf' htr_spec
  }
  exact ⟨hV', hlong_old⟩

/-- Unified **split** validity theorem covering Subcases **A2** and **B2**:
`q` (`endPos S y`) splits into `q` (keeping strings `> |y|`) and `clone` (taking strings `≤ |y|`),
and optionally `cur = d.numNodes` is added when `pa ∉ Substr S` (`hasNew = true`, in which case
`clone = d.numNodes + 1`; otherwise `clone = d.numNodes`). -/
theorem validWith_extend_split {S_prev : List (List α)} {p y : List α} {a : α}
    {d d' : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)}
    (hV : d.ValidWith (S_prev ++ [p]) φ)
    (hy_sub : IsSubstr (S_prev ++ [p]) y) (hy_suf : y <:+ p ++ [a])
    (hy_max : ∀ z, IsSubstr (S_prev ++ [p]) z → z <:+ p ++ [a] → z.length ≤ y.length)
    {q uAnchor : ℕ} (hq : q < d.numNodes) (hφq : φ q = endPos (S_prev ++ [p]) y)
    (hsplit : y.length < (dawgLong (S_prev ++ [p]) y).length)
    (huA : uAnchor < d.numNodes)
    (huA_y : dawgLongOf (S_prev ++ [p]) (φ uAnchor) ++ [a] = y)
    (hasNew : Bool) (hnew_iff : hasNew = true ↔ ¬ IsSubstr (S_prev ++ [p]) (p ++ [a]))
    (clone : ℕ) (hclone_eq : clone = if hasNew then d.numNodes + 1 else d.numNodes)
    (hnum : d'.numNodes = clone + 1)
    (hlen_old : ∀ v < d.numNodes, d'.len v = d.len v)
    (hlen_new : hasNew = true → d'.len d.numNodes = p.length + 1)
    (hlen_clone : d'.len clone = y.length)
    (hsl_old : ∀ v < d.numNodes, v ≠ q → d'.slink v = d.slink v)
    (hsl_q : d'.slink q = some clone)
    (hsl_clone : d'.slink clone = d.slink q)
    (hsl_new : hasNew = true → d'.slink d.numNodes = some clone)
    (hwf' : ∀ v < d'.numNodes, BTree.IsWF 2 (d'.trans v))
    (htr_new : hasNew = true → d'.trans d.numNodes = .leaf)
    (htr_clone : ∀ b,
      BTree.lookup b (d'.trans clone) =
        if hasNew = true ∧ b = a ∧ endPos (S_prev ++ [p]) p ⊆ φ q ∧
            BTree.lookup a (d.trans q) = none then
          some d.numNodes
        else BTree.lookup b (d.trans q))
    (htr_old : ∀ u < d.numNodes, ∀ b,
      BTree.lookup b (d'.trans u) =
        if hasNew = true ∧ b = a ∧ endPos (S_prev ++ [p]) p ⊆ φ u ∧
            BTree.lookup a (d.trans u) = none then
          some d.numNodes
        else if b = a ∧ φ uAnchor ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q then
          some clone
        else BTree.lookup b (d.trans u))
    (hsum_ed : d'.numEdges = ∑ v ∈ Finset.range d'.numNodes, (d'.trans v).size) :
    let S' := S_prev ++ [p ++ [a]]
    let e_new := (S_prev.length, p.length + 1)
    let φ' : ℕ → Finset (ℕ × ℕ) := fun v =>
      if v < d.numNodes then
        if v ≠ q ∧ endPos (S_prev ++ [p]) y ⊆ φ v then insert e_new (φ v) else φ v
      else if v = clone then insert e_new (endPos (S_prev ++ [p]) y)
      else {e_new}
    d'.ValidWith S' φ' ∧
    (∀ v < d.numNodes, dawgLongOf S' (φ' v) = dawgLongOf (S_prev ++ [p]) (φ v)) := by
  intro S' e_new φ'
  set S := S_prev ++ [p]
  have hS_ne : S ≠ [] := by simp [S]
  have hS'_ne : S' ≠ [] := by simp [S']
  have hq_ne0 : q ≠ 0 := by
    intro h0; subst h0
    have hL0 : dawgLong S y = [] := by
      have h1 : endPos S y = endPos S [] := hφq.symm.trans hV.root_eq
      rw [dawgLong_congr h1, dawgLong_nil hS_ne]
    simp [hL0] at hsplit
  have hclone_ge : d.numNodes ≤ clone := by
    cases h : hasNew <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hclone_eq <;> omega
  have hnew_of_split : ∀ v, v < d'.numNodes → ¬ v < d.numNodes → v ≠ clone →
      hasNew = true ∧ v = d.numNodes := by
    intro v hv hlt hvc
    cases h : hasNew
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hclone_eq; omega
    · simp only [h, ↓reduceIte] at hclone_eq; exact ⟨rfl, by omega⟩
  have hφ'_old : ∀ v < d.numNodes,
      φ' v = if v ≠ q ∧ endPos S y ⊆ φ v then insert e_new (φ v) else φ v := by
    intro v hv; simp [φ', hv, S]
  have hφ'_q : φ' q = endPos S y := by simp [φ', hq, hφq]
  have hφ'_clone : φ' clone = insert e_new (endPos S y) := by
    have h1 : ¬ clone < d.numNodes := by omega
    simp [φ', h1, S]
  have hφ'_cur : hasNew = true → φ' d.numNodes = {e_new} := by
    intro hnew
    have hne : d.numNodes ≠ clone := by simp [hnew] at hclone_eq; omega
    simp [φ', hne]
  have hsp := split_class_spec hy_sub hy_suf hy_max hsplit
  have hlong_old : ∀ v < d.numNodes, dawgLongOf S' (φ' v) = dawgLongOf S (φ v) := by
    intro v hv
    by_cases hvq : v = q
    · subst v
      rw [hφ'_q, hφq, dawgLongOf_endPos hy_sub]
      exact hsp.2.2.1
    · have hφne : φ v ≠ endPos S y := fun h => hvq (hV.φ_inj v hv q hq (h.trans hφq.symm))
      rw [hφ'_old v hv]; simp only [hvq, ne_eq, not_false_eq_true, true_and]
      exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hv) (Or.inl hφne)).2.2.1
  have hφ'_mem : ∀ v < d'.numNodes, φ' v ∈ dawgNodes S' := by
    intro v hv
    by_cases hlt : v < d.numNodes
    · by_cases hvq : v = q
      · subst v; rw [hφ'_q]; exact hsp.1
      · have hφne : φ v ≠ endPos S y := fun h => hvq (hV.φ_inj v hlt q hq (h.trans hφq.symm))
        rw [hφ'_old v hlt]; simp only [hvq, ne_eq, not_false_eq_true, true_and]
        exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hlt) (Or.inl hφne)).1
    · by_cases hvc : v = clone
      · subst v; rw [hφ'_clone]; exact hsp.2.1
      · obtain ⟨hnew, rfl⟩ := hnew_of_split v hv hlt hvc
        rw [hφ'_cur hnew]
        exact (new_class_spec hy_sub hy_suf hy_max (hnew_iff.mp hnew)).1
  have hφ'_inj : ∀ u < d'.numNodes, ∀ v < d'.numNodes, φ' u = φ' v → u = v := by
    intro u hu v hv heq
    have her : ∀ x < d'.numNodes, (φ' x).erase e_new =
        if x < d.numNodes then φ x else if x = clone then endPos S y else ∅ := by
      intro x hx
      by_cases hlt : x < d.numNodes
      · rw [hφ'_old x hlt]; simp only [hlt, ↓reduceIte]
        obtain ⟨w, _, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem x hlt)
        have hnot : e_new ∉ φ x := hφw ▸ notMem_endPos_newPos S_prev p w
        split_ifs
        · exact Finset.erase_insert hnot
        · exact Finset.erase_eq_of_notMem hnot
      · by_cases hxc : x = clone
        · subst x; rw [hφ'_clone]; simp only [hlt, ↓reduceIte]
          exact Finset.erase_insert (notMem_endPos_newPos S_prev p y)
        · obtain ⟨hnew, rfl⟩ := hnew_of_split x hx hlt hxc
          rw [hφ'_cur hnew]; simp only [hlt, hxc, ↓reduceIte, Finset.erase_singleton]
    have hmem_e : ∀ x < d'.numNodes, e_new ∈ φ' x ↔
        (x < d.numNodes ∧ x ≠ q ∧ endPos S y ⊆ φ x) ∨ x = clone ∨
        (hasNew = true ∧ x = d.numNodes) := by
      intro x hx
      by_cases hlt : x < d.numNodes
      · rw [hφ'_old x hlt]
        obtain ⟨w, _, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem x hlt)
        have hnot : e_new ∉ φ x := hφw ▸ notMem_endPos_newPos S_prev p w
        have hne_c : x ≠ clone := by omega
        have hne_d : x ≠ d.numNodes := by omega
        split_ifs with hc
        · simp [hlt, hc.1, hc.2]
        · simp [hlt, hnot, hne_c, hne_d, hc]
      · by_cases hxc : x = clone
        · subst x; rw [hφ'_clone]; simp
        · obtain ⟨hnew, rfl⟩ := hnew_of_split x hx hlt hxc
          rw [hφ'_cur hnew]; simp [hnew]
    have her_eq := congrArg (fun s => Finset.erase s e_new) heq
    rw [her u hu, her v hv] at her_eq
    by_cases hu_old : u < d.numNodes <;> by_cases hv_old : v < d.numNodes
    · simp only [hu_old, hv_old, ↓reduceIte] at her_eq
      exact hV.φ_inj u hu_old v hv_old her_eq
    · by_cases hvc : v = clone
      · subst v
        simp only [hu_old, hv_old, ↓reduceIte] at her_eq
        have huq : u = q := hV.φ_inj u hu_old q hq (her_eq.trans hφq.symm)
        subst u
        have he_in : e_new ∈ φ' q := heq.symm ▸ (hmem_e clone hv).mpr (Or.inr (Or.inl rfl))
        have := (hmem_e q hu).mp he_in; omega
      · simp only [hu_old, hv_old, hvc, ↓reduceIte] at her_eq
        obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem u hu_old)
        exact absurd (hφw.trans her_eq) ((endPos_nonempty_iff hS_ne).mpr hw).ne_empty
    · by_cases huc : u = clone
      · subst u
        simp only [hu_old, hv_old, ↓reduceIte] at her_eq
        have hvq : v = q := hV.φ_inj v hv_old q hq (her_eq.symm.trans hφq.symm)
        subst v
        have he_in : e_new ∈ φ' q := heq ▸ (hmem_e clone hu).mpr (Or.inr (Or.inl rfl))
        have := (hmem_e q hv).mp he_in; omega
      · simp only [hu_old, hv_old, huc, ↓reduceIte] at her_eq
        obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv_old)
        exact absurd (hφw.trans her_eq.symm) ((endPos_nonempty_iff hS_ne).mpr hw).ne_empty
    · by_cases huc : u = clone <;> by_cases hvc : v = clone
      · omega
      · subst u
        simp only [hu_old, hv_old, hvc, ↓reduceIte] at her_eq
        exact absurd her_eq ((endPos_nonempty_iff hS_ne).mpr hy_sub).ne_empty
      · subst v
        simp only [hu_old, hv_old, huc, ↓reduceIte] at her_eq
        exact absurd her_eq.symm ((endPos_nonempty_iff hS_ne).mpr hy_sub).ne_empty
      · obtain ⟨_, rfl⟩ := hnew_of_split u hu hu_old huc
        obtain ⟨_, hveq⟩ := hnew_of_split v hv hv_old hvc
        exact hveq.symm
  have hφ'_surj : ∀ w ∈ dawgNodes S', ∃ v < d'.numNodes, φ' v = w := by
    intro w hw
    obtain ⟨x, hx', rfl⟩ := mem_dawgNodes_iff.mp hw
    by_cases hxS : IsSubstr S x
    · obtain ⟨v, hv, hφv⟩ := hV.φ_surj (endPos S x) (mem_dawgNodes_iff.mpr ⟨x, hxS, rfl⟩)
      by_cases hvq : v = q
      · subst v
        have hx_ep : endPos S x = endPos S y := hφv.symm.trans hφq
        by_cases hle : x.length ≤ y.length
        · have hxs : x <:+ p ++ [a] :=
            (suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hxS hx_ep).mpr hle
          refine ⟨clone, by omega, ?_⟩
          rw [hφ'_clone, endPos_extendChar]; simp [hxs, hx_ep, e_new, S]
        · have hns : ¬ x <:+ p ++ [a] := fun h =>
            hle ((suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hxS hx_ep).mp h)
          refine ⟨q, by omega, ?_⟩
          rw [hφ'_q, endPos_extendChar]; simp [hns, hx_ep, S]
      · have hφne : φ v ≠ endPos S y := fun h => hvq (hV.φ_inj v hv q hq (h.trans hφq.symm))
        refine ⟨v, by omega, ?_⟩
        rw [hφ'_old v hv]; simp only [hvq, ne_eq, not_false_eq_true, true_and]
        exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hv) (Or.inl hφne)).2.1
          x hxS hφv.symm).symm
    · have hpa_new : ¬ IsSubstr S (p ++ [a]) := by
        intro hpaS
        have hxs : x <:+ p ++ [a] :=
          ((isSubstr_extendChar_iff S_prev p a x).mp hx').resolve_left hxS
        rcases isSubstr_iff.mp hpaS with h0 | ⟨s, hs, hinf⟩
        · simp at h0
        · exact hxS (isSubstr_of_infix hs (hxs.isInfix.trans hinf))
      have hnew : hasNew = true := hnew_iff.mpr hpa_new
      refine ⟨d.numNodes, by simp [hnew] at hclone_eq; omega, ?_⟩
      rw [hφ'_cur hnew]
      exact (new_substr_endPos hy_sub hy_suf hx' hxS).2.2.symm
  -- Helper: when `(x, b, x ++ [b])` is an `S`-edge with `endPos S (x ++ [b]) = φ w`, when does
  -- `x ++ [b]` land in `clone` vs `w`? Precisely when `w = q ∧ b = a ∧ φ uAnchor ⊆ endPos S x`!
  have hedge_target : ∀ {u w : ℕ} {b : α} {x : List α},
      u < d.numNodes → w < d.numNodes → IsSubstr S x → IsSubstr S (x ++ [b]) →
      endPos S x = φ u → endPos S (x ++ [b]) = φ w →
      ((w = q ∧ b = a ∧ φ uAnchor ⊆ φ u) →
        (x ++ [b] <:+ p ++ [a] ∧ endPos S' (x ++ [b]) = φ' clone)) ∧
      (¬ (w = q ∧ b = a ∧ φ uAnchor ⊆ φ u) →
        endPos S' (x ++ [b]) = φ' w) := by
    intro u w b x hu hw hxS hxbS hxu hxw
    have hcl_iff : w = q → (x ++ [b] <:+ p ++ [a] ↔ b = a ∧ φ uAnchor ⊆ φ u) := by
      intro hwq; subst w
      have hxb_ep : endPos S (x ++ [b]) = endPos S y := hxw.trans hφq
      rw [suffix_pa_iff_suffix_y hy_suf hy_max hxbS]
      constructor
      · intro hxy
        rcases hxy with ⟨pref, hpref⟩
        rw [← huA_y, ← List.append_assoc] at hpref
        have hba : b = a := List.singleton_inj.mp (List.append_inj_right' hpref rfl)
        have hxuA : x <:+ dawgLongOf S (φ uAnchor) := ⟨pref, List.append_inj_left' hpref rfl⟩
        have hLuA_ep : endPos S (dawgLongOf S (φ uAnchor)) = φ uAnchor := by
          obtain ⟨z, hz, hφz⟩ := mem_dawgNodes_iff.mp (hV.φ_mem uAnchor huA)
          rw [← hφz, dawgLongOf_endPos hz]
          exact (mem_dawgClass_iff.mp (dawgLong_mem_class hz)).2
        exact ⟨hba, hxu ▸ hLuA_ep ▸ endPos_subset_of_suffix hxuA⟩
      · rintro ⟨rfl, hsub_uA⟩
        have hlen_le : x.length ≤ (dawgLongOf S (φ uAnchor)).length := by
          have h1 := slink_mono_of_subset hS_ne hV huA hu hsub_uA
          rw [hV.len_eq uAnchor huA, hV.len_eq u hu] at h1
          have h2 : x.length ≤ (dawgLongOf S (φ u)).length := by
            rw [← hxu, dawgLongOf_endPos hxS]; exact length_le_dawgLong hxS rfl
          omega
        have hxb_len : (x ++ [b]).length ≤ y.length := by
          have := congrArg List.length huA_y; simp at this ⊢; omega
        exact (suffix_pa_iff_suffix_y hy_suf hy_max hxbS).mp
          ((suffix_pa_iff_len_le_of_eq hy_sub hy_suf hy_max hxbS hxb_ep).mpr hxb_len)
    constructor
    · rintro ⟨rfl, rfl, hsub_uA⟩
      have hxs : x ++ [b] <:+ p ++ [b] := (hcl_iff rfl).mpr ⟨rfl, hsub_uA⟩
      exact ⟨hxs, by rw [endPos_extendChar]; simp [hxs, hxw, hφq, hφ'_clone, e_new, S]⟩
    · intro hnot
      by_cases hwq : w = q
      · subst w
        have hns : ¬ x ++ [b] <:+ p ++ [a] := fun h =>
          hnot ⟨rfl, (hcl_iff rfl).mp h⟩
        rw [endPos_extendChar]; simp [hns, hxw, hφq, hφ'_q, S]
      · have hφne : φ w ≠ endPos S y := fun h => hwq (hV.φ_inj w hw q hq (h.trans hφq.symm))
        rw [hφ'_old w hw]; simp only [hwq, ne_eq, not_false_eq_true, true_and]
        exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem w hw) (Or.inl hφne)).2.1
          (x ++ [b]) hxbS hxw
  -- Helper: any outgoing edge `(φ q, b, φ w)` in `DAWG(S)` has `w ≠ q` and `¬ endPos S y ⊆ φ w`.
  have hq_out_ne : ∀ {b : α} {w : ℕ}, BTree.lookup b (d.trans q) = some w →
      w < d.numNodes ∧ w ≠ q ∧ ¬ endPos S y ⊆ φ w := by
    intro b w hlk
    obtain ⟨hw, he⟩ := (hV.trans_spec q hq b w).mp hlk
    have hlt := dawgEdge_length_le he
    have hne : w ≠ q := fun h => by subst w; omega
    have hnsub : ¬ endPos S y ⊆ φ w := by
      intro hsub
      have hle := slink_mono_of_subset hS_ne hV hq hw (hφq.symm ▸ hsub)
      rw [hV.len_eq q hq, hV.len_eq w hw] at hle; omega
    exact ⟨hw, hne, hnsub⟩
  -- Helper: `endPos S' x = φ' u` for `u < d.numNodes` implies `IsSubstr S x ∧ endPos S x = φ u`.
  have hinvert_old : ∀ {u : ℕ} {x : List α}, u < d.numNodes → IsSubstr S' x →
      endPos S' x = φ' u → IsSubstr S x ∧ endPos S x = φ u := by
    intro u x hu _ hxe
    by_cases huq : u = q
    · subst u
      rw [hφ'_q] at hxe
      have her := erase_endPos_extendChar S_prev p a x
      rw [hxe, Finset.erase_eq_of_notMem (notMem_endPos_newPos S_prev p y)] at her
      have hxS : IsSubstr S x :=
        (endPos_nonempty_iff hS_ne).mp (her.symm ▸ (endPos_nonempty_iff hS_ne).mpr hy_sub)
      exact ⟨hxS, her.symm.trans hφq.symm⟩
    · have her := erase_endPos_extendChar S_prev p a x
      rw [hxe, hφ'_old u hu] at her
      obtain ⟨z, hz, hφz⟩ := mem_dawgNodes_iff.mp (hV.φ_mem u hu)
      have hnot : e_new ∉ φ u := hφz ▸ notMem_endPos_newPos S_prev p z
      have her' : endPos S x = φ u := by
        split_ifs at her
        · rw [Finset.erase_insert hnot] at her; exact her.symm
        · rw [Finset.erase_eq_of_notMem hnot] at her; exact her.symm
      exact ⟨(endPos_nonempty_iff hS_ne).mp
        (her'.symm ▸ hφz ▸ (endPos_nonempty_iff hS_ne).mpr hz), her'⟩
  -- Now prove `trans_spec`!
  have htr_spec : ∀ u < d'.numNodes, ∀ b w,
      BTree.lookup b (d'.trans u) = some w ↔ w < d'.numNodes ∧ (φ' u, b, φ' w) ∈ dawgEdges S' := by
    intro u hu b w
    by_cases hu_old : u < d.numNodes
    · rw [htr_old u hu_old b]
      by_cases hcond1 : hasNew = true ∧ b = a ∧ endPos S p ⊆ φ u ∧ BTree.lookup a (d.trans u) = none
      · obtain ⟨hnew, rfl, hsub_p, hnone⟩ := hcond1
        simp only [hnew, hsub_p, hnone, and_self, ↓reduceIte, Option.some.injEq]
        have hcur_lt : d.numNodes < d'.numNodes := by simp [hnew] at hclone_eq; omega
        constructor
        · rintro rfl
          refine ⟨hcur_lt, mem_dawgEdges_extendChar_iff.mpr (Or.inr ⟨rfl, ?_⟩)⟩
          obtain ⟨x, hxS, hφu⟩ := mem_dawgNodes_iff.mp (hV.φ_mem u hu_old)
          have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hxS)
          have hLx_ep : endPos S (dawgLong S x) = φ u := hLx.2.trans hφu
          have hLx_suf : dawgLong S x <:+ p := by
            have hp_sub : IsSubstr S p := isSubstr_of_infix (by simp [S]) List.infix_rfl
            have hp_long : dawgLong S p = p := (obs_LPT hS_ne (by simp [S]) List.prefix_rfl).symm
            obtain ⟨last, hlast, hφl⟩ := hV.φ_surj (endPos S p)
              (mem_dawgNodes_iff.mpr ⟨p, hp_sub, rfl⟩)
            have h1 := slink_mono_of_subset hS_ne hV hlast hu_old (hφl.symm ▸ hsub_p)
            rw [hV.len_eq last hlast, hV.len_eq u hu_old, hφl, ← hφu, dawgLongOf_endPos hp_sub,
              dawgLongOf_endPos hxS, hp_long] at h1
            exact suffix_of_endPos_subset_of_le hS_ne hp_sub (hLx_ep.symm ▸ hsub_p) h1
          have hnot_sub : ¬ IsSubstr S (dawgLong S x ++ [b]) :=
            (lookup_none_iff_not_substr_append hS_ne hV hu_old hLx.1 hLx_ep).mp hnone
          have hLx_ep' : endPos S' (dawgLong S x) = φ' u := by
            by_cases huq : u = q
            · subst u
              have hLy_eq : dawgLong S x = dawgLong S y := dawgLong_congr (hφu.trans hφq)
              have hns : ¬ dawgLong S y <:+ p ++ [b] := fun h => by
                have := hy_max _ (mem_dawgClass_iff.mp (dawgLong_mem_class hy_sub)).1 h
                dsimp only [S] at hsplit this; omega
              rw [hLy_eq, hφ'_q, endPos_extendChar]
              simp only [hns, ↓reduceIte]
              exact (mem_dawgClass_iff.mp (dawgLong_mem_class hy_sub)).2
            · have hφne : φ u ≠ endPos S y :=
                fun h => huq (hV.φ_inj u hu_old q hq (h.trans hφq.symm))
              rw [hφ'_old u hu_old]; simp only [huq, ne_eq, not_false_eq_true, true_and]
              exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u hu_old) (Or.inl hφne)).2.1
                _ hLx.1 hLx_ep
          exact ⟨dawgLong S x, hLx_suf, hnot_sub, hLx_ep', hφ'_cur hnew⟩
        · rintro ⟨hw_lt, he⟩
          rcases mem_dawgEdges_extendChar_iff.mp he with
              ⟨x, hxS, hxbS, hxe, _⟩ | ⟨_, _, _, _, _, hveq⟩
          · obtain ⟨_, hxu⟩ := hinvert_old hu_old
              ((isSubstr_extendChar_iff S_prev p b x).mpr (Or.inl hxS)) hxe
            exact absurd hxbS ((lookup_none_iff_not_substr_append hS_ne hV hu_old hxS hxu).mp hnone)
          · exact hφ'_inj d.numNodes hcur_lt w hw_lt ((hφ'_cur hnew).trans hveq.symm)
      · simp only [hcond1, ↓reduceIte]
        by_cases hcond2 : b = a ∧ φ uAnchor ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q
        · obtain ⟨rfl, hsub_uA, hlk_q⟩ := hcond2
          simp only [hsub_uA, hlk_q, and_self, ↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨by omega, mem_dawgEdges_extendChar_iff.mpr (Or.inl ?_)⟩
            obtain ⟨_, heS⟩ := (hV.trans_spec u hu_old b q).mp hlk_q
            obtain ⟨x, hxS, hxbS, hxu, hxq⟩ := mem_dawgEdges_iff.mp heS
            have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hxS)
            have hLxb_ep : endPos S (dawgLong S x ++ [b]) = φ q :=
              (endPos_append_singleton_eq hLx.2 b).trans hxq
            have hLxb_sub : IsSubstr S (dawgLong S x ++ [b]) :=
              (endPos_nonempty_iff hS_ne).mp
                (hLxb_ep.symm ▸ hxq ▸ (endPos_nonempty_iff hS_ne).mpr hxbS)
            have hu_ne_q : u ≠ q := by
              intro h; subst u
              have h1 := dawgEdge_length_le heS; omega
            have hφne : φ u ≠ endPos S y :=
              fun h => hu_ne_q (hV.φ_inj u hu_old q hq (h.trans hφq.symm))
            have hxe' : endPos S' (dawgLong S x) = φ' u := by
              rw [hφ'_old u hu_old]; simp only [hu_ne_q, ne_eq, not_false_eq_true, true_and]
              exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u hu_old) (Or.inl hφne)).2.1
                _ hLx.1 (hLx.2.trans hxu)
            have hte' := (hedge_target hu_old hq hLx.1 hLxb_sub (hLx.2.trans hxu) hLxb_ep).1
              ⟨rfl, rfl, hsub_uA⟩
            exact ⟨dawgLong S x, hLx.1, hLxb_sub, hxe', hte'.2⟩
          · rintro ⟨hw_lt, he⟩
            rcases mem_dawgEdges_extendChar_iff.mp he with
                ⟨x, hxS, hxbS, hxe, hxbe⟩ | ⟨_, x, hx_suf, hxn, hxe, _⟩
            · obtain ⟨_, hxu⟩ := hinvert_old hu_old
                ((isSubstr_extendChar_iff S_prev p b x).mpr (Or.inl hxS)) hxe
              obtain ⟨_, _, hxq⟩ := lookup_some_endPos hS_ne hV hu_old hlk_q hxu
              have hte' := (hedge_target hu_old hq hxS hxbS hxu hxq).1 ⟨rfl, rfl, hsub_uA⟩
              exact hφ'_inj clone (by omega) w hw_lt (hte'.2.symm.trans hxbe)
            · have hxS : IsSubstr S x := isSubstr_of_infix (by simp [S]) hx_suf.isInfix
              obtain ⟨_, hxu⟩ := hinvert_old hu_old
                ((isSubstr_extendChar_iff S_prev p b x).mpr (Or.inl hxS)) hxe
              exact absurd (lookup_some_endPos hS_ne hV hu_old hlk_q hxu).2.1 hxn
        · simp only [hcond2, ↓reduceIte]
          constructor
          · intro hlk
            obtain ⟨hw_old, heS⟩ := (hV.trans_spec u hu_old b w).mp hlk
            obtain ⟨x, hxS, hxbS, hxu, hxw⟩ := mem_dawgEdges_iff.mp heS
            have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hxS)
            have hLx_ep : endPos S (dawgLong S x) = φ u := hLx.2.trans hxu
            have hLxb_ep : endPos S (dawgLong S x ++ [b]) = φ w :=
              (endPos_append_singleton_eq hLx.2 b).trans hxw
            have hLxb_sub : IsSubstr S (dawgLong S x ++ [b]) :=
              (endPos_nonempty_iff hS_ne).mp
                (hLxb_ep.symm ▸ hxw ▸ (endPos_nonempty_iff hS_ne).mpr hxbS)
            have hxe' : endPos S' (dawgLong S x) = φ' u := by
              by_cases huq : u = q
              · subst u
                have hLy_eq : dawgLong S x = dawgLong S y := dawgLong_congr (hxu.trans hφq)
                have hns : ¬ dawgLong S y <:+ p ++ [a] := fun h => by
                  have := hy_max _ (mem_dawgClass_iff.mp (dawgLong_mem_class hy_sub)).1 h
                  dsimp only [S] at hsplit this; omega
                rw [hLy_eq, hφ'_q, endPos_extendChar]
                simp only [hns, ↓reduceIte]
                exact (mem_dawgClass_iff.mp (dawgLong_mem_class hy_sub)).2
              · have hφne : φ u ≠ endPos S y :=
                  fun h => huq (hV.φ_inj u hu_old q hq (h.trans hφq.symm))
                rw [hφ'_old u hu_old]; simp only [huq, ne_eq, not_false_eq_true, true_and]
                exact (unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem u hu_old)
                  (Or.inl hφne)).2.1 _ hLx.1 hLx_ep
            have hnot_cl : ¬ (w = q ∧ b = a ∧ φ uAnchor ⊆ φ u) := by
              rintro ⟨rfl, rfl, hsub_uA⟩; exact hcond2 ⟨rfl, hsub_uA, hlk⟩
            have hte' := (hedge_target hu_old hw_old hLx.1 hLxb_sub hLx_ep hLxb_ep).2 hnot_cl
            exact ⟨by omega,
              mem_dawgEdges_extendChar_iff.mpr (Or.inl ⟨_, hLx.1, hLxb_sub, hxe', hte'⟩)⟩
          · rintro ⟨hw_lt, he⟩
            rcases mem_dawgEdges_extendChar_iff.mp he with
                ⟨x, hxS, hxbS, hxe, hxbe⟩ | ⟨rfl, x, hx_suf, hxn, hxe, _⟩
            · obtain ⟨_, hxu⟩ := hinvert_old hu_old
                ((isSubstr_extendChar_iff S_prev p a x).mpr (Or.inl hxS)) hxe
              obtain ⟨w', hw', hφw'⟩ := hV.φ_surj (endPos S (x ++ [b]))
                (mem_dawgNodes_iff.mpr ⟨_, hxbS, rfl⟩)
              have hlk' : BTree.lookup b (d.trans u) = some w' :=
                (hV.trans_spec u hu_old b w').mpr ⟨hw',
                  mem_dawgEdges_iff.mpr ⟨x, hxS, hxbS, hxu, hφw'.symm⟩⟩
              have hnot_cl : ¬ (w' = q ∧ b = a ∧ φ uAnchor ⊆ φ u) := by
                rintro ⟨rfl, rfl, hsub_uA⟩; exact hcond2 ⟨rfl, hsub_uA, hlk'⟩
              have hte' := (hedge_target hu_old hw' hxS hxbS hxu hφw'.symm).2 hnot_cl
              have hw_eq : w' = w := hφ'_inj w' (by omega) w hw_lt (hte'.symm.trans hxbe)
              exact hw_eq ▸ hlk'
            · have hxS : IsSubstr S x := isSubstr_of_infix (by simp [S]) hx_suf.isInfix
              obtain ⟨_, hxu⟩ := hinvert_old hu_old
                ((isSubstr_extendChar_iff S_prev p b x).mpr (Or.inl hxS)) hxe
              have hpa_new : ¬ IsSubstr S (p ++ [b]) := by
                intro hpaS
                have hsuf_b : x ++ [b] <:+ p ++ [b] := by
                  rcases hx_suf with ⟨pref, hp⟩; exact ⟨pref, by rw [← hp, List.append_assoc]⟩
                rcases isSubstr_iff.mp hpaS with h0 | ⟨s, hs, hinf⟩
                · simp at h0
                · exact hxn (isSubstr_of_infix hs (hsuf_b.isInfix.trans hinf))
              have hsub_p : endPos S p ⊆ φ u := hxu ▸ endPos_subset_of_suffix hx_suf
              have hnone : BTree.lookup b (d.trans u) = none :=
                (lookup_none_iff_not_substr_append hS_ne hV hu_old hxS hxu).mpr hxn
              exact absurd ⟨hnew_iff.mpr hpa_new, rfl, hsub_p, hnone⟩ hcond1
    · by_cases huc : u = clone
      · subst u
        rw [htr_clone b]
        by_cases hcond_cl : hasNew = true ∧ b = a ∧ endPos S p ⊆ φ q ∧
            BTree.lookup a (d.trans q) = none
        · obtain ⟨hnew, rfl, hsub_p, hnone⟩ := hcond_cl
          simp only [hnew, hsub_p, hnone, and_self, ↓reduceIte, Option.some.injEq]
          have hcur_lt : d.numNodes < d'.numNodes := by simp [hnew] at hclone_eq; omega
          constructor
          · rintro rfl
            refine ⟨hcur_lt, mem_dawgEdges_extendChar_iff.mpr (Or.inr ⟨rfl, ?_⟩)⟩
            have hp_sub : IsSubstr S p := isSubstr_of_infix (by simp [S]) List.infix_rfl
            obtain ⟨last, hlast, hφl⟩ := hV.φ_surj (endPos S p)
              (mem_dawgNodes_iff.mpr ⟨p, hp_sub, rfl⟩)
            have hLy_suf_p : dawgLongOf S (φ q) <:+ p :=
              (last_subset_iff_suffix_p hV hlast hq hφl).mp (hφl.symm ▸ hsub_p)
            have hLy_cls := mem_dawgClass_iff.mp (dawgLong_mem_class (S := S) hy_sub)
            have hy_suf_Ly : y <:+ dawgLong S y :=
              suffix_of_endPos_subset_of_le hS_ne hLy_cls.1 (by rw [hLy_cls.2])
                (Nat.le_of_lt hsplit)
            have hy_suf_p : y <:+ p := by
              rw [hφq, dawgLongOf_endPos hy_sub] at hLy_suf_p
              exact hy_suf_Ly.trans hLy_suf_p
            have hnot_sub : ¬ IsSubstr S (y ++ [b]) :=
              (lookup_none_iff_not_substr_append hS_ne hV hq hy_sub hφq.symm).mp hnone
            have hy_ep' : endPos S' y = φ' clone := by
              rw [hφ'_clone, show S' = S_prev ++ [p ++ [b]] from rfl, endPos_extendChar]
              simp only [hy_suf, ↓reduceIte]; rfl
            exact ⟨y, hy_suf_p, hnot_sub, hy_ep', hφ'_cur hnew⟩
          · rintro ⟨hw_lt, he⟩
            rcases mem_dawgEdges_extendChar_iff.mp he with
                ⟨x, hxS, hxbS, hxe, _⟩ | ⟨_, _, _, _, _, hveq⟩
            · have hx_ep : endPos S x = φ q := by
                have h1 := erase_endPos_extendChar S_prev p b x
                rw [hxe, hφ'_clone, Finset.erase_insert (notMem_endPos_newPos S_prev p y)] at h1
                exact h1.symm.trans hφq.symm
              exact absurd hxbS
                ((lookup_none_iff_not_substr_append hS_ne hV hq hxS hx_ep).mp hnone)
            · exact hφ'_inj d.numNodes hcur_lt w hw_lt ((hφ'_cur hnew).trans hveq.symm)
        · simp only [hcond_cl, ↓reduceIte]
          constructor
          · intro hlk
            obtain ⟨hw_old, hne_q, _⟩ := hq_out_ne hlk
            have hyb_sub : IsSubstr S (y ++ [b]) :=
              (lookup_some_endPos hS_ne hV hq hlk hφq.symm).2.1
            have hyb_ep : endPos S (y ++ [b]) = φ w :=
              (lookup_some_endPos hS_ne hV hq hlk hφq.symm).2.2
            have hy_ep' : endPos S' y = φ' clone := by
              rw [hφ'_clone, show S' = S_prev ++ [p ++ [a]] from rfl, endPos_extendChar]
              simp only [hy_suf, ↓reduceIte]; rfl
            have hnot_cl : ¬ (w = q ∧ b = a ∧ φ uAnchor ⊆ φ q) := fun h => hne_q h.1
            have hte' := (hedge_target hq hw_old hy_sub hyb_sub hφq.symm hyb_ep).2 hnot_cl
            exact ⟨by omega,
              mem_dawgEdges_extendChar_iff.mpr (Or.inl ⟨y, hy_sub, hyb_sub, hy_ep', hte'⟩)⟩
          · rintro ⟨hw_lt, he⟩
            rcases mem_dawgEdges_extendChar_iff.mp he with
                ⟨x, hxS, hxbS, hxe, hxbe⟩ | ⟨rfl, x, hx_suf, hxn, hxe, _⟩
            · have hx_ep : endPos S x = φ q := by
                have h1 := erase_endPos_extendChar S_prev p a x
                rw [hxe, hφ'_clone, Finset.erase_insert (notMem_endPos_newPos S_prev p y)] at h1
                exact h1.symm.trans hφq.symm
              obtain ⟨w', hw', hφw'⟩ := hV.φ_surj (endPos S (x ++ [b]))
                (mem_dawgNodes_iff.mpr ⟨_, hxbS, rfl⟩)
              have hlk' : BTree.lookup b (d.trans q) = some w' :=
                (hV.trans_spec q hq b w').mpr ⟨hw',
                  mem_dawgEdges_iff.mpr ⟨x, hxS, hxbS, hx_ep, hφw'.symm⟩⟩
              have hne_q : w' ≠ q := (hq_out_ne hlk').2.1
              have hte' := (hedge_target hq hw' hxS hxbS hx_ep hφw'.symm).2 (fun h => hne_q h.1)
              have hw_eq : w' = w := hφ'_inj w' (by omega) w hw_lt (hte'.symm.trans hxbe)
              exact hw_eq ▸ hlk'
            · have hxS : IsSubstr S x := isSubstr_of_infix (by simp [S]) hx_suf.isInfix
              have hx_ep : endPos S x = φ q := by
                have h1 := erase_endPos_extendChar S_prev p b x
                rw [hxe, hφ'_clone, Finset.erase_insert (notMem_endPos_newPos S_prev p y)] at h1
                exact h1.symm.trans hφq.symm
              have hpa_new : ¬ IsSubstr S (p ++ [b]) := by
                intro hpaS
                have hsuf_b : x ++ [b] <:+ p ++ [b] := by
                  rcases hx_suf with ⟨pref, hp⟩; exact ⟨pref, by rw [← hp, List.append_assoc]⟩
                rcases isSubstr_iff.mp hpaS with h0 | ⟨s, hs, hinf⟩
                · simp at h0
                · exact hxn (isSubstr_of_infix hs (hsuf_b.isInfix.trans hinf))
              have hsub_p : endPos S p ⊆ φ q := hx_ep ▸ endPos_subset_of_suffix hx_suf
              have hnone : BTree.lookup b (d.trans q) = none :=
                (lookup_none_iff_not_substr_append hS_ne hV hq hxS hx_ep).mpr hxn
              exact absurd ⟨hnew_iff.mpr hpa_new, rfl, hsub_p, hnone⟩ hcond_cl
      · obtain ⟨hnew, rfl⟩ := hnew_of_split u hu hu_old huc
        rw [htr_new hnew, BTree.lookup_leaf]
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ he
        rw [hφ'_cur hnew] at he
        exact not_mem_dawgEdges_of_singleton_endPos he
  have hV' : d'.ValidWith S' φ' := {
    numNodes_pos := by omega
    root_eq := by
      have hroot_sub : endPos S y ⊆ endPos S [] := endPos_subset_of_suffix List.nil_suffix
      rw [hφ'_old 0 hV.numNodes_pos, hV.root_eq]
      simp only [hq_ne0.symm, ne_eq, not_false_eq_true, hroot_sub, and_self, ↓reduceIte]
      rw [show S' = S_prev ++ [p ++ [a]] from rfl, endPos_extendChar]
      simp only [List.nil_suffix, ↓reduceIte]; rfl
    len_eq := fun v hv => by
      by_cases hlt : v < d.numNodes
      · rw [hlen_old v hlt, hlong_old v hlt]; exact hV.len_eq v hlt
      · by_cases hvc : v = clone
        · subst v; rw [hlen_clone, hφ'_clone, hsp.2.2.2.1]
        · obtain ⟨hnew, rfl⟩ := hnew_of_split v hv hlt hvc
          rw [hlen_new hnew, hφ'_cur hnew,
            (new_class_spec hy_sub hy_suf hy_max (hnew_iff.mp hnew)).2.2.1]; simp
    φ_mem := hφ'_mem
    φ_inj := hφ'_inj
    φ_surj := hφ'_surj
    trans_wf := hwf'
    trans_spec := htr_spec
    slink_root := by rw [hsl_old 0 hV.numNodes_pos hq_ne0.symm]; exact hV.slink_root
    slink_spec := fun v hv hv0 => by
      by_cases hlt : v < d.numNodes
      · by_cases hvq : v = q
        · subst v
          refine ⟨clone, by omega, hsl_q, ?_⟩
          rw [hφ'_clone, hφ'_q]; exact hsp.2.2.2.2.1.symm
        · obtain ⟨p0, hp0, hsl0, hφp0⟩ := hV.slink_spec v hlt hv0
          refine ⟨p0, by omega, by rw [hsl_old v hlt hvq]; exact hsl0, ?_⟩
          have hφne : φ v ≠ endPos S y := fun h => hvq (hV.φ_inj v hlt q hq (h.trans hφq.symm))
          have hφv0 : φ v ≠ endPos S [] := fun h =>
            hv0 (hV.φ_inj v hlt 0 hV.numNodes_pos (h.trans hV.root_eq.symm))
          rw [hφ'_old v hlt]; simp only [hvq, ne_eq, not_false_eq_true, true_and]
          by_cases hp0q : p0 = q
          · subst p0
            rw [hφ'_q]
            have hsl_eq : dawgSlink S (φ v) = endPos S y := hφp0.symm.trans hφq
            exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hlt)
              (Or.inl hφne)).2.2.2.2.2 hφv0 hsl_eq hsplit).symm
          · have hφp_ne : dawgSlink S (φ v) ≠ endPos S y := fun h =>
              hp0q (hV.φ_inj p0 hp0 q hq (hφp0.trans (h.trans hφq.symm)))
            rw [hφ'_old p0 hp0]; simp only [hp0q, ne_eq, not_false_eq_true, true_and, hφp0]
            exact ((unsplit_class_spec hy_sub hy_suf hy_max (hV.φ_mem v hlt)
              (Or.inl hφne)).2.2.2.2.1 hφv0 (Or.inl hφp_ne)).symm
      · by_cases hvc : v = clone
        · subst v
          obtain ⟨p0, hp0, hsl0, hφp0⟩ := hV.slink_spec q hq hq_ne0
          have hp0_ne_q : p0 ≠ q := fun h => by
            subst p0; have := (hV.slink_len_lt hS_ne hq hsl0).2; omega
          have hsub_y : endPos S y ⊆ dawgSlink S (endPos S y) :=
            hφq ▸ subset_dawgSlink (hV.φ_mem q hq)
          refine ⟨p0, by omega, by rw [hsl_clone]; exact hsl0, ?_⟩
          rw [hφ'_old p0 hp0, hφ'_clone, hφp0, hφq]
          simp only [hp0_ne_q, ne_eq, not_false_eq_true, hsub_y, and_self, ↓reduceIte]
          exact hsp.2.2.2.2.2.symm
        · obtain ⟨hnew, rfl⟩ := hnew_of_split v hv hlt hvc
          refine ⟨clone, by omega, hsl_new hnew, ?_⟩
          rw [hφ'_clone, hφ'_cur hnew,
            (new_class_spec hy_sub hy_suf hy_max (hnew_iff.mp hnew)).2.2.2]
    numEdges_eq := by
      rw [hsum_ed]
      exact ConcreteDAWG.sum_trans_size_eq_card_dawgEdges hφ'_inj hφ'_surj hwf' htr_spec
  }
  exact ⟨hV', hlong_old⟩

end ExtendCharSpec

end Papers.arxiv_2407_17814


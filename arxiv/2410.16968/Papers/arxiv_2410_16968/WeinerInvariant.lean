module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16968.Algorithm

import Mathlib.Tactic.Linarith

/-!
# Truncated Weiner Suffix-Tree Invariant and Hard-Link Walk

Defines `truncLabel` and `WFTruncState`, proves initialization (`wfTruncState_init`), compressed
trie prefix-uniqueness (`child_of_strict_prefix`), and the upward Weiner hard-link scan
specification (`walkUpHardLink_spec`) for Theorem `\label{t:compute_rand}` in Section 2 of
Shay Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`,
`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Truncated path labels and vector helpers**: `truncLabel`, `truncLabel_def`,
  `length_truncLabel`, `getElem_truncLabel`, `truncLabel_zero`, `take_truncLabel_of_le`,
  `suffixCharAt_push_of_le`, `truncLabel_push_of_le`, `suffixCharAt_push_zero`,
  `suffixCharAt_push_succ`, `truncLabel_push_succ`.
- **Well-formedness invariant and ancestor walk**: `WFTruncState`, `wfTruncState_init`,
  `wf_depth_le_min`, `wf_lastLeaf_depth`, `child_of_strict_prefix`, `walkUpHardLink_spec`.

## Source correspondence

Corresponds to the truncated suffix-tree invariant and upward hard-link search in the proof of
Theorem `\label{t:compute_rand}` (Section 2, lines 199–235) of
`arxiv.tex` (`arXiv:2410.16968v2`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2410_16968

section TruncLabelAndVectors

/-- Truncated reversed-prefix suffix label of length `D` starting at prefix position `pos` in
`chars`, over $\mathrm{Fin}\ \sigma \oplus \{\$\}$. -/
def truncLabel {σ : ℕ} (chars : Array (Fin σ)) (pos D : ℕ) : List (Fin (σ + 1)) :=
  List.ofFn (fun i : Fin D ↦ suffixCharAt chars pos i.1)

/-- Definitional unfolding of `truncLabel`. -/
theorem truncLabel_def {σ : ℕ} (chars : Array (Fin σ)) (pos D : ℕ) :
    truncLabel chars pos D = List.ofFn (fun i : Fin D ↦ suffixCharAt chars pos i.1) := by
  rfl

/-- Length of `truncLabel chars pos D` equals `D`. -/
@[simp]
theorem length_truncLabel {σ : ℕ} (chars : Array (Fin σ)) (pos D : ℕ) :
    (truncLabel chars pos D).length = D := by
  simp [truncLabel]

/-- Indexing into `truncLabel chars pos D`. -/
@[simp]
theorem getElem_truncLabel {σ : ℕ} (chars : Array (Fin σ)) (pos D i : ℕ)
    (hi : i < (truncLabel chars pos D).length) :
    (truncLabel chars pos D)[i] = suffixCharAt chars pos i := by
  simp [truncLabel]

/-- Empty `truncLabel` at length `0`. -/
@[simp]
theorem truncLabel_zero {σ : ℕ} (chars : Array (Fin σ)) (pos : ℕ) :
    truncLabel chars pos 0 = [] := by
  simp [truncLabel]

/-- Taking a prefix of length `d ≤ D` of `truncLabel chars pos D` gives `truncLabel chars pos d`. -/
theorem take_truncLabel_of_le {σ : ℕ} (chars : Array (Fin σ)) (pos : ℕ) {d D : ℕ} (h : d ≤ D) :
    (truncLabel chars pos D).take d = truncLabel chars pos d := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp

/-- Appending `a` to `chars` preserves `suffixCharAt chars pos d` for all `pos ≤ chars.size`. -/
theorem suffixCharAt_push_of_le {σ : ℕ} (chars : Array (Fin σ)) (a : Fin σ) {pos : ℕ}
    (hpos : pos ≤ chars.size) (d : ℕ) :
    suffixCharAt (chars.push a) pos d = suffixCharAt chars pos d := by
  by_cases hd : d < pos
  · rw [suffixCharAt_eq_of_lt_le (chars.push a) hd (by simp; omega),
      suffixCharAt_eq_of_lt_le chars hd hpos]
    congr 1
    exact Array.getElem_push_lt (by omega)
  · rw [suffixCharAt_eq_last_of_le _ (by omega), suffixCharAt_eq_last_of_le _ (by omega)]

/-- Appending `a` to `chars` preserves `truncLabel chars pos D` for all `pos ≤ chars.size`. -/
theorem truncLabel_push_of_le {σ : ℕ} (chars : Array (Fin σ)) (a : Fin σ) {pos : ℕ}
    (hpos : pos ≤ chars.size) (D : ℕ) :
    truncLabel (chars.push a) pos D = truncLabel chars pos D := by
  apply List.ext_getElem (by simp)
  intro i _ _; simp [suffixCharAt_push_of_le chars a hpos i]

/-- First character of the longest suffix after pushing `a` is `a.castSucc`. -/
theorem suffixCharAt_push_zero {σ : ℕ} (chars : Array (Fin σ)) (a : Fin σ) :
    suffixCharAt (chars.push a) (chars.size + 1) 0 = a.castSucc := by
  rw [suffixCharAt_eq_of_lt_le (chars.push a) (by omega) (by simp)]
  simp

/-- Shifted character `d + 1` of the longest suffix after pushing `a`. -/
theorem suffixCharAt_push_succ {σ : ℕ} (chars : Array (Fin σ)) (a : Fin σ) (d : ℕ) :
    suffixCharAt (chars.push a) (chars.size + 1) (d + 1) =
      suffixCharAt chars chars.size d := by
  by_cases hd : d < chars.size
  · rw [suffixCharAt_eq_of_lt_le (chars.push a) (by omega) (by simp),
      suffixCharAt_eq_of_lt_le chars hd le_rfl]
    have hidx : chars.size + 1 - 1 - (d + 1) = chars.size - 1 - d := by omega
    congr 1
    simp only [hidx]
    exact Array.getElem_push_lt (by omega)
  · rw [suffixCharAt_eq_last_of_le _ (by omega), suffixCharAt_eq_last_of_le _ (by omega)]

/-- Pushing `a` prepends `a.castSucc` to the longest reversed-prefix suffix label. -/
theorem truncLabel_push_succ {σ : ℕ} (chars : Array (Fin σ)) (a : Fin σ) (D : ℕ) :
    truncLabel (chars.push a) (chars.size + 1) (D + 1) =
      a.castSucc :: truncLabel chars chars.size D := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero => simp [suffixCharAt_push_zero]
    | succ d => simp [suffixCharAt_push_succ]

private lemma vector_get_replicate {α : Type*} {n : ℕ} (x : α) (i : Fin n) :
    (Vector.replicate n x).get i = x := by
  simp [Vector.get]

private lemma vector_get_set_same {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x).get i = x := by
  simp only [Vector.get, Vector.set]; dsimp only [Fin.cast]; simp

private lemma vector_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (x : α)
    (h : i ≠ j) :
    (v.set i x).get j = v.get j := by
  have hval : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
  simp only [Vector.get, Vector.set]; dsimp only [Fin.cast]; simp [hval]

private lemma vector_ext_get {α : Type*} {n : ℕ} {v₁ v₂ : Vector α n}
    (h : ∀ i : Fin n, v₁.get i = v₂.get i) : v₁ = v₂ := by
  ext i hi
  exact h ⟨i, hi⟩

end TruncLabelAndVectors

section WFInvariantAndWalkUp

/-- Well-formedness invariant of the truncated Weiner suffix-tree state `st` for parameter `k`:
captures root and parent-child pointer consistency, compressed-trie path-label prefix structure,
completeness over all truncated suffixes of `st.chars`, `lastLeaf` tracking of the longest suffix,
exact `hardLink` target labels, and exact `kmersCount` agreement with `distinctKMers`. -/
structure WFTruncState {σ : ℕ} (k : ℕ) (st : TruncSuffixState σ) : Prop where
  /-- Arena contains at least the root `0` and initial `$`-leaf `1`. -/
  size_ge : 2 ≤ st.nodes.size
  /-- Active longest-suffix node lies in bounds. -/
  lastLeaf_lt : st.lastLeaf < st.nodes.size
  /-- Root `0` has depth `0` and no parent. -/
  root_spec : (st.nodes[0]'(by omega)).depth = 0 ∧ (st.nodes[0]'(by omega)).parent = none
  /-- Witness position of every explicit node is at most `st.chars.size`. -/
  pos_le : ∀ (u : ℕ) (hu : u < st.nodes.size), (st.nodes[u]'hu).pos ≤ st.chars.size
  /-- Every non-root node `u > 0` has positive depth `≤ min (pos + 1) k` and a valid parent `p`
  of strictly smaller depth whose path label is the `p.depth`-prefix of `u`'s label and whose
  `firstChar`-child points back to `u`. -/
  nonroot_spec : ∀ (u : ℕ) (hu : u < st.nodes.size), 0 < u →
    let uNd := st.nodes[u]'hu
    0 < uNd.depth ∧ uNd.depth ≤ min (uNd.pos + 1) k ∧
      ∃ (p : ℕ) (hp : p < st.nodes.size),
        let pNd := st.nodes[p]'hp
        uNd.parent = some p ∧ pNd.depth < uNd.depth ∧
        truncLabel st.chars pNd.pos pNd.depth =
          (truncLabel st.chars uNd.pos uNd.depth).take pNd.depth ∧
        uNd.firstChar = suffixCharAt st.chars uNd.pos pNd.depth ∧
        pNd.children.get uNd.firstChar = some u
  /-- Every `some q` child pointer of `p` points to a non-root node `q` with `parent = some p` and
  `firstChar = c`. -/
  child_spec : ∀ (p : ℕ) (hp : p < st.nodes.size) (c : Fin (σ + 1)) (q : ℕ),
    (st.nodes[p]'hp).children.get c = some q →
      0 < q ∧ ∃ (hq : q < st.nodes.size),
        (st.nodes[q]'hq).parent = some p ∧ (st.nodes[q]'hq).firstChar = c
  /-- Every truncated suffix at prefix length `j ≤ st.chars.size` is realized by an explicit node.
  -/
  suffix_complete : ∀ j ≤ st.chars.size,
    ∃ (z : ℕ) (hz : z < st.nodes.size),
      truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth =
        truncLabel st.chars j (min (j + 1) k)
  /-- `lastLeaf` represents the truncated prefix of the full reversed string `st.chars`. -/
  lastLeaf_spec :
    truncLabel st.chars (st.nodes[st.lastLeaf]'lastLeaf_lt).pos
        (st.nodes[st.lastLeaf]'lastLeaf_lt).depth =
      truncLabel st.chars st.chars.size (min (st.chars.size + 1) k)
  /-- Every cached `hardLink[a] = some t` from `u` has `u.depth + 1 ≤ k` and target label
  `a :: label(u)`. -/
  hardLink_spec : ∀ (u : ℕ) (hu : u < st.nodes.size) (a : Fin σ) (t : ℕ),
    (st.nodes[u]'hu).hardLink.get a = some t →
      ∃ (ht : t < st.nodes.size), (st.nodes[u]'hu).depth + 1 ≤ k ∧
        truncLabel st.chars (st.nodes[t]'ht).pos (st.nodes[t]'ht).depth =
          a.castSucc :: truncLabel st.chars (st.nodes[u]'hu).pos (st.nodes[u]'hu).depth
  /-- `kmersCount` is `0` below length `k`. -/
  kmers_lt : st.chars.size < k → st.kmersCount = 0
  /-- `kmersCount` equals `distinctKMers k` once `k ≤ st.chars.size`. -/
  kmers_ge : ∀ (hkm : k ≤ st.chars.size),
    st.kmersCount = distinctKMers k ⟨st.chars.toList, Array.length_toList⟩ (by simp [hkm])

/-- The initial state `initTruncState σ` satisfies `WFTruncState k` for every $k \ge 1$. -/
theorem wfTruncState_init (σ : ℕ) {k : ℕ} (hk : 1 ≤ k) : WFTruncState k (initTruncState σ) where
  size_ge := by simp
  lastLeaf_lt := by simp
  root_spec := by simp [initTruncState_nodes_eq]
  pos_le u hu := by
    rw [initTruncState_nodes_size] at hu
    have hu2 : u = 0 ∨ u = 1 := by omega
    rcases hu2 with rfl | rfl <;> simp [initTruncState_nodes_eq]
  nonroot_spec u hu hpos := by
    rw [initTruncState_nodes_size] at hu
    have hu1 : u = 1 := by omega
    subst hu1
    refine ⟨by simp [initTruncState_nodes_eq], by simp [initTruncState_nodes_eq]; omega,
      0, by simp,
      by simp [initTruncState_nodes_eq],
      by simp [initTruncState_nodes_eq],
      by simp [initTruncState_nodes_eq],
      by simp [initTruncState_nodes_eq],
      by
        simp only [initTruncState_nodes_eq, mkTruncNode_firstChar]
        exact vector_get_set_same _ _ _⟩
  child_spec p hp c q hget := by
    rw [initTruncState_nodes_size] at hp
    have hp2 : p = 0 ∨ p = 1 := by omega
    rcases hp2 with rfl | rfl
    · simp only [initTruncState_nodes_eq] at hget
      by_cases hc : c = Fin.last σ
      · subst hc
        have hget' :
            ((Vector.replicate (σ + 1) none).set (Fin.last σ) (some 1)).get (Fin.last σ) =
              some q := by
          simpa using hget
        rw [vector_get_set_same] at hget'
        injection hget' with hq
        subst hq
        exact ⟨by omega, by simp, by simp [initTruncState_nodes_eq],
          by simp [initTruncState_nodes_eq]⟩
      · have hget' :
            ((Vector.replicate (σ + 1) none).set (Fin.last σ) (some 1)).get c = some q := by
          simpa using hget
        rw [vector_get_set_ne _ _ (Ne.symm hc), vector_get_replicate] at hget'
        cases hget'
    · simp [initTruncState_nodes_eq, Vector.get] at hget
  suffix_complete j hj := by
    rw [initTruncState_chars, Array.size_empty] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨1, by simp, ?_⟩
    simp [initTruncState_nodes_eq, Nat.min_eq_left hk]
  lastLeaf_spec := by
    simp only [initTruncState_lastLeaf, initTruncState_chars]
    simp [initTruncState_nodes_eq, Nat.min_eq_left hk]
  hardLink_spec u hu a t hget := by
    rw [initTruncState_nodes_size] at hu
    have hu2 : u = 0 ∨ u = 1 := by omega
    rcases hu2 with rfl | rfl <;> simp [initTruncState_nodes_eq, Vector.get] at hget
  kmers_lt _ := initTruncState_kmersCount σ
  kmers_ge hkm := by
    rw [initTruncState_chars, Array.size_empty] at hkm
    omega

/-- Depth of any explicit node in a `WFTruncState k` is at most `min (pos + 1) k`. -/
theorem wf_depth_le_min {σ k : ℕ} {st : TruncSuffixState σ} (hwf : WFTruncState k st)
    {u : ℕ} (hu : u < st.nodes.size) :
    (st.nodes[u]'hu).depth ≤ min ((st.nodes[u]'hu).pos + 1) k := by
  by_cases hu0 : u = 0
  · subst hu0; rw [hwf.root_spec.1]; exact Nat.zero_le _
  · exact (hwf.nonroot_spec u hu (Nat.pos_of_ne_zero hu0)).2.1

/-- `lastLeaf` always realizes the full truncated depth `min (st.chars.size + 1) k`. -/
theorem wf_lastLeaf_depth {σ k : ℕ} {st : TruncSuffixState σ} (hwf : WFTruncState k st) :
    (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth = min (st.chars.size + 1) k := by
  have h := congrArg List.length hwf.lastLeaf_spec
  simpa using h

private lemma trie_prefix_dichotomy_aux {σ k : ℕ} {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) :
    ∀ M : ℕ, ∀ (p : ℕ) (hp : p < st.nodes.size) (z : ℕ) (hz : z < st.nodes.size),
      (st.nodes[p]'hp).depth + (st.nodes[z]'hz).depth ≤ M →
      (st.nodes[p]'hp).depth ≤ (st.nodes[z]'hz).depth →
      truncLabel st.chars (st.nodes[p]'hp).pos (st.nodes[p]'hp).depth =
        (truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth).take
          (st.nodes[p]'hp).depth →
      ((st.nodes[p]'hp).depth = (st.nodes[z]'hz).depth → p = z) ∧
      ((st.nodes[p]'hp).depth < (st.nodes[z]'hz).depth →
        ∃ (q : ℕ) (hq : q < st.nodes.size),
          (st.nodes[p]'hp).children.get
              (suffixCharAt st.chars (st.nodes[z]'hz).pos (st.nodes[p]'hp).depth) = some q ∧
          (st.nodes[q]'hq).depth ≤ (st.nodes[z]'hz).depth ∧
          truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth =
            (truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth).take
              (st.nodes[q]'hq).depth)
  | 0, p, hp, z, hz, hM, _, _ => by
    have hp0 : (st.nodes[p]'hp).depth = 0 := by omega
    have hz0 : (st.nodes[z]'hz).depth = 0 := by omega
    have hp_eq : p = 0 := by
      by_contra hne
      have := (hwf.nonroot_spec p hp (Nat.pos_of_ne_zero hne)).1
      omega
    have hz_eq : z = 0 := by
      by_contra hne
      have := (hwf.nonroot_spec z hz (Nat.pos_of_ne_zero hne)).1
      omega
    exact ⟨fun _ ↦ hp_eq.trans hz_eq.symm, fun hlt ↦ by omega⟩
  | M + 1, p, hp, z, hz, hM, hle, hpref => by
    constructor
    · intro heq
      by_cases hz0 : z = 0
      · subst hz0
        have hp0 : (st.nodes[p]'hp).depth = 0 := by rw [heq, hwf.root_spec.1]
        by_contra hne
        have := (hwf.nonroot_spec p hp (Nat.pos_of_ne_zero hne)).1
        omega
      · have hz_pos : 0 < (st.nodes[z]'hz).depth :=
          (hwf.nonroot_spec z hz (Nat.pos_of_ne_zero hz0)).1
        have hp0 : 0 < p := by
          by_contra hne
          have h0 : p = 0 := by omega
          subst h0; rw [hwf.root_spec.1] at heq; omega
        obtain ⟨pp, hpp, hpp_par, hpp_lt, hpp_lbl, hpp_fc, hpp_ch⟩ :=
          (hwf.nonroot_spec p hp hp0).2.2
        obtain ⟨pz, hpz, hpz_par, hpz_lt, hpz_lbl, hpz_fc, hpz_ch⟩ :=
          (hwf.nonroot_spec z hz (Nat.pos_of_ne_zero hz0)).2.2
        have hlbl_eq : truncLabel st.chars (st.nodes[p]'hp).pos (st.nodes[p]'hp).depth =
            truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth := by
          rw [hpref, heq, List.take_of_length_le (by simp)]
        rcases lt_trichotomy (st.nodes[pp]'hpp).depth (st.nodes[pz]'hpz).depth with
          hlt_pp | heq_pp | hgt_pp
        · have hpp_pref : truncLabel st.chars (st.nodes[pp]'hpp).pos (st.nodes[pp]'hpp).depth =
              (truncLabel st.chars (st.nodes[pz]'hpz).pos (st.nodes[pz]'hpz).depth).take
                (st.nodes[pp]'hpp).depth := by
            rw [hpp_lbl, hlbl_eq, hpz_lbl, List.take_take, Nat.min_eq_left hlt_pp.le]
          obtain ⟨q, hq, hq_ch, hq_le, _⟩ :=
            (trie_prefix_dichotomy_aux hwf M pp hpp pz hpz (by omega) hlt_pp.le hpp_pref).2 hlt_pp
          have hchar : suffixCharAt st.chars (st.nodes[pz]'hpz).pos (st.nodes[pp]'hpp).depth =
              (st.nodes[p]'hp).firstChar := by
            have h1 := congrArg (fun l ↦ l[(st.nodes[pp]'hpp).depth]?) hpz_lbl
            have h2 := congrArg (fun l ↦ l[(st.nodes[pp]'hpp).depth]?) hlbl_eq
            rw [List.getElem?_take_of_lt hlt_pp] at h1
            rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)] at h1
            rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)] at h2
            simp only [Option.some.injEq, getElem_truncLabel] at h1 h2
            rw [hpp_fc, h1, ← h2]
          rw [hchar, hpp_ch] at hq_ch
          injection hq_ch with hqp
          subst hqp; omega
        · have hpp_pref : truncLabel st.chars (st.nodes[pp]'hpp).pos (st.nodes[pp]'hpp).depth =
              (truncLabel st.chars (st.nodes[pz]'hpz).pos (st.nodes[pz]'hpz).depth).take
                (st.nodes[pp]'hpp).depth := by
            rw [hpp_lbl, hlbl_eq, hpz_lbl, List.take_take, heq_pp, min_self]
          have hpp_eq :=
            (trie_prefix_dichotomy_aux hwf M pp hpp pz hpz (by omega) heq_pp.le hpp_pref).1 heq_pp
          subst hpp_eq
          have hfc_eq : (st.nodes[p]'hp).firstChar = (st.nodes[z]'hz).firstChar := by
            have h2 := congrArg (fun l ↦ l[(st.nodes[pp]'hpp).depth]?) hlbl_eq
            rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)] at h2
            simp only [Option.some.injEq, getElem_truncLabel] at h2
            rw [hpp_fc, hpz_fc, h2]
          rw [hfc_eq, hpz_ch] at hpp_ch
          exact (Option.some.inj hpp_ch).symm
        · have hpz_pref : truncLabel st.chars (st.nodes[pz]'hpz).pos (st.nodes[pz]'hpz).depth =
              (truncLabel st.chars (st.nodes[pp]'hpp).pos (st.nodes[pp]'hpp).depth).take
                (st.nodes[pz]'hpz).depth := by
            rw [hpz_lbl, ← hlbl_eq, hpp_lbl, List.take_take, Nat.min_eq_left hgt_pp.le]
          obtain ⟨q, hq, hq_ch, hq_le, _⟩ :=
            (trie_prefix_dichotomy_aux hwf M pz hpz pp hpp (by omega) hgt_pp.le hpz_pref).2 hgt_pp
          have hchar : suffixCharAt st.chars (st.nodes[pp]'hpp).pos (st.nodes[pz]'hpz).depth =
              (st.nodes[z]'hz).firstChar := by
            have h1 := congrArg (fun l ↦ l[(st.nodes[pz]'hpz).depth]?) hpp_lbl
            have h2 := congrArg (fun l ↦ l[(st.nodes[pz]'hpz).depth]?) hlbl_eq
            rw [List.getElem?_take_of_lt hgt_pp] at h1
            rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)] at h1
            rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)] at h2
            simp only [Option.some.injEq, getElem_truncLabel] at h1 h2
            rw [hpz_fc, h1, h2]
          rw [hchar, hpz_ch] at hq_ch
          injection hq_ch with hqz
          subst hqz; omega
    · intro hlt
      have hz0 : 0 < z := by
        by_contra hne
        have h0 : z = 0 := by omega
        subst h0; rw [hwf.root_spec.1] at hlt; omega
      obtain ⟨pz, hpz, hpz_par, hpz_lt, hpz_lbl, hpz_fc, hpz_ch⟩ :=
        (hwf.nonroot_spec z hz hz0).2.2
      rcases lt_trichotomy (st.nodes[p]'hp).depth (st.nodes[pz]'hpz).depth with
        hlt_pz | heq_pz | hgt_pz
      · have hp_pref : truncLabel st.chars (st.nodes[p]'hp).pos (st.nodes[p]'hp).depth =
            (truncLabel st.chars (st.nodes[pz]'hpz).pos (st.nodes[pz]'hpz).depth).take
              (st.nodes[p]'hp).depth := by
          rw [hpref, hpz_lbl, List.take_take, Nat.min_eq_left hlt_pz.le]
        obtain ⟨q, hq, hq_ch, hq_le, hq_lbl⟩ :=
          (trie_prefix_dichotomy_aux hwf M p hp pz hpz (by omega) hlt_pz.le hp_pref).2 hlt_pz
        have hchar : suffixCharAt st.chars (st.nodes[pz]'hpz).pos (st.nodes[p]'hp).depth =
            suffixCharAt st.chars (st.nodes[z]'hz).pos (st.nodes[p]'hp).depth := by
          have h1 := congrArg (fun l ↦ l[(st.nodes[p]'hp).depth]?) hpz_lbl
          rw [List.getElem?_take_of_lt hlt_pz,
            List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega)] at h1
          simpa using h1
        rw [hchar] at hq_ch
        refine ⟨q, hq, hq_ch, by omega, ?_⟩
        rw [hq_lbl, hpz_lbl, List.take_take, Nat.min_eq_left hq_le]
      · have hp_pref : truncLabel st.chars (st.nodes[p]'hp).pos (st.nodes[p]'hp).depth =
            (truncLabel st.chars (st.nodes[pz]'hpz).pos (st.nodes[pz]'hpz).depth).take
              (st.nodes[p]'hp).depth := by
          rw [hpref, hpz_lbl, List.take_take, heq_pz, min_self]
        have hp_eq :=
          (trie_prefix_dichotomy_aux hwf M p hp pz hpz (by omega) heq_pz.le hp_pref).1 heq_pz
        subst hp_eq
        refine ⟨z, hz, ?_, le_rfl, by simp⟩
        rw [← hpz_fc]; exact hpz_ch
      · have hpz_pref : truncLabel st.chars (st.nodes[pz]'hpz).pos (st.nodes[pz]'hpz).depth =
            (truncLabel st.chars (st.nodes[p]'hp).pos (st.nodes[p]'hp).depth).take
              (st.nodes[pz]'hpz).depth := by
          rw [hpz_lbl, hpref, List.take_take, Nat.min_eq_left hgt_pz.le]
        obtain ⟨q, hq, hq_ch, hq_le, _⟩ :=
          (trie_prefix_dichotomy_aux hwf M pz hpz p hp (by omega) hgt_pz.le hpz_pref).2 hgt_pz
        have hchar : suffixCharAt st.chars (st.nodes[p]'hp).pos (st.nodes[pz]'hpz).depth =
            (st.nodes[z]'hz).firstChar := by
          have h1 := congrArg (fun l ↦ l[(st.nodes[pz]'hpz).depth]?) hpref
          rw [List.getElem?_take_of_lt hgt_pz,
            List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega)] at h1
          simp only [Option.some.injEq, getElem_truncLabel] at h1
          rw [hpz_fc, ← h1]
        rw [hchar, hpz_ch] at hq_ch
        injection hq_ch with hqz
        subst hqz; omega

/-- If `label(p)` is a strict prefix of `label(z)`, then `p` has a child on the next character
of `label(z)` whose path label also prefixes `label(z)`. -/
theorem child_of_strict_prefix {σ k : ℕ} {st : TruncSuffixState σ} (hwf : WFTruncState k st)
    {p z : ℕ} (hp : p < st.nodes.size) (hz : z < st.nodes.size)
    (hlt : (st.nodes[p]'hp).depth < (st.nodes[z]'hz).depth)
    (hpref : truncLabel st.chars (st.nodes[p]'hp).pos (st.nodes[p]'hp).depth =
      (truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth).take
        (st.nodes[p]'hp).depth) :
    ∃ (q : ℕ) (hq : q < st.nodes.size),
      (st.nodes[p]'hp).children.get
          (suffixCharAt st.chars (st.nodes[z]'hz).pos (st.nodes[p]'hp).depth) = some q ∧
      (st.nodes[q]'hq).depth ≤ (st.nodes[z]'hz).depth ∧
      truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth =
        (truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth).take
          (st.nodes[q]'hq).depth :=
  (trie_prefix_dichotomy_aux hwf _ p hp z hz le_rfl hlt.le hpref).2 hlt

/-- Correctness of `walkUpHardLink`: climbing from a valid ancestor of `targetSuffix` finds a
node `pStart` whose label prefixes `a.castSucc :: targetSuffix`. -/
theorem walkUpHardLink_spec {σ k : ℕ} {st : TruncSuffixState σ} (hwf : WFTruncState k st)
    (a : Fin σ) (targetSuffix : List (Fin (σ + 1))) :
    ∀ (fuel : ℕ) {idx : ℕ} (hidx : idx < st.nodes.size),
      (st.nodes[idx]'hidx).depth < fuel →
      truncLabel st.chars (st.nodes[idx]'hidx).pos (st.nodes[idx]'hidx).depth =
        targetSuffix.take (st.nodes[idx]'hidx).depth →
      ∃ (pStart : ℕ) (hp : pStart < st.nodes.size),
        pStart = (walkUpHardLink st.nodes a (some idx) fuel).1 ∧
        truncLabel st.chars (st.nodes[pStart]'hp).pos (st.nodes[pStart]'hp).depth =
          (a.castSucc :: targetSuffix).take (st.nodes[pStart]'hp).depth
  | 0, _, _, hfuel, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, idx, hidx, hfuel, hpref => by
    have hget : st.nodes[idx]? = some (st.nodes[idx]'hidx) := Array.getElem?_eq_getElem hidx
    rw [walkUpHardLink_some_succ]
    simp only [hget]
    cases hh : (st.nodes[idx]'hidx).hardLink.get a with
    | some t =>
      dsimp only
      obtain ⟨ht, _, htlbl⟩ := hwf.hardLink_spec idx hidx a t hh
      have htd : (st.nodes[t]'ht).depth = (st.nodes[idx]'hidx).depth + 1 := by
        have hlen := congrArg List.length htlbl
        simpa using hlen
      refine ⟨t, ht, rfl, ?_⟩
      rw [htlbl, hpref, htd, List.take_succ_cons]
    | none =>
      dsimp only
      by_cases h0 : idx = 0
      · subst h0
        have hpar : (st.nodes[0]'hidx).parent = none := hwf.root_spec.2
        rw [hpar, walkUpHardLink_none]
        refine ⟨0, by have := hwf.size_ge; omega, rfl, ?_⟩
        rw [hwf.root_spec.1]; simp
      · obtain ⟨p, hp, hpar, hplt, hplbl, _, _⟩ :=
          (hwf.nonroot_spec idx hidx (Nat.pos_of_ne_zero h0)).2.2
        rw [hpar]
        apply walkUpHardLink_spec hwf a targetSuffix fuel hp (by omega)
        rw [hplbl, hpref, List.take_take, Nat.min_eq_left hplt.le]

end WFInvariantAndWalkUp

end Papers.arxiv_2410_16968

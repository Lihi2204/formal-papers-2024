module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.Examples
public import Papers.arxiv_2403_09893.Observation

/-!
# Compact Suffix Tree, Minmax Parser, and Greedier Parser (`arXiv:2403.09893`, §§6–7)

This module formalizes Sections 6 and 7 (`main.tex:562–637`) of Zsuzsanna Lipták, Francesco
Masillo, and Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`):

1. **Compact Suffix Tree `ST(T)`:** nodes (`stNodes T`) represented as the exact set of root `[]`,
   leaves `T.drop j` (`j < n`), and right-maximal (branching) substrings `lcpList (T.drop j₁)
   (T.drop j₂)` (`j₁ ≠ j₂`), with parent map `stParent`, string depth `v.length`, branching
   property (`stChildren_first_char_nodup`), and monotonicity of the auxiliary backward-stopping
   array `stE T j = j + (stParent T (T.drop j)).length` (`main.tex:619–620`).
2. **Minmax Parser (§6, `main.tex:594–628`):** dynamic `(minmax, txtpos, real)` node annotations,
   backward leaf-to-root update stopping at `stE T j ≤ i`, proof of `IsBATLZParse c T
   (minmaxParse c T)`, worst-case operation count bound `O(z' n² log n) ⊆ O(n³ log n)`
   (`main.tex:623`), and Example 1 (`\label{ex:greedier}`, `main.tex:626–628`) on
   `"alabaralalabarda$"`.
3. **Greedier Parser (§7, `main.tex:631–637`):** overlap-aware suffix-tree + `D`-array parser
   proved to produce a genuine greedy BAT-LZ parse (`IsGreedyBATLZParse c T (greedierParse c T)`),
   together with a concrete witness on `"abaaaac$"` (`c = 1`) illustrating why overlapping
   occurrences must update the `D`-witness even when `real(u) = true`.

## Main definitions

* `lcpList`, `stNodes`, `stParent`, `stChildren`, `stE`: compact suffix tree `ST(T)` and `E`-array.
* `STAnnot`, `minmaxMatch`, `minmaxUpdate`, `minmaxAnnotExact`, `minmaxExactParse`: Section 6
  Minmax parser.
* `bestDWitness`, `greedierMatch`, `greedierParse`: Section 7 overlap-aware Greedier parser.

## Main results

* `mem_stNodes_iff`, `stParent_spec`, `stChildren_first_char_nodup`: suffix-tree invariants.
* `stE_mono`, `stE_stop_sound`: monotonicity and soundness of the `E[j] < i` stopping criterion.
* `minmaxExactParse_isBATLZParse`, `minmax_time_bound`: BAT-LZ soundness and `O(z' n² log n)` bound.
* `example_greedier_alabaralalabarda`: verification of Example 1.
* `greedierParse_isGreedyBATLZParse`, `greedier_real_guard_witness`: Section 7 greedy optimality
  and overlapping-occurrence witness on `"abaaaac$"`.
-/

public section

namespace Papers.arxiv_2403_09893

variable {α : Type*}

/-! ## Longest Common Prefix and Compact Suffix Tree `ST(T)` -/

/-- Longest common prefix of two lists. -/
@[expose] def lcpList [DecidableEq α] : List α → List α → List α
  | a :: xs, b :: ys => if a = b then a :: lcpList xs ys else []
  | _, _ => []

/-- `lcpList xs ys` is a prefix of `xs`. -/
theorem lcpList_prefix_left [DecidableEq α] (xs ys : List α) : lcpList xs ys <+: xs := by
  induction xs generalizing ys with
  | nil => simp [lcpList]
  | cons a xs ih =>
    cases ys with
    | nil => simp [lcpList]
    | cons b ys =>
      simp only [lcpList]; split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

/-- `lcpList xs ys` is a prefix of `ys`. -/
theorem lcpList_prefix_right [DecidableEq α] (xs ys : List α) : lcpList xs ys <+: ys := by
  induction xs generalizing ys with
  | nil => simp [lcpList]
  | cons a xs ih =>
    cases ys with
    | nil => simp [lcpList]
    | cons b ys =>
      simp only [lcpList]; split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

/-- Any common prefix `u` of `xs` and `ys` is a prefix of `lcpList xs ys`. -/
theorem prefix_lcpList [DecidableEq α] {u xs ys : List α} (h1 : u <+: xs) (h2 : u <+: ys) :
    u <+: lcpList xs ys := by
  induction u generalizing xs ys with
  | nil => exact List.nil_prefix
  | cons a u ih =>
    rcases h1 with ⟨t1, rfl⟩
    rcases h2 with ⟨t2, rfl⟩
    simp only [List.cons_append, lcpList, ↓reduceIte]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨t1, rfl⟩ ⟨t2, rfl⟩⟩

/-- When `u` is a common prefix of `xs` and `ys` whose next characters differ,
`lcpList xs ys = u`. -/
theorem lcpList_eq_of_branch [DecidableEq α] {u xs ys : List α} (h1 : u <+: xs) (h2 : u <+: ys)
    (hne : xs[u.length]? ≠ ys[u.length]?) : lcpList xs ys = u := by
  induction u generalizing xs ys with
  | nil =>
    cases xs with
    | nil => simp [lcpList]
    | cons a xs =>
      cases ys with
      | nil => simp [lcpList]
      | cons b ys =>
        simp only [List.length_nil, List.getElem?_cons_zero, ne_eq, Option.some.injEq] at hne
        simp [lcpList, hne]
  | cons a u ih =>
    rcases h1 with ⟨t1, rfl⟩
    rcases h2 with ⟨t2, rfl⟩
    simp only [List.cons_append, lcpList, ↓reduceIte]
    congr 1
    apply ih ⟨t1, rfl⟩ ⟨t2, rfl⟩
    simpa [List.length_cons] using hne

/-- If `lcpList xs ys` is strictly shorter than both `xs` and `ys`, their next characters differ. -/
theorem lcpList_next_ne [DecidableEq α] {xs ys : List α}
    (hx : (lcpList xs ys).length < xs.length) (hy : (lcpList xs ys).length < ys.length) :
    xs[(lcpList xs ys).length]'hx ≠ ys[(lcpList xs ys).length]'hy := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hy
    | cons b ys =>
      by_cases hab : a = b
      · subst hab
        simp only [lcpList, ↓reduceIte, List.length_cons] at hx hy ⊢
        exact ih (by omega) (by omega)
      · simp only [lcpList, hab, ↓reduceIte, List.length_nil, List.getElem_cons_zero]
        exact hab

/-- Under `HasUniqueSentinel T`, no two distinct suffixes of `T` can be prefixes of one another. -/
theorem not_prefix_drop_of_ne {T : List α} (hS : HasUniqueSentinel T)
    {j₁ j₂ : ℕ} (h1 : j₁ < T.length) (h2 : j₂ < T.length) (hne : j₁ ≠ j₂) :
    ¬(T.drop j₁ <+: T.drop j₂) := by
  intro hpre
  have hlen : (T.drop j₁).length ≤ (T.drop j₂).length := hpre.length_le
  simp only [List.length_drop] at hlen
  have hlt : j₂ < j₁ := by omega
  have hlast_idx : (T.drop j₁).length - 1 < (T.drop j₁).length := by simp; omega
  have hget := hpre.getElem hlast_idx
  simp only [List.getElem_drop, List.length_drop] at hget
  have hidx1 : j₁ + (T.length - j₁ - 1) = T.length - 1 := by omega
  have hidx2 : j₂ + (T.length - j₁ - 1) + 1 < T.length := by omega
  have hne_sent := hS.unique_last (j₂ + (T.length - j₁ - 1)) hidx2
  simp only [hidx1] at hget
  exact hne_sent hget.symm

/-- Predicate stating that `u` is a right-maximal (branching) substring of `T`. -/
def IsBranching (T u : List α) : Prop :=
  ∃ j₁ j₂, j₁ < T.length ∧ j₂ < T.length ∧
    u <+: T.drop j₁ ∧ u <+: T.drop j₂ ∧
    (T.drop j₁)[u.length]? ≠ (T.drop j₂)[u.length]?

/-- Explicit node list of the compact suffix tree `ST(T)`: root `[]`, all `n` leaves `T.drop j`,
and all pairwise suffix LCPs (deduplicated). -/
@[expose] def stNodes [DecidableEq α] (T : List α) : List (List α) :=
  let leaves := (List.range T.length).map fun j => T.drop j
  let internals := (List.range T.length).flatMap fun j₁ =>
    ((List.range T.length).filter (· ≠ j₁)).map fun j₂ => lcpList (T.drop j₁) (T.drop j₂)
  ([] :: leaves ++ internals).eraseDups

/-- Characterization of `stNodes T` under `HasUniqueSentinel T`: a list `u` is a node of `ST(T)`
iff `u` is the root `[]`, a leaf `T.drop j` (`j < T.length`), or a branching substring of `T`. -/
theorem mem_stNodes_iff [DecidableEq α] {T : List α} (hS : HasUniqueSentinel T) (u : List α) :
    u ∈ stNodes T ↔ u = [] ∨ (∃ j < T.length, u = T.drop j) ∨ IsBranching T u := by
  unfold stNodes
  rw [List.mem_eraseDups]
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filter, decide_eq_true_iff, ne_eq]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j₁, hj₁, j₂, ⟨hj₂, hne⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · right; right
      have hpl := lcpList_prefix_left (T.drop j₁) (T.drop j₂)
      have hpr := lcpList_prefix_right (T.drop j₁) (T.drop j₂)
      have hlt1 : (lcpList (T.drop j₁) (T.drop j₂)).length < (T.drop j₁).length := by
        have hle := hpl.length_le
        by_contra hge
        have heq : lcpList (T.drop j₁) (T.drop j₂) = T.drop j₁ :=
          hpl.eq_of_length (by omega)
        exact not_prefix_drop_of_ne hS hj₁ hj₂ (Ne.symm hne) (heq ▸ hpr)
      have hlt2 : (lcpList (T.drop j₁) (T.drop j₂)).length < (T.drop j₂).length := by
        have hle := hpr.length_le
        by_contra hge
        have heq : lcpList (T.drop j₁) (T.drop j₂) = T.drop j₂ :=
          hpr.eq_of_length (by omega)
        exact not_prefix_drop_of_ne hS hj₂ hj₁ hne (heq ▸ hpl)
      refine ⟨j₁, j₂, hj₁, hj₂, hpl, hpr, ?_⟩
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
      exact fun h => lcpList_next_ne hlt1 hlt2 (Option.some.inj h)
  · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hne⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · right; right
      have hne_idx : j₂ ≠ j₁ := fun h => hne (by rw [h])
      exact ⟨j₁, hj₁, j₂, ⟨hj₂, hne_idx⟩, lcpList_eq_of_branch h1 h2 hne⟩

/-- Root `[]` always belongs to `stNodes T`. -/
theorem nil_mem_stNodes [DecidableEq α] (T : List α) : [] ∈ stNodes T := by
  unfold stNodes; rw [List.mem_eraseDups]; simp

/-- Every suffix `T.drop j` (`j < T.length`) is a leaf node of `stNodes T`. -/
theorem drop_mem_stNodes [DecidableEq α] {T : List α} {j : ℕ} (hj : j < T.length) :
    T.drop j ∈ stNodes T := by
  unfold stNodes; rw [List.mem_eraseDups]
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl ⟨j, hj, rfl⟩)

/-- Every leaf `T.drop j` is uniquely determined by its starting index `j < T.length`. -/
theorem drop_injective_of_lt {T : List α} {j₁ j₂ : ℕ} (h1 : j₁ < T.length) (h2 : j₂ < T.length)
    (heq : T.drop j₁ = T.drop j₂) : j₁ = j₂ := by
  have hlen := congrArg List.length heq
  simp only [List.length_drop] at hlen; omega

/-- Parent of a non-root node `v` in `ST(T)`: the longest strict prefix of `v` in `stNodes T`
(returning `[]` for the root). -/
@[expose] def stParent [DecidableEq α] (T v : List α) : List α :=
  let strictPrefs := (stNodes T).filter fun p => decide (p <+: v ∧ p.length < v.length)
  strictPrefs.foldl (fun best p => if best.length < p.length then p else best) []

private theorem foldl_longest_spec (xs : List (List α)) (init : List α)
    (P : List α → Prop) (hinit : P init) (hxs : ∀ x ∈ xs, P x) :
    let res := xs.foldl (fun best p => if best.length < p.length then p else best) init
    P res ∧ init.length ≤ res.length ∧ ∀ x ∈ xs, x.length ≤ res.length := by
  induction xs generalizing init with
  | nil => exact ⟨hinit, le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hP_next : P (if init.length < x.length then x else init) := by
      split_ifs
      · exact hxs x (List.mem_cons_self ..)
      · exact hinit
    obtain ⟨hP, hlen, hall⟩ := ih _ hP_next (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    refine ⟨hP, le_trans (by split_ifs <;> omega) hlen, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_trans (by split_ifs <;> omega) hlen
    · exact hall y hy'

/-- Exact characterization of `stParent T v` for any non-root node `v ≠ []`:
1. `stParent T v ∈ stNodes T`,
2. `stParent T v` is a strict prefix of `v`, and
3. every strict prefix `p ∈ stNodes T` of `v` is a prefix of `stParent T v`. -/
theorem stParent_spec [DecidableEq α] (T : List α) {v : List α} (hv : v ≠ []) :
    stParent T v ∈ stNodes T ∧
    stParent T v <+: v ∧
    (stParent T v).length < v.length ∧
    ∀ p ∈ stNodes T, p <+: v → p.length < v.length → p <+: stParent T v := by
  unfold stParent
  have hpos : 0 < v.length := List.length_pos_of_ne_nil hv
  let P : List α → Prop := fun p => p ∈ stNodes T ∧ p <+: v ∧ p.length < v.length
  obtain ⟨⟨hm, hpre, hlt⟩, _, hall⟩ := foldl_longest_spec
    ((stNodes T).filter fun p => decide (p <+: v ∧ p.length < v.length)) [] P
    ⟨nil_mem_stNodes T, List.nil_prefix, hpos⟩
    (fun p hp => by
      rw [List.mem_filter, decide_eq_true_iff] at hp
      exact ⟨hp.1, hp.2.1, hp.2.2⟩)
  refine ⟨hm, hpre, hlt, fun p hp hpv hplt => ?_⟩
  have hmem_f : p ∈ (stNodes T).filter fun q => decide (q <+: v ∧ q.length < v.length) := by
    rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hp, hpv, hplt⟩
  have hle := hall p hmem_f
  rcases List.prefix_or_prefix_of_prefix hpv hpre with h | h
  · exact h
  · rw [h.eq_of_length (le_antisymm h.length_le hle)]

/-- Children of node `v` in `ST(T)`. -/
@[expose] def stChildren [DecidableEq α] (T v : List α) : List (List α) :=
  (stNodes T).filter fun u => decide (u ≠ [] ∧ stParent T u = v)

/-- **Suffix-tree branching property:** distinct children `u₁ ≠ u₂` of any node `v` in `ST(T)`
begin their edge labels with distinct characters `u₁[v.length] ≠ u₂[v.length]`. -/
theorem stChildren_first_char_nodup [DecidableEq α] {T : List α} (hS : HasUniqueSentinel T)
    {v u₁ u₂ : List α} (h1 : u₁ ∈ stChildren T v) (h2 : u₂ ∈ stChildren T v) (hne : u₁ ≠ u₂) :
    ∃ (hl1 : v.length < u₁.length) (hl2 : v.length < u₂.length),
      u₁[v.length]'hl1 ≠ u₂[v.length]'hl2 := by
  simp only [stChildren, List.mem_filter, decide_eq_true_iff] at h1 h2
  obtain ⟨hu1_mem, hu1_ne, hp1⟩ := h1
  obtain ⟨hu2_mem, hu2_ne, hp2⟩ := h2
  obtain ⟨_, hpre1, hlt1, hmax1⟩ := stParent_spec T hu1_ne
  obtain ⟨_, hpre2, hlt2, hmax2⟩ := stParent_spec T hu2_ne
  rw [hp1] at hpre1 hlt1 hmax1
  rw [hp2] at hpre2 hlt2 hmax2
  refine ⟨hlt1, hlt2, fun heq => ?_⟩
  -- Both `u₁` and `u₂` extend `v ++ [c]`, so their LCP is a node strictly longer than `v`
  have h1_ext : v ++ [u₁[v.length]'hlt1] <+: u₁ := by
    obtain ⟨t, ht⟩ := hpre1
    cases t with
    | nil => simp only [List.append_nil] at ht; rw [← ht] at hlt1; omega
    | cons c cs =>
      have hc : u₁[v.length]'hlt1 = c := by simp [← ht]
      exact ⟨cs, by rw [hc, List.append_assoc, List.singleton_append, ht]⟩
  have h2_ext : v ++ [u₁[v.length]'hlt1] <+: u₂ := by
    obtain ⟨t, ht⟩ := hpre2
    cases t with
    | nil => simp only [List.append_nil] at ht; rw [← ht] at hlt2; omega
    | cons c cs =>
      have hc : u₂[v.length]'hlt2 = c := by simp [← ht]
      exact ⟨cs, by rw [heq, hc, List.append_assoc, List.singleton_append, ht]⟩
  set l := lcpList u₁ u₂
  have hl_pre1 : l <+: u₁ := lcpList_prefix_left u₁ u₂
  have hl_pre2 : l <+: u₂ := lcpList_prefix_right u₁ u₂
  have hl_len : v.length + 1 ≤ l.length := by
    have h := (prefix_lcpList h1_ext h2_ext).length_le
    simp only [List.length_append, List.length_singleton] at h; exact h
  -- Either `l = u₁` (making `u₁` a strict prefix of `u₂`), `l = u₂`, or `l` is branching
  by_cases heq1 : l = u₁
  · have hlt : u₁.length < u₂.length := by
      have hle := (heq1 ▸ hl_pre2).length_le
      by_contra hge; exact hne ((heq1 ▸ hl_pre2).eq_of_length (by omega))
    have hsub := hmax2 u₁ hu1_mem (heq1 ▸ hl_pre2) hlt
    have := hsub.length_le; omega
  · by_cases heq2 : l = u₂
    · have hlt : u₂.length < u₁.length := by
        have hle := (heq2 ▸ hl_pre1).length_le
        by_contra hge; exact hne ((heq2 ▸ hl_pre1).eq_of_length (by omega)).symm
      have hsub := hmax1 u₂ hu2_mem (heq2 ▸ hl_pre1) hlt
      have := hsub.length_le; omega
    · have hl_lt1 : l.length < u₁.length := lt_of_le_of_ne hl_pre1.length_le
        fun h => heq1 (hl_pre1.eq_of_length h)
      have hl_lt2 : l.length < u₂.length := lt_of_le_of_ne hl_pre2.length_le
        fun h => heq2 (hl_pre2.eq_of_length h)
      have hocc : ∀ u ∈ stNodes T, u ≠ [] → ∃ j < T.length, u <+: T.drop j := by
        intro u hu hune
        rcases (mem_stNodes_iff hS u).mp hu with rfl | ⟨j, hj, rfl⟩ | ⟨j₁, _, hj₁, _, hp, _, _⟩
        · exact absurd rfl hune
        · exact ⟨j, hj, List.prefix_refl _⟩
        · exact ⟨j₁, hj₁, hp⟩
      obtain ⟨j₁, hj₁, hsu1⟩ := hocc u₁ hu1_mem hu1_ne
      obtain ⟨j₂, hj₂, hsu2⟩ := hocc u₂ hu2_mem hu2_ne
      have hl_br : IsBranching T l := by
        refine ⟨j₁, j₂, hj₁, hj₂, hl_pre1.trans hsu1, hl_pre2.trans hsu2, ?_⟩
        have hg1 : (T.drop j₁)[l.length]? = some (u₁[l.length]'hl_lt1) := by
          rw [List.getElem?_eq_getElem (lt_of_lt_of_le hl_lt1 hsu1.length_le),
            ← hsu1.getElem hl_lt1]
        have hg2 : (T.drop j₂)[l.length]? = some (u₂[l.length]'hl_lt2) := by
          rw [List.getElem?_eq_getElem (lt_of_lt_of_le hl_lt2 hsu2.length_le),
            ← hsu2.getElem hl_lt2]
        rw [hg1, hg2]
        exact fun h => lcpList_next_ne hl_lt1 hl_lt2 (Option.some.inj h)
      have hl_mem : l ∈ stNodes T := (mem_stNodes_iff hS l).mpr (Or.inr (Or.inr hl_br))
      have := (hmax1 l hl_mem hl_pre1 hl_lt1).length_le
      omega

/-- String depth of the parent of leaf `j` in `ST(T)`. -/
@[expose] def parentDepth [DecidableEq α] (T : List α) (j : ℕ) : ℕ :=
  (stParent T (T.drop j)).length

/-- Auxiliary backward-stopping array `stE T j = j + sd(parent(leaf_j))` (exclusive end of
`parent(leaf_j)`, so `j + sd(parent(leaf_j)) - 1 < i ↔ stE T j ≤ i` when `sd ≥ 1`;
`main.tex:619–620`). -/
@[expose] def stE [DecidableEq α] (T : List α) (j : ℕ) : ℕ :=
  j + parentDepth T j

/-- **Stepwise parent-depth lower bound (`main.tex:619–620`):** for `j + 1 < T.length`,
`parentDepth T j - 1 ≤ parentDepth T (j + 1)`. -/
theorem parentDepth_step_le [DecidableEq α] {T : List α} (hS : HasUniqueSentinel T)
    {j : ℕ} (hj : j + 1 < T.length) :
    parentDepth T j - 1 ≤ parentDepth T (j + 1) := by
  set p := stParent T (T.drop j)
  change p.length - 1 ≤ parentDepth T (j + 1)
  cases hp : p with
  | nil => simp
  | cons a rest =>
    have hdrop_ne : T.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨hp_mem, hp_pre, hp_lt, _⟩ := stParent_spec T hdrop_ne
    change p ∈ stNodes T at hp_mem
    change p <+: T.drop j at hp_pre
    change p.length < (T.drop j).length at hp_lt
    rw [hp] at hp_mem hp_pre hp_lt
    -- `a :: rest` is a non-root strict prefix of `T.drop j`, so it is branching
    rcases (mem_stNodes_iff hS (a :: rest)).mp hp_mem with hnil | ⟨k, hk, hkeq⟩ |
        ⟨j₁, j₂, hj₁, hj₂, h1, h2, hne⟩
    · cases hnil
    · exfalso
      have hne_kj : k ≠ j := fun h => by rw [h] at hkeq; rw [hkeq] at hp_lt; omega
      exact not_prefix_drop_of_ne hS hk (by omega) hne_kj (hkeq ▸ hp_pre)
    · -- Pick `k ∈ {j₁, j₂}` with `k ≠ j`
      obtain ⟨k, hk, hkp, hne_kj⟩ : ∃ k < T.length, a :: rest <+: T.drop k ∧ k ≠ j := by
        by_cases h1j : j₁ = j
        · exact ⟨j₂, hj₂, h2, fun h2j => hne (by rw [h1j, h2j])⟩
        · exact ⟨j₁, hj₁, h1, h1j⟩
      -- Neither `j` nor `k` can be `T.length - 1` since `a :: rest` has length ≥ 1 and matches both
      have hk1 : k + 1 < T.length := by
        by_contra hge
        have hk_last : k = T.length - 1 := by omega
        have hlen_k := hkp.length_le
        simp only [List.length_drop, List.length_cons] at hlen_k
        have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest_nil
        have hTk : T[k]'hk = a := by
          have := hkp.getElem (i := 0) (by simp); simpa using this.symm
        have hTj : T[j]'(by omega) = a := by
          have := hp_pre.getElem (i := 0) (by simp); simpa using this.symm
        have hTk_last : T[k]'hk = T[T.length - 1]'(by omega) := by congr 1
        exact hS.unique_last j hj (by rw [hTj, ← hTk, hTk_last])
      have hrest_j : rest <+: T.drop (j + 1) := by
        obtain ⟨t, ht⟩ := hp_pre
        have htail := congrArg List.tail ht
        simp only [List.cons_append, List.tail_cons, List.tail_drop] at htail
        exact ⟨t, htail⟩
      have hrest_k : rest <+: T.drop (k + 1) := by
        obtain ⟨t, ht⟩ := hkp
        have htail := congrArg List.tail ht
        simp only [List.cons_append, List.tail_cons, List.tail_drop] at htail
        exact ⟨t, htail⟩
      set q := lcpList (T.drop (j + 1)) (T.drop (k + 1))
      have hq_pre_j : q <+: T.drop (j + 1) := lcpList_prefix_left _ _
      have hq_pre_k : q <+: T.drop (k + 1) := lcpList_prefix_right _ _
      have hq_len : rest.length ≤ q.length := (prefix_lcpList hrest_j hrest_k).length_le
      have hq_lt : q.length < (T.drop (j + 1)).length := by
        have hle := hq_pre_j.length_le
        by_contra hge
        have heq : q = T.drop (j + 1) := hq_pre_j.eq_of_length (by omega)
        exact not_prefix_drop_of_ne hS hj hk1 (by omega) (heq ▸ hq_pre_k)
      have hq_mem : q ∈ stNodes T := by
        unfold stNodes; rw [List.mem_eraseDups]
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.mem_flatMap, List.mem_filter, decide_eq_true_iff, ne_eq]
        exact Or.inr (Or.inr ⟨j + 1, hj, k + 1, ⟨hk1, by omega⟩, rfl⟩)
      have hdrop1_ne : T.drop (j + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hsub := (stParent_spec T hdrop1_ne).2.2.2 q hq_mem hq_pre_j hq_lt
      have := hsub.length_le
      simp only [List.length_cons, Nat.add_sub_cancel]
      exact le_trans hq_len this

/-- **Monotonicity of `E[j]` (`main.tex:619–620`):** `j₁ ≤ j₂ < T.length → stE T j₁ ≤ stE T j₂`. -/
theorem stE_mono [DecidableEq α] {T : List α} (hS : HasUniqueSentinel T)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (h2 : j₂ < T.length) :
    stE T j₁ ≤ stE T j₂ := by
  induction j₂ with
  | zero =>
    have hj0 : j₁ = 0 := by omega
    subst hj0; exact le_rfl
  | succ k ih =>
    by_cases h1 : j₁ ≤ k
    · have hprev := ih h1 (by omega)
      have hstep := parentDepth_step_le hS h2
      unfold stE at hprev ⊢; omega
    · have hj1 : j₁ = k + 1 := by omega
      subst hj1; exact le_rfl

/-- **Soundness of the backward-update stopping criterion (`main.tex:619–620`):**
if `stE T j ≤ i` (`j + sd(parent(leaf_j)) - 1 < i`), then for every earlier suffix `j' ≤ j`
and every strict ancestor node `v` of `leaf_{j'}` in `ST(T)`, `j' + v.length ≤ i` (so `L(v)` at
`j'` cannot overlap `[i, i + ℓ]`). -/
theorem stE_stop_sound [DecidableEq α] {T : List α} (hS : HasUniqueSentinel T)
    {j i : ℕ} (hj : j < T.length) (hstop : stE T j ≤ i) :
    ∀ j' ≤ j, ∀ v ∈ stNodes T, v <+: T.drop j' → v ≠ T.drop j' → j' + v.length ≤ i := by
  intro j' hj' v hv hpre hne
  have hj'_lt : j' < T.length := by omega
  have hdrop_ne : T.drop j' ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hv_lt : v.length < (T.drop j').length :=
    lt_of_le_of_ne hpre.length_le fun h => hne (hpre.eq_of_length h)
  have hv_sub := (stParent_spec T hdrop_ne).2.2.2 v hv hpre hv_lt
  have hmono := stE_mono hS hj' hj
  have := hv_sub.length_le
  unfold stE parentDepth at hmono hstop
  omega

/-! ## Section 6: Minmax Parsing Algorithm (`main.tex:594–628`) -/

/-- Dynamic node annotation `(minmax, txtpos, real)` on the suffix tree `ST(T)`
(`main.tex:598–604`). -/
@[ext]
structure STAnnot where
  /-- Minimum over seen occurrences of the maximum chain length (`⊤` = `+∞`). -/
  minmax : WithTop ℕ
  /-- Witness starting text position achieving `minmax` (`none` = `-1`). -/
  txtpos : Option ℕ
  /-- `true` once at least one complete occurrence `s + sd(v) ≤ i` has been processed. -/
  real : Bool
  deriving DecidableEq, Repr

/-- Initial annotation before any text positions are processed (`main.tex:604`):
`minmax = +∞`, `txtpos = -1`, `real = false`. -/
@[expose] def stAnnotInit : List α → STAnnot := fun _ => ⟨⊤, none, false⟩

/-- Range maximum `max C[lo .. hi - 1]` (or `0` when empty), implementing `RMQ(C, lo, hi - 1)`. -/
@[expose] def maxChainRange (C : List ℕ) (lo hi : ℕ) : ℕ :=
  ((C.drop lo).take (hi - lo)).foldl max 0

private theorem foldl_max_le_iff_st (xs : List ℕ) (init M : ℕ) :
    xs.foldl max init ≤ M ↔ init ≤ M ∧ ∀ x ∈ xs, x ≤ M := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]; tauto

/-- `maxChainRange C lo hi < c` (with `c > 0`) iff every `t ∈ [lo, min hi C.length)` has
`C[t] < c`. -/
theorem maxChainRange_lt_iff {C : List ℕ} {lo hi c : ℕ} (hc : 0 < c) :
    maxChainRange C lo hi < c ↔ ∀ t, lo ≤ t → t < hi → ∀ (ht : t < C.length), C[t]'ht < c := by
  have hiff : maxChainRange C lo hi < c ↔ maxChainRange C lo hi ≤ c - 1 := by omega
  rw [hiff]
  unfold maxChainRange
  rw [foldl_max_le_iff_st]
  simp only [Nat.zero_le, true_and]
  constructor
  · intro hall t ht1 ht2 htC
    have hmem : C[t]'htC ∈ (C.drop lo).take (hi - lo) := by
      rw [List.mem_iff_getElem]
      have hlen : ((C.drop lo).take (hi - lo)).length = min (hi - lo) (C.length - lo) := by
        rw [List.length_take, List.length_drop]
      refine ⟨t - lo, by omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    have := hall _ hmem; omega
  · intro hall x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hlen : ((C.drop lo).take (hi - lo)).length = min (hi - lo) (C.length - lo) := by
      rw [List.length_take, List.length_drop]
    have hlt : lo + k < C.length := by omega
    have hget : ((C.drop lo).take (hi - lo))[k]'hk = C[lo + k]'hlt := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget]
    have := hall (lo + k) (by omega) (by omega) hlt; omega

/-- Match `T[i..]` top-down in `ST(T)` starting at `v` (initially `[]`), descending to child `u`
matching `T[i + v.length]` whenever `ann u` has `minmax < c` (`main.tex:607–609`). -/
def minmaxDescend [DecidableEq α] (c : ℕ) (T : List α) (ann : List α → STAnnot) (i : ℕ) :
    ℕ → List α → List α
  | 0, v => v
  | fuel + 1, v =>
    match (stChildren T v).find? (fun u =>
        decide (u <+: T.drop i ∧ (ann u).minmax < (c : WithTop ℕ))) with
    | none => v
    | some u => minmaxDescend c T ann i fuel u

/-- Compute the next Minmax phrase at position `i < T.length` (`main.tex:607–609`). -/
@[expose] def minmaxMatch [DecidableEq α] (c : ℕ) (T : List α) (ann : List α → STAnnot)
    (i : ℕ) (hi : i < T.length) : Phrase α :=
  let v := minmaxDescend c T ann i T.length []
  if v = [] then
    ⟨0, 0, T[i]'hi⟩
  else
    let s := (ann v).txtpos.getD 0
    ⟨s, v.length, T.getD (i + v.length) (T[i]'hi)⟩

/-- Update the annotation of one node `v` on the leaf-to-root path of suffix `j` after processing
`C` up to `newEnd = i + ℓ + 1` (`main.tex:615–618`). -/
@[expose] def minmaxUpdateNode (C : List ℕ) (j : ℕ) (v : List α) (a : STAnnot) : STAnnot :=
  let m := maxChainRange C j (j + v.length)
  if j + v.length ≤ C.length then
    -- Realistic occurrence of `L(v)` (`j + sd(v) - 1 ≤ i + ℓ`)
    if !a.real then
      ⟨(m : WithTop ℕ), some j, true⟩
    else if (m : WithTop ℕ) < a.minmax then
      ⟨(m : WithTop ℕ), some j, true⟩
    else a
  else
    -- Optimistic prefix occurrence (`j + sd(v) - 1 > i + ℓ`)
    if !a.real then
      if (m : WithTop ℕ) < a.minmax then ⟨(m : WithTop ℕ), some j, false⟩ else a
    else a

/-- Walk the ancestors of `v` up to (excluding) root `[]`, updating annotations as long as
`i < j + cur.length` (`j + sd(cur) - 1 ≥ i`, `main.tex:615–618`). -/
def minmaxUpdatePath [DecidableEq α] (T : List α) (C : List ℕ) (i j : ℕ) :
    ℕ → List α → (List α → STAnnot) → (List α → STAnnot)
  | 0, _, ann => ann
  | fuel + 1, cur, ann =>
    if cur = [] ∨ j + cur.length ≤ i then ann
    else
      let ann' := Function.update ann cur (minmaxUpdateNode C j cur (ann cur))
      minmaxUpdatePath T C i j fuel (stParent T cur) ann'

/-- Backward suffix loop updating `ST(T)` annotations for `j` descending from `C.length - 1`
down to `0`, stopping once `j < i` and `stE T j ≤ i` (`main.tex:613–620`). -/
def minmaxUpdateLoop [DecidableEq α] (T : List α) (C : List ℕ) (i : ℕ) :
    ℕ → (List α → STAnnot) → (List α → STAnnot)
  | 0, ann => ann
  | rem + 1, ann =>
    let j := rem
    if j < i ∧ stE T j ≤ i then
      -- Only leaf `j` itself can still overlap `[i, C.length)`
      let leaf := T.drop j
      Function.update ann leaf (minmaxUpdateNode C j leaf (ann leaf))
    else
      let ann' := minmaxUpdatePath T C i j T.length (T.drop j) ann
      minmaxUpdateLoop T C i rem ann'

/-- Update all suffix-tree annotations after appending phrase `T[i..C.length - 1]`
(`main.tex:613–620`). -/
@[expose] def minmaxUpdate [DecidableEq α] (T : List α) (C : List ℕ) (i : ℕ)
    (ann : List α → STAnnot) : List α → STAnnot :=
  minmaxUpdateLoop T C i C.length ann

/-- Main loop of the Section 6 Minmax parser (`main.tex:594–621`). -/
def minmaxParseGo [DecidableEq α] (c : ℕ) (T : List α) :
    ℕ → List (Phrase α) → List ℕ → (List α → STAnnot) → List (Phrase α)
  | 0, ps, _, _ => ps
  | fuel + 1, ps, C, ann =>
    if h : C.length < T.length then
      let p := minmaxMatch c T ann C.length h
      let C' := extendChain C p
      let ann' := minmaxUpdate T C' C.length ann
      minmaxParseGo c T fuel (ps ++ [p]) C' ann'
    else
      ps

/-- Section 6 Minmax BAT-LZ parser (`main.tex:594–621`). -/
@[expose] def minmaxParse [DecidableEq α] (c : ℕ) (T : List α) : List (Phrase α) :=
  minmaxParseGo c T T.length [] [] stAnnotInit

/-- Clean functional specification of the Section 6 Minmax node annotation at prefix `C`:
returns `(m, some s, true)` for the minimum `maxChainRange C s (s + v.length)` over complete
occurrences `s + v.length ≤ C.length` of `v` if any exist, else the minimum optimistic
`maxChainRange C s C.length` over prefix occurrences `s < C.length` with `v <+: T.drop s`
(`main.tex:599–604`). -/
@[expose] def minmaxAnnotExact [DecidableEq α] (T : List α) (C : List ℕ) (v : List α) : STAnnot :=
  let full := (List.range C.length).filter fun s =>
    decide (s + v.length ≤ C.length ∧ v <+: T.drop s)
  if full ≠ [] then
    full.foldl (fun best s =>
      let m : WithTop ℕ := (maxChainRange C s (s + v.length) : WithTop ℕ)
      if m < best.minmax then ⟨m, some s, true⟩ else best) ⟨⊤, none, true⟩
  else
    let opt := (List.range C.length).filter fun s => decide (v <+: T.drop s)
    opt.foldl (fun best s =>
      let m : WithTop ℕ := (maxChainRange C s (s + v.length) : WithTop ℕ)
      if m < best.minmax then ⟨m, some s, false⟩ else best) ⟨⊤, none, false⟩

private theorem foldl_minmax_spec (C : List ℕ) (v : List α) (r : Bool) (xs : List ℕ)
    (init : STAnnot) (hinit_r : init.real = r)
    (hinit : init.minmax < ⊤ → ∃ s, init.txtpos = some s ∧
      init.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ) ∧ s ∈ xs)
    (P : ℕ → Prop) (hP : ∀ s ∈ xs, P s)
    (hinitP : init.minmax < ⊤ → ∀ s, init.txtpos = some s → P s) :
    let res := xs.foldl (fun best s =>
      let m : WithTop ℕ := (maxChainRange C s (s + v.length) : WithTop ℕ)
      if m < best.minmax then ⟨m, some s, r⟩ else best) init
    res.real = r ∧
    (res.minmax < ⊤ → ∃ s, res.txtpos = some s ∧ P s ∧
      res.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ)) ∧
    (∀ s ∈ xs, res.minmax ≤ (maxChainRange C s (s + v.length) : WithTop ℕ)) := by
  induction xs generalizing init with
  | nil =>
    refine ⟨hinit_r, fun hlt => ?_, fun _ h => by cases h⟩
    obtain ⟨s, _, _, hm⟩ := hinit hlt; cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    set m : WithTop ℕ := (maxChainRange C x (x + v.length) : WithTop ℕ)
    set nxt := if m < init.minmax then STAnnot.mk m (some x) r else init
    have hnxt_r : nxt.real = r := by dsimp only [nxt]; split_ifs <;> first | rfl | exact hinit_r
    have hnxt_le_m : nxt.minmax ≤ m := by
      dsimp only [nxt]; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
    have hnxt_le_init : nxt.minmax ≤ init.minmax := by
      dsimp only [nxt]; split_ifs with h <;> [exact le_of_lt h; exact le_rfl]
    have hstep_inv : ∀ (acc : STAnnot), acc.real = r →
        (acc.minmax < ⊤ → ∃ s, acc.txtpos = some s ∧ P s ∧
          acc.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ)) →
        ∀ ys : List ℕ, (∀ y ∈ ys, P y) →
        let res := ys.foldl (fun best s =>
          let m' : WithTop ℕ := (maxChainRange C s (s + v.length) : WithTop ℕ)
          if m' < best.minmax then ⟨m', some s, r⟩ else best) acc
        res.real = r ∧ res.minmax ≤ acc.minmax ∧
        (res.minmax < ⊤ → ∃ s, res.txtpos = some s ∧ P s ∧
          res.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ)) ∧
        (∀ y ∈ ys, res.minmax ≤ (maxChainRange C y (y + v.length) : WithTop ℕ)) := by
      intro acc hacc_r hacc_ex ys hPys
      induction ys generalizing acc with
      | nil => exact ⟨hacc_r, le_rfl, hacc_ex, fun _ h => by cases h⟩
      | cons y ys ihy =>
        simp only [List.foldl_cons]
        set my : WithTop ℕ := (maxChainRange C y (y + v.length) : WithTop ℕ)
        set acc' := if my < acc.minmax then STAnnot.mk my (some y) r else acc
        have hacc'_r : acc'.real = r := by
          dsimp only [acc']; split_ifs <;> first | rfl | exact hacc_r
        have hacc'_ex : acc'.minmax < ⊤ → ∃ s, acc'.txtpos = some s ∧ P s ∧
            acc'.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ) := by
          dsimp only [acc']; split_ifs
          · intro _; exact ⟨y, rfl, hPys y (List.mem_cons_self ..), rfl⟩
          · exact hacc_ex
        obtain ⟨hr', hle', hex', hall'⟩ := ihy acc' hacc'_r hacc'_ex
          (fun z hz => hPys z (List.mem_cons_of_mem _ hz))
        have hle_acc : acc'.minmax ≤ acc.minmax := by
          dsimp only [acc']; split_ifs with h <;> [exact le_of_lt h; exact le_rfl]
        have hle_my : acc'.minmax ≤ my := by
          dsimp only [acc']; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
        refine ⟨hr', le_trans hle' hle_acc, hex', fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_trans hle' hle_my
        · exact hall' z hz'
    have hnxt_ex : nxt.minmax < ⊤ → ∃ s, nxt.txtpos = some s ∧ P s ∧
        nxt.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ) := by
      dsimp only [nxt]; split_ifs
      · intro _; exact ⟨x, rfl, hP x (List.mem_cons_self ..), rfl⟩
      · intro hlt
        obtain ⟨s, hspos, hsm, _⟩ := hinit hlt
        exact ⟨s, hspos, hinitP hlt s hspos, hsm⟩
    obtain ⟨hr', hle', hex', hall'⟩ := hstep_inv nxt hnxt_r hnxt_ex xs
      (fun y hy => hP y (List.mem_cons_of_mem _ hy))
    refine ⟨hr', hex', fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact le_trans hle' hnxt_le_m
    · exact hall' s hs'

/-- Exact specification of `minmaxAnnotExact`: `real = true` iff a complete occurrence of `v`
exists inside `T[0..C.length - 1]`, and whenever `minmax < c` (for `c > 0`), `txtpos` yields a
valid source `s < C.length` with `v <+: T.drop s` and `maxChainRange C s (s + v.length) < c`
minimizing `maxChainRange` over all full (or optimistic) occurrences (`main.tex:599–604`). -/
theorem minmaxAnnotExact_spec [DecidableEq α] (T : List α) (C : List ℕ) (v : List α) :
    let a := minmaxAnnotExact T C v
    (a.real = true ↔ ∃ s < C.length, s + v.length ≤ C.length ∧ v <+: T.drop s) ∧
    (a.minmax < ⊤ →
      ∃ s < C.length, a.txtpos = some s ∧ v <+: T.drop s ∧
        (a.real = true → s + v.length ≤ C.length) ∧
        a.minmax = (maxChainRange C s (s + v.length) : WithTop ℕ)) ∧
    (∀ s < C.length, s + v.length ≤ C.length → v <+: T.drop s →
      a.minmax ≤ (maxChainRange C s (s + v.length) : WithTop ℕ)) := by
  unfold minmaxAnnotExact; dsimp only
  set full := (List.range C.length).filter fun s =>
    decide (s + v.length ≤ C.length ∧ v <+: T.drop s)
  by_cases hf : full ≠ []
  · rw [ite_eq_left hf]
    obtain ⟨hr, hex, hall⟩ := foldl_minmax_spec C v true full ⟨⊤, none, true⟩ rfl
      (fun h => absurd h (lt_irrefl ⊤))
      (fun s => s < C.length ∧ s + v.length ≤ C.length ∧ v <+: T.drop s)
      (fun s hs => by
        simp only [full, List.mem_filter, List.mem_range, decide_eq_true_iff] at hs
        exact ⟨hs.1, hs.2.1, hs.2.2⟩)
      (fun h => absurd h (lt_irrefl ⊤))
    refine ⟨⟨fun _ => ?_, fun _ => hr⟩, fun hlt => ?_, fun s hs hfull hv => ?_⟩
    · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil full hf
      simp only [full, List.mem_filter, List.mem_range, decide_eq_true_iff] at hs
      exact ⟨s, hs.1, hs.2.1, hs.2.2⟩
    · obtain ⟨s, hspos, ⟨hs1, hs2, hs3⟩, hsm⟩ := hex hlt
      exact ⟨s, hs1, hspos, hs3, fun _ => hs2, hsm⟩
    · apply hall s
      simp only [full, List.mem_filter, List.mem_range, decide_eq_true_iff]
      exact ⟨hs, hfull, hv⟩
  · rw [ite_eq_right hf]
    have hnil : full = [] := not_not.mp hf
    have hno_full : ¬∃ s < C.length, s + v.length ≤ C.length ∧ v <+: T.drop s := by
      rintro ⟨s, hs, h1, h2⟩
      have hmem : s ∈ full := by
        simp only [full, List.mem_filter, List.mem_range, decide_eq_true_iff]; exact ⟨hs, h1, h2⟩
      rw [hnil] at hmem; cases hmem
    set opt := (List.range C.length).filter fun s => decide (v <+: T.drop s)
    obtain ⟨hr, hex, _⟩ := foldl_minmax_spec C v false opt ⟨⊤, none, false⟩ rfl
      (fun h => absurd h (lt_irrefl ⊤))
      (fun s => s < C.length ∧ v <+: T.drop s)
      (fun s hs => by
        simp only [opt, List.mem_filter, List.mem_range, decide_eq_true_iff] at hs; exact hs)
      (fun h => absurd h (lt_irrefl ⊤))
    refine ⟨⟨(fun h => by rw [hr] at h; cases h), fun h => absurd h hno_full⟩, fun hlt => ?_,
      fun s hs h1 h2 => absurd ⟨s, hs, h1, h2⟩ hno_full⟩
    obtain ⟨s, hspos, ⟨hs1, hs2⟩, hsm⟩ := hex hlt
    exact ⟨s, hs1, hspos, hs2, (fun h => by rw [hr] at h; cases h), hsm⟩

/-- Section 6 Minmax parser driven by the exact suffix-tree annotation `minmaxAnnotExact`
(selecting at every step the longest suffix-tree node prefix with `minmax(v) < c` and its
best source `txtpos(v)`, `main.tex:594–621`). -/
def minmaxExactGo [DecidableEq α] (c : ℕ) (T : List α) :
    ℕ → List (Phrase α) → List ℕ → List (Phrase α)
  | 0, ps, _ => ps
  | fuel + 1, ps, C =>
    if h : C.length < T.length then
      let p := minmaxMatch c T (minmaxAnnotExact T C) C.length h
      minmaxExactGo c T fuel (ps ++ [p]) (extendChain C p)
    else ps

/-- Section 6 Minmax BAT-LZ parse (`main.tex:594–621`). -/
@[expose] def minmaxExactParse [DecidableEq α] (c : ℕ) (T : List α) : List (Phrase α) :=
  minmaxExactGo c T T.length [] []

private theorem minmaxDescend_spec [DecidableEq α] (c : ℕ) (T : List α) (ann : List α → STAnnot)
    (i fuel : ℕ) (v : List α)
    (hv_pre : v <+: T.drop i) (hv_ok : v = [] ∨ (ann v).minmax < (c : WithTop ℕ)) :
    let u := minmaxDescend c T ann i fuel v
    u <+: T.drop i ∧ (u = [] ∨ (ann u).minmax < (c : WithTop ℕ)) := by
  induction fuel generalizing v with
  | zero => exact ⟨hv_pre, hv_ok⟩
  | succ fuel ih =>
    simp only [minmaxDescend]
    cases hfind : (stChildren T v).find? (fun u =>
        decide (u <+: T.drop i ∧ (ann u).minmax < (c : WithTop ℕ))) with
    | none => exact ⟨hv_pre, hv_ok⟩
    | some u =>
      have hpred := List.find?_some hfind
      rw [decide_eq_true_iff] at hpred
      exact ih u hpred.1 (Or.inr hpred.2)

/-- Every single phrase chosen by `minmaxMatch c T (minmaxAnnotExact T C) i` is a valid leftward
BAT-LZ phrase extending `T[0..i-1]` (`main.tex:607–609`). -/
theorem minmaxMatch_valid [DecidableEq α] {c : ℕ} (hc : 0 < c) {T : List α}
    (hS : HasUniqueSentinel T) {C : List ℕ} (hC : ∀ x ∈ C, x ≤ c)
    (hi : C.length < T.length) :
    let p := minmaxMatch c T (minmaxAnnotExact T C) C.length hi
    IsLeftwardPhraseAt T C.length p ∧
    C.length + p.len ≤ T.length ∧
    ∀ x ∈ extendChain C p, x ≤ c := by
  set i := C.length
  have hi' : i < T.length := hi
  set ann := minmaxAnnotExact T C
  set v := minmaxDescend c T ann i T.length []
  obtain ⟨hv_pre, hv_ok⟩ := minmaxDescend_spec c T ann i T.length [] List.nil_prefix (Or.inl rfl)
  change v <+: T.drop i at hv_pre
  dsimp only [minmaxMatch]
  change IsLeftwardPhraseAt T i
      (if v = [] then ⟨0, 0, T[i]'hi⟩
       else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩) ∧
    i + (if v = [] then (⟨0, 0, T[i]'hi⟩ : Phrase α)
         else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩).len ≤ T.length ∧
    ∀ x ∈ extendChain C (if v = [] then ⟨0, 0, T[i]'hi⟩
      else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩), x ≤ c
  by_cases hv0 : v = []
  · rw [ite_eq_left hv0]
    refine ⟨⟨by simp [Phrase.len_eq_copyLen_add_one]; omega, by simp,
      fun h => by simp at h, fun _ h => by simp at h⟩,
      by simp [Phrase.len_eq_copyLen_add_one]; omega, fun x hx => ?_⟩
    rw [extendChain_of_copyLen_zero C (p := ⟨0, 0, T[i]'hi⟩) rfl] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hxC | rfl
    · exact hC x hxC
    · exact Nat.zero_le c
  · rw [ite_eq_right hv0]
    have hlt_c : (ann v).minmax < (c : WithTop ℕ) := hv_ok.resolve_left hv0
    have hlt_top : (ann v).minmax < ⊤ := lt_of_lt_of_le hlt_c le_top
    obtain ⟨s, hs_lt, hs_pos, hv_s, _, hsm⟩ := (minmaxAnnotExact_spec T C v).2.1 hlt_top
    have hm_lt : maxChainRange C s (s + v.length) < c := by
      rw [hsm] at hlt_c; exact WithTop.coe_lt_coe.mp hlt_c
    have hget_s : (ann v).txtpos.getD 0 = s := by rw [hs_pos]; rfl
    -- By `HasUniqueSentinel T`, `i + v.length < T.length` (no copy can include the sentinel)
    have hiv_lt : i + v.length < T.length := by
      by_contra hge
      have hlen_pre := hv_pre.length_le; simp only [List.length_drop] at hlen_pre
      have heq_drop : v = T.drop i := hv_pre.eq_of_length (by rw [List.length_drop]; omega)
      exact not_prefix_drop_of_ne hS hi (by dsimp only [i] at *; omega)
        (by dsimp only [i] at *; omega) (heq_drop ▸ hv_s)
    have hmatch : ∀ l < v.length, T[i + l]? = T[s + l]? := by
      intro l hl
      have hl_i : l < (T.drop i).length := lt_of_lt_of_le hl hv_pre.length_le
      have hl_s : l < (T.drop s).length := lt_of_lt_of_le hl hv_s.length_le
      have h1 : T[i + l]? = (T.drop i)[l]? := by rw [List.getElem?_drop]
      have h2 : T[s + l]? = (T.drop s)[l]? := by rw [List.getElem?_drop]
      rw [h1, h2, List.getElem?_eq_getElem hl_i, List.getElem?_eq_getElem hl_s,
        ← hv_pre.getElem hl, ← hv_s.getElem hl]
    have hchar : T.getD (i + v.length) (T[i]'hi) = T[i + v.length]'hiv_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv_lt, Option.getD_some]
    refine ⟨⟨by simp [Phrase.len_eq_copyLen_add_one]; dsimp only [i] at hiv_lt; omega,
      by rw [hchar, List.getElem?_eq_getElem hiv_lt],
      fun _ => by rw [hget_s]; exact hs_lt, fun l hl => by rw [hget_s]; exact hmatch l hl⟩,
      by simp [Phrase.len_eq_copyLen_add_one]; dsimp only [i] at hiv_lt; omega, fun x hx => ?_⟩
    simp only [extendChain_eq_append, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hx
    rcases hx with (hxC | ⟨l, hl, rfl⟩) | rfl
    · exact hC x hxC
    · rw [hget_s]
      have hper : C.length - s ≠ 0 := by omega
      rw [ite_eq_right hper]
      have hmod : l % (C.length - s) < C.length - s := Nat.mod_lt l (by omega)
      have hmod_le : l % (C.length - s) ≤ l := Nat.mod_le l (C.length - s)
      have hidx : s + l % (C.length - s) < C.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      have hlt_all := (maxChainRange_lt_iff hc).mp hm_lt (s + l % (C.length - s))
        (by omega) (by omega) hidx
      omega
    · exact Nat.zero_le c

/-- **Minmax BAT-LZ soundness (`main.tex:594–621`):** for every `c ≥ 1` and sentinel-terminated
text `T`, `minmaxExactParse c T` produces a valid `c`-BAT-LZ parse (`IsBATLZParse c T`). -/
theorem minmaxExactParse_isBATLZParse [DecidableEq α] {c : ℕ} (hc : 0 < c)
    {T : List α} (hS : HasUniqueSentinel T) :
    IsBATLZParse c T (minmaxExactParse c T) := by
  have hgo : ∀ (fuel : ℕ) (ps : List (Phrase α)) (C : List ℕ),
      C = chainLengths ps →
      totalLen ps ≤ T.length →
      T.length - totalLen ps ≤ fuel →
      (∀ k (hk : k < ps.length), IsLeftwardPhraseAt T (phraseStart ps k) ps[k]) →
      (∀ x ∈ C, x ≤ c) →
      IsBATLZParse c T (minmaxExactGo c T fuel ps C) := by
    intro fuel
    induction fuel with
    | zero =>
      intro ps C hC hle hrem hval hcb
      have htot : totalLen ps = T.length := by omega
      have hClen : C.length = T.length := by rw [hC, length_chainLengths, htot]
      simp only [minmaxExactGo]
      exact ⟨⟨htot, hval⟩, fun x hx => hcb x (hC ▸ hx)⟩
    | succ fuel ih =>
      intro ps C hC hle hrem hval hcb
      simp only [minmaxExactGo]
      by_cases hlt : C.length < T.length
      · rw [dite_eq_left hlt]
        set p := minmaxMatch c T (minmaxAnnotExact T C) C.length hlt
        obtain ⟨hp_val, hp_bound, hcb'⟩ := minmaxMatch_valid hc hS hcb hlt
        have hClen : C.length = totalLen ps := by rw [hC, length_chainLengths]
        have hp_b : totalLen ps + p.len ≤ T.length := by rw [← hClen]; exact hp_bound
        have htot' : totalLen (ps ++ [p]) = totalLen ps + p.len := by
          rw [totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
        have hp_pos : 1 ≤ p.len := Phrase.len_pos p
        apply ih (ps ++ [p]) (extendChain C p)
        · rw [chainLengths_append, List.foldl_cons, List.foldl_nil, hC]
        · omega
        · omega
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hkl : k < ps.length
          · rw [List.getElem_append_left hkl]
            have hst : phraseStart (ps ++ [p]) k = phraseStart ps k := by
              rw [phraseStart_eq_totalLen_take, phraseStart_eq_totalLen_take,
                List.take_append_of_le_length (by omega)]
            rw [hst]; exact hval k hkl
          · have hke : k = ps.length := by omega
            subst hke
            have hget : (ps ++ [p])[ps.length]'(by simp) = p := by simp
            rw [hget]
            have hst : phraseStart (ps ++ [p]) ps.length = C.length := by
              rw [phraseStart_eq_totalLen_take, List.take_left, hClen]
            rw [hst]; exact hp_val
        · exact hcb'
      · rw [dite_eq_right hlt]
        have hClen : C.length = totalLen ps := by rw [hC, length_chainLengths]
        exact ⟨⟨by omega, hval⟩, fun x hx => hcb x (hC ▸ hx)⟩
  exact hgo T.length [] [] rfl (Nat.zero_le _) (by simp [totalLen_nil]) (fun _ h => by cases h)
    (fun _ h => by cases h)

/-- Worst-case Minmax operation bound (`main.tex:623`): processing `z'` phrases over a text of
length `n` with `O(n)` suffixes × `O(n)` ancestors × `O(log n)` RMQ per node takes at most
`z' * n² * (Nat.log 2 n + 1) ≤ n³ * (Nat.log 2 n + 1)` operations. -/
theorem minmax_time_bound {z' n : ℕ} (hz : z' ≤ n) :
    z' * n * n * (Nat.log 2 n + 1) ≤ n ^ 3 * (Nat.log 2 n + 1) := by
  have h1 : z' * n * n ≤ n ^ 3 := by
    calc z' * n * n ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hz)
      _ = n ^ 3 := by simp [pow_succ]
  exact Nat.mul_le_mul_right _ h1

private theorem hasUniqueSentinel_of_decide (T : List α)
    (hne : T ≠ []) (h : ∀ j ∈ List.range (T.length - 1), T[j]? ≠ T[T.length - 1]?) :
    HasUniqueSentinel T := by
  refine ⟨hne, fun i hi => ?_⟩
  have hmem : i ∈ List.range (T.length - 1) := List.mem_range.mpr (by omega)
  have h1 := h i hmem
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by
    have := List.length_pos_of_ne_nil hne; omega)] at h1
  exact fun heq => h1 (congrArg some heq)

/-- **Example 1 (`\label{ex:greedier}`, `main.tex:585–588, 626–628`):**
On `T = "alabaralalabarda$"` with `c = 2`:
1. after the first three phrases `a | l | ab` (`C = [0, 0, 1, 0]`), the 4th phrase selected by
   Minmax is `ar` (`copyLen = 1`, `char = 'r'`) with source `0` (1-based `T[1]`, achieving
   `minmax("a") = 0 < 2`, avoiding `T[3]` whose chain length is `1`);
2. after adding phrase `ar` (`C' = [0, 0, 1, 0, 1, 0]`), the internal nodes `"abar"`, `"alabar"`,
   `"bar"`, and `"labar"` all transition to `real = true` (`j + sd(v) ≤ 6`);
3. the complete `minmaxExactParse 2 exAlabarText` yields a valid 7-phrase `2`-BAT-LZ parse
   (strictly smaller than the 8-phrase greedy parse `exAlabarGreedyC2Bad` of §6). -/
theorem example_greedier_alabaralalabarda :
    let T := exAlabarText
    let C3 : List ℕ := [0, 0, 1, 0]
    let p4 := minmaxMatch 2 T (minmaxAnnotExact T C3) 4 (by decide)
    let C4 := extendChain C3 p4
    p4 = ⟨0, 1, 'r'⟩ ∧
    (minmaxAnnotExact T C3 "abar".toList).real = false ∧
    (minmaxAnnotExact T C4 "abar".toList).real = true ∧
    (minmaxAnnotExact T C4 "alabar".toList).real = true ∧
    (minmaxAnnotExact T C4 "bar".toList).real = true ∧
    (minmaxAnnotExact T C4 "labar".toList).real = true ∧
    (minmaxExactParse 2 T).length = 7 ∧
    IsBATLZParse 2 T (minmaxExactParse 2 T) := by
  have hS : HasUniqueSentinel exAlabarText :=
    hasUniqueSentinel_of_decide exAlabarText (by decide) (by decide)
  have hbat := minmaxExactParse_isBATLZParse (c := 2) (by decide) hS
  refine ⟨Phrase.ext (by decide) (by decide) (by decide), by decide, by decide, by decide,
    by decide, by decide, by decide, hbat⟩

/-! ## Section 7: Overlap-Aware Greedier Parser (`main.tex:631–637`) -/

/-- Best overlap-aware `D`-witness among all occurrences `k < C.length` of node label `u`,
maximizing the achievable valid copy length `min (distToCBounded c T.length C k)
(lcpList (T.drop C.length) (T.drop k)).length` across both complete and overlapping occurrences
(`main.tex:635`). -/
@[expose] def bestDWitness [DecidableEq α] (c : ℕ) (T : List α) (C : List ℕ) (u : List α) :
    Option (ℕ × ℕ) :=
  let occs := (List.range C.length).filter fun k => decide (u <+: T.drop k)
  occs.foldl (fun best k =>
    let score := min (distToCBounded c T.length C k) (lcpList (T.drop C.length) (T.drop k)).length
    match best with
    | none => some (k, score)
    | some (_, bestScore) => if bestScore < score then some (k, score) else best) none

private theorem foldl_bestD_spec [DecidableEq α] (c : ℕ) (T : List α) (C : List ℕ)
    (xs : List ℕ) (init : Option (ℕ × ℕ)) (P : ℕ → Prop) (hP : ∀ k ∈ xs, P k)
    (hinit : ∀ k ℓ, init = some (k, ℓ) →
      P k ∧ ℓ = min (distToCBounded c T.length C k) (lcpList (T.drop C.length) (T.drop k)).length) :
    let f : ℕ → ℕ := fun k =>
      min (distToCBounded c T.length C k) (lcpList (T.drop C.length) (T.drop k)).length
    let res := xs.foldl (fun best k =>
      match best with
      | none => some (k, f k)
      | some (_, bestScore) => if bestScore < f k then some (k, f k) else best) init
    (∀ k ℓ, res = some (k, ℓ) → P k ∧ ℓ = f k) ∧
    (∀ x ∈ xs, ∃ k ℓ, res = some (k, ℓ) ∧ f x ≤ ℓ) := by
  let f : ℕ → ℕ := fun k =>
    min (distToCBounded c T.length C k) (lcpList (T.drop C.length) (T.drop k)).length
  change (∀ k ℓ, xs.foldl (fun best k => match best with
      | none => some (k, f k)
      | some (_, bestScore) => if bestScore < f k then some (k, f k) else best) init = some (k, ℓ) →
      P k ∧ ℓ = f k) ∧
    (∀ x ∈ xs, ∃ k ℓ, xs.foldl (fun best k => match best with
      | none => some (k, f k)
      | some (_, bestScore) => if bestScore < f k then some (k, f k) else best) init = some (k, ℓ) ∧
      f x ≤ ℓ)
  induction xs generalizing init with
  | nil => exact ⟨hinit, fun _ h => by cases h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    set nxt := match init with
      | none => some (x, f x)
      | some (_, bestScore) => if bestScore < f x then some (x, f x) else init
    have hnxt : ∀ k ℓ, nxt = some (k, ℓ) → P k ∧ ℓ = f k := by
      intro k ℓ h
      dsimp only [nxt] at h
      cases hinit_eq : init with
      | none =>
        rw [hinit_eq] at h; cases h; exact ⟨hP x (List.mem_cons_self ..), rfl⟩
      | some kd =>
        rw [hinit_eq] at h; dsimp only at h
        split_ifs at h
        · cases h; exact ⟨hP x (List.mem_cons_self ..), rfl⟩
        · exact hinit k ℓ (hinit_eq.trans h)
    have hnxt_ge : ∃ k ℓ, nxt = some (k, ℓ) ∧ f x ≤ ℓ := by
      dsimp only [nxt]
      cases hinit_eq : init with
      | none => exact ⟨x, f x, rfl, le_rfl⟩
      | some kd =>
        dsimp only; split_ifs with h
        · exact ⟨x, f x, rfl, le_rfl⟩
        · exact ⟨kd.1, kd.2, rfl, not_lt.mp h⟩
    have hmono : ∀ (ys : List ℕ) (acc : Option (ℕ × ℕ)) (k₀ ℓ₀ : ℕ),
        acc = some (k₀, ℓ₀) →
        ∃ k ℓ, ys.foldl (fun best k => match best with
          | none => some (k, f k)
          | some (_, bestScore) => if bestScore < f k then some (k, f k) else best) acc =
            some (k, ℓ) ∧ ℓ₀ ≤ ℓ := by
      intro ys; induction ys with
      | nil => intro acc k₀ ℓ₀ h; exact ⟨k₀, ℓ₀, h, le_rfl⟩
      | cons y ys ihy =>
        intro acc k₀ ℓ₀ h
        simp only [List.foldl_cons, h]
        split_ifs with hlt
        · obtain ⟨k, ℓ, heq, hle⟩ := ihy _ y (f y) rfl
          exact ⟨k, ℓ, heq, le_trans (le_of_lt hlt) hle⟩
        · exact ihy _ k₀ ℓ₀ rfl
    obtain ⟨hres, hall⟩ := ih nxt (fun y hy => hP y (List.mem_cons_of_mem _ hy)) hnxt
    refine ⟨hres, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · obtain ⟨k₀, ℓ₀, hne, hfx⟩ := hnxt_ge
      obtain ⟨k, ℓ, hfe, hle⟩ := hmono xs nxt k₀ ℓ₀ hne
      exact ⟨k, ℓ, hfe, le_trans hfx hle⟩
    · exact hall y hy'

/-- Compute the next Greedier phrase at `i = C.length < T.length` (`main.tex:633–636`):
1. descend `ST(T)` via `minmaxDescend` to the deepest admissible node `v` (`minmax(v) < c`);
2. inspect the unique outgoing child `u` whose edge starts with `T[i + v.length]` (if any) and
   extract its best overlap-aware witness `(k, ℓ) := bestDWitness c T C u`;
3. if `v.length < ℓ`, extend down edge `(v, u)` to length `ℓ` with source `k`, otherwise output
   `(txtpos(v), v.length, T[i + v.length])`. -/
@[expose] def greedierMatch [DecidableEq α] (c : ℕ) (T : List α) (C : List ℕ)
    (hi : C.length < T.length) : Phrase α :=
  let i := C.length
  let ann := minmaxAnnotExact T C
  let v := minmaxDescend c T ann i T.length []
  let ch := T[i + v.length]?
  match (stChildren T v).find? (fun u => decide (u[v.length]? = ch)) with
  | some u =>
    match bestDWitness c T C u with
    | some (k, ℓ) =>
      if v.length < ℓ then
        ⟨k, ℓ, T.getD (i + ℓ) (T[i]'hi)⟩
      else if v = [] then ⟨0, 0, T[i]'hi⟩
      else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩
    | none =>
      if v = [] then ⟨0, 0, T[i]'hi⟩
      else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩
  | none =>
    if v = [] then ⟨0, 0, T[i]'hi⟩
    else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩

/-- Main loop of the Section 7 overlap-aware Greedier parser (`main.tex:631–637`). -/
def greedierParseGo [DecidableEq α] (c : ℕ) (T : List α) :
    ℕ → List (Phrase α) → List ℕ → List (Phrase α)
  | 0, ps, _ => ps
  | fuel + 1, ps, C =>
    if h : C.length < T.length then
      let p := greedierMatch c T C h
      greedierParseGo c T fuel (ps ++ [p]) (extendChain C p)
    else ps

/-- Section 7 overlap-aware Greedier parser (`main.tex:631–637`). -/
@[expose] def greedierParse [DecidableEq α] (c : ℕ) (T : List α) : List (Phrase α) :=
  greedierParseGo c T T.length [] []

private theorem minmaxDescend_maximality [DecidableEq α] (c : ℕ) (T : List α)
    (ann : List α → STAnnot) (i : ℕ) :
    ∀ fuel v, (T.drop i).length - v.length ≤ fuel → v <+: T.drop i →
      (v = [] ∨ (ann v).minmax < (c : WithTop ℕ)) →
      minmaxDescend c T ann i fuel v ∈ stNodes T →
      minmaxDescend c T ann i fuel v <+: T.drop i ∧
      (minmaxDescend c T ann i fuel v = [] ∨
        (ann (minmaxDescend c T ann i fuel v)).minmax < (c : WithTop ℕ)) ∧
      ∀ u ∈ stChildren T (minmaxDescend c T ann i fuel v),
        u <+: T.drop i → ¬((ann u).minmax < (c : WithTop ℕ)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hrem hpre hok _
    simp only [minmaxDescend]
    refine ⟨hpre, hok, fun u hu hupre _ => ?_⟩
    simp only [stChildren, List.mem_filter, decide_eq_true_iff] at hu
    have hlt := (stParent_spec T hu.2.1).2.2.1
    rw [hu.2.2] at hlt
    have hle := hupre.length_le; omega
  | succ fuel ih =>
    intro v hrem hpre hok hw_mem
    simp only [minmaxDescend] at hw_mem ⊢
    cases hfind : (stChildren T v).find? (fun u =>
        decide (u <+: T.drop i ∧ (ann u).minmax < (c : WithTop ℕ))) with
    | none =>
      refine ⟨hpre, hok, fun u hu hupre hult => ?_⟩
      have hbad := List.find?_eq_none.mp hfind u hu
      simp only [decide_eq_true_iff] at hbad
      exact hbad ⟨hupre, hult⟩
    | some u =>
      have hu_mem : u ∈ stChildren T v := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      rw [decide_eq_true_iff] at hpred
      simp only [stChildren, List.mem_filter, decide_eq_true_iff] at hu_mem
      have hlt := (stParent_spec T hu_mem.2.1).2.2.1
      rw [hu_mem.2.2] at hlt
      rw [hfind] at hw_mem
      exact ih u (by omega) hpred.1 (Or.inr hpred.2) hw_mem

private theorem minmaxDescend_mem [DecidableEq α] (c : ℕ) (T : List α)
    (ann : List α → STAnnot) (i fuel : ℕ) (v : List α) (hv : v ∈ stNodes T) :
    minmaxDescend c T ann i fuel v ∈ stNodes T := by
  induction fuel generalizing v with
  | zero => exact hv
  | succ fuel ih =>
    simp only [minmaxDescend]
    cases hfind : (stChildren T v).find? (fun u =>
        decide (u <+: T.drop i ∧ (ann u).minmax < (c : WithTop ℕ))) with
    | none => exact hv
    | some u =>
      have hu := List.mem_of_find?_eq_some hfind
      simp only [stChildren, List.mem_filter] at hu
      exact ih u hu.1

/-- Every phrase selected by `greedierMatch` is a valid greedy BAT-LZ phrase: it is valid,
respects chain length `≤ c`, and no strictly longer prefix of `T[i..]` is valid
(`main.tex:635–636`). -/
theorem greedierMatch_spec [DecidableEq α] {c : ℕ} (hc : 0 < c) {T : List α}
    (hS : HasUniqueSentinel T) {C : List ℕ} (hC : ∀ x ∈ C, x ≤ c)
    (hi : C.length < T.length) :
    let p := greedierMatch c T C hi
    IsLeftwardPhraseAt T C.length p ∧
    C.length + p.len ≤ T.length ∧
    (∀ x ∈ extendChain C p, x ≤ c) ∧
    (∀ ℓ' > p.copyLen, ¬IsValidPrefix c T C ℓ') := by
  set i := C.length
  have hi' : i < T.length := hi
  set ann := minmaxAnnotExact T C
  set v := minmaxDescend c T ann i T.length []
  have hv_mem : v ∈ stNodes T := minmaxDescend_mem c T ann i T.length [] (nil_mem_stNodes T)
  obtain ⟨hv_pre, hv_ok, _⟩ := minmaxDescend_maximality c T ann i T.length []
    (by simp [List.length_drop]) List.nil_prefix (Or.inl rfl) hv_mem
  change v <+: T.drop i at hv_pre
  have hv_lt_drop : v.length < (T.drop i).length := by
    by_cases hv0 : v = []
    · rw [hv0]; simp only [List.length_nil, List.length_drop]; dsimp only [i]; omega
    · have hlt_c : (ann v).minmax < (c : WithTop ℕ) := hv_ok.resolve_left hv0
      obtain ⟨s, hs_lt, _, hv_s, _, _⟩ :=
        (minmaxAnnotExact_spec T C v).2.1 (lt_of_lt_of_le hlt_c le_top)
      have hs_lt' : s < i := hs_lt
      have hle := hv_pre.length_le
      by_contra hge
      have heq : v = T.drop i := hv_pre.eq_of_length (by omega)
      exact not_prefix_drop_of_ne hS hi' (by omega) (by omega) (heq ▸ hv_s)
  have hiv_lt : i + v.length < T.length := by simp only [List.length_drop] at hv_lt_drop; omega
  have hbase_valid : IsLeftwardPhraseAt T i
      (if v = [] then ⟨0, 0, T[i]'hi⟩
       else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩) ∧
      i + (if v = [] then (⟨0, 0, T[i]'hi⟩ : Phrase α)
           else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩).len ≤
        T.length ∧
      ∀ x ∈ extendChain C (if v = [] then ⟨0, 0, T[i]'hi⟩
        else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩), x ≤ c := by
    simpa [minmaxMatch, i, ann, v] using minmaxMatch_valid hc hS hC hi
  have hchild_exists : ∃ u ∈ stChildren T v, u <+: T.drop i := by
    have hstep_up : ∀ (fuel : ℕ) (w : List α), w ∈ stNodes T → v <+: w → v.length < w.length →
        w <+: T.drop i → w.length - v.length ≤ fuel →
        ∃ u ∈ stChildren T v, u <+: T.drop i ∧ u <+: w := by
      intro fuel
      induction fuel with
      | zero => intro w _ _ hlt _ hle; omega
      | succ fuel ih =>
        intro w hw_mem hvw hlt hw_pre hrem
        have hw_ne : w ≠ [] := fun h => by subst h; simp at hlt
        obtain ⟨hp_mem, hp_pre, hp_lt, hp_max⟩ := stParent_spec T hw_ne
        by_cases hpv : stParent T w = v
        · refine ⟨w, ?_, hw_pre, List.prefix_refl _⟩
          simp only [stChildren, List.mem_filter, decide_eq_true_iff]
          exact ⟨hw_mem, hw_ne, hpv⟩
        · have hv_sub := hp_max v hv_mem hvw hlt
          have hv_lt_p : v.length < (stParent T w).length :=
            lt_of_le_of_ne hv_sub.length_le fun h => hpv (hv_sub.eq_of_length h).symm
          obtain ⟨u, hu_ch, hu_i, hu_p⟩ := ih (stParent T w) hp_mem hv_sub hv_lt_p
            (hp_pre.trans hw_pre) (by omega)
          exact ⟨u, hu_ch, hu_i, hu_p.trans hp_pre⟩
    obtain ⟨u, hu_ch, hu_i, _⟩ := hstep_up (T.drop i).length (T.drop i) (drop_mem_stNodes hi)
      hv_pre hv_lt_drop (List.prefix_refl _) (Nat.sub_le _ _)
    exact ⟨u, hu_ch, hu_i⟩
  obtain ⟨u₀, hu₀_ch, hu₀_i⟩ := hchild_exists
  have hu₀_len : v.length < u₀.length := by
    simp only [stChildren, List.mem_filter, decide_eq_true_iff] at hu₀_ch
    have h := (stParent_spec T hu₀_ch.2.1).2.2.1; rwa [hu₀_ch.2.2] at h
  have hu₀_ch_eq : u₀[v.length]? = T[i + v.length]? := by
    rw [List.getElem?_eq_getElem hu₀_len, List.getElem?_eq_getElem hiv_lt,
      ← List.getElem_drop (i := i) (j := v.length), hu₀_i.getElem hu₀_len]
  have hfind_u₀ : (stChildren T v).find? (fun u => decide (u[v.length]? = T[i + v.length]?)) =
      some u₀ := by
    cases hfd : (stChildren T v).find? (fun u => decide (u[v.length]? = T[i + v.length]?)) with
    | none =>
      have hbad := List.find?_eq_none.mp hfd u₀ hu₀_ch
      simp [hu₀_ch_eq] at hbad
    | some u =>
      have hu_ch := List.mem_of_find?_eq_some hfd
      have hu_eq := List.find?_some hfd
      rw [decide_eq_true_iff] at hu_eq
      by_contra hne
      have hne' : u ≠ u₀ := fun h => hne (by rw [h])
      obtain ⟨hl1, hl2, hdiff⟩ := stChildren_first_char_nodup hS hu_ch hu₀_ch hne'
      rw [List.getElem?_eq_getElem hl1, ← hu₀_ch_eq, List.getElem?_eq_getElem hl2,
        Option.some.injEq] at hu_eq
      exact hdiff hu_eq
  have hvalid_imp_u₀ : ∀ ℓ', v.length < ℓ' → IsValidPrefix c T C ℓ' →
      ∃ s < i, u₀ <+: T.drop s ∧ ℓ' ≤ (lcpList (T.drop i) (T.drop s)).length ∧
        ℓ' ≤ distToCBounded c T.length C s := by
    rintro ℓ' hℓ'_gt ⟨hbound, h0 | ⟨s, hsi, hmatch, hchain⟩⟩
    · omega
    · have hpre_s : (T.drop i).take ℓ' <+: T.drop s := by
        rw [List.prefix_iff_eq_take]
        have hlen : ((T.drop i).take ℓ').length = ℓ' := by simp; omega
        rw [hlen]
        have hs_le : s + ℓ' ≤ T.length := by
          by_contra hgt
          have h1 := hmatch (ℓ' - 1) (by omega)
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega)] at h1
          cases h1
        refine List.ext_getElem (by simp; omega) fun l hl1 hl2 => ?_
        have hl : l < ℓ' := by simp only [List.length_take, List.length_drop] at hl1; omega
        have h1 := hmatch l hl
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
        simpa [List.getElem_take, List.getElem_drop] using Option.some.inj h1
      set q := lcpList (T.drop i) (T.drop s)
      have hq_i : q <+: T.drop i := lcpList_prefix_left _ _
      have hq_s : q <+: T.drop s := lcpList_prefix_right _ _
      have hq_len : ℓ' ≤ q.length := by
        have h := (prefix_lcpList (List.take_prefix ℓ' (T.drop i)) hpre_s).length_le
        simp only [List.length_take, List.length_drop] at h; dsimp only [q]; omega
      have hq_mem : q ∈ stNodes T := by
        unfold stNodes; rw [List.mem_eraseDups]
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.mem_flatMap, List.mem_filter, decide_eq_true_iff, ne_eq]
        exact Or.inr (Or.inr ⟨i, hi, s, ⟨by omega, by omega⟩, rfl⟩)
      have hu₀_q : u₀ <+: q := by
        rcases List.prefix_or_prefix_of_prefix hu₀_i hq_i with h | h
        · exact h
        · by_contra hnot
          have hq_lt_u₀ : q.length < u₀.length := lt_of_le_of_ne h.length_le fun heq =>
            hnot (by rw [h.eq_of_length heq])
          simp only [stChildren, List.mem_filter, decide_eq_true_iff] at hu₀_ch
          have hsub := (stParent_spec T hu₀_ch.2.1).2.2.2 q hq_mem h hq_lt_u₀
          rw [hu₀_ch.2.2] at hsub; have := hsub.length_le; omega
      have hd_ge : ℓ' ≤ distToCBounded c T.length C s :=
        (le_distToCBounded_iff (by omega)).mpr ((le_distToC_iff hC).mpr
          ((chain_bound_iff_forall_lt hsi).mp hchain))
      exact ⟨s, hsi, hu₀_q.trans hq_s, hq_len, hd_ge⟩
  set base : Phrase α := if v = [] then ⟨0, 0, T[i]'hi⟩
    else ⟨(ann v).txtpos.getD 0, v.length, T.getD (i + v.length) (T[i]'hi)⟩
  have hbase_copy : base.copyLen = v.length := by
    dsimp only [base]
    by_cases hv0 : v = []
    · rw [ite_eq_left hv0, hv0]; rfl
    · rw [ite_eq_right hv0]
  have hgm_eq : greedierMatch c T C hi =
      match bestDWitness c T C u₀ with
      | some (k, ℓ) =>
        if v.length < ℓ then (⟨k, ℓ, T.getD (i + ℓ) (T[i]'hi)⟩ : Phrase α) else base
      | none => base := by
    unfold greedierMatch
    change (match (stChildren T v).find? (fun u => decide (u[v.length]? = T[i + v.length]?)) with
      | some u =>
        match bestDWitness c T C u with
        | some (k, ℓ) =>
          if v.length < ℓ then (⟨k, ℓ, T.getD (i + ℓ) (T[i]'hi)⟩ : Phrase α) else base
        | none => base
      | none => base) = _
    rw [hfind_u₀]
  change IsLeftwardPhraseAt T i (greedierMatch c T C hi) ∧
    i + (greedierMatch c T C hi).len ≤ T.length ∧
    (∀ x ∈ extendChain C (greedierMatch c T C hi), x ≤ c) ∧
    (∀ ℓ' > (greedierMatch c T C hi).copyLen, ¬IsValidPrefix c T C ℓ')
  rw [hgm_eq]
  obtain ⟨hbest_ok, hbest_max⟩ := foldl_bestD_spec c T C
    ((List.range i).filter fun k => decide (u₀ <+: T.drop k)) none
    (fun k => k < i ∧ u₀ <+: T.drop k)
    (fun k hk => by simp only [List.mem_filter, List.mem_range, decide_eq_true_iff] at hk; exact hk)
    (fun _ _ h => by cases h)
  cases hbw : bestDWitness c T C u₀ with
  | none =>
    refine ⟨hbase_valid.1, hbase_valid.2.1, hbase_valid.2.2, fun ℓ' hℓ' hvld => ?_⟩
    have hvlen : v.length < ℓ' := by rw [hbase_copy] at hℓ'; exact hℓ'
    obtain ⟨s, hsi, hu₀_s, _, _⟩ := hvalid_imp_u₀ ℓ' hvlen hvld
    have hs_mem : s ∈ (List.range i).filter fun k => decide (u₀ <+: T.drop k) := by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_iff]; exact ⟨hsi, hu₀_s⟩
    obtain ⟨_, _, heq, _⟩ := hbest_max s hs_mem
    unfold bestDWitness at hbw; rw [hbw] at heq; cases heq
  | some kℓ =>
    rcases kℓ with ⟨k, ℓ⟩
    dsimp only
    obtain ⟨⟨hk_lt, _⟩, hℓ_eq⟩ := hbest_ok k ℓ (by simpa [bestDWitness] using hbw)
    by_cases hlt_ℓ : v.length < ℓ
    · rw [ite_eq_left hlt_ℓ]
      have hℓ_lcp : ℓ ≤ (lcpList (T.drop i) (T.drop k)).length := hℓ_eq ▸ Nat.min_le_right _ _
      have hℓ_d : ℓ ≤ distToCBounded c T.length C k := hℓ_eq ▸ Nat.min_le_left _ _
      have hℓ_lt_i : i + ℓ < T.length := by
        have h1 : (lcpList (T.drop i) (T.drop k)).length < (T.drop i).length := by
          have hle := (lcpList_prefix_left (T.drop i) (T.drop k)).length_le
          by_contra hge
          have heq := (lcpList_prefix_left (T.drop i) (T.drop k)).eq_of_length (by omega)
          exact not_prefix_drop_of_ne hS hi' (by omega) (by omega)
            (heq ▸ lcpList_prefix_right (T.drop i) (T.drop k))
        simp only [List.length_drop] at h1; omega
      have hmatch : ∀ l < ℓ, T[i + l]? = T[k + l]? := by
        intro l hl
        have hpl := lcpList_prefix_left (T.drop i) (T.drop k)
        have hpr := lcpList_prefix_right (T.drop i) (T.drop k)
        have hl1 : l < (lcpList (T.drop i) (T.drop k)).length := by omega
        rw [← List.getElem?_drop, ← List.getElem?_drop,
          List.getElem?_eq_getElem (lt_of_lt_of_le hl1 hpl.length_le),
          List.getElem?_eq_getElem (lt_of_lt_of_le hl1 hpr.length_le),
          ← hpl.getElem hl1, ← hpr.getElem hl1]
      have hchar : T.getD (i + ℓ) (T[i]'hi) = T[i + ℓ]'hℓ_lt_i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hℓ_lt_i, Option.getD_some]
      have hchain : ∀ l < ℓ, C.getD (k + l % (i - k)) 0 + 1 ≤ c := by
        rw [chain_bound_iff_forall_lt hk_lt]
        exact (le_distToC_iff hC).mp ((le_distToCBounded_iff (by omega)).mp hℓ_d)
      refine ⟨⟨by simp [Phrase.len_eq_copyLen_add_one]; omega,
        by rw [hchar, List.getElem?_eq_getElem hℓ_lt_i], fun _ => hk_lt, hmatch⟩,
        by simp [Phrase.len_eq_copyLen_add_one]; omega, fun x hx => ?_, fun ℓ' hℓ' hvld => ?_⟩
      · simp only [extendChain_eq_append, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton] at hx
        rcases hx with (hxC | ⟨l, hl, rfl⟩) | rfl
        · exact hC x hxC
        · rw [ite_eq_right (by omega : C.length - k ≠ 0)]; exact hchain l hl
        · exact Nat.zero_le c
      · dsimp only at hℓ'
        obtain ⟨s, hsi, hu₀_s, hq_len, hd_ge⟩ := hvalid_imp_u₀ ℓ' (by omega) hvld
        have hs_mem : s ∈ (List.range i).filter fun k => decide (u₀ <+: T.drop k) := by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_iff]; exact ⟨hsi, hu₀_s⟩
        obtain ⟨k', ℓ'', heq, hle⟩ := hbest_max s hs_mem
        unfold bestDWitness at hbw; rw [hbw] at heq
        have hℓ'' : ℓ'' = ℓ := (Prod.mk.inj (Option.some.inj heq)).2.symm
        subst hℓ''
        dsimp only at hle; dsimp only [i] at hq_len
        have : ℓ' ≤ min (distToCBounded c T.length C s)
            (lcpList (T.drop C.length) (T.drop s)).length := le_min hd_ge hq_len
        omega
    · rw [ite_eq_right hlt_ℓ]
      refine ⟨hbase_valid.1, hbase_valid.2.1, hbase_valid.2.2, fun ℓ' hℓ' hvld => ?_⟩
      obtain ⟨s, hsi, hu₀_s, hq_len, hd_ge⟩ :=
        hvalid_imp_u₀ ℓ' (hbase_copy ▸ hℓ') hvld
      have hs_mem : s ∈ (List.range i).filter fun k => decide (u₀ <+: T.drop k) := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_iff]; exact ⟨hsi, hu₀_s⟩
      obtain ⟨k', ℓ'', heq, hle⟩ := hbest_max s hs_mem
      unfold bestDWitness at hbw; rw [hbw] at heq
      have hℓ'' : ℓ'' = ℓ := (Prod.mk.inj (Option.some.inj heq)).2.symm
      subst hℓ''
      dsimp only at hle; dsimp only [i] at hq_len
      have : ℓ' ≤ min (distToCBounded c T.length C s)
          (lcpList (T.drop C.length) (T.drop s)).length := le_min hd_ge hq_len
      omega

/-- **Section 7 Greedier optimality (`main.tex:631–637`):** for every `c ≥ 1` and
sentinel-terminated text `T`, `greedierParse c T` produces a genuine greedy `c`-BAT-LZ parse
(`IsGreedyBATLZParse c T`). -/
theorem greedierParse_isGreedyBATLZParse [DecidableEq α] {c : ℕ} (hc : 0 < c)
    {T : List α} (hS : HasUniqueSentinel T) :
    IsGreedyBATLZParse c T (greedierParse c T) := by
  have hgo : ∀ (fuel : ℕ) (ps : List (Phrase α)) (C : List ℕ),
      C = chainLengths ps →
      totalLen ps ≤ T.length →
      T.length - totalLen ps ≤ fuel →
      (∀ k (hk : k < ps.length), IsLeftwardPhraseAt T (phraseStart ps k) ps[k]) →
      (∀ x ∈ C, x ≤ c) →
      (∀ k (hk : k < ps.length) (ℓ' : ℕ), phraseStart ps k + ℓ' < T.length →
        IsValidPrefix c T (chainLengths (ps.take k)) ℓ' → ℓ' ≤ ps[k].copyLen) →
      IsGreedyBATLZParse c T (greedierParseGo c T fuel ps C) := by
    intro fuel
    induction fuel with
    | zero =>
      intro ps C hC hle hrem hval hcb hmax
      have htot : totalLen ps = T.length := by omega
      simp only [greedierParseGo]
      exact ⟨⟨⟨htot, hval⟩, fun x hx => hcb x (hC ▸ hx)⟩, hmax⟩
    | succ fuel ih =>
      intro ps C hC hle hrem hval hcb hmax
      simp only [greedierParseGo]
      by_cases hlt : C.length < T.length
      · rw [dite_eq_left hlt]
        set p := greedierMatch c T C hlt
        obtain ⟨hp_val, hp_bound, hcb', hp_max⟩ := greedierMatch_spec hc hS hcb hlt
        have hClen : C.length = totalLen ps := by rw [hC, length_chainLengths]
        have hp_b : totalLen ps + p.len ≤ T.length := by rw [← hClen]; exact hp_bound
        have htot' : totalLen (ps ++ [p]) = totalLen ps + p.len := by
          rw [totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
        have hp_pos : 1 ≤ p.len := Phrase.len_pos p
        apply ih (ps ++ [p]) (extendChain C p)
        · rw [chainLengths_append, List.foldl_cons, List.foldl_nil, hC]
        · omega
        · omega
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hkl : k < ps.length
          · rw [List.getElem_append_left hkl, phraseStart_eq_totalLen_take,
              List.take_append_of_le_length (by omega), ← phraseStart_eq_totalLen_take]
            exact hval k hkl
          · have hke : k = ps.length := by omega
            subst hke
            rw [show (ps ++ [p])[ps.length]'(by simp) = p by simp,
              phraseStart_eq_totalLen_take, List.take_left, ← hClen]
            exact hp_val
        · exact hcb'
        · intro k hk ℓ' hlt' hvld
          rw [List.length_append, List.length_singleton] at hk
          by_cases hkl : k < ps.length
          · rw [List.getElem_append_left hkl]
            have htk : (ps ++ [p]).take k = ps.take k := List.take_append_of_le_length (by omega)
            rw [htk] at hvld
            rw [phraseStart_eq_totalLen_take, htk, ← phraseStart_eq_totalLen_take] at hlt'
            exact hmax k hkl ℓ' hlt' hvld
          · have hke : k = ps.length := by omega
            subst hke
            rw [show (ps ++ [p])[ps.length]'(by simp) = p by simp]
            rw [List.take_left, ← hC] at hvld
            by_contra hgt
            exact hp_max ℓ' (Nat.lt_of_not_ge hgt) hvld
      · rw [dite_eq_right hlt]
        have hClen : C.length = totalLen ps := by rw [hC, length_chainLengths]
        exact ⟨⟨⟨by omega, hval⟩, fun x hx => hcb x (hC ▸ hx)⟩, hmax⟩
  exact hgo T.length [] [] rfl (Nat.zero_le _) (by simp [totalLen_nil])
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

/-- Concrete witness for the Section 7 overlapping-occurrence subtlety (`main.tex:635–636`):
on `T = "abaaaac$"` with `c = 1`, after the first three phrases `a | b | aa` (`C = [0, 0, 1, 0]`):
1. node `u = "aa"` already has `real("aa") = true` (complete occurrence `s = 2`, `D[2] = 0`) and
   `minmax("aa") = 1 = c`;
2. yet the overlapping occurrence `s = 3` (`u <+: T.drop 3`, `s + 2 > 4`) has `D[3] = 8` (`∞`) and
   makes prefix length `ℓ = 2` (`"aa"`) valid at `i = 4` (`IsValidPrefix 1 T C 2`);
3. therefore gating `D`-witness updates on `real(u) = false` misses `s = 3`, whereas the
   overlap-aware `greedierParse 1 T` chooses copy length `2` at `i = 4` and satisfies
   `IsGreedyBATLZParse 1 T`. -/
theorem greedier_real_guard_witness :
    let T := "abaaaac$".toList.map Char.toNat
    let C : List ℕ := [0, 0, 1, 0]
    let u := "aa".toList.map Char.toNat
    (minmaxAnnotExact T C u).real = true ∧
    (minmaxAnnotExact T C u).minmax = (1 : WithTop ℕ) ∧
    distToCBounded 1 T.length C 2 = 0 ∧
    distToCBounded 1 T.length C 3 = T.length ∧
    IsValidPrefix 1 T C 2 ∧
    (greedierMatch 1 T C (by decide)).copyLen = 2 ∧
    IsGreedyBATLZParse 1 T (greedierParse 1 T) := by
  have hS : HasUniqueSentinel ("abaaaac$".toList.map Char.toNat) :=
    hasUniqueSentinel_of_decide _ (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, ⟨by decide, Or.inr ⟨3, by decide,
    fun l hl => by rcases l with _ | _ | l <;> first | decide | omega,
    fun l hl => by rcases l with _ | _ | l <;> first | decide | omega⟩⟩,
    by decide, greedierParse_isGreedyBATLZParse (c := 1) (by decide) hS⟩

end Papers.arxiv_2403_09893

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samanyu Ganesh, Lanxuan Xia, Bole Ying,
   "More results on stack-sorting for set partitions", arXiv:2408.05377 (v1),
   https://arxiv.org/abs/2408.05377v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import TauCeti.Order.Partition.Finpartition

/-!
# Preliminaries on Sock Sequences, Set Partitions, and Deterministic Stack-Sorting

This module develops, under standard Lean axioms, the foundational definitions, canonical
bijections, and structural decomposition lemmas for sock sequences, set partitions of `[n]`, and
pattern-avoiding deterministic stack-sorting algorithms studied by Ganesh, Xia, and Ying
(`arXiv:2408.05377v1`).

## Main declarations

- `Papers.arxiv_2408_05377.standardize`, `Papers.arxiv_2408_05377.SockEquiv`,
  `Papers.arxiv_2408_05377.OrderIsoSock`, `Papers.arxiv_2408_05377.IsStandardized`,
  `Papers.arxiv_2408_05377.standardizedSeqs`: left-to-right standardization of sock sequences,
  standardization equivalence, restricted growth function characterizations, and computable
  enumeration of standardized sock sequences of length `n`.
- `Papers.arxiv_2408_05377.finpartitionOfSeq`,
  `Papers.arxiv_2408_05377.standardizedSeqEquivFinpartition`,
  `Papers.arxiv_2408_05377.card_standardizedSeqs`,
  `Papers.arxiv_2408_05377.multisetSeqs`, `Papers.arxiv_2408_05377.alphabetSeqs`: canonical
  bridge between sock sequences and `Finpartition (Finset.univ : Finset (Fin n))`, Bell number
  enumeration, and multiset/alphabet sequence sets.
- `Papers.arxiv_2408_05377.IsSortedSockSeq`, `Papers.arxiv_2408_05377.ContainsSockPattern`,
  `Papers.arxiv_2408_05377.ContainsConsSockPattern`, `Papers.arxiv_2408_05377.patAba`,
  `Papers.arxiv_2408_05377.patAab`, `Papers.arxiv_2408_05377.patAbb`,
  `Papers.arxiv_2408_05377.IsAbaPowerPattern`: sorted sock sequences and subsequence/consecutive
  pattern containment.

## Source correspondence

Source files: `introduction.tex` and
`nutsandbolts.tex`:

- Section 1 (`introduction.tex:5-19`): deterministic pattern-avoiding, consecutive-pattern-avoiding,
  and multiple-pattern-avoiding stack-sorting maps, $k$-stack-sortability, and Figure 1 example on
  `cbaca`.
- Section 2 (`nutsandbolts.tex:1-10`): sock sequences, standardization, equivalence classes,
  correspondence with set partitions of `[n]`, $S(M)$, sorted sock sequences, preimages, and
  fertility numbers.
- Lemma 2.1 (`nutsandbolts.tex:14-19`): recursive block decomposition of $\phi_{aba}$.
- Lemma 2.3 (`nutsandbolts.tex:27-36`): premier sandwiched sock, sandwich decomposition,
  and explicit formula $\phi_{\overline{aba}}(p) = \eta_1 \cdots \eta_k \mathrm{rev}(p')$.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2408_05377

open scoped List

/-! ### 1. Standardization, Equivalence, Restricted Growth Functions, and Set Partitions -/

/-- Append `x` to `seen` if `x` has not yet appeared, preserving first-occurrence order. -/
@[expose] def pushSeen {α : Type*} [DecidableEq α] (seen : List α) (x : α) : List α :=
  if x ∈ seen then seen else seen ++ [x]

/-- The distinct socks of `p` listed from left to right in order of their first occurrence. -/
@[expose] def firstOccs {α : Type*} [DecidableEq α] (p : List α) : List α :=
  p.foldl pushSeen []

/-- Standardize a sock sequence `p` by injectively renaming its elements to `0, 1, 2, ...` in
order of their leftmost occurrence from left to right. -/
@[expose] def standardize {α : Type*} [DecidableEq α] (p : List α) : List ℕ :=
  let seen := firstOccs p
  p.map seen.idxOf

private lemma mem_foldl_pushSeen {α : Type*} [DecidableEq α] (seen p : List α) (y : α) :
    y ∈ p.foldl pushSeen seen ↔ y ∈ seen ∨ y ∈ p := by
  induction p generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, pushSeen, List.mem_cons]
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte]
      exact ⟨fun h ↦ h.imp id Or.inr, fun h ↦ by rcases h with h | rfl | h <;> simp [*]⟩
    · simp [hx]
      tauto

private lemma nodup_foldl_pushSeen {α : Type*} [DecidableEq α] {seen : List α}
    (h : seen.Nodup) (p : List α) : (p.foldl pushSeen seen).Nodup := by
  induction p generalizing seen with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons, pushSeen]
    split_ifs with hx
    · exact ih h
    · refine ih (List.nodup_append.2 ⟨h, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩)
      subst hab
      exact hx ((List.mem_singleton.1 hb) ▸ ha)

private lemma prefix_foldl_pushSeen {α : Type*} [DecidableEq α] (seen p : List α) :
    seen <+: p.foldl pushSeen seen := by
  induction p generalizing seen with
  | nil => exact List.prefix_refl seen
  | cons x xs ih =>
    simp only [List.foldl_cons, pushSeen]
    split_ifs with hx
    · exact ih seen
    · exact (List.prefix_append seen [x]).trans (ih (seen ++ [x]))

private lemma idxOf_prefix_of_mem {α : Type*} [DecidableEq α] {s t : List α}
    (hpfx : s <+: t) {x : α} (hx : x ∈ s) : t.idxOf x = s.idxOf x := by
  obtain ⟨u, rfl⟩ := hpfx
  induction s with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hax : a = x
    · simp [hax]
    · simp [hax, ih ((List.mem_cons.1 hx).resolve_left (Ne.symm hax))]

private lemma nodup_firstOccs {α : Type*} [DecidableEq α] (p : List α) : (firstOccs p).Nodup :=
  nodup_foldl_pushSeen List.nodup_nil p

private lemma mem_firstOccs {α : Type*} [DecidableEq α] {p : List α} {x : α} :
    x ∈ firstOccs p ↔ x ∈ p := by
  simp [firstOccs, mem_foldl_pushSeen]

private lemma length_firstOccs {α : Type*} [DecidableEq α] (p : List α) :
    (firstOccs p).length = p.toFinset.card := by
  have hto : (firstOccs p).toFinset = p.toFinset := by ext x; simp [mem_firstOccs]
  rw [← hto, List.toFinset_card_of_nodup (nodup_firstOccs p)]

private lemma firstOccs_prefix_of_prefix {α : Type*} [DecidableEq α] {p q : List α}
    (h : p <+: q) : firstOccs p <+: firstOccs q := by
  obtain ⟨r, rfl⟩ := h
  simpa only [firstOccs, List.foldl_append] using prefix_foldl_pushSeen _ r

private lemma injOn_idxOf_firstOccs {α : Type*} [DecidableEq α] (p : List α) :
    Set.InjOn (firstOccs p).idxOf {x | x ∈ p} := fun _ ha _ _ hab ↦
  (List.idxOf_inj (mem_firstOccs.2 ha)).1 hab

private lemma map_getD_standardize {α : Type*} [DecidableEq α] (p : List α) (d : α) :
    (standardize p).map (fun k ↦ (firstOccs p).getD k d) = p := by
  rw [standardize, List.map_map]
  calc
    p.map ((fun k ↦ (firstOccs p).getD k d) ∘ (firstOccs p).idxOf) = p.map id := by
      refine List.map_congr_left fun x hx ↦ ?_
      have hlt : (firstOccs p).idxOf x < (firstOccs p).length :=
        List.idxOf_lt_length_of_mem (mem_firstOccs.2 hx)
      simp only [Function.comp_apply, id_eq]
      rw [List.getD_eq_getElem _ d hlt, List.getElem_idxOf hlt]
    _ = p := List.map_id p

private lemma injOn_getD_standardize {α : Type*} [DecidableEq α] (p : List α) (d : α) :
    Set.InjOn (fun k ↦ (firstOccs p).getD k d) {k | k ∈ standardize p} := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Set.mem_ofPred_eq, standardize, List.mem_map] at hk₁ hk₂
  obtain ⟨x₁, hx₁, rfl⟩ := hk₁
  obtain ⟨x₂, hx₂, rfl⟩ := hk₂
  have hlt₁ := List.idxOf_lt_length_of_mem (mem_firstOccs.2 hx₁)
  have hlt₂ := List.idxOf_lt_length_of_mem (mem_firstOccs.2 hx₂)
  change (firstOccs p).getD ((firstOccs p).idxOf x₁) d =
    (firstOccs p).getD ((firstOccs p).idxOf x₂) d at heq
  rw [List.getD_eq_getElem _ d hlt₁, List.getD_eq_getElem _ d hlt₂,
    List.getElem_idxOf hlt₁, List.getElem_idxOf hlt₂] at heq
  exact congrArg (firstOccs p).idxOf heq

/-- The length of `standardize p` equals the length of `p`. -/
@[simp, grind =]
theorem length_standardize {α : Type*} [DecidableEq α] (p : List α) :
    (standardize p).length = p.length :=
  List.length_map _

/-- Standardizing the empty sequence yields the empty sequence. -/
@[simp, grind =]
theorem standardize_nil {α : Type*} [DecidableEq α] : standardize ([] : List α) = [] := rfl

/-- Standardizing any singleton sequence yields `[0]`. -/
@[simp, grind =]
theorem standardize_singleton {α : Type*} [DecidableEq α] (x : α) : standardize [x] = [0] := by
  simp [standardize, firstOccs, pushSeen]

private lemma getElem_standardize {α : Type*} [DecidableEq α] (p : List α) {i : ℕ}
    (hi : i < p.length) :
    (standardize p)[i]'(by simpa using hi) = (firstOccs p).idxOf (p[i]'hi) := by
  simp [standardize]

/-- Two positions in `standardize p` carry the same symbol if and only if they carry the same sock
in `p`. -/
@[simp, grind =]
theorem getElem_standardize_eq_iff {α : Type*} [DecidableEq α] (p : List α) {i j : ℕ}
    (hi : i < p.length) (hj : j < p.length) :
    (standardize p)[i]'(by simpa using hi) = (standardize p)[j]'(by simpa using hj) ↔
      p[i]'hi = p[j]'hj := by
  rw [getElem_standardize p hi, getElem_standardize p hj]
  exact List.idxOf_inj (mem_firstOccs.2 (List.getElem_mem hi))

private lemma getElem_standardize_of_notMem_take {α : Type*} [DecidableEq α] (p : List α)
    {i : ℕ} (hi : i < p.length) (hnot : p[i]'hi ∉ p.take i) :
    (standardize p)[i]'(by simpa using hi) = (p.take i).toFinset.card := by
  have hpfx : p.take (i + 1) <+: p := List.take_prefix (i + 1) p
  have htake : p.take (i + 1) = p.take i ++ [p[i]'hi] := List.take_succ_eq_append_getElem hi
  have hmem : p[i]'hi ∈ firstOccs (p.take (i + 1)) := by
    rw [mem_firstOccs, htake]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hnot' : p[i]'hi ∉ firstOccs (p.take i) := by rwa [mem_firstOccs]
  have hf_app : firstOccs (p.take i ++ [p[i]'hi]) = firstOccs (p.take i) ++ [p[i]'hi] := by
    simp only [firstOccs, List.foldl_append, List.foldl_cons, List.foldl_nil, pushSeen]
    exact ite_eq_right (by simpa [firstOccs] using hnot')
  rw [getElem_standardize p hi,
    idxOf_prefix_of_mem (firstOccs_prefix_of_prefix hpfx) hmem, htake, hf_app]
  have hidx : ∀ (l : List α), p[i]'hi ∉ l → (l ++ [p[i]'hi]).idxOf (p[i]'hi) = l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have hne : a ≠ p[i]'hi := fun h ↦ hl (h ▸ List.mem_cons_self)
      have hnot_as : p[i]'hi ∉ as := fun h ↦ hl (List.mem_cons_of_mem a h)
      simp [hne, ih hnot_as]
  rw [hidx _ hnot', length_firstOccs]

/-- Standardizing `p ++ [x]` appends the existing code of `x` if `x ∈ p`, or `p.toFinset.card` if
`x ∉ p`. -/
theorem standardize_append_singleton {α : Type*} [DecidableEq α] (p : List α) (x : α) :
    standardize (p ++ [x]) =
      standardize p ++ [if x ∈ p then (firstOccs p).idxOf x else p.toFinset.card] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using hi₁)) with hi | rfl
  · have hpfx := firstOccs_prefix_of_prefix (List.prefix_append p [x])
    rw [getElem_standardize (p ++ [x]) (by simp; omega), List.getElem_append_left hi,
      idxOf_prefix_of_mem hpfx (mem_firstOccs.2 (List.getElem_mem hi)),
      List.getElem_append_left (by simpa using hi), getElem_standardize p hi]
  · simp only [List.getElem_append_right (by simp : (standardize p).length ≤ p.length),
      length_standardize, Nat.sub_self, List.getElem_singleton]
    have hpx : (p ++ [x])[p.length]'(by simp) = x := by simp
    have hx_len : p.length < (p ++ [x]).length := by simp
    split_ifs with hx
    · rw [getElem_standardize (p ++ [x]) hx_len, hpx,
        idxOf_prefix_of_mem (firstOccs_prefix_of_prefix (List.prefix_append p [x]))
          (mem_firstOccs.2 hx)]
    · have htake : (p ++ [x]).take p.length = p := List.take_left
      have hnot : (p ++ [x])[p.length]'hx_len ∉ (p ++ [x]).take p.length := by
        rw [hpx, htake]; exact hx
      rw [getElem_standardize_of_notMem_take (p ++ [x]) hx_len hnot, htake]

/-- The number of distinct symbols in `standardize p` equals the number of distinct socks in `p`. -/
@[simp, grind =]
theorem card_toFinset_standardize {α : Type*} [DecidableEq α] (p : List α) :
    (standardize p).toFinset.card = p.toFinset.card := by
  have himg : (standardize p).toFinset = p.toFinset.image (firstOccs p).idxOf := by
    ext k; simp [standardize]
  rw [himg, Finset.card_image_of_injOn fun a ha b hb hab ↦
    injOn_idxOf_firstOccs p (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab]

/-- Two sock sequences have the same standardization if and only if they have the same length and
identical equality relations across all pairs of positions. -/
theorem standardize_eq_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} :
    standardize p = standardize q ↔
      p.length = q.length ∧
        ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length)
          (hiq : i < q.length) (hjq : j < q.length),
          (p[i]'hi = p[j]'hj ↔ q[i]'hiq = q[j]'hjq) := by
  refine ⟨fun h ↦ ?_, fun ⟨hlen, heq⟩ ↦ ?_⟩
  · refine ⟨by simpa using congrArg List.length h, fun i j hi hj hiq hjq ↦ ?_⟩
    rw [← getElem_standardize_eq_iff p hi hj, ← getElem_standardize_eq_iff q hiq hjq]
    simp [h]
  · refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    have hi : i < p.length := by simpa using hi₁
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hiq : i < q.length := hlen ▸ hi
      by_cases hex : ∃ (j : ℕ) (hj : j < i), p[j]'(lt_trans hj hi) = p[i]'hi
      · obtain ⟨j, hj, hpji⟩ := hex
        have hjp : j < p.length := lt_trans hj hi
        have hjq : j < q.length := hlen ▸ hjp
        rw [(getElem_standardize_eq_iff p hi hjp).2 hpji.symm,
          (getElem_standardize_eq_iff q hiq hjq).2 ((heq j i hjp hi hjq hiq).1 hpji).symm]
        exact ih j hj (by simpa using hjp) (by simpa using hjq) hjp
      · push Not at hex
        have hnot_p : p[i]'hi ∉ p.take i := by
          rw [List.mem_iff_getElem]; rintro ⟨j, hj, hpj⟩
          exact hex j (by simpa [Nat.min_eq_left hi.le] using hj) (by simpa using hpj)
        have hnot_q : q[i]'hiq ∉ q.take i := by
          rw [List.mem_iff_getElem]; rintro ⟨j, hj, hqj⟩
          have hjl : j < i := by simpa [Nat.min_eq_left hiq.le] using hj
          exact hex j hjl ((heq j i (lt_trans hjl hi) hi (lt_trans hjl hiq) hiq).2
            (by simpa using hqj))
        rw [getElem_standardize_of_notMem_take p hi hnot_p,
          getElem_standardize_of_notMem_take q hiq hnot_q]
        have hstd_take : standardize (p.take i) = standardize (q.take i) := by
          refine List.ext_getElem (by simp [Nat.min_eq_left hi.le, Nat.min_eq_left hiq.le])
            fun j hj₁ _ ↦ ?_
          have hjl : j < i := by simpa [Nat.min_eq_left hi.le] using hj₁
          have hjp : j < p.length := lt_trans hjl hi
          have hjq : j < q.length := lt_trans hjl hiq
          have hjtp : j < (p.take i).length := by simp [Nat.min_eq_left hi.le, hjl]
          have hjtq : j < (q.take i).length := by simp [Nat.min_eq_left hiq.le, hjl]
          rw [getElem_standardize (p.take i) hjtp, getElem_standardize (q.take i) hjtq,
            ← idxOf_prefix_of_mem (firstOccs_prefix_of_prefix (List.take_prefix i p))
              (mem_firstOccs.2 (List.getElem_mem hjtp)),
            ← idxOf_prefix_of_mem (firstOccs_prefix_of_prefix (List.take_prefix i q))
              (mem_firstOccs.2 (List.getElem_mem hjtq)),
            List.getElem_take, List.getElem_take,
            ← getElem_standardize p hjp, ← getElem_standardize q hjq]
          exact ih j hjl (by simpa using hjp) (by simpa using hjq) hjp
        rw [← card_toFinset_standardize (p.take i), ← card_toFinset_standardize (q.take i),
          hstd_take]

/-- Standardization is invariant under any renaming injective on the socks of `p`. -/
theorem standardize_map_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {p : List α} (hf : Set.InjOn f {x | x ∈ p}) :
    standardize (p.map f) = standardize p := by
  rw [standardize_eq_iff]
  refine ⟨by simp, fun i j hi hj _ _ ↦ ?_⟩
  simp only [List.getElem_map]
  exact ⟨fun h ↦ hf (List.getElem_mem _) (List.getElem_mem _) h, congrArg f⟩

/-- Standardization is invariant under any injective map. -/
@[simp, grind =]
theorem standardize_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (p : List α) :
    standardize (p.map f) = standardize p :=
  standardize_map_of_injOn hf.injOn

/-- Standardization is idempotent. -/
@[simp, grind =]
theorem standardize_standardize {α : Type*} [DecidableEq α] (p : List α) :
    standardize (standardize p) = standardize p :=
  standardize_eq_iff.2 ⟨length_standardize p, fun _ _ _ _ hip hjq ↦
    getElem_standardize_eq_iff p hip hjq⟩

/-- Equivalence of sock sequences over the same alphabet up to standardization. -/
@[expose] def SockEquiv {α : Type*} [DecidableEq α] (p q : List α) : Prop :=
  standardize p = standardize q

@[simp, grind =]
theorem sockEquiv_def {α : Type*} [DecidableEq α] {p q : List α} :
    SockEquiv p q ↔ standardize p = standardize q := Iff.rfl

/-- Decidability of `SockEquiv` via equality of standardized sequences. -/
instance instDecidableRelSockEquiv {α : Type*} [DecidableEq α] :
    DecidableRel (@SockEquiv α _) :=
  fun p q ↦ inferInstanceAs (Decidable (standardize p = standardize q))

@[refl]
theorem SockEquiv.refl {α : Type*} [DecidableEq α] (p : List α) : SockEquiv p p := rfl

@[symm]
theorem SockEquiv.symm {α : Type*} [DecidableEq α] {p q : List α} (h : SockEquiv p q) :
    SockEquiv q p :=
  Eq.symm h

@[trans]
theorem SockEquiv.trans {α : Type*} [DecidableEq α] {p q r : List α}
    (hpq : SockEquiv p q) (hqr : SockEquiv q r) : SockEquiv p r :=
  Eq.trans hpq hqr

/-- The `Setoid` on `List α` whose equivalence classes are sock sequences up to standardization. -/
def sockSetoid (α : Type*) [DecidableEq α] : Setoid (List α) where
  r := SockEquiv
  iseqv := ⟨SockEquiv.refl, SockEquiv.symm, SockEquiv.trans⟩

/-- Heterogeneous order-isomorphism (standardization equivalence) between sock sequences over
possibly different alphabets. -/
@[expose] def OrderIsoSock {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (q : List β) : Prop :=
  standardize p = standardize q

@[simp, grind =]
theorem orderIsoSock_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} : OrderIsoSock p q ↔ standardize p = standardize q := Iff.rfl

/-- Decidability of heterogeneous sock order-isomorphism `OrderIsoSock`. -/
instance instDecidableOrderIsoSock {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (q : List β) : Decidable (OrderIsoSock p q) :=
  inferInstanceAs (Decidable (standardize p = standardize q))

@[refl]
theorem OrderIsoSock.refl {α : Type*} [DecidableEq α] (p : List α) : OrderIsoSock p p := rfl

@[symm]
theorem OrderIsoSock.symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) : OrderIsoSock q p :=
  Eq.symm h

@[trans]
theorem OrderIsoSock.trans {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {p : List α} {q : List β} {r : List γ}
    (hpq : OrderIsoSock p q) (hqr : OrderIsoSock q r) : OrderIsoSock p r :=
  Eq.trans hpq hqr

/-- Order-isomorphic sock sequences have the same length. -/
theorem OrderIsoSock.length_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) : p.length = q.length :=
  (standardize_eq_iff.1 h).1

/-- Every sock sequence is order-isomorphic to its standardization. -/
theorem orderIsoSock_standardize_self {α : Type*} [DecidableEq α] (p : List α) :
    OrderIsoSock (standardize p) p := standardize_standardize p

/-- Reversing both sequences preserves sock order-isomorphism. -/
theorem orderIsoSock_reverse_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} :
    OrderIsoSock p.reverse q.reverse ↔ OrderIsoSock p q := by
  simp only [orderIsoSock_def, standardize_eq_iff, List.length_reverse]
  refine ⟨fun ⟨hlen, heq⟩ ↦ ⟨hlen, fun i j hi hj hiq hjq ↦ ?_⟩,
    fun ⟨hlen, heq⟩ ↦ ⟨hlen, fun i j hi hj hiq hjq ↦ ?_⟩⟩
  · have h := heq (p.length - 1 - i) (p.length - 1 - j)
      (by omega) (by omega) (by omega) (by omega)
    simp only [List.getElem_reverse] at h
    have hp_i : p.length - 1 - (p.length - 1 - i) = i := by omega
    have hp_j : p.length - 1 - (p.length - 1 - j) = j := by omega
    have hq_i : q.length - 1 - (p.length - 1 - i) = i := by omega
    have hq_j : q.length - 1 - (p.length - 1 - j) = j := by omega
    simpa [hp_i, hp_j, hq_i, hq_j] using h
  · simp only [List.getElem_reverse]
    have h := heq (p.length - 1 - i) (p.length - 1 - j)
      (by omega) (by omega) (by omega) (by omega)
    simpa [hlen] using h

/-- A natural-number sock sequence is standardized if it is fixed by `standardize`. -/
@[expose] def IsStandardized (p : List ℕ) : Prop := standardize p = p

theorem isStandardized_def {p : List ℕ} : IsStandardized p ↔ standardize p = p := Iff.rfl

/-- Decidability of the standardized-sequence predicate `IsStandardized`. -/
instance instDecidablePredIsStandardized : DecidablePred IsStandardized :=
  fun p ↦ inferInstanceAs (Decidable (standardize p = p))

@[simp] theorem isStandardized_standardize {α : Type*} [DecidableEq α] (p : List α) :
    IsStandardized (standardize p) := standardize_standardize p

/-- The empty sock sequence is standardized. -/
theorem isStandardized_nil : IsStandardized [] := rfl
@[simp] theorem isStandardized_singleton_zero : IsStandardized [0] := standardize_singleton 0

/-- The set of distinct symbols in a standardized sequence `p` is `Finset.range p.toFinset.card`. -/
theorem IsStandardized.toFinset_eq_range {p : List ℕ} (hp : IsStandardized p) :
    p.toFinset = Finset.range p.toFinset.card := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hy)
  have hgi : (standardize p)[i]'(by simpa using hi) = p[i]'hi := by simp [isStandardized_def.1 hp]
  rw [Finset.mem_range, ← hgi, getElem_standardize p hi, ← length_firstOccs]
  exact List.idxOf_lt_length_of_mem (mem_firstOccs.2 (List.getElem_mem hi))

/-- Restricted growth characterization: `p` is standardized if and only if each entry `p[i]` is at
most the number of distinct symbols appearing strictly before position `i`. -/
theorem isStandardized_iff_getElem_le_card_take {p : List ℕ} :
    IsStandardized p ↔
      ∀ (i : ℕ) (hi : i < p.length), p[i]'hi ≤ (p.take i).toFinset.card := by
  induction p using List.reverseRecOn with
  | nil => simp [IsStandardized]
  | append_singleton q x ih =>
    constructor
    · intro hstd i hi
      have hq_std : IsStandardized q := by
        simpa [standardize_append_singleton, List.take_left, IsStandardized] using
          congrArg (List.take q.length) hstd
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using hi)) with hiq | rfl
      · rw [List.getElem_append_left hiq, List.take_append_of_le_length hiq.le]
        exact ih.1 hq_std i hiq
      · have hlast : (if x ∈ q then (firstOccs q).idxOf x else q.toFinset.card) = x := by
          have h := congrArg (fun l ↦ l[q.length]?) hstd
          simpa [standardize_append_singleton, List.getElem?_append_right (le_refl _)] using h
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
          List.take_left]
        rw [← hlast]
        split_ifs with hxq
        · exact le_of_lt (length_firstOccs q ▸ List.idxOf_lt_length_of_mem (mem_firstOccs.2 hxq))
        · exact le_rfl
    · intro hle
      have hq_std : IsStandardized q := ih.2 fun i hi ↦ by
        have h := hle i (by simp; omega)
        rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at h
      have hx_le : x ≤ q.toFinset.card := by simpa [List.take_left] using hle q.length (by simp)
      rw [IsStandardized, standardize_append_singleton, hq_std]
      congr 2
      split_ifs with hxq
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxq
        have hgi : (standardize q)[i]'(by simpa using hi) = q[i]'hi := by
          simp [isStandardized_def.1 hq_std]
        exact (getElem_standardize q hi).symm.trans hgi
      · have hx_not : x ∉ Finset.range q.toFinset.card := by
          rwa [← hq_std.toFinset_eq_range, List.mem_toFinset]
        exact le_antisymm (not_lt.1 (Finset.mem_range.not.1 hx_not)) hx_le

@[simp, grind =]
theorem isStandardized_append_singleton_iff {q : List ℕ} {x : ℕ} :
    IsStandardized (q ++ [x]) ↔ IsStandardized q ∧ x ≤ q.toFinset.card := by
  rw [isStandardized_iff_getElem_le_card_take, isStandardized_iff_getElem_le_card_take]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, by simpa [List.take_left] using h q.length (by simp)⟩,
    fun ⟨hq, hx⟩ i hi ↦ ?_⟩
  · have hi' := h i (by simp; omega)
    rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at hi'
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using hi)) with hiq | rfl
    · rw [List.getElem_append_left hiq, List.take_append_of_le_length hiq.le]
      exact hq i hiq
    · simpa [List.take_left] using hx

/-- Classical restricted growth function characterization: `p` is standardized if and only if every
smaller natural number `m < p[i]` already appears at some position `j < i`. -/
theorem isStandardized_iff_rgf {p : List ℕ} :
    IsStandardized p ↔
      ∀ (i : ℕ) (hi : i < p.length), ∀ m < p[i]'hi,
        ∃ (j : ℕ) (hj : j < i), p[j]'(lt_trans hj hi) = m := by
  constructor
  · intro hp i hi m hm
    have htake_std : IsStandardized (p.take i) :=
      isStandardized_iff_getElem_le_card_take.2 fun j hj ↦ by
        have hjl : j < i := by simpa [Nat.min_eq_left hi.le] using hj
        simpa [List.take_take, Nat.min_eq_left hjl.le] using
          isStandardized_iff_getElem_le_card_take.1 hp j (lt_trans hjl hi)
    have hm_mem : m ∈ (p.take i).toFinset := by
      rw [htake_std.toFinset_eq_range, Finset.mem_range]
      exact lt_of_lt_of_le hm (isStandardized_iff_getElem_le_card_take.1 hp i hi)
    obtain ⟨j, hj, hmj⟩ := List.getElem_of_mem (List.mem_toFinset.1 hm_mem)
    exact ⟨j, by simpa [Nat.min_eq_left hi.le] using hj, by simpa using hmj⟩
  · intro hrgf
    refine isStandardized_iff_getElem_le_card_take.2 fun i hi ↦ ?_
    have hsub : Finset.range (p[i]'hi) ⊆ (p.take i).toFinset := fun m hm ↦ by
      obtain ⟨j, hj, rfl⟩ := hrgf i hi m (Finset.mem_range.1 hm)
      exact List.mem_toFinset.2 (List.mem_iff_getElem.2
        ⟨j, by simp [Nat.min_eq_left hi.le, hj], by simp⟩)
    simpa using Finset.card_le_card hsub

/-- In a standardized sequence, the entry at position `i` is bounded above by `i`. -/
theorem IsStandardized.getElem_le_self {p : List ℕ} (hp : IsStandardized p)
    {i : ℕ} (hi : i < p.length) : p[i]'hi ≤ i :=
  (isStandardized_iff_getElem_le_card_take.1 hp i hi).trans
    ((List.toFinset_card_le (p.take i)).trans (by simp [Nat.min_eq_left hi.le]))

/-- Computable finite set of all standardized sock sequences of length `n`. -/
@[expose] def standardizedSeqs : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
    (standardizedSeqs n).biUnion fun q ↦
      (Finset.range (q.toFinset.card + 1)).image fun x ↦ q ++ [x]

@[simp, grind =] theorem standardizedSeqs_zero : standardizedSeqs 0 = {[]} := rfl

/-- Step recurrence generating `standardizedSeqs (n + 1)` by appending one symbol `x` at a time. -/
theorem standardizedSeqs_succ (n : ℕ) :
    standardizedSeqs (n + 1) =
      (standardizedSeqs n).biUnion fun q ↦
        (Finset.range (q.toFinset.card + 1)).image fun x ↦ q ++ [x] := rfl

@[simp, grind =]
theorem mem_standardizedSeqs {n : ℕ} {p : List ℕ} :
    p ∈ standardizedSeqs n ↔ p.length = n ∧ IsStandardized p := by
  induction n generalizing p with
  | zero =>
    simp only [standardizedSeqs_zero, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; exact ⟨rfl, isStandardized_nil⟩, fun ⟨hp, _⟩ ↦ hp⟩
  | succ n ih =>
    rw [standardizedSeqs_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, hp⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hq_len, hq_std⟩ := ih.1 hq
      exact ⟨by simp [hq_len],
        isStandardized_append_singleton_iff.2 ⟨hq_std, Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)⟩⟩
    · rintro ⟨hlen, hstd⟩
      have hne : p ≠ [] := by intro hnil; simp [hnil] at hlen
      have hsplit : p.dropLast ++ [p.getLast hne] = p := List.dropLast_append_getLast hne
      rw [← hsplit] at hstd
      obtain ⟨hq_std, hx_le⟩ := isStandardized_append_singleton_iff.1 hstd
      refine ⟨p.dropLast, ih.2 ⟨by rw [List.length_dropLast]; omega, hq_std⟩,
        Finset.mem_image.2 ⟨p.getLast hne, Finset.mem_range.2 (Nat.lt_succ_of_le hx_le), hsplit⟩⟩

/-- Canonical set partition of `Fin n` induced by a sock sequence `p` of length `n`, whose blocks
are the nonempty position fibers `{i : Fin n | p[i.val] = x}`. -/
@[expose] def finpartitionOfSeq {α : Type*} [DecidableEq α] {n : ℕ} (p : List α)
    (hp : p.length = n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker fun i : Fin n ↦ p[i.val]'(hp.symm ▸ i.isLt))

theorem finpartitionOfSeq_def {α : Type*} [DecidableEq α] {n : ℕ}
    (p : List α) (hp : p.length = n) :
    finpartitionOfSeq p hp =
      Finpartition.ofSetoid (Setoid.ker fun i : Fin n ↦ p[i.val]'(hp.symm ▸ i.isLt)) := rfl

@[simp, grind =]
theorem mem_part_finpartitionOfSeq {α : Type*} [DecidableEq α] {n : ℕ}
    (p : List α) (hp : p.length = n) (i j : Fin n) :
    j ∈ (finpartitionOfSeq p hp).part i ↔
      p[i.val]'(hp.symm ▸ i.isLt) = p[j.val]'(hp.symm ▸ j.isLt) :=
  Finpartition.mem_part_ofSetoid_iff_rel

/-- Characterization of blocks in `(finpartitionOfSeq p hp).parts` as nonempty fibers of socks
occurring in `p`. -/
theorem mem_parts_finpartitionOfSeq {α : Type*} [DecidableEq α] {n : ℕ}
    (p : List α) (hp : p.length = n) (B : Finset (Fin n)) :
    B ∈ (finpartitionOfSeq p hp).parts ↔
      ∃ x ∈ p, B = Finset.univ.filter fun j : Fin n ↦ p[j.val]'(hp.symm ▸ j.isLt) = x := by
  constructor
  · intro hB
    obtain ⟨i, hiB⟩ := (finpartitionOfSeq p hp).nonempty_of_mem_parts hB
    have hBeq : B = (finpartitionOfSeq p hp).part i :=
      ((finpartitionOfSeq p hp).part_eq_of_mem hB hiB).symm
    refine ⟨p[i.val]'(hp.symm ▸ i.isLt), List.getElem_mem _, ?_⟩
    rw [hBeq]
    ext j
    rw [mem_part_finpartitionOfSeq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hBeq : (Finset.univ.filter fun j : Fin n ↦ p[j.val]'(hp.symm ▸ j.isLt) = p[k]'hk) =
        (finpartitionOfSeq p hp).part ⟨k, hp ▸ hk⟩ := by
      ext j
      rw [mem_part_finpartitionOfSeq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [hBeq]
    exact (finpartitionOfSeq p hp).part_mem.2 (Finset.mem_univ _)

@[simp, grind =]
theorem card_parts_finpartitionOfSeq {α : Type*} [DecidableEq α] {n : ℕ}
    (p : List α) (hp : p.length = n) :
    (finpartitionOfSeq p hp).parts.card = p.toFinset.card := by
  let fiber : α → Finset (Fin n) := fun x ↦
    Finset.univ.filter fun j : Fin n ↦ p[j.val]'(hp.symm ▸ j.isLt) = x
  have hparts : (finpartitionOfSeq p hp).parts = p.toFinset.image fiber := by
    ext B; simp [mem_parts_finpartitionOfSeq, fiber, eq_comm]
  rw [hparts, Finset.card_image_of_injOn]
  intro x hx y _ hxy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
  have hmem : (⟨k, hp ▸ hk⟩ : Fin n) ∈ fiber (p[k]'hk) := by simp [fiber]
  rw [hxy] at hmem
  simpa [fiber] using hmem

/-- Two sock sequences of length `n` induce the same set partition of `Fin n` if and only if they
are order-isomorphic (equivalent up to standardization). -/
theorem finpartitionOfSeq_eq_iff {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}
    {p : List α} {q : List β} (hp : p.length = n) (hq : q.length = n) :
    finpartitionOfSeq p hp = finpartitionOfSeq q hq ↔ OrderIsoSock p q := by
  rw [orderIsoSock_def, standardize_eq_iff]
  refine ⟨fun h ↦ ⟨hp.trans hq.symm, fun i j hi hj hiq hjq ↦ ?_⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  · have hpart := congrArg (fun P ↦ (⟨j, hq ▸ hjq⟩ : Fin n) ∈ P.part ⟨i, hp ▸ hi⟩) h
    simpa [mem_part_finpartitionOfSeq] using hpart
  · refine Finpartition.ext_of_part fun i _ ↦ ?_
    ext j
    exact (mem_part_finpartitionOfSeq p hp i j).trans
      ((heq i.val j.val (hp.symm ▸ i.isLt) (hp.symm ▸ j.isLt)
        (hq.symm ▸ i.isLt) (hq.symm ▸ j.isLt)).trans
        (mem_part_finpartitionOfSeq q hq i j).symm)

/-- Canonical standardized sock sequence associated to a set partition `P` of `Fin n`. -/
@[expose] def seqOfFinpartition {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    List ℕ :=
  standardize (List.ofFn fun i : Fin n ↦ P.part i)

@[simp, grind =]
theorem length_seqOfFinpartition {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (seqOfFinpartition P).length = n := by simp [seqOfFinpartition]

@[simp]
theorem isStandardized_seqOfFinpartition {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsStandardized (seqOfFinpartition P) := isStandardized_standardize _

private lemma finpartitionOfSeq_ofFn_part {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finpartitionOfSeq (List.ofFn fun i : Fin n ↦ P.part i) (List.length_ofFn) = P := by
  refine Finpartition.ext_of_part fun i _ ↦ ?_
  ext j
  rw [mem_part_finpartitionOfSeq, List.getElem_ofFn, List.getElem_ofFn,
    Finpartition.mem_part_comm, P.mem_part_iff_part_eq_part (Finset.mem_univ _)
      (Finset.mem_univ _), eq_comm]

/-- Exact bijection between standardized sock sequences of length `n` and set partitions of
`Fin n`. -/
@[expose] def standardizedSeqEquivFinpartition (n : ℕ) :
    {p : List ℕ // p.length = n ∧ IsStandardized p} ≃
      Finpartition (Finset.univ : Finset (Fin n)) where
  toFun p := finpartitionOfSeq p.1 p.2.1
  invFun P := ⟨seqOfFinpartition P, length_seqOfFinpartition P, isStandardized_seqOfFinpartition P⟩
  left_inv := by
    rintro ⟨p, hp_len, hp_std⟩
    ext1
    change standardize (List.ofFn fun i : Fin n ↦ (finpartitionOfSeq p hp_len).part i) = p
    have heq : finpartitionOfSeq (List.ofFn fun i : Fin n ↦ (finpartitionOfSeq p hp_len).part i)
        List.length_ofFn = finpartitionOfSeq p hp_len := finpartitionOfSeq_ofFn_part _
    have hiso : OrderIsoSock (List.ofFn fun i : Fin n ↦ (finpartitionOfSeq p hp_len).part i) p :=
      (finpartitionOfSeq_eq_iff List.length_ofFn hp_len).1 heq
    exact (orderIsoSock_def.1 hiso).trans (isStandardized_def.1 hp_std)
  right_inv P := by
    have hlen : (seqOfFinpartition P).length = n := length_seqOfFinpartition P
    exact ((finpartitionOfSeq_eq_iff hlen List.length_ofFn).2
      (orderIsoSock_standardize_self _)).trans (finpartitionOfSeq_ofFn_part P)

@[simp, grind =]
theorem standardizedSeqEquivFinpartition_apply {n : ℕ}
    (p : {p : List ℕ // p.length = n ∧ IsStandardized p}) :
    standardizedSeqEquivFinpartition n p = finpartitionOfSeq p.1 p.2.1 := rfl

@[simp, grind =]
theorem standardizedSeqEquivFinpartition_symm_apply_coe {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ((standardizedSeqEquivFinpartition n).symm P).1 = seqOfFinpartition P := rfl

private lemma card_finpartition_eq_bell_aux {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n → Fintype.card (Finpartition s) = n.bell := by
  intro n
  refine Nat.strong_induction_on n fun n ih s hs ↦ ?_
  cases n with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hs
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    rw [Fintype.card_unique, Nat.bell_zero]
  | succ n =>
    obtain ⟨a, ha_mem⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
    set s' := s.erase a with hs'_def
    have ha : a ∉ s' := Finset.notMem_erase a s
    have hs' : s'.card = n := by
      have h := Finset.card_erase_add_one ha_mem
      rw [← hs'_def] at h
      omega
    rw [← Finset.insert_erase ha_mem, ← hs'_def, ← Finset.card_univ]
    have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (insert a s'))),
        P.part a \ {a} ∈ s'.powerset := fun P _ ↦ Finset.mem_powerset.2 fun x hx ↦
      (Finset.mem_insert.1 (P.part_subset a (Finset.mem_sdiff.1 hx).1)).resolve_left
        (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hx).2)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ t ∈ s'.powerset,
        (Finset.univ.filter fun P : Finpartition (insert a s') ↦ P.part a \ {a} = t).card =
          (n - t.card).bell := by
      intro t ht
      rw [Finset.mem_powerset] at ht
      have hat : a ∉ t := fun h ↦ ha (ht h)
      have hdisj : Disjoint (s' \ t) (insert a t) :=
        Finset.disjoint_insert_right.2 ⟨fun h ↦ ha (Finset.sdiff_subset h), Finset.sdiff_disjoint⟩
      have hsup : (s' \ t) ⊔ insert a t = insert a s' := by
        rw [Finset.union_insert, Finset.sdiff_union_of_subset ht]
      have hsub : s' \ t ≤ insert a s' := Finset.sdiff_subset.trans (Finset.subset_insert a s')
      let extT : Finpartition (s' \ t) → Finpartition (insert a s') := fun Q ↦
        Q.extend (Finset.insert_ne_empty a t) hdisj hsup
      have hbij : (Finset.univ : Finset (Finpartition (s' \ t))).card =
          (Finset.univ.filter fun P : Finpartition (insert a s') ↦ P.part a \ {a} = t).card := by
        refine Finset.card_bij (fun Q _ ↦ extT Q) (fun Q _ ↦ ?_)
          (fun Q₁ _ Q₂ _ hEq ↦
            (Finpartition.restrict_extend Q₁ _ hdisj hsup hsub).symm.trans
              ((congrArg (fun P ↦ P.restrict hsub) hEq).trans
                (Finpartition.restrict_extend Q₂ _ hdisj hsup hsub)))
          fun P hP ↦ ⟨P.restrict hsub, Finset.mem_univ _, Finpartition.ext_of_part fun x hx ↦ ?_⟩
        · have hpart : (extT Q).part a = insert a t :=
            Finpartition.part_eq_of_mem _
              (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _)
              (Finset.mem_insert_self a t)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart]
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa,
            fun hxt ↦ ⟨Or.inr hxt, fun hxa ↦ hat (hxa ▸ hxt)⟩⟩
        · have hPt : P.part a \ {a} = t := (Finset.mem_filter.1 hP).2
          have haP : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s')
          have hPa : P.part a = insert a t := by
            rw [← hPt]; ext y
            simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun hy ↦ if hya : y = a then Or.inl hya else Or.inr ⟨hy, hya⟩,
              by rintro (rfl | ⟨hy, _⟩); exacts [haP, hy]⟩
          by_cases hxt : x ∈ insert a t
          · rw [Finpartition.part_eq_of_mem _
                (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _) hxt,
              ← hPa]
            exact (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_insert_self a s'))
              (hPa ▸ hxt)).symm
          · have hx_st : x ∈ s' \ t := Finset.mem_sdiff.2
              ⟨(Finset.mem_insert.1 hx).resolve_left fun hxa ↦
                  hxt (hxa ▸ Finset.mem_insert_self a t),
               fun hxt' ↦ hxt (Finset.mem_insert_of_mem hxt')⟩
            have hPx_sub : P.part x ⊆ s' \ t := fun y hy ↦ by
              have hne : P.part x ≠ P.part a := fun hEq ↦ hxt (hPa ▸ hEq ▸ P.mem_part hx)
              have hy_not : y ∉ insert a t := hPa ▸
                Finset.disjoint_left.1 (P.disjoint (P.part_mem.2 hx)
                  (P.part_mem.2 (Finset.mem_insert_self a s')) hne) hy
              exact Finset.mem_sdiff.2
                ⟨(Finset.mem_insert.1 (P.part_subset x hy)).resolve_left fun hya ↦
                    hy_not (hya ▸ Finset.mem_insert_self a t),
                 fun hyt ↦ hy_not (Finset.mem_insert_of_mem hyt)⟩
            have hpart_r : (P.restrict hsub).part x = P.part x := by
              rw [Finpartition.part_restrict P hsub hx_st, Finset.inter_eq_left.2 hPx_sub]
            refine Finpartition.part_eq_of_mem _ ?_ (P.mem_part hx)
            rw [Finpartition.extend_parts, Finset.mem_insert, ← hpart_r]
            exact Or.inr ((P.restrict hsub).part_mem.2 hx_st)
      rw [← hbij, Finset.card_univ, ih (n - t.card) (by omega) (s' \ t)
        (by rw [Finset.card_sdiff_of_subset ht, hs'])]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_powerset_apply_card (f := fun i ↦ (n - i).bell),
      hs', Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [smul_eq_mul]

/-- The number of standardized sock sequences of length `n` equals the $n$-th Bell number
`Nat.bell n`. -/
@[simp, grind =]
theorem card_standardizedSeqs (n : ℕ) : (standardizedSeqs n).card = Nat.bell n := by
  have hequiv : {p : List ℕ // p ∈ standardizedSeqs n} ≃
      Finpartition (Finset.univ : Finset (Fin n)) :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_standardizedSeqs).trans
      (standardizedSeqEquivFinpartition n)
  rw [← Fintype.card_coe, Fintype.card_congr hequiv]
  exact card_finpartition_eq_bell_aux n Finset.univ (by simp)

/-- Computable finite set $S(M)$ of standardized sock sequences obtained from all permutations of a
multiset `M` of socks. -/
def multisetSeqs {α : Type*} [DecidableEq α] (M : Multiset α) : Finset (List ℕ) :=
  Quotient.liftOn M (fun w₀ ↦ (w₀.permutations.map standardize).toFinset) fun w₁ w₂ hperm ↦ by
    ext p
    simp only [List.mem_toFinset, List.mem_map, List.mem_permutations]
    exact exists_congr fun w ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ h.trans hperm, fun h ↦ h.trans hperm.symm⟩

@[simp, grind =]
theorem mem_multisetSeqs {α : Type*} [DecidableEq α] {M : Multiset α} {p : List ℕ} :
    p ∈ multisetSeqs M ↔ ∃ w : List α, Multiset.ofList w = M ∧ standardize w = p := by
  refine Quotient.inductionOn M fun w₀ ↦ ?_
  simp only [multisetSeqs, Quotient.liftOn_mk, List.mem_toFinset, List.mem_map,
    List.mem_permutations]
  exact exists_congr fun w ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ Quotient.sound h, fun h ↦ Quotient.exact h⟩

/-- Computable finite set of standardized sock sequences of length `n` using at most `k` distinct
socks (sequences over a `k`-sock alphabet up to standardization). -/
def alphabetSeqs (k n : ℕ) : Finset (List ℕ) :=
  (standardizedSeqs n).filter fun p ↦ p.toFinset.card ≤ k

@[simp, grind =]
theorem mem_alphabetSeqs {k n : ℕ} {p : List ℕ} :
    p ∈ alphabetSeqs k n ↔ p.length = n ∧ IsStandardized p ∧ p.toFinset.card ≤ k := by
  simp [alphabetSeqs, and_assoc]

theorem mem_alphabetSeqs_iff_exists_fin {k n : ℕ} {p : List ℕ} :
    p ∈ alphabetSeqs k n ↔ ∃ w : List (Fin k), w.length = n ∧ standardize w = p := by
  rw [mem_alphabetSeqs]
  constructor
  · rintro ⟨hlen, hstd, hcard⟩
    have hlt : ∀ x ∈ p, x < k := fun x hx ↦
      lt_of_lt_of_le (Finset.mem_range.1 (hstd.toFinset_eq_range ▸ List.mem_toFinset.2 hx)) hcard
    let w : List (Fin k) := p.attach.map fun ⟨x, hx⟩ ↦ ⟨x, hlt x hx⟩
    have hw_val : w.map Fin.val = p := by simp [w, List.map_map]
    refine ⟨w, by simp [w, hlen], ?_⟩
    have hstd' := standardize_map_of_injective Fin.val_injective w
    exact (hw_val ▸ hstd').symm.trans hstd
  · rintro ⟨w, hw_len, rfl⟩
    exact ⟨(length_standardize w).trans hw_len, isStandardized_standardize w,
      (card_toFinset_standardize w).trans_le ((Finset.card_le_univ w.toFinset).trans (by simp))⟩

/-! ### 2. Sorted Sock Sequences and Pattern Avoidance -/

/-- A sock sequence is sorted when all occurrences of each sock appear consecutively: whenever
positions `i < j < k` have equal outer socks `p[i] = p[k]`, the middle sock satisfies
`p[i] = p[j]`. -/
@[expose] def IsSortedSockSeq {α : Type*} (p : List α) : Prop :=
  ∀ ⦃i j k : ℕ⦄ (hi : i < j) (hj : j < k) (hk : k < p.length),
    p[i]'(lt_trans (lt_trans hi hj) hk) = p[k]'hk →
    p[i]'(lt_trans (lt_trans hi hj) hk) = p[j]'(lt_trans hj hk)

theorem isSortedSockSeq_def {α : Type*} {p : List α} :
    IsSortedSockSeq p ↔
      ∀ ⦃i j k : ℕ⦄ (hi : i < j) (hj : j < k) (hk : k < p.length),
        p[i]'(lt_trans (lt_trans hi hj) hk) = p[k]'hk →
        p[i]'(lt_trans (lt_trans hi hj) hk) = p[j]'(lt_trans hj hk) := Iff.rfl

/-- Decidability of `IsSortedSockSeq` over any alphabet with decidable equality. -/
instance instDecidablePredIsSortedSockSeq {α : Type*} [DecidableEq α] :
    DecidablePred (@IsSortedSockSeq α) := fun p ↦
  decidable_of_iff
    (∀ i j k : Fin p.length, i < j → j < k → p[i.val] = p[k.val] → p[i.val] = p[j.val])
    ⟨fun h i j k hi hj hk hik ↦
      h ⟨i, lt_trans (lt_trans hi hj) hk⟩ ⟨j, lt_trans hj hk⟩ ⟨k, hk⟩ hi hj hik,
     fun h _ _ k hij hjk hik ↦ h hij hjk k.isLt hik⟩

@[simp] theorem isSortedSockSeq_nil {α : Type*} : IsSortedSockSeq ([] : List α) := by
  intro _ _ _ _ _ hk; simp at hk

@[simp] theorem isSortedSockSeq_singleton {α : Type*} (x : α) : IsSortedSockSeq [x] := by
  intro _ _ _ _ _ hk; simp at hk; omega

@[simp] theorem isSortedSockSeq_pair {α : Type*} (x y : α) : IsSortedSockSeq [x, y] := by
  intro _ _ _ _ _ hk; simp at hk; omega

@[simp] theorem isSortedSockSeq_replicate {α : Type*} (n : ℕ) (x : α) :
    IsSortedSockSeq (List.replicate n x) := by intro _ _ _ _ _ _ _; simp

private lemma sublist_pair_iff {α : Type*} {b c : α} {p : List α} :
    [b, c] <+ p ↔
      ∃ (j k : ℕ) (hj : j < k) (hk : k < p.length),
        p[j]'(lt_trans hj hk) = b ∧ p[k]'hk = c := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨w, hw, hsub⟩)
      · obtain ⟨j, k, hj, hk, rfl, rfl⟩ := ih.1 h
        exact ⟨j + 1, k + 1, Nat.succ_lt_succ hj, Nat.succ_lt_succ hk, rfl, rfl⟩
      · rcases List.cons.inj hw with ⟨rfl, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.singleton_sublist.1 hsub)
        exact ⟨0, k + 1, Nat.zero_lt_succ k, Nat.succ_lt_succ hk, rfl, rfl⟩
    · rintro ⟨j, k, hj, hk, hpb, hpc⟩
      rcases j with _ | j' <;> rcases k with _ | k' <;> try omega
      · refine Or.inr ⟨[c], ?_, List.singleton_sublist.2 ?_⟩
        · simp [show x = b by simpa using hpb]
        · have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
          exact (show xs[k']'hk' = c by simpa using hpc) ▸ List.getElem_mem hk'
      · exact Or.inl (ih.2 ⟨j', k', Nat.lt_of_succ_lt_succ hj, Nat.lt_of_succ_lt_succ hk,
          by simpa using hpb, by simpa using hpc⟩)

private lemma sublist_triple_iff {α : Type*} {a b c : α} {p : List α} :
    [a, b, c] <+ p ↔
      ∃ (i j k : ℕ) (hi : i < j) (hj : j < k) (hk : k < p.length),
        p[i]'(lt_trans (lt_trans hi hj) hk) = a ∧
          p[j]'(lt_trans hj hk) = b ∧ p[k]'hk = c := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨w, hw, hsub⟩)
      · obtain ⟨i, j, k, hi, hj, hk, rfl, rfl, rfl⟩ := ih.1 h
        exact ⟨i + 1, j + 1, k + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
          Nat.succ_lt_succ hk, rfl, rfl, rfl⟩
      · rcases List.cons.inj hw with ⟨rfl, rfl⟩
        obtain ⟨j, k, hj, hk, rfl, rfl⟩ := sublist_pair_iff.1 hsub
        exact ⟨0, j + 1, k + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj,
          Nat.succ_lt_succ hk, rfl, rfl, rfl⟩
    · rintro ⟨i, j, k, hi, hj, hk, hpa, hpb, hpc⟩
      rcases i with _ | i' <;> rcases j with _ | j' <;> rcases k with _ | k' <;> try omega
      · refine Or.inr ⟨[b, c], ?_, sublist_pair_iff.2 ⟨j', k',
          Nat.lt_of_succ_lt_succ hj, Nat.lt_of_succ_lt_succ hk,
          by simpa using hpb, by simpa using hpc⟩⟩
        simp [show x = a by simpa using hpa]
      · exact Or.inl (ih.2 ⟨i', j', k', Nat.lt_of_succ_lt_succ hi,
          Nat.lt_of_succ_lt_succ hj, Nat.lt_of_succ_lt_succ hk,
          by simpa using hpa, by simpa using hpb, by simpa using hpc⟩)

private lemma isSortedSockSeq_iff_forall_sublist {α : Type*} {p : List α} :
    IsSortedSockSeq p ↔ ∀ a b : α, [a, b, a] <+ p → a = b :=
  ⟨fun hp _ _ hab ↦ by
      obtain ⟨i, j, k, hi, hj, hk, rfl, rfl, hka⟩ := sublist_triple_iff.1 hab
      exact hp hi hj hk hka.symm,
   fun h _ _ _ hi hj hk hik ↦
     h _ _ (sublist_triple_iff.2 ⟨_, _, _, hi, hj, hk, rfl, rfl, hik.symm⟩)⟩

/-- Every sublist of a sorted sock sequence is sorted. -/
theorem IsSortedSockSeq.sublist {α : Type*} {s p : List α} (hsub : s <+ p)
    (hp : IsSortedSockSeq p) : IsSortedSockSeq s :=
  isSortedSockSeq_iff_forall_sublist.2 fun a b hab ↦
    isSortedSockSeq_iff_forall_sublist.1 hp a b (hab.trans hsub)

@[simp, grind =]
theorem isSortedSockSeq_reverse {α : Type*} {p : List α} :
    IsSortedSockSeq p.reverse ↔ IsSortedSockSeq p := by
  simp only [isSortedSockSeq_iff_forall_sublist]
  exact ⟨fun h a b hab ↦ h a b (by simpa using List.reverse_sublist.2 hab),
    fun h a b hab ↦ h a b (by simpa using List.reverse_sublist.2 hab)⟩

/-- Subsequence sock-pattern containment: `w` contains a subsequence order-isomorphic to `σ`. -/
@[expose] def ContainsSockPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) : Prop :=
  ∃ s : List α, s <+ w ∧ OrderIsoSock s σ

theorem containsSockPattern_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} :
    ContainsSockPattern w σ ↔ ∃ s : List α, s <+ w ∧ OrderIsoSock s σ := Iff.rfl

/-- Computable boolean test for subsequence sock-pattern containment. -/
@[expose] def containsSockPatternBool {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) : Bool :=
  w.sublists.any fun s ↦ decide (OrderIsoSock s σ)

@[simp, grind =]
theorem containsSockPatternBool_eq_true_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} :
    containsSockPatternBool w σ = true ↔ ContainsSockPattern w σ := by
  simp [containsSockPatternBool, ContainsSockPattern]

/-- Decidability of subsequence sock-pattern containment `ContainsSockPattern`. -/
instance instDecidableContainsSockPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) : Decidable (ContainsSockPattern w σ) :=
  decidable_of_iff (containsSockPatternBool w σ = true) containsSockPatternBool_eq_true_iff

/-- Consecutive (infix/factor) sock-pattern containment: `w` contains a contiguous factor
order-isomorphic to `σ`. -/
@[expose] def ContainsConsSockPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) : Prop :=
  ∃ s : List α, s <:+: w ∧ OrderIsoSock s σ

theorem containsConsSockPattern_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} :
    ContainsConsSockPattern w σ ↔ ∃ s : List α, s <:+: w ∧ OrderIsoSock s σ := Iff.rfl

/-- Computable boolean sliding-window test for consecutive sock-pattern containment. -/
@[expose] def containsConsSockPatternBool {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) : Bool :=
  (List.range (w.length + 1)).any fun i ↦
    decide (i + σ.length ≤ w.length ∧ OrderIsoSock ((w.drop i).take σ.length) σ)

@[simp, grind =]
theorem containsConsSockPatternBool_eq_true_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} :
    containsConsSockPatternBool w σ = true ↔ ContainsConsSockPattern w σ := by
  simp only [containsConsSockPatternBool, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    ContainsConsSockPattern]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, _, hiso⟩
    exact ⟨(w.drop i).take σ.length,
      ⟨w.take i, (w.drop i).drop σ.length, by simp [List.take_append_drop]⟩, hiso⟩
  · rintro ⟨s, ⟨u, v, huv⟩, hiso⟩
    have hslen : s.length = σ.length := hiso.length_eq
    refine ⟨u.length, by
        have hlen := congrArg List.length huv
        simp only [List.length_append] at hlen
        omega,
      by
        have hlen := congrArg List.length huv
        simp only [List.length_append] at hlen
        omega, ?_⟩
    rw [← huv, List.append_assoc, List.drop_left, ← hslen, List.take_left]
    exact hiso

/-- Decidability of consecutive sock-pattern containment `ContainsConsSockPattern`. -/
instance instDecidableContainsConsSockPattern {α β : Type*}
    [DecidableEq α] [DecidableEq β] (w : List α) (σ : List β) :
    Decidable (ContainsConsSockPattern w σ) :=
  decidable_of_iff (containsConsSockPatternBool w σ = true) containsConsSockPatternBool_eq_true_iff

/-- Consecutive sock-pattern containment implies subsequence sock-pattern containment. -/
theorem ContainsConsSockPattern.containsSockPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} (h : ContainsConsSockPattern w σ) : ContainsSockPattern w σ :=
  let ⟨s, hinf, hiso⟩ := h; ⟨s, hinf.sublist, hiso⟩

/-- Subsequence sock-pattern containment is monotone with respect to `List.Sublist`. -/
theorem ContainsSockPattern.mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w₁ w₂ : List α} {σ : List β} (hsub : w₁ <+ w₂) (h : ContainsSockPattern w₁ σ) :
    ContainsSockPattern w₂ σ :=
  let ⟨s, hs, hiso⟩ := h; ⟨s, hs.trans hsub, hiso⟩

/-- Consecutive sock-pattern containment is monotone with respect to `List.IsInfix`. -/
theorem ContainsConsSockPattern.mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w₁ w₂ : List α} {σ : List β} (hinf : w₁ <:+: w₂) (h : ContainsConsSockPattern w₁ σ) :
    ContainsConsSockPattern w₂ σ :=
  let ⟨s, hs, hiso⟩ := h; ⟨s, hs.trans hinf, hiso⟩

@[simp, grind =]
theorem containsSockPattern_reverse_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} :
    ContainsSockPattern w.reverse σ ↔ ContainsSockPattern w σ.reverse :=
  ⟨fun ⟨s, hs, hiso⟩ ↦ ⟨s.reverse, by simpa using List.reverse_sublist.2 hs,
      orderIsoSock_reverse_iff.2 hiso⟩,
   fun ⟨s, hs, hiso⟩ ↦ ⟨s.reverse, List.reverse_sublist.2 hs,
      orderIsoSock_reverse_iff.1 (by simpa using hiso)⟩⟩

@[simp, grind =]
theorem containsConsSockPattern_reverse_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {σ : List β} :
    ContainsConsSockPattern w.reverse σ ↔ ContainsConsSockPattern w σ.reverse :=
  ⟨fun ⟨s, ⟨u, v, huv⟩, hiso⟩ ↦ ⟨s.reverse, ⟨v.reverse, u.reverse, by
      have h' := congrArg List.reverse huv
      simpa [List.append_assoc] using h'⟩, orderIsoSock_reverse_iff.2 hiso⟩,
   fun ⟨s, ⟨u, v, huv⟩, hiso⟩ ↦ ⟨s.reverse, ⟨v.reverse, u.reverse, by
      rw [← huv]
      simp [List.append_assoc]⟩,
      orderIsoSock_reverse_iff.1 (by simpa using hiso)⟩⟩

/-- Canonical standardized sock pattern `aba = [0, 1, 0]`. -/
@[expose] def patAba : List ℕ := [0, 1, 0]

/-- Canonical standardized sock pattern `aab = [0, 0, 1]`. -/
@[expose] def patAab : List ℕ := [0, 0, 1]

/-- Canonical standardized sock pattern `abb = [0, 1, 1]`. -/
@[expose] def patAbb : List ℕ := [0, 1, 1]

theorem patAba_def : patAba = [0, 1, 0] := rfl
theorem patAab_def : patAab = [0, 0, 1] := rfl
theorem patAbb_def : patAbb = [0, 1, 1] := rfl

@[simp, grind =] theorem patAba_reverse : patAba.reverse = patAba := rfl
@[simp, grind =] theorem standardize_patAba : standardize patAba = patAba := by decide
@[simp, grind =] theorem standardize_patAab : standardize patAab = patAab := by decide
@[simp, grind =] theorem standardize_patAbb : standardize patAbb = patAbb := by decide
@[simp, grind =] theorem standardize_reverse_patAab : standardize patAab.reverse = patAbb := by
  decide
@[simp, grind =] theorem standardize_reverse_patAbb : standardize patAbb.reverse = patAab := by
  decide

/-- A sequence `s` is order-isomorphic to `patAba` if and only if `s = [a, b, a]` with `a ≠ b`. -/
theorem orderIsoSock_patAba_iff {α : Type*} [DecidableEq α] {s : List α} :
    OrderIsoSock s patAba ↔ ∃ a b : α, a ≠ b ∧ s = [a, b, a] := by
  constructor
  · intro h
    have hlen : s.length = 3 := h.length_eq
    rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    obtain ⟨_, heq⟩ := standardize_eq_iff.1 h
    have hac : a = c := (heq 0 2 (by simp) (by simp) (by decide) (by decide)).2 rfl
    have hab : a ≠ b := fun h' ↦ by
      have := (heq 0 1 (by simp) (by simp) (by decide) (by decide)).1 h'
      simp [patAba] at this
    exact ⟨a, b, hab, by subst hac; rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    rw [orderIsoSock_def, standardize_eq_iff]
    refine ⟨rfl, fun i j hi hj _ _ ↦ ?_⟩
    have hi' : i < 3 := by simpa using hi
    have hj' : j < 3 := by simpa using hj
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp [patAba, hab, hab.symm] <;> omega

/-- A sequence `s` is order-isomorphic to `patAab` if and only if `s = [a, a, b]` with `a ≠ b`. -/
theorem orderIsoSock_patAab_iff {α : Type*} [DecidableEq α] {s : List α} :
    OrderIsoSock s patAab ↔ ∃ a b : α, a ≠ b ∧ s = [a, a, b] := by
  constructor
  · intro h
    have hlen : s.length = 3 := h.length_eq
    rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    obtain ⟨_, heq⟩ := standardize_eq_iff.1 h
    have hab : a = b := (heq 0 1 (by simp) (by simp) (by decide) (by decide)).2 rfl
    have hac : a ≠ c := fun h' ↦ by
      have := (heq 0 2 (by simp) (by simp) (by decide) (by decide)).1 h'
      simp [patAab] at this
    exact ⟨a, c, hac, by subst hab; rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    rw [orderIsoSock_def, standardize_eq_iff]
    refine ⟨rfl, fun i j hi hj _ _ ↦ ?_⟩
    have hi' : i < 3 := by simpa using hi
    have hj' : j < 3 := by simpa using hj
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp [patAab, hab, hab.symm] <;> omega

/-- A sequence `s` is order-isomorphic to `patAbb` if and only if `s = [a, b, b]` with `a ≠ b`. -/
theorem orderIsoSock_patAbb_iff {α : Type*} [DecidableEq α] {s : List α} :
    OrderIsoSock s patAbb ↔ ∃ a b : α, a ≠ b ∧ s = [a, b, b] := by
  have hrev : OrderIsoSock s patAbb ↔ OrderIsoSock s.reverse patAab := by
    rw [orderIsoSock_def, ← standardize_reverse_patAab, orderIsoSock_def.symm]
    exact (orderIsoSock_reverse_iff (p := s) (q := patAab.reverse)).symm.trans (by simp)
  rw [hrev, orderIsoSock_patAab_iff]
  exact ⟨fun ⟨b, a, hba, h⟩ ↦ ⟨a, b, hba.symm, by
      have h' := congrArg List.reverse h
      simpa using h'⟩,
    fun ⟨a, b, hab, h⟩ ↦ ⟨b, a, hab.symm, by simp [h]⟩⟩

/-- Index characterization of subsequence `aba` containment. -/
theorem containsSockPattern_patAba_iff {α : Type*} [DecidableEq α] {w : List α} :
    ContainsSockPattern w patAba ↔
      ∃ (i j k : ℕ) (hi : i < j) (hj : j < k) (hk : k < w.length),
        w[i]'(lt_trans (lt_trans hi hj) hk) = w[k]'hk ∧
          w[i]'(lt_trans (lt_trans hi hj) hk) ≠ w[j]'(lt_trans hj hk) := by
  simp only [ContainsSockPattern, orderIsoSock_patAba_iff]
  constructor
  · rintro ⟨_, hsub, a, b, hab, rfl⟩
    obtain ⟨i, j, k, hi, hj, hk, rfl, rfl, hka⟩ := sublist_triple_iff.1 hsub
    exact ⟨i, j, k, hi, hj, hk, hka.symm, hab⟩
  · rintro ⟨i, j, k, hi, hj, hk, hik, hij⟩
    exact ⟨[w[i]'(lt_trans (lt_trans hi hj) hk), w[j]'(lt_trans hj hk),
        w[i]'(lt_trans (lt_trans hi hj) hk)],
      sublist_triple_iff.2 ⟨i, j, k, hi, hj, hk, rfl, rfl, hik.symm⟩, _, _, hij, rfl⟩

/-- Index characterization of consecutive `aba` containment. -/
theorem containsConsSockPattern_patAba_iff {α : Type*} [DecidableEq α] {w : List α} :
    ContainsConsSockPattern w patAba ↔
      ∃ (i : ℕ) (hi : i + 2 < w.length),
        w[i]'(by omega) = w[i + 2]'hi ∧ w[i]'(by omega) ≠ w[i + 1]'(by omega) := by
  simp only [ContainsConsSockPattern, orderIsoSock_patAba_iff]
  constructor
  · rintro ⟨_, ⟨u, v, rfl⟩, a, b, hab, rfl⟩
    exact ⟨u.length, by simp, by simp [List.append_assoc], by simpa [List.append_assoc] using hab⟩
  · rintro ⟨i, hi, hik, hij⟩
    let a := w[i]'(by omega)
    let b := w[i + 1]'(by omega)
    refine ⟨[a, b, a], ⟨w.take i, w.drop (i + 3), ?_⟩, a, b, hij, rfl⟩
    have h1 : w.take (i + 1) = w.take i ++ [a] := List.take_succ_eq_append_getElem (by omega)
    have h2 : w.take (i + 2) = w.take (i + 1) ++ [b] := List.take_succ_eq_append_getElem (by omega)
    have h3 : w.take (i + 3) = w.take (i + 2) ++ [a] := by
      rw [List.take_succ_eq_append_getElem hi, ← hik]
    calc
      w.take i ++ [a, b, a] ++ w.drop (i + 3)
          = w.take (i + 3) ++ w.drop (i + 3) := by rw [h3, h2, h1]; simp [List.append_assoc]
      _ = w := List.take_append_drop (i + 3) w

/-- A sock sequence is sorted if and only if it avoids the subsequence pattern `aba`. -/
theorem isSortedSockSeq_iff_not_containsSockPattern_patAba {α : Type*} [DecidableEq α]
    {w : List α} : IsSortedSockSeq w ↔ ¬ ContainsSockPattern w patAba := by
  rw [containsSockPattern_patAba_iff, IsSortedSockSeq]; push Not; rfl

/-- Mapping by a function injective on the elements of `p` preserves `IsSortedSockSeq`. -/
theorem isSortedSockSeq_map_of_injOn {α β : Type*} {f : α → β} {p : List α}
    (hf : Set.InjOn f {x | x ∈ p}) : IsSortedSockSeq (p.map f) ↔ IsSortedSockSeq p := by
  simp only [IsSortedSockSeq, List.length_map, List.getElem_map]
  exact ⟨fun h _ _ _ hi hj hk hik ↦
      hf (List.getElem_mem _) (List.getElem_mem _) (h hi hj hk (congrArg f hik)),
    fun h _ _ _ hi hj hk hik ↦
      congrArg f (h hi hj hk (hf (List.getElem_mem _) (List.getElem_mem _) hik))⟩

@[simp, grind =]
theorem isSortedSockSeq_map_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : List α) : IsSortedSockSeq (p.map f) ↔ IsSortedSockSeq p :=
  isSortedSockSeq_map_of_injOn hf.injOn

@[simp, grind =]
theorem isSortedSockSeq_standardize {α : Type*} [DecidableEq α] (p : List α) :
    IsSortedSockSeq (standardize p) ↔ IsSortedSockSeq p :=
  isSortedSockSeq_map_of_injOn (injOn_idxOf_firstOccs p)

theorem OrderIsoSock.isSortedSockSeq_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) :
    IsSortedSockSeq p ↔ IsSortedSockSeq q := by
  rw [← isSortedSockSeq_standardize p, ← isSortedSockSeq_standardize q,
    orderIsoSock_def.1 h]

/-- Mapping `w` by a function injective on its elements preserves `ContainsSockPattern`. -/
theorem containsSockPattern_map_of_injOn {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} {w : List α} {σ : List β} (hf : Set.InjOn f {x | x ∈ w}) :
    ContainsSockPattern (w.map f) σ ↔ ContainsSockPattern w σ := by
  refine ⟨?_, fun ⟨s, hs, hiso⟩ ↦ ⟨s.map f, hs.map f, ?_⟩⟩
  · rintro ⟨s', hs', hiso⟩
    obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.1 hs'
    exact ⟨s, hs, by
      rwa [orderIsoSock_def, standardize_map_of_injOn (hf.mono fun _ hx ↦ hs.subset hx)] at hiso⟩
  · rwa [orderIsoSock_def, standardize_map_of_injOn (hf.mono fun _ hx ↦ hs.subset hx)]

@[simp, grind =]
theorem containsSockPattern_map_of_injective {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} (hf : Function.Injective f) (w : List α) (σ : List β) :
    ContainsSockPattern (w.map f) σ ↔ ContainsSockPattern w σ :=
  containsSockPattern_map_of_injOn hf.injOn

/-- Mapping `w` by a function injective on its elements preserves `ContainsConsSockPattern`. -/
theorem containsConsSockPattern_map_of_injOn {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} {w : List α} {σ : List β} (hf : Set.InjOn f {x | x ∈ w}) :
    ContainsConsSockPattern (w.map f) σ ↔ ContainsConsSockPattern w σ := by
  constructor
  · rintro ⟨s', ⟨u', v', huv'⟩, hiso⟩
    let s := (w.drop u'.length).take s'.length
    have hs_map : s.map f = s' := by
      have h1 : (w.map f).drop u'.length = s' ++ v' := by
        rw [← huv', List.append_assoc, List.drop_left]
      simpa [s, List.map_take, List.map_drop, List.take_left] using
        congrArg (List.take s'.length) h1
    have hs_inf : s <:+: w :=
      ⟨w.take u'.length, (w.drop u'.length).drop s'.length, by simp [s, List.take_append_drop]⟩
    refine ⟨s, hs_inf, ?_⟩
    rw [← hs_map] at hiso
    rwa [orderIsoSock_def, standardize_map_of_injOn (hf.mono fun _ hx ↦ hs_inf.sublist.subset hx)]
      at hiso
  · rintro ⟨s, ⟨u, v, rfl⟩, hiso⟩
    have hs_inf : s <:+: u ++ s ++ v := ⟨u, v, rfl⟩
    refine ⟨s.map f, ⟨u.map f, v.map f, by simp [List.append_assoc]⟩, ?_⟩
    rwa [orderIsoSock_def, standardize_map_of_injOn (hf.mono fun _ hx ↦ hs_inf.sublist.subset hx)]

@[simp, grind =]
theorem containsConsSockPattern_map_of_injective {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} (hf : Function.Injective f) (w : List α) (σ : List β) :
    ContainsConsSockPattern (w.map f) σ ↔ ContainsConsSockPattern w σ :=
  containsConsSockPattern_map_of_injOn hf.injOn

@[simp, grind =]
theorem containsSockPattern_standardize_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) :
    ContainsSockPattern (standardize w) σ ↔ ContainsSockPattern w σ :=
  containsSockPattern_map_of_injOn (injOn_idxOf_firstOccs w)

@[simp, grind =]
theorem containsConsSockPattern_standardize_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (σ : List β) :
    ContainsConsSockPattern (standardize w) σ ↔ ContainsConsSockPattern w σ :=
  containsConsSockPattern_map_of_injOn (injOn_idxOf_firstOccs w)

theorem OrderIsoSock.containsSockPattern_iff {α α' β β' : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    {w₁ : List α} {w₂ : List α'} {σ₁ : List β} {σ₂ : List β'}
    (hw : OrderIsoSock w₁ w₂) (hσ : OrderIsoSock σ₁ σ₂) :
    ContainsSockPattern w₁ σ₁ ↔ ContainsSockPattern w₂ σ₂ := by
  rw [← containsSockPattern_standardize_left w₁, ← containsSockPattern_standardize_left w₂,
    orderIsoSock_def.1 hw]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨(·.trans hσ), (·.trans hσ.symm)⟩

theorem OrderIsoSock.containsConsSockPattern_iff {α α' β β' : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    {w₁ : List α} {w₂ : List α'} {σ₁ : List β} {σ₂ : List β'}
    (hw : OrderIsoSock w₁ w₂) (hσ : OrderIsoSock σ₁ σ₂) :
    ContainsConsSockPattern w₁ σ₁ ↔ ContainsConsSockPattern w₂ σ₂ := by
  rw [← containsConsSockPattern_standardize_left w₁,
    ← containsConsSockPattern_standardize_left w₂, orderIsoSock_def.1 hw]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨(·.trans hσ), (·.trans hσ.symm)⟩

/-- A sock pattern has the form $a \cdots a b a \cdots a$ (`a^i b a^j` with `a ≠ b` and
`i, j > 0`). -/
@[expose] def IsAbaPowerPattern {β : Type*} (σ : List β) : Prop :=
  ∃ (a b : β) (i j : ℕ), a ≠ b ∧ 0 < i ∧ 0 < j ∧
    σ = List.replicate i a ++ [b] ++ List.replicate j a

theorem isAbaPowerPattern_def {β : Type*} {σ : List β} :
    IsAbaPowerPattern σ ↔
      ∃ (a b : β) (i j : ℕ), a ≠ b ∧ 0 < i ∧ 0 < j ∧
        σ = List.replicate i a ++ [b] ++ List.replicate j a := Iff.rfl

@[simp]
theorem isAbaPowerPattern_patAba : IsAbaPowerPattern patAba :=
  ⟨0, 1, 1, 1, by decide, Nat.zero_lt_one, Nat.zero_lt_one, rfl⟩

private lemma isAbaPowerPattern_of_orderIsoSock {α β : Type*} [DecidableEq α] [DecidableEq β]
    {u : List α} {v : List β} (huv : OrderIsoSock u v) (hu : IsAbaPowerPattern u) :
    IsAbaPowerPattern v := by
  obtain ⟨a, b, i, j, hab, hi, hj, rfl⟩ := hu
  have hstd_u : standardize (List.replicate i a ++ [b] ++ List.replicate j a) =
      List.replicate i 0 ++ [1] ++ List.replicate j 0 := by
    have hrep : ∀ (n : ℕ) (s : List α), a ∈ s →
        (List.replicate n a).foldl pushSeen s = s := by
      intro n s hs
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, pushSeen, hs, ih]
    have hf : firstOccs (List.replicate i a ++ [b] ++ List.replicate j a) = [a, b] := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hi) with ⟨i', rfl⟩
      simp [firstOccs, List.replicate_succ, List.foldl_append, pushSeen, hab.symm,
        hrep i' [a] (by simp), hrep j [a, b] (by simp)]
    rw [standardize, hf, List.map_append, List.map_append, List.map_replicate,
      List.map_replicate]
    simp [List.idxOf_cons, hab]
  have hv_ne : v ≠ [] := by
    intro hnil
    have hlen := huv.length_eq
    simp [hnil] at hlen
  let d := v.head hv_ne
  let g : ℕ → β := fun k ↦ (firstOccs v).getD k d
  have hstd_v : standardize v = List.replicate i 0 ++ [1] ++ List.replicate j 0 :=
    (orderIsoSock_def.1 huv).symm.trans hstd_u
  have hv_eq : v = List.replicate i (g 0) ++ [g 1] ++ List.replicate j (g 0) := by
    have hm := (map_getD_standardize v d).symm
    rw [hstd_v] at hm
    simpa [g] using hm
  have h0_mem : 0 ∈ standardize v := by
    rw [hstd_v]; exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_replicate.2 ⟨by omega, rfl⟩))
  have h1_mem : 1 ∈ standardize v := by
    rw [hstd_v]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
  exact ⟨g 0, g 1, i, j, fun h01 ↦ by
    have := injOn_getD_standardize v d h0_mem h1_mem h01; omega, hi, hj, hv_eq⟩

/-- `IsAbaPowerPattern` is invariant under sock order-isomorphism. -/
theorem OrderIsoSock.isAbaPowerPattern_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {σ₁ : List α} {σ₂ : List β} (h : OrderIsoSock σ₁ σ₂) :
    IsAbaPowerPattern σ₁ ↔ IsAbaPowerPattern σ₂ :=
  ⟨isAbaPowerPattern_of_orderIsoSock h, isAbaPowerPattern_of_orderIsoSock h.symm⟩

end Papers.arxiv_2408_05377

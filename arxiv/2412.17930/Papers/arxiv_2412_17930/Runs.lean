module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17930.Defs

import Mathlib.Data.List.Chain

/-!
# Maximal Contiguous Runs in Finite and Infinite Paperfolding Sequences

Formalizes maximal contiguous run decompositions for arbitrary lists over an alphabet with
decidable equality, finite paperfolding run sequences (`R_{\bf f}`, `S_{\bf f}`, `E_{\bf f}`),
and their infinite limits (`arXiv:2412.17930`, `arxiv2.tex`,
Sections 1–2):

1. **General maximal contiguous run decomposition**: `blockRuns`, `runLengths`, `runStarts`, and
   `runEnds` (with `1`-indexed start and end positions via cumulative prefix sums `scanAdd` of
   `runLengths`), together with uniqueness (`blockRuns_eq_iff`), reversal (`blockRuns_reverse`),
   injective-map equivariance (`blockRuns_map_of_injective`), sum of run lengths
   (`sum_runLengths`), concatenation laws, and block-constancy / boundary-difference lemmas.
2. **Finite paperfolding run sequences** (`\label{tab2}`, `arxiv2.tex:150-245`): `pfRuns`,
   `pfRunStarts`, `pfRunEnds`, and `1`-indexed lookups `pfRunLenAt`, `pfRunStartAt`,
   `pfRunEndAt` (with `0` at index `0` and out of range), the one-step extension formula
   `pfRuns_append_singleton` (plus `pfRuns_append_singleton_of_ge_two`), the exact run count
   `2 ^ (|f| - 1)` for nonempty `f` (`length_pfRuns`, `length_pfRunStarts_of_isUnfoldingList`,
   `length_pfRunEnds_of_isUnfoldingList`), and Table 2 (`regularPf_runs_tab2`).
3. **Infinite paperfolding run sequences**: `infPfRunLen`, `infPfRunStart`, `infPfRunEnd`,
   prefix stabilization for `1 ≤ n < 2 ^ (m - 1)` (`IsUnfoldingSeq.infPfRunLen_eq_pfRunLenAt`,
   `IsUnfoldingSeq.infPfRunStart_eq_pfRunStartAt`, `IsUnfoldingSeq.infPfRunEnd_eq_pfRunEndAt`), and
   exact block/boundary semantics on `infPfWord`.

## Main declarations

- `blockRuns`, `runLengths`, `runStarts`, `runEnds`, `blockRuns_eq_iff`, `blockRuns_reverse`,
  `blockRuns_map_of_injective`, `sum_runLengths`.
- `pfRuns`, `pfRunStarts`, `pfRunEnds`, `pfRunLenAt`, `pfRunStartAt`, `pfRunEndAt`,
  `pfRuns_append_singleton`, `length_pfRuns`, `pfRunEndAt_last`, `regularPf_runs_tab2`.
- `infPfRunLen`, `infPfRunStart`, `infPfRunEnd`, `IsUnfoldingSeq.infPfRunLen_eq_pfRunLenAt`,
  `IsUnfoldingSeq.infPfRunStart_eq_pfRunStartAt`, `IsUnfoldingSeq.infPfRunEnd_eq_pfRunEndAt`.

## Source correspondence

Corresponds to `arxiv2.tex` (`arXiv:2412.17930v2`):
- Section 1 (`\label{tab2}`, `arxiv2.tex:150-174`): `pfRuns`, `pfRunStarts`, `pfRunEnds`,
  `regularPf_runs_tab2`.
- Section 2 (`arxiv2.tex:225-245`, `275-278`): `pfRuns_append_singleton`, `length_pfRuns`,
  `length_pfRunStarts_of_isUnfoldingList`, `length_pfRunEnds_of_isUnfoldingList`,
  `pfRunStartAt_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section ListHelpers

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (i j : ℕ)
    (hl : l₁ = l₂) (hij : i = j) (h1 : i < l₁.length) (h2 : j < l₂.length) :
    l₁[i]'h1 = l₂[j]'h2 := by
  subst hl hij; rfl

/-- Cumulative prefix sums `[acc, acc + l₀, acc + l₀ + l₁, ...]` for computing run starts and
ends. -/
def scanAdd (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | r :: rs => acc :: scanAdd (acc + r) rs

lemma scanAdd_def (acc : ℕ) (l : List ℕ) :
    scanAdd acc l = match l with
      | [] => [acc]
      | r :: rs => acc :: scanAdd (acc + r) rs := by
  cases l <;> rfl

@[simp, grind =] lemma scanAdd_nil (acc : ℕ) : scanAdd acc [] = [acc] := rfl

@[simp, grind =] lemma scanAdd_cons (acc r : ℕ) (rs : List ℕ) :
    scanAdd acc (r :: rs) = acc :: scanAdd (acc + r) rs := rfl

@[simp, grind =] lemma length_scanAdd (acc : ℕ) (l : List ℕ) :
    (scanAdd acc l).length = l.length + 1 := by
  induction l generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih]

lemma getElem_scanAdd (acc : ℕ) (l : List ℕ) {i : ℕ} (hi : i < (scanAdd acc l).length) :
    (scanAdd acc l)[i] = acc + (l.take i).sum := by
  induction l generalizing acc i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | cons r rs ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [scanAdd_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (acc + r) (by simpa using hi)]
      omega

private lemma flatten_map_replicate_reverse {α : Type*} (r : List (α × ℕ)) :
    (r.reverse.map fun p ↦ List.replicate p.2 p.1).flatten =
      ((r.map fun p ↦ List.replicate p.2 p.1).flatten).reverse := by
  rw [List.map_reverse, List.flatten_reverse, List.map_map]
  congr 2
  ext p
  simp [List.reverse_replicate]

private lemma length_flatten_map_replicate {α : Type*} (r : List (α × ℕ)) :
    (r.map fun p ↦ List.replicate p.2 p.1).flatten.length = (r.map Prod.snd).sum := by
  rw [List.length_flatten, List.map_map]
  congr 1
  ext p
  simp

end ListHelpers

section BlockRuns

variable {α : Type*} [DecidableEq α]

/-- Maximal contiguous run decomposition of `w : List α` into pairs `(a, k)` where `a` occurs
`k ≥ 1` consecutive times and adjacent pairs have distinct symbols. -/
def blockRuns : List α → List (α × ℕ)
  | [] => []
  | a :: w =>
    match blockRuns w with
    | [] => [(a, 1)]
    | (b, k) :: rest => if a = b then (b, k + 1) :: rest else (a, 1) :: (b, k) :: rest

lemma blockRuns_def (w : List α) :
    blockRuns w = match w with
      | [] => []
      | a :: w' =>
        match blockRuns w' with
        | [] => [(a, 1)]
        | (b, k) :: rest => if a = b then (b, k + 1) :: rest else (a, 1) :: (b, k) :: rest := by
  cases w <;> rfl

@[simp, grind =] lemma blockRuns_nil : blockRuns ([] : List α) = [] := rfl

@[simp, grind =] lemma blockRuns_singleton (a : α) : blockRuns [a] = [(a, 1)] := rfl

lemma blockRuns_cons (a : α) (w : List α) :
    blockRuns (a :: w) =
      match blockRuns w with
      | [] => [(a, 1)]
      | (b, k) :: rest => if a = b then (b, k + 1) :: rest else (a, 1) :: (b, k) :: rest := rfl

lemma mem_blockRuns_pos {w : List α} {p : α × ℕ} (hp : p ∈ blockRuns w) : 1 ≤ p.2 := by
  induction w generalizing p with
  | nil => simp at hp
  | cons a w ih =>
    rw [blockRuns_cons] at hp
    rcases hbr : blockRuns w with _ | ⟨⟨b, k⟩, rest⟩ <;> rw [hbr] at hp
    · simp only [List.mem_singleton] at hp; subst hp; simp
    · dsimp only at hp
      split_ifs at hp
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · have hk : 1 ≤ k := ih (hbr ▸ List.mem_cons_self); omega
        · exact ih (hbr ▸ List.mem_cons_of_mem _ hmem)
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hmem
        · simp
        · exact ih (hbr ▸ List.mem_cons_self)
        · exact ih (hbr ▸ List.mem_cons_of_mem _ hmem)

lemma isChain_blockRuns (w : List α) :
    (blockRuns w).IsChain (fun x y ↦ x.1 ≠ y.1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [blockRuns_cons]
    rcases hbr : blockRuns w with _ | ⟨⟨b, k⟩, rest⟩
    · simp
    · rw [hbr] at ih
      dsimp only
      split_ifs with hab
      · cases rest with
        | nil => simp
        | cons c rest' =>
          rw [List.isChain_cons_cons] at ih ⊢; exact ⟨ih.1, ih.2⟩
      · exact List.isChain_cons_cons.2 ⟨hab, ih⟩

@[simp, grind =] lemma flatten_map_replicate_blockRuns (w : List α) :
    ((blockRuns w).map fun p ↦ List.replicate p.2 p.1).flatten = w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [blockRuns_cons]
    rcases hbr : blockRuns w with _ | ⟨⟨b, k⟩, rest⟩ <;> rw [hbr] at ih
    · simpa using congrArg (a :: ·) ih
    · dsimp only
      split_ifs with hab
      · subst hab; simpa [List.replicate_succ] using congrArg (a :: ·) ih
      · simpa using congrArg (a :: ·) ih

private lemma blockRuns_flatten_of_pos_of_isChain (r : List (α × ℕ))
    (hpos : ∀ p ∈ r, 1 ≤ p.2) (hchain : r.IsChain (fun x y ↦ x.1 ≠ y.1)) :
    blockRuns ((r.map fun p ↦ List.replicate p.2 p.1).flatten) = r := by
  induction r with
  | nil => simp
  | cons p r' ih =>
    rcases p with ⟨a, k⟩
    have hk : 1 ≤ k := hpos (a, k) List.mem_cons_self
    have ihr' : blockRuns ((r'.map fun q ↦ List.replicate q.2 q.1).flatten) = r' :=
      ih (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)) hchain.tail
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hstep : ∀ n : ℕ,
        blockRuns (List.replicate (n + 1) a ++ (r'.map fun q ↦ List.replicate q.2 q.1).flatten) =
          (a, n + 1) :: r' := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.zero_add, List.replicate_one, List.singleton_append, blockRuns_cons, ihr']
        cases r' with
        | nil => rfl
        | cons q r'' =>
          rcases q with ⟨b, l⟩
          have hab : a ≠ b := (List.isChain_cons_cons.1 hchain).1
          simp [hab]
      | succ n ihn =>
        rw [show n + 1 + 1 = (n + 1) + 1 by omega, List.replicate_succ, List.cons_append,
          blockRuns_cons, ihn]
        simp
    simpa only [List.map_cons, List.flatten_cons] using hstep m

/-- Uniqueness characterization of maximal contiguous run decomposition: `blockRuns w = r` iff
`r` flattens to `w`, every block length is at least `1`, and adjacent blocks have distinct
symbols. -/
theorem blockRuns_eq_iff {w : List α} {r : List (α × ℕ)} :
    blockRuns w = r ↔
      w = (r.map fun p ↦ List.replicate p.2 p.1).flatten ∧
        (∀ p ∈ r, 1 ≤ p.2) ∧
        r.IsChain (fun x y ↦ x.1 ≠ y.1) := by
  constructor
  · rintro rfl
    exact ⟨(flatten_map_replicate_blockRuns w).symm,
      fun _ hp ↦ mem_blockRuns_pos hp, isChain_blockRuns w⟩
  · rintro ⟨rfl, hpos, hchain⟩
    exact blockRuns_flatten_of_pos_of_isChain r hpos hchain

@[simp, grind =] lemma blockRuns_eq_nil_iff {w : List α} : blockRuns w = [] ↔ w = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hf := flatten_map_replicate_blockRuns w
  rw [h] at hf
  simpa using hf.symm

lemma blockRuns_ne_nil {w : List α} (hw : w ≠ []) : blockRuns w ≠ [] := by
  rwa [ne_eq, blockRuns_eq_nil_iff]

lemma blockRuns_replicate {n : ℕ} (hn : 1 ≤ n) (a : α) :
    blockRuns (List.replicate n a) = [(a, n)] := by
  rw [blockRuns_eq_iff]
  refine ⟨by simp, ?_, List.IsChain.singleton _⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact hn

lemma blockRuns_reverse (w : List α) : blockRuns w.reverse = (blockRuns w).reverse := by
  rw [blockRuns_eq_iff]
  refine ⟨?_, fun p hp ↦ mem_blockRuns_pos (List.mem_reverse.1 hp), ?_⟩
  · rw [flatten_map_replicate_reverse, flatten_map_replicate_blockRuns]
  · rw [List.isChain_reverse]; exact (isChain_blockRuns w).imp fun _ _ h ↦ h.symm

lemma blockRuns_map_of_injective {β : Type*} [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (w : List α) :
    blockRuns (w.map g) = (blockRuns w).map fun p ↦ (g p.1, p.2) := by
  rw [blockRuns_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : ((fun p : β × ℕ ↦ List.replicate p.2 p.1) ∘ fun p : α × ℕ ↦ (g p.1, p.2)) =
        (List.map g) ∘ (fun p : α × ℕ ↦ List.replicate p.2 p.1) := by
      ext p; simp [List.map_replicate]
    rw [List.map_map, hcomp, ← List.map_map, ← List.map_flatten, flatten_map_replicate_blockRuns]
  · intro p hp
    rcases List.mem_map.1 hp with ⟨q, hq, rfl⟩
    exact mem_blockRuns_pos (α := α) hq
  · rw [List.isChain_map]
    exact (isChain_blockRuns w).imp fun _ _ h hEq ↦ h (hg hEq)

lemma head_blockRuns {w : List α} (hw : w ≠ []) :
    ((blockRuns w).head (blockRuns_ne_nil hw)).1 = w.head hw := by
  obtain ⟨⟨a, k⟩, rest, hbr⟩ := List.exists_cons_of_ne_nil (blockRuns_ne_nil hw)
  have hk : 1 ≤ k := mem_blockRuns_pos (hbr ▸ List.mem_cons_self)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hw_eq : w = a :: (List.replicate m a ++
      (rest.map fun q ↦ List.replicate q.2 q.1).flatten) := by
    rw [← flatten_map_replicate_blockRuns w, hbr, List.map_cons, List.flatten_cons,
      show m + 1 = 1 + m by omega, List.replicate_add]
    simp
  have hhd_w : w.head hw = a := by rw [List.head_eq_getElem_zero]; simp [hw_eq]
  have hhd_b : ((blockRuns w).head (blockRuns_ne_nil hw)) = (a, m + 1) := by
    rw [List.head_eq_getElem_zero]
    exact list_getElem_congr 0 0 hbr rfl _ (by simp)
  rw [hhd_b, hhd_w]

lemma getLast_blockRuns {w : List α} (hw : w ≠ []) :
    ((blockRuns w).getLast (blockRuns_ne_nil hw)).1 = w.getLast hw := by
  have hrev := head_blockRuns (List.reverse_ne_nil_iff.2 hw)
  have h1 : (blockRuns w.reverse).head (blockRuns_ne_nil (List.reverse_ne_nil_iff.2 hw)) =
      (blockRuns w).reverse.head (List.reverse_ne_nil_iff.2 (blockRuns_ne_nil hw)) := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    exact list_getElem_congr 0 0 (blockRuns_reverse w) rfl _ _
  rw [h1, List.head_reverse, List.head_reverse] at hrev
  exact hrev

lemma blockRuns_append_of_ne {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (huv : u.getLast hu ≠ v.head hv) :
    blockRuns (u ++ v) = blockRuns u ++ blockRuns v := by
  rw [blockRuns_eq_iff]
  refine ⟨by simp, fun p hp ↦ ?_, (isChain_blockRuns u).append (isChain_blockRuns v) ?_⟩
  · rcases List.mem_append.1 hp with hp | hp <;> exact mem_blockRuns_pos hp
  · intro x hx y hy
    rw [List.getLast?_eq_some_getLast (blockRuns_ne_nil hu), Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head (blockRuns_ne_nil hv), Option.mem_some_iff] at hy
    subst hx hy
    rwa [getLast_blockRuns hu, head_blockRuns hv]

lemma blockRuns_append_of_eq {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (huv : u.getLast hu = v.head hv) :
    blockRuns (u ++ v) =
      (blockRuns u).dropLast ++
        [(((blockRuns u).getLast (blockRuns_ne_nil hu)).1,
          ((blockRuns u).getLast (blockRuns_ne_nil hu)).2 +
            ((blockRuns v).head (blockRuns_ne_nil hv)).2)] ++
        (blockRuns v).tail := by
  set bu := blockRuns u
  set bv := blockRuns v
  have hbu : bu ≠ [] := blockRuns_ne_nil hu
  have hbv : bv ≠ [] := blockRuns_ne_nil hv
  set lu := bu.getLast hbu
  set hv0 := bv.head hbv
  have hfst : lu.1 = hv0.1 := (getLast_blockRuns hu).trans (huv.trans (head_blockRuns hv).symm)
  have hbu_eq : bu.dropLast ++ [lu] = bu := List.dropLast_append_getLast hbu
  have hbv_eq : hv0 :: bv.tail = bv := List.cons_head_tail hbv
  rw [blockRuns_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hu_flat : ((bu.dropLast.map fun p ↦ List.replicate p.2 p.1).flatten) ++
        List.replicate lu.2 lu.1 = u := by
      have h := flatten_map_replicate_blockRuns u
      change (bu.map fun p ↦ List.replicate p.2 p.1).flatten = u at h
      rw [← hbu_eq, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton] at h
      exact h
    have hv_flat : List.replicate hv0.2 lu.1 ++
        ((bv.tail.map fun p ↦ List.replicate p.2 p.1).flatten) = v := by
      have h := flatten_map_replicate_blockRuns v
      change (bv.map fun p ↦ List.replicate p.2 p.1).flatten = v at h
      rw [← hbv_eq, List.map_cons, List.flatten_cons, ← hfst] at h
      exact h
    simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
      List.replicate_add]
    conv_lhs => rw [← hu_flat, ← hv_flat]
    simp only [List.append_assoc]
    rfl
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | rfl) | hp
    · exact mem_blockRuns_pos (List.dropLast_subset _ hp)
    · have hlu : 1 ≤ lu.2 := mem_blockRuns_pos (List.getLast_mem hbu)
      omega
    · exact mem_blockRuns_pos (List.mem_of_mem_tail hp)
  · have hcu : (bu.dropLast ++ [lu]).IsChain (fun x y ↦ x.1 ≠ y.1) := by
      rw [hbu_eq]; exact isChain_blockRuns u
    have hcv : (hv0 :: bv.tail).IsChain (fun x y ↦ x.1 ≠ y.1) := by
      rw [hbv_eq]; exact isChain_blockRuns v
    refine (hcu.left_of_append.append (List.IsChain.singleton _) fun x hx y hy ↦ ?_).append
      hcv.tail fun x hx y hy ↦ ?_
    · simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
      exact (List.isChain_append.1 hcu).2.2 x hx lu rfl
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
      simp only [List.getLast?_singleton, Option.mem_some_iff] at hx; subst hx
      simpa [hfst] using hcv.rel_head? hy

/-- Sequence of maximal contiguous run lengths of `w : List α`. -/
def runLengths (w : List α) : List ℕ :=
  (blockRuns w).map Prod.snd

lemma runLengths_def (w : List α) : runLengths w = (blockRuns w).map Prod.snd := rfl

@[simp, grind =] lemma runLengths_nil : runLengths ([] : List α) = [] := rfl

@[simp, grind =] lemma runLengths_singleton (a : α) : runLengths [a] = [1] := rfl

@[simp, grind =] lemma length_runLengths (w : List α) :
    (runLengths w).length = (blockRuns w).length := by
  simp [runLengths_def]

@[simp, grind =] lemma sum_runLengths (w : List α) : (runLengths w).sum = w.length := by
  rw [runLengths_def, ← length_flatten_map_replicate, flatten_map_replicate_blockRuns]

@[simp, grind =] lemma runLengths_eq_nil_iff {w : List α} : runLengths w = [] ↔ w = [] := by
  simp [runLengths_def]

lemma runLengths_ne_nil {w : List α} (hw : w ≠ []) : runLengths w ≠ [] := by
  rwa [ne_eq, runLengths_eq_nil_iff]

lemma mem_runLengths_pos {w : List α} {k : ℕ} (hk : k ∈ runLengths w) : 1 ≤ k := by
  rw [runLengths_def, List.mem_map] at hk
  rcases hk with ⟨p, hp, rfl⟩
  exact mem_blockRuns_pos hp

lemma runLengths_replicate {n : ℕ} (hn : 1 ≤ n) (a : α) :
    runLengths (List.replicate n a) = [n] := by
  simp [runLengths_def, blockRuns_replicate hn a]

lemma runLengths_reverse (w : List α) : runLengths w.reverse = (runLengths w).reverse := by
  simp [runLengths_def, blockRuns_reverse, List.map_reverse]

lemma runLengths_map_of_injective {β : Type*} [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (w : List α) :
    runLengths (w.map g) = runLengths w := by
  simp [runLengths_def, blockRuns_map_of_injective hg w, List.map_map]

lemma runLengths_append_of_ne {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (huv : u.getLast hu ≠ v.head hv) :
    runLengths (u ++ v) = runLengths u ++ runLengths v := by
  simp [runLengths_def, blockRuns_append_of_ne hu hv huv]

lemma runLengths_append_of_eq {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (huv : u.getLast hu = v.head hv) :
    runLengths (u ++ v) =
      (runLengths u).dropLast ++
        [(runLengths u).getLast (runLengths_ne_nil hu) +
          (runLengths v).head (runLengths_ne_nil hv)] ++
        (runLengths v).tail := by
  have h1 : (runLengths u).getLast (runLengths_ne_nil hu) =
      ((blockRuns u).getLast (blockRuns_ne_nil hu)).2 := by
    simp only [runLengths_def]
    exact List.getLast_map (by simp [blockRuns_ne_nil hu])
  have h2 : (runLengths v).head (runLengths_ne_nil hv) =
      ((blockRuns v).head (blockRuns_ne_nil hv)).2 := by
    simp only [runLengths_def]
    exact List.head_map (by simp [blockRuns_ne_nil hv])
  simp only [runLengths_def, blockRuns_append_of_eq hu hv huv, List.map_append,
    List.map_singleton, List.map_dropLast, List.map_tail]
  rw [← h1, ← h2]
  rfl

/-- `1`-indexed ending positions of each maximal contiguous run in `w : List α`. -/
def runEnds (w : List α) : List ℕ :=
  (scanAdd 0 (runLengths w)).tail

/-- `1`-indexed starting positions of each maximal contiguous run in `w : List α`. -/
def runStarts (w : List α) : List ℕ :=
  (scanAdd 1 (runLengths w)).dropLast

lemma runEnds_def (w : List α) : runEnds w = (scanAdd 0 (runLengths w)).tail := rfl

lemma runStarts_def (w : List α) : runStarts w = (scanAdd 1 (runLengths w)).dropLast := rfl

@[simp, grind =] lemma runEnds_nil : runEnds ([] : List α) = [] := rfl

@[simp, grind =] lemma runStarts_nil : runStarts ([] : List α) = [] := rfl

@[simp, grind =] lemma runEnds_singleton (a : α) : runEnds [a] = [1] := rfl

@[simp, grind =] lemma runStarts_singleton (a : α) : runStarts [a] = [1] := rfl

@[simp, grind =] lemma length_runEnds (w : List α) :
    (runEnds w).length = (runLengths w).length := by
  simp [runEnds_def]

@[simp, grind =] lemma length_runStarts (w : List α) :
    (runStarts w).length = (runLengths w).length := by
  simp [runStarts_def]

lemma getElem_runEnds (w : List α) {i : ℕ} (hi : i < (runEnds w).length) :
    (runEnds w)[i] = ((runLengths w).take (i + 1)).sum := by
  have hi_scan : i + 1 < (scanAdd 0 (runLengths w)).length := by
    rw [length_scanAdd]; rw [length_runEnds] at hi; omega
  have h1 := list_getElem_congr i i (runEnds_def w) rfl hi (by simpa [runEnds_def] using hi)
  rw [h1, List.getElem_tail, getElem_scanAdd 0 (runLengths w) hi_scan, Nat.zero_add]

lemma getElem_runStarts (w : List α) {i : ℕ} (hi : i < (runStarts w).length) :
    (runStarts w)[i] = ((runLengths w).take i).sum + 1 := by
  have hi_scan : i < (scanAdd 1 (runLengths w)).length := by
    rw [length_scanAdd]; rw [length_runStarts] at hi; omega
  have h1 := list_getElem_congr i i (runStarts_def w) rfl hi (by simpa [runStarts_def] using hi)
  rw [h1, List.getElem_dropLast, getElem_scanAdd 1 (runLengths w) hi_scan, Nat.add_comm]

lemma getElem_runStarts_zero {w : List α} (hw : w ≠ []) :
    (runStarts w)[0]'(by
      rw [length_runStarts]; exact List.length_pos_of_ne_nil (runLengths_ne_nil hw)) = 1 := by
  rw [getElem_runStarts]; simp

lemma getElem_runStarts_succ (w : List α) {i : ℕ} (hi : i + 1 < (runLengths w).length) :
    (runStarts w)[i + 1]'(by rw [length_runStarts]; exact hi) =
      (runEnds w)[i]'(by rw [length_runEnds]; omega) + 1 := by
  rw [getElem_runStarts, getElem_runEnds]

lemma one_le_getElem_runStarts (w : List α) {i : ℕ} (hi : i < (runStarts w).length) :
    1 ≤ (runStarts w)[i] := by
  rw [getElem_runStarts]; omega

lemma one_le_getElem_runEnds (w : List α) {i : ℕ} (hi : i < (runEnds w).length) :
    1 ≤ (runEnds w)[i] := by
  have hir : i < (runLengths w).length := by simpa using hi
  rw [getElem_runEnds, List.take_succ_eq_append_getElem hir, List.sum_append, List.sum_singleton]
  have hpos : 1 ≤ (runLengths w)[i] := mem_runLengths_pos (List.getElem_mem hir)
  omega

lemma getElem_runEnds_sub_getElem_runStarts (w : List α) {i : ℕ} (hi : i < (runLengths w).length) :
    (runEnds w)[i]'(by simpa using hi) - (runStarts w)[i]'(by simpa using hi) + 1 =
      (runLengths w)[i] := by
  rw [getElem_runEnds, getElem_runStarts, List.take_succ_eq_append_getElem hi,
    List.sum_append, List.sum_singleton]
  have hpos : 1 ≤ (runLengths w)[i] := mem_runLengths_pos (List.getElem_mem hi)
  omega

lemma getElem_runStarts_le_getElem_runEnds (w : List α) {i : ℕ} (hi : i < (runLengths w).length) :
    (runStarts w)[i]'(by simpa using hi) ≤ (runEnds w)[i]'(by simpa using hi) := by
  rw [getElem_runEnds, getElem_runStarts, List.take_succ_eq_append_getElem hi,
    List.sum_append, List.sum_singleton]
  have hpos : 1 ≤ (runLengths w)[i] := mem_runLengths_pos (List.getElem_mem hi)
  omega

lemma getElem_runEnds_le_length (w : List α) {i : ℕ} (hi : i < (runEnds w).length) :
    (runEnds w)[i] ≤ w.length := by
  rw [getElem_runEnds, ← sum_runLengths w]
  calc
    ((runLengths w).take (i + 1)).sum ≤
        ((runLengths w).take (i + 1)).sum + ((runLengths w).drop (i + 1)).sum :=
      Nat.le_add_right _ _
    _ = (runLengths w).sum := by rw [← List.sum_append, List.take_append_drop]

lemma getLast_runEnds {w : List α} (hw : w ≠ []) :
    (runEnds w).getLast (by
      rw [← List.length_pos_iff_ne_nil, length_runEnds]
      exact List.length_pos_of_ne_nil (runLengths_ne_nil hw)) = w.length := by
  have hne : runEnds w ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, length_runEnds]
    exact List.length_pos_of_ne_nil (runLengths_ne_nil hw)
  rw [List.getLast_eq_getElem hne, getElem_runEnds, length_runEnds]
  have hlen : 0 < (runLengths w).length := List.length_pos_of_ne_nil (runLengths_ne_nil hw)
  rw [show (runLengths w).length - 1 + 1 = (runLengths w).length by omega,
    List.take_of_length_le le_rfl, sum_runLengths]

lemma getElem_eq_blockRuns_fst_of_mem_run (w : List α) {i t : ℕ}
    (hi : i < (blockRuns w).length)
    (ht1 : (runStarts w)[i]'(by simpa using hi) ≤ t)
    (ht2 : t ≤ (runEnds w)[i]'(by simpa using hi)) :
    w[t - 1]'(by
      have := getElem_runEnds_le_length w (i := i) (by simpa using hi)
      have := one_le_getElem_runStarts w (i := i) (by simpa using hi)
      omega) = (blockRuns w)[i].1 := by
  set b := blockRuns w
  have hir : i < (runLengths w).length := by simpa using hi
  have hS : (runStarts w)[i]'(by simpa using hi) = ((runLengths w).take i).sum + 1 :=
    getElem_runStarts w (by simpa using hi)
  have hE : (runEnds w)[i]'(by simpa using hi) =
      ((runLengths w).take i).sum + (runLengths w)[i] := by
    rw [getElem_runEnds, List.take_succ_eq_append_getElem hir, List.sum_append, List.sum_singleton]
  have hb_split : b = b.take i ++ b[i] :: b.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i b, List.drop_eq_getElem_cons hi]
  let rep := fun p : α × ℕ ↦ List.replicate p.2 p.1
  let lBefore := ((b.take i).map rep).flatten
  let lCurr := List.replicate b[i].2 b[i].1
  let lAfter := ((b.drop (i + 1)).map rep).flatten
  have hw_split : w = lBefore ++ (lCurr ++ lAfter) := by
    conv_lhs => rw [← flatten_map_replicate_blockRuns w]
    change (b.map rep).flatten = lBefore ++ (lCurr ++ lAfter)
    conv_lhs => rw [hb_split]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
    rfl
  have hlBefore_len : lBefore.length = ((runLengths w).take i).sum := by
    dsimp [lBefore]; rw [length_flatten_map_replicate, runLengths_def, ← List.map_take]
  have hlCurr_len : lCurr.length = (runLengths w)[i] := by
    dsimp [lCurr, b]; simp [runLengths_def]
  have ht_ge : lBefore.length ≤ t - 1 := by omega
  have ht_lt : t - 1 - lBefore.length < lCurr.length := by omega
  have hw_len : t - 1 < (lBefore ++ (lCurr ++ lAfter)).length := by
    rw [← hw_split]; have := getElem_runEnds_le_length w (i := i) (by simpa using hi); omega
  calc
    w[t - 1]'(by
        have := getElem_runEnds_le_length w (i := i) (by simpa using hi)
        have := one_le_getElem_runStarts w (i := i) (by simpa using hi)
        omega) = (lBefore ++ (lCurr ++ lAfter))[t - 1]'hw_len :=
      list_getElem_congr (t - 1) (t - 1) hw_split rfl _ _
    _ = (lCurr ++ lAfter)[t - 1 - lBefore.length]'(by
          rw [List.length_append] at hw_len; omega) := List.getElem_append_right ht_ge
    _ = lCurr[t - 1 - lBefore.length]'ht_lt := List.getElem_append_left ht_lt
    _ = b[i].1 := by simp [lCurr]

lemma getElem_eq_getElem_runStart (w : List α) {i t : ℕ}
    (hi : i < (runStarts w).length)
    (ht1 : (runStarts w)[i] ≤ t)
    (ht2 : t ≤ (runEnds w)[i]'(by simpa using hi)) :
    w[t - 1]'(by
      have := getElem_runEnds_le_length w (i := i) (by simpa using hi)
      have := one_le_getElem_runStarts w hi
      omega) =
      w[(runStarts w)[i] - 1]'(by
        have h1 := one_le_getElem_runStarts w hi
        have h2 := getElem_runStarts_le_getElem_runEnds w (i := i) (by simpa using hi)
        have h3 := getElem_runEnds_le_length w (i := i) (by simpa using hi)
        omega) := by
  have hib : i < (blockRuns w).length := by simpa using hi
  rw [getElem_eq_blockRuns_fst_of_mem_run w hib ht1 ht2,
    getElem_eq_blockRuns_fst_of_mem_run w hib le_rfl
      (getElem_runStarts_le_getElem_runEnds w (by simpa using hi))]

lemma getElem_runEnd_ne_getElem_runEnd_sub_one (w : List α) {i : ℕ}
    (hi : i + 1 < (runEnds w).length) :
    w[(runEnds w)[i]]'(by
      have hir : i + 1 < (runLengths w).length := by simpa using hi
      have h1 := getElem_runStarts_succ w hir
      have h2 := getElem_runStarts_le_getElem_runEnds w hir
      have h3 := getElem_runEnds_le_length w (i := i + 1) (by simpa using hir)
      omega) ≠
      w[(runEnds w)[i] - 1]'(by
        have h1 := one_le_getElem_runEnds w (Nat.lt_of_succ_lt hi)
        have h2 := getElem_runEnds_le_length w (Nat.lt_of_succ_lt hi)
        omega) := by
  have hir : i + 1 < (runLengths w).length := by simpa using hi
  have hib : i + 1 < (blockRuns w).length := by simpa using hi
  have h1 := getElem_runStarts_succ w hir
  have h2 := getElem_runStarts_le_getElem_runEnds w hir
  have h3 := getElem_runEnds_le_length w (i := i + 1) (by simpa using hir)
  have he1 : w[(runEnds w)[i]]'(by omega) = (blockRuns w)[i + 1].1 := by
    have hE1 := list_getElem_congr ((runEnds w)[i]) ((runEnds w)[i] + 1 - 1) rfl (by omega)
      (by omega : (runEnds w)[i] < w.length) (by omega)
    rw [hE1]
    exact getElem_eq_blockRuns_fst_of_mem_run w hib (by omega) (by omega)
  have he0 : w[(runEnds w)[i] - 1]'(by
      have := one_le_getElem_runEnds w (Nat.lt_of_succ_lt hi)
      have := getElem_runEnds_le_length w (Nat.lt_of_succ_lt hi)
      omega) = (blockRuns w)[i].1 :=
    getElem_eq_blockRuns_fst_of_mem_run w (Nat.lt_of_succ_lt hib)
      (getElem_runStarts_le_getElem_runEnds w (Nat.lt_of_succ_lt hir)) le_rfl
  rw [he1, he0]
  exact ((List.isChain_iff_getElem.1 (isChain_blockRuns w)) i hib).symm

end BlockRuns

section FinitePaperfoldingRuns

/-- Sequence of maximal contiguous run lengths `R_{\bf f}` of `pfWord f`. -/
def pfRuns (f : List ℤ) : List ℕ := runLengths (pfWord f)

/-- `1`-indexed starting positions `S_{\bf f}` of the runs of `pfWord f`. -/
def pfRunStarts (f : List ℤ) : List ℕ := runStarts (pfWord f)

/-- `1`-indexed ending positions `E_{\bf f}` of the runs of `pfWord f`. -/
def pfRunEnds (f : List ℤ) : List ℕ := runEnds (pfWord f)

/-- `1`-indexed lookup `R_{\bf f}[n]` of the `n`-th run length, returning `0` at `n = 0` or out
of range. -/
def pfRunLenAt (f : List ℤ) (n : ℕ) : ℕ :=
  if 1 ≤ n then (pfRuns f).getD (n - 1) 0 else 0

/-- `1`-indexed lookup `S_{\bf f}[n]` of the `n`-th run start, returning `0` at `n = 0` or out of
range. -/
def pfRunStartAt (f : List ℤ) (n : ℕ) : ℕ :=
  if 1 ≤ n then (pfRunStarts f).getD (n - 1) 0 else 0

/-- `1`-indexed lookup `E_{\bf f}[n]` of the `n`-th run end, returning `0` at `n = 0` or out of
range. -/
def pfRunEndAt (f : List ℤ) (n : ℕ) : ℕ :=
  if 1 ≤ n then (pfRunEnds f).getD (n - 1) 0 else 0

lemma pfRuns_def (f : List ℤ) : pfRuns f = runLengths (pfWord f) := rfl
lemma pfRunStarts_def (f : List ℤ) : pfRunStarts f = runStarts (pfWord f) := rfl
lemma pfRunEnds_def (f : List ℤ) : pfRunEnds f = runEnds (pfWord f) := rfl

lemma pfRunLenAt_def (f : List ℤ) (n : ℕ) :
    pfRunLenAt f n = if 1 ≤ n then (pfRuns f).getD (n - 1) 0 else 0 := rfl

lemma pfRunStartAt_def (f : List ℤ) (n : ℕ) :
    pfRunStartAt f n = if 1 ≤ n then (pfRunStarts f).getD (n - 1) 0 else 0 := rfl

lemma pfRunEndAt_def (f : List ℤ) (n : ℕ) :
    pfRunEndAt f n = if 1 ≤ n then (pfRunEnds f).getD (n - 1) 0 else 0 := rfl

@[simp, grind =] lemma pfRuns_nil : pfRuns [] = [] := by simp [pfRuns_def, pfWord_nil]
@[simp, grind =] lemma pfRunStarts_nil :
    pfRunStarts [] = [] := by
  simp [pfRunStarts_def, pfWord_nil]
@[simp, grind =] lemma pfRunEnds_nil : pfRunEnds [] = [] := by simp [pfRunEnds_def, pfWord_nil]
@[simp, grind =] lemma pfRuns_singleton (a : ℤ) : pfRuns [a] = [1] := by
  simp [pfRuns_def, pfWord_singleton]
@[simp, grind =] lemma pfRunStarts_singleton (a : ℤ) : pfRunStarts [a] = [1] := by
  simp [pfRunStarts_def, pfWord_singleton]
@[simp, grind =] lemma pfRunEnds_singleton (a : ℤ) : pfRunEnds [a] = [1] := by
  simp [pfRunEnds_def, pfWord_singleton]

@[simp, grind =] lemma length_pfRunStarts (f : List ℤ) :
    (pfRunStarts f).length = (pfRuns f).length := by
  simp [pfRunStarts_def, pfRuns_def]

@[simp, grind =] lemma length_pfRunEnds (f : List ℤ) :
    (pfRunEnds f).length = (pfRuns f).length := by
  simp [pfRunEnds_def, pfRuns_def]

@[simp, grind =] lemma sum_pfRuns (f : List ℤ) : (pfRuns f).sum = 2 ^ f.length - 1 := by
  rw [pfRuns_def, sum_runLengths, length_pfWord]

lemma pfRuns_eq_nil_iff {f : List ℤ} : pfRuns f = [] ↔ f = [] := by
  rw [pfRuns_def, runLengths_eq_nil_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact pfWord_nil⟩
  by_contra hf
  exact pfWord_ne_nil hf h

attribute [simp, grind =] pfRuns_eq_nil_iff

lemma pfRuns_ne_nil {f : List ℤ} (hf : f ≠ []) : pfRuns f ≠ [] := by
  rwa [ne_eq, pfRuns_eq_nil_iff]

lemma getElem_pfRunStarts (f : List ℤ) {i : ℕ} (hi : i < (pfRunStarts f).length) :
    (pfRunStarts f)[i] = ((pfRuns f).take i).sum + 1 :=
  getElem_runStarts (pfWord f) hi

lemma getElem_pfRunEnds (f : List ℤ) {i : ℕ} (hi : i < (pfRunEnds f).length) :
    (pfRunEnds f)[i] = ((pfRuns f).take (i + 1)).sum :=
  getElem_runEnds (pfWord f) hi

@[simp, grind =] lemma pfRunLenAt_zero (f : List ℤ) : pfRunLenAt f 0 = 0 := rfl
@[simp, grind =] lemma pfRunStartAt_zero (f : List ℤ) : pfRunStartAt f 0 = 0 := rfl
@[simp, grind =] lemma pfRunEndAt_zero (f : List ℤ) : pfRunEndAt f 0 = 0 := rfl
@[simp, grind =] lemma pfRunLenAt_nil (n : ℕ) : pfRunLenAt [] n = 0 := by simp [pfRunLenAt_def]
@[simp, grind =] lemma pfRunStartAt_nil (n : ℕ) : pfRunStartAt [] n = 0 := by
  simp [pfRunStartAt_def]
@[simp, grind =] lemma pfRunEndAt_nil (n : ℕ) : pfRunEndAt [] n = 0 := by simp [pfRunEndAt_def]

@[simp, grind =] lemma pfRunLenAt_eq_zero_of_lt {f : List ℤ} {n : ℕ}
    (hn : (pfRuns f).length < n) : pfRunLenAt f n = 0 := by
  have hn1 : 1 ≤ n := by omega
  simp only [pfRunLenAt_def, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by omega), Option.getD_none]

@[simp, grind =] lemma pfRunStartAt_eq_zero_of_lt {f : List ℤ} {n : ℕ}
    (hn : (pfRuns f).length < n) : pfRunStartAt f n = 0 := by
  have hn1 : 1 ≤ n := by omega
  simp only [pfRunStartAt_def, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by rw [length_pfRunStarts]; omega), Option.getD_none]

@[simp, grind =] lemma pfRunEndAt_eq_zero_of_lt {f : List ℤ} {n : ℕ}
    (hn : (pfRuns f).length < n) : pfRunEndAt f n = 0 := by
  have hn1 : 1 ≤ n := by omega
  simp only [pfRunEndAt_def, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by rw [length_pfRunEnds]; omega), Option.getD_none]

lemma pfRunLenAt_eq_getElem {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunLenAt f n = (pfRuns f)[n - 1]'(by omega) := by
  simp only [pfRunLenAt_def, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

lemma pfRunStartAt_eq_getElem {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunStartAt f n = (pfRunStarts f)[n - 1]'(by rw [length_pfRunStarts]; omega) := by
  simp only [pfRunStartAt_def, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [length_pfRunStarts]; omega), Option.getD_some]

lemma pfRunEndAt_eq_getElem {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunEndAt f n = (pfRunEnds f)[n - 1]'(by rw [length_pfRunEnds]; omega) := by
  simp only [pfRunEndAt_def, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [length_pfRunEnds]; omega), Option.getD_some]

lemma pfRunStartAt_one {f : List ℤ} (hf : f ≠ []) : pfRunStartAt f 1 = 1 := by
  have hlen : 1 ≤ (pfRuns f).length := List.length_pos_of_ne_nil (pfRuns_ne_nil hf)
  rw [pfRunStartAt_eq_getElem le_rfl hlen, getElem_pfRunStarts]
  simp

lemma one_le_pfRunLenAt {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ (pfRuns f).length) :
    1 ≤ pfRunLenAt f n := by
  rw [pfRunLenAt_eq_getElem hn1 hn2]
  exact mem_runLengths_pos (List.getElem_mem _)

lemma one_le_pfRunStartAt {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ (pfRuns f).length) :
    1 ≤ pfRunStartAt f n := by
  rw [pfRunStartAt_eq_getElem hn1 hn2, getElem_pfRunStarts]; omega

lemma one_le_pfRunEndAt {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ (pfRuns f).length) :
    1 ≤ pfRunEndAt f n := by
  rw [pfRunEndAt_eq_getElem hn1 hn2]
  exact one_le_getElem_runEnds (pfWord f) _

lemma pfRunStartAt_le_pfRunEndAt {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunStartAt f n ≤ pfRunEndAt f n := by
  rw [pfRunStartAt_eq_getElem hn1 hn2, pfRunEndAt_eq_getElem hn1 hn2]
  exact getElem_runStarts_le_getElem_runEnds (pfWord f) (by rw [← pfRuns_def]; omega)

lemma pfRunEndAt_le_two_pow_sub_one {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunEndAt f n ≤ 2 ^ f.length - 1 := by
  rw [pfRunEndAt_eq_getElem hn1 hn2, ← length_pfWord f]
  exact getElem_runEnds_le_length (pfWord f) _

lemma pfRunEndAt_sub_pfRunStartAt {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunEndAt f n - pfRunStartAt f n + 1 = pfRunLenAt f n := by
  rw [pfRunEndAt_eq_getElem hn1 hn2, pfRunStartAt_eq_getElem hn1 hn2,
    pfRunLenAt_eq_getElem hn1 hn2]
  exact getElem_runEnds_sub_getElem_runStarts (pfWord f) (by rw [← pfRuns_def]; omega)

lemma pfRunStartAt_add_pfRunLenAt {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunStartAt f n + pfRunLenAt f n = pfRunEndAt f n + 1 := by
  have h1 := pfRunStartAt_le_pfRunEndAt hn1 hn2
  have h2 := pfRunEndAt_sub_pfRunStartAt hn1 hn2
  omega

lemma pfRunStartAt_succ {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < (pfRuns f).length) :
    pfRunStartAt f (n + 1) = pfRunEndAt f n + 1 := by
  rw [pfRunStartAt_eq_getElem (by omega) (by omega), pfRunEndAt_eq_getElem hn1 (by omega),
    getElem_pfRunStarts, getElem_pfRunEnds]
  simp [show n + 1 - 1 = n - 1 + 1 by omega]

lemma pfRunStartAt_lt_pfRunStartAt_succ {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n < (pfRuns f).length) :
    pfRunStartAt f n < pfRunStartAt f (n + 1) := by
  rw [pfRunStartAt_succ hn1 hn2]
  have hle : pfRunStartAt f n ≤ pfRunEndAt f n := pfRunStartAt_le_pfRunEndAt hn1 (by omega)
  omega

lemma pfRunStartAt_lt_of_lt {f : List ℤ} {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunStartAt f m < pfRunStartAt f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hmn) with rfl | hlt
    · exact pfRunStartAt_lt_pfRunStartAt_succ hm1 (by omega)
    · exact lt_trans (ih hlt (by omega)) (pfRunStartAt_lt_pfRunStartAt_succ (by omega) (by omega))

lemma pfRunEndAt_lt_pfRunEndAt_succ {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n < (pfRuns f).length) :
    pfRunEndAt f n < pfRunEndAt f (n + 1) := by
  have h1 := pfRunStartAt_succ hn1 hn2
  have h2 := pfRunStartAt_le_pfRunEndAt (f := f) (n := n + 1) (by omega) (by omega)
  omega

lemma pfRunEndAt_lt_of_lt {f : List ℤ} {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (hn2 : n ≤ (pfRuns f).length) :
    pfRunEndAt f m < pfRunEndAt f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hmn) with rfl | hlt
    · exact pfRunEndAt_lt_pfRunEndAt_succ hm1 (by omega)
    · exact lt_trans (ih hlt (by omega)) (pfRunEndAt_lt_pfRunEndAt_succ (by omega) (by omega))

lemma pfAt_eq_pfAt_pfRunStartAt {f : List ℤ} {n t : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (pfRuns f).length) (ht1 : pfRunStartAt f n ≤ t)
    (ht2 : t ≤ pfRunEndAt f n) :
    pfAt f t = pfAt f (pfRunStartAt f n) := by
  have hS1 : 1 ≤ pfRunStartAt f n := one_le_pfRunStartAt hn1 hn2
  have hE_le : pfRunEndAt f n ≤ 2 ^ f.length - 1 := pfRunEndAt_le_two_pow_sub_one hn1 hn2
  have h1pow : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
  rw [pfAt_eq_getElem (le_trans hS1 ht1) (by omega), pfAt_eq_getElem hS1 (by omega)]
  have hS_eq := pfRunStartAt_eq_getElem hn1 hn2
  have hE_eq := pfRunEndAt_eq_getElem hn1 hn2
  have hget := getElem_eq_getElem_runStart (pfWord f) (i := n - 1)
    (by rw [length_runStarts, ← pfRuns_def]; omega) (hS_eq ▸ ht1) (hE_eq ▸ ht2)
  exact hget.trans (list_getElem_congr _ _ rfl (by rw [hS_eq]; rfl) _ _)

lemma pfAt_pfRunEndAt_add_one_ne {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n < (pfRuns f).length) :
    pfAt f (pfRunEndAt f n + 1) ≠ pfAt f (pfRunEndAt f n) := by
  have h1pow : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
  have hE1 : 1 ≤ pfRunEndAt f n := one_le_pfRunEndAt hn1 (by omega)
  have hsucc : pfRunEndAt f n + 1 = pfRunStartAt f (n + 1) := (pfRunStartAt_succ hn1 hn2).symm
  have hE_succ_le : pfRunEndAt f (n + 1) ≤ 2 ^ f.length - 1 :=
    pfRunEndAt_le_two_pow_sub_one (f := f) (n := n + 1) (by omega) (by omega)
  have hS_le_E : pfRunStartAt f (n + 1) ≤ pfRunEndAt f (n + 1) :=
    pfRunStartAt_le_pfRunEndAt (f := f) (n := n + 1) (by omega) (by omega)
  rw [pfAt_eq_getElem (by omega) (by omega : pfRunEndAt f n + 1 < 2 ^ f.length),
    pfAt_eq_getElem hE1 (by omega : pfRunEndAt f n < 2 ^ f.length)]
  have hE_eq := pfRunEndAt_eq_getElem (f := f) hn1 (by omega)
  have hne := getElem_runEnd_ne_getElem_runEnd_sub_one (pfWord f) (i := n - 1)
    (by rw [length_runEnds, ← pfRuns_def]; omega)
  have hE_lt_len : (pfRunEnds f)[n - 1]'(by rw [length_pfRunEnds]; omega) < (pfWord f).length := by
    have h1 := getElem_runStarts_succ (pfWord f) (i := n - 1) (by rw [← pfRuns_def]; omega)
    have h2 := getElem_runStarts_le_getElem_runEnds (pfWord f) (i := n - 1 + 1)
      (by rw [← pfRuns_def]; omega)
    have h3 := getElem_runEnds_le_length (pfWord f) (i := n - 1 + 1)
      (by rw [length_runEnds, ← pfRuns_def]; omega)
    have h4 : n - 1 < (runEnds (pfWord f)).length := by
      rw [length_runEnds, ← pfRuns_def]; omega
    change (runEnds (pfWord f))[n - 1]'h4 < (pfWord f).length
    omega
  have hl : (pfWord f)[pfRunEndAt f n + 1 - 1]'(by rw [length_pfWord]; omega) =
      (pfWord f)[(pfRunEnds f)[n - 1]'(by rw [length_pfRunEnds]; omega)]'hE_lt_len :=
    list_getElem_congr _ _ rfl (by rw [hE_eq]; omega) _ _
  have hr : (pfWord f)[pfRunEndAt f n - 1]'(by rw [length_pfWord]; omega) =
      (pfWord f)[(pfRunEnds f)[n - 1]'(by rw [length_pfRunEnds]; omega) - 1]'(by omega) :=
    list_getElem_congr _ _ rfl (by rw [hE_eq]) _ _
  rw [hl, hr]
  exact hne

lemma IsUnfoldingList.pfAt_pfRunEndAt_add_one_eq_neg {f : List ℤ} (hf : IsUnfoldingList f)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < (pfRuns f).length) :
    pfAt f (pfRunEndAt f n + 1) = -pfAt f (pfRunEndAt f n) := by
  have h1pow : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
  have hE1 : 1 ≤ pfRunEndAt f n := one_le_pfRunEndAt hn1 (by omega)
  have hsucc : pfRunEndAt f n + 1 = pfRunStartAt f (n + 1) := (pfRunStartAt_succ hn1 hn2).symm
  have hE_succ_le : pfRunEndAt f (n + 1) ≤ 2 ^ f.length - 1 :=
    pfRunEndAt_le_two_pow_sub_one (by omega) (by omega)
  have hS_le_E : pfRunStartAt f (n + 1) ≤ pfRunEndAt f (n + 1) :=
    pfRunStartAt_le_pfRunEndAt (by omega) (by omega)
  have hm1 := hf.pfAt_mem (by omega) (by omega : pfRunEndAt f n + 1 < 2 ^ f.length)
  have hm0 := hf.pfAt_mem hE1 (by omega : pfRunEndAt f n < 2 ^ f.length)
  have hne := pfAt_pfRunEndAt_add_one_ne hn1 hn2
  omega

/-- Ending position of the last run of `pfWord f` equals `2 ^ |f| - 1` for `f ≠ []`. -/
lemma pfRunEndAt_last {f : List ℤ} (hf : f ≠ []) :
    pfRunEndAt f (pfRuns f).length = 2 ^ f.length - 1 := by
  have hlen : 1 ≤ (pfRuns f).length := List.length_pos_of_ne_nil (pfRuns_ne_nil hf)
  rw [pfRunEndAt_eq_getElem hlen le_rfl]
  have hne : runEnds (pfWord f) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, length_runEnds, ← pfRuns_def]; exact hlen
  have hcongr : (pfRunEnds f)[(pfRuns f).length - 1]'(by rw [length_pfRunEnds]; omega) =
      (runEnds (pfWord f)).getLast hne := by
    rw [List.getLast_eq_getElem hne]
    exact list_getElem_congr ((pfRuns f).length - 1) ((runEnds (pfWord f)).length - 1)
      (pfRunEnds_def f) (by rw [length_runEnds, ← pfRuns_def]) _ _
  rw [hcongr, getLast_runEnds (pfWord_ne_nil hf), length_pfWord]

private lemma head_map_neg_reverse {w : List ℤ} (hw : w ≠ []) :
    (w.reverse.map (-·)).head (by simp [hw]) = -(w.getLast hw) := by
  rw [List.head_map (by simp [hw]), List.head_reverse]

private lemma runLengths_map_neg_reverse (w : List ℤ) :
    runLengths (w.reverse.map (-·)) = (runLengths w).reverse := by
  rw [runLengths_map_of_injective (fun _ _ h ↦ Int.neg_inj.1 h), runLengths_reverse]

private lemma runLengths_map_neg_reverse_decomp {f : List ℤ} (hf_ne : f ≠ []) :
    runLengths ((pfWord f).reverse.map (-·)) =
      (pfRuns f).getLast (pfRuns_ne_nil hf_ne) :: (pfRuns f).dropLast.reverse := by
  have hrev : runLengths ((pfWord f).reverse.map (-·)) = (pfRuns f).reverse := by
    simpa [pfRuns_def] using runLengths_map_neg_reverse (pfWord f)
  rw [hrev]
  conv_lhs => rw [← List.dropLast_append_getLast (pfRuns_ne_nil hf_ne), List.reverse_append]
  simp

lemma pfRuns_append_singleton_of_eq {f : List ℤ} (hf : IsUnfoldingList f) (hf_ne : f ≠ [])
    {a : ℤ} (ha : a = (pfWord f).getLast (pfWord_ne_nil hf_ne)) :
    pfRuns (f ++ [a]) =
      (pfRuns f).dropLast ++
        [(pfRuns f).getLast (pfRuns_ne_nil hf_ne) + 1,
          (pfRuns f).getLast (pfRuns_ne_nil hf_ne)] ++
        (pfRuns f).dropLast.reverse := by
  set w := pfWord f
  have hw : w ≠ [] := pfWord_ne_nil hf_ne
  set v := w.reverse.map (-·)
  have hv : v ≠ [] := by simp [v, hw]
  have hlast_ne : w.getLast hw ≠ 0 := hf.pfWord_ne_zero (List.getLast_mem hw)
  have hwa : w.getLast hw = ([a] : List ℤ).head (List.cons_ne_nil _ _) := by
    simp only [List.head_cons]; exact ha.symm
  have hwa_v : (w ++ [a]).getLast (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _)) ≠
      v.head hv := by
    rw [List.getLast_append_singleton, head_map_neg_reverse hw, ha]
    change w.getLast hw ≠ -(w.getLast hw); omega
  have hstep1 : runLengths (w ++ [a] ++ v) = runLengths (w ++ [a]) ++ runLengths v :=
    runLengths_append_of_ne (by simp [hw]) hv hwa_v
  have hstep2 : runLengths (w ++ [a]) = (pfRuns f).dropLast ++
      [(pfRuns f).getLast (pfRuns_ne_nil hf_ne) + 1] := by
    simpa [pfRuns_def, w] using runLengths_append_of_eq hw (List.cons_ne_nil _ _) hwa
  rw [pfRuns_def, pfWord_append_singleton, ← List.singleton_append, ← List.append_assoc]
  change runLengths (w ++ [a] ++ v) = _
  rw [hstep1, hstep2, runLengths_map_neg_reverse_decomp hf_ne]
  simp [List.append_assoc]

lemma pfRuns_append_singleton_of_eq_neg {f : List ℤ} (hf : IsUnfoldingList f) (hf_ne : f ≠ [])
    {a : ℤ} (ha : a = -((pfWord f).getLast (pfWord_ne_nil hf_ne))) :
    pfRuns (f ++ [a]) =
      (pfRuns f).dropLast ++
        [(pfRuns f).getLast (pfRuns_ne_nil hf_ne),
          (pfRuns f).getLast (pfRuns_ne_nil hf_ne) + 1] ++
        (pfRuns f).dropLast.reverse := by
  set w := pfWord f
  have hw : w ≠ [] := pfWord_ne_nil hf_ne
  set v := w.reverse.map (-·)
  have hv : v ≠ [] := by simp [v, hw]
  have hlast_ne : w.getLast hw ≠ 0 := hf.pfWord_ne_zero (List.getLast_mem hw)
  have hwa : w.getLast hw ≠ ([a] : List ℤ).head (List.cons_ne_nil _ _) := by
    simp only [List.head_cons, ha]; change w.getLast hw ≠ -(w.getLast hw); omega
  have hav : ([a] : List ℤ).getLast (List.cons_ne_nil _ _) = v.head hv := by
    dsimp only [v]; rw [List.getLast_singleton, head_map_neg_reverse hw, ha]
  have hstep1 : runLengths (w ++ ([a] ++ v)) = runLengths w ++ runLengths ([a] ++ v) :=
    runLengths_append_of_ne hw (by simp) hwa
  have hstep2 : runLengths ([a] ++ v) =
      (1 + (pfRuns f).getLast (pfRuns_ne_nil hf_ne)) :: (pfRuns f).dropLast.reverse := by
    have happ := runLengths_append_of_eq (List.cons_ne_nil _ _) hv hav
    have hrv := runLengths_map_neg_reverse_decomp hf_ne
    have hvhd : (runLengths v).head (runLengths_ne_nil hv) =
        (pfRuns f).getLast (pfRuns_ne_nil hf_ne) := by
      rw [List.head_eq_getElem_zero]
      exact (list_getElem_congr 0 0 hrv rfl _ (by simp)).trans rfl
    have hvtl : (runLengths v).tail = (pfRuns f).dropLast.reverse := by
      dsimp only [v]; rw [hrv]; rfl
    simpa [hvhd, hvtl] using happ
  have hw_eq : runLengths w =
      (pfRuns f).dropLast ++ [(pfRuns f).getLast (pfRuns_ne_nil hf_ne)] := by
    simpa [pfRuns_def, w] using (List.dropLast_append_getLast (pfRuns_ne_nil hf_ne)).symm
  rw [pfRuns_def, pfWord_append_singleton, ← List.singleton_append]
  change runLengths (w ++ ([a] ++ v)) = _
  rw [hstep1, hstep2, hw_eq]
  simp [List.append_assoc, Nat.add_comm]

/-- One-step extension formula for `pfRuns (f ++ [a])` from `pfRuns f = u ++ [k]` when `f ≠ []`
is an unfolding list and `a ∈ {-1, 1}`. -/
theorem pfRuns_append_singleton {f : List ℤ} (hf : IsUnfoldingList f) (hf_ne : f ≠ [])
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    let u := (pfRuns f).dropLast
    let k := (pfRuns f).getLast (pfRuns_ne_nil hf_ne)
    pfRuns (f ++ [a]) =
      if a = (pfWord f).getLast (pfWord_ne_nil hf_ne) then u ++ [k + 1, k] ++ u.reverse
      else u ++ [k, k + 1] ++ u.reverse := by
  dsimp only
  split_ifs with h
  · exact pfRuns_append_singleton_of_eq hf hf_ne h
  · have hmem := hf.pfWord_mem (List.getLast_mem (pfWord_ne_nil hf_ne))
    have hneg : a = -((pfWord f).getLast (pfWord_ne_nil hf_ne)) := by
      rcases ha with rfl | rfl <;> rcases hmem with h1 | h1 <;> simp_all
    exact pfRuns_append_singleton_of_eq_neg hf hf_ne hneg

/-- Specialization of `pfRuns_append_singleton` for `2 ≤ f.length` using
`(pfWord f).getLast = -(f[0])`. -/
theorem pfRuns_append_singleton_of_ge_two {f : List ℤ} (hf : IsUnfoldingList f)
    (hf2 : 2 ≤ f.length) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    let u := (pfRuns f).dropLast
    let k := (pfRuns f).getLast (pfRuns_ne_nil (List.ne_nil_of_length_pos (by omega)))
    pfRuns (f ++ [a]) =
      if a = f[0]'(by omega) then u ++ [k, k + 1] ++ u.reverse
      else u ++ [k + 1, k] ++ u.reverse := by
  have hf_ne : f ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast := pfWord_getLast_eq_neg_head hf2
  have hf0 : f[0]'(by omega) = 1 ∨ f[0]'(by omega) = -1 := hf.getElem (by omega)
  have hstep := pfRuns_append_singleton hf hf_ne ha
  dsimp only at hstep ⊢
  rw [hstep, hlast]
  split_ifs with h1 h2 h2
  · exfalso; rcases hf0 with h0 | h0 <;> simp_all
  · rfl
  · rfl
  · exfalso; rcases ha with rfl | rfl <;> rcases hf0 with h0 | h0 <;> simp_all

private lemma pf_list_reverse_induction {P : List ℤ → Prop} (h0 : P [])
    (hsnoc : ∀ g a, P g → P (g ++ [a])) (f : List ℤ) : P f := by
  have hrev : ∀ r : List ℤ, P r.reverse := fun r ↦ by
    induction r with
    | nil => simpa using h0
    | cons a g ih => rw [List.reverse_cons]; exact hsnoc g.reverse a ih
  simpa using hrev f.reverse

/-- For every nonempty finite unfolding list `f`, `pfRuns f` has length `2 ^ (|f| - 1)`. -/
theorem length_pfRuns {f : List ℤ} (hf : IsUnfoldingList f) (hf_ne : f ≠ []) :
    (pfRuns f).length = 2 ^ (f.length - 1) := by
  refine pf_list_reverse_induction
    (P := fun l ↦ IsUnfoldingList l → l ≠ [] → (pfRuns l).length = 2 ^ (l.length - 1))
    ?_ ?_ f hf hf_ne
  · intro _ hne; exact (hne rfl).elim
  · intro g a ih hga _
    rw [isUnfoldingList_append, isUnfoldingList_cons] at hga
    rcases hga with ⟨hg, ha, _⟩
    by_cases hg_ne : g = []
    · subst hg_ne; simp
    · have ihg := ih hg hg_ne
      have hstep := pfRuns_append_singleton hg hg_ne ha
      dsimp only at hstep
      have hlen_u : (pfRuns g).dropLast.length + 1 = (pfRuns g).length := by
        rw [List.length_dropLast]
        have hpos : 1 ≤ (pfRuns g).length := List.length_pos_of_ne_nil (pfRuns_ne_nil hg_ne)
        omega
      have hlen_step : (pfRuns (g ++ [a])).length = 2 * (pfRuns g).length := by
        rw [hstep]
        split_ifs <;> simp [List.length_append, List.length_reverse] <;> omega
      rw [hlen_step, ihg, List.length_append, List.length_singleton]
      have h1 : 1 ≤ g.length := List.length_pos_of_ne_nil hg_ne
      rw [show g.length + 1 - 1 = (g.length - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- For every nonempty finite unfolding list `f`, `pfRunStarts f` has length `2 ^ (|f| - 1)`. -/
theorem length_pfRunStarts_of_isUnfoldingList {f : List ℤ} (hf : IsUnfoldingList f)
    (hf_ne : f ≠ []) : (pfRunStarts f).length = 2 ^ (f.length - 1) := by
  rw [length_pfRunStarts, length_pfRuns hf hf_ne]

/-- For every nonempty finite unfolding list `f`, `pfRunEnds f` has length `2 ^ (|f| - 1)`. -/
theorem length_pfRunEnds_of_isUnfoldingList {f : List ℤ} (hf : IsUnfoldingList f)
    (hf_ne : f ≠ []) : (pfRunEnds f).length = 2 ^ (f.length - 1) := by
  rw [length_pfRunEnds, length_pfRuns hf hf_ne]

/-- Sharpness of `f ≠ []` in `length_pfRuns`: `(pfRuns []).length = 0 ≠ 1`. -/
lemma length_pfRuns_nil_ne : (pfRuns []).length ≠ 2 ^ (([] : List ℤ).length - 1) := by simp

lemma IsUnfoldingList.pfRunEndAt_two_pow_sub_one {f : List ℤ} (hf : IsUnfoldingList f)
    (hf_ne : f ≠ []) :
    pfRunEndAt f (2 ^ (f.length - 1)) = 2 ^ f.length - 1 := by
  rw [← length_pfRuns hf hf_ne]
  exact pfRunEndAt_last hf_ne

private lemma pfRuns_take_append_singleton {f : List ℤ} (hf : IsUnfoldingList f)
    (hf_ne : f ≠ []) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    (pfRuns (f ++ [a])).take (2 ^ (f.length - 1) - 1) =
      (pfRuns f).take (2 ^ (f.length - 1) - 1) := by
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) := length_pfRuns hf hf_ne
  have hlen_u : (pfRuns f).dropLast.length = 2 ^ (f.length - 1) - 1 := by
    rw [List.length_dropLast, hlen]
  have hstep := pfRuns_append_singleton hf hf_ne ha
  dsimp only at hstep
  have hrhs : (pfRuns f).take (2 ^ (f.length - 1) - 1) = (pfRuns f).dropLast := by
    conv_lhs => rw [← List.dropLast_append_getLast (pfRuns_ne_nil hf_ne)]
    rw [← hlen_u, List.take_left]
  rw [hrhs, hstep]
  split_ifs <;> rw [List.append_assoc, ← hlen_u, List.take_left]

lemma pfRuns_take_eq_of_le {f : List ℤ} (hf : IsUnfoldingList f) {k : ℕ}
    (hk : 1 ≤ k) (hkf : k ≤ f.length) :
    (pfRuns f).take (2 ^ (k - 1) - 1) = (pfRuns (f.take k)).take (2 ^ (k - 1) - 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkf
  suffices h : ∀ d (g : List ℤ), IsUnfoldingList g → k ≤ g.length → g.length = k + d →
      (pfRuns g).take (2 ^ (k - 1) - 1) = (pfRuns (g.take k)).take (2 ^ (k - 1) - 1) from
    h d f hf hkf hd
  intro d
  induction d with
  | zero =>
    intro g _ _ hlen
    have htk : g.take k = g := List.take_of_length_le (by omega)
    rw [htk]
  | succ d ih =>
    intro g hg hkg hlen
    have hg_ne : g ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hg_split : g = g.dropLast ++ [g.getLast hg_ne] :=
      (List.dropLast_append_getLast hg_ne).symm
    have hdl_len : g.dropLast.length = k + d := by rw [List.length_dropLast]; omega
    have hdl_uf : IsUnfoldingList g.dropLast := fun x hx ↦ hg x (List.dropLast_subset _ hx)
    have hlast_uf : g.getLast hg_ne = 1 ∨ g.getLast hg_ne = -1 := hg _ (List.getLast_mem hg_ne)
    have hdl_ne : g.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpow_le : 2 ^ (k - 1) - 1 ≤ 2 ^ (g.dropLast.length - 1) - 1 := by
      have hle : 2 ^ (k - 1) ≤ 2 ^ (g.dropLast.length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hstep := pfRuns_take_append_singleton hdl_uf hdl_ne hlast_uf
    have htake_eq : (pfRuns g).take (2 ^ (k - 1) - 1) =
        (pfRuns g.dropLast).take (2 ^ (k - 1) - 1) := by
      calc
        (pfRuns g).take (2 ^ (k - 1) - 1) =
            ((pfRuns (g.dropLast ++ [g.getLast hg_ne])).take
              (2 ^ (g.dropLast.length - 1) - 1)).take (2 ^ (k - 1) - 1) := by
          rw [← hg_split, List.take_take, Nat.min_eq_left hpow_le]
        _ = ((pfRuns g.dropLast).take (2 ^ (g.dropLast.length - 1) - 1)).take
              (2 ^ (k - 1) - 1) := by rw [hstep]
        _ = (pfRuns g.dropLast).take (2 ^ (k - 1) - 1) := by
          rw [List.take_take, Nat.min_eq_left hpow_le]
    have htake_dl : g.dropLast.take k = g.take k := by
      conv_rhs => rw [hg_split, List.take_append_of_le_length (by omega)]
    rw [htake_eq, ih g.dropLast hdl_uf (by omega) hdl_len, htake_dl]

/-- Exact run lengths, starting positions, and ending positions for the length-`15` regular
paperfolding word `P_{1111}`. -/
theorem regularPf_runs_tab2 :
    pfRuns [1, 1, 1, 1] = [2, 1, 2, 2, 3, 2, 1, 2] ∧
    pfRunStarts [1, 1, 1, 1] = [1, 3, 4, 6, 8, 11, 13, 14] ∧
    pfRunEnds [1, 1, 1, 1] = [2, 3, 5, 7, 10, 12, 13, 15] := by
  decide

end FinitePaperfoldingRuns

section InfinitePaperfoldingRuns

/-- Length of the `n`-th maximal contiguous run of `infPfWord f` (`1`-indexed, `0` at `n = 0`). -/
def infPfRunLen (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else pfRunLenAt (seqPrefix f (Nat.log 2 n + 2)) n

/-- `1`-indexed starting position of the `n`-th run of `infPfWord f` (`0` at `n = 0`). -/
def infPfRunStart (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else pfRunStartAt (seqPrefix f (Nat.log 2 n + 2)) n

/-- `1`-indexed ending position of the `n`-th run of `infPfWord f` (`0` at `n = 0`). -/
def infPfRunEnd (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else pfRunEndAt (seqPrefix f (Nat.log 2 n + 2)) n

lemma infPfRunLen_def (f : ℕ → ℤ) (n : ℕ) :
    infPfRunLen f n =
      if n = 0 then 0 else pfRunLenAt (seqPrefix f (Nat.log 2 n + 2)) n := rfl

lemma infPfRunStart_def (f : ℕ → ℤ) (n : ℕ) :
    infPfRunStart f n =
      if n = 0 then 0 else pfRunStartAt (seqPrefix f (Nat.log 2 n + 2)) n := rfl

lemma infPfRunEnd_def (f : ℕ → ℤ) (n : ℕ) :
    infPfRunEnd f n =
      if n = 0 then 0 else pfRunEndAt (seqPrefix f (Nat.log 2 n + 2)) n := rfl

@[simp, grind =] lemma infPfRunLen_zero (f : ℕ → ℤ) : infPfRunLen f 0 = 0 := rfl
@[simp, grind =] lemma infPfRunStart_zero (f : ℕ → ℤ) : infPfRunStart f 0 = 0 := rfl
@[simp, grind =] lemma infPfRunEnd_zero (f : ℕ → ℤ) : infPfRunEnd f 0 = 0 := rfl

private lemma IsUnfoldingSeq.length_pfRuns_seqPrefix {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {m : ℕ} (hm : 1 ≤ m) :
    (pfRuns (seqPrefix f m)).length = 2 ^ (m - 1) := by
  have h := length_pfRuns (hf.isUnfoldingList_seqPrefix m)
    (List.ne_nil_of_length_pos (by rw [length_seqPrefix]; omega))
  simpa using h

lemma IsUnfoldingSeq.pfRuns_take_seqPrefix {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    (pfRuns (seqPrefix f m)).take (2 ^ (k - 1) - 1) =
      (pfRuns (seqPrefix f k)).take (2 ^ (k - 1) - 1) := by
  have hm_uf : IsUnfoldingList (seqPrefix f m) := hf.isUnfoldingList_seqPrefix m
  have hk_le : k ≤ (seqPrefix f m).length := by simpa using hkm
  simpa [seqPrefix_take hkm] using pfRuns_take_eq_of_le hm_uf hk hk_le

private lemma log_add_two_le_of_lt_pow_sub_one {n m : ℕ} (hn1 : 1 ≤ n)
    (hnm : n < 2 ^ (m - 1)) : Nat.log 2 n + 2 ≤ m := by
  have hm2 : 2 ≤ m := by
    by_contra hm
    have hm1 : m - 1 = 0 := by omega
    rw [hm1, Nat.pow_zero] at hnm
    omega
  have hlog : Nat.log 2 n < m - 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hnm
  omega

private lemma lt_two_pow_log_add_one {n : ℕ} : n < 2 ^ (Nat.log 2 n + 2 - 1) := by
  simpa using Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

private lemma IsUnfoldingSeq.pfRuns_take_log_eq {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {k m n : ℕ} (hk : k = Nat.log 2 n + 2) (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m - 1)) :
    n < 2 ^ (k - 1) ∧ (pfRuns (seqPrefix f k)).length = 2 ^ (k - 1) ∧
      (pfRuns (seqPrefix f m)).length = 2 ^ (m - 1) ∧
      (pfRuns (seqPrefix f m)).take (2 ^ (k - 1) - 1) =
        (pfRuns (seqPrefix f k)).take (2 ^ (k - 1) - 1) := by
  subst hk
  have hkm : Nat.log 2 n + 2 ≤ m := log_add_two_le_of_lt_pow_sub_one hn1 hnm
  exact ⟨lt_two_pow_log_add_one, hf.length_pfRuns_seqPrefix (by omega),
    hf.length_pfRuns_seqPrefix (by omega), hf.pfRuns_take_seqPrefix (by omega) hkm⟩

/-- Stabilization of `infPfRunLen`: for `1 ≤ n < 2 ^ (m - 1)`, `infPfRunLen f n` agrees with
the finite prefix `pfRunLenAt (seqPrefix f m) n`. -/
theorem IsUnfoldingSeq.infPfRunLen_eq_pfRunLenAt {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m - 1)) :
    infPfRunLen f n = pfRunLenAt (seqPrefix f m) n := by
  set k := Nat.log 2 n + 2
  obtain ⟨hlt_k, hlen_k, hlen_m, htake⟩ := hf.pfRuns_take_log_eq (k := k) rfl hn1 hnm
  have hkm : k ≤ m := log_add_two_le_of_lt_pow_sub_one hn1 hnm
  have hpow : 2 ^ (k - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hget : (pfRuns (seqPrefix f m))[n - 1]'(by rw [hlen_m]; omega) =
      (pfRuns (seqPrefix f k))[n - 1]'(by rw [hlen_k]; omega) := by
    have h1 : (pfRuns (seqPrefix f m))[n - 1]'(by rw [hlen_m]; omega) =
        ((pfRuns (seqPrefix f m)).take (2 ^ (k - 1) - 1))[n - 1]'(by
          rw [List.length_take, hlen_m]; omega) := by rw [List.getElem_take]
    have h2 : (pfRuns (seqPrefix f k))[n - 1]'(by rw [hlen_k]; omega) =
        ((pfRuns (seqPrefix f k)).take (2 ^ (k - 1) - 1))[n - 1]'(by
          rw [List.length_take, hlen_k]; omega) := by rw [List.getElem_take]
    rw [h1, h2]
    exact list_getElem_congr (n - 1) (n - 1) htake rfl _ _
  simp only [infPfRunLen_def, show n ≠ 0 by omega, ↓reduceIte]
  rw [pfRunLenAt_eq_getElem hn1 (by rw [hlen_k]; omega),
    pfRunLenAt_eq_getElem hn1 (by rw [hlen_m]; omega), hget]

/-- Stabilization of `infPfRunStart`: for `1 ≤ n < 2 ^ (m - 1)`, `infPfRunStart f n` agrees with
the finite prefix `pfRunStartAt (seqPrefix f m) n`. -/
theorem IsUnfoldingSeq.infPfRunStart_eq_pfRunStartAt {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m - 1)) :
    infPfRunStart f n = pfRunStartAt (seqPrefix f m) n := by
  set k := Nat.log 2 n + 2
  obtain ⟨hlt_k, hlen_k, hlen_m, htake⟩ := hf.pfRuns_take_log_eq (k := k) rfl hn1 hnm
  have hle : n - 1 ≤ 2 ^ (k - 1) - 1 := by omega
  have htake_sub : (pfRuns (seqPrefix f m)).take (n - 1) =
      (pfRuns (seqPrefix f k)).take (n - 1) := by
    conv_lhs => rw [← Nat.min_eq_left hle, ← List.take_take, htake, List.take_take,
      Nat.min_eq_left hle]
  simp only [infPfRunStart_def, show n ≠ 0 by omega, ↓reduceIte]
  rw [pfRunStartAt_eq_getElem hn1 (by rw [hlen_k]; omega),
    pfRunStartAt_eq_getElem hn1 (by rw [hlen_m]; omega),
    getElem_pfRunStarts, getElem_pfRunStarts, htake_sub]

/-- Stabilization of `infPfRunEnd`: for `1 ≤ n < 2 ^ (m - 1)`, `infPfRunEnd f n` agrees with the
finite prefix `pfRunEndAt (seqPrefix f m) n`. -/
theorem IsUnfoldingSeq.infPfRunEnd_eq_pfRunEndAt {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m - 1)) :
    infPfRunEnd f n = pfRunEndAt (seqPrefix f m) n := by
  set k := Nat.log 2 n + 2
  obtain ⟨hlt_k, hlen_k, hlen_m, htake⟩ := hf.pfRuns_take_log_eq (k := k) rfl hn1 hnm
  have hle : n ≤ 2 ^ (k - 1) - 1 := by omega
  have htake_sub : (pfRuns (seqPrefix f m)).take (n - 1 + 1) =
      (pfRuns (seqPrefix f k)).take (n - 1 + 1) := by
    rw [show n - 1 + 1 = n by omega]
    conv_lhs => rw [← Nat.min_eq_left hle, ← List.take_take, htake, List.take_take,
      Nat.min_eq_left hle]
  simp only [infPfRunEnd_def, show n ≠ 0 by omega, ↓reduceIte]
  rw [pfRunEndAt_eq_getElem hn1 (by rw [hlen_k]; omega),
    pfRunEndAt_eq_getElem hn1 (by rw [hlen_m]; omega),
    getElem_pfRunEnds, getElem_pfRunEnds, htake_sub]

lemma IsUnfoldingSeq.infPfRunStart_one {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    infPfRunStart f 1 = 1 := by
  rw [hf.infPfRunStart_eq_pfRunStartAt (m := 2) le_rfl (by decide)]
  exact pfRunStartAt_one (List.ne_nil_of_length_pos (by simp))

lemma IsUnfoldingSeq.one_le_infPfRunLen {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ infPfRunLen f n := by
  have hnm : n < 2 ^ (Nat.log 2 n + 2 - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := Nat.log 2 n + 2) (by omega)
  rw [hf.infPfRunLen_eq_pfRunLenAt hn hnm]
  exact one_le_pfRunLenAt hn (by omega)

lemma IsUnfoldingSeq.one_le_infPfRunStart {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ infPfRunStart f n := by
  have hnm : n < 2 ^ (Nat.log 2 n + 2 - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := Nat.log 2 n + 2) (by omega)
  rw [hf.infPfRunStart_eq_pfRunStartAt hn hnm]
  exact one_le_pfRunStartAt hn (by omega)

lemma IsUnfoldingSeq.one_le_infPfRunEnd {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ infPfRunEnd f n := by
  have hnm : n < 2 ^ (Nat.log 2 n + 2 - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := Nat.log 2 n + 2) (by omega)
  rw [hf.infPfRunEnd_eq_pfRunEndAt hn hnm]
  exact one_le_pfRunEndAt hn (by omega)

lemma IsUnfoldingSeq.infPfRunStart_le_infPfRunEnd {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) : infPfRunStart f n ≤ infPfRunEnd f n := by
  have hnm : n < 2 ^ (Nat.log 2 n + 2 - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := Nat.log 2 n + 2) (by omega)
  rw [hf.infPfRunStart_eq_pfRunStartAt hn hnm, hf.infPfRunEnd_eq_pfRunEndAt hn hnm]
  exact pfRunStartAt_le_pfRunEndAt hn (by omega)

lemma IsUnfoldingSeq.infPfRunEnd_sub_infPfRunStart {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) :
    infPfRunEnd f n - infPfRunStart f n + 1 = infPfRunLen f n := by
  have hnm : n < 2 ^ (Nat.log 2 n + 2 - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := Nat.log 2 n + 2) (by omega)
  rw [hf.infPfRunEnd_eq_pfRunEndAt hn hnm, hf.infPfRunStart_eq_pfRunStartAt hn hnm,
    hf.infPfRunLen_eq_pfRunLenAt hn hnm]
  exact pfRunEndAt_sub_pfRunStartAt hn (by omega)

lemma IsUnfoldingSeq.infPfRunStart_add_infPfRunLen {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) :
    infPfRunStart f n + infPfRunLen f n = infPfRunEnd f n + 1 := by
  have h1 := hf.infPfRunStart_le_infPfRunEnd hn
  have h2 := hf.infPfRunEnd_sub_infPfRunStart hn
  omega

lemma IsUnfoldingSeq.infPfRunEnd_add_one {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) :
    infPfRunEnd f n + 1 = infPfRunStart f (n + 1) := by
  set m := Nat.log 2 (n + 1) + 2
  have hn1_m : n + 1 < 2 ^ (m - 1) := lt_two_pow_log_add_one
  have hn_m : n < 2 ^ (m - 1) := lt_trans (Nat.lt_succ_self n) hn1_m
  have hlen := hf.length_pfRuns_seqPrefix (m := m) (by omega)
  rw [hf.infPfRunEnd_eq_pfRunEndAt hn hn_m, hf.infPfRunStart_eq_pfRunStartAt (by omega) hn1_m]
  exact (pfRunStartAt_succ hn (by rw [hlen]; exact hn_m)).symm

lemma IsUnfoldingSeq.infPfRunStart_lt_of_lt {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    infPfRunStart f m < infPfRunStart f n := by
  set k := Nat.log 2 n + 2
  have hnk : n < 2 ^ (k - 1) := lt_two_pow_log_add_one
  have hmk : m < 2 ^ (k - 1) := lt_trans hmn hnk
  have hlen := hf.length_pfRuns_seqPrefix (m := k) (by omega)
  rw [hf.infPfRunStart_eq_pfRunStartAt hm hmk, hf.infPfRunStart_eq_pfRunStartAt (by omega) hnk]
  exact pfRunStartAt_lt_of_lt hm hmn (by omega)

lemma IsUnfoldingSeq.infPfRunEnd_lt_of_lt {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    infPfRunEnd f m < infPfRunEnd f n := by
  set k := Nat.log 2 n + 2
  have hnk : n < 2 ^ (k - 1) := lt_two_pow_log_add_one
  have hmk : m < 2 ^ (k - 1) := lt_trans hmn hnk
  have hlen := hf.length_pfRuns_seqPrefix (m := k) (by omega)
  rw [hf.infPfRunEnd_eq_pfRunEndAt hm hmk, hf.infPfRunEnd_eq_pfRunEndAt (by omega) hnk]
  exact pfRunEndAt_lt_of_lt hm hmn (by omega)

/-- Every index `t` in the `n`-th run `[infPfRunStart f n, infPfRunEnd f n]` has the same symbol
in `infPfWord f` as `infPfRunStart f n`. -/
theorem IsUnfoldingSeq.infPfWord_eq_of_mem_run {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n t : ℕ} (hn : 1 ≤ n) (ht1 : infPfRunStart f n ≤ t) (ht2 : t ≤ infPfRunEnd f n) :
    infPfWord f t = infPfWord f (infPfRunStart f n) := by
  set m := Nat.log 2 n + 2
  have hnm : n < 2 ^ (m - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := m) (by omega)
  have hS := hf.infPfRunStart_eq_pfRunStartAt hn hnm
  have hE := hf.infPfRunEnd_eq_pfRunEndAt hn hnm
  have hS1 : 1 ≤ pfRunStartAt (seqPrefix f m) n := one_le_pfRunStartAt hn (by omega)
  have hE_le : pfRunEndAt (seqPrefix f m) n ≤ 2 ^ (seqPrefix f m).length - 1 :=
    pfRunEndAt_le_two_pow_sub_one hn (by omega)
  have h1pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [length_seqPrefix] at hE_le
  rw [infPfWord_eq_pfAt f (by omega) (by omega : t < 2 ^ m),
    infPfWord_eq_pfAt f (by omega) (by omega : infPfRunStart f n < 2 ^ m), hS]
  exact pfAt_eq_pfAt_pfRunStartAt hn (by omega) (by omega) (by omega)

/-- Adjacent runs in `infPfWord f` have opposite signs at the boundary `infPfRunEnd f n` and
`infPfRunEnd f n + 1`. -/
theorem IsUnfoldingSeq.infPfWord_infPfRunEnd_add_one {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) :
    infPfWord f (infPfRunEnd f n + 1) = -infPfWord f (infPfRunEnd f n) := by
  set m := Nat.log 2 n + 2
  have hnm : n < 2 ^ (m - 1) := lt_two_pow_log_add_one
  have hlen := hf.length_pfRuns_seqPrefix (m := m) (by omega)
  have hE := hf.infPfRunEnd_eq_pfRunEndAt hn hnm
  have hE1 : 1 ≤ pfRunEndAt (seqPrefix f m) n := one_le_pfRunEndAt hn (by omega)
  have hsucc : pfRunEndAt (seqPrefix f m) n + 1 = pfRunStartAt (seqPrefix f m) (n + 1) :=
    (pfRunStartAt_succ hn (by rw [hlen]; exact hnm)).symm
  have hS_le_E : pfRunStartAt (seqPrefix f m) (n + 1) ≤ pfRunEndAt (seqPrefix f m) (n + 1) :=
    pfRunStartAt_le_pfRunEndAt (by omega) (by omega)
  have hE_succ_le : pfRunEndAt (seqPrefix f m) (n + 1) ≤ 2 ^ (seqPrefix f m).length - 1 :=
    pfRunEndAt_le_two_pow_sub_one (by omega) (by omega)
  rw [length_seqPrefix] at hE_succ_le
  have h1pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [infPfWord_eq_pfAt f (by omega) (by omega : infPfRunEnd f n + 1 < 2 ^ m),
    infPfWord_eq_pfAt f (by omega) (by omega : infPfRunEnd f n < 2 ^ m), hE]
  exact (hf.isUnfoldingList_seqPrefix m).pfAt_pfRunEndAt_add_one_eq_neg hn
    (by rw [hlen]; exact hnm)

lemma IsUnfoldingSeq.infPfWord_infPfRunEnd_add_one_ne {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) :
    infPfWord f (infPfRunEnd f n + 1) ≠ infPfWord f (infPfRunEnd f n) := by
  rw [hf.infPfWord_infPfRunEnd_add_one hn]
  have hne := hf.infPfWord_ne_zero (hf.one_le_infPfRunEnd hn)
  omega

end InfinitePaperfoldingRuns

end Papers.arxiv_2412_17930

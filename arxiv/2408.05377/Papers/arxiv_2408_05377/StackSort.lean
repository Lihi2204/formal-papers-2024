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

public import Papers.arxiv_2408_05377.Defs

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Deterministic Stack-Sorting Maps, Preimages, Fertility Numbers, and Sandwich Decomposition

This module defines and studies, under standard Lean axioms, the deterministic pattern-avoiding
stack-sorting maps (`phiPattern`, `phiConsPattern`, `phiMultiPattern`, `phiAba`, `phiConsAba`,
`phiAbaAab`, `phiAbaBaa`), $k$-stack-sortability, preimages and fertility numbers, and proves the
structural decomposition lemmas for $\phi_{aba}$ and $\phi_{\overline{aba}}$ in Ganesh, Xia, and
Ying (`arXiv:2408.05377v1`).

## Main declarations

- `Papers.arxiv_2408_05377.phiPattern`, `Papers.arxiv_2408_05377.phiConsPattern`,
  `Papers.arxiv_2408_05377.phiMultiPattern`, `Papers.arxiv_2408_05377.phiAba`,
  `Papers.arxiv_2408_05377.phiConsAba`, `Papers.arxiv_2408_05377.phiAbaAab`,
  `Papers.arxiv_2408_05377.phiAbaBaa`, `Papers.arxiv_2408_05377.stdMap`.
- `Papers.arxiv_2408_05377.IsKStackSortable`, `Papers.arxiv_2408_05377.IsEventuallySortable`,
  `Papers.arxiv_2408_05377.preimageFinset`, `Papers.arxiv_2408_05377.imageFinset`,
  `Papers.arxiv_2408_05377.maxPreimages`, `Papers.arxiv_2408_05377.IsFertilityNumber`.
- `Papers.arxiv_2408_05377.phiAba_blocks`, `Papers.arxiv_2408_05377.phiAba_block_split`,
  `Papers.arxiv_2408_05377.phiAba_block_split_tail`,
  `Papers.arxiv_2408_05377.phiAba_single_block`, `Papers.arxiv_2408_05377.phiAba_replicate`.
- `Papers.arxiv_2408_05377.IsSandwichedPos`, `Papers.arxiv_2408_05377.premierSandwichedIdx?`,
  `Papers.arxiv_2408_05377.sandwichRun`,
  `Papers.arxiv_2408_05377.phiConsAba_eq_sandwich_append_reverse`.

## Source correspondence

Source files: `introduction.tex` and
`nutsandbolts.tex`:

- Section 1 (`introduction.tex:5-19`): deterministic pattern-avoidance stack-sorting maps
  $\phi_\sigma$, $\phi_{\overline{\sigma}}$, $\phi_S$, $k$-stack-sortability, and the Figure 1
  example `phiAba ['c', 'b', 'a', 'c', 'a'] = ['a', 'b', 'a', 'c', 'c']`.
- Section 2 (`nutsandbolts.tex:7-9`): preimages and fertility numbers.
- Lemma 2.1 (`nutsandbolts.tex:14-19`): `phiAba_blocks`, `phiAba_block_split`,
  `phiAba_block_split_tail`, `phiAba_single_block`, and `phiAba_replicate`.
- Lemma 2.3 (`nutsandbolts.tex:27-36`): `phiConsAba_eq_sandwich_append_reverse`.

## Formalization Notes
See `README.md#formalization-notes`: matching Section 5 (`proofs3.tex:20-39`),
`IsKStackSortable φ k p` is defined as `IsSortedSockSeq (φ^[k] p)` rather than the informal prose
"first becomes sorted after $k$ passes" in `introduction.tex:11`.
-/

public section

namespace Papers.arxiv_2408_05377

open scoped List

/-! ### 1. Deterministic Stack-Sorting Machine and Pattern-Avoidance Maps -/

/-- Generic deterministic stack-sorting pass parametrized by a push-forbidden predicate
`forbidden : List α → Bool` evaluated on the stack listed from top to bottom (`x :: stack` when
considering pushing `x` onto `stack`).

At each step, while the input `input` is nonempty (`x :: xs`):
- If `stack` is empty or `forbidden (x :: stack) = false`, push `x` onto `stack` and advance `xs`.
- Otherwise, pop the top of `stack` into `out` while keeping `x :: xs` at the front of the input.
When `input` is empty, pop the remaining elements of `stack` from top to bottom onto `out`. -/
@[expose] def stackSortStep {α : Type*} (forbidden : List α → Bool) :
    List α → List α → List α → List α
  | [], stack, out => out ++ stack
  | x :: xs, [], out => stackSortStep forbidden xs [x] out
  | x :: xs, t :: ts, out =>
    if forbidden (x :: t :: ts) then
      stackSortStep forbidden (x :: xs) ts (out ++ [t])
    else
      stackSortStep forbidden xs (x :: t :: ts) out
termination_by inp stack _ => 2 * inp.length + stack.length

/-- Execute the deterministic stack-sorting machine starting from an empty stack and empty
output. -/
@[expose] def stackSortRun {α : Type*} (forbidden : List α → Bool) (p : List α) : List α :=
  stackSortStep forbidden p [] []

/-- Deterministic subsequence-pattern-avoiding stack-sorting map $\phi_{\sigma}$: pushing `x` onto
`stack` is forbidden whenever `x :: stack` (top-to-bottom) contains a subsequence order-isomorphic
to `σ`. -/
@[expose] def phiPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) : List α :=
  stackSortRun (fun s ↦ containsSockPatternBool s σ) p

/-- Deterministic consecutive-pattern-avoiding stack-sorting map $\phi_{\overline{\sigma}}$: pushing
`x` onto `stack` is forbidden whenever `x :: stack` (top-to-bottom) contains a consecutive factor
order-isomorphic to `σ`. -/
@[expose] def phiConsPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) : List α :=
  stackSortRun (fun s ↦ containsConsSockPatternBool s σ) p

/-- Deterministic multiple-pattern-avoiding stack-sorting map $\phi_S$: pushing `x` onto `stack` is
forbidden whenever `x :: stack` (top-to-bottom) contains a subsequence order-isomorphic to some
pattern `σ ∈ S`. -/
@[expose] def phiMultiPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) : List α :=
  stackSortRun (fun s ↦ S.any fun σ ↦ containsSockPatternBool s σ) p

/-- The primary $\phi_{aba}$ stack-sorting map. -/
@[expose] def phiAba {α : Type*} [DecidableEq α] (p : List α) : List α :=
  phiPattern patAba p

/-- The consecutive $\phi_{\overline{aba}}$ stack-sorting map. -/
@[expose] def phiConsAba {α : Type*} [DecidableEq α] (p : List α) : List α :=
  phiConsPattern patAba p

/-- The $\phi_{\{aba, aab\}}$ multiple-pattern-avoiding stack-sorting map. -/
@[expose] def phiAbaAab {α : Type*} [DecidableEq α] (p : List α) : List α :=
  phiMultiPattern [patAba, patAab] p

theorem phiPattern_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) :
    phiPattern σ p = stackSortRun (fun s ↦ containsSockPatternBool s σ) p := rfl

theorem phiConsPattern_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) :
    phiConsPattern σ p = stackSortRun (fun s ↦ containsConsSockPatternBool s σ) p := rfl

theorem phiMultiPattern_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) :
    phiMultiPattern S p = stackSortRun (fun s ↦ S.any fun σ ↦ containsSockPatternBool s σ) p := rfl

theorem phiAba_def {α : Type*} [DecidableEq α] (p : List α) :
    phiAba p = phiPattern patAba p := rfl

theorem phiConsAba_def {α : Type*} [DecidableEq α] (p : List α) :
    phiConsAba p = phiConsPattern patAba p := rfl

theorem phiAbaAab_def {α : Type*} [DecidableEq α] (p : List α) :
    phiAbaAab p = phiMultiPattern [patAba, patAab] p := rfl

@[simp, grind =]
theorem stackSortRun_nil {α : Type*} (forbidden : List α → Bool) :
    stackSortRun forbidden [] = [] := by
  simp [stackSortRun, stackSortStep]

@[simp, grind =]
theorem phiPattern_nil {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : List β) :
    phiPattern σ ([] : List α) = [] := stackSortRun_nil _

@[simp, grind =]
theorem phiConsPattern_nil {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : List β) :
    phiConsPattern σ ([] : List α) = [] := stackSortRun_nil _

@[simp, grind =]
theorem phiMultiPattern_nil {α β : Type*} [DecidableEq α] [DecidableEq β] (S : List (List β)) :
    phiMultiPattern S ([] : List α) = [] := stackSortRun_nil _

@[simp, grind =]
theorem phiAba_nil {α : Type*} [DecidableEq α] : phiAba ([] : List α) = [] := phiPattern_nil _

@[simp, grind =]
theorem phiConsAba_nil {α : Type*} [DecidableEq α] : phiConsAba ([] : List α) = [] :=
  phiConsPattern_nil _

@[simp, grind =]
theorem phiAbaAab_nil {α : Type*} [DecidableEq α] : phiAbaAab ([] : List α) = [] :=
  phiMultiPattern_nil _

/-- Unfolding equations for `stackSortStep`. -/
private lemma stackSortStep_nil {α : Type*} (forbidden : List α → Bool) (stack out : List α) :
    stackSortStep forbidden [] stack out = out ++ stack := by
  rw [stackSortStep.eq_1]

private lemma stackSortStep_cons_nil {α : Type*} (forbidden : List α → Bool)
    (x : α) (xs out : List α) :
    stackSortStep forbidden (x :: xs) [] out = stackSortStep forbidden xs [x] out := by
  rw [stackSortStep.eq_2]

private lemma stackSortStep_cons_cons {α : Type*} (forbidden : List α → Bool)
    (x : α) (xs : List α) (t : α) (ts out : List α) :
    stackSortStep forbidden (x :: xs) (t :: ts) out =
      if forbidden (x :: t :: ts) then
        stackSortStep forbidden (x :: xs) ts (out ++ [t])
      else
        stackSortStep forbidden xs (x :: t :: ts) out := by
  rw [stackSortStep.eq_3]

/-- Benchmark evaluation of $\phi_{aba}$ on the five-sock sequence `cbaca`, yielding `abacc`
(`['a', 'b', 'a', 'c', 'c']`, or `[0, 1, 0, 2, 2]` standardized). -/
theorem phiAba_figure1_example :
    phiAba ['c', 'b', 'a', 'c', 'a'] = ['a', 'b', 'a', 'c', 'c'] := by
  simp only [phiAba, phiPattern, stackSortRun]
  rw [stackSortStep_cons_nil, stackSortStep_cons_cons,
    show containsSockPatternBool ['b', 'c'] patAba = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [stackSortStep_cons_cons,
    show containsSockPatternBool ['a', 'b', 'c'] patAba = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [stackSortStep_cons_cons,
    show containsSockPatternBool ['c', 'a', 'b', 'c'] patAba = true by decide]
  simp only [↓reduceIte, List.nil_append]
  rw [stackSortStep_cons_cons,
    show containsSockPatternBool ['c', 'b', 'c'] patAba = true by decide]
  simp only [↓reduceIte, List.singleton_append]
  rw [stackSortStep_cons_cons,
    show containsSockPatternBool ['c', 'c'] patAba = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [stackSortStep_cons_cons,
    show containsSockPatternBool ['a', 'c', 'c'] patAba = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [stackSortStep_nil]; rfl

private lemma stackSortStep_append_out {α : Type*} (forbidden : List α → Bool)
    (inp stack out prefixOut : List α) :
    stackSortStep forbidden inp stack (prefixOut ++ out) =
      prefixOut ++ stackSortStep forbidden inp stack out := by
  have haux : ∀ n : ℕ, ∀ inp stack out : List α, 2 * inp.length + stack.length = n →
      stackSortStep forbidden inp stack (prefixOut ++ out) =
        prefixOut ++ stackSortStep forbidden inp stack out := by
    intro n; refine Nat.strong_induction_on n fun n ih inp stack out hn ↦ ?_
    cases inp with
    | nil => rw [stackSortStep_nil, stackSortStep_nil, List.append_assoc]
    | cons x xs =>
      cases stack with
      | nil =>
        rw [stackSortStep_cons_nil, stackSortStep_cons_nil]
        exact ih _ (by simp at hn ⊢; omega) xs [x] out rfl
      | cons t ts =>
        rw [stackSortStep_cons_cons, stackSortStep_cons_cons]
        by_cases h : forbidden (x :: t :: ts) = true
        · rw [ite_eq_left h, ite_eq_left h, List.append_assoc]
          exact ih _ (by simp at hn ⊢; omega) (x :: xs) ts (out ++ [t]) rfl
        · rw [ite_eq_right h, ite_eq_right h]
          exact ih _ (by simp at hn ⊢; omega) xs (x :: t :: ts) out rfl
  exact haux _ inp stack out rfl

private lemma stackSortStep_perm {α : Type*} (forbidden : List α → Bool)
    (inp stack out : List α) :
    stackSortStep forbidden inp stack out ~ inp ++ stack ++ out := by
  fun_induction stackSortStep forbidden inp stack out with
  | case1 stack out => simpa using List.perm_append_comm
  | case2 x xs out ih => exact ih.trans (by simp)
  | case3 x xs t ts out h ih =>
    refine ih.trans ?_
    calc
      (x :: xs) ++ ts ++ (out ++ [t])
          = (x :: xs) ++ (ts ++ out ++ [t]) := by simp [List.append_assoc]
      _ ~ (x :: xs) ++ (t :: (ts ++ out)) :=
          List.Perm.append_left _ (List.perm_append_singleton t (ts ++ out))
      _ = (x :: xs) ++ (t :: ts) ++ out := by simp [List.append_assoc]
  | case4 x xs t ts out h ih =>
    refine ih.trans ?_
    calc
      xs ++ (x :: t :: ts) ++ out
          = xs ++ (x :: (t :: ts ++ out)) := by simp [List.append_assoc]
      _ ~ (x :: xs) ++ (t :: ts ++ out) := List.perm_middle
      _ = (x :: xs) ++ (t :: ts) ++ out := (List.append_assoc _ _ _).symm

/-- Every deterministic stack-sorting map produces a permutation of its input. -/
theorem stackSortRun_perm {α : Type*} (forbidden : List α → Bool) (p : List α) :
    stackSortRun forbidden p ~ p := by
  simpa [stackSortRun] using stackSortStep_perm forbidden p [] []

/-- Every deterministic stack-sorting map preserves sequence length. -/
@[simp, grind =]
theorem stackSortRun_length {α : Type*} (forbidden : List α → Bool) (p : List α) :
    (stackSortRun forbidden p).length = p.length :=
  (stackSortRun_perm forbidden p).length_eq

/-- Every deterministic stack-sorting map preserves the finite set of distinct socks. -/
@[simp, grind =]
theorem stackSortRun_toFinset {α : Type*} [DecidableEq α]
    (forbidden : List α → Bool) (p : List α) :
    (stackSortRun forbidden p).toFinset = p.toFinset := by
  ext x; simp [(stackSortRun_perm forbidden p).mem_iff]

/-- `phiPattern σ` permutes its input sequence. -/
theorem phiPattern_perm {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : List β) (p : List α) :
    phiPattern σ p ~ p := stackSortRun_perm _ p

/-- `phiConsPattern σ` permutes its input sequence. -/
theorem phiConsPattern_perm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) : phiConsPattern σ p ~ p := stackSortRun_perm _ p

/-- `phiMultiPattern S` permutes its input sequence. -/
theorem phiMultiPattern_perm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) : phiMultiPattern S p ~ p := stackSortRun_perm _ p

/-- `phiAba` permutes its input sequence. -/
theorem phiAba_perm {α : Type*} [DecidableEq α] (p : List α) : phiAba p ~ p :=
  phiPattern_perm patAba p

/-- `phiConsAba` permutes its input sequence. -/
theorem phiConsAba_perm {α : Type*} [DecidableEq α] (p : List α) : phiConsAba p ~ p :=
  phiConsPattern_perm patAba p

/-- `phiAbaAab` permutes its input sequence. -/
theorem phiAbaAab_perm {α : Type*} [DecidableEq α] (p : List α) : phiAbaAab p ~ p :=
  phiMultiPattern_perm _ p

@[simp, grind =]
theorem length_phiPattern {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : List β) (p : List α) :
    (phiPattern σ p).length = p.length := (phiPattern_perm σ p).length_eq

@[simp, grind =]
theorem length_phiConsPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) :
    (phiConsPattern σ p).length = p.length := (phiConsPattern_perm σ p).length_eq

@[simp, grind =]
theorem length_phiMultiPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) :
    (phiMultiPattern S p).length = p.length := (phiMultiPattern_perm S p).length_eq

@[simp, grind =]
theorem length_phiAba {α : Type*} [DecidableEq α] (p : List α) :
    (phiAba p).length = p.length := (phiAba_perm p).length_eq

@[simp, grind =]
theorem length_phiConsAba {α : Type*} [DecidableEq α] (p : List α) :
    (phiConsAba p).length = p.length := (phiConsAba_perm p).length_eq

@[simp, grind =]
theorem length_phiAbaAab {α : Type*} [DecidableEq α] (p : List α) :
    (phiAbaAab p).length = p.length := (phiAbaAab_perm p).length_eq

/-- Equivariance of `stackSortStep` under any map `f` preserving `forbidden` on all lists built
from elements of `inp ++ stack`. -/
private lemma stackSortStep_map_of_invariant {α α' : Type*}
    (f : α → α') (forb₁ : List α → Bool) (forb₂ : List α' → Bool)
    (inp stack out : List α)
    (hforb : ∀ s : List α, (∀ a ∈ s, a ∈ inp ++ stack) → forb₂ (s.map f) = forb₁ s) :
    stackSortStep forb₂ (inp.map f) (stack.map f) (out.map f) =
      (stackSortStep forb₁ inp stack out).map f := by
  fun_induction stackSortStep forb₁ inp stack out with
  | case1 stack out => simp [stackSortStep_nil]
  | case2 x xs out ih =>
    simp only [List.map_cons, List.map_nil, stackSortStep_cons_nil]
    exact ih fun s hs ↦ hforb s fun a ha ↦ by
      rcases List.mem_append.1 (hs a ha) with h1 | h2
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
      · rw [List.mem_singleton.1 h2]; exact List.mem_append_left _ List.mem_cons_self
  | case3 x xs t ts out h ih =>
    have hf : forb₂ (f x :: f t :: ts.map f) = true := by
      have hsub : ∀ a ∈ x :: t :: ts, a ∈ (x :: xs) ++ (t :: ts) := fun a ha ↦ by
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ ha'
      simpa [List.map_cons] using (hforb (x :: t :: ts) hsub).trans h
    rw [List.map_cons, List.map_cons, stackSortStep_cons_cons, ite_eq_left hf]
    simpa [List.map_append] using ih fun s hs ↦ hforb s fun a ha ↦ by
      rcases List.mem_append.1 (hs a ha) with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  | case4 x xs t ts out h ih =>
    have hnot : forb₁ (x :: t :: ts) = false := Bool.eq_false_iff.2 h
    have hf : forb₂ (f x :: f t :: ts.map f) = false := by
      have hsub : ∀ a ∈ x :: t :: ts, a ∈ (x :: xs) ++ (t :: ts) := fun a ha ↦ by
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ ha'
      simpa [List.map_cons] using (hforb (x :: t :: ts) hsub).trans hnot
    rw [List.map_cons, List.map_cons, stackSortStep_cons_cons, ite_eq_right (by simp [hf])]
    exact ih fun s hs ↦ hforb s fun a ha ↦ by
      rcases List.mem_append.1 (hs a ha) with h1 | h2
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.1 h2 with rfl | h3
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ h3

/-- Equivariance of `stackSortRun` under maps preserving `forbidden` on all sequences built from
elements of `p`. -/
theorem stackSortRun_map_of_invariant {α α' : Type*}
    (f : α → α') (forb₁ : List α → Bool) (forb₂ : List α' → Bool) (p : List α)
    (hforb : ∀ s : List α, (∀ a ∈ s, a ∈ p) → forb₂ (s.map f) = forb₁ s) :
    stackSortRun forb₂ (p.map f) = (stackSortRun forb₁ p).map f := by
  simpa [stackSortRun] using stackSortStep_map_of_invariant f forb₁ forb₂ p [] []
    (fun s hs ↦ hforb s (by simpa using hs))

/-- Equivariance of `phiPattern` under any renaming injective on the socks of `p`. -/
theorem phiPattern_map_of_injOn {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} {p : List α} (σ : List β) (hf : Set.InjOn f {x | x ∈ p}) :
    phiPattern σ (p.map f) = (phiPattern σ p).map f := by
  refine stackSortRun_map_of_invariant f _ _ p fun s hs ↦ ?_
  have hfs : Set.InjOn f {x | x ∈ s} := hf.mono fun _ hx ↦ hs _ hx
  exact Bool.eq_iff_iff.2 (by
    simp only [containsSockPatternBool_eq_true_iff]
    exact containsSockPattern_map_of_injOn hfs)

/-- Equivariance of `phiConsPattern` under any renaming injective on the socks of `p`. -/
theorem phiConsPattern_map_of_injOn {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} {p : List α} (σ : List β) (hf : Set.InjOn f {x | x ∈ p}) :
    phiConsPattern σ (p.map f) = (phiConsPattern σ p).map f := by
  refine stackSortRun_map_of_invariant f _ _ p fun s hs ↦ ?_
  have hfs : Set.InjOn f {x | x ∈ s} := hf.mono fun _ hx ↦ hs _ hx
  exact Bool.eq_iff_iff.2 (by
    simp only [containsConsSockPatternBool_eq_true_iff]
    exact containsConsSockPattern_map_of_injOn hfs)

/-- Equivariance of `phiMultiPattern` under any renaming injective on the socks of `p`. -/
theorem phiMultiPattern_map_of_injOn {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    {f : α → α'} {p : List α} (S : List (List β)) (hf : Set.InjOn f {x | x ∈ p}) :
    phiMultiPattern S (p.map f) = (phiMultiPattern S p).map f := by
  refine stackSortRun_map_of_invariant f _ _ p fun s hs ↦ ?_
  have hfs : Set.InjOn f {x | x ∈ s} := hf.mono fun _ hx ↦ hs _ hx
  exact Bool.eq_iff_iff.2 (by
    simp only [List.any_eq_true, containsSockPatternBool_eq_true_iff]
    exact exists_congr fun σ ↦ and_congr_right fun _ ↦ containsSockPattern_map_of_injOn hfs)

@[simp, grind =]
theorem phiAba_map_of_injOn {α α' : Type*} [DecidableEq α] [DecidableEq α']
    {f : α → α'} {p : List α} (hf : Set.InjOn f {x | x ∈ p}) :
    phiAba (p.map f) = (phiAba p).map f :=
  phiPattern_map_of_injOn patAba hf

@[simp, grind =]
theorem phiConsAba_map_of_injOn {α α' : Type*} [DecidableEq α] [DecidableEq α']
    {f : α → α'} {p : List α} (hf : Set.InjOn f {x | x ∈ p}) :
    phiConsAba (p.map f) = (phiConsAba p).map f :=
  phiConsPattern_map_of_injOn patAba hf

@[simp, grind =]
theorem phiAbaAab_map_of_injOn {α α' : Type*} [DecidableEq α] [DecidableEq α']
    {f : α → α'} {p : List α} (hf : Set.InjOn f {x | x ∈ p}) :
    phiAbaAab (p.map f) = (phiAbaAab p).map f :=
  phiMultiPattern_map_of_injOn [patAba, patAab] hf

private lemma injOn_firstOccs_idxOf {α : Type*} [DecidableEq α] (p : List α) :
    Set.InjOn (firstOccs p).idxOf {x | x ∈ p} := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hstd : (standardize p)[i]'(by simpa using hi) =
      (standardize p)[j]'(by simpa using hj) := by
    change (p.map (firstOccs p).idxOf)[i]'(by simpa using hi) =
      (p.map (firstOccs p).idxOf)[j]'(by simpa using hj)
    simpa using hab
  exact (getElem_standardize_eq_iff p hi hj).1 hstd

/-- `phiPattern` respects `standardize` up to re-standardization:
`standardize (phiPattern σ (standardize p)) = standardize (phiPattern σ p)`. -/
@[simp, grind =]
theorem standardize_phiPattern_standardize {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) :
    standardize (phiPattern σ (standardize p)) = standardize (phiPattern σ p) := by
  have hinj : Set.InjOn (firstOccs p).idxOf {x | x ∈ p} := injOn_firstOccs_idxOf p
  have hmap := phiPattern_map_of_injOn σ hinj
  change phiPattern σ (standardize p) = (phiPattern σ p).map (firstOccs p).idxOf at hmap
  rw [hmap]
  refine standardize_map_of_injOn fun a ha b hb hab ↦ ?_
  exact hinj ((phiPattern_perm σ p).mem_iff.1 ha) ((phiPattern_perm σ p).mem_iff.1 hb) hab

/-- `phiConsPattern` respects `standardize` up to re-standardization:
`standardize (phiConsPattern σ (standardize p)) = standardize (phiConsPattern σ p)`. -/
@[simp, grind =]
theorem standardize_phiConsPattern_standardize {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) :
    standardize (phiConsPattern σ (standardize p)) = standardize (phiConsPattern σ p) := by
  have hinj : Set.InjOn (firstOccs p).idxOf {x | x ∈ p} := injOn_firstOccs_idxOf p
  have hmap := phiConsPattern_map_of_injOn σ hinj
  change phiConsPattern σ (standardize p) = (phiConsPattern σ p).map (firstOccs p).idxOf at hmap
  rw [hmap]
  refine standardize_map_of_injOn fun a ha b hb hab ↦ ?_
  exact hinj ((phiConsPattern_perm σ p).mem_iff.1 ha)
    ((phiConsPattern_perm σ p).mem_iff.1 hb) hab

/-- `phiMultiPattern` respects `standardize` up to re-standardization:
`standardize (phiMultiPattern S (standardize p)) = standardize (phiMultiPattern S p)`. -/
@[simp, grind =]
theorem standardize_phiMultiPattern_standardize {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) :
    standardize (phiMultiPattern S (standardize p)) = standardize (phiMultiPattern S p) := by
  have hinj : Set.InjOn (firstOccs p).idxOf {x | x ∈ p} := injOn_firstOccs_idxOf p
  have hmap := phiMultiPattern_map_of_injOn S hinj
  change phiMultiPattern S (standardize p) = (phiMultiPattern S p).map (firstOccs p).idxOf at hmap
  rw [hmap]
  refine standardize_map_of_injOn fun a ha b hb hab ↦ ?_
  exact hinj ((phiMultiPattern_perm S p).mem_iff.1 ha)
    ((phiMultiPattern_perm S p).mem_iff.1 hb) hab

@[simp, grind =]
theorem standardize_phiAba_standardize {α : Type*} [DecidableEq α] (p : List α) :
    standardize (phiAba (standardize p)) = standardize (phiAba p) :=
  standardize_phiPattern_standardize patAba p

@[simp, grind =]
theorem standardize_phiConsAba_standardize {α : Type*} [DecidableEq α] (p : List α) :
    standardize (phiConsAba (standardize p)) = standardize (phiConsAba p) :=
  standardize_phiConsPattern_standardize patAba p

@[simp, grind =]
theorem standardize_phiAbaAab_standardize {α : Type*} [DecidableEq α] (p : List α) :
    standardize (phiAbaAab (standardize p)) = standardize (phiAbaAab p) :=
  standardize_phiMultiPattern_standardize [patAba, patAab] p

/-- Standardized deterministic stack-sorting map on `standardizedSeqs`: applies `φ` and
re-standardizes the output so that set partitions map to set partitions. -/
@[expose] def stdMap (φ : List ℕ → List ℕ) (p : List ℕ) : List ℕ :=
  standardize (φ p)

theorem stdMap_def (φ : List ℕ → List ℕ) (p : List ℕ) :
    stdMap φ p = standardize (φ p) := rfl

@[simp, grind =]
theorem length_stdMap {φ : List ℕ → List ℕ} (hlen : ∀ p, (φ p).length = p.length) (p : List ℕ) :
    (stdMap φ p).length = p.length := by
  simp [stdMap, hlen p]

/-- `stdMap φ` always produces a standardized sequence. -/
@[simp]
theorem isStandardized_stdMap (φ : List ℕ → List ℕ) (p : List ℕ) :
    IsStandardized (stdMap φ p) :=
  isStandardized_standardize (φ p)

/-- Well-definedness of `phiAba` on `OrderIsoSock` equivalence classes. -/
theorem OrderIsoSock.phiAba {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) :
    OrderIsoSock (phiAba p) (phiAba q) := by
  rw [orderIsoSock_def, ← standardize_phiAba_standardize p, ← standardize_phiAba_standardize q,
    orderIsoSock_def.1 h]

/-- Well-definedness of `phiConsAba` on `OrderIsoSock` equivalence classes. -/
theorem OrderIsoSock.phiConsAba {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) :
    OrderIsoSock (phiConsAba p) (phiConsAba q) := by
  rw [orderIsoSock_def, ← standardize_phiConsAba_standardize p,
    ← standardize_phiConsAba_standardize q, orderIsoSock_def.1 h]

/-- Well-definedness of `phiAbaAab` on `OrderIsoSock` equivalence classes. -/
theorem OrderIsoSock.phiAbaAab {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) :
    OrderIsoSock (phiAbaAab p) (phiAbaAab q) := by
  rw [orderIsoSock_def, ← standardize_phiAbaAab_standardize p,
    ← standardize_phiAbaAab_standardize q, orderIsoSock_def.1 h]

/-- Replacing `σ` with an order-isomorphic pattern does not change `phiPattern`. -/
theorem phiPattern_congr_pattern {α β β' : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq β']
    {σ₁ : List β} {σ₂ : List β'} (hσ : OrderIsoSock σ₁ σ₂) (p : List α) :
    phiPattern σ₁ p = phiPattern σ₂ p := by
  simp only [phiPattern, stackSortRun]; congr 1; ext s
  exact Bool.eq_iff_iff.2 (by
    simp only [containsSockPatternBool_eq_true_iff]
    exact (OrderIsoSock.refl s).containsSockPattern_iff hσ)

/-- Replacing `S` with a pattern-wise order-isomorphic list does not change `phiMultiPattern`. -/
theorem phiMultiPattern_congr_patterns {α β β' : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq β']
    {S₁ : List (List β)} {S₂ : List (List β')}
    (hS : ∀ σ₁ ∈ S₁, ∃ σ₂ ∈ S₂, OrderIsoSock σ₁ σ₂)
    (hS' : ∀ σ₂ ∈ S₂, ∃ σ₁ ∈ S₁, OrderIsoSock σ₁ σ₂) (p : List α) :
    phiMultiPattern S₁ p = phiMultiPattern S₂ p := by
  simp only [phiMultiPattern, stackSortRun]; congr 1; ext s
  exact Bool.eq_iff_iff.2 (by
    simp only [List.any_eq_true, containsSockPatternBool_eq_true_iff]
    exact ⟨fun ⟨σ₁, h1, hs1⟩ ↦ let ⟨σ₂, h2, h12⟩ := hS σ₁ h1
        ⟨σ₂, h2, ((OrderIsoSock.refl s).containsSockPattern_iff h12).1 hs1⟩,
      fun ⟨σ₂, h2, hs2⟩ ↦ let ⟨σ₁, h1, h12⟩ := hS' σ₂ h2
        ⟨σ₁, h1, ((OrderIsoSock.refl s).containsSockPattern_iff h12).2 hs2⟩⟩)

/-! ### 2. $k$-Stack-Sortability, Preimages, and Fertility Numbers -/

/-- A sock sequence `p` is $k$-stack-sortable under a stack-sorting map `φ` when `φ^[k] p` is
sorted. Note: for `k = 1`, this is `IsSortedSockSeq (φ p)`. -/
@[expose] def IsKStackSortable {α : Type*} (φ : List α → List α) (k : ℕ) (p : List α) : Prop :=
  IsSortedSockSeq (φ^[k] p)

theorem isKStackSortable_def {α : Type*} {φ : List α → List α} {k : ℕ} {p : List α} :
    IsKStackSortable φ k p ↔ IsSortedSockSeq (φ^[k] p) := Iff.rfl

/-- A sock sequence `p` is eventually sortable under `φ` if there exists `k` such that
`IsKStackSortable φ k p`. -/
@[expose] def IsEventuallySortable {α : Type*} (φ : List α → List α) (p : List α) : Prop :=
  ∃ k : ℕ, IsKStackSortable φ k p

theorem isEventuallySortable_def {α : Type*} {φ : List α → List α} {p : List α} :
    IsEventuallySortable φ p ↔ ∃ k : ℕ, IsKStackSortable φ k p := Iff.rfl

/-- Exact preimage set of a standardized sock sequence `q` under a length-preserving map `φ` on
standardized sock sequences (equivalently set partitions of `Fin q.length`). -/
@[expose] def preimageFinset (φ : List ℕ → List ℕ) (q : List ℕ) : Finset (List ℕ) :=
  (standardizedSeqs q.length).filter fun p ↦ φ p = q

@[simp, grind =]
theorem mem_preimageFinset {φ : List ℕ → List ℕ} {q p : List ℕ} :
    p ∈ preimageFinset φ q ↔ p.length = q.length ∧ IsStandardized p ∧ φ p = q := by
  simp [preimageFinset, and_assoc]

/-- The image of `standardizedSeqs n` under `φ` (when `φ` preserves length and standardization). -/
@[expose] def imageFinset (φ : List ℕ → List ℕ) (n : ℕ) : Finset (List ℕ) :=
  (standardizedSeqs n).image φ

@[simp, grind =]
theorem mem_imageFinset {φ : List ℕ → List ℕ} {n : ℕ} {q : List ℕ} :
    q ∈ imageFinset φ n ↔ ∃ p ∈ standardizedSeqs n, φ p = q := by simp [imageFinset]

/-- Membership in `imageFinset φ n` is equivalent to having a nonempty `preimageFinset φ q` when
`φ` preserves length. -/
theorem mem_imageFinset_iff_preimageFinset_nonempty {φ : List ℕ → List ℕ}
    (hlen : ∀ p, (φ p).length = p.length) {n : ℕ} {q : List ℕ} :
    q ∈ imageFinset φ n ↔ q.length = n ∧ (preimageFinset φ q).Nonempty := by
  simp only [mem_imageFinset, mem_standardizedSeqs, Finset.Nonempty, mem_preimageFinset]
  exact ⟨fun ⟨p, ⟨hp_len, hp_std⟩, hφ⟩ ↦ ⟨hφ ▸ (hlen p).trans hp_len, p, hφ ▸ (hlen p).symm,
      hp_std, hφ⟩, fun ⟨hq_len, p, hp_len, hp_std, hφ⟩ ↦ ⟨p, ⟨hp_len.trans hq_len, hp_std⟩, hφ⟩⟩

/-- Maximum preimage count across all standardized sock sequences (set partitions) of length `n`. -/
@[expose] def maxPreimages (φ : List ℕ → List ℕ) (n : ℕ) : ℕ :=
  (standardizedSeqs n).sup fun q ↦ (preimageFinset φ q).card

theorem maxPreimages_def (φ : List ℕ → List ℕ) (n : ℕ) :
    maxPreimages φ n = (standardizedSeqs n).sup fun q ↦ (preimageFinset φ q).card := rfl

/-- A positive integer `k` is a fertility number under `φ` if there exists a standardized sock
sequence (set partition) with exact preimage count `k`. -/
def IsFertilityNumber (φ : List ℕ → List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ q : List ℕ, IsStandardized q ∧ (preimageFinset φ q).card = k

theorem isFertilityNumber_def {φ : List ℕ → List ℕ} {k : ℕ} :
    IsFertilityNumber φ k ↔
      0 < k ∧ ∃ q : List ℕ, IsStandardized q ∧ (preimageFinset φ q).card = k := Iff.rfl

/-- Bridge lemma: under a length- and standardization-preserving map `φ`, counting preimages of a
standardized sequence `q` up to standardization over `Fin n` (or arbitrary alphabet `α` up to
`OrderIsoSock`) agrees with `(preimageFinset φ q).card`. -/
theorem card_preimageFinset_eq_card_finpartition {φ : List ℕ → List ℕ} {q : List ℕ} :
    (preimageFinset φ q).card =
      (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin q.length)) ↦
        φ (seqOfFinpartition P) = q).card := by
  refine Finset.card_bij (fun p hp ↦ finpartitionOfSeq p (mem_preimageFinset.1 hp).1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun P hP ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp' := mem_preimageFinset.1 hp
    have hseq : seqOfFinpartition (finpartitionOfSeq p hp'.1) = p :=
      congrArg Subtype.val
        ((standardizedSeqEquivFinpartition q.length).left_inv ⟨p, hp'.1, hp'.2.1⟩)
    rw [hseq]; exact hp'.2.2
  · have h1 := mem_preimageFinset.1 hp₁; have h2 := mem_preimageFinset.1 hp₂
    exact congrArg Subtype.val
      ((standardizedSeqEquivFinpartition q.length).injective hEq :
        (⟨p₁, h1.1, h1.2.1⟩ : {p : List ℕ // p.length = q.length ∧ IsStandardized p}) =
          ⟨p₂, h2.1, h2.2.1⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    exact ⟨seqOfFinpartition P, mem_preimageFinset.2
      ⟨length_seqOfFinpartition P, isStandardized_seqOfFinpartition P, hP⟩,
      (standardizedSeqEquivFinpartition q.length).right_inv P⟩

/-- For any standardized `q` of length `n`, any `p ∈ preimageFinset φ q` belongs to
`multisetSeqs (Multiset.ofList q)` (provided `φ` preserves multisets). -/
theorem mem_preimageFinset_subset_multisetSeqs {φ : List ℕ → List ℕ}
    (hperm : ∀ p, φ p ~ p) {q p : List ℕ} (hp : p ∈ preimageFinset φ q) :
    p ∈ multisetSeqs (Multiset.ofList q) := by
  have hmem := mem_preimageFinset.1 hp
  refine mem_multisetSeqs.2 ⟨p, ?_, isStandardized_def.1 hmem.2.1⟩
  rw [← hmem.2.2]; exact Quotient.sound (hperm p).symm

/-! ### 3. Block Decomposition for $\phi_{aba}$ -/

private def forbAba {α : Type*} [DecidableEq α] (s : List α) : Bool :=
  containsSockPatternBool s patAba

private lemma forbAba_eq_false_iff {α : Type*} [DecidableEq α] {s : List α} :
    forbAba s = false ↔ IsSortedSockSeq s := by
  rw [Bool.eq_false_iff, ne_eq, forbAba, containsSockPatternBool_eq_true_iff,
    ← isSortedSockSeq_iff_not_containsSockPattern_patAba]

private lemma forbAba_replicate {α : Type*} [DecidableEq α] (n : ℕ) (x : α) :
    forbAba (List.replicate n x) = false :=
  forbAba_eq_false_iff.2 (isSortedSockSeq_replicate n x)

private lemma forbAba_append_of_forbAba_false {α : Type*} [DecidableEq α]
    {s r : List α} (hdisj : ∀ a ∈ s, a ∉ r) (hr : forbAba r = false) :
    forbAba (s ++ r) = forbAba s := by
  apply Bool.eq_iff_iff.2
  simp only [forbAba, containsSockPatternBool_eq_true_iff, containsSockPattern_patAba_iff]
  constructor
  · rintro ⟨i, j, k, hi, hj, hk, hik, hij⟩
    by_cases hks : k < s.length
    · exact ⟨i, j, k, hi, hj, hks,
        by simpa [List.getElem_append_left (lt_trans (lt_trans hi hj) hks),
          List.getElem_append_left hks] using hik,
        by simpa [List.getElem_append_left (lt_trans (lt_trans hi hj) hks),
          List.getElem_append_left (lt_trans hj hks)] using hij⟩
    · have hks' : s.length ≤ k := not_lt.1 hks
      have his : s.length ≤ i := by
        by_contra his_lt; have hi' : i < s.length := lt_of_not_ge his_lt
        have hmem_s : (s ++ r)[i]'(lt_trans (lt_trans hi hj) hk) ∈ s := by
          rw [List.getElem_append_left hi']; exact List.getElem_mem hi'
        have hmem_r : (s ++ r)[k]'hk ∈ r := by
          rw [List.getElem_append_right hks']
          exact List.getElem_mem (by have := @List.length_append _ s r; omega)
        exact hdisj _ hmem_s (hik ▸ hmem_r)
      refine absurd ?_ (Bool.eq_false_iff.1 hr)
      rw [forbAba, containsSockPatternBool_eq_true_iff, containsSockPattern_patAba_iff]
      have hlen : (s ++ r).length = s.length + r.length := List.length_append
      exact ⟨i - s.length, j - s.length, k - s.length, by omega, by omega, by omega,
        by simpa [List.getElem_append_right his, List.getElem_append_right hks'] using hik,
        by simpa [List.getElem_append_right his,
          List.getElem_append_right (le_trans his hi.le)] using hij⟩
  · rintro ⟨i, j, k, hi, hj, hk, hik, hij⟩
    exact ⟨i, j, k, hi, hj, by simp; omega,
      by simpa [List.getElem_append_left (lt_trans (lt_trans hi hj) hk),
        List.getElem_append_left hk] using hik,
      by simpa [List.getElem_append_left (lt_trans (lt_trans hi hj) hk),
        List.getElem_append_left (lt_trans hj hk)] using hij⟩

/-- Pushing `x` onto `u ++ List.replicate (l + 1) x` when `x ∉ u` pops all of `u` onto `out`. -/
private lemma stackSortStep_forbAba_pop_to_x {α : Type*} [DecidableEq α]
    (xs u : List α) (x : α) (l : ℕ) (out : List α) (hux : x ∉ u) :
    stackSortStep forbAba (x :: xs) (u ++ List.replicate (l + 1) x) out =
      stackSortStep forbAba (x :: xs) (List.replicate (l + 1) x) (out ++ u) := by
  induction u generalizing out with
  | nil => simp
  | cons t ts ih =>
    have htx : x ≠ t := fun h ↦ hux (h ▸ List.mem_cons_self)
    have htsx : x ∉ ts := fun h ↦ hux (List.mem_cons_of_mem _ h)
    have hforb : forbAba (x :: t :: (ts ++ List.replicate (l + 1) x)) = true := by
      rw [forbAba, containsSockPatternBool_eq_true_iff, containsSockPattern_patAba_iff]
      refine ⟨0, 1, ts.length + 1 + 1, by omega, by omega, by simp, ?_, ?_⟩
      · have hidx : ts.length + 1 + 1 < (x :: t :: (ts ++ List.replicate (l + 1) x)).length := by
          simp
        change x = (x :: t :: (ts ++ List.replicate (l + 1) x))[ts.length + 1 + 1]'hidx
        simp [List.getElem_append_right]
      · simp [htx]
    change stackSortStep forbAba (x :: xs) (t :: (ts ++ List.replicate (l + 1) x)) out = _
    rw [stackSortStep_cons_cons, ite_eq_left hforb]
    simpa [List.append_assoc] using ih (out ++ [t]) htsx

/-- Pushing `List.replicate l x` onto `List.replicate m x` succeeds without popping. -/
private lemma stackSortStep_forbAba_replicate_prefix {α : Type*} [DecidableEq α]
    (x : α) (l m : ℕ) (xs out : List α) :
    stackSortStep forbAba (List.replicate l x ++ xs) (List.replicate m x) out =
      stackSortStep forbAba xs (List.replicate (l + m) x) out := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.replicate_succ, List.cons_append, Nat.add_zero]
      rw [stackSortStep_cons_nil]
      simpa [Nat.add_comm 1 l, List.replicate_succ] using ih 1
    | succ m =>
      have hforb : forbAba (x :: x :: List.replicate m x) = false := by
        have hrep : x :: x :: List.replicate m x = List.replicate (m + 2) x := by
          simp [List.replicate_succ]
        rw [hrep]
        exact forbAba_replicate (m + 2) x
      simp only [List.replicate_succ, List.cons_append]
      rw [stackSortStep_cons_cons, ite_eq_right (by simp [hforb])]
      have h := ih (m + 2)
      rw [List.replicate_succ, List.replicate_succ] at h
      simpa [show l + (m + 2) = l + 1 + (m + 1) by omega] using h

/-- When `List.replicate (m' + 1) x` sits at the bottom of the stack and the next block `inp`
contains no `x`, followed by either `[]` or `x :: rest'`, `stackSortStep forbAba` evaluates `inp`
completely first and leaves `List.replicate (m' + 1) x` intact at the bottom of the stack. -/
private lemma stackSortStep_forbAba_block_aux {α : Type*} [DecidableEq α]
    (x : α) (m' : ℕ) (rest : List α) (hrest : rest = [] ∨ ∃ rest', rest = x :: rest')
    (inp u out : List α) (hinp : x ∉ inp) (hu : x ∉ u) :
    stackSortStep forbAba (inp ++ rest) (u ++ List.replicate (m' + 1) x) out =
      stackSortStep forbAba rest (List.replicate (m' + 1) x)
        (out ++ stackSortStep forbAba inp u []) := by
  have haux : ∀ n : ℕ, ∀ inp u out : List α, 2 * inp.length + u.length = n →
      x ∉ inp → x ∉ u →
      stackSortStep forbAba (inp ++ rest) (u ++ List.replicate (m' + 1) x) out =
        stackSortStep forbAba rest (List.replicate (m' + 1) x)
          (out ++ stackSortStep forbAba inp u []) := by
    intro n
    refine Nat.strong_induction_on n fun n ih inp u out hn hinp hu ↦ ?_
    cases inp with
    | nil =>
      rw [stackSortStep_nil, List.nil_append, List.nil_append]
      rcases hrest with rfl | ⟨rest', rfl⟩
      · rw [stackSortStep_nil, stackSortStep_nil, List.append_assoc]
      · rw [stackSortStep_forbAba_pop_to_x rest' u x m' out hu]
    | cons y ys =>
      cases u with
      | nil =>
        have hyx : y ≠ x := fun h ↦ hinp (h ▸ List.mem_cons_self)
        have hysx : x ∉ ys := fun h ↦ hinp (List.mem_cons_of_mem _ h)
        have hy_not_rep : y ∉ List.replicate (m' + 1) x := by simp [hyx]
        have hforb : forbAba (y :: List.replicate (m' + 1) x) = false := by
          rw [← List.singleton_append,
            forbAba_append_of_forbAba_false (fun a ha ↦ by
              rw [List.mem_singleton.1 ha]; exact hy_not_rep) (forbAba_replicate _ x)]
          exact forbAba_eq_false_iff.2 (isSortedSockSeq_singleton y)
        rw [List.cons_append, List.nil_append]
        have hstep : stackSortStep forbAba (y :: (ys ++ rest)) (List.replicate (m' + 1) x) out =
            stackSortStep forbAba (ys ++ rest) ([y] ++ List.replicate (m' + 1) x) out := by
          change stackSortStep forbAba (y :: (ys ++ rest)) (x :: List.replicate m' x) out = _
          have hforb' : forbAba (y :: x :: List.replicate m' x) = false := by
            simpa [List.replicate_succ] using hforb
          rw [stackSortStep_cons_cons, ite_eq_right (by simp [hforb'])]
          simp [List.replicate_succ]
        rw [hstep, stackSortStep_cons_nil]
        exact ih _ (by simp at hn ⊢; omega) ys [y] out rfl hysx (by simp [hyx.symm])
      | cons t ts =>
        have htx : t ≠ x := fun h ↦ hu (h ▸ List.mem_cons_self)
        have htsx : x ∉ ts := fun h ↦ hu (List.mem_cons_of_mem _ h)
        have hdisj : ∀ a ∈ y :: t :: ts, a ∉ List.replicate (m' + 1) x := fun a ha ↦ by
          have ha_ne : a ≠ x := by
            rcases List.mem_cons.1 ha with rfl | ha'
            · exact fun h' ↦ hinp (h' ▸ List.mem_cons_self)
            · rcases List.mem_cons.1 ha' with rfl | ha''
              · exact htx
              · exact fun h' ↦ htsx (h' ▸ ha'')
          simp [ha_ne]
        rw [List.cons_append, List.cons_append]
        by_cases h : forbAba (y :: t :: ts) = true
        · have hforb' : forbAba (y :: t :: (ts ++ List.replicate (m' + 1) x)) = true := by
            rw [← List.cons_append, ← List.cons_append,
              forbAba_append_of_forbAba_false hdisj (forbAba_replicate _ x)]
            exact h
          rw [stackSortStep_cons_cons, ite_eq_left hforb', stackSortStep_cons_cons, ite_eq_left h]
          have hstep := ih _ (by simp at hn ⊢; omega) (y :: ys) ts (out ++ [t]) rfl hinp htsx
          have hstep_out := stackSortStep_append_out forbAba (y :: ys) ts [] [t]
          simp only [List.append_nil] at hstep_out
          rw [List.append_assoc, ← hstep_out] at hstep
          simpa using hstep
        · have hnot : forbAba (y :: t :: ts) = false := Bool.eq_false_iff.2 h
          have hforb' : forbAba (y :: t :: (ts ++ List.replicate (m' + 1) x)) = false := by
            rw [← List.cons_append, ← List.cons_append,
              forbAba_append_of_forbAba_false hdisj (forbAba_replicate _ x)]
            exact hnot
          rw [stackSortStep_cons_cons, ite_eq_right (by simp [hforb']),
            stackSortStep_cons_cons, ite_eq_right h]
          exact ih _ (by simp at hn ⊢; omega) ys (y :: t :: ts) out rfl
            (fun h' ↦ hinp (List.mem_cons_of_mem _ h')) (fun h' ↦ by
              rcases List.mem_cons.1 h' with rfl | ht
              · exact hinp List.mem_cons_self
              · exact hu ht)
  exact haux _ inp u out rfl hinp hu

/-- Running `stackSortStep forbAba` on a chain of `x`-free blocks separated by positive powers of
`x`, starting with `x^m` (`m > 0`) on the stack, outputs each block's `phiAba` image followed by
all accumulated copies of `x`. -/
private lemma stackSortStep_forbAba_blocks {α : Type*} [DecidableEq α]
    (x : α) (m : ℕ) (hm : 0 < m)
    (blocks : List (List α × ℕ)) (lLast : ℕ)
    (hblocks : ∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) (out : List α) :
    let tail := blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc)
      (List.replicate lLast x)
    stackSortStep forbAba tail (List.replicate m x) out =
      out ++ (blocks.map (fun b ↦ phiAba b.1)).flatten ++
        List.replicate (m + (blocks.map Prod.snd).sum + lLast) x := by
  induction blocks generalizing m out with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.flatten_nil, List.sum_nil, Nat.add_zero]
    rw [← List.append_nil (List.replicate lLast x),
      stackSortStep_forbAba_replicate_prefix x lLast m [] out, stackSortStep_nil, List.append_nil,
      Nat.add_comm lLast m]
  | cons b bs ih =>
    rcases b with ⟨s, l⟩
    have hbs : x ∉ s ∧ 0 < l := hblocks (s, l) List.mem_cons_self
    have hrest_bs : ∀ b' ∈ bs, x ∉ b'.1 ∧ 0 < b'.2 := fun b' hb' ↦
      hblocks b' (List.mem_cons_of_mem _ hb')
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm) with ⟨m', rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hbs.2) with ⟨l', rfl⟩
    let rest := List.replicate (l' + 1) x ++
      bs.foldr (fun b' acc ↦ b'.1 ++ List.replicate b'.2 x ++ acc) (List.replicate lLast x)
    have hrest_eq : rest = x :: (List.replicate l' x ++
        bs.foldr (fun b' acc ↦ b'.1 ++ List.replicate b'.2 x ++ acc) (List.replicate lLast x)) := by
      simp [rest, List.replicate_succ]
    have hblk := stackSortStep_forbAba_block_aux x m' rest (Or.inr ⟨_, hrest_eq⟩) s [] out hbs.1
      (by simp)
    simp only [List.nil_append] at hblk
    have hphi : stackSortStep forbAba s [] [] = phiAba s := rfl
    rw [List.foldr_cons, List.append_assoc]
    change stackSortStep forbAba (s ++ rest) (List.replicate (m' + 1) x) out = _
    rw [hblk, hphi]
    dsimp only [rest]
    rw [stackSortStep_forbAba_replicate_prefix]
    have ih' := ih (l' + 1 + (m' + 1)) (by omega) hrest_bs (out ++ phiAba s)
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    rw [ih']
    simp only [List.append_assoc]
    congr 2
    rw [show l' + 1 + (m' + 1) + (bs.map Prod.snd).sum + lLast =
        m'.succ + (l'.succ + (bs.map Prod.snd).sum) + lLast by omega]

/-- Recursive block-splitting formula for $\phi_{aba}$ with trailing `x`-powers: for any sock `x`,
initial positive power `l₁ > 0`, block list `[(s₁, l₂), ..., (sₘ, l_{m+1})]` with `x ∉ sᵢ` and
`l_{i+1} > 0`, and additional trailing power `lLast ≥ 0`,
$$\phi_{aba}(x^{l_1} s_1 x^{l_2} \cdots s_m x^{l_{m+1}} x^{\mathrm{lLast}}) =
  \phi_{aba}(s_1) \cdots \phi_{aba}(s_m) x^{l_1 + l_2 + \cdots + l_{m+1} + \mathrm{lLast}}.$$ -/
theorem phiAba_block_split {α : Type*} [DecidableEq α]
    (x : α) (l₁ : ℕ) (hl₁ : 0 < l₁)
    (blocks : List (List α × ℕ)) (lLast : ℕ)
    (hblocks : ∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) :
    let p := List.replicate l₁ x ++
      blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) (List.replicate lLast x)
    phiAba p = (blocks.map (fun b ↦ phiAba b.1)).flatten ++
      List.replicate (l₁ + (blocks.map Prod.snd).sum + lLast) x := by
  intro p
  dsimp only [p]
  have hrep0 : ([] : List α) = List.replicate 0 x := rfl
  change stackSortStep forbAba (List.replicate l₁ x ++
      blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc)
        (List.replicate lLast x)) [] [] = _
  rw [hrep0, stackSortStep_forbAba_replicate_prefix, Nat.add_zero]
  simpa using stackSortStep_forbAba_blocks x l₁ hl₁ blocks lLast hblocks []

private lemma stackSortStep_forbAba_blocks_tail {α : Type*} [DecidableEq α]
    (x : α) (m : ℕ) (hm : 0 < m)
    (blocks : List (List α × ℕ)) (sLast : List α) (hsLast : x ∉ sLast)
    (hblocks : ∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) (out : List α) :
    let tail := blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast
    stackSortStep forbAba tail (List.replicate m x) out =
      out ++ (blocks.map (fun b ↦ phiAba b.1)).flatten ++ phiAba sLast ++
        List.replicate (m + (blocks.map Prod.snd).sum) x := by
  induction blocks generalizing m out with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.flatten_nil, List.append_nil,
      List.sum_nil, Nat.add_zero]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm) with ⟨m', rfl⟩
    have hblk := stackSortStep_forbAba_block_aux x m' [] (Or.inl rfl) sLast [] out hsLast
      (by simp)
    have hphi : stackSortStep forbAba sLast [] [] = phiAba sLast := rfl
    rw [List.append_nil, List.nil_append] at hblk
    rw [hblk, stackSortStep_nil, hphi]
  | cons b bs ih =>
    rcases b with ⟨s, l⟩
    have hbs : x ∉ s ∧ 0 < l := hblocks (s, l) List.mem_cons_self
    have hrest_bs : ∀ b' ∈ bs, x ∉ b'.1 ∧ 0 < b'.2 := fun b' hb' ↦
      hblocks b' (List.mem_cons_of_mem _ hb')
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm) with ⟨m', rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hbs.2) with ⟨l', rfl⟩
    let rest := List.replicate (l' + 1) x ++
      bs.foldr (fun b' acc ↦ b'.1 ++ List.replicate b'.2 x ++ acc) sLast
    have hrest_eq : rest = x :: (List.replicate l' x ++
        bs.foldr (fun b' acc ↦ b'.1 ++ List.replicate b'.2 x ++ acc) sLast) := by
      simp [rest, List.replicate_succ]
    have hblk := stackSortStep_forbAba_block_aux x m' rest (Or.inr ⟨_, hrest_eq⟩) s [] out hbs.1
      (by simp)
    simp only [List.nil_append] at hblk
    have hphi : stackSortStep forbAba s [] [] = phiAba s := rfl
    rw [List.foldr_cons, List.append_assoc]
    change stackSortStep forbAba (s ++ rest) (List.replicate (m' + 1) x) out = _
    rw [hblk, hphi]
    dsimp only [rest]
    rw [stackSortStep_forbAba_replicate_prefix]
    have ih' := ih (l' + 1 + (m' + 1)) (by omega) hrest_bs (out ++ phiAba s)
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    rw [ih']
    simp only [List.append_assoc]
    congr 2
    rw [show l' + 1 + (m' + 1) + (bs.map Prod.snd).sum =
        m'.succ + (l'.succ + (bs.map Prod.snd).sum) by omega]

/-- Block-splitting formula for $\phi_{aba}$ when the sequence ends in an `x`-free block `sLast`
without a trailing power of `x`. -/
theorem phiAba_block_split_tail {α : Type*} [DecidableEq α]
    (x : α) (l₁ : ℕ) (hl₁ : 0 < l₁)
    (blocks : List (List α × ℕ)) (sLast : List α) (hsLast : x ∉ sLast)
    (hblocks : ∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) :
    let p := List.replicate l₁ x ++
      blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast
    phiAba p = (blocks.map (fun b ↦ phiAba b.1)).flatten ++ phiAba sLast ++
      List.replicate (l₁ + (blocks.map Prod.snd).sum) x := by
  intro p
  dsimp only [p]
  have hrep0 : ([] : List α) = List.replicate 0 x := rfl
  change stackSortStep forbAba (List.replicate l₁ x ++
      blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast) [] [] = _
  rw [hrep0, stackSortStep_forbAba_replicate_prefix, Nat.add_zero]
  simpa using stackSortStep_forbAba_blocks_tail x l₁ hl₁ blocks sLast hsLast hblocks []

/-- Single-block specialization of `phiAba_block_split`: if `l₁ > 0` and `x ∉ s`, then
$$\phi_{aba}(x^{l_1} s x^{l_2}) = \phi_{aba}(s) x^{l_1 + l_2}.$$ -/
theorem phiAba_single_block {α : Type*} [DecidableEq α]
    (x : α) (l₁ : ℕ) (hl₁ : 0 < l₁) (s : List α) (hsx : x ∉ s) (l₂ : ℕ) :
    phiAba (List.replicate l₁ x ++ s ++ List.replicate l₂ x) =
      phiAba s ++ List.replicate (l₁ + l₂) x := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hl₁) with ⟨l₁', rfl⟩
  have hrep0 : ([] : List α) = List.replicate 0 x := rfl
  change stackSortStep forbAba (List.replicate (l₁' + 1) x ++ s ++ List.replicate l₂ x) [] [] = _
  rw [List.append_assoc, hrep0, stackSortStep_forbAba_replicate_prefix, Nat.add_zero]
  have hblk := stackSortStep_forbAba_block_aux x l₁' (List.replicate l₂ x)
    (by
      cases l₂ with
      | zero => exact Or.inl rfl
      | succ l₂' => exact Or.inr ⟨List.replicate l₂' x, rfl⟩)
    s [] [] hsx (by simp)
  change stackSortStep forbAba (s ++ List.replicate l₂ x) (List.replicate (l₁' + 1) x) [] =
      stackSortStep forbAba (List.replicate l₂ x) (List.replicate (l₁' + 1) x)
        (stackSortStep forbAba s [] []) at hblk
  rw [← hrep0, hblk, ← List.append_nil (List.replicate l₂ x),
    stackSortStep_forbAba_replicate_prefix, stackSortStep_nil]
  have hphi : stackSortStep forbAba s [] [] = phiAba s := rfl
  rw [hphi, show l₂ + (l₁' + 1) = l₁'.succ + l₂ by omega]

/-- Any constant sequence `List.replicate n x` is fixed by `phiAba`. -/
@[simp, grind =]
theorem phiAba_replicate {α : Type*} [DecidableEq α] (n : ℕ) (x : α) :
    phiAba (List.replicate n x) = List.replicate n x := by
  cases n with
  | zero => simp
  | succ n =>
    simpa using phiAba_single_block x (n + 1) (Nat.zero_lt_succ n) [] (by simp) 0

/-- An already-sorted sock sequence `p` is reversed by `phiAba` (`phiAba p = p.reverse`) and in
particular is 1-stack-sortable under `phiAba`. -/
theorem phiAba_of_isSortedSockSeq {α : Type*} [DecidableEq α] {p : List α}
    (hp : IsSortedSockSeq p) : phiAba p = p.reverse := by
  have hrun : ∀ (inp stack out : List α),
      IsSortedSockSeq (inp.reverse ++ stack) →
      stackSortStep forbAba inp stack out = out ++ inp.reverse ++ stack := by
    intro inp stack out hsort
    fun_induction stackSortStep forbAba inp stack out with
    | case1 stack out => simp
    | case2 y ys out ih =>
      simpa [List.append_assoc] using ih (by simpa [List.append_assoc] using hsort)
    | case3 y ys t ts out h ih =>
      exfalso
      have hsub : (y :: t :: ts) <+ ((y :: ys).reverse ++ (t :: ts)) := by
        simp [List.reverse_cons]
      have h1 : IsSortedSockSeq (y :: t :: ts) := hsort.sublist hsub
      have hfalse : forbAba (y :: t :: ts) = false := forbAba_eq_false_iff.2 h1
      rw [hfalse] at h
      exact Bool.false_ne_true h
    | case4 y ys t ts out h ih =>
      have ih' := ih (by simpa [List.reverse_cons, List.append_assoc] using hsort)
      simpa [List.reverse_cons, List.append_assoc] using ih'
  have h0 := hrun p [] [] (by simpa using isSortedSockSeq_reverse.2 hp)
  change stackSortStep forbAba p [] [] = p.reverse
  simpa using h0

private lemma stackSortStep_forbAba_blocks_gen {α : Type*} [DecidableEq α] (x : α)
    (blocks : List (ℕ × List α)) (lLast m : ℕ)
    (hblocks : ∀ b ∈ blocks, 0 < b.1 ∧ x ∉ b.2) (out : List α) :
    stackSortStep forbAba
      (blocks.foldr (fun b acc ↦ List.replicate b.1 x ++ b.2 ++ acc) (List.replicate lLast x))
      (List.replicate m x) out =
      out ++ (blocks.map (fun b ↦ phiAba b.2)).flatten ++
        List.replicate (m + (blocks.map Prod.fst).sum + lLast) x := by
  induction blocks generalizing m out with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.flatten_nil, List.sum_nil, Nat.add_zero]
    rw [← List.append_nil (List.replicate lLast x),
      stackSortStep_forbAba_replicate_prefix x lLast m [] out, stackSortStep_nil, List.append_nil,
      Nat.add_comm lLast m]
  | cons b bs ih =>
    rcases b with ⟨l, s⟩
    obtain ⟨hl, hs⟩ := hblocks (l, s) List.mem_cons_self
    have hbs : ∀ b' ∈ bs, 0 < b'.1 ∧ x ∉ b'.2 := fun b' hb' ↦
      hblocks b' (List.mem_cons_of_mem _ hb')
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hl) with ⟨l', rfl⟩
    let rest := bs.foldr (fun b' acc ↦ List.replicate b'.1 x ++ b'.2 ++ acc)
      (List.replicate lLast x)
    have hrest : rest = [] ∨ ∃ rest', rest = x :: rest' := by
      cases bs with
      | nil =>
        cases lLast with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr ⟨List.replicate k x, by simp [rest, List.replicate_succ]⟩
      | cons b₂ bs₂ =>
        obtain ⟨hl₂, _⟩ := hbs b₂ List.mem_cons_self
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hl₂) with ⟨l₂', h₂⟩
        right; dsimp only [rest]; rw [List.foldr_cons, h₂, List.replicate_succ]
        simp only [List.cons_append]; exact ⟨_, rfl⟩
    have hblk := stackSortStep_forbAba_block_aux x (l' + m) rest hrest s [] out hs (by simp)
    simp only [List.nil_append] at hblk
    have hphi : stackSortStep forbAba s [] [] = phiAba s := rfl
    rw [List.foldr_cons, List.append_assoc,
      stackSortStep_forbAba_replicate_prefix x (l' + 1) m (s ++ rest) out,
      show l' + 1 + m = l' + m + 1 by omega, hblk, hphi,
      ih (l' + m + 1) hbs (out ++ phiAba s)]
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
    congr 2; rw [show l' + m + 1 + (bs.map Prod.fst).sum + lLast =
      m + (l'.succ + (bs.map Prod.fst).sum) + lLast by omega]

/-- Unified recursive block-splitting formula for $\phi_{aba}$ covering all $m \ge 0$, all positive
leading exponents $l_1, \dots, l_m > 0$ (`blocks = [(l₁, s₁), ..., (lₘ, sₘ)]` with `x ∉ sᵢ`), and
any trailing exponent $l_{m+1} \ge 0$ (`lLast`), including $l_{m+1} = 0$:
$$\phi_{aba}(x^{l_1} s_1 x^{l_2} \cdots x^{l_m} s_m x^{l_{m+1}}) =
  \phi_{aba}(s_1) \cdots \phi_{aba}(s_m) x^{l_1 + \cdots + l_{m+1}}.$$ -/
theorem phiAba_blocks {α : Type*} [DecidableEq α] (x : α)
    (blocks : List (ℕ × List α)) (lLast : ℕ)
    (hblocks : ∀ b ∈ blocks, 0 < b.1 ∧ x ∉ b.2) :
    let p := blocks.foldr (fun b acc ↦ List.replicate b.1 x ++ b.2 ++ acc) (List.replicate lLast x)
    phiAba p = (blocks.map (fun b ↦ phiAba b.2)).flatten ++
      List.replicate ((blocks.map Prod.fst).sum + lLast) x := by
  intro p; dsimp only [p]
  have h := stackSortStep_forbAba_blocks_gen x blocks lLast 0 hblocks []
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h
  exact h

/-- Applying `phiAba` to an already-sorted sock sequence preserves sortedness. -/
theorem isSortedSockSeq_phiAba_of_isSortedSockSeq {α : Type*} [DecidableEq α] {p : List α}
    (hp : IsSortedSockSeq p) : IsSortedSockSeq (phiAba p) := by
  rw [phiAba_of_isSortedSockSeq hp, isSortedSockSeq_reverse]; exact hp

/-! ### 4. Premier Sandwiched Sock and Lemma 2.3 for $\phi_{\overline{aba}}$ -/

/-- A position `j + 1` (with `j + 2 < p.length`) is *sandwiched* in `p` when `p[j] = p[j + 2]`
and `p[j] ≠ p[j + 1]`. Equivalently, `[p[j], p[j+1], p[j+2]]` is order-isomorphic to `aba`. -/
@[expose] def IsSandwichedPos {α : Type*} (p : List α) (j : ℕ) : Prop :=
  ∃ h : j + 2 < p.length,
    p[j]'(by omega) = p[j + 2]'h ∧ p[j]'(by omega) ≠ p[j + 1]'(by omega)

/-- Decidability of `IsSandwichedPos p j` over any alphabet with decidable equality. -/
instance instDecidableIsSandwichedPos {α : Type*} [DecidableEq α] (p : List α) (j : ℕ) :
    Decidable (IsSandwichedPos p j) :=
  if h : j + 2 < p.length then
    if h1 : p[j]'(by omega) = p[j + 2]'h ∧ p[j]'(by omega) ≠ p[j + 1]'(by omega) then
      isTrue ⟨h, h1⟩
    else isFalse (fun ⟨_, h2⟩ ↦ h1 h2)
  else isFalse (fun ⟨h', _⟩ ↦ h h')

/-- A sock sequence has a sandwiched sock if and only if it contains consecutive `aba`. -/
theorem exists_isSandwichedPos_iff {α : Type*} [DecidableEq α] {p : List α} :
    (∃ j, IsSandwichedPos p j) ↔ ContainsConsSockPattern p patAba := by
  rw [containsConsSockPattern_patAba_iff]; exact exists_congr fun j ↦ Iff.rfl

/-- Index `j` of the *premier sandwiched sock* (specifically `j + 1` is the first sandwiched
position from left to right, i.e., minimal `j` with `p[j] = p[j+2]` and `p[j] ≠ p[j+1]`), or
`none` if `p` has no sandwiched sock. -/
@[expose] def premierSandwichedIdx? {α : Type*} [DecidableEq α] (p : List α) : Option ℕ :=
  (List.range p.length).find? fun j ↦ decide (IsSandwichedPos p j)

theorem premierSandwichedIdx?_eq_some_iff {α : Type*} [DecidableEq α]
    {p : List α} {j : ℕ} :
    premierSandwichedIdx? p = some j ↔
      IsSandwichedPos p j ∧ ∀ i < j, ¬ IsSandwichedPos p i := by
  rw [premierSandwichedIdx?, List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hj, us, vs, hrange, hmem_u⟩
    have hj_lt : j < p.length := List.mem_range.1 (by rw [hrange]; simp)
    refine ⟨hj, fun i hij hi ↦ ?_⟩
    have hlen_u : us.length = j := by
      have hlen_r := congrArg List.length hrange
      simp only [List.length_range, List.length_append, List.length_cons] at hlen_r
      have hlen_lt : us.length < p.length := by omega
      have hj_eq : (List.range p.length)[us.length]'(by simpa using hlen_lt) = j := by
        have h1 := congrArg (fun l ↦ l[us.length]?) hrange
        have h2 : (us ++ j :: vs)[us.length]? = some j := by
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
        rw [← h1, List.getElem?_eq_getElem (by simpa using hlen_lt)] at h2
        simpa using h2
      simpa [List.getElem_range] using hj_eq
    have hi_in_u : i ∈ us := by
      have hu_eq : us = List.range j := by
        have htake := congrArg (List.take us.length) hrange
        rw [List.take_left, List.take_range, hlen_u, Nat.min_eq_left hj_lt.le] at htake
        exact htake.symm
      rw [hu_eq]; exact List.mem_range.2 hij
    exact hmem_u i hi_in_u hi
  · rintro ⟨hj, hmin⟩
    have hj_len : j + 2 < p.length := hj.1
    refine ⟨hj, List.range j, List.drop (j + 1) (List.range p.length), ?_, fun i hi ↦ ?_⟩
    · have hsplit := (List.take_append_drop (j + 1) (List.range p.length)).symm
      have htake : (List.range p.length).take (j + 1) = List.range j ++ [j] := by
        rw [List.take_range, Nat.min_eq_left (by omega), List.range_succ]
      simpa [htake, List.append_assoc] using hsplit
    · exact hmin i (List.mem_range.1 hi)

theorem premierSandwichedIdx?_eq_none_iff {α : Type*} [DecidableEq α] {p : List α} :
    premierSandwichedIdx? p = none ↔ ∀ j, ¬ IsSandwichedPos p j := by
  rw [premierSandwichedIdx?, List.find?_eq_none]
  simp only [List.mem_range, decide_eq_true_eq]
  exact ⟨fun h j ⟨hj_len, h1, h2⟩ ↦ h j (by omega) ⟨hj_len, h1, h2⟩, fun h j _ ↦ h j⟩

/-- One step of the sandwich elimination algorithm: if `p` has premier sandwiched index `j`
(meaning `p[j+1]` is the premier sandwiched sock), remove `p[j+1]` from `p` and emit `p[j+1]`.
Returns `(sandwichSet, reducedSeq)` as `(List α × List α)`. -/
@[expose] def sandwichRun {α : Type*} [DecidableEq α] : List α → List α × List α
  | p =>
    match h : premierSandwichedIdx? p with
    | none => ([], p)
    | some j =>
      have hj : j + 2 < p.length := (premierSandwichedIdx?_eq_some_iff.1 h).1.1
      have hlen : (p.eraseIdx (j + 1)).length < p.length := by
        rw [List.length_eraseIdx_of_lt (by omega)]; omega
      let res := sandwichRun (p.eraseIdx (j + 1))
      (p[j + 1]'(by omega) :: res.1, res.2)
termination_by p => p.length

/-- When `p` has no sandwiched position, `sandwichRun p` returns `([], p)`. -/
theorem sandwichRun_none {α : Type*} [DecidableEq α] {p : List α}
    (h : premierSandwichedIdx? p = none) :
    sandwichRun p = ([], p) := by
  rw [sandwichRun.eq_1]; split
  · rfl
  · next j' hj' => rw [h] at hj'; exact absurd hj' (by simp)

/-- Step unfolding of `sandwichRun p` when `premierSandwichedIdx? p = some j`. -/
theorem sandwichRun_some {α : Type*} [DecidableEq α] {p : List α} {j : ℕ}
    (h : premierSandwichedIdx? p = some j) :
    sandwichRun p =
      (p[j + 1]'(by have := (premierSandwichedIdx?_eq_some_iff.1 h).1.1; omega) ::
        (sandwichRun (p.eraseIdx (j + 1))).1,
      (sandwichRun (p.eraseIdx (j + 1))).2) := by
  rw [sandwichRun.eq_1]; split
  · next hnone => rw [h] at hnone; exact absurd hnone (by simp)
  · next j' hj' => rw [h] at hj'; obtain rfl := Option.some.inj hj'; rfl

@[simp, grind =]
theorem sandwichRun_nil {α : Type*} [DecidableEq α] : sandwichRun ([] : List α) = ([], []) := by
  refine sandwichRun_none ?_
  rw [premierSandwichedIdx?_eq_none_iff]
  intro j ⟨hj, _⟩
  simp at hj

/-- The reduced sequence `p' = (sandwichRun p).2` contains no sandwiched sock (no consecutive
`aba` pattern). -/
theorem not_containsConsSockPattern_sandwichRun_snd {α : Type*} [DecidableEq α] (p : List α) :
    ¬ ContainsConsSockPattern (sandwichRun p).2 patAba := by
  have haux : ∀ n : ℕ, ∀ p : List α, p.length = n →
      ¬ ContainsConsSockPattern (sandwichRun p).2 patAba := by
    intro n
    refine Nat.strong_induction_on n fun n ih p hp ↦ ?_
    cases h : premierSandwichedIdx? p with
    | none =>
      rw [sandwichRun_none h, ← exists_isSandwichedPos_iff]
      rintro ⟨j, hj⟩
      exact (premierSandwichedIdx?_eq_none_iff.1 h) j hj
    | some j =>
      have hj : j + 2 < p.length := (premierSandwichedIdx?_eq_some_iff.1 h).1.1
      have hlen : (p.eraseIdx (j + 1)).length < n := by
        rw [List.length_eraseIdx_of_lt (by omega), hp]
        omega
      rw [sandwichRun_some h]
      exact ih _ hlen _ rfl
  exact haux p.length p rfl

/-- The sandwich sequence `(sandwichRun p).1` and reduced sequence `(sandwichRun p).2` partition
the socks of `p`. -/
theorem sandwichRun_perm {α : Type*} [DecidableEq α] (p : List α) :
    (sandwichRun p).1 ++ (sandwichRun p).2 ~ p := by
  have haux : ∀ n : ℕ, ∀ p : List α, p.length = n →
      (sandwichRun p).1 ++ (sandwichRun p).2 ~ p := by
    intro n
    refine Nat.strong_induction_on n fun n ih p hp ↦ ?_
    cases h : premierSandwichedIdx? p with
    | none => rw [sandwichRun_none h]; simp
    | some j =>
      have hj : j + 2 < p.length := (premierSandwichedIdx?_eq_some_iff.1 h).1.1
      have hlen : (p.eraseIdx (j + 1)).length < n := by
        rw [List.length_eraseIdx_of_lt (by omega), hp]
        omega
      have hsub := ih _ hlen (p.eraseIdx (j + 1)) rfl
      have herase : p[j + 1]'(by omega) :: p.eraseIdx (j + 1) ~ p := by
        have hsplit : p.take (j + 1) ++ p[j + 1]'(by omega) :: p.drop (j + 2) = p := by
          have h1 := List.take_succ_eq_append_getElem (by omega : j + 1 < p.length)
          have h2 := List.take_append_drop (j + 2) p
          rw [h1, List.append_assoc] at h2
          simp
        have herase_eq : p.eraseIdx (j + 1) = p.take (j + 1) ++ p.drop (j + 2) := by
          rw [List.eraseIdx_eq_take_drop_succ]
        rw [herase_eq]
        refine List.perm_middle.symm.trans ?_
        rw [hsplit]
      rw [sandwichRun_some h]
      exact (List.Perm.cons _ hsub).trans herase
  exact haux p.length p rfl

/-- Equivariance of `sandwichRun` under maps injective on the socks of `p`. -/
theorem sandwichRun_map_of_injOn {α α' : Type*} [DecidableEq α] [DecidableEq α']
    {f : α → α'} {p : List α} (hf : Set.InjOn f {x | x ∈ p}) :
    sandwichRun (p.map f) = ((sandwichRun p).1.map f, (sandwichRun p).2.map f) := by
  have haux : ∀ n : ℕ, ∀ p : List α, p.length = n → Set.InjOn f {x | x ∈ p} →
      sandwichRun (p.map f) = ((sandwichRun p).1.map f, (sandwichRun p).2.map f) := by
    intro n
    refine Nat.strong_induction_on n fun n ih p hp hfp ↦ ?_
    cases h : premierSandwichedIdx? p with
    | none =>
      have hnone : premierSandwichedIdx? (p.map f) = none := by
        rw [premierSandwichedIdx?_eq_none_iff]
        rintro j ⟨hj, h1, h2⟩
        simp only [List.length_map] at hj
        simp only [List.getElem_map] at h1 h2
        have h1' : p[j]'(by omega) = p[j + 2]'hj :=
          hfp (List.getElem_mem _) (List.getElem_mem _) h1
        have h2' : p[j]'(by omega) ≠ p[j + 1]'(by omega) := fun h' ↦ h2 (congrArg f h')
        exact (premierSandwichedIdx?_eq_none_iff.1 h) j ⟨hj, h1', h2'⟩
      rw [sandwichRun_none hnone, sandwichRun_none h]
      rfl
    | some j =>
      have hj : j + 2 < p.length := (premierSandwichedIdx?_eq_some_iff.1 h).1.1
      have hsome : premierSandwichedIdx? (p.map f) = some j := by
        rw [premierSandwichedIdx?_eq_some_iff]
        obtain ⟨hj_len, h1, h2⟩ := (premierSandwichedIdx?_eq_some_iff.1 h).1
        have hmin := (premierSandwichedIdx?_eq_some_iff.1 h).2
        refine ⟨⟨by simp; omega, by simpa using congrArg f h1,
            fun h' ↦ by
              simp only [List.getElem_map] at h'
              exact h2 (hfp (List.getElem_mem _) (List.getElem_mem _) h')⟩,
          fun i hij ⟨hi_len, hi1, hi2⟩ ↦ ?_⟩
        simp only [List.length_map] at hi_len
        simp only [List.getElem_map] at hi1 hi2
        exact hmin i hij ⟨hi_len, hfp (List.getElem_mem _) (List.getElem_mem _) hi1,
          fun h' ↦ hi2 (congrArg f h')⟩
      have hlen : (p.eraseIdx (j + 1)).length < n := by
        rw [List.length_eraseIdx_of_lt (by omega), hp]
        omega
      have hsub : ∀ x ∈ p.eraseIdx (j + 1), x ∈ p := fun x hx ↦
        List.mem_of_mem_eraseIdx hx
      have hrec := ih _ hlen (p.eraseIdx (j + 1)) rfl (hfp.mono fun _ hx ↦ hsub _ hx)
      rw [sandwichRun_some hsome, sandwichRun_some h, List.eraseIdx_map, hrec]
      simp
  exact haux p.length p rfl hf

private def forbConsAba {α : Type*} [DecidableEq α] (s : List α) : Bool :=
  containsConsSockPatternBool s patAba

private lemma forbConsAba_eq_true_iff {α : Type*} [DecidableEq α] {s : List α} :
    forbConsAba s = true ↔ ContainsConsSockPattern s patAba := by
  simp [forbConsAba]

private lemma forbConsAba_eq_false_iff {α : Type*} [DecidableEq α] {s : List α} :
    forbConsAba s = false ↔ ¬ ContainsConsSockPattern s patAba := by
  simp [forbConsAba, Bool.eq_false_iff]

/-- Stack invariant connecting `stackSortStep forbConsAba` on an arbitrary stack avoiding
consecutive `aba` to `sandwichRun (stack.reverse ++ inp)`. -/
private lemma stackSortStep_forbConsAba_invariant {α : Type*} [DecidableEq α]
    (inp stack out : List α) (hstack : ¬ ContainsConsSockPattern stack patAba) :
    stackSortStep forbConsAba inp stack out =
      out ++ (sandwichRun (stack.reverse ++ inp)).1 ++
        (sandwichRun (stack.reverse ++ inp)).2.reverse := by
  fun_induction stackSortStep forbConsAba inp stack out with
  | case1 stack out =>
    have hrev : ¬ ContainsConsSockPattern stack.reverse patAba := by
      simpa [containsConsSockPattern_reverse_iff] using hstack
    have hnone : premierSandwichedIdx? stack.reverse = none := by
      rw [premierSandwichedIdx?_eq_none_iff]
      rintro j hj
      exact hrev (exists_isSandwichedPos_iff.1 ⟨j, hj⟩)
    rw [List.append_nil, sandwichRun_none hnone]
    simp
  | case2 x xs out ih =>
    have hsing : ¬ ContainsConsSockPattern [x] patAba := by
      rw [containsConsSockPattern_patAba_iff]
      rintro ⟨i, hi, _⟩
      simp at hi
    simpa using ih hsing
  | case3 x xs t ts out h ih =>
    have hcons : ContainsConsSockPattern (x :: t :: ts) patAba := forbConsAba_eq_true_iff.1 h
    have hts : ¬ ContainsConsSockPattern ts patAba := fun hc ↦
      hstack (hc.mono (List.infix_cons (List.infix_refl ts)))
    obtain ⟨i, hi, hik, hij⟩ := containsConsSockPattern_patAba_iff.1 hcons
    have hi_zero : i = 0 := by
      by_contra hne
      refine hstack (containsConsSockPattern_patAba_iff.2 ⟨i - 1, by simp at hi ⊢; omega, ?_, ?_⟩)
      · cases i with | zero => omega | succ i' => simpa [Nat.add_assoc] using hik
      · cases i with | zero => omega | succ i' => simpa using hij
    subst hi_zero
    cases ts with
    | nil => simp at hi
    | cons u us =>
      have hxu : x = u := by simpa using hik
      have hxt : x ≠ t := by simpa using hij
      let w := (t :: u :: us).reverse ++ x :: xs
      have hw_len : w.length = us.length + 3 + xs.length := by simp [w, List.length_reverse]; omega
      have hw_eq : w = us.reverse ++ u :: t :: x :: xs := by
        simp [w, List.reverse_cons, List.append_assoc]
      have hj_pos : IsSandwichedPos w us.length := by
        refine ⟨by omega, ?_, ?_⟩
        · have h0 : w[us.length]'(by omega) = u := by simp [hw_eq, List.getElem_append_right]
          have h2 : w[us.length + 2]'(by omega) = x := by simp [hw_eq, List.getElem_append_right]
          rw [h0, h2, hxu]
        · have h0 : w[us.length]'(by omega) = u := by simp [hw_eq, List.getElem_append_right]
          have h1 : w[us.length + 1]'(by omega) = t := by simp [hw_eq, List.getElem_append_right]
          rw [h0, h1, hxu.symm]; exact hxt
      have hj_min : ∀ k < us.length, ¬ IsSandwichedPos w k := by
        intro k hk ⟨hk_len, hk1, hk2⟩
        have hrev_len : (t :: u :: us).reverse.length = us.length + 2 := by simp
        have hrev_not : ¬ ContainsConsSockPattern (t :: u :: us).reverse patAba := by
          rwa [containsConsSockPattern_reverse_iff, patAba_reverse]
        refine hrev_not (containsConsSockPattern_patAba_iff.2 ⟨k, by omega, ?_, ?_⟩)
        · dsimp only [w] at hk1
          rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hk1
        · dsimp only [w] at hk2
          rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hk2
      have hprem : premierSandwichedIdx? w = some us.length :=
        premierSandwichedIdx?_eq_some_iff.2 ⟨hj_pos, hj_min⟩
      have hw_idx : w[us.length + 1]'(by omega) = t := by simp [hw_eq, List.getElem_append_right]
      have hw_erase : w.eraseIdx (us.length + 1) = (u :: us).reverse ++ x :: xs := by
        have hw_split : w = (us.reverse ++ [u]) ++ [t] ++ (x :: xs) := by simp [hw_eq]
        rw [hw_split, List.append_assoc, List.eraseIdx_append_of_length_le (by simp),
          show us.length + 1 - (us.reverse ++ [u]).length = 0 by simp, List.eraseIdx_zero]
        simp [List.reverse_cons, List.append_assoc]
      have hsand : sandwichRun w = (t :: (sandwichRun ((u :: us).reverse ++ x :: xs)).1,
          (sandwichRun ((u :: us).reverse ++ x :: xs)).2) := by
        rw [sandwichRun_some hprem, hw_idx, hw_erase]
      change stackSortStep forbConsAba (x :: xs) (u :: us) (out ++ [t]) =
        out ++ (sandwichRun w).1 ++ (sandwichRun w).2.reverse
      rw [ih hts, hsand]; simp [List.append_assoc]
  | case4 x xs t ts out h ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      ih (forbConsAba_eq_false_iff.1 (Bool.eq_false_iff.2 h))

/-- Sandwich decomposition formula for $\phi_{\overline{aba}}$: if `Q = (sandwichRun p).1` is the
sandwich sequence `η₁ η₂ ... η_k` (in order of elimination, matching order of appearance in `p`)
and `p' = (sandwichRun p).2` is the remaining sandwich-free subsequence, then
$$\phi_{\overline{aba}}(p) = \eta_1 \eta_2 \cdots \eta_k \mathrm{rev}(p').$$ -/
theorem phiConsAba_eq_sandwich_append_reverse {α : Type*} [DecidableEq α] (p : List α) :
    phiConsAba p = (sandwichRun p).1 ++ (sandwichRun p).2.reverse := by
  have h := stackSortStep_forbConsAba_invariant p [] []
    (by rw [containsConsSockPattern_patAba_iff]; rintro ⟨i, hi, _⟩; simp at hi)
  change stackSortStep forbConsAba p [] [] = (sandwichRun p).1 ++ (sandwichRun p).2.reverse
  simpa using h

/-- The three-sock pattern `baa` (`[1, 0, 0]`, two equal socks followed by a distinct sock on top;
equivalently `aab` read from bottom to top of the stack). -/
@[expose] def patBaa : List ℕ := [1, 0, 0]

theorem patBaa_def : patBaa = [1, 0, 0] := rfl

/-- Stack-sorting map $\phi_{\{aba, baa\}}$ avoiding `aba` and `baa` read from top to bottom
(equivalently avoiding `aba` and `aab` when patterns are read from bottom to top of the stack). -/
@[expose] def phiAbaBaa {α : Type*} [DecidableEq α] (p : List α) : List α :=
  phiMultiPattern [patAba, patBaa] p

theorem phiAbaBaa_def {α : Type*} [DecidableEq α] (p : List α) :
    phiAbaBaa p = phiMultiPattern [patAba, patBaa] p := rfl

/-- `phiAbaBaa` permutes its input sequence. -/
theorem phiAbaBaa_perm {α : Type*} [DecidableEq α] (p : List α) : phiAbaBaa p ~ p :=
  phiMultiPattern_perm _ p

@[simp, grind =]
theorem length_phiAbaBaa {α : Type*} [DecidableEq α] (p : List α) :
    (phiAbaBaa p).length = p.length :=
  (phiAbaBaa_perm p).length_eq

@[simp, grind =]
theorem phiAbaBaa_map_of_injOn {α α' : Type*} [DecidableEq α] [DecidableEq α']
    {f : α → α'} {p : List α} (hf : Set.InjOn f {x | x ∈ p}) :
    phiAbaBaa (p.map f) = (phiAbaBaa p).map f :=
  phiMultiPattern_map_of_injOn [patAba, patBaa] hf

@[simp, grind =]
theorem standardize_phiAbaBaa_standardize {α : Type*} [DecidableEq α] (p : List α) :
    standardize (phiAbaBaa (standardize p)) = standardize (phiAbaBaa p) :=
  standardize_phiMultiPattern_standardize [patAba, patBaa] p

/-- Well-definedness of `phiAbaBaa` on `OrderIsoSock` equivalence classes. -/
theorem OrderIsoSock.phiAbaBaa {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List α} {q : List β} (h : OrderIsoSock p q) :
    OrderIsoSock (phiAbaBaa p) (phiAbaBaa q) := by
  rw [orderIsoSock_def, ← standardize_phiAbaBaa_standardize p,
    ← standardize_phiAbaBaa_standardize q, orderIsoSock_def.1 h]

end Papers.arxiv_2408_05377

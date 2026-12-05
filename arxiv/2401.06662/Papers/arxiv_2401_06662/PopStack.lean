module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v2), https://arxiv.org/abs/2401.06662v2,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.Defs
public import PaperLib.Combinatorics.Permutation.PopStackSorting.Basic

/-!
# Pop Stack Sorting and Layered Words

Formalization of pop-stack sorting and tortoise pop-stack sorting for words, permutations, and
inversion sequences.

## Main declarations

- **Layered words and maximal decreasing runs**: `wordLayers`, `IsLayeredWord`, uniqueness and
  maximality properties, plus concrete witnesses `exampleLayeredWord` and `exampleLayeredPerm`.
- **Pop-stack sorting**: `popStackSortState`, `popStackSortAlg`, `PopStackStep`,
  `IsPopStackSortableWord`, `isPopStackSortableWord_iff_avoids`,
  `isLayeredWord_iff_avoids`, `invSeq_isPopStackSortableWord_iff`,
  `filter_isPopStackSortableWord_inversionSeqs`, `canonicalInvSeq_isPopStackSortableWord_iff`,
  `filter_isPopStackSortableWord_canonicalInvSeqs`.
- **Tortoise pop-stack sorting**: `TortoisePopStackStep`, `IsTortoisePopStackSortableWord`,
  `isTortoisePopStackSortableWord_iff_avoids`, `invSeq_isTortoisePopStackSortableWord_iff`,
  `filter_isTortoisePopStackSortableWord_inversionSeqs`,
  `canonicalInvSeq_isTortoisePopStackSortableWord_iff`,
  `filter_isTortoisePopStackSortableWord_canonicalInvSeqs`, `TortoiseNodupPopStackStep`,
  `IsTortoiseNodupPopStackSortableWord`,
  `isTortoiseNodupPopStackSortableWord_iff_isTortoisePopStackSortableWord`,
  `isTortoiseNodupPopStackSortableWord_iff_avoids`.
- **Canonical pop-stack sorting bridges**: `wordLayers_eq_decreasingRuns_of_nodup`,
  `popStackSortAlg_eq_list_popStackSort_of_nodup`, `popStackSortAlg_ofFn_eq`,
  `isPopStackSortableWord_ofFn_iff_isPopStackSortable`,
  `perm_isPopStackSortable_one_iff_avoids`, `popStackSortAlg_ne_list_popStackSort_witness`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v2):
- Section 3, lines 251–277 (Algorithm 2): `popStackSortState`, `popStackSortAlg`,
  `popStackSortAlg_eq_flatMap_reverse`.
- Section 3, lines 284–339 (Theorem 3.1, Figure 1, Corollary 3.2): `PopStackStep`,
  `IsPopStackSortableWord`, `isPopStackSortableWord_iff_avoids`,
  `invSeq_isPopStackSortableWord_iff`, `filter_isPopStackSortableWord_inversionSeqs`,
  `canonicalInvSeq_isPopStackSortableWord_iff`, `filter_isPopStackSortableWord_canonicalInvSeqs`.
- Section 3, lines 341–402 (Figure 2, Definition 3.3, Proposition 3.4): `wordLayers`,
  `IsLayeredWord`, `exampleLayeredWord`, `exampleLayeredPerm`, `isLayeredWord_iff_avoids`.
- Section 3, lines 438–442 (Proposition 3.8): `TortoisePopStackStep`,
  `IsTortoisePopStackSortableWord`, `isTortoisePopStackSortableWord_iff_avoids`,
  `invSeq_isTortoisePopStackSortableWord_iff`,
  `filter_isTortoisePopStackSortableWord_inversionSeqs`,
  `canonicalInvSeq_isTortoisePopStackSortableWord_iff`,
  `filter_isTortoisePopStackSortableWord_canonicalInvSeqs`, `TortoiseNodupPopStackStep`,
  `IsTortoiseNodupPopStackSortableWord`,
  `isTortoiseNodupPopStackSortableWord_iff_isTortoisePopStackSortableWord`,
  `isTortoiseNodupPopStackSortableWord_iff_avoids`.

## Formalization Notes

None.
-/

@[expose] public section

set_option linter.style.longFile 1700

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Maximal weakly decreasing runs (`wordLayers`) and layered words -/

/-- Decompose a word `w : List α` into its maximal-length nonempty contiguous weakly decreasing
runs (breaking at strict ascents `x < y`). -/
def wordLayers {α : Type*} [LinearOrder α] : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest =>
    match wordLayers (b :: rest) with
    | [] => [[a]]
    | r :: rs => if b ≤ a then (a :: r) :: rs else [a] :: r :: rs

@[simp, grind =] theorem wordLayers_nil {α : Type*} [LinearOrder α] :
    wordLayers ([] : List α) = [] := rfl

@[simp, grind =] theorem wordLayers_singleton {α : Type*} [LinearOrder α] (a : α) :
    wordLayers [a] = [[a]] := rfl

private lemma wordLayers_ne_nil_of_ne_nil {α : Type*} [LinearOrder α] {w : List α} (hw : w ≠ []) :
    wordLayers w ≠ [] := by
  match w with
  | [] => exact absurd rfl hw
  | [a] => simp
  | a :: b :: rest =>
    dsimp only [wordLayers]
    cases wordLayers (b :: rest) with
    | nil => simp
    | cons r rs => split_ifs <;> simp

theorem wordLayers_cons_cons {α : Type*} [LinearOrder α] (a b : α) (rest : List α) :
    ∃ r rs, wordLayers (b :: rest) = r :: rs ∧
      wordLayers (a :: b :: rest) =
        if b ≤ a then (a :: r) :: rs else [a] :: r :: rs := by
  cases h : wordLayers (b :: rest) with
  | nil => exact absurd h (wordLayers_ne_nil_of_ne_nil (by simp))
  | cons r rs => exact ⟨r, rs, rfl, by conv_lhs => rw [wordLayers, h]⟩

private lemma wordLayers_cons_head_eq {α : Type*} [LinearOrder α] (a : α) (rest : List α) :
    ∃ r rs, wordLayers (a :: rest) = r :: rs ∧ r.head? = some a := by
  induction rest generalizing a with
  | nil => exact ⟨[a], [], rfl, rfl⟩
  | cons b r ih =>
    obtain ⟨r₀, rs₀, hbr, _⟩ := ih b
    obtain ⟨r₁, rs₁, hbr₁, hcons⟩ := wordLayers_cons_cons a b r
    rw [hbr] at hbr₁; cases hbr₁; rw [hcons]; split_ifs
    · exact ⟨a :: r₀, rs₀, rfl, rfl⟩
    · exact ⟨[a], r₀ :: rs₀, rfl, rfl⟩

@[simp, grind =] theorem wordLayers_eq_nil_iff {α : Type*} [LinearOrder α] {w : List α} :
    wordLayers w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons a rest => obtain ⟨r, rs, h, _⟩ := wordLayers_cons_head_eq a rest; simp [h]

@[simp, grind =] theorem wordLayers_flatten {α : Type*} [LinearOrder α] (w : List α) :
    (wordLayers w).flatten = w := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    obtain ⟨r, rs, hbr, hcons⟩ := wordLayers_cons_cons a b rest
    have ih := wordLayers_flatten (b :: rest)
    rw [hbr, List.flatten_cons] at ih
    rw [hcons]; split_ifs <;> simp [ih]

theorem mem_wordLayers_nonempty {α : Type*} [LinearOrder α] {w τ : List α}
    (h : τ ∈ wordLayers w) : τ ≠ [] := by
  match w with
  | [] => simp at h
  | [a] => simp only [wordLayers_singleton, List.mem_singleton] at h; simp [h]
  | a :: b :: rest =>
    obtain ⟨r, rs, hbr, hcons⟩ := wordLayers_cons_cons a b rest
    have ih := fun σ hσ ↦ mem_wordLayers_nonempty (w := b :: rest) (τ := σ) (hbr ▸ hσ)
    rw [hcons] at h; split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h'
      · simp
      · exact ih τ (List.mem_cons_of_mem _ h')
    · rcases List.mem_cons.mp h with rfl | h'
      · simp
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact ih τ List.mem_cons_self
        · exact ih τ (List.mem_cons_of_mem _ h'')

theorem mem_wordLayers_pairwise_ge {α : Type*} [LinearOrder α] {w τ : List α}
    (h : τ ∈ wordLayers w) : τ.Pairwise (· ≥ ·) := by
  match w with
  | [] => simp at h
  | [a] =>
    simp only [wordLayers_singleton, List.mem_singleton] at h; subst h
    exact List.pairwise_singleton _ a
  | a :: b :: rest =>
    obtain ⟨r, rs, hbr, hcons⟩ := wordLayers_cons_cons a b rest
    have ih := fun σ hσ ↦ mem_wordLayers_pairwise_ge (w := b :: rest) (τ := σ) (hbr ▸ hσ)
    rw [hcons] at h; split_ifs at h with hba
    · rcases List.mem_cons.mp h with rfl | h'
      · obtain ⟨r', rs', hbr', hhd⟩ := wordLayers_cons_head_eq b rest
        rw [hbr] at hbr'; cases hbr'
        have hr_pw := ih r List.mem_cons_self
        cases r with
        | nil => simp at hhd
        | cons b' t =>
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hr_pw⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hba
          · exact ((List.pairwise_cons.mp hr_pw).1 x hx').trans hba
      · exact ih τ (List.mem_cons_of_mem _ h')
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.pairwise_singleton _ a
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact ih τ List.mem_cons_self
        · exact ih τ (List.mem_cons_of_mem _ h'')

theorem wordLayers_isChain_last_lt_head {α : Type*} [LinearOrder α] (w : List α) :
    (wordLayers w).IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y := by
  match w with
  | [] => simp
  | [a] => simp
  | a :: b :: rest =>
    obtain ⟨r, rs, hbr, hcons⟩ := wordLayers_cons_cons a b rest
    have ih := wordLayers_isChain_last_lt_head (b :: rest)
    rw [hbr] at ih
    obtain ⟨r', rs', hbr', hhd⟩ := wordLayers_cons_head_eq b rest
    rw [hbr] at hbr'; cases hbr'
    have hr_ne : r ≠ [] := mem_wordLayers_nonempty (hbr ▸ List.mem_cons_self)
    rw [hcons]; split_ifs with hba
    · cases rs with
      | nil => simp
      | cons τ₂ L' =>
        rw [List.isChain_cons_cons] at ih ⊢
        refine ⟨fun x hx y hy ↦ ?_, ih.2⟩
        cases r with
        | nil => exact absurd rfl hr_ne
        | cons b' t => exact ih.1 x (by simpa [List.getLast?_cons] using hx) y hy
    · rw [List.isChain_cons_cons]
      refine ⟨fun x hx y hy ↦ ?_, ih⟩
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      rw [hhd, Option.mem_def, Option.some.injEq] at hy
      subst hx hy; exact lt_of_not_ge hba

private lemma wordLayers_of_pairwise_ge {α : Type*} [LinearOrder α] {τ : List α}
    (hne : τ ≠ []) (hpw : τ.Pairwise (· ≥ ·)) : wordLayers τ = [τ] := by
  induction τ with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have hba : b ≤ a := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      obtain ⟨r₀, rs₀, hbr, hcons⟩ := wordLayers_cons_cons a b r
      rw [ih (by simp) (List.pairwise_cons.mp hpw).2] at hbr; cases hbr
      rw [hcons, ite_eq_left_iff.mpr fun h ↦ absurd hba h]

private lemma wordLayers_append_of_last_lt_head {α : Type*} [LinearOrder α] {τ u : List α}
    (hne : τ ≠ []) (hpw : τ.Pairwise (· ≥ ·))
    (hbrk : ∀ x ∈ τ.getLast?, ∀ y ∈ u.head?, x < y) :
    wordLayers (τ ++ u) = τ :: wordLayers u := by
  cases u with
  | nil => rw [List.append_nil, wordLayers_nil]; exact wordLayers_of_pairwise_ge hne hpw
  | cons b r =>
    induction τ with
    | nil => exact absurd rfl hne
    | cons a t ih =>
      cases t with
      | nil =>
        have hab : a < b := hbrk a rfl b rfl
        obtain ⟨r₀, rs₀, hbr, hcons⟩ := wordLayers_cons_cons a b r
        rw [List.singleton_append, hcons,
          ite_eq_right_iff.mpr (fun h ↦ absurd hab (not_lt_of_ge h)), ← hbr]
      | cons a₂ t₂ =>
        have haa : a₂ ≤ a := (List.pairwise_cons.mp hpw).1 a₂ List.mem_cons_self
        have ih' := ih (by simp) (List.pairwise_cons.mp hpw).2 fun x hx y hy ↦
          hbrk x (by simpa [List.getLast?_cons] using hx) y hy
        obtain ⟨r₀, rs₀, hbr, hcons⟩ := wordLayers_cons_cons a a₂ (t₂ ++ b :: r)
        rw [show a₂ :: (t₂ ++ b :: r) = (a₂ :: t₂) ++ b :: r by rfl, ih'] at hbr
        cases hbr; simp [hcons, haa]

theorem wordLayers_eq_of_decomp {α : Type*} [LinearOrder α] {L : List (List α)} {w : List α}
    (hflat : L.flatten = w) (hruns : ∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·))
    (hmax : L.IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) :
    L = wordLayers w := by
  induction L generalizing w with
  | nil => subst hflat; simp
  | cons τ L' ih =>
    subst hflat
    obtain ⟨hτ_ne, hτ_pw⟩ := hruns τ List.mem_cons_self
    cases L' with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact (wordLayers_of_pairwise_ge hτ_ne hτ_pw).symm
    | cons τ' L'' =>
      rw [List.isChain_cons_cons] at hmax
      obtain ⟨hτ'_ne, _⟩ := hruns τ' (List.mem_cons_of_mem _ List.mem_cons_self)
      have hbrk : ∀ x ∈ τ.getLast?, ∀ y ∈ (τ' :: L'').flatten.head?, x < y := by
        cases hτ' : τ' with
        | nil => exact absurd hτ' hτ'_ne
        | cons b tb =>
          intro x hx y hy
          simp only [List.flatten_cons, List.cons_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hy
          subst hy
          exact hmax.1 x hx b (by simp [hτ'])
      rw [List.flatten_cons, wordLayers_append_of_last_lt_head hτ_ne hτ_pw hbrk]
      congr 1; exact ih rfl (fun σ hσ ↦ hruns σ (List.mem_cons_of_mem _ hσ)) hmax.2

/-- A word `w` is layered when consecutive maximal weakly decreasing runs `τ₁, τ₂` in
`wordLayers w` satisfy `τ₁.head ≤ τ₂.getLast` (equivalently, every entry of `τ₁` is at most
every entry of `τ₂`). -/
def IsLayeredWord {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  (wordLayers w).IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y

theorem isLayeredWord_def {α : Type*} [LinearOrder α] (w : List α) :
    IsLayeredWord w ↔
      (wordLayers w).IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y :=
  Iff.rfl

@[simp, grind =] theorem isLayeredWord_iff {α : Type*} [LinearOrder α] {w : List α} :
    IsLayeredWord w ↔
      (wordLayers w).IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y :=
  Iff.rfl

theorem isLayeredWord_nil {α : Type*} [LinearOrder α] :
    IsLayeredWord ([] : List α) := by
  simp [IsLayeredWord]

theorem isLayeredWord_singleton {α : Type*} [LinearOrder α] (a : α) :
    IsLayeredWord [a] := by
  simp [IsLayeredWord]

theorem isLayeredWord_iff_exists_layers {α : Type*} [LinearOrder α] {w : List α} :
    IsLayeredWord w ↔
      ∃ L : List (List α), L.flatten = w ∧
        (∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·)) ∧
        L.IsChain fun τ₁ τ₂ ↦
          (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
          (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y) := by
  constructor
  · intro hw
    refine ⟨wordLayers w, wordLayers_flatten w,
      fun τ hτ ↦ ⟨mem_wordLayers_nonempty hτ, mem_wordLayers_pairwise_ge hτ⟩, ?_⟩
    have hmax := wordLayers_isChain_last_lt_head w
    rw [isLayeredWord_iff] at hw
    generalize wordLayers w = L at hw hmax
    induction L with
    | nil => simp
    | cons τ₁ L ih =>
      cases L with
      | nil => simp
      | cons τ₂ L' =>
        rw [List.isChain_cons_cons] at hw hmax ⊢
        exact ⟨⟨hmax.1, hw.1⟩, ih hw.2 hmax.2⟩
  · rintro ⟨L, hflat, hruns, hch⟩
    rw [isLayeredWord_iff, ← wordLayers_eq_of_decomp hflat hruns (hch.imp fun _ _ h ↦ h.1)]
    exact hch.imp fun _ _ h ↦ h.2

/-! ### 2. Deterministic pop-stack sorting algorithm -/

/-- State transition of the deterministic greedy pop-stack sorting loop over `(inp, s, out)`. -/
def popStackSortState {α : Type*} [LinearOrder α] :
    List α → List α → List α → List α × List α
  | [], s, out => (s, out)
  | x :: inp, [], out => popStackSortState inp [x] out
  | x :: inp, top :: rest, out =>
    if x ≤ top then popStackSortState inp (x :: top :: rest) out
    else popStackSortState inp [x] (out ++ top :: rest)

@[simp, grind =] theorem popStackSortState_nil {α : Type*} [LinearOrder α] (s out : List α) :
    popStackSortState ([] : List α) s out = (s, out) := rfl

theorem popStackSortState_cons_nil {α : Type*} [LinearOrder α] (x : α) (inp out : List α) :
    popStackSortState (x :: inp) [] out = popStackSortState inp [x] out := rfl

theorem popStackSortState_cons_cons {α : Type*} [LinearOrder α]
    (x top : α) (inp rest out : List α) :
    popStackSortState (x :: inp) (top :: rest) out =
      if x ≤ top then popStackSortState inp (x :: top :: rest) out
      else popStackSortState inp [x] (out ++ top :: rest) := rfl

/-- The deterministic optimal pop-stack sorting algorithm on words, flushing the remaining stack
at the end of the pass. -/
def popStackSortAlg {α : Type*} [LinearOrder α] (w : List α) : List α :=
  (popStackSortState w [] []).2 ++ (popStackSortState w [] []).1

theorem popStackSortAlg_def {α : Type*} [LinearOrder α] (w : List α) :
    popStackSortAlg w = (popStackSortState w [] []).2 ++ (popStackSortState w [] []).1 := rfl

@[simp, grind =] theorem popStackSortAlg_nil {α : Type*} [LinearOrder α] :
    popStackSortAlg ([] : List α) = [] := rfl

@[simp, grind =] theorem popStackSortAlg_singleton {α : Type*} [LinearOrder α] (a : α) :
    popStackSortAlg [a] = [a] := rfl

private lemma popStackSortState_eq_wordLayers {α : Type*} [LinearOrder α] :
    ∀ (inp : List α) (top : α) (srest out : List α),
      ∃ r rs, wordLayers (top :: inp) = r :: rs ∧
        (popStackSortState inp (top :: srest) out).2 ++
          (popStackSortState inp (top :: srest) out).1 =
          out ++ r.reverse ++ srest ++ rs.flatMap List.reverse
  | [], top, srest, out => ⟨[top], [], rfl, by simp⟩
  | b :: rest, top, srest, out => by
    obtain ⟨r₀, rs₀, hcons⟩ := wordLayers_cons_cons top b rest
    rw [popStackSortState_cons_cons]
    split_ifs with hbt
    · obtain ⟨r', rs', hbr, ih⟩ := popStackSortState_eq_wordLayers rest b (top :: srest) out
      rw [hbr] at hcons; rcases hcons with ⟨h₁, h₂⟩; injection h₁ with hr hrs; subst hr hrs
      exact ⟨top :: r', rs', by simpa [hbt] using h₂,
        by simpa [List.reverse_cons, List.append_assoc] using ih⟩
    · obtain ⟨r', rs', hbr, ih⟩ := popStackSortState_eq_wordLayers rest b [] (out ++ top :: srest)
      rw [hbr] at hcons; rcases hcons with ⟨h₁, h₂⟩; injection h₁ with hr hrs; subst hr hrs
      exact ⟨[top], r' :: rs', by simpa [hbt] using h₂, by simpa [List.append_assoc] using ih⟩

theorem popStackSortAlg_eq_flatMap_reverse {α : Type*} [LinearOrder α] (w : List α) :
    popStackSortAlg w = (wordLayers w).flatMap List.reverse := by
  cases w with
  | nil => rfl
  | cons a rest =>
    obtain ⟨r, rs, hw, heq⟩ := popStackSortState_eq_wordLayers rest a [] []
    rw [popStackSortAlg_def, popStackSortState_cons_nil, heq, hw]; simp

theorem popStackSortAlg_perm {α : Type*} [LinearOrder α] (w : List α) :
    (popStackSortAlg w).Perm w := by
  rw [popStackSortAlg_eq_flatMap_reverse]; conv_rhs => rw [← wordLayers_flatten w]
  induction wordLayers w with
  | nil => simp
  | cons τ L ih =>
    simp only [List.flatMap_cons, List.flatten_cons]
    exact (List.reverse_perm τ).append ih

@[simp, grind =] theorem length_popStackSortAlg {α : Type*} [LinearOrder α] (w : List α) :
    (popStackSortAlg w).length = w.length :=
  (popStackSortAlg_perm w).length_eq

@[simp, grind =] theorem mem_popStackSortAlg {α : Type*} [LinearOrder α] {w : List α} {x : α} :
    x ∈ popStackSortAlg w ↔ x ∈ w :=
  (popStackSortAlg_perm w).mem_iff

private lemma isSortedWord_flatMap_reverse_iff {α : Type*} [LinearOrder α] {L : List (List α)}
    (hruns : ∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·)) :
    IsSortedWord (L.flatMap List.reverse) ↔
      L.IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y := by
  induction L with
  | nil => simp
  | cons τ₁ L ih =>
    cases L with
    | nil =>
      obtain ⟨_, hpw⟩ := hruns τ₁ List.mem_cons_self
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.isChain_singleton,
        iff_true]
      exact List.pairwise_reverse.mpr hpw
    | cons τ₂ L' =>
      obtain ⟨h₁, hpw₁⟩ := hruns τ₁ List.mem_cons_self
      obtain ⟨h₂, hpw₂⟩ := hruns τ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ih' := ih fun σ hσ ↦ hruns σ (List.mem_cons_of_mem _ hσ)
      rw [List.flatMap_cons, isSortedWord_append_iff, List.isChain_cons_cons, ih']
      have hs₁ : IsSortedWord τ₁.reverse := List.pairwise_reverse.mpr hpw₁
      simp only [hs₁, true_and]
      rcases List.exists_cons_of_ne_nil h₁ with ⟨a₁, t₁, rfl⟩
      have ha₁_mem : a₁ ∈ (a₁ :: t₁).reverse := by simp
      have ha₁_ge : ∀ x ∈ (a₁ :: t₁).reverse, x ≤ a₁ := fun x hx ↦ by
        rw [List.mem_reverse, List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw₁).1 x hxt
      have hτ₂_rev_ne : τ₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h₂
      have hb₂_mem : τ₂.getLast h₂ ∈ τ₂.reverse := List.mem_reverse.mpr (List.getLast_mem h₂)
      have hgetLast_eq : τ₂.getLast? = some (τ₂.getLast h₂) := List.getLast?_eq_some_getLast h₂
      constructor
      · rintro ⟨hsort_tail, hcross⟩
        refine ⟨fun x hx y hy ↦ ?_, hsort_tail⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        rw [hgetLast_eq, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact hcross a₁ ha₁_mem (τ₂.getLast h₂)
          (List.mem_flatMap.mpr ⟨τ₂, List.mem_cons_self, hb₂_mem⟩)
      · rintro ⟨hhead_last, hsort_tail⟩
        have hsort_tail' : IsSortedWord (List.flatMap List.reverse (τ₂ :: L')) :=
          ih'.mpr hsort_tail
        refine ⟨hsort_tail, fun x hx y hy ↦ ?_⟩
        have ha₁_le_b₂ : a₁ ≤ τ₂.getLast h₂ := hhead_last a₁ rfl (τ₂.getLast h₂) hgetLast_eq
        rcases List.exists_cons_of_ne_nil (by simp [hτ₂_rev_ne] :
            (τ₂.reverse ++ L'.flatMap List.reverse) ≠ []) with ⟨z, M', hM⟩
        have hz : z = τ₂.getLast h₂ := by
          rcases List.exists_cons_of_ne_nil hτ₂_rev_ne with ⟨b₂, t₂, hrev₂⟩
          have hhd : τ₂.reverse.head? = some (τ₂.getLast h₂) := by
            rw [List.head?_reverse, hgetLast_eq]
          rw [hrev₂] at hhd hM
          simp only [List.head?_cons, Option.some.injEq] at hhd
          simp only [List.cons_append, List.cons.injEq] at hM
          exact hM.1.symm.trans hhd
        have hb₂_le_y : τ₂.getLast h₂ ≤ y := by
          rw [List.flatMap_cons, hM] at hsort_tail' hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hz.symm.le
          · exact hz ▸ (List.pairwise_cons.mp (isSortedWord_iff.mp hsort_tail')).1 y hy'
        exact (ha₁_ge x hx).trans (ha₁_le_b₂.trans hb₂_le_y)

theorem isSortedWord_popStackSortAlg_iff_isLayeredWord {α : Type*} [LinearOrder α]
    {w : List α} : IsSortedWord (popStackSortAlg w) ↔ IsLayeredWord w := by
  rw [popStackSortAlg_eq_flatMap_reverse, isLayeredWord_iff]
  exact isSortedWord_flatMap_reverse_iff fun τ hτ ↦
    ⟨mem_wordLayers_nonempty hτ, mem_wordLayers_pairwise_ge hτ⟩

instance instDecidablePredIsLayeredWord {α : Type*} [LinearOrder α] :
    DecidablePred (@IsLayeredWord α _) :=
  fun w ↦ decidable_of_iff (IsSortedWord (popStackSortAlg w))
    isSortedWord_popStackSortAlg_iff_isLayeredWord

/-! ### 3. Nondeterministic pop-stack model and pattern-avoidance characterization -/

/-- Nondeterministic pop-stack transition `(input, stack, output) → (input', stack', output')`:
either push the next input letter onto the stack, or pop the entire nonempty stack onto the
output. -/
inductive PopStackStep {α : Type*} :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (inp s out : List α) : PopStackStep (x :: inp, s, out) (inp, x :: s, out)
  | popAll (top : α) (inp s out : List α) :
    PopStackStep (inp, top :: s, out) (inp, [], out ++ top :: s)

/-- A word `w` is pop-stack sortable when some sequence of `PopStackStep` operations maps
`(w, [], [])` to `([], [], out)` for a weakly increasing output word `out`. -/
def IsPopStackSortableWord {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  ∃ out : List α, Relation.ReflTransGen PopStackStep (w, [], []) ([], [], out) ∧
    IsSortedWord out

theorem isPopStackSortableWord_def {α : Type*} [LinearOrder α] (w : List α) :
    IsPopStackSortableWord w ↔
      ∃ out : List α, Relation.ReflTransGen PopStackStep (w, [], []) ([], [], out) ∧
        IsSortedWord out := Iff.rfl

@[simp] theorem isPopStackSortableWord_nil {α : Type*} [LinearOrder α] :
    IsPopStackSortableWord ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

@[simp] theorem isPopStackSortableWord_singleton {α : Type*} [LinearOrder α] (a : α) :
    IsPopStackSortableWord [a] :=
  ⟨[a], (Relation.ReflTransGen.single (.push a [] [] [])).trans
    (Relation.ReflTransGen.single (.popAll a [] [] [])), isSortedWord_singleton a⟩

theorem popStackSortAlg_steps {α : Type*} [LinearOrder α] (w : List α) :
    Relation.ReflTransGen PopStackStep (w, [], []) ([], [], popStackSortAlg w) := by
  have hflush : ∀ s out : List α,
      Relation.ReflTransGen PopStackStep ([], s, out) ([], [], out ++ s) := fun s out ↦ by
    cases s with
    | nil => rw [List.append_nil]
    | cons top rest => exact .single (.popAll top [] rest out)
  have hrun : ∀ inp s out : List α, Relation.ReflTransGen PopStackStep (inp, s, out)
      ([], [], (popStackSortState inp s out).2 ++ (popStackSortState inp s out).1) := by
    intro inp
    induction inp with
    | nil => exact hflush
    | cons x inp ih =>
      intro s out
      cases s with
      | nil => exact .head (.push x inp [] out) (ih [x] out)
      | cons top rest =>
        rw [popStackSortState_cons_cons]
        split_ifs
        · exact .head (.push x inp (top :: rest) out) (ih (x :: top :: rest) out)
        · exact .head (.popAll top (x :: inp) rest out)
            (.head (.push x inp [] (out ++ top :: rest)) (ih [x] (out ++ top :: rest)))
  exact hrun w [] []

/-- Pop-stack sortability is hereditary on sublists. -/
theorem IsPopStackSortableWord.sublist {α : Type*} [LinearOrder α] {u w : List α}
    (hsub : u <+ w) (hw : IsPopStackSortableWord w) : IsPopStackSortableWord u := by
  rcases hw with ⟨out, hsteps, hsort⟩
  have hstep : ∀ {c₁ c₂ : List α × List α × List α}, PopStackStep c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen PopStackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hst i₀ s₀ o₀ hi hs ho
    cases hst with
    | push x inp s o =>
      cases hi with
      | cons _ hi' => exact ⟨i₀, s₀, o₀, .refl, hi', hs.cons x, ho⟩
      | cons_cons _ hi' =>
        exact ⟨_, x :: s₀, o₀, .single (.push x _ s₀ o₀), hi', hs.cons_cons x, ho⟩
    | popAll top inp s o =>
      cases s₀ with
      | nil =>
        exact ⟨i₀, [], o₀, .refl, hi, .slnil, ho.trans (List.sublist_append_left o (top :: s))⟩
      | cons t s₀' =>
        exact ⟨i₀, [], o₀ ++ t :: s₀', .single (.popAll t i₀ s₀' o₀), hi, .slnil, ho.append hs⟩
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen PopStackStep c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen PopStackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact fun hi hs ho ↦ ⟨_, _, _, .refl, hi, hs, ho⟩
    | tail _ hst ih =>
      intro i₀ s₀ o₀ hi hs ho
      obtain ⟨i₁, s₁, o₁, hr₁, hi₁, hs₁, ho₁⟩ := ih hi hs ho
      obtain ⟨i₂, s₂, o₂, hr₂, hi₂, hs₂, ho₂⟩ := hstep hst hi₁ hs₁ ho₁
      exact ⟨i₂, s₂, o₂, hr₁.trans hr₂, hi₂, hs₂, ho₂⟩
  obtain ⟨i', s', out', hr, hi', hs', ho'⟩ := hsim hsteps hsub (.refl []) (.refl [])
  cases List.eq_nil_of_sublist_nil hi'
  cases List.eq_nil_of_sublist_nil hs'
  exact ⟨out', hr, hsort.sublist ho'⟩

private lemma popStack_reach_invariant {α : Type*} [LinearOrder α] {finalOut : List α}
    (hsort : IsSortedWord finalOut) :
    ∀ {c : List α × List α × List α},
      Relation.ReflTransGen PopStackStep c ([], [], finalOut) →
      IsSortedWord c.2.1 ∧ (∀ y ∈ c.2.2, ∀ x ∈ c.2.1 ++ c.1, y ≤ x) := by
  have haux : ∀ {c : List α × List α × List α},
      Relation.ReflTransGen PopStackStep c ([], [], finalOut) →
      ∃ tail : List α, finalOut = c.2.2 ++ tail ∧ tail.Perm (c.2.1 ++ c.1) ∧ c.2.1 <+ tail := by
    intro c hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], by simp, .refl [], .slnil⟩
    | head hst _ ih =>
      obtain ⟨tail, hcat, hperm, hsub⟩ := ih
      cases hst with
      | push x inp s out =>
        have hpm : (x :: s) ++ inp ~ s ++ x :: inp := by
          simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := s)).append_right inp
        exact ⟨tail, hcat, hperm.trans hpm, (List.sublist_cons_self x s).trans hsub⟩
      | popAll top inp s out =>
        refine ⟨(top :: s) ++ tail, by simpa [List.append_assoc] using hcat, ?_,
          List.sublist_append_left (top :: s) tail⟩
        simpa using hperm.append_left (top :: s)
  intro c hr
  obtain ⟨tail, hcat, hperm, hsub⟩ := haux hr
  have hsort_tail : IsSortedWord tail :=
    hsort.sublist (hcat ▸ List.sublist_append_right c.2.2 tail)
  refine ⟨hsort_tail.sublist hsub, fun y hy x hx ↦ ?_⟩
  rw [hcat, isSortedWord_append_iff] at hsort
  exact hsort.2.2 y hy x (hperm.mem_iff.mpr hx)

theorem not_isPopStackSortableWord_120 {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : ¬ IsPopStackSortableWord [b, c, a] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | popAll _ _ _ _ =>
          exact not_lt_of_ge ((popStack_reach_invariant hsort hr2).2 b (by simp) a (by simp)) hab
        | push _ _ _ _ =>
          have hs := (popStack_reach_invariant hsort hr2).1
          exact not_lt_of_ge ((isSortedWord_cons_iff.mp hs).1 b List.mem_cons_self) hbc

theorem not_isPopStackSortableWord_201 {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : ¬ IsPopStackSortableWord [c, a, b] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | popAll _ _ _ _ =>
          exact not_lt_of_ge
            ((popStack_reach_invariant hsort hr2).2 c (by simp) a (by simp)) (hab.trans hbc)
        | push _ _ _ _ =>
          rcases hr2.cases_head with h0 | ⟨_, hst3, hr3⟩
          · simp at h0
          · cases hst3 with
            | popAll _ _ _ _ =>
              exact not_lt_of_ge
                ((popStack_reach_invariant hsort hr3).2 c (by simp) b (by simp)) hbc
            | push _ _ _ _ =>
              have hs := (popStack_reach_invariant hsort hr3).1
              exact not_lt_of_ge ((isSortedWord_cons_iff.mp hs).1 a (by simp)) hab

theorem not_isPopStackSortableWord_1010 {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) : ¬ IsPopStackSortableWord [b, a, b, a] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | popAll _ _ _ _ =>
          exact not_lt_of_ge ((popStack_reach_invariant hsort hr2).2 b (by simp) a (by simp)) hab
        | push _ _ _ _ =>
          rcases hr2.cases_head with h0 | ⟨_, hst3, hr3⟩
          · simp at h0
          · cases hst3 with
            | popAll _ _ _ _ =>
              exact not_lt_of_ge
                ((popStack_reach_invariant hsort hr3).2 b (by simp) a (by simp)) hab
            | push _ _ _ _ =>
              have hs := (popStack_reach_invariant hsort hr3).1
              exact not_lt_of_ge ((isSortedWord_cons_iff.mp hs).1 a (by simp)) hab

private lemma sublist_pair_of_lt {α : Type*} :
    ∀ (w : List α) {i j : ℕ} (hij : i < j) (hj : j < w.length),
      [w[i]'(hij.trans hj), w[j]'hj] <+ w
  | _ :: _w, 0, _j + 1, _, hj =>
    List.Sublist.cons_cons _
      (List.singleton_sublist.mpr (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
  | _ :: _w, _i + 1, _j + 1, hij, hj =>
    (sublist_pair_of_lt _w (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)).cons _

private lemma sublist_triple_of_lt {α : Type*} :
    ∀ (w : List α) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < w.length),
      [w[i]'(hij.trans (hjk.trans hk)), w[j]'(hjk.trans hk), w[k]'hk] <+ w
  | _ :: _w, 0, _j + 1, _k + 1, _, hjk, hk =>
    (sublist_pair_of_lt _w (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk)).cons_cons _
  | _ :: _w, _i + 1, _j + 1, _k + 1, hij, hjk, hk =>
    (sublist_triple_of_lt _w (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk)
      (Nat.lt_of_succ_lt_succ hk)).cons _

private lemma sublist_quad_of_lt {α : Type*} :
    ∀ (w : List α) {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length),
      [w[i]'(hij.trans (hjk.trans (hkl.trans hl))), w[j]'(hjk.trans (hkl.trans hl)),
        w[k]'(hkl.trans hl), w[l]'hl] <+ w
  | _ :: _w, 0, _j + 1, _k + 1, _l + 1, _, hjk, hkl, hl =>
    (sublist_triple_of_lt _w (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hkl)
      (Nat.lt_of_succ_lt_succ hl)).cons_cons _
  | _ :: _w, _i + 1, _j + 1, _k + 1, _l + 1, hij, hjk, hkl, hl =>
    (sublist_quad_of_lt _w (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk)
      (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hl)).cons _

private lemma exists_adjacent_of_not_isChain {γ : Type*} {R : γ → γ → Prop}
    {L : List γ} (h : ¬ L.IsChain R) :
    ∃ p s : List γ, ∃ a b : γ, L = p ++ a :: b :: s ∧ ¬ R a b := by
  induction L with
  | nil => exact absurd .nil h
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.isChain_singleton a) h
    | cons b s =>
      rw [List.isChain_cons_cons, not_and] at h
      by_cases hab : R a b
      · obtain ⟨p, s', x, y, hL, hxy⟩ := ih (h hab)
        exact ⟨a :: p, s', x, y, by simp [hL], hxy⟩
      · exact ⟨[], s, a, b, rfl, hab⟩

private lemma head_last_sublist_of_ne {α : Type*} {l : List α} (hl : l ≠ [])
    (hne : l.head hl ≠ l.getLast hl) : [l.head hl, l.getLast hl] <+ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    cases t with
    | nil => simp at hne
    | cons b r =>
      have hmem : (b :: r).getLast (by simp) ∈ b :: r := List.getLast_mem (by simp)
      simp [List.getLast_cons, List.Sublist.cons_cons a (List.singleton_sublist.mpr hmem)]

private lemma getLast_le_head_of_pairwise_ge {α : Type*} [LinearOrder α]
    {l : List α} (hl : l ≠ []) (hpw : l.Pairwise (· ≥ ·)) : l.getLast hl ≤ l.head hl := by
  rcases List.exists_cons_of_ne_nil hl with ⟨a, t, rfl⟩
  cases t with
  | nil => simp
  | cons b r =>
    simpa [List.getLast_cons] using (List.pairwise_cons.mp hpw).1 _ (List.getLast_mem (by simp))

private lemma avoids_implies_isLayeredWord {α : Type*} [LinearOrder α] {w : List α}
    (h120 : WordAvoids w ([1, 2, 0] : List ℕ))
    (h201 : WordAvoids w ([2, 0, 1] : List ℕ))
    (h1010 : WordAvoids w ([1, 0, 1, 0] : List ℕ)) : IsLayeredWord w := by
  by_contra hnot
  rw [isLayeredWord_iff] at hnot
  obtain ⟨p, s, τ₁, τ₂, hL, hbad⟩ := exists_adjacent_of_not_isChain hnot
  have h₁ : τ₁ ≠ [] := mem_wordLayers_nonempty (hL ▸ List.mem_append_right p List.mem_cons_self)
  have h₂ : τ₂ ≠ [] := mem_wordLayers_nonempty
    (hL ▸ List.mem_append_right p (List.mem_cons_of_mem _ List.mem_cons_self))
  have hxy : τ₂.getLast h₂ < τ₁.head h₁ := by
    push Not at hbad
    rcases hbad with ⟨x', hx', y', hy', hgt⟩
    rw [List.head?_eq_some_head h₁, Option.mem_def, Option.some.injEq] at hx'
    rw [List.getLast?_eq_some_getLast h₂, Option.mem_def, Option.some.injEq] at hy'
    rw [hx', hy']; exact hgt
  have hsub12 : τ₁ ++ τ₂ <+ w := by
    rw [← wordLayers_flatten w, hL]
    simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
    exact ((List.sublist_append_right p.flatten τ₁).append (.refl τ₂)).trans
      (List.sublist_append_left _ s.flatten)
  have hpw₁ : τ₁.Pairwise (· ≥ ·) :=
    mem_wordLayers_pairwise_ge (hL ▸ List.mem_append_right p List.mem_cons_self)
  have hpw₂ : τ₂.Pairwise (· ≥ ·) := mem_wordLayers_pairwise_ge
    (hL ▸ List.mem_append_right p (List.mem_cons_of_mem _ List.mem_cons_self))
  have hmax := wordLayers_isChain_last_lt_head w
  rw [hL] at hmax
  have hbd : τ₁.getLast h₁ < τ₂.head h₂ := by
    have hch := (List.isChain_append.mp hmax).2.1
    rw [List.isChain_cons_cons] at hch
    exact hch.1 _ (List.getLast?_eq_some_getLast h₁) _ (List.head?_eq_some_head h₂)
  have hby_le : τ₁.getLast h₁ ≤ τ₁.head h₁ := getLast_le_head_of_pairwise_ge h₁ hpw₁
  have hxd_le : τ₂.getLast h₂ ≤ τ₂.head h₂ := getLast_le_head_of_pairwise_ge h₂ hpw₂
  let y := τ₁.head h₁; let b := τ₁.getLast h₁; let d := τ₂.head h₂; let x := τ₂.getLast h₂
  have hc120 : ∀ {u v z : α}, z < u → u < v → [u, v, z] <+ w → False := fun hzu huv hsub ↦
    h120 ((wordContains_120_iff.mpr
      ⟨0, 1, 2, by decide, by decide, by simp, hzu, huv⟩).mono_sublist hsub)
  have hc201 : ∀ {u v z : α}, v < z → z < u → [u, v, z] <+ w → False := fun hvz hzu hsub ↦
    h201 ((wordContains_201_iff.mpr
      ⟨0, 1, 2, by decide, by decide, by simp, hvz, hzu⟩).mono_sublist hsub)
  rcases eq_or_lt_of_le hby_le with hby_eq | hby_lt
  · have hxb : x < b := lt_of_lt_of_eq hxy hby_eq.symm
    have hsub₂ : [d, x] <+ τ₂ := head_last_sublist_of_ne h₂ (ne_of_gt (hxb.trans hbd))
    exact hc120 hxb hbd
      (((List.singleton_sublist.mpr (List.getLast_mem h₁)).append hsub₂).trans hsub12)
  · have hsub₁ : [y, b] <+ τ₁ := head_last_sublist_of_ne h₁ (ne_of_gt hby_lt)
    rcases eq_or_lt_of_le hxd_le with hxd_eq | hxd_lt
    · exact hc201 hbd (lt_of_eq_of_lt hxd_eq.symm hxy)
        ((hsub₁.append (List.singleton_sublist.mpr (List.head_mem h₂))).trans hsub12)
    · have hquad : [y, b, d, x] <+ w :=
        (hsub₁.append (head_last_sublist_of_ne h₂ (ne_of_gt hxd_lt))).trans hsub12
      rcases lt_trichotomy y d with hyd | hyd | hdy
      · exact hc120 hxy hyd
          ((List.Sublist.cons_cons y (List.Sublist.cons b (.refl [d, x]))).trans hquad)
      · rcases lt_trichotomy b x with hbx | hbx | hxb
        · exact hc201 hbx hxy
            ((List.Sublist.cons_cons y (List.Sublist.cons_cons b
              (List.Sublist.cons d (.refl [x])))).trans hquad)
        · exact h1010 ((wordContains_1010_iff.mpr
            ⟨0, 1, 2, 3, by decide, by decide, by decide, by simp, hby_lt, hyd, hbx⟩).mono_sublist
            hquad)
        · exact hc120 hxb hbd ((List.Sublist.cons y (.refl [b, d, x])).trans hquad)
      · exact hc201 hbd hdy
          ((List.Sublist.cons_cons y (List.Sublist.cons_cons b
            (List.Sublist.cons_cons d (List.nil_sublist [x])))).trans hquad)

/-- A word is pop-stack sortable if and only if it avoids `120`, `201`, and `1010`. -/
theorem isPopStackSortableWord_iff_avoids {α : Type*} [LinearOrder α] {w : List α} :
    IsPopStackSortableWord w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
      WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([1, 0, 1, 0] : List ℕ) := by
  constructor
  · intro hw
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨i, j, k, hij, hjk, hk, hki, hij_v⟩ := wordContains_120_iff.mp hc
      exact not_isPopStackSortableWord_120 hki hij_v
        (hw.sublist (sublist_triple_of_lt w hij hjk hk))
    · obtain ⟨i, j, k, hij, hjk, hk, hjk_v, hki⟩ := wordContains_201_iff.mp hc
      exact not_isPopStackSortableWord_201 hjk_v hki
        (hw.sublist (sublist_triple_of_lt w hij hjk hk))
    · obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hji, hik, hjl⟩ := wordContains_1010_iff.mp hc
      have hsub := sublist_quad_of_lt w hij hjk hkl hl
      rw [← hik, ← hjl] at hsub
      exact not_isPopStackSortableWord_1010 hji (hw.sublist hsub)
  · rintro ⟨h120, h201, h1010⟩
    exact ⟨popStackSortAlg w, popStackSortAlg_steps w,
      isSortedWord_popStackSortAlg_iff_isLayeredWord.mpr
        (avoids_implies_isLayeredWord h120 h201 h1010)⟩

/-- Layered words are precisely the words avoiding `120`, `201`, and `1010`. -/
theorem isLayeredWord_iff_avoids {α : Type*} [LinearOrder α] {w : List α} :
    IsLayeredWord w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
      WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([1, 0, 1, 0] : List ℕ) := by
  refine ⟨fun hlay ↦ isPopStackSortableWord_iff_avoids.mp
      ⟨popStackSortAlg w, popStackSortAlg_steps w,
        isSortedWord_popStackSortAlg_iff_isLayeredWord.mpr hlay⟩,
    fun ⟨h120, h201, h1010⟩ ↦ avoids_implies_isLayeredWord h120 h201 h1010⟩

theorem isPopStackSortableWord_iff_isLayeredWord {α : Type*} [LinearOrder α] {w : List α} :
    IsPopStackSortableWord w ↔ IsLayeredWord w :=
  isPopStackSortableWord_iff_avoids.trans isLayeredWord_iff_avoids.symm

theorem isPopStackSortableWord_iff_isSortedWord_popStackSortAlg {α : Type*} [LinearOrder α]
    {w : List α} : IsPopStackSortableWord w ↔ IsSortedWord (popStackSortAlg w) :=
  isPopStackSortableWord_iff_isLayeredWord.trans
    isSortedWord_popStackSortAlg_iff_isLayeredWord.symm

instance instDecidablePredIsPopStackSortableWord {α : Type*} [LinearOrder α] :
    DecidablePred (@IsPopStackSortableWord α _) :=
  fun w ↦ decidable_of_iff (IsSortedWord (popStackSortAlg w))
    isPopStackSortableWord_iff_isSortedWord_popStackSortAlg.symm

theorem invSeq_isPopStackSortableWord_iff (e : List ℕ) :
    (IsInversionSeq e ∧ IsPopStackSortableWord e) ↔
      e ∈ invSeqClass {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]} := by
  simp [isPopStackSortableWord_iff_avoids]

theorem filter_isPopStackSortableWord_inversionSeqs (n : ℕ) :
    (inversionSeqs n).filter IsPopStackSortableWord =
      invSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]} := by
  ext e; simp [isPopStackSortableWord_iff_avoids, and_assoc]

/-- A canonical inversion sequence `ρ` is pop-stack sortable if and only if it belongs to
`canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]}`. -/
theorem canonicalInvSeq_isPopStackSortableWord_iff {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    IsPopStackSortableWord (inversionSeqToList ρ) ↔
      ρ ∈ canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]} := by
  simp [isPopStackSortableWord_iff_avoids]

/-- The pop-stack sortable canonical inversion sequences of length `n` are precisely
`canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]}`. -/
theorem filter_isPopStackSortableWord_canonicalInvSeqs (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsPopStackSortableWord (inversionSeqToList ρ)) =
      canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]} := by
  ext ρ; simp [canonicalInvSeq_isPopStackSortableWord_iff]

theorem perm_isPopStackSortableWord_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPopStackSortableWord (List.ofFn π) ↔
      π.AvoidsPattern PatternPerm.perm231 ∧ π.AvoidsPattern PatternPerm.perm312 := by
  rw [isPopStackSortableWord_iff_avoids, perm_avoidsPattern_perm231_iff_wordAvoids_120,
    perm_avoidsPattern_perm312_iff_wordAvoids_201]
  have hnodup : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
  have h1010 : WordAvoids (List.ofFn π) ([1, 0, 1, 0] : List ℕ) := by
    rw [wordAvoids_1010_iff]
    rintro i j k l hij hjk hkl hl ⟨_, hik, _⟩
    have heq := (List.Nodup.getElem_inj_iff hnodup).mp hik; omega
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1010⟩⟩

/-! ### 4. Concrete witnesses from the layered-word illustration -/

/-- The layered word `211033275` with layers `2110`, `332`, and `75`. -/
def exampleLayeredWord : List ℕ := [2, 1, 1, 0, 3, 3, 2, 7, 5]

theorem exampleLayeredWord_def : exampleLayeredWord = [2, 1, 1, 0, 3, 3, 2, 7, 5] := rfl

theorem wordLayers_exampleLayeredWord :
    wordLayers exampleLayeredWord = [[2, 1, 1, 0], [3, 3, 2], [7, 5]] := by decide

theorem popStackSortAlg_exampleLayeredWord :
    popStackSortAlg exampleLayeredWord = [0, 1, 1, 2, 2, 3, 3, 5, 7] := by decide

theorem isLayeredWord_exampleLayeredWord : IsLayeredWord exampleLayeredWord := by decide

theorem isPopStackSortableWord_exampleLayeredWord :
    IsPopStackSortableWord exampleLayeredWord := by decide

/-- The layered permutation `543216987` on `Fin 9` (0-indexed as `![4, 3, 2, 1, 0, 5, 8, 7, 6]`),
having layers `54321`, `6`, and `987`. -/
def exampleLayeredPerm : Equiv.Perm (Fin 9) where
  toFun := ![4, 3, 2, 1, 0, 5, 8, 7, 6]
  invFun := ![4, 3, 2, 1, 0, 5, 8, 7, 6]
  left_inv := by decide
  right_inv := by decide

@[simp, grind =] theorem exampleLayeredPerm_apply (i : Fin 9) :
    exampleLayeredPerm i = (![4, 3, 2, 1, 0, 5, 8, 7, 6] : Fin 9 → Fin 9) i := rfl

theorem wordLayers_exampleLayeredPerm :
    wordLayers (List.ofFn exampleLayeredPerm) = [[4, 3, 2, 1, 0], [5], [8, 7, 6]] := by decide

theorem isLayeredWord_exampleLayeredPerm : IsLayeredWord (List.ofFn exampleLayeredPerm) := by
  decide

theorem isPopStackSortableWord_exampleLayeredPerm :
    IsPopStackSortableWord (List.ofFn exampleLayeredPerm) := by decide

theorem exampleLayeredPerm_avoids_231_312 :
    exampleLayeredPerm.AvoidsPattern PatternPerm.perm231 ∧
      exampleLayeredPerm.AvoidsPattern PatternPerm.perm312 :=
  (perm_isPopStackSortableWord_iff exampleLayeredPerm).mp
    isPopStackSortableWord_exampleLayeredPerm

/-! ### 5. Tortoise pop-stack sorting -/

/-- Nondeterministic tortoise pop-stack transition: pushing `x` onto stack `s` requires
`x < s.head` whenever `s` is nonempty (forbidding `00` in the stack and enforcing strict increase
from top to bottom), while `popAll` pops the entire nonempty stack to the output. -/
inductive TortoisePopStackStep {α : Type*} [LinearOrder α] :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (inp s out : List α) (hx : ∀ t ∈ s.head?, x < t) :
    TortoisePopStackStep (x :: inp, s, out) (inp, x :: s, out)
  | popAll (top : α) (inp s out : List α) :
    TortoisePopStackStep (inp, top :: s, out) (inp, [], out ++ top :: s)

/-- A word `w` is tortoise pop-stack sortable when some sequence of `TortoisePopStackStep`
operations transforms `(w, [], [])` into `([], [], out)` for a weakly increasing `out`. -/
def IsTortoisePopStackSortableWord {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  ∃ out : List α, Relation.ReflTransGen TortoisePopStackStep (w, [], []) ([], [], out) ∧
    IsSortedWord out

theorem isTortoisePopStackSortableWord_def {α : Type*} [LinearOrder α] (w : List α) :
    IsTortoisePopStackSortableWord w ↔
      ∃ out : List α, Relation.ReflTransGen TortoisePopStackStep (w, [], []) ([], [], out) ∧
        IsSortedWord out := Iff.rfl

@[simp] theorem isTortoisePopStackSortableWord_nil {α : Type*} [LinearOrder α] :
    IsTortoisePopStackSortableWord ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

@[simp] theorem isTortoisePopStackSortableWord_singleton {α : Type*} [LinearOrder α]
    (a : α) : IsTortoisePopStackSortableWord [a] :=
  ⟨[a], (Relation.ReflTransGen.single (.push a [] [] [] (by simp))).trans
    (Relation.ReflTransGen.single (.popAll a [] [] [])), isSortedWord_singleton a⟩

private lemma tortoiseStep_to_popStackStep {α : Type*} [LinearOrder α]
    {c₁ c₂ : List α × List α × List α} (h : TortoisePopStackStep c₁ c₂) :
    PopStackStep c₁ c₂ := by
  cases h with
  | push x inp s out _ => exact .push x inp s out
  | popAll top inp s out => exact .popAll top inp s out

theorem IsTortoisePopStackSortableWord.isPopStackSortableWord {α : Type*} [LinearOrder α]
    {w : List α} (hw : IsTortoisePopStackSortableWord w) : IsPopStackSortableWord w := by
  rcases hw with ⟨out, hr, hsort⟩
  exact ⟨out,
    Relation.ReflTransGen.mono (fun _ _ h ↦ tortoiseStep_to_popStackStep h) (w, [], [])
      ([], [], out) hr,
    hsort⟩

/-- Tortoise pop-stack sortability is hereditary on sublists. -/
theorem IsTortoisePopStackSortableWord.sublist {α : Type*} [LinearOrder α] {u w : List α}
    (hsub : u <+ w) (hw : IsTortoisePopStackSortableWord w) :
    IsTortoisePopStackSortableWord u := by
  rcases hw with ⟨out, hsteps, hsort⟩
  have hstep : ∀ {c₁ c₂ : List α × List α × List α}, TortoisePopStackStep c₁ c₂ →
      c₁.2.1.Pairwise (· < ·) →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      c₂.2.1.Pairwise (· < ·) ∧
        ∃ i₁ s₁ o₁, Relation.ReflTransGen TortoisePopStackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
          i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hst hpw i₀ s₀ o₀ hi hs ho
    cases hst with
    | push x inp s o hx =>
      have hxs : ∀ y ∈ s, x < y := by
        cases s with
        | nil => intro _ hy; simp at hy
        | cons top rest =>
          intro y hy
          have hxtop : x < top := hx top rfl
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxtop
          · exact hxtop.trans ((List.pairwise_cons.mp hpw).1 y hy')
      refine ⟨List.pairwise_cons.mpr ⟨hxs, hpw⟩, ?_⟩
      cases hi with
      | cons _ hi' => exact ⟨i₀, s₀, o₀, .refl, hi', hs.cons x, ho⟩
      | cons_cons _ hi' =>
        have hx₀ : ∀ t ∈ s₀.head?, x < t := fun t ht ↦ hxs t (hs.mem (List.mem_of_mem_head? ht))
        exact ⟨_, x :: s₀, o₀, .single (.push x _ s₀ o₀ hx₀), hi', hs.cons_cons x, ho⟩
    | popAll top inp s o =>
      refine ⟨List.Pairwise.nil, ?_⟩
      cases s₀ with
      | nil =>
        exact ⟨i₀, [], o₀, .refl, hi, .slnil, ho.trans (List.sublist_append_left o (top :: s))⟩
      | cons t s₀' =>
        exact ⟨i₀, [], o₀ ++ t :: s₀', .single (.popAll t i₀ s₀' o₀), hi, .slnil, ho.append hs⟩
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen TortoisePopStackStep c₁ c₂ → c₁.2.1.Pairwise (· < ·) →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      c₂.2.1.Pairwise (· < ·) ∧
        ∃ i₁ s₁ o₁, Relation.ReflTransGen TortoisePopStackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
          i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hr
    induction hr with
    | refl => intro hpw _ _ _ hi hs ho; exact ⟨hpw, _, _, _, .refl, hi, hs, ho⟩
    | tail _ hst ih =>
      intro hpw i₀ s₀ o₀ hi hs ho
      obtain ⟨hpw₁, i₁, s₁, o₁, hr₁, hi₁, hs₁, ho₁⟩ := ih hpw hi hs ho
      obtain ⟨hpw₂, i₂, s₂, o₂, hr₂, hi₂, hs₂, ho₂⟩ := hstep hst hpw₁ hi₁ hs₁ ho₁
      exact ⟨hpw₂, i₂, s₂, o₂, hr₁.trans hr₂, hi₂, hs₂, ho₂⟩
  obtain ⟨_, i', s', out', hr, hi', hs', ho'⟩ :=
    hsim hsteps List.Pairwise.nil hsub (.refl []) (.refl [])
  cases List.eq_nil_of_sublist_nil hi'
  cases List.eq_nil_of_sublist_nil hs'
  exact ⟨out', hr, hsort.sublist ho'⟩

theorem not_isTortoisePopStackSortableWord_110 {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) : ¬ IsTortoisePopStackSortableWord [b, b, a] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | push _ _ _ _ hx => exact (lt_irrefl b (hx b rfl)).elim
        | popAll _ _ _ _ =>
          have hpop := Relation.ReflTransGen.mono
            (fun _ _ h ↦ tortoiseStep_to_popStackStep h) ([b, a], [], [b]) ([], [], out) hr2
          exact not_lt_of_ge ((popStack_reach_invariant hsort hpop).2 b (by simp) a (by simp)) hab

theorem not_isTortoisePopStackSortableWord_100 {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) : ¬ IsTortoisePopStackSortableWord [b, a, a] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | popAll _ _ _ _ =>
          have hpop := Relation.ReflTransGen.mono
            (fun _ _ h ↦ tortoiseStep_to_popStackStep h) ([a, a], [], [b]) ([], [], out) hr2
          exact not_lt_of_ge ((popStack_reach_invariant hsort hpop).2 b (by simp) a (by simp)) hab
        | push _ _ _ _ _ =>
          rcases hr2.cases_head with h0 | ⟨_, hst3, hr3⟩
          · simp at h0
          · cases hst3 with
            | push _ _ _ _ hx => exact (lt_irrefl a (hx a rfl)).elim
            | popAll _ _ _ _ =>
              have hpop := Relation.ReflTransGen.mono
                (fun _ _ h ↦ tortoiseStep_to_popStackStep h) ([a], [], [a, b]) ([], [], out) hr3
              exact not_lt_of_ge
                ((popStack_reach_invariant hsort hpop).2 b (by simp) a (by simp)) hab

private lemma avoids_110_of_avoids_1010 {α : Type*} [LinearOrder α] {w : List α}
    (h110 : WordAvoids w ([1, 1, 0] : List ℕ)) : WordAvoids w ([1, 0, 1, 0] : List ℕ) := by
  rw [wordAvoids_1010_iff]
  rintro i j k l hij hjk hkl hl ⟨hji, hik, hjl⟩
  exact h110 (wordContains_110_iff.mpr ⟨i, k, l, hij.trans hjk, hkl, hl, hjl ▸ hik ▸ hji, hik⟩)

private lemma layer_strictly_decreasing_or_constant {α : Type*} [LinearOrder α] {w τ : List α}
    (hsub : τ <+ w) (hpw : τ.Pairwise (· ≥ ·))
    (h110 : WordAvoids w ([1, 1, 0] : List ℕ))
    (h100 : WordAvoids w ([1, 0, 0] : List ℕ)) :
    τ.Pairwise (· > ·) ∨ τ.Pairwise (· = ·) := by
  by_cases hstrict : τ.Pairwise (· > ·)
  · exact Or.inl hstrict
  · right
    rw [List.pairwise_iff_getElem] at hstrict hpw ⊢
    push Not at hstrict
    obtain ⟨i₀, j₀, hi₀, hj₀, hij₀, hnotgt⟩ := hstrict
    have heq₀ : τ[i₀] = τ[j₀] := le_antisymm hnotgt (hpw i₀ j₀ hi₀ hj₀ hij₀)
    have hall_le_right : ∀ k, j₀ < k → ∀ (hk : k < τ.length), τ[i₀] = τ[k] := by
      intro k hjk hk; by_contra hne
      have hlt : τ[k] < τ[i₀] := lt_of_le_of_ne (hpw i₀ k hi₀ hk (hij₀.trans hjk)) (Ne.symm hne)
      have h3 := (sublist_triple_of_lt τ hij₀ hjk hk).trans hsub
      exact h110 ((wordContains_110_iff.mpr ⟨0, 1, 2, by decide, by decide, by simp,
        hlt, heq₀⟩).mono_sublist h3)
    have hall_ge_left : ∀ k, k < i₀ → ∀ (hk : k < τ.length), τ[k] = τ[i₀] := by
      intro k hki hk; by_contra hne
      have hlt : τ[i₀] < τ[k] := lt_of_le_of_ne (hpw k i₀ hk hi₀ hki) (Ne.symm hne)
      have h3 := (sublist_triple_of_lt τ hki hij₀ hj₀).trans hsub
      exact h100 ((wordContains_100_iff.mpr ⟨0, 1, 2, by decide, by decide, by simp,
        hlt, heq₀⟩).mono_sublist h3)
    have hall_eq : ∀ k, (hk : k < τ.length) → τ[k] = τ[i₀] := fun k hk ↦ by
      rcases lt_trichotomy k i₀ with hki | rfl | hik
      · exact hall_ge_left k hki hk
      · rfl
      · rcases lt_trichotomy j₀ k with hjk | rfl | hkj
        · exact (hall_le_right k hjk hk).symm
        · exact heq₀.symm
        · exact le_antisymm (hpw i₀ k hi₀ hk hik) (heq₀ ▸ hpw k j₀ hk hj₀ hkj)
    intro i j hi hj _; rw [hall_eq i hi, hall_eq j hj]

private lemma tortoiseSteps_of_strictly_decreasing {α : Type*} [LinearOrder α]
    (τ inp out : List α) (hstrict : τ.Pairwise (· > ·)) :
    Relation.ReflTransGen TortoisePopStackStep
      (τ ++ inp, [], out) (inp, [], out ++ τ.reverse) := by
  have hpush : ∀ (l s : List α), l.Pairwise (· > ·) →
      (∀ x ∈ l, ∀ t ∈ s.head?, x < t) →
      Relation.ReflTransGen TortoisePopStackStep
        (l ++ inp, s, out) (inp, l.reverse ++ s, out) := by
    intro l
    induction l with
    | nil => intro s _ _; simp only [List.nil_append, List.reverse_nil]; exact .refl
    | cons a t ih =>
      intro s hpw hx
      have ht : ∀ x ∈ t, x < a := (List.pairwise_cons.mp hpw).1
      have hst : Relation.ReflTransGen TortoisePopStackStep (a :: (t ++ inp), s, out)
          (t ++ inp, a :: s, out) :=
        .single (.push a (t ++ inp) s out (hx a List.mem_cons_self))
      have ih' := ih (a :: s) (List.pairwise_cons.mp hpw).2 fun x hxt t' ht' ↦ by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht'
        subst ht'; exact ht x hxt
      simpa [List.reverse_cons, List.append_assoc] using hst.trans ih'
  have hr := hpush τ [] hstrict (fun _ _ t ht ↦ by simp at ht)
  rw [List.append_nil] at hr
  cases hrev : τ.reverse with
  | nil => simpa [hrev] using hr
  | cons top rest => rw [hrev] at hr; exact hr.trans (.single (.popAll top inp rest out))

private lemma tortoiseSteps_of_constant {α : Type*} [LinearOrder α]
    (τ inp out : List α) (hconst : τ.Pairwise (· = ·)) :
    Relation.ReflTransGen TortoisePopStackStep
      (τ ++ inp, [], out) (inp, [], out ++ τ.reverse) := by
  have hrev_eq : τ.reverse = τ := by
    induction τ with
    | nil => rfl
    | cons a t ih =>
      have hta : ∀ x ∈ t, a = x := (List.pairwise_cons.mp hconst).1
      rw [List.reverse_cons, ih (List.pairwise_cons.mp hconst).2]
      clear ih hconst
      induction t generalizing a with
      | nil => rfl
      | cons b r ih' =>
        have hab : a = b := hta b List.mem_cons_self
        have har : ∀ x ∈ r, a = x := fun x hx ↦ hta x (List.mem_cons_of_mem _ hx)
        have hrb : ∀ x ∈ r, b = x := fun x hx ↦ hab.symm.trans (har x hx)
        rw [List.cons_append, ih' a har, hab, ← ih' b hrb]
  rw [hrev_eq]
  clear hconst hrev_eq
  induction τ generalizing out with
  | nil => simp only [List.nil_append, List.append_nil]; exact .refl
  | cons a t ih =>
    have h1 : Relation.ReflTransGen TortoisePopStackStep (a :: (t ++ inp), [], out)
        (t ++ inp, [a], out) := .single (.push a (t ++ inp) [] out (by simp))
    have h2 : Relation.ReflTransGen TortoisePopStackStep (t ++ inp, [a], out)
        (t ++ inp, [], out ++ [a]) := .single (.popAll a (t ++ inp) [] out)
    simpa [List.append_assoc] using (h1.trans h2).trans (ih (out ++ [a]))

/-- A word is tortoise pop-stack sortable if and only if it avoids `120`, `201`, `110`, and
`100`. -/
theorem isTortoisePopStackSortableWord_iff_avoids {α : Type*} [LinearOrder α] {w : List α} :
    IsTortoisePopStackSortableWord w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
      WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([1, 1, 0] : List ℕ) ∧
      WordAvoids w ([1, 0, 0] : List ℕ) := by
  constructor
  · intro hw
    have hpop := isPopStackSortableWord_iff_avoids.mp hw.isPopStackSortableWord
    refine ⟨hpop.1, hpop.2.1, fun hc ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨i, j, k, hij, hjk, hk, hki, hij_eq⟩ := wordContains_110_iff.mp hc
      have hsub := sublist_triple_of_lt w hij hjk hk
      rw [← hij_eq] at hsub
      exact not_isTortoisePopStackSortableWord_110 hki (hw.sublist hsub)
    · obtain ⟨i, j, k, hij, hjk, hk, hji, hjk_eq⟩ := wordContains_100_iff.mp hc
      have hsub := sublist_triple_of_lt w hij hjk hk
      rw [← hjk_eq] at hsub
      exact not_isTortoisePopStackSortableWord_100 hji (hw.sublist hsub)
  · rintro ⟨h120, h201, h110, h100⟩
    have hlay := avoids_implies_isLayeredWord h120 h201 (avoids_110_of_avoids_1010 h110)
    refine ⟨popStackSortAlg w, ?_, isSortedWord_popStackSortAlg_iff_isLayeredWord.mpr hlay⟩
    rw [popStackSortAlg_eq_flatMap_reverse]
    have hchain : ∀ L : List (List α),
        (∀ τ ∈ L, τ.Pairwise (· ≥ ·)) → L.flatten <+ w →
        ∀ out : List α,
          Relation.ReflTransGen TortoisePopStackStep
            (L.flatten, [], out) ([], [], out ++ L.flatMap List.reverse) := by
      intro L hL hsub out
      induction L generalizing out with
      | nil => simp only [List.flatten_nil, List.flatMap_nil, List.append_nil]; exact .refl
      | cons τ L' ih =>
        have hτ_pw : τ.Pairwise (· ≥ ·) := hL τ List.mem_cons_self
        have hτ_sub : τ <+ w := (List.sublist_append_left τ L'.flatten).trans hsub
        have hL'_sub : L'.flatten <+ w := (List.sublist_append_right τ L'.flatten).trans hsub
        have hstep1 : Relation.ReflTransGen TortoisePopStackStep
            (τ ++ L'.flatten, [], out) (L'.flatten, [], out ++ τ.reverse) := by
          rcases layer_strictly_decreasing_or_constant hτ_sub hτ_pw h110 h100 with hs | hc
          · exact tortoiseSteps_of_strictly_decreasing τ L'.flatten out hs
          · exact tortoiseSteps_of_constant τ L'.flatten out hc
        have hstep2 := ih (fun σ hσ ↦ hL σ (List.mem_cons_of_mem _ hσ)) hL'_sub (out ++ τ.reverse)
        simpa [List.flatten_cons, List.flatMap_cons, List.append_assoc] using hstep1.trans hstep2
    have hfin := hchain (wordLayers w) (fun _ hτ ↦ mem_wordLayers_pairwise_ge hτ)
      (by rw [wordLayers_flatten]) []
    simpa [wordLayers_flatten] using hfin

instance instDecidablePredIsTortoisePopStackSortableWord {α : Type*} [LinearOrder α] :
    DecidablePred (@IsTortoisePopStackSortableWord α _) :=
  fun w ↦ decidable_of_iff
    (WordAvoids w ([1, 2, 0] : List ℕ) ∧ WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([1, 1, 0] : List ℕ) ∧ WordAvoids w ([1, 0, 0] : List ℕ))
    isTortoisePopStackSortableWord_iff_avoids.symm

theorem invSeq_isTortoisePopStackSortableWord_iff (e : List ℕ) :
    (IsInversionSeq e ∧ IsTortoisePopStackSortableWord e) ↔
      e ∈ invSeqClass {[1, 2, 0], [2, 0, 1], [1, 1, 0], [1, 0, 0]} := by
  simp [isTortoisePopStackSortableWord_iff_avoids]

theorem filter_isTortoisePopStackSortableWord_inversionSeqs (n : ℕ) :
    (inversionSeqs n).filter IsTortoisePopStackSortableWord =
      invSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 1, 0], [1, 0, 0]} := by
  ext e; simp [isTortoisePopStackSortableWord_iff_avoids, and_assoc]

/-- A canonical inversion sequence `ρ` is tortoise pop-stack sortable if and only if it belongs to
`canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 1, 0], [1, 0, 0]}`. -/
theorem canonicalInvSeq_isTortoisePopStackSortableWord_iff {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    IsTortoisePopStackSortableWord (inversionSeqToList ρ) ↔
      ρ ∈ canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 1, 0], [1, 0, 0]} := by
  simp [isTortoisePopStackSortableWord_iff_avoids]

/-- The tortoise pop-stack sortable canonical inversion sequences of length `n` are precisely
`canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 1, 0], [1, 0, 0]}`. -/
theorem filter_isTortoisePopStackSortableWord_canonicalInvSeqs (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsTortoisePopStackSortableWord (inversionSeqToList ρ)) =
      canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 1, 0], [1, 0, 0]} := by
  ext ρ; simp [canonicalInvSeq_isTortoisePopStackSortableWord_iff]

theorem not_isTortoisePopStackSortableWord_exampleLayeredWord :
    ¬ IsTortoisePopStackSortableWord exampleLayeredWord := by decide

/-- Literal no-duplicate-entry tortoise pop-stack transition: pushing `x` onto stack `s`
requires `x ∉ s` (so `(x :: s).Nodup` holds at every reachable state), while `popAll` pops the
entire nonempty stack to the output. -/
inductive TortoiseNodupPopStackStep {α : Type*} [DecidableEq α] :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (inp s out : List α) (hx : x ∉ s) :
    TortoiseNodupPopStackStep (x :: inp, s, out) (inp, x :: s, out)
  | popAll (top : α) (inp s out : List α) :
    TortoiseNodupPopStackStep (inp, top :: s, out) (inp, [], out ++ top :: s)

/-- A word `w` is tortoise no-duplicate pop-stack sortable when some sequence of
`TortoiseNodupPopStackStep` operations transforms `(w, [], [])` into `([], [], out)` for a weakly
increasing `out`. -/
def IsTortoiseNodupPopStackSortableWord {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  ∃ out : List α,
    Relation.ReflTransGen TortoiseNodupPopStackStep (w, [], []) ([], [], out) ∧ IsSortedWord out

theorem isTortoiseNodupPopStackSortableWord_def {α : Type*} [LinearOrder α] (w : List α) :
    IsTortoiseNodupPopStackSortableWord w ↔
      ∃ out : List α,
        Relation.ReflTransGen TortoiseNodupPopStackStep (w, [], []) ([], [], out) ∧
          IsSortedWord out := Iff.rfl

@[simp] theorem isTortoiseNodupPopStackSortableWord_nil {α : Type*} [LinearOrder α] :
    IsTortoiseNodupPopStackSortableWord ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

@[simp] theorem isTortoiseNodupPopStackSortableWord_singleton {α : Type*} [LinearOrder α]
    (a : α) : IsTortoiseNodupPopStackSortableWord [a] :=
  ⟨[a], (Relation.ReflTransGen.single (.push a [] [] [] (by simp))).trans
    (Relation.ReflTransGen.single (.popAll a [] [] [])), isSortedWord_singleton a⟩

private lemma tortoiseNodupStep_to_popStackStep {α : Type*} [DecidableEq α]
    {c₁ c₂ : List α × List α × List α} (h : TortoiseNodupPopStackStep c₁ c₂) :
    PopStackStep c₁ c₂ := by
  cases h with
  | push x inp s out _ => exact .push x inp s out
  | popAll top inp s out => exact .popAll top inp s out

theorem IsTortoiseNodupPopStackSortableWord.isPopStackSortableWord {α : Type*} [LinearOrder α]
    {w : List α} (hw : IsTortoiseNodupPopStackSortableWord w) : IsPopStackSortableWord w := by
  rcases hw with ⟨out, hr, hsort⟩
  exact ⟨out,
    Relation.ReflTransGen.mono (fun _ _ h ↦ tortoiseNodupStep_to_popStackStep h) (w, [], [])
      ([], [], out) hr,
    hsort⟩

/-- Tortoise no-duplicate pop-stack sortability is hereditary on sublists. -/
theorem IsTortoiseNodupPopStackSortableWord.sublist {α : Type*} [LinearOrder α] {u w : List α}
    (hsub : u <+ w) (hw : IsTortoiseNodupPopStackSortableWord w) :
    IsTortoiseNodupPopStackSortableWord u := by
  rcases hw with ⟨out, hsteps, hsort⟩
  have hstep : ∀ {c₁ c₂ : List α × List α × List α}, TortoiseNodupPopStackStep c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen TortoiseNodupPopStackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hst i₀ s₀ o₀ hi hs ho
    cases hst with
    | push x inp s o hx =>
      cases hi with
      | cons _ hi' => exact ⟨i₀, s₀, o₀, .refl, hi', hs.cons x, ho⟩
      | cons_cons _ hi' =>
        exact ⟨_, x :: s₀, o₀, .single (.push x _ s₀ o₀ fun h ↦ hx (hs.mem h)),
          hi', hs.cons_cons x, ho⟩
    | popAll top inp s o =>
      cases s₀ with
      | nil =>
        exact ⟨i₀, [], o₀, .refl, hi, .slnil, ho.trans (List.sublist_append_left o (top :: s))⟩
      | cons t s₀' =>
        exact ⟨i₀, [], o₀ ++ t :: s₀', .single (.popAll t i₀ s₀' o₀), hi, .slnil, ho.append hs⟩
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen TortoiseNodupPopStackStep c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen TortoiseNodupPopStackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact fun hi hs ho ↦ ⟨_, _, _, .refl, hi, hs, ho⟩
    | tail _ hst ih =>
      intro i₀ s₀ o₀ hi hs ho
      obtain ⟨i₁, s₁, o₁, hr₁, hi₁, hs₁, ho₁⟩ := ih hi hs ho
      obtain ⟨i₂, s₂, o₂, hr₂, hi₂, hs₂, ho₂⟩ := hstep hst hi₁ hs₁ ho₁
      exact ⟨i₂, s₂, o₂, hr₁.trans hr₂, hi₂, hs₂, ho₂⟩
  obtain ⟨i', s', out', hr, hi', hs', ho'⟩ := hsim hsteps hsub (.refl []) (.refl [])
  cases List.eq_nil_of_sublist_nil hi'
  cases List.eq_nil_of_sublist_nil hs'
  exact ⟨out', hr, hsort.sublist ho'⟩

theorem not_isTortoiseNodupPopStackSortableWord_110 {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) : ¬ IsTortoiseNodupPopStackSortableWord [b, b, a] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | push _ _ _ _ hx => exact (hx List.mem_cons_self).elim
        | popAll _ _ _ _ =>
          have hpop := Relation.ReflTransGen.mono
            (fun _ _ h ↦ tortoiseNodupStep_to_popStackStep h) ([b, a], [], [b]) ([], [], out) hr2
          exact not_lt_of_ge ((popStack_reach_invariant hsort hpop).2 b (by simp) a (by simp)) hab

theorem not_isTortoiseNodupPopStackSortableWord_100 {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) : ¬ IsTortoiseNodupPopStackSortableWord [b, a, a] := by
  rintro ⟨out, hr0, hsort⟩
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | popAll _ _ _ _ =>
          have hpop := Relation.ReflTransGen.mono
            (fun _ _ h ↦ tortoiseNodupStep_to_popStackStep h) ([a, a], [], [b]) ([], [], out) hr2
          exact not_lt_of_ge ((popStack_reach_invariant hsort hpop).2 b (by simp) a (by simp)) hab
        | push _ _ _ _ _ =>
          rcases hr2.cases_head with h0 | ⟨_, hst3, hr3⟩
          · simp at h0
          · cases hst3 with
            | push _ _ _ _ hx => exact (hx List.mem_cons_self).elim
            | popAll _ _ _ _ =>
              have hpop := Relation.ReflTransGen.mono
                (fun _ _ h ↦ tortoiseNodupStep_to_popStackStep h) ([a], [], [a, b])
                ([], [], out) hr3
              exact not_lt_of_ge
                ((popStack_reach_invariant hsort hpop).2 b (by simp) a (by simp)) hab

/-- The literal no-duplicate tortoise pop-stack model accepts the exact same words as the
strictly-decreasing-stack tortoise pop-stack model. -/
theorem isTortoiseNodupPopStackSortableWord_iff_isTortoisePopStackSortableWord
    {α : Type*} [LinearOrder α] {w : List α} :
    IsTortoiseNodupPopStackSortableWord w ↔ IsTortoisePopStackSortableWord w := by
  constructor
  · intro hw
    rw [isTortoisePopStackSortableWord_iff_avoids]
    have hpop := isPopStackSortableWord_iff_avoids.mp hw.isPopStackSortableWord
    refine ⟨hpop.1, hpop.2.1, fun hc ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨i, j, k, hij, hjk, hk, hki, hij_eq⟩ := wordContains_110_iff.mp hc
      have hsub := sublist_triple_of_lt w hij hjk hk
      rw [← hij_eq] at hsub
      exact not_isTortoiseNodupPopStackSortableWord_110 hki (hw.sublist hsub)
    · obtain ⟨i, j, k, hij, hjk, hk, hji, hjk_eq⟩ := wordContains_100_iff.mp hc
      have hsub := sublist_triple_of_lt w hij hjk hk
      rw [← hjk_eq] at hsub
      exact not_isTortoiseNodupPopStackSortableWord_100 hji (hw.sublist hsub)
  · rintro ⟨out, hr, hsort⟩
    refine ⟨out, ?_, hsort⟩
    have hlift : ∀ {c₁ c₂ : List α × List α × List α},
        Relation.ReflTransGen TortoisePopStackStep c₁ c₂ → c₁.2.1.Pairwise (· < ·) →
        Relation.ReflTransGen TortoiseNodupPopStackStep c₁ c₂ := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | head hst _ ih =>
        intro hpw
        cases hst with
        | push x inp s out hx =>
          have hxs : ∀ y ∈ s, x < y := by
            cases s with
            | nil => intro _ hy; simp at hy
            | cons top rest =>
              intro y hy
              have hxtop : x < top := hx top rfl
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hxtop
              · exact hxtop.trans ((List.pairwise_cons.mp hpw).1 y hy')
          have hx_not : x ∉ s := fun hmem ↦ (lt_irrefl x (hxs x hmem)).elim
          exact .head (.push x inp s out hx_not) (ih (List.pairwise_cons.mpr ⟨hxs, hpw⟩))
        | popAll top inp s out =>
          exact .head (.popAll top inp s out) (ih List.Pairwise.nil)
    exact hlift hr List.Pairwise.nil

/-- A word is tortoise no-duplicate pop-stack sortable if and only if it avoids `120`, `201`,
`110`, and `100`. -/
theorem isTortoiseNodupPopStackSortableWord_iff_avoids {α : Type*} [LinearOrder α] {w : List α} :
    IsTortoiseNodupPopStackSortableWord w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
      WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([1, 1, 0] : List ℕ) ∧
      WordAvoids w ([1, 0, 0] : List ℕ) :=
  isTortoiseNodupPopStackSortableWord_iff_isTortoisePopStackSortableWord.trans
    isTortoisePopStackSortableWord_iff_avoids

/-! ### 6. Canonical pop-stack sorting bridges -/

abbrev _root_.List.decreasingRuns {α : Type*} [LinearOrder α] (l : List α) : List (List α) :=
  PaperLib.List.decreasingRuns l

theorem wordLayers_eq_decreasingRuns_of_nodup {α : Type*} [LinearOrder α]
    {w : List α} (hw : w.Nodup) : wordLayers w = w.decreasingRuns := by
  have hgt : ∀ r ∈ wordLayers w, r.Pairwise (· > ·) := fun r hr ↦
    ((mem_wordLayers_pairwise_ge hr).and (List.nodup_iff_pairwise_ne.mp
      ((List.nodup_flatten.mp ((wordLayers_flatten w).symm ▸ hw)).1 r hr))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2.symm
  simpa only [wordLayers_flatten] using (PaperLib.List.decreasingRuns_flatten_eq
    (fun _ h ↦ mem_wordLayers_nonempty h) hgt ((wordLayers_isChain_last_lt_head w).imp
      fun _ _ h h₁ h₂ ↦ (h _ (List.getLast?_eq_some_getLast h₁) _
        (List.head?_eq_some_head h₂)).le)).symm

abbrev _root_.List.popStackSort {α : Type*} [LinearOrder α] (l : List α) : List α :=
  PaperLib.List.popStackSort l

abbrev _root_.Equiv.Perm.popStackSort {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  PaperLib.Equiv.Perm.popStackSort p

abbrev _root_.Equiv.Perm.IsPopStackSortable {n : ℕ} (t : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  PaperLib.Equiv.Perm.IsPopStackSortable t p

theorem popStackSortAlg_eq_list_popStackSort_of_nodup {α : Type*} [LinearOrder α]
    {w : List α} (hw : w.Nodup) : popStackSortAlg w = w.popStackSort := by
  have hgt : ∀ r ∈ wordLayers w, r.Pairwise (· > ·) := fun r hr ↦
    ((mem_wordLayers_pairwise_ge hr).and (List.nodup_iff_pairwise_ne.mp
      ((List.nodup_flatten.mp ((wordLayers_flatten w).symm ▸ hw)).1 r hr))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2.symm
  have hdr : wordLayers w = PaperLib.List.decreasingRuns w := by
    simpa only [wordLayers_flatten] using (PaperLib.List.decreasingRuns_flatten_eq
      (fun _ h ↦ mem_wordLayers_nonempty h) hgt ((wordLayers_isChain_last_lt_head w).imp
        fun _ _ h h₁ h₂ ↦ (h _ (List.getLast?_eq_some_getLast h₁) _
          (List.head?_eq_some_head h₂)).le)).symm
  rw [popStackSortAlg_eq_flatMap_reverse, _root_.List.popStackSort,
    PaperLib.List.popStackSort_def, hdr]
  rfl

theorem popStackSortAlg_ofFn_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    popStackSortAlg (List.ofFn π) = List.ofFn π.popStackSort := by
  rw [popStackSortAlg_eq_list_popStackSort_of_nodup (List.nodup_ofFn.mpr π.injective),
    PaperLib.Equiv.Perm.ofFn_popStackSort]

theorem isPopStackSortableWord_ofFn_iff_isPopStackSortable {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPopStackSortableWord (List.ofFn π) ↔ π.IsPopStackSortable 1 := by
  rw [isPopStackSortableWord_iff_isSortedWord_popStackSortAlg, popStackSortAlg_ofFn_eq,
    isSortedWord_iff, _root_.Equiv.Perm.IsPopStackSortable,
    PaperLib.Equiv.Perm.isPopStackSortable_iff, Function.iterate_one]
  set σ := π.popStackSort
  have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hpw : (List.ofFn σ).Pairwise (· ≤ ·) ↔ (List.ofFn σ).Pairwise (· < ·) :=
    ⟨fun h ↦ (h.and (List.nodup_iff_pairwise_ne.mp hnodup)).imp
      fun hxy ↦ lt_of_le_of_ne hxy.1 hxy.2, fun h ↦ h.imp le_of_lt⟩
  rw [hpw, ← PaperLib.List.popStackSort_eq_self_iff_pairwise_lt_of_nodup hnodup,
    ← PaperLib.Equiv.Perm.ofFn_popStackSort, List.ofFn_injective.eq_iff,
    DFunLike.coe_injective.eq_iff, PaperLib.Equiv.Perm.popStackSort_eq_self_iff_eq_one]

theorem perm_isPopStackSortable_one_iff_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.IsPopStackSortable 1 ↔
      π.AvoidsPattern PatternPerm.perm231 ∧ π.AvoidsPattern PatternPerm.perm312 :=
  (isPopStackSortableWord_ofFn_iff_isPopStackSortable π).symm.trans
    (perm_isPopStackSortableWord_iff π)

theorem popStackSortAlg_ne_list_popStackSort_witness :
    popStackSortAlg [2, 1, 1, 0] ≠ ([2, 1, 1, 0] : List ℕ).popStackSort := by decide

end Papers.arxiv_2401_06662

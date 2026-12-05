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

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Countable

import Mathlib.Tactic.Ring

/-!
# Foundations for Paperfolding Words, Tape Alphabets, and Associated Sequences

Foundational definitions and structural APIs for Jeffrey Shallit,
*Runs in Paperfolding Sequences* (`arXiv:2412.17930`, `arxiv2.tex`,
Sections 1–2):

1. **Unfolding and Walnut tape alphabets**: `FoldSym` (encoding `{-1, 0, 1}`), valid unfolding
   lists and sequences `IsUnfoldingList` and `IsUnfoldingSeq` over `{-1, 1}`, prefix extraction
   `seqPrefix`, and trailing-zero padded encodings `padFoldSym` / `IsFoldSymEncoding`.
2. **Paperfolding words and infinite limits**: `pfWord`, `pfAt`,
   and `infPfWord`, matching `P_\epsilon = \epsilon` and
   `P_{{\bf f} a} = P_{\bf f}\, a\, (-P_{\bf f}^R)`, exact length `|P_{\bf f}| = 2^{|{\bf f}|} - 1`,
   prefix stabilization, reflection indexing, `P_{\bf f}[2^n] = f_n`, and Table 1 examples
   (`regularPf_examples_tab1`).
3. **Associated unfolding sequences**: `assocList` (`|g| = |f| - 1` for
   `|f| ≥ 2`) and `assocSeq`, together with prefix compatibility.

## Main declarations

- `FoldSym`, `IsUnfoldingList`, `IsUnfoldingSeq`, `seqPrefix`, `padFoldSym`, `IsFoldSymEncoding`.
- `pfWord`, `pfAt`, `infPfWord`, `length_pfWord`, `pfWord_getElem_two_pow_sub_one`,
  `infPfWord_two_pow`, `eq_infPfWord_of_forall_prefix`, `infPfWord_injective`,
  `uncountable_infPfWords`.
- `assocList`, `assocSeq`, `seqPrefix_assocSeq`.
- `regularUnfolding`, `regularPf_examples_tab1`.

## Source correspondence

Corresponds to `arxiv2.tex` (`arXiv:2412.17930v2`):
- Section 1 (`\label{fund}`, `arxiv2.tex:65`, `84-137`): `pfWord`, `pfAt`,
  `infPfWord`, `infPfWord_injective`, `uncountable_infPfWords`, `regularPf_examples_tab1`.
- Section 2 (`\label{eq1}`, `arxiv2.tex:255-278`, `397-406`): `FoldSym`, `IsFoldSymEncoding`,
  `assocList`, `assocSeq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section AlphabetAndEncoding

/-- Three-letter Walnut alphabet `{-1, 0, 1}` used for trailing-zero padded unfolding
instructions (`neg ↦ -1`, `zero ↦ 0`, `pos ↦ 1`). -/
inductive FoldSym : Type
  | neg : FoldSym
  | zero : FoldSym
  | pos : FoldSym
  deriving DecidableEq, Repr

instance instFintypeFoldSym : Fintype FoldSym where
  elems := ⟨↑([FoldSym.neg, FoldSym.zero, FoldSym.pos] : List FoldSym), by decide⟩
  complete s := by cases s <;> decide

/-- Integer value `-1`, `0`, or `1` represented by a `FoldSym` symbol. -/
def FoldSym.toInt : FoldSym → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

lemma FoldSym.toInt_def (s : FoldSym) :
    s.toInt = match s with | .neg => -1 | .zero => 0 | .pos => 1 := by
  cases s <;> rfl

@[simp, grind =] lemma FoldSym.toInt_neg : FoldSym.neg.toInt = -1 := rfl
@[simp, grind =] lemma FoldSym.toInt_zero : FoldSym.zero.toInt = 0 := rfl
@[simp, grind =] lemma FoldSym.toInt_pos : FoldSym.pos.toInt = 1 := rfl

lemma FoldSym.toInt_mem_of_ne_zero {s : FoldSym} (hs : s ≠ .zero) :
    s.toInt = 1 ∨ s.toInt = -1 := by
  cases s with
  | neg => right; rfl
  | zero => exact (hs rfl).elim
  | pos => left; rfl

/-- Encodes `1 ↦ pos`, `-1 ↦ neg`, and other integers to `zero`. -/
def FoldSym.ofInt (a : ℤ) : FoldSym :=
  if a = 1 then .pos else if a = -1 then .neg else .zero

lemma FoldSym.ofInt_def (a : ℤ) :
    FoldSym.ofInt a = if a = 1 then .pos else if a = -1 then .neg else .zero := rfl

@[simp, grind =] lemma FoldSym.ofInt_one : FoldSym.ofInt 1 = .pos := rfl
@[simp, grind =] lemma FoldSym.ofInt_neg_one : FoldSym.ofInt (-1) = .neg := rfl
@[simp, grind =] lemma FoldSym.ofInt_zero : FoldSym.ofInt 0 = .zero := rfl

@[simp, grind =] lemma FoldSym.ofInt_toInt (s : FoldSym) : FoldSym.ofInt s.toInt = s := by
  cases s <;> rfl

lemma FoldSym.toInt_ofInt {a : ℤ} (ha : a = 1 ∨ a = -1 ∨ a = 0) :
    (FoldSym.ofInt a).toInt = a := by
  rcases ha with rfl | rfl | rfl <;> rfl

lemma FoldSym.ofInt_eq_zero_iff {a : ℤ} :
    FoldSym.ofInt a = .zero ↔ a ≠ 1 ∧ a ≠ -1 := by
  rw [FoldSym.ofInt_def]
  split_ifs <;> simp_all

lemma FoldSym.ofInt_ne_zero_of_mem {a : ℤ} (ha : a = 1 ∨ a = -1) : FoldSym.ofInt a ≠ .zero := by
  rcases ha with rfl | rfl <;> decide

/-- Predicate asserting that every symbol of a finite list `f : List ℤ` lies in `{-1, 1}`. -/
def IsUnfoldingList (f : List ℤ) : Prop :=
  ∀ a ∈ f, a = 1 ∨ a = -1

lemma isUnfoldingList_def (f : List ℤ) :
    IsUnfoldingList f = ∀ a ∈ f, a = 1 ∨ a = -1 := rfl

@[grind =] lemma isUnfoldingList_iff {f : List ℤ} :
    IsUnfoldingList f ↔ ∀ a ∈ f, a = 1 ∨ a = -1 := Iff.rfl

instance instDecidablePredIsUnfoldingList : DecidablePred IsUnfoldingList :=
  fun f ↦ inferInstanceAs (Decidable (∀ a ∈ f, a = 1 ∨ a = -1))

@[simp] lemma isUnfoldingList_nil : IsUnfoldingList [] := fun _ h ↦ by simp at h

@[simp] lemma isUnfoldingList_cons {a : ℤ} {f : List ℤ} :
    IsUnfoldingList (a :: f) ↔ (a = 1 ∨ a = -1) ∧ IsUnfoldingList f := by
  simp [IsUnfoldingList]

@[simp] lemma isUnfoldingList_append {f g : List ℤ} :
    IsUnfoldingList (f ++ g) ↔ IsUnfoldingList f ∧ IsUnfoldingList g := by
  simp [IsUnfoldingList, or_imp, forall_and]

lemma IsUnfoldingList.getElem {f : List ℤ} (hf : IsUnfoldingList f) {i : ℕ} (hi : i < f.length) :
    f[i] = 1 ∨ f[i] = -1 :=
  hf _ (List.getElem_mem hi)

lemma IsUnfoldingList.reverse {f : List ℤ} (hf : IsUnfoldingList f) :
    IsUnfoldingList f.reverse := fun a ha ↦ hf a (List.mem_reverse.mp ha)

lemma IsUnfoldingList.take {f : List ℤ} (hf : IsUnfoldingList f) (m : ℕ) :
    IsUnfoldingList (f.take m) := fun a ha ↦ hf a (List.mem_of_mem_take ha)

lemma IsUnfoldingList.drop {f : List ℤ} (hf : IsUnfoldingList f) (m : ℕ) :
    IsUnfoldingList (f.drop m) := fun a ha ↦ hf a (List.mem_of_mem_drop ha)

lemma IsUnfoldingList.map_neg {f : List ℤ} (hf : IsUnfoldingList f) :
    IsUnfoldingList (f.map (-·)) := fun _ hx ↦ by
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases hf a ha with rfl | rfl <;> simp

lemma IsUnfoldingList.map_mul {f : List ℤ} {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hf : IsUnfoldingList f) : IsUnfoldingList (f.map (c * ·)) := by
  rcases hc with rfl | rfl
  · simpa using hf
  · simpa using hf.map_neg

/-- Predicate asserting that an infinite unfolding instruction sequence `f : ℕ → ℤ` takes
values in `{-1, 1}`. -/
def IsUnfoldingSeq (f : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, f i = 1 ∨ f i = -1

lemma isUnfoldingSeq_def (f : ℕ → ℤ) :
    IsUnfoldingSeq f = ∀ i : ℕ, f i = 1 ∨ f i = -1 := rfl

@[simp, grind =] lemma isUnfoldingSeq_iff {f : ℕ → ℤ} :
    IsUnfoldingSeq f ↔ ∀ i : ℕ, f i = 1 ∨ f i = -1 := Iff.rfl

lemma IsUnfoldingSeq.tail {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    IsUnfoldingSeq (fun i ↦ f (i + 1)) := fun i ↦ hf (i + 1)

lemma IsUnfoldingSeq.shift {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (k : ℕ) :
    IsUnfoldingSeq (fun i ↦ f (i + k)) := fun i ↦ hf (i + k)

/-- Finite length-`m` prefix `[f 0, …, f (m - 1)]` of an infinite unfolding sequence. -/
def seqPrefix (f : ℕ → ℤ) (m : ℕ) : List ℤ :=
  List.ofFn fun i : Fin m ↦ f i

lemma seqPrefix_def (f : ℕ → ℤ) (m : ℕ) :
    seqPrefix f m = List.ofFn fun i : Fin m ↦ f i := rfl

@[simp, grind =] lemma length_seqPrefix (f : ℕ → ℤ) (m : ℕ) : (seqPrefix f m).length = m := by
  simp [seqPrefix]

@[simp, grind =] lemma seqPrefix_zero (f : ℕ → ℤ) : seqPrefix f 0 = [] := rfl

@[simp, grind =] lemma seqPrefix_one (f : ℕ → ℤ) : seqPrefix f 1 = [f 0] := rfl

@[simp, grind =] lemma getElem_seqPrefix (f : ℕ → ℤ) (m i : ℕ)
    (hi : i < (seqPrefix f m).length) :
    (seqPrefix f m)[i] = f i := by
  simp [seqPrefix]

lemma seqPrefix_succ (f : ℕ → ℤ) (m : ℕ) :
    seqPrefix f (m + 1) = seqPrefix f m ++ [f m] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [length_seqPrefix] at hi
  rw [getElem_seqPrefix, List.getElem_append]
  split_ifs with hlt
  · rw [length_seqPrefix] at hlt
    rw [getElem_seqPrefix]
  · rw [length_seqPrefix] at hlt
    have him : i = m := by omega
    subst him
    simp

lemma seqPrefix_cons (f : ℕ → ℤ) (m : ℕ) :
    seqPrefix f (m + 1) = f 0 :: seqPrefix (fun i ↦ f (i + 1)) m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [length_seqPrefix] at hi
  rw [getElem_seqPrefix]
  cases i with
  | zero => rfl
  | succ j => simp [getElem_seqPrefix]

lemma seqPrefix_take {f : ℕ → ℤ} {m n : ℕ} (hmn : m ≤ n) :
    (seqPrefix f n).take m = seqPrefix f m := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hmn]) fun i hi _ ↦ ?_
  simp [seqPrefix]

lemma IsUnfoldingSeq.isUnfoldingList_seqPrefix {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (m : ℕ) :
    IsUnfoldingList (seqPrefix f m) := fun _ ha ↦ by
  rcases List.mem_ofFn.mp (by simpa [seqPrefix] using ha) with ⟨i, rfl⟩
  exact hf i

/-- Encodes a finite unfolding list `f : List ℤ` over `FoldSym` padded with trailing `.zero`s
to target tape length `len`. -/
def padFoldSym (len : ℕ) (f : List ℤ) : List FoldSym :=
  f.map FoldSym.ofInt ++ List.replicate (len - f.length) .zero

lemma padFoldSym_def (len : ℕ) (f : List ℤ) :
    padFoldSym len f = f.map FoldSym.ofInt ++ List.replicate (len - f.length) .zero := rfl

@[simp, grind =] lemma length_padFoldSym {len : ℕ} {f : List ℤ} (hf : f.length ≤ len) :
    (padFoldSym len f).length = len := by
  simp [padFoldSym_def, hf]

/-- Predicate asserting that `w : List FoldSym` encodes a valid unfolding instruction list `f`
with arbitrarily many trailing `.zero` padding symbols (and no internal zeros). -/
def IsFoldSymEncoding (w : List FoldSym) (f : List ℤ) : Prop :=
  IsUnfoldingList f ∧ ∃ k : ℕ, w = f.map FoldSym.ofInt ++ List.replicate k .zero

lemma isFoldSymEncoding_def (w : List FoldSym) (f : List ℤ) :
    IsFoldSymEncoding w f =
      (IsUnfoldingList f ∧ ∃ k : ℕ, w = f.map FoldSym.ofInt ++ List.replicate k .zero) := rfl

lemma isFoldSymEncoding_padFoldSym {len : ℕ} {f : List ℤ} (hf : IsUnfoldingList f) :
    IsFoldSymEncoding (padFoldSym len f) f :=
  ⟨hf, len - f.length, rfl⟩

lemma isFoldSymEncoding_append_zeros {w : List FoldSym} {f : List ℤ}
    (h : IsFoldSymEncoding w f) (k : ℕ) :
    IsFoldSymEncoding (w ++ List.replicate k .zero) f := by
  rcases h with ⟨hf, m, rfl⟩
  exact ⟨hf, m + k, by rw [List.append_assoc, List.replicate_append_replicate]⟩

lemma IsFoldSymEncoding.isUnfoldingList {w : List FoldSym} {f : List ℤ}
    (h : IsFoldSymEncoding w f) : IsUnfoldingList f :=
  h.1

lemma IsFoldSymEncoding.length_le {w : List FoldSym} {f : List ℤ}
    (h : IsFoldSymEncoding w f) : f.length ≤ w.length := by
  rcases h with ⟨_, k, rfl⟩
  simp

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} {i j : ℕ}
    (hl : l₁ = l₂) (hij : i = j) (h1 : i < l₁.length) (h2 : j < l₂.length) :
    l₁[i]'h1 = l₂[j]'h2 := by
  subst hl
  subst hij
  rfl

lemma IsFoldSymEncoding.getElem_lt {w : List FoldSym} {f : List ℤ}
    (h : IsFoldSymEncoding w f) {i : ℕ} (hi : i < f.length) :
    w[i]'(lt_of_lt_of_le hi h.length_le) = FoldSym.ofInt f[i] := by
  have hlen : f.length ≤ w.length := h.length_le
  rcases h with ⟨_, k, hw⟩
  have hi_app : i < (f.map FoldSym.ofInt ++ List.replicate k FoldSym.zero).length := by
    simp; omega
  calc
    w[i]'(lt_of_lt_of_le hi hlen) =
        (f.map FoldSym.ofInt ++ List.replicate k FoldSym.zero)[i]'hi_app :=
      list_getElem_congr hw rfl _ hi_app
    _ = (f.map FoldSym.ofInt)[i]'(by simp [hi]) := List.getElem_append_left (by simp [hi])
    _ = FoldSym.ofInt f[i] := by simp

lemma IsFoldSymEncoding.getElem_ge {w : List FoldSym} {f : List ℤ}
    (h : IsFoldSymEncoding w f) {i : ℕ} (hfi : f.length ≤ i) (hi : i < w.length) :
    w[i] = .zero := by
  rcases h with ⟨_, k, hw⟩
  have hi_app : i < (f.map FoldSym.ofInt ++ List.replicate k FoldSym.zero).length := by
    simpa [hw] using hi
  calc
    w[i] = (f.map FoldSym.ofInt ++ List.replicate k FoldSym.zero)[i]'hi_app :=
      list_getElem_congr hw rfl hi hi_app
    _ = (List.replicate k FoldSym.zero)[i - (f.map FoldSym.ofInt).length]'(by
          simp only [List.length_append, List.length_map, List.length_replicate] at hi_app
          simp; omega) :=
      List.getElem_append_right (by simpa using hfi)
    _ = .zero := by simp

lemma isFoldSymEncoding_unique {w : List FoldSym} {f₁ f₂ : List ℤ}
    (h1 : IsFoldSymEncoding w f₁) (h2 : IsFoldSymEncoding w f₂) : f₁ = f₂ := by
  rcases h1 with ⟨hf₁, k₁, hw1⟩
  rcases h2 with ⟨hf₂, k₂, hw2⟩
  have hstrip : ∀ (g : List ℤ) (k : ℕ), IsUnfoldingList g →
      (g.map FoldSym.ofInt ++ List.replicate k FoldSym.zero).takeWhile (· ≠ FoldSym.zero) =
        g.map FoldSym.ofInt := fun g k hg ↦ by
    induction g with
    | nil => cases k <;> simp
    | cons a g' ih =>
      have ha0 : FoldSym.ofInt a ≠ FoldSym.zero :=
        FoldSym.ofInt_ne_zero_of_mem (hg a List.mem_cons_self)
      simp only [List.map_cons, List.cons_append, List.takeWhile_cons, decide_eq_true_eq,
        ne_eq, ha0, not_false_eq_true, ↓reduceIte]
      rw [ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb)]
  have heq_map : f₁.map FoldSym.ofInt = f₂.map FoldSym.ofInt := by
    rw [← hstrip f₁ k₁ hf₁, ← hw1, hw2, hstrip f₂ k₂ hf₂]
  have hinj : f₁.length = f₂.length := by
    have := congrArg List.length heq_map
    simpa using this
  refine List.ext_getElem hinj fun i hi1 hi2 ↦ ?_
  have hget : (f₁.map FoldSym.ofInt)[i]'(by simpa using hi1) =
      (f₂.map FoldSym.ofInt)[i]'(by simpa using hi2) := by
    simp only [heq_map]
  simp only [List.getElem_map] at hget
  have hto := congrArg FoldSym.toInt hget
  have hv1 : f₁[i] = 1 ∨ f₁[i] = -1 ∨ f₁[i] = 0 := by
    rcases hf₁.getElem hi1 with h | h <;> simp [h]
  have hv2 : f₂[i] = 1 ∨ f₂[i] = -1 ∨ f₂[i] = 0 := by
    rcases hf₂.getElem hi2 with h | h <;> simp [h]
  rwa [FoldSym.toInt_ofInt hv1, FoldSym.toInt_ofInt hv2] at hto

end AlphabetAndEncoding

section PaperfoldingWords

/-- The finite paperfolding word `P_{\bf f}` specified by `f : List ℤ`, defined by
`P_\epsilon = \epsilon` and `P_{{\bf f} a} = P_{\bf f}\, a\, (-P_{\bf f}^R)`. -/
def pfWord (f : List ℤ) : List ℤ :=
  f.foldl (fun w a ↦ w ++ a :: (w.reverse.map (-·))) []

lemma pfWord_def (f : List ℤ) :
    pfWord f = f.foldl (fun w a ↦ w ++ a :: (w.reverse.map (-·))) [] := rfl

@[simp, grind =] lemma pfWord_nil : pfWord [] = [] := rfl

lemma pfWord_append_singleton (f : List ℤ) (a : ℤ) :
    pfWord (f ++ [a]) = pfWord f ++ a :: ((pfWord f).reverse.map (-·)) := by
  simp [pfWord, List.foldl_append]

@[simp, grind =] lemma pfWord_singleton (a : ℤ) : pfWord [a] = [a] := by
  simpa using pfWord_append_singleton [] a

private lemma list_reverse_induction {α : Type*} {P : List α → Prop} (h0 : P [])
    (hsnoc : ∀ g a, P g → P (g ++ [a])) (f : List α) : P f := by
  have hrev : ∀ r : List α, P r.reverse := fun r ↦ by
    induction r with
    | nil => simpa using h0
    | cons a g ih =>
      rw [List.reverse_cons]
      exact hsnoc g.reverse a ih
  simpa using hrev f.reverse

@[simp, grind =] lemma length_pfWord (f : List ℤ) : (pfWord f).length = 2 ^ f.length - 1 := by
  refine list_reverse_induction (P := fun l ↦ (pfWord l).length = 2 ^ l.length - 1) ?_ ?_ f
  · simp
  · intro g a ih
    rw [pfWord_append_singleton, List.length_append, List.length_cons, List.length_map,
      List.length_reverse, ih, List.length_append, List.length_singleton, pow_succ]
    have hpos : 1 ≤ 2 ^ g.length := Nat.one_le_two_pow
    omega

lemma pfWord_ne_nil {f : List ℤ} (hf : f ≠ []) : pfWord f ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, length_pfWord]
  have h2 : 2 ≤ 2 ^ f.length := Nat.le_self_pow (List.length_pos_of_ne_nil hf).ne' 2
  omega

lemma pfWord_prefix_append_singleton (f : List ℤ) (a : ℤ) :
    pfWord f <+: pfWord (f ++ [a]) := by
  rw [pfWord_append_singleton]
  exact List.prefix_append _ _

lemma pfWord_prefix_take {f : List ℤ} {m n : ℕ} (hmn : m ≤ n) :
    pfWord (f.take m) <+: pfWord (f.take n) := by
  have hrec : ∀ k, pfWord (f.take m) <+: pfWord (f.take (m + k)) := fun k ↦ by
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih =>
      by_cases hlt : m + k < f.length
      · rw [show m + (k + 1) = (m + k) + 1 by omega, List.take_succ_eq_append_getElem hlt,
          pfWord_append_singleton]
        exact ih.trans (List.prefix_append _ _)
      · have hge : f.length ≤ m + k := by omega
        have htake1 : f.take (m + (k + 1)) = f := List.take_of_length_le (by omega)
        have htake2 : f.take (m + k) = f := List.take_of_length_le hge
        rw [htake1]
        rw [htake2] at ih
        exact ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact hrec k

lemma pfWord_prefix_seqPrefix {f : ℕ → ℤ} {m n : ℕ} (hmn : m ≤ n) :
    pfWord (seqPrefix f m) <+: pfWord (seqPrefix f n) := by
  have htake : (seqPrefix f n).take m = seqPrefix f m := seqPrefix_take hmn
  have hlen : (seqPrefix f n).take n = seqPrefix f n :=
    List.take_of_length_le (length_seqPrefix f n).le
  calc
    pfWord (seqPrefix f m) = pfWord ((seqPrefix f n).take m) := by rw [htake]
    _ <+: pfWord ((seqPrefix f n).take n) := pfWord_prefix_take hmn
    _ = pfWord (seqPrefix f n) := by rw [hlen]

lemma pfWord_getElem_of_prefix {f g : List ℤ} (hfg : pfWord f <+: pfWord g) {i : ℕ}
    (hi : i < (pfWord f).length) :
    (pfWord g)[i]'(lt_of_lt_of_le hi hfg.length_le) = (pfWord f)[i] :=
  (hfg.getElem hi).symm

lemma pfWord_getElem_append_singleton_lt (g : List ℤ) (a : ℤ) {i : ℕ}
    (hi : i < 2 ^ g.length - 1) :
    (pfWord (g ++ [a]))[i]'(by
      rw [length_pfWord, List.length_append, List.length_singleton, pow_succ]
      have h1 : 1 ≤ 2 ^ g.length := Nat.one_le_two_pow
      omega) = (pfWord g)[i]'(by rw [length_pfWord]; exact hi) := by
  have hi' : i < (pfWord g).length := by rw [length_pfWord]; exact hi
  exact pfWord_getElem_of_prefix (pfWord_prefix_append_singleton g a) hi'

lemma pfWord_getElem_mid (f : List ℤ) (a : ℤ) :
    (pfWord (f ++ [a]))[2 ^ f.length - 1]'(by
      rw [length_pfWord, List.length_append, List.length_singleton, pow_succ]
      have h1 : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
      omega) = a := by
  have hidx : 2 ^ f.length - 1 = (pfWord f).length := (length_pfWord f).symm
  have hlen_app : 2 ^ f.length - 1 < (pfWord f ++ a :: ((pfWord f).reverse.map (-·))).length := by
    rw [List.length_append, List.length_cons, List.length_map, List.length_reverse, length_pfWord]
    have h1 : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
    omega
  calc
    (pfWord (f ++ [a]))[2 ^ f.length - 1]'(by
        rw [length_pfWord, List.length_append, List.length_singleton, pow_succ]
        have h1 : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
        omega) =
        (pfWord f ++ a :: ((pfWord f).reverse.map (-·)))[2 ^ f.length - 1]'hlen_app :=
      list_getElem_congr (pfWord_append_singleton f a) rfl _ hlen_app
    _ = (a :: ((pfWord f).reverse.map (-·)))[2 ^ f.length - 1 - (pfWord f).length]'(by
          rw [length_pfWord, List.length_cons]; omega) :=
      List.getElem_append_right (by omega)
    _ = (a :: ((pfWord f).reverse.map (-·)))[0]'(by simp) :=
      list_getElem_congr rfl (by omega) _ _
    _ = a := rfl

lemma pfWord_getElem_append_singleton_gt (g : List ℤ) (a : ℤ) {j : ℕ}
    (hj : j < 2 ^ g.length - 1) :
    (pfWord (g ++ [a]))[2 ^ g.length + j]'(by
      rw [length_pfWord, List.length_append, List.length_singleton, pow_succ]
      omega) = -((pfWord g)[2 ^ g.length - 2 - j]'(by rw [length_pfWord]; omega)) := by
  have hlen : (pfWord g).length = 2 ^ g.length - 1 := length_pfWord g
  have h1 : 1 ≤ 2 ^ g.length := Nat.one_le_two_pow
  have hlen_app :
      2 ^ g.length + j < (pfWord g ++ a :: ((pfWord g).reverse.map (-·))).length := by
    rw [List.length_append, List.length_cons, List.length_map, List.length_reverse, hlen]
    omega
  have hge : (pfWord g).length ≤ 2 ^ g.length + j := by omega
  have hmem : j < ((pfWord g).reverse.map (-·)).length := by
    rw [List.length_map, List.length_reverse, hlen]; omega
  calc
    (pfWord (g ++ [a]))[2 ^ g.length + j]'(by
        rw [length_pfWord, List.length_append, List.length_singleton, pow_succ]
        omega) =
        (pfWord g ++ a :: ((pfWord g).reverse.map (-·)))[2 ^ g.length + j]'hlen_app :=
      list_getElem_congr (pfWord_append_singleton g a) rfl _ hlen_app
    _ = (a :: ((pfWord g).reverse.map (-·)))[2 ^ g.length + j - (pfWord g).length]'(by
          rw [List.length_cons]; omega) := List.getElem_append_right hge
    _ = (a :: ((pfWord g).reverse.map (-·)))[j + 1]'(by
          rw [List.length_cons]; omega) :=
      list_getElem_congr rfl (by omega) _ _
    _ = ((pfWord g).reverse.map (-·))[j]'hmem := by simp
    _ = -(((pfWord g).reverse)[j]'(by rw [List.length_reverse, hlen]; omega)) := by simp
    _ = -((pfWord g)[(pfWord g).length - 1 - j]'(by rw [hlen]; omega)) := by
      rw [List.getElem_reverse]
    _ = -((pfWord g)[2 ^ g.length - 2 - j]'(by rw [hlen]; omega)) :=
      congrArg (-·) (list_getElem_congr rfl (by omega) _ _)

lemma pfWord_getElem_two_pow_sub_one {f : List ℤ} {n : ℕ} (hn : n < f.length) :
    (pfWord f)[2 ^ n - 1]'(by
      rw [length_pfWord]
      have hlt : 2 ^ n < 2 ^ f.length := Nat.pow_lt_pow_right (by omega) hn
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega) = f[n] := by
  refine list_reverse_induction (P := fun l ↦ ∀ n (hn : n < l.length),
      (pfWord l)[2 ^ n - 1]'(by
        rw [length_pfWord]
        have hlt : 2 ^ n < 2 ^ l.length := Nat.pow_lt_pow_right (by omega) hn
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega) = l[n]) ?_ ?_ f n hn
  · intro n hn
    simp at hn
  · intro g a ih m hm
    rw [List.length_append, List.length_singleton] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · have hi : 2 ^ m - 1 < 2 ^ g.length - 1 := by
        have hpow : 2 ^ m < 2 ^ g.length := Nat.pow_lt_pow_right (by omega) hlt
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      rw [pfWord_getElem_append_singleton_lt g a hi, ih m hlt, List.getElem_append_left hlt]
    · rw [pfWord_getElem_mid g a, List.getElem_append_right le_rfl]
      simp

lemma pfWord_getElem_zero {f : List ℤ} (hf : f ≠ []) :
    (pfWord f)[0]'(by
      rw [length_pfWord]
      have hne : 0 < f.length := List.length_pos_of_ne_nil hf
      have h1 : 2 ≤ 2 ^ f.length := Nat.le_self_pow hne.ne' 2
      omega) = f[0]'(List.length_pos_of_ne_nil hf) := by
  simpa using pfWord_getElem_two_pow_sub_one (f := f) (n := 0) (List.length_pos_of_ne_nil hf)

lemma pfWord_getLast_eq_neg_head {f : List ℤ} (hf : 2 ≤ f.length) :
    (pfWord f).getLast (pfWord_ne_nil (List.ne_nil_of_length_pos (by omega))) =
      -(f[0]'(by omega)) := by
  rcases f.eq_nil_or_concat with rfl | ⟨g, a, hf_eq⟩
  · simp at hf
  · have hconcat : f = g ++ [a] := by simpa [List.concat_eq_append] using hf_eq
    subst hconcat
    have hg : g ≠ [] := by
      rintro rfl
      simp at hf
    have hpf_g : pfWord g ≠ [] := pfWord_ne_nil hg
    have hrev : (pfWord g).reverse.map (-·) ≠ [] := by simp [hpf_g]
    have hcons : a :: (pfWord g).reverse.map (-·) ≠ [] := List.cons_ne_nil a _
    have hgetlast : (pfWord (g ++ [a])).getLast
        (pfWord_ne_nil (List.ne_nil_of_length_pos (by omega))) =
        (pfWord g ++ a :: (pfWord g).reverse.map (-·)).getLast
          (List.append_ne_nil_of_right_ne_nil _ hcons) := by
      congr 1
      exact pfWord_append_singleton g a
    rw [hgetlast, List.getLast_append_of_ne_nil _ hcons, List.getLast_cons hrev,
      List.getLast_map hrev, List.getLast_reverse, List.head_eq_getElem_zero,
      pfWord_getElem_zero hg, List.getElem_append_left (List.length_pos_of_ne_nil hg)]

lemma IsUnfoldingList.pfWord_mem {f : List ℤ} (hf : IsUnfoldingList f) {x : ℤ}
    (hx : x ∈ pfWord f) : x = 1 ∨ x = -1 := by
  refine list_reverse_induction
    (P := fun l ↦ IsUnfoldingList l → ∀ y, y ∈ pfWord l → y = 1 ∨ y = -1) ?_ ?_ f hf x hx
  · intro _ y hy
    simp at hy
  · intro g a ih hga y hy
    rw [isUnfoldingList_append] at hga
    rw [pfWord_append_singleton, List.mem_append, List.mem_cons, List.mem_map] at hy
    rcases hy with hyg | rfl | ⟨z, hz, rfl⟩
    · exact ih hga.1 _ hyg
    · exact hga.2 _ List.mem_cons_self
    · rcases ih hga.1 z (List.mem_reverse.mp hz) with rfl | rfl <;> simp

lemma IsUnfoldingList.pfWord_ne_zero {f : List ℤ} (hf : IsUnfoldingList f) {x : ℤ}
    (hx : x ∈ pfWord f) : x ≠ 0 := by
  rcases hf.pfWord_mem hx with rfl | rfl <;> decide

/-- `1`-indexed lookup into the finite paperfolding word `pfWord f`, returning `0` out of range. -/
def pfAt (f : List ℤ) (n : ℕ) : ℤ :=
  if 1 ≤ n then (pfWord f).getD (n - 1) 0 else 0

lemma pfAt_def (f : List ℤ) (n : ℕ) :
    pfAt f n = if 1 ≤ n then (pfWord f).getD (n - 1) 0 else 0 := rfl

@[simp, grind =] lemma pfAt_zero (f : List ℤ) : pfAt f 0 = 0 := rfl

lemma pfAt_eq_getElem {f : List ℤ} {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ f.length) :
    pfAt f n = (pfWord f)[n - 1]'(by rw [length_pfWord]; omega) := by
  simp only [pfAt, hn1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [length_pfWord]; omega), Option.getD_some]

lemma pfAt_eq_zero_of_le {f : List ℤ} {n : ℕ} (hn : 2 ^ f.length ≤ n) :
    pfAt f n = 0 := by
  have h1 : 1 ≤ n := Nat.one_le_two_pow.trans hn
  simp only [pfAt, h1, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by rw [length_pfWord]; omega), Option.getD_none]

lemma pfAt_two_pow {f : List ℤ} {n : ℕ} (hn : n < f.length) :
    pfAt f (2 ^ n) = f[n] := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ n < 2 ^ f.length := Nat.pow_lt_pow_right (by omega) hn
  rw [pfAt_eq_getElem h1 h2, pfWord_getElem_two_pow_sub_one hn]

lemma pfAt_one {f : List ℤ} (hf : f ≠ []) :
    pfAt f 1 = f[0]'(List.length_pos_of_ne_nil hf) := by
  simpa using pfAt_two_pow (f := f) (n := 0) (List.length_pos_of_ne_nil hf)

lemma pfAt_append_singleton_mid (g : List ℤ) (a : ℤ) :
    pfAt (g ++ [a]) (2 ^ g.length) = a := by
  rw [pfAt_two_pow (n := g.length) (by simp), List.getElem_append_right le_rfl]
  simp

lemma pfAt_append_singleton_lt {g : List ℤ} (a : ℤ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < 2 ^ g.length) :
    pfAt (g ++ [a]) n = pfAt g n := by
  have h2 : n < 2 ^ (g ++ [a]).length := by
    rw [List.length_append, List.length_singleton, pow_succ]
    omega
  rw [pfAt_eq_getElem hn1 h2, pfAt_eq_getElem hn1 hn2,
    pfWord_getElem_append_singleton_lt g a (by omega)]

lemma pfAt_append_singleton_gt {g : List ℤ} (a : ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < 2 ^ g.length) :
    pfAt (g ++ [a]) (2 ^ g.length + j) = -pfAt g (2 ^ g.length - j) := by
  have h2 : 2 ^ g.length + j < 2 ^ (g ++ [a]).length := by
    rw [List.length_append, List.length_singleton, pow_succ]
    omega
  rw [pfAt_eq_getElem (by omega) h2, pfAt_eq_getElem (by omega) (by omega)]
  have hj' : j - 1 < 2 ^ g.length - 1 := by omega
  have hgt := pfWord_getElem_append_singleton_gt g a hj'
  calc
    (pfWord (g ++ [a]))[2 ^ g.length + j - 1]'(by rw [length_pfWord]; omega) =
        (pfWord (g ++ [a]))[2 ^ g.length + (j - 1)]'(by
          rw [length_pfWord, List.length_append, List.length_singleton, pow_succ]; omega) :=
      list_getElem_congr rfl (by omega) _ _
    _ = -((pfWord g)[2 ^ g.length - 2 - (j - 1)]'(by rw [length_pfWord]; omega)) := hgt
    _ = -((pfWord g)[2 ^ g.length - j - 1]'(by rw [length_pfWord]; omega)) :=
      congrArg (-·) (list_getElem_congr rfl (by omega) _ _)

lemma pfAt_last {f : List ℤ} (hf : 2 ≤ f.length) :
    pfAt f (2 ^ f.length - 1) = -(f[0]'(by omega)) := by
  have h4 : 4 ≤ 2 ^ f.length := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hf
  rw [pfAt_eq_getElem (by omega) (by omega)]
  have hlen : 2 ^ f.length - 1 - 1 = (pfWord f).length - 1 := by rw [length_pfWord]
  rw [← pfWord_getLast_eq_neg_head hf, List.getLast_eq_getElem]
  exact list_getElem_congr rfl hlen _ _

lemma IsUnfoldingList.pfAt_mem {f : List ℤ} (hf : IsUnfoldingList f) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < 2 ^ f.length) : pfAt f n = 1 ∨ pfAt f n = -1 := by
  rw [pfAt_eq_getElem hn1 hn2]
  exact hf.pfWord_mem (List.getElem_mem _)

lemma IsUnfoldingList.pfAt_ne_zero {f : List ℤ} (hf : IsUnfoldingList f) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < 2 ^ f.length) : pfAt f n ≠ 0 := by
  rcases hf.pfAt_mem hn1 hn2 with h | h <;> simp [h]

/-- The infinite paperfolding sequence `P_{\bf f}` (`1`-indexed, with `infPfWord f 0 = 0`),
defined as the unique infinite limit of the finite prefixes `P_{f_0 \cdots f_{m-1}}`. -/
def infPfWord (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else pfAt (seqPrefix f (Nat.log 2 n + 1)) n

lemma infPfWord_def (f : ℕ → ℤ) (n : ℕ) :
    infPfWord f n =
      if n = 0 then 0 else pfAt (seqPrefix f (Nat.log 2 n + 1)) n := rfl

@[simp, grind =] lemma infPfWord_zero (f : ℕ → ℤ) : infPfWord f 0 = 0 := rfl

lemma infPfWord_eq_pfWord_getElem (f : ℕ → ℤ) {m n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ m) :
    infPfWord f n = (pfWord (seqPrefix f m))[n - 1]'(by
      rw [length_pfWord, length_seqPrefix]; omega) := by
  have hne : n ≠ 0 := by omega
  have hlog : Nat.log 2 n + 1 ≤ m := by
    have hlt := (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) hne).mpr hn2
    omega
  have hpref := pfWord_prefix_seqPrefix (f := f) hlog
  have hi : n - 1 < (pfWord (seqPrefix f (Nat.log 2 n + 1))).length := by
    rw [length_pfWord, length_seqPrefix]
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    omega
  have hlt_pow : n < 2 ^ (seqPrefix f (Nat.log 2 n + 1)).length := by
    rw [length_seqPrefix]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  simp only [infPfWord_def, hne, ↓reduceIte]
  rw [pfAt_eq_getElem hn1 hlt_pow]
  exact (pfWord_getElem_of_prefix hpref hi).symm

lemma infPfWord_eq_pfAt (f : ℕ → ℤ) {m n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ m) :
    infPfWord f n = pfAt (seqPrefix f m) n := by
  rw [infPfWord_eq_pfWord_getElem f hn1 hn2, pfAt_eq_getElem hn1 (by simpa using hn2)]

/-- Characteristic property `P_{\bf f}[2^n] = f_n` for all `n : ℕ`. -/
@[simp, grind =] lemma infPfWord_two_pow (f : ℕ → ℤ) (n : ℕ) :
    infPfWord f (2 ^ n) = f n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
  rw [infPfWord_eq_pfAt f h1 h2, pfAt_two_pow (by simp)]
  rw [getElem_seqPrefix]

lemma eq_infPfWord_of_forall_prefix {f : ℕ → ℤ} {p : ℕ → ℤ} (hp0 : p 0 = 0)
    (hp : ∀ m n, 1 ≤ n → n < 2 ^ m → p n = pfAt (seqPrefix f m) n) : p = infPfWord f := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hp0, infPfWord_zero]
  · rw [hp n n (by omega) Nat.lt_two_pow_self,
      infPfWord_eq_pfAt f (by omega) Nat.lt_two_pow_self]

lemma IsUnfoldingSeq.infPfWord_mem {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ} (hn : 1 ≤ n) :
    infPfWord f n = 1 ∨ infPfWord f n = -1 := by
  rw [infPfWord_eq_pfWord_getElem f hn Nat.lt_two_pow_self]
  exact (hf.isUnfoldingList_seqPrefix n).pfWord_mem (List.getElem_mem _)

lemma IsUnfoldingSeq.infPfWord_ne_zero {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) : infPfWord f n ≠ 0 := by
  rcases hf.infPfWord_mem hn with h | h <;> simp [h]

/-- Distinct infinite unfolding sequences determine distinct infinite paperfolding sequences:
`infPfWord f = infPfWord g` implies `f = g`. -/
theorem infPfWord_injective : Function.Injective infPfWord := by
  intro f g hfg
  funext n
  have h := congrFun hfg (2 ^ n)
  simpa only [infPfWord_two_pow] using h

/-- The set of infinite paperfolding sequences over valid unfolding instructions in `{-1, 1}` is
uncountable. -/
theorem uncountable_infPfWords :
    ¬ ({w : ℕ → ℤ | ∃ f, IsUnfoldingSeq f ∧ w = infPfWord f}).Countable := by
  intro hcount
  obtain ⟨E, hE⟩ := Set.countable_iff_exists_subset_range.mp hcount
  let f : ℕ → ℤ := fun n ↦ if E n (2 ^ n) = 1 then -1 else 1
  have hf : IsUnfoldingSeq f := fun n ↦ by
    dsimp only [f]
    split_ifs <;> simp
  obtain ⟨k, hk⟩ := hE ⟨f, hf, rfl⟩
  have hev : E k (2 ^ k) = f k := by
    simpa only [infPfWord_two_pow] using congrFun hk (2 ^ k)
  dsimp only [f] at hev
  split_ifs at hev with h1
  · omega
  · exact h1 hev

end PaperfoldingWords

section AssociatedSequence

/-- The associated unfolding instruction list `\mathbf{g}`: for `f = a :: b :: x`,
`g = (a * b) :: x.map (-a * ·)` (length `f.length - 1`), and `[]` for lists of length `< 2`. -/
def assocList : List ℤ → List ℤ
  | a :: b :: x => (a * b) :: x.map (fun t ↦ -a * t)
  | _ => []

lemma assocList_def (f : List ℤ) :
    assocList f = match f with
      | a :: b :: x => (a * b) :: x.map (fun t ↦ -a * t)
      | _ => [] := by
  cases f with
  | nil => rfl
  | cons _ t => cases t <;> rfl

@[simp, grind =] lemma assocList_nil : assocList [] = [] := rfl
@[simp, grind =] lemma assocList_singleton (a : ℤ) : assocList [a] = [] := rfl

@[simp, grind =] lemma assocList_one_one (x : List ℤ) :
    assocList (1 :: 1 :: x) = 1 :: x.map (-·) := by
  simp [assocList]

@[simp, grind =] lemma assocList_one_neg_one (x : List ℤ) :
    assocList (1 :: (-1) :: x) = (-1) :: x.map (-·) := by
  simp [assocList]

@[simp, grind =] lemma assocList_neg_one_one (x : List ℤ) :
    assocList ((-1) :: 1 :: x) = (-1) :: x := by
  simp [assocList]

@[simp, grind =] lemma assocList_neg_one_neg_one (x : List ℤ) :
    assocList ((-1) :: (-1) :: x) = 1 :: x := by
  simp [assocList]

@[simp, grind =] lemma length_assocList (f : List ℤ) :
    (assocList f).length = f.length - 1 := by
  cases f with
  | nil => rfl
  | cons _ t => cases t <;> simp [assocList]

lemma IsUnfoldingList.assocList {f : List ℤ} (hf : IsUnfoldingList f) :
    IsUnfoldingList (Papers.arxiv_2412_17930.assocList f) := by
  rcases f with _ | ⟨a, _ | ⟨b, x⟩⟩
  · simp
  · simp
  · simp only [isUnfoldingList_cons] at hf
    rcases hf with ⟨ha, hb, hx⟩
    rw [Papers.arxiv_2412_17930.assocList, isUnfoldingList_cons]
    refine ⟨?_, hx.map_mul ?_⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rcases ha with rfl | rfl <;> simp

/-- The infinite associated unfolding instruction sequence `\mathbf{g}`:
`g 0 = f 0 * f 1` and `g (n + 1) = -f 0 * f (n + 2)`. -/
def assocSeq (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0 * f 1
  | n + 1 => -f 0 * f (n + 2)

lemma assocSeq_def (f : ℕ → ℤ) (n : ℕ) :
    assocSeq f n = match n with | 0 => f 0 * f 1 | k + 1 => -f 0 * f (k + 2) := by
  cases n <;> rfl

@[simp, grind =] lemma assocSeq_zero (f : ℕ → ℤ) : assocSeq f 0 = f 0 * f 1 := rfl
@[simp, grind =] lemma assocSeq_succ (f : ℕ → ℤ) (n : ℕ) :
    assocSeq f (n + 1) = -f 0 * f (n + 2) := rfl

lemma seqPrefix_assocSeq (f : ℕ → ℤ) (m : ℕ) :
    seqPrefix (assocSeq f) m = assocList (seqPrefix f (m + 1)) := by
  cases m with
  | zero => rfl
  | succ k =>
    have hshape : seqPrefix f (k + 2) =
        f 0 :: f 1 :: List.ofFn (fun i : Fin k ↦ f (i + 2)) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [length_seqPrefix] at hi
      rw [getElem_seqPrefix]
      rcases i with _ | _ | j
      · rfl
      · rfl
      · simp
    rw [hshape, assocList]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [length_seqPrefix] at hi
    rw [getElem_seqPrefix]
    rcases i with _ | j
    · rfl
    · simp [assocSeq_succ]

lemma assocList_seqPrefix (f : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    assocList (seqPrefix f m) = seqPrefix (assocSeq f) (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using (seqPrefix_assocSeq f k).symm

lemma IsUnfoldingSeq.assocSeq {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    IsUnfoldingSeq (Papers.arxiv_2412_17930.assocSeq f) := fun n ↦ by
  cases n with
  | zero =>
    rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> simp [h0, h1]
  | succ k =>
    rcases hf 0 with h0 | h0 <;> rcases hf (k + 2) with h1 | h1 <;> simp [h0, h1]

end AssociatedSequence

section Tables

/-- The regular unfolding instruction sequence `1 ^ \omega`. -/
def regularUnfolding (_ : ℕ) : ℤ := 1

lemma regularUnfolding_def (i : ℕ) : regularUnfolding i = 1 := rfl

@[simp, grind =] lemma regularUnfolding_apply (i : ℕ) : regularUnfolding i = 1 := rfl

lemma isUnfoldingSeq_regularUnfolding : IsUnfoldingSeq regularUnfolding :=
  fun _ ↦ Or.inl rfl

/-- Small finite prefixes `P_1`, `P_{11}`, `P_{111}` and the first `16` terms of the regular
paperfolding sequence `P_{1^\omega}`. -/
theorem regularPf_examples_tab1 :
    pfWord [1] = [1] ∧
    pfWord [1, 1] = [1, 1, -1] ∧
    pfWord [1, 1, 1] = [1, 1, -1, 1, 1, -1, -1] ∧
    (List.range' 1 16).map (infPfWord regularUnfolding) =
      [1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1] := by
  have hseq : seqPrefix regularUnfolding 5 = [1, 1, 1, 1, 1] := rfl
  have h16 : (List.range' 1 16).map (infPfWord regularUnfolding) =
      (List.range' 1 16).map (pfAt [1, 1, 1, 1, 1]) := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range'] at hi
    rw [infPfWord_eq_pfAt regularUnfolding (m := 5) (by omega) (by omega), hseq]
  rw [h16]
  decide

end Tables

end Papers.arxiv_2412_17930

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Victoria Gould, Nik Ruškuc,
   Dandan Yang, "Graph products of residually finite monoids are residually finite",
   arXiv:2403.13614, https://arxiv.org/abs/2403.13614, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.07.057. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GraphProduct
public import Mathlib.Data.List.Infix

/-!
# Foata Normal Form for Graph Products of Monoids

This module formalizes complete blocks, left and right Foata normal forms (LFNF and RFNF), their
existence and uniqueness up to blockwise shuffle equivalence, and the resulting left and right
block lengths `\ell^l_\Gamma` and `\ell^r_\Gamma` for graph products of monoids, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_13614.IsCompleteBlock`,
  `Papers.arxiv_2403_13614.isCompleteBlock_iff_clique_and_nodup`,
  `Papers.arxiv_2403_13614.IsCompleteBlock.length_le_card`.
- `Papers.arxiv_2403_13614.IsLFNF`, `Papers.arxiv_2403_13614.IsRFNF`,
  `Papers.arxiv_2403_13614.isRFNF_iff_isLFNF_reverse`.
- `Papers.arxiv_2403_13614.exists_isLFNF_of_isReducedWord`,
  `Papers.arxiv_2403_13614.exists_isLFNF_of_word`,
  `Papers.arxiv_2403_13614.exists_isLFNF`,
  `Papers.arxiv_2403_13614.isLFNF_unique_of_shuffleEquiv`,
  `Papers.arxiv_2403_13614.isLFNF_unique`.
- `Papers.arxiv_2403_13614.exists_isRFNF_of_isReducedWord`,
  `Papers.arxiv_2403_13614.exists_isRFNF_of_word`,
  `Papers.arxiv_2403_13614.exists_isRFNF`,
  `Papers.arxiv_2403_13614.isRFNF_unique_of_shuffleEquiv`,
  `Papers.arxiv_2403_13614.isRFNF_unique`.
- `Papers.arxiv_2403_13614.wordLeftBlockLength`,
  `Papers.arxiv_2403_13614.leftBlockLength`,
  `Papers.arxiv_2403_13614.wordRightBlockLength`,
  `Papers.arxiv_2403_13614.rightBlockLength`.

## Source correspondence

- `main.tex`, Section 2.4 (`Foata normal form`):
  - `\label{defn:support}`: `SimpleGraph.MonoidGraphProduct.wordSupport`.
  - Complete block definition and characterization: `IsCompleteBlock`,
    `isCompleteBlock_iff_clique_and_nodup`, `IsCompleteBlock.length_le_card`.
  - `\label{defn:lcrf}`: `IsLFNF`, `IsRFNF`, `isRFNF_iff_isLFNF_reverse`.
  - `\label{thm:uniqueness}`: `exists_isLFNF_of_word`, `isLFNF_unique`, `exists_isRFNF_of_word`,
    `isRFNF_unique`.
  - Left and right block lengths `\ell^l_\Gamma` and `\ell^r_\Gamma`: `wordLeftBlockLength`,
    `leftBlockLength`, `wordRightBlockLength`, `rightBlockLength`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13614

open SimpleGraph SimpleGraph.MonoidGraphProduct

section CompleteBlocks

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

/-- A reduced syllable word is a complete block if its vertex support induces a complete
subgraph of `Γ`. -/
def IsCompleteBlock (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (W : List (Syllable M)) : Prop :=
  IsReducedWord Γ W ∧ (wordSupport W : Set V).Pairwise Γ.Adj

/-- Definitional characterization of `IsCompleteBlock Γ W`. -/
theorem isCompleteBlock_def (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (W : List (Syllable M)) :
    IsCompleteBlock Γ W ↔ IsReducedWord Γ W ∧ (wordSupport W : Set V).Pairwise Γ.Adj :=
  Iff.rfl

/-- The empty syllable word is a complete block. -/
@[simp] theorem isCompleteBlock_nil (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    IsCompleteBlock Γ ([] : List (Syllable M)) :=
  ⟨isReducedWord_nil Γ, by simp⟩

/-- Every single-syllable word is a complete block. -/
@[simp] theorem isCompleteBlock_singleton (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (s : Syllable M) : IsCompleteBlock Γ [s] :=
  ⟨isReducedWord_singleton Γ s, by simp⟩

/-- A syllable word is a complete block if and only if its vertex support forms a clique in `Γ`
and no vertex occurs more than once. -/
theorem isCompleteBlock_iff_clique_and_nodup {W : List (Syllable M)} :
    IsCompleteBlock Γ W ↔ (wordSupport W : Set V).Pairwise Γ.Adj ∧ (W.map Sigma.fst).Nodup := by
  refine ⟨fun ⟨hred, hcl⟩ ↦ ⟨hcl, List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_⟩,
    fun ⟨hcl, hnd⟩ ↦ ⟨fun i j hij hv ↦ ?_, hcl⟩⟩
  · suffices hlt : ∀ a b : Fin W.length, a < b → (W[a]).1 = (W[b]).1 → False by
      let i' : Fin W.length := ⟨i.1, by simpa using i.2⟩
      let j' : Fin W.length := ⟨j.1, by simpa using j.2⟩
      have hij' : (W[i']).1 = (W[j']).1 := by simpa [i', j'] using hij
      rcases lt_trichotomy i' j' with h | h | h
      · exact (hlt i' j' h hij').elim
      · exact Fin.ext (congrArg (Fin.val : Fin W.length → ℕ) h)
      · exact (hlt j' i' h hij'.symm).elim
    intro a b hab heq
    obtain ⟨d, hd, heqd⟩ : ∃ d : ℕ, ∃ hd : a.1 + d + 1 < W.length,
        (W[a.1]).1 = (W[a.1 + d + 1]).1 := ⟨b.1 - a.1 - 1, by omega, by
      have : a.1 + (b.1 - a.1 - 1) + 1 = b.1 := by omega
      simpa [this] using heq⟩
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      obtain ⟨k, hak, hkd, hnotadj⟩ :=
        hred a ⟨a.1 + d + 1, hd⟩ (by change a.1 < a.1 + d + 1; omega) heqd
      change a.1 < k.1 at hak; change k.1 < a.1 + d + 1 at hkd
      by_cases hkv : (W[k]).1 = (W[a]).1
      · exact ih (k.1 - a.1 - 1) (by omega) (by omega) (by
          have : a.1 + (k.1 - a.1 - 1) + 1 = k.1 := by omega
          simpa [this] using hkv.symm)
      · exact hnotadj (hcl (mem_wordSupport_iff.mpr ⟨W[a], List.getElem_mem a.2, rfl⟩)
          (mem_wordSupport_iff.mpr ⟨W[k], List.getElem_mem k.2, rfl⟩) (Ne.symm hkv))
  · have heq := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i.1, by simp⟩) (a₂ := ⟨j.1, by simp⟩) (by simpa using hv)
    exact ((Nat.ne_of_lt hij) (congrArg (Fin.val : Fin (W.map Sigma.fst).length → ℕ) heq)).elim

/-- A complete block is a reduced word. -/
theorem IsCompleteBlock.isReducedWord {W : List (Syllable M)} (hW : IsCompleteBlock Γ W) :
    IsReducedWord Γ W := hW.1

/-- The vertex support of a complete block is pairwise adjacent in `Γ`. -/
theorem IsCompleteBlock.pairwise_adj {W : List (Syllable M)} (hW : IsCompleteBlock Γ W) :
    (wordSupport W : Set V).Pairwise Γ.Adj := hW.2

/-- The vertex sequence of a complete block has no duplicates. -/
theorem IsCompleteBlock.nodup_fst {W : List (Syllable M)} (hW : IsCompleteBlock Γ W) :
    (W.map Sigma.fst).Nodup :=
  (isCompleteBlock_iff_clique_and_nodup.mp hW).2

/-- A complete block has no duplicate syllables. -/
theorem IsCompleteBlock.nodup {W : List (Syllable M)} (hW : IsCompleteBlock Γ W) : W.Nodup :=
  hW.nodup_fst.of_map Sigma.fst

/-- Any sublist of a complete block is a complete block. -/
theorem IsCompleteBlock.of_sublist {W₁ W₂ : List (Syllable M)} (hW : IsCompleteBlock Γ W₂)
    (hsub : List.Sublist W₁ W₂) : IsCompleteBlock Γ W₁ := by
  rw [isCompleteBlock_iff_clique_and_nodup] at hW ⊢
  refine ⟨hW.1.mono fun v hv ↦ ?_, (hsub.map Sigma.fst).nodup hW.2⟩
  rcases mem_wordSupport_iff.mp hv with ⟨s, hs, rfl⟩
  exact mem_wordSupport_iff.mpr ⟨s, hsub.mem hs, rfl⟩

/-- Any contiguous subword (`List.IsInfix`) of a complete block is a complete block. -/
theorem IsCompleteBlock.of_isInfix {W₁ W₂ : List (Syllable M)} (hW : IsCompleteBlock Γ W₂)
    (hinf : List.IsInfix W₁ W₂) : IsCompleteBlock Γ W₁ :=
  hW.of_sublist hinf.sublist

/-- Reversing a complete block preserves completeness. -/
@[simp] theorem isCompleteBlock_reverse_iff {W : List (Syllable M)} :
    IsCompleteBlock Γ W.reverse ↔ IsCompleteBlock Γ W := by
  have hsupp : wordSupport W.reverse = wordSupport W := by ext v; simp [mem_wordSupport_iff]
  have hnd : (W.reverse.map Sigma.fst).Nodup ↔ (W.map Sigma.fst).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]
  simp only [isCompleteBlock_iff_clique_and_nodup, hsupp, hnd]

private lemma isCompleteBlock_cons_iff {s : Syllable M} {b : List (Syllable M)} :
    IsCompleteBlock Γ (s :: b) ↔ IsCompleteBlock Γ b ∧ ∀ v ∈ wordSupport b, Γ.Adj s.1 v := by
  classical
  refine ⟨fun h ↦ ⟨h.of_sublist (List.sublist_cons_self s b), fun v hv ↦ ?_⟩, fun ⟨hb, hadj⟩ ↦ ?_⟩
  · rcases mem_wordSupport_iff.mp hv with ⟨t, ht, rfl⟩
    have hne : s.1 ≠ t.1 := fun heq ↦
      (List.nodup_cons.mp h.nodup_fst).1 (heq ▸ List.mem_map_of_mem ht)
    exact h.pairwise_adj (mem_wordSupport_iff.mpr ⟨s, List.mem_cons_self, rfl⟩)
      (mem_wordSupport_iff.mpr ⟨t, List.mem_cons_of_mem s ht, rfl⟩) hne
  · rw [isCompleteBlock_iff_clique_and_nodup] at hb ⊢
    have hnotmem : s.1 ∉ b.map Sigma.fst := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨t, ht, htv⟩
      exact Γ.loopless.irrefl s.1 (htv ▸ hadj t.1 (mem_wordSupport_iff.mpr ⟨t, ht, rfl⟩))
    refine ⟨fun u hu v hv huv ↦ ?_, List.nodup_cons.mpr ⟨hnotmem, hb.2⟩⟩
    have hsupp : wordSupport (s :: b) = insert s.1 (wordSupport b) := by
      ext w; simp [mem_wordSupport_iff, eq_comm]
    rw [hsupp, Finset.coe_insert, Set.mem_insert_iff] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (huv rfl).elim
    · exact hadj v hv
    · exact (hadj u hu).symm
    · exact hb.1 hu hv huv

/-- Completeness of a block is invariant under shuffle equivalence. -/
theorem ShuffleEquiv.isCompleteBlock_iff {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    IsCompleteBlock Γ W₁ ↔ IsCompleteBlock Γ W₂ := by
  simp only [isCompleteBlock_def, h.isReducedWord_iff, h.wordSupport_eq]

/-- Over a finite vertex type `V`, every complete block has length at most `Fintype.card V`. -/
theorem IsCompleteBlock.length_le_card [Fintype V] {W : List (Syllable M)}
    (hW : IsCompleteBlock Γ W) : W.length ≤ Fintype.card V := by
  simpa using hW.nodup_fst.length_le_card

end CompleteBlocks

section FoataNormalForms

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

/-- A list of syllable blocks is in left Foata normal form (LFNF) with respect to `Γ` if its
concatenation is reduced, every block is a non-empty complete block, and every vertex in the
support of block `i + 1` fails to be adjacent to at least one vertex in the support of block `i`. -/
def IsLFNF (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (blocks : List (List (Syllable M))) : Prop :=
  IsReducedWord Γ blocks.flatten ∧
    (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧
    (∀ b ∈ blocks, b ≠ []) ∧
    ∀ i (hi : i + 1 < blocks.length),
      ∀ α ∈ wordSupport blocks[i + 1], ∃ β ∈ wordSupport blocks[i], ¬ Γ.Adj α β

/-- Definitional characterization of `IsLFNF Γ blocks`. -/
theorem isLFNF_def (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (blocks : List (List (Syllable M))) :
    IsLFNF Γ blocks ↔
      IsReducedWord Γ blocks.flatten ∧
        (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧
        (∀ b ∈ blocks, b ≠ []) ∧
        ∀ i (hi : i + 1 < blocks.length),
          ∀ α ∈ wordSupport blocks[i + 1], ∃ β ∈ wordSupport blocks[i], ¬ Γ.Adj α β :=
  Iff.rfl

/-- A list of syllable blocks is in right Foata normal form (RFNF) with respect to `Γ` if its
concatenation is reduced, every block is a non-empty complete block, and every vertex in the
support of block `i` fails to be adjacent to at least one vertex in the support of block `i + 1`. -/
def IsRFNF (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (blocks : List (List (Syllable M))) : Prop :=
  IsReducedWord Γ blocks.flatten ∧
    (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧
    (∀ b ∈ blocks, b ≠ []) ∧
    ∀ i (hi : i + 1 < blocks.length),
      ∀ α ∈ wordSupport blocks[i], ∃ β ∈ wordSupport blocks[i + 1], ¬ Γ.Adj α β

/-- Definitional characterization of `IsRFNF Γ blocks`. -/
theorem isRFNF_def (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (blocks : List (List (Syllable M))) :
    IsRFNF Γ blocks ↔
      IsReducedWord Γ blocks.flatten ∧
        (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧
        (∀ b ∈ blocks, b ≠ []) ∧
        ∀ i (hi : i + 1 < blocks.length),
          ∀ α ∈ wordSupport blocks[i], ∃ β ∈ wordSupport blocks[i + 1], ¬ Γ.Adj α β :=
  Iff.rfl

/-- The empty block decomposition is in left Foata normal form. -/
@[simp] theorem isLFNF_nil (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    IsLFNF Γ ([] : List (List (Syllable M))) :=
  ⟨by simp, by simp, by simp, fun _ hi ↦ by simp at hi⟩

/-- The empty block decomposition is in right Foata normal form. -/
@[simp] theorem isRFNF_nil (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    IsRFNF Γ ([] : List (List (Syllable M))) :=
  ⟨by simp, by simp, by simp, fun _ hi ↦ by simp at hi⟩

/-- A single-block decomposition `[b]` is in LFNF iff `b` is a non-empty complete block. -/
@[simp] theorem isLFNF_singleton_iff {b : List (Syllable M)} :
    IsLFNF Γ [b] ↔ IsCompleteBlock Γ b ∧ b ≠ [] := by
  refine ⟨fun ⟨_, hcb, hne, _⟩ ↦ ⟨hcb b List.mem_cons_self, hne b List.mem_cons_self⟩,
    fun ⟨hcb, hne⟩ ↦ ⟨by simpa using hcb.isReducedWord, by simpa using hcb, by simpa using hne,
      fun _ hi ↦ by simp at hi⟩⟩

/-- A single-block decomposition `[b]` is in RFNF iff `b` is a non-empty complete block. -/
@[simp] theorem isRFNF_singleton_iff {b : List (Syllable M)} :
    IsRFNF Γ [b] ↔ IsCompleteBlock Γ b ∧ b ≠ [] := by
  refine ⟨fun ⟨_, hcb, hne, _⟩ ↦ ⟨hcb b List.mem_cons_self, hne b List.mem_cons_self⟩,
    fun ⟨hcb, hne⟩ ↦ ⟨by simpa using hcb.isReducedWord, by simpa using hcb, by simpa using hne,
      fun _ hi ↦ by simp at hi⟩⟩

/-- Dropping the leading block preserves `IsLFNF Γ`. -/
theorem IsLFNF.tail {b : List (Syllable M)} {blocks : List (List (Syllable M))}
    (h : IsLFNF Γ (b :: blocks)) : IsLFNF Γ blocks := by
  rcases h with ⟨hred, hcb, hne, hadj⟩
  refine ⟨hred.of_isSuffix ⟨b, by simp⟩, fun c hc ↦ hcb c (List.mem_cons_of_mem b hc),
    fun c hc ↦ hne c (List.mem_cons_of_mem b hc), fun i hi ↦ ?_⟩
  simpa using hadj (i + 1) (Nat.succ_lt_succ hi)

/-- Inductive characterization of `IsLFNF Γ (b :: blocks)`. -/
theorem isLFNF_cons_iff {b : List (Syllable M)} {blocks : List (List (Syllable M))} :
    IsLFNF Γ (b :: blocks) ↔
      IsReducedWord Γ (b ++ blocks.flatten) ∧
        IsCompleteBlock Γ b ∧
        b ≠ [] ∧
        IsLFNF Γ blocks ∧
        ∀ hne : blocks ≠ [], ∀ α ∈ wordSupport (blocks.head hne),
          ∃ β ∈ wordSupport b, ¬ Γ.Adj α β := by
  refine ⟨fun h ↦ ⟨by simpa using h.1, h.2.1 b List.mem_cons_self, h.2.2.1 b List.mem_cons_self,
    h.tail, fun hne ↦ ?_⟩, fun ⟨hred, hcb, hbne, hrest, hlink⟩ ↦ ?_⟩
  · simpa [List.head_eq_getElem] using h.2.2.2 0 (Nat.succ_lt_succ (List.length_pos_iff.mpr hne))
  · refine ⟨by simpa using hred, fun c hc ↦ ?_, fun c hc ↦ ?_, fun i hi ↦ ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc; exacts [hcb, hrest.2.1 c hc]
    · rcases List.mem_cons.mp hc with rfl | hc; exacts [hbne, hrest.2.2.1 c hc]
    · cases i with
      | zero =>
        have hne : blocks ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_succ_lt_succ hi)
        simpa [List.head_eq_getElem] using hlink hne
      | succ j => simpa using hrest.2.2.2 j (Nat.lt_of_succ_lt_succ hi)

private lemma isReducedWord_reverse {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    IsReducedWord Γ W.reverse := by
  intro a b hab hv
  set n := W.length
  have ha : a.1 < n := by simpa [n] using a.2
  have hb : b.1 < n := by simpa [n] using b.2
  have hab' : a.1 < b.1 := hab
  let ia : Fin n := ⟨n - 1 - a.1, by omega⟩
  let ib : Fin n := ⟨n - 1 - b.1, by omega⟩
  have hrev_a : (W.reverse[a]).1 = (W[ia]).1 := by simp [ia, n, List.getElem_reverse]
  have hrev_b : (W.reverse[b]).1 = (W[ib]).1 := by simp [ib, n, List.getElem_reverse]
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW ib ia (by change n - 1 - b.1 < n - 1 - a.1; omega)
    (by rw [← hrev_b, ← hrev_a, hv])
  have hik' : n - 1 - b.1 < k.1 := hik
  have hkj' : k.1 < n - 1 - a.1 := hkj
  let ic : Fin W.reverse.length := ⟨n - 1 - k.1, by simp [n]; omega⟩
  refine ⟨ic, by change a.1 < n - 1 - k.1; omega, by change n - 1 - k.1 < b.1; omega, ?_⟩
  have hrev_c : (W.reverse[ic]).1 = (W[k]).1 := by
    have hget : W.reverse[ic] = W[W.length - 1 - ic.1] :=
      List.getElem_reverse (by simp [ic, n]; omega)
    rw [hget]
    congr 2
    simp only [ic, n]
    omega
  rw [hv, hrev_b, hrev_c]
  exact hnotadj

private lemma isReducedWord_reverse_iff {W : List (Syllable M)} :
    IsReducedWord Γ W.reverse ↔ IsReducedWord Γ W :=
  ⟨fun h ↦ by simpa using isReducedWord_reverse h, isReducedWord_reverse⟩

private lemma shuffleEquiv_reverse {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    ShuffleEquiv Γ W₁.reverse W₂.reverse := by
  induction h with
  | rel _ _ hs =>
    rcases hs with ⟨pre, suf, s, t, hadj⟩
    simpa [List.append_assoc] using
      ShuffleEquiv.of_step (.swap suf.reverse pre.reverse t s hadj.symm)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma flatten_reverse_map_reverse (blocks : List (List (Syllable M))) :
    (blocks.reverse.map List.reverse).flatten = blocks.flatten.reverse := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_nil, List.append_nil, List.flatten_cons, List.reverse_append, ih]

/-- Reversal duality between right Foata normal form and left Foata normal form. -/
theorem isRFNF_iff_isLFNF_reverse {blocks : List (List (Syllable M))} :
    IsRFNF Γ blocks ↔ IsLFNF Γ (blocks.reverse.map List.reverse) := by
  have hcb_iff : (∀ b ∈ blocks.reverse.map List.reverse, IsCompleteBlock Γ b) ↔
      ∀ b ∈ blocks, IsCompleteBlock Γ b :=
    ⟨fun h b hb ↦ isCompleteBlock_reverse_iff.mp (h b.reverse (by simpa using hb)),
      fun h b hb ↦ by
        rcases List.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
        exact isCompleteBlock_reverse_iff.mpr (h b₀ (List.mem_reverse.mp hb₀))⟩
  have hne_iff : (∀ b ∈ blocks.reverse.map List.reverse, b ≠ []) ↔
      ∀ b ∈ blocks, b ≠ [] :=
    ⟨fun h b hb ↦ List.reverse_ne_nil_iff.mp (h b.reverse (by simpa using hb)),
      fun h b hb ↦ by
        rcases List.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
        exact List.reverse_ne_nil_iff.mpr (h b₀ (List.mem_reverse.mp hb₀))⟩
  simp only [isRFNF_def, isLFNF_def, flatten_reverse_map_reverse, isReducedWord_reverse_iff,
    hcb_iff, hne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set n := blocks.length
  have hlen : (blocks.reverse.map List.reverse).length = n := by simp [n]
  refine ⟨fun h i hi α hα ↦ ?_, fun h j hj α hα ↦ ?_⟩
  · have hi' : i + 1 < n := hlen ▸ hi
    have hj : n - 1 - (i + 1) + 1 < n := by omega
    have hidx1 : (blocks.reverse.map List.reverse)[i + 1]'hi =
        (blocks[n - 1 - (i + 1)]).reverse := by simp [n]
    have hidx0 : (blocks.reverse.map List.reverse)[i]'(by omega) =
        (blocks[n - 1 - i]).reverse := by simp [n]
    rw [hidx1] at hα
    have hα' : α ∈ wordSupport (blocks[n - 1 - (i + 1)]) := by
      simpa [mem_wordSupport_iff] using hα
    obtain ⟨β, hβ, hnotadj⟩ := h (n - 1 - (i + 1)) hj α hα'
    have hidx_eq : n - 1 - (i + 1) + 1 = n - 1 - i := by omega
    have hβ' : β ∈ wordSupport (blocks[n - 1 - i]) := by
      have hget : blocks[n - 1 - (i + 1) + 1]'hj = blocks[n - 1 - i]'(by omega) := by
        congr 1
      rwa [hget] at hβ
    refine ⟨β, ?_, hnotadj⟩
    rw [hidx0]
    simpa [mem_wordSupport_iff] using hβ'
  · have hi : n - 1 - (j + 1) + 1 < (blocks.reverse.map List.reverse).length := by
      rw [hlen]; omega
    have hidx1 : (blocks.reverse.map List.reverse)[n - 1 - (j + 1) + 1]'hi =
        (blocks[j]).reverse := by
      simp only [List.getElem_map, List.getElem_reverse, n]
      congr 2; omega
    have hidx0 : (blocks.reverse.map List.reverse)[n - 1 - (j + 1)]'(by omega) =
        (blocks[j + 1]).reverse := by
      simp only [List.getElem_map, List.getElem_reverse, n]
      congr 2; omega
    have hα' : α ∈ wordSupport ((blocks.reverse.map List.reverse)[n - 1 - (j + 1) + 1]'hi) := by
      rw [hidx1]; simpa [mem_wordSupport_iff] using hα
    obtain ⟨β, hβ, hnotadj⟩ := h (n - 1 - (j + 1)) hi α hα'
    rw [hidx0] at hβ
    exact ⟨β, by simpa [mem_wordSupport_iff] using hβ, hnotadj⟩

end FoataNormalForms

section FrontBlockExtraction

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

private def CanMoveFront (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (s : Syllable M) (W : List (Syllable M)) : Prop :=
  ∃ U : List (Syllable M), ShuffleEquiv Γ (s :: U) W

private lemma canMoveFront_iff_of_shuffleEquiv {s : Syllable M} {W₁ W₂ : List (Syllable M)}
    (h : ShuffleEquiv Γ W₁ W₂) : CanMoveFront Γ s W₁ ↔ CanMoveFront Γ s W₂ :=
  ⟨fun ⟨U, hU⟩ ↦ ⟨U, hU.trans h⟩, fun ⟨U, hU⟩ ↦ ⟨U, hU.trans h.symm⟩⟩

private lemma canMoveFront_iff_exists_split {s : Syllable M} {W : List (Syllable M)} :
    CanMoveFront Γ s W ↔
      ∃ pre suf : List (Syllable M), W = pre ++ s :: suf ∧ ∀ a ∈ pre, Γ.Adj s.1 a.1 := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨pre, suf, hW, hpre⟩ ↦
    ⟨pre ++ suf, shuffleEquiv_cons_iff.mpr ⟨pre, suf, hW, hpre, .refl _⟩⟩⟩
  obtain ⟨pre, suf, hW, hpre, _⟩ := shuffleEquiv_cons_iff.mp hU
  exact ⟨pre, suf, hW, hpre⟩

private lemma adj_of_canMoveFront_of_ne {W : List (Syllable M)}
    {s₁ s₂ : Syllable M} (h₁ : CanMoveFront Γ s₁ W) (h₂ : CanMoveFront Γ s₂ W) (hne : s₁ ≠ s₂) :
    Γ.Adj s₁.1 s₂.1 := by
  rcases h₁ with ⟨U₁, hU₁⟩; rcases h₂ with ⟨U₂, hU₂⟩
  obtain ⟨pre, suf, heq, hpre, _⟩ := shuffleEquiv_cons_iff.mp (hU₁.trans hU₂.symm)
  rcases pre with _ | ⟨a, pre'⟩
  · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact (hne rfl).elim
  · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hpre s₂ List.mem_cons_self

private lemma canMoveFront_of_mem_completeBlock {b R : List (Syllable M)}
    (hb : IsCompleteBlock Γ b) {s : Syllable M} (hs : s ∈ b) :
    CanMoveFront Γ s (b ++ R) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hs
  refine canMoveFront_iff_exists_split.mpr ⟨pre, suf ++ R, by simp, fun a ha ↦ ?_⟩
  have hne : a.1 ≠ s.1 := fun heq ↦ by
    have hnd := hb.nodup_fst
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 a.1 (List.mem_map_of_mem ha) s.1 List.mem_cons_self heq
  exact hb.pairwise_adj (mem_wordSupport_iff.mpr ⟨s, by simp, rfl⟩)
    (mem_wordSupport_iff.mpr ⟨a, List.mem_append_left _ ha, rfl⟩) hne.symm

private lemma canMoveFront_append_of_forall_adj {b W : List (Syllable M)} {s : Syllable M}
    (hs : CanMoveFront Γ s W) (hadj : ∀ a ∈ b, Γ.Adj s.1 a.1) :
    CanMoveFront Γ s (b ++ W) := by
  rcases hs with ⟨U, hU⟩
  exact ⟨b ++ U, (shuffleEquiv_cons_append_of_adj s U hadj).trans (hU.append_left b)⟩

private lemma mem_head_of_isLFNF_of_canMoveFront {blocks : List (List (Syllable M))}
    (hlfnf : IsLFNF Γ blocks) {s : Syllable M} (hs : CanMoveFront Γ s blocks.flatten) :
    ∃ hne : blocks ≠ [], s ∈ blocks.head hne := by
  induction blocks with
  | nil =>
    obtain ⟨pre, suf, heq, _⟩ := canMoveFront_iff_exists_split.mp hs
    cases pre <;> simp at heq
  | cons b rest ih =>
    by_cases hsb : s ∈ b
    · exact ⟨List.cons_ne_nil b rest, hsb⟩
    · have hlfnf' := isLFNF_cons_iff.mp hlfnf
      have hflat : (b :: rest).flatten = b ++ rest.flatten := rfl
      rw [hflat] at hs
      have hadj_b : ∀ t ∈ b, Γ.Adj s.1 t.1 := fun t ht ↦
        adj_of_canMoveFront_of_ne hs (canMoveFront_of_mem_completeBlock hlfnf'.2.1 ht)
          (fun hst ↦ hsb (hst ▸ ht))
      obtain ⟨pre, suf, heq, hpre⟩ := canMoveFront_iff_exists_split.mp hs
      have hlen : b.length ≤ pre.length := by
        by_contra hlt
        have hlt' : pre.length < b.length := Nat.lt_of_not_ge hlt
        have hmem : (b ++ rest.flatten)[pre.length]'(by simp; omega) ∈ b := by
          rw [List.getElem_append_left hlt']; exact List.getElem_mem hlt'
        have hget : (b ++ rest.flatten)[pre.length]'(by simp; omega) = s := by
          have h1 : (b ++ rest.flatten)[pre.length]'(by simp; omega) =
              (pre ++ s :: suf)[pre.length]'(by simp) := List.getElem_of_eq heq (by simp; omega)
          simpa [List.getElem_append_right (Nat.le_refl pre.length)] using h1
        rw [hget] at hmem
        exact hsb hmem
      have hs_rest : CanMoveFront Γ s rest.flatten := by
        refine canMoveFront_iff_exists_split.mpr ⟨pre.drop b.length, suf, ?_, fun a ha ↦
          hpre a (List.mem_of_mem_drop ha)⟩
        simpa [List.drop_append_of_le_length hlen] using congrArg (List.drop b.length) heq
      obtain ⟨hne_rest, hs_head⟩ := ih hlfnf'.2.2.2.1 hs_rest
      obtain ⟨β, hβ, hnotadj⟩ := hlfnf'.2.2.2.2 hne_rest s.1
        (mem_wordSupport_iff.mpr ⟨s, hs_head, rfl⟩)
      obtain ⟨t, htb, rfl⟩ := mem_wordSupport_iff.mp hβ
      exact (hnotadj (hadj_b t htb)).elim

private lemma canMoveFront_cons_iff_mem_of_isLFNF {b : List (Syllable M)}
    {blocks : List (List (Syllable M))} (hlfnf : IsLFNF Γ (b :: blocks)) (s : Syllable M) :
    CanMoveFront Γ s (b ++ blocks.flatten) ↔ s ∈ b :=
  ⟨fun hs ↦ (mem_head_of_isLFNF_of_canMoveFront hlfnf (by simpa using hs)).2,
    fun hs ↦ canMoveFront_of_mem_completeBlock (isLFNF_cons_iff.mp hlfnf).2.1 hs⟩

private lemma shuffleEquiv_filter_of_isCompleteBlock {b : List (Syllable M)}
    (hb : IsCompleteBlock Γ b) (p : Syllable M → Bool) :
    ShuffleEquiv Γ b (b.filter p ++ b.filter fun t ↦ !p t) := by
  induction b with
  | nil => exact .refl []
  | cons s b ih =>
    have hrec := ih (hb.of_sublist (List.sublist_cons_self s b))
    cases hps : p s with
    | false =>
      simp only [hps, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg,
        Bool.not_false, List.filter_cons_of_pos]
      refine (hrec.cons s).trans (shuffleEquiv_cons_append_of_adj s _ fun a ha ↦ ?_)
      exact (isCompleteBlock_cons_iff.mp hb).2 a.1
        (mem_wordSupport_iff.mpr ⟨a, (List.mem_filter.mp ha).1, rfl⟩)
    | true =>
      simp only [hps, List.filter_cons_of_pos, Bool.not_true, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.cons_append]
      exact hrec.cons s

private noncomputable def extractFrontBlock (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    List (Syllable M) → List (Syllable M) × List (Syllable M)
  | [] => ([], [])
  | s :: U =>
    let p := extractFrontBlock Γ U
    let bKeep := p.1.filter fun t ↦ by classical exact decide (Γ.Adj s.1 t.1)
    let bDrop := p.1.filter fun t ↦ by classical exact !decide (Γ.Adj s.1 t.1)
    (s :: bKeep, bDrop ++ p.2)

private lemma extractFrontBlock_spec {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    let p := extractFrontBlock Γ W
    ShuffleEquiv Γ W (p.1 ++ p.2) ∧
      IsCompleteBlock Γ p.1 ∧
      (W ≠ [] → p.1 ≠ []) ∧
      ∀ s : Syllable M, CanMoveFront Γ s W ↔ s ∈ p.1 := by
  classical
  induction W with
  | nil =>
    refine ⟨.refl [], isCompleteBlock_nil Γ, fun h ↦ (h rfl).elim,
      fun s ↦ ⟨fun hs ↦ ?_, by simp [extractFrontBlock]⟩⟩
    obtain ⟨pre, suf, heq, _⟩ := canMoveFront_iff_exists_split.mp hs
    cases pre <;> simp at heq
  | cons s U ih =>
    obtain ⟨hsh_U, hb_U, _, hfront_U⟩ := ih hW.tail
    set p := extractFrontBlock Γ U
    set bKeep := p.1.filter fun t ↦ decide (Γ.Adj s.1 t.1)
    set bDrop := p.1.filter fun t ↦ !decide (Γ.Adj s.1 t.1)
    have hsplit_b : ShuffleEquiv Γ p.1 (bKeep ++ bDrop) :=
      shuffleEquiv_filter_of_isCompleteBlock hb_U (fun t ↦ decide (Γ.Adj s.1 t.1))
    have hsh : ShuffleEquiv Γ (s :: U) ((s :: bKeep) ++ (bDrop ++ p.2)) := by
      refine (hsh_U.cons s).trans ?_
      simpa [List.append_assoc] using (hsplit_b.append_right p.2).cons s
    have hb : IsCompleteBlock Γ (s :: bKeep) := by
      refine isCompleteBlock_cons_iff.mpr
        ⟨hb_U.of_sublist (List.filter_sublist), fun v hv ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := mem_wordSupport_iff.mp hv
      exact decide_eq_true_eq.mp (List.mem_filter.mp ht).2
    refine ⟨hsh, hb, fun _ ↦ List.cons_ne_nil s bKeep, fun y ↦ ?_⟩
    refine ⟨fun hy ↦ ?_, fun hy ↦ (canMoveFront_iff_of_shuffleEquiv hsh).mpr
      (canMoveFront_of_mem_completeBlock hb hy)⟩
    by_cases hys : y = s
    · subst hys; exact List.mem_cons_self
    · have hadj_sy : Γ.Adj s.1 y.1 :=
        adj_of_canMoveFront_of_ne ⟨U, .refl _⟩ hy (Ne.symm hys)
      obtain ⟨pre, suf, heq, hpre⟩ := canMoveFront_iff_exists_split.mp hy
      rcases pre with _ | ⟨a, pre'⟩
      · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact (hys rfl).elim
      · obtain ⟨rfl, hU_eq⟩ := List.cons.inj heq
        have hy_U : CanMoveFront Γ y U :=
          canMoveFront_iff_exists_split.mpr
            ⟨pre', suf, hU_eq, fun c hc ↦ hpre c (List.mem_cons_of_mem s hc)⟩
        exact List.mem_cons_of_mem s
          (List.mem_filter.mpr ⟨(hfront_U y).mp hy_U, decide_eq_true hadj_sy⟩)

end FrontBlockExtraction

section ExistenceAndUniqueness

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

/-- Every reduced syllable word admits a left Foata normal form shuffle-equivalent to it. -/
theorem exists_isLFNF_of_isReducedWord (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    ∃ blocks : List (List (Syllable M)), IsLFNF Γ blocks ∧ ShuffleEquiv Γ blocks.flatten W := by
  suffices ∀ n : ℕ, ∀ W : List (Syllable M), W.length = n → IsReducedWord Γ W →
      ∃ blocks : List (List (Syllable M)), IsLFNF Γ blocks ∧ ShuffleEquiv Γ blocks.flatten W from
    this W.length W rfl hW
  intro n
  refine Nat.strong_induction_on n fun n ih W hlen hW ↦ ?_
  rcases W with _ | ⟨s, U⟩
  · exact ⟨[], isLFNF_nil Γ, .refl []⟩
  · obtain ⟨hsh, hb, hne, hfront⟩ := extractFrontBlock_spec (Γ := Γ) hW
    set p := extractFrontBlock Γ (s :: U)
    have hb_ne : p.1 ≠ [] := hne (List.cons_ne_nil s U)
    have hred_bw : IsReducedWord Γ (p.1 ++ p.2) := (hsh.isReducedWord_iff).mp hW
    have hred_w : IsReducedWord Γ p.2 := hred_bw.of_isSuffix ⟨p.1, rfl⟩
    have hlen_lt : p.2.length < n := by
      have htot : p.1.length + p.2.length = n := by simpa [← hlen] using hsh.length_eq.symm
      have hb_pos : 0 < p.1.length := List.length_pos_iff.mpr hb_ne
      omega
    obtain ⟨rest, hlfnf_rest, hsh_rest⟩ := ih p.2.length hlen_lt p.2 rfl hred_w
    refine ⟨p.1 :: rest, isLFNF_cons_iff.mpr ⟨?_, hb, hb_ne, hlfnf_rest, fun hne_rest α hα ↦ ?_⟩,
      (hsh_rest.append_left p.1).trans hsh.symm⟩
    · exact ((hsh_rest.append_left p.1).isReducedWord_iff).mpr hred_bw
    · obtain ⟨y, hy_head, rfl⟩ := mem_wordSupport_iff.mp hα
      by_contra! hall
      have hy_rest : CanMoveFront Γ y rest.flatten := by
        have hfl : rest.flatten = rest.head hne_rest ++ rest.tail.flatten := by
          conv_lhs => rw [← List.cons_head_tail hne_rest]
          rfl
        rw [hfl]
        exact canMoveFront_of_mem_completeBlock
          (hlfnf_rest.2.1 (rest.head hne_rest) (List.head_mem hne_rest)) hy_head
      have hy_bw : CanMoveFront Γ y (p.1 ++ p.2) :=
        canMoveFront_append_of_forall_adj ((canMoveFront_iff_of_shuffleEquiv hsh_rest).mp hy_rest)
          fun a ha ↦ hall a.1 (mem_wordSupport_iff.mpr ⟨a, ha, rfl⟩)
      have hy_p1 : y ∈ p.1 := (hfront y).mp ((canMoveFront_iff_of_shuffleEquiv hsh).mpr hy_bw)
      exact Γ.loopless.irrefl y.1 (hall y.1 (mem_wordSupport_iff.mpr ⟨y, hy_p1, rfl⟩))

/-- Every syllable word `W` admits a left Foata normal form evaluating to `evalWord Γ W`. -/
theorem exists_isLFNF_of_word (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (W : List (Syllable M)) :
    ∃ blocks : List (List (Syllable M)),
      IsLFNF Γ blocks ∧ evalWord Γ blocks.flatten = evalWord Γ W := by
  obtain ⟨W', hW', _, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) W
  obtain ⟨blocks, hlfnf, hsh⟩ := exists_isLFNF_of_isReducedWord Γ hW'
  exact ⟨blocks, hlfnf, hsh.evalWord_eq.trans heval⟩

/-- Every element of `MonoidGraphProduct Γ M` admits a left Foata normal form. -/
theorem exists_isLFNF (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (g : MonoidGraphProduct Γ M) :
    ∃ blocks : List (List (Syllable M)), IsLFNF Γ blocks ∧ evalWord Γ blocks.flatten = g := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  exact exists_isLFNF_of_word Γ W

private lemma shuffleEquiv_append_left_cancel (L : List (Syllable M)) {U₁ U₂ : List (Syllable M)}
    (h : ShuffleEquiv Γ (L ++ U₁) (L ++ U₂)) : ShuffleEquiv Γ U₁ U₂ := by
  induction L with
  | nil => simpa using h
  | cons s L ih => exact ih (shuffleEquiv_cons_cons_of_fst_eq (s := s) (s' := s) rfl h).2

private lemma shuffleEquiv_of_perm_of_isCompleteBlock {b₁ b₂ : List (Syllable M)}
    (hb₁ : IsCompleteBlock Γ b₁) (hb₂ : IsCompleteBlock Γ b₂) (hperm : b₁.Perm b₂) :
    ShuffleEquiv Γ b₁ b₂ := by
  induction b₁ generalizing b₂ with
  | nil => rw [List.nil_perm.mp hperm]
  | cons s b₁ ih =>
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem (hperm.mem_iff.mp List.mem_cons_self)
    have hadj : ∀ a ∈ pre, Γ.Adj s.1 a.1 := fun a ha ↦ by
      have hne : a.1 ≠ s.1 := fun heq ↦ by
        have hnd := hb₂.nodup_fst
        rw [List.map_append, List.map_cons, List.nodup_append] at hnd
        exact hnd.2.2 a.1 (List.mem_map_of_mem ha) s.1 List.mem_cons_self heq
      exact hb₂.pairwise_adj (mem_wordSupport_iff.mpr ⟨s, by simp, rfl⟩)
        (mem_wordSupport_iff.mpr ⟨a, List.mem_append_left _ ha, rfl⟩) hne.symm
    have hsh_b₂ : ShuffleEquiv Γ (s :: (pre ++ suf)) (pre ++ s :: suf) :=
      shuffleEquiv_cons_append_of_adj s suf hadj
    have hperm' : b₁.Perm (pre ++ suf) := (hperm.trans List.perm_middle).cons_inv
    have hb₁' := hb₁.of_sublist (List.sublist_cons_self s b₁)
    have hb₂' := ((ShuffleEquiv.isCompleteBlock_iff hsh_b₂).mpr hb₂).of_sublist
      (List.sublist_cons_self s (pre ++ suf))
    exact ((ih hb₁' hb₂' hperm').cons s).trans hsh_b₂

/-- Uniqueness of left Foata normal form up to blockwise shuffle equivalence: any two LFNF
decompositions with shuffle-equivalent concatenations have the same number of blocks and
shuffle-equivalent blocks at each index. -/
theorem isLFNF_unique_of_shuffleEquiv {blocks₁ blocks₂ : List (List (Syllable M))}
    (h₁ : IsLFNF Γ blocks₁) (h₂ : IsLFNF Γ blocks₂)
    (hsh : ShuffleEquiv Γ blocks₁.flatten blocks₂.flatten) :
    blocks₁.length = blocks₂.length ∧
      ∀ (i : ℕ) (hi₁ : i < blocks₁.length) (hi₂ : i < blocks₂.length),
        ShuffleEquiv Γ blocks₁[i] blocks₂[i] := by
  induction blocks₁ generalizing blocks₂ with
  | nil =>
    rcases blocks₂ with _ | ⟨b₂, rest₂⟩
    · exact ⟨rfl, fun _ hi₁ ↦ by simp at hi₁⟩
    · have hemp : b₂ ++ rest₂.flatten = [] := shuffleEquiv_nil_iff.mp hsh
      exact (h₂.2.2.1 b₂ List.mem_cons_self (List.append_eq_nil_iff.mp hemp).1).elim
  | cons b₁ rest₁ ih =>
    rcases blocks₂ with _ | ⟨b₂, rest₂⟩
    · have hemp : b₁ ++ rest₁.flatten = [] := shuffleEquiv_nil_iff.mp hsh.symm
      exact (h₁.2.2.1 b₁ List.mem_cons_self (List.append_eq_nil_iff.mp hemp).1).elim
    · have hflat₁ : (b₁ :: rest₁).flatten = b₁ ++ rest₁.flatten := rfl
      have hflat₂ : (b₂ :: rest₂).flatten = b₂ ++ rest₂.flatten := rfl
      rw [hflat₁, hflat₂] at hsh
      have hmem_iff : ∀ s : Syllable M, s ∈ b₁ ↔ s ∈ b₂ := fun s ↦ by
        rw [← canMoveFront_cons_iff_mem_of_isLFNF h₁ s,
          ← canMoveFront_cons_iff_mem_of_isLFNF h₂ s,
          canMoveFront_iff_of_shuffleEquiv hsh]
      have hb₁ := h₁.2.1 b₁ List.mem_cons_self
      have hb₂ := h₂.2.1 b₂ List.mem_cons_self
      have hsh_b : ShuffleEquiv Γ b₁ b₂ := shuffleEquiv_of_perm_of_isCompleteBlock hb₁ hb₂
        ((List.perm_ext_iff_of_nodup hb₁.nodup hb₂.nodup).mpr hmem_iff)
      have hsh_rest :=
        shuffleEquiv_append_left_cancel b₂ (((hsh_b.append_right rest₁.flatten).symm).trans hsh)
      obtain ⟨hlen, hblocks⟩ := ih h₁.tail h₂.tail hsh_rest
      refine ⟨congrArg Nat.succ hlen, fun i hi₁ hi₂ ↦ ?_⟩
      cases i with
      | zero => exact hsh_b
      | succ j => exact hblocks j (Nat.lt_of_succ_lt_succ hi₁) (Nat.lt_of_succ_lt_succ hi₂)

/-- Uniqueness of left Foata normal form in `MonoidGraphProduct Γ M`: any two LFNF
decompositions evaluating to the same element have the same number of blocks and
shuffle-equivalent blocks at each index. -/
theorem isLFNF_unique {M : V → Type*} [∀ v, Monoid (M v)]
    {blocks₁ blocks₂ : List (List (Syllable M))}
    (h₁ : IsLFNF Γ blocks₁) (h₂ : IsLFNF Γ blocks₂)
    (heval : evalWord Γ blocks₁.flatten = evalWord Γ blocks₂.flatten) :
    blocks₁.length = blocks₂.length ∧
      ∀ (i : ℕ) (hi₁ : i < blocks₁.length) (hi₂ : i < blocks₂.length),
        ShuffleEquiv Γ blocks₁[i] blocks₂[i] :=
  isLFNF_unique_of_shuffleEquiv h₁ h₂ ((evalWord_eq_evalWord_iff h₁.1 h₂.1).mp heval)

/-- Every reduced syllable word admits a right Foata normal form shuffle-equivalent to it. -/
theorem exists_isRFNF_of_isReducedWord (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    ∃ blocks : List (List (Syllable M)), IsRFNF Γ blocks ∧ ShuffleEquiv Γ blocks.flatten W := by
  obtain ⟨blocks', hlfnf, hsh⟩ := exists_isLFNF_of_isReducedWord Γ (isReducedWord_reverse hW)
  refine ⟨blocks'.reverse.map List.reverse, isRFNF_iff_isLFNF_reverse.mpr ?_, ?_⟩
  · have hinv : ((blocks'.reverse.map List.reverse).reverse.map List.reverse) = blocks' := by simp
    rwa [hinv]
  · rw [flatten_reverse_map_reverse]
    simpa using shuffleEquiv_reverse hsh

/-- Every syllable word `W` admits a right Foata normal form evaluating to `evalWord Γ W`. -/
theorem exists_isRFNF_of_word (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (W : List (Syllable M)) :
    ∃ blocks : List (List (Syllable M)),
      IsRFNF Γ blocks ∧ evalWord Γ blocks.flatten = evalWord Γ W := by
  obtain ⟨W', hW', _, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) W
  obtain ⟨blocks, hrfnf, hsh⟩ := exists_isRFNF_of_isReducedWord Γ hW'
  exact ⟨blocks, hrfnf, hsh.evalWord_eq.trans heval⟩

/-- Every element of `MonoidGraphProduct Γ M` admits a right Foata normal form. -/
theorem exists_isRFNF (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (g : MonoidGraphProduct Γ M) :
    ∃ blocks : List (List (Syllable M)), IsRFNF Γ blocks ∧ evalWord Γ blocks.flatten = g := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  exact exists_isRFNF_of_word Γ W

/-- Uniqueness of right Foata normal form up to blockwise shuffle equivalence. -/
theorem isRFNF_unique_of_shuffleEquiv {blocks₁ blocks₂ : List (List (Syllable M))}
    (h₁ : IsRFNF Γ blocks₁) (h₂ : IsRFNF Γ blocks₂)
    (hsh : ShuffleEquiv Γ blocks₁.flatten blocks₂.flatten) :
    blocks₁.length = blocks₂.length ∧
      ∀ (i : ℕ) (hi₁ : i < blocks₁.length) (hi₂ : i < blocks₂.length),
        ShuffleEquiv Γ blocks₁[i] blocks₂[i] := by
  have hsh_rev : ShuffleEquiv Γ (blocks₁.reverse.map List.reverse).flatten
      (blocks₂.reverse.map List.reverse).flatten := by
    rw [flatten_reverse_map_reverse, flatten_reverse_map_reverse]
    exact shuffleEquiv_reverse hsh
  obtain ⟨hlen_rev, hblocks_rev⟩ := isLFNF_unique_of_shuffleEquiv
    (isRFNF_iff_isLFNF_reverse.mp h₁) (isRFNF_iff_isLFNF_reverse.mp h₂) hsh_rev
  have hlen : blocks₁.length = blocks₂.length := by simpa using hlen_rev
  refine ⟨hlen, fun i hi₁ hi₂ ↦ ?_⟩
  let j := blocks₁.length - 1 - i
  have hj₁ : j < (blocks₁.reverse.map List.reverse).length := by simp [j]; omega
  have hj₂ : j < (blocks₂.reverse.map List.reverse).length := by simp [j, ← hlen]; omega
  have hstep := hblocks_rev j hj₁ hj₂
  simp only [List.getElem_map, List.getElem_reverse, j] at hstep
  have hidx₁ : blocks₁.length - 1 - (blocks₁.length - 1 - i) = i := by omega
  have hidx₂ : blocks₂.length - 1 - (blocks₁.length - 1 - i) = i := by omega
  have hstep' : ShuffleEquiv Γ blocks₁[i].reverse blocks₂[i].reverse := by
    simpa only [hidx₁, hidx₂] using hstep
  simpa using shuffleEquiv_reverse hstep'

/-- Uniqueness of right Foata normal form in `MonoidGraphProduct Γ M`. -/
theorem isRFNF_unique {M : V → Type*} [∀ v, Monoid (M v)]
    {blocks₁ blocks₂ : List (List (Syllable M))}
    (h₁ : IsRFNF Γ blocks₁) (h₂ : IsRFNF Γ blocks₂)
    (heval : evalWord Γ blocks₁.flatten = evalWord Γ blocks₂.flatten) :
    blocks₁.length = blocks₂.length ∧
      ∀ (i : ℕ) (hi₁ : i < blocks₁.length) (hi₂ : i < blocks₂.length),
        ShuffleEquiv Γ blocks₁[i] blocks₂[i] :=
  isRFNF_unique_of_shuffleEquiv h₁ h₂ ((evalWord_eq_evalWord_iff h₁.1 h₂.1).mp heval)

end ExistenceAndUniqueness

section BlockLengths

variable {V : Type*} (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]

/-- The left block length `\ell^l_\Gamma(W)` of a syllable word `W`, defined as the number of
blocks in any left Foata normal form evaluating to `evalWord Γ W`. -/
noncomputable def wordLeftBlockLength (W : List (Syllable M)) : ℕ :=
  (Classical.choose (exists_isLFNF_of_word Γ W)).length

/-- Definitional formula for `wordLeftBlockLength Γ W`. -/
theorem wordLeftBlockLength_def (W : List (Syllable M)) :
    wordLeftBlockLength Γ W = (Classical.choose (exists_isLFNF_of_word Γ W)).length := rfl

/-- The left block length `\ell^l_\Gamma(g)` of an element `g : MonoidGraphProduct Γ M`, defined as
the number of blocks in any left Foata normal form representing `g`. -/
noncomputable def leftBlockLength (g : MonoidGraphProduct Γ M) : ℕ :=
  (Classical.choose (exists_isLFNF Γ g)).length

/-- Definitional formula for `leftBlockLength Γ g`. -/
theorem leftBlockLength_def (g : MonoidGraphProduct Γ M) :
    leftBlockLength Γ g = (Classical.choose (exists_isLFNF Γ g)).length := rfl

/-- The right block length `\ell^r_\Gamma(W)` of a syllable word `W`, defined as the number of
blocks in any right Foata normal form evaluating to `evalWord Γ W`. -/
noncomputable def wordRightBlockLength (W : List (Syllable M)) : ℕ :=
  (Classical.choose (exists_isRFNF_of_word Γ W)).length

/-- Definitional formula for `wordRightBlockLength Γ W`. -/
theorem wordRightBlockLength_def (W : List (Syllable M)) :
    wordRightBlockLength Γ W = (Classical.choose (exists_isRFNF_of_word Γ W)).length := rfl

/-- The right block length `\ell^r_\Gamma(g)` of an element `g : MonoidGraphProduct Γ M`, defined
as the number of blocks in any right Foata normal form representing `g`. -/
noncomputable def rightBlockLength (g : MonoidGraphProduct Γ M) : ℕ :=
  (Classical.choose (exists_isRFNF Γ g)).length

/-- Definitional formula for `rightBlockLength Γ g`. -/
theorem rightBlockLength_def (g : MonoidGraphProduct Γ M) :
    rightBlockLength Γ g = (Classical.choose (exists_isRFNF Γ g)).length := rfl

variable {Γ}

/-- The left block length of the evaluation of a left Foata normal form equals its block count. -/
@[simp, grind =] theorem leftBlockLength_evalWord_of_isLFNF {blocks : List (List (Syllable M))}
    (h : IsLFNF Γ blocks) : leftBlockLength Γ (evalWord Γ blocks.flatten) = blocks.length := by
  have hspec := Classical.choose_spec (exists_isLFNF Γ (evalWord Γ blocks.flatten))
  exact (isLFNF_unique hspec.1 h hspec.2).1

/-- The right block length of the evaluation of a right Foata normal form equals its block count.
-/
@[simp, grind =] theorem rightBlockLength_evalWord_of_isRFNF {blocks : List (List (Syllable M))}
    (h : IsRFNF Γ blocks) : rightBlockLength Γ (evalWord Γ blocks.flatten) = blocks.length := by
  have hspec := Classical.choose_spec (exists_isRFNF Γ (evalWord Γ blocks.flatten))
  exact (isRFNF_unique hspec.1 h hspec.2).1

/-- Any LFNF evaluating to `evalWord Γ W` has length `wordLeftBlockLength Γ W`. -/
theorem wordLeftBlockLength_eq_of_isLFNF {W : List (Syllable M)}
    {blocks : List (List (Syllable M))} (h : IsLFNF Γ blocks)
    (heval : evalWord Γ blocks.flatten = evalWord Γ W) :
    wordLeftBlockLength Γ W = blocks.length := by
  have hspec := Classical.choose_spec (exists_isLFNF_of_word Γ W)
  exact (isLFNF_unique hspec.1 h (hspec.2.trans heval.symm)).1

/-- Any RFNF evaluating to `evalWord Γ W` has length `wordRightBlockLength Γ W`. -/
theorem wordRightBlockLength_eq_of_isRFNF {W : List (Syllable M)}
    {blocks : List (List (Syllable M))} (h : IsRFNF Γ blocks)
    (heval : evalWord Γ blocks.flatten = evalWord Γ W) :
    wordRightBlockLength Γ W = blocks.length := by
  have hspec := Classical.choose_spec (exists_isRFNF_of_word Γ W)
  exact (isRFNF_unique hspec.1 h (hspec.2.trans heval.symm)).1

/-- Words evaluating to the same element in `MonoidGraphProduct Γ M` have equal left block length.
-/
theorem wordLeftBlockLength_eq_of_evalWord_eq {W₁ W₂ : List (Syllable M)}
    (heval : evalWord Γ W₁ = evalWord Γ W₂) :
    wordLeftBlockLength Γ W₁ = wordLeftBlockLength Γ W₂ := by
  have hspec := Classical.choose_spec (exists_isLFNF_of_word Γ W₂)
  exact wordLeftBlockLength_eq_of_isLFNF hspec.1 (hspec.2.trans heval.symm)

/-- Words evaluating to the same element in `MonoidGraphProduct Γ M` have equal right block length.
-/
theorem wordRightBlockLength_eq_of_evalWord_eq {W₁ W₂ : List (Syllable M)}
    (heval : evalWord Γ W₁ = evalWord Γ W₂) :
    wordRightBlockLength Γ W₁ = wordRightBlockLength Γ W₂ := by
  have hspec := Classical.choose_spec (exists_isRFNF_of_word Γ W₂)
  exact wordRightBlockLength_eq_of_isRFNF hspec.1 (hspec.2.trans heval.symm)

/-- Word left block length agrees with `leftBlockLength` of the evaluated element. -/
@[simp, grind =] theorem wordLeftBlockLength_eq_leftBlockLength_evalWord (W : List (Syllable M)) :
    wordLeftBlockLength Γ W = leftBlockLength Γ (evalWord Γ W) := by
  have hspec := Classical.choose_spec (exists_isLFNF Γ (evalWord Γ W))
  rw [wordLeftBlockLength_eq_of_isLFNF hspec.1 hspec.2, leftBlockLength_def]

/-- Word right block length agrees with `rightBlockLength` of the evaluated element. -/
@[simp, grind =] theorem wordRightBlockLength_eq_rightBlockLength_evalWord (W : List (Syllable M)) :
    wordRightBlockLength Γ W = rightBlockLength Γ (evalWord Γ W) := by
  have hspec := Classical.choose_spec (exists_isRFNF Γ (evalWord Γ W))
  rw [wordRightBlockLength_eq_of_isRFNF hspec.1 hspec.2, rightBlockLength_def]

/-- The identity element `1 : MonoidGraphProduct Γ M` has left block length `0`. -/
@[simp, grind =] theorem leftBlockLength_one :
    leftBlockLength Γ (1 : MonoidGraphProduct Γ M) = 0 := by
  simpa using leftBlockLength_evalWord_of_isLFNF (isLFNF_nil Γ (M := M))

/-- The identity element `1 : MonoidGraphProduct Γ M` has right block length `0`. -/
@[simp, grind =] theorem rightBlockLength_one :
    rightBlockLength Γ (1 : MonoidGraphProduct Γ M) = 0 := by
  simpa using rightBlockLength_evalWord_of_isRFNF (isRFNF_nil Γ (M := M))

/-- An element of `MonoidGraphProduct Γ M` has left block length `0` iff it equals `1`. -/
@[simp, grind =] theorem leftBlockLength_eq_zero_iff {g : MonoidGraphProduct Γ M} :
    leftBlockLength Γ g = 0 ↔ g = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ hg ▸ leftBlockLength_one⟩
  have hspec := Classical.choose_spec (exists_isLFNF Γ g)
  have hemp : Classical.choose (exists_isLFNF Γ g) = [] := List.eq_nil_of_length_eq_zero h0
  rw [← hspec.2, hemp]; simp

/-- An element of `MonoidGraphProduct Γ M` has right block length `0` iff it equals `1`. -/
@[simp, grind =] theorem rightBlockLength_eq_zero_iff {g : MonoidGraphProduct Γ M} :
    rightBlockLength Γ g = 0 ↔ g = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ hg ▸ rightBlockLength_one⟩
  have hspec := Classical.choose_spec (exists_isRFNF Γ g)
  have hemp : Classical.choose (exists_isRFNF Γ g) = [] := List.eq_nil_of_length_eq_zero h0
  rw [← hspec.2, hemp]; simp

/-- Every nontrivial vertex element `of Γ M v x` (`x ≠ 1`) has left block length `1`. -/
@[simp, grind =] theorem leftBlockLength_of_ne_one {v : V} {x : M v} (hx : x ≠ 1) :
    leftBlockLength Γ (of Γ M v x) = 1 := by
  have hsing : IsLFNF Γ [[(⟨v, ⟨x, hx⟩⟩ : Syllable M)]] :=
    isLFNF_singleton_iff.mpr ⟨isCompleteBlock_singleton Γ _, List.cons_ne_nil _ []⟩
  simpa [evalWord_singleton] using leftBlockLength_evalWord_of_isLFNF hsing

/-- Every nontrivial vertex element `of Γ M v x` (`x ≠ 1`) has right block length `1`. -/
@[simp, grind =] theorem rightBlockLength_of_ne_one {v : V} {x : M v} (hx : x ≠ 1) :
    rightBlockLength Γ (of Γ M v x) = 1 := by
  have hsing : IsRFNF Γ [[(⟨v, ⟨x, hx⟩⟩ : Syllable M)]] :=
    isRFNF_singleton_iff.mpr ⟨isCompleteBlock_singleton Γ _, List.cons_ne_nil _ []⟩
  simpa [evalWord_singleton] using rightBlockLength_evalWord_of_isRFNF hsing

end BlockLengths

end Papers.arxiv_2403_13614

end

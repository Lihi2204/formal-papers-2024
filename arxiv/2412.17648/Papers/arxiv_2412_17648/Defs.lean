module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary and K. V. Krishna,
"Characterization of Word-Representable Graphs using Modular Decomposition",
arXiv:2412.17648v1, https://arxiv.org/abs/2412.17648v1. Original paper copyright (c) 2024
Tithi Dwary and K. V. Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2412_17648/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Lattice.Nat

/-!
# Word-Representable and Permutationally Representable Graphs

This module formalizes the foundational definitions and structural lemmas on word-representable
graphs, $k$-uniform words, representation numbers, permutationally representable graphs, and
permutation-representation numbers from the preliminaries of Dwary and Krishna
(`arXiv:2412.17648v1`).

## Main declarations

* `Papers.arxiv_2412_17648.wordRestrict`: the restricted subword $w_B$ retaining letters in
  $B \subseteq V$.
* `Papers.arxiv_2412_17648.letterCount`: the number of occurrences of a letter $v$ in a word $w$.
* `Papers.arxiv_2412_17648.alternatingWord`: the alternating word $ababa\cdots$ of given length
  starting at $a$.
* `Papers.arxiv_2412_17648.WordAlternates`: strict alternation of two distinct vertices $a$ and
  $b$ in $w$.
* `Papers.arxiv_2412_17648.RepresentsWord`, `Papers.arxiv_2412_17648.IsWordRepresentable`: word
  representation and word-representability of a simple graph.
* `Papers.arxiv_2412_17648.IsUniformWord`, `Papers.arxiv_2412_17648.IsKWordRepresentable`,
  `Papers.arxiv_2412_17648.representationNumber`: $k$-uniform words, $k$-word-representability,
  and the representation number $\mathcal{R}(G)$.
* `Papers.arxiv_2412_17648.IsPermWord`, `Papers.arxiv_2412_17648.IsKPermRepresentable`,
  `Papers.arxiv_2412_17648.IsPermRepresentable`,
  `Papers.arxiv_2412_17648.permRepresentationNumber`: permutation words, permutational
  $k$-representability, permutational representability, and the permutation-representation number
  $\mathcal{R}^p(G)$.
* `Papers.arxiv_2412_17648.wordAlternates_flatten_of_isPermWord`: pairwise order characterization
  of letter alternation in a concatenation of permutation words.
* `Papers.arxiv_2412_17648.isWordRepresentable_iff_exists_isKWordRepresentable`: Kitaev--Pyatkin
  uniformization equivalence.
* `Papers.arxiv_2412_17648.IsKWordRepresentable.isKPermRepresentable_induce_neighborSet`:
  Kitaev--Pyatkin neighborhood permutation theorem showing that every open neighborhood in a
  $k$-word-representable graph is permutationally $k$-representable.
* `Papers.arxiv_2412_17648.representationNumber_cycleGraph_five`,
  `Papers.arxiv_2412_17648.representationNumber_cycleGraph_six`,
  `Papers.arxiv_2412_17648.isKPermRepresentable_cycleGraph_six_three`: concrete representation
  benchmarks on the cycle graphs $C_5$ and $C_6$.

## Source correspondence

* Section 1 (Introduction and Preliminaries, `main.tex` lines 64--69): subwords $u \ll w$,
  subset restrictions $w_B$, alternating pairs, word-representable graphs, $k$-uniform words,
  $k$-word-representable graphs, $\mathcal{R}(G)$, permutationally $k$-representable graphs,
  $\mathcal{R}^p(G)$, and $\mathcal{R}(G) \le \mathcal{R}^p(G)$.
* Section 2 (`main.tex` lines 179, 197, 209): monotonicity of $k$-word and permutational
  $k$-representations, neighborhood permutational representability, and cycle benchmarks $C_5$ and
  $C_6$.
-/

@[expose] public section

namespace Papers.arxiv_2412_17648

open SimpleGraph

/-! ### Subwords, subset restriction, letter counts, and alternation -/

section Words

variable {V : Type*}

/-- The subword $w_B$ obtained from $w$ by retaining only the letters belonging to $B$. -/
noncomputable def wordRestrict (w : List V) (B : Set V) : List V := by
  classical exact w.filter (· ∈ B)

theorem wordRestrict_def (w : List V) (B : Set V) :
    wordRestrict w B = (by classical exact w.filter (· ∈ B)) := rfl

/-- Bridge from `wordRestrict` to `List.filter` when membership in `B` is decidable. -/
theorem wordRestrict_eq_filter (w : List V) (B : Set V) [DecidablePred (· ∈ B)] :
    wordRestrict w B = w.filter (· ∈ B) := by
  rw [wordRestrict_def]
  exact List.filter_congr fun x _ ↦ by by_cases hx : x ∈ B <;> simp [hx]

@[simp]
theorem wordRestrict_nil (B : Set V) : wordRestrict ([] : List V) B = [] := by
  classical simp [wordRestrict_eq_filter]

/-- Retaining letters in `B` keeps a head letter belonging to `B`. -/
theorem wordRestrict_cons_of_mem {x : V} {w : List V} {B : Set V} (hx : x ∈ B) :
    wordRestrict (x :: w) B = x :: wordRestrict w B := by
  classical simp [wordRestrict_eq_filter, hx]

/-- Retaining letters in `B` drops a head letter outside `B`. -/
theorem wordRestrict_cons_of_notMem {x : V} {w : List V} {B : Set V} (hx : x ∉ B) :
    wordRestrict (x :: w) B = wordRestrict w B := by
  classical simp [wordRestrict_eq_filter, hx]

@[simp]
theorem wordRestrict_append (w₁ w₂ : List V) (B : Set V) :
    wordRestrict (w₁ ++ w₂) B = wordRestrict w₁ B ++ wordRestrict w₂ B := by
  classical simp [wordRestrict_eq_filter]

/-- Restricting a concatenation of words restricts each constituent word. -/
theorem wordRestrict_flatten (ws : List (List V)) (B : Set V) :
    wordRestrict ws.flatten B = (ws.map (wordRestrict · B)).flatten := by
  induction ws with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- The restricted word $w_B$ is a subword ($w_B \ll w$) of $w$. -/
theorem wordRestrict_sublist (w : List V) (B : Set V) : (wordRestrict w B).Sublist w := by
  classical rw [wordRestrict_eq_filter]; exact List.filter_sublist

@[simp]
theorem mem_wordRestrict_iff {w : List V} {B : Set V} {x : V} :
    x ∈ wordRestrict w B ↔ x ∈ w ∧ x ∈ B := by
  classical simp [wordRestrict_eq_filter]

@[simp]
theorem wordRestrict_wordRestrict (w : List V) (B C : Set V) :
    wordRestrict (wordRestrict w B) C = wordRestrict w (B ∩ C) := by
  classical
  simp only [wordRestrict_eq_filter, List.filter_filter]
  exact List.filter_congr fun x _ ↦ by by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;> simp [hb, hc]

/-- Restricting a mapped word to the image of a set under an injective map commutes with `map`. -/
theorem wordRestrict_map_image {W : Type*} {f : W → V} (hf : Function.Injective f)
    (w : List W) (B : Set W) :
    wordRestrict (w.map f) (f '' B) = (wordRestrict w B).map f := by
  induction w with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x ∈ B
    · rw [List.map_cons, wordRestrict_cons_of_mem (Set.mem_image_of_mem f hx),
        wordRestrict_cons_of_mem hx, List.map_cons, ih]
    · have hfx : f x ∉ f '' B := by rwa [hf.mem_set_image]
      rw [List.map_cons, wordRestrict_cons_of_notMem hfx, wordRestrict_cons_of_notMem hx, ih]

/-- The number of occurrences of the letter $v$ in the word $w$. -/
noncomputable def letterCount (w : List V) (v : V) : ℕ := by
  classical exact w.count v

theorem letterCount_def (w : List V) (v : V) :
    letterCount w v = (by classical exact w.count v) := rfl

/-- Bridge from `letterCount` to `List.count` when equality on `V` is decidable. -/
theorem letterCount_eq_count [DecidableEq V] (w : List V) (v : V) :
    letterCount w v = w.count v := by
  rw [letterCount_def]; convert rfl

@[simp]
theorem letterCount_nil (v : V) : letterCount ([] : List V) v = 0 := by
  classical simp [letterCount_eq_count]

@[simp]
theorem letterCount_cons_self (v : V) (w : List V) :
    letterCount (v :: w) v = letterCount w v + 1 := by
  classical simp [letterCount_eq_count]

/-- Prepending a letter distinct from $v$ leaves the count of $v$ unchanged. -/
theorem letterCount_cons_of_ne {u v : V} (h : u ≠ v) (w : List V) :
    letterCount (u :: w) v = letterCount w v := by
  classical simp [letterCount_eq_count, h]

@[simp]
theorem letterCount_append (w₁ w₂ : List V) (v : V) :
    letterCount (w₁ ++ w₂) v = letterCount w₁ v + letterCount w₂ v := by
  classical simp [letterCount_eq_count]

/-- A letter occurs positively many times in $w$ if and only if it belongs to $w$. -/
theorem letterCount_pos_iff_mem {w : List V} {v : V} : 0 < letterCount w v ↔ v ∈ w := by
  classical simp [letterCount_eq_count, List.count_pos_iff]

/-- A letter has count zero in $w$ if and only if it does not belong to $w$. -/
theorem letterCount_eq_zero_iff_notMem {w : List V} {v : V} : letterCount w v = 0 ↔ v ∉ w := by
  classical simp [letterCount_eq_count, List.count_eq_zero]

/-- Restricting $w$ to $B$ preserves the count of every letter $v \in B$. -/
theorem letterCount_wordRestrict_of_mem (w : List V) {B : Set V} {v : V} (hv : v ∈ B) :
    letterCount (wordRestrict w B) v = letterCount w v := by
  induction w with
  | nil => simp
  | cons x l ih =>
    by_cases hxv : x = v
    · subst hxv; simp [wordRestrict_cons_of_mem hv, ih]
    · by_cases hx : x ∈ B
      · rw [wordRestrict_cons_of_mem hx, letterCount_cons_of_ne hxv, letterCount_cons_of_ne hxv, ih]
      · rw [wordRestrict_cons_of_notMem hx, letterCount_cons_of_ne hxv, ih]

/-- For $a \neq b$, the length of $w_{\{a, b\}}$ equals the sum of the counts of $a$ and $b$. -/
theorem length_wordRestrict_pair (w : List V) {a b : V} (hab : a ≠ b) :
    (wordRestrict w {a, b}).length = letterCount w a + letterCount w b := by
  induction w with
  | nil => simp
  | cons x l ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [wordRestrict_cons_of_mem (by simp), List.length_cons, ih, letterCount_cons_self,
        letterCount_cons_of_ne hab]; omega
    · by_cases hxb : x = b
      · subst hxb
        rw [wordRestrict_cons_of_mem (by simp), List.length_cons, ih,
          letterCount_cons_of_ne hab.symm, letterCount_cons_self]; omega
      · rw [wordRestrict_cons_of_notMem (by simp [hxa, hxb]), ih, letterCount_cons_of_ne hxa,
          letterCount_cons_of_ne hxb]

private lemma letterCount_map_of_injective {W : Type*} {f : W → V} (hf : Function.Injective f)
    (w : List W) (x : W) : letterCount (w.map f) (f x) = letterCount w x := by
  induction w with
  | nil => simp
  | cons y l ih =>
    by_cases hyx : y = x
    · subst hyx; simp [ih]
    · rw [List.map_cons, letterCount_cons_of_ne (hf.ne hyx), letterCount_cons_of_ne hyx, ih]

/-- The alternating two-letter word $ababa\cdots$ of length $m$ starting with $a$. -/
def alternatingWord (a b : V) : ℕ → List V
  | 0 => []
  | n + 1 => a :: alternatingWord b a n

@[simp] theorem alternatingWord_zero (a b : V) : alternatingWord a b 0 = [] := rfl

@[simp]
theorem alternatingWord_succ (a b : V) (n : ℕ) :
    alternatingWord a b (n + 1) = a :: alternatingWord b a n := rfl

@[simp]
theorem length_alternatingWord (a b : V) (m : ℕ) : (alternatingWord a b m).length = m := by
  induction m generalizing a b with
  | zero => rfl
  | succ _ ih => simp [ih]

private lemma mem_alternatingWord_subset {a b x : V} {m : ℕ}
    (hx : x ∈ alternatingWord a b m) : x = a ∨ x = b := by
  induction m generalizing a b with
  | zero => simp at hx
  | succ _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · exact (ih hx).symm

/-- Every alternating word of length at least $2$ has support $\{a, b\}$. -/
theorem mem_alternatingWord {a b x : V} {m : ℕ} (hm : 2 ≤ m) :
    x ∈ alternatingWord a b m ↔ x = a ∨ x = b := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨mem_alternatingWord_subset, ?_⟩
  rintro (rfl | rfl) <;> simp

/-- For $a \neq b$, adjacent letters in `alternatingWord a b m` are distinct. -/
theorem isChain_ne_alternatingWord {a b : V} (hab : a ≠ b) (m : ℕ) :
    (alternatingWord a b m).IsChain (· ≠ ·) := by
  induction m generalizing a b with
  | zero => exact .nil
  | succ n ih =>
    cases n with
    | zero => exact .singleton a
    | succ _ => exact List.isChain_cons_cons.mpr ⟨hab, ih hab.symm⟩

private lemma map_alternatingWord {W : Type*} (f : W → V) (a b : W) (m : ℕ) :
    (alternatingWord a b m).map f = alternatingWord (f a) (f b) m := by
  induction m generalizing a b with
  | zero => rfl
  | succ _ ih => simp [ih]

private lemma alternatingWord_two_mul_eq_flatten (a b : V) (k : ℕ) :
    alternatingWord a b (2 * k) = (List.replicate k [a, b]).flatten := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Nat.mul_succ, alternatingWord_succ, alternatingWord_succ, ih, List.replicate_succ,
      List.flatten_cons, List.cons_append, List.cons_append, List.nil_append]

private lemma alternatingWord_odd_append (a b : V) (k : ℕ) :
    alternatingWord a b (2 * k + 1) ++ [b] = alternatingWord a b (2 * (k + 1)) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have h2 : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
    rw [h1, alternatingWord_succ, alternatingWord_succ, List.cons_append, List.cons_append, ih,
      h2, alternatingWord_succ, alternatingWord_succ]

private lemma alternatingWord_even_append_pair (a b : V) (k : ℕ) :
    alternatingWord a b (2 * k) ++ [a, b] = alternatingWord a b (2 * (k + 1)) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
    have h2 : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
    rw [h1, alternatingWord_succ, alternatingWord_succ, List.cons_append, List.cons_append, ih,
      h2, alternatingWord_succ, alternatingWord_succ]

private lemma letterCount_alternatingWord_even {a b : V} (hab : a ≠ b) (k : ℕ) :
    letterCount (alternatingWord a b (2 * k)) a = k ∧
      letterCount (alternatingWord a b (2 * k)) b = k := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Nat.mul_succ, alternatingWord_succ, alternatingWord_succ]
    simp [letterCount_cons_of_ne hab, letterCount_cons_of_ne hab.symm, ih.1, ih.2]

private lemma letterCount_alternatingWord_odd {a b : V} (hab : a ≠ b) (k : ℕ) :
    letterCount (alternatingWord a b (2 * k + 1)) a = k + 1 ∧
      letterCount (alternatingWord a b (2 * k + 1)) b = k := by
  have hev := letterCount_alternatingWord_even hab.symm k
  simp [letterCount_cons_of_ne hab, hev.1, hev.2]

private lemma eq_alternatingWord_of_isChain {l : List V} {a b : V}
    (hl : ∀ x ∈ l, x = a ∨ x = b) (hc : l.IsChain (· ≠ ·)) :
    l = alternatingWord a b l.length ∨ l = alternatingWord b a l.length := by
  induction l with
  | nil => exact .inl rfl
  | cons x t ih =>
    cases t with
    | nil =>
      rcases hl x List.mem_cons_self with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | cons y rest =>
      rw [List.isChain_cons_cons] at hc
      have hsub : ∀ z ∈ y :: rest, z = a ∨ z = b := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
      rcases ih hsub hc.2 with hy | hy
      · have hya : y = a := by simpa using congr_arg List.head? hy
        subst hya
        rcases hl x List.mem_cons_self with rfl | rfl
        · exact (hc.1 rfl).elim
        · exact .inr (congr_arg (x :: ·) hy)
      · have hyb : y = b := by simpa using congr_arg List.head? hy
        subst hyb
        rcases hl x List.mem_cons_self with rfl | rfl
        · exact .inl (congr_arg (x :: ·) hy)
        · exact (hc.1 rfl).elim

/-- Two vertices $a$ and $b$ alternate in $w$ when $a \neq b$ and the restricted word
$w_{\{a, b\}}$ has length at least $2$ and alternates strictly between $a$ and $b$. -/
def WordAlternates (w : List V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ m ≥ 2,
    wordRestrict w {a, b} = alternatingWord a b m ∨
      wordRestrict w {a, b} = alternatingWord b a m

theorem wordAlternates_def (w : List V) (a b : V) :
    WordAlternates w a b =
      (a ≠ b ∧ ∃ m ≥ 2,
        wordRestrict w {a, b} = alternatingWord a b m ∨
          wordRestrict w {a, b} = alternatingWord b a m) := rfl

@[grind =]
theorem wordAlternates_iff {w : List V} {a b : V} :
    WordAlternates w a b ↔
      a ≠ b ∧ ∃ m ≥ 2,
        wordRestrict w {a, b} = alternatingWord a b m ∨
          wordRestrict w {a, b} = alternatingWord b a m := Iff.rfl

/-- Alternating vertices are distinct. -/
theorem WordAlternates.ne {w : List V} {a b : V} (h : WordAlternates w a b) : a ≠ b := h.1

/-- The first of two alternating vertices occurs in the word. -/
theorem WordAlternates.mem_left {w : List V} {a b : V} (h : WordAlternates w a b) : a ∈ w := by
  obtain ⟨_, m, hm, h1 | h2⟩ := h
  · exact (mem_wordRestrict_iff.mp (h1 ▸ (mem_alternatingWord hm).mpr (.inl rfl))).1
  · exact (mem_wordRestrict_iff.mp (h2 ▸ (mem_alternatingWord hm).mpr (.inr rfl))).1

/-- Symmetry of letter alternation in a word. -/
theorem WordAlternates.symm {w : List V} {a b : V} (h : WordAlternates w a b) :
    WordAlternates w b a := by
  obtain ⟨hab, m, hm, h1⟩ := h
  exact ⟨hab.symm, m, hm, by rw [Set.pair_comm]; exact h1.symm⟩

/-- The second of two alternating vertices occurs in the word. -/
theorem WordAlternates.mem_right {w : List V} {a b : V} (h : WordAlternates w a b) : b ∈ w :=
  h.symm.mem_left

/-- Alternation of two vertices in a word is symmetric. -/
theorem wordAlternates_comm {w : List V} {a b : V} :
    WordAlternates w a b ↔ WordAlternates w b a := ⟨WordAlternates.symm, WordAlternates.symm⟩

@[simp]
theorem not_wordAlternates_self (w : List V) (a : V) : ¬ WordAlternates w a a := fun h ↦ h.ne rfl

/-- Two letters $a$ and $b$ alternate in $w$ if and only if $a \neq b$, both occur in $w$, and
adjacent letters in $w_{\{a, b\}}$ are distinct. -/
theorem wordAlternates_iff_isChain {w : List V} {a b : V} :
    WordAlternates w a b ↔
      a ≠ b ∧ a ∈ w ∧ b ∈ w ∧ (wordRestrict w {a, b}).IsChain (· ≠ ·) := by
  refine ⟨fun h ↦ ⟨h.ne, h.mem_left, h.mem_right, ?_⟩, ?_⟩
  · obtain ⟨hab, m, _, h1 | h2⟩ := h
    · exact h1 ▸ isChain_ne_alternatingWord hab m
    · exact h2 ▸ isChain_ne_alternatingWord hab.symm m
  · rintro ⟨hab, ha, hb, hc⟩
    have hl : ∀ x ∈ wordRestrict w {a, b}, x = a ∨ x = b := fun x hx ↦ by
      simpa using (mem_wordRestrict_iff.mp hx).2
    have hlen : 2 ≤ (wordRestrict w {a, b}).length := by
      rw [length_wordRestrict_pair w hab]
      have := letterCount_pos_iff_mem.mpr ha
      have := letterCount_pos_iff_mem.mpr hb
      omega
    exact ⟨hab, (wordRestrict w {a, b}).length, hlen, eq_alternatingWord_of_isChain hl hc⟩

/-- Computable decidability of `WordAlternates` when equality on `V` is decidable. -/
instance instDecidableWordAlternates [DecidableEq V] (w : List V) (a b : V) :
    Decidable (WordAlternates w a b) :=
  decidable_of_iff
    (a ≠ b ∧ a ∈ w ∧ b ∈ w ∧ (w.filter (fun x ↦ decide (x = a ∨ x = b))).IsChain (· ≠ ·))
    (by
      have hfilt : wordRestrict w {a, b} = w.filter (fun x ↦ decide (x = a ∨ x = b)) := by
        rw [wordRestrict_eq_filter]
        exact List.filter_congr fun x _ ↦ by simp
      rw [wordAlternates_iff_isChain, hfilt])

/-- Restricting a word to a superset of $\{a, b\}$ preserves alternation of $a$ and $b$. -/
theorem wordAlternates_wordRestrict_iff {w : List V} {B : Set V} {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) :
    WordAlternates (wordRestrict w B) a b ↔ WordAlternates w a b := by
  simp [wordAlternates_iff, Set.inter_eq_right.mpr (Set.pair_subset ha hb)]

/-- Mapping a word by an injective function preserves alternation. -/
theorem wordAlternates_map_iff {W : Type*} {f : W → V} (hf : Function.Injective f)
    {w : List W} {a b : W} :
    WordAlternates (w.map f) (f a) (f b) ↔ WordAlternates w a b := by
  have himg : f '' ({a, b} : Set W) = {f a, f b} := by simp
  have hmap : wordRestrict (w.map f) {f a, f b} = (wordRestrict w {a, b}).map f := by
    rw [← himg, wordRestrict_map_image hf]
  have hinj : Function.Injective (List.map f) := List.map_injective_iff.mpr hf
  simp only [wordAlternates_iff, hf.ne_iff, hmap]
  refine and_congr_right fun _ ↦ exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [← map_alternatingWord f a b m, ← map_alternatingWord f b a m, hinj.eq_iff, hinj.eq_iff]

/-! ### Word-representable graphs, uniform words, and representation number -/

/-- A word $w$ over $V$ represents $G$ when every vertex of $G$ occurs in $w$ and two vertices
are adjacent in $G$ if and only if they alternate in $w$. -/
def RepresentsWord (G : SimpleGraph V) (w : List V) : Prop :=
  (∀ v : V, v ∈ w) ∧ ∀ a b : V, G.Adj a b ↔ WordAlternates w a b

theorem representsWord_def (G : SimpleGraph V) (w : List V) :
    RepresentsWord G w = ((∀ v : V, v ∈ w) ∧ ∀ a b : V, G.Adj a b ↔ WordAlternates w a b) := rfl

@[grind =]
theorem representsWord_iff {G : SimpleGraph V} {w : List V} :
    RepresentsWord G w ↔ (∀ v : V, v ∈ w) ∧ ∀ a b : V, G.Adj a b ↔ WordAlternates w a b := Iff.rfl

/-- Every vertex of a graph occurs in any word representing it. -/
theorem RepresentsWord.mem {G : SimpleGraph V} {w : List V}
    (h : RepresentsWord G w) (v : V) : v ∈ w := h.1 v

/-- Adjacency in $G$ is equivalent to alternation in any representing word $w$. -/
theorem RepresentsWord.adj_iff {G : SimpleGraph V} {w : List V}
    (h : RepresentsWord G w) {a b : V} : G.Adj a b ↔ WordAlternates w a b := h.2 a b

/-- Computable decidability of `RepresentsWord` on finite decidable graphs. -/
instance instDecidableRepresentsWord [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : List V) :
    Decidable (RepresentsWord G w) :=
  inferInstanceAs (Decidable ((∀ v : V, v ∈ w) ∧ ∀ a b : V, G.Adj a b ↔ WordAlternates w a b))

/-- A simple graph $G$ is word-representable if there exists a word over $V$ representing $G$. -/
def IsWordRepresentable (G : SimpleGraph V) : Prop := ∃ w : List V, RepresentsWord G w

theorem isWordRepresentable_def (G : SimpleGraph V) :
    IsWordRepresentable G = ∃ w : List V, RepresentsWord G w := rfl

@[grind =]
theorem isWordRepresentable_iff {G : SimpleGraph V} :
    IsWordRepresentable G ↔ ∃ w : List V, RepresentsWord G w := Iff.rfl

/-- A word $w$ over $V$ is $k$-uniform when every vertex of $V$ occurs exactly $k$ times in $w$. -/
def IsUniformWord (w : List V) (k : ℕ) : Prop := ∀ v : V, letterCount w v = k

theorem isUniformWord_def (w : List V) (k : ℕ) :
    IsUniformWord w k = ∀ v : V, letterCount w v = k := rfl

@[grind =]
theorem isUniformWord_iff {w : List V} {k : ℕ} :
    IsUniformWord w k ↔ ∀ v : V, letterCount w v = k := Iff.rfl

/-- Computable decidability of `IsUniformWord` on finite vertex types with decidable equality. -/
instance instDecidableIsUniformWord [Fintype V] [DecidableEq V]
    (w : List V) (k : ℕ) : Decidable (IsUniformWord w k) :=
  decidable_of_iff (∀ v : V, w.count v = k) (by simp [isUniformWord_iff, letterCount_eq_count])

/-- Concatenating a $k_1$-uniform word and a $k_2$-uniform word yields a $(k_1 + k_2)$-uniform
word. -/
theorem IsUniformWord.append {w₁ w₂ : List V} {k₁ k₂ : ℕ}
    (h₁ : IsUniformWord w₁ k₁) (h₂ : IsUniformWord w₂ k₂) :
    IsUniformWord (w₁ ++ w₂) (k₁ + k₂) := fun v ↦ by rw [letterCount_append, h₁ v, h₂ v]

/-- A simple graph $G$ is $k$-word-representable if there exists a $k$-uniform word over $V$
representing $G$. -/
def IsKWordRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w : List V, IsUniformWord w k ∧ RepresentsWord G w

theorem isKWordRepresentable_def (G : SimpleGraph V) (k : ℕ) :
    IsKWordRepresentable G k = ∃ w : List V, IsUniformWord w k ∧ RepresentsWord G w := rfl

@[grind =]
theorem isKWordRepresentable_iff {G : SimpleGraph V} {k : ℕ} :
    IsKWordRepresentable G k ↔ ∃ w : List V, IsUniformWord w k ∧ RepresentsWord G w := Iff.rfl

/-- Every $k$-word-representable graph is word-representable. -/
theorem IsKWordRepresentable.isWordRepresentable {G : SimpleGraph V} {k : ℕ}
    (h : IsKWordRepresentable G k) : IsWordRepresentable G :=
  let ⟨w, _, hw⟩ := h; ⟨w, hw⟩

/-- On a nonempty vertex type, any $k$-word-representable graph satisfies $1 \le k$. -/
theorem IsKWordRepresentable.one_le [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKWordRepresentable G k) : 1 ≤ k := by
  obtain ⟨w, hunif, hrep⟩ := h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < letterCount w v := letterCount_pos_iff_mem.mpr (hrep.mem v)
  rw [hunif v] at hpos; omega

/-- The representation number $\mathcal{R}(G)$, defined as the smallest $k$ such that $G$ is
$k$-word-representable. -/
noncomputable def representationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKWordRepresentable G k}

theorem representationNumber_def (G : SimpleGraph V) :
    representationNumber G = sInf {k : ℕ | IsKWordRepresentable G k} := rfl

/-! ### Permutationally representable graphs and permutation-representation number -/

/-- A word $p$ over $V$ is a permutation word when it has no duplicate letters and contains every
vertex of $V$. -/
def IsPermWord (p : List V) : Prop := p.Nodup ∧ ∀ v : V, v ∈ p

theorem isPermWord_def (p : List V) : IsPermWord p = (p.Nodup ∧ ∀ v : V, v ∈ p) := rfl

@[grind =]
theorem isPermWord_iff {p : List V} : IsPermWord p ↔ p.Nodup ∧ ∀ v : V, v ∈ p := Iff.rfl

/-- Computable decidability of `IsPermWord` on finite vertex types with decidable equality. -/
instance instDecidableIsPermWord [Fintype V] [DecidableEq V] (p : List V) :
    Decidable (IsPermWord p) :=
  inferInstanceAs (Decidable (p.Nodup ∧ ∀ v : V, v ∈ p))

/-- A word over $V$ is a permutation word if and only if it is $1$-uniform. -/
theorem isPermWord_iff_isUniformWord_one {p : List V} : IsPermWord p ↔ IsUniformWord p 1 := by
  classical
  simp only [isPermWord_iff, isUniformWord_iff, letterCount_eq_count, List.nodup_iff_count_le_one,
    ← List.count_pos_iff]
  refine ⟨fun ⟨hle, hpos⟩ v ↦ ?_, fun h ↦ ⟨fun v ↦ by simp [h v], fun v ↦ by simp [h v]⟩⟩
  have := hle v; have := hpos v; omega

/-- Restricting a permutation word to two distinct vertices $a \neq b$ yields $[a, b]$ or
$[b, a]$. -/
theorem wordRestrict_pair_of_isPermWord {p : List V} (hp : IsPermWord p) {a b : V} (hab : a ≠ b) :
    wordRestrict p {a, b} = [a, b] ∨ wordRestrict p {a, b} = [b, a] := by
  have hunif : IsUniformWord p 1 := isPermWord_iff_isUniformWord_one.mp hp
  have hlen : (wordRestrict p {a, b}).length = 2 := by
    rw [length_wordRestrict_pair p hab, hunif a, hunif b]
  have ha : a ∈ wordRestrict p {a, b} := mem_wordRestrict_iff.mpr ⟨hp.2 a, by simp⟩
  have hb : b ∈ wordRestrict p {a, b} := mem_wordRestrict_iff.mpr ⟨hp.2 b, by simp⟩
  rcases List.length_eq_two.mp hlen with ⟨x, y, hxy⟩
  rw [hxy] at ha hb ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (hab rfl).elim

private lemma flatten_eq_flatten_of_length_two {us vs : List (List V)}
    (hu : ∀ u ∈ us, u.length = 2) (hv : ∀ v ∈ vs, v.length = 2)
    (h : us.flatten = vs.flatten) : us = vs := by
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      have hvlen := hv v List.mem_cons_self
      have h0 := congr_arg List.length h
      simp [hvlen] at h0; omega
  | cons u us' ih =>
    cases vs with
    | nil =>
      have hulen := hu u List.mem_cons_self
      have h0 := congr_arg List.length h
      simp [hulen] at h0
    | cons v vs' =>
      obtain ⟨u₁, u₂, rfl⟩ := List.length_eq_two.mp (hu u List.mem_cons_self)
      obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.mp (hv v List.mem_cons_self)
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, hrest⟩ := h
      rw [ih (fun x hx ↦ hu x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hv x (List.mem_cons_of_mem _ hx)) hrest]

private lemma flatten_eq_alternatingWord_imp {ps : List (List V)} {a b c d : V} {m : ℕ}
    (hlen2 : ∀ p ∈ ps, (wordRestrict p {a, b}).length = 2)
    (h : wordRestrict ps.flatten {a, b} = alternatingWord c d m) :
    ∀ p ∈ ps, wordRestrict p {a, b} = [c, d] := by
  have hm : m = 2 * ps.length := by
    have hlen := congr_arg List.length h
    rw [length_alternatingWord, wordRestrict_flatten, List.length_flatten, List.map_map] at hlen
    have hconst : List.map (List.length ∘ fun x ↦ wordRestrict x {a, b}) ps =
        List.replicate ps.length 2 :=
      List.eq_replicate_iff.mpr ⟨by simp, fun _ hn ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn; exact hlen2 p hp⟩
    rw [hconst, List.sum_replicate, smul_eq_mul, mul_comm] at hlen
    exact hlen.symm
  subst hm
  rw [wordRestrict_flatten, alternatingWord_two_mul_eq_flatten] at h
  have heq := flatten_eq_flatten_of_length_two
    (fun u hu ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; exact hlen2 p hp)
    (fun v hv ↦ by simp [List.eq_of_mem_replicate hv]) h
  exact fun p hp ↦ List.eq_of_mem_replicate (heq ▸ List.mem_map_of_mem hp)

/-- In a nonempty list of permutation words, two vertices $a$ and $b$ alternate in `ps.flatten` if
and only if they appear in the same relative order across all $p \in \mathrm{ps}$. -/
theorem wordAlternates_flatten_of_isPermWord {ps : List (List V)}
    (hps : ∀ p ∈ ps, IsPermWord p) (hne : ps ≠ []) {a b : V} :
    WordAlternates ps.flatten a b ↔
      (∀ p ∈ ps, wordRestrict p {a, b} = [a, b]) ∨
        (∀ p ∈ ps, wordRestrict p {a, b} = [b, a]) := by
  by_cases hab : a = b
  · subst hab
    simp only [not_wordAlternates_self, false_iff, not_or]
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps hne
    have hneq : wordRestrict p₀ {a, a} ≠ [a, a] := fun heq ↦ by
      have hnd := heq ▸ (wordRestrict_sublist p₀ {a, a}).nodup (hps p₀ hp₀).1
      simp at hnd
    exact ⟨fun h ↦ hneq (h p₀ hp₀), fun h ↦ hneq (h p₀ hp₀)⟩
  · have hlen2 : ∀ p ∈ ps, (wordRestrict p {a, b}).length = 2 := fun p hp ↦ by
      rcases wordRestrict_pair_of_isPermWord (hps p hp) hab with h | h <;> simp [h]
    have hpos : 1 ≤ ps.length := List.length_pos_iff_ne_nil.mpr hne
    refine ⟨fun ⟨_, _, _, h⟩ ↦ ?_, fun hord ↦ ⟨hab, 2 * ps.length, by omega, ?_⟩⟩
    · exact h.imp (flatten_eq_alternatingWord_imp hlen2) (flatten_eq_alternatingWord_imp hlen2)
    · rw [wordRestrict_flatten, alternatingWord_two_mul_eq_flatten,
        alternatingWord_two_mul_eq_flatten]
      exact hord.imp
        (fun h1 ↦ congr_arg List.flatten <| List.eq_replicate_iff.mpr ⟨by simp, fun _ hu ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; exact h1 p hp⟩)
        (fun h2 ↦ congr_arg List.flatten <| List.eq_replicate_iff.mpr ⟨by simp, fun _ hu ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; exact h2 p hp⟩)

/-- A simple graph $G$ is permutationally $k$-representable if there exist $k$ permutation words
whose concatenation represents $G$. -/
def IsKPermRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ ps : List (List V), ps.length = k ∧ (∀ p ∈ ps, IsPermWord p) ∧ RepresentsWord G ps.flatten

theorem isKPermRepresentable_def (G : SimpleGraph V) (k : ℕ) :
    IsKPermRepresentable G k =
      ∃ ps : List (List V),
        ps.length = k ∧ (∀ p ∈ ps, IsPermWord p) ∧ RepresentsWord G ps.flatten := rfl

@[grind =]
theorem isKPermRepresentable_iff {G : SimpleGraph V} {k : ℕ} :
    IsKPermRepresentable G k ↔
      ∃ ps : List (List V),
        ps.length = k ∧ (∀ p ∈ ps, IsPermWord p) ∧ RepresentsWord G ps.flatten := Iff.rfl

/-- Every permutationally $k$-representable graph is $k$-word-representable. -/
theorem IsKPermRepresentable.isKWordRepresentable {G : SimpleGraph V} {k : ℕ}
    (h : IsKPermRepresentable G k) : IsKWordRepresentable G k := by
  obtain ⟨ps, rfl, hps, hrep⟩ := h
  have hunif : IsUniformWord ps.flatten ps.length := by
    clear hrep
    induction ps with
    | nil => intro v; simp
    | cons p ps' ih =>
      have hp := isPermWord_iff_isUniformWord_one.mp (hps p List.mem_cons_self)
      have hps' := ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
      exact fun v ↦ by simpa [Nat.add_comm] using (hp.append hps') v
  exact ⟨ps.flatten, hunif, hrep⟩

/-- On a nonempty vertex type, any permutationally $k$-representable graph satisfies $1 \le k$. -/
theorem IsKPermRepresentable.one_le [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKPermRepresentable G k) : 1 ≤ k := h.isKWordRepresentable.one_le

/-- A simple graph $G$ is permutationally representable if it is permutationally $k$-representable
for some $k$. -/
def IsPermRepresentable (G : SimpleGraph V) : Prop := ∃ k : ℕ, IsKPermRepresentable G k

theorem isPermRepresentable_def (G : SimpleGraph V) :
    IsPermRepresentable G = ∃ k : ℕ, IsKPermRepresentable G k := rfl

@[grind =]
theorem isPermRepresentable_iff {G : SimpleGraph V} :
    IsPermRepresentable G ↔ ∃ k : ℕ, IsKPermRepresentable G k := Iff.rfl

/-- Every permutationally representable graph is word-representable. -/
theorem IsPermRepresentable.isWordRepresentable {G : SimpleGraph V}
    (h : IsPermRepresentable G) : IsWordRepresentable G :=
  let ⟨_, hk⟩ := h; hk.isKWordRepresentable.isWordRepresentable

/-- The permutation-representation number $\mathcal{R}^p(G)$, defined as the smallest $k$ such
that $G$ is permutationally $k$-representable. -/
noncomputable def permRepresentationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKPermRepresentable G k}

theorem permRepresentationNumber_def (G : SimpleGraph V) :
    permRepresentationNumber G = sInf {k : ℕ | IsKPermRepresentable G k} := rfl

end Words

/-! ### Induced subgraph and isomorphism invariance -/

section Embeddings

variable {W V : Type*}

private noncomputable def comapWord (f : W → V) (w : List V) : List W := by
  classical exact w.filterMap (fun v ↦ if h : ∃ x : W, f x = v then some h.choose else none)

private lemma map_comapWord (f : W → V) (w : List V) :
    (comapWord f w).map f = wordRestrict w (Set.range f) := by
  induction w with
  | nil => simp [comapWord]
  | cons v l ih =>
    by_cases hv : ∃ x : W, f x = v
    · have hhead : comapWord f (v :: l) = hv.choose :: comapWord f l := by simp [comapWord, hv]
      rw [hhead, List.map_cons, hv.choose_spec, ih, wordRestrict_cons_of_mem hv]
    · have hhead : comapWord f (v :: l) = comapWord f l := by simp [comapWord, hv]
      rw [hhead, ih, wordRestrict_cons_of_notMem hv]

private lemma comapWord_flatten (f : W → V) (ws : List (List V)) :
    comapWord f ws.flatten = (ws.map (comapWord f)).flatten := by
  induction ws with
  | nil => simp [comapWord]
  | cons _ _ ih => simp [comapWord, ← ih]

private lemma comapWord_cons_of_notMem_range {f : W → V} {v : V}
    (hv : v ∉ Set.range f) (w : List V) :
    comapWord f (v :: w) = comapWord f w := by
  have hv' : ¬ ∃ x : W, f x = v := hv
  simp [comapWord, hv']

private lemma letterCount_comapWord {f : W → V} (hf : Function.Injective f)
    (w : List V) (x : W) : letterCount (comapWord f w) x = letterCount w (f x) := by
  rw [← letterCount_map_of_injective hf, map_comapWord,
    letterCount_wordRestrict_of_mem w (Set.mem_range_self x)]

private lemma representsWord_comapWord {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {w : List V} (h : RepresentsWord G w) :
    RepresentsWord H (comapWord f w) := by
  refine ⟨fun x ↦ ?_, fun a b ↦ ?_⟩
  · rw [← letterCount_pos_iff_mem, letterCount_comapWord f.injective, letterCount_pos_iff_mem]
    exact h.mem (f x)
  · rw [← f.map_adj_iff, h.adj_iff, ← wordAlternates_map_iff f.injective, map_comapWord,
      wordAlternates_wordRestrict_iff (Set.mem_range_self a) (Set.mem_range_self b)]

/-- Word-representability is inherited along induced subgraph embeddings. -/
theorem Embedding.isWordRepresentable {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : IsWordRepresentable G) : IsWordRepresentable H :=
  let ⟨w, hw⟩ := hG; ⟨comapWord f w, representsWord_comapWord f hw⟩

/-- $k$-word-representability is inherited along induced subgraph embeddings. -/
theorem Embedding.isKWordRepresentable {H : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (f : H ↪g G) (hG : IsKWordRepresentable G k) : IsKWordRepresentable H k := by
  obtain ⟨w, hunif, hw⟩ := hG
  exact ⟨comapWord f w, fun x ↦ by rw [letterCount_comapWord f.injective, hunif (f x)],
    representsWord_comapWord f hw⟩

/-- Permutational $k$-representability is inherited along induced subgraph embeddings. -/
theorem Embedding.isKPermRepresentable {H : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (f : H ↪g G) (hG : IsKPermRepresentable G k) : IsKPermRepresentable H k := by
  obtain ⟨ps, rfl, hps, hw⟩ := hG
  refine ⟨ps.map (comapWord f), by simp, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact isPermWord_iff_isUniformWord_one.mpr fun x ↦ by
      rw [letterCount_comapWord f.injective]
      exact isPermWord_iff_isUniformWord_one.mp (hps p hp) (f x)
  · rw [← comapWord_flatten]; exact representsWord_comapWord f hw

/-- Permutational representability is inherited along induced subgraph embeddings. -/
theorem Embedding.isPermRepresentable {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : IsPermRepresentable G) : IsPermRepresentable H :=
  let ⟨k, hk⟩ := hG; ⟨k, Embedding.isKPermRepresentable f hk⟩

/-- Graph isomorphisms preserve word-representability. -/
theorem Iso.isWordRepresentable_iff {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : IsWordRepresentable H ↔ IsWordRepresentable G :=
  ⟨Embedding.isWordRepresentable e.symm.toEmbedding, Embedding.isWordRepresentable e.toEmbedding⟩

/-- Graph isomorphisms preserve $k$-word-representability. -/
theorem Iso.isKWordRepresentable_iff {H : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (e : H ≃g G) : IsKWordRepresentable H k ↔ IsKWordRepresentable G k :=
  ⟨Embedding.isKWordRepresentable e.symm.toEmbedding, Embedding.isKWordRepresentable e.toEmbedding⟩

/-- Graph isomorphisms preserve permutational $k$-representability. -/
theorem Iso.isKPermRepresentable_iff {H : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (e : H ≃g G) : IsKPermRepresentable H k ↔ IsKPermRepresentable G k :=
  ⟨Embedding.isKPermRepresentable e.symm.toEmbedding, Embedding.isKPermRepresentable e.toEmbedding⟩

/-- Graph isomorphisms preserve permutational representability. -/
theorem Iso.isPermRepresentable_iff {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : IsPermRepresentable H ↔ IsPermRepresentable G :=
  ⟨Embedding.isPermRepresentable e.symm.toEmbedding, Embedding.isPermRepresentable e.toEmbedding⟩

end Embeddings

/-! ### Cyclic shift invariance of uniform words -/

section CyclicShift

variable {V : Type*}

/-- Rotating the head letter of a $k$-uniform word to the end preserves $k$-uniformity. -/
theorem IsUniformWord.append_singleton_of_cons {c : V} {u : List V} {k : ℕ}
    (h : IsUniformWord (c :: u) k) : IsUniformWord (u ++ [c]) k := by
  intro v
  have hv := h v
  rw [← List.singleton_append] at hv
  rw [letterCount_append] at hv ⊢
  omega

/-- Rotating a $k$-uniform word by any offset preserves $k$-uniformity. -/
theorem IsUniformWord.rotate {w : List V} {k : ℕ}
    (h : IsUniformWord w k) (r : ℕ) : IsUniformWord (w.rotate r) k := by
  classical
  intro v
  rw [letterCount_eq_count, (List.rotate_perm w r).count_eq, ← letterCount_eq_count, h v]

private lemma wordAlternates_append_singleton_head {c b : V} {u : List V} {k : ℕ}
    (hu : IsUniformWord (c :: u) k) (h : WordAlternates (c :: u) c b) :
    WordAlternates (u ++ [c]) c b := by
  have hcb : c ≠ b := h.ne
  have hk : 1 ≤ k := by
    have hpos : 0 < letterCount (c :: u) c := letterCount_pos_iff_mem.mpr List.mem_cons_self
    rw [hu c] at hpos; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨_, m, _, h1 | h2⟩ := h
  · have hm : m = 2 * (n + 1) := by
      have hlen := congr_arg List.length h1
      rw [length_alternatingWord, length_wordRestrict_pair _ hcb, hu c, hu b] at hlen; omega
    subst hm
    rw [wordRestrict_cons_of_mem (by simp)] at h1
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, alternatingWord_succ] at h1
    refine ⟨hcb, 2 * (n + 1), by omega, .inr ?_⟩
    rw [wordRestrict_append, (List.cons.inj h1).2, wordRestrict_cons_of_mem (by simp),
      wordRestrict_nil, alternatingWord_odd_append]
  · rw [wordRestrict_cons_of_mem (by simp)] at h2
    cases m with
    | zero => simp at h2
    | succ _ => exact (hcb (List.cons.inj h2).1).elim

private lemma wordAlternates_append_singleton_of_cons {c : V} {u : List V} {k : ℕ}
    (hu : IsUniformWord (c :: u) k) {a b : V} (h : WordAlternates (c :: u) a b) :
    WordAlternates (u ++ [c]) a b := by
  by_cases hca : c = a
  · subst hca; exact wordAlternates_append_singleton_head hu h
  · by_cases hcb : c = b
    · subst hcb; exact (wordAlternates_append_singleton_head hu h.symm).symm
    · have hc : c ∉ ({a, b} : Set V) := by simp [hca, hcb]
      obtain ⟨hab, m, hm, h1⟩ := h
      refine ⟨hab, m, hm, ?_⟩
      rwa [wordRestrict_append, wordRestrict_cons_of_notMem hc, wordRestrict_nil,
        List.append_nil, ← wordRestrict_cons_of_notMem hc]

private lemma wordAlternates_rotate_of_isUniformWord {w : List V} {k : ℕ}
    (hu : IsUniformWord w k) {a b : V} (h : WordAlternates w a b) (r : ℕ) :
    WordAlternates (w.rotate r) a b := by
  induction r generalizing w with
  | zero => simpa using h
  | succ _ ih =>
    cases w with
    | nil => simpa using h
    | cons c u =>
      rw [List.rotate_cons_succ]
      exact ih hu.append_singleton_of_cons (wordAlternates_append_singleton_of_cons hu h)

/-- Rotating a $k$-uniform representing word by any offset preserves `RepresentsWord`. -/
theorem RepresentsWord.rotate {G : SimpleGraph V} {w : List V} {k : ℕ}
    (hu : IsUniformWord w k) (h : RepresentsWord G w) (r : ℕ) :
    RepresentsWord G (w.rotate r) := by
  refine ⟨fun v ↦ List.mem_rotate.mpr (h.mem v), fun a b ↦ ?_⟩
  rw [h.adj_iff]
  refine ⟨fun halt ↦ wordAlternates_rotate_of_isUniformWord hu halt r, fun halt ↦ ?_⟩
  cases w with
  | nil => simpa using halt
  | cons c u =>
    have hback := wordAlternates_rotate_of_isUniformWord (hu.rotate r) halt
      ((c :: u).length * r - r)
    have hadd : r + ((c :: u).length * r - r) = (c :: u).length * r := by
      have : r ≤ (c :: u).length * r := Nat.le_mul_of_pos_left r (by simp)
      omega
    rwa [List.rotate_rotate, hadd, List.rotate_length_mul] at hback

/-- Moving the first letter of a $k$-uniform representing word to the end preserves
`RepresentsWord`. -/
theorem RepresentsWord.append_singleton_of_cons {G : SimpleGraph V} {c : V}
    {u : List V} {k : ℕ} (hu : IsUniformWord (c :: u) k) (h : RepresentsWord G (c :: u)) :
    RepresentsWord G (u ++ [c]) := by simpa using h.rotate hu 1

end CyclicShift

/-! ### Kitaev--Pyatkin uniformization and monotonicity -/

section Uniformization

variable {V : Type*}

private def firstOccs [DecidableEq V] : List V → List V
  | [] => []
  | a :: l => a :: (firstOccs l).filter (· ≠ a)

private lemma mem_firstOccs [DecidableEq V] {w : List V} {x : V} : x ∈ firstOccs w ↔ x ∈ w := by
  induction w with
  | nil => simp [firstOccs]
  | cons a _ ih =>
    simp only [firstOccs, List.mem_cons, List.mem_filter, decide_eq_true_eq, ih]
    by_cases hxa : x = a <;> simp [hxa]

private lemma nodup_firstOccs [DecidableEq V] (w : List V) : (firstOccs w).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons _ _ ih => simp [firstOccs, ih.filter]

private lemma filter_firstOccs [DecidableEq V] (w : List V) (P : V → Bool) :
    (firstOccs w).filter P = firstOccs (w.filter P) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases hpa : P a
    · simp only [firstOccs, List.filter_cons, hpa, Bool.false_eq_true, ite_false,
        List.filter_filter, ← ih]
      refine List.filter_congr fun x _ ↦ ?_
      cases hpx : P x
      · simp
      · have hne : x ≠ a := fun h ↦ by subst h; simp [hpa] at hpx
        simp [hne]
    · simp only [firstOccs, List.filter_cons, hpa, ite_true, List.filter_filter]
      rw [← ih, List.filter_filter]
      congr 1
      exact List.filter_congr fun _ _ ↦ Bool.and_comm _ _

private lemma firstOccs_alternatingWord [DecidableEq V] {a b : V} (hab : a ≠ b)
    {m : ℕ} (hm : 2 ≤ m) : firstOccs (alternatingWord a b m) = [a, b] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [alternatingWord_succ, firstOccs, List.filter_cons, decide_eq_true hab.symm, ite_true,
    List.cons.injEq, true_and]
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp only [List.mem_filter, mem_firstOccs, decide_eq_true_eq] at hx
  rcases mem_alternatingWord_subset hx.1 with rfl | rfl
  · simp
  · exact absurd rfl hx.2

private lemma wordAlternates_append_minFilter_aux [DecidableEq V] {w : List V}
    {m : ℕ} (hm_le : ∀ v : V, m ≤ w.count v) {a b : V} (hab : a ≠ b) {n : ℕ} (hn : 2 ≤ n)
    (hw : wordRestrict w {a, b} = alternatingWord a b n) :
    WordAlternates (w ++ (firstOccs w).filter (fun v ↦ decide (w.count v = m))) a b := by
  let L : V → Bool := fun v ↦ decide (w.count v = m)
  let P : V → Bool := fun v ↦ decide (v = a ∨ v = b)
  have hwP : w.filter P = alternatingWord a b n := by
    rw [← hw, wordRestrict_eq_filter]; exact List.filter_congr fun _ _ ↦ by simp [P]
  have hp_restrict : wordRestrict ((firstOccs w).filter L) {a, b} = [a, b].filter L := by
    rw [wordRestrict_eq_filter]
    have hcomm : (((firstOccs w).filter L).filter (· ∈ ({a, b} : Set V))) =
        (((firstOccs w).filter P).filter L) := by
      simp only [List.filter_filter]
      exact List.filter_congr fun _ _ ↦ by simp [P, Bool.and_comm]
    rw [hcomm, filter_firstOccs, hwP, firstOccs_alternatingWord hab hn]
  have hca : w.count a = letterCount (alternatingWord a b n) a := by
    rw [← hw, letterCount_wordRestrict_of_mem w (by simp), letterCount_eq_count]
  have hcb : w.count b = letterCount (alternatingWord a b n) b := by
    rw [← hw, letterCount_wordRestrict_of_mem w (by simp), letterCount_eq_count]
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hpar with h_even | h_odd
  · obtain ⟨ha_cnt, hb_cnt⟩ := letterCount_alternatingWord_even hab (n / 2)
    rw [h_even] at hw hca hcb; rw [ha_cnt] at hca; rw [hb_cnt] at hcb
    by_cases hkm : n / 2 = m
    · have hLP : [a, b].filter L = [a, b] := by simp [L, hca, hcb, hkm]
      refine ⟨hab, 2 * (n / 2 + 1), by omega, .inl ?_⟩
      rw [wordRestrict_append, hw, hp_restrict, hLP, alternatingWord_even_append_pair]
    · have hLP : [a, b].filter L = [] := by simp [L, hca, hcb, hkm]
      refine ⟨hab, 2 * (n / 2), h_even ▸ hn, .inl ?_⟩
      rw [wordRestrict_append, hw, hp_restrict, hLP, List.append_nil]
  · obtain ⟨ha_cnt, hb_cnt⟩ := letterCount_alternatingWord_odd hab (n / 2)
    rw [h_odd] at hw hca hcb; rw [ha_cnt] at hca; rw [hb_cnt] at hcb
    have hmb : m ≤ n / 2 := hcb ▸ hm_le b
    have hLa : L a = false := by simp only [L, decide_eq_false_iff_not, hca]; omega
    by_cases hkm : n / 2 = m
    · have hLP : [a, b].filter L = [b] := by simp [L, hLa, hcb, hkm]
      refine ⟨hab, 2 * (n / 2 + 1), by omega, .inl ?_⟩
      rw [wordRestrict_append, hw, hp_restrict, hLP, alternatingWord_odd_append]
    · have hLP : [a, b].filter L = [] := by simp [L, hLa, hcb, hkm]
      refine ⟨hab, 2 * (n / 2) + 1, h_odd ▸ hn, .inl ?_⟩
      rw [wordRestrict_append, hw, hp_restrict, hLP, List.append_nil]

private lemma representsWord_append_minFilter [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hrep : RepresentsWord G w) {m : ℕ} (hm_le : ∀ v : V, m ≤ w.count v) :
    RepresentsWord G (w ++ (firstOccs w).filter (fun v ↦ decide (w.count v = m))) := by
  refine ⟨fun v ↦ List.mem_append_left _ (hrep.mem v), fun a b ↦ ?_⟩
  rw [hrep.adj_iff]
  refine ⟨fun halt ↦ ?_, fun halt ↦ ?_⟩
  · obtain ⟨hab, n, hn, h1 | h2⟩ := halt
    · exact wordAlternates_append_minFilter_aux hm_le hab hn h1
    · rw [Set.pair_comm] at h2
      exact (wordAlternates_append_minFilter_aux hm_le hab.symm hn h2).symm
  · rw [wordAlternates_iff_isChain] at halt ⊢
    obtain ⟨hab, _, _, hc⟩ := halt
    rw [wordRestrict_append] at hc
    exact ⟨hab, hrep.mem a, hrep.mem b, List.IsChain.left_of_append hc⟩

private lemma count_append_minFilter_eq [DecidableEq V] {w : List V}
    (hmem : ∀ v : V, v ∈ w) (m : ℕ) (v : V) :
    (w ++ (firstOccs w).filter (fun x ↦ decide (w.count x = m))).count v =
      if w.count v = m then m + 1 else w.count v := by
  let p := (firstOccs w).filter (fun x ↦ decide (w.count x = m))
  have hp_nodup : p.Nodup := (nodup_firstOccs w).filter _
  rw [List.count_append]
  split_ifs with hv
  · have hvp : v ∈ p := by simp [p, mem_firstOccs, hmem v, hv]
    rw [hv, List.count_eq_one_of_mem hp_nodup hvp]
  · have hvp : v ∉ p := by simp [p, hv]
    rw [List.count_eq_zero.mpr hvp, add_zero]

private lemma uniformize_aux [DecidableEq V] {G : SimpleGraph V} (k m : ℕ) {u : List V}
    (hu : RepresentsWord G u) (hm : ∀ v : V, m ≤ u.count v)
    (hM : ∀ v : V, u.count v ≤ m + k) : IsKWordRepresentable G (m + k) := by
  induction k generalizing m u with
  | zero =>
    refine ⟨u, fun v ↦ ?_, hu⟩
    rw [letterCount_eq_count]; have := hm v; have := hM v; omega
  | succ k ih =>
    let u' := u ++ (firstOccs u).filter (fun v ↦ decide (u.count v = m))
    have hu' : RepresentsWord G u' := representsWord_append_minFilter hu hm
    have hcnt := count_append_minFilter_eq hu.mem m
    have hm' : ∀ v : V, m + 1 ≤ u'.count v := fun v ↦ by
      rw [hcnt v]; have := hm v; split_ifs <;> omega
    have hM' : ∀ v : V, u'.count v ≤ (m + 1) + k := fun v ↦ by
      rw [hcnt v]; have := hM v; split_ifs <;> omega
    have heq : (m + 1) + k = m + (k + 1) := by omega
    exact heq ▸ ih (m + 1) hu' hm' hM'

/-- **Kitaev--Pyatkin Uniformization**: a simple graph is word-representable if and only if it is
$k$-word-representable for some $k$. -/
theorem isWordRepresentable_iff_exists_isKWordRepresentable {G : SimpleGraph V} :
    IsWordRepresentable G ↔ ∃ k : ℕ, IsKWordRepresentable G k := by
  classical
  refine ⟨fun ⟨w, hrep⟩ ↦ ⟨w.length, ?_⟩, fun ⟨_, hk⟩ ↦ hk.isWordRepresentable⟩
  simpa using uniformize_aux w.length 0 hrep (fun _ ↦ Nat.zero_le _)
    (fun v ↦ by simpa using List.count_le_length)

/-- Every $k$-word-representable graph is $(k + 1)$-word-representable. -/
theorem IsKWordRepresentable.succ {G : SimpleGraph V} {k : ℕ}
    (h : IsKWordRepresentable G k) : IsKWordRepresentable G (k + 1) := by
  classical
  obtain ⟨w, hunif, hrep⟩ := h
  have hw_cnt : ∀ v : V, w.count v = k := fun v ↦ by rw [← letterCount_eq_count, hunif v]
  refine ⟨w ++ (firstOccs w).filter (fun v ↦ decide (w.count v = k)), fun v ↦ ?_,
    representsWord_append_minFilter hrep fun v ↦ (hw_cnt v).ge⟩
  rw [letterCount_eq_count, count_append_minFilter_eq hrep.mem k v]; simp [hw_cnt v]

/-- Monotonicity of $k$-word-representability in $k$. -/
theorem IsKWordRepresentable.mono {G : SimpleGraph V} {k l : ℕ}
    (h : IsKWordRepresentable G k) (hkl : k ≤ l) : IsKWordRepresentable G l := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Monotonicity of permutational $k$-representability in $k$ for $1 \le k$. -/
theorem IsKPermRepresentable.mono {G : SimpleGraph V} {k l : ℕ}
    (h : IsKPermRepresentable G k) (hkl : k ≤ l) (hk : 1 ≤ k) : IsKPermRepresentable G l := by
  induction hkl with
  | refl => exact h
  | @step m hkm ih =>
    obtain ⟨ps, hlen, hps, hrep⟩ := ih
    have hne : ps ≠ [] := by
      rintro rfl; simp at hlen; have : k ≤ m := hkm; omega
    let p₀ := ps.head hne
    have hp₀_mem : p₀ ∈ ps := List.head_mem hne
    have hps' : ∀ p ∈ p₀ :: ps, IsPermWord p := fun p hp ↦
      (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hps p₀ hp₀_mem) (hps p)
    refine ⟨p₀ :: ps, by simp [hlen], hps',
      fun v ↦ List.mem_append_left _ ((hps p₀ hp₀_mem).2 v), fun a b ↦ ?_⟩
    rw [hrep.adj_iff, wordAlternates_flatten_of_isPermWord hps hne,
      wordAlternates_flatten_of_isPermWord hps' (List.cons_ne_nil _ _)]
    have hmem : ∀ P : List V → Prop, (∀ p ∈ p₀ :: ps, P p) ↔ ∀ p ∈ ps, P p := fun P ↦
      ⟨fun h p hp ↦ h p (List.mem_cons_of_mem _ hp), fun h p hp ↦
        (List.mem_cons.mp hp).elim (fun hp' ↦ hp' ▸ h p₀ hp₀_mem) (h p)⟩
    rw [hmem, hmem]

end Uniformization

/-! ### Representation number, permutation-representation number, and complete graphs -/

section Numbers

variable {W V : Type*}

/-- Every word-representable graph attains its representation number. -/
theorem IsWordRepresentable.isKWordRepresentable_representationNumber
    {G : SimpleGraph V} (hG : IsWordRepresentable G) :
    IsKWordRepresentable G (representationNumber G) :=
  let ⟨k, hk⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hG
  Nat.sInf_mem (s := {n : ℕ | IsKWordRepresentable G n}) ⟨k, hk⟩

/-- Any $k$ for which $G$ is $k$-word-representable bounds $\mathcal{R}(G)$ from above. -/
theorem IsKWordRepresentable.representationNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : IsKWordRepresentable G k) : representationNumber G ≤ k :=
  Nat.sInf_le h

/-- On a nonempty vertex type, any word-representable graph satisfies $1 \le \mathcal{R}(G)$. -/
theorem IsWordRepresentable.one_le_representationNumber [Nonempty V]
    {G : SimpleGraph V} (hG : IsWordRepresentable G) : 1 ≤ representationNumber G :=
  hG.isKWordRepresentable_representationNumber.one_le

/-- Every permutationally representable graph attains its permutation-representation number. -/
theorem IsPermRepresentable.isKPermRepresentable_permRepresentationNumber
    {G : SimpleGraph V} (hG : IsPermRepresentable G) :
    IsKPermRepresentable G (permRepresentationNumber G) :=
  let ⟨k, hk⟩ := hG
  Nat.sInf_mem (s := {n : ℕ | IsKPermRepresentable G n}) ⟨k, hk⟩

/-- Any $k$ for which $G$ is permutationally $k$-representable bounds $\mathcal{R}^p(G)$ from
above. -/
theorem IsKPermRepresentable.permRepresentationNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : IsKPermRepresentable G k) : permRepresentationNumber G ≤ k :=
  Nat.sInf_le h

/-- On a nonempty vertex type, any permutationally representable graph satisfies
$1 \le \mathcal{R}^p(G)$. -/
theorem IsPermRepresentable.one_le_permRepresentationNumber [Nonempty V]
    {G : SimpleGraph V} (hG : IsPermRepresentable G) : 1 ≤ permRepresentationNumber G :=
  hG.isKPermRepresentable_permRepresentationNumber.one_le

/-- For any permutationally representable graph $G$, $\mathcal{R}(G) \le \mathcal{R}^p(G)$. -/
theorem IsPermRepresentable.representationNumber_le_permRepresentationNumber
    {G : SimpleGraph V} (hG : IsPermRepresentable G) :
    representationNumber G ≤ permRepresentationNumber G :=
  hG.isKPermRepresentable_permRepresentationNumber.isKWordRepresentable.representationNumber_le

/-- Induced subgraph embeddings are monotone for the representation number. -/
theorem Embedding.representationNumber_le {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : IsWordRepresentable G) :
    representationNumber H ≤ representationNumber G :=
  (Embedding.isKWordRepresentable f
    hG.isKWordRepresentable_representationNumber).representationNumber_le

/-- Induced subgraph embeddings are monotone for the permutation-representation number. -/
theorem Embedding.permRepresentationNumber_le {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : IsPermRepresentable G) :
    permRepresentationNumber H ≤ permRepresentationNumber G :=
  (Embedding.isKPermRepresentable f
    hG.isKPermRepresentable_permRepresentationNumber).permRepresentationNumber_le

/-- Graph isomorphisms preserve the representation number. -/
theorem Iso.representationNumber_eq {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : representationNumber H = representationNumber G :=
  congr_arg sInf (Set.ext fun _ ↦ Iso.isKWordRepresentable_iff e)

/-- Graph isomorphisms preserve the permutation-representation number. -/
theorem Iso.permRepresentationNumber_eq {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : permRepresentationNumber H = permRepresentationNumber G :=
  congr_arg sInf (Set.ext fun _ ↦ Iso.isKPermRepresentable_iff e)

/-- On a finite vertex type, a simple graph is permutationally $1$-representable if and only if
it is the complete graph $\top$. -/
theorem isKPermRepresentable_one_iff_eq_top [Finite V] {G : SimpleGraph V} :
    IsKPermRepresentable G 1 ↔ G = ⊤ := by
  cases nonempty_fintype V
  refine ⟨fun h ↦ ?_, fun hG ↦ ?_⟩
  · obtain ⟨ps, hlen, hps, hrep⟩ := h
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hp : IsPermWord p := hps p List.mem_cons_self
    rw [List.flatten_singleton] at hrep
    ext a b
    simp only [top_adj, hrep.adj_iff]
    exact ⟨WordAlternates.ne, fun hab ↦ ⟨hab, 2, le_rfl, wordRestrict_pair_of_isPermWord hp hab⟩⟩
  · subst hG
    let p : List V := (Finset.univ : Finset V).toList
    have hp : IsPermWord p := ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (by simp)⟩
    refine ⟨[p], rfl, by simp [hp], ?_⟩
    rw [List.flatten_singleton]
    exact ⟨hp.2, fun a b ↦ by
      simp only [top_adj]
      exact ⟨fun hab ↦ ⟨hab, 2, le_rfl, wordRestrict_pair_of_isPermWord hp hab⟩, WordAlternates.ne⟩⟩

/-- On a finite vertex type, a simple graph is $1$-word-representable if and only if it is the
complete graph $\top$. -/
theorem isKWordRepresentable_one_iff_eq_top [Finite V] {G : SimpleGraph V} :
    IsKWordRepresentable G 1 ↔ G = ⊤ := by
  rw [← isKPermRepresentable_one_iff_eq_top]
  refine ⟨fun ⟨w, hunif, hrep⟩ ↦ ?_, IsKPermRepresentable.isKWordRepresentable⟩
  exact ⟨[w], rfl, by simp [isPermWord_iff_isUniformWord_one, hunif], by simpa using hrep⟩

/-- The representation number of a nonempty finite complete graph is $1$. -/
theorem representationNumber_top [Finite V] [Nonempty V] :
    representationNumber (⊤ : SimpleGraph V) = 1 := by
  have h1 : IsKWordRepresentable (⊤ : SimpleGraph V) 1 :=
    isKWordRepresentable_one_iff_eq_top.mpr rfl
  exact le_antisymm h1.representationNumber_le h1.isWordRepresentable.one_le_representationNumber

/-- The permutation-representation number of a nonempty finite complete graph is $1$. -/
theorem permRepresentationNumber_top [Finite V] [Nonempty V] :
    permRepresentationNumber (⊤ : SimpleGraph V) = 1 := by
  have h1 : IsKPermRepresentable (⊤ : SimpleGraph V) 1 :=
    isKPermRepresentable_one_iff_eq_top.mpr rfl
  have hp : IsPermRepresentable (⊤ : SimpleGraph V) := ⟨1, h1⟩
  exact le_antisymm h1.permRepresentationNumber_le hp.one_le_permRepresentationNumber

/-- On a nonempty finite vertex type, a word-representable graph has representation number $1$ if
and only if it is the complete graph $\top$. -/
theorem representationNumber_eq_one_iff_eq_top [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsWordRepresentable G) :
    representationNumber G = 1 ↔ G = ⊤ := by
  refine ⟨fun hr ↦ ?_, fun htop ↦ htop ▸ representationNumber_top⟩
  exact isKWordRepresentable_one_iff_eq_top.mp (hr ▸ hG.isKWordRepresentable_representationNumber)

end Numbers

/-! ### Kitaev--Pyatkin neighborhood permutation theorem -/

section Neighborhood

variable {V : Type*}

private def splitAfter [DecidableEq V] (b : V) : List V → List (List V)
  | [] => [[]]
  | x :: l =>
    if x = b then [] :: splitAfter b l
    else match splitAfter b l with
      | [] => [[x]]
      | u :: us => (x :: u) :: us

private lemma splitAfter_ne_nil [DecidableEq V] (b : V) (t : List V) : splitAfter b t ≠ [] := by
  cases t with
  | nil => simp [splitAfter]
  | cons x l =>
    by_cases hxb : x = b
    · simp [splitAfter, hxb]
    · simp only [splitAfter, hxb, ite_false]
      cases splitAfter b l <;> simp

private lemma length_splitAfter [DecidableEq V] (b : V) (t : List V) :
    (splitAfter b t).length = t.count b + 1 := by
  induction t with
  | nil => simp [splitAfter]
  | cons x l ih =>
    simp only [splitAfter]
    split_ifs with hxb
    · subst hxb; simp [ih]
    · rw [List.count_cons_of_ne hxb]
      cases h : splitAfter b l with
      | nil => exact (splitAfter_ne_nil b l h).elim
      | cons _ _ => rw [h] at ih; simpa using ih

private lemma notMem_of_mem_splitAfter [DecidableEq V] {b : V} {t u : List V}
    (hu : u ∈ splitAfter b t) : b ∉ u := by
  induction t generalizing u with
  | nil => simp only [splitAfter, List.mem_singleton] at hu; subst hu; simp
  | cons x l ih =>
    simp only [splitAfter] at hu
    split_ifs at hu with hxb
    · rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact ih hu
    · cases h : splitAfter b l with
      | nil => exact (splitAfter_ne_nil b l h).elim
      | cons v vs =>
        rw [h] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hxb, ih (h ▸ List.mem_cons_self)⟩
        · exact ih (h ▸ List.mem_cons_of_mem v hu)

private lemma flatten_map_cons_splitAfter [DecidableEq V] (b : V) (t : List V) :
    ((splitAfter b t).map (b :: ·)).flatten = b :: t := by
  induction t with
  | nil => rfl
  | cons x l ih =>
    simp only [splitAfter]
    split_ifs with hxb
    · subst hxb; simpa using congr_arg (x :: ·) ih
    · cases h : splitAfter b l with
      | nil => exact (splitAfter_ne_nil b l h).elim
      | cons v vs =>
        rw [h] at ih
        simp only [List.map_cons, List.flatten_cons, List.cons_append] at ih ⊢
        rw [(List.cons.inj ih).2]

private lemma prefix_eq_of_notMem_head {b : V} {l₁ l₂ r₁ r₂ : List V}
    (hl₁ : b ∉ l₁) (hl₂ : b ∉ l₂)
    (hr₁ : r₁ = [] ∨ r₁.head? = some b) (hr₂ : r₂ = [] ∨ r₂.head? = some b)
    (h : l₁ ++ r₁ = l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, h⟩
    | cons d _ =>
      simp only [List.nil_append, List.cons_append] at h
      rcases hr₁ with rfl | hr₁
      · simp at h
      · rw [h, List.head?_cons, Option.some.injEq] at hr₁
        exact absurd (hr₁ ▸ List.mem_cons_self) hl₂
  | cons c l₁' ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h
      rcases hr₂ with rfl | hr₂
      · simp at h
      · rw [← h, List.head?_cons, Option.some.injEq] at hr₂
        exact absurd (hr₂ ▸ List.mem_cons_self) hl₁
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, hr⟩ := ih (fun hb ↦ hl₁ (List.mem_cons_of_mem c hb))
        (fun hb ↦ hl₂ (List.mem_cons_of_mem c hb)) htail
      exact ⟨rfl, hr⟩

private lemma eq_of_flatten_map_cons_eq {b : V} {L₁ L₂ : List (List V)}
    (hL₁ : ∀ l ∈ L₁, b ∉ l) (hL₂ : ∀ l ∈ L₂, b ∉ l)
    (h : (L₁.map (b :: ·)).flatten = (L₂.map (b :: ·)).flatten) : L₁ = L₂ := by
  have hhead : ∀ L : List (List V),
      (L.map (b :: ·)).flatten = [] ∨ ((L.map (b :: ·)).flatten).head? = some b := fun L ↦ by
    cases L <;> simp
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons u₁ rest₁ ih =>
    cases L₂ with
    | nil => simp at h
    | cons u₂ rest₂ =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := prefix_eq_of_notMem_head (hL₁ u₁ List.mem_cons_self)
        (hL₂ u₂ List.mem_cons_self) (hhead rest₁) (hhead rest₂) h
      rw [ih (fun l hl ↦ hL₁ l (List.mem_cons_of_mem _ hl))
        (fun l hl ↦ hL₂ l (List.mem_cons_of_mem _ hl)) hrest]

/-- **Kitaev--Pyatkin Neighborhood Permutation Theorem**: if $G$ is $k$-word-representable, then
for every vertex $b$, the subgraph induced by the open neighborhood $N_G(b)$ is permutationally
$k$-representable. -/
theorem IsKWordRepresentable.isKPermRepresentable_induce_neighborSet
    {G : SimpleGraph V} {k : ℕ} (hG : IsKWordRepresentable G k) (b : V) :
    IsKPermRepresentable (G.induce (G.neighborSet b)) k := by
  classical
  obtain ⟨w₀, hunif₀, hrep₀⟩ := hG
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp (hrep₀.mem b)
  let w := w₀.rotate r
  have hunif : IsUniformWord w k := hunif₀.rotate r
  have hrep : RepresentsWord G w := hrep₀.rotate hunif₀ r
  have hhead : w.head? = some b := by
    rw [List.head?_rotate hr, List.getElem?_eq_getElem hr, hget]
  cases hw : w with
  | nil => simp [hw] at hhead
  | cons c t =>
    rw [hw, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    let bs := splitAfter c t
    have hbs_len : bs.length = k := by
      have hcnt : (c :: t).count c = k := by rw [← letterCount_eq_count, ← hw, hunif c]
      rw [List.count_cons_self] at hcnt
      rw [length_splitAfter, hcnt]
    have hbs_notMem : ∀ u ∈ bs, c ∉ u := fun _ hu ↦ notMem_of_mem_splitAfter hu
    have hbs_flat : (bs.map (c :: ·)).flatten = c :: t := flatten_map_cons_splitAfter c t
    let f : G.induce (G.neighborSet c) ↪g G := Embedding.induce (G.neighborSet c)
    refine ⟨bs.map (comapWord f), by simp [hbs_len], fun p hp ↦ ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      rw [isPermWord_iff_isUniformWord_one]
      intro x
      have hadj : G.Adj c x.1 := x.2
      have hcx : c ≠ x.1 := hadj.ne
      obtain ⟨_, m, _, h1 | h2⟩ := hw ▸ hrep.adj_iff.mp hadj
      · have hm : m = 2 * k := by
          have hlen := congr_arg List.length h1
          rw [length_alternatingWord, length_wordRestrict_pair _ hcx, ← hw, hunif c,
            hunif x.1] at hlen; omega
        subst hm
        rw [← hbs_flat, wordRestrict_flatten, List.map_map,
          alternatingWord_two_mul_eq_flatten] at h1
        have hmap_cons : List.map ((fun u ↦ wordRestrict u {c, x.1}) ∘ fun u ↦ c :: u) bs =
            (bs.map (wordRestrict · {c, x.1})).map (c :: ·) := by
          rw [List.map_map]
          exact List.map_congr_left fun v _ ↦ wordRestrict_cons_of_mem (by simp)
        have hrepl : List.replicate bs.length [c, x.1] =
            (List.replicate bs.length [x.1]).map (c :: ·) := by simp
        rw [hmap_cons, ← hbs_len, hrepl] at h1
        have heq := eq_of_flatten_map_cons_eq
          (fun l hl hc_mem ↦ by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
            exact hbs_notMem v hv (mem_wordRestrict_iff.mp hc_mem).1)
          (fun l hl hc_mem ↦ by
            rw [List.eq_of_mem_replicate hl, List.mem_singleton] at hc_mem
            exact hcx hc_mem) h1
        have hux : wordRestrict u {c, x.1} = [x.1] :=
          List.eq_of_mem_replicate (heq ▸ List.mem_map_of_mem hu)
        rw [letterCount_comapWord f.injective]
        change letterCount u x.1 = 1
        rw [← letterCount_wordRestrict_of_mem u (B := {c, x.1}) (by simp), hux]; simp
      · rw [wordRestrict_cons_of_mem (by simp)] at h2
        cases m with
        | zero => simp at h2
        | succ _ => exact (hcx (List.cons.inj h2).1).elim
    · have hcomap_flat : (bs.map (comapWord f)).flatten = comapWord f (c :: t) := by
        rw [← hbs_flat, comapWord_flatten, List.map_map]
        refine congr_arg List.flatten <| List.map_congr_left fun u _ ↦ ?_
        have hc_not : c ∉ Set.range f := by
          rintro ⟨⟨z, hz⟩, hfz⟩; change z = c at hfz; subst hfz; exact G.loopless.irrefl z hz
        exact (comapWord_cons_of_notMem_range hc_not u).symm
      rw [hcomap_flat, ← hw]
      exact representsWord_comapWord f hrep

/-- Every open neighborhood in a word-representable graph induces a permutationally representable
subgraph. -/
theorem IsWordRepresentable.isPermRepresentable_induce_neighborSet
    {G : SimpleGraph V} (hG : IsWordRepresentable G) (b : V) :
    IsPermRepresentable (G.induce (G.neighborSet b)) :=
  ⟨representationNumber G,
    hG.isKWordRepresentable_representationNumber.isKPermRepresentable_induce_neighborSet b⟩

/-- The permutation-representation number of any open neighborhood in a word-representable graph
$G$ is at most $\mathcal{R}(G)$. -/
theorem IsWordRepresentable.permRepresentationNumber_induce_neighborSet_le
    {G : SimpleGraph V} (hG : IsWordRepresentable G) (b : V) :
    permRepresentationNumber (G.induce (G.neighborSet b)) ≤ representationNumber G :=
  (hG.isKWordRepresentable_representationNumber.isKPermRepresentable_induce_neighborSet
    b).permRepresentationNumber_le

end Neighborhood

/-! ### Concrete cycle benchmarks ($C_5$ and $C_6$) -/

/-- The $5$-cycle $C_5$ is $2$-word-representable via `[0, 4, 1, 0, 2, 1, 3, 2, 4, 3]`. -/
theorem isKWordRepresentable_cycleGraph_five_two :
    IsKWordRepresentable (cycleGraph 5) 2 :=
  ⟨[0, 4, 1, 0, 2, 1, 3, 2, 4, 3], by decide⟩

/-- The $5$-cycle $C_5$ is word-representable. -/
theorem isWordRepresentable_cycleGraph_five :
    IsWordRepresentable (cycleGraph 5) :=
  isKWordRepresentable_cycleGraph_five_two.isWordRepresentable

/-- The representation number of the $5$-cycle $C_5$ equals $2$. -/
theorem representationNumber_cycleGraph_five :
    representationNumber (cycleGraph 5) = 2 := by
  have hle := isKWordRepresentable_cycleGraph_five_two.representationNumber_le
  have hge := isWordRepresentable_cycleGraph_five.one_le_representationNumber
  have hne1 : representationNumber (cycleGraph 5) ≠ 1 := by
    rw [ne_eq, representationNumber_eq_one_iff_eq_top isWordRepresentable_cycleGraph_five,
      cycleGraph_eq_top_iff]; omega
  omega

/-- The $6$-cycle $C_6$ is $2$-word-representable via `[0, 5, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4]`. -/
theorem isKWordRepresentable_cycleGraph_six_two :
    IsKWordRepresentable (cycleGraph 6) 2 :=
  ⟨[0, 5, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4], by decide⟩

/-- The $6$-cycle $C_6$ is word-representable. -/
theorem isWordRepresentable_cycleGraph_six :
    IsWordRepresentable (cycleGraph 6) :=
  isKWordRepresentable_cycleGraph_six_two.isWordRepresentable

/-- The representation number of the $6$-cycle $C_6$ equals $2$. -/
theorem representationNumber_cycleGraph_six :
    representationNumber (cycleGraph 6) = 2 := by
  have hle := isKWordRepresentable_cycleGraph_six_two.representationNumber_le
  have hge := isWordRepresentable_cycleGraph_six.one_le_representationNumber
  have hne1 : representationNumber (cycleGraph 6) ≠ 1 := by
    rw [ne_eq, representationNumber_eq_one_iff_eq_top isWordRepresentable_cycleGraph_six,
      cycleGraph_eq_top_iff]; omega
  omega

/-- The $6$-cycle $C_6$ is permutationally $3$-representable via three explicit permutations of
`Fin 6`. -/
theorem isKPermRepresentable_cycleGraph_six_three :
    IsKPermRepresentable (cycleGraph 6) 3 :=
  ⟨[[2, 4, 3, 0, 1, 5], [4, 0, 5, 2, 3, 1], [0, 2, 1, 4, 5, 3]], by decide⟩

end Papers.arxiv_2412_17648

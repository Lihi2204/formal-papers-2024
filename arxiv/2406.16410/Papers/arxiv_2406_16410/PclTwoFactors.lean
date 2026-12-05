module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Lapointe, Nathan Plourde-Hébert,
   "Perfectly Clustering Words and Iterated Palindromes over a Ternary Alphabet",
   arXiv:2406.16410, https://arxiv.org/abs/2406.16410v1, DOI:
   https://doi.org/10.4204/EPTCS.403.28. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BurrowsWheeler
public import PaperLib.Combinatorics.Words.PalindromicClosure
public import Papers.arxiv_2406_16410.Basic
public import Papers.arxiv_2406_16410.TwoFactors
import PaperLib.Combinatorics.Words.PalindromicBWT
import Mathlib.Tactic.FinCases

/-!
# Length-2 Factor Characterization of `pclSet` and `omegaWord` Symmetry

This module establishes the length-`2` factor restriction for words in `pclSet` and the interaction
of `omegaWord` with perfect clustering and length-`2` factor sets, supporting the proofs in
Lapointe and Plourde-Hébert, *"Perfectly Clustering Words and Iterated Palindromes over a Ternary
Alphabet"* (`arXiv:2406.16410`, EPTCS 403, 2024, pp. 134–138), under standard Lean axioms.

## Main declarations

- `omegaWord_isPerfectlyClustering_iff`: on two-palindromes, `omegaWord` preserves and reflects
  `List.IsPerfectlyClustering`.
- `factK_two_mem_omegaWord_iff`: `[x, y] ∈ factK 2 (omegaWord w)` iff
  `[thetaLetter y, thetaLetter x] ∈ factK 2 w`.
- `inTwoFactorUnion`: predicate asserting `factK 2 w` lies in one of `twoFactorSet1..4`, with
  `omegaWord` swap equivalences (`twoFactorSet1 ↔ twoFactorSet3`,
  `twoFactorSet2 ↔ twoFactorSet4`).
- `factK_two_subset_of_mem_pclSet`, `inTwoFactorUnion_of_mem_pclSet`: every word in `pclSet` has
  `factK 2 w` contained in one of `twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, or
  `twoFactorSet4`.
-/

public section

namespace Papers.arxiv_2406_16410

/-! ### `omegaWord` invariance for perfect clustering and length-2 factor sets -/

section OmegaSymmetry

/-- On products of two palindromes, `omegaWord` preserves and reflects perfect clustering. -/
theorem omegaWord_isPerfectlyClustering_iff {w : List (Fin 3)} (hw : w.IsTwoPalindrome) :
    (omegaWord w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  rw [omegaWord_def]
  have hθ : (thetaWord w).IsTwoPalindrome := isTwoPalindrome_thetaWord_iff.mpr hw
  rw [hθ.isPerfectlyClustering_reverse_iff, thetaWord_def]
  exact List.isPerfectlyClustering_map_iff_of_strictAnti strictAnti_thetaLetter

private lemma infix_pair_reverse_iff {α : Type*} {w : List α} {x y : α} :
    [x, y] <:+: w.reverse ↔ [y, x] <:+: w :=
  ⟨fun ⟨s, t, h⟩ ↦ ⟨t.reverse, s.reverse,
    by simpa [List.append_assoc] using congrArg List.reverse h⟩,
   fun ⟨s, t, h⟩ ↦ ⟨t.reverse, s.reverse, by rw [← h]; simp [List.append_assoc]⟩⟩

private lemma infix_pair_thetaWord_iff {w : List (Fin 3)} {x y : Fin 3} :
    [x, y] <:+: thetaWord w ↔ [thetaLetter x, thetaLetter y] <:+: w :=
  ⟨fun ⟨s, t, h⟩ ↦ ⟨thetaWord s, thetaWord t,
    by simpa [List.append_assoc] using congrArg thetaWord h⟩,
   fun ⟨s, t, h⟩ ↦ ⟨thetaWord s, thetaWord t, by rw [← h]; simp [List.append_assoc]⟩⟩

/-- Length-`2` factors of `omegaWord w` correspond to `thetaLetter`-reversed length-`2` factors
of `w`. -/
theorem factK_two_mem_omegaWord_iff {w : List (Fin 3)} {x y : Fin 3} :
    [x, y] ∈ factK 2 (omegaWord w) ↔ [thetaLetter y, thetaLetter x] ∈ factK 2 w := by
  simp only [mem_factK_iff, List.length_cons, List.length_nil, and_true, omegaWord_def,
    infix_pair_reverse_iff, infix_pair_thetaWord_iff]

/-- Predicate asserting that all length-`2` factors of `w` lie in one of the four sets
`twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, or `twoFactorSet4`. -/
def inTwoFactorUnion (w : List (Fin 3)) : Prop :=
  factK 2 w ⊆ twoFactorSet1 ∨ factK 2 w ⊆ twoFactorSet2 ∨
    factK 2 w ⊆ twoFactorSet3 ∨ factK 2 w ⊆ twoFactorSet4

/-- Definitional expansion of `inTwoFactorUnion`. -/
lemma inTwoFactorUnion_def (w : List (Fin 3)) :
    inTwoFactorUnion w = (factK 2 w ⊆ twoFactorSet1 ∨ factK 2 w ⊆ twoFactorSet2 ∨
      factK 2 w ⊆ twoFactorSet3 ∨ factK 2 w ⊆ twoFactorSet4) := by unfold inTwoFactorUnion; rfl

/-- Equivalence characterization of `inTwoFactorUnion`. -/
lemma inTwoFactorUnion_iff {w : List (Fin 3)} :
    inTwoFactorUnion w ↔
      factK 2 w ⊆ twoFactorSet1 ∨ factK 2 w ⊆ twoFactorSet2 ∨
        factK 2 w ⊆ twoFactorSet3 ∨ factK 2 w ⊆ twoFactorSet4 := by unfold inTwoFactorUnion; rfl

private lemma factK_two_subset_iff {w : List (Fin 3)} {S : Finset (List (Fin 3))} :
    factK 2 w ⊆ S ↔ ∀ x y : Fin 3, [x, y] <:+: w → [x, y] ∈ S := by
  refine ⟨fun h x y hxy ↦ h (mem_factK_iff.mpr ⟨hxy, rfl⟩), fun h u hu ↦ ?_⟩
  rcases mem_factK_iff.mp hu with ⟨hinf, hlen⟩
  rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
  exact h x y hinf

private lemma factK_two_subset_omegaWord_iff {w : List (Fin 3)} {S T : Finset (List (Fin 3))}
    (hST : ∀ x y : Fin 3, [x, y] ∈ S ↔ [thetaLetter y, thetaLetter x] ∈ T) :
    factK 2 (omegaWord w) ⊆ S ↔ factK 2 w ⊆ T := by
  rw [factK_two_subset_iff, factK_two_subset_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦
    (hST x y).mpr (h _ _ (mem_factK_iff.mp (factK_two_mem_omegaWord_iff.mp
      (mem_factK_iff.mpr ⟨hxy, rfl⟩))).1)⟩
  have hmem : [thetaLetter y, thetaLetter x] ∈ factK 2 (omegaWord w) := by
    rw [factK_two_mem_omegaWord_iff, thetaLetter_thetaLetter, thetaLetter_thetaLetter]
    exact mem_factK_iff.mpr ⟨hxy, rfl⟩
  simpa [thetaLetter_thetaLetter] using
    (hST (thetaLetter y) (thetaLetter x)).mp (h _ _ (mem_factK_iff.mp hmem).1)

/-- `omegaWord` maps `twoFactorSet3` membership to `twoFactorSet1` membership. -/
theorem factK_two_subset_twoFactorSet1_omegaWord_iff {w : List (Fin 3)} :
    factK 2 (omegaWord w) ⊆ twoFactorSet1 ↔ factK 2 w ⊆ twoFactorSet3 :=
  factK_two_subset_omegaWord_iff fun x y ↦ by
    rw [twoFactorSet1_def, twoFactorSet3_def, thetaLetter_def, thetaLetter_def]
    fin_cases x <;> fin_cases y <;> decide

/-- `omegaWord` maps `twoFactorSet4` membership to `twoFactorSet2` membership. -/
theorem factK_two_subset_twoFactorSet2_omegaWord_iff {w : List (Fin 3)} :
    factK 2 (omegaWord w) ⊆ twoFactorSet2 ↔ factK 2 w ⊆ twoFactorSet4 :=
  factK_two_subset_omegaWord_iff fun x y ↦ by
    rw [twoFactorSet2_def, twoFactorSet4_def, thetaLetter_def, thetaLetter_def]
    fin_cases x <;> fin_cases y <;> decide

/-- `omegaWord` maps `twoFactorSet1` membership to `twoFactorSet3` membership. -/
theorem factK_two_subset_twoFactorSet3_omegaWord_iff {w : List (Fin 3)} :
    factK 2 (omegaWord w) ⊆ twoFactorSet3 ↔ factK 2 w ⊆ twoFactorSet1 := by
  simpa using (factK_two_subset_twoFactorSet1_omegaWord_iff (w := omegaWord w)).symm

/-- `omegaWord` maps `twoFactorSet2` membership to `twoFactorSet4` membership. -/
theorem factK_two_subset_twoFactorSet4_omegaWord_iff {w : List (Fin 3)} :
    factK 2 (omegaWord w) ⊆ twoFactorSet4 ↔ factK 2 w ⊆ twoFactorSet2 := by
  simpa using (factK_two_subset_twoFactorSet2_omegaWord_iff (w := omegaWord w)).symm

/-- `inTwoFactorUnion` is invariant under `omegaWord`. -/
theorem inTwoFactorUnion_omegaWord_iff {w : List (Fin 3)} :
    inTwoFactorUnion (omegaWord w) ↔ inTwoFactorUnion w := by
  simp only [inTwoFactorUnion_iff, factK_two_subset_twoFactorSet1_omegaWord_iff,
    factK_two_subset_twoFactorSet2_omegaWord_iff, factK_two_subset_twoFactorSet3_omegaWord_iff,
    factK_two_subset_twoFactorSet4_omegaWord_iff]
  tauto

end OmegaSymmetry

/-! ### Private list, palindrome, and two-factor helpers -/

section Helpers

private def isTwoFactorSet (S : Finset (List (Fin 3))) : Prop :=
  S = twoFactorSet1 ∨ S = twoFactorSet2 ∨ S = twoFactorSet3 ∨ S = twoFactorSet4

private lemma inTwoFactorUnion_iff_exists {w : List (Fin 3)} :
    inTwoFactorUnion w ↔ ∃ S, isTwoFactorSet S ∧ factK 2 w ⊆ S := by
  rw [inTwoFactorUnion_iff]
  refine ⟨fun h ↦ ?_, fun ⟨S, hS, h⟩ ↦ ?_⟩
  · rcases h with h | h | h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h⟩
  · rcases hS with rfl | rfl | rfl | rfl <;> simp [h]

private lemma isTwoFactorSet_symm {S : Finset (List (Fin 3))} (hS : isTwoFactorSet S)
    {x y : Fin 3} (hxy : [x, y] ∈ S) : [y, x] ∈ S := by
  rcases hS with rfl | rfl | rfl | rfl
  · rw [twoFactorSet1_def] at hxy ⊢; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  · rw [twoFactorSet2_def] at hxy ⊢; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  · rw [twoFactorSet3_def] at hxy ⊢; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  · rw [twoFactorSet4_def] at hxy ⊢; fin_cases x <;> fin_cases y <;> revert hxy <;> decide

private lemma append_split_le {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) : ∃ r, c = a ++ r ∧ b = r ++ d := by
  rcases List.append_eq_append_iff.mp h with ⟨r, hc, hb⟩ | ⟨r, ha, hd⟩
  · exact ⟨r, hc, hb⟩
  · have hr : r = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ha; simp at this; omega)
    subst hr; exact ⟨[], by simpa using ha.symm, by simpa using hd.symm⟩

private lemma infix_pair_append_cases {α : Type*} {A B : List α} {x y : α}
    (h : [x, y] <:+: A ++ B) :
    [x, y] <:+: A ∨ [x, y] <:+: B ∨
      ∃ (hA : A ≠ []) (hB : B ≠ []), x = A.getLast hA ∧ y = B.head hB := by
  rcases h with ⟨s, t, hst⟩
  by_cases h1 : s.length + 2 ≤ A.length
  · obtain ⟨r, hA, _⟩ := append_split_le (by simpa [List.append_assoc] using hst :
      (s ++ [x, y]) ++ t = A ++ B) (by simp; omega)
    exact Or.inl ⟨s, r, by simpa [List.append_assoc] using hA.symm⟩
  · by_cases h2 : A.length ≤ s.length
    · obtain ⟨r, _, hB⟩ := append_split_le (by simpa [List.append_assoc] using hst.symm :
        A ++ B = s ++ ([x, y] ++ t)) h2
      exact Or.inr (Or.inl ⟨r, t, by simpa [List.append_assoc] using hB.symm⟩)
    · obtain ⟨hA_eq, hB_eq⟩ := List.append_inj (by simpa [List.append_assoc] using hst :
        (s ++ [x]) ++ (y :: t) = A ++ B) (by simp; omega)
      refine Or.inr (Or.inr ⟨by rw [← hA_eq]; simp, by rw [← hB_eq]; simp, ?_, ?_⟩)
      · subst hA_eq; simp
      · subst hB_eq; simp

private lemma infix_pair_append_singleton_append {α : Type*} {A B : List α} {c x y : α}
    (h : [x, y] <:+: A ++ [c] ++ B) :
    [x, y] <:+: A ∨ [x, y] <:+: B ∨
      (∃ hA : A ≠ [], x = A.getLast hA ∧ y = c) ∨
      (∃ hB : B ≠ [], x = c ∧ y = B.head hB) := by
  rcases infix_pair_append_cases (by simpa [List.append_assoc] using h :
      [x, y] <:+: (A ++ [c]) ++ B) with hAc | hB | ⟨_, hB, hx, hy⟩
  · rcases infix_pair_append_cases hAc with hA | hc | ⟨hA, _, hx, hy⟩
    · exact Or.inl hA
    · exfalso; have hl := hc.length_le; simp at hl
    · exact Or.inr (Or.inr (Or.inl ⟨hA, hx, by simpa using hy⟩))
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inr ⟨hB, by simpa using hx, hy⟩))

private lemma infix_pair_getLast_cons {α : Type*} {A B : List α} (hA : A ≠ []) (c : α) :
    [A.getLast hA, c] <:+: A ++ [c] ++ B := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A', a, hAeq⟩
  · exact absurd rfl hA
  · rw [List.concat_eq_append] at hAeq; subst hAeq; exact ⟨A', B, by simp [List.append_assoc]⟩

private lemma infix_pair_cons_head {α : Type*} {A B : List α} (hB : B ≠ []) (c : α) :
    [c, B.head hB] <:+: A ++ [c] ++ B := by
  rcases B with _ | ⟨b, B'⟩
  · exact absurd rfl hB
  · exact ⟨A, B', by simp [List.append_assoc]⟩

private lemma palindrome_of_cons_append_singleton {α : Type*} {a : α} {u : List α}
    (h : (a :: u ++ [a]).Palindrome) : u.Palindrome := by
  have hr := h.reverse_eq
  simp only [List.cons_append, List.reverse_cons, List.reverse_append, List.reverse_nil,
    List.nil_append] at hr
  exact List.Palindrome.of_reverse_eq (List.append_cancel_right (List.cons.inj hr).2)

private lemma palindrome_cons_append_singleton {α : Type*} (a : α) {u : List α}
    (h : u.Palindrome) : ([a] ++ u ++ [a]).Palindrome :=
  List.Palindrome.of_reverse_eq (by simp [h.reverse_eq])

private lemma palindrome_head_eq_getLast {α : Type*} {p : List α} (hp : p.Palindrome)
    (hne : p ≠ []) : p.head hne = p.getLast hne := by
  have h1 : p.reverse.head (by simpa using hne) = p.getLast hne := List.head_reverse _
  rw [← h1]; congr 1; exact hp.reverse_eq.symm

private lemma eq_of_palindrome_ends {α : Type*} {a b : α} {u : List α}
    (h : ([a] ++ u ++ [b]).Palindrome) : a = b := by
  simpa using palindrome_head_eq_getLast h (by simp)

private lemma palindrome_split_eq {α : Type*} {u v : List α} {c : α}
    (h : (u ++ [c] ++ v).Palindrome) (hv : v.Palindrome) (hlen : u.length = v.length) : u = v := by
  have hr : v ++ ([c] ++ u.reverse) = u ++ ([c] ++ v) := by
    simpa [hv.reverse_eq, List.append_assoc] using h.reverse_eq
  exact ((List.append_inj hr hlen.symm).1).symm

private lemma palindrome_split_lt {α : Type*} {u v : List α} {c : α}
    (h : (u ++ [c] ++ v).Palindrome) (hv : v.Palindrome) (hlen : u.length < v.length) :
    ∃ M : List α, M.Palindrome ∧ v = u ++ [c] ++ M ∧ v = M ++ [c] ++ u.reverse := by
  have hr : (u ++ [c]) ++ v = v ++ ([c] ++ u.reverse) := by
    simpa [hv.reverse_eq, List.append_assoc] using h.reverse_eq.symm
  obtain ⟨M, hM, hM2⟩ := append_split_le hr (by simp; omega)
  have hM' : v = u ++ [c] ++ M := by simpa [List.append_assoc] using hM
  have hM2' : v = M ++ [c] ++ u.reverse := by simpa [List.append_assoc] using hM2
  have hMpal : M.Palindrome := by
    have hrev : v.reverse = M.reverse ++ [c] ++ u.reverse := by rw [hM']; simp [List.append_assoc]
    rw [hv.reverse_eq, hM2'] at hrev
    have hrev' : M ++ ([c] ++ u.reverse) = M.reverse ++ ([c] ++ u.reverse) := by
      simpa [List.append_assoc] using hrev
    exact List.Palindrome.of_reverse_eq (List.append_cancel_right hrev').symm
  exact ⟨M, hMpal, hM', hM2'⟩

private lemma palindrome_split_gt {α : Type*} {u v : List α} {c : α}
    (h : (u ++ [c] ++ v).Palindrome) (hv : v.Palindrome) (hlen : v.length < u.length) :
    ∃ N : List α, N.Palindrome ∧ u = v ++ [c] ++ N := by
  have hr : (v ++ [c]) ++ u.reverse = u ++ ([c] ++ v) := by
    simpa [hv.reverse_eq, List.append_assoc] using h.reverse_eq
  obtain ⟨N, hN, _⟩ := append_split_le hr (by simp; omega)
  have hN' : u = v ++ [c] ++ N := by simpa [List.append_assoc] using hN
  have hNpal : N.Palindrome := by
    have hr2 : (v ++ [c]) ++ (N.reverse ++ ([c] ++ v)) = (v ++ [c]) ++ (N ++ ([c] ++ v)) := by
      simpa [hN', hv.reverse_eq, List.append_assoc] using hr
    exact List.Palindrome.of_reverse_eq (List.append_cancel_right (List.append_cancel_left hr2))
  exact ⟨N, hNpal, hN'⟩

private lemma all_eq_of_cons_eq_append_singleton {α : Type*} {c : α} :
    ∀ M : List α, c :: M = M ++ [c] → ∀ z ∈ M, z = c
  | [], _, _, hz => by simp at hz
  | x :: M', h, z, hz => by
    have hx : x = c := (List.cons.inj h).1.symm; subst x
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact all_eq_of_cons_eq_append_singleton M' (List.cons.inj h).2 z hz'

private lemma alternating_of_cons_eq_append_singleton {α : Type*} :
    ∀ n : ℕ, ∀ (a b : α) (p q : List α), p.length ≤ n → a ≠ b → p.Palindrome → q.Palindrome →
      a :: q = p ++ [b] →
      ∀ x y : α, [x, y] <:+: a :: q → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p q hlen hab hp hq heq x y hxy
    rcases p with _ | ⟨p0, pt⟩
    · exact absurd (List.cons.inj (by simpa using heq)).1 hab
    · have hp0 : p0 = a := (List.cons.inj heq).1.symm; subst p0
      rcases List.eq_nil_or_concat pt with rfl | ⟨p', p1, rfl⟩
      · have h1 : a :: q = [a, b] := by simpa using heq
        rw [h1] at hxy; rcases hxy with ⟨s, t, hst⟩
        have hl := congrArg List.length hst; simp at hl
        have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs ht; simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hst
        exact Or.inl hst
      · rw [List.concat_eq_append] at heq hp hlen
        have hp1 : p1 = a := (eq_of_palindrome_ends (by simpa [List.append_assoc] using hp)).symm
        subst p1
        have hp'_pal : p'.Palindrome := palindrome_of_cons_append_singleton hp
        rcases q with _ | ⟨q0, qt⟩
        · have hl := congrArg List.length heq; simp at hl
        · rcases List.eq_nil_or_concat qt with rfl | ⟨q', q1, rfl⟩
          · have hl := congrArg List.length heq; simp at hl
          · rw [List.concat_eq_append] at heq hq
            have hq1 : q1 = b := by
              have hrev := congrArg List.reverse heq
              simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
                List.append_assoc, List.cons_append, List.cons.injEq] at hrev
              exact hrev.1
            subst q1
            have hq0 : q0 = b := eq_of_palindrome_ends (by simpa [List.append_assoc] using hq)
            subst q0
            have hq'_pal : q'.Palindrome := palindrome_of_cons_append_singleton hq
            have heq' : b :: q' = p' ++ [a] :=
              List.append_cancel_right (by simpa [List.append_assoc] using (List.cons.inj heq).2)
            have hrec := ih p'.length (by simp at hlen; omega) b a p' q'
              le_rfl hab.symm hp'_pal hq'_pal heq'
            rcases infix_pair_append_cases (by simpa [List.append_assoc] using hxy :
                [x, y] <:+: ([a] ++ (b :: q')) ++ [b]) with h1 | h2 | ⟨hne, _, hx, hy⟩
            · rcases infix_pair_append_cases h1 with ha | hbq | ⟨_, _, hx, hy⟩
              · exfalso; have hl := ha.length_le; simp at hl
              · exact (hrec x y hbq).symm
              · simp only [List.getLast_singleton, List.head_cons] at hx hy; exact Or.inl ⟨hx, hy⟩
            · exfalso; have hl := h2.length_le; simp at hl
            · have hlast : ([a] ++ (b :: q')).getLast hne = a := by
                have heq2 : [a] ++ (b :: q') = ([a] ++ p') ++ [a] := by rw [heq']; simp
                simp [heq2]
              rw [hlast] at hx; simp only [List.head_singleton] at hy; exact Or.inl ⟨hx, hy⟩

private lemma mk_pcl {p₁ p₂ π₁ π₂ : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hp₂ : p₂.Palindrome) (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome)
    (heq : [0] ++ π₁ ++ [1] ++ π₂ ++ [2] = p₁ ++ p₂) :
    ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) ∈ pclSet :=
  mem_pclSet_iff.mpr ⟨List.isTwoPalindrome_iff.mpr ⟨p₁, p₂, hp₁, hp₂, heq⟩,
    hasPalindromicSpecialFactorization_iff.mpr ⟨π₁, π₂,
      isPalindromicSpecialFactorization_iff.mpr ⟨hπ₁, hπ₂, isSpecialFactorization_iff.mpr rfl⟩⟩⟩

private lemma pair_mem_of_infix {w u : List (Fin 3)} {S : Finset (List (Fin 3))} {x y : Fin 3}
    (hS : factK 2 w ⊆ S) (hu : u <:+: w) (h : [x, y] <:+: u) : [x, y] ∈ S :=
  (factK_two_subset_iff.mp hS) x y (h.trans hu)

end Helpers

/-! ### Justin-right exclusion for `[0] ++ N ++ [1, 2]` and its `omegaWord` dual -/

section JustinExclusion

private lemma exists_justinRight_of_twoFactors {α : Type*} [DecidableEq α] (c : α) :
    ∀ n : ℕ, ∀ u : List α, u.length ≤ n → ∀ hne : u ≠ [], u.getLast hne = c →
      (∀ x y : α, [x, y] <:+: u → x = c ∨ y = c) → ∃ v : List α, u = List.justinRight c v := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen hne hlast h2
    rcases u with _ | ⟨x, t⟩
    · exact absurd rfl hne
    · by_cases hxc : x = c
      · subst x; rcases t with _ | ⟨y, t'⟩
        · exact ⟨[c], by simp⟩
        · obtain ⟨v, hv⟩ := ih (y :: t').length (by simp only [List.length_cons] at hlen ⊢; omega)
            (y :: t') le_rfl (by simp) (by simpa [List.getLast_cons] using hlast)
            (fun a b hab ↦ h2 a b (hab.trans ⟨[c], [], by simp⟩))
          exact ⟨c :: v, by rw [List.justinRight_cons]; simp [hv]⟩
      · rcases t with _ | ⟨y, t'⟩
        · simp only [List.getLast_singleton] at hlast; exact absurd hlast hxc
        · have hyc : y = c := (h2 x y ⟨[], t', rfl⟩).resolve_left hxc; subst y
          rcases t' with _ | ⟨z, t''⟩
          · exact ⟨[x], by simp [hxc]⟩
          · obtain ⟨v, hv⟩ := ih (z :: t'').length
              (by simp only [List.length_cons] at hlen ⊢; omega)
              (z :: t'') le_rfl (by simp) (by simpa [List.getLast_cons] using hlast)
              (fun a b hab ↦ h2 a b (hab.trans ⟨[x, c], [], by simp⟩))
            exact ⟨x :: v, by rw [List.justinRight_cons]; simp [hxc, hv]⟩

private lemma justinRight_getLast_eq {α : Type*} [DecidableEq α] (c : α) :
    ∀ v : List α, ∀ hne : (List.justinRight c v) ≠ [], (List.justinRight c v).getLast hne = c
  | [], hne => by simp [List.justinRight_nil] at hne
  | a :: v, hne => by
    rcases v with _ | ⟨b, v'⟩
    · simp only [List.justinRight_singleton]; split_ifs <;> simp
    · have hv_ne : List.justinRight c (b :: v') ≠ [] := by
        rw [ne_eq, List.justinRight_eq_nil_iff]; simp
      have h1 : (List.justinRight c (a :: b :: v')).getLast hne =
          ((if a = c then [c] else [a, c]) ++ List.justinRight c (b :: v')).getLast
            (List.justinRight_cons c a (b :: v') ▸ hne) := by
        congr 1; exact List.justinRight_cons c a (b :: v')
      rw [h1, List.getLast_append_of_ne_nil _ hv_ne]
      exact justinRight_getLast_eq c (b :: v') hv_ne

private lemma not_infix_pair_justinRight_of_not_mem {α : Type*} [DecidableEq α] {c : α} :
    ∀ v : List α, c ∉ v → ¬ [c, c] <:+: List.justinRight c v
  | [], _, h => by rw [List.justinRight_nil] at h; have hl := h.length_le; simp at hl
  | a :: v, hmem, h => by
    have hac : a ≠ c := fun h' ↦ hmem (h' ▸ List.mem_cons_self)
    have hv : c ∉ v := fun h' ↦ hmem (List.mem_cons_of_mem a h')
    rw [List.justinRight_cons, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hac)] at h
    rcases infix_pair_append_cases h with ⟨s, t, hst⟩ | h2 | ⟨_, hne, _, hy⟩
    · have hl := congrArg List.length hst; simp at hl
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs ht; simp at hst; exact hac hst.symm
    · exact not_infix_pair_justinRight_of_not_mem v hv h2
    · rcases v with _ | ⟨b, v'⟩
      · simp [List.justinRight_nil] at hne
      · have hbc : b ≠ c := fun h' ↦ hv (h' ▸ List.mem_cons_self)
        simp only [List.justinRight_cons, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hbc),
          List.cons_append, List.head_cons] at hy
        exact hbc hy.symm

private lemma factK_two_subset_twoFactorSet3_of_ends_12 {N : List (Fin 3)}
    (hN : N.Palindrome) (htp : ([0] ++ N ++ [1, 2]).IsTwoPalindrome)
    (h4 : factK 2 ([0] ++ N ++ [1, 2]) ⊆ twoFactorSet4) :
    factK 2 ([0] ++ N ++ [1, 2]) ⊆ twoFactorSet3 := by
  set u : List (Fin 3) := [0] ++ N ++ [1, 2]
  have hu_last : u.getLast (by simp [u]) = 2 := by
    simp [show u = ([0] ++ N ++ [1]) ++ [2] by simp [u, List.append_assoc]]
  have hu_2 : ∀ x y : Fin 3, [x, y] <:+: u → x = 2 ∨ y = 2 := fun x y hxy ↦ by
    have hmem := (factK_two_subset_iff.mp h4) x y hxy
    rw [twoFactorSet4_def] at hmem; fin_cases x <;> fin_cases y <;> revert hmem <;> decide
  obtain ⟨v, hv⟩ := exists_justinRight_of_twoFactors (2 : Fin 3) u.length u le_rfl
    (by simp [u]) hu_last hu_2
  rcases v with _ | ⟨a, v'⟩
  · rw [List.justinRight_nil] at hv; exact absurd hv (by simp [u])
  · have ha : a = 0 := by
      have hhead := congrArg List.head? hv; rw [List.justinRight_cons] at hhead
      split_ifs at hhead <;> simp [u] at hhead; exact hhead.symm
    subst a
    rcases List.eq_nil_or_concat v' with rfl | ⟨m, b, rfl⟩
    · have hl := congrArg List.length hv; simp [u] at hl
    · rw [List.concat_eq_append] at hv
      have hb2 : b ≠ 2 := fun hb ↦ by
        subst b
        have hstep : List.justinRight (2 : Fin 3) (0 :: (m ++ [2])) =
            ([0, 2] ++ List.justinRight 2 m) ++ [2] := by
          rw [List.justinRight_cons, List.justinRight_append, List.justinRight_singleton]; simp
        rw [hstep] at hv
        have hpre' := List.append_cancel_right (by simpa [u, List.append_assoc] using hv :
          ([0] ++ N ++ [1]) ++ [2] = ([0, 2] ++ List.justinRight 2 m) ++ [2])
        have h1 : ([0] ++ N ++ [1] : List (Fin 3)).getLast (by simp) =
            ([0, 2] ++ List.justinRight (2 : Fin 3) m).getLast (by simp) := by congr 1
        have h2 : ([0, 2] ++ List.justinRight (2 : Fin 3) m).getLast (by simp) = 2 := by
          by_cases hm : List.justinRight (2 : Fin 3) m = []
          · simp [hm]
          · rw [List.getLast_append_of_ne_nil _ hm, justinRight_getLast_eq]
        rw [List.getLast_append_singleton, h2] at h1; exact absurd h1 (by decide)
      have hstep : List.justinRight (2 : Fin 3) (0 :: (m ++ [b])) =
          ([0, 2] ++ List.justinRight 2 m ++ [b]) ++ [2] := by
        rw [List.justinRight_cons, List.justinRight_append, List.justinRight_singleton,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hb2)]
        simp [List.append_assoc]
      rw [hstep] at hv
      have hpre' : [0] ++ N ++ [1] = [0, 2] ++ List.justinRight 2 m ++ [b] :=
        List.append_cancel_right (by simpa [u, List.append_assoc] using hv)
      have hb1 : b = 1 := by
        have hrev := congrArg List.reverse hpre'
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc, List.cons_append, List.cons.injEq] at hrev
        exact hrev.1.symm
      subst b
      have hN_eq : N = 2 :: List.justinRight 2 m :=
        List.append_cancel_left (List.append_cancel_right
          (by simpa [List.append_assoc] using hpre' :
            ([0] ++ N) ++ [1] = ([0] ++ (2 :: List.justinRight 2 m)) ++ [1]))
      have hm_pal : m.Palindrome := (List.palindrome_cons_justinRight_iff 2 m).mp (hN_eq ▸ hN)
      have hv_eq : u = List.justinRight (2 : Fin 3) (0 :: m ++ [1]) := by simpa [hstep] using hv
      have hv_tp : (0 :: m ++ [1]).IsTwoPalindrome :=
        (List.isTwoPalindrome_justinRight_iff 2 _).mp (hv_eq ▸ htp)
      have h2_not_mem : (2 : Fin 3) ∉ (0 :: m ++ [1]) := fun hmem ↦ by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hmem
        rcases hmem with h | hm | h
        · exact absurd h (by decide)
        · rcases List.mem_eq_or_eq_of_palindrome_of_isTwoPalindrome
              letA_ne_letB hm_pal hv_tp 2 hm with h | h <;> exact absurd h (by decide)
        · exact absurd h (by decide)
      have hno22 : ¬ ([2, 2] : List (Fin 3)) <:+: u :=
        hv_eq ▸ not_infix_pair_justinRight_of_not_mem _ h2_not_mem
      rw [factK_two_subset_iff]
      intro x y hxy
      have hmem := (factK_two_subset_iff.mp h4) x y hxy
      rw [twoFactorSet4_def] at hmem; rw [twoFactorSet3_def]
      fin_cases x <;> fin_cases y <;> first | exact absurd hxy hno22 | (revert hmem; decide)

private lemma factK_two_subset_twoFactorSet1_of_starts_01 {K : List (Fin 3)}
    (hK : K.Palindrome) (htp : ([0, 1] ++ K ++ [2]).IsTwoPalindrome)
    (h2 : factK 2 ([0, 1] ++ K ++ [2]) ⊆ twoFactorSet2) :
    factK 2 ([0, 1] ++ K ++ [2]) ⊆ twoFactorSet1 := by
  rw [← factK_two_subset_twoFactorSet3_omegaWord_iff]
  have hω : omegaWord ([0, 1] ++ K ++ [2]) = [0] ++ thetaWord K ++ [1, 2] := by
    simp [omegaWord_eq_thetaWord_of_palindrome hK, List.append_assoc]
  rw [hω]
  exact factK_two_subset_twoFactorSet3_of_ends_12 (palindrome_thetaWord_iff.mpr hK)
    (hω ▸ isTwoPalindrome_omegaWord_iff.mpr htp)
    (hω ▸ factK_two_subset_twoFactorSet4_omegaWord_iff.mpr h2)

private lemma upgrade_ends_12 {N : List (Fin 3)} {S : Finset (List (Fin 3))}
    (hN : N.Palindrome) (htp : ([0] ++ N ++ [1] ++ [] ++ [2]).IsTwoPalindrome)
    (hS : isTwoFactorSet S) (hsub : factK 2 ([0] ++ N ++ [1] ++ [] ++ [2]) ⊆ S) :
    factK 2 ([0] ++ N ++ [1] ++ [] ++ [2]) ⊆ twoFactorSet3 := by
  have h12 := (factK_two_subset_iff.mp hsub) 1 2 ⟨[0] ++ N, [], by simp [List.append_assoc]⟩
  have heq : ([0] ++ N ++ [1] ++ [] ++ [2] : List (Fin 3)) = [0] ++ N ++ [1, 2] := by simp
  rcases hS with rfl | rfl | rfl | rfl
  · exfalso; rw [twoFactorSet1_def] at h12; revert h12; decide
  · exfalso; rw [twoFactorSet2_def] at h12; revert h12; decide
  · exact hsub
  · rw [heq] at htp hsub ⊢; exact factK_two_subset_twoFactorSet3_of_ends_12 hN htp hsub

private lemma upgrade_starts_01 {K : List (Fin 3)} {S : Finset (List (Fin 3))}
    (hK : K.Palindrome) (htp : ([0] ++ [] ++ [1] ++ K ++ [2]).IsTwoPalindrome)
    (hS : isTwoFactorSet S) (hsub : factK 2 ([0] ++ [] ++ [1] ++ K ++ [2]) ⊆ S) :
    factK 2 ([0] ++ [] ++ [1] ++ K ++ [2]) ⊆ twoFactorSet1 := by
  have h01 := (factK_two_subset_iff.mp hsub) 0 1 ⟨[], K ++ [2], by simp⟩
  have heq : ([0] ++ [] ++ [1] ++ K ++ [2] : List (Fin 3)) = [0, 1] ++ K ++ [2] := by simp
  rcases hS with rfl | rfl | rfl | rfl
  · exact hsub
  · rw [heq] at htp hsub ⊢; exact factK_two_subset_twoFactorSet1_of_starts_01 hK htp hsub
  · exfalso; rw [twoFactorSet3_def] at h01; revert h01; decide
  · exfalso; rw [twoFactorSet4_def] at h01; revert h01; decide

end JustinExclusion

/-! ### Main induction for `factK_two_subset_of_mem_pclSet` -/

section PclTwoFactors

private lemma pcl_case1_eq {p₁ π₁ π₂ : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome)
    (heq : [0] ++ π₁ = p₁ ++ [2] ++ π₂) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  set v : List (Fin 3) := [0] ++ π₁ ++ [2]
  have hv_split : v = p₁ ++ ([2] ++ π₂ ++ [2]) := by
    simpa [v, List.append_assoc] using congrArg (· ++ [2]) heq
  have hv_tp : (0 :: π₁ ++ [2]).IsTwoPalindrome :=
    List.isTwoPalindrome_iff.mpr ⟨p₁, [2] ++ π₂ ++ [2], hp₁,
      palindrome_cons_append_singleton 2 hπ₂, by simpa [v] using hv_split⟩
  have h1_not_π₁ : (1 : Fin 3) ∉ π₁ := fun h1 ↦ by
    rcases List.mem_eq_or_eq_of_palindrome_of_isTwoPalindrome
        letA_ne_letC hπ₁ hv_tp 1 h1 with h | h <;> exact absurd h (by decide)
  have hv_2f := factK_two_subset_of_isPerfectlyClustering v
    (List.isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome
      letA_lt_letC hπ₁ hv_tp).2
  have hwrap : ∀ {S : Finset (List (Fin 3))}, isTwoFactorSet S → factK 2 v ⊆ S →
      [([0] ++ π₁).getLast (by simp), 1] ∈ S → [1, (π₂ ++ [2]).head (by simp)] ∈ S →
      inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
    intro S hS hSv hL1 h1R
    refine inTwoFactorUnion_iff_exists.mpr ⟨S, hS, factK_two_subset_iff.mpr fun x y hxy ↦ ?_⟩
    rcases infix_pair_append_singleton_append (by simpa [List.append_assoc] using hxy :
        [x, y] <:+: ([0] ++ π₁) ++ [1] ++ (π₂ ++ [2])) with hL | hR | ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩
    · exact pair_mem_of_infix hSv ⟨[], [2], by simp [v]⟩ hL
    · exact pair_mem_of_infix hSv ⟨p₁ ++ [2], [],
      by simpa [List.append_assoc] using hv_split.symm⟩ hR
    · rw [hx, hy]; exact hL1
    · rw [hx, hy]; exact h1R
  have h22_S4 : ([2, 2] : List (Fin 3)) <:+: v → factK 2 v ⊆ twoFactorSet4 := fun h22 ↦ by
    have hmem : ∀ {S}, factK 2 v ⊆ S → ([2, 2] : List (Fin 3)) ∈ S := fun h ↦
      (factK_two_subset_iff.mp h) 2 2 h22
    rcases hv_2f with h | h | h | h
    · exfalso; have := hmem h; rw [twoFactorSet1_def] at this; revert this; decide
    · exfalso; have := hmem h; rw [twoFactorSet2_def] at this; revert this; decide
    · exfalso; have := hmem h; rw [twoFactorSet3_def] at this; revert this; decide
    · exact h
  have h00_S2 : ([0, 0] : List (Fin 3)) <:+: v → factK 2 v ⊆ twoFactorSet2 := fun h00 ↦ by
    have hmem : ∀ {S}, factK 2 v ⊆ S → ([0, 0] : List (Fin 3)) ∈ S := fun h ↦
      (factK_two_subset_iff.mp h) 0 0 h00
    rcases hv_2f with h | h | h | h
    · exfalso; have := hmem h; rw [twoFactorSet1_def] at this; revert this; decide
    · exact h
    · exfalso; have := hmem h; rw [twoFactorSet3_def] at this; revert this; decide
    · exfalso; have := hmem h; rw [twoFactorSet4_def] at this; revert this; decide
  rcases π₂ with _ | ⟨b, t⟩
  · refine hwrap (Or.inr (Or.inr (Or.inr rfl)))
      (h22_S4 ⟨p₁, [], by simpa [List.append_assoc] using hv_split.symm⟩) ?_ ?_
    · have hlast : ([0] ++ π₁).getLast (by simp) = 2 := by simp [heq]
      rw [hlast, twoFactorSet4_def]; decide
    · rw [show ([] ++ [2] : List (Fin 3)).head (by simp) = 2 from rfl, twoFactorSet4_def]; decide
  · have hlast_b : ([0] ++ π₁).getLast (by simp) = b := by
      have h1 : ([0] ++ π₁).getLast (by simp) = (p₁ ++ [2] ++ (b :: t)).getLast (by simp) := by
        simp [heq]
      rw [h1, List.getLast_append_of_ne_nil _ (by simp),
        (palindrome_head_eq_getLast hπ₂ (by simp)).symm]; rfl
    rcases fin3_cases b with rfl | rfl | rfl
    · have hπ₁_ne : π₁ ≠ [] := fun hnil ↦ by
        have hl := congrArg List.length heq; simp [hnil] at hl; omega
      have h00 : ([0, 0] : List (Fin 3)) <:+: v := by
        have hhead : π₁.head hπ₁_ne = 0 := by
          rw [palindrome_head_eq_getLast hπ₁ hπ₁_ne,
            ← List.getLast_append_of_ne_nil (l := [0]) (by simp) hπ₁_ne, hlast_b]
        rcases π₁ with _ | ⟨z, π₁'⟩
        · exact absurd rfl hπ₁_ne
        · simp only [List.head_cons] at hhead; subst hhead; exact ⟨[], π₁' ++ [2], by simp [v]⟩
      refine hwrap (Or.inr (Or.inl rfl)) (h00_S2 h00) (by rw [hlast_b, twoFactorSet2_def]; decide)
        (by rw [show ((0 :: t) ++ [2] : List (Fin 3)).head (by simp) = 0 from rfl,
          twoFactorSet2_def]; decide)
    · have hmem : (1 : Fin 3) ∈ [0] ++ π₁ := by rw [heq]; simp
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd h (by decide)
      · exact absurd h h1_not_π₁
    · refine hwrap (Or.inr (Or.inr (Or.inr rfl)))
        (h22_S4 ⟨p₁, t ++ [2], by simpa [List.append_assoc] using hv_split.symm⟩)
        (by rw [hlast_b, twoFactorSet4_def]; decide)
        (by rw [show ((2 :: t) ++ [2] : List (Fin 3)).head (by simp) = 2 from rfl,
          twoFactorSet4_def]; decide)

private lemma pcl_case2_lt {p₁ π₁ π₂ s' : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome)
    (hs' : (s' ++ [1] ++ π₂).Palindrome) (heq : [0] ++ π₁ = p₁ ++ [2] ++ s')
    (hlt : s'.length < π₂.length)
    (ih : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
      u ∈ pclSet → inTwoFactorUnion u) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  obtain ⟨M, hM_pal, hπ₂_eq, hπ₂_eq2⟩ := palindrome_split_lt hs' hπ₂ hlt
  rcases s' with _ | ⟨s0, st⟩
  · have halt := alternating_of_cons_eq_append_singleton p₁.length (0 : Fin 3) 2 p₁ π₁
      le_rfl letA_ne_letC hp₁ hπ₁ (by simpa using heq)
    have hπ₂_all1 : ∀ z ∈ π₂, z = 1 := by
      rw [hπ₂_eq]; intro z hz
      rcases List.mem_cons.mp hz with rfl | hM
      · rfl
      · exact all_eq_of_cons_eq_append_singleton M (by simpa using hπ₂_eq.symm.trans hπ₂_eq2) z hM
    refine inTwoFactorUnion_iff.mpr
      (Or.inr (Or.inr (Or.inl (factK_two_subset_iff.mpr fun x y hxy ↦ ?_))))
    rcases infix_pair_append_singleton_append (by simpa [List.append_assoc] using hxy :
        [x, y] <:+: ([0] ++ π₁) ++ [1] ++ (π₂ ++ [2])) with hL | hR | ⟨hA, hx, hy⟩ | ⟨_, hx, hy⟩
    · rw [twoFactorSet3_def]; rcases halt x y hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases infix_pair_append_cases hR with hπ | h2 | ⟨hπ, _, hx, hy⟩
      · rw [hπ₂_all1 x (hπ.subset List.mem_cons_self),
          hπ₂_all1 y (hπ.subset (List.mem_cons_of_mem _ List.mem_cons_self)), twoFactorSet3_def]
        decide
      · exfalso; have hl := h2.length_le; simp at hl
      · rw [hx, hπ₂_all1 _ (List.getLast_mem hπ), show y = 2 by simpa using hy, twoFactorSet3_def]
        decide
    · have hlast : ([0] ++ π₁).getLast hA = 2 := by simp [heq]
      rw [hx, hy, hlast, twoFactorSet3_def]; decide
    · rw [hx, show y = 1 by
        have h1 : π₂ ++ [2] = 1 :: (M ++ [2]) := by rw [hπ₂_eq]; simp
        simpa [h1] using hy, twoFactorSet3_def]; decide
  · set w' : List (Fin 3) := [0] ++ π₁ ++ [1] ++ M ++ [2]
    have hw'_pcl : w' ∈ pclSet :=
      mk_pcl hp₁ (palindrome_cons_append_singleton 2 hπ₂) hπ₁ hM_pal (by
        calc w' = ([0] ++ π₁) ++ [1] ++ M ++ [2] := by simp [w', List.append_assoc]
          _ = p₁ ++ ([2] ++ ((s0 :: st) ++ [1] ++ M) ++ [2]) := by
            rw [heq]; simp [List.append_assoc]
          _ = p₁ ++ ([2] ++ π₂ ++ [2]) := by rw [← hπ₂_eq])
    obtain ⟨S, hS_mem, hS_sub, h1s0⟩ : ∃ S, isTwoFactorSet S ∧ factK 2 w' ⊆ S ∧ [1, s0] ∈ S := by
      obtain ⟨S, hS, hsub⟩ :=
        inTwoFactorUnion_iff_exists.mp (ih w' (by simp [w', hπ₂_eq]; omega) hw'_pcl)
      rcases M with _ | ⟨m0, Mt⟩
      · have hs0 : s0 = 1 := by simpa using congrArg List.head? (hπ₂_eq.symm.trans hπ₂_eq2)
        subst hs0
        exact ⟨twoFactorSet3, Or.inr (Or.inr (Or.inl rfl)),
          upgrade_ends_12 hπ₁ (mem_pclSet_iff.mp hw'_pcl).1 hS hsub,
          by rw [twoFactorSet3_def]; decide⟩
      · have hs0 : s0 = m0 := by simpa using congrArg List.head? (hπ₂_eq.symm.trans hπ₂_eq2)
        exact ⟨S, hS, hsub, hs0 ▸ (factK_two_subset_iff.mp hsub) 1 m0
          ⟨[0] ++ π₁, Mt ++ [2], by simp [w', List.append_assoc]⟩⟩
    have hA1 : [([0] ++ π₁).getLast (by simp), 1] ∈ S :=
      pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩
        (infix_pair_getLast_cons (A := [0] ++ π₁) (B := M ++ [2]) (by simp) 1)
    refine inTwoFactorUnion_iff_exists.mpr ⟨S, hS_mem, factK_two_subset_iff.mpr fun x y hxy ↦ ?_⟩
    rcases infix_pair_append_singleton_append (by simpa [hπ₂_eq, List.append_assoc] using hxy :
        [x, y] <:+: ([0] ++ π₁) ++ [1] ++ ((s0 :: st) ++ [1] ++ (M ++ [2])))
      with hL | hR | ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩
    · exact pair_mem_of_infix hS_sub ⟨[], [1] ++ M ++ [2], by simp [w', List.append_assoc]⟩ hL
    · rcases infix_pair_append_singleton_append hR with hs | hM2 | ⟨hs_ne, hx, hy⟩ | ⟨hM2, hx, hy⟩
      · exact pair_mem_of_infix hS_sub ⟨p₁ ++ [2], [1] ++ M ++ [2], by
          have h := congrArg (· ++ [1] ++ M ++ [2]) heq
          simpa [w', List.append_assoc] using h.symm⟩ hs
      · exact pair_mem_of_infix hS_sub ⟨[0] ++ π₁ ++ [1], [], by simp [w', List.append_assoc]⟩ hM2
      · have hlast : (s0 :: st).getLast hs_ne = ([0] ++ π₁).getLast (by simp) := by
          have h1 : ([0] ++ π₁).getLast (by simp) =
            (p₁ ++ [2] ++ (s0 :: st)).getLast (by simp) := by
            simp [heq]
          rw [h1, List.getLast_append_of_ne_nil _ hs_ne]
        rw [hx, hy, hlast]; exact hA1
      · rw [hx, hy]
        exact pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩
          (infix_pair_cons_head (A := [0] ++ π₁) (B := M ++ [2]) hM2 1)
    · rw [hx, hy]; exact hA1
    · rw [hx, hy]; simpa using h1s0

private lemma pcl_case3c_lt {p₁ π₁ π₂ N K : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hp₁_ne : p₁ ≠ [])
    (hπ₂ : π₂.Palindrome) (hN : N.Palindrome) (hK : K.Palindrome)
    (hπ₁_eq : π₁ = N ++ [1] ++ K ++ [1] ++ N)
    (hU_eq : [0] ++ N ++ [1] ++ K = p₁ ++ [2] ++ π₂)
    (hlt : p₁.length < 1 + N.length)
    (ih : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
      u ∈ pclSet → inTwoFactorUnion u) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  obtain ⟨T, hT_N, hT_π₂⟩ : ∃ T, [0] ++ N = p₁ ++ [2] ++ T ∧ π₂ = T ++ [1] ++ K := by
    obtain ⟨T, h1, h2⟩ := append_split_le
      (by simpa [List.append_assoc] using hU_eq.symm : (p₁ ++ [2]) ++ π₂ = ([0] ++ N) ++ ([1] ++ K))
      (by simp; omega)
    exact ⟨T, by simpa [List.append_assoc] using h1, by simpa [List.append_assoc] using h2⟩
  have hN_ne : N ≠ [] := fun hnil ↦ by
    have hl := congrArg List.length hT_N; have hp₁_pos := List.length_pos_of_ne_nil hp₁_ne
    simp [hnil] at hl; omega
  set w' : List (Fin 3) := [0] ++ N ++ [1] ++ K ++ [2]
  have hw'_pcl : w' ∈ pclSet :=
    mk_pcl hp₁ (palindrome_cons_append_singleton 2 hπ₂) hN hK (by
      calc w' = ([0] ++ N) ++ [1] ++ K ++ [2] := by simp [w', List.append_assoc]
        _ = p₁ ++ ([2] ++ (T ++ [1] ++ K) ++ [2]) := by rw [hT_N]; simp [List.append_assoc]
        _ = p₁ ++ ([2] ++ π₂ ++ [2]) := by rw [← hT_π₂])
  obtain ⟨S, hS_mem, hS_sub, hK_nil⟩ : ∃ S, isTwoFactorSet S ∧ factK 2 w' ⊆ S ∧
      (K = [] → ([1, 1] : List (Fin 3)) ∈ S) := by
    obtain ⟨S, hS, hsub⟩ := inTwoFactorUnion_iff_exists.mp (ih w' (by simp [w', hπ₁_eq]) hw'_pcl)
    by_cases hKe : K = []
    · subst hKe
      exact ⟨twoFactorSet3, Or.inr (Or.inr (Or.inl rfl)),
        upgrade_ends_12 hN (mem_pclSet_iff.mp hw'_pcl).1 hS hsub,
        fun _ ↦ by rw [twoFactorSet3_def]; decide⟩
    · exact ⟨S, hS, hsub, fun h ↦ absurd h hKe⟩
  have hNlast1 : [N.getLast hN_ne, 1] ∈ S := by
    have hinf := infix_pair_getLast_cons (A := [0] ++ N) (B := K ++ [2]) (by simp) 1
    rw [List.getLast_append_of_ne_nil _ hN_ne] at hinf
    exact pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩ hinf
  have h1Nhead : [1, N.head hN_ne] ∈ S :=
    palindrome_head_eq_getLast hN hN_ne ▸ isTwoFactorSet_symm hS_mem hNlast1
  have hpair_K1 : [([0] ++ N ++ [1] ++ K).getLast (by simp), 1] ∈ S := by
    rcases K with _ | ⟨k0, Kt⟩
    · simpa using hK_nil rfl
    · have h1k0 := (factK_two_subset_iff.mp hS_sub) 1 k0
        ⟨[0] ++ N, Kt ++ [2], by simp [w', List.append_assoc]⟩
      rw [List.getLast_append_of_ne_nil _ (by simp), (palindrome_head_eq_getLast hK (by simp)).symm]
      exact isTwoFactorSet_symm hS_mem h1k0
  have hpair_1π₂ : [1, (T ++ [1] ++ K ++ [2]).head (by simp)] ∈ S := by
    have hπ₂_rev : T ++ [1] ++ K = K ++ [1] ++ T.reverse := by
      have hr := hπ₂.reverse_eq; rw [hT_π₂] at hr; simpa [hK.reverse_eq,
        List.append_assoc] using hr.symm
    rcases T with _ | ⟨t0, Tt⟩ <;> rcases K with _ | ⟨k0, Kt⟩
    · simpa using hK_nil rfl
    · have hk0 : k0 = 1 := by simpa using (congrArg List.head? hπ₂_rev).symm
      subst hk0; simpa using (factK_two_subset_iff.mp hS_sub) 1 1
        ⟨[0] ++ N, Kt ++ [2], by simp [w', List.append_assoc]⟩
    · have ht0 : t0 = 1 := by simpa using congrArg List.head? hπ₂_rev
      subst ht0; simpa using hK_nil rfl
    · have ht0 : t0 = k0 := by simpa using congrArg List.head? hπ₂_rev
      simpa [ht0] using (factK_two_subset_iff.mp hS_sub) 1 k0
        ⟨[0] ++ N, Kt ++ [2], by simp [w', List.append_assoc]⟩
  refine inTwoFactorUnion_iff_exists.mpr ⟨S, hS_mem, factK_two_subset_iff.mpr fun x y hxy ↦ ?_⟩
  rcases infix_pair_append_singleton_append (by simpa [hπ₁_eq, hT_π₂, List.append_assoc] using hxy :
      [x, y] <:+: ([0] ++ N ++ [1] ++ K) ++ [1] ++ (N ++ ([1] ++ (T ++ [1] ++ K ++ [2]))))
    with h1 | h2 | ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩
  · exact pair_mem_of_infix hS_sub ⟨[], [2], by simp [w', List.append_assoc]⟩ h1
  · rcases infix_pair_append_singleton_append (by simpa [List.append_assoc] using h2 :
        [x, y] <:+: N ++ [1] ++ (T ++ [1] ++ K ++ [2])) with hN_in | hπ_in | ⟨_, hx, hy⟩ | ⟨_, hx,
          hy⟩
    · exact pair_mem_of_infix hS_sub ⟨[0], [1] ++ K ++ [2], by simp [w', List.append_assoc]⟩ hN_in
    · rcases infix_pair_append_singleton_append (by simpa [List.append_assoc] using hπ_in :
          [x, y] <:+: T ++ [1] ++ (K ++ [2])) with hT_in | hK2 | ⟨hTe, hx, hy⟩ | ⟨hK2, hx, hy⟩
      · exact pair_mem_of_infix hS_sub ⟨p₁ ++ [2], [1] ++ K ++ [2], by
          have h := congrArg (· ++ [1] ++ K ++ [2]) hT_N
          simpa [w', List.append_assoc] using h.symm⟩ hT_in
      · exact pair_mem_of_infix hS_sub ⟨[0] ++ N ++ [1], [], by simp [w', List.append_assoc]⟩ hK2
      · have hTlast : T.getLast hTe = N.getLast hN_ne := by
          have h1 : (p₁ ++ [2] ++ T).getLast (by simp) = ([0] ++ N).getLast (by simp) := by
            simp [hT_N]
          rw [List.getLast_append_of_ne_nil _ hTe, List.getLast_append_of_ne_nil _ hN_ne] at h1
          exact h1
        rw [hx, hy, hTlast]; exact hNlast1
      · rw [hx, hy]
        exact pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩
          (infix_pair_cons_head (A := [0] ++ N) (B := K ++ [2]) hK2 1)
    · rw [hx, hy]; exact hNlast1
    · rw [hx, hy]; exact hpair_1π₂
  · rw [hx, hy]; exact hpair_K1
  · rw [hx, hy, List.head_append_of_ne_nil hN_ne]; exact h1Nhead

private lemma pcl_case3c_gt {p₁ π₁ π₂ N K : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hπ₂ : π₂.Palindrome) (hN : N.Palindrome) (hK : K.Palindrome)
    (hπ₁_eq : π₁ = N ++ [1] ++ K ++ [1] ++ N)
    (hU_eq : [0] ++ N ++ [1] ++ K = p₁ ++ [2] ++ π₂)
    (hgt : 1 + N.length < p₁.length)
    (ih : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
      u ∈ pclSet → inTwoFactorUnion u) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  obtain ⟨M, hM_p₁, hM_K⟩ : ∃ M, p₁ = [0] ++ N ++ [1] ++ M ∧ K = M ++ [2] ++ π₂ := by
    obtain ⟨M, h1, h2⟩ := append_split_le
      (by simpa [List.append_assoc] using hU_eq : ([0] ++ N ++ [1]) ++ K = p₁ ++ ([2] ++ π₂))
      (by simp; omega)
    exact ⟨M, by simpa [List.append_assoc] using h1, by simpa [List.append_assoc] using h2⟩
  have hK_ne : K ≠ [] := by rw [hM_K]; simp
  set w' : List (Fin 3) := [0] ++ N ++ [1] ++ K ++ [2]
  have hw'_pcl : w' ∈ pclSet :=
    mk_pcl hp₁ (palindrome_cons_append_singleton 2 hπ₂) hN hK (by
      calc w' = ([0] ++ N ++ [1]) ++ (M ++ [2] ++ π₂) ++ [2] := by
            simp [w', hM_K, List.append_assoc]
        _ = ([0] ++ N ++ [1] ++ M) ++ ([2] ++ π₂ ++ [2]) := by simp [List.append_assoc]
        _ = p₁ ++ ([2] ++ π₂ ++ [2]) := by rw [← hM_p₁])
  obtain ⟨S, hS_mem, hS_sub, hN_nil⟩ : ∃ S, isTwoFactorSet S ∧ factK 2 w' ⊆ S ∧
      (N = [] → ([1, 1] : List (Fin 3)) ∈ S) := by
    obtain ⟨S, hS, hsub⟩ := inTwoFactorUnion_iff_exists.mp (ih w' (by simp [w', hπ₁_eq]) hw'_pcl)
    by_cases hNe : N = []
    · subst hNe
      exact ⟨twoFactorSet1, Or.inl rfl,
        upgrade_starts_01 hK (mem_pclSet_iff.mp hw'_pcl).1 hS hsub,
        fun _ ↦ by rw [twoFactorSet1_def]; decide⟩
    · exact ⟨S, hS, hsub, fun h ↦ absurd h hNe⟩
  have h1Khead : [1, K.head hK_ne] ∈ S :=
    pair_mem_of_infix hS_sub ⟨[], [2], by simp [w', List.append_assoc]⟩
      (infix_pair_cons_head (A := [0] ++ N) (B := K) hK_ne 1)
  have hKlast1 : [K.getLast hK_ne, 1] ∈ S :=
    palindrome_head_eq_getLast hK hK_ne ▸ isTwoFactorSet_symm hS_mem h1Khead
  have hπ₂_head_eq : (π₂ ++ [2]).head (by simp) = K.head hK_ne := by
    rw [palindrome_head_eq_getLast hK hK_ne]
    rcases π₂ with _ | ⟨a, π₂'⟩
    · simp [hM_K]
    · rw [show K.getLast hK_ne = (a :: π₂').getLast (by simp) by simp [hM_K],
        ← palindrome_head_eq_getLast hπ₂ (by simp)]; rfl
  refine inTwoFactorUnion_iff_exists.mpr ⟨S, hS_mem, factK_two_subset_iff.mpr fun x y hxy ↦ ?_⟩
  rcases infix_pair_append_singleton_append (by simpa [hπ₁_eq, List.append_assoc] using hxy :
      [x, y] <:+: ([0] ++ N ++ [1] ++ K) ++ [1] ++ (N ++ [1] ++ (π₂ ++ [2])))
    with h1 | h2 | ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩
  · exact pair_mem_of_infix hS_sub ⟨[], [2], by simp [w', List.append_assoc]⟩ h1
  · rcases infix_pair_append_singleton_append h2 with hN_in | hπ2 | ⟨hNe, hx, hy⟩ | ⟨_, hx, hy⟩
    · exact pair_mem_of_infix hS_sub ⟨[0], [1] ++ K ++ [2], by simp [w', List.append_assoc]⟩ hN_in
    · exact pair_mem_of_infix hS_sub ⟨[0] ++ N ++ [1] ++ M ++ [2], [],
        by simp [w', hM_K, List.append_assoc]⟩ hπ2
    · rw [hx, hy]
      have hinf := infix_pair_getLast_cons (A := [0] ++ N) (B := K ++ [2]) (by simp) 1
      rw [List.getLast_append_of_ne_nil _ hNe] at hinf
      exact pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩ hinf
    · rw [hx, hy, hπ₂_head_eq]; exact h1Khead
  · rw [hx, hy, List.getLast_append_of_ne_nil _ hK_ne]; exact hKlast1
  · rcases N with _ | ⟨n0, Nt⟩
    · rw [hx, hy]; simpa using hN_nil rfl
    · have hNlast1 : [(n0 :: Nt).getLast (by simp), 1] ∈ S := by
        have hinf := infix_pair_getLast_cons (A := [0] ++ (n0 :: Nt)) (B := K ++ [2]) (by simp) 1
        rw [List.getLast_append_of_ne_nil _ (by simp)] at hinf
        exact pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩ hinf
      rw [hx, hy]; simp only [List.cons_append, List.head_cons]
      have hnh : n0 = (n0 :: Nt).getLast (by simp) := palindrome_head_eq_getLast hN (by simp)
      rw [hnh]; exact isTwoFactorSet_symm hS_mem hNlast1

private lemma pcl_case3_ge {π₁ π₂ U N : List (Fin 3)}
    (hN : N.Palindrome) (hN_ne : N ≠ []) (hπ₁_eq : π₁ = U ++ [1] ++ N)
    (hw'_pcl : ([0] ++ N ++ [1] ++ π₂ ++ [2]) ∈ pclSet)
    (hpre : [0] ++ U ++ [1] <:+: [0] ++ N ++ [1] ++ π₂ ++ [2])
    (ih : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
      u ∈ pclSet → inTwoFactorUnion u) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  set w' : List (Fin 3) := [0] ++ N ++ [1] ++ π₂ ++ [2]
  obtain ⟨S, hS_mem, hS_sub⟩ :=
    inTwoFactorUnion_iff_exists.mp (ih w' (by simp [w', hπ₁_eq]) hw'_pcl)
  refine inTwoFactorUnion_iff_exists.mpr ⟨S, hS_mem, factK_two_subset_iff.mpr fun x y hxy ↦ ?_⟩
  rcases infix_pair_append_cases (by simpa [hπ₁_eq, List.append_assoc] using hxy :
      [x, y] <:+: ([0] ++ U ++ [1]) ++ (N ++ ([1] ++ π₂ ++ [2]))) with h1 | h2 | ⟨_, _, hx, hy⟩
  · exact pair_mem_of_infix hS_sub hpre h1
  · exact pair_mem_of_infix hS_sub ⟨[0], [], by simp [w', List.append_assoc]⟩ h2
  · have hNlast1 : [N.getLast hN_ne, 1] ∈ S := by
      have hinf := infix_pair_getLast_cons (A := [0] ++ N) (B := π₂ ++ [2]) (by simp) 1
      rw [List.getLast_append_of_ne_nil _ hN_ne] at hinf
      exact pair_mem_of_infix hS_sub ⟨[], [], by simp [w', List.append_assoc]⟩ hinf
    rw [hx, hy, List.getLast_append_singleton, List.head_append_of_ne_nil hN_ne,
      palindrome_head_eq_getLast hN hN_ne]
    exact isTwoFactorSet_symm hS_mem hNlast1

private lemma pcl_case3_gt {p₁ π₁ π₂ s' : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hp₁_ne : p₁ ≠ []) (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome)
    (hs' : (s' ++ [1] ++ π₂).Palindrome) (heq : [0] ++ π₁ = p₁ ++ [2] ++ s')
    (hgt : π₂.length < s'.length)
    (ih : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
      u ∈ pclSet → inTwoFactorUnion u) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  obtain ⟨N, hN_pal, hs'_eq⟩ := palindrome_split_gt hs' hπ₂ hgt
  rcases p₁ with _ | ⟨p0, pt⟩
  · exact absurd rfl hp₁_ne
  · have hp0 : p0 = 0 := by simpa using (congrArg List.head? heq).symm
    subst p0
    set U : List (Fin 3) := pt ++ [2] ++ π₂
    have hU_eq : [0] ++ U = (0 :: pt) ++ [2] ++ π₂ := by simp [U, List.append_assoc]
    have hπ₁_eq : π₁ = U ++ [1] ++ N := by simpa [U, hs'_eq, List.append_assoc] using heq
    have hπ₁_pal' : (U ++ [1] ++ N).Palindrome := hπ₁_eq ▸ hπ₁
    rcases lt_trichotomy N.length U.length with hlt | heq_len | hgt_len
    · obtain ⟨K, hK_pal, hU_split⟩ := palindrome_split_gt hπ₁_pal' hN_pal hlt
      have hπ₁_full : π₁ = N ++ [1] ++ K ++ [1] ++ N := by
        simpa [hU_split, List.append_assoc] using hπ₁_eq
      have hU_full : [0] ++ N ++ [1] ++ K = (0 :: pt) ++ [2] ++ π₂ := by
        simpa [hU_split, List.append_assoc] using hU_eq
      rcases lt_trichotomy (0 :: pt).length (1 + N.length) with hlt1 | heq1 | hgt1
      · exact pcl_case3c_lt hp₁ hp₁_ne hπ₂ hN_pal hK_pal hπ₁_full hU_full hlt1 ih
      · exfalso
        have h12 := (List.append_inj (by simpa [List.append_assoc] using hU_full :
          ([0] ++ N) ++ ([1] ++ K) = (0 :: pt) ++ ([2] ++ π₂)) (by simp at heq1 ⊢; omega)).2
        exact absurd (List.cons.inj h12).1 (by decide)
      · exact pcl_case3c_gt hp₁ hπ₂ hN_pal hK_pal hπ₁_full hU_full hgt1 ih
    · have hUN : U = N := palindrome_split_eq hπ₁_pal' hN_pal heq_len.symm
      exact pcl_case3_ge hN_pal (hUN ▸ by simp [U]) hπ₁_eq
        (mk_pcl hp₁ (p₂ := [2] ++ π₂ ++ [1] ++ π₂ ++ [2])
          (List.Palindrome.of_reverse_eq (by simp [hπ₂.reverse_eq, List.append_assoc]))
          hN_pal hπ₂ (by rw [← hUN]; simp [hU_eq, List.append_assoc]))
        ⟨[], π₂ ++ [2], by simp [hUN, List.append_assoc]⟩ ih
    · obtain ⟨K, hK_pal, hN_eq, _⟩ := palindrome_split_lt hπ₁_pal' hN_pal hgt_len
      exact pcl_case3_ge hN_pal (by rw [hN_eq]; simp) hπ₁_eq
        (mk_pcl hp₁ (p₂ := [2] ++ π₂ ++ [1] ++ K ++ [1] ++ π₂ ++ [2])
          (List.Palindrome.of_reverse_eq
            (by simp [hπ₂.reverse_eq, hK_pal.reverse_eq, List.append_assoc]))
          hN_pal hπ₂ (by
            have h1 : [0] ++ N ++ [1] ++ π₂ ++ [2] = ([0] ++ U) ++ [1] ++ K ++ [1] ++ π₂ ++ [2] :=
              by simp [hN_eq, List.append_assoc]
            rw [h1, hU_eq]; simp [List.append_assoc]))
        ⟨[], K ++ [1] ++ π₂ ++ [2], by simp [hN_eq, List.append_assoc]⟩ ih

private lemma pcl_le_step {p₁ p₂ π₁ π₂ : List (Fin 3)}
    (hp₁ : p₁.Palindrome) (hp₂ : p₂.Palindrome) (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome)
    (heq : p₁ ++ p₂ = [0] ++ π₁ ++ [1] ++ π₂ ++ [2]) (hle : p₁.length ≤ π₁.length)
    (ih : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
      u ∈ pclSet → inTwoFactorUnion u) :
    inTwoFactorUnion ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) := by
  have hp₁_ne : p₁ ≠ [] := fun hnil ↦ by
    rw [hnil, List.nil_append] at heq; rw [heq] at hp₂
    exact absurd (eq_of_palindrome_ends (by simpa [List.append_assoc] using hp₂ :
      ([0] ++ (π₁ ++ [1] ++ π₂) ++ [2]).Palindrome)) (by decide)
  obtain ⟨r, hr1, hr2⟩ := append_split_le
    (by simpa [List.append_assoc] using heq : p₁ ++ p₂ = ([0] ++ π₁) ++ ([1] ++ π₂ ++ [2]))
    (by simp; omega)
  rcases r with _ | ⟨r0, s'⟩
  · have hl := congrArg List.length hr1; simp at hl; omega
  · have hp2' : ([r0] ++ (s' ++ [1] ++ π₂) ++ [2]).Palindrome := by
      simpa [hr2, List.append_assoc] using hp₂
    have hr0 : r0 = 2 := eq_of_palindrome_ends hp2'; subst r0
    have hs'_pal : (s' ++ [1] ++ π₂).Palindrome := palindrome_of_cons_append_singleton hp2'
    have hπ₁_eq : [0] ++ π₁ = p₁ ++ [2] ++ s' := by simpa [List.append_assoc] using hr1
    rcases lt_trichotomy s'.length π₂.length with hlt | heq_len | hgt
    · exact pcl_case2_lt hp₁ hπ₁ hπ₂ hs'_pal hπ₁_eq hlt ih
    · exact pcl_case1_eq hp₁ hπ₁ hπ₂ (palindrome_split_eq hs'_pal hπ₂ heq_len ▸ hπ₁_eq)
    · exact pcl_case3_gt hp₁ hp₁_ne hπ₁ hπ₂ hs'_pal hπ₁_eq hgt ih

private lemma inTwoFactorUnion_of_mem_pclSet_aux :
    ∀ n : ℕ, ∀ w : List (Fin 3), w.length ≤ n → w ∈ pclSet → inTwoFactorUnion w := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    rcases mem_pclSet_iff.mp hw with ⟨htp, hpsf⟩
    rcases List.isTwoPalindrome_iff.mp htp with ⟨p₁, p₂, hp₁, hp₂, hwp⟩
    rcases hasPalindromicSpecialFactorization_iff.mp hpsf with ⟨π₁, π₂, hfac⟩
    rcases isPalindromicSpecialFactorization_iff.mp hfac with ⟨hπ₁, hπ₂, hspec⟩
    rw [isSpecialFactorization_iff] at hspec; subst hspec
    have ih' : ∀ u : List (Fin 3), u.length < ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length →
        u ∈ pclSet → inTwoFactorUnion u := fun u hu hup ↦
      ih u.length (Nat.lt_of_lt_of_le hu hlen) u le_rfl hup
    have hne1 : p₁.length ≠ 1 + π₁.length := fun h1 ↦ by
      have hp₂_eq := (List.append_inj (by simpa [List.append_assoc] using hwp.symm :
        p₁ ++ p₂ = ([0] ++ π₁) ++ ([1] ++ π₂ ++ [2])) (by simp; omega)).2
      exact absurd (eq_of_palindrome_ends (hp₂_eq ▸ hp₂)) (by decide)
    have hne2 : p₁.length ≠ 2 + π₁.length := fun h2 ↦ by
      have hp₁_eq := (List.append_inj (by simpa [List.append_assoc] using hwp.symm :
        p₁ ++ p₂ = ([0] ++ π₁ ++ [1]) ++ (π₂ ++ [2])) (by simp; omega)).1
      exact absurd (eq_of_palindrome_ends (hp₁_eq ▸ hp₁)) (by decide)
    by_cases hle : p₁.length ≤ π₁.length
    · exact pcl_le_step hp₁ hp₂ hπ₁ hπ₂ hwp.symm hle ih'
    · have hlen_eq := congrArg List.length hwp
      simp only [List.length_append, List.length_singleton] at hlen_eq
      have hp₂_le : p₂.length ≤ π₂.length := by omega
      rw [← inTwoFactorUnion_omegaWord_iff]
      have hω_eq : omegaWord ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]) =
          [0] ++ thetaWord π₂ ++ [1] ++ thetaWord π₁ ++ [2] := by
        simp [omegaWord_eq_thetaWord_of_palindrome hπ₁,
          omegaWord_eq_thetaWord_of_palindrome hπ₂, List.append_assoc]
      have hω_tp : thetaWord p₂ ++ thetaWord p₁ =
          [0] ++ thetaWord π₂ ++ [1] ++ thetaWord π₁ ++ [2] := by
        rw [← hω_eq, hwp, omegaWord_append, omegaWord_eq_thetaWord_of_palindrome hp₁,
          omegaWord_eq_thetaWord_of_palindrome hp₂]
      rw [hω_eq]
      refine pcl_le_step (palindrome_thetaWord_iff.mpr hp₂) (palindrome_thetaWord_iff.mpr hp₁)
        (palindrome_thetaWord_iff.mpr hπ₂) (palindrome_thetaWord_iff.mpr hπ₁) hω_tp
        (by simpa [thetaWord_def] using hp₂_le) (fun u hu hup ↦ ih' u ?_ hup)
      exact (show ([0] ++ thetaWord π₂ ++ [1] ++ thetaWord π₁ ++ [2]).length =
        ([0] ++ π₁ ++ [1] ++ π₂ ++ [2]).length by simp [thetaWord_def]; omega) ▸ hu

/-- Every word `w ∈ pclSet` has `factK 2 w` contained in one of the four length-`2` factor sets
`twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, or `twoFactorSet4`. -/
theorem factK_two_subset_of_mem_pclSet {w : List (Fin 3)} (hw : w ∈ pclSet) :
    factK 2 w ⊆ twoFactorSet1 ∨ factK 2 w ⊆ twoFactorSet2 ∨
      factK 2 w ⊆ twoFactorSet3 ∨ factK 2 w ⊆ twoFactorSet4 :=
  inTwoFactorUnion_iff.mp (inTwoFactorUnion_of_mem_pclSet_aux w.length w le_rfl hw)

/-- Equivalent `inTwoFactorUnion` formulation of `factK_two_subset_of_mem_pclSet`. -/
theorem inTwoFactorUnion_of_mem_pclSet {w : List (Fin 3)} (hw : w ∈ pclSet) :
    inTwoFactorUnion w :=
  inTwoFactorUnion_of_mem_pclSet_aux w.length w le_rfl hw

end PclTwoFactors

end Papers.arxiv_2406_16410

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
public import PaperLib.Combinatorics.Words.Lyndon
public import PaperLib.Combinatorics.Words.Palindrome
public import PaperLib.Combinatorics.Words.PalindromicClosure
public import Papers.arxiv_2406_16410.Basic
import Mathlib.Tactic.FinCases

/-!
# Length-2 Factors of Perfectly Clustering Words and Two-Letter Structure

This module formalizes two structural results from Section 2.2 of Lapointe and Plourde-Hébert,
*"Perfectly Clustering Words and Iterated Palindromes over a Ternary Alphabet"* (`arXiv:2406.16410`,
EPTCS 403, 2024, pp. 134–138), under standard Lean axioms:

1. **Lemma `\ref{2-factors}` (`[PS2008]`)**: Every ternary perfectly clustering word
   `w : List (Fin 3)` has its cyclic and contiguous length-`2` factors (`factK 2 w`) contained in
   one of `twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, `twoFactorSet4`, determined by the
   letter-count inequalities among `w.count 0`, `w.count 1`, `w.count 2`. We also derive the
   exclusion corollary showing that no word containing `{ab, bc, cb, bb}` can be perfectly
   clustering.
2. **Binary `[MRS2003]` structure theorem**: Every binary perfectly clustering Lyndon word `w`
   over `{x < y}` has the form `[x] ++ m ++ [y]` where `m` is a palindrome over `{x, y}` and `w`
   is a product of two palindromes (`w.IsTwoPalindrome`).

## Main declarations

- `twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, `twoFactorSet4`: the four length-`2` factor
  sets from Lemma `\ref{2-factors}`.
- `cyclic_twoFactor_subset_of_isPerfectlyClustering`, `factK_two_subset_of_isPerfectlyClustering`,
  `cyclic_factK_two_subset_of_isPerfectlyClustering`: cyclic and contiguous versions of Lemma
  `\ref{2-factors}`.
- `not_isPerfectlyClustering_of_twoFactors`, `not_isPerfectlyClustering_bcb_prefix`: exclusion
  corollaries used to separate `P1Set` and `P2Set`.
- `two_letter_lyndon_perfectlyClustering_structure`: the `[MRS2003]` binary structural theorem.
-/

public section

namespace Papers.arxiv_2406_16410

/-! ### Lemma `\ref{2-factors}` (`[PS2008]`): Four sets of length-2 factors -/

section TwoFactorSets

/-- First candidate set `{ab, ac, ba, bb, ca}` of length-`2` factors in Lemma
`\ref{2-factors}`. -/
def twoFactorSet1 : Finset (List (Fin 3)) :=
  {[letA, letB], [letA, letC], [letB, letA], [letB, letB], [letC, letA]}

/-- Second candidate set `{aa, ab, ac, ba, ca}` of length-`2` factors in Lemma
`\ref{2-factors}`. -/
def twoFactorSet2 : Finset (List (Fin 3)) :=
  {[letA, letA], [letA, letB], [letA, letC], [letB, letA], [letC, letA]}

/-- Third candidate set `{ac, bb, bc, ca, cb}` of length-`2` factors in Lemma
`\ref{2-factors}`. -/
def twoFactorSet3 : Finset (List (Fin 3)) :=
  {[letA, letC], [letB, letB], [letB, letC], [letC, letA], [letC, letB]}

/-- Fourth candidate set `{ac, bc, ca, cb, cc}` of length-`2` factors in Lemma
`\ref{2-factors}`. -/
def twoFactorSet4 : Finset (List (Fin 3)) :=
  {[letA, letC], [letB, letC], [letC, letA], [letC, letB], [letC, letC]}

/-- Definitional expansion of `twoFactorSet1`. -/
lemma twoFactorSet1_def : twoFactorSet1 =
    {[letA, letB], [letA, letC], [letB, letA], [letB, letB], [letC, letA]} := by
  unfold twoFactorSet1; rfl

/-- Definitional expansion of `twoFactorSet2`. -/
lemma twoFactorSet2_def : twoFactorSet2 =
    {[letA, letA], [letA, letB], [letA, letC], [letB, letA], [letC, letA]} := by
  unfold twoFactorSet2; rfl

/-- Definitional expansion of `twoFactorSet3`. -/
lemma twoFactorSet3_def : twoFactorSet3 =
    {[letA, letC], [letB, letB], [letB, letC], [letC, letA], [letC, letB]} := by
  unfold twoFactorSet3; rfl

/-- Definitional expansion of `twoFactorSet4`. -/
lemma twoFactorSet4_def : twoFactorSet4 =
    {[letA, letC], [letB, letC], [letC, letA], [letC, letB], [letC, letC]} := by
  unfold twoFactorSet4; rfl

end TwoFactorSets

/-! ### Burrows–Wheeler matrix row head/last characterization -/

section BwtRows

private lemma getElem_zero_le_of_list_le {α : Type*} [LinearOrder α]
    {u v : List α} (hu : 0 < u.length) (hv : 0 < v.length) (huv : u ≤ v) :
    u[0] ≤ v[0] := by
  by_contra hnot
  have hlt : v[0] < u[0] := lt_of_not_ge hnot
  rcases u with _ | ⟨a, u'⟩
  · simp at hu
  · rcases v with _ | ⟨b, v'⟩
    · simp at hv
    · exact (not_lt_of_ge huv) ((List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hlt))

private lemma head_rotate_sort_eq_getElem_lexNormalForm {α : Type*} [LinearOrder α]
    (w : List α) (k : Fin w.length) :
    (w.rotate (Tuple.sort (fun i : Fin w.length ↦ w.rotate i) k))[0]'(by
      simp [List.length_rotate, k.pos]) =
      w.lexNormalForm[k.val]'(by simp [w.length_lexNormalForm]) := by
  let rot : Fin w.length → List α := fun i ↦ w.rotate i
  let σ : Equiv.Perm (Fin w.length) := Tuple.sort rot
  let F : List α := List.ofFn fun j : Fin w.length ↦
    (rot (σ j))[0]'(by simp [rot, List.length_rotate, j.pos])
  have hF_perm : F.Perm w := by
    have hfun :
        (fun j : Fin w.length ↦ (rot (σ j))[0]'(by simp [rot, List.length_rotate, j.pos])) =
          w.get ∘ σ := by
      ext1 j
      simp only [Function.comp_apply, rot, List.getElem_rotate, Nat.zero_add,
        Nat.mod_eq_of_lt (σ j).isLt, List.get_eq_getElem]
    rw [show F = List.ofFn (fun j : Fin w.length ↦
        (rot (σ j))[0]'(by simp [rot, List.length_rotate, j.pos])) from rfl, hfun]
    simpa only [List.ofFn_get] using σ.ofFn_comp_perm w.get
  have hF_sorted : F.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_get]
    intro a b hab
    let a0 : Fin w.length := ⟨a.val, by simpa [F] using a.isLt⟩
    let b0 : Fin w.length := ⟨b.val, by simpa [F] using b.isLt⟩
    have hmono : rot (σ a0) ≤ rot (σ b0) := Tuple.monotone_sort rot hab.le
    simpa [F, a0, b0] using getElem_zero_le_of_list_le
      (by simp [rot, List.length_rotate, a0.pos])
      (by simp [rot, List.length_rotate, b0.pos]) hmono
  have hF_eq : F = w.lexNormalForm :=
    (hF_perm.trans w.perm_lexNormalForm.symm).eq_of_pairwise' hF_sorted w.pairwise_le_lexNormalForm
  have hget := congrArg (fun l : List α ↦ l[k.val]?) hF_eq
  rw [List.getElem?_eq_getElem (by simp [F]), List.getElem?_eq_getElem (by simp)] at hget
  simpa [F, rot, σ] using Option.some.inj hget

private lemma getLast_rotate_sort_eq_getElem_reverse_lexNormalForm {α : Type*} [LinearOrder α]
    (w : List α) (hw : w.IsPerfectlyClustering) (k : Fin w.length) :
    (w.rotate (Tuple.sort (fun i : Fin w.length ↦ w.rotate i) k)).getLast
      (by simp [List.ne_nil_of_length_pos k.pos]) =
      w.lexNormalForm.reverse[k.val]'(by simp [w.length_lexNormalForm]) := by
  have hbw : w.burrowsWheeler = w.lexNormalForm.reverse :=
    List.isPerfectlyClustering_iff_burrowsWheeler_eq_reverse_lexNormalForm.mp hw
  have heq :
      (List.ofFn fun j : Fin w.length ↦
        (w.rotate (Tuple.sort (fun i : Fin w.length ↦ w.rotate i) j)).getLast
          (by simp [List.ne_nil_of_length_pos j.pos])) = w.lexNormalForm.reverse := by
    rw [← w.burrowsWheeler_eq_ofFn_sort, hbw]
  have hget := congrArg (fun l : List α ↦ l[k.val]?) heq
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
  simpa using Option.some.inj hget

private lemma getElem_two_replicate {α : Type*} (a b : α) (n0 n1 k : ℕ) (hk : k < n0 + n1) :
    (List.replicate n0 a ++ List.replicate n1 b)[k]'(by simp; omega) =
      if k < n0 then a else b := by
  by_cases h0 : k < n0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), List.getElem_append_left (by simp [h0]),
      List.getElem_replicate]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
      List.getElem_append_right (by simp; omega), List.getElem_replicate]

private lemma getElem_three_replicate {α : Type*} (a b c : α) (n0 n1 n2 k : ℕ)
    (hk : k < n0 + n1 + n2) :
    (List.replicate n0 a ++ List.replicate n1 b ++ List.replicate n2 c)[k]'(by simp; omega) =
      if k < n0 then a else if k < n0 + n1 then b else c := by
  by_cases h01 : k < n0 + n1
  · rw [List.getElem_append_left (by simp [h01]), getElem_two_replicate a b n0 n1 k h01]
    by_cases h0 : k < n0 <;> simp [h0, h01]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    have h0 : ¬ k < n0 := by omega
    simp [h0, h01]

private lemma lexNormalForm_fin3 (w : List (Fin 3)) :
    w.lexNormalForm =
      List.replicate (w.count 0) (0 : Fin 3) ++
        List.replicate (w.count 1) 1 ++ List.replicate (w.count 2) 2 := by
  let L : List (Fin 3) :=
    List.replicate (w.count 0) (0 : Fin 3) ++
      List.replicate (w.count 1) 1 ++ List.replicate (w.count 2) 2
  have hL_perm : L.Perm w := by
    rw [List.perm_iff_count]; intro z; fin_cases z <;> simp [L, List.count_replicate]
  have hL_sorted : L.Pairwise (· ≤ ·) := by
    simp only [L, List.pairwise_append, List.pairwise_replicate]
    refine ⟨⟨Or.inr le_rfl, Or.inr le_rfl, fun a ha b hb ↦ ?_⟩, Or.inr le_rfl, fun a ha b hb ↦ ?_⟩
    · simp only [List.mem_replicate] at ha hb; rw [ha.2, hb.2]; decide
    · simp only [List.mem_append, List.mem_replicate] at ha hb
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rw [hb.2] <;> decide
  exact (w.perm_lexNormalForm.trans hL_perm.symm).eq_of_pairwise'
    w.pairwise_le_lexNormalForm hL_sorted

private lemma reverse_lexNormalForm_fin3 (w : List (Fin 3)) :
    w.lexNormalForm.reverse =
      List.replicate (w.count 2) (2 : Fin 3) ++
        List.replicate (w.count 1) 1 ++ List.replicate (w.count 0) 0 := by
  rw [lexNormalForm_fin3 w]; simp [List.reverse_append, List.append_assoc]

private lemma length_fin3_eq_counts (w : List (Fin 3)) :
    w.length = w.count 0 + w.count 1 + w.count 2 := by
  simpa [List.length_lexNormalForm, List.length_append, List.length_replicate,
    Nat.add_assoc] using congrArg List.length (lexNormalForm_fin3 w)

private lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ}
    {h1 : k < l₁.length} {h2 : k < l₂.length} : l₁[k]'h1 = l₂[k]'h2 := by
  subst h; rfl

private lemma lexNormalForm_fin3_getElem (w : List (Fin 3)) {k : ℕ} (hk : k < w.length) :
    w.lexNormalForm[k]'(by simp [hk]) =
      if k < w.count 0 then 0 else if k < w.count 0 + w.count 1 then 1 else 2 := by
  have hlen := length_fin3_eq_counts w
  rw [getElem_congr_list (lexNormalForm_fin3 w) (h2 := by simp; omega)]
  exact getElem_three_replicate (0 : Fin 3) 1 2 (w.count 0) (w.count 1) (w.count 2) k (by omega)

private lemma reverse_lexNormalForm_fin3_getElem (w : List (Fin 3)) {k : ℕ} (hk : k < w.length) :
    w.lexNormalForm.reverse[k]'(by simp [hk]) =
      if k < w.count 2 then 2 else if k < w.count 2 + w.count 1 then 1 else 0 := by
  have hlen := length_fin3_eq_counts w
  rw [getElem_congr_list (reverse_lexNormalForm_fin3 w) (h2 := by simp; omega)]
  exact getElem_three_replicate (2 : Fin 3) 1 0 (w.count 2) (w.count 1) (w.count 0) k (by omega)

end BwtRows

/-! ### Lemma `\ref{2-factors}` (`[PS2008]`) -/

section TwoFactorLemma

/-- Cyclic version of Lemma `\ref{2-factors}` (`[PS2008]`): for every ternary perfectly clustering
word `w`, all cyclic adjacent pairs `[r.getLast, r.head]` over rotations `r` of `w` lie uniformly
in one of `twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, or `twoFactorSet4`. -/
theorem cyclic_twoFactor_subset_of_isPerfectlyClustering
    (w : List (Fin 3)) (hw : w.IsPerfectlyClustering) :
    (∀ i : Fin w.length,
      [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] ∈ twoFactorSet1) ∨
    (∀ i : Fin w.length,
      [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] ∈ twoFactorSet2) ∨
    (∀ i : Fin w.length,
      [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] ∈ twoFactorSet3) ∨
    (∀ i : Fin w.length,
      [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] ∈ twoFactorSet4) := by
  let rot : Fin w.length → List (Fin 3) := fun i ↦ w.rotate i
  let σ : Equiv.Perm (Fin w.length) := Tuple.sort rot
  have hpair : ∀ i : Fin w.length,
      [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] =
        [if (σ.symm i).val < w.count 2 then 2
          else if (σ.symm i).val < w.count 2 + w.count 1 then 1 else 0,
         if (σ.symm i).val < w.count 0 then 0
          else if (σ.symm i).val < w.count 0 + w.count 1 then 1 else 2] := by
    intro i
    have hlast := getLast_rotate_sort_eq_getElem_reverse_lexNormalForm w hw (σ.symm i)
    have hhead := head_rotate_sort_eq_getElem_lexNormalForm w (σ.symm i)
    rw [List.head_eq_getElem_zero]
    simp only [σ, rot, σ.apply_symm_apply i] at hlast hhead
    rw [hlast, hhead, reverse_lexNormalForm_fin3_getElem w (σ.symm i).isLt,
      lexNormalForm_fin3_getElem w (σ.symm i).isLt]
  set n0 := w.count 0; set n1 := w.count 1; set n2 := w.count 2
  by_cases h02 : n2 ≤ n0
  · by_cases h012 : n0 ≤ n1 + n2
    · exact Or.inl fun i ↦ by rw [hpair i]; split_ifs <;> first | omega | decide
    · exact Or.inr (Or.inl fun i ↦ by rw [hpair i]; split_ifs <;> first | omega | decide)
  · by_cases h201 : n2 ≤ n0 + n1
    · exact Or.inr (Or.inr (Or.inl fun i ↦ by rw [hpair i]; split_ifs <;> first | omega | decide))
    · exact Or.inr (Or.inr (Or.inr fun i ↦ by rw [hpair i]; split_ifs <;> first | omega | decide))

private lemma rotate_of_infix_pair {α : Type*} {w : List α} {x y : α} (h : [x, y] <:+: w) :
    ∃ i : Fin w.length,
      (w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]) = x ∧
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos]) = y := by
  rcases h with ⟨s, t, rfl⟩
  let i : Fin (s ++ [x, y] ++ t).length := ⟨s.length + 1, by simp⟩
  have hrot : (s ++ [x, y] ++ t).rotate (s.length + 1) = y :: (t ++ s ++ [x]) := by
    have hsplit : s ++ [x, y] ++ t = (s ++ [x]) ++ (y :: t) := by simp [List.append_assoc]
    rw [hsplit, ← show (s ++ [x]).length = s.length + 1 by simp, List.rotate_append_length_eq]
    simp [List.append_assoc]
  refine ⟨i, ?_, ?_⟩
  · simp only [i, hrot]
    have hlast : y :: (t ++ s ++ [x]) = (y :: (t ++ s)) ++ [x] := by simp [List.append_assoc]
    simp only [hlast, List.getLast_append_singleton]
  · simp only [i, hrot, List.head_cons]

private lemma factK_two_subset_of_cyclic {w : List (Fin 3)} {S : Finset (List (Fin 3))}
    (hcyc : ∀ i : Fin w.length,
      [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
        (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] ∈ S) :
    factK 2 w ⊆ S := by
  intro u hu
  rcases mem_factK_iff.mp hu with ⟨hinf, hlen⟩
  rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
  obtain ⟨i, hlast, hhead⟩ := rotate_of_infix_pair hinf
  simpa [hlast, hhead] using hcyc i

/-- Lemma `\ref{2-factors}` (`[PS2008]`): for any ternary perfectly clustering word `w`,
`factK 2 w` is a subset of one of `twoFactorSet1`, `twoFactorSet2`, `twoFactorSet3`, or
`twoFactorSet4`. -/
theorem factK_two_subset_of_isPerfectlyClustering (w : List (Fin 3))
    (hw : w.IsPerfectlyClustering) :
    factK 2 w ⊆ twoFactorSet1 ∨ factK 2 w ⊆ twoFactorSet2 ∨
      factK 2 w ⊆ twoFactorSet3 ∨ factK 2 w ⊆ twoFactorSet4 := by
  rcases cyclic_twoFactor_subset_of_isPerfectlyClustering w hw with h | h | h | h
  · exact Or.inl (factK_two_subset_of_cyclic h)
  · exact Or.inr (Or.inl (factK_two_subset_of_cyclic h))
  · exact Or.inr (Or.inr (Or.inl (factK_two_subset_of_cyclic h)))
  · exact Or.inr (Or.inr (Or.inr (factK_two_subset_of_cyclic h)))

/-- Strengthened cyclic form of Lemma `\ref{2-factors}` for nonempty words, including the boundary
wrap-around pair `[w.getLast hw_ne, w.head hw_ne]`. -/
theorem cyclic_factK_two_subset_of_isPerfectlyClustering {w : List (Fin 3)} (hw_ne : w ≠ [])
    (hw : w.IsPerfectlyClustering) :
    insert [w.getLast hw_ne, w.head hw_ne] (factK 2 w) ⊆ twoFactorSet1 ∨
    insert [w.getLast hw_ne, w.head hw_ne] (factK 2 w) ⊆ twoFactorSet2 ∨
    insert [w.getLast hw_ne, w.head hw_ne] (factK 2 w) ⊆ twoFactorSet3 ∨
    insert [w.getLast hw_ne, w.head hw_ne] (factK 2 w) ⊆ twoFactorSet4 := by
  let i0 : Fin w.length := ⟨0, List.length_pos_of_ne_nil hw_ne⟩
  have wrap_mem : ∀ {S : Finset (List (Fin 3))},
      (∀ i : Fin w.length,
        [(w.rotate i).getLast (by simp [List.ne_nil_of_length_pos i.pos]),
          (w.rotate i).head (by simp [List.ne_nil_of_length_pos i.pos])] ∈ S) →
      insert [w.getLast hw_ne, w.head hw_ne] (factK 2 w) ⊆ S := by
    intro S hcyc
    exact Finset.insert_subset_iff.mpr
      ⟨by simpa [i0] using hcyc i0, factK_two_subset_of_cyclic hcyc⟩
  rcases cyclic_twoFactor_subset_of_isPerfectlyClustering w hw with h | h | h | h
  · exact Or.inl (wrap_mem h)
  · exact Or.inr (Or.inl (wrap_mem h))
  · exact Or.inr (Or.inr (Or.inl (wrap_mem h)))
  · exact Or.inr (Or.inr (Or.inr (wrap_mem h)))

/-- If `factK 2 w` contains a subset `S` not contained in any of `twoFactorSet1..4`, then `w` is
not perfectly clustering. -/
theorem not_isPerfectlyClustering_of_twoFactors {w : List (Fin 3)} {S : Finset (List (Fin 3))}
    (hsub : S ⊆ factK 2 w)
    (h1 : ¬ S ⊆ twoFactorSet1) (h2 : ¬ S ⊆ twoFactorSet2)
    (h3 : ¬ S ⊆ twoFactorSet3) (h4 : ¬ S ⊆ twoFactorSet4) :
    ¬ w.IsPerfectlyClustering := by
  intro hw
  rcases factK_two_subset_of_isPerfectlyClustering w hw with hf | hf | hf | hf
  · exact h1 (hsub.trans hf)
  · exact h2 (hsub.trans hf)
  · exact h3 (hsub.trans hf)
  · exact h4 (hsub.trans hf)

/-- Key separation witness from Proposition `$P_1 \neq P_2$`: for any `u : List (Fin 3)`, the word
`a · bcb · b · u · c` contains `{ab, bc, cb, bb}` as length-`2` factors and therefore is not
perfectly clustering. -/
theorem not_isPerfectlyClustering_bcb_prefix (u : List (Fin 3)) :
    ¬ ([letA] ++ [letB, letC, letB] ++ [letB] ++ u ++ [letC]).IsPerfectlyClustering := by
  set w := [letA] ++ [letB, letC, letB] ++ [letB] ++ u ++ [letC]
  let S : Finset (List (Fin 3)) := {[letA, letB], [letB, letC], [letC, letB], [letB, letB]}
  have hab : [letA, letB] <:+: w :=
    ⟨[], [letC, letB, letB] ++ u ++ [letC], by simp [w, List.append_assoc]⟩
  have hbc : [letB, letC] <:+: w :=
    ⟨[letA], [letB, letB] ++ u ++ [letC], by simp [w, List.append_assoc]⟩
  have hcb : [letC, letB] <:+: w :=
    ⟨[letA, letB], [letB] ++ u ++ [letC], by simp [w, List.append_assoc]⟩
  have hbb : [letB, letB] <:+: w :=
    ⟨[letA, letB, letC], u ++ [letC], by simp [w, List.append_assoc]⟩
  have hsub : S ⊆ factK 2 w := by
    intro f hf
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact mem_factK_iff.mpr ⟨hab, rfl⟩
    · exact mem_factK_iff.mpr ⟨hbc, rfl⟩
    · exact mem_factK_iff.mpr ⟨hcb, rfl⟩
    · exact mem_factK_iff.mpr ⟨hbb, rfl⟩
  exact not_isPerfectlyClustering_of_twoFactors hsub (by decide) (by decide) (by decide) (by decide)

end TwoFactorLemma

/-! ### Binary `[MRS2003]` structural theorem -/

section BinaryStructure

private lemma lex_append_left {α : Type*} [LT α] (p : List α) {l₁ l₂ : List α}
    (h : List.Lex (· < ·) l₁ l₂) : List.Lex (· < ·) (p ++ l₁) (p ++ l₂) := by
  induction p with
  | nil => simpa using h
  | cons a p' ih => exact List.Lex.cons ih

private lemma isLyndon_starts_with_min {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y)
    {w : List α} (hα : ∀ z ∈ w, z = x ∨ z = y) (hx : x ∈ w) (hw : w.IsLyndon) :
    ∃ t, w = x :: t := by
  rcases w with _ | ⟨a, t⟩
  · exact absurd rfl hw.ne_nil
  · rcases hα a List.mem_cons_self with hax | hay
    · exact ⟨t, by rw [hax]⟩
    · rw [hay] at hx
      rcases List.mem_cons.mp hx with hxy' | hxt
      · exact absurd hxy' hxy.ne
      · exact absurd (hay ▸ hw.head_le_of_mem hxt) (not_le_of_gt hxy)

private lemma exists_replicate_cons_of_mem {α : Type*} {x y : α} :
    ∀ s : List α, (∀ z ∈ s, z = x ∨ z = y) → y ∈ s →
      ∃ k r, s = List.replicate k x ++ y :: r
  | [], _, hy => by simp at hy
  | a :: s, hα, hy => by
    by_cases hay : a = y
    · subst hay; exact ⟨0, s, rfl⟩
    · have hax : a = x := (hα a List.mem_cons_self).resolve_right hay
      subst hax
      have hys : y ∈ s := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
      rcases exists_replicate_cons_of_mem s (fun z hz ↦ hα z (List.mem_cons_of_mem _ hz)) hys with
        ⟨k, r, hr⟩
      exact ⟨k + 1, r, by simp [List.replicate_succ, hr]⟩

private lemma isLyndon_ends_with_max {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y)
    {w : List α} (hα : ∀ z ∈ w, z = x ∨ z = y) (hx : x ∈ w) (hy : y ∈ w) (hw : w.IsLyndon) :
    ∃ s, w = s ++ [y] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨s, z, hz⟩
  · exact absurd rfl hw.ne_nil
  · rw [List.concat_eq_append] at hz; subst hz
    rcases hα z (by simp) with hzx | rfl
    · exfalso
      rw [hzx] at hα hx hy hw
      obtain ⟨t, ht⟩ := isLyndon_starts_with_min hxy hα hx hw
      obtain ⟨k, r, hkr⟩ := exists_replicate_cons_of_mem (s ++ [x]) hα hy
      have hk0 : k ≠ 0 := by
        rintro rfl; simp only [List.replicate_zero, List.nil_append] at hkr
        have hhead := congrArg List.head? (ht.symm.trans hkr)
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact hxy.ne hhead
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hr_ne : r ≠ [] := by
        rintro rfl
        have hlast := congrArg List.reverse hkr
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append] at hlast
        exact hxy.ne (List.cons.inj hlast).1
      rcases List.eq_nil_or_concat r with rfl | ⟨r', z', hz'⟩
      · exact absurd rfl hr_ne
      · rw [List.concat_eq_append] at hz'; subst hz'
        have hz'x : x = z' := by
          have hrev := congrArg List.reverse hkr
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.append_assoc] at hrev
          exact (List.cons.inj hrev).1
        rw [← hz'x] at hkr
        have hs_eq : s = List.replicate (k' + 1) x ++ y :: r' := by
          have h1 : s ++ [x] = (List.replicate (k' + 1) x ++ y :: r') ++ [x] := by
            simpa [List.append_assoc] using hkr
          exact List.append_cancel_right h1
        have hlt_lyn : s ++ [x] < [x] ++ s :=
          (List.isLyndon_iff_lt_suffix_append.mp hw).2 s [x] (by rw [hs_eq]; simp) (by simp) rfl
        have hlt_lex : [x] ++ s < s ++ [x] := by
          change List.Lex (· < ·) ([x] ++ s) (s ++ [x])
          rw [hs_eq]
          have h1 : [x] ++ (List.replicate (k' + 1) x ++ y :: r') =
              List.replicate (k' + 1) x ++ (x :: y :: r') := by
            rw [← List.append_assoc, List.singleton_append, ← List.replicate_succ,
              List.replicate_succ', List.append_assoc]
            rfl
          have h2 : (List.replicate (k' + 1) x ++ y :: r') ++ [x] =
              List.replicate (k' + 1) x ++ (y :: (r' ++ [x])) := by simp [List.append_assoc]
          rw [h1, h2]
          exact lex_append_left (List.replicate (k' + 1) x) (List.Lex.rel hxy)
        exact lt_asymm hlt_lyn hlt_lex
    · exact ⟨s, rfl⟩

private lemma isLyndon_two_letter_ends_decomp {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y)
    {w : List α} (hα : ∀ z ∈ w, z = x ∨ z = y) (hx : x ∈ w) (hy : y ∈ w) (hw : w.IsLyndon) :
    ∃ m, w = [x] ++ m ++ [y] := by
  obtain ⟨t, ht⟩ := isLyndon_starts_with_min hxy hα hx hw
  obtain ⟨s, hs⟩ := isLyndon_ends_with_max hxy hα hx hy hw
  rcases s with _ | ⟨a, m⟩
  · simp only [List.nil_append] at hs; rw [hs] at hx
    exact absurd (List.mem_singleton.mp hx) hxy.ne
  · have heq := ht.symm.trans hs
    simp only [List.cons_append, List.cons.injEq] at heq
    exact ⟨m, by rw [hs, heq.1, List.singleton_append, List.cons_append]⟩

private lemma lexNormalForm_two_letter {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y)
    {w : List α} (hα : ∀ z ∈ w, z = x ∨ z = y) :
    w.lexNormalForm = List.replicate (w.count x) x ++ List.replicate (w.count y) y := by
  let L : List α := List.replicate (w.count x) x ++ List.replicate (w.count y) y
  have hL_perm : L.Perm w := by
    rw [List.perm_iff_count]; intro z
    by_cases hzx : z = x
    · subst hzx; simp [L, List.count_replicate, beq_false_of_ne hxy.ne']
    · by_cases hzy : z = y
      · subst hzy; simp [L, List.count_replicate, beq_false_of_ne hxy.ne]
      · have hzw : z ∉ w := fun hz ↦ (hα z hz).elim hzx hzy
        simp [L, List.count_replicate, beq_false_of_ne (Ne.symm hzx),
          beq_false_of_ne (Ne.symm hzy), List.count_eq_zero.mpr hzw]
  have hL_sorted : L.Pairwise (· ≤ ·) := by
    simp only [L, List.pairwise_append, List.pairwise_replicate]
    refine ⟨Or.inr le_rfl, Or.inr le_rfl, fun a ha b hb ↦ ?_⟩
    simp only [List.mem_replicate] at ha hb; rw [ha.2, hb.2]; exact hxy.le
  exact (w.perm_lexNormalForm.trans hL_perm.symm).eq_of_pairwise'
    w.pairwise_le_lexNormalForm hL_sorted

private lemma not_infix_diag_of_count_le {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y)
    {w : List α} (hα : ∀ z ∈ w, z = x ∨ z = y) (hpc : w.IsPerfectlyClustering) :
    (w.count x ≤ w.count y → ¬ ([x, x] <:+: w)) ∧
      (w.count y ≤ w.count x → ¬ ([y, y] <:+: w)) := by
  have hL := lexNormalForm_two_letter hxy hα
  have hLr : w.lexNormalForm.reverse =
      List.replicate (w.count y) y ++ List.replicate (w.count x) x := by
    rw [hL, List.reverse_append, List.reverse_replicate, List.reverse_replicate]
  have hlen : w.length = w.count x + w.count y := by
    simpa [List.length_lexNormalForm, List.length_append, List.length_replicate]
      using congrArg List.length hL
  have extract : ∀ {z : α}, [z, z] <:+: w → ∃ k : Fin w.length,
      (if k.val < w.count x then x else y) = z ∧
        (if k.val < w.count y then y else x) = z := by
    intro z hinf
    obtain ⟨i, hlast, hhead⟩ := rotate_of_infix_pair hinf
    let rot : Fin w.length → List α := fun j ↦ w.rotate j
    let σ : Equiv.Perm (Fin w.length) := Tuple.sort rot
    refine ⟨σ.symm i, ?_, ?_⟩
    · rw [← getElem_two_replicate x y (w.count x) (w.count y) (σ.symm i).val (by omega),
        ← getElem_congr_list hL (h1 := by simp) (h2 := by simp; omega),
        ← head_rotate_sort_eq_getElem_lexNormalForm w (σ.symm i)]
      simpa [σ, rot, σ.apply_symm_apply i, List.head_eq_getElem_zero] using hhead
    · rw [← getElem_two_replicate y x (w.count y) (w.count x) (σ.symm i).val (by omega),
        ← getElem_congr_list hLr (h1 := by simp) (h2 := by simp; omega),
        ← getLast_rotate_sort_eq_getElem_reverse_lexNormalForm w hpc (σ.symm i)]
      simpa [σ, rot, σ.apply_symm_apply i] using hlast
  refine ⟨fun hle hinf ↦ ?_, fun hle hinf ↦ ?_⟩ <;>
    · obtain ⟨k, hkf, hkb⟩ := extract hinf
      split_ifs at hkf hkb <;>
        first | exact absurd hkf hxy.ne | exact absurd hkf hxy.ne' |
          exact absurd hkb hxy.ne | exact absurd hkb hxy.ne' | omega

private lemma exists_justinLeft_of_not_yy {α : Type*} [DecidableEq α] {x y : α} (hne : x ≠ y) :
    ∀ n : ℕ, ∀ w : List α, w.length ≤ n → (∀ z ∈ w, z = x ∨ z = y) →
      (w = [] ∨ ∃ t, w = x :: t) → ¬ ([y, y] <:+: w) →
        ∃ u : List α, (∀ z ∈ u, z = x ∨ z = y) ∧ w = List.justinLeft x u
  | 0, w, hlen, _, _, _ => by
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨[], by simp, by rw [hw, List.justinLeft_nil]⟩
  | n + 1, w, hlen, hα, hstart, hnoyy => by
    rcases w with _ | ⟨a, t⟩
    · exact ⟨[], by simp, (List.justinLeft_nil x).symm⟩
    · obtain ⟨t0, ht0⟩ := hstart.resolve_left (List.cons_ne_nil a t)
      rcases List.cons.inj ht0 with ⟨rfl, rfl⟩
      have ht_α : ∀ z ∈ t, z = a ∨ z = y := fun z hz ↦ hα z (List.mem_cons_of_mem _ hz)
      have ht_noyy : ¬ ([y, y] <:+: t) := fun h ↦
        hnoyy (h.trans (List.suffix_cons a t).isInfix)
      rcases t with _ | ⟨b, t'⟩
      · exact ⟨[a], fun z hz ↦ by simp only [List.mem_singleton] at hz; exact Or.inl hz,
          by simp⟩
      · rcases ht_α b List.mem_cons_self with hba | hby
        · rw [hba] at ht_α ht_noyy ⊢
          obtain ⟨u', hu'_α, hu'_eq⟩ := exists_justinLeft_of_not_yy hne n (a :: t')
            (by simp only [List.length_cons] at hlen ⊢; omega) ht_α (Or.inr ⟨t', rfl⟩) ht_noyy
          refine ⟨a :: u', fun z hz ↦ (List.mem_cons.mp hz).elim Or.inl (hu'_α z), ?_⟩
          rw [List.justinLeft_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← hu'_eq]; rfl
        · rw [hby] at ht_α ht_noyy ⊢
          rcases t' with _ | ⟨c, t''⟩
          · exact ⟨[y], fun z hz ↦ by simp only [List.mem_singleton] at hz; exact Or.inr hz,
              by simp [hne.symm]⟩
          · have hcy : c ≠ y := fun h ↦ hnoyy ⟨[a], t'', by simp [hby, h]⟩
            have hc : c = a :=
              (ht_α c (List.mem_cons_of_mem _ List.mem_cons_self)).resolve_right hcy
            rw [hc] at ht_α ⊢
            have ht'_α : ∀ z ∈ a :: t'', z = a ∨ z = y := fun z hz ↦
              ht_α z (List.mem_cons_of_mem _ hz)
            have ht'_noyy : ¬ ([y, y] <:+: a :: t'') := fun h ↦
              ht_noyy (hc ▸ h.trans (List.suffix_cons y (a :: t'')).isInfix)
            obtain ⟨u', hu'_α, hu'_eq⟩ := exists_justinLeft_of_not_yy hne n (a :: t'')
              (by simp only [List.length_cons] at hlen ⊢; omega)
              ht'_α (Or.inr ⟨t'', rfl⟩) ht'_noyy
            refine ⟨y :: u', fun z hz ↦ (List.mem_cons.mp hz).elim Or.inr (hu'_α z), ?_⟩
            rw [List.justinLeft_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), ← hu'_eq]
            rfl

private lemma exists_justinRight_of_not_xx {α : Type*} [DecidableEq α] {x y : α} (hne : x ≠ y)
    (w : List α) (hα : ∀ z ∈ w, z = x ∨ z = y)
    (hend : w = [] ∨ ∃ s, w = s ++ [y]) (hnoxx : ¬ ([x, x] <:+: w)) :
    ∃ u : List α, (∀ z ∈ u, z = x ∨ z = y) ∧ w = List.justinRight y u := by
  have hrev_α : ∀ z ∈ w.reverse, z = y ∨ z = x := fun z hz ↦
    (hα z (List.mem_reverse.mp hz)).symm
  have hrev_start : w.reverse = [] ∨ ∃ t, w.reverse = y :: t := by
    rcases hend with rfl | ⟨s, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨s.reverse, by simp only [List.reverse_append, List.reverse_singleton,
        List.singleton_append]⟩
  have hrev_noxx : ¬ ([x, x] <:+: w.reverse) := fun h ↦
    hnoxx (List.reverse_infix.mp (by simpa only [List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append] using h))
  obtain ⟨u', hu'_α, hu'_eq⟩ := exists_justinLeft_of_not_yy hne.symm w.reverse.length w.reverse
    le_rfl hrev_α hrev_start hrev_noxx
  refine ⟨u'.reverse, fun z hz ↦ (hu'_α z (List.mem_reverse.mp hz)).symm, ?_⟩
  apply List.reverse_injective
  rw [List.justinRight_reverse, List.reverse_reverse, hu'_eq]

private lemma justinLeft_head_ne_nil {α : Type*} [DecidableEq α] (x : α) {w : List α}
    (hw : w ≠ []) : ∃ t, List.justinLeft x w = x :: t := by
  rcases w with _ | ⟨y, v⟩
  · exact absurd rfl hw
  · rw [List.justinLeft_cons]; split_ifs
    · exact ⟨List.justinLeft x v, rfl⟩
    · exact ⟨y :: List.justinLeft x v, rfl⟩

private lemma justinLeft_lt_of_bound {α : Type*} [LinearOrder α] {x : α} (hside : Bool) :
    ∀ {u₁ u₂ : List α},
      (∀ z ∈ u₁, if hside then x ≤ z else z ≤ x) →
      (∀ z ∈ u₂, if hside then x ≤ z else z ≤ x) →
      u₁.length = u₂.length → u₁.Perm u₂ → u₁ < u₂ →
        List.justinLeft x u₁ < List.justinLeft x u₂
  | [], [], _, _, _, _, hlt => by simp at hlt
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | a :: t₁, b :: t₂, h1, h2, hlen, hperm, hlt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ht1 : ∀ z ∈ t₁, if hside then x ≤ z else z ≤ x :=
      fun z hz ↦ h1 z (List.mem_cons_of_mem _ hz)
    have ht2 : ∀ z ∈ t₂, if hside then x ≤ z else z ≤ x :=
      fun z hz ↦ h2 z (List.mem_cons_of_mem _ hz)
    rcases lt_trichotomy a b with hab | rfl | hba
    · change List.Lex (· < ·) (List.justinLeft x (a :: t₁)) (List.justinLeft x (b :: t₂))
      cases hside
      · have hax : a < x := lt_of_lt_of_le hab (h2 b List.mem_cons_self)
        rw [List.justinLeft_cons, List.justinLeft_cons,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hax.ne)]
        split_ifs with hbx
        · have ht2_ne : t₂ ≠ [] := fun hnil ↦ by
            subst hnil; have := List.eq_nil_of_length_eq_zero hlen; subst this
            exact hab.ne (List.mem_singleton.mp (hperm.subset List.mem_cons_self))
          obtain ⟨s, hs⟩ := justinLeft_head_ne_nil x ht2_ne
          rw [hs, List.singleton_append, List.cons_append, List.singleton_append]
          exact List.Lex.cons (List.Lex.rel hax)
        · exact List.Lex.cons (List.Lex.rel hab)
      · have hxb : x < b := lt_of_le_of_lt (h1 a List.mem_cons_self) hab
        rw [List.justinLeft_cons, List.justinLeft_cons,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxb.ne')]
        split_ifs with hax
        · have ht1_ne : t₁ ≠ [] := fun hnil ↦ by
            subst hnil; have := List.eq_nil_of_length_eq_zero hlen.symm; subst this
            exact hab.ne (List.mem_singleton.mp (hperm.subset List.mem_cons_self))
          obtain ⟨s, hs⟩ := justinLeft_head_ne_nil x ht1_ne
          rw [hs, List.singleton_append, List.cons_append, List.singleton_append]
          exact List.Lex.cons (List.Lex.rel hxb)
        · exact List.Lex.cons (List.Lex.rel hab)
    · have hlt_tail : t₁ < t₂ := by
        change List.Lex (· < ·) t₁ t₂
        cases (show List.Lex (· < ·) (a :: t₁) (a :: t₂) from hlt) with
        | rel h => exact absurd h (lt_irrefl a)
        | cons ht => exact ht
      have ih := justinLeft_lt_of_bound hside ht1 ht2 hlen ((List.perm_cons a).mp hperm) hlt_tail
      change List.Lex (· < ·) (List.justinLeft x (a :: t₁)) (List.justinLeft x (a :: t₂))
      rw [List.justinLeft_cons, List.justinLeft_cons]
      exact lex_append_left _ ih
    · exfalso
      cases (show List.Lex (· < ·) (a :: t₁) (b :: t₂) from hlt) with
      | rel h => exact lt_asymm h hba
      | cons _ => exact lt_irrefl a hba

private lemma justinRight_lt_of_max {α : Type*} [LinearOrder α] {y : α} :
    ∀ {u₁ u₂ : List α}, (∀ z ∈ u₁, z ≤ y) → (∀ z ∈ u₂, z ≤ y) → u₁ < u₂ →
      List.justinRight y u₁ < List.justinRight y u₂
  | [], [], _, _, hlt => by simp at hlt
  | [], b :: t₂, _, _, _ => by
    change List.Lex (· < ·) (List.justinRight y []) (List.justinRight y (b :: t₂))
    rw [List.justinRight_nil]
    rcases hne : List.justinRight y (b :: t₂) with _ | ⟨c, s⟩
    · exact absurd hne (List.justinRight_eq_nil_iff.not.mpr (List.cons_ne_nil b t₂))
    · exact List.Lex.nil
  | _ :: _, [], _, _, hlt => by simp at hlt
  | a :: t₁, b :: t₂, h1, h2, hlt => by
    have ht1 : ∀ z ∈ t₁, z ≤ y := fun z hz ↦ h1 z (List.mem_cons_of_mem _ hz)
    have ht2 : ∀ z ∈ t₂, z ≤ y := fun z hz ↦ h2 z (List.mem_cons_of_mem _ hz)
    rcases lt_trichotomy a b with hab | rfl | hba
    · change List.Lex (· < ·) (List.justinRight y (a :: t₁)) (List.justinRight y (b :: t₂))
      have hay : a < y := lt_of_lt_of_le hab (h2 b List.mem_cons_self)
      rw [List.justinRight_cons, List.justinRight_cons,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hay.ne)]
      split_ifs with hby
      · exact List.Lex.rel (hby ▸ hab)
      · exact List.Lex.rel hab
    · have hlt_tail : t₁ < t₂ := by
        change List.Lex (· < ·) t₁ t₂
        cases (show List.Lex (· < ·) (a :: t₁) (a :: t₂) from hlt) with
        | rel h => exact absurd h (lt_irrefl a)
        | cons ht => exact ht
      have ih := justinRight_lt_of_max ht1 ht2 hlt_tail
      change List.Lex (· < ·) (List.justinRight y (a :: t₁)) (List.justinRight y (a :: t₂))
      rw [List.justinRight_cons, List.justinRight_cons]
      exact lex_append_left _ ih
    · exfalso
      cases (show List.Lex (· < ·) (a :: t₁) (b :: t₂) from hlt) with
      | rel h => exact lt_asymm h hba
      | cons _ => exact lt_irrefl a hba

private lemma isLyndon_of_justinLeft_min {α : Type*} [LinearOrder α] {x : α} {u : List α}
    (hu : ∀ z ∈ u, x ≤ z) (h : (List.justinLeft x u).IsLyndon) : u.IsLyndon := by
  rw [List.isLyndon_iff_lt_suffix_append]
  refine ⟨fun hnil ↦ h.ne_nil (by rw [hnil, List.justinLeft_nil]), fun a b ha hb hab ↦ ?_⟩
  by_contra hnot
  have hle : b ++ a ≤ a ++ b := by rw [← hab]; exact le_of_not_gt hnot
  have hlyn := (List.isLyndon_iff_lt_suffix_append.mp h).2 (List.justinLeft x a)
    (List.justinLeft x b) (List.justinLeft_eq_nil_iff.not.mpr ha)
    (List.justinLeft_eq_nil_iff.not.mpr hb) (by rw [hab, List.justinLeft_append])
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hα1 : ∀ z ∈ b ++ a, x ≤ z := fun z hz ↦
      hu z (by rw [hab]; simp only [List.mem_append] at hz ⊢; exact hz.symm)
    have hlt' := justinLeft_lt_of_bound true hα1 (fun z hz ↦ hu z (hab ▸ hz))
      (by simp [Nat.add_comm]) List.perm_append_comm hlt
    rw [List.justinLeft_append, List.justinLeft_append] at hlt'
    rw [hab, List.justinLeft_append] at hlyn
    exact lt_asymm hlyn hlt'
  · have heq' : List.justinLeft x b ++ List.justinLeft x a =
        List.justinLeft x a ++ List.justinLeft x b := by
      rw [← List.justinLeft_append, ← List.justinLeft_append, heq]
    rw [hab, List.justinLeft_append, ← heq'] at hlyn
    exact lt_irrefl _ hlyn

private lemma isLyndon_of_justinRight_max {α : Type*} [LinearOrder α] {y : α} {u : List α}
    (hu : ∀ z ∈ u, z ≤ y) (h : (List.justinRight y u).IsLyndon) : u.IsLyndon := by
  rw [List.isLyndon_iff_lt_suffix_append]
  refine ⟨fun hnil ↦ h.ne_nil (by rw [hnil, List.justinRight_nil]), fun a b ha hb hab ↦ ?_⟩
  by_contra hnot
  have hle : b ++ a ≤ a ++ b := by rw [← hab]; exact le_of_not_gt hnot
  have hlyn := (List.isLyndon_iff_lt_suffix_append.mp h).2 (List.justinRight y a)
    (List.justinRight y b) (List.justinRight_eq_nil_iff.not.mpr ha)
    (List.justinRight_eq_nil_iff.not.mpr hb) (by rw [hab, List.justinRight_append])
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hα1 : ∀ z ∈ b ++ a, z ≤ y := fun z hz ↦
      hu z (by rw [hab]; simp only [List.mem_append] at hz ⊢; exact hz.symm)
    have hlt' := justinRight_lt_of_max hα1 (fun z hz ↦ hu z (hab ▸ hz)) hlt
    rw [List.justinRight_append, List.justinRight_append] at hlt'
    rw [hab, List.justinRight_append] at hlyn
    exact lt_asymm hlyn hlt'
  · have heq' : List.justinRight y b ++ List.justinRight y a =
        List.justinRight y a ++ List.justinRight y b := by
      rw [← List.justinRight_append, ← List.justinRight_append, heq]
    rw [hab, List.justinRight_append, ← heq'] at hlyn
    exact lt_irrefl _ hlyn

private lemma getLast_justinLeft {α : Type*} [DecidableEq α] (x : α) {v : List α} (hv : v ≠ []) :
    (List.justinLeft x v).getLast (List.justinLeft_eq_nil_iff.not.mpr hv) = v.getLast hv := by
  rcases List.eq_nil_or_concat v with rfl | ⟨s, a, h⟩
  · exact absurd rfl hv
  · rw [List.concat_eq_append] at h; subst h
    simp only [List.justinLeft_append, List.justinLeft_singleton, List.getLast_append_singleton]
    split_ifs with hax
    · subst hax; simp
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x [a])]; rfl

private lemma getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h1 : l₁ ≠ [])
    (h2 : l₂ ≠ []) : l₁.getLast h1 = l₂.getLast h2 := by
  subst h; rfl

private lemma isPerfectlyClustering_of_justinLeft_forall {α : Type*} [LinearOrder α]
    {z : α} {u : List α}
    (hmono : ∀ i j : Fin u.length, u.rotate i < u.rotate j →
      List.justinLeft z (u.rotate i) < List.justinLeft z (u.rotate j))
    (hpc : (List.justinLeft z u).IsPerfectlyClustering) :
    u.IsPerfectlyClustering := by
  rw [List.isPerfectlyClustering_iff_forall_rotate_lt]
  intro i j hij
  have hne_u : u ≠ [] := List.ne_nil_of_length_pos i.pos
  have hne_ju : List.justinLeft z u ≠ [] := List.justinLeft_eq_nil_iff.not.mpr hne_u
  have rot_mem : ∀ k : Fin u.length, ∃ k' : Fin (List.justinLeft z u).length,
      (List.justinLeft z u).rotate k' = List.justinLeft z (u.rotate k) := by
    intro k
    have hrot : (List.justinLeft z u).IsRotated (List.justinLeft z (u.rotate k)) := by
      rw [List.isRotated_iff_exists_append]
      exact ⟨List.justinLeft z (u.take k), List.justinLeft z (u.drop k),
        by rw [← List.justinLeft_append, List.take_append_drop],
        by rw [← List.justinLeft_append, List.rotate_eq_drop_append_take k.isLt.le]⟩
    rcases hrot with ⟨n, hn⟩
    exact ⟨⟨n % (List.justinLeft z u).length, Nat.mod_lt n (List.length_pos_of_ne_nil hne_ju)⟩,
      by rw [List.rotate_mod, hn]⟩
  obtain ⟨i', hi'⟩ := rot_mem i
  obtain ⟨j', hj'⟩ := rot_mem j
  have hlast_le := (List.isPerfectlyClustering_iff_forall_rotate_lt.mp hpc) i' j'
    (by rw [hi', hj']; exact hmono i j hij)
  have hi_ne : u.rotate i ≠ [] := List.rotate_eq_nil_iff.not.mpr hne_u
  have hj_ne : u.rotate j ≠ [] := List.rotate_eq_nil_iff.not.mpr hne_u
  have hli := getLast_justinLeft z hi_ne
  have hlj := getLast_justinLeft z hj_ne
  have hi_eq := getLast_eq_of_eq hi' (List.rotate_eq_nil_iff.not.mpr hne_ju)
    (List.justinLeft_eq_nil_iff.not.mpr hi_ne)
  have hj_eq := getLast_eq_of_eq hj' (List.rotate_eq_nil_iff.not.mpr hne_ju)
    (List.justinLeft_eq_nil_iff.not.mpr hj_ne)
  rw [← hli, ← hlj, ← hi_eq, ← hj_eq]
  exact hlast_le

private lemma isPerfectlyClustering_of_justinLeft_bound {α : Type*} [LinearOrder α]
    (hside : Bool) {z : α} {u : List α} (hu : ∀ a ∈ u, if hside then z ≤ a else a ≤ z)
    (hpc : (List.justinLeft z u).IsPerfectlyClustering) : u.IsPerfectlyClustering := by
  refine isPerfectlyClustering_of_justinLeft_forall (fun i j hij ↦ ?_) hpc
  exact justinLeft_lt_of_bound hside
    (fun a ha ↦ hu a ((u.rotate_perm i).subset ha))
    (fun a ha ↦ hu a ((u.rotate_perm j).subset ha))
    (by simp) ((u.rotate_perm i).trans (u.rotate_perm j).symm) hij

private lemma length_lt_justinLeft_of_mem_ne {α : Type*} [DecidableEq α] {x a : α}
    (hax : a ≠ x) : ∀ u : List α, a ∈ u → u.length < (List.justinLeft x u).length
  | [], ha => by simp at ha
  | b :: u', ha => by
    rw [List.justinLeft_cons, List.length_cons, List.length_append]
    split_ifs with hbx
    · subst hbx
      have ih := length_lt_justinLeft_of_mem_ne hax u' ((List.mem_cons.mp ha).resolve_left hax)
      simp only [List.length_singleton]; omega
    · have hle := List.length_le_justinLeft x u'
      simp only [List.length_cons]; omega

private lemma length_lt_justinRight_of_mem_ne {α : Type*} [DecidableEq α] {y a : α}
    (hay : a ≠ y) (u : List α) (ha : a ∈ u) : u.length < (List.justinRight y u).length := by
  have h := length_lt_justinLeft_of_mem_ne hay u.reverse (List.mem_reverse.mpr ha)
  rwa [List.length_reverse, ← List.justinRight_reverse, List.length_reverse] at h

private lemma mem_justinLeft_iff {α : Type*} [DecidableEq α] {x z : α} :
    ∀ u : List α, z ∈ List.justinLeft x u → z = x ∨ z ∈ u
  | [], hz => by simp at hz
  | a :: u', hz => by
    rw [List.justinLeft_cons, List.mem_append] at hz
    rcases hz with h1 | h2
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; exact Or.inl h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr List.mem_cons_self]
    · exact (mem_justinLeft_iff u' h2).imp id (fun h ↦ List.mem_cons_of_mem _ h)

private lemma mem_justinRight_iff {α : Type*} [DecidableEq α] {y z : α} :
    ∀ u : List α, z ∈ List.justinRight y u → z = y ∨ z ∈ u
  | [], hz => by simp at hz
  | a :: u', hz => by
    rw [List.justinRight_cons, List.mem_append] at hz
    rcases hz with h1 | h2
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; exact Or.inl h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> [exact Or.inr List.mem_cons_self; exact Or.inl rfl]
    · exact (mem_justinRight_iff u' h2).imp id (fun h ↦ List.mem_cons_of_mem _ h)

private lemma justinLeft_replicate_eq_wordPow {α : Type*} [DecidableEq α] {x y : α}
    (hne : y ≠ x) :
    ∀ k : ℕ, List.justinLeft x (List.replicate k y) = List.wordPow [x, y] k
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.justinLeft_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      justinLeft_replicate_eq_wordPow hne k, List.wordPow_succ]

private lemma justinRight_replicate_eq_wordPow {α : Type*} [DecidableEq α] {x y : α}
    (hne : x ≠ y) :
    ∀ k : ℕ, List.justinRight y (List.replicate k x) = List.wordPow [x, y] k
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.justinRight_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      justinRight_replicate_eq_wordPow hne k, List.wordPow_succ]

private lemma two_letter_structure_aux {α : Type*} [LinearOrder α] :
    ∀ n : ℕ, ∀ {x y : α}, x < y → ∀ w : List α, w.length ≤ n →
      (∀ z ∈ w, z = x ∨ z = y) → x ∈ w → y ∈ w →
      w.IsLyndon → w.IsPerfectlyClustering →
      ∃ m : List α, m.Palindrome ∧ (∀ z ∈ m, z = x ∨ z = y) ∧
        w = [x] ++ m ++ [y] ∧ w.IsTwoPalindrome
  | n, x, y, hxy, w, hlen, hα, hxw, hyw, hlyn, hpc => by
    obtain ⟨m, rfl⟩ := isLyndon_two_letter_ends_decomp hxy hα hxw hyw hlyn
    rcases eq_or_ne m [] with rfl | hm_ne
    · refine ⟨[], List.Palindrome.nil, by simp, rfl, List.isTwoPalindrome_iff.mpr
        ⟨[x], [y], List.Palindrome.singleton x, List.Palindrome.singleton y, rfl⟩⟩
    · set w0 := [x] ++ m ++ [y]
      have hw0_len3 : 3 ≤ w0.length := by
        have hm_pos : 0 < m.length := List.length_pos_of_ne_nil hm_ne
        simp only [w0, List.length_append, List.length_singleton]; omega
      rcases le_total (w0.count x) (w0.count y) with hxy_cnt | hyx_cnt
      · have hnoxx := (not_infix_diag_of_count_le hxy hα hpc).1 hxy_cnt
        obtain ⟨u, hu_α, hw0_eq⟩ := exists_justinRight_of_not_xx hxy.ne w0 hα
          (Or.inr ⟨[x] ++ m, by simp [w0, List.append_assoc]⟩) hnoxx
        have hxu : x ∈ u := by
          by_contra hxnot
          rcases mem_justinRight_iff u (hw0_eq ▸ hxw) with hxy' | hxu'
          · exact hxy.ne hxy'
          · exact hxnot hxu'
        have hyu : y ∈ u := by
          by_contra hynot
          have hu_all_x : ∀ z ∈ u, z = x := fun z hz ↦
            (hu_α z hz).resolve_right (fun hzy ↦ hynot (hzy ▸ hz))
          set k := u.length
          have hu_rep : u = List.replicate k x := List.eq_replicate_iff.mpr ⟨rfl, hu_all_x⟩
          have hw0_pow : List.wordPow [x, y] k = w0 := by
            rw [hw0_eq, hu_rep, justinRight_replicate_eq_wordPow hxy.ne]
          have hk1 := ((List.isPrimitive_iff_forall_eq_wordPow.mp hlyn.isPrimitive).2
            [x, y] k hw0_pow.symm).2
          have hw0_len2 : w0.length = 2 := by
            simpa [List.length_wordPow, hk1] using (congrArg List.length hw0_pow).symm
          omega
        have hu_len : u.length < n :=
          lt_of_lt_of_le (hw0_eq ▸ length_lt_justinRight_of_mem_ne hxy.ne u hxu) hlen
        have hu_max : ∀ z ∈ u, z ≤ y := fun z hz ↦
          (hu_α z hz).elim (fun h ↦ h ▸ hxy.le) (fun h ↦ h ▸ le_rfl)
        have hu_pc : u.IsPerfectlyClustering :=
          isPerfectlyClustering_of_justinLeft_bound false hu_max
            ((List.isPerfectlyClustering_iff_of_isRotated ⟨1, List.rotate_one_justinLeft y u⟩).mpr
              (hw0_eq ▸ hpc))
        obtain ⟨m', hm'_pal, hm'_α, hu_eq, hu_2pal⟩ :=
          two_letter_structure_aux (n - 1) hxy u (Nat.le_sub_one_of_lt hu_len)
            hu_α hxu hyu (isLyndon_of_justinRight_max hu_max (hw0_eq ▸ hlyn)) hu_pc
        have hw0_m : w0 = [x] ++ (y :: List.justinRight y m') ++ [y] := by
          rw [hw0_eq, hu_eq, List.justinRight_append, List.justinRight_append,
            List.justinRight_singleton, List.justinRight_singleton,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxy.ne),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp
        refine ⟨y :: List.justinRight y m',
          (List.palindrome_cons_justinRight_iff y m').mpr hm'_pal, fun z hz ↦ ?_, hw0_m,
          hw0_eq ▸ (List.isTwoPalindrome_justinRight_iff y u).mpr hu_2pal⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr rfl
        · exact (mem_justinRight_iff m' hz').elim Or.inr (fun h ↦ hm'_α z h)
      · have hnoyy := (not_infix_diag_of_count_le hxy hα hpc).2 hyx_cnt
        obtain ⟨u, hu_α, hw0_eq⟩ := exists_justinLeft_of_not_yy hxy.ne w0.length w0 le_rfl hα
          (Or.inr ⟨m ++ [y], by simp [w0, List.append_assoc]⟩) hnoyy
        have hyu : y ∈ u := by
          by_contra hynot
          rcases mem_justinLeft_iff u (hw0_eq ▸ hyw) with hyx | hyu'
          · exact hxy.ne' hyx
          · exact hynot hyu'
        have hxu : x ∈ u := by
          by_contra hxnot
          have hu_all_y : ∀ z ∈ u, z = y := fun z hz ↦
            (hu_α z hz).resolve_left (fun hzx ↦ hxnot (hzx ▸ hz))
          set k := u.length
          have hu_rep : u = List.replicate k y := List.eq_replicate_iff.mpr ⟨rfl, hu_all_y⟩
          have hw0_pow : List.wordPow [x, y] k = w0 := by
            rw [hw0_eq, hu_rep, justinLeft_replicate_eq_wordPow hxy.ne']
          have hk1 := ((List.isPrimitive_iff_forall_eq_wordPow.mp hlyn.isPrimitive).2
            [x, y] k hw0_pow.symm).2
          have hw0_len2 : w0.length = 2 := by
            simpa [List.length_wordPow, hk1] using (congrArg List.length hw0_pow).symm
          omega
        have hu_len : u.length < n :=
          lt_of_lt_of_le (hw0_eq ▸ length_lt_justinLeft_of_mem_ne hxy.ne' u hyu) hlen
        have hu_min : ∀ z ∈ u, x ≤ z := fun z hz ↦
          (hu_α z hz).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hxy.le)
        have hu_pc : u.IsPerfectlyClustering :=
          isPerfectlyClustering_of_justinLeft_bound true hu_min (hw0_eq ▸ hpc)
        obtain ⟨m', hm'_pal, hm'_α, hu_eq, hu_2pal⟩ :=
          two_letter_structure_aux (n - 1) hxy u (Nat.le_sub_one_of_lt hu_len)
            hu_α hxu hyu (isLyndon_of_justinLeft_min hu_min (hw0_eq ▸ hlyn)) hu_pc
        have hw0_m : w0 = [x] ++ (List.justinLeft x m' ++ [x]) ++ [y] := by
          rw [hw0_eq, hu_eq, List.justinLeft_append, List.justinLeft_append,
            List.justinLeft_singleton, List.justinLeft_singleton,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxy.ne')]
          simp [List.append_assoc]
        refine ⟨List.justinLeft x m' ++ [x],
          (List.palindrome_justinLeft_append_iff x m').mpr hm'_pal, fun z hz ↦ ?_, hw0_m,
          hw0_eq ▸ (List.isTwoPalindrome_justinLeft_iff x u).mpr hu_2pal⟩
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz' | rfl
        · exact (mem_justinLeft_iff m' hz').elim Or.inl (fun h ↦ hm'_α z h)
        · exact Or.inl rfl
termination_by n _ _ _ _ _ _ _ _ _ => n

/-- Binary `[MRS2003]` structural theorem over any linearly ordered alphabet: every binary
perfectly clustering Lyndon word `w` on `{x < y}` has the form `[x] ++ m ++ [y]` for a palindrome
`m` over `{x, y}`, and `w` is a product of two palindromes. -/
theorem two_letter_lyndon_perfectlyClustering_structure_of_linearOrder
    {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y) {w : List α}
    (hα : ∀ z ∈ w, z = x ∨ z = y) (hxw : x ∈ w) (hyw : y ∈ w)
    (hlyn : w.IsLyndon) (hpc : w.IsPerfectlyClustering) :
    ∃ m : List α, m.Palindrome ∧ (∀ z ∈ m, z = x ∨ z = y) ∧
      w = [x] ++ m ++ [y] ∧ w.IsTwoPalindrome :=
  two_letter_structure_aux w.length hxy w le_rfl hα hxw hyw hlyn hpc

/-- Binary `[MRS2003]` structural theorem on `Fin 3`: every ternary word `w` using only two
letters `x < y` that is both Lyndon and perfectly clustering has the form `[x] ++ m ++ [y]` where
`m` is a palindrome on `{x, y}` and `w.IsTwoPalindrome`. -/
theorem two_letter_lyndon_perfectlyClustering_structure
    {x y : Fin 3} (hxy : x < y) {w : List (Fin 3)}
    (hα : ∀ z ∈ w, z = x ∨ z = y) (hxw : x ∈ w) (hyw : y ∈ w)
    (hlyn : w.IsLyndon) (hpc : w.IsPerfectlyClustering) :
    ∃ m : List (Fin 3), m.Palindrome ∧ (∀ z ∈ m, z = x ∨ z = y) ∧
      w = [x] ++ m ++ [y] ∧ w.IsTwoPalindrome :=
  two_letter_lyndon_perfectlyClustering_structure_of_linearOrder hxy hα hxw hyw hlyn hpc

end BinaryStructure

end Papers.arxiv_2406_16410

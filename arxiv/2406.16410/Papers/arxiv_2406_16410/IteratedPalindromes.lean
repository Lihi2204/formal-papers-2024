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
public import PaperLib.Combinatorics.Words.Palindrome
public import PaperLib.Combinatorics.Words.PalindromicClosure
public import PaperLib.Combinatorics.Words.PalindromicBWT
public import Papers.arxiv_2406_16410.Basic
public import Papers.arxiv_2406_16410.TwoFactors
public import Papers.arxiv_2406_16410.FreeGroupMorphisms
public import Papers.arxiv_2406_16410.PclTwoFactors
import Mathlib.Tactic.FinCases

/-!
# Iterated Palindromes in the Special Factorizations $P_1$ and $P_2$

Formalizes Sections 3–4 of Lapointe and Plourde-Hébert (`arXiv:2406.16410`, EPTCS 403, 2024,
pp. 134–138) under standard Lean axioms: `P1Set_ne_P2Set`, `ex_bacab_not_iteratedPal`,
Propositions `\ref{P1}` (`iteratedPal_mem_P1Set_iff`) and `\ref{P2}` (`iteratedPal_mem_P2Set_iff`),
the $\mathrm{Pal}(bu)$ lemma (`iteratedPal_letB_not_mem_P1Set_and_P2Set`) with 2-factor
obstructions, `iteratedPal_mem_P1Set_inter_P2Set_iff`, `TernaryPalindromicIntersectionConjecture`,
and witnesses.
-/

public section

namespace Papers.arxiv_2406_16410

section Helpers

private lemma factK_two_mem {w : List (Fin 3)} {x y : Fin 3} (h : [x, y] <:+: w) :
    [x, y] ∈ factK 2 w := mem_factK_iff.mpr ⟨h, rfl⟩

private lemma not_mem_pclSet_of_pairs {w : List (Fin 3)}
    (h01 : [letA, letB] ∈ factK 2 w) (h12 : [letB, letC] ∈ factK 2 w) : w ∉ pclSet := fun hw ↦ by
  rcases factK_two_subset_of_mem_pclSet hw with hs | hs | hs | hs
  · exact absurd (hs h12) (by rw [twoFactorSet1_def]; decide)
  · exact absurd (hs h12) (by rw [twoFactorSet2_def]; decide)
  · exact absurd (hs h01) (by rw [twoFactorSet3_def]; decide)
  · exact absurd (hs h01) (by rw [twoFactorSet4_def]; decide)

private lemma infix_pair_justinLeft_of_mem {α : Type*} [DecidableEq α] {x z : α} {m : List α}
    (hz : z ∈ m) (hne : z ≠ x) :
    [x, z] <:+: List.justinLeft x m ++ [x] ∧ [z, x] <:+: List.justinLeft x m ++ [x] := by
  induction m with
  | nil => simp at hz
  | cons a m' ih =>
    rw [List.justinLeft_cons]
    rcases List.mem_cons.mp hz with hza | hmem
    · rcases hza with rfl
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), List.append_assoc,
        List.justinLeft_append_singleton]
      exact ⟨⟨[], x :: List.justinRight x m', rfl⟩, ⟨[x], List.justinRight x m', rfl⟩⟩
    · rcases ih hmem with ⟨h1, h2⟩; rw [List.append_assoc]
      exact ⟨h1.trans (List.suffix_append _ _).isInfix, h2.trans (List.suffix_append _ _).isInfix⟩

private lemma infix_dup_justinLeft_of_mem {α : Type*} [DecidableEq α] {x : α} {m : List α}
    (hx : x ∈ m) : [x, x] <:+: List.justinLeft x m ++ [x] := by
  induction m with
  | nil => simp at hx
  | cons a m' ih =>
    rw [List.justinLeft_cons]
    rcases List.mem_cons.mp hx with hxa | hmem
    · rcases hxa with rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), List.append_assoc,
        List.justinLeft_append_singleton]
      exact ⟨[], List.justinRight x m', rfl⟩
    · rw [List.append_assoc]; exact (ih hmem).trans (List.suffix_append _ _).isInfix

private lemma exists_justinLeft_append_singleton_of_twoFactors {α : Type*} [DecidableEq α]
    (c : α) : ∀ n : ℕ, ∀ q : List α, q.length ≤ n → ∀ hne : q ≠ [],
      q.head hne = c → q.getLast hne = c → (∀ x y : α, [x, y] <:+: q → x = c ∨ y = c) →
      ∃ q' : List α, q = List.justinLeft c q' ++ [c] := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hlen hne hhead hlast h2
    rcases q with _ | ⟨a, t⟩
    · exact absurd rfl hne
    · rcases (by simpa using hhead : a = c) with rfl
      rcases t with _ | ⟨y, t'⟩
      · exact ⟨[], by simp⟩
      · by_cases hy : y = a
        · rcases hy with rfl
          obtain ⟨q', hq'⟩ := ih (y :: t').length (by simp at hlen ⊢; omega) (y :: t') le_rfl
            (List.cons_ne_nil y t') rfl (by simpa [List.getLast_cons] using hlast)
            (fun u v huv ↦ h2 u v (huv.trans ⟨[y], [], by simp⟩))
          exact ⟨y :: q', by rw [List.justinLeft_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            List.singleton_append, List.cons_append, ← hq']⟩
        · rcases t' with _ | ⟨z, t''⟩
          · exact absurd (by simpa [List.getLast_cons] using hlast) hy
          · rcases (h2 y z ⟨[a], t'', rfl⟩).resolve_left hy with rfl
            obtain ⟨q', hq'⟩ := ih (z :: t'').length (by simp at hlen ⊢; omega) (z :: t'') le_rfl
              (List.cons_ne_nil z t'') rfl
              (by simpa [List.getLast_cons (List.cons_ne_nil y _)] using hlast)
              (fun u v huv ↦ h2 u v (huv.trans ⟨[z, y], [], by simp⟩))
            exact ⟨y :: q', by rw [List.justinLeft_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
              List.append_assoc, ← hq']; rfl⟩

private lemma mem_twoFactorSet2_sep {x y : Fin 3} (h : [x, y] ∈ twoFactorSet2) : x = 0 ∨ y = 0 := by
  rw [twoFactorSet2_def] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide
private lemma mem_twoFactorSet4_sep {x y : Fin 3} (h : [x, y] ∈ twoFactorSet4) : x = 2 ∨ y = 2 := by
  rw [twoFactorSet4_def] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide
private lemma mem_twoFactorSet2_one_eq {q0 : Fin 3} (h : [1, q0] ∈ twoFactorSet2) : q0 = 0 := by
  rw [twoFactorSet2_def] at h; fin_cases q0 <;> revert h <;> decide
private lemma mem_twoFactorSet4_one_eq {q0 : Fin 3} (h : [1, q0] ∈ twoFactorSet4) : q0 = 2 := by
  rw [twoFactorSet4_def] at h; fin_cases q0 <;> revert h <;> decide

private lemma factK_two_subset_twoFactorSet2_of_mem {w : List (Fin 3)} (hw : w ∈ pclSet)
    (h00 : [0, 0] ∈ factK 2 w) : factK 2 w ⊆ twoFactorSet2 := by
  rcases factK_two_subset_of_mem_pclSet hw with hs | hs | hs | hs
  · exact absurd (hs h00) (by rw [twoFactorSet1_def]; decide)
  · exact hs
  · exact absurd (hs h00) (by rw [twoFactorSet3_def]; decide)
  · exact absurd (hs h00) (by rw [twoFactorSet4_def]; decide)

private lemma factK_two_subset_twoFactorSet4_of_mem {w : List (Fin 3)} (hw : w ∈ pclSet)
    (h22 : [2, 2] ∈ factK 2 w) : factK 2 w ⊆ twoFactorSet4 := by
  rcases factK_two_subset_of_mem_pclSet hw with hs | hs | hs | hs
  · exact absurd (hs h22) (by rw [twoFactorSet1_def]; decide)
  · exact absurd (hs h22) (by rw [twoFactorSet2_def]; decide)
  · exact absurd (hs h22) (by rw [twoFactorSet3_def]; decide)
  · exact hs

private lemma mem_pclSet_special {u q : List (Fin 3)} (hq : q.Palindrome)
    (htp : ([0] ++ List.iteratedPal u ++ [1] ++ q ++ [2]).IsTwoPalindrome) :
    ([0] ++ List.iteratedPal u ++ [1] ++ q ++ [2]) ∈ pclSet :=
  mem_pclSet_iff.mpr ⟨htp, hasPalindromicSpecialFactorization_iff.mpr ⟨List.iteratedPal u, q,
    isPalindromicSpecialFactorization_iff.mpr
      ⟨List.palindrome_iteratedPal u, hq, isSpecialFactorization_iff.mpr rfl⟩⟩⟩

private lemma palindrome_head_getLast {α : Type*} {q : List α} (hq : q.Palindrome)
    (hne : q ≠ []) : q.getLast hne = q.head hne := by
  have h1 := List.head_reverse (List.reverse_ne_nil_iff.mpr hne)
  rw [← h1]; congr 1; exact hq.reverse_eq

private lemma isAcAbStar_cons_left {v : List (Fin 3)} {a : Fin 3} (ha : a = letA ∨ a = letC)
    (hv : IsAcAbStar v) : IsAcAbStar (a :: v) := by
  rcases isAcAbStar_iff.mp hv with ⟨u₁, u₂, hu₁, hu₂, rfl⟩
  exact isAcAbStar_iff.mpr ⟨a :: u₁, u₂, fun x hx ↦
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (hu₁ x), hu₂, rfl⟩

private lemma all_letA_or_letB_of_letC_not_mem {v : List (Fin 3)} (hv : letC ∉ v) :
    ∀ x ∈ v, x = letA ∨ x = letB := fun x hx ↦ by
  rcases fin3_cases x with rfl | rfl | rfl <;> simp [hv] at hx ⊢
end Helpers

/-! ### Section 3: Separation $P_1 \neq P_2$ -/
section Separation

/-- The palindrome `bcb` does not belong to `P1Set`: any word $a \cdot bcb \cdot b \cdot q \cdot c$
contains $\{ab, bc, cb, bb\}$ in `factK 2`, contradicting Lemma `\ref{2-factors}` on `pclSet`. -/
theorem letB_letC_letB_not_mem_P1Set : ([letB, letC, letB] : List (Fin 3)) ∉ P1Set := by
  rintro h; rcases mem_P1Set_iff.mp h with ⟨q, -, -, hw⟩
  exact not_mem_pclSet_of_pairs
    (factK_two_mem ⟨[], [letC, letB, letB] ++ q ++ [letC], by simp⟩)
    (factK_two_mem ⟨[letA], [letB, letB] ++ q ++ [letC], by simp⟩) hw

/-- Section 3 Proposition: $P_1 \neq P_2$. -/
theorem P1Set_ne_P2Set : P1Set ≠ P2Set :=
  fun h ↦ letB_letC_letB_not_mem_P1Set (h ▸ ex_bcb_mem_P2Set)

end Separation

/-! ### Section 4: `bacab` example and length-2 factor obstructions for $\mathrm{Pal}(bu)$ -/
section Obstructions

/-- Section 4 Example: `bacab` is not an iterated palindrome (its leading letter $b$ would have
to be separating, whereas $ac$ occurs as a factor of length `2`). -/
theorem ex_bacab_not_iteratedPal :
    ∀ u : List (Fin 3), List.iteratedPal u ≠ [letB, letA, letC, letA, letB] := by
  intro u hu
  rcases u with _ | ⟨x, v⟩
  · simp at hu
  · have hx : x = letB := by
      have hhead := congrArg List.head? hu
      rw [List.iteratedPal_cons_justinRight] at hhead; simpa using hhead
    subst hx
    rcases List.iteratedPal_first_letter_separating (x := letB) (u := v) (y₁ := letA)
      (y₂ := letC) (hu ▸ ⟨[letB], [letA, letB], by decide⟩) with h | h <;>
      exact absurd h (by decide)

/-- The factor `[letA, letC]` belongs to all four factor sets of Lemma `\ref{2-factors}`, so the
true obstruction preventing $\mathrm{Pal}(bu) \in P_1 \cup P_2$ when $\mathrm{Alph}(u) = A$ comes
from $\{ab, ba, bb, bc, cb\}$ inside $a \, \mathrm{Pal}(bu) \, b \, \pi_2 \, c$ and
$a \, \pi_1 \, b \, \mathrm{Pal}(bu) \, c$. -/
theorem letA_letC_mem_all_twoFactorSets :
    [letA, letC] ∈ twoFactorSet1 ∧ [letA, letC] ∈ twoFactorSet2 ∧
      [letA, letC] ∈ twoFactorSet3 ∧ [letA, letC] ∈ twoFactorSet4 := by
  rw [twoFactorSet1_def, twoFactorSet2_def, twoFactorSet3_def, twoFactorSet4_def]; decide

/-- Direct 2-factor obstruction for $\mathrm{Pal}(bu)$ in the first special-factor position: if
$c \in u$, then $a \, \mathrm{Pal}(bu) \, b \, \pi_2 \, c$ contains $\{ab, bb, bc, cb\}$ as
length-`2` factors and hence cannot lie in `pclSet`. -/
theorem twoFactor_obstruction_iteratedPal_letB_left {u π₂ : List (Fin 3)} (hc : letC ∈ u) :
    ({[letA, letB], [letB, letB], [letB, letC], [letC, letB]} : Finset (List (Fin 3))) ⊆
        factK 2 ([letA] ++ List.iteratedPal (letB :: u) ++ [letB] ++ π₂ ++ [letC]) ∧
      ([letA] ++ List.iteratedPal (letB :: u) ++ [letB] ++ π₂ ++ [letC]) ∉ pclSet := by
  set w : List (Fin 3) := [letA] ++ List.iteratedPal (letB :: u) ++ [letB] ++ π₂ ++ [letC]
  obtain ⟨hbc, hcb⟩ :=
    infix_pair_justinLeft_of_mem (x := letB) (List.mem_iteratedPal_iff.mpr hc) (by decide)
  rw [← List.iteratedPal_cons] at hbc hcb
  have hw_sub : ∀ {p}, p <:+: List.iteratedPal (letB :: u) → p <:+: w := fun hp ↦
    hp.trans ⟨[letA], [letB] ++ π₂ ++ [letC], by simp [w, List.append_assoc]⟩
  have h01 : [letA, letB] ∈ factK 2 w := factK_two_mem
    ⟨[], List.justinRight letB (List.iteratedPal u) ++ [letB] ++ π₂ ++ [letC],
      by dsimp only [w]; rw [List.iteratedPal_cons_justinRight]; simp [List.append_assoc]⟩
  have h11 : [letB, letB] ∈ factK 2 w := factK_two_mem
    ⟨[letA] ++ List.justinLeft letB (List.iteratedPal u), π₂ ++ [letC],
      by dsimp only [w]; rw [List.iteratedPal_cons]; simp [List.append_assoc]⟩
  refine ⟨fun f hf ↦ ?_, not_mem_pclSet_of_pairs h01 (factK_two_mem (hw_sub hbc))⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  exacts [h01, h11, factK_two_mem (hw_sub hbc), factK_two_mem (hw_sub hcb)]

/-- Direct 2-factor obstruction for $\mathrm{Pal}(bu)$ in the second special-factor position: if
$a \in u$, then $a \, \pi_1 \, b \, \mathrm{Pal}(bu) \, c$ contains $\{ab, ba, bb, bc\}$ as
length-`2` factors and hence cannot lie in `pclSet`. -/
theorem twoFactor_obstruction_iteratedPal_letB_right {u π₁ : List (Fin 3)} (ha : letA ∈ u) :
    ({[letA, letB], [letB, letA], [letB, letB], [letB, letC]} : Finset (List (Fin 3))) ⊆
        factK 2 ([letA] ++ π₁ ++ [letB] ++ List.iteratedPal (letB :: u) ++ [letC]) ∧
      ([letA] ++ π₁ ++ [letB] ++ List.iteratedPal (letB :: u) ++ [letC]) ∉ pclSet := by
  set w : List (Fin 3) := [letA] ++ π₁ ++ [letB] ++ List.iteratedPal (letB :: u) ++ [letC]
  obtain ⟨hba, hab⟩ :=
    infix_pair_justinLeft_of_mem (x := letB) (List.mem_iteratedPal_iff.mpr ha) (by decide)
  rw [← List.iteratedPal_cons] at hba hab
  have hw_sub : ∀ {p}, p <:+: List.iteratedPal (letB :: u) → p <:+: w := fun hp ↦
    hp.trans ⟨[letA] ++ π₁ ++ [letB], [letC], by simp [w, List.append_assoc]⟩
  have h11 : [letB, letB] ∈ factK 2 w := factK_two_mem
    ⟨[letA] ++ π₁, List.justinRight letB (List.iteratedPal u) ++ [letC],
      by dsimp only [w]; rw [List.iteratedPal_cons_justinRight]; simp [List.append_assoc]⟩
  have h12 : [letB, letC] ∈ factK 2 w := factK_two_mem
    ⟨[letA] ++ π₁ ++ [letB] ++ List.justinLeft letB (List.iteratedPal u), [],
      by dsimp only [w]; rw [List.iteratedPal_cons]; simp [List.append_assoc]⟩
  refine ⟨fun f hf ↦ ?_, not_mem_pclSet_of_pairs (factK_two_mem (hw_sub hab)) h12⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  exacts [factK_two_mem (hw_sub hab), factK_two_mem (hw_sub hba), h11, h12]

/-- Section 4 Lemma: if $\mathrm{Alph}(u) = \{a, b, c\}$, then $\mathrm{Pal}(bu) \notin P_1$
and $\mathrm{Pal}(bu) \notin P_2$. -/
theorem iteratedPal_letB_not_mem_P1Set_and_P2Set {u : List (Fin 3)} (hu : alph u = Finset.univ) :
    List.iteratedPal (letB :: u) ∉ P1Set ∧ List.iteratedPal (letB :: u) ∉ P2Set := by
  have ha : letA ∈ u := mem_alph_iff.mp (hu ▸ Finset.mem_univ letA)
  have hc : letC ∈ u := mem_alph_iff.mp (hu ▸ Finset.mem_univ letC)
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases mem_P1Set_iff.mp h1 with ⟨π₂, -, -, hw⟩
    exact (twoFactor_obstruction_iteratedPal_letB_left hc).2 hw
  · rcases mem_P2Set_iff.mp h2 with ⟨π₁, -, -, hw⟩
    exact (twoFactor_obstruction_iteratedPal_letB_right ha).2 hw
end Obstructions

/-! ### Section 4: Proposition `\ref{P1}`, Proposition `\ref{P2}`, and $P_1 \cap P_2$ -/
section Characterizations

/-- Forward direction of Proposition `\ref{P1}`: if $\mathrm{Pal}(u) \in P_1$, then
$u \in \{a, c\}^* \{a, b\}^*$. -/
theorem isAcAbStar_of_iteratedPal_mem_P1Set :
    ∀ {u : List (Fin 3)}, List.iteratedPal u ∈ P1Set → IsAcAbStar u
  | [], _ => isAcAbStar_iff.mpr ⟨[], [], by simp⟩
  | 0 :: v, hu => by
    rcases mem_P1Set_iff.mp hu with ⟨q, -, hq_pal, hw⟩
    set w : List (Fin 3) := [letA] ++ List.iteratedPal (0 :: v) ++ [letB] ++ q ++ [letC]
    have hw2 := factK_two_subset_twoFactorSet2_of_mem hw (factK_two_mem
      ⟨[], List.justinRight 0 (List.iteratedPal v) ++ [1] ++ q ++ [2],
        by dsimp only [w]; rw [List.iteratedPal_cons_justinRight]; simp [List.append_assoc]⟩)
    have hq_ne : q ≠ [] := by
      rintro rfl
      exact absurd (hw2 (factK_two_mem (x := 1) (y := 2)
        ⟨[0] ++ List.iteratedPal (0 :: v), [], by simp [w, List.append_assoc]⟩))
        (by rw [twoFactorSet2_def]; decide)
    have hq_head : q.head hq_ne = 0 := by
      rcases q with _ | ⟨q0, qt⟩
      · exact absurd rfl hq_ne
      · exact mem_twoFactorSet2_one_eq (hw2 (factK_two_mem
          ⟨[0] ++ List.iteratedPal (0 :: v), qt ++ [2], by simp [w, List.append_assoc]⟩))
    obtain ⟨q', hq'⟩ := exists_justinLeft_append_singleton_of_twoFactors (0 : Fin 3) q.length q
      le_rfl hq_ne hq_head (by rw [palindrome_head_getLast hq_pal hq_ne, hq_head])
      (fun x y hxy ↦ mem_twoFactorSet2_sep (hw2 (factK_two_mem
        (hxy.trans ⟨[0] ++ List.iteratedPal (0 :: v) ++ [1], [2],
          by simp [w, List.append_assoc]⟩))))
    have hq'_pal : q'.Palindrome := (List.palindrome_justinLeft_append_iff 0 q').mp (hq' ▸ hq_pal)
    set w' : List (Fin 3) := [0] ++ List.iteratedPal v ++ [1] ++ q' ++ [2]
    have hw'_eq : List.justinLeft 0 w' = w := by
      have hjl : ∀ y : Fin 3, y ≠ 0 → List.justinLeft (0 : Fin 3) [y] = [0] ++ [y] := fun y hy ↦ by
        rw [List.justinLeft_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]; rfl
      have h0 : List.justinLeft (0 : Fin 3) [0] = [0] := by simp
      dsimp only [w', w]
      rw [List.justinLeft_append, List.justinLeft_append, List.justinLeft_append]
      rw [List.justinLeft_append, h0, hjl 1 (by decide), hjl 2 (by decide), hq']
      rw [List.iteratedPal_cons]; simp only [List.append_assoc]
    exact isAcAbStar_cons_left (Or.inl rfl) (isAcAbStar_of_iteratedPal_mem_P1Set
      (mem_P1Set_iff.mpr ⟨q', List.palindrome_iteratedPal v, hq'_pal, mem_pclSet_special hq'_pal
        ((List.isTwoPalindrome_justinLeft_iff 0 w').mp (hw'_eq ▸ (mem_pclSet_iff.mp hw).1))⟩))
  | 1 :: v, hu => by
    by_cases hc : letC ∈ v
    · exfalso; rcases mem_P1Set_iff.mp hu with ⟨q, -, -, hw⟩
      exact (twoFactor_obstruction_iteratedPal_letB_left hc).2 hw
    · exact isAcAbStar_iff.mpr ⟨[], letB :: v, by simp, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr h) (all_letA_or_letB_of_letC_not_mem hc x), rfl⟩
  | 2 :: v, hu => by
    by_cases hc : letC ∈ v
    · rcases mem_P1Set_iff.mp hu with ⟨q, -, hq_pal, hw⟩
      set w : List (Fin 3) := [letA] ++ List.iteratedPal (2 :: v) ++ [letB] ++ q ++ [letC]
      have hw4 := factK_two_subset_twoFactorSet4_of_mem hw (by
        have hinf := infix_dup_justinLeft_of_mem (List.mem_iteratedPal_iff.mpr hc)
        rw [← List.iteratedPal_cons] at hinf
        exact factK_two_mem (hinf.trans ⟨[0], [1] ++ q ++ [2], by simp [w, List.append_assoc]⟩))
      have hjr : ∀ y : Fin 3, y ≠ 2 → List.justinRight (2 : Fin 3) [y] = [y] ++ [2] := fun y hy ↦ by
        rw [List.justinRight_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]; rfl
      have hq_ne : q ≠ [] := by
        rintro rfl
        have hw_justin : List.justinRight 2 ([0] ++ List.iteratedPal v ++ [1]) = w := by
          dsimp only [w]; rw [List.justinRight_append, List.justinRight_append, hjr 0 (by decide),
            hjr 1 (by decide), List.iteratedPal_cons_justinRight]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have htp : ([0] ++ List.iteratedPal v ++ [1]).IsTwoPalindrome :=
          (List.isTwoPalindrome_justinRight_iff 2 _).mp (hw_justin ▸ (mem_pclSet_iff.mp hw).1)
        rcases List.mem_eq_or_eq_of_palindrome_of_isTwoPalindrome letA_ne_letB
            (List.palindrome_iteratedPal v) (by simpa using htp)
            letC (List.mem_iteratedPal_iff.mpr hc) with h | h <;> exact absurd h (by decide)
      have hq_head : q.head hq_ne = 2 := by
        rcases q with _ | ⟨q0, qt⟩
        · exact absurd rfl hq_ne
        · exact mem_twoFactorSet4_one_eq (hw4 (factK_two_mem
            ⟨[0] ++ List.iteratedPal (2 :: v), qt ++ [2], by simp [w, List.append_assoc]⟩))
      obtain ⟨q', hq'⟩ := exists_justinLeft_append_singleton_of_twoFactors (2 : Fin 3) q.length q
        le_rfl hq_ne hq_head (by rw [palindrome_head_getLast hq_pal hq_ne, hq_head])
        (fun x y hxy ↦ mem_twoFactorSet4_sep (hw4 (factK_two_mem
          (hxy.trans ⟨[0] ++ List.iteratedPal (2 :: v) ++ [1], [2],
            by simp [w, List.append_assoc]⟩))))
      rw [List.justinLeft_append_singleton] at hq'
      have hq'_pal : q'.Palindrome := (List.palindrome_cons_justinRight_iff 2 q').mp (hq' ▸ hq_pal)
      set w' : List (Fin 3) := [0] ++ List.iteratedPal v ++ [1] ++ q' ++ [2]
      have hw'_eq : List.justinRight 2 w' = w := by
        have jr2 : List.justinRight (2 : Fin 3) [2] = [2] := by simp
        dsimp only [w', w]
        rw [List.justinRight_append, List.justinRight_append, List.justinRight_append,
          List.justinRight_append, hjr 0 (by decide), hjr 1 (by decide), jr2, hq',
          List.iteratedPal_cons_justinRight]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact isAcAbStar_cons_left (Or.inr rfl) (isAcAbStar_of_iteratedPal_mem_P1Set
        (mem_P1Set_iff.mpr ⟨q', List.palindrome_iteratedPal v, hq'_pal, mem_pclSet_special hq'_pal
          ((List.isTwoPalindrome_justinRight_iff 2 w').mp (hw'_eq ▸ (mem_pclSet_iff.mp hw).1))⟩))
    · exact isAcAbStar_iff.mpr ⟨[letC], v, fun x hx ↦ Or.inr (List.mem_singleton.mp hx),
        all_letA_or_letB_of_letC_not_mem hc, rfl⟩

/-- Proposition `\ref{P1}`: $\mathrm{Pal}(u) \in P_1 \iff u \in \{a, c\}^* \{a, b\}^*$. -/
theorem iteratedPal_mem_P1Set_iff {u : List (Fin 3)} :
    List.iteratedPal u ∈ P1Set ↔ IsAcAbStar u :=
  ⟨isAcAbStar_of_iteratedPal_mem_P1Set, iteratedPal_mem_P1Set_of_isAcAbStar⟩

/-- Membership predicate for $\{a, c\}^* \cdot \{b, c\}^*$ in Proposition `\ref{P2}`. -/
def IsAcBcStar (u : List (Fin 3)) : Prop :=
  ∃ u₁ u₂, (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letB ∨ x = letC) ∧ u = u₁ ++ u₂

/-- Definitional expansion of `IsAcBcStar`. -/
lemma isAcBcStar_def (u : List (Fin 3)) : IsAcBcStar u = (∃ u₁ u₂,
    (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letB ∨ x = letC) ∧ u = u₁ ++ u₂) := by
  unfold IsAcBcStar; rfl
/-- Equivalence characterization of `IsAcBcStar`. -/
theorem isAcBcStar_iff {u : List (Fin 3)} : IsAcBcStar u ↔ ∃ u₁ u₂,
    (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letB ∨ x = letC) ∧ u = u₁ ++ u₂ := by
  unfold IsAcBcStar; rfl

/-- Duality between `IsAcAbStar` and `IsAcBcStar` under $\theta$. -/
@[simp] theorem isAcAbStar_thetaWord_iff (u : List (Fin 3)) :
    IsAcAbStar (thetaWord u) ↔ IsAcBcStar u := by
  have hmap : ∀ {p q r s : Fin 3} {v : List (Fin 3)}, (∀ y ∈ v, y = p ∨ y = q) →
      (thetaLetter p = r ∨ thetaLetter p = s) → (thetaLetter q = r ∨ thetaLetter q = s) →
      ∀ x ∈ thetaWord v, x = r ∨ x = s := fun hv hp hq x hx ↦ by
    rw [thetaWord_def, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩; exact (hv y hy).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
  rw [isAcAbStar_iff, isAcBcStar_iff]
  constructor
  · rintro ⟨v₁, v₂, hv₁, hv₂, hveq⟩
    exact ⟨thetaWord v₁, thetaWord v₂, hmap hv₁ (by simp) (by simp),
      hmap hv₂ (by simp) (by simp), by rw [← thetaWord_append, ← hveq, thetaWord_thetaWord]⟩
  · rintro ⟨u₁, u₂, hu₁, hu₂, rfl⟩
    exact ⟨thetaWord u₁, thetaWord u₂, hmap hu₁ (by simp) (by simp),
      hmap hu₂ (by simp) (by simp), thetaWord_append u₁ u₂⟩

/-- Dual form of `isAcAbStar_thetaWord_iff`: `IsAcBcStar (thetaWord u) ↔ IsAcAbStar u`. -/
theorem isAcBcStar_thetaWord_iff (u : List (Fin 3)) :
    IsAcBcStar (thetaWord u) ↔ IsAcAbStar u := by
  have h := (isAcAbStar_thetaWord_iff (thetaWord u)).symm; simpa using h

/-- Equivariance of iterated palindromization under the alphabet involution $\theta$. -/
theorem iteratedPal_thetaWord (u : List (Fin 3)) :
    List.iteratedPal (thetaWord u) = thetaWord (List.iteratedPal u) := by
  rw [thetaWord_def, List.iteratedPal_map_of_injective thetaLetter_injective, ← thetaWord_def]

/-- Proposition `\ref{P2}`: $\mathrm{Pal}(u) \in P_2 \iff u \in \{a, c\}^* \{b, c\}^*$. -/
theorem iteratedPal_mem_P2Set_iff {u : List (Fin 3)} :
    List.iteratedPal u ∈ P2Set ↔ IsAcBcStar u := by
  rw [← thetaWord_mem_P1Set_iff_mem_P2Set, ← iteratedPal_thetaWord, iteratedPal_mem_P1Set_iff,
    isAcAbStar_thetaWord_iff]

/-- Membership predicate for $\{a, c\}^* \cdot b^*$ in Section 4. -/
def IsAcBStar (u : List (Fin 3)) : Prop :=
  ∃ u₁ u₂, (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letB) ∧ u = u₁ ++ u₂

/-- Definitional expansion of `IsAcBStar`. -/
lemma isAcBStar_def (u : List (Fin 3)) : IsAcBStar u = (∃ u₁ u₂,
    (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letB) ∧ u = u₁ ++ u₂) := by
  unfold IsAcBStar; rfl
/-- Equivalence characterization of `IsAcBStar`. -/
theorem isAcBStar_iff {u : List (Fin 3)} : IsAcBStar u ↔ ∃ u₁ u₂,
    (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letB) ∧ u = u₁ ++ u₂ := by
  unfold IsAcBStar; rfl

/-- Language identity $\{a, c\}^* b^* = \{a, c\}^* \{a, b\}^* \cap \{a, c\}^* \{b, c\}^*$. -/
theorem isAcBStar_iff_isAcAbStar_and_isAcBcStar {u : List (Fin 3)} :
    IsAcBStar u ↔ IsAcAbStar u ∧ IsAcBcStar u := by
  constructor
  · rintro ⟨u₁, u₂, hu₁, hu₂, rfl⟩
    exact ⟨isAcAbStar_iff.mpr ⟨u₁, u₂, hu₁, fun x hx ↦ Or.inr (hu₂ x hx), rfl⟩,
      isAcBcStar_iff.mpr ⟨u₁, u₂, hu₁, fun x hx ↦ Or.inl (hu₂ x hx), rfl⟩⟩
  · rintro ⟨h1, h2⟩
    rcases isAcAbStar_iff.mp h1 with ⟨u₁, u₂, hu₁, hu₂, h1eq⟩
    rcases isAcBcStar_iff.mp h2 with ⟨v₁, v₂, hv₁, hv₂, h2eq⟩
    rcases List.append_eq_append_iff.mp (h1eq.symm.trans h2eq) with ⟨r, rfl, hr⟩ | ⟨r, rfl, hr⟩
    · refine isAcBStar_iff.mpr ⟨u₁ ++ r, v₂, hv₁, fun x hx ↦ ?_, h2eq⟩
      exact (hu₂ x (hr ▸ List.mem_append_right r hx)).elim
        (fun hxa ↦ (hv₂ x hx).resolve_right fun hxc ↦ absurd (hxa.symm.trans hxc) (by decide)) id
    · refine isAcBStar_iff.mpr ⟨v₁ ++ r, u₂, hu₁, fun x hx ↦ ?_, h1eq⟩
      exact (hv₂ x (hr.symm ▸ List.mem_append_right r hx)).elim id
        fun hxc ↦ (hu₂ x hx).resolve_left fun hxa ↦ absurd (hxa.symm.trans hxc) (by decide)

/-- Section 4 Proposition: $\mathrm{Pal}(u) \in P_1 \cap P_2 \iff u \in \{a, c\}^* b^*$. -/
theorem iteratedPal_mem_P1Set_inter_P2Set_iff {u : List (Fin 3)} :
    List.iteratedPal u ∈ P1Set ∩ P2Set ↔ IsAcBStar u := by
  rw [Set.mem_inter_iff, iteratedPal_mem_P1Set_iff, iteratedPal_mem_P2Set_iff,
    isAcBStar_iff_isAcAbStar_and_isAcBcStar]

end Characterizations

/-! ### Section 4 Open Conjecture & Sanity Witnesses -/
section ConjectureAndWitnesses

/-- Section 4 Conjecture (`L190-192`): every word in $P_1 \cap P_2$ is an iterated palindrome
$\mathrm{Pal}(u)$ for some $u \in \{a, c\}^* b^*$, and conversely. -/
def TernaryPalindromicIntersectionConjecture : Prop :=
  ∀ w : List (Fin 3), w ∈ P1Set ∩ P2Set ↔ ∃ u : List (Fin 3), List.iteratedPal u = w ∧ IsAcBStar u

/-- Definitional expansion of `TernaryPalindromicIntersectionConjecture`. -/
lemma ternaryPalindromicIntersectionConjecture_def :
    TernaryPalindromicIntersectionConjecture = (∀ w : List (Fin 3),
      w ∈ P1Set ∩ P2Set ↔ ∃ u : List (Fin 3), List.iteratedPal u = w ∧ IsAcBStar u) := by
  unfold TernaryPalindromicIntersectionConjecture; rfl

/-- Unconditional backward inclusion for the Section 4 Conjecture. -/
theorem mem_P1Set_inter_P2Set_of_iteratedPal {u : List (Fin 3)} (hu : IsAcBStar u) :
    List.iteratedPal u ∈ P1Set ∩ P2Set := iteratedPal_mem_P1Set_inter_P2Set_iff.mpr hu

/-- Conditional characterization under `TernaryPalindromicIntersectionConjecture`. -/
theorem mem_P1Set_inter_P2Set_iff_of_conjecture (h : TernaryPalindromicIntersectionConjecture)
    {w : List (Fin 3)} :
    w ∈ P1Set ∩ P2Set ↔ ∃ u : List (Fin 3), List.iteratedPal u = w ∧ IsAcBStar u := h w

/-- Concrete sanity witnesses for the main results in `IteratedPalindromes`. -/
theorem iteratedPalindromes_witnesses :
    P1Set ≠ P2Set ∧ ([letC, letA, letC] : List (Fin 3)) ∈ P1Set ∩ P2Set ∧
      List.iteratedPal ([letC, letA] : List (Fin 3)) = [letC, letA, letC] ∧
      IsAcBStar ([letC, letA] : List (Fin 3)) ∧
      List.iteratedPal ([letA, letB, letB, letA] : List (Fin 3)) =
        [0, 1, 0, 1, 0, 0, 1, 0, 1, 0] ∧
      List.iteratedPal ([letB, letA, letB, letC] : List (Fin 3)) ∉ P1Set ∧
      List.iteratedPal ([letB, letA, letB, letC] : List (Fin 3)) ∉ P2Set ∧
      ∀ u : List (Fin 3), List.iteratedPal u ≠ [letB, letA, letC, letA, letB] := by
  have hca : List.iteratedPal ([letC, letA] : List (Fin 3)) = [letC, letA, letC] := by
    rw [show ([letC, letA] : List (Fin 3)) = [letC] ++ [letA] by rfl,
      List.iteratedPal_append_singleton, List.iteratedPal_singleton, List.singleton_append,
      List.rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ by
        have := h.reverse_eq; revert this; decide),
      List.rightPalClosure_cons,
        ite_eq_left_iff.mpr (fun h ↦ absurd (List.Palindrome.singleton _) h)]
    rfl
  have h_letB := iteratedPal_letB_not_mem_P1Set_and_P2Set (u := [letA, letB, letC]) (by
    ext x; simp only [Finset.mem_univ, iff_true, mem_alph_iff]; fin_cases x <;> decide)
  exact ⟨P1Set_ne_P2Set, ex_cac_mem_P1Set_inter_P2Set, hca,
    isAcBStar_iff.mpr ⟨[letC, letA], [], fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl (List.mem_singleton.mp h)),
      by simp, rfl⟩, ex_iteratedPal_abba, h_letB.1, h_letB.2, ex_bacab_not_iteratedPal⟩
end ConjectureAndWitnesses

end Papers.arxiv_2406_16410

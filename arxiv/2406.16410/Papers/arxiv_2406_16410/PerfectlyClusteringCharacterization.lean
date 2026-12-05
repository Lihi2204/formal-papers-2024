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
public import Papers.arxiv_2406_16410.Basic
import PaperLib.Combinatorics.Words.PalindromicBWT
import PaperLib.Combinatorics.Words.PalindromicClosure
import Papers.arxiv_2406_16410.FreeGroupMorphisms
import Papers.arxiv_2406_16410.PclTwoFactors
import Papers.arxiv_2406_16410.PositiveStepBWT
import Papers.arxiv_2406_16410.TwoFactors
import Mathlib.Tactic.FinCases

/-!
# Characterization of Perfectly Clustering Ternary Lyndon Words

Proves `pclSet` = ternary perfectly clustering Lyndon words containing `{letA, letB, letC}`
(`arXiv:2406.16410`, Section 2.2) and uniqueness of palindromic special factorizations on `pclSet`,
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16410

section Helpers

private lemma fin3_decide : ((0 : Fin 3) = 1 ↔ False) ∧ ((0 : Fin 3) = 2 ↔ False) ∧
    ((1 : Fin 3) = 0 ↔ False) ∧ ((1 : Fin 3) = 2 ↔ False) ∧
    ((2 : Fin 3) = 0 ↔ False) ∧ ((2 : Fin 3) = 1 ↔ False) := by decide
private lemma factK_two_subset_iff {w : List (Fin 3)} {S : Finset (List (Fin 3))} :
    factK 2 w ⊆ S ↔ ∀ x y : Fin 3, [x, y] <:+: w → [x, y] ∈ S :=
  ⟨fun h x y hxy ↦ h (mem_factK_iff.mpr ⟨hxy, rfl⟩), fun h u hu ↦ by
    rcases mem_factK_iff.mp hu with ⟨hi, hl⟩
    rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at hl; exact h x y hi⟩
private lemma not_infix_of_subset {w u : List (Fin 3)} {S : Finset (List (Fin 3))}
    (hs : factK 2 w ⊆ S) (hl : u.length = 2) (hm : u ∉ S) : ¬ u <:+: w :=
  fun h ↦ hm (hs (mem_factK_iff.mpr ⟨h, hl⟩))
private lemma not_infix_left {u w p : List (Fin 3)} (hp : ¬ p <:+: w) (hu : u <:+: w) :
    ¬ p <:+: u := fun h ↦ hp (h.trans hu)
private lemma pal_head_eq_last {α : Type*} {p : List α} (hp : p.Palindrome) (hne : p ≠ []) :
    p.head hne = p.getLast hne := by
  rw [← List.head_reverse (List.reverse_ne_nil_iff.mpr hne)]; congr 1; exact hp.reverse_eq.symm
private lemma mk_psf {w π₁ π₂ : List (Fin 3)} (h1 : π₁.Palindrome) (h2 : π₂.Palindrome)
    (hs : w = [letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) :
    IsPalindromicSpecialFactorization w π₁ π₂ :=
  isPalindromicSpecialFactorization_iff.mpr ⟨h1, h2, isSpecialFactorization_iff.mpr hs⟩
private lemma mk_pclSet {w π₁ π₂ : List (Fin 3)} (htp : w.IsTwoPalindrome) (h1 : π₁.Palindrome)
    (h2 : π₂.Palindrome) (hs : w = [letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) : w ∈ pclSet :=
  mem_pclSet_iff.mpr ⟨htp, hasPalindromicSpecialFactorization_iff.mpr ⟨π₁, π₂, mk_psf h1 h2 hs⟩⟩
private lemma psf_omegaWord {w π₁ π₂ : List (Fin 3)}
    (h : IsPalindromicSpecialFactorization w π₁ π₂) :
    IsPalindromicSpecialFactorization (omegaWord w) (thetaWord π₂) (thetaWord π₁) := by
  rcases isPalindromicSpecialFactorization_iff.mp h with ⟨h1, h2, hs⟩
  exact mk_psf (palindrome_thetaWord_iff.mpr h2) (palindrome_thetaWord_iff.mpr h1) (by
    rw [isSpecialFactorization_iff.mp hs]; simp [omegaWord_eq_thetaWord_of_palindrome h1,
      omegaWord_eq_thetaWord_of_palindrome h2, List.append_assoc])
private lemma not_mem_twoPal {a b x : Fin 3} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    {p : List (Fin 3)} (hp : p.Palindrome) (htp : ([a] ++ p ++ [b]).IsTwoPalindrome) :
    x ∉ [a] ++ p ++ [b] := fun hx ↦ by
  rcases (by simpa using hx : x = a ∨ x ∈ p ∨ x = b) with h | h | h
  · exact hxa h
  · exact (List.mem_eq_or_eq_of_palindrome_of_isTwoPalindrome hab hp htp x h).elim hxa hxb
  · exact hxb h
private lemma mem_omegaWord_iff {x : Fin 3} {w : List (Fin 3)} :
    x ∈ omegaWord w ↔ thetaLetter x ∈ w := by
  simp only [omegaWord_def, List.mem_reverse, thetaWord_def, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, thetaLetter_thetaLetter],
    fun hx ↦ ⟨thetaLetter x, hx, thetaLetter_thetaLetter x⟩⟩
private lemma mem_s2_sep {x y : Fin 3} (h : [x, y] ∈ twoFactorSet2) : x = 0 ∨ y = 0 := by
  rw [twoFactorSet2_def] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide
private lemma mem_s4_sep {x y : Fin 3} (h : [x, y] ∈ twoFactorSet4) : x = 2 ∨ y = 2 := by
  rw [twoFactorSet4_def] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide
private lemma mem_s1_not : [0, 0] ∉ twoFactorSet1 ∧ [1, 2] ∉ twoFactorSet1 ∧
    [2, 1] ∉ twoFactorSet1 ∧ [2, 2] ∉ twoFactorSet1 := by rw [twoFactorSet1_def]; decide

private lemma exists_justinLeft_of_twoFactors {α : Type*} [DecidableEq α] (c : α) :
    ∀ w : List α, ∀ hne : w ≠ [], w.head hne = c →
      (∀ x y : α, [x, y] <:+: w → x = c ∨ y = c) → ∃ u, w = List.justinLeft c u
  | [], hne, _, _ => absurd rfl hne
  | [a], _, hh, _ => ⟨[a], by obtain rfl : a = c := hh; simp⟩
  | [a, y], _, hh, _ => by
    obtain rfl : a = c := hh
    by_cases hy : y = a <;> [exact ⟨[a, a], by simp [hy]⟩; exact ⟨[y], by simp [hy]⟩]
  | a :: y :: z :: t, _, hh, h2 => by
    obtain rfl : a = c := hh; by_cases hy : y = a
    · subst y; obtain ⟨u, hu⟩ := exists_justinLeft_of_twoFactors a (a :: z :: t) (by simp) rfl
        fun p q hpq ↦ h2 p q (hpq.trans (List.suffix_cons a _).isInfix)
      exact ⟨a :: u, by simp [List.justinLeft_cons, hu]⟩
    · obtain rfl : a = z := ((h2 y z ⟨[a], t, rfl⟩).resolve_left hy).symm
      obtain ⟨u, hu⟩ := exists_justinLeft_of_twoFactors a (a :: t) (by simp) rfl
        fun p q hpq ↦ h2 p q (hpq.trans ⟨[a, y], [], by simp⟩)
      exact ⟨y :: u, by simp [List.justinLeft_cons, hy, hu]⟩
termination_by w => w.length

private lemma exists_justinLeft_app_of_twoFactors {α : Type*} [DecidableEq α] (c : α)
    {q : List α} (hne : q ≠ []) (hh : q.head hne = c) (hl : q.getLast hne = c)
    (h2 : ∀ x y : α, [x, y] <:+: q → x = c ∨ y = c) : ∃ q', q = List.justinLeft c q' ++ [c] := by
  obtain ⟨u, hu⟩ := exists_justinLeft_of_twoFactors c q hne hh h2
  rcases List.eq_nil_or_concat u with rfl | ⟨q', y, rfl⟩; · simp_all
  rw [List.concat_eq_append, List.justinLeft_append, List.justinLeft_singleton] at hu
  by_cases hyc : y = c; · subst hyc; exact ⟨q', by simpa using hu⟩
  have hg := congrArg List.getLast? hu
  simp [ite_eq_right_iff.mpr (fun h ↦ absurd h hyc), List.getLast?_eq_some_getLast hne, hl,
    List.getLast?_append] at hg
  exact absurd hg.symm hyc

private lemma exists_justinRight_of_twoFactors {α : Type*} [DecidableEq α] (c : α) (w : List α)
    (hne : w ≠ []) (hl : w.getLast hne = c) (h2 : ∀ x y : α, [x, y] <:+: w → x = c ∨ y = c) :
    ∃ u, w = List.justinRight c u := by
  obtain ⟨u, hu⟩ := exists_justinLeft_of_twoFactors c w.reverse (List.reverse_ne_nil_iff.mpr hne)
    (by rw [List.head_reverse]; exact hl) fun x y hxy ↦
      (h2 y x (List.reverse_infix.mp (by simpa using hxy))).symm
  exact ⟨u.reverse, List.reverse_injective (by simp [hu, List.justinRight_reverse])⟩
private lemma omegaWord_justinLeft_zero :
    ∀ u : List (Fin 3), omegaWord (List.justinLeft 0 u) = List.justinRight 2 (omegaWord u)
  | [] => by simp
  | a :: u => by
    rw [List.justinLeft_cons, omegaWord_append, omegaWord_justinLeft_zero u, omegaWord_cons,
      List.justinRight_append, List.justinRight_singleton]
    rcases fin3_cases a with rfl | rfl | rfl <;> simp [omegaWord_cons, fin3_decide]
private lemma mem_justinLeft_iff {α : Type*} [DecidableEq α] {x z : α} {u : List α} :
    z ∈ List.justinLeft x u → z = x ∨ z ∈ u := by
  rw [List.justinLeft_def, List.mem_flatMap]; rintro ⟨y, hy, h⟩
  split_ifs at h <;> [exact Or.inl (by simpa using h);
    (rcases (by simpa using h : z = x ∨ z = y) with rfl | rfl <;> simp [hy])]
private lemma mem_justinRight_iff {α : Type*} [DecidableEq α] {x z : α} {u : List α} :
    z ∈ List.justinRight x u → z = x ∨ z ∈ u := by
  rw [← List.mem_reverse, List.justinRight_reverse]; intro h; simpa using mem_justinLeft_iff h
private lemma length_lt_justinLeft_of_mem_ne {α : Type*} [DecidableEq α] {x y : α}
    (hyx : y ≠ x) : ∀ u : List α, y ∈ u → u.length < (List.justinLeft x u).length
  | [], hy => by simp at hy
  | a :: u', hy => by
    rw [List.justinLeft_cons, List.length_cons, List.length_append]; split_ifs with hax
    · subst hax; have := length_lt_justinLeft_of_mem_ne hyx u'
        ((List.mem_cons.mp hy).resolve_left hyx); simp only [List.length_singleton]; omega
    · have := List.length_le_justinLeft x u'; simp only [List.length_cons]; omega
private lemma length_lt_justinRight_of_mem_ne {α : Type*} [DecidableEq α] {x y : α}
    (hyx : y ≠ x) (u : List α) (hy : y ∈ u) : u.length < (List.justinRight x u).length := by
  have h := length_lt_justinLeft_of_mem_ne hyx u.reverse (List.mem_reverse.mpr hy)
  rwa [List.length_reverse, ← List.justinRight_reverse, List.length_reverse] at h

private lemma not_infix_dup_justinLeft_of_not_mem {α : Type*} [DecidableEq α] {x : α} :
    ∀ u : List α, x ∉ u → ¬ [x, x] <:+: List.justinLeft x u
  | [], _, h => by rw [List.justinLeft_nil] at h; exact absurd h.length_le (by simp)
  | a :: u', hu, ⟨s, t, hst⟩ => by
    have hax : a ≠ x := fun h' ↦ hu (h' ▸ List.mem_cons_self)
    rw [List.justinLeft_cons, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hax)] at hst
    rcases s with _ | ⟨_, _ | ⟨_, s''⟩⟩ <;> simp only [List.nil_append, List.cons_append,
      List.cons.injEq, true_and] at hst
    · exact hax hst.1.symm
    · exact hax hst.2.1.symm
    · exact not_infix_dup_justinLeft_of_not_mem u' (fun h' ↦ hu (List.mem_cons_of_mem a h'))
        ⟨s'', t, hst.2.2⟩

private lemma mem_pclSet_justinLeft {w u : List (Fin 3)} (hu : u ∈ pclSet)
    (hw : w = List.justinLeft 0 u) : w ∈ pclSet := by
  rcases hasPalindromicSpecialFactorization_iff.mp (mem_pclSet_iff.mp hu).2 with ⟨q₁, q₂, hq⟩
  rcases isPalindromicSpecialFactorization_iff.mp hq with ⟨hq₁, hq₂, hqs⟩
  exact mk_pclSet (hw ▸ (List.isTwoPalindrome_justinLeft_iff 0 u).mpr (mem_pclSet_iff.mp hu).1)
    ((List.palindrome_justinLeft_append_iff 0 q₁).mpr hq₁)
    ((List.palindrome_justinLeft_append_iff 0 q₂).mpr hq₂) (by
      rw [hw, isSpecialFactorization_iff.mp hqs]
      simp [List.justinLeft_append, fin3_decide, List.append_assoc])

private lemma decomp_s2_factors {w π₁ π₂ : List (Fin 3)} (hs2 : factK 2 w ⊆ twoFactorSet2)
    (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome) (hspec : w = [0] ++ π₁ ++ [1] ++ π₂ ++ [2]) :
    (∃ q₂ : List (Fin 3), q₂.Palindrome ∧ π₂ = List.justinLeft 0 q₂ ++ [0]) ∧
      (π₁ ≠ [] → ∃ q₁ : List (Fin 3), q₁.Palindrome ∧ π₁ = List.justinLeft 0 q₁ ++ [0]) := by
  have h2 := factK_two_subset_iff.mp hs2
  refine ⟨?_, fun hne ↦ ?_⟩
  · rcases π₂ with _ | ⟨b, t⟩
    · exact absurd (h2 1 2 ⟨[0] ++ π₁, [], by simp [hspec]⟩) (by rw [twoFactorSet2_def]; decide)
    · have hb : b = 0 := (mem_s2_sep (h2 1 b ⟨[0] ++ π₁, t ++ [2],
        by simp [hspec, List.append_assoc]⟩)).resolve_left (by decide)
      obtain ⟨q₂, hq₂⟩ := exists_justinLeft_app_of_twoFactors 0 (List.cons_ne_nil b t) hb
        ((pal_head_eq_last hπ₂ (List.cons_ne_nil b t)).symm.trans hb) fun x y hxy ↦
          mem_s2_sep (h2 x y (hxy.trans ⟨[0] ++ π₁ ++ [1], [2], by simp [hspec,
            List.append_assoc]⟩))
      exact ⟨q₂, (List.palindrome_justinLeft_append_iff 0 q₂).mp (hq₂ ▸ hπ₂), hq₂⟩
  · have hl1 : π₁.getLast hne = 0 := by
      rcases List.eq_nil_or_concat π₁ with rfl | ⟨t, a, rfl⟩; · exact absurd rfl hne
      simpa using (mem_s2_sep (h2 a 1 ⟨[0] ++ t, π₂ ++ [2],
        by simp [hspec, List.append_assoc]⟩)).resolve_right (by decide)
    obtain ⟨q₁, hq₁⟩ := exists_justinLeft_app_of_twoFactors 0 hne
      ((pal_head_eq_last hπ₁ hne).trans hl1) hl1 fun x y hxy ↦
        mem_s2_sep (h2 x y (hxy.trans ⟨[0], [1] ++ π₂ ++ [2], by simp [hspec, List.append_assoc]⟩))
    exact ⟨q₁, (List.palindrome_justinLeft_append_iff 0 q₁).mp (hq₁ ▸ hπ₁), hq₁⟩

private lemma decomp_s4_factors {w π₁ π₂ : List (Fin 3)} (hs4 : factK 2 w ⊆ twoFactorSet4)
    (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome) (hspec : w = [0] ++ π₁ ++ [1] ++ π₂ ++ [2]) :
    (∃ q₁ : List (Fin 3), q₁.Palindrome ∧ π₁ = 2 :: List.justinRight 2 q₁) ∧
      (π₂ ≠ [] → ∃ q₂ : List (Fin 3), q₂.Palindrome ∧ π₂ = 2 :: List.justinRight 2 q₂) := by
  obtain ⟨⟨r₁, hr₁p, hr₁e⟩, hr₂⟩ := decomp_s2_factors
    (factK_two_subset_twoFactorSet2_omegaWord_iff.mpr hs4)
    (palindrome_thetaWord_iff.mpr hπ₂) (palindrome_thetaWord_iff.mpr hπ₁) (by
      rw [hspec]; simp [omegaWord_eq_thetaWord_of_palindrome hπ₁,
        omegaWord_eq_thetaWord_of_palindrome hπ₂, List.append_assoc])
  have conv : ∀ {π r : List (Fin 3)}, π.Palindrome → r.Palindrome →
      thetaWord π = List.justinLeft 0 r ++ [0] →
      ∃ q : List (Fin 3), q.Palindrome ∧ π = 2 :: List.justinRight 2 q := by
    intro π r hπ hr heq; refine ⟨omegaWord r, palindrome_omegaWord_iff.mpr hr, ?_⟩
    have h1 := congrArg omegaWord heq
    rwa [← omegaWord_eq_thetaWord_of_palindrome hπ, omegaWord_omegaWord, omegaWord_append,
      omegaWord_singleton, thetaLetter_zero, omegaWord_justinLeft_zero] at h1
  exact ⟨conv hπ₁ hr₁p hr₁e, fun hne ↦ by
    obtain ⟨r₂, hr₂p, hr₂e⟩ := hr₂ (fun h ↦ hne (thetaWord_injective (by simpa using h)))
    exact conv hπ₂ hr₂p hr₂e⟩

private lemma stepLamB_head?_of_no00 : ∀ {w : List (Fin 3)}, ¬ [0, 0] <:+: w →
    (stepLamB w).head? = w.head?
  | [], _ => by simp | [x], _ => by simp [stepLamB_singleton]
  | x :: y :: s, h00 => by
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
    · exact absurd ⟨[], s, rfl⟩ h00
    all_goals simp

private lemma mem_letC_stepLamB_of_no00 : ∀ w : List (Fin 3),
    ¬ [0, 0] <:+: w → (2 : Fin 3) ∈ w → (2 : Fin 3) ∈ stepLamB w
  | [], _, h => by simp at h
  | [x], _, h => by simp [stepLamB_singleton, h]
  | x :: y :: t, h00, h => by
    rcases fin3_cases x with rfl | rfl | rfl
    · rcases fin3_cases y with rfl | rfl | rfl
      · exact absurd ⟨[], t, rfl⟩ h00
      · rw [stepLamB_cons_zero_one]; exact List.mem_cons_of_mem 0 (mem_letC_stepLamB_of_no00 t
          (not_infix_left h00 ⟨[0, 1], [], by simp⟩) (by simpa [fin3_decide] using h))
      · rw [stepLamB_cons_zero_two, stepLamB_cons_two]; simp
    · rw [stepLamB_cons_one]; exact List.mem_cons_of_mem 1 (mem_letC_stepLamB_of_no00 (y :: t)
        (not_infix_left h00 (List.suffix_cons _ _).isInfix) (by simpa [fin3_decide] using h))
    · rw [stepLamB_cons_two]; simp
termination_by w => w.length

private lemma infix_zero_one_of_head_ne : ∀ {w : List (Fin 3)}, w.head? ≠ some 1 →
    (1 : Fin 3) ∈ w → ¬ [2, 1] <:+: w → [0, 1] <:+: w
  | [], _, h1, _ => by simp at h1
  | [_], hh, h1, _ => absurd (by simp [(List.mem_singleton.mp h1).symm]) hh
  | x :: y :: t, hh, h1, h21 => by
    have hx1 : x ≠ 1 := by simpa using hh
    by_cases hy1 : y = 1
    · subst hy1; rcases fin3_cases x with rfl | rfl | rfl <;>
        first | exact ⟨[], t, rfl⟩ | exact absurd rfl hx1 | exact absurd ⟨[], t, rfl⟩ h21
    · exact (infix_zero_one_of_head_ne (by simpa using hy1) ((List.mem_cons.mp h1).resolve_left
        (Ne.symm hx1)) (not_infix_left h21 (List.suffix_cons x _).isInfix)).trans
        (List.suffix_cons x _).isInfix

private lemma stepLamB_append_of_no00 : ∀ u v : List (Fin 3), v ≠ [] →
    ¬ [0, 0] <:+: u ++ v → (u.getLast? ≠ some 0 ∨ v.head? ≠ some 1) →
    stepLamB (u ++ v) = stepLamB u ++ stepLamB v
  | [], _, _, _, _ => by simp
  | [x], [], hv, _, _ => absurd rfl hv
  | [x], b :: t, _, h00, hbd => by
    rcases fin3_cases x with rfl | rfl | rfl
    · rcases fin3_cases b with rfl | rfl | rfl <;> first
        | exact absurd ⟨[], t, rfl⟩ h00 | exact absurd (hbd.elim (· rfl) (· rfl)) False.elim
        | simp [stepLamB_singleton]
    all_goals simp [stepLamB_singleton]
  | x :: y :: t, v, hv, h00, hbd => by
    have ih1 := fun h1 h2 ↦ stepLamB_append_of_no00 (y :: t) v hv h1 h2
    rcases fin3_cases x with rfl | rfl | rfl
    · rcases fin3_cases y with rfl | rfl | rfl
      · exact absurd ⟨[], t ++ v, rfl⟩ h00
      · simpa [stepLamB_cons_zero_one] using stepLamB_append_of_no00 t v hv
          (not_infix_left h00 ⟨[0, 1], [], by simp⟩) (by cases t <;> simp_all)
      · simpa [stepLamB_cons_zero_two] using congrArg (0 :: ·)
          (ih1 (not_infix_left h00 (List.suffix_cons _ _).isInfix) (by simpa using hbd))
    all_goals
      have hr := ih1 (not_infix_left h00 (List.suffix_cons _ _).isInfix) (by simpa using hbd)
      simpa using hr
termination_by u => u.length

private lemma palindrome_stepLamB_append_one {q : List (Fin 3)} (hq : q.Palindrome)
    (hq_head : q.head? ≠ some 2) (h00 : ¬ [0, 0] <:+: q)
    (h12 : ¬ [1, 2] <:+: q) (h22 : ¬ [2, 2] <:+: q) : (stepLamB (q ++ [1])).Palindrome := by
  have no_app : ∀ {a b : Fin 3}, b ≠ 1 → ¬ [a, b] <:+: q → ¬ [a, b] <:+: q ++ [1] := by
    intro a b hb hp ⟨s, t, hst⟩; cases t using List.reverseRecOn with
    | nil => exact hb (Option.some.inj (by simpa using congrArg List.getLast? hst))
    | append_singleton t' e =>
      have hd := congrArg List.dropLast hst
      simp only [← List.append_assoc, List.dropLast_concat] at hd; exact hp ⟨s, t', hd⟩
  have hhead : (q ++ [1]).head? ≠ some 2 := by cases q <;> simp_all
  have hfg : wordToFreeGroup (stepLamB (q ++ [1])) =
      lambdaB (wordToFreeGroup q) * FreeGroup.of 1 := by
    rw [wordToFreeGroup_stepLamB (no_app (by decide) h00) (no_app (by decide) h12)
      (no_app (by decide) h22) hhead (by simp), wordToFreeGroup_append, wordToFreeGroup_singleton,
      map_mul, lambdaB_apply_of]; simp
  rw [← revFreeGroup_eq_op_iff, hfg, map_mul, revFreeGroup_lambdaB, revFreeGroup_apply_of,
    revFreeGroup_eq_op_iff.mpr hq, MulOpposite.unop_op]
  simp only [mul_assoc, inv_mul_cancel, mul_one]; rw [← MulOpposite.op_mul]

private lemma palindrome_stepLamB_second_factor {w π₂ : List (Fin 3)}
    (hs1 : factK 2 w ⊆ twoFactorSet1) (hπ₂ : π₂.Palindrome)
    (hsub : ∀ {u}, u <:+: π₂ → u <:+: w) (hlast2 : ∃ s, w = s ++ π₂ ++ [2]) :
    (stepLamB π₂).Palindrome := by
  cases π₂ using List.reverseRecOn with
  | nil => simp [List.Palindrome.nil]
  | append_singleton q a =>
    have ha0 : a = 0 := by
      rcases hlast2 with ⟨s, hw⟩
      have hm := (factK_two_subset_iff.mp hs1) a 2 ⟨s ++ q, [], by simp [hw, List.append_assoc]⟩
      rw [twoFactorSet1_def] at hm; fin_cases a <;> revert hm <;> decide
    subst ha0; exact palindrome_stepLamB_of_ends_zero hπ₂ (by rw [← hπ₂.reverse_eq]; simp)
      (mt hsub (not_infix_of_subset hs1 rfl mem_s1_not.1)) (mt hsub (not_infix_of_subset hs1 rfl
      mem_s1_not.2.1)) (mt hsub (not_infix_of_subset hs1 rfl mem_s1_not.2.2.2))

private lemma lyndon_pc_twoLetter {a b : Fin 3} (hab : a < b) {w m : List (Fin 3)}
    (hm : m.Palindrome) (he : w = [a] ++ m ++ [b]) (htp : w.IsTwoPalindrome) :
    w.IsLyndon ∧ w.IsPerfectlyClustering :=
  he ▸ List.isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome
    hab hm (by simpa [he] using htp)

private lemma lyndon_pc_jl {w u : List (Fin 3)} (h : w = List.justinLeft 0 u)
    (hu : u.IsLyndon ∧ u.IsPerfectlyClustering) : w.IsLyndon ∧ w.IsPerfectlyClustering :=
  h ▸ ⟨(List.isLyndon_justinLeft_iff 0 fun _ _ ↦ Fin.zero_le _).mpr hu.1,
    (List.isPerfectlyClustering_justinLeft_iff 0 fun _ _ ↦ Fin.zero_le _).mpr hu.2⟩

private lemma lyndon_pc_jr {w u : List (Fin 3)} (h : w = List.justinRight 2 u)
    (hu : u.IsLyndon ∧ u.IsPerfectlyClustering) : w.IsLyndon ∧ w.IsPerfectlyClustering :=
  h ▸ ⟨(List.isLyndon_justinRight_iff 2 fun _ _ ↦ Fin.is_le _).mpr hu.1,
    (List.isPerfectlyClustering_justinRight_iff 2 fun _ _ ↦ Fin.is_le _).mpr hu.2⟩

end Helpers

section Characterization

private lemma isLyndon_and_isPerfectlyClustering_aux :
    ∀ n : ℕ, ∀ w : List (Fin 3), w.length ≤ n → w ∈ pclSet →
      w.IsLyndon ∧ w.IsPerfectlyClustering := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro w hlen hw; rcases mem_pclSet_iff.mp hw with ⟨htp, hfac⟩
  rcases hasPalindromicSpecialFactorization_iff.mp hfac with ⟨π₁, π₂, hpfac⟩
  rcases isPalindromicSpecialFactorization_iff.mp hpfac with ⟨hπ₁, hπ₂, hspec⟩
  rw [isSpecialFactorization_iff] at hspec
  have hh : w.head? = some 0 := by simp [hspec]
  have hl : w.getLast? = some 2 := by rw [hspec, List.getLast?_concat]
  rcases factK_two_subset_of_mem_pclSet hw with hs1 | hs2 | hs3 | hs4
  · obtain ⟨hlt, hstep⟩ := stepLamB_mem_pclSet_or_twoLetterCentral hw hs1
    have h := hstep.elim (fun hp ↦ ih _ (Nat.lt_of_lt_of_le hlt hlen) _ le_rfl hp)
      fun ⟨_, hmp, _, hme, hmtp⟩ ↦ lyndon_pc_twoLetter letA_lt_letC hmp hme hmtp
    exact ⟨(isLyndon_stepLamB_iff hh hl hs1).mp h.1,
      isPerfectlyClustering_of_stepLamB hh hl hs1 h.2⟩
  · obtain ⟨⟨q₂, hq₂p, hq₂e⟩, hq₁f⟩ := decomp_s2_factors hs2 hπ₁ hπ₂ hspec
    rcases eq_or_ne π₁ [] with rfl | hne
    · have he : w = List.justinLeft 0 ([1] ++ q₂ ++ [2]) := by
        rw [hspec, hq₂e]; simp [List.justinLeft_append, fin3_decide, List.append_assoc]
      exact lyndon_pc_jl he (lyndon_pc_twoLetter letB_lt_letC hq₂p rfl
        ((List.isTwoPalindrome_justinLeft_iff 0 _).mp (he ▸ htp)))
    · obtain ⟨q₁, hq₁p, hq₁e⟩ := hq₁f hne
      have he : w = List.justinLeft 0 ([0] ++ q₁ ++ [1] ++ q₂ ++ [2]) := by
        rw [hspec, hq₁e, hq₂e]; simp [List.justinLeft_append, fin3_decide, List.append_assoc]
      exact lyndon_pc_jl he (ih _ (Nat.lt_of_lt_of_le (he ▸ length_lt_justinLeft_of_mem_ne
        (by decide : (1 : Fin 3) ≠ 0) _ (by simp)) hlen) _ le_rfl
        (mk_pclSet ((List.isTwoPalindrome_justinLeft_iff 0 _).mp (he ▸ htp)) hq₁p hq₂p rfl))
  · obtain ⟨hlt, hstep⟩ := stepRhoB_mem_pclSet_or_twoLetterCentral hw hs3
    have h := hstep.elim (fun hp ↦ ih _ (Nat.lt_of_lt_of_le hlt hlen) _ le_rfl hp)
      fun ⟨_, hmp, _, hme, hmtp⟩ ↦ lyndon_pc_twoLetter letA_lt_letC hmp hme hmtp
    exact ⟨(isLyndon_stepRhoB_iff hh hl hs3).mp h.1,
      isPerfectlyClustering_of_stepRhoB hh hl hs3 h.2⟩
  · obtain ⟨⟨q₁, hq₁p, hq₁e⟩, hq₂f⟩ := decomp_s4_factors hs4 hπ₁ hπ₂ hspec
    rcases eq_or_ne π₂ [] with rfl | hne
    · have he : w = List.justinRight 2 ([0] ++ q₁ ++ [1]) := by
        rw [hspec, hq₁e]; simp [List.justinRight_append, fin3_decide, List.append_assoc]
      exact lyndon_pc_jr he (lyndon_pc_twoLetter letA_lt_letB hq₁p rfl
        ((List.isTwoPalindrome_justinRight_iff 2 _).mp (he ▸ htp)))
    · obtain ⟨q₂, hq₂p, hq₂e⟩ := hq₂f hne
      have he : w = List.justinRight 2 ([0] ++ q₁ ++ [1] ++ q₂ ++ [2]) := by
        rw [hspec, hq₁e, hq₂e]; simp [List.justinRight_append, fin3_decide, List.append_assoc]
      exact lyndon_pc_jr he (ih _ (Nat.lt_of_lt_of_le (he ▸ length_lt_justinRight_of_mem_ne
        (by decide : (0 : Fin 3) ≠ 2) _ (by simp)) hlen) _ le_rfl
        (mk_pclSet ((List.isTwoPalindrome_justinRight_iff 2 _).mp (he ▸ htp)) hq₁p hq₂p rfl))

/-- Every word in `pclSet` is both a Lyndon word and perfectly clustering. -/
theorem isLyndon_and_isPerfectlyClustering_of_mem_pclSet {w : List (Fin 3)} (hw : w ∈ pclSet) :
    w.IsLyndon ∧ w.IsPerfectlyClustering :=
  isLyndon_and_isPerfectlyClustering_aux w.length w le_rfl hw

/-- Every word in `pclSet` is perfectly clustering. -/
theorem isPerfectlyClustering_of_mem_pclSet {w : List (Fin 3)} (hw : w ∈ pclSet) :
    w.IsPerfectlyClustering := (isLyndon_and_isPerfectlyClustering_of_mem_pclSet hw).2

/-- Every word in `pclSet` is a Lyndon word. -/
theorem isLyndon_of_mem_pclSet {w : List (Fin 3)} (hw : w ∈ pclSet) : w.IsLyndon :=
  (isLyndon_and_isPerfectlyClustering_of_mem_pclSet hw).1

private lemma head_and_getLast_of_lyndon_pc {w : List (Fin 3)} (hlyn : w.IsLyndon)
    (hpc : w.IsPerfectlyClustering) (h0 : letA ∈ w) (h2 : letC ∈ w) :
    w.head? = some letA ∧ w.getLast? = some letC := by
  rcases w with _ | ⟨a, t⟩; · exact absurd rfl hlyn.ne_nil
  obtain rfl : a = 0 := (List.mem_cons.mp h0).elim Eq.symm
    fun ht ↦ Fin.le_zero_iff.mp (hlyn.head_le_of_mem ht)
  refine ⟨rfl, ?_⟩
  rcases List.append_of_mem h2 with ⟨s, u, hsu⟩; rcases u with _ | ⟨u0, u'⟩
  · simp [show 0 :: t = s ++ [2] by simpa using hsu]
  · have hsu' : 0 :: t = (s ++ [2]) ++ (u0 :: u') := by simpa [List.append_assoc] using hsu
    have hk_lt : (s ++ [2]).length < (0 :: t).length := by rw [hsu']; simp
    let j₀ : Fin (0 :: t).length := ⟨(s ++ [2]).length, hk_lt⟩
    have hrot : (0 :: t).rotate j₀ = (u0 :: u') ++ (s ++ [2]) := by
      change (0 :: t).rotate (s ++ [2]).length = _; rw [hsu', List.rotate_append_length_eq]
    have hle := (List.isPerfectlyClustering_iff_forall_rotate_lt.mp hpc) ⟨0, by simp⟩ j₀ (by
      simpa [List.rotate_zero] using hlyn.lt_rotate (show 0 < (s ++ [2]).length by simp) hk_lt)
    simp only [hrot, ← List.append_assoc, List.getLast_append_singleton, List.rotate_zero] at hle
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil 0 t), le_antisymm (Fin.le_last _) hle]
    rfl

private lemma mem_pclSet_of_lyndon_pc_aux :
    ∀ n : ℕ, ∀ w : List (Fin 3), w.length ≤ n → w.IsLyndon → w.IsPerfectlyClustering →
      letA ∈ w → letB ∈ w → letC ∈ w → w ∈ pclSet := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro w hlen hlyn hpc h0 h1 h2
  obtain ⟨hw_head, hw_last⟩ := head_and_getLast_of_lyndon_pc hlyn hpc h0 h2
  have hw_ne : w ≠ [] := hlyn.ne_nil
  rcases factK_two_subset_of_isPerfectlyClustering w hpc with hs1 | hs2 | hs3 | hs4
  · have h00 := not_infix_of_subset hs1 rfl mem_s1_not.1
    have hlyn' := (isLyndon_stepLamB_iff hw_head hw_last hs1).mpr hlyn
    have hpc' := (isPerfectlyClustering_stepLamB_iff hw_head hw_last hs1).mpr hpc
    have h0' : 0 ∈ stepLamB w := by
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp ((stepLamB_head?_of_no00 h00).trans hw_head)
      simp [ht]
    have h2' := mem_letC_stepLamB_of_no00 w h00 h2
    by_cases h1' : 1 ∈ stepLamB w
    · exact mem_pclSet_of_stepLamB_mem_pclSet hw_last hs1 (ih _ (Nat.lt_of_lt_of_le
        (length_stepLamB_lt_of_infix (infix_zero_one_of_head_ne (by rw [hw_head]; decide) h1
          (not_infix_of_subset hs1 rfl mem_s1_not.2.2.1))) hlen) _ le_rfl hlyn' hpc' h0' h1' h2')
    · obtain ⟨m, hmp, hma, hme, hmtp⟩ := two_letter_lyndon_perfectlyClustering_structure
        letA_lt_letC (fun z hz ↦ by rcases fin3_cases z with rfl | rfl | rfl <;> simp_all)
        h0' h2' hlyn' hpc'
      exact mem_pclSet_of_stepLamB_twoLetterCentral hw_last h1 hs1 hmp hma hme hmtp
  · obtain ⟨u, hu⟩ := exists_justinLeft_of_twoFactors 0 w hw_ne (Option.some.inj
      ((List.head?_eq_some_head hw_ne).symm.trans hw_head))
      (fun x y hxy ↦ mem_s2_sep ((factK_two_subset_iff.mp hs2) x y hxy))
    have hlyn' := (List.isLyndon_justinLeft_iff 0 fun _ _ ↦ Fin.zero_le _).mp (hu ▸ hlyn)
    have hpc' := (List.isPerfectlyClustering_justinLeft_iff 0 fun _ _ ↦ Fin.zero_le _).mp (hu ▸ hpc)
    have h1' := (mem_justinLeft_iff (hu ▸ h1)).resolve_left (by decide)
    have h2' := (mem_justinLeft_iff (hu ▸ h2)).resolve_left (by decide)
    by_cases h0' : 0 ∈ u
    · exact mem_pclSet_justinLeft (ih _ (Nat.lt_of_lt_of_le (hu ▸ length_lt_justinLeft_of_mem_ne
        (by decide : (1 : Fin 3) ≠ 0) u h1') hlen) u le_rfl hlyn' hpc' h0' h1' h2') hu
    · obtain ⟨m, hmp, _, hum, hutp⟩ := two_letter_lyndon_perfectlyClustering_structure
        letB_lt_letC (fun z hz ↦ by rcases fin3_cases z with rfl | rfl | rfl <;> simp_all)
        h1' h2' hlyn' hpc'
      exact mk_pclSet (hu ▸ (List.isTwoPalindrome_justinLeft_iff 0 u).mpr hutp) List.Palindrome.nil
        ((List.palindrome_justinLeft_append_iff 0 m).mpr hmp)
        (by rw [hu, hum]; simp [List.justinLeft_append, fin3_decide, List.append_assoc])
  · have hom_head : (omegaWord w).head? = some 0 := by
      rcases List.eq_nil_or_concat w with rfl | ⟨s, a, rfl⟩; · exact absurd rfl hw_ne
      rw [List.concat_eq_append, List.getLast?_concat] at hw_last; cases hw_last
      simp [omegaWord_append]
    have hom_s1 := factK_two_subset_twoFactorSet1_omegaWord_iff.mpr hs3
    have hom_00 := not_infix_of_subset hom_s1 rfl mem_s1_not.1
    have h12 : [1, 2] <:+: w := by
      rcases infix_zero_one_of_head_ne (by rw [hom_head]; decide) (mem_omegaWord_iff.mpr
        (by simpa [thetaLetter_one] using h1)) (not_infix_of_subset hom_s1 rfl mem_s1_not.2.2.1)
        with ⟨s, t, hst⟩
      have h := congrArg omegaWord hst; rw [omegaWord_omegaWord] at h
      exact ⟨omegaWord t, omegaWord s, by simpa [omegaWord_append, List.append_assoc] using h⟩
    have hlyn' := (isLyndon_stepRhoB_iff hw_head hw_last hs3).mpr hlyn
    have hpc' := (isPerfectlyClustering_stepRhoB_iff hw_head hw_last hs3).mpr hpc
    have h0' : 0 ∈ stepRhoB w := by
      rw [stepRhoB_def, mem_omegaWord_iff, thetaLetter_zero]
      exact mem_letC_stepLamB_of_no00 _ hom_00
        (mem_omegaWord_iff.mpr (by simpa [thetaLetter_two] using h0))
    have h2' : 2 ∈ stepRhoB w := by
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp ((stepLamB_head?_of_no00 hom_00).trans hom_head)
      rw [stepRhoB_def, mem_omegaWord_iff, thetaLetter_two, ht]; exact List.mem_cons_self
    by_cases h1' : 1 ∈ stepRhoB w
    · exact mem_pclSet_of_stepRhoB_mem_pclSet hw_head hs3 (ih _ (Nat.lt_of_lt_of_le
        (length_stepRhoB_lt_of_infix h12) hlen) _ le_rfl hlyn' hpc' h0' h1' h2')
    · obtain ⟨m, hmp, hma, hme, hmtp⟩ := two_letter_lyndon_perfectlyClustering_structure
        letA_lt_letC (fun z hz ↦ by rcases fin3_cases z with rfl | rfl | rfl <;> simp_all)
        h0' h2' hlyn' hpc'
      exact mem_pclSet_of_stepRhoB_twoLetterCentral hw_head h1 hs3 hmp hma hme hmtp
  · obtain ⟨u, hu⟩ := exists_justinRight_of_twoFactors 2 w hw_ne (Option.some.inj
      ((List.getLast?_eq_some_getLast hw_ne).symm.trans hw_last))
      (fun x y hxy ↦ mem_s4_sep ((factK_two_subset_iff.mp hs4) x y hxy))
    have hlyn' := (List.isLyndon_justinRight_iff 2 fun _ _ ↦ Fin.is_le _).mp (hu ▸ hlyn)
    have hpc' := (List.isPerfectlyClustering_justinRight_iff 2 fun _ _ ↦ Fin.is_le _).mp (hu ▸ hpc)
    have h0' := (mem_justinRight_iff (hu ▸ h0)).resolve_left (by decide)
    have h1' := (mem_justinRight_iff (hu ▸ h1)).resolve_left (by decide)
    by_cases h2' : 2 ∈ u
    · rw [← omegaWord_mem_pclSet_iff]
      refine mem_pclSet_justinLeft (omegaWord_mem_pclSet_iff.mpr (ih _ (Nat.lt_of_lt_of_le (hu ▸
        length_lt_justinRight_of_mem_ne (by decide : (0 : Fin 3) ≠ 2) u h0') hlen)
        u le_rfl hlyn' hpc' h0' h1' h2')) ?_
      have h := congrArg omegaWord (omegaWord_justinLeft_zero (omegaWord u))
      rw [omegaWord_omegaWord, omegaWord_omegaWord] at h; rw [hu, ← h]
    · obtain ⟨m, hmp, _, hum, hutp⟩ := two_letter_lyndon_perfectlyClustering_structure
        letA_lt_letB (fun z hz ↦ by rcases fin3_cases z with rfl | rfl | rfl <;> simp_all)
        h0' h1' hlyn' hpc'
      exact mk_pclSet (hu ▸ (List.isTwoPalindrome_justinRight_iff 2 u).mpr hutp)
        ((List.palindrome_cons_justinRight_iff 2 m).mpr hmp) List.Palindrome.nil
        (by rw [hu, hum]; simp [List.justinRight_append, fin3_decide, List.append_assoc])

/-- Equivalence (`[LR2024]`): a ternary word belongs to `pclSet` if and only if it is a perfectly
clustering Lyndon word in which all three letters `letA`, `letB`, and `letC` occur. -/
theorem mem_pclSet_iff_isLyndon_and_isPerfectlyClustering {w : List (Fin 3)} :
    w ∈ pclSet ↔ w.IsLyndon ∧ w.IsPerfectlyClustering ∧ letA ∈ w ∧ letB ∈ w ∧ letC ∈ w := by
  refine ⟨fun hw ↦ ?_, fun ⟨hl, hp, h0, h1, h2⟩ ↦
    mem_pclSet_of_lyndon_pc_aux w.length w le_rfl hl hp h0 h1 h2⟩
  rcases hasPalindromicSpecialFactorization_iff.mp (mem_pclSet_iff.mp hw).2 with ⟨π₁, π₂, hpf⟩
  have hsp := isSpecialFactorization_iff.mp (isPalindromicSpecialFactorization_iff.mp hpf).2.2
  exact ⟨isLyndon_of_mem_pclSet hw, isPerfectlyClustering_of_mem_pclSet hw,
    by simp [hsp], by simp [hsp], by simp [hsp]⟩

end Characterization

section Uniqueness

private abbrev PsfUniqueBelow (n : ℕ) : Prop :=
  ∀ u : List (Fin 3), u.length < n → u ∈ pclSet →
    ∀ q₁ q₂ q₁' q₂' : List (Fin 3), IsPalindromicSpecialFactorization u q₁ q₂ →
      IsPalindromicSpecialFactorization u q₁' q₂' → q₁ = q₁' ∧ q₂ = q₂'

private lemma cancel_psf_right {w π₁ π₂ π₁' π₂' : List (Fin 3)}
    (hs₁ : w = [0] ++ π₁ ++ [1] ++ π₂ ++ [2]) (hs₂ : w = [0] ++ π₁' ++ [1] ++ π₂' ++ [2])
    (heq : π₁ = π₁') : π₁ = π₁' ∧ π₂ = π₂' :=
  ⟨heq, by subst heq; simpa [List.append_assoc] using hs₁.symm.trans hs₂⟩

private lemma stepLamB_psf_of_ne_nil {w π₁ π₂ : List (Fin 3)} (hs1 : factK 2 w ⊆ twoFactorSet1)
    (hπ₁ : π₁.Palindrome) (hπ₂ : π₂.Palindrome) (hspec : w = [0] ++ π₁ ++ [1] ++ π₂ ++ [2])
    (hne : π₁ ≠ []) :
    ∃ p₁ : List (Fin 3), p₁.Palindrome ∧ (stepLamB π₂).Palindrome ∧
      stepLamB w = [0] ++ p₁ ++ [1] ++ stepLamB π₂ ++ [2] ∧
      stepInvLamB ([0] ++ p₁) = [0] ++ π₁ := by
  have h00 := not_infix_of_subset hs1 rfl mem_s1_not.1
  have h12 := not_infix_of_subset hs1 rfl mem_s1_not.2.1
  have hpre : [0] ++ π₁ <:+: w := ⟨[], [1] ++ π₂ ++ [2], by simp [hspec, List.append_assoc]⟩
  have hπ₂p := palindrome_stepLamB_second_factor hs1 hπ₂ (fun h ↦ h.trans ⟨[0] ++ π₁ ++ [1],
    [2], by simp [hspec, List.append_assoc]⟩) ⟨[0] ++ π₁ ++ [1], by simp [hspec, List.append_assoc]⟩
  have hsπ₂ : stepLamB (π₂ ++ [2]) = stepLamB π₂ ++ [2] := by
    rw [stepLamB_append_of_no00 π₂ [2] (by simp) (not_infix_left h00 ⟨[0] ++ π₁ ++ [1], [],
      by simp [hspec, List.append_assoc]⟩) (Or.inr (by decide)), stepLamB_singleton]
  rcases π₁ with _ | ⟨a, r⟩; · exact absurd rfl hne
  have ha1 : a = 1 := by
    rcases fin3_cases a with rfl | rfl | rfl
    · exact absurd ⟨[], r ++ [1] ++ π₂ ++ [2], by simp [hspec, List.append_assoc]⟩ h00
    · rfl
    · obtain ⟨r', hr'⟩ := List.getLast?_eq_some_iff.mp
        (by rw [← List.head?_reverse, hπ₁.reverse_eq]; rfl)
      exact absurd ⟨[0] ++ r', π₂ ++ [2], by simp [hspec, hr', List.append_assoc]⟩
        (not_infix_of_subset hs1 rfl mem_s1_not.2.2.1)
  subst ha1; cases r using List.reverseRecOn with
  | nil =>
    exact ⟨[], List.Palindrome.nil, hπ₂p, by rw [show w = 0 :: 1 :: 1 :: (π₂ ++ [2]) by
      simp [hspec], stepLamB_cons_zero_one, stepLamB_cons_one, hsπ₂]; simp, by simp⟩
  | append_singleton q e =>
    obtain rfl : e = 1 := by simpa using (pal_head_eq_last hπ₁ (by simp)).symm
    have hqp : q.Palindrome := List.Palindrome.of_reverse_eq
      (by simpa [List.append_assoc] using hπ₁.reverse_eq)
    have hqs : ∀ {u}, u <:+: q → u <:+: w := fun h ↦
      h.trans ⟨[0, 1], [1, 1] ++ π₂ ++ [2], by simp [hspec, List.append_assoc]⟩
    have hqh : q.head? ≠ some 2 := fun h ↦ by
      obtain ⟨q', hq'⟩ := List.head?_eq_some_iff.mp h
      exact h12 ⟨[0], q' ++ [1, 1] ++ π₂ ++ [2], by simp [hspec, hq', List.append_assoc]⟩
    have hfg := stepLamB_append_of_no00 (q ++ [1]) (1 :: (π₂ ++ [2])) (by simp)
      (not_infix_left h00 ⟨[0, 1], [], by simp [hspec, List.append_assoc]⟩) (Or.inl (by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_singleton]; decide))
    refine ⟨stepLamB (q ++ [1]), palindrome_stepLamB_append_one hqp hqh (mt hqs h00) (mt hqs h12)
      (mt hqs (not_infix_of_subset hs1 rfl mem_s1_not.2.2.2)), hπ₂p, by
        rw [show w = 0 :: 1 :: ((q ++ [1]) ++ (1 :: (π₂ ++ [2]))) by
          simp [hspec, List.append_assoc], stepLamB_cons_zero_one, hfg, stepLamB_cons_one, hsπ₂]
        simp [List.append_assoc],
      (by simp : stepLamB ([0] ++ 1 :: (q ++ [1])) = [0] ++ stepLamB (q ++ [1])) ▸
        stepInvLamB_stepLamB (not_infix_left h00 hpre) (not_infix_left h12 hpre) (by
          rw [show [0] ++ 1 :: (q ++ [1]) = ([0, 1] ++ q) ++ [1] by simp,
            List.getLast?_concat]; decide)⟩

private lemma unique_psf_of_s1 {w π₁ π₂ π₁' π₂' : List (Fin 3)}
    (hw : w ∈ pclSet) (hs1 : factK 2 w ⊆ twoFactorSet1)
    (h₁ : IsPalindromicSpecialFactorization w π₁ π₂)
    (h₂ : IsPalindromicSpecialFactorization w π₁' π₂') (ih : PsfUniqueBelow w.length) :
    π₁ = π₁' ∧ π₂ = π₂' := by
  rcases isPalindromicSpecialFactorization_iff.mp h₁ with ⟨hπ₁, hπ₂, hs₁⟩
  rcases isPalindromicSpecialFactorization_iff.mp h₂ with ⟨hπ₁', hπ₂', hs₂⟩
  rw [isSpecialFactorization_iff] at hs₁ hs₂
  have htp := (mem_pclSet_iff.mp hw).1; have h00 := not_infix_of_subset hs1 rfl mem_s1_not.1
  have nil_ne : ∀ {q₂ q₁' q₂' : List (Fin 3)}, q₂.Palindrome → q₁'.Palindrome →
      q₂'.Palindrome → w = [0, 1] ++ q₂ ++ [2] →
      w = [0] ++ q₁' ++ [1] ++ q₂' ++ [2] → q₁' ≠ [] → False := by
    intro q₂ q₁' q₂' hq₂ hq₁' hq₂' hw1 hw2 hne'
    obtain ⟨_, _, _, hstep', _⟩ := stepLamB_psf_of_ne_nil hs1 hq₁' hq₂' hw2 hne'
    have hstep0 : stepLamB w = [0] ++ stepLamB q₂ ++ [2] := by
      rw [show w = 0 :: 1 :: (q₂ ++ [2]) by simp [hw1], stepLamB_cons_zero_one,
        stepLamB_append_of_no00 q₂ [2] (by simp)
          (not_infix_left h00 ⟨[0, 1], [], by simp [hw1]⟩) (Or.inr (by decide))]; simp
    have htp' := isTwoPalindrome_stepLamB_of_s1 htp (by simp [hw1])
      (by rw [hw1, List.getLast?_concat]) hs1
    have hq2p := palindrome_stepLamB_second_factor hs1 hq₂
      (fun h ↦ h.trans ⟨[0, 1], [2], by simp [hw1]⟩) ⟨[0, 1], by simp [hw1]⟩
    exact not_mem_twoPal (x := 1) letA_ne_letC (by decide) (by decide) hq2p
      (by simpa [hstep0] using htp') (by rw [← hstep0, hstep']; simp)
  by_cases h1 : π₁ = [] <;> by_cases h2 : π₁' = []
  · exact cancel_psf_right hs₁ hs₂ (h1.trans h2.symm)
  · exact False.elim (nil_ne hπ₂ hπ₁' hπ₂' (by simp [h1, hs₁]) hs₂ h2)
  · exact False.elim (nil_ne hπ₂' hπ₁ hπ₂ (by simp [h2, hs₂]) hs₁ h1)
  · obtain ⟨p₁, hp₁, hp₂, hw_step₁, hinv₁⟩ := stepLamB_psf_of_ne_nil hs1 hπ₁ hπ₂ hs₁ h1
    obtain ⟨p₁', hp₁', hp₂', hw_step₂, hinv₂⟩ := stepLamB_psf_of_ne_nil hs1 hπ₁' hπ₂' hs₂ h2
    obtain ⟨hp1_eq, _⟩ := ih _ (length_stepLamB_lt_of_infix (infix_zero_one_of_head_ne
      (by simp [hs₁]) (by simp [hs₁]) (not_infix_of_subset hs1 rfl mem_s1_not.2.2.1)))
      (mk_pclSet (isTwoPalindrome_stepLamB_of_s1 htp (by simp [hs₁])
        (by rw [hs₁, List.getLast?_concat]) hs1) hp₁ hp₂ hw_step₁)
      p₁ (stepLamB π₂) p₁' (stepLamB π₂') (mk_psf hp₁ hp₂ hw_step₁) (mk_psf hp₁' hp₂' hw_step₂)
    exact cancel_psf_right hs₁ hs₂ (List.append_cancel_left (hinv₁.symm.trans (hp1_eq ▸ hinv₂)))

private lemma s2_justinLeft_factor {w π₁ π₂ : List (Fin 3)} (htp : w.IsTwoPalindrome)
    (hs2 : factK 2 w ⊆ twoFactorSet2) (h00 : [0, 0] <:+: w) (hπ₁ : π₁.Palindrome)
    (hπ₂ : π₂.Palindrome) (hs : w = [0] ++ π₁ ++ [1] ++ π₂ ++ [2]) :
    ∃ r₁ r₂ : List (Fin 3), r₁.Palindrome ∧ r₂.Palindrome ∧
      π₁ = List.justinLeft 0 r₁ ++ [0] ∧ π₂ = List.justinLeft 0 r₂ ++ [0] := by
  obtain ⟨⟨r₂, hr₂p, hr₂e⟩, hr₁f⟩ := decomp_s2_factors hs2 hπ₁ hπ₂ hs
  obtain ⟨r₁, hr₁p, hr₁e⟩ := hr₁f fun hnil ↦ by
    have hw_v : w = List.justinLeft 0 ([1] ++ r₂ ++ [2]) := by
      rw [hs, hnil, hr₂e]; simp [List.justinLeft_append, fin3_decide, List.append_assoc]
    have hv_tp := (List.isTwoPalindrome_justinLeft_iff 0 ([1] ++ r₂ ++ [2])).mp (hw_v ▸ htp)
    exact not_infix_dup_justinLeft_of_not_mem ([1] ++ r₂ ++ [2])
      (not_mem_twoPal letB_ne_letC (by decide) (by decide) hr₂p hv_tp) (hw_v ▸ h00)
  exact ⟨r₁, r₂, hr₁p, hr₂p, hr₁e, hr₂e⟩

private lemma unique_psf_of_s2 {w π₁ π₂ π₁' π₂' : List (Fin 3)}
    (hw : w ∈ pclSet) (hs2 : factK 2 w ⊆ twoFactorSet2)
    (h₁ : IsPalindromicSpecialFactorization w π₁ π₂)
    (h₂ : IsPalindromicSpecialFactorization w π₁' π₂') (ih : PsfUniqueBelow w.length) :
    π₁ = π₁' ∧ π₂ = π₂' := by
  by_cases h00 : [0, 0] <:+: w
  · rcases isPalindromicSpecialFactorization_iff.mp h₁ with ⟨hπ₁, hπ₂, hs₁⟩
    rcases isPalindromicSpecialFactorization_iff.mp h₂ with ⟨hπ₁', hπ₂', hs₂_eq⟩
    rw [isSpecialFactorization_iff] at hs₁ hs₂_eq; have htp := (mem_pclSet_iff.mp hw).1
    obtain ⟨r₁, r₂, hr₁p, hr₂p, hr₁e, hr₂e⟩ := s2_justinLeft_factor htp hs2 h00 hπ₁ hπ₂ hs₁
    obtain ⟨r₁', r₂', hr₁p', hr₂p', hr₁e', hr₂e'⟩ :=
      s2_justinLeft_factor htp hs2 h00 hπ₁' hπ₂' hs₂_eq
    have hwu : w = List.justinLeft 0 ([0] ++ r₁ ++ [1] ++ r₂ ++ [2]) := by
      rw [hs₁, hr₁e, hr₂e]; simp [List.justinLeft_append, fin3_decide, List.append_assoc]
    have hwu' : w = List.justinLeft 0 ([0] ++ r₁' ++ [1] ++ r₂' ++ [2]) := by
      rw [hs₂_eq, hr₁e', hr₂e']; simp [List.justinLeft_append, fin3_decide, List.append_assoc]
    have hu_eq := List.justinLeft_injective 0 (hwu.symm.trans hwu')
    obtain ⟨hr1_eq, hr2_eq⟩ := ih _
      (hwu ▸ length_lt_justinLeft_of_mem_ne (by decide : (1 : Fin 3) ≠ 0) _ (by simp))
      (mk_pclSet ((List.isTwoPalindrome_justinLeft_iff 0 _).mp (hwu ▸ htp)) hr₁p hr₂p rfl)
      r₁ r₂ r₁' r₂' (mk_psf hr₁p hr₂p rfl) (mk_psf hr₁p' hr₂p' hu_eq)
    exact ⟨by rw [hr₁e, hr₁e', hr1_eq], by rw [hr₂e, hr₂e', hr2_eq]⟩
  · exact unique_psf_of_s1 hw (factK_two_subset_iff.mpr fun x y hxy ↦ by
      have hm := (factK_two_subset_iff.mp hs2) x y hxy
      rw [twoFactorSet2_def] at hm; rw [twoFactorSet1_def]
      fin_cases x <;> fin_cases y <;> first | exact absurd hxy h00 | (revert hm; decide)) h₁ h₂ ih

private lemma unique_psf_aux : ∀ n : ℕ, PsfUniqueBelow n := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro w hlen hw π₁ π₂ π₁' π₂' h₁ h₂
  have ih' : PsfUniqueBelow w.length := ih w.length hlen
  have ihω : PsfUniqueBelow (omegaWord w).length := by
    simpa [show (omegaWord w).length = w.length by simp [omegaWord_def, thetaWord_def]] using ih'
  rcases factK_two_subset_of_mem_pclSet hw with hs1 | hs2 | hs3 | hs4
  · exact unique_psf_of_s1 hw hs1 h₁ h₂ ih'
  · exact unique_psf_of_s2 hw hs2 h₁ h₂ ih'
  · obtain ⟨h2, h1⟩ := unique_psf_of_s1 (omegaWord_mem_pclSet_iff.mpr hw)
      (factK_two_subset_twoFactorSet1_omegaWord_iff.mpr hs3) (psf_omegaWord h₁)
      (psf_omegaWord h₂) ihω
    exact ⟨thetaWord_injective h1, thetaWord_injective h2⟩
  · obtain ⟨h2, h1⟩ := unique_psf_of_s2 (omegaWord_mem_pclSet_iff.mpr hw)
      (factK_two_subset_twoFactorSet2_omegaWord_iff.mpr hs4) (psf_omegaWord h₁)
      (psf_omegaWord h₂) ihω
    exact ⟨thetaWord_injective h1, thetaWord_injective h2⟩

/-- Uniqueness of palindromic special factorizations: every word `w ∈ pclSet` has a unique
decomposition `w = a π₁ b π₂ c` with palindromes `π₁` and `π₂`. -/
theorem unique_palindromicSpecialFactorization_of_mem_pclSet
    {w π₁ π₂ π₁' π₂' : List (Fin 3)} (hw : w ∈ pclSet)
    (h₁ : IsPalindromicSpecialFactorization w π₁ π₂)
    (h₂ : IsPalindromicSpecialFactorization w π₁' π₂') : π₁ = π₁' ∧ π₂ = π₂' :=
  unique_psf_aux (w.length + 1) w (Nat.lt_succ_self _) hw π₁ π₂ π₁' π₂' h₁ h₂

end Uniqueness

end Papers.arxiv_2406_16410

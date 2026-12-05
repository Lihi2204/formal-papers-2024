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

public import PaperLib.Combinatorics.Words.Palindrome
public import PaperLib.Combinatorics.Words.PalindromicClosure
public import PaperLib.Combinatorics.Words.Standardization
import Mathlib.Tactic.FinCases

/-!
# Ternary Alphabet, Special Factorizations, and Word Symmetries

This module formalizes the foundational definitions and Section 2–3 setup from Lapointe and
Plourde-Hébert, *"Perfectly Clustering Words and Iterated Palindromes over a Ternary Alphabet"*
(`arXiv:2406.16410`, EPTCS 403, 2024, pp. 134–138), under standard Lean axioms.

## Main declarations

- `letA`, `letB`, `letC`: the ordered ternary alphabet $a < b < c$ modeled on `Fin 3`, with basic
  order and distinctness lemmas (`letA_lt_letB`, `letB_lt_letC`, `letA_lt_letC`, `letA_ne_letB`,
  `letA_ne_letC`, `letB_ne_letC`, `fin3_cases`).
- `parikhVector`, `alph`, `fact`, `factK`: Section 2.1 word invariants (`List.abelianVector`,
  alphabet support `Finset`, factor set `List.infixes`, and length-$k$ factors).
- `IsSpecialFactorization`, `IsPalindromicSpecialFactorization`,
  `HasPalindromicSpecialFactorization`, `pclSet`, `P1Set`, `P2Set`: Section 2.2 and Section 3
  special factorizations $w = a \pi_1 b \pi_2 c$, perfectly clustering Lyndon set $\mathcal{P}$,
  and factor palindrome sets $P_1, P_2$.
- `thetaLetter`, `thetaWord`, `omegaWord`, `omegaWord_mem_pclSet_iff`,
  `thetaWord_mem_P1Set_iff_mem_P2Set`, `P1Set_eq_theta_P2Set`: Section 3 alphabet involution
  $\theta$ ($a \leftrightarrow c$, $b \mapsto b$), antimorphism $\omega = R \circ \theta$,
  invariance of $\mathcal{P}$ under $\omega$, and the duality lemma $P_1 = \theta(P_2)$.
- Concrete examples from Sections 2–4: `ex_acbcbbcbc_mem_pclSet`, `ex_bcb_mem_P2Set`,
  `ex_abac_mem_pclSet`, `ex_acbc_mem_pclSet`, `ex_cac_mem_P1Set_inter_P2Set`,
  `ex_bacab_mem_P1Set`, and `ex_iteratedPal_abba`.
-/

public section

namespace Papers.arxiv_2406_16410

/-! ### Ternary alphabet `Fin 3` -/

section Alphabet

/-- The smallest letter $a$ of the ordered ternary alphabet $\{a < b < c\} = \mathrm{Fin}\,3$. -/
abbrev letA : Fin 3 := 0

/-- The middle letter $b$ of the ordered ternary alphabet $\{a < b < c\} = \mathrm{Fin}\,3$. -/
abbrev letB : Fin 3 := 1

/-- The largest letter $c$ of the ordered ternary alphabet $\{a < b < c\} = \mathrm{Fin}\,3$. -/
abbrev letC : Fin 3 := 2

/-- Strict order $a < b$ in `Fin 3`. -/
theorem letA_lt_letB : letA < letB := by decide

/-- Strict order $b < c$ in `Fin 3`. -/
theorem letB_lt_letC : letB < letC := by decide

/-- Strict order $a < c$ in `Fin 3`. -/
theorem letA_lt_letC : letA < letC := by decide

/-- Distinctness $a \neq b$ in `Fin 3`. -/
theorem letA_ne_letB : letA ≠ letB := by decide

/-- Distinctness $a \neq c$ in `Fin 3`. -/
theorem letA_ne_letC : letA ≠ letC := by decide

/-- Distinctness $b \neq c$ in `Fin 3`. -/
theorem letB_ne_letC : letB ≠ letC := by decide

/-- Exhaustive case split on `Fin 3` into `letA`, `letB`, `letC`. -/
theorem fin3_cases (x : Fin 3) : x = letA ∨ x = letB ∨ x = letC := by
  fin_cases x <;> simp

end Alphabet

/-! ### Section 2.1: Words, Parikh vectors, alphabets, and factors -/

section WordBasics

/-- The Parikh vector $(|w|_a, |w|_b, |w|_c)$ of a ternary word `w : List (Fin 3)`, represented
canonically as `w.abelianVector : Fin 3 →₀ ℕ`. -/
def parikhVector (w : List (Fin 3)) : Fin 3 →₀ ℕ :=
  w.abelianVector

/-- Definitional expansion of `parikhVector`. -/
lemma parikhVector_def (w : List (Fin 3)) : parikhVector w = w.abelianVector := by
  unfold parikhVector; rfl

/-- Evaluation of `parikhVector w` at a letter `x` equals the letter count `w.count x`. -/
@[simp, grind =]
theorem parikhVector_apply (w : List (Fin 3)) (x : Fin 3) : parikhVector w x = w.count x := by
  rw [parikhVector_def]
  exact w.abelianVector_apply x

/-- The set $\mathrm{Alph}(w)$ of letters occurring in `w : List (Fin 3)`. -/
def alph (w : List (Fin 3)) : Finset (Fin 3) :=
  w.toFinset

/-- Definitional expansion of `alph`. -/
lemma alph_def (w : List (Fin 3)) : alph w = w.toFinset := by
  unfold alph; rfl

/-- Membership in `alph w` coincides with list membership in `w`. -/
@[simp, grind =]
theorem mem_alph_iff {x : Fin 3} {w : List (Fin 3)} : x ∈ alph w ↔ x ∈ w := by
  simp [alph_def]

/-- Membership in `alph w` is equivalent to having at least one occurrence in `w`. -/
theorem mem_alph_iff_count_pos {x : Fin 3} {w : List (Fin 3)} :
    x ∈ alph w ↔ 1 ≤ w.count x := by
  simp [mem_alph_iff]

/-- The finite set $\mathrm{Fact}(w)$ of all contiguous factors of `w : List (Fin 3)`. -/
def fact (w : List (Fin 3)) : Finset (List (Fin 3)) :=
  w.infixes

/-- Definitional expansion of `fact`. -/
lemma fact_def (w : List (Fin 3)) : fact w = w.infixes := by
  unfold fact; rfl

/-- Membership in `fact w` coincides with the contiguous infix relation `u <:+: w`. -/
@[simp, grind =]
theorem mem_fact_iff {u w : List (Fin 3)} : u ∈ fact w ↔ u <:+: w := by
  simp [fact_def]

/-- The finite set $\mathrm{Fact}_k(w)$ of all contiguous factors of length `k` of `w`. -/
def factK (k : ℕ) (w : List (Fin 3)) : Finset (List (Fin 3)) :=
  w.infixes.filter fun u ↦ u.length = k

/-- Definitional expansion of `factK`. -/
lemma factK_def (k : ℕ) (w : List (Fin 3)) :
    factK k w = w.infixes.filter fun u ↦ u.length = k := by
  unfold factK; rfl

/-- Membership in `factK k w` means `u <:+: w` and `u.length = k`. -/
@[simp, grind =]
theorem mem_factK_iff {k : ℕ} {u w : List (Fin 3)} :
    u ∈ factK k w ↔ u <:+: w ∧ u.length = k := by
  simp [factK_def]

end WordBasics

/-! ### Section 2.2: Special factorizations and palindrome sets `pclSet`, `P1Set`, `P2Set` -/

section SpecialFactorizations

/-- A special factorization of a ternary word `w` is a decomposition
$w = a \pi_1 b \pi_2 c$. -/
def IsSpecialFactorization (w π₁ π₂ : List (Fin 3)) : Prop :=
  w = [letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]

/-- Definitional expansion of `IsSpecialFactorization`. -/
lemma isSpecialFactorization_def (w π₁ π₂ : List (Fin 3)) :
    IsSpecialFactorization w π₁ π₂ = (w = [letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) := by
  unfold IsSpecialFactorization; rfl

/-- Equivalence characterization of `IsSpecialFactorization`. -/
lemma isSpecialFactorization_iff {w π₁ π₂ : List (Fin 3)} :
    IsSpecialFactorization w π₁ π₂ ↔ w = [letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC] := by
  unfold IsSpecialFactorization; rfl

/-- A special factorization $w = a \pi_1 b \pi_2 c$ is palindromic if both $\pi_1$ and $\pi_2$
are palindromes. -/
def IsPalindromicSpecialFactorization (w π₁ π₂ : List (Fin 3)) : Prop :=
  π₁.Palindrome ∧ π₂.Palindrome ∧ IsSpecialFactorization w π₁ π₂

/-- Definitional expansion of `IsPalindromicSpecialFactorization`. -/
lemma isPalindromicSpecialFactorization_def (w π₁ π₂ : List (Fin 3)) :
    IsPalindromicSpecialFactorization w π₁ π₂ =
      (π₁.Palindrome ∧ π₂.Palindrome ∧ IsSpecialFactorization w π₁ π₂) := by
  unfold IsPalindromicSpecialFactorization; rfl

/-- Equivalence characterization of `IsPalindromicSpecialFactorization`. -/
lemma isPalindromicSpecialFactorization_iff {w π₁ π₂ : List (Fin 3)} :
    IsPalindromicSpecialFactorization w π₁ π₂ ↔
      π₁.Palindrome ∧ π₂.Palindrome ∧ IsSpecialFactorization w π₁ π₂ := by
  unfold IsPalindromicSpecialFactorization; rfl

/-- Existence of a palindromic special factorization for `w : List (Fin 3)`. -/
def HasPalindromicSpecialFactorization (w : List (Fin 3)) : Prop :=
  ∃ π₁ π₂, IsPalindromicSpecialFactorization w π₁ π₂

/-- Definitional expansion of `HasPalindromicSpecialFactorization`. -/
lemma hasPalindromicSpecialFactorization_def (w : List (Fin 3)) :
    HasPalindromicSpecialFactorization w =
      ∃ π₁ π₂, IsPalindromicSpecialFactorization w π₁ π₂ := by
  unfold HasPalindromicSpecialFactorization; rfl

/-- Equivalence characterization of `HasPalindromicSpecialFactorization`. -/
lemma hasPalindromicSpecialFactorization_iff {w : List (Fin 3)} :
    HasPalindromicSpecialFactorization w ↔
      ∃ π₁ π₂, IsPalindromicSpecialFactorization w π₁ π₂ := by
  unfold HasPalindromicSpecialFactorization; rfl

/-- The set $\mathcal{P}$ of perfectly clustering Lyndon words over `Fin 3`, defined via the
Lapointe–Reutenauer characterization as products of two palindromes admitting a palindromic
special factorization. -/
def pclSet : Set (List (Fin 3)) :=
  {w | w.IsTwoPalindrome ∧ HasPalindromicSpecialFactorization w}

/-- Definitional expansion of `pclSet`. -/
lemma pclSet_def :
    pclSet = {w | w.IsTwoPalindrome ∧ HasPalindromicSpecialFactorization w} := by
  unfold pclSet; rfl

/-- Membership characterization of `pclSet`. -/
theorem mem_pclSet_iff {w : List (Fin 3)} :
    w ∈ pclSet ↔ w.IsTwoPalindrome ∧ HasPalindromicSpecialFactorization w := by
  unfold pclSet; rfl

/-- The set $P_1 = \{\pi_1 \mid a \pi_1 b \pi_2 c \in \mathcal{P}\}$ of palindromes appearing as
the first special factor of a word in $\mathcal{P}$. -/
def P1Set : Set (List (Fin 3)) :=
  {π₁ | ∃ π₂, π₁.Palindrome ∧ π₂.Palindrome ∧
    ([letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) ∈ pclSet}

/-- Definitional expansion of `P1Set`. -/
lemma P1Set_def :
    P1Set = {π₁ | ∃ π₂, π₁.Palindrome ∧ π₂.Palindrome ∧
      ([letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) ∈ pclSet} := by
  unfold P1Set; rfl

/-- Membership characterization of `P1Set`. -/
theorem mem_P1Set_iff {π₁ : List (Fin 3)} :
    π₁ ∈ P1Set ↔
      ∃ π₂, π₁.Palindrome ∧ π₂.Palindrome ∧
        ([letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) ∈ pclSet := by
  unfold P1Set; rfl

/-- The set $P_2 = \{\pi_2 \mid a \pi_1 b \pi_2 c \in \mathcal{P}\}$ of palindromes appearing as
the second special factor of a word in $\mathcal{P}$. -/
def P2Set : Set (List (Fin 3)) :=
  {π₂ | ∃ π₁, π₁.Palindrome ∧ π₂.Palindrome ∧
    ([letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) ∈ pclSet}

/-- Definitional expansion of `P2Set`. -/
lemma P2Set_def :
    P2Set = {π₂ | ∃ π₁, π₁.Palindrome ∧ π₂.Palindrome ∧
      ([letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) ∈ pclSet} := by
  unfold P2Set; rfl

/-- Membership characterization of `P2Set`. -/
theorem mem_P2Set_iff {π₂ : List (Fin 3)} :
    π₂ ∈ P2Set ↔
      ∃ π₁, π₁.Palindrome ∧ π₂.Palindrome ∧
        ([letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) ∈ pclSet := by
  unfold P2Set; rfl

/-- Every word in `P1Set` is a palindrome. -/
theorem palindrome_of_mem_P1Set {p : List (Fin 3)} (hp : p ∈ P1Set) : p.Palindrome :=
  let ⟨_, hp_pal, _, _⟩ := mem_P1Set_iff.mp hp
  hp_pal

/-- Every word in `P2Set` is a palindrome. -/
theorem palindrome_of_mem_P2Set {p : List (Fin 3)} (hp : p ∈ P2Set) : p.Palindrome :=
  let ⟨_, _, hp_pal, _⟩ := mem_P2Set_iff.mp hp
  hp_pal

/-- Any first palindrome factor in a palindromic special factorization of a word in `pclSet`
belongs to `P1Set`. -/
theorem mem_P1Set_of_isPalindromicSpecialFactorization {w π₁ π₂ : List (Fin 3)}
    (hw : w ∈ pclSet) (hfac : IsPalindromicSpecialFactorization w π₁ π₂) : π₁ ∈ P1Set := by
  rcases isPalindromicSpecialFactorization_iff.mp hfac with ⟨hπ₁, hπ₂, hspec⟩
  rw [isSpecialFactorization_iff] at hspec
  subst hspec
  exact mem_P1Set_iff.mpr ⟨π₂, hπ₁, hπ₂, hw⟩

/-- Any second palindrome factor in a palindromic special factorization of a word in `pclSet`
belongs to `P2Set`. -/
theorem mem_P2Set_of_isPalindromicSpecialFactorization {w π₁ π₂ : List (Fin 3)}
    (hw : w ∈ pclSet) (hfac : IsPalindromicSpecialFactorization w π₁ π₂) : π₂ ∈ P2Set := by
  rcases isPalindromicSpecialFactorization_iff.mp hfac with ⟨hπ₁, hπ₂, hspec⟩
  rw [isSpecialFactorization_iff] at hspec
  subst hspec
  exact mem_P2Set_iff.mpr ⟨π₁, hπ₁, hπ₂, hw⟩

end SpecialFactorizations

/-! ### Section 3: Morphism `thetaWord`, antimorphism `omegaWord`, and
`P1Set = thetaWord '' P2Set` -/

section Symmetries

/-- The letter involution $\theta$ on `Fin 3` exchanging $a \leftrightarrow c$ and fixing $b$. -/
def thetaLetter (x : Fin 3) : Fin 3 :=
  match x with
  | 0 => 2
  | 1 => 1
  | 2 => 0

/-- Definitional expansion of `thetaLetter`. -/
lemma thetaLetter_def (x : Fin 3) :
    thetaLetter x = match x with | 0 => 2 | 1 => 1 | 2 => 0 := by
  unfold thetaLetter; rfl

/-- $\theta(a) = c$. -/
@[simp, grind =]
lemma thetaLetter_zero : thetaLetter 0 = 2 := by
  unfold thetaLetter; rfl

/-- $\theta(b) = b$. -/
@[simp, grind =]
lemma thetaLetter_one : thetaLetter 1 = 1 := by
  unfold thetaLetter; rfl

/-- $\theta(c) = a$. -/
@[simp, grind =]
lemma thetaLetter_two : thetaLetter 2 = 0 := by
  unfold thetaLetter; rfl

/-- $\theta$ is an involution on `Fin 3`. -/
@[simp, grind =]
theorem thetaLetter_thetaLetter (x : Fin 3) : thetaLetter (thetaLetter x) = x := by
  fin_cases x <;> rfl

/-- `thetaLetter` is involutive. -/
theorem thetaLetter_involutive : Function.Involutive thetaLetter :=
  thetaLetter_thetaLetter

/-- `thetaLetter` is injective. -/
theorem thetaLetter_injective : Function.Injective thetaLetter :=
  thetaLetter_involutive.injective

/-- `thetaLetter` strictly reverses the order on `Fin 3`. -/
theorem strictAnti_thetaLetter : StrictAnti thetaLetter := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> revert hxy <;> decide

/-- The letter-exchanging morphism $\theta : (\mathrm{Fin}\,3)^* \to (\mathrm{Fin}\,3)^*$. -/
def thetaWord (w : List (Fin 3)) : List (Fin 3) :=
  w.map thetaLetter

/-- Definitional expansion of `thetaWord`. -/
lemma thetaWord_def (w : List (Fin 3)) : thetaWord w = w.map thetaLetter := by
  unfold thetaWord; rfl

/-- `thetaWord [] = []`. -/
@[simp, grind =]
lemma thetaWord_nil : thetaWord [] = [] := by
  unfold thetaWord; rfl

/-- `thetaWord (x :: w) = thetaLetter x :: thetaWord w`. -/
@[simp, grind =]
lemma thetaWord_cons (x : Fin 3) (w : List (Fin 3)) :
    thetaWord (x :: w) = thetaLetter x :: thetaWord w := by
  unfold thetaWord; rfl

/-- `thetaWord` distributes over concatenation. -/
@[simp, grind =]
lemma thetaWord_append (u v : List (Fin 3)) :
    thetaWord (u ++ v) = thetaWord u ++ thetaWord v := by
  rw [thetaWord_def, thetaWord_def, thetaWord_def]
  exact List.map_append

/-- `thetaWord` commutes with reversal. -/
theorem thetaWord_reverse (w : List (Fin 3)) : (thetaWord w).reverse = thetaWord w.reverse := by
  rw [thetaWord_def, thetaWord_def]
  exact List.map_reverse.symm

/-- `thetaWord` is an involution on words. -/
@[simp, grind =]
theorem thetaWord_thetaWord (w : List (Fin 3)) : thetaWord (thetaWord w) = w := by
  simp [thetaWord_def, List.map_map, Function.comp_def]

/-- `thetaWord` is involutive. -/
theorem thetaWord_involutive : Function.Involutive thetaWord :=
  thetaWord_thetaWord

/-- `thetaWord` is injective. -/
theorem thetaWord_injective : Function.Injective thetaWord :=
  thetaWord_involutive.injective

/-- The antimorphism $\omega = R \circ \theta$ on ternary words. -/
def omegaWord (w : List (Fin 3)) : List (Fin 3) :=
  (thetaWord w).reverse

/-- Definitional expansion of `omegaWord`. -/
lemma omegaWord_def (w : List (Fin 3)) : omegaWord w = (thetaWord w).reverse := by
  unfold omegaWord; rfl

/-- `omegaWord [] = []`. -/
@[simp, grind =]
lemma omegaWord_nil : omegaWord [] = [] := by
  unfold omegaWord; simp

/-- `omegaWord [x] = [thetaLetter x]`. -/
lemma omegaWord_singleton (x : Fin 3) : omegaWord [x] = [thetaLetter x] := by
  unfold omegaWord; simp

/-- `omegaWord (x :: w) = omegaWord w ++ [thetaLetter x]`. -/
@[simp, grind =]
lemma omegaWord_cons (x : Fin 3) (w : List (Fin 3)) :
    omegaWord (x :: w) = omegaWord w ++ [thetaLetter x] := by
  simp [omegaWord_def]

/-- `omegaWord` reverses concatenation order. -/
@[simp, grind =]
lemma omegaWord_append (u v : List (Fin 3)) :
    omegaWord (u ++ v) = omegaWord v ++ omegaWord u := by
  simp [omegaWord_def]

/-- Reversing `omegaWord w` recovers `thetaWord w`. -/
theorem omegaWord_reverse (w : List (Fin 3)) : (omegaWord w).reverse = thetaWord w := by
  simp [omegaWord_def]

/-- `omegaWord` is an involution on words. -/
@[simp, grind =]
theorem omegaWord_omegaWord (w : List (Fin 3)) : omegaWord (omegaWord w) = w := by
  simp [omegaWord_def, thetaWord_reverse]

/-- `omegaWord` is involutive. -/
theorem omegaWord_involutive : Function.Involutive omegaWord :=
  omegaWord_omegaWord

/-- `omegaWord` is injective. -/
theorem omegaWord_injective : Function.Injective omegaWord :=
  omegaWord_involutive.injective

/-- `thetaWord` preserves and reflects palindromes. -/
@[simp, grind =]
theorem palindrome_thetaWord_iff {w : List (Fin 3)} :
    (thetaWord w).Palindrome ↔ w.Palindrome := by
  refine ⟨fun h ↦ List.Palindrome.of_reverse_eq ?_, fun h ↦ List.Palindrome.of_reverse_eq ?_⟩
  · apply thetaWord_injective
    rw [← thetaWord_reverse]
    exact h.reverse_eq
  · rw [thetaWord_reverse, h.reverse_eq]

/-- `omegaWord` preserves and reflects palindromes. -/
@[simp, grind =]
theorem palindrome_omegaWord_iff {w : List (Fin 3)} :
    (omegaWord w).Palindrome ↔ w.Palindrome := by
  refine ⟨fun h ↦ palindrome_thetaWord_iff.mp (List.Palindrome.of_reverse_eq ?_),
    fun h ↦ List.Palindrome.of_reverse_eq ?_⟩
  · have hr := h.reverse_eq
    rw [omegaWord_def, List.reverse_reverse] at hr
    exact hr.symm
  · have hr := (palindrome_thetaWord_iff.mpr h).reverse_eq
    rw [omegaWord_def, List.reverse_reverse]
    exact hr.symm

/-- On a palindrome `p`, `omegaWord p` coincides with `thetaWord p`. -/
theorem omegaWord_eq_thetaWord_of_palindrome {p : List (Fin 3)} (hp : p.Palindrome) :
    omegaWord p = thetaWord p := by
  rw [omegaWord_def]
  exact (palindrome_thetaWord_iff.mpr hp).reverse_eq

/-- `thetaWord` preserves and reflects products of two palindromes. -/
@[simp, grind =]
theorem isTwoPalindrome_thetaWord_iff {w : List (Fin 3)} :
    (thetaWord w).IsTwoPalindrome ↔ w.IsTwoPalindrome := by
  rw [thetaWord_def]
  exact List.isTwoPalindrome_map_iff_of_injective thetaLetter_injective

/-- `omegaWord` preserves and reflects products of two palindromes. -/
@[simp, grind =]
theorem isTwoPalindrome_omegaWord_iff {w : List (Fin 3)} :
    (omegaWord w).IsTwoPalindrome ↔ w.IsTwoPalindrome := by
  rw [omegaWord_def, List.isTwoPalindrome_reverse_iff]
  exact isTwoPalindrome_thetaWord_iff

private lemma hasPalindromicSpecialFactorization_omegaWord_of {w : List (Fin 3)}
    (hw : HasPalindromicSpecialFactorization w) :
    HasPalindromicSpecialFactorization (omegaWord w) := by
  rcases hasPalindromicSpecialFactorization_iff.mp hw with ⟨π₁, π₂, hfac⟩
  rcases isPalindromicSpecialFactorization_iff.mp hfac with ⟨hπ₁, hπ₂, hspec⟩
  rw [isSpecialFactorization_iff] at hspec
  refine hasPalindromicSpecialFactorization_iff.mpr
    ⟨thetaWord π₂, thetaWord π₁, palindrome_thetaWord_iff.mpr hπ₂,
      palindrome_thetaWord_iff.mpr hπ₁, ?_⟩
  rw [isSpecialFactorization_iff, hspec]
  simp [omegaWord_eq_thetaWord_of_palindrome hπ₁,
    omegaWord_eq_thetaWord_of_palindrome hπ₂, List.append_assoc]

/-- `omegaWord` preserves and reflects the existence of a palindromic special factorization. -/
theorem hasPalindromicSpecialFactorization_omegaWord_iff {w : List (Fin 3)} :
    HasPalindromicSpecialFactorization (omegaWord w) ↔ HasPalindromicSpecialFactorization w := by
  refine ⟨fun h ↦ ?_, hasPalindromicSpecialFactorization_omegaWord_of⟩
  simpa using hasPalindromicSpecialFactorization_omegaWord_of h

/-- Invariance of `pclSet` under the antimorphism $\omega = R \circ \theta$. -/
theorem omegaWord_mem_pclSet_iff {w : List (Fin 3)} : omegaWord w ∈ pclSet ↔ w ∈ pclSet := by
  simp only [mem_pclSet_iff, isTwoPalindrome_omegaWord_iff,
    hasPalindromicSpecialFactorization_omegaWord_iff]

/-- Lemma `\ref{theta}` (pointwise duality): `thetaWord p ∈ P1Set` if and only if
`p ∈ P2Set`. -/
theorem thetaWord_mem_P1Set_iff_mem_P2Set {p : List (Fin 3)} :
    thetaWord p ∈ P1Set ↔ p ∈ P2Set := by
  constructor
  · intro hp
    rcases mem_P1Set_iff.mp hp with ⟨u, hθp, hu, hw⟩
    have hp_pal : p.Palindrome := palindrome_thetaWord_iff.mp hθp
    have hw' : omegaWord ([letA] ++ thetaWord p ++ [letB] ++ u ++ [letC]) ∈ pclSet :=
      omegaWord_mem_pclSet_iff.mpr hw
    have heq : omegaWord ([letA] ++ thetaWord p ++ [letB] ++ u ++ [letC]) =
        [letA] ++ thetaWord u ++ [letB] ++ p ++ [letC] := by
      simp [omegaWord_eq_thetaWord_of_palindrome hu,
        omegaWord_eq_thetaWord_of_palindrome hθp, List.append_assoc]
    rw [heq] at hw'
    exact mem_P2Set_iff.mpr ⟨thetaWord u, palindrome_thetaWord_iff.mpr hu, hp_pal, hw'⟩
  · intro hp
    rcases mem_P2Set_iff.mp hp with ⟨u, hu, hp_pal, hw⟩
    have hw' : omegaWord ([letA] ++ u ++ [letB] ++ p ++ [letC]) ∈ pclSet :=
      omegaWord_mem_pclSet_iff.mpr hw
    have heq : omegaWord ([letA] ++ u ++ [letB] ++ p ++ [letC]) =
        [letA] ++ thetaWord p ++ [letB] ++ thetaWord u ++ [letC] := by
      simp [omegaWord_eq_thetaWord_of_palindrome hu,
        omegaWord_eq_thetaWord_of_palindrome hp_pal, List.append_assoc]
    rw [heq] at hw'
    exact mem_P1Set_iff.mpr
      ⟨thetaWord u, palindrome_thetaWord_iff.mpr hp_pal, palindrome_thetaWord_iff.mpr hu, hw'⟩

/-- Pointwise dual form of Lemma `\ref{theta}`: `thetaWord p ∈ P2Set` if and only if
`p ∈ P1Set`. -/
theorem thetaWord_mem_P2Set_iff_mem_P1Set {p : List (Fin 3)} :
    thetaWord p ∈ P2Set ↔ p ∈ P1Set := by
  have h := thetaWord_mem_P1Set_iff_mem_P2Set (p := thetaWord p)
  simpa using h.symm

/-- Lemma `\ref{theta}`: $P_1 = \theta(P_2)$. -/
theorem P1Set_eq_theta_P2Set : P1Set = thetaWord '' P2Set := by
  ext q
  constructor
  · intro hq
    refine ⟨thetaWord q, ?_, thetaWord_thetaWord q⟩
    exact thetaWord_mem_P1Set_iff_mem_P2Set.mp (by simpa using hq)
  · rintro ⟨p, hp, rfl⟩
    exact thetaWord_mem_P1Set_iff_mem_P2Set.mpr hp

/-- Dual form of Lemma `\ref{theta}`: $P_2 = \theta(P_1)$. -/
theorem P2Set_eq_theta_P1Set : P2Set = thetaWord '' P1Set := by
  ext q
  constructor
  · intro hq
    refine ⟨thetaWord q, ?_, thetaWord_thetaWord q⟩
    exact thetaWord_mem_P2Set_iff_mem_P1Set.mp (by simpa using hq)
  · rintro ⟨p, hp, rfl⟩
    exact thetaWord_mem_P2Set_iff_mem_P1Set.mpr hp

end Symmetries

/-! ### Concrete witnesses from Sections 2–4 -/

section ConcreteWitnesses

/-- The word `acbcbbcbc` belongs to `pclSet` (`a · cbc · b · bcb · c`). -/
theorem ex_acbcbbcbc_mem_pclSet :
    ([0, 2, 1, 2, 1, 1, 2, 1, 2] : List (Fin 3)) ∈ pclSet := by
  refine mem_pclSet_iff.mpr ⟨?_, ?_⟩
  · exact List.isTwoPalindrome_iff.mpr
      ⟨[0], [2, 1, 2, 1, 1, 2, 1, 2], List.Palindrome.singleton 0,
        List.Palindrome.of_reverse_eq (by decide), by decide⟩
  · exact hasPalindromicSpecialFactorization_iff.mpr ⟨[2, 1, 2], [1, 2, 1],
      List.Palindrome.of_reverse_eq (by decide),
      List.Palindrome.of_reverse_eq (by decide),
      isSpecialFactorization_iff.mpr (by decide)⟩

/-- The palindrome `bcb` belongs to `P2Set`. -/
theorem ex_bcb_mem_P2Set : ([1, 2, 1] : List (Fin 3)) ∈ P2Set :=
  mem_P2Set_iff.mpr ⟨[2, 1, 2], List.Palindrome.of_reverse_eq (by decide),
    List.Palindrome.of_reverse_eq (by decide), ex_acbcbbcbc_mem_pclSet⟩

/-- The word `abac = a · ε · b · a · c` belongs to `pclSet`. -/
theorem ex_abac_mem_pclSet : ([0, 1, 0, 2] : List (Fin 3)) ∈ pclSet := by
  refine mem_pclSet_iff.mpr ⟨?_, ?_⟩
  · exact List.isTwoPalindrome_iff.mpr
      ⟨[0, 1, 0], [2], List.Palindrome.of_reverse_eq (by decide),
        List.Palindrome.singleton 2, by decide⟩
  · exact hasPalindromicSpecialFactorization_iff.mpr ⟨[], [0], List.Palindrome.nil,
      List.Palindrome.singleton 0, isSpecialFactorization_iff.mpr (by decide)⟩

/-- The word `acbc = a · c · b · ε · c` belongs to `pclSet`. -/
theorem ex_acbc_mem_pclSet : ([0, 2, 1, 2] : List (Fin 3)) ∈ pclSet := by
  refine mem_pclSet_iff.mpr ⟨?_, ?_⟩
  · exact List.isTwoPalindrome_iff.mpr
      ⟨[0], [2, 1, 2], List.Palindrome.singleton 0,
        List.Palindrome.of_reverse_eq (by decide), by decide⟩
  · exact hasPalindromicSpecialFactorization_iff.mpr ⟨[2], [], List.Palindrome.singleton 2,
      List.Palindrome.nil, isSpecialFactorization_iff.mpr (by decide)⟩

/-- The word `acacbc = a · cac · b · ε · c` belongs to `pclSet`. -/
theorem ex_acacbc_mem_pclSet : ([0, 2, 0, 2, 1, 2] : List (Fin 3)) ∈ pclSet := by
  refine mem_pclSet_iff.mpr ⟨?_, ?_⟩
  · exact List.isTwoPalindrome_iff.mpr
      ⟨[0, 2, 0], [2, 1, 2], List.Palindrome.of_reverse_eq (by decide),
        List.Palindrome.of_reverse_eq (by decide), by decide⟩
  · exact hasPalindromicSpecialFactorization_iff.mpr ⟨[2, 0, 2], [],
      List.Palindrome.of_reverse_eq (by decide), List.Palindrome.nil,
      isSpecialFactorization_iff.mpr (by decide)⟩

/-- The word `acbcacc = a · c · b · cac · c` belongs to `pclSet`. -/
theorem ex_acbcacc_mem_pclSet : ([0, 2, 1, 2, 0, 2, 2] : List (Fin 3)) ∈ pclSet := by
  refine mem_pclSet_iff.mpr ⟨?_, ?_⟩
  · exact List.isTwoPalindrome_iff.mpr
      ⟨[0, 2, 1, 2, 0], [2, 2], List.Palindrome.of_reverse_eq (by decide),
        List.Palindrome.of_reverse_eq (by decide), by decide⟩
  · exact hasPalindromicSpecialFactorization_iff.mpr ⟨[2], [2, 0, 2],
      List.Palindrome.singleton 2, List.Palindrome.of_reverse_eq (by decide),
      isSpecialFactorization_iff.mpr (by decide)⟩

/-- The palindrome `cac` belongs to $P_1 \cap P_2$. -/
theorem ex_cac_mem_P1Set_inter_P2Set : ([2, 0, 2] : List (Fin 3)) ∈ P1Set ∩ P2Set := by
  refine ⟨?_, ?_⟩
  · exact mem_P1Set_iff.mpr ⟨[], List.Palindrome.of_reverse_eq (by decide),
      List.Palindrome.nil, ex_acacbc_mem_pclSet⟩
  · exact mem_P2Set_iff.mpr ⟨[2], List.Palindrome.singleton 2,
      List.Palindrome.of_reverse_eq (by decide), ex_acbcacc_mem_pclSet⟩

/-- The word `abacabbac = a · bacab · b · a · c` belongs to `pclSet`. -/
theorem ex_abacabbac_mem_pclSet : ([0, 1, 0, 2, 0, 1, 1, 0, 2] : List (Fin 3)) ∈ pclSet := by
  refine mem_pclSet_iff.mpr ⟨?_, ?_⟩
  · exact List.isTwoPalindrome_iff.mpr
      ⟨[0, 1, 0], [2, 0, 1, 1, 0, 2], List.Palindrome.of_reverse_eq (by decide),
        List.Palindrome.of_reverse_eq (by decide), by decide⟩
  · exact hasPalindromicSpecialFactorization_iff.mpr ⟨[1, 0, 2, 0, 1], [0],
      List.Palindrome.of_reverse_eq (by decide), List.Palindrome.singleton 0,
      isSpecialFactorization_iff.mpr (by decide)⟩

/-- The palindrome `bacab` belongs to `P1Set`. -/
theorem ex_bacab_mem_P1Set : ([1, 0, 2, 0, 1] : List (Fin 3)) ∈ P1Set :=
  mem_P1Set_iff.mpr ⟨[0], List.Palindrome.of_reverse_eq (by decide),
    List.Palindrome.singleton 0, ex_abacabbac_mem_pclSet⟩

/-- Iterated palindrome example: $\mathrm{Pal}(abba) = ababaababa$. -/
theorem ex_iteratedPal_abba :
    List.iteratedPal ([0, 1, 1, 0] : List (Fin 3)) = [0, 1, 0, 1, 0, 0, 1, 0, 1, 0] := by
  have h1 : List.iteratedPal ([0, 1] : List (Fin 3)) = [0, 1, 0] := by
    rw [show ([0, 1] : List (Fin 3)) = [0] ++ [1] by rfl, List.iteratedPal_append_singleton,
      List.iteratedPal_singleton, List.singleton_append, List.rightPalClosure_cons]
    have hnot : ¬ ([0, 1] : List (Fin 3)).Palindrome := by
      intro h; have := h.reverse_eq; revert this; decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), List.rightPalClosure_cons]
    have hpal : ([1] : List (Fin 3)).Palindrome := List.Palindrome.singleton 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpal h)]
    rfl
  have h2 : List.iteratedPal ([0, 1, 1] : List (Fin 3)) = [0, 1, 0, 1, 0] := by
    rw [show ([0, 1, 1] : List (Fin 3)) = [0, 1] ++ [1] by rfl, List.iteratedPal_append_singleton,
      h1]
    change List.rightPalClosure ([0, 1, 0, 1] : List (Fin 3)) = [0, 1, 0, 1, 0]
    rw [List.rightPalClosure_cons]
    have hnot1 : ¬ ([0, 1, 0, 1] : List (Fin 3)).Palindrome := by
      intro h; have := h.reverse_eq; revert this; decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), List.rightPalClosure_cons]
    have hpal1 : ([1, 0, 1] : List (Fin 3)).Palindrome :=
      List.Palindrome.of_reverse_eq (by decide)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpal1 h)]
    rfl
  rw [show ([0, 1, 1, 0] : List (Fin 3)) = [0, 1, 1] ++ [0] by rfl,
    List.iteratedPal_append_singleton, h2]
  change List.rightPalClosure ([0, 1, 0, 1, 0, 0] : List (Fin 3)) =
    [0, 1, 0, 1, 0, 0, 1, 0, 1, 0]
  have hnot2 : ¬ ([0, 1, 0, 1, 0, 0] : List (Fin 3)).Palindrome := by
    intro h; have := h.reverse_eq; revert this; decide
  have hnot3 : ¬ ([1, 0, 1, 0, 0] : List (Fin 3)).Palindrome := by
    intro h; have := h.reverse_eq; revert this; decide
  have hnot4 : ¬ ([0, 1, 0, 0] : List (Fin 3)).Palindrome := by
    intro h; have := h.reverse_eq; revert this; decide
  have hnot5 : ¬ ([1, 0, 0] : List (Fin 3)).Palindrome := by
    intro h; have := h.reverse_eq; revert this; decide
  have hpal6 : ([0, 0] : List (Fin 3)).Palindrome :=
    List.Palindrome.of_reverse_eq (by decide)
  rw [List.rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
    List.rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3),
    List.rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot4),
    List.rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot5),
    List.rightPalClosure_cons, ite_eq_left_iff.mpr (fun h ↦ absurd hpal6 h)]
  rfl

end ConcreteWitnesses

end Papers.arxiv_2406_16410

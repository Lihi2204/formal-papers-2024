module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Kornev, "$n$-valued Coset Groups
   and Dynamics", arXiv:2401.12718v1, https://arxiv.org/abs/2401.12718v1, DOI:
   https://doi.org/10.1134/S000143462407006X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2401_12718.Defs

/-!
# Cubeless Words, the Tree $\Gamma$, and Substitution Paths (`arxiv-2401.12718`)

This module formalizes the cubeless word encoding, the oriented tree $\Gamma$, and the Fibonacci
and Thue--Morse substitution paths of the $2$-valued Buchstaber coset group
$\mathbb{G}_\varphi(\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z})$ over `Bool` (`false` $= a$,
`true` $= b$):

* cubeless binary words `IsCubeless`, their infix characterization, and the length-preserving
  bijection `cubelessEquivReducedWord` onto normal-form words `ReducedWord 3 2` of
  $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$;
* the oriented tree $\Gamma$ (`IsGammaWord`, `gammaChildren`, `gammaLevel`, `subtreeLevel`),
  characterizing level $k$ as all cubeless words of length $k$ starting with $a$ (or empty at
  $k = 0$) and bijecting nonempty levels onto `CanonicalWord 3 2 k`;
* free-monoid endomorphisms `fibMorphism` and `thueMorseWordMorphism` generating the Fibonacci and
  Thue--Morse words, together with their infinite paths `fibPath` and `thueMorsePath` in $\Gamma$.

Lexicographic level ordering and Fibonacci subtree/tail recurrences (Lemmas 1--2 and Proposition 6)
are proved in `Papers.arxiv_2401_12718.SubtreeRecurrence`. Uses standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2401_12718.IsCubeless`, `Papers.arxiv_2401_12718.cubelessEquivReducedWord`
* `Papers.arxiv_2401_12718.IsGammaWord`, `Papers.arxiv_2401_12718.gammaWordEquivCanonicalWord`,
  `Papers.arxiv_2401_12718.gammaChildren`, `Papers.arxiv_2401_12718.gammaLevel`,
  `Papers.arxiv_2401_12718.subtreeLevel`
* `Papers.arxiv_2401_12718.fibMorphism`, `Papers.arxiv_2401_12718.thueMorseWordMorphism`,
  `Papers.arxiv_2401_12718.IsGammaPath`, `Papers.arxiv_2401_12718.fibPath`,
  `Papers.arxiv_2401_12718.thueMorsePath`

## Source correspondence

* Mikhail Kornev, *"$n$-valued Coset Groups and Dynamics"* (`arXiv:2401.12718v1`),
  Section 3: Definitions 9--10 and Examples 7--8 (`nval_eng.tex`,
  L411--457).

## Formalization Notes

None in Section 3; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_12718

namespace TauCeti
export PaperLib.ThueMorse (thueMorsePrefixWord thueMorsePrefixWord_zero thueMorsePrefixWord_succ)
end TauCeti

open PaperLib.Group

/-! ### Cubeless words and normal forms of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$ -/

/-- A binary word over `{false, true}` (representing `{a, b}`) is cubeless if it contains no three
consecutive equal letters. -/
def IsCubeless (w : List Bool) : Prop :=
  ∀ i : ℕ, (h : i + 2 < w.length) → ¬ (w[i] = w[i + 1] ∧ w[i + 1] = w[i + 2])

/-- Unfolding characterization of `IsCubeless`. -/
theorem isCubeless_iff (w : List Bool) :
    IsCubeless w ↔
      ∀ i : ℕ, (h : i + 2 < w.length) → ¬ (w[i] = w[i + 1] ∧ w[i + 1] = w[i + 2]) :=
  Iff.rfl

/-- The empty word is cubeless. -/
@[simp]
theorem isCubeless_nil : IsCubeless [] := by
  intro i h
  simp at h

/-- Every single-letter binary word is cubeless. -/
@[simp]
theorem isCubeless_singleton (b : Bool) : IsCubeless [b] := by
  intro i h
  simp at h

/-- Every two-letter binary word is cubeless. -/
@[simp]
theorem isCubeless_pair (b₁ b₂ : Bool) : IsCubeless [b₁, b₂] := by
  intro i h
  simp at h

/-- Recursive characterization of `IsCubeless` on words of length at least `3`. -/
@[simp]
theorem isCubeless_cons_cons_cons {b₁ b₂ b₃ : Bool} {t : List Bool} :
    IsCubeless (b₁ :: b₂ :: b₃ :: t) ↔
      ¬ (b₁ = b₂ ∧ b₂ = b₃) ∧ IsCubeless (b₂ :: b₃ :: t) := by
  rw [isCubeless_iff, isCubeless_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa using h 0 (by simp)
    · have hi' : (i + 1) + 2 < (b₁ :: b₂ :: b₃ :: t).length := by simp at hi ⊢; omega
      have hstep := h (i + 1) hi'
      have h2 : (b₁ :: b₂ :: b₃ :: t)[(i + 1) + 2] = (b₂ :: b₃ :: t)[i + 2] := by
        change (b₁ :: b₂ :: b₃ :: t)[(i + 2) + 1] = (b₂ :: b₃ :: t)[i + 2]
        simp
      simpa [h2] using hstep
  · rintro ⟨h0, ht⟩ (_ | i) hi
    · simpa using h0
    · have hi' : i + 2 < (b₂ :: b₃ :: t).length := by simp at hi ⊢; omega
      have h2 : (b₁ :: b₂ :: b₃ :: t)[(i + 1) + 2] = (b₂ :: b₃ :: t)[i + 2] := by
        change (b₁ :: b₂ :: b₃ :: t)[(i + 2) + 1] = (b₂ :: b₃ :: t)[i + 2]
        simp
      simpa [h2] using ht i hi'

/-- A binary word is cubeless if and only if neither `[false, false, false]` nor
`[true, true, true]` occurs as a contiguous factor (infix). -/
theorem isCubeless_iff_not_infix {w : List Bool} :
    IsCubeless w ↔ ¬ ([false, false, false] <:+: w) ∧ ¬ ([true, true, true] <:+: w) := by
  match w with
  | [] => simp
  | [b₁] => simp [List.infix_cons_iff]
  | [b₁, b₂] => simp [List.infix_cons_iff]
  | b₁ :: b₂ :: b₃ :: t =>
    have ih := isCubeless_iff_not_infix (w := b₂ :: b₃ :: t)
    rw [isCubeless_cons_cons_cons, ih]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [List.infix_cons_iff]

/-- Decidability of `IsCubeless`. -/
instance instDecidablePredIsCubeless : DecidablePred IsCubeless :=
  fun _ ↦ decidable_of_iff _ isCubeless_iff_not_infix.symm

/-- Reversing a binary word preserves cubelessness. -/
@[simp]
theorem isCubeless_reverse_iff {w : List Bool} : IsCubeless w.reverse ↔ IsCubeless w := by
  have hrev : ∀ u : List Bool, IsCubeless u → IsCubeless u.reverse := by
    intro u hu
    rw [isCubeless_iff_not_infix] at hu ⊢
    refine ⟨fun ⟨s, t, hst⟩ ↦ hu.1 ?_, fun ⟨s, t, hst⟩ ↦ hu.2 ?_⟩
    · refine ⟨t.reverse, s.reverse, ?_⟩
      have h := congrArg List.reverse hst
      simpa [List.reverse_append, List.append_assoc] using h
    · refine ⟨t.reverse, s.reverse, ?_⟩
      have h := congrArg List.reverse hst
      simpa [List.reverse_append, List.append_assoc] using h
  exact ⟨fun h ↦ by simpa using hrev w.reverse h, hrev w⟩

/-- Any suffix (in particular tail) of a cubeless word is cubeless. -/
theorem IsCubeless.of_suffix {u w : List Bool} (h : u <:+ w) (hw : IsCubeless w) :
    IsCubeless u := by
  rcases h with ⟨s, rfl⟩
  rw [isCubeless_iff_not_infix] at hw ⊢
  have hsu : u <:+: s ++ u := ⟨s, [], by simp⟩
  exact ⟨fun hinf ↦ hw.1 (hinf.trans hsu), fun hinf ↦ hw.2 (hinf.trans hsu)⟩

/-- Dropping the first letter of a cubeless word preserves cubelessness. -/
theorem IsCubeless.tail {b : Bool} {t : List Bool} (hw : IsCubeless (b :: t)) :
    IsCubeless t :=
  hw.of_suffix ⟨[b], rfl⟩

/-- Any prefix of a cubeless word is cubeless. -/
theorem IsCubeless.of_prefix {u w : List Bool} (h : u <+: w) (hw : IsCubeless w) :
    IsCubeless u := by
  rcases h with ⟨t, rfl⟩
  rw [isCubeless_iff_not_infix] at hw ⊢
  exact ⟨fun hinf ↦ hw.1 (hinf.trans (List.infix_append [] u t)),
    fun hinf ↦ hw.2 (hinf.trans (List.infix_append [] u t))⟩

private def boolListToSyllables : List Bool → List (Σ _ : Fin 2, Multiplicative (ZMod 3))
  | [] => []
  | [b] => [⟨if b then 1 else 0, Multiplicative.ofAdd 1⟩]
  | b₁ :: b₂ :: rest =>
    if b₁ = b₂ then
      ⟨if b₁ then 1 else 0, Multiplicative.ofAdd 2⟩ :: boolListToSyllables rest
    else
      ⟨if b₁ then 1 else 0, Multiplicative.ofAdd 1⟩ :: boolListToSyllables (b₂ :: rest)

private def syllablesToBoolList
    (l : List (Σ _ : Fin 2, Multiplicative (ZMod 3))) : List Bool :=
  l.flatMap fun s ↦ List.replicate (Multiplicative.toAdd s.2).val (s.1 == 1)

private theorem ofAdd_ne_one_zmod3 {k : ZMod 3} (hk : k = 1 ∨ k = 2) :
    (Multiplicative.ofAdd k : Multiplicative (ZMod 3)) ≠ 1 := by
  rcases hk with rfl | rfl <;> intro h <;>
    exact absurd (congrArg Multiplicative.toAdd h) (by decide)

private theorem eq_ofAdd_one_or_two_of_ne_one {a : Multiplicative (ZMod 3)} (ha : a ≠ 1) :
    a = Multiplicative.ofAdd 1 ∨ a = Multiplicative.ofAdd 2 := by
  let x : ZMod 3 := Multiplicative.toAdd a
  have hlt : x.val < 3 := x.val_lt
  rcases hval : x.val with _ | _ | _ | n
  · exact absurd (by simpa [x] using congrArg Multiplicative.ofAdd ((ZMod.val_eq_zero x).1 hval)) ha
  · have hx1 : x = 1 := by rw [← ZMod.natCast_zmod_val x, hval]; rfl
    exact Or.inl (by simpa [x] using congrArg Multiplicative.ofAdd hx1)
  · have hx2 : x = 2 := by rw [← ZMod.natCast_zmod_val x, hval]; rfl
    exact Or.inr (by simpa [x] using congrArg Multiplicative.ofAdd hx2)
  · omega

private theorem syllablesToBoolList_boolListToSyllables :
    ∀ w : List Bool, syllablesToBoolList (boolListToSyllables w) = w
  | [] => rfl
  | [b] => by cases b <;> rfl
  | b₁ :: b₂ :: rest => by
    by_cases h : b₁ = b₂
    · subst h
      have ih := syllablesToBoolList_boolListToSyllables rest
      cases b₁ <;> simpa [boolListToSyllables, syllablesToBoolList,
        show (2 : ZMod 3).val = 2 by decide] using ih
    · have ih := syllablesToBoolList_boolListToSyllables (b₂ :: rest)
      cases b₁ <;> simpa [boolListToSyllables, syllablesToBoolList, h,
        show (1 : ZMod 3).val = 1 by decide] using ih

private theorem boolListToSyllables_ne_one :
    ∀ (w : List Bool) s, s ∈ boolListToSyllables w → s.2 ≠ 1
  | [], _, hs => by simp [boolListToSyllables] at hs
  | [b], s, hs => by
    simp only [boolListToSyllables, List.mem_singleton] at hs
    exact hs ▸ ofAdd_ne_one_zmod3 (Or.inl rfl)
  | b₁ :: b₂ :: rest, s, hs => by
    by_cases h : b₁ = b₂ <;> simp only [boolListToSyllables, h, ↓reduceIte, List.mem_cons] at hs
    · exact hs.elim (fun heq ↦ heq ▸ ofAdd_ne_one_zmod3 (Or.inr rfl))
        (boolListToSyllables_ne_one rest s)
    · exact hs.elim (fun heq ↦ heq ▸ ofAdd_ne_one_zmod3 (Or.inl rfl))
        (boolListToSyllables_ne_one (b₂ :: rest) s)

private theorem head_boolListToSyllables (b : Bool) :
    ∀ rest : List Bool,
      ∃ s tail, boolListToSyllables (b :: rest) = s :: tail ∧ s.1 = (if b then 1 else 0)
  | [] => ⟨_, [], rfl, rfl⟩
  | b₂ :: _ => by by_cases h : b = b₂ <;> simp [boolListToSyllables, h]

private theorem boolListToSyllables_isChain :
    ∀ {w : List Bool}, IsCubeless w → (boolListToSyllables w).IsChain fun a b ↦ a.1 ≠ b.1
  | [], _ => by simp [boolListToSyllables]
  | [_], _ => by simp [boolListToSyllables]
  | b₁ :: b₂ :: rest, hw => by
    by_cases h12 : b₁ = b₂
    · subst h12
      cases rest with
      | nil => simp [boolListToSyllables]
      | cons b₃ r =>
        rw [isCubeless_cons_cons_cons] at hw
        have hb13 : b₁ ≠ b₃ := fun heq ↦ hw.1 ⟨rfl, heq⟩
        obtain ⟨s, tail, hs, hidx⟩ := head_boolListToSyllables b₃ r
        simp only [boolListToSyllables, ↓reduceIte, hs, List.isChain_cons_cons]
        refine ⟨?_, by simpa [hs] using boolListToSyllables_isChain hw.2.tail⟩
        rw [hidx]; cases b₁ <;> cases b₃ <;> simp_all
    · obtain ⟨s, tail, hs, hidx⟩ := head_boolListToSyllables b₂ rest
      simp only [boolListToSyllables, h12, ↓reduceIte, hs, List.isChain_cons_cons]
      refine ⟨?_, by simpa [hs] using boolListToSyllables_isChain hw.tail⟩
      rw [hidx]; cases b₁ <;> cases b₂ <;> simp_all

private theorem exists_cons_syllablesToBoolList
    (s : Σ _ : Fin 2, Multiplicative (ZMod 3)) (hs : s.2 ≠ 1)
    (rest : List (Σ _ : Fin 2, Multiplicative (ZMod 3))) :
    ∃ u : List Bool, syllablesToBoolList (s :: rest) = (s.1 == 1) :: u := by
  rcases eq_ofAdd_one_or_two_of_ne_one hs with h1 | h2
  · exact ⟨syllablesToBoolList rest,
      by simp [syllablesToBoolList, h1, show (1 : ZMod 3).val = 1 by decide]⟩
  · exact ⟨(s.1 == 1) :: syllablesToBoolList rest,
      by simp [syllablesToBoolList, h2, show (2 : ZMod 3).val = 2 by decide]⟩

private theorem fin2_idx_eq_ite (i : Fin 2) : (if (i == 1) then (1 : Fin 2) else 0) = i := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> [rfl; rfl; omega]

private theorem fin2_beq_one_ne {i j : Fin 2} (hij : i ≠ j) : (i == 1) ≠ (j == 1) :=
  fun heq ↦ hij (by rw [← fin2_idx_eq_ite i, ← fin2_idx_eq_ite j, heq])

private theorem reduced_syllables_roundtrip :
    ∀ l : List (Σ _ : Fin 2, Multiplicative (ZMod 3)),
      (∀ s ∈ l, s.2 ≠ 1) →
      (l.IsChain fun a b ↦ a.1 ≠ b.1) →
      IsCubeless (syllablesToBoolList l) ∧ boolListToSyllables (syllablesToBoolList l) = l
  | [], _, _ => ⟨isCubeless_nil, rfl⟩
  | [⟨i, e⟩], hne, _ => by
    have hi_ite : (if i = 1 then (1 : Fin 2) else 0) = i := by
      rcases i with ⟨_ | _ | n, hi⟩ <;> [rfl; rfl; omega]
    rcases eq_ofAdd_one_or_two_of_ne_one (hne ⟨i, e⟩ List.mem_cons_self) with rfl | rfl
    · exact ⟨by simp [syllablesToBoolList, show (1 : ZMod 3).val = 1 by decide],
        by simp [syllablesToBoolList, show (1 : ZMod 3).val = 1 by decide, boolListToSyllables,
          hi_ite]⟩
    · exact ⟨by simp [syllablesToBoolList, show (2 : ZMod 3).val = 2 by decide],
        by simp [syllablesToBoolList, show (2 : ZMod 3).val = 2 by decide, boolListToSyllables,
          hi_ite]⟩
  | ⟨i₁, e₁⟩ :: s₂ :: rest, hne, hch => by
    rw [List.isChain_cons_cons] at hch
    have hs1 : e₁ ≠ 1 := hne ⟨i₁, e₁⟩ List.mem_cons_self
    have hs2 : s₂.2 ≠ 1 := hne s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨ih_cube, ih_eq⟩ := reduced_syllables_roundtrip (s₂ :: rest)
      (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs)) hch.2
    obtain ⟨u, hu⟩ := exists_cons_syllablesToBoolList s₂ hs2 rest
    have hb12 : (i₁ == 1) ≠ (s₂.1 == 1) := fin2_beq_one_ne hch.1
    have hcube1 : IsCubeless ((i₁ == 1) :: (s₂.1 == 1) :: u) := by
      cases u with
      | nil => exact isCubeless_pair _ _
      | cons c u' =>
        exact isCubeless_cons_cons_cons.2 ⟨fun h ↦ hb12 h.1, by simpa [hu] using ih_cube⟩
    rcases eq_ofAdd_one_or_two_of_ne_one hs1 with rfl | rfl
    · have hflat : syllablesToBoolList (⟨i₁, Multiplicative.ofAdd 1⟩ :: s₂ :: rest) =
          (i₁ == 1) :: (s₂.1 == 1) :: u := by
        rw [syllablesToBoolList, List.flatMap_cons]
        change List.replicate (1 : ZMod 3).val (i₁ == 1) ++ syllablesToBoolList (s₂ :: rest) = _
        rw [hu, show (1 : ZMod 3).val = 1 by decide]; rfl
      rw [hflat]
      refine ⟨hcube1, ?_⟩
      simp only [boolListToSyllables, hb12, ↓reduceIte, fin2_idx_eq_ite]; rw [← hu, ih_eq]
    · have hflat : syllablesToBoolList (⟨i₁, Multiplicative.ofAdd 2⟩ :: s₂ :: rest) =
          (i₁ == 1) :: (i₁ == 1) :: (s₂.1 == 1) :: u := by
        rw [syllablesToBoolList, List.flatMap_cons]
        change List.replicate (2 : ZMod 3).val (i₁ == 1) ++ syllablesToBoolList (s₂ :: rest) = _
        rw [hu, show (2 : ZMod 3).val = 2 by decide]; rfl
      rw [hflat]
      refine ⟨isCubeless_cons_cons_cons.2 ⟨fun h ↦ hb12 h.2, hcube1⟩, ?_⟩
      simp only [boolListToSyllables, ↓reduceIte, fin2_idx_eq_ite]; rw [← hu, ih_eq]

/-- Explicit length-preserving bijection between cubeless words over `{false, true}` and normal-form
words `ReducedWord 3 2` of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$, grouping maximal runs
of lengths `1` or `2` into syllables in `ZMod 3` and inversely flattening each syllable `⟨i, e⟩`
into `e.val` copies of `i == 1`. -/
def cubelessEquivReducedWord : { w : List Bool // IsCubeless w } ≃ ReducedWord 3 2 where
  toFun w :=
    { toList := boolListToSyllables w.1
      ne_one := boolListToSyllables_ne_one w.1
      chain_ne := boolListToSyllables_isChain w.2 }
  invFun rw :=
    ⟨syllablesToBoolList rw.toList, (reduced_syllables_roundtrip rw.toList rw.ne_one rw.chain_ne).1⟩
  left_inv w := Subtype.ext (syllablesToBoolList_boolListToSyllables w.1)
  right_inv rw := by
    have h := (reduced_syllables_roundtrip rw.toList rw.ne_one rw.chain_ne).2
    cases rw; simpa using h

/-- Flattening `rw : ReducedWord 3 2` via `cubelessEquivReducedWord.symm` expands each syllable
`⟨i, e⟩` into `e.val` copies of `i == 1`. -/
@[simp]
theorem coe_cubelessEquivReducedWord_symm (rw : ReducedWord 3 2) :
    (cubelessEquivReducedWord.symm rw).1 =
      rw.toList.flatMap fun s ↦ List.replicate (Multiplicative.toAdd s.2).val (s.1 == 1) := by
  rfl

/-- `cubelessEquivReducedWord` maps the empty word to the empty reduced word. -/
@[simp]
theorem toList_cubelessEquivReducedWord_nil :
    (cubelessEquivReducedWord ⟨[], isCubeless_nil⟩).toList = [] := by
  rfl

/-- `cubelessEquivReducedWord` preserves total word length: the syllable-exponent sum of
`(cubelessEquivReducedWord w).toList` equals `w.1.length`. -/
@[simp]
theorem syllableListLength_cubelessEquivReducedWord (w : { w : List Bool // IsCubeless w }) :
    syllableListLength (cubelessEquivReducedWord w).toList = w.1.length := by
  have hw : (cubelessEquivReducedWord.symm (cubelessEquivReducedWord w)).1 = w.1 := by simp
  rw [← hw, coe_cubelessEquivReducedWord_symm, List.length_flatMap, syllableListLength_def]
  simp

/-! ### The oriented tree $\Gamma$ -/

/-- A binary word belongs to the oriented tree $\Gamma$ if it is cubeless and either empty
($\Lambda$) or begins with `false` ($a$). -/
def IsGammaWord (w : List Bool) : Prop :=
  IsCubeless w ∧ (w = [] ∨ w.head? = some false)

/-- Unfolding characterization of `IsGammaWord`. -/
theorem isGammaWord_iff (w : List Bool) :
    IsGammaWord w ↔ IsCubeless w ∧ (w = [] ∨ w.head? = some false) := by
  rfl

/-- Decidability of `IsGammaWord`. -/
instance instDecidablePredIsGammaWord : DecidablePred IsGammaWord :=
  fun w ↦ decidable_of_iff _ (isGammaWord_iff w).symm

/-- The root word `[]` ($\Lambda$) belongs to $\Gamma$. -/
@[simp]
theorem isGammaWord_nil : IsGammaWord [] :=
  ⟨isCubeless_nil, Or.inl rfl⟩

/-- Nonempty words in $\Gamma$ are cubeless words with first letter `false` ($a$). -/
@[simp]
theorem isGammaWord_cons_iff {b : Bool} {t : List Bool} :
    IsGammaWord (b :: t) ↔ b = false ∧ IsCubeless (b :: t) := by
  rw [isGammaWord_iff]; simp [and_comm]

/-- Bijection between nonempty words of $\Gamma$ of length `k` (`1 ≤ k`) and canonical reduced
words `CanonicalWord 3 2 k` of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$. -/
def gammaWordEquivCanonicalWord {k : ℕ} (hk : 1 ≤ k) :
    { w : List Bool // IsGammaWord w ∧ w.length = k } ≃ CanonicalWord 3 2 k where
  toFun w :=
    ⟨cubelessEquivReducedWord ⟨w.1, w.2.1.1⟩, by
      rcases w with ⟨_ | ⟨b, t⟩, hwg, hwlen⟩
      · simp at hwlen; omega
      · have hb : b = false := (isGammaWord_cons_iff.1 hwg).1
        subst hb
        obtain ⟨s, tail, hs, hidx⟩ := head_boolListToSyllables false t
        refine ⟨?_, ?_⟩
        · change (boolListToSyllables (false :: t)).head?.map Sigma.fst = some 0
          rw [hs]
          simpa using hidx
        · simp [hwlen]⟩
  invFun cw :=
    ⟨(cubelessEquivReducedWord.symm cw.1).1, by
      rcases hl : cw.1.toList with _ | ⟨s, rest⟩
      · have h0 : 0 = k := by
          have h := cw.2.2
          rw [hl, syllableListLength_nil] at h
          exact h
        omega
      · have hs0 : s.1 = 0 := by simpa [Monoid.CoprodI.Word.fstIdx, hl] using cw.2.1
        have hsne : s.2 ≠ 1 := cw.1.ne_one s (hl ▸ List.mem_cons_self)
        obtain ⟨u, hu⟩ := exists_cons_syllablesToBoolList s hsne rest
        have hval : (cubelessEquivReducedWord.symm cw.1).1 = false :: u := by
          change syllablesToBoolList cw.1.toList = _
          rw [hl, hu, hs0]; rfl
        refine ⟨⟨(cubelessEquivReducedWord.symm cw.1).2, Or.inr (by simp [hval])⟩, ?_⟩
        have hlen :=
          syllableListLength_cubelessEquivReducedWord (cubelessEquivReducedWord.symm cw.1)
        simpa [cw.2.2] using hlen.symm⟩
  left_inv w := Subtype.ext (by simp)
  right_inv cw := Subtype.ext (cubelessEquivReducedWord.apply_symm_apply cw.1)

/-- Boolean predicate testing whether `w` has length at least `2` and ends with two equal letters
(the square of a generator). -/
def endsDouble (w : List Bool) : Bool :=
  match w.reverse with
  | x :: y :: _ => x == y
  | _ => false

/-- Unfolding formula for `endsDouble`. -/
theorem endsDouble_def (w : List Bool) :
    endsDouble w =
      match w.reverse with
      | x :: y :: _ => x == y
      | _ => false := by
  rfl

/-- The empty word does not end with a double letter. -/
@[simp]
theorem endsDouble_nil : endsDouble [] = false := by
  rfl

/-- A single-letter word does not end with a double letter. -/
@[simp]
theorem endsDouble_singleton (b : Bool) : endsDouble [b] = false := by
  rfl

/-- Boolean predicate testing whether `w` is nonempty and ends with the first power of a letter. -/
def endsSingle (w : List Bool) : Bool :=
  !w.isEmpty && !endsDouble w

/-- Unfolding formula for `endsSingle`. -/
theorem endsSingle_def (w : List Bool) : endsSingle w = (!w.isEmpty && !endsDouble w) := by
  rfl

/-- The empty word does not end with a single letter. -/
@[simp]
theorem endsSingle_nil : endsSingle [] = false := by
  rfl

/-- Every single-letter word ends with the first power of its letter. -/
@[simp]
theorem endsSingle_singleton (b : Bool) : endsSingle [b] = true := by
  rfl

/-- Characterization of `endsSingle w = true`. -/
theorem endsSingle_iff {w : List Bool} :
    endsSingle w = true ↔ w ≠ [] ∧ endsDouble w = false := by
  simp [endsSingle_def]

/-- Ordered children of a vertex `v` in the oriented tree $\Gamma$:
the root `[]` has sole child `[false]`; a vertex ending with two copies of `x` has sole child
`v ++ [!x]`; every other nonempty vertex has children `[v ++ [false], v ++ [true]]`. -/
def gammaChildren (v : List Bool) : List (List Bool) :=
  match v.reverse with
  | [] => [[false]]
  | [_] => [v ++ [false], v ++ [true]]
  | x :: y :: _ => if x == y then [v ++ [!x]] else [v ++ [false], v ++ [true]]

/-- Unfolding formula for `gammaChildren`. -/
theorem gammaChildren_def (v : List Bool) :
    gammaChildren v =
      match v.reverse with
      | [] => [[false]]
      | [_] => [v ++ [false], v ++ [true]]
      | x :: y :: _ => if x == y then [v ++ [!x]] else [v ++ [false], v ++ [true]] := by
  rfl

/-- The root `[]` has `[false]` as its unique child in $\Gamma$. -/
@[simp]
theorem gammaChildren_nil : gammaChildren [] = [[false]] := by
  rfl

/-- A single-letter vertex `[b]` has children `[[b, false], [b, true]]`. -/
@[simp]
theorem gammaChildren_singleton (b : Bool) :
    gammaChildren [b] = [[b, false], [b, true]] := by
  rfl

/-- Ordered list of vertices at level `k` of the oriented tree $\Gamma$. -/
def gammaLevel : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (gammaLevel k).flatMap gammaChildren

/-- Level `0` of $\Gamma$ consists solely of the empty word `[]`. -/
@[simp]
theorem gammaLevel_zero : gammaLevel 0 = [[]] := by
  rfl

/-- Level `k + 1` of $\Gamma$ is obtained by expanding `gammaChildren` across `gammaLevel k`. -/
@[simp]
theorem gammaLevel_succ (k : ℕ) : gammaLevel (k + 1) = (gammaLevel k).flatMap gammaChildren := by
  rfl

/-- Ordered list of vertices at depth `d` of the subtree $\Gamma_v$ rooted at `v`. -/
def subtreeLevel (v : List Bool) : ℕ → List (List Bool)
  | 0 => [v]
  | d + 1 => (subtreeLevel v d).flatMap gammaChildren

/-- Depth `0` of $\Gamma_v$ consists solely of `[v]`. -/
@[simp]
theorem subtreeLevel_zero (v : List Bool) : subtreeLevel v 0 = [v] := by
  rfl

/-- Depth `d + 1` of $\Gamma_v$ is obtained by expanding `gammaChildren` across depth `d`. -/
@[simp]
theorem subtreeLevel_succ (v : List Bool) (d : ℕ) :
    subtreeLevel v (d + 1) = (subtreeLevel v d).flatMap gammaChildren := by
  rfl

/-- Level `k` of $\Gamma$ coincides with depth `k` of the root subtree $\Gamma_\Lambda$. -/
theorem gammaLevel_eq_subtreeLevel_nil (k : ℕ) : gammaLevel k = subtreeLevel [] k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Depth `m + d` of $\Gamma_v$ decomposes as the concatenation of depth-`d` subtrees over all
vertices at depth `m` of $\Gamma_v$. -/
theorem subtreeLevel_add (v : List Bool) (m d : ℕ) :
    subtreeLevel v (m + d) = (subtreeLevel v m).flatMap fun u ↦ subtreeLevel u d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, subtreeLevel_succ, ih, List.flatMap_assoc]
    rfl

/-- Level `m + d` of $\Gamma$ decomposes into depth-`d` subtrees over all vertices at level `m`. -/
theorem gammaLevel_add (m d : ℕ) :
    gammaLevel (m + d) = (gammaLevel m).flatMap fun u ↦ subtreeLevel u d := by
  rw [gammaLevel_eq_subtreeLevel_nil, gammaLevel_eq_subtreeLevel_nil, subtreeLevel_add]

/-- Every child in `gammaChildren v` is obtained by appending a single letter on the right. -/
theorem exists_append_singleton_of_mem_gammaChildren {v u : List Bool}
    (hu : u ∈ gammaChildren v) : ∃ b : Bool, u = v ++ [b] := by
  rw [gammaChildren_def] at hu
  rcases hrev : v.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · have hv : v = [] := List.reverse_eq_nil_iff.1 hrev
    subst hv
    simp only [List.reverse_nil, List.mem_singleton] at hu
    exact ⟨false, hu⟩
  · rw [hrev] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rw [hrev] at hu
    by_cases hxy : x == y
    · simp only [hxy, ↓reduceIte, List.mem_singleton] at hu
      exact ⟨!x, hu⟩
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩

/-- For any vertex `v` of $\Gamma$ and letter `b`, `v ++ [b]` is a child of `v` if and only if
`v ++ [b]` belongs to $\Gamma$. -/
theorem mem_gammaChildren_append_iff {v : List Bool} (hv : IsGammaWord v) (b : Bool) :
    v ++ [b] ∈ gammaChildren v ↔ IsGammaWord (v ++ [b]) := by
  rcases hrev : v.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · have hvnil : v = [] := List.reverse_eq_nil_iff.1 hrev
    subst hvnil
    simp
  · have hvne : v ≠ [] := fun h0 ↦ by simp [h0] at hrev
    have hhead : v.head? = some false := hv.2.resolve_left hvne
    have hhead' : (v ++ [b]).head? = some false := by
      cases v with
      | nil => contradiction
      | cons c t => simpa using hhead
    have hcube : IsCubeless (v ++ [b]) := by
      rw [← isCubeless_reverse_iff]
      have hrb : (v ++ [b]).reverse = [b, x] := by simp [hrev]
      rw [hrb]
      exact isCubeless_pair b x
    rw [gammaChildren_def, hrev, isGammaWord_iff]
    cases b <;> simp [hcube, hhead']
  · have hvne : v ≠ [] := fun h0 ↦ by simp [h0] at hrev
    have hhead : v.head? = some false := hv.2.resolve_left hvne
    have hhead' : (v ++ [b]).head? = some false := by
      cases v with
      | nil => contradiction
      | cons c t => simpa using hhead
    have hrev_cube : IsCubeless (x :: y :: rest) := by
      rw [← hrev, isCubeless_reverse_iff]
      exact hv.1
    have hrb : (v ++ [b]).reverse = b :: x :: y :: rest := by simp [hrev]
    have hcube_iff : IsCubeless (v ++ [b]) ↔ ¬ (b = x ∧ x = y) := by
      rw [← isCubeless_reverse_iff, hrb, isCubeless_cons_cons_cons]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hrev_cube⟩⟩
    rw [gammaChildren_def, hrev, isGammaWord_iff, hcube_iff]
    by_cases hxy : x = y
    · subst hxy
      simp only [BEq.rfl, ↓reduceIte, List.mem_singleton,
        List.append_cancel_left_eq, List.cons.injEq, and_true]
      cases b <;> cases x <;> simp [hhead']
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        List.append_cancel_left_eq, List.cons.injEq, and_true]
      cases b <;> simp [hxy, hhead']

/-- Level `k` of $\Gamma$ contains precisely the words of $\Gamma$ of length `k`. -/
theorem mem_gammaLevel_iff {k : ℕ} {w : List Bool} :
    w ∈ gammaLevel k ↔ IsGammaWord w ∧ w.length = k := by
  induction k generalizing w with
  | zero =>
    simp only [gammaLevel_zero, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ isGammaWord_nil, h⟩, fun h ↦ h.2⟩
  | succ k ih =>
    rw [gammaLevel_succ, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hw⟩
      obtain ⟨hvg, hvlen⟩ := ih.1 hv
      obtain ⟨b, rfl⟩ := exists_append_singleton_of_mem_gammaChildren hw
      exact ⟨(mem_gammaChildren_append_iff hvg b).1 hw, by simp [hvlen]⟩
    · rintro ⟨hwg, hwlen⟩
      have hwne : w ≠ [] := by
        intro h0
        simp [h0] at hwlen
      obtain ⟨b, rev_v, hrev⟩ := List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.1 hwne)
      let v : List Bool := rev_v.reverse
      have hw_eq : w = v ++ [b] := by
        have h := congrArg List.reverse hrev
        simpa [v, List.reverse_append] using h
      rw [hw_eq] at hwlen hwg hwne ⊢
      have hvlen : v.length = k := by simp at hwlen; omega
      have hvg : IsGammaWord v := by
        refine ⟨hwg.1.of_prefix ⟨[b], rfl⟩, ?_⟩
        rcases hv_eq : v with _ | ⟨c, t⟩
        · exact Or.inl rfl
        · right
          have hhead : (v ++ [b]).head? = some false := hwg.2.resolve_left hwne
          simpa [hv_eq] using hhead
      exact ⟨v, ih.2 ⟨hvg, hvlen⟩, (mem_gammaChildren_append_iff hvg b).2 hwg⟩

/-- Every vertex in `subtreeLevel v d` has length `v.length + d` and begins with prefix `v`. -/
theorem length_and_prefix_of_mem_subtreeLevel {v w : List Bool} {d : ℕ}
    (hw : w ∈ subtreeLevel v d) : w.length = v.length + d ∧ v <+: w := by
  induction d generalizing w with
  | zero =>
    simp only [subtreeLevel_zero, List.mem_singleton] at hw
    rw [hw]
    exact ⟨by simp, List.prefix_refl v⟩
  | succ d ih =>
    rw [subtreeLevel_succ, List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hw⟩
    obtain ⟨hulen, hupref⟩ := ih hu
    obtain ⟨b, rfl⟩ := exists_append_singleton_of_mem_gammaChildren hw
    exact ⟨by simp [hulen, Nat.add_assoc], hupref.trans ⟨[b], rfl⟩⟩

/-! ### Morphisms, Fibonacci word, Thue--Morse word, and paths in $\Gamma$ -/

/-- The Fibonacci endomorphism of `FreeMonoid Bool`, sending `false` ($a$) to `[false, true]` ($ab$)
and `true` ($b$) to `[false]` ($a$). -/
def fibMorphism : FreeMonoid Bool →* FreeMonoid Bool :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true])

/-- Unfolding formula for `fibMorphism`. -/
theorem fibMorphism_def :
    fibMorphism =
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true]) := by
  rfl

/-- Action of `fibMorphism` on a generator `FreeMonoid.of b`. -/
@[simp]
theorem fibMorphism_of (b : Bool) :
    fibMorphism (FreeMonoid.of b) = FreeMonoid.ofList (if b then [false] else [false, true]) := by
  rw [fibMorphism_def, FreeMonoid.lift_eval_of]

/-- `fibMorphism` agrees with `List.fibonacciSubst` under `FreeMonoid.ofList`. -/
@[simp]
theorem fibMorphism_ofList (w : List Bool) :
    fibMorphism (FreeMonoid.ofList w) = FreeMonoid.ofList (List.fibonacciSubst w) := by
  induction w with
  | nil => simp [List.fibonacciSubst_nil]
  | cons b t ih =>
    rw [FreeMonoid.ofList_cons, map_mul, fibMorphism_of, ih, List.fibonacciSubst_cons,
      FreeMonoid.ofList_append]

/-- Extracting `toList` intertwines `fibMorphism` with `List.fibonacciSubst`. -/
theorem toList_fibMorphism_ofList (w : List Bool) :
    (fibMorphism (FreeMonoid.ofList w)).toList = List.fibonacciSubst w := by
  rw [fibMorphism_ofList, FreeMonoid.toList_ofList]

/-- Iterating `fibMorphism` on `FreeMonoid.of false` ($a$) produces the finite Fibonacci words
`List.fibonacciWordIter n`. -/
theorem fibMorphism_iterate_of_false (n : ℕ) :
    fibMorphism^[n] (FreeMonoid.of false) = FreeMonoid.ofList (List.fibonacciWordIter n) := by
  induction n with
  | zero => simp [List.fibonacciWordIter_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fibMorphism_ofList, List.fibonacciWordIter_succ]

/-- The Thue--Morse endomorphism of `FreeMonoid Bool`, sending `false` ($a$) to `[false, true]`
($ab$) and `true` ($b$) to `[true, false]` ($ba$). -/
def thueMorseWordMorphism : FreeMonoid Bool →* FreeMonoid Bool :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true, false] else [false, true])

/-- Unfolding formula for `thueMorseWordMorphism`. -/
theorem thueMorseWordMorphism_def :
    thueMorseWordMorphism =
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true, false] else [false, true]) := by
  rfl

/-- Action of `thueMorseWordMorphism` on a generator `FreeMonoid.of b`. -/
@[simp]
theorem thueMorseWordMorphism_of (b : Bool) :
    thueMorseWordMorphism (FreeMonoid.of b) =
      FreeMonoid.ofList (if b then [true, false] else [false, true]) := by
  rw [thueMorseWordMorphism_def, FreeMonoid.lift_eval_of]

private def thueMorseListSubst (w : List Bool) : List Bool :=
  w.flatMap fun b ↦ if b then [true, false] else [false, true]

private theorem thueMorseWordMorphism_ofList (w : List Bool) :
    thueMorseWordMorphism (FreeMonoid.ofList w) = FreeMonoid.ofList (thueMorseListSubst w) := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    rw [FreeMonoid.ofList_cons, map_mul, thueMorseWordMorphism_of, ih, ← FreeMonoid.ofList_append]
    rfl

private theorem thueMorseListSubst_append (u v : List Bool) :
    thueMorseListSubst (u ++ v) = thueMorseListSubst u ++ thueMorseListSubst v := by
  simp [thueMorseListSubst]

private theorem thueMorseListSubst_map_not (w : List Bool) :
    thueMorseListSubst (w.map (!·)) = (thueMorseListSubst w).map (!·) := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simpa [thueMorseListSubst] using ih

private theorem thueMorseListSubst_prefixWord (n : ℕ) :
    thueMorseListSubst (TauCeti.thueMorsePrefixWord n) =
      TauCeti.thueMorsePrefixWord (n + 1) := by
  induction n with
  | zero =>
    rw [TauCeti.thueMorsePrefixWord_succ, TauCeti.thueMorsePrefixWord_zero]
    rfl
  | succ n ih =>
    conv_lhs => rw [TauCeti.thueMorsePrefixWord_succ]
    rw [thueMorseListSubst_append, thueMorseListSubst_map_not, ih,
      ← TauCeti.thueMorsePrefixWord_succ]

/-- Iterating `thueMorseWordMorphism` on `FreeMonoid.of false` ($a$) produces the Thue--Morse prefix
words `TauCeti.thueMorsePrefixWord n`. -/
theorem thueMorseWordMorphism_iterate_of_false (n : ℕ) :
    thueMorseWordMorphism^[n] (FreeMonoid.of false) =
      FreeMonoid.ofList (TauCeti.thueMorsePrefixWord n) := by
  induction n with
  | zero => simp [TauCeti.thueMorsePrefixWord_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, thueMorseWordMorphism_ofList,
      thueMorseListSubst_prefixWord]

/-- An infinite rooted path in the oriented tree $\Gamma$ is a sequence of vertices starting at the
root `[]` such that each step moves to a child in `gammaChildren`. -/
def IsGammaPath (f : ℕ → List Bool) : Prop :=
  f 0 = [] ∧ ∀ k : ℕ, f (k + 1) ∈ gammaChildren (f k)

/-- Unfolding characterization of `IsGammaPath`. -/
theorem isGammaPath_iff (f : ℕ → List Bool) :
    IsGammaPath f ↔ f 0 = [] ∧ ∀ k : ℕ, f (k + 1) ∈ gammaChildren (f k) := by
  rfl

/-- Prefix path in $\Gamma$ determined by the infinite Fibonacci word `List.fibonacciWord`. -/
def fibPath (k : ℕ) : List Bool :=
  List.ofFn fun i : Fin k ↦ List.fibonacciWord i

/-- Unfolding formula for `fibPath`. -/
theorem fibPath_def (k : ℕ) : fibPath k = List.ofFn fun i : Fin k ↦ List.fibonacciWord i := by
  rfl

/-- `fibPath 0` is the empty root word `[]`. -/
@[simp]
theorem fibPath_zero : fibPath 0 = [] := by
  rfl

/-- `fibPath k` has length `k`. -/
@[simp]
theorem length_fibPath (k : ℕ) : (fibPath k).length = k := by
  simp [fibPath_def]

/-- Prefix path in $\Gamma$ determined by the Thue--Morse sequence `TauCeti.thueMorse`. -/
def thueMorsePath (k : ℕ) : List Bool :=
  List.ofFn fun i : Fin k ↦ TauCeti.thueMorse i

/-- Unfolding formula for `thueMorsePath`. -/
theorem thueMorsePath_def (k : ℕ) :
    thueMorsePath k = List.ofFn fun i : Fin k ↦ TauCeti.thueMorse i := by
  rfl

/-- `thueMorsePath 0` is the empty root word `[]`. -/
@[simp]
theorem thueMorsePath_zero : thueMorsePath 0 = [] := by
  rfl

/-- `thueMorsePath k` has length `k`. -/
@[simp]
theorem length_thueMorsePath (k : ℕ) : (thueMorsePath k).length = k := by
  simp [thueMorsePath_def]

private theorem ofFn_succ_eq_append (s : ℕ → Bool) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 1) ↦ s i) =
      (List.ofFn fun i : Fin k ↦ s i) ++ [s k] := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    by_cases hj : j < k
    · rw [List.getElem_append_left (by simpa using hj)]
      simp only [List.getElem_ofFn]
    · have hjk : j = k := by simp at hj1; omega
      subst hjk
      rw [List.getElem_append_right (by simp)]
      simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]

private theorem isGammaPath_ofFn {s : ℕ → Bool} (h0 : s 0 = false)
    (hcube : ∀ i : ℕ, ¬ (s i = s (i + 1) ∧ s (i + 1) = s (i + 2))) :
    IsGammaPath fun k ↦ List.ofFn fun i : Fin k ↦ s i := by
  have hgw : ∀ k : ℕ, IsGammaWord (List.ofFn fun i : Fin k ↦ s i) := by
    intro k
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [List.length_ofFn] at hi
      simpa using hcube i
    · cases k with
      | zero => exact Or.inl (by simp)
      | succ k =>
        right
        simp [List.ofFn_succ, h0]
  refine ⟨by simp, fun k ↦ ?_⟩
  dsimp only
  rw [ofFn_succ_eq_append, mem_gammaChildren_append_iff (hgw k), ← ofFn_succ_eq_append]
  exact hgw (k + 1)

private theorem not_three_false_infix_fibonacciSubst :
    ∀ ω : List Bool,
      (∀ j : ℕ, (hj : j + 1 < ω.length) → ¬ (ω[j] = true ∧ ω[j + 1] = true)) →
      ¬ ([false, false, false] <:+: List.fibonacciSubst ω)
  | [], _ => by simp [List.fibonacciSubst_nil]
  | [b], _ => by
    cases b <;> simp [List.fibonacciSubst_cons, List.fibonacciSubst_nil, List.infix_cons_iff]
  | false :: b :: rest, h => by
    have h' : ∀ j : ℕ, (hj : j + 1 < (b :: rest).length) →
        ¬ ((b :: rest)[j] = true ∧ (b :: rest)[j + 1] = true) := by
      intro j hj
      have hj' : (j + 1) + 1 < (false :: b :: rest).length := by simp at hj ⊢; omega
      simpa using h (j + 1) hj'
    have ih := not_three_false_infix_fibonacciSubst (b :: rest) h'
    simpa [List.fibonacciSubst_cons, List.infix_cons_iff] using ih
  | true :: true :: rest, h => absurd ⟨rfl, rfl⟩ (h 0 (by simp))
  | true :: false :: rest, h => by
    have h' : ∀ j : ℕ, (hj : j + 1 < rest.length) →
        ¬ (rest[j] = true ∧ rest[j + 1] = true) := by
      intro j hj
      have hj' : (j + 2) + 1 < (true :: false :: rest).length := by simp at hj ⊢; omega
      have hstep := h (j + 2) hj'
      have h1 : (true :: false :: rest)[j + 2] = rest[j] := by simp
      have h2 : (true :: false :: rest)[(j + 2) + 1] = rest[j + 1] := by
        change (true :: false :: rest)[((j + 1) + 1) + 1] = rest[j + 1]
        simp
      simpa [h1, h2] using hstep
    have ih := not_three_false_infix_fibonacciSubst rest h'
    simpa [List.fibonacciSubst_cons, List.infix_cons_iff] using ih

private theorem not_three_true_infix_fibonacciSubst :
    ∀ ω : List Bool, ¬ ([true, true, true] <:+: List.fibonacciSubst ω)
  | [] => by simp [List.fibonacciSubst_nil]
  | true :: rest => by
    have ih := not_three_true_infix_fibonacciSubst rest
    simpa [List.fibonacciSubst_cons, List.infix_cons_iff] using ih
  | false :: rest => by
    have ih := not_three_true_infix_fibonacciSubst rest
    have hnot : ¬ ([true, true] <+: List.fibonacciSubst rest) := by
      cases rest with
      | nil => simp [List.fibonacciSubst_nil]
      | cons c r => cases c <;> simp [List.fibonacciSubst_cons]
    simp [List.fibonacciSubst_cons, List.infix_cons_iff, hnot, ih]

/-- Every finite Fibonacci word iterate `List.fibonacciWordIter n` is cubeless. -/
theorem isCubeless_fibonacciWordIter (n : ℕ) : IsCubeless (List.fibonacciWordIter n) := by
  cases n with
  | zero =>
    rw [List.fibonacciWordIter_zero]
    exact isCubeless_singleton false
  | succ n =>
    rw [List.fibonacciWordIter_succ, isCubeless_iff_not_infix]
    exact ⟨not_three_false_infix_fibonacciSubst _ (List.fibonacciWordIter_no_adj_true n),
      not_three_true_infix_fibonacciSubst _⟩

private theorem add_one_le_fib_add_two : ∀ m : ℕ, m + 1 ≤ Nat.fib (m + 2)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have hrec : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have h1 : m + 2 ≤ Nat.fib (m + 3) := add_one_le_fib_add_two (m + 1)
    have h2 : m + 1 ≤ Nat.fib (m + 2) := add_one_le_fib_add_two m
    change m + 3 ≤ Nat.fib (m + 4)
    omega

/-- The infinite Fibonacci word `List.fibonacciWord` is cubeless (contains no three consecutive
equal letters). -/
theorem not_fibonacciWord_three_consec (i : ℕ) :
    ¬ (List.fibonacciWord i = List.fibonacciWord (i + 1) ∧
        List.fibonacciWord (i + 1) = List.fibonacciWord (i + 2)) := by
  have hlen : (List.fibonacciWordIter (i + 2)).length = Nat.fib (i + 4) :=
    List.length_fibonacciWordIter (i + 2)
  have hfib : i + 3 ≤ Nat.fib (i + 4) := add_one_le_fib_add_two (i + 2)
  have hi2 : i + 2 < (List.fibonacciWordIter (i + 2)).length := by omega
  have hi1 : i + 1 < (List.fibonacciWordIter (i + 2)).length := by omega
  have hi0 : i < (List.fibonacciWordIter (i + 2)).length := by omega
  rw [List.fibonacciWord_eq_getElem hi0, List.fibonacciWord_eq_getElem hi1,
    List.fibonacciWord_eq_getElem hi2]
  exact isCubeless_fibonacciWordIter (i + 2) i hi2

/-- The prefixes of the Fibonacci word form an infinite path in $\Gamma$. -/
theorem isGammaPath_fibPath : IsGammaPath fibPath :=
  isGammaPath_ofFn List.fibonacciWord_zero not_fibonacciWord_three_consec

/-- The prefixes of the Thue--Morse word form an infinite path in $\Gamma$. -/
theorem isGammaPath_thueMorsePath : IsGammaPath thueMorsePath :=
  isGammaPath_ofFn TauCeti.thueMorse_zero PaperLib.ThueMorse.not_thueMorse_three_consec

/-- `fibPath` and `thueMorsePath` coincide at level `0`. -/
theorem fibPath_zero_eq_thueMorsePath : fibPath 0 = thueMorsePath 0 := by
  rfl

/-- `fibPath` and `thueMorsePath` coincide at level `1` (`[false]`). -/
theorem fibPath_one_eq_thueMorsePath : fibPath 1 = thueMorsePath 1 := by
  simp [fibPath_def, thueMorsePath_def, List.fibonacciWord_zero, TauCeti.thueMorse_zero]

/-- `fibPath` and `thueMorsePath` coincide along the first two edges from the root
(`[false, true]`). -/
theorem fibPath_two_eq_thueMorsePath : fibPath 2 = thueMorsePath 2 := by
  simp [fibPath_def, thueMorsePath_def, List.ofFn_succ, List.fibonacciWord_zero,
    List.fibonacciWord_one, TauCeti.thueMorse_zero, TauCeti.thueMorse_one]

/-- `fibPath` and `thueMorsePath` diverge at level `3` (`[false, true, false]` vs
`[false, true, true]`). -/
theorem fibPath_three_ne_thueMorsePath : fibPath 3 ≠ thueMorsePath 3 := by
  have htm2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
  intro heq
  have h2 := congrArg (fun l ↦ l[2]?) heq
  simp [fibPath_def, thueMorsePath_def, List.ofFn_succ, List.fibonacciWord_two, htm2] at h2

end Papers.arxiv_2401_12718

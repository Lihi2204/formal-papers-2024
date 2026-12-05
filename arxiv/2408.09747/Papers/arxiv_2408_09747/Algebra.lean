module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Samanta, S. Jana, S. Kar, "Quotient of
   Topological Ternary Semigroup", arXiv:2408.09747, https://arxiv.org/abs/2408.09747v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Algebraic Foundations for Quotients of Topological Ternary Semigroups

This module formalizes the algebraic prerequisites (Section 2) and quotient ternary group
construction (Section 3) of S. Samanta, S. Jana, and S. Kar, *Quotient of Topological Ternary
Semigroup* (`arXiv:2408.09747`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09747.TernarySemigroup`, `Papers.arxiv_2408_09747.tmulUncurry`,
  `Papers.arxiv_2408_09747.tmul_assoc_left_right`, `Papers.arxiv_2408_09747.tmul_assoc_mid`,
  `Papers.arxiv_2408_09747.ternaryMulSet`.
* `Papers.arxiv_2408_09747.IsTernaryInverse`, `Papers.arxiv_2408_09747.IsTernaryInvertible`,
  `Papers.arxiv_2408_09747.isTernaryInverse_unique`,
  `Papers.arxiv_2408_09747.isTernaryInverse_symm`.
* `Papers.arxiv_2408_09747.TernaryGroup`,
  `Papers.arxiv_2408_09747.ternaryGroup_existsUnique_inverse`,
  `Papers.arxiv_2408_09747.tinv`, `Papers.arxiv_2408_09747.tmul_tinv_left`,
  `Papers.arxiv_2408_09747.tinv_tmul_left`, `Papers.arxiv_2408_09747.tmul_tinv_right`,
  `Papers.arxiv_2408_09747.tinv_tmul_right`, `Papers.arxiv_2408_09747.tinv_tinv`,
  `Papers.arxiv_2408_09747.tinv_tmul`, `Papers.arxiv_2408_09747.tmul_cancel_left`,
  `Papers.arxiv_2408_09747.tmul_cancel_mid`, `Papers.arxiv_2408_09747.tmul_cancel_right`.
* `Papers.arxiv_2408_09747.IsTernarySubgroup`,
  `Papers.arxiv_2408_09747.isTernarySubgroup_iff_tinv_closed`,
  `Papers.arxiv_2408_09747.leftCoset`, `Papers.arxiv_2408_09747.rightCoset`,
  `Papers.arxiv_2408_09747.IsNormalTernarySubgroup`,
  `Papers.arxiv_2408_09747.isNormalTernarySubgroup_tfae`.
* `Papers.arxiv_2408_09747.IsTernaryIdeal`, `Papers.arxiv_2408_09747.IsLeftCongruence`,
  `Papers.arxiv_2408_09747.IsRightCongruence`, `Papers.arxiv_2408_09747.IsLateralCongruence`,
  `Papers.arxiv_2408_09747.IsTernaryCongruence`,
  `Papers.arxiv_2408_09747.isTernaryCongruence_iff_triple`.
* `Papers.arxiv_2408_09747.quotientTernarySemigroup`,
  `Papers.arxiv_2408_09747.quotient_tmul_mk`, `Papers.arxiv_2408_09747.quotient_tmul_comm`,
  `Papers.arxiv_2408_09747.rel_eq_preimage_diagonal`,
  `Papers.arxiv_2408_09747.reesRel`, `Papers.arxiv_2408_09747.reesSetoid`,
  `Papers.arxiv_2408_09747.isTernaryCongruence_reesSetoid`,
  `Papers.arxiv_2408_09747.ReesQuotient`,
  `Papers.arxiv_2408_09747.reesQuotientTernarySemigroup`.
* `Papers.arxiv_2408_09747.cosetRel`, `Papers.arxiv_2408_09747.cosetSetoid`,
  `Papers.arxiv_2408_09747.isTernaryCongruence_cosetSetoid`,
  `Papers.arxiv_2408_09747.quotientTernaryGroup`,
  `Papers.arxiv_2408_09747.quotient_tinv_mk`.
* Intended-domain witnesses: `Papers.arxiv_2408_09747.intSubAddTernaryGroup`,
  `Papers.arxiv_2408_09747.evenInt_isNormalTernarySubgroup`,
  `Papers.arxiv_2408_09747.nonnegRealAddTernarySemigroup`,
  `Papers.arxiv_2408_09747.geOneNonnegReal_isTernaryIdeal`.

## Source correspondence

`main.tex`:
* Section 2 (ternary semigroups, inverses, ternary groups, ternary subgroups, cosets, normal
  ternary subgroups, ideals, congruences): `TernarySemigroup`, `IsTernaryInverse`, `TernaryGroup`,
  `\label{ch1:d:tg}` (`IsTernarySubgroup`), `leftCoset`, `rightCoset`, `IsNormalTernarySubgroup`,
  `IsTernaryIdeal`, `IsTernaryCongruence`, `\label{T:th1}` (`isTernaryCongruence_iff_triple`),
  `\label{D:def}` (`quotientTernarySemigroup`), `\label{T:th4}`
  (`isTernaryCongruence_reesSetoid`), and Rees quotient ternary semigroup (`ReesQuotient`).
* Section 3 (commuting product diagram, kernel-pair diagonal, coset equivalence, and quotient
  ternary group): `\label{L:lem1}` (`quotient_tmul_comm`), `\label{L: lem2}`
  (`rel_eq_preimage_diagonal`), coset partition properties (`cosetSetoid`,
  `cosetSetoid_class_eq_leftCoset`, `disjoint_leftCoset_of_not_mem`), and quotient ternary group
  structure (`isTernaryCongruence_cosetSetoid`, `quotientTernaryGroup`, `quotient_tinv_mk`).
-/

@[expose] public section

namespace Papers.arxiv_2408_09747

/-! ### 1. Ternary semigroups and setwise ternary multiplication -/

/-- A ternary semigroup is a type equipped with an associative ternary multiplication
$(a, b, c) \mapsto \mathrm{tmul}\ a\ b\ c$ satisfying $(abc)de = a(bcd)e = ab(cde)$.
Nonemptiness `[Nonempty S]` is passed separately where required. -/
class TernarySemigroup (S : Type*) where
  /-- Ternary multiplication on `S`. -/
  tmul : S → S → S → S
  /-- Left-to-middle associativity: `(abc)de = a(bcd)e`. -/
  tmul_assoc_left : ∀ a b c d e : S,
    tmul (tmul a b c) d e = tmul a (tmul b c d) e
  /-- Middle-to-right associativity: `a(bcd)e = ab(cde)`. -/
  tmul_assoc_right : ∀ a b c d e : S,
    tmul a (tmul b c d) e = tmul a b (tmul c d e)

export TernarySemigroup (tmul tmul_assoc_left tmul_assoc_right)

/-- Uncurried ternary multiplication `S × S × S → S`. -/
def tmulUncurry (S : Type*) [TernarySemigroup S] : S × S × S → S
  | (a, b, c) => tmul a b c

@[simp]
theorem tmulUncurry_apply {S : Type*} [TernarySemigroup S] (a b c : S) :
    tmulUncurry S (a, b, c) = tmul a b c := rfl

section TernarySemigroup

variable {S : Type*} [TernarySemigroup S]

/-- Outer associativity in a ternary semigroup: `(abc)de = ab(cde)`. -/
theorem tmul_assoc_left_right (a b c d e : S) :
    tmul (tmul a b c) d e = tmul a b (tmul c d e) :=
  (tmul_assoc_left a b c d e).trans (tmul_assoc_right a b c d e)

/-- Right-to-middle associativity in a ternary semigroup: `ab(cde) = a(bcd)e`. -/
theorem tmul_assoc_mid (a b c d e : S) :
    tmul a b (tmul c d e) = tmul a (tmul b c d) e :=
  (tmul_assoc_right a b c d e).symm

/-- Elementwise ternary product of three subsets `A, B, C ⊆ S`. -/
def ternaryMulSet (A B C : Set S) : Set S :=
  {x | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, x = tmul a b c}

theorem ternaryMulSet_def (A B C : Set S) :
    ternaryMulSet A B C = {x | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, x = tmul a b c} := rfl

@[simp, grind =]
theorem mem_ternaryMulSet {A B C : Set S} {x : S} :
    x ∈ ternaryMulSet A B C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, x = tmul a b c := Iff.rfl

theorem tmul_mem_ternaryMulSet {A B C : Set S} {a b c : S}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    tmul a b c ∈ ternaryMulSet A B C :=
  ⟨a, ha, b, hb, c, hc, rfl⟩

theorem ternaryMulSet_mono {A A' B B' C C' : Set S}
    (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') :
    ternaryMulSet A B C ⊆ ternaryMulSet A' B' C' := by
  rintro x ⟨a, ha, b, hb, c, hc, rfl⟩
  exact ⟨a, hA ha, b, hB hb, c, hC hc, rfl⟩

end TernarySemigroup

/-! ### 2. Ternary inverses and invertibility -/

section Inverses

variable {S : Type*} [TernarySemigroup S]

/-- `b` is a ternary inverse of `a` in `S` if `abx = bax = xab = xba = x` for every `x : S`. -/
def IsTernaryInverse (a b : S) : Prop :=
  ∀ x : S, tmul a b x = x ∧ tmul b a x = x ∧ tmul x a b = x ∧ tmul x b a = x

theorem isTernaryInverse_def (a b : S) :
    IsTernaryInverse a b ↔
      ∀ x : S, tmul a b x = x ∧ tmul b a x = x ∧ tmul x a b = x ∧ tmul x b a = x := Iff.rfl

/-- `a : S` is ternary invertible if it has a ternary inverse in `S`. -/
def IsTernaryInvertible (a : S) : Prop := ∃ b : S, IsTernaryInverse a b

/-- Ternary inversion is symmetric: if `b` is a ternary inverse of `a`, then `a` is a ternary
inverse of `b`. -/
theorem isTernaryInverse_symm {a b : S} (h : IsTernaryInverse a b) :
    IsTernaryInverse b a := by
  intro x
  rcases h x with ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h4, h3⟩

theorem isTernaryInverse_comm {a b : S} :
    IsTernaryInverse a b ↔ IsTernaryInverse b a :=
  ⟨isTernaryInverse_symm, isTernaryInverse_symm⟩

/-- Uniqueness of ternary inverses when they exist. -/
theorem isTernaryInverse_unique {a b c : S}
    (hb : IsTernaryInverse a b) (hc : IsTernaryInverse a c) : b = c := by
  calc
    b = tmul b a c := (hc b).2.2.1.symm
    _ = c := (hb c).2.1

end Inverses

/-! ### 3. Ternary groups, inverse operation, and cancellation -/

/-- A ternary group is a nonempty ternary semigroup in which each of the equations
`abx = c`, `axb = c`, and `xab = c` admits a solution in `S`. -/
class TernaryGroup (S : Type*) extends TernarySemigroup S where
  /-- Nonemptiness of the underlying carrier `S`. -/
  nonempty : Nonempty S
  /-- Right solvability: for all `a, b, c`, there exists `x` with `abx = c`. -/
  exists_tmul_right : ∀ a b c : S, ∃ x : S, tmul a b x = c
  /-- Lateral (middle) solvability: for all `a, b, c`, there exists `x` with `axb = c`. -/
  exists_tmul_mid : ∀ a b c : S, ∃ x : S, tmul a x b = c
  /-- Left solvability: for all `a, b, c`, there exists `x` with `xab = c`. -/
  exists_tmul_left : ∀ a b c : S, ∃ x : S, tmul x a b = c

export TernaryGroup (exists_tmul_right exists_tmul_mid exists_tmul_left)

/-- Every ternary group is nonempty. -/
instance (priority := 100) TernaryGroup.instNonempty {S : Type*} [TernaryGroup S] :
    Nonempty S :=
  TernaryGroup.nonempty

section TernaryGroup

variable {S : Type*} [TernaryGroup S]

private lemma exists_half_inv (a : S) :
    ∃ b : S, (∀ z : S, tmul b a z = z) ∧ (∀ z : S, tmul z a b = z) := by
  obtain ⟨b, hb⟩ := exists_tmul_right a a a
  obtain ⟨b', hb'⟩ := exists_tmul_left a a a
  have hleft : ∀ z : S, tmul b' a z = z := by
    intro z
    obtain ⟨v, hv⟩ := exists_tmul_right a a z
    calc
      tmul b' a z = tmul b' a (tmul a a v) := by rw [hv]
      _ = tmul (tmul b' a a) a v := (tmul_assoc_left_right b' a a a v).symm
      _ = tmul a a v := by rw [hb']
      _ = z := hv
  have hright : ∀ z : S, tmul z a b = z := by
    intro z
    obtain ⟨w, hw⟩ := exists_tmul_left a a z
    calc
      tmul z a b = tmul (tmul w a a) a b := by rw [hw]
      _ = tmul w (tmul a a a) b := tmul_assoc_left w a a a b
      _ = tmul w a (tmul a a b) := tmul_assoc_right w a a a b
      _ = tmul w a a := by rw [hb]
      _ = z := hw
  have hbb' : b = b' := by
    calc
      b = tmul b' a b := (hleft b).symm
      _ = b' := hright b'
  refine ⟨b, ?_, hright⟩
  intro z
  rw [hbb']
  exact hleft z

/-- Middle cancellation law in a ternary group: `xay = xcy → a = c`. -/
theorem tmul_cancel_mid {x a c y : S} (h : tmul x a y = tmul x c y) : a = c := by
  obtain ⟨x', hx', _⟩ := exists_half_inv x
  obtain ⟨y', _, hy'⟩ := exists_half_inv y
  calc
    a = tmul a y y' := (hy' a).symm
    _ = tmul (tmul x' x a) y y' := by rw [hx' a]
    _ = tmul x' (tmul x a y) y' := tmul_assoc_left x' x a y y'
    _ = tmul x' (tmul x c y) y' := by rw [h]
    _ = tmul (tmul x' x c) y y' := (tmul_assoc_left x' x c y y').symm
    _ = tmul c y y' := by rw [hx' c]
    _ = c := hy' c

/-- Every element in a ternary group possesses a unique ternary inverse. -/
theorem ternaryGroup_existsUnique_inverse (a : S) : ∃! b : S, IsTernaryInverse a b := by
  obtain ⟨b, h1, h2⟩ := exists_half_inv a
  have haba_eq : tmul a (tmul a b a) a = tmul a a a := by
    calc
      tmul a (tmul a b a) a = tmul (tmul a a b) a a := (tmul_assoc_left a a b a a).symm
      _ = tmul a a a := by rw [h2 a]
  have haba : tmul a b a = a := tmul_cancel_mid haba_eq
  have hb_inv : IsTernaryInverse a b := by
    intro x
    refine ⟨?_, h1 x, h2 x, ?_⟩
    · obtain ⟨v, hv⟩ := exists_tmul_right a a x
      calc
        tmul a b x = tmul a b (tmul a a v) := by rw [hv]
        _ = tmul (tmul a b a) a v := (tmul_assoc_left_right a b a a v).symm
        _ = tmul a a v := by rw [haba]
        _ = x := hv
    · obtain ⟨w, hw⟩ := exists_tmul_left a a x
      calc
        tmul x b a = tmul (tmul w a a) b a := by rw [hw]
        _ = tmul w a (tmul a b a) := tmul_assoc_left_right w a a b a
        _ = tmul w a a := by rw [haba]
        _ = x := hw
  exact ⟨b, hb_inv, fun c hc => isTernaryInverse_unique hc hb_inv⟩

/-- The unique ternary inverse of an element `a` in a ternary group. -/
noncomputable def tinv (a : S) : S :=
  Classical.choose (ternaryGroup_existsUnique_inverse a)

theorem isTernaryInverse_tinv (a : S) : IsTernaryInverse a (tinv a) :=
  (Classical.choose_spec (ternaryGroup_existsUnique_inverse a)).1

theorem tinv_eq_of_isTernaryInverse {a b : S} (h : IsTernaryInverse a b) : tinv a = b :=
  isTernaryInverse_unique (isTernaryInverse_tinv a) h

@[simp]
theorem tmul_tinv_left (a x : S) : tmul a (tinv a) x = x :=
  (isTernaryInverse_tinv a x).1

@[simp]
theorem tinv_tmul_left (a x : S) : tmul (tinv a) a x = x :=
  (isTernaryInverse_tinv a x).2.1

@[simp]
theorem tmul_tinv_right (x a : S) : tmul x a (tinv a) = x :=
  (isTernaryInverse_tinv a x).2.2.1

@[simp]
theorem tinv_tmul_right (x a : S) : tmul x (tinv a) a = x :=
  (isTernaryInverse_tinv a x).2.2.2

@[simp]
theorem tinv_tinv (a : S) : tinv (tinv a) = a :=
  tinv_eq_of_isTernaryInverse (isTernaryInverse_symm (isTernaryInverse_tinv a))

@[simp]
theorem tinv_tmul (a b c : S) :
    tinv (tmul a b c) = tmul (tinv c) (tinv b) (tinv a) := by
  refine tinv_eq_of_isTernaryInverse fun x => ⟨?_, ?_, ?_, ?_⟩
  · calc
      tmul (tmul a b c) (tmul (tinv c) (tinv b) (tinv a)) x
          = tmul a b (tmul c (tmul (tinv c) (tinv b) (tinv a)) x) :=
            tmul_assoc_left_right a b c _ x
      _ = tmul a b (tmul (tmul c (tinv c) (tinv b)) (tinv a) x) := by
          rw [tmul_assoc_left c (tinv c) (tinv b) (tinv a) x]
      _ = tmul a b (tmul (tinv b) (tinv a) x) := by rw [tmul_tinv_left]
      _ = tmul (tmul a b (tinv b)) (tinv a) x :=
          (tmul_assoc_left_right a b (tinv b) (tinv a) x).symm
      _ = x := by rw [tmul_tinv_right, tmul_tinv_left]
  · calc
      tmul (tmul (tinv c) (tinv b) (tinv a)) (tmul a b c) x
          = tmul (tinv c) (tinv b) (tmul (tinv a) (tmul a b c) x) :=
            tmul_assoc_left_right (tinv c) (tinv b) (tinv a) (tmul a b c) x
      _ = tmul (tinv c) (tinv b) (tmul (tmul (tinv a) a b) c x) := by
          rw [tmul_assoc_left (tinv a) a b c x]
      _ = tmul (tinv c) (tinv b) (tmul b c x) := by rw [tinv_tmul_left]
      _ = tmul (tmul (tinv c) (tinv b) b) c x :=
          (tmul_assoc_left_right (tinv c) (tinv b) b c x).symm
      _ = x := by rw [tinv_tmul_right, tinv_tmul_left]
  · calc
      tmul x (tmul a b c) (tmul (tinv c) (tinv b) (tinv a))
          = tmul (tmul x a b) c (tmul (tinv c) (tinv b) (tinv a)) :=
            (tmul_assoc_left x a b c _).symm
      _ = tmul (tmul x a b) (tmul c (tinv c) (tinv b)) (tinv a) :=
          tmul_assoc_mid (tmul x a b) c (tinv c) (tinv b) (tinv a)
      _ = tmul (tmul x a b) (tinv b) (tinv a) := by rw [tmul_tinv_left]
      _ = tmul x a (tmul b (tinv b) (tinv a)) :=
          tmul_assoc_left_right x a b (tinv b) (tinv a)
      _ = x := by rw [tmul_tinv_left, tmul_tinv_right]
  · calc
      tmul x (tmul (tinv c) (tinv b) (tinv a)) (tmul a b c)
          = tmul (tmul x (tinv c) (tinv b)) (tinv a) (tmul a b c) :=
            (tmul_assoc_left x (tinv c) (tinv b) (tinv a) _).symm
      _ = tmul (tmul x (tinv c) (tinv b)) (tmul (tinv a) a b) c :=
          tmul_assoc_mid (tmul x (tinv c) (tinv b)) (tinv a) a b c
      _ = tmul (tmul x (tinv c) (tinv b)) b c := by rw [tinv_tmul_left]
      _ = tmul x (tinv c) (tmul (tinv b) b c) :=
          tmul_assoc_left_right x (tinv c) (tinv b) b c
      _ = x := by rw [tinv_tmul_left, tinv_tmul_right]

/-- Left cancellation law in a ternary group: `abx = aby → x = y`. -/
theorem tmul_cancel_left {a b x y : S} (h : tmul a b x = tmul a b y) : x = y := by
  have hx : tmul (tinv b) (tinv a) (tmul a b x) = x := by
    calc
      tmul (tinv b) (tinv a) (tmul a b x)
          = tmul (tmul (tinv b) (tinv a) a) b x :=
            (tmul_assoc_left_right (tinv b) (tinv a) a b x).symm
      _ = tmul (tinv b) b x := by rw [tinv_tmul_right]
      _ = x := tinv_tmul_left b x
  have hy : tmul (tinv b) (tinv a) (tmul a b y) = y := by
    calc
      tmul (tinv b) (tinv a) (tmul a b y)
          = tmul (tmul (tinv b) (tinv a) a) b y :=
            (tmul_assoc_left_right (tinv b) (tinv a) a b y).symm
      _ = tmul (tinv b) b y := by rw [tinv_tmul_right]
      _ = y := tinv_tmul_left b y
  rw [← hx, h, hy]

/-- Right cancellation law in a ternary group: `xab = yab → x = y`. -/
theorem tmul_cancel_right {a b x y : S} (h : tmul x a b = tmul y a b) : x = y := by
  have hx : tmul (tmul x a b) (tinv b) (tinv a) = x := by
    calc
      tmul (tmul x a b) (tinv b) (tinv a)
          = tmul x a (tmul b (tinv b) (tinv a)) :=
            tmul_assoc_left_right x a b (tinv b) (tinv a)
      _ = tmul x a (tinv a) := by rw [tmul_tinv_left]
      _ = x := tmul_tinv_right x a
  have hy : tmul (tmul y a b) (tinv b) (tinv a) = y := by
    calc
      tmul (tmul y a b) (tinv b) (tinv a)
          = tmul y a (tmul b (tinv b) (tinv a)) :=
            tmul_assoc_left_right y a b (tinv b) (tinv a)
      _ = tmul y a (tinv a) := by rw [tmul_tinv_left]
      _ = y := tmul_tinv_right y a
  rw [← hx, h, hy]

@[simp]
theorem tmul_left_cancel_iff (a b x y : S) : tmul a b x = tmul a b y ↔ x = y :=
  ⟨tmul_cancel_left, fun h => by rw [h]⟩

@[simp]
theorem tmul_mid_cancel_iff (a b x y : S) : tmul a x b = tmul a y b ↔ x = y :=
  ⟨tmul_cancel_mid, fun h => by rw [h]⟩

@[simp]
theorem tmul_right_cancel_iff (a b x y : S) : tmul x a b = tmul y a b ↔ x = y :=
  ⟨tmul_cancel_right, fun h => by rw [h]⟩

end TernaryGroup

/-! ### 4. Ternary subgroups, cosets, and normal ternary subgroups -/

section SubgroupsAndCosets

/-- A nonempty subset `T` of a ternary semigroup `S` is a ternary subgroup if it is closed
under ternary multiplication and forms a ternary group under the restricted operation. -/
def IsTernarySubgroup {S : Type*} [TernarySemigroup S] (T : Set S) : Prop :=
  T.Nonempty ∧
  (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, tmul a b c ∈ T) ∧
  (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    (∃ x ∈ T, tmul a b x = c) ∧
    (∃ y ∈ T, tmul a y b = c) ∧
    (∃ z ∈ T, tmul z a b = c))

theorem isTernarySubgroup_def {S : Type*} [TernarySemigroup S] (T : Set S) :
    IsTernarySubgroup T ↔
      T.Nonempty ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, tmul a b c ∈ T) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
        (∃ x ∈ T, tmul a b x = c) ∧
        (∃ y ∈ T, tmul a y b = c) ∧
        (∃ z ∈ T, tmul z a b = c)) := Iff.rfl

section TernaryGroupSubgroup

variable {S : Type*} [TernaryGroup S]

/-- A subset of a ternary group is a ternary subgroup iff it is nonempty, closed under
ternary multiplication, and closed under `tinv`. -/
theorem isTernarySubgroup_iff_tinv_closed {T : Set S} :
    IsTernarySubgroup T ↔
      T.Nonempty ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, tmul a b c ∈ T) ∧
      (∀ a ∈ T, tinv a ∈ T) := by
  constructor
  · rintro ⟨hne, hmul, hsol⟩
    refine ⟨hne, hmul, fun a ha => ?_⟩
    obtain ⟨⟨x, hx, hax⟩, -, -⟩ := hsol a ha a ha a ha
    have hx_eq : x = tinv a :=
      tmul_cancel_left (a := a) (b := a) (hax.trans (tmul_tinv_right a a).symm)
    rwa [← hx_eq]
  · rintro ⟨hne, hmul, hinv⟩
    refine ⟨hne, hmul, fun a ha b hb c hc => ⟨?_, ?_, ?_⟩⟩
    · refine ⟨tmul (tinv b) (tinv a) c, hmul _ (hinv b hb) _ (hinv a ha) c hc, ?_⟩
      calc
        tmul a b (tmul (tinv b) (tinv a) c)
            = tmul (tmul a b (tinv b)) (tinv a) c :=
              (tmul_assoc_left_right a b (tinv b) (tinv a) c).symm
        _ = tmul a (tinv a) c := by rw [tmul_tinv_right]
        _ = c := tmul_tinv_left a c
    · refine ⟨tmul (tinv a) c (tinv b), hmul _ (hinv a ha) c hc _ (hinv b hb), ?_⟩
      calc
        tmul a (tmul (tinv a) c (tinv b)) b
            = tmul (tmul a (tinv a) c) (tinv b) b := (tmul_assoc_left a (tinv a) c (tinv b) b).symm
        _ = tmul c (tinv b) b := by rw [tmul_tinv_left]
        _ = c := tinv_tmul_right c b
    · refine ⟨tmul c (tinv b) (tinv a), hmul c hc _ (hinv b hb) _ (hinv a ha), ?_⟩
      calc
        tmul (tmul c (tinv b) (tinv a)) a b
            = tmul c (tinv b) (tmul (tinv a) a b) :=
              tmul_assoc_left_right c (tinv b) (tinv a) a b
        _ = tmul c (tinv b) b := by rw [tinv_tmul_left]
        _ = c := tinv_tmul_right c b

theorem IsTernarySubgroup.nonempty {T : Set S} (hT : IsTernarySubgroup T) : T.Nonempty := hT.1

theorem IsTernarySubgroup.tmul_mem {T : Set S} (hT : IsTernarySubgroup T)
    {a b c : S} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) : tmul a b c ∈ T :=
  hT.2.1 a ha b hb c hc

theorem IsTernarySubgroup.tinv_mem {T : Set S} (hT : IsTernarySubgroup T)
    {a : S} (ha : a ∈ T) : tinv a ∈ T :=
  (isTernarySubgroup_iff_tinv_closed.mp hT).2.2 a ha

/-- Left coset `aHH` of a subset `H` in a ternary semigroup. -/
def leftCoset {S : Type*} [TernarySemigroup S] (a : S) (H : Set S) : Set S :=
  ternaryMulSet {a} H H

/-- Right coset `HHa` of a subset `H` in a ternary semigroup. -/
def rightCoset {S : Type*} [TernarySemigroup S] (H : Set S) (a : S) : Set S :=
  ternaryMulSet H H {a}

@[simp, grind =]
theorem mem_leftCoset {S : Type*} [TernarySemigroup S] {a x : S} {H : Set S} :
    x ∈ leftCoset a H ↔ ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = tmul a h₁ h₂ := by
  simp [leftCoset, ternaryMulSet]

@[simp, grind =]
theorem mem_rightCoset {S : Type*} [TernarySemigroup S] {a x : S} {H : Set S} :
    x ∈ rightCoset H a ↔ ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = tmul h₁ h₂ a := by
  simp [rightCoset, ternaryMulSet]

/-- Every element `a` belongs to its own left coset `aHH` when `H` is a ternary subgroup. -/
theorem mem_leftCoset_self {H : Set S} (hH : IsTernarySubgroup H) (a : S) :
    a ∈ leftCoset a H := by
  obtain ⟨h, hh⟩ := hH.nonempty
  exact mem_leftCoset.mpr ⟨h, hh, tinv h, hH.tinv_mem hh, (tmul_tinv_right a h).symm⟩

/-- For `h ∈ H`, the left coset `hHH` equals `H`. -/
theorem leftCoset_eq_self_of_mem {H : Set S} (hH : IsTernarySubgroup H) {h : S} (hh : h ∈ H) :
    leftCoset h H = H := by
  ext x
  constructor
  · rintro hx
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_leftCoset.mp hx
    exact hH.tmul_mem hh hh₁ hh₂
  · intro hx
    refine mem_leftCoset.mpr ⟨tinv h, hH.tinv_mem hh, x, hx, ?_⟩
    exact (tmul_tinv_left h x).symm

/-- For `a ∉ H`, the left coset `aHH` is disjoint from `H`. -/
theorem disjoint_leftCoset_of_not_mem {H : Set S} (hH : IsTernarySubgroup H)
    {a : S} (ha : a ∉ H) : Disjoint (leftCoset a H) H := by
  rw [Set.disjoint_left]
  intro x hxa hxH
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_leftCoset.mp hxa
  have ha_mem : a ∈ H := by
    have ha_eq : a = tmul (tmul a h₁ h₂) (tinv h₂) (tinv h₁) := by
      calc
        a = tmul a h₁ (tinv h₁) := (tmul_tinv_right a h₁).symm
        _ = tmul a h₁ (tmul h₂ (tinv h₂) (tinv h₁)) := by rw [tmul_tinv_left]
        _ = tmul (tmul a h₁ h₂) (tinv h₂) (tinv h₁) :=
            (tmul_assoc_left_right a h₁ h₂ (tinv h₂) (tinv h₁)).symm
    rw [ha_eq]
    exact hH.tmul_mem hxH (hH.tinv_mem hh₂) (hH.tinv_mem hh₁)
  exact ha ha_mem

/-- A ternary subgroup `H` of a ternary group `S` is normal if `g h g⁻¹ ∈ H` for all
`g : S` and `h ∈ H`. -/
def IsNormalTernarySubgroup (H : Set S) : Prop :=
  IsTernarySubgroup H ∧ ∀ g : S, ∀ h ∈ H, tmul g h (tinv g) ∈ H

theorem isNormalTernarySubgroup_def (H : Set S) :
    IsNormalTernarySubgroup H ↔
      IsTernarySubgroup H ∧ ∀ g : S, ∀ h ∈ H, tmul g h (tinv g) ∈ H := Iff.rfl

theorem IsNormalTernarySubgroup.toIsTernarySubgroup {H : Set S}
    (hH : IsNormalTernarySubgroup H) : IsTernarySubgroup H := hH.1

theorem IsNormalTernarySubgroup.conj_mem {H : Set S}
    (hH : IsNormalTernarySubgroup H) (g : S) {h : S} (hh : h ∈ H) :
    tmul g h (tinv g) ∈ H := hH.2 g h hh

/-- Equivalence of the three characterizations of a normal ternary subgroup `H`:
(a) `g H g⁻¹ ⊆ H` for all `g`,
(b) `g h H = H g h` for all `g, h`, and
(c) `H H g = g H H = H g H` for all `g`. -/
theorem isNormalTernarySubgroup_tfae {H : Set S} (hH : IsTernarySubgroup H) :
    List.TFAE
      [ IsNormalTernarySubgroup H,
        ∀ g : S, ternaryMulSet {g} H {tinv g} ⊆ H,
        ∀ g h : S, ternaryMulSet {g} {h} H = ternaryMulSet H {g} {h},
        ∀ g : S, ternaryMulSet H H {g} = ternaryMulSet {g} H H ∧
          ternaryMulSet {g} H H = ternaryMulSet H {g} H ] := by
  tfae_have 1 → 2 := by
    intro hN g x hx
    rcases mem_ternaryMulSet.mp hx with ⟨a, ha, h, hh, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
    exact hN.conj_mem g hh
  tfae_have 2 → 3 := by
    intro hsub g h
    have hconj : ∀ u : S, ∀ x ∈ H, tmul u x (tinv u) ∈ H := fun u x hx =>
      hsub u (tmul_mem_ternaryMulSet rfl hx rfl)
    have hconj' : ∀ u : S, ∀ x ∈ H, tmul (tinv u) x u ∈ H := by
      intro u x hx
      simpa [tinv_tinv] using hconj (tinv u) x hx
    ext y
    constructor
    · intro hy
      rcases mem_ternaryMulSet.mp hy with ⟨g', hg', h', hh', x, hx, rfl⟩
      rw [Set.mem_singleton_iff] at hg' hh'
      subst g' h'
      refine mem_ternaryMulSet.mpr ⟨tmul g (tmul h x (tinv h)) (tinv g), ?_, g, rfl, h, rfl, ?_⟩
      · exact hconj g _ (hconj h x hx)
      · calc
          tmul g h x = tmul (tmul g h x) (tinv h) h := (tinv_tmul_right (tmul g h x) h).symm
          _ = tmul (tmul (tmul g h x) (tinv h) (tinv g)) g h := by
              calc
                tmul (tmul g h x) (tinv h) h
                    = tmul (tmul g h x) (tinv h) (tmul (tinv g) g h) := by rw [tinv_tmul_left]
                _ = tmul (tmul (tmul g h x) (tinv h) (tinv g)) g h :=
                    (tmul_assoc_left_right _ (tinv h) (tinv g) g h).symm
          _ = tmul (tmul g (tmul h x (tinv h)) (tinv g)) g h := by
              rw [tmul_assoc_left g h x (tinv h) (tinv g)]
    · intro hy
      rcases mem_ternaryMulSet.mp hy with ⟨x, hx, g', hg', h', hh', rfl⟩
      rw [Set.mem_singleton_iff] at hg' hh'
      subst g' h'
      refine mem_ternaryMulSet.mpr ⟨g, rfl, h, rfl, tmul (tinv h) (tmul (tinv g) x g) h, ?_, ?_⟩
      · exact hconj' h _ (hconj' g x hx)
      · calc
          tmul x g h = tmul g (tinv g) (tmul x g h) := (tmul_tinv_left g _).symm
          _ = tmul g (tmul (tinv g) x g) h := (tmul_assoc_right g (tinv g) x g h).symm
          _ = tmul g (tmul h (tinv h) (tmul (tinv g) x g)) h := by rw [tmul_tinv_left]
          _ = tmul g h (tmul (tinv h) (tmul (tinv g) x g) h) :=
              tmul_assoc_right g h (tinv h) (tmul (tinv g) x g) h
  tfae_have 3 → 4 := by
    intro hgh g
    have h1 : ternaryMulSet H H {g} = ternaryMulSet H {g} H := by
      ext y
      constructor
      · intro hy
        rcases mem_ternaryMulSet.mp hy with ⟨h₁, hh₁, h₂, hh₂, g', hg', rfl⟩
        rw [Set.mem_singleton_iff] at hg'
        subst g'
        have hmem : tmul h₁ h₂ g ∈ ternaryMulSet {h₂} {g} H := by
          rw [hgh h₂ g]
          exact tmul_mem_ternaryMulSet hh₁ rfl rfl
        rcases mem_ternaryMulSet.mp hmem with ⟨h₂', hh₂', g', hg', h₃, hh₃, heq⟩
        rw [Set.mem_singleton_iff] at hh₂' hg'
        subst h₂' g'
        rw [heq]
        exact tmul_mem_ternaryMulSet hh₂ rfl hh₃
      · intro hy
        rcases mem_ternaryMulSet.mp hy with ⟨h₁, hh₁, g', hg', h₂, hh₂, rfl⟩
        rw [Set.mem_singleton_iff] at hg'
        subst g'
        have hmem : tmul h₁ g h₂ ∈ ternaryMulSet H {h₁} {g} := by
          rw [← hgh h₁ g]
          exact tmul_mem_ternaryMulSet rfl rfl hh₂
        rcases mem_ternaryMulSet.mp hmem with ⟨h₃, hh₃, h₁', hh₁', g', hg', heq⟩
        rw [Set.mem_singleton_iff] at hh₁' hg'
        subst h₁' g'
        rw [heq]
        exact tmul_mem_ternaryMulSet hh₃ hh₁ rfl
    have h2 : ternaryMulSet {g} H H = ternaryMulSet H {g} H := by
      ext y
      constructor
      · intro hy
        rcases mem_ternaryMulSet.mp hy with ⟨g', hg', h₁, hh₁, h₂, hh₂, rfl⟩
        rw [Set.mem_singleton_iff] at hg'
        subst g'
        have hmem : tmul g h₁ h₂ ∈ ternaryMulSet H {g} {h₁} := by
          rw [← hgh g h₁]
          exact tmul_mem_ternaryMulSet rfl rfl hh₂
        rcases mem_ternaryMulSet.mp hmem with ⟨h₃, hh₃, g', hg', h₁', hh₁', heq⟩
        rw [Set.mem_singleton_iff] at hg' hh₁'
        subst g' h₁'
        rw [heq]
        exact tmul_mem_ternaryMulSet hh₃ rfl hh₁
      · intro hy
        rcases mem_ternaryMulSet.mp hy with ⟨h₁, hh₁, g', hg', h₂, hh₂, rfl⟩
        rw [Set.mem_singleton_iff] at hg'
        subst g'
        have hmem : tmul h₁ g h₂ ∈ ternaryMulSet {g} {h₂} H := by
          rw [hgh g h₂]
          exact tmul_mem_ternaryMulSet hh₁ rfl rfl
        rcases mem_ternaryMulSet.mp hmem with ⟨g', hg', h₂', hh₂', h₃, hh₃, heq⟩
        rw [Set.mem_singleton_iff] at hg' hh₂'
        subst g' h₂'
        rw [heq]
        exact tmul_mem_ternaryMulSet rfl hh₂ hh₃
    exact ⟨h1.trans h2.symm, h2⟩
  tfae_have 4 → 1 := by
    intro hcoset
    refine ⟨hH, fun g h hh => ?_⟩
    obtain ⟨h1, h2⟩ := hcoset g
    have hmem : tmul h g h ∈ ternaryMulSet H H {g} := by
      rw [h1, h2]
      exact tmul_mem_ternaryMulSet hh rfl hh
    rcases mem_ternaryMulSet.mp hmem with ⟨h₁, hh₁, h₂, hh₂, g', hg', heq⟩
    rw [Set.mem_singleton_iff] at hg'
    subst g'
    have hconj : tmul g h (tinv g) = tmul (tinv h) h₁ h₂ := by
      calc
        tmul g h (tinv g)
            = tmul (tmul (tinv h) h g) h (tinv g) := by rw [tinv_tmul_left]
        _ = tmul (tinv h) (tmul h g h) (tinv g) := tmul_assoc_left (tinv h) h g h (tinv g)
        _ = tmul (tinv h) (tmul h₁ h₂ g) (tinv g) := by rw [heq]
        _ = tmul (tmul (tinv h) h₁ h₂) g (tinv g) :=
            (tmul_assoc_left (tinv h) h₁ h₂ g (tinv g)).symm
        _ = tmul (tinv h) h₁ h₂ := tmul_tinv_right _ g
    rw [hconj]
    exact hH.tmul_mem (hH.tinv_mem hh) hh₁ hh₂
  tfae_finish

theorem isNormalTernarySubgroup_iff_conj_subset {H : Set S} (hH : IsTernarySubgroup H) :
    IsNormalTernarySubgroup H ↔ ∀ g : S, ternaryMulSet {g} H {tinv g} ⊆ H :=
  (isNormalTernarySubgroup_tfae hH).out 1 2

theorem isNormalTernarySubgroup_iff_comm_pair {H : Set S} (hH : IsTernarySubgroup H) :
    IsNormalTernarySubgroup H ↔ ∀ g h : S, ternaryMulSet {g} {h} H = ternaryMulSet H {g} {h} :=
  (isNormalTernarySubgroup_tfae hH).out 1 3

theorem isNormalTernarySubgroup_iff_cosets_eq {H : Set S} (hH : IsTernarySubgroup H) :
    IsNormalTernarySubgroup H ↔
      ∀ g : S, ternaryMulSet H H {g} = ternaryMulSet {g} H H ∧
        ternaryMulSet {g} H H = ternaryMulSet H {g} H :=
  (isNormalTernarySubgroup_tfae hH).out 1 4

end TernaryGroupSubgroup

end SubgroupsAndCosets

/-! ### 5. Ternary ideals and congruences -/

section IdealsAndCongruences

variable {S : Type*} [TernarySemigroup S]

/-- A nonempty subset `I` of a ternary semigroup `S` is a ternary ideal if `SSI ⊆ I`,
`SIS ⊆ I`, and `ISS ⊆ I`. -/
def IsTernaryIdeal (I : Set S) : Prop :=
  I.Nonempty ∧
  (∀ a b : S, ∀ x ∈ I, tmul a b x ∈ I) ∧
  (∀ a b : S, ∀ x ∈ I, tmul a x b ∈ I) ∧
  (∀ a b : S, ∀ x ∈ I, tmul x a b ∈ I)

theorem isTernaryIdeal_iff_ternaryMulSet (I : Set S) :
    IsTernaryIdeal I ↔
      I.Nonempty ∧
      ternaryMulSet Set.univ Set.univ I ⊆ I ∧
      ternaryMulSet Set.univ I Set.univ ⊆ I ∧
      ternaryMulSet I Set.univ Set.univ ⊆ I := by
  constructor
  · rintro ⟨hne, hl, hm, hr⟩
    refine ⟨hne, ?_, ?_, ?_⟩
    · rintro y ⟨a, _, b, _, x, hx, rfl⟩; exact hl a b x hx
    · rintro y ⟨a, _, x, hx, b, _, rfl⟩; exact hm a b x hx
    · rintro y ⟨x, hx, a, _, b, _, rfl⟩; exact hr a b x hx
  · rintro ⟨hne, hl, hm, hr⟩
    refine ⟨hne, fun a b x hx => ?_, fun a b x hx => ?_, fun a b x hx => ?_⟩
    · exact hl (tmul_mem_ternaryMulSet (Set.mem_univ a) (Set.mem_univ b) hx)
    · exact hm (tmul_mem_ternaryMulSet (Set.mem_univ a) hx (Set.mem_univ b))
    · exact hr (tmul_mem_ternaryMulSet hx (Set.mem_univ a) (Set.mem_univ b))

/-- An equivalence relation `ρ` on `S` is a left congruence if `a ~ b → (sta) ~ (stb)`. -/
def IsLeftCongruence (ρ : Setoid S) : Prop :=
  ∀ ⦃a b : S⦄, ρ a b → ∀ s t : S, ρ (tmul s t a) (tmul s t b)

/-- An equivalence relation `ρ` on `S` is a right congruence if `a ~ b → (ast) ~ (bst)`. -/
def IsRightCongruence (ρ : Setoid S) : Prop :=
  ∀ ⦃a b : S⦄, ρ a b → ∀ s t : S, ρ (tmul a s t) (tmul b s t)

/-- An equivalence relation `ρ` on `S` is a lateral congruence if `a ~ b → (sat) ~ (sbt)`. -/
def IsLateralCongruence (ρ : Setoid S) : Prop :=
  ∀ ⦃a b : S⦄, ρ a b → ∀ s t : S, ρ (tmul s a t) (tmul s b t)

/-- An equivalence relation `ρ` on `S` is a ternary congruence if it is simultaneously a left,
right, and lateral congruence. -/
def IsTernaryCongruence (ρ : Setoid S) : Prop :=
  IsLeftCongruence ρ ∧ IsRightCongruence ρ ∧ IsLateralCongruence ρ

/-- An equivalence relation `ρ` on a ternary semigroup `S` is a ternary congruence iff it
respects ternary multiplication in all three arguments simultaneously. -/
theorem isTernaryCongruence_iff_triple (ρ : Setoid S) :
    IsTernaryCongruence ρ ↔
      ∀ ⦃a b c d e f : S⦄, ρ a b → ρ c d → ρ e f → ρ (tmul a c e) (tmul b d f) := by
  constructor
  · rintro ⟨hl, hr, hm⟩ a b c d e f hab hcd hef
    exact ρ.trans (hr hab c e) (ρ.trans (hm hcd b e) (hl hef b d))
  · intro h
    refine ⟨fun a b hab s t => ?_, fun a b hab s t => ?_, fun a b hab s t => ?_⟩
    · exact h (ρ.refl s) (ρ.refl t) hab
    · exact h hab (ρ.refl s) (ρ.refl t)
    · exact h (ρ.refl s) hab (ρ.refl t)

end IdealsAndCongruences

/-! ### 6. Quotient ternary semigroup, commuting diagram, kernel diagonal, and Rees quotient -/

section Quotients

variable {S : Type*} [TernarySemigroup S]

/-- Induced ternary semigroup structure on `Quotient ρ` for a ternary congruence `ρ`. -/
@[instance_reducible]
def quotientTernarySemigroup (ρ : Setoid S) (hρ : IsTernaryCongruence ρ) :
    TernarySemigroup (Quotient ρ) where
  tmul x y z :=
    Quotient.liftOn x
      (fun a => Quotient.liftOn₂ y z
        (fun b c => Quotient.mk ρ (tmul a b c))
        (fun b₁ c₁ b₂ c₂ hb hc => Quotient.sound
          ((isTernaryCongruence_iff_triple ρ).mp hρ (ρ.refl a) hb hc)))
      (fun a₁ a₂ ha => Quotient.inductionOn₂ y z fun b c => Quotient.sound
        ((isTernaryCongruence_iff_triple ρ).mp hρ ha (ρ.refl b) (ρ.refl c)))
  tmul_assoc_left := by
    intro x y z u v
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    induction u using Quotient.ind with | _ d =>
    induction v using Quotient.ind with | _ e =>
    exact congrArg (Quotient.mk ρ) (tmul_assoc_left a b c d e)
  tmul_assoc_right := by
    intro x y z u v
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    induction u using Quotient.ind with | _ d =>
    induction v using Quotient.ind with | _ e =>
    exact congrArg (Quotient.mk ρ) (tmul_assoc_right a b c d e)

@[simp]
theorem quotient_tmul_mk (ρ : Setoid S) (hρ : IsTernaryCongruence ρ) (a b c : S) :
    (quotientTernarySemigroup ρ hρ).tmul
        (Quotient.mk ρ a) (Quotient.mk ρ b) (Quotient.mk ρ c) =
      Quotient.mk ρ (tmul a b c) := rfl

/-- Commuting diagram for quotient ternary multiplication:
`π_ρ ∘ f = g ∘ (π_ρ × π_ρ × π_ρ)`. -/
theorem quotient_tmul_comm (ρ : Setoid S) (hρ : IsTernaryCongruence ρ) :
    Quotient.mk ρ ∘ tmulUncurry S =
      @tmulUncurry (Quotient ρ) (quotientTernarySemigroup ρ hρ) ∘
        Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ)) := by
  funext ⟨a, b, c⟩
  rfl

/-- Kernel-pair characterization of an equivalence relation via the diagonal of the quotient:
`ρ = (π_ρ × π_ρ)⁻¹(Δ(S / ρ))`. -/
theorem rel_eq_preimage_diagonal {α : Type*} (ρ : Setoid α) :
    {p : α × α | ρ p.1 p.2} =
      Prod.map (Quotient.mk ρ) (Quotient.mk ρ) ⁻¹' Set.diagonal (Quotient ρ) := by
  ext ⟨a, b⟩
  simp [Quotient.eq]

/-- The Rees congruence relation `(I ×ˢ I) ∪ Set.diagonal S` associated to `I : Set S`. -/
def reesRel {α : Type*} (I : Set α) : Set (α × α) := (I ×ˢ I) ∪ Set.diagonal α

@[simp, grind =]
theorem mem_reesRel {α : Type*} {I : Set α} {p : α × α} :
    p ∈ reesRel I ↔ (p.1 ∈ I ∧ p.2 ∈ I) ∨ p.1 = p.2 := by
  simp [reesRel]

/-- The `Setoid` on `α` determined by the Rees relation `(I ×ˢ I) ∪ Set.diagonal α`. -/
def reesSetoid {α : Type*} (I : Set α) : Setoid α where
  r a b := (a, b) ∈ reesRel I
  iseqv :=
    { refl := fun a => Or.inr rfl
      symm := fun {a b} h => by
        rcases mem_reesRel.mp h with ⟨ha, hb⟩ | hab
        · exact mem_reesRel.mpr (Or.inl ⟨hb, ha⟩)
        · exact mem_reesRel.mpr (Or.inr hab.symm)
      trans := fun {a b c} h₁ h₂ => by
        rcases mem_reesRel.mp h₁ with ⟨ha, hb⟩ | hab
        · rcases mem_reesRel.mp h₂ with ⟨_, hc⟩ | hbc
          · exact mem_reesRel.mpr (Or.inl ⟨ha, hc⟩)
          · change b = c at hbc
            exact mem_reesRel.mpr (Or.inl ⟨ha, hbc ▸ hb⟩)
        · change a = b at hab
          rwa [hab] }

@[simp]
theorem reesSetoid_apply {α : Type*} (I : Set α) (a b : α) :
    (reesSetoid I).r a b ↔ (a ∈ I ∧ b ∈ I) ∨ a = b := by
  change (a, b) ∈ reesRel I ↔ _
  simp

/-- If `I` is a ternary ideal of `S`, then `reesSetoid I` is a ternary congruence on `S`. -/
theorem isTernaryCongruence_reesSetoid {I : Set S} (hI : IsTernaryIdeal I) :
    IsTernaryCongruence (reesSetoid I) := by
  rcases hI with ⟨_, hl, hm, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab s t
    rcases (reesSetoid_apply I a b).mp hab with ⟨ha, hb⟩ | rfl
    · exact (reesSetoid_apply I _ _).mpr (Or.inl ⟨hl s t a ha, hl s t b hb⟩)
    · exact (reesSetoid I).refl _
  · intro a b hab s t
    rcases (reesSetoid_apply I a b).mp hab with ⟨ha, hb⟩ | rfl
    · exact (reesSetoid_apply I _ _).mpr (Or.inl ⟨hr s t a ha, hr s t b hb⟩)
    · exact (reesSetoid I).refl _
  · intro a b hab s t
    rcases (reesSetoid_apply I a b).mp hab with ⟨ha, hb⟩ | rfl
    · exact (reesSetoid_apply I _ _).mpr (Or.inl ⟨hm s t a ha, hm s t b hb⟩)
    · exact (reesSetoid I).refl _

/-- The Rees quotient `S / I` of a type `S` modulo a subset `I`. -/
abbrev ReesQuotient (S : Type*) (I : Set S) : Type _ :=
  Quotient (reesSetoid I)

/-- Ternary semigroup structure on the Rees quotient `S / I`. -/
@[instance_reducible]
def reesQuotientTernarySemigroup {I : Set S} (hI : IsTernaryIdeal I) :
    TernarySemigroup (ReesQuotient S I) :=
  quotientTernarySemigroup (reesSetoid I) (isTernaryCongruence_reesSetoid hI)

end Quotients

/-! ### 7. Coset equivalence and quotient ternary group `S / H` -/

section QuotientTernaryGroup

variable {S : Type*} [TernaryGroup S]

/-- Left-coset equivalence relation on `S`: `a ~ b` iff `aHH = bHH`. -/
def cosetRel (H : Set S) (a b : S) : Prop :=
  leftCoset a H = leftCoset b H

theorem cosetRel_def (H : Set S) (a b : S) :
    cosetRel H a b ↔ leftCoset a H = leftCoset b H := Iff.rfl

/-- Characterization `aHH = bHH ↔ b ∈ aHH` for any ternary subgroup `H`. -/
theorem cosetRel_iff_mem_leftCoset {H : Set S} (hH : IsTernarySubgroup H) (a b : S) :
    cosetRel H a b ↔ b ∈ leftCoset a H := by
  constructor
  · intro h
    rw [cosetRel_def] at h
    rw [h]
    exact mem_leftCoset_self hH b
  · intro hb
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_leftCoset.mp hb
    ext x
    constructor
    · intro hx
      obtain ⟨h₃, hh₃, h₄, hh₄, rfl⟩ := mem_leftCoset.mp hx
      have ha_eq : a = tmul (tmul a h₁ h₂) (tinv h₂) (tinv h₁) := by
        calc
          a = tmul a h₁ (tinv h₁) := (tmul_tinv_right a h₁).symm
          _ = tmul a h₁ (tmul h₂ (tinv h₂) (tinv h₁)) := by rw [tmul_tinv_left]
          _ = tmul (tmul a h₁ h₂) (tinv h₂) (tinv h₁) :=
              (tmul_assoc_left_right a h₁ h₂ (tinv h₂) (tinv h₁)).symm
      refine mem_leftCoset.mpr ⟨tmul (tinv h₂) (tinv h₁) h₃,
        hH.tmul_mem (hH.tinv_mem hh₂) (hH.tinv_mem hh₁) hh₃, h₄, hh₄, ?_⟩
      calc
        tmul a h₃ h₄
            = tmul (tmul (tmul a h₁ h₂) (tinv h₂) (tinv h₁)) h₃ h₄ := by nth_rw 1 [ha_eq]
        _ = tmul (tmul a h₁ h₂) (tmul (tinv h₂) (tinv h₁) h₃) h₄ :=
            tmul_assoc_left (tmul a h₁ h₂) (tinv h₂) (tinv h₁) h₃ h₄
    · intro hx
      obtain ⟨h₃, hh₃, h₄, hh₄, rfl⟩ := mem_leftCoset.mp hx
      refine mem_leftCoset.mpr ⟨tmul h₁ h₂ h₃, hH.tmul_mem hh₁ hh₂ hh₃, h₄, hh₄, ?_⟩
      exact tmul_assoc_left a h₁ h₂ h₃ h₄

theorem cosetRel_iff_exists_tmul {H : Set S} (hH : IsTernarySubgroup H) (a b : S) :
    cosetRel H a b ↔ ∃ h₁ ∈ H, ∃ h₂ ∈ H, b = tmul a h₁ h₂ := by
  rw [cosetRel_iff_mem_leftCoset hH, mem_leftCoset]

theorem cosetRel_iff_tinv_mul_mem {H : Set S} (hH : IsTernarySubgroup H) (a b : S) :
    cosetRel H a b ↔ ∀ h₀ ∈ H, tmul (tinv a) b h₀ ∈ H := by
  rw [cosetRel_iff_exists_tmul hH]
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩ h₀ hh₀
    have heq : tmul (tinv a) (tmul a h₁ h₂) h₀ = tmul h₁ h₂ h₀ := by
      calc
        tmul (tinv a) (tmul a h₁ h₂) h₀
            = tmul (tmul (tinv a) a h₁) h₂ h₀ := (tmul_assoc_left (tinv a) a h₁ h₂ h₀).symm
        _ = tmul h₁ h₂ h₀ := by rw [tinv_tmul_left]
    rw [heq]
    exact hH.tmul_mem hh₁ hh₂ hh₀
  · intro hall
    obtain ⟨h₀, hh₀⟩ := hH.nonempty
    refine ⟨tmul (tinv a) b h₀, hall h₀ hh₀, tinv h₀, hH.tinv_mem hh₀, ?_⟩
    calc
      b = tmul b h₀ (tinv h₀) := (tmul_tinv_right b h₀).symm
      _ = tmul (tmul a (tinv a) b) h₀ (tinv h₀) := by rw [tmul_tinv_left]
      _ = tmul a (tmul (tinv a) b h₀) (tinv h₀) := tmul_assoc_left a (tinv a) b h₀ (tinv h₀)

/-- Left-coset `Setoid` on `S` determined by `aHH = bHH`. -/
def cosetSetoid (H : Set S) : Setoid S where
  r := cosetRel H
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

@[simp]
theorem cosetSetoid_apply (H : Set S) (a b : S) :
    (cosetSetoid H).r a b ↔ leftCoset a H = leftCoset b H := Iff.rfl

/-- The equivalence class of `a` under `cosetSetoid H` is the left coset `aHH`. -/
theorem cosetSetoid_class_eq_leftCoset {H : Set S} (hH : IsTernarySubgroup H) (a : S) :
    {b : S | (cosetSetoid H).r a b} = leftCoset a H := by
  ext b
  exact cosetRel_iff_mem_leftCoset hH a b

/-- If `H` is a normal ternary subgroup of `S`, then `cosetSetoid H` is a ternary congruence. -/
theorem isTernaryCongruence_cosetSetoid {H : Set S} (hN : IsNormalTernarySubgroup H) :
    IsTernaryCongruence (cosetSetoid H) := by
  have hH := hN.toIsTernarySubgroup
  have hcos := (isNormalTernarySubgroup_iff_cosets_eq hH).mp hN
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab s t
    change cosetRel H a b at hab
    change cosetRel H (tmul s t a) (tmul s t b)
    rw [cosetRel_iff_exists_tmul hH] at hab ⊢
    rcases hab with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
    exact (tmul_assoc_left_right s t a h₁ h₂).symm
  · intro a b hab s t
    change cosetRel H a b at hab
    change cosetRel H (tmul a s t) (tmul b s t)
    rw [cosetRel_iff_exists_tmul hH] at hab ⊢
    rcases hab with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    have hs : tmul h₁ h₂ s ∈ ternaryMulSet {s} H H := by
      rw [← (hcos s).1]
      exact tmul_mem_ternaryMulSet hh₁ hh₂ rfl
    rcases mem_ternaryMulSet.mp hs with ⟨s', hs', k₁, hk₁, k₂, hk₂, hs_eq⟩
    rw [Set.mem_singleton_iff] at hs'
    subst s'
    have ht : tmul k₁ k₂ t ∈ ternaryMulSet {t} H H := by
      rw [← (hcos t).1]
      exact tmul_mem_ternaryMulSet hk₁ hk₂ rfl
    rcases mem_ternaryMulSet.mp ht with ⟨t', ht', k₃, hk₃, k₄, hk₄, ht_eq⟩
    rw [Set.mem_singleton_iff] at ht'
    subst t'
    refine ⟨k₃, hk₃, k₄, hk₄, ?_⟩
    calc
      tmul (tmul a h₁ h₂) s t = tmul a (tmul h₁ h₂ s) t := tmul_assoc_left a h₁ h₂ s t
      _ = tmul a (tmul s k₁ k₂) t := by rw [hs_eq]
      _ = tmul (tmul a s k₁) k₂ t := (tmul_assoc_left a s k₁ k₂ t).symm
      _ = tmul a s (tmul k₁ k₂ t) := tmul_assoc_left_right a s k₁ k₂ t
      _ = tmul a s (tmul t k₃ k₄) := by rw [ht_eq]
      _ = tmul (tmul a s t) k₃ k₄ := (tmul_assoc_left_right a s t k₃ k₄).symm
  · intro a b hab s t
    change cosetRel H a b at hab
    change cosetRel H (tmul s a t) (tmul s b t)
    rw [cosetRel_iff_exists_tmul hH] at hab ⊢
    rcases hab with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    have ht : tmul h₁ h₂ t ∈ ternaryMulSet {t} H H := by
      rw [← (hcos t).1]
      exact tmul_mem_ternaryMulSet hh₁ hh₂ rfl
    rcases mem_ternaryMulSet.mp ht with ⟨t', ht', k₁, hk₁, k₂, hk₂, ht_eq⟩
    rw [Set.mem_singleton_iff] at ht'
    subst t'
    refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
    calc
      tmul s (tmul a h₁ h₂) t = tmul (tmul s a h₁) h₂ t := (tmul_assoc_left s a h₁ h₂ t).symm
      _ = tmul s a (tmul h₁ h₂ t) := tmul_assoc_left_right s a h₁ h₂ t
      _ = tmul s a (tmul t k₁ k₂) := by rw [ht_eq]
      _ = tmul (tmul s a t) k₁ k₂ := (tmul_assoc_left_right s a t k₁ k₂).symm

/-- Quotient ternary group `S / H` for a normal ternary subgroup `H` of `S`. -/
@[instance_reducible]
def quotientTernaryGroup {H : Set S} (hN : IsNormalTernarySubgroup H) :
    TernaryGroup (Quotient (cosetSetoid H)) where
  toTernarySemigroup :=
    quotientTernarySemigroup (cosetSetoid H) (isTernaryCongruence_cosetSetoid hN)
  nonempty := ⟨Quotient.mk (cosetSetoid H) (Classical.arbitrary S)⟩
  exists_tmul_right := by
    intro x y z
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    obtain ⟨w, hw⟩ := exists_tmul_right a b c
    refine ⟨Quotient.mk (cosetSetoid H) w, ?_⟩
    exact congrArg (Quotient.mk (cosetSetoid H)) hw
  exists_tmul_mid := by
    intro x y z
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    obtain ⟨w, hw⟩ := exists_tmul_mid a b c
    refine ⟨Quotient.mk (cosetSetoid H) w, ?_⟩
    exact congrArg (Quotient.mk (cosetSetoid H)) hw
  exists_tmul_left := by
    intro x y z
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    obtain ⟨w, hw⟩ := exists_tmul_left a b c
    refine ⟨Quotient.mk (cosetSetoid H) w, ?_⟩
    exact congrArg (Quotient.mk (cosetSetoid H)) hw

@[simp]
theorem quotient_tinv_mk {H : Set S} (hN : IsNormalTernarySubgroup H) (a : S) :
    @tinv (Quotient (cosetSetoid H)) (quotientTernaryGroup hN) (Quotient.mk (cosetSetoid H) a) =
      Quotient.mk (cosetSetoid H) (tinv a) := by
  let _ := quotientTernaryGroup hN
  refine tinv_eq_of_isTernaryInverse fun x => ?_
  induction x using Quotient.ind with | _ y =>
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact congrArg (Quotient.mk (cosetSetoid H)) (tmul_tinv_left a y)
  · exact congrArg (Quotient.mk (cosetSetoid H)) (tinv_tmul_left a y)
  · exact congrArg (Quotient.mk (cosetSetoid H)) (tmul_tinv_right y a)
  · exact congrArg (Quotient.mk (cosetSetoid H)) (tinv_tmul_right y a)

end QuotientTernaryGroup

/-! ### 8. Concrete intended-domain witnesses -/

section Witnesses

/-- The integers `ℤ` with `tmul a b c := a - b + c` form a ternary group (every element
is its own ternary inverse). -/
@[instance_reducible]
def intSubAddTernaryGroup : TernaryGroup ℤ where
  tmul a b c := a - b + c
  nonempty := ⟨0⟩
  tmul_assoc_left _ _ _ _ _ := by omega
  tmul_assoc_right _ _ _ _ _ := by omega
  exists_tmul_right a b c := ⟨c - a + b, by omega⟩
  exists_tmul_mid a b c := ⟨a + b - c, by omega⟩
  exists_tmul_left a b c := ⟨c + a - b, by omega⟩

@[simp]
theorem intSubAddTernaryGroup_tinv (a : ℤ) :
    @tinv ℤ intSubAddTernaryGroup a = a := by
  let _ := intSubAddTernaryGroup
  refine tinv_eq_of_isTernaryInverse fun x => ?_
  change a - a + x = x ∧ a - a + x = x ∧ x - a + a = x ∧ x - a + a = x
  omega

/-- The even integers `2ℤ` form a normal ternary subgroup of `(ℤ, a - b + c)`. -/
theorem evenInt_isNormalTernarySubgroup :
    @IsNormalTernarySubgroup ℤ intSubAddTernaryGroup {k : ℤ | ∃ m : ℤ, k = 2 * m} := by
  let _ := intSubAddTernaryGroup
  refine ⟨(isTernarySubgroup_iff_tinv_closed).mpr ⟨⟨0, 0, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ _ ⟨m₃, rfl⟩
    exact ⟨m₁ - m₂ + m₃, by change (2 * m₁) - (2 * m₂) + (2 * m₃) = 2 * _; omega⟩
  · rintro a ⟨m, rfl⟩
    rw [intSubAddTernaryGroup_tinv]
    exact ⟨m, rfl⟩
  · rintro g _ ⟨m, rfl⟩
    rw [intSubAddTernaryGroup_tinv]
    exact ⟨g - m, by change g - (2 * m) + g = 2 * (g - m); omega⟩

/-- The nonnegative reals `[0, ∞)` under `a + b + c` form a ternary semigroup. -/
@[instance_reducible]
def nonnegRealAddTernarySemigroup : TernarySemigroup (Set.Ici (0 : ℝ)) where
  tmul a b c := ⟨a.1 + b.1 + c.1, add_nonneg (add_nonneg a.2 b.2) c.2⟩
  tmul_assoc_left _ _ _ _ _ := Subtype.ext (by linarith)
  tmul_assoc_right _ _ _ _ _ := Subtype.ext (by linarith)

/-- `[1, ∞)` is a ternary ideal of `[0, ∞)` under `a + b + c`. -/
theorem geOneNonnegReal_isTernaryIdeal :
    @IsTernaryIdeal (Set.Ici (0 : ℝ)) nonnegRealAddTernarySemigroup
      {x : Set.Ici (0 : ℝ) | (1 : ℝ) ≤ x.1} := by
  let _ := nonnegRealAddTernarySemigroup
  refine ⟨⟨⟨1, zero_le_one⟩, show (1 : ℝ) ≤ 1 from le_rfl⟩, ?_, ?_, ?_⟩
  · intro a b x hx
    have hx' : (1 : ℝ) ≤ x.1 := hx
    exact show (1 : ℝ) ≤ a.1 + b.1 + x.1 by
      linarith [Set.mem_Ici.mp a.2, Set.mem_Ici.mp b.2, hx']
  · intro a b x hx
    have hx' : (1 : ℝ) ≤ x.1 := hx
    exact show (1 : ℝ) ≤ a.1 + x.1 + b.1 by
      linarith [Set.mem_Ici.mp a.2, Set.mem_Ici.mp b.2, hx']
  · intro a b x hx
    have hx' : (1 : ℝ) ≤ x.1 := hx
    exact show (1 : ℝ) ≤ x.1 + a.1 + b.1 by
      linarith [Set.mem_Ici.mp a.2, Set.mem_Ici.mp b.2, hx']

end Witnesses

end Papers.arxiv_2408_09747

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohui Niu, Wenxi Li, Zhongzhi Wang, "On
   Grobner-Shirshov bases for Markov semirings", arXiv:2401.05731,
   https://arxiv.org/abs/2401.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Lex
public import Papers.arxiv_2401_05731.SemiringAlgebra

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Generator Types and Monomial Orderings for Section 3 and Section 4

This module defines the generator alphabets `X̃ = X ∪ X^c` (`GenX n`) and
`X̃ ∪ Y` (`GenXY n`), the generator ordering
`x₁ > ⋯ > xₙ > x₁ᶜ > ⋯ > xₙᶜ > y₀ > ⋯ > y_{2ⁿ - 1}`,
and the induced monomial ordering on `Rig[X̃ ∪ Y]` from Section 3 of
Xiaohui Niu, Wenxi Li, and Zhongzhi Wang, *On Gröbner-Shirshov bases for Markov semirings*
(`arXiv:2401.05731`).

## Formalization Note (Monomial Ordering on `[X̃ ∪ Y]`)

In Section 3 (`paper.md`, lines 198–200), monomials in `[X̃ ∪ Y]` are written in ascending order
`a₁ ≤ a₂ ≤ ⋯ ≤ aₖ` and compared lexicographically with prefixes smaller. As proved in
`ascendingLexLt_not_mul_compat` and `ascendingLexLt_not_wellFounded`, literal ascending-sequence
lexicographic order is neither compatible with multiplication nor well-founded for `n ≥ 1`.
Using descending sequences `(aₖ, …, a₁)` — matching `wt(w) = (uₙ, …, u₁)` in line 202 and
equivalently `Colex (GenXY n →₀ ℕ)` — yields a genuine `SemiringMonomialOrder`
(`paperMonomialOrder`) under which all leading terms and Gröbner-Shirshov basis theorems of
Sections 3–4 hold.

## Main definitions

- `GenX`, `GenXY`: generator types for `X̃` and `X̃ ∪ Y`.
- `colexSemiringMonomialOrder`: general double-`Colex` (descending lex-prefix) monomial ordering
  on `Rig[α]` for any well-ordered alphabet `α`.
- `paperMonomialOrder`: the monomial ordering on `Rig[X̃ ∪ Y]` for Sections 3–4.
- `ascendingWord`, `ascendingLexLt`: literal ascending-sequence lex relation on `[X̃ ∪ Y]`.

## Main results

- `ascendingLexLt_not_mul_compat`, `ascendingLexLt_not_wellFounded`: counterexamples to literal
  ascending-sequence lex on `[X̃ ∪ Y]` for `n ≥ 1`.
- Leading-term inequalities `paperOrder_lt_mul_self`, `paperOrder_zero_lt_mul`,
  `paperOrder_lt_add_self`, `paperOrder_sum_atoms_lt_pos`, `paperOrder_sum_atoms_lt_comp`,
  `paperOrder_one_lt_sum_atoms`, `paperOrder_one_lt_one_add_atom`,
  `paperOrder_one_lt_one_add_one`, `paperOrder_zero_lt_atom`.
-/

public section

namespace Papers.arxiv_2401_05731

universe u

/-! ### Generator types `X̃` and `X̃ ∪ Y` -/

/-- Generators `X̃ = X ∪ X^c = {x₁, …, xₙ, x₁ᶜ, …, xₙᶜ}` (0-indexed via `Fin n`). -/
inductive GenX (n : ℕ) where
  /-- Positive generator `x_{i+1}`. -/
  | pos (i : Fin n)
  /-- Complement generator `x_{i+1}^c`. -/
  | comp (i : Fin n)
  deriving DecidableEq

/-- Generators `X̃ ∪ Y = {x₁, …, xₙ, x₁ᶜ, …, xₙᶜ, y₀, …, y_{2ⁿ-1}}`. -/
inductive GenXY (n : ℕ) where
  /-- Positive generator `x_{i+1}`. -/
  | pos (i : Fin n)
  /-- Complement generator `x_{i+1}^c`. -/
  | comp (i : Fin n)
  /-- Atomic generator `y_k` (`0 ≤ k < 2^n`). -/
  | atom (k : Fin (2 ^ n))

namespace GenX

/-- Equivalence `GenX n ≃ Fin n ⊕ Fin n`. -/
def equivSum (n : ℕ) : GenX n ≃ Fin n ⊕ Fin n where
  toFun
    | pos i => Sum.inl i
    | comp i => Sum.inr i
  invFun
    | Sum.inl i => pos i
    | Sum.inr i => comp i
  left_inv g := by cases g <;> rfl
  right_inv s := by cases s <;> rfl

instance (n : ℕ) : Fintype (GenX n) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n) (equivSum n).symm

end GenX

namespace GenXY

/-- Equivalence `GenXY n ≃ (Fin n ⊕ Fin n) ⊕ Fin (2 ^ n)`. -/
def equivSum (n : ℕ) : GenXY n ≃ (Fin n ⊕ Fin n) ⊕ Fin (2 ^ n) where
  toFun
    | pos i => Sum.inl (Sum.inl i)
    | comp i => Sum.inl (Sum.inr i)
    | atom k => Sum.inr k
  invFun
    | Sum.inl (Sum.inl i) => pos i
    | Sum.inl (Sum.inr i) => comp i
    | Sum.inr k => atom k
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with (i | i) | k <;> rfl

instance (n : ℕ) : Fintype (GenXY n) :=
  Fintype.ofEquiv ((Fin n ⊕ Fin n) ⊕ Fin (2 ^ n)) (equivSum n).symm

/-- Order-preserving rank into `ℕ` realizing
`x₁ > ⋯ > xₙ > x₁ᶜ > ⋯ > xₙᶜ > y₀ > ⋯ > y_{2ⁿ - 1}`. -/
def toRank {n : ℕ} : GenXY n → ℕ
  | atom k => (2 ^ n - 1) - k.val
  | comp i => 2 ^ n + (n - 1 - i.val)
  | pos i => 2 ^ n + n + (n - 1 - i.val)

theorem toRank_injective (n : ℕ) : Function.Injective (toRank (n := n)) := by
  intro a b h
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  cases a with
  | atom k =>
    cases b with
    | atom j =>
      simp only [toRank] at h
      congr 1
      ext
      omega
    | comp i => simp only [toRank] at h; omega
    | pos i => simp only [toRank] at h; omega
  | comp i =>
    cases b with
    | atom k => simp only [toRank] at h; omega
    | comp j =>
      simp only [toRank] at h
      congr 1
      ext
      omega
    | pos j => simp only [toRank] at h; omega
  | pos i =>
    cases b with
    | atom k => simp only [toRank] at h; omega
    | comp j => simp only [toRank] at h; omega
    | pos j =>
      simp only [toRank] at h
      congr 1
      ext
      omega

instance (n : ℕ) : LinearOrder (GenXY n) :=
  LinearOrder.lift' toRank (toRank_injective n)

theorem lt_iff_toRank {n : ℕ} (a b : GenXY n) : a < b ↔ a.toRank < b.toRank :=
  Iff.rfl

theorem atom_lt_comp {n : ℕ} (k : Fin (2 ^ n)) (i : Fin n) : atom k < comp i := by
  rw [lt_iff_toRank]
  simp only [toRank]
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem comp_lt_pos {n : ℕ} (i j : Fin n) : comp i < pos j := by
  rw [lt_iff_toRank]
  simp only [toRank]
  omega

theorem atom_lt_pos {n : ℕ} (k : Fin (2 ^ n)) (i : Fin n) : atom k < pos i :=
  lt_trans (atom_lt_comp k i) (comp_lt_pos i i)

theorem pos_lt_pos_iff {n : ℕ} (i j : Fin n) : pos i < pos j ↔ j < i := by
  rw [lt_iff_toRank]
  simp only [toRank, Fin.lt_def]
  omega

theorem comp_lt_comp_iff {n : ℕ} (i j : Fin n) : comp i < comp j ↔ j < i := by
  rw [lt_iff_toRank]
  simp only [toRank, Fin.lt_def]
  omega

theorem atom_lt_atom_iff {n : ℕ} (k j : Fin (2 ^ n)) : atom k < atom j ↔ j < k := by
  rw [lt_iff_toRank]
  simp only [toRank, Fin.lt_def]
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

end GenXY

/-! ### General double-`Colex` monomial ordering on `Rig[α]` -/

section ColexOrder

variable {α : Type u}

/-- Embed `Rig[α] = MvPolynomial α ℕ` into `Colex (Colex (α →₀ ℕ) →₀ ℕ)`, representing
descending-sequence lexicographic order on both `[α]` and `Rig[α]`. -/
noncomputable def rigToColex (w : MvPolynomial α ℕ) : Colex (Colex (α →₀ ℕ) →₀ ℕ) :=
  toColex (w.coeff.equivMapDomain toColex)

theorem rigToColex_injective : Function.Injective (rigToColex (α := α)) := by
  intro u v h
  have h1 : u.coeff.equivMapDomain toColex = v.coeff.equivMapDomain toColex :=
    toColex.injective h
  have h2 : u.coeff = v.coeff := by
    ext m
    have hm := congrArg (fun f : Colex (α →₀ ℕ) →₀ ℕ ↦ f (toColex m)) h1
    simpa [Finsupp.equivMapDomain_apply] using hm
  exact AddMonoidAlgebra.coeff_injective h2

theorem rigToColex_add (u v : MvPolynomial α ℕ) :
    rigToColex (u + v) = rigToColex u + rigToColex v := by
  apply ofColex.injective
  ext m
  simp [rigToColex, AddMonoidAlgebra.coeff_add, Finsupp.equivMapDomain_apply]

private theorem colex_mapDomain_strictMono {β : Type*} [LinearOrder β] {f : β → β}
    (hf : StrictMono f) {p q : Colex (β →₀ ℕ)} (hpq : p < q) :
    toColex ((ofColex p).mapDomain f) < toColex ((ofColex q).mapDomain f) := by
  rw [Finsupp.Colex.lt_iff] at hpq ⊢
  obtain ⟨i, hhi, hlt⟩ := hpq
  refine ⟨f i, fun y hy ↦ ?_, ?_⟩
  · change (ofColex p).mapDomain f y = (ofColex q).mapDomain f y
    by_cases hmem : y ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hmem
      have hij : i < j := hf.lt_iff_lt.1 hy
      rw [Finsupp.mapDomain_apply_of_injective hf.injective,
        Finsupp.mapDomain_apply_of_injective hf.injective]
      exact hhi j hij
    · rw [Finsupp.mapDomain_of_notMem_range _ y hmem,
        Finsupp.mapDomain_of_notMem_range _ y hmem]
  · change (ofColex p).mapDomain f (f i) < (ofColex q).mapDomain f (f i)
    rw [Finsupp.mapDomain_apply_of_injective hf.injective,
      Finsupp.mapDomain_apply_of_injective hf.injective]
    exact hlt

private theorem rigToColex_monomial_one_mul (a : α →₀ ℕ) (w : MvPolynomial α ℕ) :
    rigToColex (MvPolynomial.monomial a (1 : ℕ) * w) =
      toColex ((ofColex (rigToColex w)).mapDomain (fun m : Colex (α →₀ ℕ) ↦ toColex a + m)) := by
  classical
  apply ofColex.injective
  ext m
  have hinj : Function.Injective (fun x : Colex (α →₀ ℕ) ↦ toColex a + x) :=
    add_right_injective (toColex a)
  change (MvPolynomial.monomial a (1 : ℕ) * w).coeff (ofColex m) =
    (w.coeff.equivMapDomain toColex).mapDomain (fun x : Colex (α →₀ ℕ) ↦ toColex a + x) m
  rw [coeff_monomial_one_mul_eq]
  by_cases hle : a ≤ ofColex m
  · have hm_eq : m = toColex a + toColex (ofColex m - a) := by
      apply ofColex.injective
      change ofColex m = a + (ofColex m - a)
      exact (add_tsub_cancel_of_le hle).symm
    conv_rhs => rw [hm_eq]
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.equivMapDomain_apply]
    simp [hle]
  · simp only [hle, ↓reduceIte]
    symm
    refine Finsupp.mapDomain_of_notMem_range _ m ?_
    rintro ⟨x, hx⟩
    have : a + ofColex x = ofColex m := by
      have := congrArg ofColex hx
      simpa using this
    exact hle (this ▸ le_self_add)

/-- The canonical double-`Colex` (descending-sequence lexicographic) monomial ordering on
`Rig[α] = MvPolynomial α ℕ` for any well-ordered alphabet `α`. -/
noncomputable def colexSemiringMonomialOrder [LinearOrder α] [WellFoundedLT α] :
    SemiringMonomialOrder α where
  lt u v := rigToColex u < rigToColex v
  isStrictTotalOrder :=
    { irrefl := fun u ↦ lt_irrefl (rigToColex u)
      trans := fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂
      trichotomous := fun u v h₁ h₂ ↦ rigToColex_injective (le_antisymm
        (not_lt.1 h₂) (not_lt.1 h₁)) }
  wf := InvImage.wf rigToColex (wellFounded_lt (α := Colex (Colex (α →₀ ℕ) →₀ ℕ)))
  add_lt_add_right := fun {u v} w huv ↦ by
    rw [rigToColex_add, rigToColex_add]
    exact add_lt_add_left huv (rigToColex w)
  mul_monomial_lt := fun a {u v} huv ↦ by
    rw [rigToColex_monomial_one_mul, rigToColex_monomial_one_mul]
    have hsm : StrictMono (fun m : Colex (α →₀ ℕ) ↦ toColex a + m) :=
      fun _ _ h ↦ add_lt_add_right h (toColex a)
    exact colex_mapDomain_strictMono hsm huv

theorem colexSemiringMonomialOrder_lt_iff [LinearOrder α] [WellFoundedLT α]
    {u v : MvPolynomial α ℕ} :
    (colexSemiringMonomialOrder (α := α)).lt u v ↔
      ∃ m : α →₀ ℕ,
        (∀ m' : α →₀ ℕ, toColex m < toColex m' → u.coeff m' = v.coeff m') ∧
        u.coeff m < v.coeff m := by
  change rigToColex u < rigToColex v ↔ _
  rw [Finsupp.Colex.lt_iff]
  constructor
  · rintro ⟨m, hhi, hlt⟩
    refine ⟨ofColex m, fun m' hm' ↦ ?_, ?_⟩
    · have := hhi (toColex m') (by simpa using hm')
      simpa [rigToColex, Finsupp.equivMapDomain_apply] using this
    · simpa [rigToColex, Finsupp.equivMapDomain_apply] using hlt
  · rintro ⟨m, hhi, hlt⟩
    refine ⟨toColex m, fun m' hm' ↦ ?_, ?_⟩
    · have := hhi (ofColex m') (by simpa using hm')
      simpa [rigToColex, Finsupp.equivMapDomain_apply] using this
    · simpa [rigToColex, Finsupp.equivMapDomain_apply] using hlt

/-- Convenient comparison criterion: if `v` has a monomial `m₀` absent from `u` such that every
monomial in `u` above `m₀` matches `v` (in particular if all monomials in `u` are `<_colex m₀`
and `m₀` is maximal in `v`), then `u < v`. -/
theorem colexSemiringMonomialOrder_lt_of_bound [LinearOrder α] [WellFoundedLT α]
    {u v : MvPolynomial α ℕ}
    (m₀ : α →₀ ℕ) (hv : 0 < v.coeff m₀) (hu : u.coeff m₀ = 0)
    (hhi : ∀ m' : α →₀ ℕ, toColex m₀ < toColex m' → u.coeff m' = v.coeff m') :
    (colexSemiringMonomialOrder (α := α)).lt u v :=
  colexSemiringMonomialOrder_lt_iff.2 ⟨m₀, hhi, by omega⟩

end ColexOrder

/-! ### Specialized monomial ordering on `Rig[X̃ ∪ Y]` for Sections 3–4 -/

section PaperOrder

/-- The monomial ordering on `Rig[X̃ ∪ Y]` for Sections 3 and 4, using the generator ordering
`x₁ > ⋯ > xₙ > x₁ᶜ > ⋯ > xₙᶜ > y₀ > ⋯ > y_{2ⁿ - 1}` and descending-sequence lex-prefix
(`colexSemiringMonomialOrder`). -/
noncomputable def paperMonomialOrder (n : ℕ) : SemiringMonomialOrder (GenXY n) :=
  colexSemiringMonomialOrder

theorem colex_zero_lt_single {n : ℕ} (g : GenXY n) :
    toColex (0 : GenXY n →₀ ℕ) < toColex (Finsupp.single g 1) := by
  rw [Finsupp.Colex.lt_iff]
  refine ⟨g, fun j hj ↦ ?_, by simp⟩
  have hne : j ≠ g := ne_of_gt hj
  simp [Finsupp.single_eq_of_ne hne]

theorem colex_single_lt_single {n : ℕ} {g₁ g₂ : GenXY n} (h : g₁ < g₂) :
    toColex (Finsupp.single g₁ 1) < toColex (Finsupp.single g₂ 1) :=
  Finsupp.Colex.single_lt_iff.2 h

theorem colex_single_lt_add_self {n : ℕ} (g : GenXY n) :
    toColex (Finsupp.single g 1) < toColex (Finsupp.single g 1 + Finsupp.single g 1) := by
  have h0 : toColex (0 : GenXY n →₀ ℕ) < toColex (Finsupp.single g 1) := colex_zero_lt_single g
  simpa using add_lt_add_right h0 (toColex (Finsupp.single g 1))

theorem paperOrder_lt_mul_self (n : ℕ) (k : Fin (2 ^ n)) :
    (paperMonomialOrder n).lt (MvPolynomial.X (GenXY.atom k))
      (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k)) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  set m₀ := Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom k) 1
  have hlt : toColex (Finsupp.single (GenXY.atom k) 1) < toColex m₀ :=
    colex_single_lt_add_self (GenXY.atom k)
  apply colexSemiringMonomialOrder_lt_of_bound m₀
  · simp [MvPolynomial.coeff_monomial]
  · simp only [MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (GenXY.atom k) 1 ≠ m₀ := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
    simp [hne]
  · intro m' hm'
    have h1 : Finsupp.single (GenXY.atom k) 1 ≠ m' :=
      fun heq ↦ lt_irrefl _ (lt_trans hlt (heq ▸ hm'))
    have h2 : m₀ ≠ m' := fun heq ↦ lt_irrefl _ (heq ▸ hm')
    simp [MvPolynomial.coeff_monomial, h1, h2]

theorem paperOrder_zero_lt_mul (n : ℕ) (k j : Fin (2 ^ n)) :
    (paperMonomialOrder n).lt 0
      (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) := by
  apply (paperMonomialOrder n).zero_lt_of_ne_zero
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  intro h
  have := congrArg (fun p : MvPolynomial (GenXY n) ℕ ↦
    p.coeff (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom j) 1)) h
  simp [MvPolynomial.coeff_monomial] at this

theorem paperOrder_lt_add_self (n : ℕ) (k : Fin (2 ^ n)) :
    (paperMonomialOrder n).lt (MvPolynomial.X (GenXY.atom k))
      (MvPolynomial.X (GenXY.atom k) + MvPolynomial.X (GenXY.atom k)) := by
  have h0 : (paperMonomialOrder n).lt 0 (MvPolynomial.X (GenXY.atom k)) := by
    apply (paperMonomialOrder n).zero_lt_of_ne_zero
    exact MvPolynomial.X_ne_zero _
  simpa using (paperMonomialOrder n).add_lt_add_left (MvPolynomial.X (GenXY.atom k)) h0

theorem paperOrder_sum_atoms_lt_pos (n : ℕ) (i : Fin n) (S : Finset (Fin (2 ^ n))) :
    (paperMonomialOrder n).lt (∑ j ∈ S, MvPolynomial.X (GenXY.atom j))
      (MvPolynomial.X (GenXY.pos i)) := by
  set m₀ := Finsupp.single (GenXY.pos i) 1
  apply colexSemiringMonomialOrder_lt_of_bound m₀
  · simp [m₀, MvPolynomial.X, MvPolynomial.coeff_monomial]
  · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : Finsupp.single (GenXY.atom j) 1 ≠ m₀ := fun heq ↦
      lt_irrefl _ (heq ▸ colex_single_lt_single (GenXY.atom_lt_pos j i))
    simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
  · intro m' hm'
    have hne : m₀ ≠ m' := fun heq ↦ lt_irrefl _ (heq ▸ hm')
    have hrhs : (MvPolynomial.X (GenXY.pos i) : MvPolynomial (GenXY n) ℕ).coeff m' = 0 := by
      simp [m₀, MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
    rw [hrhs, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne' : Finsupp.single (GenXY.atom j) 1 ≠ m' := fun heq ↦
      lt_irrefl _ (heq ▸ lt_trans (colex_single_lt_single (GenXY.atom_lt_pos j i)) hm')
    simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne']

theorem paperOrder_sum_atoms_lt_comp (n : ℕ) (i : Fin n) (S : Finset (Fin (2 ^ n))) :
    (paperMonomialOrder n).lt (∑ j ∈ S, MvPolynomial.X (GenXY.atom j))
      (MvPolynomial.X (GenXY.comp i)) := by
  set m₀ := Finsupp.single (GenXY.comp i) 1
  apply colexSemiringMonomialOrder_lt_of_bound m₀
  · simp [m₀, MvPolynomial.X, MvPolynomial.coeff_monomial]
  · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : Finsupp.single (GenXY.atom j) 1 ≠ m₀ := fun heq ↦
      lt_irrefl _ (heq ▸ colex_single_lt_single (GenXY.atom_lt_comp j i))
    simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
  · intro m' hm'
    have hne : m₀ ≠ m' := fun heq ↦ lt_irrefl _ (heq ▸ hm')
    have hrhs : (MvPolynomial.X (GenXY.comp i) : MvPolynomial (GenXY n) ℕ).coeff m' = 0 := by
      simp [m₀, MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
    rw [hrhs, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne' : Finsupp.single (GenXY.atom j) 1 ≠ m' := fun heq ↦
      lt_irrefl _ (heq ▸ lt_trans (colex_single_lt_single (GenXY.atom_lt_comp j i)) hm')
    simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne']

theorem paperOrder_one_lt_sum_atoms (n : ℕ) (S : Finset (Fin (2 ^ n))) (hS : S.Nonempty) :
    (paperMonomialOrder n).lt 1 (∑ j ∈ S, MvPolynomial.X (GenXY.atom j)) := by
  -- Pick the minimal index `j₀ ∈ S`, which gives the maximal generator `y_{j₀}`!
  obtain ⟨j₀, hj₀, hj₀_min⟩ := S.exists_min_image id hS
  set m₀ := Finsupp.single (GenXY.atom j₀) 1
  apply colexSemiringMonomialOrder_lt_of_bound m₀
  · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    have hle : (MvPolynomial.X (GenXY.atom j₀) : MvPolynomial (GenXY n) ℕ).coeff m₀ ≤
        ∑ j ∈ S, (MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff m₀ :=
      Finset.single_le_sum (f := fun j ↦ (MvPolynomial.X (GenXY.atom j) :
        MvPolynomial (GenXY n) ℕ).coeff m₀) (fun _ _ ↦ Nat.zero_le _) hj₀
    have h1 : (MvPolynomial.X (GenXY.atom j₀) : MvPolynomial (GenXY n) ℕ).coeff m₀ = 1 := by
      simp [m₀, MvPolynomial.X, MvPolynomial.coeff_monomial]
    omega
  · have hne : (0 : GenXY n →₀ ℕ) ≠ m₀ :=
      fun heq ↦ lt_irrefl _ (heq ▸ colex_zero_lt_single (GenXY.atom j₀))
    rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial]
    simp [hne]
  · intro m' hm'
    have hne0 : (0 : GenXY n →₀ ℕ) ≠ m' :=
      fun heq ↦ lt_irrefl _ (lt_trans (colex_zero_lt_single (GenXY.atom j₀)) (heq ▸ hm'))
    have hlhs : (1 : MvPolynomial (GenXY n) ℕ).coeff m' = 0 := by
      rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial]
      simp [hne0]
    rw [hlhs, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j₀ ≤ j := hj₀_min j hj
    have hgen_le : GenXY.atom j ≤ GenXY.atom j₀ := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((GenXY.atom_lt_atom_iff j j₀).2 hlt)
    have hcolex_le : toColex (Finsupp.single (GenXY.atom j) 1) ≤ toColex m₀ := by
      rcases eq_or_lt_of_le hgen_le with h | h
      · simp [m₀, h]
      · exact le_of_lt (colex_single_lt_single h)
    have hne' : Finsupp.single (GenXY.atom j) 1 ≠ m' := fun heq ↦
      lt_irrefl _ (lt_of_le_of_lt hcolex_le (heq ▸ hm'))
    simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne']

theorem paperOrder_one_lt_one_add_atom (n : ℕ) (k : Fin (2 ^ n)) :
    (paperMonomialOrder n).lt 1 (1 + MvPolynomial.X (GenXY.atom k)) := by
  have h0 : (paperMonomialOrder n).lt 0 (MvPolynomial.X (GenXY.atom k)) :=
    (paperMonomialOrder n).zero_lt_of_ne_zero (MvPolynomial.X_ne_zero _)
  simpa using (paperMonomialOrder n).add_lt_add_left 1 h0

theorem paperOrder_one_lt_one_add_one (n : ℕ) :
    (paperMonomialOrder n).lt 1 (1 + 1) := by
  have h0 : (paperMonomialOrder n).lt 0 1 :=
    (paperMonomialOrder n).zero_lt_of_ne_zero one_ne_zero
  simpa using (paperMonomialOrder n).add_lt_add_left 1 h0

theorem paperOrder_zero_lt_atom (n : ℕ) (k : Fin (2 ^ n)) :
    (paperMonomialOrder n).lt 0 (MvPolynomial.X (GenXY.atom k)) :=
  (paperMonomialOrder n).zero_lt_of_ne_zero (MvPolynomial.X_ne_zero _)

end PaperOrder

/-! ### Formalization Note 1: Counterexamples to literal ascending-sequence lex on `[X̃ ∪ Y]` -/

section AscendingLexCounterexample

/-- The ascending generator sequence `(a₁, …, aₖ)` (`a₁ ≤ ⋯ ≤ aₖ`) of a monomial `u ∈ [X̃ ∪ Y]`,
as written in Section 3 (`paper.md`, line 198). -/
noncomputable def ascendingWord {n : ℕ} (u : GenXY n →₀ ℕ) : List (GenXY n) :=
  let raw : List (GenXY n) :=
    (Finset.univ : Finset (GenXY n)).toList.flatMap fun g ↦ List.replicate (u g) g
  raw.insertionSort (· ≤ ·)

/-- The literal ascending-sequence lexicographic-prefix relation on `[X̃ ∪ Y]` described in
Section 3 (`paper.md`, lines 198–200): lexicographic comparison when neither sequence is a
prefix of the other, with prefixes smaller. -/
def ascendingLexLt {n : ℕ} (u v : GenXY n →₀ ℕ) : Prop :=
  List.Lex (· < ·) (ascendingWord u) (ascendingWord v)

private theorem ascendingWord_zero (n : ℕ) : ascendingWord (0 : GenXY n →₀ ℕ) = [] := by
  unfold ascendingWord
  dsimp only
  have hnil : ((Finset.univ : Finset (GenXY n)).toList.flatMap fun g ↦
      List.replicate ((0 : GenXY n →₀ ℕ) g) g) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro g _
    simp
  rw [hnil]
  exact List.insertionSort_nil _

private theorem count_ascendingWord {n : ℕ} (u : GenXY n →₀ ℕ) (g : GenXY n) :
    (ascendingWord u).count g = u g := by
  unfold ascendingWord
  rw [(List.perm_insertionSort (· ≤ ·) _).count_eq]
  have hnodup : (Finset.univ : Finset (GenXY n)).toList.Nodup := Finset.nodup_toList _
  have hmem : g ∈ (Finset.univ : Finset (GenXY n)).toList := Finset.mem_toList.2 (Finset.mem_univ g)
  have hcount : ∀ L : List (GenXY n), L.Nodup →
      (L.flatMap fun x ↦ List.replicate (u x) x).count g = if g ∈ L then u g else 0 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hgx : g = x
      · subst hgx
        simp [hnd.1]
      · have hzero : (List.replicate (u x) x).count g = 0 := by
          simp [List.count_replicate, Ne.symm hgx]
        simp [hzero, hgx]
  simp [hcount _ hnodup, hmem]

private theorem sorted_ascendingWord {n : ℕ} (u : GenXY n →₀ ℕ) :
    (ascendingWord u).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) _

private theorem eq_of_pairwise_of_count_eq {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) (hc : ∀ x, l₁.count x = l₂.count x) :
    l₁ = l₂ := by
  have hperm : l₁.Perm l₂ := List.perm_iff_count.2 hc
  exact List.Perm.eq_of_pairwise' h₁ h₂ hperm

private theorem ascendingWord_single {n : ℕ} (g : GenXY n) :
    ascendingWord (Finsupp.single g 1) = [g] := by
  apply eq_of_pairwise_of_count_eq (sorted_ascendingWord _) (by simp)
  intro x
  rw [count_ascendingWord, List.count_singleton]
  by_cases h : x = g
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne h, Ne.symm h]

private theorem ascendingWord_replicate_add_single {n : ℕ} {g₁ g₂ : GenXY n} (hlt : g₁ < g₂)
    (k : ℕ) :
    ascendingWord (Finsupp.single g₂ 1 + k • Finsupp.single g₁ 1) =
      List.replicate k g₁ ++ [g₂] := by
  have hsorted : (List.replicate k g₁ ++ [g₂]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), by simp, fun a ha b hb ↦ ?_⟩
    rw [List.mem_replicate] at ha
    rw [List.mem_singleton] at hb
    rw [ha.2, hb]
    exact le_of_lt hlt
  apply eq_of_pairwise_of_count_eq (sorted_ascendingWord _) hsorted
  intro x
  rw [count_ascendingWord, List.count_append, List.count_replicate, List.count_singleton,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hx1 : x = g₁
  · subst hx1
    have hne : x ≠ g₂ := ne_of_lt hlt
    simp [Finsupp.single_eq_of_ne hne, hne.symm]
  · by_cases hx2 : x = g₂
    · subst hx2
      have hne : x ≠ g₁ := ne_of_gt hlt
      simp [Finsupp.single_eq_of_ne hne, hne.symm]
    · simp [Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2, Ne.symm hx1, Ne.symm hx2]

/-- **Formalization Note 1 (part a)**: For every `n ≥ 1`, the literal ascending-sequence
lexicographic order `ascendingLexLt` on `[X̃ ∪ Y]` (`paper.md`, lines 198–200) is NOT compatible
with multiplication: `1 < y₁` yet `y₀ · y₁ < y₀ · 1`. -/
theorem ascendingLexLt_not_mul_compat {n : ℕ} (hn : 0 < n) :
    ∃ a u v : GenXY n →₀ ℕ, ascendingLexLt u v ∧ ¬ascendingLexLt (a + u) (a + v) := by
  have h2 : 1 < 2 ^ n := by
    calc
      1 = 2 ^ 0 := rfl
      _ < 2 ^ n := Nat.pow_lt_pow_right (by omega) hn
  let y₀ : GenXY n := GenXY.atom ⟨0, by omega⟩
  let y₁ : GenXY n := GenXY.atom ⟨1, h2⟩
  have hy : y₁ < y₀ := (GenXY.atom_lt_atom_iff ⟨1, h2⟩ ⟨0, by omega⟩).2 (Fin.lt_def.2 (by simp))
  refine ⟨Finsupp.single y₀ 1, 0, Finsupp.single y₁ 1, ?_, ?_⟩
  · unfold ascendingLexLt
    rw [ascendingWord_zero, ascendingWord_single]
    exact List.Lex.nil
  · unfold ascendingLexLt
    have h1 : ascendingWord (Finsupp.single y₀ 1 + 0) = [y₀] := by
      simpa using ascendingWord_single y₀
    have h2' : ascendingWord (Finsupp.single y₀ 1 + Finsupp.single y₁ 1) = [y₁, y₀] := by
      simpa using ascendingWord_replicate_add_single hy 1
    rw [h1, h2']
    intro hlex
    have hnot : ∀ {a b : GenXY n} {l : List (GenXY n)}, b < a → ¬List.Lex (· < ·) [a] (b :: l) := by
      intro a b l hba h
      cases h with
      | rel hab => exact lt_asymm hba hab
      | cons _ => exact lt_irrefl a hba
    exact hnot hy hlex

/-- **Formalization Note 1 (part b)**: For every `n ≥ 1`, the literal ascending-sequence
lexicographic order `ascendingLexLt` on `[X̃ ∪ Y]` (`paper.md`, lines 198–200) is NOT well-founded:
`y₀ > y₁ · y₀ > y₁² · y₀ > ⋯` is an infinite strictly descending chain. -/
theorem ascendingLexLt_not_wellFounded {n : ℕ} (hn : 0 < n) :
    ¬WellFounded (ascendingLexLt (n := n)) := by
  have h2 : 1 < 2 ^ n := by
    calc
      1 = 2 ^ 0 := rfl
      _ < 2 ^ n := Nat.pow_lt_pow_right (by omega) hn
  let y₀ : GenXY n := GenXY.atom ⟨0, by omega⟩
  let y₁ : GenXY n := GenXY.atom ⟨1, h2⟩
  have hy : y₁ < y₀ := (GenXY.atom_lt_atom_iff ⟨1, h2⟩ ⟨0, by omega⟩).2 (Fin.lt_def.2 (by simp))
  let seq : ℕ → (GenXY n →₀ ℕ) := fun k ↦ Finsupp.single y₀ 1 + k • Finsupp.single y₁ 1
  have hstep : ∀ k : ℕ, ascendingLexLt (seq (k + 1)) (seq k) := by
    intro k
    unfold ascendingLexLt
    rw [ascendingWord_replicate_add_single hy (k + 1), ascendingWord_replicate_add_single hy k]
    induction k with
    | zero => exact List.Lex.rel hy
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact List.Lex.cons ih
  intro hwf
  have hfalse : ∀ a : GenXY n →₀ ℕ, ∀ k : ℕ, seq k = a → False := fun a ↦
    WellFounded.induction (C := fun a ↦ ∀ k : ℕ, seq k = a → False) hwf a
      fun a ih k hka ↦ ih (seq (k + 1)) (hka ▸ hstep k) (k + 1) rfl
  exact hfalse (seq 0) 0 rfl

end AscendingLexCounterexample

end Papers.arxiv_2401_05731

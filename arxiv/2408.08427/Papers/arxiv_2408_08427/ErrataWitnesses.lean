module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Almost abelian numbers", arXiv:2408.08427, https://arxiv.org/abs/2408.08427. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08427.Defs

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Papers.arxiv_2408_08427.AutomorphismSplitting
import Papers.arxiv_2408_08427.SemidirectConstructions
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Counterexample Witnesses for Printed Factorization Statements

This module establishes under standard Lean axioms concrete group-theoretic counterexamples at
orders $n \in \{4, 45, 147, 18, 405\}$ witnessing the statement discrepancies in the printed
factorization characterizations of Iulia Cătălina Pleşca and Marius Tărnăuceanu, "Almost abelian
numbers" (`arXiv:2408.08427`).

## Main declarations

- `Papers.arxiv_2408_08427.hasTwoGroupsOfOrder_four`, `isAlmostCyclicNumber_four`,
  `abelianOneSquareFactorization_four`, `not_sit1Factorization_four`,
  `not_sit2Factorization_four`, `card_primeFactors_four`: order $n = 4$ witnesses a prime square
  with two groups up to isomorphism excluded by $k \ge 2$.
- `Papers.arxiv_2408_08427.hasTwoGroupsOfOrder_fortyFive`, `isAlmostCyclicNumber_fortyFive`,
  `abelianOneSquareFactorization_fortyFive`, `not_sit1Factorization_fortyFive`,
  `not_sit2Factorization_fortyFive`, `exists_hasTwoGroupsOfOrder_not_sit1_or_sit2`: order
  $n = 45 = 3^2 \cdot 5$ has $k = 2 \ge 2$ and two groups up to isomorphism while satisfying
  neither `Sit1Factorization` nor `Sit2Factorization`.
- `Papers.arxiv_2408_08427.sit2Factorization_oneHundredFortySeven`,
  `not_isAlmostCyclicNumber_oneHundredFortySeven`,
  `not_hasTwoGroupsOfOrder_oneHundredFortySeven`,
  `exists_sit2Factorization_not_isAlmostCyclicNumber`: order $n = 147 = 3 \cdot 7^2$ satisfies
  `Sit2Factorization` with $k = 2 \ge 2$ yet admits non-isomorphic non-cyclic groups
  $(C_7)^2 \times C_3$ and $(C_7)^2 \rtimes C_3$.
- `Papers.arxiv_2408_08427.sit2PrimeLiteralFactorization_eighteen`,
  `not_sit2PrimeFactorization_eighteen`, `not_isAlmostAbelianNumber_eighteen`,
  `not_isAlmostNilpotentNumber_eighteen`,
  `exists_sit2PrimeLiteralFactorization_not_isAlmostAbelianNumber`: order $n = 18 = 2 \cdot 3^2$
  satisfies `Sit2PrimeLiteralFactorization` yet admits two non-isomorphic non-nilpotent
  non-abelian groups $(C_3)^2 \rtimes C_2$ and $C_9 \rtimes C_2$.
- `Papers.arxiv_2408_08427.not_cubefree_fourHundredFive`,
  `not_isAlmostAbelianNumber_fourHundredFive`, `isAlmostNilpotentNumber_fourHundredFive`,
  `exists_isAlmostNilpotentNumber_not_isAlmostAbelianNumber`: order $n = 405 = 3^4 \cdot 5$ is
  almost nilpotent (with unique non-nilpotent isomorphism class $(C_3)^4 \rtimes C_5$) but not
  almost abelian.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427`):
  - Surveyed two-group theorem (L121-137) and `\label{cor}` (L139-141): examined at $n = 4$,
    $n = 45$, and $n = 147$.
  - `\label{theorem}` and `\label{sit2'}` (L146-156): examined at $n = 18$.
  - Final almost-nilpotent theorem (L282-284): examined at $n = 18$ and $n = 405$.

## Formalization Notes

- In `arXiv:2408.08427v1`, the surveyed theorem (L121-137) and `\label{cor}` (L139-141) omit
  abelian almost-cyclic orders with a unique squared prime factor (`n = 4` with `k = 1`, and
  `n = 45 = 3^2 * 5` with `k = 2`), while scenario `\eqref{sit2}` (`p_i ∣ p_j - 1`,
  `p_i ∤ p_j + 1`) at `n = 147 = 3 * 7^2` yields multiple non-isomorphic non-cyclic groups
  (`C_{147}`, `C_7^2 × C_3`, `C_7^2 ⋊ C_3`, `C_{49} ⋊ C_3`).
- Equation `\label{sit2'}` in `\label{theorem}` (L148-155) omits `p_i ∤ p_j - 1` (which the
  paper's proof derives at L197); at `n = 18 = 2 * 3^2`, the printed condition holds with
  `p_i = 2, p_j = 3`, whereas `(C_3)^2 ⋊ C_2` and `C_9 ⋊ C_2` are non-isomorphic non-abelian
  non-nilpotent groups of order `18`.
- The final theorem (L282-284) states unconditionally that every almost nilpotent number is
  almost abelian; at non-cube-free order `n = 405 = 3^4 * 5`, there is a unique non-nilpotent
  group `(C_3)^4 ⋊ C_5` up to isomorphism (`IsAlmostNilpotentNumber 405`), while `405` is not
  almost abelian (`¬ IsAlmostAbelianNumber 405`).
-/

public section

namespace Papers.arxiv_2408_08427

universe u

/-! ### 1. Prime-factorization and group-theoretic counterexample helpers -/

private lemma primeFactors_prime_pow_mul_prime {n p a q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hn : n = p ^ a * q) : n.primeFactors = {p, q} := by
  subst hn
  rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hq.ne_zero,
    Nat.primeFactors_prime_pow ha hp, hq.primeFactors]
  ext; simp

private lemma card_primeFactors_prime_pow_mul_prime {n p a q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : a ≠ 0) (hn : n = p ^ a * q) : n.primeFactors.card = 2 := by
  rw [primeFactors_prime_pow_mul_prime hp hq ha hn, Finset.card_pair hpq]

private lemma factorization_prime_pow_mul_prime {n p a q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : n = p ^ a * q) :
    n.factorization p = a ∧ n.factorization q = 1 := by
  subst hn
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hq.ne_zero, Finsupp.coe_add,
    Pi.add_apply, Pi.add_apply, hp.factorization_pow, hq.factorization,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_of_ne hpq,
    Finsupp.single_eq_same, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

private lemma not_sit1Factorization_of_abelianOneSquare {n : ℕ}
    (h : AbelianOneSquareFactorization n) : ¬ Sit1Factorization n := by
  rw [abelianOneSquareFactorization_iff] at h; rw [sit1Factorization_iff]
  rintro ⟨_, h1, _⟩; obtain ⟨_, j, hj, hj2, _⟩ := h; have := h1 j hj; omega

private lemma not_sit2Factorization_of_abelianOneSquare {n : ℕ}
    (h : AbelianOneSquareFactorization n) : ¬ Sit2Factorization n := by
  rw [abelianOneSquareFactorization_iff, hasNilpotentFactorization_iff_not_dvd] at h
  rw [sit2Factorization_iff]
  rintro ⟨_, j, hj, hj2, _, i, hi, _, hidvd, _⟩
  exact h.1.2 j hj i hi 1 le_rfl (by omega) (by simpa using hidvd)

private lemma not_isCyclic_zmod_prime_prod {p : ℕ} (hp : p.Prime) :
    ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
  have hord : orderOf g = p ^ 2 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card, sq]
  have hpow : g ^ p = 1 := Prod.ext (Multiplicative.toAdd.injective (by simp))
    (Multiplicative.toAdd.injective (by simp))
  have hle : p ^ 2 ≤ p ^ 1 := by
    simpa using Nat.le_of_dvd hp.pos (hord ▸ orderOf_dvd_of_pow_eq_one hpow)
  exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle) (by omega)

private lemma hasTwoGroupsOfOrder_zero_of_prime_sq_mul {n p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hsq : Squarefree m) (hcop : Nat.Coprime p m) (hn : n = p ^ 2 * m) (hcf : n.Cubefree)
    (hnf : HasNilpotentFactorization n) : HasTwoGroupsOfOrder.{0} n := by
  have hnpos : 0 < n := hn ▸ mul_pos (pow_pos hp.pos 2) hm
  have : NeZero n := ⟨hnpos.ne'⟩; have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero m := ⟨hm.ne'⟩
  let G₁ : Type := Multiplicative (ZMod n)
  let G₂ : Type := (Multiplicative (ZMod p) × Multiplicative (ZMod p)) × Multiplicative (ZMod m)
  have hc₁ : Nat.card G₁ = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hc₂ : Nat.card G₂ = n := by simp [G₂, Nat.card_eq_fintype_card, hn, sq]
  have hncyc₂ : ¬ IsCyclic G₂ := fun _ ↦ not_isCyclic_zmod_prime_prod hp <|
    isCyclic_of_surjective
      (MonoidHom.fst (Multiplicative (ZMod p) × Multiplicative (ZMod p)) (Multiplicative (ZMod m)))
      Prod.fst_surjective
  have hnoniso : ¬ Nonempty (G₁ ≃* G₂) := fun ⟨e⟩ ↦ hncyc₂ (isCyclic_of_surjective e e.surjective)
  rw [hasTwoGroupsOfOrder_iff]
  refine ⟨hnpos, G₁, G₂, inferInstance, inferInstance, hc₁, hc₂, hnoniso, fun G _ hcG ↦ ?_⟩
  have : IsMulCommutative G :=
    isMulCommutative_of_cubefree_of_hasNilpotentFactorization (hcG ▸ hcf) (hcG ▸ hnf)
  rcases nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree hp hm hsq hcop (hcG.trans hn)
    with h₁ | h₂
  · subst hn; exact Or.inl h₁
  · exact Or.inr h₂

private lemma not_isAlmostPNumber_zero_of_two {P : ∀ (G : Type) [Group G], Prop} {n : ℕ}
    {G₁ G₂ : Type} [Group G₁] [Group G₂] (hc₁ : Nat.card G₁ = n) (hc₂ : Nat.card G₂ = n)
    (hnP₁ : ¬ P G₁) (hnP₂ : ¬ P G₂) (hnoniso : ¬ Nonempty (G₁ ≃* G₂)) :
    ¬ IsAlmostPNumber.{0} P n := by
  rw [isAlmostPNumber_iff]
  rintro ⟨_, G₀, instG₀, _, _, hall⟩
  let _ : Group G₀ := instG₀
  obtain ⟨e₁⟩ := hall G₁ hc₁ hnP₁; obtain ⟨e₂⟩ := hall G₂ hc₂ hnP₂
  exact hnoniso ⟨e₁.trans e₂.symm⟩

/-! ### 2. Counterexample `n = 4` (prime square with two groups up to isomorphism) -/

private lemma primeFactors_four : (4 : ℕ).primeFactors = {2} :=
  Nat.primeFactors_prime_pow (k := 2) (p := 2) (by decide) (by decide)

private lemma factorization_four_two : (4 : ℕ).factorization 2 = 2 := by
  change (2 ^ 2).factorization 2 = 2
  rw [(by decide : (2 : ℕ).Prime).factorization_pow, Finsupp.single_eq_same]

/-- The integer `4` has a single prime factor. -/
theorem card_primeFactors_four : (4 : ℕ).primeFactors.card = 1 := by
  rw [primeFactors_four, Finset.card_singleton]

/-- The integer `4` satisfies `AbelianOneSquareFactorization`. -/
theorem abelianOneSquareFactorization_four : AbelianOneSquareFactorization 4 := by
  rw [abelianOneSquareFactorization_iff, hasNilpotentFactorization_iff_ne]
  refine ⟨⟨by decide, fun p hp q hq hpq ↦ ?_⟩, 2, ?_, factorization_four_two, fun l hl hne ↦ ?_⟩
  · rw [primeFactors_four, Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hpq
  · rw [primeFactors_four]; exact Finset.mem_singleton_self 2
  · rw [primeFactors_four, Finset.mem_singleton] at hl; exact absurd hl hne

/-- The integer `4` does not satisfy `Sit1Factorization`. -/
theorem not_sit1Factorization_four : ¬ Sit1Factorization 4 :=
  not_sit1Factorization_of_abelianOneSquare abelianOneSquareFactorization_four

/-- The integer `4` does not satisfy `Sit2Factorization`. -/
theorem not_sit2Factorization_four : ¬ Sit2Factorization 4 :=
  not_sit2Factorization_of_abelianOneSquare abelianOneSquareFactorization_four

/-- There are two groups of order `4` up to isomorphism (`C_4` and `C_2 × C_2`). -/
theorem hasTwoGroupsOfOrder_four : HasTwoGroupsOfOrder.{u} 4 := by
  rw [hasTwoGroupsOfOrder_iff_zero]
  have hcf : (4 : ℕ).Cubefree := cubefree_iff_pos_and_factorization_le_two.mpr
    ⟨by decide, fun p hp ↦ by
      rw [primeFactors_four, Finset.mem_singleton] at hp; subst hp; exact factorization_four_two.le⟩
  exact hasTwoGroupsOfOrder_zero_of_prime_sq_mul (p := 2) (m := 1) (by decide) Nat.one_pos
    squarefree_one (Nat.coprime_one_right 2) rfl hcf
    (abelianOneSquareFactorization_iff.mp abelianOneSquareFactorization_four).1

/-- The integer `4` is an almost cyclic number. -/
theorem isAlmostCyclicNumber_four : IsAlmostCyclicNumber.{u} 4 :=
  hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber.mp hasTwoGroupsOfOrder_four

/-! ### 3. Counterexample `n = 45 = 3^2 * 5` (abelian two-group order with `k = 2`) -/

private lemma primeFactors_fortyFive : (45 : ℕ).primeFactors = {3, 5} :=
  primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide : 45 = 3 ^ 2 * 5)

private lemma factorization_fortyFive :
    (45 : ℕ).factorization 3 = 2 ∧ (45 : ℕ).factorization 5 = 1 :=
  factorization_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide : 45 = 3 ^ 2 * 5)

/-- The integer `45` has at least two distinct prime factors. -/
theorem two_le_card_primeFactors_fortyFive : 2 ≤ (45 : ℕ).primeFactors.card := by
  rw [card_primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide)
    (by decide : 45 = 3 ^ 2 * 5)]

/-- The integer `45` satisfies `AbelianOneSquareFactorization`. -/
theorem abelianOneSquareFactorization_fortyFive : AbelianOneSquareFactorization 45 := by
  obtain ⟨hf3, hf5⟩ := factorization_fortyFive
  rw [abelianOneSquareFactorization_iff, hasNilpotentFactorization_iff_ne]
  refine ⟨⟨by decide, fun p hp q hq hpq l hl1 hle ↦ ?_⟩, 3, ?_, hf3, fun l hl hne ↦ ?_⟩
  · rw [primeFactors_fortyFive] at hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · rw [hf3] at hle; rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> decide
    · rw [hf5] at hle; have hl_eq : l = 1 := by omega
      rw [hl_eq]; decide
    · exact absurd rfl hpq
  · rw [primeFactors_fortyFive]; simp
  · rw [primeFactors_fortyFive] at hl
    exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp hl).resolve_left hne)) ▸ hf5

/-- The integer `45` does not satisfy `Sit1Factorization`. -/
theorem not_sit1Factorization_fortyFive : ¬ Sit1Factorization 45 :=
  not_sit1Factorization_of_abelianOneSquare abelianOneSquareFactorization_fortyFive

/-- The integer `45` does not satisfy `Sit2Factorization`. -/
theorem not_sit2Factorization_fortyFive : ¬ Sit2Factorization 45 :=
  not_sit2Factorization_of_abelianOneSquare abelianOneSquareFactorization_fortyFive

/-- There are two groups of order `45` up to isomorphism (`C_{45}` and `C_3 × C_3 × C_5`). -/
theorem hasTwoGroupsOfOrder_fortyFive : HasTwoGroupsOfOrder.{u} 45 := by
  rw [hasTwoGroupsOfOrder_iff_zero]
  obtain ⟨hf3, hf5⟩ := factorization_fortyFive
  have hcf : (45 : ℕ).Cubefree := cubefree_iff_pos_and_factorization_le_two.mpr
    ⟨by decide, fun p hp ↦ by
      rw [primeFactors_fortyFive, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> omega⟩
  exact hasTwoGroupsOfOrder_zero_of_prime_sq_mul (p := 3) (m := 5) (by decide) (by decide)
    ((by decide : (5 : ℕ).Prime).squarefree) (by decide) (by decide) hcf
    (abelianOneSquareFactorization_iff.mp abelianOneSquareFactorization_fortyFive).1

/-- The integer `45` is an almost cyclic number. -/
theorem isAlmostCyclicNumber_fortyFive : IsAlmostCyclicNumber.{u} 45 :=
  hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber.mp hasTwoGroupsOfOrder_fortyFive

/-- There exists a positive integer `n` with at least two prime factors and two groups of order `n`
up to isomorphism that satisfies neither `Sit1Factorization` nor `Sit2Factorization`. -/
theorem exists_hasTwoGroupsOfOrder_not_sit1_or_sit2 :
    ∃ n : ℕ, 0 < n ∧ 2 ≤ n.primeFactors.card ∧ HasTwoGroupsOfOrder.{u} n ∧
      ¬ (Sit1Factorization n ∨ Sit2Factorization n) :=
  ⟨45, by decide, two_le_card_primeFactors_fortyFive, hasTwoGroupsOfOrder_fortyFive,
    not_or.mpr ⟨not_sit1Factorization_fortyFive, not_sit2Factorization_fortyFive⟩⟩

/-! ### 4. Counterexample `n = 147 = 3 * 7^2` (`Sit2Factorization` without almost cyclicity) -/

private lemma primeFactors_oneHundredFortySeven : (147 : ℕ).primeFactors = {7, 3} :=
  primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide)
    (by decide : 147 = 7 ^ 2 * 3)

private lemma factorization_oneHundredFortySeven :
    (147 : ℕ).factorization 7 = 2 ∧ (147 : ℕ).factorization 3 = 1 :=
  factorization_prime_pow_mul_prime (by decide) (by decide) (by decide)
    (by decide : 147 = 7 ^ 2 * 3)

/-- The integer `147` has at least two distinct prime factors. -/
theorem two_le_card_primeFactors_oneHundredFortySeven : 2 ≤ (147 : ℕ).primeFactors.card := by
  rw [card_primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide)
    (by decide : 147 = 7 ^ 2 * 3)]

/-- The integer `147 = 3 * 7^2` satisfies `Sit2Factorization` (`j = 7`, `i = 3`). -/
theorem sit2Factorization_oneHundredFortySeven : Sit2Factorization 147 := by
  obtain ⟨hf7, hf3⟩ := factorization_oneHundredFortySeven
  rw [sit2Factorization_iff]
  refine ⟨by decide, 7, ?_, hf7, fun l hl hne ↦ ?_, 3, ?_, by decide, by decide, by decide,
    fun i' hi' hne _ _ ↦ ?_, fun α hα β hβ hpair ↦ ?_⟩
  · rw [primeFactors_oneHundredFortySeven]; simp
  · rw [primeFactors_oneHundredFortySeven] at hl
    exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp hl).resolve_left hne)) ▸ hf3
  · rw [primeFactors_oneHundredFortySeven]; simp
  · rw [primeFactors_oneHundredFortySeven] at hi'
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hi').resolve_left hne)
  · rw [primeFactors_oneHundredFortySeven, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · decide
    · decide
    · exact absurd rfl hpair
    · decide

/-- The integer `147` is not an almost cyclic number. -/
theorem not_isAlmostCyclicNumber_oneHundredFortySeven : ¬ IsAlmostCyclicNumber.{u} 147 := by
  rw [isAlmostCyclicNumber_iff_zero, isAlmostCyclicNumber_def]
  have : Fact (7 : ℕ).Prime := ⟨by decide⟩; have : Fact (3 : ℕ).Prime := ⟨by decide⟩
  let G₁ : Type := Multiplicative (GaloisField 7 2) × Multiplicative (ZMod 3)
  let G₂ : Type := FieldPrimeSemidirect 7 2 3 (by decide) (by decide)
  have hc₁ : Nat.card G₁ = 147 := by
    rw [Nat.card_prod, natCard_multiplicative_galoisField 7 2 (by decide),
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; decide
  have hc₂ : Nat.card G₂ = 147 :=
    (natCard_fieldPrimeSemidirect 7 2 3 (by decide) (by decide)).trans (by decide)
  have hncyc₁ : ¬ IsCyclic G₁ := fun _ ↦
    not_isCyclic_multiplicative_galoisField (p := 7) (d := 2) (by decide)
      (isCyclic_of_surjective
        (MonoidHom.fst (Multiplicative (GaloisField 7 2)) (Multiplicative (ZMod 3)))
        Prod.fst_surjective)
  have hnc₂ : ¬ IsMulCommutative G₂ :=
    not_isMulCommutative_fieldPrimeSemidirect 7 2 3 (by decide) (by decide)
  have hnoniso : ¬ Nonempty (G₁ ≃* G₂) := fun ⟨e⟩ ↦
    hnc₂ ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  exact not_isAlmostPNumber_zero_of_two hc₁ hc₂ hncyc₁ (fun _ ↦ hnc₂ inferInstance) hnoniso

/-- There are not two groups of order `147` up to isomorphism. -/
theorem not_hasTwoGroupsOfOrder_oneHundredFortySeven : ¬ HasTwoGroupsOfOrder.{u} 147 := by
  rw [hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber]
  exact not_isAlmostCyclicNumber_oneHundredFortySeven

/-- There exists a positive integer `n` with at least two prime factors satisfying
`Sit2Factorization` that is neither almost cyclic nor a two-group order. -/
theorem exists_sit2Factorization_not_isAlmostCyclicNumber :
    ∃ n : ℕ, 0 < n ∧ 2 ≤ n.primeFactors.card ∧ Sit2Factorization n ∧
      ¬ IsAlmostCyclicNumber.{u} n ∧ ¬ HasTwoGroupsOfOrder.{u} n :=
  ⟨147, by decide, two_le_card_primeFactors_oneHundredFortySeven,
    sit2Factorization_oneHundredFortySeven, not_isAlmostCyclicNumber_oneHundredFortySeven,
    not_hasTwoGroupsOfOrder_oneHundredFortySeven⟩

/-! ### 5. Counterexample `n = 18 = 2 * 3^2` (`Sit2PrimeLiteralFactorization` failure) -/

private lemma primeFactors_eighteen : (18 : ℕ).primeFactors = {3, 2} :=
  primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide : 18 = 3 ^ 2 * 2)

private lemma factorization_eighteen :
    (18 : ℕ).factorization 3 = 2 ∧ (18 : ℕ).factorization 2 = 1 :=
  factorization_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide : 18 = 3 ^ 2 * 2)

/-- The integer `18` has at least two distinct prime factors. -/
theorem two_le_card_primeFactors_eighteen : 2 ≤ (18 : ℕ).primeFactors.card := by
  rw [card_primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide)
    (by decide : 18 = 3 ^ 2 * 2)]

/-- The integer `18 = 2 * 3^2` satisfies `Sit2PrimeLiteralFactorization` (`j = 3`, `i = 2`). -/
theorem sit2PrimeLiteralFactorization_eighteen : Sit2PrimeLiteralFactorization 18 := by
  obtain ⟨hf3, hf2⟩ := factorization_eighteen
  rw [sit2PrimeLiteralFactorization_iff]
  refine ⟨by decide, 3, ?_, hf3, fun l hl hne ↦ ?_, 2, ?_, by decide, by decide,
    fun i' hi' hne _ ↦ ?_, fun α hα β hβ hpair ↦ ?_⟩
  · rw [primeFactors_eighteen]; simp
  · rw [primeFactors_eighteen] at hl
    exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp hl).resolve_left hne)) ▸ hf2
  · rw [primeFactors_eighteen]; simp
  · rw [primeFactors_eighteen] at hi'
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hi').resolve_left hne)
  · rw [primeFactors_eighteen, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · decide
    · decide
    · exact absurd rfl hpair
    · decide

/-- The integer `18` does not satisfy the repaired predicate `Sit2PrimeFactorization`. -/
theorem not_sit2PrimeFactorization_eighteen : ¬ Sit2PrimeFactorization 18 := by
  rw [sit2PrimeFactorization_iff_all_not_dvd]
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hall⟩
  have h2 : 2 ∈ (18 : ℕ).primeFactors := by rw [primeFactors_eighteen]; simp
  have h3 : 3 ∈ (18 : ℕ).primeFactors := by rw [primeFactors_eighteen]; simp
  exact hall 2 h2 3 h3 (by decide)

/-- The integer `18` is not an almost abelian number. -/
theorem not_isAlmostAbelianNumber_eighteen : ¬ IsAlmostAbelianNumber.{u} 18 := by
  rw [isAlmostAbelianNumber_iff_zero, isAlmostAbelianNumber_def]
  have : Fact (3 : ℕ).Prime := ⟨by decide⟩; have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  exact not_isAlmostPNumber_zero_of_two
    ((natCard_fieldPrimeSemidirect 3 2 2 (by decide) (by decide)).trans (by decide))
    ((natCard_cyclicSqSemidirect 3 2 (by decide)).trans (by decide))
    (not_isMulCommutative_fieldPrimeSemidirect 3 2 2 (by decide) (by decide))
    (not_isMulCommutative_cyclicSqSemidirect 3 2 (by decide))
    (not_nonempty_fieldPrimeSemidirect_two_mulEquiv_cyclicSqSemidirect 3 2 (by decide) (by decide))

/-- The integer `18` is not an almost nilpotent number. -/
theorem not_isAlmostNilpotentNumber_eighteen : ¬ IsAlmostNilpotentNumber.{u} 18 := by
  rw [isAlmostNilpotentNumber_iff_zero, isAlmostNilpotentNumber_def]
  have : Fact (3 : ℕ).Prime := ⟨by decide⟩; have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  exact not_isAlmostPNumber_zero_of_two
    ((natCard_fieldPrimeSemidirect 3 2 2 (by decide) (by decide)).trans (by decide))
    ((natCard_cyclicSqSemidirect 3 2 (by decide)).trans (by decide))
    (not_isNilpotent_fieldPrimeSemidirect 3 2 2 (by decide) (by decide))
    (not_isNilpotent_cyclicSqSemidirect 3 2 (by decide))
    (not_nonempty_fieldPrimeSemidirect_two_mulEquiv_cyclicSqSemidirect 3 2 (by decide) (by decide))

/-- There exists a positive integer `n` with at least two prime factors satisfying
`Sit2PrimeLiteralFactorization` that is not an almost abelian number. -/
theorem exists_sit2PrimeLiteralFactorization_not_isAlmostAbelianNumber :
    ∃ n : ℕ, 0 < n ∧ 2 ≤ n.primeFactors.card ∧ Sit2PrimeLiteralFactorization n ∧
      ¬ IsAlmostAbelianNumber.{u} n :=
  ⟨18, by decide, two_le_card_primeFactors_eighteen, sit2PrimeLiteralFactorization_eighteen,
    not_isAlmostAbelianNumber_eighteen⟩

/-! ### 6. Counterexample `n = 405 = 3^4 * 5` (almost nilpotent non-cube-free order) -/

private lemma primeFactors_fourHundredFive : (405 : ℕ).primeFactors = {3, 5} :=
  primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide)
    (by decide : 405 = 3 ^ 4 * 5)

private lemma factorization_fourHundredFive :
    (405 : ℕ).factorization 3 = 4 ∧ (405 : ℕ).factorization 5 = 1 :=
  factorization_prime_pow_mul_prime (by decide) (by decide) (by decide)
    (by decide : 405 = 3 ^ 4 * 5)

/-- The integer `405` has at least two distinct prime factors. -/
theorem two_le_card_primeFactors_fourHundredFive : 2 ≤ (405 : ℕ).primeFactors.card := by
  rw [card_primeFactors_prime_pow_mul_prime (by decide) (by decide) (by decide) (by decide)
    (by decide : 405 = 3 ^ 4 * 5)]

/-- The integer `405 = 3^4 * 5` is not cube-free. -/
theorem not_cubefree_fourHundredFive : ¬ (405 : ℕ).Cubefree := by
  rw [cubefree_iff_pos_and_factorization_le_two]
  rintro ⟨_, hle⟩
  have h3 : 3 ∈ (405 : ℕ).primeFactors := by rw [primeFactors_fourHundredFive]; simp
  have hf3 := factorization_fourHundredFive.1; have := hle 3 h3; omega

/-- The integer `405` is not an almost abelian number. -/
theorem not_isAlmostAbelianNumber_fourHundredFive : ¬ IsAlmostAbelianNumber.{u} 405 := by
  rw [isAlmostAbelianNumber_iff_zero, isAlmostAbelianNumber_def]
  obtain ⟨G₁, G₂, i₁, i₂, hc₁, hc₂, hnc₁, hnc₂, _, _, hne⟩ :=
    exists_two_nonisomorphic_nonabelian_of_not_cubefree (by decide : 0 < 405)
      not_cubefree_fourHundredFive
  let _ : Group G₁ := i₁; let _ : Group G₂ := i₂
  exact not_isAlmostPNumber_zero_of_two hc₁ hc₂ hnc₁ hnc₂ hne

private lemma finite_mulAut' (M : Type*) [Group M] [Finite M] : Finite (MulAut M) :=
  Finite.of_injective (fun f : MulAut M ↦ (f : M → M)) DFunLike.coe_injective

private lemma affineAction_injective' (F : Type*) [Ring F] :
    Function.Injective (TauCeti.affineAction F) := fun u₁ u₂ h ↦ by
  have h2 := congr_arg Multiplicative.toAdd
    (show TauCeti.affineAction F u₁ (Multiplicative.ofAdd (1 : F)) =
      TauCeti.affineAction F u₂ (Multiplicative.ofAdd (1 : F)) by rw [h])
  rw [TauCeti.affineAction_apply_toAdd, TauCeti.affineAction_apply_toAdd,
    toAdd_ofAdd, mul_one, mul_one] at h2
  exact Units.ext h2

private lemma mulEquiv_semidirect_of_le_affineAction' {F : Type*} [Field F] [Finite F]
    {q : ℕ} [Fact q.Prime]
    {ψ₁ ψ₂ : Multiplicative (ZMod q) →* MulAut (Multiplicative F)}
    (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1)
    (hle₁ : ψ₁.range ≤ (TauCeti.affineAction F).range)
    (hle₂ : ψ₂.range ≤ (TauCeti.affineAction F).range) :
    Nonempty ((Multiplicative F ⋊[ψ₁] Multiplicative (ZMod q)) ≃*
      (Multiplicative F ⋊[ψ₂] Multiplicative (ZMod q))) := by
  have hq : q.Prime := Fact.out
  let g₀ : Multiplicative (ZMod q) := Multiplicative.ofAdd 1
  have hx_eq : ∀ x : Multiplicative (ZMod q), x = g₀ ^ x.toAdd.val := fun x ↦
    Multiplicative.toAdd.injective (by simp [g₀])
  have hg₀_pow : g₀ ^ q = 1 := Multiplicative.toAdd.injective (by simp [g₀])
  have hψ₁_ne : ψ₁ g₀ ≠ 1 := fun h1 ↦ hψ₁ <| DFunLike.ext _ _ fun x ↦ by
    rw [hx_eq x, map_pow, h1, one_pow, MonoidHom.one_apply]
  have hψ₂_ne : ψ₂ g₀ ≠ 1 := fun h1 ↦ hψ₂ <| DFunLike.ext _ _ fun x ↦ by
    rw [hx_eq x, map_pow, h1, one_pow, MonoidHom.one_apply]
  obtain ⟨u₁, hu₁⟩ := hle₁ ⟨g₀, rfl⟩; obtain ⟨u₂, hu₂⟩ := hle₂ ⟨g₀, rfl⟩
  have hinj := affineAction_injective' F
  have hu₁_ne : u₁ ≠ 1 := fun h ↦ hψ₁_ne (hu₁ ▸ h ▸ map_one _)
  have hu₂_ne : u₂ ≠ 1 := fun h ↦ hψ₂_ne (hu₂ ▸ h ▸ map_one _)
  have hu₁_pow : u₁ ^ q = 1 := hinj (by rw [map_pow, hu₁, ← map_pow, hg₀_pow, map_one, map_one])
  have hu₂_pow : u₂ ^ q = 1 := hinj (by rw [map_pow, hu₂, ← map_pow, hg₀_pow, map_one, map_one])
  have hord_u₂ : orderOf u₂ = q :=
    (hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu₂_pow)).resolve_left
      (orderOf_eq_one_iff.not.mpr hu₂_ne)
  let K : Subgroup Fˣ := (powMonoidHom q : Fˣ →* Fˣ).ker
  obtain ⟨γ, hγ⟩ := (Subgroup.isCyclic K).exists_generator
  have hcardK_le : Nat.card K ≤ q := (orderOf_eq_card_of_forall_mem_zpowers hγ).symm ▸
    Nat.le_of_dvd hq.pos (orderOf_dvd_of_pow_eq_one (Subtype.ext γ.2))
  have hzpow_eq : Subgroup.zpowers u₂ = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu₂_pow)
      ((Nat.card_zpowers u₂).trans hord_u₂ ▸ hcardK_le)
  have hu₁_mem : u₁ ∈ Subgroup.zpowers u₂ := by rw [hzpow_eq]; exact hu₁_pow
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu₁_mem
  have hq_int : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  set m : ℕ := (z % (q : ℤ)).toNat
  have hm_int : (m : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hq_int.ne')
  have hm_lt : m < q := by exact_mod_cast hm_int ▸ Int.emod_lt_of_pos z hq_int
  have hu₂_m : u₂ ^ m = u₁ := by
    rw [← zpow_natCast, hm_int, ← hord_u₂, zpow_mod_orderOf]; exact hz
  have hm_ne_zero : (m : ZMod q) ≠ 0 := fun hm0 ↦ by
    have hval := congr_arg ZMod.val hm0
    rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hval
    exact hu₁_ne (by rw [← hu₂_m, hval, pow_zero])
  let α : MulAut (Multiplicative (ZMod q)) :=
    TauCeti.affineAction (ZMod q) (Units.mk0 (m : ZMod q) hm_ne_zero)
  have hα_g₀ : α g₀ = g₀ ^ m := Multiplicative.toAdd.injective
    (by rw [TauCeti.affineAction_apply_toAdd]; simp [g₀])
  have hψ_g₀ : ψ₁ g₀ = ψ₂ (α g₀) := by rw [hα_g₀, map_pow, ← hu₁, ← hu₂, ← map_pow, hu₂_m]
  exact ⟨semidirectProductCongr (MulEquiv.refl (Multiplicative F)) α fun x v ↦ by
    have hx : ψ₁ x = ψ₂ (α x) := by rw [hx_eq x, map_pow, map_pow, map_pow, hψ_g₀]
    simp [hx]⟩

private lemma galField_frattini_and_aut {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    Nonempty (Multiplicative (GaloisField p d) ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card (MulAut (Multiplicative (GaloisField p d))) =
        ∏ i : Fin d, (p ^ d - p ^ (i : ℕ)) := by
  have hp : p.Prime := Fact.out
  let V₀ := Multiplicative (GaloisField p d)
  have hcardV₀ : Nat.card V₀ = p ^ d := natCard_multiplicative_galoisField p d hd
  have : Finite V₀ := Nat.finite_of_card_ne_zero (hcardV₀ ▸ (pow_pos hp.pos d).ne')
  have hPV₀ : IsPGroup p V₀ := IsPGroup.of_card hcardV₀
  have hpow : ∀ x : V₀, x ^ p = 1 := fun x ↦ Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero (GaloisField p d) p, zero_mul]
  have hbot : frattini V₀ = ⊥ := hPV₀.frattini_eq_bot_iff.mpr ⟨inferInstance, hpow⟩
  have hrank : Group.rank V₀ = d := by
    have hidx := hPV₀.index_frattini_eq_pow_rank
    rw [hbot, Subgroup.index_bot, hcardV₀] at hidx
    exact (Nat.pow_right_injective hp.one_lt hidx).symm
  let eBot : V₀ ≃* (V₀ ⧸ frattini V₀) :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)
  obtain ⟨eFin⟩ := hPV₀.nonempty_quotient_frattini_mulEquiv
  let eRank : Multiplicative (Fin (Group.rank V₀) → ZMod p) ≃* Multiplicative (Fin d → ZMod p) :=
    { toFun := fun f ↦ Multiplicative.ofAdd (f.toAdd ∘ finCongr hrank.symm)
      invFun := fun f ↦ Multiplicative.ofAdd (f.toAdd ∘ finCongr hrank)
      left_inv := fun f ↦ by ext; simp
      right_inv := fun f ↦ by ext; simp
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨⟨eBot.trans (eFin.trans eRank)⟩, ?_⟩
  rw [Nat.card_congr (MulAut.congr eBot).toEquiv, hPV₀.natCard_mulAut_quotient_frattini,
    hrank, Matrix.card_GL_field, ZMod.card p]

private lemma mulEquiv_galoisField_semidirect {p d q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d)
    (hfac : (∏ i : Fin d, (p ^ d - p ^ (i : ℕ))).factorization q = (p ^ d - 1).factorization q)
    {ψ₁ ψ₂ : Multiplicative (ZMod q) →* MulAut (Multiplicative (GaloisField p d))}
    (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1) :
    Nonempty ((Multiplicative (GaloisField p d) ⋊[ψ₁] Multiplicative (ZMod q)) ≃*
      (Multiplicative (GaloisField p d) ⋊[ψ₂] Multiplicative (ZMod q))) := by
  have hp : p.Prime := Fact.out
  let F := GaloisField p d; let V₀ := Multiplicative F
  have hcardF : Nat.card F = p ^ d := GaloisField.card p d (by omega)
  have hcardV₀ : Nat.card V₀ = p ^ d := (Nat.card_congr Multiplicative.toAdd).trans hcardF
  have : Finite F := Nat.finite_of_card_ne_zero (hcardF ▸ (pow_pos hp.pos d).ne')
  have : Finite V₀ := Nat.finite_of_card_ne_zero (hcardV₀ ▸ (pow_pos hp.pos d).ne')
  have := finite_mulAut' V₀
  have hcardZ_q : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let C : Subgroup (MulAut V₀) := (TauCeti.affineAction F).range
  have hcardC : Nat.card C = p ^ d - 1 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (affineAction_injective' F)).toEquiv,
      Nat.card_units, hcardF]
  have hfac_eq : (Nat.card (MulAut V₀)).factorization q = (Nat.card C).factorization q := by
    rw [(galField_frattini_and_aut hd).2, hcardC, hfac]
  let S₀ : Sylow q C := Classical.arbitrary (Sylow q C)
  let S_ref : Sylow q (MulAut V₀) := Sylow.ofCard ((S₀ : Subgroup C).map C.subtype) <| by
    rw [Subgroup.card_map_of_injective C.subtype_injective, Sylow.card_eq_multiplicity S₀, hfac_eq]
  have hconj : ∀ ψ : Multiplicative (ZMod q) →* MulAut V₀, ψ ≠ 1 →
      ∃ ψ' : Multiplicative (ZMod q) →* MulAut V₀, ψ' ≠ 1 ∧ ψ'.range ≤ C ∧
        Nonempty ((V₀ ⋊[ψ] Multiplicative (ZMod q)) ≃* (V₀ ⋊[ψ'] Multiplicative (ZMod q))) := by
    intro ψ hψ
    obtain ⟨S, hleS⟩ := ((IsPGroup.of_card (n := 1) (by rw [pow_one, hcardZ_q])).of_surjective
      ψ.rangeRestrict ψ.rangeRestrict_surjective).exists_le_sylow
    obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq (MulAut V₀) S S_ref
    let ψ' : Multiplicative (ZMod q) →* MulAut V₀ := (MulAut.conj γ).toMonoidHom.comp ψ
    have hψ'_ne : ψ' ≠ 1 := fun h1 ↦ hψ <| DFunLike.ext _ _ fun x ↦
      (MulAut.conj γ).map_eq_one_iff.mp (by change ψ' x = 1; rw [h1]; rfl)
    have hψ'_le : ψ'.range ≤ C := by
      rintro _ ⟨x, rfl⟩
      have hmem : MulAut.conj γ (ψ x) ∈ (γ • S : Sylow q (MulAut V₀)) := by
        rw [Sylow.smul_def]; exact ⟨ψ x, hleS ⟨x, rfl⟩, rfl⟩
      exact Subgroup.map_subtype_le _ (hγ ▸ hmem)
    exact ⟨ψ', hψ'_ne, hψ'_le, ⟨semidirectProductCongr γ (MulEquiv.refl _) fun x v ↦ by
      change γ (ψ x v) = (γ * ψ x * γ⁻¹) (γ v); simp [MulAut.mul_apply]⟩⟩
  obtain ⟨ψ₁', hψ₁', hle₁', ⟨c₁⟩⟩ := hconj ψ₁ hψ₁
  obtain ⟨ψ₂', hψ₂', hle₂', ⟨c₂⟩⟩ := hconj ψ₂ hψ₂
  obtain ⟨m⟩ := mulEquiv_semidirect_of_le_affineAction' hψ₁' hψ₂' hle₁' hle₂'
  exact ⟨c₁.trans (m.trans c₂.symm)⟩

private lemma sylow_semidirect_of_card_405 {G V : Type} [Group G] [Group V]
    (eFinV : Multiplicative (Fin 4 → ZMod 3) ≃* V)
    (hcard : Nat.card G = 405) (hnil : ¬ Group.IsNilpotent G) :
    ∃ ψ : Multiplicative (ZMod 5) →* MulAut V,
      ψ ≠ 1 ∧ Nonempty (G ≃* (V ⋊[ψ] Multiplicative (ZMod 5))) := by
  have : Fact (3 : ℕ).Prime := ⟨by decide⟩; have : Fact (5 : ℕ).Prime := ⟨by decide⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨hf3, hf5⟩ := factorization_fourHundredFive
  let P : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
  let Q : Sylow 5 G := Classical.arbitrary (Sylow 5 G)
  have hcardP : Nat.card (P : Subgroup G) = 81 := by
    rw [Sylow.card_eq_multiplicity P, hcard, hf3]; decide
  have hcardQ : Nat.card (Q : Subgroup G) = 5 := by
    rw [Sylow.card_eq_multiplicity Q, hcard, hf5, pow_one]
  have hidxP : (P : Subgroup G).index = 5 := by
    have hmul := Subgroup.index_mul_card (P : Subgroup G); rw [hcardP, hcard] at hmul; omega
  have hdvd_norm : Nat.card (Sylow 3 G) ∣ 5 := by
    rw [P.card_eq_index_normalizer, ← hidxP]
    refine ⟨(P : Subgroup G).relIndex (Subgroup.normalizer (P : Subgroup G)), ?_⟩
    rw [← Subgroup.relIndex_mul_index (H := (P : Subgroup G)) Subgroup.le_normalizer, mul_comm]
    rfl
  have hmod_sylow : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hcard_sylow : Nat.card (Sylow 3 G) = 1 :=
    ((by decide : (5 : ℕ).Prime).eq_one_or_self_of_dvd _ hdvd_norm).resolve_right fun h5 ↦ by
      rw [h5] at hmod_sylow; exact absurd hmod_sylow (by decide)
  have hPnorm : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp <|
    Subgroup.index_eq_one.mp (P.card_eq_index_normalizer.symm.trans hcard_sylow)
  have hdisj : Disjoint (P : Subgroup G) (Q : Subgroup G) := by
    rw [Subgroup.disjoint_def]; intro x hxP hxQ
    exact orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 81 5)
      (by rw [← hcardP, ← Subgroup.orderOf_mk x hxP]; exact orderOf_dvd_natCard _)
      (by rw [← hcardQ, ← Subgroup.orderOf_mk x hxQ]; exact orderOf_dvd_natCard _)
  have h5_dvd : 5 ∣ Nat.card ↥((Q : Subgroup G) ⊔ (P : Subgroup G)) := by
    have hd := Subgroup.card_dvd_of_le (le_sup_left : (Q : Subgroup G) ≤ (Q : Subgroup G) ⊔ P)
    rwa [hcardQ] at hd
  have h81_dvd : 81 ∣ Nat.card ↥((Q : Subgroup G) ⊔ (P : Subgroup G)) := by
    have hd := Subgroup.card_dvd_of_le (le_sup_right : (P : Subgroup G) ≤ (Q : Subgroup G) ⊔ P)
    rwa [hcardP] at hd
  have hdvd_sup : 405 ∣ Nat.card ↥((Q : Subgroup G) ⊔ (P : Subgroup G)) :=
    (by decide : Nat.Coprime 5 81).mul_dvd_of_dvd_of_dvd h5_dvd h81_dvd
  have hsup_top : (Q : Subgroup G) ⊔ (P : Subgroup G) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ <| le_antisymm
      (Nat.le_of_dvd (by omega) (Subgroup.card_subgroup_dvd_card _))
      (by rw [hcard]; exact Nat.le_of_dvd Nat.card_pos hdvd_sup)
  have hcomp : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj.symm
      (by rw [← Subgroup.mul_normal, hsup_top, Subgroup.coe_top])).symm
  let φ₀ : ↥(Q : Subgroup G) →* MulAut ↥(P : Subgroup G) :=
    (P : Subgroup G).normalizerMonoidHom.comp
      (Subgroup.inclusion ((P : Subgroup G).normalizer_eq_top ▸ le_top))
  have eSemi : (↥(P : Subgroup G) ⋊[φ₀] ↥(Q : Subgroup G)) ≃* G :=
    SemidirectProduct.mulEquivSubgroup hcomp
  have hφ₀_ne : φ₀ ≠ 1 := fun h1 ↦ hnil <| by
    have : Group.IsNilpotent ↥(P : Subgroup G) := P.isPGroup.isNilpotent
    have : Group.IsNilpotent ↥(Q : Subgroup G) := Q.isPGroup.isNilpotent
    let eProd : ↥(P : Subgroup G) × ↥(Q : Subgroup G) ≃*
        (↥(P : Subgroup G) ⋊[φ₀] ↥(Q : Subgroup G)) :=
      { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun s ↦ (s.left, s.right)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ by
          ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, h1] }
    exact Group.nilpotent_of_mulEquiv (eProd.trans eSemi)
  have := finite_mulAut' ↥(P : Subgroup G)
  have hrange_ne : φ₀.range ≠ ⊥ := fun hbot ↦ hφ₀_ne <| DFunLike.ext _ _ fun q ↦
    Subgroup.mem_bot.mp (hbot ▸ ⟨q, rfl⟩)
  have hQrange : IsPGroup 5 φ₀.range :=
    Q.isPGroup.of_surjective φ₀.rangeRestrict φ₀.rangeRestrict_surjective
  obtain ⟨k, hk⟩ := hQrange.exists_card_eq
  have hk0 : k ≠ 0 := fun h0 ↦ hrange_ne (Subgroup.card_eq_one.mp (by rw [hk, h0, pow_zero]))
  have hnot_3_dvd : ¬ (3 ∣ Nat.card φ₀.range) := fun hd ↦
    absurd ((Nat.prime_dvd_prime_iff_eq (by decide) (by decide)).mp
      ((by decide : (3 : ℕ).Prime).dvd_of_dvd_pow (hk ▸ hd))) (by decide)
  have hinj := P.isPGroup.mapQuotient_frattini_domRestrict_injective_of_not_dvd_card hnot_3_dvd
  have h5_dvd_aut : 5 ∣ Nat.card (MulAut (↥(P : Subgroup G) ⧸ frattini ↥(P : Subgroup G))) :=
    dvd_trans (hk ▸ dvd_pow_self 5 hk0) (Subgroup.card_dvd_of_injective _ hinj)
  rw [P.isPGroup.natCard_mulAut_quotient_frattini, Matrix.card_GL_field, ZMod.card 3] at h5_dvd_aut
  have hr_le : Group.rank ↥(P : Subgroup G) ≤ 4 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp <| by
      rw [← P.isPGroup.index_frattini_eq_pow_rank, show 3 ^ 4 = 81 by decide, ← hcardP]
      exact Subgroup.index_dvd_card _
  have hr_eq : Group.rank ↥(P : Subgroup G) = 4 := by
    rcases (by omega : Group.rank ↥(P : Subgroup G) = 0 ∨ Group.rank ↥(P : Subgroup G) = 1 ∨
        Group.rank ↥(P : Subgroup G) = 2 ∨ Group.rank ↥(P : Subgroup G) = 3 ∨
        Group.rank ↥(P : Subgroup G) = 4) with hr | hr | hr | hr | hr
    · rw [hr] at h5_dvd_aut; exact absurd h5_dvd_aut (by decide)
    · rw [hr] at h5_dvd_aut; exact absurd h5_dvd_aut (by decide)
    · rw [hr] at h5_dvd_aut; exact absurd h5_dvd_aut (by decide)
    · rw [hr] at h5_dvd_aut; exact absurd h5_dvd_aut (by decide)
    · exact hr
  have hfrat_bot : frattini ↥(P : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp <| by
    have hmul := Subgroup.index_mul_card (frattini ↥(P : Subgroup G))
    rw [P.isPGroup.index_frattini_eq_pow_rank, hr_eq, hcardP] at hmul; omega
  let eBot : ↥(P : Subgroup G) ≃* (↥(P : Subgroup G) ⧸ frattini ↥(P : Subgroup G)) :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hfrat_bot.symm)
  obtain ⟨eFin0⟩ := P.isPGroup.nonempty_quotient_frattini_mulEquiv
  let eP : ↥(P : Subgroup G) ≃* V := (eBot.trans (hr_eq ▸ eFin0)).trans eFinV
  have hcardZ5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let eQ : ↥(Q : Subgroup G) ≃* Multiplicative (ZMod 5) := mulEquivOfPrimeCardEq hcardQ hcardZ5
  let ψ : Multiplicative (ZMod 5) →* MulAut V :=
    (MulAut.congr eP).toMonoidHom.comp (φ₀.comp eQ.symm.toMonoidHom)
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ hφ₀_ne <| DFunLike.ext _ _ fun q ↦
    (MulAut.congr eP).map_eq_one_iff.mp (by
      have hq : ψ (eQ q) = 1 := DFunLike.congr_fun h1 (eQ q)
      simpa [ψ] using hq)
  exact ⟨ψ, hψ_ne,
    ⟨eSemi.symm.trans (semidirectProductCongr eP eQ fun _ _ ↦ by simp [ψ, MulAut.congr_apply])⟩⟩

/-- The integer `405 = 3^4 * 5` is an almost nilpotent number. -/
theorem isAlmostNilpotentNumber_fourHundredFive : IsAlmostNilpotentNumber.{u} 405 := by
  rw [isAlmostNilpotentNumber_iff_zero, isAlmostNilpotentNumber_iff]
  have : Fact (3 : ℕ).Prime := ⟨by decide⟩; have : Fact (5 : ℕ).Prime := ⟨by decide⟩
  let G₀ : Type := FieldPrimeSemidirect 3 4 5 (by decide) (by decide)
  have hc₀ : Nat.card G₀ = 405 :=
    (natCard_fieldPrimeSemidirect 3 4 5 (by decide) (by decide)).trans (by decide)
  have hnil₀ : ¬ Group.IsNilpotent G₀ :=
    not_isNilpotent_fieldPrimeSemidirect 3 4 5 (by decide) (by decide)
  have hfac5 : (∏ i : Fin 4, (3 ^ 4 - 3 ^ (i : ℕ))).factorization 5 =
      (3 ^ 4 - 1).factorization 5 := by
    rw [show (∏ i : Fin 4, (3 ^ 4 - 3 ^ (i : ℕ))) = 80 * 303264 by decide,
      show 3 ^ 4 - 1 = 80 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 ∣ 303264)), add_zero]
  obtain ⟨⟨eV₀⟩, _⟩ := galField_frattini_and_aut (p := 3) (d := 4) (by decide)
  obtain ⟨ψ₀, hψ₀, ⟨eG₀⟩⟩ := sylow_semidirect_of_card_405 eV₀.symm hc₀ hnil₀
  refine ⟨by decide, G₀, inferInstance, hc₀, hnil₀, fun G _ hcG hnilG ↦ ?_⟩
  obtain ⟨ψ₁, hψ₁, ⟨eG⟩⟩ := sylow_semidirect_of_card_405 eV₀.symm hcG hnilG
  obtain ⟨eMid⟩ := mulEquiv_galoisField_semidirect (p := 3) (d := 4) (q := 5) (by decide) hfac5
    hψ₁ hψ₀
  exact ⟨eG.trans (eMid.trans eG₀.symm)⟩

/-- There exists a positive integer `n` with at least two prime factors that is an almost
nilpotent number but not an almost abelian number. -/
theorem exists_isAlmostNilpotentNumber_not_isAlmostAbelianNumber :
    ∃ n : ℕ, 0 < n ∧ 2 ≤ n.primeFactors.card ∧ IsAlmostNilpotentNumber.{u} n ∧
      ¬ IsAlmostAbelianNumber.{u} n :=
  ⟨405, by decide, two_le_card_primeFactors_fourHundredFive,
    isAlmostNilpotentNumber_fourHundredFive, not_isAlmostAbelianNumber_fourHundredFive⟩

end Papers.arxiv_2408_08427

end

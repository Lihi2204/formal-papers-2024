module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, Kerry
   Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
   arXiv:2410.10824, https://arxiv.org/abs/2410.10824. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, and Kerry
Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
arXiv:2410.10824 (2025-05-04 staged source), https://arxiv.org/abs/2410.10824. Original paper
copyright (c) 2025 Amartya Goswami, Danielle Kleyn, and Kerry Porrill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DirichletRing
public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import PaperLib.RingTheory.DedekindDomain.HalfFactorial

import Papers.arxiv_2410_10824.ClassicalFunctions

/-!
# Algebraic, Norm, and Factorization Structures of the Ring of Arithmetical Functions

This module formalizes the general ring-structure and factorization results of Section 2 (through
Theorem 2.10 and Lemma 2.11), Proposition 3.1, and the commented-out composite-norm proposition on
line 564 of Goswami, Kleyn, and Porrill, *"Some structural aspects of the ring of arithmetical
functions: prime ideals and beyond"* (`arXiv:2410.10824v2`), modeled on `ArithmeticFunction ℂ`:

* **Group of units, additive subgroups, local ring structure, and essential maximal ideal**:
  characterization of units by $f(1) \neq 0$, the submonoid and abelian group structure on
  `G = {f | f 1 ≠ 0}`, non-invertibility of additive and completely additive functions (with
  $\Lambda$ witnessing failure of the converse), the additive group `additiveSubgroup ℂ`, the
  local ring structure on `ArithmeticFunction ℂ`, and essentiality of its unique maximal ideal
  $\mathfrak{m} = \{f \mid f(1) = 0\}$.
* **Integer-valued minimum-support norm, filtration ideals, non-Artinianity, and idempotents**:
  the monoid-with-zero homomorphism `dirichletNormZ : ArithmeticFunction ℂ →*₀ ℤ`, the descending
  chain of filtration ideals `normFiltrationIdeal n` witnessing `¬ IsArtinianRing`, and absence of
  nontrivial idempotents.
* **Atomicity, norms of irreducibles, and principal prime ideals at primes**: `IsAtomicMonoid` and
  multiset irreducible factorizations on `ArithmeticFunction ℂ`, irreducibles of composite norm,
  exact range $c \ge 2$ of norms realized by irreducibles (together with counterexamples at
  $c = 0, 1$), primality of $\langle f \rangle$ when $p$ is prime, $f(1) = 0$, and $f(p) \neq 0$
  (together with a unit counterexample when $f(1) = 0$ is omitted), and non-primality of
  $\omega(f * g)$ for non-units $f, g$.

## Main declarations

* `Papers.arxiv_2410_10824.unitSubmonoidComplex`,
  `Papers.arxiv_2410_10824.instCommGroupUnitSubmonoidComplex`,
  `Papers.arxiv_2410_10824.unitsComplexMulEquiv`: the unit submonoid
  $G = \{f \mid f(1) \neq 0\}$ and its canonical group isomorphism with `(ArithmeticFunction ℂ)ˣ`.
* `Papers.arxiv_2410_10824.not_isUnit_of_isAdditive_complex`,
  `Papers.arxiv_2410_10824.exists_not_isUnit_and_not_isAdditive_complex`,
  `Papers.arxiv_2410_10824.coe_additiveSubgroup_complex`: non-invertibility of additive
  functions, non-additive non-unit witness $\Lambda$, and the additive group
  $\mathrm{Add}(\mathcal{A})$.
* `Papers.arxiv_2410_10824.isLocalRing_complex`,
  `Papers.arxiv_2410_10824.mem_maximalIdeal_complex_iff`,
  `Papers.arxiv_2410_10824.isEssential_maximalIdeal_complex`,
  `Papers.arxiv_2410_10824.maximalIdeal_inf_ne_bot_complex`: local ring and essential maximal
  ideal.
* `Papers.arxiv_2410_10824.dirichletNormZ`, `Papers.arxiv_2410_10824.normFiltrationIdeal`,
  `Papers.arxiv_2410_10824.coe_normFiltrationIdeal_eq`,
  `Papers.arxiv_2410_10824.normFiltrationIdeal_succ_lt`,
  `Papers.arxiv_2410_10824.not_isArtinianRing_complex`,
  `Papers.arxiv_2410_10824.isIdempotentElem_complex_iff`: norm homomorphism $\omega : \mathcal{A}
  \to \mathbb{Z}$, descending filtration $I_n$, non-Artinianity, and triviality of idempotents.
* `Papers.arxiv_2410_10824.isAtomicMonoid_complex`,
  `Papers.arxiv_2410_10824.exists_irreducible_prod_eq_complex`,
  `Papers.arxiv_2410_10824.exists_irreducible_not_irreducible_dirichletNormZ`,
  `Papers.arxiv_2410_10824.exists_irreducible_dirichletNormZ_eq_iff`,
  `Papers.arxiv_2410_10824.isPrime_span_singleton_of_prime_apply_ne_zero_complex`,
  `Papers.arxiv_2410_10824.isPrime_span_singleton_iff_apply_one_eq_zero_complex`,
  `Papers.arxiv_2410_10824.not_prime_dirichletNormZ_mul_of_not_isUnit`: atomicity, norms of
  irreducibles, and linear prime principal ideals.

## Source correspondence

* Source file: `saar.tex` (`arXiv:2410.10824v2`, lines 140–270 and commented lines 564–566):
  * Invertibility criterion and Lemma 2.1 (lines 140–148): `isUnit_complex_iff`,
    `unitSubmonoidComplex`, `coe_unitSubmonoidComplex_eq`, `instCommGroupUnitSubmonoidComplex`,
    `unitsComplexMulEquiv`.
  * Propositions 2.3–2.4 and prose remark (lines 154–164):
    `not_isUnit_of_isAdditive_complex`, `not_isUnit_of_isCompletelyAdditive_complex`,
    `exists_not_isUnit_and_not_isAdditive_complex`, `coe_additiveSubgroup_complex`.
  * Theorem 2.5 and Remark 2.6 (lines 166–176): `isLocalRing_complex`,
    `mem_maximalIdeal_complex_iff`, `isEssential_maximalIdeal_complex`,
    `maximalIdeal_inf_ne_bot_complex`.
  * Norm $\omega$, Proposition 2.7, Theorem 2.8, and Remark 2.9 (lines 179–224):
    `dirichletNormZ`, `dirichletNormZ_zero`, `isLeast_pos_apply_ne_zero_minSupport_complex`,
    `dirichletNormZ_one`, `dirichletNormZ_mul`, `normFiltrationIdeal`,
    `coe_normFiltrationIdeal_eq`, `normFiltrationIdeal_antitone`, `normFiltrationIdeal_succ_lt`,
    `not_isArtinianRing_complex`, `isIdempotentElem_complex_iff`.
  * Theorem 2.10 (lines 232–234): `isAtomicMonoid_complex`,
    `exists_irreducible_prod_eq_complex`.
  * Lemma 2.11 (lines 238–256):
    `exists_irreducible_not_irreducible_dirichletNormZ`,
    `not_exists_irreducible_dirichletNormZ_eq_zero`,
    `not_exists_irreducible_dirichletNormZ_eq_one`,
    `not_forall_nat_exists_irreducible_dirichletNormZ_eq`,
    `not_forall_pos_exists_irreducible_dirichletNormZ_eq`,
    `exists_irreducible_dirichletNormZ_eq_iff`.
  * Proposition 3.1 (lines 262–270):
    `totient_two_ne_zero_and_not_isPrime_span`,
    `not_forall_prime_apply_ne_zero_isPrime_span_singleton`,
    `isPrime_span_singleton_of_prime_apply_ne_zero_complex`,
    `isPrime_span_singleton_iff_apply_one_eq_zero_complex`.
  * Commented-out proposition on non-prime norm of product of non-units (lines 564–566):
    `not_prime_dirichletNormZ_mul_of_not_isUnit`,
    `not_natPrime_minSupport_mul_of_not_isUnit_complex`.

## Formalization Notes

* Lemma 2.11 (`saar.tex`, lines 238–240): statement discrepancy in the quantifier
  `"for all c ∈ ℕ, there exists an atom f ∈ A such that ω(f) = c"`. Neither $c = 0$ (which forces
  $f = 0$) nor $c = 1$ (which forces $f(1) \neq 0$, making $f$ a unit) is the norm of an
  irreducible element (`not_exists_irreducible_dirichletNormZ_eq_zero`,
  `not_exists_irreducible_dirichletNormZ_eq_one`,
  `not_forall_nat_exists_irreducible_dirichletNormZ_eq`,
  `not_forall_pos_exists_irreducible_dirichletNormZ_eq`). The exact characterization holds for
  $c \ge 2$ (`exists_irreducible_dirichletNormZ_eq_iff`), matching the paper's proof cases where
  $c$ is prime or composite.
* Proposition 3.1 (`saar.tex`, lines 262–263): statement discrepancy omitting the
  non-unit hypothesis $f(1) = 0$ in `"If p is a prime integer such that f(p) ≠ 0, then ⟨f⟩ is a
  prime ideal of A"`. Any invertible element $f \in \mathcal{A}^\times$ with $f(p) \neq 0$ — for
  example Euler's totient $\phi$ at $p = 2$, where $\phi(1) = 1$ and $\phi(2) = 1$ — generates the
  unit ideal $\langle \phi \rangle = \mathcal{A}$, which is not prime
  (`totient_two_ne_zero_and_not_isPrime_span`,
  `not_forall_prime_apply_ne_zero_isPrime_span_singleton`). Including $f(1) = 0$ yields the exact
  necessary and sufficient condition (`isPrime_span_singleton_of_prime_apply_ne_zero_complex`,
  `isPrime_span_singleton_iff_apply_one_eq_zero_complex`).
-/

public section

namespace Papers.arxiv_2410_10824

open ArithmeticFunction Finset Nat

/-! ### Group of units, additive functions, local ring structure, and essential maximal ideal -/

section UnitsAdditiveAndLocal

/-- An element `f : ArithmeticFunction ℂ` is invertible under Dirichlet convolution if and only if
`f 1 ≠ 0`. -/
theorem isUnit_complex_iff {f : ArithmeticFunction ℂ} : IsUnit f ↔ f 1 ≠ 0 :=
  isUnit_iff_apply_one_ne_zero

/-- The multiplicative submonoid `G = {f : ArithmeticFunction ℂ | f 1 ≠ 0}` of invertible complex
arithmetical functions. -/
def unitSubmonoidComplex : Submonoid (ArithmeticFunction ℂ) where
  carrier := {f | f 1 ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' {a b} ha hb := by change (a * b) 1 ≠ 0; rw [mul_apply_one]; exact mul_ne_zero ha hb

/-- Definitional unfolding of `unitSubmonoidComplex`. -/
theorem unitSubmonoidComplex_def :
    unitSubmonoidComplex =
      { carrier := {f | f 1 ≠ 0}, one_mem' := one_ne_zero,
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) 1 ≠ 0; rw [mul_apply_one]; exact mul_ne_zero ha hb } := by rfl

/-- Membership in `unitSubmonoidComplex` holds if and only if `f 1 ≠ 0`. -/
@[simp, grind =]
theorem mem_unitSubmonoidComplex_iff {f : ArithmeticFunction ℂ} :
    f ∈ unitSubmonoidComplex ↔ f 1 ≠ 0 := by rfl

/-- The underlying set of `unitSubmonoidComplex` equals `{f : ArithmeticFunction ℂ | IsUnit f}`. -/
theorem coe_unitSubmonoidComplex_eq :
    (unitSubmonoidComplex : Set (ArithmeticFunction ℂ)) = {f | IsUnit f} := by
  ext f; simp [isUnit_complex_iff]

/-- Commutative group structure on `unitSubmonoidComplex = {f : ArithmeticFunction ℂ | f 1 ≠ 0}`
under Dirichlet convolution. -/
noncomputable instance instCommGroupUnitSubmonoidComplex : CommGroup unitSubmonoidComplex where
  inv g :=
    let hg : IsUnit (g : ArithmeticFunction ℂ) :=
      isUnit_complex_iff.mpr (mem_unitSubmonoidComplex_iff.mp g.2)
    ⟨↑hg.unit⁻¹, mem_unitSubmonoidComplex_iff.mpr (isUnit_complex_iff.mp (Units.isUnit _))⟩
  inv_mul_cancel g := Subtype.ext (IsUnit.val_inv_mul _)

/-- Canonical multiplicative isomorphism between `(ArithmeticFunction ℂ)ˣ` and
`unitSubmonoidComplex`. -/
noncomputable def unitsComplexMulEquiv : (ArithmeticFunction ℂ)ˣ ≃* unitSubmonoidComplex where
  toFun u := ⟨(u : ArithmeticFunction ℂ),
    mem_unitSubmonoidComplex_iff.mpr (isUnit_complex_iff.mp u.isUnit)⟩
  invFun g := (isUnit_complex_iff.mpr (mem_unitSubmonoidComplex_iff.mp g.2)).unit
  left_inv _ := Units.ext (IsUnit.unit_spec _)
  right_inv g := Subtype.ext
    (IsUnit.unit_spec (isUnit_complex_iff.mpr (mem_unitSubmonoidComplex_iff.mp g.2)))
  map_mul' _ _ := rfl

/-- Definitional unfolding of `unitsComplexMulEquiv`. -/
theorem unitsComplexMulEquiv_def :
    unitsComplexMulEquiv =
      { toFun := fun u ↦ ⟨(u : ArithmeticFunction ℂ),
          mem_unitSubmonoidComplex_iff.mpr (isUnit_complex_iff.mp u.isUnit)⟩
        invFun := fun g ↦ (isUnit_complex_iff.mpr (mem_unitSubmonoidComplex_iff.mp g.2)).unit
        left_inv := fun _ ↦ Units.ext (IsUnit.unit_spec _)
        right_inv := fun g ↦ Subtype.ext
          (IsUnit.unit_spec (isUnit_complex_iff.mpr (mem_unitSubmonoidComplex_iff.mp g.2)))
        map_mul' := fun _ _ ↦ rfl } := by rfl

/-- Applying `unitsComplexMulEquiv` preserves the underlying arithmetical function. -/
@[simp, grind =]
theorem coe_unitsComplexMulEquiv_apply (u : (ArithmeticFunction ℂ)ˣ) :
    ((unitsComplexMulEquiv u : unitSubmonoidComplex) : ArithmeticFunction ℂ) = u := by rfl

/-- Applying `unitsComplexMulEquiv.symm` recovers a unit with the same underlying function. -/
@[simp, grind =]
theorem coe_unitsComplexMulEquiv_symm_apply (g : unitSubmonoidComplex) :
    ((unitsComplexMulEquiv.symm g : (ArithmeticFunction ℂ)ˣ) : ArithmeticFunction ℂ) = g :=
  IsUnit.unit_spec (isUnit_complex_iff.mpr (mem_unitSubmonoidComplex_iff.mp g.2))

/-- Every additive complex arithmetical function is non-invertible in `ArithmeticFunction ℂ`. -/
theorem not_isUnit_of_isAdditive_complex {f : ArithmeticFunction ℂ} (hf : f.IsAdditive) :
    ¬ IsUnit f :=
  hf.not_isUnit

/-- Every completely additive complex arithmetical function is non-invertible in
`ArithmeticFunction ℂ`. -/
theorem not_isUnit_of_isCompletelyAdditive_complex {f : ArithmeticFunction ℂ}
    (hf : f.IsCompletelyAdditive) : ¬ IsUnit f :=
  hf.not_isUnit

/-- Non-invertible complex arithmetical functions need not be additive or completely additive
(witnessed by `vonMangoldtComplex`). -/
theorem exists_not_isUnit_and_not_isAdditive_complex :
    ∃ f : ArithmeticFunction ℂ, ¬ IsUnit f ∧ ¬ f.IsAdditive ∧ ¬ f.IsCompletelyAdditive :=
  ⟨vonMangoldtComplex, not_isUnit_vonMangoldtComplex, not_isAdditive_vonMangoldtComplex,
    not_isCompletelyAdditive_vonMangoldtComplex⟩

/-- The additive subgroup `additiveSubgroup ℂ` has carrier `{f | f.IsAdditive}` (forming an
abelian group under pointwise addition). -/
theorem coe_additiveSubgroup_complex :
    (additiveSubgroup ℂ : Set (ArithmeticFunction ℂ)) = {f | f.IsAdditive} := by
  ext f; simp

/-- The ring `ArithmeticFunction ℂ` of complex arithmetical functions is a local ring. -/
theorem isLocalRing_complex : IsLocalRing (ArithmeticFunction ℂ) := inferInstance

/-- An element `f : ArithmeticFunction ℂ` belongs to the unique maximal ideal of
`ArithmeticFunction ℂ` if and only if `f 1 = 0`. -/
theorem mem_maximalIdeal_complex_iff {f : ArithmeticFunction ℂ} :
    f ∈ IsLocalRing.maximalIdeal (ArithmeticFunction ℂ) ↔ f 1 = 0 :=
  mem_maximalIdeal_iff_apply_one_eq_zero

/-- The unique maximal ideal of `ArithmeticFunction ℂ` is an essential ideal. -/
theorem isEssential_maximalIdeal_complex :
    TauCeti.IsEssential (IsLocalRing.maximalIdeal (ArithmeticFunction ℂ)) :=
  isEssential_maximalIdeal

/-- For every nonzero ideal `J` of `ArithmeticFunction ℂ`, the intersection
`maximalIdeal (ArithmeticFunction ℂ) ⊓ J` is nonzero. -/
theorem maximalIdeal_inf_ne_bot_complex {J : Ideal (ArithmeticFunction ℂ)} (hJ : J ≠ ⊥) :
    IsLocalRing.maximalIdeal (ArithmeticFunction ℂ) ⊓ J ≠ ⊥ := fun hbot ↦
  hJ (TauCeti.isEssential_iff.mp isEssential_maximalIdeal_complex J hbot)

end UnitsAdditiveAndLocal

/-! ### Integer-valued norm, descending filtration ideals, non-Artinianity, and idempotents -/

section NormFiltrationAndIdempotents

/-- The integer-valued minimum-support norm `ω : ArithmeticFunction ℂ →*₀ ℤ`, sending `0 ↦ 0` and
each `f ≠ 0` to the least positive integer `n` (viewed in `ℤ`) with `f n ≠ 0`. -/
noncomputable def dirichletNormZ : ArithmeticFunction ℂ →*₀ ℤ where
  toFun f := (f.minSupport : ℤ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by simp

/-- Definitional unfolding of `dirichletNormZ`. -/
theorem dirichletNormZ_def :
    dirichletNormZ =
      { toFun := fun f ↦ (f.minSupport : ℤ), map_zero' := by simp,
        map_one' := by simp, map_mul' := fun f g ↦ by simp } := by rfl

/-- Evaluating `dirichletNormZ` on `f` returns `(f.minSupport : ℤ)`. -/
@[simp, grind =]
theorem dirichletNormZ_apply (f : ArithmeticFunction ℂ) :
    dirichletNormZ f = (f.minSupport : ℤ) := by rfl

/-- At `0`, `dirichletNormZ 0 = 0`. -/
theorem dirichletNormZ_zero : dirichletNormZ 0 = 0 := _root_.map_zero dirichletNormZ

/-- For any nonzero `f : ArithmeticFunction ℂ`, `f.minSupport` is the least positive integer `n`
satisfying `f n ≠ 0` (whose integer cast is `dirichletNormZ f`). -/
theorem isLeast_pos_apply_ne_zero_minSupport_complex {f : ArithmeticFunction ℂ} (hf : f ≠ 0) :
    IsLeast {n : ℕ | 0 < n ∧ f n ≠ 0} f.minSupport :=
  ⟨⟨minSupport_pos_iff.mpr hf, apply_minSupport_ne_zero hf⟩,
    fun _ ⟨_, hfn⟩ ↦ minSupport_le_of_apply_ne_zero hfn⟩

/-- At the Dirichlet identity `1`, `dirichletNormZ 1 = 1`. -/
theorem dirichletNormZ_one : dirichletNormZ 1 = 1 := map_one dirichletNormZ

/-- The norm `dirichletNormZ` preserves Dirichlet convolution:
`dirichletNormZ (f * g) = dirichletNormZ f * dirichletNormZ g`. -/
theorem dirichletNormZ_mul (f g : ArithmeticFunction ℂ) :
    dirichletNormZ (f * g) = dirichletNormZ f * dirichletNormZ g :=
  map_mul dirichletNormZ f g

/-- The `n`-th norm filtration ideal `I_n` of `ArithmeticFunction ℂ`, equal to
`minSupportIdeal ℂ n`. -/
def normFiltrationIdeal (n : ℕ) : Ideal (ArithmeticFunction ℂ) := minSupportIdeal ℂ n

/-- Definitional unfolding of `normFiltrationIdeal`. -/
theorem normFiltrationIdeal_def (n : ℕ) : normFiltrationIdeal n = minSupportIdeal ℂ n := by rfl

/-- Membership in `normFiltrationIdeal n` holds iff `f k = 0` for all `k < n`. -/
@[simp, grind =]
theorem mem_normFiltrationIdeal_iff {n : ℕ} {f : ArithmeticFunction ℂ} :
    f ∈ normFiltrationIdeal n ↔ ∀ k < n, f k = 0 := by
  rw [normFiltrationIdeal_def, mem_minSupportIdeal_iff]

/-- For every `n : ℕ`, the underlying set of `normFiltrationIdeal n` equals
`{f : ArithmeticFunction ℂ | (n : ℤ) ≤ dirichletNormZ f} ∪ {0}`. -/
theorem coe_normFiltrationIdeal_eq (n : ℕ) :
    (normFiltrationIdeal n : Set (ArithmeticFunction ℂ)) =
      {f : ArithmeticFunction ℂ | (n : ℤ) ≤ dirichletNormZ f} ∪ {0} := by
  rw [normFiltrationIdeal_def, coe_minSupportIdeal_eq]
  simp

/-- The family `n ↦ normFiltrationIdeal n` is antitone on `ℕ`. -/
theorem normFiltrationIdeal_antitone : Antitone normFiltrationIdeal :=
  minSupportIdeal_antitone

/-- For every `n ≥ 1`, `normFiltrationIdeal (n + 1) < normFiltrationIdeal n` (giving the infinite
strictly descending chain `I_1 ⊃ I_2 ⊃ I_3 ⊃ ⋯`). -/
theorem normFiltrationIdeal_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    normFiltrationIdeal (n + 1) < normFiltrationIdeal n :=
  minSupportIdeal_lt_of_lt hn (Nat.lt_succ_self n)

/-- The ring `ArithmeticFunction ℂ` is not Artinian. -/
theorem not_isArtinianRing_complex : ¬ IsArtinianRing (ArithmeticFunction ℂ) :=
  not_isArtinianRing ℂ

/-- An element `f : ArithmeticFunction ℂ` is idempotent under Dirichlet convolution if and only if
`f = 0` or `f = 1`. -/
theorem isIdempotentElem_complex_iff {f : ArithmeticFunction ℂ} :
    IsIdempotentElem f ↔ f = 0 ∨ f = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul : f * (f - 1) = 0 := by rw [mul_sub, mul_one, h.eq, sub_self]
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp [IsIdempotentElem]

end NormFiltrationAndIdempotents

/-! ### Atomicity, norms of irreducibles, and principal prime ideals at primes -/

section AtomicityAndPrimeIdeals

/-- The integral domain `ArithmeticFunction ℂ` is an atomic monoid (`IsAtomicMonoid`). -/
theorem isAtomicMonoid_complex : IsAtomicMonoid (ArithmeticFunction ℂ) := inferInstance

/-- Every nonzero non-unit `f : ArithmeticFunction ℂ` can be written as the product of a nonempty
multiset of irreducible elements of `ArithmeticFunction ℂ`. -/
theorem exists_irreducible_prod_eq_complex {f : ArithmeticFunction ℂ}
    (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) :
    ∃ L : Multiset (ArithmeticFunction ℂ), L ≠ 0 ∧ (∀ g ∈ L, Irreducible g) ∧ L.prod = f :=
  exists_irreducible_prod_eq hf0 hfu

/-- Irreducibility is not preserved by `dirichletNormZ`: there exists an irreducible element
`f : ArithmeticFunction ℂ` whose norm `dirichletNormZ f ∈ ℤ` is not irreducible in `ℤ`. -/
theorem exists_irreducible_not_irreducible_dirichletNormZ :
    ∃ f : ArithmeticFunction ℂ, Irreducible f ∧ ¬ Irreducible (dirichletNormZ f) := by
  let f : ArithmeticFunction ℂ := single 4 1 + single 5 1
  have hmin : f.minSupport = 4 := by
    rw [minSupport_eq_iff (by decide : (4 : ℕ) ≠ 0)]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simp [f, single_apply_of_ne (by decide : (4 : ℕ) ≠ 5)]
    · rw [add_apply, single_apply_of_ne hk.ne, single_apply_of_ne (by omega), add_zero]
  have hf_irr : Irreducible f := by
    refine irreducible_of_minSupport_and_succ_ne_zero (by decide : 2 ≤ 4) hmin ?_
    simp [f, single_apply_of_ne (by decide : (5 : ℕ) ≠ 4)]
  refine ⟨f, hf_irr, ?_⟩
  rw [dirichletNormZ_apply, hmin]
  intro h4
  rcases h4.isUnit_or_isUnit (show (4 : ℤ) = 2 * 2 by rfl) with h2 | h2 <;>
    exact absurd (Int.isUnit_iff.mp h2) (by decide)

/-- No irreducible element of `ArithmeticFunction ℂ` has `dirichletNormZ f = 0`. -/
theorem not_exists_irreducible_dirichletNormZ_eq_zero :
    ¬ ∃ f : ArithmeticFunction ℂ, Irreducible f ∧ dirichletNormZ f = 0 := by
  rintro ⟨f, hf, h0⟩
  simp only [dirichletNormZ_apply, Nat.cast_eq_zero, minSupport_eq_zero_iff] at h0
  exact not_irreducible_zero (h0 ▸ hf)

/-- No irreducible element of `ArithmeticFunction ℂ` has `dirichletNormZ f = 1`. -/
theorem not_exists_irreducible_dirichletNormZ_eq_one :
    ¬ ∃ f : ArithmeticFunction ℂ, Irreducible f ∧ dirichletNormZ f = 1 := by
  rintro ⟨f, hf, h1⟩
  have hf1 : f.minSupport ≤ 1 := by
    rw [dirichletNormZ_apply] at h1
    have : f.minSupport = 1 := by exact_mod_cast h1
    omega
  exact not_irreducible_of_minSupport_le_one hf1 hf

/-- Not every natural number `c : ℕ` is realized as `dirichletNormZ f` for an irreducible
`f : ArithmeticFunction ℂ` (fails at `c = 0` and `c = 1`). -/
theorem not_forall_nat_exists_irreducible_dirichletNormZ_eq :
    ¬ ∀ c : ℕ, ∃ f : ArithmeticFunction ℂ, Irreducible f ∧ dirichletNormZ f = c :=
  fun h ↦ not_exists_irreducible_dirichletNormZ_eq_zero (by simpa using h 0)

/-- Not every positive integer `c > 0` is realized as `dirichletNormZ f` for an irreducible
`f : ArithmeticFunction ℂ` (fails at `c = 1`). -/
theorem not_forall_pos_exists_irreducible_dirichletNormZ_eq :
    ¬ ∀ c : ℕ, 0 < c → ∃ f : ArithmeticFunction ℂ, Irreducible f ∧ dirichletNormZ f = c :=
  fun h ↦ not_exists_irreducible_dirichletNormZ_eq_one (by simpa using h 1 Nat.one_pos)

/-- For `c : ℕ`, there exists an irreducible `f : ArithmeticFunction ℂ` with
`dirichletNormZ f = c` if and only if `2 ≤ c`. -/
theorem exists_irreducible_dirichletNormZ_eq_iff {c : ℕ} :
    (∃ f : ArithmeticFunction ℂ, Irreducible f ∧ dirichletNormZ f = c) ↔ 2 ≤ c := by
  simp_rw [dirichletNormZ_apply, Nat.cast_inj]
  exact exists_irreducible_minSupport_eq_iff ℂ

/-- Euler's totient `(totient : ArithmeticFunction ℂ)` takes a nonzero value at the prime `2`, yet
its principal ideal `Ideal.span {totient}` equals `⊤` and is not prime. -/
theorem totient_two_ne_zero_and_not_isPrime_span :
    Nat.Prime 2 ∧ (ArithmeticFunction.totient : ArithmeticFunction ℂ) 2 ≠ 0 ∧
      ¬ (Ideal.span {(ArithmeticFunction.totient : ArithmeticFunction ℂ)}).IsPrime := by
  refine ⟨Nat.prime_two, by simp [Nat.totient_prime Nat.prime_two], fun hP ↦ ?_⟩
  exact hP.ne_top (Ideal.span_singleton_eq_top.mpr isUnit_totient_complex)

/-- Nonvanishing at a prime `f p ≠ 0` alone (without `f 1 = 0`) does not imply that
`Ideal.span {f}` is a prime ideal of `ArithmeticFunction ℂ`. -/
theorem not_forall_prime_apply_ne_zero_isPrime_span_singleton :
    ¬ ∀ (p : ℕ) (f : ArithmeticFunction ℂ), p.Prime → f p ≠ 0 → (Ideal.span {f}).IsPrime := by
  intro h
  obtain ⟨hp, hφ2, hnP⟩ := totient_two_ne_zero_and_not_isPrime_span
  exact hnP (h 2 (ArithmeticFunction.totient : ArithmeticFunction ℂ) hp hφ2)

/-- If `p` is prime, `f 1 = 0`, and `f p ≠ 0`, then `Ideal.span {f}` is a prime ideal of
`ArithmeticFunction ℂ`. -/
theorem isPrime_span_singleton_of_prime_apply_ne_zero_complex {f : ArithmeticFunction ℂ} {p : ℕ}
    (hp : p.Prime) (hf1 : f 1 = 0) (hfp : f p ≠ 0) :
    (Ideal.span {f}).IsPrime :=
  isPrime_span_singleton_of_prime_apply_ne_zero hp hf1 hfp

/-- For any prime `p` and any `f : ArithmeticFunction ℂ` with `f p ≠ 0`, `Ideal.span {f}` is a
prime ideal of `ArithmeticFunction ℂ` if and only if `f 1 = 0`. -/
theorem isPrime_span_singleton_iff_apply_one_eq_zero_complex {f : ArithmeticFunction ℂ} {p : ℕ}
    (hp : p.Prime) (hfp : f p ≠ 0) :
    (Ideal.span {f}).IsPrime ↔ f 1 = 0 :=
  isPrime_span_singleton_iff_apply_one_eq_zero_of_prime_apply_ne_zero hp hfp

/-- If `f` and `g` are non-invertible elements of `ArithmeticFunction ℂ`, then
`dirichletNormZ (f * g)` is not a prime element of `ℤ`. -/
theorem not_prime_dirichletNormZ_mul_of_not_isUnit {f g : ArithmeticFunction ℂ}
    (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) : ¬ _root_.Prime (dirichletNormZ (f * g)) := by
  rw [dirichletNormZ_apply, ← Nat.prime_iff_prime_int]
  exact not_prime_minSupport_mul_of_not_isUnit hf hg

/-- If `f` and `g` are non-invertible elements of `ArithmeticFunction ℂ`, then
`(f * g).minSupport` is not a prime natural number. -/
theorem not_natPrime_minSupport_mul_of_not_isUnit_complex {f g : ArithmeticFunction ℂ}
    (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) : ¬ (f * g).minSupport.Prime :=
  not_prime_minSupport_mul_of_not_isUnit hf hg

end AtomicityAndPrimeIdeals

end Papers.arxiv_2410_10824

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CoprimeNormal
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Minpoly.Field

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.FieldTheory.Finite.SepClosedSubfield

/-!
# Primitive Elements, Frobenius-Invariant Sets, Slices, and Normal Elements

This module formalizes the foundational field-theoretic subsets from Sections 1, 2, and 4 of
Kölsch, Krompholz, and Kyureghyan (*Factorization and irreducibility of composed products*,
`arXiv:2402.14613v1`).

## Main declarations

- `Papers.arxiv_2402_14613.primitiveElements`: the set $\mathcal{F}_q(m) \subseteq K$ of elements
  generating the degree-$m$ Frobenius-power subfield over $F$, with characterizations via simple
  field adjunction (`mem_primitiveElements_iff_adjoin_eq`) and minimal-polynomial degree
  (`mem_primitiveElements_iff_natDegree_minpoly`), plus nonemptiness (`primitiveElements_nonempty`).
- `Papers.arxiv_2402_14613.IsFrobeniusInvariant`, `subfieldSlice`, `primitiveSlice`:
  Frobenius-invariant subsets $\mathcal{A} \subseteq K$, subfield slices $\mathcal{A}_m$,
  primitive slices $\mathcal{A}^{\mathrm{p}}_m$, and the slice intersection law
  `subfieldSlice_inter` ($\mathcal{A}_m \cap \mathcal{A}_n = \mathcal{A}_{\gcd(m, n)}$).
- `Papers.arxiv_2402_14613.normalElements`: the set $\mathcal{N}_q(m) \subseteq K$ of normal
  elements over $F$ in the degree-$m$ Frobenius-power subfield, with
  `normalElements_subset_primitiveElements`, `normalElements_nonempty`, and
  `isFrobeniusInvariant_normalElements`.

## Source correspondence

- `conjugate-cancellation.tex` lines 86–102: $\mathcal{F}_q(n)$.
- `conjugate-cancellation.tex` lines 132–144: Frobenius-invariant sets $\mathcal{A}, \mathcal{B}$,
  slices $\mathcal{A}_m$ and $\mathcal{A}^{\mathrm{p}}_m$, and intersection law
  $\mathcal{A}_m \cap \mathcal{A}_n = \mathcal{A}_{\gcd(m, n)}$.
- `conjugate-cancellation.tex` lines 793–796: normal element locus $\mathcal{N}_q(m)$,
  $\mathcal{N}_q(m) \neq \emptyset$, Frobenius invariance, and
  $\mathcal{N}_q(m) \subseteq \mathcal{F}_q(m)$.

## Formalization Notes

None in this module.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### Primitive Elements, Frobenius-Invariant Sets, Slices, and Normal Elements -/

section PrimitiveAndNormal

/-- The set $\mathcal{F}_q(m)$ of primitive elements of degree `m` over a finite field `F` inside
`K`: elements `α : K` lying in `IntermediateField.frobeniusPow F K m` and generating it over `F`. -/
noncomputable def primitiveElements (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) : Set K :=
  {α : K | α ∈ IntermediateField.frobeniusPow F K m ∧
    IntermediateField.adjoin F {α} = IntermediateField.frobeniusPow F K m}

/-- Definitional unfolding of `primitiveElements`. -/
theorem primitiveElements_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) :
    primitiveElements F K m =
      {α : K | α ∈ IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F {α} = IntermediateField.frobeniusPow F K m} := by
  rfl

@[simp, grind =]
theorem mem_primitiveElements {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {m : ℕ} {α : K} :
    α ∈ primitiveElements F K m ↔
      α ∈ IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F {α} = IntermediateField.frobeniusPow F K m := by
  rfl

private lemma frobeniusPow_eq_fixedField_zpowers_alg
    (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (m : ℕ) :
    IntermediateField.frobeniusPow F K m =
      IntermediateField.fixedField
        (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ m)) := by
  ext x
  rw [IntermediateField.mem_frobeniusPow, IntermediateField.mem_fixedField_zpowers_iff,
    AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card]

private lemma not_finite_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] : ¬ Finite K := by
  intro hfin
  classical
  let instK : Fintype K := Fintype.ofFinite K
  let P : K[X] := 1 + ∏ a : K, (Polynomial.X - Polynomial.C a)
  have hdeg_prod : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_prod _ _ fun a _ ↦ (Polynomial.monic_X_sub_C a).ne_zero]
    simp
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have hdeg : P.degree ≠ 0 := by
    have hnat : P.natDegree = Fintype.card K := by
      dsimp [P]
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_prod
      · rw [Polynomial.natDegree_one, hdeg_prod]
        exact hpos
    have hP0 : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hnat
      exact hpos.ne hnat
    rw [Polynomial.degree_eq_natDegree hP0, hnat]
    exact_mod_cast hpos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod] at hr
  have hprod0 : (∏ x : K, (Polynomial.X - Polynomial.C x).eval r) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simp
  rw [hprod0, add_zero] at hr
  exact one_ne_zero hr

private lemma finiteDimensional_of_finite_type (F E : Type*) [Field F] [AddCommGroup E]
    [Module F E] [Finite E] : FiniteDimensional F E := by
  let _ : Fintype E := Fintype.ofFinite E
  exact ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩

/-- In an algebraic extension `K / F` with `K` algebraically closed and `F` finite, the `m`-th
Frobenius-power intermediate field has degree `m` over `F` for every `0 < m`. -/
theorem finrank_frobeniusPow_eq {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    Module.finrank F ↥(IntermediateField.frobeniusPow F K m) = m := by
  let instF : Fintype F := Fintype.ofFinite F
  rw [frobeniusPow_eq_fixedField_zpowers_alg F K m]
  exact TauCeti.finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F K hm.ne'

/-- In an algebraic extension `K / F` with `K` algebraically closed and `F` finite, the `m`-th
Frobenius-power intermediate field is finite-dimensional over `F` for every `0 < m`. -/
theorem finiteDimensional_frobeniusPow_of_pos
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    FiniteDimensional F ↥(IntermediateField.frobeniusPow F K m) := by
  have hpos : 0 < Module.finrank F ↥(IntermediateField.frobeniusPow F K m) := by
    rw [finrank_frobeniusPow_eq hm]
    exact hm
  exact Module.finite_of_finrank_pos hpos

/-- Monotonicity of `Module.finrank` along inclusions of intermediate fields when the ambient
intermediate field is finite-dimensional over `F`. -/
theorem finrank_le_of_intermediateField_le {F K : Type*} [Field F] [Field K] [Algebra F K]
    {E₁ E₂ : IntermediateField F K} [FiniteDimensional F E₂] (hle : E₁ ≤ E₂) :
    Module.finrank F E₁ ≤ Module.finrank F E₂ := by
  have hmod : Module.Finite F ↥E₂.toSubalgebra.toSubmodule := ‹FiniteDimensional F E₂›
  exact Submodule.finrank_mono (show E₁.toSubalgebra.toSubmodule ≤ E₂.toSubalgebra.toSubmodule
    from hle)

/-- Membership in `primitiveElements F K m` holds iff `F⟮α⟯ = frobeniusPow F K m`. -/
theorem mem_primitiveElements_iff_adjoin_eq {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (m : ℕ) (α : K) :
    α ∈ primitiveElements F K m ↔
      IntermediateField.adjoin F {α} = IntermediateField.frobeniusPow F K m := by
  rw [mem_primitiveElements]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [← h]
  exact IntermediateField.mem_adjoin_simple_self F α

/-- In an algebraic extension `K / F` with `K` algebraically closed and `F` finite,
`α ∈ primitiveElements F K m` if and only if `(minpoly F α).natDegree = m`. -/
theorem mem_primitiveElements_iff_natDegree_minpoly {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] (m : ℕ) (α : K) :
    α ∈ primitiveElements F K m ↔ (minpoly F α).natDegree = m := by
  have hint : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  have hdeg_pos : 0 < (minpoly F α).natDegree := minpoly.natDegree_pos hint
  constructor
  · rw [mem_primitiveElements]
    rintro ⟨_, hadj⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [IntermediateField.frobeniusPow_zero] at hadj
      have hfd : FiniteDimensional F ↥(IntermediateField.adjoin F ({α} : Set K)) :=
        IntermediateField.adjoin.finiteDimensional hint
      have hfin_adj : Finite ↥(IntermediateField.adjoin F ({α} : Set K)) :=
        Module.finite_of_finite F
      have hfin_top : Finite ↥(⊤ : IntermediateField F K) := hadj ▸ hfin_adj
      have hfin_K : Finite K :=
        Finite.of_equiv _ (IntermediateField.topEquiv (F := F) (E := K)).toEquiv
      exact False.elim (not_finite_of_isAlgClosed K hfin_K)
    · rw [← IntermediateField.adjoin.finrank hint, hadj, finrank_frobeniusPow_eq hm]
  · intro hdeg
    rw [mem_primitiveElements]
    have hm : 0 < m := hdeg ▸ hdeg_pos
    let instF : Fintype F := Fintype.ofFinite F
    have hpow : α ^ Nat.card F ^ m = α := by
      rw [← hdeg, Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hint
    have hmem : α ∈ IntermediateField.frobeniusPow F K m :=
      IntermediateField.mem_frobeniusPow.mpr hpow
    have hle : IntermediateField.adjoin F {α} ≤ IntermediateField.frobeniusPow F K m :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    have hfd : FiniteDimensional F ↥(IntermediateField.frobeniusPow F K m) :=
      finiteDimensional_frobeniusPow_of_pos F K hm
    have heq : IntermediateField.adjoin F {α} = IntermediateField.frobeniusPow F K m := by
      apply IntermediateField.eq_of_le_of_finrank_eq hle
      rw [IntermediateField.adjoin.finrank hint, finrank_frobeniusPow_eq hm, hdeg]
    exact ⟨hmem, heq⟩

/-- A subset `A : Set K` is Frobenius-invariant with respect to `F` if raising elements of
`A` to the `Nat.card F`-th power stays inside `A`. -/
def IsFrobeniusInvariant (F K : Type*) [Field K] (A : Set K) : Prop :=
  ∀ ⦃α : K⦄, α ∈ A → α ^ Nat.card F ∈ A

/-- Definitional unfolding of `IsFrobeniusInvariant`. -/
theorem isFrobeniusInvariant_def (F K : Type*) [Field K] (A : Set K) :
    IsFrobeniusInvariant F K A = (∀ ⦃α : K⦄, α ∈ A → α ^ Nat.card F ∈ A) := by
  rfl

@[simp, grind =]
theorem isFrobeniusInvariant_iff {F K : Type*} [Field K] {A : Set K} :
    IsFrobeniusInvariant F K A ↔ ∀ ⦃α : K⦄, α ∈ A → α ^ Nat.card F ∈ A := by
  rfl

/-- Iterated `Nat.card F`-powers preserve membership in a Frobenius-invariant set. -/
theorem IsFrobeniusInvariant.pow_natCard_pow {F K : Type*} [Field K]
    {A : Set K} (hA : IsFrobeniusInvariant F K A) {α : K} (hα : α ∈ A) (k : ℕ) :
    α ^ Nat.card F ^ k ∈ A := by
  induction k with
  | zero => simpa using hα
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact hA ih

/-- The subfield slice $\mathcal{A}_m = \mathcal{A} \cap \mathbb{F}_{q^m}$. -/
noncomputable def subfieldSlice (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A : Set K) (m : ℕ) : Set K :=
  A ∩ IntermediateField.frobeniusPow F K m

/-- Definitional unfolding of `subfieldSlice`. -/
theorem subfieldSlice_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A : Set K) (m : ℕ) :
    subfieldSlice F K A m = A ∩ IntermediateField.frobeniusPow F K m := by
  rfl

@[simp, grind =]
theorem mem_subfieldSlice {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A : Set K} {m : ℕ} {α : K} :
    α ∈ subfieldSlice F K A m ↔ α ∈ A ∧ α ∈ IntermediateField.frobeniusPow F K m := by
  rfl

/-- The primitive slice $\mathcal{A}^{\mathrm{p}}_m = \mathcal{A} \cap \mathcal{F}_q(m)$. -/
noncomputable def primitiveSlice (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A : Set K) (m : ℕ) : Set K :=
  A ∩ primitiveElements F K m

/-- Definitional unfolding of `primitiveSlice`. -/
theorem primitiveSlice_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A : Set K) (m : ℕ) :
    primitiveSlice F K A m = A ∩ primitiveElements F K m := by
  rfl

@[simp, grind =]
theorem mem_primitiveSlice {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A : Set K} {m : ℕ} {α : K} :
    α ∈ primitiveSlice F K A m ↔ α ∈ A ∧ α ∈ primitiveElements F K m := by
  rfl

/-- Every element in `primitiveSlice F K A m` lies in `subfieldSlice F K A m`. -/
theorem primitiveSlice_subset_subfieldSlice (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] (A : Set K) (m : ℕ) :
    primitiveSlice F K A m ⊆ subfieldSlice F K A m :=
  fun _ h ↦ mem_subfieldSlice.mpr ⟨(mem_primitiveSlice.mp h).1, (mem_primitiveSlice.mp h).2.1⟩

private lemma pow_pow_mul_eq_self {K : Type*} [Field K] {x : K} {q d : ℕ}
    (hx : x ^ q ^ d = x) (k : ℕ) :
    x ^ q ^ (d * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

/-- Intersection of the Frobenius-power subfields of degrees `m` and `n` equals the Frobenius-power
subfield of degree `Nat.gcd m n`. -/
theorem frobeniusPow_inf_eq_gcd (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (m n : ℕ) :
    IntermediateField.frobeniusPow F K m ⊓ IntermediateField.frobeniusPow F K n =
      IntermediateField.frobeniusPow F K (Nat.gcd m n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply le_antisymm
  · intro x hx
    rcases IntermediateField.mem_inf.mp hx with ⟨hxm, hxn⟩
    rw [IntermediateField.mem_frobeniusPow] at hxm hxn ⊢
    set g := Nat.gcd m n
    let k : ℕ := Int.natAbs (Nat.gcdA m n) + Int.natAbs (Nat.gcdB m n) + 1
    let aInt : ℤ := Nat.gcdA m n + (k : ℤ) * n
    let bInt : ℤ := (k : ℤ) * m - Nat.gcdB m n
    have ha_nonneg : 0 ≤ aInt := by
      have h1 : -((Int.natAbs (Nat.gcdA m n) : ℕ) : ℤ) ≤ Nat.gcdA m n :=
        neg_le_of_abs_le (by simp)
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      have hk : (k : ℤ) ≤ (k : ℤ) * n := le_mul_of_one_le_right (Int.natCast_nonneg k) hn1
      dsimp [aInt, k] at *
      linarith
    have hb_nonneg : 0 ≤ bInt := by
      have h2 : Nat.gcdB m n ≤ ((Int.natAbs (Nat.gcdB m n) : ℕ) : ℤ) := Int.le_natAbs
      have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
      have hk : (k : ℤ) ≤ (k : ℤ) * m := le_mul_of_one_le_right (Int.natCast_nonneg k) hm1
      dsimp [bInt, k] at *
      linarith
    have hab_int : aInt * m = (g : ℤ) + bInt * n := by
      have hbez : (g : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n := Nat.gcd_eq_gcd_ab m n
      dsimp [aInt, bInt]
      linarith
    have hab : aInt.toNat * m = g + bInt.toNat * n := by
      have ha_eq : (aInt.toNat : ℤ) = aInt := Int.toNat_of_nonneg ha_nonneg
      have hb_eq : (bInt.toNat : ℤ) = bInt := Int.toNat_of_nonneg hb_nonneg
      have hab_cast : ((aInt.toNat * m : ℕ) : ℤ) = ((g + bInt.toNat * n : ℕ) : ℤ) := by
        push_cast
        rw [ha_eq, hb_eq]
        exact hab_int
      exact Int.ofNat.inj hab_cast
    calc
      x ^ Nat.card F ^ g
        = (x ^ Nat.card F ^ (n * bInt.toNat)) ^ Nat.card F ^ g := by
          rw [pow_pow_mul_eq_self hxn bInt.toNat]
      _ = x ^ Nat.card F ^ (g + bInt.toNat * n) := by
          rw [← pow_mul, ← pow_add, add_comm, mul_comm bInt.toNat n]
      _ = x ^ Nat.card F ^ (m * aInt.toNat) := by rw [← hab, mul_comm]
      _ = x := pow_pow_mul_eq_self hxm aInt.toNat
  · exact le_inf
      (IntermediateField.frobeniusPow_le_of_dvd (Nat.gcd_dvd_left m n))
      (IntermediateField.frobeniusPow_le_of_dvd (Nat.gcd_dvd_right m n))

/-- Intersecting subfield slices of degrees `m` and `n` yields the subfield slice of degree
`Nat.gcd m n`. -/
theorem subfieldSlice_inter (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A : Set K) (m n : ℕ) :
    subfieldSlice F K A m ∩ subfieldSlice F K A n = subfieldSlice F K A (Nat.gcd m n) := by
  ext x
  simp only [Set.mem_inter_iff, mem_subfieldSlice]
  have hinf : x ∈ IntermediateField.frobeniusPow F K m ∧
      x ∈ IntermediateField.frobeniusPow F K n ↔
      x ∈ IntermediateField.frobeniusPow F K (Nat.gcd m n) := by
    rw [← IntermediateField.mem_inf, frobeniusPow_inf_eq_gcd]
  tauto

/-- Every `IntermediateField.frobeniusPow F K m` is Frobenius-invariant. -/
theorem isFrobeniusInvariant_frobeniusPow (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] (m : ℕ) :
    IsFrobeniusInvariant F K (IntermediateField.frobeniusPow F K m : Set K) := by
  intro α hα
  exact SetLike.mem_coe.mpr (pow_mem (SetLike.mem_coe.mp hα) (Nat.card F))

/-- `Set.univ` is Frobenius-invariant. -/
theorem isFrobeniusInvariant_univ (F K : Type*) [Field K] :
    IsFrobeniusInvariant F K Set.univ :=
  fun _ _ ↦ Set.mem_univ _

private lemma adjoin_pow_natCard_eq_of_pow_eq {F K : Type*} [Field F] [Field K]
    [Algebra F K] {α : K} {d : ℕ} (hd : 0 < d) (hfix : α ^ Nat.card F ^ d = α) :
    IntermediateField.adjoin F {α ^ Nat.card F} = IntermediateField.adjoin F {α} := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F α) (Nat.card F)
  · refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    have hpow : α = (α ^ Nat.card F) ^ Nat.card F ^ (d - 1) := by
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hd, hfix]
    have hmem : (α ^ Nat.card F) ^ Nat.card F ^ (d - 1) ∈
        IntermediateField.adjoin F {α ^ Nat.card F} :=
      pow_mem
        (IntermediateField.mem_adjoin_simple_self F (α ^ Nat.card F)) (Nat.card F ^ (d - 1))
    rwa [← hpow] at hmem

/-- For `0 < m`, `primitiveElements F K m` is Frobenius-invariant. -/
theorem isFrobeniusInvariant_primitiveElements_of_pos (F K : Type*) [Field F] [Finite F]
    [Field K] [Algebra F K] {m : ℕ} (hm : 0 < m) :
    IsFrobeniusInvariant F K (primitiveElements F K m) := by
  intro α hα
  rw [mem_primitiveElements] at hα ⊢
  refine ⟨pow_mem hα.1 (Nat.card F), ?_⟩
  have hfix : α ^ Nat.card F ^ m = α := IntermediateField.mem_frobeniusPow.mp hα.1
  rw [adjoin_pow_natCard_eq_of_pow_eq hm hfix, hα.2]

/-- In an algebraic extension `K / F`, `primitiveElements F K m` is Frobenius-invariant for all
`m : ℕ`. -/
theorem isFrobeniusInvariant_primitiveElements (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (m : ℕ) :
    IsFrobeniusInvariant F K (primitiveElements F K m) := by
  intro α hα
  rw [mem_primitiveElements] at hα ⊢
  refine ⟨pow_mem hα.1 (Nat.card F), ?_⟩
  have hint : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  let instF : Fintype F := Fintype.ofFinite F
  have hfix : α ^ Nat.card F ^ (minpoly F α).natDegree = α := by
    rw [Nat.card_eq_fintype_card]
    exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hint
  rw [adjoin_pow_natCard_eq_of_pow_eq (minpoly.natDegree_pos hint) hfix, hα.2]

/-- If `A` is Frobenius-invariant in an algebraic extension `K / F`, then `primitiveSlice F K A m`
is also Frobenius-invariant. -/
theorem IsFrobeniusInvariant.primitiveSlice {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {A : Set K} (hA : IsFrobeniusInvariant F K A)
    (m : ℕ) :
    IsFrobeniusInvariant F K (primitiveSlice F K A m) :=
  fun _ hα ↦ mem_primitiveSlice.mpr
    ⟨hA (mem_primitiveSlice.mp hα).1,
      isFrobeniusInvariant_primitiveElements F K m (mem_primitiveSlice.mp hα).2⟩

/-- The set $\mathcal{N}_q(m)$ of normal elements of degree `m` over a finite field `F` inside `K`:
elements `α ∈ IntermediateField.frobeniusPow F K m` that are normal over `F` in that subfield. -/
noncomputable def normalElements (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) : Set K :=
  {α : K | ∃ hα : α ∈ IntermediateField.frobeniusPow F K m,
    ∀ [Fintype F],
      FiniteField.IsNormalElement F (⟨α, hα⟩ : IntermediateField.frobeniusPow F K m)}

/-- Definitional unfolding of `normalElements`. -/
theorem normalElements_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) :
    normalElements F K m =
      {α : K | ∃ hα : α ∈ IntermediateField.frobeniusPow F K m,
        ∀ [Fintype F],
          FiniteField.IsNormalElement F (⟨α, hα⟩ : IntermediateField.frobeniusPow F K m)} := by
  rfl

@[simp, grind =]
theorem mem_normalElements {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {m : ℕ} {α : K} :
    α ∈ normalElements F K m ↔
      ∃ hα : α ∈ IntermediateField.frobeniusPow F K m,
        ∀ [Fintype F],
          FiniteField.IsNormalElement F (⟨α, hα⟩ : IntermediateField.frobeniusPow F K m) := by
  rfl

/-- For `0 < m`, `IntermediateField.frobeniusPow F K m` is a finite type. -/
theorem finite_frobeniusPow_of_pos (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] {m : ℕ} (hm : 0 < m) :
    Finite ↥(IntermediateField.frobeniusPow F K m) := by
  let instF : Fintype F := Fintype.ofFinite F
  have hfin := TauCeti.FiniteField.finite_frobeniusFixedSubalgebra (K := F) (A := K) hm.ne'
  refine Finite.of_equiv ↥(TauCeti.FiniteField.frobeniusFixedSubalgebra F K m) ?_
  exact
    { toFun := fun x ↦ ⟨x.1, IntermediateField.mem_frobeniusPow.mpr
        (TauCeti.FiniteField.mem_frobeniusFixedSubalgebra.mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, TauCeti.FiniteField.mem_frobeniusFixedSubalgebra.mpr
        (IntermediateField.mem_frobeniusPow.mp x.2)⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }

/-- Every normal element of positive degree `m` over `F` is a primitive element of degree `m`. -/
theorem normalElements_subset_primitiveElements (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] {m : ℕ} (hm : 0 < m) :
    normalElements F K m ⊆ primitiveElements F K m := by
  intro α hα
  obtain ⟨hmem, hnorm⟩ := mem_normalElements.mp hα
  let E := IntermediateField.frobeniusPow F K m
  have hfinE : Finite E := finite_frobeniusPow_of_pos F K hm
  have hfdE : FiniteDimensional F E := finiteDimensional_of_finite_type F E
  let instF : Fintype F := Fintype.ofFinite F
  have hdegE : (minpoly F (⟨α, hmem⟩ : E)).natDegree = Module.finrank F E :=
    FiniteField.IsNormalElement.natDegree_minpoly_eq F hnorm
  have hmin_eq : minpoly F α = minpoly F (⟨α, hmem⟩ : E) :=
    minpoly.algebraMap_eq E.val.injective (⟨α, hmem⟩ : E)
  have hintα : IsIntegral F α :=
    IsIntegral.map E.val (Algebra.IsIntegral.isIntegral (⟨α, hmem⟩ : E))
  have hle : IntermediateField.adjoin F {α} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
  have hadj : IntermediateField.adjoin F {α} = E := by
    apply IntermediateField.eq_of_le_of_finrank_eq hle
    rw [IntermediateField.adjoin.finrank hintα, hmin_eq, hdegE]
  exact mem_primitiveElements.mpr ⟨hmem, hadj⟩

/-- In an algebraic extension `K / F` with `K` algebraically closed and `F` finite,
`normalElements F K m` is nonempty for every `0 < m`. -/
theorem normalElements_nonempty (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    (normalElements F K m).Nonempty := by
  let E := IntermediateField.frobeniusPow F K m
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  have hfinE : Finite E := Module.finite_of_finite F
  let instF : Fintype F := Fintype.ofFinite F
  obtain ⟨γ, hγ⟩ := FiniteField.exists_isNormalElement F E
  refine ⟨γ.1, mem_normalElements.mpr ⟨γ.2, ?_⟩⟩
  intro instF'
  convert hγ

/-- In an algebraic extension `K / F` with `K` algebraically closed and `F` finite,
`primitiveElements F K m` is nonempty for every `0 < m`. -/
theorem primitiveElements_nonempty (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    (primitiveElements F K m).Nonempty :=
  (normalElements_nonempty F K hm).mono (normalElements_subset_primitiveElements F K hm)

/-- For every `m : ℕ`, `normalElements F K m` is Frobenius-invariant. -/
theorem isFrobeniusInvariant_normalElements (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] (m : ℕ) :
    IsFrobeniusInvariant F K (normalElements F K m) := by
  intro α hα
  obtain ⟨hmem, hnorm⟩ := mem_normalElements.mp hα
  let E := IntermediateField.frobeniusPow F K m
  have hmem_pow : α ^ Nat.card F ∈ E := pow_mem hmem (Nat.card F)
  refine mem_normalElements.mpr ⟨hmem_pow, fun [Fintype F] ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Module.finrank F E) with h0 | hpos
  · rw [FiniteField.isNormalElement_def]
    have hempty : IsEmpty (Fin (Module.finrank F E)) := by rw [h0]; infer_instance
    exact linearIndependent_empty_type
  · have hfdE : FiniteDimensional F E := Module.finite_of_finrank_pos hpos
    have hfinE : Finite E := Module.finite_of_finite F
    have hnorm' : FiniteField.IsNormalElement F (⟨α, hmem⟩ : E) := hnorm
    have heq : (⟨α ^ Nat.card F, hmem_pow⟩ : E) =
        Polynomial.aeval (FiniteField.frobeniusLinearMap F E)
          (Polynomial.X : F[X]) (⟨α, hmem⟩ : E) := by
      ext
      simp [FiniteField.frobeniusLinearMap_apply, Nat.card_eq_fintype_card]
    rw [heq, FiniteField.isNormalElement_aeval_frobeniusLinearMap_iff hnorm']
    refine ⟨Polynomial.X ^ (Module.finrank F E - 1), -1, ?_⟩
    have hpow : Polynomial.X ^ (Module.finrank F E - 1) * (Polynomial.X : F[X]) =
        Polynomial.X ^ Module.finrank F E := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [hpow]
    ring

end PrimitiveAndNormal

end Papers.arxiv_2402_14613

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias C. Relyea, "The Quadratic and Cubic
   Characters of 2", arXiv:2410.21646, https://arxiv.org/abs/2410.21646, DOI:
   https://doi.org/10.1080/0025570X.2025.2574223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.EisensteinInteger
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic

/-!
# The Law of Cubic Reciprocity and Rational Cubic Residues

Formalization of the cubic-reciprocity statement in Section 1, Section 4 ("The Law of Cubic
Reciprocity"), and the first two parts of Section 5 ("The Cubic Character of 2: A Neat Rational
Case" and the reduction lemma in "The Complex Cases") of Matias C. Relyea, *The Quadratic and
Cubic Characters of 2*, `arXiv:2410.21646` (published in *Mathematics Magazine*, DOI
`10.1080/0025570X.2025.2574223`), verified under standard Lean axioms.

All results are formulated over the ring of integers `𝓞 K` of a third cyclotomic extension
`IsCyclotomicExtension {3} ℚ K` (with concrete evaluations in `𝓞 (CyclotomicField 3 ℚ)` and
rational congruences on `ZMod q` and `ℤ`), building on `TauCeti`'s
`Ideal.powerResidueSymbolIdeal`, `TauCeti.IsPrimaryEisenstein`, and
`TauCeti.IsPrimaryEisenstein.cubic_reciprocity` together with
`PaperLib.NumberTheory.Cyclotomic.EisensteinInteger` (including `eisensteinIntEquiv`, `conj`,
and norm-Euclidean division `IsCyclotomicExtension.Rat.Three.exists_norm_lt_div_mod`).

## Main declarations

- `Papers.«arxiv-2410.21646».norm_eq_natAbs`,
  `Papers.«arxiv-2410.21646».isMaximal_span_singleton_of_prime`,
  `Papers.«arxiv-2410.21646».finite_quotient_span_singleton_of_prime`,
  `Papers.«arxiv-2410.21646».residueField_card_eq_norm`,
  `Papers.«arxiv-2410.21646».residueField_isField_and_card`,
  `Papers.«arxiv-2410.21646».residueField_units_isCyclic_and_card`,
  `Papers.«arxiv-2410.21646».exists_int_sub_dvd_of_norm_natAbs_prime`:
  finite-field structure, cardinality `|N(π)|`, cyclic unit group of order `|N(π)| - 1`, and
  integer coset representatives modulo split primes on `𝓞 K` (complementing
  `IsCyclotomicExtension.Rat.Three.exists_norm_lt_div_mod`).
- `Papers.«arxiv-2410.21646».prime_of_norm_eq_prime`,
  `Papers.«arxiv-2410.21646».example_three_add_omega`:
  primality of Eisenstein integers of rational prime norm and the concrete modulus `3 + ω` of
  norm `7`.
- `Papers.«arxiv-2410.21646».fermat_little_theorem_eisenstein`,
  `Papers.«arxiv-2410.21646».powerResidueSymbolIdeal_mem_nonresidue_roots_iff`,
  `Papers.«arxiv-2410.21646».powerResidueSymbolIdeal_characterization`,
  `Papers.«arxiv-2410.21646».powerResidueSymbolIdeal_mul_mod`:
  Fermat's Little Theorem modulo an Eisenstein prime `π`, Euler-criterion and cubic-residuacity
  characterization of `(α / π)_3` via `Ideal.powerResidueSymbolIdeal`, and multiplicativity.
- `Papers.«arxiv-2410.21646».isPrimaryEisenstein_mul_or_neg_and_conj`,
  `Papers.«arxiv-2410.21646».example_primary_congruence_checks`,
  `Papers.«arxiv-2410.21646».law_of_cubic_reciprocity`,
  `Papers.«arxiv-2410.21646».isStrictPrimary_natCast_of_prime_mod_three_eq_two`,
  `Papers.«arxiv-2410.21646».example_three_sub_omega_mod_five`:
  primary closure, conjugation, and unique primary normalization, primary congruence checks, the
  Law of Cubic Reciprocity for primary primes of distinct norms, inert primes `q ≡ 2 (mod 3)`,
  and the explicit reciprocity evaluation of `((3 - ω) / 5)_3 = ω ^ 2`.
- `Papers.«arxiv-2410.21646».cubingUnitHom`,
  `Papers.«arxiv-2410.21646».cubingUnitHom_quotient_ker_equiv_range`,
  `Papers.«arxiv-2410.21646».cubingUnitHom_ker_eq_bot`,
  `Papers.«arxiv-2410.21646».cubingUnitHom_surjective`,
  `Papers.«arxiv-2410.21646».every_int_is_cubic_residue_of_prime_mod_three_eq_two`,
  `Papers.«arxiv-2410.21646».powerResidueSymbolIdeal_two_inert_prime_eq_one`,
  `Papers.«arxiv-2410.21646».example_eleven_cubic_residues`:
  First Isomorphism Theorem proof that every integer is a cubic residue modulo any rational prime
  `q ≡ 2 (mod 3)`, together with the complete cube table modulo `11` and `(2 / q)_3 = 1`.
- `Papers.«arxiv-2410.21646».exists_cube_congr_iff_of_associated`,
  `Papers.«arxiv-2410.21646».two_dvd_sub_one_iff_coords`,
  `Papers.«arxiv-2410.21646».cubic_congr_two_solvable_iff_mod_two_of_isPrimary`,
  `Papers.«arxiv-2410.21646».cubic_congr_two_solvable_iff_coords_of_isPrimary`:
  associate invariance of cubic solvability and the primary-prime criterion `x ^ 3 ≡ 2 (mod π)`
  solvable iff `π ≡ 1 (mod 2)` (`a ≡ 1 (mod 2)` and `b ≡ 0 (mod 2)`) for `N(π) ≠ 4`.

## Source correspondence

- `main.tex`, lines 577–582 (`\label{The Law of Cubic Reciprocity}`):
  `law_of_cubic_reciprocity`.
- `main.tex`, lines 927–933 (`\label{Theorem: residue class ring contains Npi elements}` and
  surrounding residue-field / division-algorithm discussion) and line 1105:
  `norm_eq_natAbs`, `isMaximal_span_singleton_of_prime`,
  `finite_quotient_span_singleton_of_prime`, `residueField_card_eq_norm`,
  `residueField_isField_and_card`, `residueField_units_isCyclic_and_card`,
  `exists_int_sub_dvd_of_norm_natAbs_prime` (while norm-Euclidean division in `𝓞 K` is
  established as `IsCyclotomicExtension.Rat.Three.exists_norm_lt_div_mod` in
  `PaperLib.NumberTheory.Cyclotomic.EisensteinInteger`).
- `main.tex`, lines 935–949 (`\label{Lemma: Npi=p implies pi is prime in Z[omega]}` and the
  `3 + ω` example): `prime_of_norm_eq_prime`, `example_three_add_omega`.
- `main.tex`, lines 951–990 (`\label{Equation: Analogue to FLT in Z[w]/piZ[w]}`, Definition of
  cubic residue character, and `\label{Equation: multiplicativity of cubic character}`):
  `fermat_little_theorem_eisenstein`, `powerResidueSymbolIdeal_mem_nonresidue_roots_iff`,
  `powerResidueSymbolIdeal_characterization`, `powerResidueSymbolIdeal_mul_mod`.
- `main.tex`, lines 993–1023 (Definition of primary numbers, primary closure and unique
  primary associate normalization, primary congruence example, and evaluation of
  `((3 - ω) / 5)_3`): `isPrimaryEisenstein_mul_or_neg_and_conj`,
  `example_primary_congruence_checks`, `isStrictPrimary_natCast_of_prime_mod_three_eq_two`,
  `example_three_sub_omega_mod_five`.
- `main.tex`, lines 1032–1070 (`\label{Proposition about how every int is a cub res if q=2 mod 3}`
  and the `q = 11` example): `cubingUnitHom`, `cubingUnitHom_quotient_ker_equiv_range`,
  `cubingUnitHom_ker_eq_bot`, `cubingUnitHom_surjective`,
  `every_int_is_cubic_residue_of_prime_mod_three_eq_two`,
  `powerResidueSymbolIdeal_two_inert_prime_eq_one`, `example_eleven_cubic_residues`.
- `main.tex`, lines 1075–1085 (`\label{Lemma: pi=1 mod 2 for x^3=2 mod pi to be solvable}`):
  `exists_cube_congr_iff_of_associated`, `two_dvd_sub_one_iff_coords`,
  `cubic_congr_two_solvable_iff_mod_two_of_isPrimary`,
  `cubic_congr_two_solvable_iff_coords_of_isPrimary`.
-/

public section

namespace Papers.arxiv_2410_21646

open scoped NumberField
open IsCyclotomicExtension.Rat.Three

/-! ### Section 1: Residue Class Ring `ℤ[ω] / πℤ[ω]` -/

section ResidueFieldAndDivision

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Because norms in `𝓞 K` are nonnegative, `Algebra.norm ℤ x` coincides with the integer cast of
its natural absolute value. -/
theorem norm_eq_natAbs (x : 𝓞 K) : Algebra.norm ℤ x = (Algebra.norm ℤ x).natAbs :=
  (Int.natAbs_of_nonneg (norm_nonneg x)).symm

private lemma norm_natAbs_gt_one_of_prime {π : 𝓞 K} (hπ : Prime π) :
    1 < (Algebra.norm ℤ π).natAbs := by
  have hnn := norm_nonneg π
  have hne0 := (norm_eq_zero_iff π).not.mpr hπ.ne_zero
  have hne1 := (isUnit_iff_norm_eq_one π).not.mp hπ.not_isUnit
  omega

/-- For any prime element `π` of `𝓞 K`, the principal ideal `(π)` is maximal. -/
theorem isMaximal_span_singleton_of_prime {π : 𝓞 K} (hπ : Prime π) :
    (Ideal.span ({π} : Set (𝓞 K))).IsMaximal := by
  have := IsCyclotomicExtension.Rat.three_pid K
  exact PrincipalIdealRing.isMaximal_of_irreducible hπ.irreducible

omit [IsCyclotomicExtension {3} ℚ K] in
/-- The cardinality `Nat.card (𝓞 K ⧸ (π))` of the residue class ring modulo `π` equals the
absolute norm `(Algebra.norm ℤ π).natAbs`. -/
theorem residueField_card_eq_norm (π : 𝓞 K) :
    Nat.card (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) = (Algebra.norm ℤ π).natAbs := by
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton]

/-- For any prime element `π` of `𝓞 K`, the residue class ring `𝓞 K ⧸ (π)` is finite. -/
theorem finite_quotient_span_singleton_of_prime {π : 𝓞 K} (hπ : Prime π) :
    Finite (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) := by
  have hgt := norm_natAbs_gt_one_of_prime hπ
  refine Nat.finite_of_card_ne_zero ?_
  rw [residueField_card_eq_norm]
  omega

/-- For any prime element `π` of `𝓞 K`, the residue class ring `𝓞 K ⧸ (π)` is a finite field
containing exactly `N(π)` elements. -/
theorem residueField_isField_and_card {π : 𝓞 K} (hπ : Prime π) :
    IsField (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) ∧
      Finite (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) ∧
      (Nat.card (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) : ℤ) = Algebra.norm ℤ π := by
  have _ : (Ideal.span ({π} : Set (𝓞 K))).IsMaximal := isMaximal_span_singleton_of_prime hπ
  let fInst := Ideal.Quotient.field (Ideal.span ({π} : Set (𝓞 K)))
  refine ⟨fInst.toIsField, finite_quotient_span_singleton_of_prime hπ, ?_⟩
  rw [residueField_card_eq_norm, ← norm_eq_natAbs]

@[instance_reducible]
private noncomputable def primeQuotField {π : 𝓞 K} (hπ : Prime π) :
    Field (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) :=
  have _ : (Ideal.span ({π} : Set (𝓞 K))).IsMaximal := isMaximal_span_singleton_of_prime hπ
  Ideal.Quotient.field (Ideal.span ({π} : Set (𝓞 K)))

@[instance_reducible]
private noncomputable def primeQuotFintype {π : 𝓞 K} (hπ : Prime π) :
    Fintype (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) := by
  classical
  have _ : Finite (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K))) :=
    finite_quotient_span_singleton_of_prime hπ
  exact Fintype.ofFinite (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K)))

/-- For any prime element `π` of `𝓞 K`, the multiplicative group `(𝓞 K ⧸ (π))ˣ` is cyclic of
cardinality `|N(π)| - 1`. -/
theorem residueField_units_isCyclic_and_card {π : 𝓞 K} (hπ : Prime π) :
    IsCyclic (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K)))ˣ ∧
      Nat.card (𝓞 K ⧸ Ideal.span ({π} : Set (𝓞 K)))ˣ = (Algebra.norm ℤ π).natAbs - 1 := by
  classical
  let _ := primeQuotField hπ
  let _ := primeQuotFintype hπ
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    residueField_card_eq_norm]

/-- If `π ∈ 𝓞 K` has rational prime norm `p = |N(π)|`, then every element `α ∈ 𝓞 K` is congruent
modulo `π` to a rational integer `k`, because the canonical ring homomorphism
`ZMod p →+* 𝓞 K ⧸ (π)` between finite fields of equal cardinality `p` is bijective. -/
theorem exists_int_sub_dvd_of_norm_natAbs_prime {π : 𝓞 K}
    (hp : (Algebra.norm ℤ π).natAbs.Prime) (α : 𝓞 K) :
    ∃ k : ℤ, π ∣ (k : 𝓞 K) - α := by
  set p := (Algebra.norm ℤ π).natAbs
  have hπ : Prime π := prime_of_norm_natAbs_prime hp
  have _ : Fact p.Prime := ⟨hp⟩
  let P : Ideal (𝓞 K) := Ideal.span ({π} : Set (𝓞 K))
  let _ : Field (𝓞 K ⧸ P) := primeQuotField hπ
  let _ : Fintype (𝓞 K ⧸ P) := primeQuotFintype hπ
  have hp_mem : (p : 𝓞 K) ∈ P := by
    have hmem := Ideal.absNorm_mem P
    rwa [Ideal.absNorm_span_singleton] at hmem
  have hp_zero : (p : 𝓞 K ⧸ P) = 0 := by
    change Ideal.Quotient.mk P (p : 𝓞 K) = 0
    rwa [Ideal.Quotient.eq_zero_iff_mem]
  have hrchar : ringChar (𝓞 K ⧸ P) = p := CharP.ringChar_of_prime_eq_zero hp hp_zero
  have _ : CharP (𝓞 K ⧸ P) p := hrchar ▸ inferInstance
  let φ : ZMod p →+* (𝓞 K ⧸ P) := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)
  have hcard : Fintype.card (ZMod p) = Fintype.card (𝓞 K ⧸ P) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, residueField_card_eq_norm]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard⟩
  obtain ⟨x, hx⟩ := hbij.surjective (Ideal.Quotient.mk P α)
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  have hx' : Ideal.Quotient.mk P ((x.val : ℤ) : 𝓞 K) = φ x := by
    calc Ideal.Quotient.mk P ((x.val : ℤ) : 𝓞 K)
        = Ideal.Quotient.mk P ((x.val : ℕ) : 𝓞 K) := by rw [Int.cast_natCast]
      _ = (x.val : 𝓞 K ⧸ P) := map_natCast _ _
      _ = φ (x.val : ZMod p) := (map_natCast φ x.val).symm
      _ = φ x := by rw [ZMod.natCast_zmod_val]
  rw [hx', hx, sub_self]

end ResidueFieldAndDivision

/-! ### Section 2: Prime-Norm Criterion and `3 + ω` Residue Ring Example -/

section PrimeNormAndExample

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Any element `π ∈ 𝓞 K` whose `ℤ`-norm equals a rational prime `p` is prime in `𝓞 K`. -/
theorem prime_of_norm_eq_prime {π : 𝓞 K} {p : ℕ} (hp : p.Prime)
    (hnorm : Algebra.norm ℤ π = p) : Prime π :=
  prime_of_norm_natAbs_prime (by rw [hnorm, Int.natAbs_natCast]; exact hp)

/-- In `𝓞 (CyclotomicField 3 ℚ)`, the Eisenstein integer `3 + ω` has norm `7`, is prime, and
defines a residue class field `ℤ[ω] / (3 + ω)ℤ[ω]` of cardinality `7`. -/
theorem example_three_add_omega :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    Algebra.norm ℤ (3 + ω) = 7 ∧
      Prime (3 + ω) ∧
      Nat.card (𝓞 (CyclotomicField 3 ℚ) ⧸ Ideal.span ({3 + ω} : Set _)) = 7 := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  have hnorm : Algebra.norm ℤ (3 + ω) = 7 := by
    rw [show (3 + ω : 𝓞 (CyclotomicField 3 ℚ)) =
        ((3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (1 : ℤ) * hζ₀.toInteger by simp [ω],
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hprime : Prime (3 + ω) := prime_of_norm_eq_prime (by decide : Nat.Prime 7) hnorm
  refine ⟨hnorm, hprime, ?_⟩
  rw [residueField_card_eq_norm, hnorm]
  rfl

end PrimeNormAndExample

/-! ### Section 3: Fermat's Little Theorem in `ℤ[ω]` and the Cubic Residue Character -/

section CubicCharacterProperties

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Analogue of Fermat's Little Theorem in `𝓞 K`: if `π` is prime and `π ∤ α`, then
`α ^ (|N(π)| - 1) ≡ 1 (mod π)`. -/
theorem fermat_little_theorem_eisenstein {α π : 𝓞 K} (hπ : Prime π) (hα : ¬(π ∣ α)) :
    π ∣ α ^ ((Algebra.norm ℤ π).natAbs - 1) - 1 := by
  classical
  let P : Ideal (𝓞 K) := Ideal.span ({π} : Set (𝓞 K))
  let _ : Field (𝓞 K ⧸ P) := primeQuotField hπ
  let _ : Fintype (𝓞 K ⧸ P) := primeQuotFintype hπ
  have hα0 : Ideal.Quotient.mk P α ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let u : (𝓞 K ⧸ P)ˣ := Units.mk0 (Ideal.Quotient.mk P α) hα0
  have hu : u ^ ((Algebra.norm ℤ π).natAbs - 1) = 1 := by
    rw [← (residueField_units_isCyclic_and_card hπ).2, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hq : (Ideal.Quotient.mk P α) ^ ((Algebra.norm ℤ π).natAbs - 1) = 1 :=
    congrArg Units.val hu
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one,
    hq, sub_self]

/-- When `π` is a prime of norm distinct from `3` and `π ∤ α`, the cubic residue character
`Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α)` takes one of the
nontrivial cube-root values `{ω, ω ^ 2}` if and only if `α` is not a cubic residue modulo `π`. -/
theorem powerResidueSymbolIdeal_mem_nonresidue_roots_iff {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {α π : 𝓞 K} (hπ : Prime π) (hN : Algebra.norm ℤ π ≠ 3) (hα : ¬(π ∣ α)) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) ∈
        ({hζ.toInteger, hζ.toInteger ^ 2} : Set (𝓞 K)) ↔
      ¬∃ x : 𝓞 K, π ∣ x ^ 3 - α := by
  have hcop := absNorm_span_singleton_coprime_three_of_prime hπ hN
  rw [← Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hπ hcop hα]
  have hmem := powerResidueSymbolIdeal_mem_roots hζ hπ hα
  have hw1 : hζ.toInteger ≠ 1 := hζ.toInteger_isPrimitiveRoot.ne_one (by decide)
  have hw2 : hζ.toInteger ^ 2 ≠ 1 := fun h1 ↦ hw1 (by
    calc hζ.toInteger = 1 * hζ.toInteger := (one_mul _).symm
      _ = hζ.toInteger ^ 3 * hζ.toInteger := by rw [hζ.toInteger_cube_eq_one]
      _ = (hζ.toInteger ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h1]; norm_num)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h
  · simp [h, hw1.symm, hw2.symm]
  · simp [h, hw1]
  · simp [h, hw2]

/-- Complete characterization of the cubic residue character `(α / π)_3` for a prime `π` of norm
distinct from `3`: vanishing on multiples of `π`, Euler's congruence modulo `π`, value `1` on
cubic residues, and values in `{ω, ω ^ 2}` on cubic nonresidues. -/
theorem powerResidueSymbolIdeal_characterization {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {π : 𝓞 K}
    (hπ : Prime π) (hN : Algebra.norm ℤ π ≠ 3) (α : 𝓞 K) :
    (π ∣ α →
      Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) = 0) ∧
      (¬(π ∣ α) →
        π ∣ α ^ (((Algebra.norm ℤ π).natAbs - 1) / 3) -
          Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α)) ∧
      (¬(π ∣ α) →
        (Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) = 1 ↔
          ∃ x : 𝓞 K, π ∣ x ^ 3 - α)) ∧
      (¬(π ∣ α) →
        (Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) ∈
            ({hζ.toInteger, hζ.toInteger ^ 2} : Set (𝓞 K)) ↔
          ¬∃ x : 𝓞 K, π ∣ x ^ 3 - α)) := by
  have hcop := absNorm_span_singleton_coprime_three_of_prime hπ hN
  refine ⟨fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hπ hcop h,
    fun h ↦ powerResidueSymbolIdeal_mem_nonresidue_roots_iff hζ hπ hN h⟩
  · rw [Ideal.powerResidueSymbolIdeal_mk_eq_zero_iff, Ideal.isCoprime_iff_sup_eq,
      sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr h), Ideal.span_singleton_eq_top]
    exact hπ.not_isUnit
  · let P : Ideal (𝓞 K) := Ideal.span {π}
    have _ : P.IsMaximal := isMaximal_span_singleton_of_prime hπ
    have hmk := Ideal.mk_powerResidueSymbol (P := P) (n := 3) (x := Ideal.Quotient.mk P α) hcop
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      Ideal.powerResidueSymbolIdeal_of_isMaximal, hmk, Ideal.absNorm_span_singleton, sub_self]

/-- Multiplicativity `(α β / π)_3 = (α / π)_3 (β / π)_3` of the cubic residue character modulo
`π`. -/
theorem powerResidueSymbolIdeal_mul_mod (π α β : 𝓞 K) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ (α * β)) =
      Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) *
        Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ β) := by
  rw [map_mul, map_mul]

end CubicCharacterProperties

/-! ### Section 4: Primary Primes, the Law of Cubic Reciprocity, and `((3 - ω) / 5)_3` -/

section PrimaryAndCubicReciprocity

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Multiplicative closure of symmetric primary congruence
(`TauCeti.IsPrimaryEisenstein x ∨ TauCeti.IsPrimaryEisenstein (-x)`), Galois-conjugation
invariance of prime and symmetric primary elements, and unique `TauCeti.IsPrimaryEisenstein`
unit-associate normalization for primes satisfying `π ≡ ±1 (mod 3)`. -/
theorem isPrimaryEisenstein_mul_or_neg_and_conj {x y π : 𝓞 K}
    (hx : TauCeti.IsPrimaryEisenstein x ∨ TauCeti.IsPrimaryEisenstein (-x))
    (hy : TauCeti.IsPrimaryEisenstein y ∨ TauCeti.IsPrimaryEisenstein (-y))
    (hp : Prime π)
    (hπ : TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)) :
    (TauCeti.IsPrimaryEisenstein (x * y) ∨ TauCeti.IsPrimaryEisenstein (-(x * y))) ∧
      (Prime (conj K π) ∧
        (TauCeti.IsPrimaryEisenstein (conj K π) ∨
          TauCeti.IsPrimaryEisenstein (-conj K π))) ∧
      ∃! u : (𝓞 K)ˣ,
        Prime ((u : 𝓞 K) * π) ∧ TauCeti.IsPrimaryEisenstein ((u : 𝓞 K) * π) := by
  have hcop : (Ideal.absNorm (Ideal.span {π})).Coprime 3 := by
    rcases hπ with h1 | h1
    · exact h1.absNorm_span_singleton_coprime_three
    · rw [← Ideal.span_singleton_neg]
      exact h1.absNorm_span_singleton_coprime_three
  have hN : Algebra.norm ℤ π ≠ 3 := fun h3 ↦ by
    have hnat : Ideal.absNorm (Ideal.span {π}) = 3 := by
      rw [Ideal.absNorm_span_singleton, h3]
      decide
    rw [hnat] at hcop
    norm_num at hcop
  refine ⟨isPrimaryEisenstein_mul_or_neg hx hy, ⟨?_, ?_⟩, ?_⟩
  · exact (MulEquiv.prime_iff (conj K).toMulEquiv).mpr hp
  · rcases hπ with h1 | h1
    · exact Or.inl ((isPrimaryEisenstein_conj_iff π).mpr h1)
    · refine Or.inr ?_
      rw [← map_neg (conj K)]
      exact (isPrimaryEisenstein_conj_iff (-π)).mpr h1
  · obtain ⟨ρ, ⟨⟨u, hu⟩, hρ⟩, huniq⟩ := hp.existsUnique_associated_isPrimaryEisenstein hN
    refine ⟨u, ⟨Associated.prime ⟨u, mul_comm _ _⟩ hp, ?_⟩, fun v ⟨_, hv⟩ ↦ ?_⟩
    · rwa [mul_comm, hu]
    · have hveq : (v : 𝓞 K) * π = ρ := huniq ((v : 𝓞 K) * π) ⟨⟨v, mul_comm _ _⟩, hv⟩
      have hueq : (u : 𝓞 K) * π = ρ := by rw [mul_comm, hu]
      exact Units.ext (mul_right_cancel₀ hp.ne_zero (hveq.trans hueq.symm))

/-- Concrete primary-congruence checks in `𝓞 (CyclotomicField 3 ℚ)`:
`8 + 6 * ω` satisfies `TauCeti.IsPrimaryEisenstein` (`≡ 2 ≡ -1 (mod 3)`, while factoring as
`2 * (4 + 3 * ω)`), `7 + 3 * ω` is a prime of norm `37` satisfying `7 + 3 * ω ≡ 1 (mod 3)`
(`TauCeti.IsPrimaryEisenstein (-(7 + 3 * ω))`), and `6 + 9 * ω` is divisible by `3` so it is
neither primary-congruent nor a primary prime. -/
theorem example_primary_congruence_checks :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    TauCeti.IsPrimaryEisenstein (8 + 6 * ω) ∧
      (Prime (7 + 3 * ω) ∧
        (TauCeti.IsPrimaryEisenstein (7 + 3 * ω) ∨
          TauCeti.IsPrimaryEisenstein (-(7 + 3 * ω)))) ∧
      ¬(TauCeti.IsPrimaryEisenstein (6 + 9 * ω) ∨
        TauCeti.IsPrimaryEisenstein (-(6 + 9 * ω))) ∧
      ¬(Prime (6 + 9 * ω) ∧
        (TauCeti.IsPrimaryEisenstein (6 + 9 * ω) ∨
          TauCeti.IsPrimaryEisenstein (-(6 + 9 * ω)))) := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  have h86 : TauCeti.IsPrimaryEisenstein (8 + 6 * ω) := by
    rw [show (8 + 6 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
          ((8 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((6 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [ω]; push_cast; ring,
      hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  have hnorm37 : Algebra.norm ℤ (7 + 3 * ω) = 37 := by
    rw [show (7 + 3 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
          ((7 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [ω]; push_cast; ring,
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have h73_neg : TauCeti.IsPrimaryEisenstein (-(7 + 3 * ω)) := by
    rw [show -(7 + 3 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
          ((-7 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((-3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [ω]; push_cast; ring,
      hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  have h73 : Prime (7 + 3 * ω) ∧
      (TauCeti.IsPrimaryEisenstein (7 + 3 * ω) ∨ TauCeti.IsPrimaryEisenstein (-(7 + 3 * ω))) :=
    ⟨prime_of_norm_eq_prime (by decide : Nat.Prime 37) hnorm37, Or.inr h73_neg⟩
  have h69 : ¬(TauCeti.IsPrimaryEisenstein (6 + 9 * ω) ∨
      TauCeti.IsPrimaryEisenstein (-(6 + 9 * ω))) := by
    rintro (h | h)
    · rw [show (6 + 9 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
            ((6 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
              ((9 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
            dsimp only [ω]; push_cast; ring,
        hζ₀.isPrimaryEisenstein_add_mul_iff] at h
      exact absurd h (by decide)
    · rw [show -(6 + 9 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
            ((-6 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
              ((-9 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
            dsimp only [ω]; push_cast; ring,
        hζ₀.isPrimaryEisenstein_add_mul_iff] at h
      exact absurd h (by decide)
  exact ⟨h86, h73, h69, fun hp ↦ h69 hp.2⟩

/-- **The Law of Cubic Reciprocity**: if `π₁` and `π₂` are primary primes of `𝓞 K`
(`πᵢ ≡ ±1 (mod 3)`) with unequal norms `Algebra.norm ℤ π₁ ≠ Algebra.norm ℤ π₂` (note that
`Algebra.norm ℤ πᵢ ≠ 3` holds automatically because `Ideal.absNorm (Ideal.span {πᵢ})` is coprime
to `3`), then `(π₂ / π₁)_3 = (π₁ / π₂)_3`. -/
theorem law_of_cubic_reciprocity {π₁ π₂ : 𝓞 K} (hp₁ : Prime π₁) (hp₂ : Prime π₂)
    (hπ₁ : TauCeti.IsPrimaryEisenstein π₁ ∨ TauCeti.IsPrimaryEisenstein (-π₁))
    (hπ₂ : TauCeti.IsPrimaryEisenstein π₂ ∨ TauCeti.IsPrimaryEisenstein (-π₂))
    (hne : Algebra.norm ℤ π₁ ≠ Algebra.norm ℤ π₂) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π₁}) 3 (Ideal.Quotient.mk _ π₂) =
      Ideal.powerResidueSymbolIdeal (Ideal.span {π₂}) 3 (Ideal.Quotient.mk _ π₁) :=
  cubic_reciprocity_of_isPrimaryEisenstein_or_neg hp₁ hp₂ hπ₁ hπ₂ hne

/-- Every rational prime `q` satisfying `q ≡ 2 (mod 3)` remains prime in `𝓞 K` and satisfies
`TauCeti.IsPrimaryEisenstein (q : 𝓞 K)` (`q ≡ 2 ≡ -1 (mod 3)`). -/
theorem isStrictPrimary_natCast_of_prime_mod_three_eq_two {q : ℕ} (hq : q.Prime)
    (hq3 : q % 3 = 2) : Prime (q : 𝓞 K) ∧ TauCeti.IsPrimaryEisenstein (q : 𝓞 K) :=
  ⟨prime_natCast_of_mod_three_eq_two hq hq3,
    TauCeti.isPrimaryEisenstein_natCast_iff.mpr (by simpa [Nat.ModEq] using hq3)⟩

/-- Explicit reciprocity evaluation in `𝓞 (CyclotomicField 3 ℚ)` showing that `3 - ω` has norm
`13`, `5` is prime and `TauCeti.IsPrimaryEisenstein`, the associate `ω ^ 2 * (3 - ω) = -4 - 3 * ω`
is prime and `TauCeti.IsPrimaryEisenstein` with remainder
`5 - (-4 - 3 * ω) * (-2 - ω ^ 2) = 2 * ω ^ 2`, the cubic character `((3 - ω) / 5)_3` equals
`ω ^ 2`, and `x ^ 3 ≡ 3 - ω (mod 5)` has no solution in `ℤ[ω]`. -/
theorem example_three_sub_omega_mod_five :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    Algebra.norm ℤ (3 - ω) = 13 ∧
      (Prime (5 : 𝓞 (CyclotomicField 3 ℚ)) ∧
        TauCeti.IsPrimaryEisenstein (5 : 𝓞 (CyclotomicField 3 ℚ))) ∧
      ω ^ 2 * (3 - ω) = -4 - 3 * ω ∧
      (Prime (-4 - 3 * ω) ∧ TauCeti.IsPrimaryEisenstein (-4 - 3 * ω)) ∧
      5 - (-4 - 3 * ω) * (-2 - ω ^ 2) = 2 * ω ^ 2 ∧
      Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ (3 - ω)) = ω ^ 2 ∧
      ¬∃ x : 𝓞 (CyclotomicField 3 ℚ), (5 : 𝓞 (CyclotomicField 3 ℚ)) ∣ x ^ 3 - (3 - ω) := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  have hw3 : ω ^ 3 = 1 := hζ₀.toInteger_cube_eq_one
  have hw2 : ω ^ 2 = -1 - ω := by
    dsimp only [ω]
    rw [← coe_eta hζ₀, eta_sq hζ₀]
    ring
  have hnorm13 : Algebra.norm ℤ (3 - ω) = 13 := by
    rw [show (3 - ω : 𝓞 (CyclotomicField 3 ℚ)) =
          ((3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((-1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [ω]; push_cast; ring,
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have h5prim : Prime (5 : 𝓞 (CyclotomicField 3 ℚ)) ∧
      TauCeti.IsPrimaryEisenstein (5 : 𝓞 (CyclotomicField 3 ℚ)) :=
    isStrictPrimary_natCast_of_prime_mod_three_eq_two (by decide : Nat.Prime 5) (by decide)
  have hassoc_eq : ω ^ 2 * (3 - ω) = -4 - 3 * ω := by
    linear_combination 3 * hw2 - hw3
  set π : 𝓞 (CyclotomicField 3 ℚ) := -4 - 3 * ω
  have hnorm_π : Algebra.norm ℤ π = 13 := by
    rw [show π = ((-4 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
          ((-3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [π, ω]; push_cast; ring,
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hπ_prim : Prime π ∧ TauCeti.IsPrimaryEisenstein π := by
    refine ⟨prime_of_norm_eq_prime (by decide : Nat.Prime 13) hnorm_π, ?_⟩
    rw [show π = ((-4 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
          ((-3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [π, ω]; push_cast; ring,
      hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  have hrem : 5 - π * (-2 - ω ^ 2) = 2 * ω ^ 2 := by
    dsimp only [π]
    linear_combination -6 * hw2 - 3 * hw3
  have hnorm5 : Algebra.norm ℤ (5 : 𝓞 (CyclotomicField 3 ℚ)) = 25 := by
    rw [show (5 : 𝓞 (CyclotomicField 3 ℚ)) =
          ((5 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((0 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by simp,
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have h2prim : Prime (2 : 𝓞 (CyclotomicField 3 ℚ)) ∧
      TauCeti.IsPrimaryEisenstein (2 : 𝓞 (CyclotomicField 3 ℚ)) :=
    isStrictPrimary_natCast_of_prime_mod_three_eq_two (by decide : Nat.Prime 2) (by decide)
  have hnorm2 : Algebra.norm ℤ (2 : 𝓞 (CyclotomicField 3 ℚ)) = 4 := by
    rw [show (2 : 𝓞 (CyclotomicField 3 ℚ)) =
          ((2 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((0 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by simp,
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hsym : Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
      (Ideal.Quotient.mk _ (3 - ω)) = ω ^ 2 := by
    have hdecomp : (3 - ω : 𝓞 (CyclotomicField 3 ℚ)) = ω * π := by
      calc (3 - ω : 𝓞 (CyclotomicField 3 ℚ)) = ω ^ 3 * (3 - ω) := by rw [hw3, one_mul]
        _ = ω * (ω ^ 2 * (3 - ω)) := by ring
        _ = ω * π := by rw [hassoc_eq]
    have hrec1 : Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ 5) =
        Ideal.powerResidueSymbolIdeal (Ideal.span {5}) 3 (Ideal.Quotient.mk _ π) :=
      cubic_reciprocity_of_isPrimaryEisenstein_or_neg hπ_prim.1 h5prim.1 (Or.inl hπ_prim.2)
        (Or.inl h5prim.2) (by rw [hnorm_π, hnorm5]; decide)
    have hcongr1 : Ideal.Quotient.mk (Ideal.span {π}) (5 : 𝓞 (CyclotomicField 3 ℚ)) =
        Ideal.Quotient.mk (Ideal.span {π}) (2 * ω ^ 2) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-2 - ω ^ 2, by linear_combination hrem⟩
    have hrec2 : Ideal.powerResidueSymbolIdeal (Ideal.span {2}) 3 (Ideal.Quotient.mk _ π) =
        Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ 2) :=
      cubic_reciprocity_of_isPrimaryEisenstein_or_neg h2prim.1 hπ_prim.1 (Or.inl h2prim.2)
        (Or.inl hπ_prim.2) (by rw [hnorm2, hnorm_π]; decide)
    have hcongr2 : Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 (CyclotomicField 3 ℚ))}) π =
        Ideal.Quotient.mk (Ideal.span {2}) ω := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-2 - 2 * ω, by dsimp only [π]; ring⟩
    rw [hdecomp, map_mul, map_mul, ← hrec1, hcongr1, map_mul, map_mul, map_pow, map_pow, ← hrec2,
      hcongr2, Ideal.powerResidueSymbolIdeal_mk_of_pow_eq_one
        h5prim.2.absNorm_span_singleton_coprime_three hw3,
      Ideal.powerResidueSymbolIdeal_mk_of_pow_eq_one
        hπ_prim.2.absNorm_span_singleton_coprime_three hw3,
      Ideal.powerResidueSymbolIdeal_mk_of_pow_eq_one
        h2prim.2.absNorm_span_singleton_coprime_three hw3,
      Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton,
      hnorm5, hnorm_π, hnorm2]
    have he25 : ((25 : ℤ).natAbs - 1) / 3 = 8 := by decide
    have he4 : ((4 : ℤ).natAbs - 1) / 3 = 1 := by decide
    have he13 : ((13 : ℤ).natAbs - 1) / 3 = 4 := by decide
    rw [he25, he4, he13]
    calc ω ^ 8 * (ω ^ 1 * (ω ^ 4) ^ 2) = (ω ^ 3) ^ 5 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hw3]; ring
  have hndvd5 : ¬((5 : 𝓞 (CyclotomicField 3 ℚ)) ∣ 3 - ω) := fun hdvd ↦ by
    have him := (intCast_dvd_iff_eisensteinIntEquiv hζ₀ 5 (3 - ω)).mp (by simpa using hdvd) |>.2
    rw [show (3 - ω : 𝓞 (CyclotomicField 3 ℚ)) =
          ((3 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((-1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [ω]; push_cast; ring,
      eisensteinIntEquiv_symm_add_mul] at him
    exact absurd him (by decide)
  have hunsolv : ¬∃ x : 𝓞 (CyclotomicField 3 ℚ),
      (5 : 𝓞 (CyclotomicField 3 ℚ)) ∣ x ^ 3 - (3 - ω) := by
    rw [← Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem h5prim.1
      h5prim.2.absNorm_span_singleton_coprime_three hndvd5, hsym]
    intro h1
    have hc := congrArg (fun z ↦ ((eisensteinIntEquiv hζ₀).symm z).im) (hw2.symm.trans h1)
    rw [show (-1 - ω : 𝓞 (CyclotomicField 3 ℚ)) =
          ((-1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
            ((-1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger by
          dsimp only [ω]; push_cast; ring,
      eisensteinIntEquiv_symm_add_mul, map_one] at hc
    simp at hc
  exact ⟨hnorm13, h5prim, hassoc_eq, hπ_prim, hrem, hsym, hunsolv⟩

end PrimaryAndCubicReciprocity

/-! ### Section 5: Rational Cubic Residues for `q ≡ 2 (mod 3)` -/

section RationalCaseModThreeEqTwo

/-- The cubing endomorphism `k ↦ k ^ 3` on the multiplicative group `(ZMod q)ˣ`. -/
def cubingUnitHom (q : ℕ) : (ZMod q)ˣ →* (ZMod q)ˣ where
  toFun k := k ^ 3
  map_one' := one_pow 3
  map_mul' a b := mul_pow a b 3

/-- Unapplied definitional equation for `cubingUnitHom`. -/
theorem cubingUnitHom_def (q : ℕ) :
    cubingUnitHom q =
      { toFun := fun k ↦ k ^ 3
        map_one' := one_pow 3
        map_mul' := fun a b ↦ mul_pow a b 3 } := by
  rfl

/-- Evaluation of `cubingUnitHom` on a unit `k` equals `k ^ 3`. -/
@[simp]
theorem cubingUnitHom_apply (q : ℕ) (k : (ZMod q)ˣ) : cubingUnitHom q k = k ^ 3 := by
  rfl

/-- First Isomorphism Theorem isomorphism `(ZMod q)ˣ ⧸ Ker(cubingUnitHom q) ≃* Im(cubingUnitHom q)`
for the cubing endomorphism on `(ZMod q)ˣ`. -/
noncomputable def cubingUnitHom_quotient_ker_equiv_range (q : ℕ) :
    (ZMod q)ˣ ⧸ (cubingUnitHom q).ker ≃* (cubingUnitHom q).range :=
  QuotientGroup.quotientKerEquivRange (cubingUnitHom q)

/-- Unapplied definitional equation for `cubingUnitHom_quotient_ker_equiv_range`. -/
theorem cubingUnitHom_quotient_ker_equiv_range_def (q : ℕ) :
    cubingUnitHom_quotient_ker_equiv_range q =
      QuotientGroup.quotientKerEquivRange (cubingUnitHom q) := by
  rfl

/-- Evaluation of `cubingUnitHom_quotient_ker_equiv_range` on a coset `QuotientGroup.mk k`
recovers `k ^ 3` in `(ZMod q)ˣ`. -/
@[simp]
theorem cubingUnitHom_quotient_ker_equiv_range_mk (q : ℕ) (k : (ZMod q)ˣ) :
    ((cubingUnitHom_quotient_ker_equiv_range q (QuotientGroup.mk k) :
      (cubingUnitHom q).range) : (ZMod q)ˣ) = k ^ 3 := by
  rfl

/-- For a rational prime `q` satisfying `q ≡ 2 (mod 3)`, `3 ∤ q - 1 = |(ZMod q)ˣ|`, so the kernel
of `cubingUnitHom q` is trivial. -/
theorem cubingUnitHom_ker_eq_bot {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    (cubingUnitHom q).ker = ⊥ := by
  have _ : Fact q.Prime := ⟨hq⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro k hk
  rw [MonoidHom.mem_ker, cubingUnitHom_apply] at hk
  have hdvd3 : orderOf k ∣ 3 := orderOf_dvd_of_pow_eq_one hk
  have hdvd_card : orderOf k ∣ q - 1 := by
    have hd := orderOf_dvd_card (x := k)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3 with h1 | h3
  · exact orderOf_eq_one_iff.mp h1
  · rw [h3] at hdvd_card
    omega

/-- For a rational prime `q` satisfying `q ≡ 2 (mod 3)`, `cubingUnitHom q` is surjective because
`|Im(φ)| = |(ZMod q)ˣ ⧸ Ker(φ)| = |(ZMod q)ˣ|` by the First Isomorphism Theorem and triviality of
`Ker(φ)`. -/
theorem cubingUnitHom_surjective {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    Function.Surjective (cubingUnitHom q) := by
  have _ : Fact q.Prime := ⟨hq⟩
  rw [← MonoidHom.range_eq_top]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (cubingUnitHom q).ker
  have hker_card : Nat.card (cubingUnitHom q).ker = 1 := by
    rw [cubingUnitHom_ker_eq_bot hq hq3, Subgroup.card_bot]
  have hquot_card :
      Nat.card (cubingUnitHom q).range = Nat.card ((ZMod q)ˣ ⧸ (cubingUnitHom q).ker) :=
    Nat.card_congr (cubingUnitHom_quotient_ker_equiv_range q).symm.toEquiv
  have hrange_card : Nat.card (cubingUnitHom q).range = Nat.card (ZMod q)ˣ := by
    rw [hquot_card, hlag, hker_card, mul_one]
  exact Subgroup.eq_top_of_card_eq _ hrange_card

/-- If `q ≡ 2 (mod 3)` is a rational prime, then every integer `a` is a cubic residue modulo `q`. -/
theorem every_int_is_cubic_residue_of_prime_mod_three_eq_two {q : ℕ} (hq : q.Prime)
    (hq3 : q % 3 = 2) (a : ℤ) : ∃ x : ℤ, x ^ 3 ≡ a [ZMOD q] := by
  have _ : Fact q.Prime := ⟨hq⟩
  by_cases ha0 : (a : ZMod q) = 0
  · refine ⟨0, (ZMod.intCast_eq_intCast_iff _ _ q).mp ?_⟩
    simp [ha0]
  · obtain ⟨k, hk⟩ := cubingUnitHom_surjective hq hq3 (Units.mk0 (a : ZMod q) ha0)
    refine ⟨((k : ZMod q).val : ℤ), (ZMod.intCast_eq_intCast_iff _ _ q).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact congrArg Units.val hk

/-- For every odd rational prime `q` satisfying `q ≡ 2 (mod 3)`, `2` is a cubic residue modulo `q`
and its cubic residue symbol `(2 / q)_3` in `𝓞 K` equals `1`. -/
theorem powerResidueSymbolIdeal_two_inert_prime_eq_one {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (hq2 : q ≠ 2) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {(q : 𝓞 K)}) 3 (Ideal.Quotient.mk _ 2) = 1 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hq_sp : Prime (q : 𝓞 K) ∧ TauCeti.IsPrimaryEisenstein (q : 𝓞 K) :=
    isStrictPrimary_natCast_of_prime_mod_three_eq_two hq hq3
  have hndvd : ¬((q : 𝓞 K) ∣ 2) := fun hdvd ↦ by
    have ha := (intCast_dvd_iff_eisensteinIntEquiv hζ q (2 : 𝓞 K)).mp (by simpa using hdvd) |>.1
    rw [show (2 : 𝓞 K) = ((2 : ℤ) : 𝓞 K) + (0 : ℤ) * hζ.toInteger by simp,
      eisensteinIntEquiv_symm_add_mul] at ha
    have hq_dvd2 : q ∣ 2 := Int.ofNat_dvd.mp ha
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hq_dvd2 with hq1 | hq_eq2
    · exact hq.ne_one hq1
    · exact hq2 hq_eq2
  rw [Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hq_sp.1
    hq_sp.2.absNorm_span_singleton_coprime_three hndvd]
  obtain ⟨x, hx⟩ := every_int_is_cubic_residue_of_prime_mod_three_eq_two hq hq3 2
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ x ^ 3 - 2 := hx.symm.dvd
  exact ⟨(x : 𝓞 K), ⟨(c : 𝓞 K), by exact_mod_cast hc⟩⟩

/-- Complete verification of the cubic residue table `0 ^ 3, 1 ^ 3, ..., 10 ^ 3` modulo `11`
(including `7 ^ 3 ≡ 2 (mod 11)` and surjectivity of cubing on `ZMod 11`), together with the
evaluation `(2 / q)_3 = 1` in `𝓞 (CyclotomicField 3 ℚ)` for every odd rational prime
`q ≡ 2 (mod 3)`. -/
theorem example_eleven_cubic_residues :
    Nat.Prime 11 ∧ 11 % 3 = 2 ∧
      ((0 : ℤ) ^ 3 ≡ 0 [ZMOD 11] ∧ (1 : ℤ) ^ 3 ≡ 1 [ZMOD 11] ∧
        (2 : ℤ) ^ 3 ≡ 8 [ZMOD 11] ∧ (3 : ℤ) ^ 3 ≡ 5 [ZMOD 11] ∧
        (4 : ℤ) ^ 3 ≡ 9 [ZMOD 11] ∧ (5 : ℤ) ^ 3 ≡ 4 [ZMOD 11] ∧
        (6 : ℤ) ^ 3 ≡ 7 [ZMOD 11] ∧ (7 : ℤ) ^ 3 ≡ 2 [ZMOD 11] ∧
        (8 : ℤ) ^ 3 ≡ 6 [ZMOD 11] ∧ (9 : ℤ) ^ 3 ≡ 3 [ZMOD 11] ∧
        (10 : ℤ) ^ 3 ≡ 10 [ZMOD 11]) ∧
      Function.Surjective (fun x : ZMod 11 ↦ x ^ 3) ∧
      Ideal.powerResidueSymbolIdeal (Ideal.span {(11 : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ 2) = 1 ∧
      ∀ {q : ℕ}, q.Prime → q % 3 = 2 → q ≠ 2 →
        Ideal.powerResidueSymbolIdeal (Ideal.span {(q : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ 2) = 1 := by
  refine ⟨by decide, by decide, by decide, ?_,
    powerResidueSymbolIdeal_two_inert_prime_eq_one (by decide) (by decide) (by decide),
    fun hq hq3 hq2 ↦ powerResidueSymbolIdeal_two_inert_prime_eq_one hq hq3 hq2⟩
  intro y
  obtain ⟨x, hx⟩ :=
    every_int_is_cubic_residue_of_prime_mod_three_eq_two (by decide : Nat.Prime 11) (by decide)
      y.val
  refine ⟨(x : ZMod 11), ?_⟩
  have hz := (ZMod.intCast_eq_intCast_iff (x ^ 3) y.val 11).mpr hx
  push_cast at hz
  rwa [ZMod.natCast_zmod_val] at hz

end RationalCaseModThreeEqTwo

/-! ### Section 6: Associate Invariance and Solvability of `x ^ 3 ≡ 2 (mod π)` -/

section ComplexCaseModTwo

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- Solvability of the cubic congruence `x ^ 3 ≡ α (mod π)` in `𝓞 K` is invariant under replacing
the modulus `π` by any unit-associate `π'`. -/
theorem exists_cube_congr_iff_of_associated {α π π' : 𝓞 K} (h : Associated π π') :
    (∃ x : 𝓞 K, π ∣ x ^ 3 - α) ↔ (∃ x : 𝓞 K, π' ∣ x ^ 3 - α) :=
  exists_congr fun _ ↦ h.dvd_iff_dvd_left

/-- Coordinate characterization of `π ≡ 1 (mod 2)` in `𝓞 K`: `2` divides `π - 1` if and only if
`((eisensteinIntEquiv hζ).symm π).re` is odd (`≡ 1 (mod 2)`) and
`((eisensteinIntEquiv hζ).symm π).im` is even (`≡ 0 (mod 2)`). -/
theorem two_dvd_sub_one_iff_coords {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (π : 𝓞 K) :
    (2 : 𝓞 K) ∣ π - 1 ↔
      ((eisensteinIntEquiv hζ).symm π).re ≡ 1 [ZMOD 2] ∧
        ((eisensteinIntEquiv hζ).symm π).im ≡ 0 [ZMOD 2] := by
  rw [show (2 : 𝓞 K) = ((2 : ℤ) : 𝓞 K) by norm_num, intCast_dvd_iff_eisensteinIntEquiv hζ,
    map_sub, map_one]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.im_one, Int.modEq_iff_dvd]
  exact and_congr ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩⟩
    ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩⟩

/-- For any primary prime `π ∈ 𝓞 K` (`π ≡ ±1 (mod 3)`) of norm distinct from `4 = N(2)`, the
cubic congruence `x ^ 3 ≡ 2 (mod π)` is solvable in `𝓞 K` if and only if `π ≡ 1 (mod 2)`, proved
via the Law of Cubic Reciprocity `(2 / π)_3 = (π / 2)_3` and Euler's congruence
`π ^ ((N(2) - 1) / 3) = π` modulo `2`. -/
theorem cubic_congr_two_solvable_iff_mod_two_of_isPrimary {π : 𝓞 K} (hπ : Prime π)
    (hprim : TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π))
    (hne4 : Algebra.norm ℤ π ≠ 4) :
    (∃ x : 𝓞 K, π ∣ x ^ 3 - 2) ↔ (2 : 𝓞 K) ∣ π - 1 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have h2sp : Prime (2 : 𝓞 K) ∧ TauCeti.IsPrimaryEisenstein (2 : 𝓞 K) :=
    isStrictPrimary_natCast_of_prime_mod_three_eq_two (by decide) (by decide)
  have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
    rw [show (2 : 𝓞 K) = ((2 : ℤ) : 𝓞 K) + (0 : ℤ) * hζ.toInteger by simp,
      hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hndvd_π_2 : ¬(π ∣ (2 : 𝓞 K)) := fun ⟨c, hc⟩ ↦ by
    have hc_unit : IsUnit c :=
      (h2sp.1.irreducible.isUnit_or_isUnit hc).resolve_left hπ.not_isUnit
    apply hne4
    have hmul : Algebra.norm ℤ (2 : 𝓞 K) = Algebra.norm ℤ π * Algebra.norm ℤ c := by
      rw [hc, map_mul]
    rw [hnorm2, (isUnit_iff_norm_eq_one c).mp hc_unit, mul_one] at hmul
    exact hmul.symm
  have hπ_cop : (Ideal.absNorm (Ideal.span {π})).Coprime 3 := by
    rcases hprim with hp | hp
    · exact hp.absNorm_span_singleton_coprime_three
    · rw [← Ideal.span_singleton_neg]
      exact hp.absNorm_span_singleton_coprime_three
  let P2 : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have _ : P2.IsMaximal := isMaximal_span_singleton_of_prime h2sp.1
  have hP2_cop : (Ideal.absNorm P2).Coprime 3 := h2sp.2.absNorm_span_singleton_coprime_three
  have hP2_norm : Ideal.absNorm P2 = 4 := by
    rw [Ideal.absNorm_span_singleton, hnorm2]
    decide
  rw [← Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hπ hπ_cop hndvd_π_2,
    ← cubic_reciprocity_of_isPrimaryEisenstein_or_neg h2sp.1 hπ (Or.inl h2sp.2) hprim
      (hnorm2 ▸ hne4.symm),
    Ideal.powerResidueSymbolIdeal_of_isMaximal,
    Ideal.powerResidueSymbol_eq_iff hP2_cop (one_pow 3), hP2_norm]
  change Ideal.Quotient.mk P2 1 = Ideal.Quotient.mk P2 π ^ 1 ↔ (2 : 𝓞 K) ∣ π - 1
  rw [pow_one, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

/-- Coordinate form of `cubic_congr_two_solvable_iff_mod_two_of_isPrimary`: for any primary prime
`π = a + b * ω` in `𝓞 K` (`π ≡ ±1 (mod 3)`) of norm distinct from `4`, `x ^ 3 ≡ 2 (mod π)` is
solvable if and only if `a ≡ 1 (mod 2)` and `b ≡ 0 (mod 2)`. -/
theorem cubic_congr_two_solvable_iff_coords_of_isPrimary {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {π : 𝓞 K} (hπ : Prime π)
    (hprim : TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π))
    (hne4 : Algebra.norm ℤ π ≠ 4) :
    (∃ x : 𝓞 K, π ∣ x ^ 3 - 2) ↔
      ((eisensteinIntEquiv hζ).symm π).re ≡ 1 [ZMOD 2] ∧
        ((eisensteinIntEquiv hζ).symm π).im ≡ 0 [ZMOD 2] :=
  (cubic_congr_two_solvable_iff_mod_two_of_isPrimary hπ hprim hne4).trans
    (two_dvd_sub_one_iff_coords hζ π)

end ComplexCaseModTwo

end Papers.arxiv_2410_21646

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Ziling Heng, Chengju Li,
   Cunsheng Ding, "More MDS codes of non-Reed-Solomon type", arXiv:2401.03391 (v1),
   https://arxiv.org/abs/2401.03391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03391.Applications
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.ZMod
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Concrete Finite-Field Examples and Non-Vacuity Witnesses

This module formalizes all concrete finite-field examples (Examples 1–7) and Theorem 13
non-vacuity witnesses from Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding,
*"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`), over canonical Mathlib
finite fields (`GaloisField 2 2`, `ZMod 5`, `ZMod 7`, `GaloisField 2 3`, `GaloisField 3 2`)
under standard Lean axioms:
* Ring-homomorphism transfer of `IsC2MDSCondition` (`isC2MDSCondition_map_iff`) and existence of
  primitive roots with minimal polynomials in `GaloisField 2 2`, `GaloisField 2 3`, and
  `GaloisField 3 2` (`exists_primitive_gf4`, `exists_primitive_gf8`, `exists_primitive_gf9`).
* Section IV Examples 1–4 (`example1_isMDS_and_not_isEquivalentReedSolomon_gf4`,
  `example1_unique_params_gf4`, `example1_displayedMatrix`,
  `example1_isPermutationEquivalent_displayedMatrix_gf4`,
  `example2_isMDS_and_not_isEquivalentReedSolomon_zmod5`, `example3_isMDS_zmod7`,
  `example3_card_mds_triples_zmod7`, `example3_not_isMonomialEquivalent_zmod7`,
  `example4_1_isMDS_and_not_isEquivalentReedSolomon_gf8`, `example4_2_isMDS_gf8`,
  `example4_3_isMDS_and_not_isEquivalentReedSolomon_gf8`).
* Section VI.A Examples 5–7, including the counterexample and repairs for Example 5
  (`counterexample_example5_printed_not_isMDS`, `counterexample_example5_printed_gf8`,
  `example5_repaired_params_gf8`, `example5_repaired_locus_gf8`,
  `example6_coveringRadius_and_isDeepHole_gf9`, `example7_not_isMDS_zmod5`,
  `example7_coveringRadius_zmod5`).
* Section VI.B Theorem 13 non-vacuity witnesses
  (`isOptimallyExtendable_grsVandermonde_three_gf8`,
  `isAlmostOptimallyExtendable_grsVandermonde_three_zmod5`).

## Source correspondence

* `main.tex`: Section IV Examples 1–4 (lines 549–626) and
  Section VI.A Examples 5–7 (lines 812–825), plus Section VI.B Theorem 13 (lines 830–896).

## Formalization Notes

* Example 5 (`main.tex` lines 812–815): the printed parameters $(\delta, \tau, \pi) =
  (w^2, w^2, w^5)$ at $\mathbf{a} = (0, 1, w, w^2)$ fail Condition (1) of Theorem 7; see
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_03391

open Finset Function Matrix TauCeti CodingTheory
open scoped Matrix

local instance instFactPrimeFiveExamples : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance instFactPrimeSevenExamples : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Local `Fintype` instance on `GaloisField 2 3` for finite-field examples. -/
local instance instFintypeGF8Examples : Fintype (GaloisField 2 3) := Fintype.ofFinite _
/-- Local `Fintype` instance on `GaloisField 3 2` for finite-field examples. -/
local instance instFintypeGF9Examples : Fintype (GaloisField 3 2) := Fintype.ofFinite _
/-- Local classical `DecidableEq` instance on `GaloisField 2 2`. -/
local instance instDecidableEqGF4Examples : DecidableEq (GaloisField 2 2) := Classical.decEq _
/-- Local classical `DecidableEq` instance on `GaloisField 2 3`. -/
local instance instDecidableEqGF8Examples : DecidableEq (GaloisField 2 3) := Classical.decEq _
/-- Local classical `DecidableEq` instance on `GaloisField 3 2`. -/
local instance instDecidableEqGF9Examples : DecidableEq (GaloisField 3 2) := Classical.decEq _

/-! ### 1. Ring-homomorphism transfer and private decidable finite-field models -/

/-- `IsC2MDSCondition` is invariant under pushing evaluation points and parameters forward along
an injective ring homomorphism `f : K →+* F`. -/
theorem isC2MDSCondition_map_iff {K F : Type*} [CommSemiring K] [CommSemiring F]
    {f : K →+* F} (hf : Function.Injective f) {n : ℕ}
    (α : Fin n → K) (δ τ π : K) (k : ℕ) :
    IsC2MDSCondition (f ∘ α) (f δ) (f τ) (f π) k ↔ IsC2MDSCondition α δ τ π k := by
  have hsum : ∀ I : Finset (Fin n), subsetSum (f ∘ α) I = f (subsetSum α I) := fun I ↦ by
    simp [subsetSum_def, map_sum]
  have hsq : ∀ I : Finset (Fin n), subsetSqSum (f ∘ α) I = f (subsetSqSum α I) := fun I ↦ by
    simp [subsetSqSum_def, map_sum, map_pow]
  have hpair : ∀ I : Finset (Fin n),
      subsetPairProdSum (f ∘ α) I = f (subsetPairProdSum α I) := fun I ↦ by
    simp [subsetPairProdSum_def, map_sum, map_mul]
  simp only [isC2MDSCondition_iff, isSumAvoidingSet_iff, hsum, hsq, hpair, ← map_mul, ← map_add,
    hf.ne_iff]

private lemma isC2MDSCondition_iff_explicit {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : IsC2MDSCondition α δ τ π k ↔
      (∀ I : Finset (Fin n), I.card = k - 1 → ∑ i ∈ I, α i ≠ δ) ∧
      (∀ I : Finset (Fin n), I.card = k - 2 → ∑ i ∈ I, α i ≠ τ) ∧
      (∀ I : Finset (Fin n), I.card = k - 1 →
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), α i * α j) + π ≠ τ * ∑ i ∈ I, α i) ∧
      (∀ I : Finset (Fin n), I.card = k - 2 →
        π + δ * (∑ i ∈ I, α i) ≠
          τ * δ + (∑ i ∈ I, α i ^ 2) +
            ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), α i * α j) := by
  simp only [isC2MDSCondition_iff, isSumAvoidingSet_iff, subsetSum_def, subsetSqSum_def,
    subsetPairProdSum_def]

@[ext] private structure PrivQuad (R : Type*) where
  a0 : R
  a1 : R
  deriving DecidableEq

private def privQuadEquivProd (R : Type*) : PrivQuad R ≃ R × R :=
  ⟨fun x ↦ (x.a0, x.a1), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFintypePrivQuad {R : Type*} [Fintype R] : Fintype (PrivQuad R) :=
  Fintype.ofEquiv (R × R) (privQuadEquivProd R).symm

private instance instZeroPrivQuad {R : Type*} [Zero R] : Zero (PrivQuad R) := ⟨⟨0, 0⟩⟩
private instance instOnePrivQuad {R : Type*} [Zero R] [One R] : One (PrivQuad R) := ⟨⟨1, 0⟩⟩
private instance instAddPrivQuad {R : Type*} [Add R] : Add (PrivQuad R) :=
  ⟨fun x y ↦ ⟨x.a0 + y.a0, x.a1 + y.a1⟩⟩
private instance instNegPrivQuad {R : Type*} [Neg R] : Neg (PrivQuad R) :=
  ⟨fun x ↦ ⟨-x.a0, -x.a1⟩⟩
private instance instSubPrivQuad {R : Type*} [Sub R] : Sub (PrivQuad R) :=
  ⟨fun x y ↦ ⟨x.a0 - y.a0, x.a1 - y.a1⟩⟩
private instance instMulPrivQuad {R : Type*} [Add R] [Mul R] : Mul (PrivQuad R) :=
  ⟨fun x y ↦ ⟨x.a0 * y.a0 + x.a1 * y.a1, x.a0 * y.a1 + x.a1 * y.a0 + x.a1 * y.a1⟩⟩

private abbrev PrivGF4 : Type := PrivQuad (ZMod 2)

private instance instCommRingPrivGF4 : CommRing PrivGF4 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc := (by decide); zero_add := (by decide); add_zero := (by decide)
  neg_add_cancel := (by decide); add_comm := (by decide); mul_assoc := (by decide)
  one_mul := (by decide); mul_one := (by decide); left_distrib := (by decide)
  right_distrib := (by decide); zero_mul := (by decide); mul_zero := (by decide)
  mul_comm := (by decide); sub_eq_add_neg := (by decide)

private instance instFieldPrivGF4 : Field PrivGF4 where
  inv x := x * x
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := (by decide)
  inv_zero := (by decide)
  nnqsmul := _; qsmul := _

private def privGF4W : PrivGF4 := ⟨0, 1⟩

private abbrev PrivGF9 : Type := PrivQuad (ZMod 3)

private instance instCommRingPrivGF9 : CommRing PrivGF9 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc := (by decide); zero_add := (by decide); add_zero := (by decide)
  neg_add_cancel := (by decide); add_comm := (by decide); mul_assoc := (by decide)
  one_mul := (by decide); mul_one := (by decide); left_distrib := (by decide)
  right_distrib := (by decide); zero_mul := (by decide); mul_zero := (by decide)
  mul_comm := (by decide); sub_eq_add_neg := (by decide)

private instance instFieldPrivGF9 : Field PrivGF9 where
  inv x := let d := x.a0 * x.a0 + x.a0 * x.a1 - x.a1 * x.a1; ⟨d * (x.a0 + x.a1), -d * x.a1⟩
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := (by decide)
  inv_zero := (by decide)
  nnqsmul := _; qsmul := _

private def privGF9W : PrivGF9 := ⟨0, 1⟩

@[ext] private structure PrivCubic (R : Type*) where
  a0 : R
  a1 : R
  a2 : R
  deriving DecidableEq

private def privCubicEquivProd (R : Type*) : PrivCubic R ≃ R × R × R :=
  ⟨fun x ↦ (x.a0, x.a1, x.a2), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFintypePrivCubic {R : Type*} [Fintype R] : Fintype (PrivCubic R) :=
  Fintype.ofEquiv (R × R × R) (privCubicEquivProd R).symm

private instance instZeroPrivCubic {R : Type*} [Zero R] : Zero (PrivCubic R) := ⟨⟨0, 0, 0⟩⟩
private instance instOnePrivCubic {R : Type*} [Zero R] [One R] : One (PrivCubic R) := ⟨⟨1, 0, 0⟩⟩
private instance instAddPrivCubic {R : Type*} [Add R] : Add (PrivCubic R) :=
  ⟨fun x y ↦ ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩⟩
private instance instNegPrivCubic {R : Type*} [Neg R] : Neg (PrivCubic R) :=
  ⟨fun x ↦ ⟨-x.a0, -x.a1, -x.a2⟩⟩
private instance instSubPrivCubic {R : Type*} [Sub R] : Sub (PrivCubic R) :=
  ⟨fun x y ↦ ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2⟩⟩
private instance instMulPrivCubic {R : Type*} [Add R] [Mul R] : Mul (PrivCubic R) :=
  ⟨fun x y ↦ ⟨x.a0 * y.a0 + x.a1 * y.a2 + x.a2 * y.a1,
    x.a0 * y.a1 + x.a1 * y.a0 + x.a1 * y.a2 + x.a2 * y.a1 + x.a2 * y.a2,
    x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 + x.a2 * y.a2⟩⟩

private abbrev PrivGF8 : Type := PrivCubic (ZMod 2)

private lemma privGF8_add_assoc : ∀ a b c : PrivGF8, a + b + c = a + (b + c) := by decide
private lemma privGF8_mul_assoc : ∀ a b c : PrivGF8, a * b * c = a * (b * c) := by decide
private lemma privGF8_left_distrib : ∀ a b c : PrivGF8, a * (b + c) = a * b + a * c := by decide
private lemma privGF8_right_distrib : ∀ a b c : PrivGF8, (a + b) * c = a * c + b * c := by decide

private instance instCommRingPrivGF8 : CommRing PrivGF8 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc := privGF8_add_assoc; zero_add := (by decide); add_zero := (by decide)
  neg_add_cancel := (by decide); add_comm := (by decide); mul_assoc := privGF8_mul_assoc
  one_mul := (by decide); mul_one := (by decide); left_distrib := privGF8_left_distrib
  right_distrib := privGF8_right_distrib; zero_mul := (by decide); mul_zero := (by decide)
  mul_comm := (by decide); sub_eq_add_neg := (by decide)

private instance instFieldPrivGF8 : Field PrivGF8 where
  inv x := let x2 := x * x; let x4 := x2 * x2; x2 * x4
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := (by decide)
  inv_zero := (by decide)
  nnqsmul := _; qsmul := _

private def privGF8Gamma : PrivGF8 := ⟨0, 1, 0⟩

private def privGF4Hom (w : GaloisField 2 2) (hw : w ^ 2 + w + 1 = 0) :
    PrivGF4 →+* GaloisField 2 2 where
  toFun x := algebraMap (ZMod 2) (GaloisField 2 2) x.a0 +
    algebraMap (ZMod 2) (GaloisField 2 2) x.a1 * w
  map_one' := by change algebraMap (ZMod 2) _ 1 + algebraMap (ZMod 2) _ 0 * w = 1; simp
  map_zero' := by change algebraMap (ZMod 2) _ 0 + algebraMap (ZMod 2) _ 0 * w = 0; simp
  map_add' x y := by
    change algebraMap (ZMod 2) _ (x.a0 + y.a0) + algebraMap (ZMod 2) _ (x.a1 + y.a1) * w = _
    simp only [map_add]; ring
  map_mul' x y := by
    change algebraMap (ZMod 2) _ (x.a0 * y.a0 + x.a1 * y.a1) +
      algebraMap (ZMod 2) _ (x.a0 * y.a1 + x.a1 * y.a0 + x.a1 * y.a1) * w = _
    have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
    let f := algebraMap (ZMod 2) (GaloisField 2 2)
    simp only [map_add, map_mul]
    linear_combination -(f x.a1 * f y.a1) * hw + (f x.a1 * f y.a1 * (w + 1)) * h2

private lemma privGF4Hom_w (w : GaloisField 2 2) (hw : w ^ 2 + w + 1 = 0) :
    privGF4Hom w hw privGF4W = w := by simp [privGF4Hom, privGF4W]

private def privGF4Equiv (w : GaloisField 2 2) (hw : w ^ 2 + w + 1 = 0) :
    PrivGF4 ≃+* GaloisField 2 2 :=
  RingEquiv.ofBijective (privGF4Hom w hw) <| by
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    have hcard : Fintype.card PrivGF4 = Fintype.card (GaloisField 2 2) := by
      rw [Fintype.card_eq_nat_card (α := GaloisField 2 2), GaloisField.card 2 2 (by decide)]; decide
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨(privGF4Hom w hw).injective, hcard⟩

private def privGF8Hom (γ : GaloisField 2 3) (hγ : γ ^ 3 + γ + 1 = 0) :
    PrivGF8 →+* GaloisField 2 3 where
  toFun x := algebraMap (ZMod 2) (GaloisField 2 3) x.a0 +
    algebraMap (ZMod 2) (GaloisField 2 3) x.a1 * γ +
    algebraMap (ZMod 2) (GaloisField 2 3) x.a2 * γ ^ 2
  map_one' := by
    change algebraMap (ZMod 2) _ 1 + algebraMap (ZMod 2) _ 0 * γ +
      algebraMap (ZMod 2) _ 0 * γ ^ 2 = 1; simp
  map_zero' := by
    change algebraMap (ZMod 2) _ 0 + algebraMap (ZMod 2) _ 0 * γ +
      algebraMap (ZMod 2) _ 0 * γ ^ 2 = 0; simp
  map_add' x y := by
    change algebraMap (ZMod 2) _ (x.a0 + y.a0) + algebraMap (ZMod 2) _ (x.a1 + y.a1) * γ +
      algebraMap (ZMod 2) _ (x.a2 + y.a2) * γ ^ 2 = _
    simp only [map_add]; ring
  map_mul' x y := by
    change algebraMap (ZMod 2) _ (x.a0 * y.a0 + x.a1 * y.a2 + x.a2 * y.a1) +
      algebraMap (ZMod 2) _ (x.a0 * y.a1 + x.a1 * y.a0 + x.a1 * y.a2 + x.a2 * y.a1 +
        x.a2 * y.a2) * γ +
      algebraMap (ZMod 2) _ (x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 + x.a2 * y.a2) * γ ^ 2 = _
    have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
    let f := algebraMap (ZMod 2) (GaloisField 2 3)
    simp only [map_add, map_mul]
    linear_combination -(f x.a1 * f y.a2 + f x.a2 * f y.a1 + f x.a2 * f y.a2 * γ) * hγ +
      ((f x.a1 * f y.a2 + f x.a2 * f y.a1) * (γ + 1) + f x.a2 * f y.a2 * (γ ^ 2 + γ)) * h2

private lemma privGF8Hom_gamma (γ : GaloisField 2 3) (hγ : γ ^ 3 + γ + 1 = 0) :
    privGF8Hom γ hγ privGF8Gamma = γ := by simp [privGF8Hom, privGF8Gamma]

private lemma privGF8Hom_pow (γ : GaloisField 2 3) (hγ : γ ^ 3 + γ + 1 = 0) (k : ℕ) :
    privGF8Hom γ hγ (privGF8Gamma ^ k) = γ ^ k := by
  rw [map_pow, privGF8Hom_gamma]

private def privGF9Hom (w : GaloisField 3 2) (hw : w ^ 2 + 2 * w + 2 = 0) :
    PrivGF9 →+* GaloisField 3 2 where
  toFun x := algebraMap (ZMod 3) (GaloisField 3 2) x.a0 +
    algebraMap (ZMod 3) (GaloisField 3 2) x.a1 * w
  map_one' := by change algebraMap (ZMod 3) _ 1 + algebraMap (ZMod 3) _ 0 * w = 1; simp
  map_zero' := by change algebraMap (ZMod 3) _ 0 + algebraMap (ZMod 3) _ 0 * w = 0; simp
  map_add' x y := by
    change algebraMap (ZMod 3) _ (x.a0 + y.a0) + algebraMap (ZMod 3) _ (x.a1 + y.a1) * w = _
    simp only [map_add]; ring
  map_mul' x y := by
    change algebraMap (ZMod 3) _ (x.a0 * y.a0 + x.a1 * y.a1) +
      algebraMap (ZMod 3) _ (x.a0 * y.a1 + x.a1 * y.a0 + x.a1 * y.a1) * w = _
    have h3 : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
    let f := algebraMap (ZMod 3) (GaloisField 3 2)
    simp only [map_add, map_mul]
    linear_combination -(f x.a1 * f y.a1) * hw + (f x.a1 * f y.a1 * (w + 1)) * h3

private lemma privGF9Hom_w (w : GaloisField 3 2) (hw : w ^ 2 + 2 * w + 2 = 0) :
    privGF9Hom w hw privGF9W = w := by simp [privGF9Hom, privGF9W]

private lemma privGF9Hom_pow (w : GaloisField 3 2) (hw : w ^ 2 + 2 * w + 2 = 0) (k : ℕ) :
    privGF9Hom w hw (privGF9W ^ k) = w ^ k := by
  rw [map_pow, privGF9Hom_w]

/-- Existence of a primitive element $w \in \mathrm{GF}(4)$ satisfying $w^2 + w + 1 = 0$. -/
theorem exists_primitive_gf4 :
    ∃ w : GaloisField 2 2, IsPrimitiveRoot w 3 ∧ w ^ 2 + w + 1 = 0 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card PrivGF4 = Fintype.card (GaloisField 2 2) := by
    rw [Fintype.card_eq_nat_card (α := GaloisField 2 2), GaloisField.card 2 2 (by decide)]; decide
  let e : PrivGF4 ≃+* GaloisField 2 2 := FiniteField.ringEquivOfCardEq hcard
  have hprim : IsPrimitiveRoot privGF4W 3 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : privGF4W ^ (l % 3) = 1 := by
      have hdiv := Nat.div_add_mod l 3
      rw [← hdiv, pow_add, pow_mul, show privGF4W ^ 3 = 1 by decide, one_pow, one_mul] at hl
      exact hl
    have h0 : ∀ r : Fin 3, privGF4W ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (h0 ⟨l % 3, Nat.mod_lt l (by decide)⟩ hmod)
  refine ⟨e privGF4W, hprim.map_of_injective e.injective, ?_⟩
  have hpoly : privGF4W ^ 2 + privGF4W + 1 = 0 := by decide
  simpa [map_add, map_pow, map_one, map_zero] using congrArg e hpoly

/-- Existence of a primitive element $\gamma \in \mathrm{GF}(8)$ satisfying
$\gamma^3 + \gamma + 1 = 0$. -/
theorem exists_primitive_gf8 :
    ∃ γ : GaloisField 2 3, IsPrimitiveRoot γ 7 ∧ γ ^ 3 + γ + 1 = 0 := by
  have hcard : Fintype.card PrivGF8 = Fintype.card (GaloisField 2 3) := by
    rw [Fintype.card_eq_nat_card (α := GaloisField 2 3), GaloisField.card 2 3 (by decide)]; decide
  let e : PrivGF8 ≃+* GaloisField 2 3 := FiniteField.ringEquivOfCardEq hcard
  have hprim : IsPrimitiveRoot privGF8Gamma 7 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : privGF8Gamma ^ (l % 7) = 1 := by
      have hdiv := Nat.div_add_mod l 7
      rw [← hdiv, pow_add, pow_mul, show privGF8Gamma ^ 7 = 1 by decide, one_pow, one_mul] at hl
      exact hl
    have h0 : ∀ r : Fin 7, privGF8Gamma ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (h0 ⟨l % 7, Nat.mod_lt l (by decide)⟩ hmod)
  refine ⟨e privGF8Gamma, hprim.map_of_injective e.injective, ?_⟩
  have hpoly : privGF8Gamma ^ 3 + privGF8Gamma + 1 = 0 := by decide
  simpa [map_add, map_pow, map_one, map_zero] using congrArg e hpoly

/-- Existence of a primitive element $w \in \mathrm{GF}(9)$ satisfying $w^2 + 2w + 2 = 0$. -/
theorem exists_primitive_gf9 :
    ∃ w : GaloisField 3 2, IsPrimitiveRoot w 8 ∧ w ^ 2 + 2 * w + 2 = 0 := by
  have hcard : Fintype.card PrivGF9 = Fintype.card (GaloisField 3 2) := by
    rw [Fintype.card_eq_nat_card (α := GaloisField 3 2), GaloisField.card 3 2 (by decide)]; decide
  let e : PrivGF9 ≃+* GaloisField 3 2 := FiniteField.ringEquivOfCardEq hcard
  have hprim : IsPrimitiveRoot privGF9W 8 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : privGF9W ^ (l % 8) = 1 := by
      have hdiv := Nat.div_add_mod l 8
      rw [← hdiv, pow_add, pow_mul, show privGF9W ^ 8 = 1 by decide, one_pow, one_mul] at hl
      exact hl
    have h0 : ∀ r : Fin 8, privGF9W ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (h0 ⟨l % 8, Nat.mod_lt l (by decide)⟩ hmod)
  refine ⟨e privGF9W, hprim.map_of_injective e.injective, ?_⟩
  have hpoly : privGF9W ^ 2 + 2 * privGF9W + 2 = 0 := by decide
  simpa [map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg e hpoly

/-! ### 2. Section IV: Examples 1–4 -/

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

private lemma fin6_cases (j : Fin 6) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  rcases j with ⟨_ | _ | _ | _ | _ | _ | j, hj⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

private lemma c2Matrix_three_col_eval {F : Type*} [CommSemiring F]
    (α : Fin 3 → F) (δ τ π : F) (r : Fin 3) :
    c2Matrix α δ τ π 3 r 0 = α 0 ^ (r : ℕ) ∧
    c2Matrix α δ τ π 3 r 1 = α 1 ^ (r : ℕ) ∧
    c2Matrix α δ τ π 3 r 2 = α 2 ^ (r : ℕ) ∧
    c2Matrix α δ τ π 3 r 3 = (if (r : ℕ) = 2 then 1 else 0) ∧
    c2Matrix α δ τ π 3 r 4 = (if (r : ℕ) = 1 then 1 else if (r : ℕ) = 2 then δ else 0) ∧
    c2Matrix α δ τ π 3 r 5 =
      (if (r : ℕ) = 0 then 1 else if (r : ℕ) = 1 then τ else if (r : ℕ) = 2 then π else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (c2Matrix_castSucc α δ τ π 3 r (0 : Fin 3).castSucc.castSucc).trans
      (rothLempelMatrix_castSucc_castSucc α δ 3 r 0)
  · exact (c2Matrix_castSucc α δ τ π 3 r (1 : Fin 3).castSucc.castSucc).trans
      (rothLempelMatrix_castSucc_castSucc α δ 3 r 1)
  · exact (c2Matrix_castSucc α δ τ π 3 r (2 : Fin 3).castSucc.castSucc).trans
      (rothLempelMatrix_castSucc_castSucc α δ 3 r 2)
  · exact (c2Matrix_castSucc α δ τ π 3 r (Fin.last 3).castSucc).trans
      (rothLempelMatrix_castSucc_last α δ 3 r)
  · exact (c2Matrix_castSucc α δ τ π 3 r (Fin.last 4)).trans
      (rothLempelMatrix_last α δ 3 r)
  · exact c2Matrix_last α δ τ π 3 r

private lemma not_isEquivalentReedSolomon_gf4_fin6 (C : LinearCode (GaloisField 2 2) (Fin 6)) :
    ¬ CodingTheory.IsEquivalentReedSolomon C := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  refine not_isEquivalentReedSolomon_of_card_lt C ?_
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide), Fintype.card_fin]; decide

/-- **Example 1 (Section IV, lines 549–597)**: over $\mathrm{GF}(4)$ with $w^2 + w + 1 = 0$ and
$k = n = 3$, all four listed parameter instances yield $[6, 3, 4]$ MDS codes of non-Reed–Solomon
type. -/
theorem example1_isMDS_and_not_isEquivalentReedSolomon_gf4
    {w : GaloisField 2 2} (hw : w ^ 2 + w + 1 = 0) :
    (IsMDS (c2Code (![0, 1, w] : Fin 3 → GaloisField 2 2) 0 (1 + w) w 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon
        (c2Code (![0, 1, w] : Fin 3 → GaloisField 2 2) 0 (1 + w) w 3)) ∧
    (IsMDS (c2Code (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) 0 w (1 + w) 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon
        (c2Code (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) 0 w (1 + w) 3)) ∧
    (IsMDS (c2Code (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 1 1 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon
        (c2Code (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 1 1 3)) ∧
    (IsMDS (c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 0 0 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon
        (c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 0 0 3)) := by
  let f := privGF4Hom w hw
  have hf : Function.Injective f := f.injective
  have hfw : f privGF4W = w := privGF4Hom_w w hw
  have hcomp : ∀ a b c : PrivGF4, f ∘ (![a, b, c] : Fin 3 → PrivGF4) = ![f a, f b, f c] := by
    intro a b c; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  refine ⟨⟨?_, not_isEquivalentReedSolomon_gf4_fin6 _⟩,
    ⟨?_, not_isEquivalentReedSolomon_gf4_fin6 _⟩,
    ⟨?_, not_isEquivalentReedSolomon_gf4_fin6 _⟩,
    ⟨?_, not_isEquivalentReedSolomon_gf4_fin6 _⟩⟩
  · have hα : (![0, 1, w] : Fin 3 → GaloisField 2 2) = f ∘ ![0, 1, privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl]
    simpa [map_zero, map_one, map_add, hfw] using
      (isC2MDSCondition_map_iff hf (![0, 1, privGF4W] : Fin 3 → PrivGF4) 0 (1 + privGF4W)
        privGF4W 3).mpr (by rw [isC2MDSCondition_iff_explicit]; decide)
  · have hα : (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) = f ∘ ![0, 1, 1 + privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl]
    simpa [map_zero, map_one, map_add, hfw] using
      (isC2MDSCondition_map_iff hf (![0, 1, 1 + privGF4W] : Fin 3 → PrivGF4) 0 privGF4W
        (1 + privGF4W) 3).mpr (by rw [isC2MDSCondition_iff_explicit]; decide)
  · have hα : (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) = f ∘ ![0, privGF4W, 1 + privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl]
    simpa [map_zero, map_one, map_add, hfw] using
      (isC2MDSCondition_map_iff hf (![0, privGF4W, 1 + privGF4W] : Fin 3 → PrivGF4) 0 1 1 3).mpr
        (by rw [isC2MDSCondition_iff_explicit]; decide)
  · have hα : (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) = f ∘ ![1, privGF4W, 1 + privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl]
    simpa [map_zero, map_one, map_add, hfw] using
      (isC2MDSCondition_map_iff hf (![1, privGF4W, 1 + privGF4W] : Fin 3 → PrivGF4) 0 0 0 3).mpr
        (by rw [isC2MDSCondition_iff_explicit]; decide)

/-- **Example 1 uniqueness of $(\delta, \tau, \pi)$ (Section IV, lines 552–587)**: for each of the
four evaluation loci of size $3$ in $\mathrm{GF}(4)$, the parameter triple $(\delta, \tau, \pi)$
making $\mathcal{C}_2$ MDS is uniquely determined. -/
theorem example1_unique_params_gf4
    {w : GaloisField 2 2} (hw : w ^ 2 + w + 1 = 0) (δ τ π : GaloisField 2 2) :
    (IsMDS (c2Code (![0, 1, w] : Fin 3 → GaloisField 2 2) δ τ π 3) ↔
      (δ, τ, π) = (0, 1 + w, w)) ∧
    (IsMDS (c2Code (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) δ τ π 3) ↔
      (δ, τ, π) = (0, w, 1 + w)) ∧
    (IsMDS (c2Code (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) δ τ π 3) ↔
      (δ, τ, π) = (0, 1, 1)) ∧
    (IsMDS (c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) δ τ π 3) ↔
      (δ, τ, π) = (0, 0, 0)) := by
  let e := privGF4Equiv w hw
  let f : PrivGF4 →+* GaloisField 2 2 := e.toRingHom
  have hf : Function.Injective f := e.injective
  have hfw : f privGF4W = w := privGF4Hom_w w hw
  obtain ⟨d, rfl⟩ := e.surjective δ
  obtain ⟨t, rfl⟩ := e.surjective τ
  obtain ⟨p, rfl⟩ := e.surjective π
  change (IsMDS (c2Code (![0, 1, w] : Fin 3 → GaloisField 2 2) (f d) (f t) (f p) 3) ↔
      (f d, f t, f p) = (0, 1 + w, w)) ∧
    (IsMDS (c2Code (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) (f d) (f t) (f p) 3) ↔
      (f d, f t, f p) = (0, w, 1 + w)) ∧
    (IsMDS (c2Code (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) (f d) (f t) (f p) 3) ↔
      (f d, f t, f p) = (0, 1, 1)) ∧
    (IsMDS (c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) (f d) (f t) (f p) 3) ↔
      (f d, f t, f p) = (0, 0, 0))
  have hcomp : ∀ a b c : PrivGF4, f ∘ (![a, b, c] : Fin 3 → PrivGF4) = ![f a, f b, f c] := by
    intro a b c; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  have h1 : ∀ a b c : PrivGF4, IsC2MDSCondition (![0, 1, privGF4W] : Fin 3 → PrivGF4) a b c 3 ↔
      (a, b, c) = (0, 1 + privGF4W, privGF4W) := by
    intro a b c; rw [isC2MDSCondition_iff_explicit]; revert a b c; decide
  have h2 : ∀ a b c : PrivGF4,
      IsC2MDSCondition (![0, 1, 1 + privGF4W] : Fin 3 → PrivGF4) a b c 3 ↔
        (a, b, c) = (0, privGF4W, 1 + privGF4W) := by
    intro a b c; rw [isC2MDSCondition_iff_explicit]; revert a b c; decide
  have h3 : ∀ a b c : PrivGF4,
      IsC2MDSCondition (![0, privGF4W, 1 + privGF4W] : Fin 3 → PrivGF4) a b c 3 ↔
        (a, b, c) = (0, 1, 1) := by
    intro a b c; rw [isC2MDSCondition_iff_explicit]; revert a b c; decide
  have h4 : ∀ a b c : PrivGF4,
      IsC2MDSCondition (![1, privGF4W, 1 + privGF4W] : Fin 3 → PrivGF4) a b c 3 ↔
        (a, b, c) = (0, 0, 0) := by
    intro a b c; rw [isC2MDSCondition_iff_explicit]; revert a b c; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hα : (![0, 1, w] : Fin 3 → GaloisField 2 2) = f ∘ ![0, 1, privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl,
      isC2MDSCondition_map_iff hf, h1]
    simp only [Prod.mk.injEq, ← hfw, ← map_zero f, ← map_one f, ← map_add f, hf.eq_iff]
  · have hα : (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) = f ∘ ![0, 1, 1 + privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl,
      isC2MDSCondition_map_iff hf, h2]
    simp only [Prod.mk.injEq, ← hfw, ← map_zero f, ← map_one f, ← map_add f, hf.eq_iff]
  · have hα : (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) = f ∘ ![0, privGF4W, 1 + privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl,
      isC2MDSCondition_map_iff hf, h3]
    simp only [Prod.mk.injEq, ← map_zero f, ← map_one f, hf.eq_iff]
  · have hα : (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) = f ∘ ![1, privGF4W, 1 + privGF4W] := by
      rw [hcomp]; simp [hfw]
    rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ le_rfl le_rfl,
      isC2MDSCondition_map_iff hf, h4]
    simp only [Prod.mk.injEq, ← map_zero f, hf.eq_iff]

/-- The displayed $3 \times 6$ generator matrix of the unique (up to equivalence) $[6, 3, 4]$
non-Reed–Solomon MDS code over $\mathrm{GF}(4)$ (Example 1, `main.tex` lines 591–595). -/
def example1_displayedMatrix (w : GaloisField 2 2) : Matrix (Fin 3) (Fin 6) (GaloisField 2 2) :=
  !![1, 1, 1, 0, 0, 1;
     1, w, w ^ 2, 0, 1, 0;
     1, w ^ 2, w, 1, 0, 0]

/-- Defining equation for `example1_displayedMatrix`. -/
theorem example1_displayedMatrix_def (w : GaloisField 2 2) :
    example1_displayedMatrix w = !![1, 1, 1, 0, 0, 1; 1, w, w ^ 2, 0, 1, 0; 1, w ^ 2, w, 1, 0, 0] :=
  by rfl

private lemma c2Code_shift_charTwo {F : Type*} [Field F] [CharP F 2]
    (α : Fin 3 → F) (c : F) :
    c2Code (fun i ↦ α i + c) 0 c (c ^ 2) 3 = c2Code α 0 0 0 3 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let T : Matrix (Fin 3) (Fin 3) F := !![1, 0, 0; c, 1, 0; c ^ 2, 0, 1]
  have hTT : T * T = 1 := by
    ext r j
    rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination c * h2
    · linear_combination c ^ 2 * h2
  have hTG : T * c2Matrix α 0 0 0 3 = c2Matrix (fun i ↦ α i + c) 0 c (c ^ 2) 3 := by
    have hL := c2Matrix_three_col_eval α 0 0 0
    have hR := c2Matrix_three_col_eval (fun i ↦ α i + c) 0 c (c ^ 2)
    have hT00 : T 0 0 = 1 := rfl; have hT01 : T 0 1 = 0 := rfl; have hT02 : T 0 2 = 0 := rfl
    have hT10 : T 1 0 = c := rfl; have hT11 : T 1 1 = 1 := rfl; have hT12 : T 1 2 = 0 := rfl
    have hT20 : T 2 0 = c ^ 2 := rfl; have hT21 : T 2 1 = 0 := rfl; have hT22 : T 2 2 = 1 := rfl
    ext r j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin6_cases j with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hT00, hT01, hT02, (hL 0).1, (hR 0).1]; simp
    · rw [hT00, hT01, hT02, (hL 0).2.1, (hR 0).2.1]; simp
    · rw [hT00, hT01, hT02, (hL 0).2.2.1, (hR 0).2.2.1]; simp
    · rw [hT00, hT01, hT02, (hL 0).2.2.2.1, (hR 0).2.2.2.1]; simp
    · rw [hT00, hT01, hT02, (hL 0).2.2.2.2.1, (hR 0).2.2.2.2.1]; simp
    · rw [hT00, hT01, hT02, (hL 0).2.2.2.2.2, (hR 0).2.2.2.2.2]; simp
    · rw [hT10, hT11, hT12, (hL 0).1, (hL 1).1, (hR 1).1]; simp; ring
    · rw [hT10, hT11, hT12, (hL 0).2.1, (hL 1).2.1, (hR 1).2.1]; simp; ring
    · rw [hT10, hT11, hT12, (hL 0).2.2.1, (hL 1).2.2.1, (hR 1).2.2.1]; simp; ring
    · rw [hT10, hT11, hT12, (hL 0).2.2.2.1, (hL 1).2.2.2.1, (hR 1).2.2.2.1]; simp
    · rw [hT10, hT11, hT12, (hL 0).2.2.2.2.1, (hL 1).2.2.2.2.1, (hR 1).2.2.2.2.1]; simp
    · rw [hT10, hT11, hT12, (hL 0).2.2.2.2.2, (hL 1).2.2.2.2.2, (hR 1).2.2.2.2.2]; simp
    · rw [hT20, hT21, hT22, (hL 0).1, (hL 2).1, (hR 2).1]
      simp only [Fin.val_zero, Fin.val_two, pow_zero, pow_two, mul_one, zero_mul, add_zero]
      linear_combination -(α 0 * c) * h2
    · rw [hT20, hT21, hT22, (hL 0).2.1, (hL 2).2.1, (hR 2).2.1]
      simp only [Fin.val_zero, Fin.val_two, pow_zero, pow_two, mul_one, zero_mul, add_zero]
      linear_combination -(α 1 * c) * h2
    · rw [hT20, hT21, hT22, (hL 0).2.2.1, (hL 2).2.2.1, (hR 2).2.2.1]
      simp only [Fin.val_zero, Fin.val_two, pow_zero, pow_two, mul_one, zero_mul, add_zero]
      linear_combination -(α 2 * c) * h2
    · rw [hT20, hT21, hT22, (hL 0).2.2.2.1, (hL 2).2.2.2.1, (hR 2).2.2.2.1]; simp
    · rw [hT20, hT21, hT22, (hL 0).2.2.2.2.1, (hL 2).2.2.2.2.1, (hR 2).2.2.2.2.1]; simp
    · rw [hT20, hT21, hT22, (hL 0).2.2.2.2.2, (hL 2).2.2.2.2.2, (hR 2).2.2.2.2.2]; simp
  ext x; simp only [c2Code_def, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a ᵥ* T, ?_⟩; rw [Matrix.vecMul_vecMul, hTG]
  · rintro ⟨a, rfl⟩
    refine ⟨a ᵥ* T, ?_⟩; rw [Matrix.vecMul_vecMul, ← hTG, ← Matrix.mul_assoc, hTT, Matrix.one_mul]

private lemma isPermutationEquivalent_c2Code_comp {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (σ : Equiv.Perm (Fin n)) (δ τ π : F) (k : ℕ) :
    IsPermutationEquivalent (c2Code (α ∘ σ) δ τ π k) (c2Code α δ τ π k) := by
  let e : Fin (n + 3) ≃ Fin (n + 3) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin 3))).trans finSumFinEquiv)
  have hmat : c2Matrix (α ∘ σ) δ τ π k = (c2Matrix α δ τ π k).submatrix id e := by
    ext r j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i =>
      have hi1 : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 3) = i.castSucc.castSucc.castSucc := by
        ext; simp [finSumFinEquiv]
      have hi2 : e (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 3)) =
          (σ i).castSucc.castSucc.castSucc := by
        ext; simp [e, finSumFinEquiv]
      rw [Matrix.submatrix_apply, id_eq, hi2, hi1]
      simp [c2Matrix_castSucc, rothLempelMatrix_castSucc_castSucc]
    | inr t =>
      have ht : e (finSumFinEquiv (Sum.inr t : Fin n ⊕ Fin 3)) =
          finSumFinEquiv (Sum.inr t : Fin n ⊕ Fin 3) := by simp [e]
      rcases fin3_cases t with rfl | rfl | rfl
      · have h0 : finSumFinEquiv (Sum.inr (0 : Fin 3) : Fin n ⊕ Fin 3) =
            (Fin.last n).castSucc.castSucc := by ext; simp [finSumFinEquiv]
        rw [Matrix.submatrix_apply, id_eq, ht, h0]
        simp only [c2Matrix_castSucc, rothLempelMatrix_castSucc_last]
      · have h1 : finSumFinEquiv (Sum.inr (1 : Fin 3) : Fin n ⊕ Fin 3) =
            (Fin.last (n + 1)).castSucc := by ext; simp [finSumFinEquiv]
        rw [Matrix.submatrix_apply, id_eq, ht, h1]
        simp only [c2Matrix_castSucc, rothLempelMatrix_last]
      · have h2 : finSumFinEquiv (Sum.inr (2 : Fin 3) : Fin n ⊕ Fin 3) = Fin.last (n + 2) := by
          ext; simp [finSumFinEquiv]
        rw [Matrix.submatrix_apply, id_eq, ht, h2]
        simp only [c2Matrix_last]
  have heq : c2Code (α ∘ σ) δ τ π k = reindex (c2Code α δ τ π k) e := by
    ext y; rw [c2Code_def, hmat, Matrix.mem_generatedBy_iff, mem_reindex, c2Code_def]
    refine ⟨fun ⟨a, h⟩ ↦ ⟨a ᵥ* c2Matrix α δ τ π k, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
      fun c ↦ by subst h; simp [Matrix.vecMul_apply, dotProduct]⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact ⟨a, funext fun c ↦ by rw [← hxy c]; simp [Matrix.vecMul_apply, dotProduct]⟩
  rw [heq]; exact isPermutationEquivalent_reindex (c2Code α δ τ π k) e

/-- **Example 1 permutation equivalence (Section IV, lines 590–596)**: all four MDS codes in
Example 1 over $\mathrm{GF}(4)$ are permutation equivalent to the code generated by the displayed
matrix `example1_displayedMatrix w`. -/
theorem example1_isPermutationEquivalent_displayedMatrix_gf4
    {w : GaloisField 2 2} (hw : w ^ 2 + w + 1 = 0) :
    IsPermutationEquivalent
      (c2Code (![0, 1, w] : Fin 3 → GaloisField 2 2) 0 (1 + w) w 3)
      (example1_displayedMatrix w).generatedBy ∧
    IsPermutationEquivalent
      (c2Code (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) 0 w (1 + w) 3)
      (example1_displayedMatrix w).generatedBy ∧
    IsPermutationEquivalent
      (c2Code (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 1 1 3)
      (example1_displayedMatrix w).generatedBy ∧
    IsPermutationEquivalent
      (c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 0 0 3)
      (example1_displayedMatrix w).generatedBy := by
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have hw2 : w ^ 2 = 1 + w := by linear_combination hw - (w + 1) * h2
  have h1w2 : (1 + w) ^ 2 = w := by linear_combination hw
  have h4eq : c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 0 0 3 =
      (example1_displayedMatrix w).generatedBy := by
    rw [c2Code_def]; congr 1
    have hE := c2Matrix_three_col_eval (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 0 0
    ext r j
    rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin6_cases j with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [example1_displayedMatrix_def, hE, hw2, h1w2]
  have h4 : IsPermutationEquivalent
      (c2Code (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 0 0 0 3)
      (example1_displayedMatrix w).generatedBy :=
    h4eq ▸ isPermutationEquivalent_iff.mpr ⟨Equiv.refl _, by ext x; simp⟩
  refine ⟨?_, ?_, ?_, h4⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have hα : (![0, 1, w] : Fin 3 → GaloisField 2 2) =
        (fun i ↦ (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) i + (1 + w)) ∘ σ := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [σ, Equiv.swap_apply_def]
      · linear_combination -(1 + w) * h2
      · linear_combination -w * h2
      · linear_combination -h2
    rw [hα, ← h4eq, ← c2Code_shift_charTwo (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) (1 + w),
      h1w2]
    exact isPermutationEquivalent_c2Code_comp _ σ 0 (1 + w) w 3
  · let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
    have hα : (![0, 1, 1 + w] : Fin 3 → GaloisField 2 2) =
        (fun i ↦ (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) i + w) ∘ σ := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [σ, Equiv.swap_apply_def]
      · linear_combination -w * h2
      · linear_combination -w * h2
    rw [hα, ← h4eq, ← c2Code_shift_charTwo (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) w, hw2]
    exact isPermutationEquivalent_c2Code_comp _ σ 0 w (1 + w) 3
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hα : (![0, w, 1 + w] : Fin 3 → GaloisField 2 2) =
        (fun i ↦ (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) i + 1) ∘ σ := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [σ, Equiv.swap_apply_def]
      · linear_combination -h2
      · linear_combination -h2
      · ring
    rw [hα, ← h4eq, ← c2Code_shift_charTwo (![1, w, 1 + w] : Fin 3 → GaloisField 2 2) 1, one_pow]
    exact isPermutationEquivalent_c2Code_comp _ σ 0 1 1 3

/-- **Example 2 (Section IV, lines 599–603)**: $[6, 3, 4]$ non-Reed–Solomon MDS code over
$\mathrm{GF}(5)$. -/
theorem example2_isMDS_and_not_isEquivalentReedSolomon_zmod5 :
    IsMDS (c2Code (![1, 2, 3] : Fin 3 → ZMod 5) 2 0 1 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon (c2Code (![1, 2, 3] : Fin 3 → ZMod 5) 2 0 1 3) := by
  refine ⟨?_, not_isEquivalentReedSolomon_of_card_lt _ (by decide)⟩
  rw [isMDS_c2Code_iff_isC2MDSCondition (by decide) 2 0 1 le_rfl le_rfl,
    isC2MDSCondition_iff_explicit]; decide

/-- **Example 3 (Section IV, lines 605–611)**: $[6, 3, 4]$ MDS code over $\mathrm{GF}(7)$. -/
theorem example3_isMDS_zmod7 : IsMDS (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2 3) := by
  rw [isMDS_c2Code_iff_isC2MDSCondition (by decide) 3 0 2 le_rfl le_rfl,
    isC2MDSCondition_iff_explicit]; decide

private lemma subsetPairProdSum_pair_of_lt {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) {i j : Fin n} (hij : i < j) :
    subsetPairProdSum α {i, j} = α i * α j := by
  have hpair : ({i, j} : Finset (Fin n)) = insert j {i} := by
    rw [Finset.insert_eq, Finset.union_comm, ← Finset.insert_eq]
  rw [hpair, subsetPairProdSum_insert_of_lt α (by simp [hij])]
  simp

private lemma isC2MDSCondition_fin3_iff {F : Type*} [CommSemiring F]
    (α : Fin 3 → F) (δ τ π : F) : IsC2MDSCondition α δ τ π 3 ↔
      (α 0 + α 1 ≠ δ ∧ α 0 + α 2 ≠ δ ∧ α 1 + α 2 ≠ δ) ∧
      (α 0 ≠ τ ∧ α 1 ≠ τ ∧ α 2 ≠ τ) ∧
      (α 0 * α 1 + π ≠ τ * (α 0 + α 1) ∧ α 0 * α 2 + π ≠ τ * (α 0 + α 2) ∧
        α 1 * α 2 + π ≠ τ * (α 1 + α 2)) ∧
      (π + δ * α 0 ≠ τ * δ + α 0 ^ 2 ∧ π + δ * α 1 ≠ τ * δ + α 1 ^ 2 ∧
        π + δ * α 2 ≠ τ * δ + α 2 ^ 2) := by
  rw [isC2MDSCondition_iff, isSumAvoidingSet_iff, isSumAvoidingSet_iff]
  have hcard2 : ∀ I : Finset (Fin 3), I.card = 2 ↔ I = {0, 1} ∨ I = {0, 2} ∨ I = {1, 2} := by decide
  have hcard1 : ∀ I : Finset (Fin 3), I.card = 1 ↔ I = {0} ∨ I = {1} ∨ I = {2} := by decide
  have hsum : ∀ i j : Fin 3, i ≠ j → subsetSum α {i, j} = α i + α j := fun i j hij ↦ by
    rw [subsetSum_def, Finset.sum_pair hij]
  simp only [Nat.reduceSub, hcard2, hcard1]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simpa [hsum 0 1 (by decide)] using h1 {0, 1} (Or.inl rfl)
    · simpa [hsum 0 2 (by decide)] using h1 {0, 2} (Or.inr (Or.inl rfl))
    · simpa [hsum 1 2 (by decide)] using h1 {1, 2} (Or.inr (Or.inr rfl))
    · simpa using h2 {0} (Or.inl rfl)
    · simpa using h2 {1} (Or.inr (Or.inl rfl))
    · simpa using h2 {2} (Or.inr (Or.inr rfl))
    · simpa [hsum 0 1 (by decide), subsetPairProdSum_pair_of_lt α (by decide : (0 : Fin 3) < 1)]
        using h3 {0, 1} (Or.inl rfl)
    · simpa [hsum 0 2 (by decide), subsetPairProdSum_pair_of_lt α (by decide : (0 : Fin 3) < 2)]
        using h3 {0, 2} (Or.inr (Or.inl rfl))
    · simpa [hsum 1 2 (by decide), subsetPairProdSum_pair_of_lt α (by decide : (1 : Fin 3) < 2)]
        using h3 {1, 2} (Or.inr (Or.inr rfl))
    · simpa using h4 {0} (Or.inl rfl)
    · simpa using h4 {1} (Or.inr (Or.inl rfl))
    · simpa using h4 {2} (Or.inr (Or.inr rfl))
  · rintro ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b, h4c⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro I (rfl | rfl | rfl)
      · simpa [hsum 0 1 (by decide)] using h1a
      · simpa [hsum 0 2 (by decide)] using h1b
      · simpa [hsum 1 2 (by decide)] using h1c
    · rintro I (rfl | rfl | rfl) <;> simp [*]
    · rintro I (rfl | rfl | rfl)
      · simpa [hsum 0 1 (by decide), subsetPairProdSum_pair_of_lt α (by decide : (0 : Fin 3) < 1)]
          using h3a
      · simpa [hsum 0 2 (by decide), subsetPairProdSum_pair_of_lt α (by decide : (0 : Fin 3) < 2)]
          using h3b
      · simpa [hsum 1 2 (by decide), subsetPairProdSum_pair_of_lt α (by decide : (1 : Fin 3) < 2)]
          using h3c
    · rintro I (rfl | rfl | rfl) <;> simp [*]

/-- **Example 3 MDS parameter count (Section IV, lines 608–609)**: for
$\boldsymbol{\alpha} = (2, 3, 5)$ over $\mathrm{GF}(7)$ and $k = 3$, there are exactly $28$
triples $(\delta, \tau, \pi) \in \mathrm{GF}(7)^3$ satisfying the MDS condition (i.e., $27$ other
choices besides $(3, 0, 2)$). -/
theorem example3_card_mds_triples_zmod7 :
    ((Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).filter fun p ↦
      IsC2MDSCondition (![2, 3, 5] : Fin 3 → ZMod 7) p.1 p.2.1 p.2.2 3).card = 28 := by
  have hfilt : ((Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).filter fun p ↦
      IsC2MDSCondition (![2, 3, 5] : Fin 3 → ZMod 7) p.1 p.2.1 p.2.2 3) =
      (Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).filter fun p ↦
        ((2 + 3 ≠ p.1 ∧ 2 + 5 ≠ p.1 ∧ 3 + 5 ≠ p.1) ∧
          (2 ≠ p.2.1 ∧ 3 ≠ p.2.1 ∧ 5 ≠ p.2.1) ∧
          (2 * 3 + p.2.2 ≠ p.2.1 * (2 + 3) ∧ 2 * 5 + p.2.2 ≠ p.2.1 * (2 + 5) ∧
            3 * 5 + p.2.2 ≠ p.2.1 * (3 + 5)) ∧
          (p.2.2 + p.1 * 2 ≠ p.2.1 * p.1 + 2 ^ 2 ∧ p.2.2 + p.1 * 3 ≠ p.2.1 * p.1 + 3 ^ 2 ∧
            p.2.2 + p.1 * 5 ≠ p.2.1 * p.1 + 5 ^ 2)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using isC2MDSCondition_fin3_iff (![2, 3, 5] : Fin 3 → ZMod 7) p.1 p.2.1 p.2.2
  rw [hfilt]; decide

/-- **Example 3 non-equivalence (Section IV, lines 608–610)**: for
$\boldsymbol{\alpha} = (2, 3, 5)$ over $\mathrm{GF}(7)$, both $(\delta, \tau, \pi) = (3, 0, 2)$
and $(2, 0, 5)$ yield $[6, 3, 4]$ MDS codes, yet the two codes are not monomially equivalent
(their Schur squares have dimensions $6$ and $\le 5$, respectively). -/
theorem example3_not_isMonomialEquivalent_zmod7 :
    IsMDS (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2 3) ∧
      IsMDS (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3) ∧
      ¬ IsMonomialEquivalent (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2 3)
        (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3) := by
  have hmds1 : IsMDS (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2 3) := example3_isMDS_zmod7
  have hmds2 : IsMDS (c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3) := by
    rw [isMDS_c2Code_iff_isC2MDSCondition (by decide) 2 0 5 le_rfl le_rfl,
      isC2MDSCondition_fin3_iff]; decide
  refine ⟨hmds1, hmds2, fun heq ↦ ?_⟩
  let C1 := c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2 3
  let C2 := c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3
  have hfin : Module.finrank (ZMod 7) ↥(C1 ^ 2) = Module.finrank (ZMod 7) ↥(C2 ^ 2) :=
    heq.finrank_sq_eq
  let G1 := c2Matrix (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2 3
  let M : Matrix (Fin 6) (Fin 6) (ZMod 7) := Matrix.of fun i ↦
    match i with
    | 0 => G1.row 0 * G1.row 0
    | 1 => G1.row 0 * G1.row 1
    | 2 => G1.row 0 * G1.row 2
    | 3 => G1.row 1 * G1.row 1
    | 4 => G1.row 1 * G1.row 2
    | 5 => G1.row 2 * G1.row 2
  have hMrow : ∀ i : Fin 6, M.row i ∈ C1 ^ 2 := by
    have hr : ∀ r : Fin 3, G1.row r ∈ C1 := fun r ↦ by
      dsimp only [C1]; rw [c2Code_def, Matrix.mem_generatedBy_iff]
      refine ⟨Pi.single r 1, ?_⟩
      ext j; simp [G1, Matrix.vecMul_apply, dotProduct, Matrix.row, Pi.single_apply]
    intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact LinearCode.sq_mem_sq_of_mem (hr 0) (hr 0)
    · exact LinearCode.sq_mem_sq_of_mem (hr 0) (hr 1)
    · exact LinearCode.sq_mem_sq_of_mem (hr 0) (hr 2)
    · exact LinearCode.sq_mem_sq_of_mem (hr 1) (hr 1)
    · exact LinearCode.sq_mem_sq_of_mem (hr 1) (hr 2)
    · exact LinearCode.sq_mem_sq_of_mem (hr 2) (hr 2)
  let N : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
    !![4, 0, 5, 2, 4, 0; 1, 5, 3, 2, 4, 0; 2, 0, 6, 5, 3, 0;
       4, 6, 3, 6, 2, 1; 2, 4, 6, 4, 6, 0; 1, 2, 0, 5, 3, 0]
  have hNM : N * M = 1 := by
    have hE1 := c2Matrix_three_col_eval (![2, 3, 5] : Fin 3 → ZMod 7) 3 0 2
    have hMval : M = !![1, 1, 1, 0, 0, 1; 2, 3, 5, 0, 0, 0; 4, 2, 4, 0, 0, 2;
        4, 2, 4, 0, 1, 0; 1, 6, 6, 0, 3, 0; 2, 4, 2, 1, 2, 4] := by
      have hG1 : G1 = !![1, 1, 1, 0, 0, 1; 2, 3, 5, 0, 1, 0; 4, 2, 4, 1, 3, 2] := by
        ext r j
        rcases fin3_cases r with rfl | rfl | rfl <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [G1, hE1] <;> rfl
      ext i j; simp only [M, hG1, Matrix.row, Matrix.of_apply]; revert i j; decide
    rw [hMval]; decide
  have hC1_top : C1 ^ 2 = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (x ᵥ* N) ᵥ* M := by rw [Matrix.vecMul_vecMul, hNM, Matrix.vecMul_one]
    rw [hx, Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hMrow i)
  have hdim1 : Module.finrank (ZMod 7) ↥(C1 ^ 2) = 6 := by
    rw [hC1_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let v : Fin 6 → ZMod 7 := ![3, 1, 1, 3, 3, 2]
  have hG2 : c2Matrix (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3 =
      !![1, 1, 1, 0, 0, 1; 2, 3, 5, 0, 1, 0; 4, 2, 4, 1, 2, 5] := by
    have hE2 := c2Matrix_three_col_eval (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5
    ext r j
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hE2] <;> rfl
  have horth_row : ∀ r s : Fin 3,
      dotProduct v (c2Matrix (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3 r *
        c2Matrix (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3 s) = 0 := by
    rw [hG2]; decide
  have horth : ∀ z ∈ C2 ^ 2, dotProduct v z = 0 := by
    rw [LinearCode.sq_eq_mul_self, LinearCode.mul_eq_span_image2]
    intro z hz
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [dotProduct_add, ha, hb, add_zero]) (fun c a _ ha ↦ by
      rw [dotProduct_smul, ha, smul_zero]) hz
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x ∈ c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3 at hx
    change y ∈ c2Code (![2, 3, 5] : Fin 3 → ZMod 7) 2 0 5 3 at hy
    rw [c2Code_def, Matrix.mem_generatedBy_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, dotProduct_sum, smul_mul_assoc, mul_smul_comm,
      dotProduct_smul, horth_row, smul_zero, Finset.sum_const_zero]
  have hC2_ne_top : C2 ^ 2 ≠ ⊤ := fun htop ↦ by
    have hmem : (Pi.single 1 (1 : ZMod 7) : Fin 6 → ZMod 7) ∈ C2 ^ 2 := by
      rw [htop]; exact Submodule.mem_top
    have h0 := horth _ hmem
    simp [v, dotProduct, Fin.sum_univ_six] at h0
  have hlt : Module.finrank (ZMod 7) ↥(C2 ^ 2) < 6 := by
    have := Submodule.finrank_lt hC2_ne_top
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega

/-- **Example 4(1) (Section IV, lines 617–618)**: $[7, 3, 5]$ non-Reed–Solomon MDS code over
$\mathrm{GF}(8)$ for any $\gamma \in \mathrm{GF}(8)$ with $\gamma^3 + \gamma + 1 = 0$. -/
theorem example4_1_isMDS_and_not_isEquivalentReedSolomon_gf8
    {γ : GaloisField 2 3} (hγ : γ ^ 3 + γ + 1 = 0) :
    IsMDS (c2Code (![0, 1, γ, γ ^ 3] : Fin 4 → GaloisField 2 3) (γ ^ 6) (γ ^ 5) (γ ^ 2) 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon
        (c2Code (![0, 1, γ, γ ^ 3] : Fin 4 → GaloisField 2 3) (γ ^ 6) (γ ^ 5) (γ ^ 2) 3) := by
  let f := privGF8Hom γ hγ
  have hf : Function.Injective f := f.injective
  have hfγ : f privGF8Gamma = γ := privGF8Hom_gamma γ hγ
  have hfp : ∀ k : ℕ, f (privGF8Gamma ^ k) = γ ^ k := privGF8Hom_pow γ hγ
  have hα : (![0, 1, γ, γ ^ 3] : Fin 4 → GaloisField 2 3) =
      f ∘ ![0, 1, privGF8Gamma, privGF8Gamma ^ 3] := by
    ext i; fin_cases i <;> simp [hfγ]
  rw [hα, isMDS_and_not_isEquivalentReedSolomon_c2Code_iff (hf.comp (by decide))
    _ _ _ le_rfl le_rfl, ← isC2MDSCondition_iff, ← hfp 6, ← hfp 5, ← hfp 2]
  exact (isC2MDSCondition_map_iff hf (![0, 1, privGF8Gamma, privGF8Gamma ^ 3] : Fin 4 → PrivGF8)
    (privGF8Gamma ^ 6) (privGF8Gamma ^ 5) (privGF8Gamma ^ 2) 3).mpr
    (by rw [isC2MDSCondition_iff_explicit]; decide)

/-- **Example 4(2) (Section IV, lines 620–621)**: $[7, 4, 4]$ MDS code over $\mathrm{GF}(8)$ for
any $\gamma \in \mathrm{GF}(8)$ with $\gamma^3 + \gamma + 1 = 0$. -/
theorem example4_2_isMDS_gf8
    {γ : GaloisField 2 3} (hγ : γ ^ 3 + γ + 1 = 0) :
    IsMDS (c2Code (![0, 1, γ, γ ^ 3] : Fin 4 → GaloisField 2 3) (γ ^ 6) (γ ^ 6) 0 4) := by
  let f := privGF8Hom γ hγ
  have hf : Function.Injective f := f.injective
  have hfγ : f privGF8Gamma = γ := privGF8Hom_gamma γ hγ
  have hfp : ∀ k : ℕ, f (privGF8Gamma ^ k) = γ ^ k := privGF8Hom_pow γ hγ
  have hα : (![0, 1, γ, γ ^ 3] : Fin 4 → GaloisField 2 3) =
      f ∘ ![0, 1, privGF8Gamma, privGF8Gamma ^ 3] := by
    ext i; fin_cases i <;> simp [hfγ]
  rw [hα, isMDS_c2Code_iff_isC2MDSCondition (hf.comp (by decide)) _ _ _ (by omega) le_rfl,
    ← hfp 6, ← map_zero f]
  exact (isC2MDSCondition_map_iff hf (![0, 1, privGF8Gamma, privGF8Gamma ^ 3] : Fin 4 → PrivGF8)
    (privGF8Gamma ^ 6) (privGF8Gamma ^ 6) 0 4).mpr
    (by rw [isC2MDSCondition_iff_explicit]; decide)

/-- **Example 4(3) (Section IV, lines 623–625)**: $[8, 3, 6]$ non-Reed–Solomon MDS code over
$\mathrm{GF}(8)$ for any $\gamma \in \mathrm{GF}(8)$ with $\gamma^3 + \gamma + 1 = 0$. -/
theorem example4_3_isMDS_and_not_isEquivalentReedSolomon_gf8
    {γ : GaloisField 2 3} (hγ : γ ^ 3 + γ + 1 = 0) :
    IsMDS (c2Code (![0, 1, γ, γ ^ 2, γ ^ 3] : Fin 5 → GaloisField 2 3) 0 (γ ^ 4) γ 3) ∧
      ¬ CodingTheory.IsEquivalentReedSolomon
        (c2Code (![0, 1, γ, γ ^ 2, γ ^ 3] : Fin 5 → GaloisField 2 3) 0 (γ ^ 4) γ 3) := by
  let f := privGF8Hom γ hγ
  have hf : Function.Injective f := f.injective
  have hfγ : f privGF8Gamma = γ := privGF8Hom_gamma γ hγ
  have hfp : ∀ k : ℕ, f (privGF8Gamma ^ k) = γ ^ k := privGF8Hom_pow γ hγ
  have hα : (![0, 1, γ, γ ^ 2, γ ^ 3] : Fin 5 → GaloisField 2 3) =
      f ∘ ![0, 1, privGF8Gamma, privGF8Gamma ^ 2, privGF8Gamma ^ 3] := by
    ext i; fin_cases i <;> simp [hfγ]
  rw [hα, isMDS_and_not_isEquivalentReedSolomon_c2Code_iff (hf.comp (by decide))
    _ _ _ le_rfl (by omega), ← isC2MDSCondition_iff, ← map_zero f, ← hfp 4, ← hfγ]
  exact (isC2MDSCondition_map_iff hf
    (![0, 1, privGF8Gamma, privGF8Gamma ^ 2, privGF8Gamma ^ 3] : Fin 5 → PrivGF8)
    0 (privGF8Gamma ^ 4) privGF8Gamma 3).mpr
    (by rw [isC2MDSCondition_iff_explicit]; decide)

/-! ### 3. Section VI: Examples 5–7 and Theorem 13 non-vacuity witnesses -/

/-- **Counterexample for the printed parameters of Example 5 (Section VI.A, lines 812–815)**:
over any field $F$ where $\mathbf{a} = (0, 1, w, w^2)$ has distinct entries, the printed parameters
$(\delta, \tau, \pi) = (w^2, w^2, w^5)$ with $k = 3$ fail Condition (1) of the MDS criterion
($\alpha_0 + \alpha_3 = 0 + w^2 = w^2 = \delta$), so $\mathcal{C}_2(\mathbf{a}, w^2, w^2, w^5, 3)$
is not MDS. -/
theorem counterexample_example5_printed_not_isMDS {F : Type*} [Field F] [DecidableEq F] {w : F}
    (hw : Function.Injective (![0, 1, w, w ^ 2] : Fin 4 → F)) :
    ¬ IsMDS (c2Code (![0, 1, w, w ^ 2] : Fin 4 → F) (w ^ 2) (w ^ 2) (w ^ 5) 3) := by
  rw [isMDS_c2Code_iff hw (w ^ 2) (w ^ 2) (w ^ 5) le_rfl (by omega), isSumAvoidingSet_iff]
  rintro ⟨h1, -⟩
  refine h1 {0, 3} (by decide) ?_
  rw [subsetSum_def, Finset.sum_pair (by decide)]
  exact zero_add (w ^ 2)

/-- Specialization of `counterexample_example5_printed_not_isMDS` to any primitive element
$w \in \mathrm{GF}(8)$. -/
theorem counterexample_example5_printed_gf8
    {w : GaloisField 2 3} (hw : IsPrimitiveRoot w 7) :
    ¬ IsMDS (c2Code (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3) (w ^ 2) (w ^ 2) (w ^ 5) 3) := by
  refine counterexample_example5_printed_not_isMDS fun i j hij ↦ ?_
  have hw0 : w ≠ 0 := hw.ne_zero (by decide)
  have hw1 : w ≠ 1 := hw.ne_one (by decide)
  have hw20 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  have hw21 : w ^ 2 ≠ 1 := fun h ↦ by have := hw.dvd_of_pow_eq_one 2 h; omega
  have hww2 : w ≠ w ^ 2 := fun h ↦ hw1 (mul_left_cancel₀ hw0 (by linear_combination h.symm))
  have hval : ∀ k : Fin 4, (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3) k =
      match k with | 0 => 0 | 1 => 1 | 2 => w | 3 => w ^ 2 := fun k ↦ by fin_cases k <;> rfl
  rw [hval i, hval j] at hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij
  all_goals first | rfl | exact False.elim (hw0 hij.symm) | exact False.elim (hw0 hij) |
    exact False.elim (hw1 hij.symm) | exact False.elim (hw1 hij) |
    exact False.elim (hw20 hij.symm) | exact False.elim (hw20 hij) |
    exact False.elim (hw21 hij.symm) | exact False.elim (hw21 hij) |
    exact False.elim (hww2 hij) | exact False.elim (hww2 hij.symm) |
    exact False.elim (zero_ne_one hij) | exact False.elim (zero_ne_one hij.symm)

private lemma c2_mds_cov_deepHole_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fin 4 → F} (hα : Function.Injective α) {δ τ π : F} (hcond : IsC2MDSCondition α δ τ π 3) :
    IsMDS (c2Code α δ τ π 3) ∧
      coveringRadius (Submodule.euclideanDual (rothLempelCode α δ 3) : Set (Fin 6 → F)) = 3 ∧
      IsDeepHole (Submodule.euclideanDual (rothLempelCode α δ 3) : Set (Fin 6 → F))
        (c2ExtensionVec α δ τ π 3) :=
  ⟨(isMDS_c2Code_iff_isC2MDSCondition hα δ τ π le_rfl (by omega)).mpr hcond,
    coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode_of_isC2MDSCondition
      hα δ τ π le_rfl (by omega) hcond⟩

/-- **Example 5 with repaired parameters (Section VI.A, lines 812–815)**: for the printed locus
$\mathbf{a} = (0, 1, w, w^2)$ in $\mathrm{GF}(8)$ ($w^3 + w + 1 = 0$) and repaired parameters
$(\delta, \tau, \pi) = (w^5, w^5, w^4)$ with $k = 3$, $\mathcal{C}_2$ is MDS, the dual Roth–Lempel
covering radius is $3$, and the extension vector is a deep hole. -/
theorem example5_repaired_params_gf8
    {w : GaloisField 2 3} (hw : w ^ 3 + w + 1 = 0) :
    IsMDS (c2Code (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3) (w ^ 5) (w ^ 5) (w ^ 4) 3) ∧
      coveringRadius (Submodule.euclideanDual
        (rothLempelCode (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3) (w ^ 5) 3) :
        Set (Fin 6 → GaloisField 2 3)) = 3 ∧
      IsDeepHole (Submodule.euclideanDual
        (rothLempelCode (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3) (w ^ 5) 3) :
        Set (Fin 6 → GaloisField 2 3))
        (c2ExtensionVec (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3)
          (w ^ 5) (w ^ 5) (w ^ 4) 3) := by
  let f := privGF8Hom w hw
  have hf : Function.Injective f := f.injective
  have hfw : f privGF8Gamma = w := privGF8Hom_gamma w hw
  have hfp : ∀ k : ℕ, f (privGF8Gamma ^ k) = w ^ k := privGF8Hom_pow w hw
  have hα : (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3) =
      f ∘ ![0, 1, privGF8Gamma, privGF8Gamma ^ 2] := by
    ext i; fin_cases i <;> simp [hfw]
  have hcond : IsC2MDSCondition (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 2 3)
      (w ^ 5) (w ^ 5) (w ^ 4) 3 := by
    rw [hα, ← hfp 5, ← hfp 4]
    exact (isC2MDSCondition_map_iff hf (![0, 1, privGF8Gamma, privGF8Gamma ^ 2] : Fin 4 → PrivGF8)
      (privGF8Gamma ^ 5) (privGF8Gamma ^ 5) (privGF8Gamma ^ 4) 3).mpr
      (by rw [isC2MDSCondition_iff_explicit]; decide)
  exact c2_mds_cov_deepHole_four (hα ▸ hf.comp (by decide)) hcond

/-- **Example 5 with $w^4$-rescaled locus (Section VI.A, lines 812–815)**: for the rescaled locus
$\mathbf{a} = (0, w^4, w^5, w^6)$ in $\mathrm{GF}(8)$ ($w^3 + w + 1 = 0$) and printed parameters
$(\delta, \tau, \pi) = (w^2, w^2, w^5)$ with $k = 3$, $\mathcal{C}_2$ is MDS, the dual Roth–Lempel
covering radius is $3$, and the extension vector is a deep hole. -/
theorem example5_repaired_locus_gf8
    {w : GaloisField 2 3} (hw : w ^ 3 + w + 1 = 0) :
    IsMDS (c2Code (![0, w ^ 4, w ^ 5, w ^ 6] : Fin 4 → GaloisField 2 3) (w ^ 2) (w ^ 2) (w ^ 5) 3) ∧
      coveringRadius (Submodule.euclideanDual
        (rothLempelCode (![0, w ^ 4, w ^ 5, w ^ 6] : Fin 4 → GaloisField 2 3) (w ^ 2) 3) :
        Set (Fin 6 → GaloisField 2 3)) = 3 ∧
      IsDeepHole (Submodule.euclideanDual
        (rothLempelCode (![0, w ^ 4, w ^ 5, w ^ 6] : Fin 4 → GaloisField 2 3) (w ^ 2) 3) :
        Set (Fin 6 → GaloisField 2 3))
        (c2ExtensionVec (![0, w ^ 4, w ^ 5, w ^ 6] : Fin 4 → GaloisField 2 3)
          (w ^ 2) (w ^ 2) (w ^ 5) 3) := by
  let f := privGF8Hom w hw
  have hf : Function.Injective f := f.injective
  have hfw : f privGF8Gamma = w := privGF8Hom_gamma w hw
  have hfp : ∀ k : ℕ, f (privGF8Gamma ^ k) = w ^ k := privGF8Hom_pow w hw
  have hα : (![0, w ^ 4, w ^ 5, w ^ 6] : Fin 4 → GaloisField 2 3) =
      f ∘ ![0, privGF8Gamma ^ 4, privGF8Gamma ^ 5, privGF8Gamma ^ 6] := by
    ext i; fin_cases i <;> simp [hfw]
  have hcond : IsC2MDSCondition (![0, w ^ 4, w ^ 5, w ^ 6] : Fin 4 → GaloisField 2 3)
      (w ^ 2) (w ^ 2) (w ^ 5) 3 := by
    rw [hα, ← hfp 2, ← hfp 5]
    exact (isC2MDSCondition_map_iff hf
      (![0, privGF8Gamma ^ 4, privGF8Gamma ^ 5, privGF8Gamma ^ 6] : Fin 4 → PrivGF8)
      (privGF8Gamma ^ 2) (privGF8Gamma ^ 2) (privGF8Gamma ^ 5) 3).mpr
      (by rw [isC2MDSCondition_iff_explicit]; decide)
  exact c2_mds_cov_deepHole_four (hα ▸ hf.comp (by decide)) hcond

/-- **Example 6 (Section VI.A, lines 817–820)**: MDS code $\mathcal{C}_2$, dual Roth–Lempel
covering radius $3$, and deep hole over $\mathrm{GF}(9)$ ($w^2 + 2w + 2 = 0$). -/
theorem example6_coveringRadius_and_isDeepHole_gf9
    {w : GaloisField 3 2} (hw : w ^ 2 + 2 * w + 2 = 0) :
    IsMDS (c2Code (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 3 2) (w ^ 6) (w ^ 5) 1 3) ∧
      coveringRadius (Submodule.euclideanDual
        (rothLempelCode (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 3 2) (w ^ 6) 3) :
        Set (Fin 6 → GaloisField 3 2)) = 3 ∧
      IsDeepHole (Submodule.euclideanDual
        (rothLempelCode (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 3 2) (w ^ 6) 3) :
        Set (Fin 6 → GaloisField 3 2))
        (c2ExtensionVec (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 3 2) (w ^ 6) (w ^ 5) 1 3) := by
  let f := privGF9Hom w hw
  have hf : Function.Injective f := f.injective
  have hfw : f privGF9W = w := privGF9Hom_w w hw
  have hfp : ∀ k : ℕ, f (privGF9W ^ k) = w ^ k := privGF9Hom_pow w hw
  have hα : (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 3 2) =
      f ∘ ![0, 1, privGF9W, privGF9W ^ 2] := by
    ext i; fin_cases i <;> simp [hfw]
  have hcond : IsC2MDSCondition (![0, 1, w, w ^ 2] : Fin 4 → GaloisField 3 2)
      (w ^ 6) (w ^ 5) 1 3 := by
    rw [hα, ← hfp 6, ← hfp 5, ← map_one f]
    exact (isC2MDSCondition_map_iff hf (![0, 1, privGF9W, privGF9W ^ 2] : Fin 4 → PrivGF9)
      (privGF9W ^ 6) (privGF9W ^ 5) 1 3).mpr
      (by rw [isC2MDSCondition_iff_explicit]; decide)
  exact c2_mds_cov_deepHole_four (hα ▸ hf.comp (by decide)) hcond

/-- **Example 7 (Section VI.A, lines 822–825)**: no $(\delta, \tau, \pi) \in \mathrm{GF}(5)^3$
makes $\mathcal{C}_2((1, 2, 3, 4), \delta, \tau, \pi, 3)$ MDS. -/
theorem example7_not_isMDS_zmod5 (δ τ π : ZMod 5) :
    ¬ IsMDS (c2Code (![1, 2, 3, 4] : Fin 4 → ZMod 5) δ τ π 3) := by
  rw [isMDS_c2Code_iff_isC2MDSCondition (by decide) δ τ π le_rfl (by omega),
    isC2MDSCondition_iff_explicit]
  revert δ τ π; decide

private lemma eq_single_of_hammingNorm_le_one {F : Type*} [AddZeroClass F] [DecidableEq F]
    {e : Fin 6 → F} (he : hammingNorm e ≤ 1) : ∃ i : Fin 6, e = Pi.single i (e i) := by
  let S : Finset (Fin 6) := Finset.univ.filter fun k ↦ e k ≠ 0
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq (s := S) he (by decide)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT
  refine ⟨i, funext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk; simp
  · have hkS : k ∉ S := fun h ↦ by simpa [hk] using hST h
    simp [Pi.single_eq_of_ne hk, show e k = 0 by simpa [S] using hkS]

private lemma eq_add_single_of_hammingNorm_le_two {F : Type*} [AddZeroClass F] [DecidableEq F]
    {e : Fin 6 → F} (he : hammingNorm e ≤ 2) :
    ∃ i j : Fin 6, e = Pi.single i (e i) + Pi.single j (e j) := by
  let S : Finset (Fin 6) := Finset.univ.filter fun k ↦ e k ≠ 0
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq (s := S) he (by decide)
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hT
  refine ⟨i, j, funext fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Pi.single_eq_of_ne hij.symm]
    · have hkS : k ∉ S := fun h ↦ by simpa [hki, hkj] using hST h
      simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, show e k = 0 by simpa [S] using hkS]

private abbrev IsTwoColComb {F : Type*} [Mul F] [Add F]
    (M : Matrix (Fin 3) (Fin 6) F) (i j : Fin 6) (a b s₀ s₁ s₂ : F) : Prop :=
  M 0 i * a + M 0 j * b = s₀ ∧ M 1 i * a + M 1 j * b = s₁ ∧ M 2 i * a + M 2 j * b = s₂

private lemma mulVec_add_single_eq_iff {F : Type*} [CommSemiring F]
    (M : Matrix (Fin 3) (Fin 6) F) (i j : Fin 6) (a b : F) (s : Fin 3 → F) :
    M *ᵥ (Pi.single i a + Pi.single j b) = s ↔ IsTwoColComb M i j a b (s 0) (s 1) (s 2) := by
  simp only [IsTwoColComb, funext_iff, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r ↦ by
    rcases fin3_cases r with rfl | rfl | rfl <;> assumption⟩

private abbrev twoColB (M : Matrix (Fin 3) (Fin 6) (ZMod 5)) (i j : Fin 6) (s₀ s₁ s₂ : ZMod 5) :
    ZMod 5 :=
  if (i : ℕ) = 4 then s₁ else if (j : ℕ) = 4 then s₂ - M 2 i * s₀
  else if (j : ℕ) = 5 then s₁ - M 1 i * s₀ else (s₁ - M 1 i * s₀) * (M 1 j - M 1 i) ^ 3

private abbrev twoColA (M : Matrix (Fin 3) (Fin 6) (ZMod 5)) (d : ZMod 5) (i j : Fin 6)
    (s₀ s₁ s₂ : ZMod 5) : ZMod 5 :=
  if (i : ℕ) = 4 then s₂ - d * s₁ else if 4 ≤ (j : ℕ) then s₀ else s₀ - twoColB M i j s₀ s₁ s₂

/-- **Example 7 covering radius (Section VI.A, lines 822–825)**: over $\mathrm{GF}(5)$, the
covering radius of $RL((1, 2, 3, 4), \delta, 3, 6)^\perp$ is $3$ when $\delta = 0$ and $2$ when
$\delta \ne 0$. -/
theorem example7_coveringRadius_zmod5 (δ : ZMod 5) :
    coveringRadius (Submodule.euclideanDual
      (rothLempelCode (![1, 2, 3, 4] : Fin 4 → ZMod 5) δ 3) : Set (Fin 6 → ZMod 5)) =
      if δ = 0 then 3 else 2 := by
  let α : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
  let H : Matrix (Fin 3) (Fin 6) (ZMod 5) := rothLempelMatrix α δ 3
  let D : LinearCode (ZMod 5) (Fin 6) := Submodule.euclideanDual (rothLempelCode α δ 3)
  have hDH : D.IsParityCheckMatrix H :=
    LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mpr
      ((Submodule.euclideanDual_euclideanDual (rothLempelCode α δ 3)).symm ▸
        isGeneratorMatrix_rothLempelMatrix α δ 3)
  have hD_ne : (D : Set (Fin 6 → ZMod 5)).Nonempty := ⟨0, D.zero_mem⟩
  have hub3 : coveringRadius (D : Set (Fin 6 → ZMod 5)) ≤ 3 := by
    have hcov := LinearCode.coveringRadius_le_card_sub_finrank D
    have hdim : Module.finrank (ZMod 5) (rothLempelCode α δ 3) + Module.finrank (ZMod 5) D =
        Fintype.card (Fin 6) := Submodule.finrank_add_finrank_euclideanDual (rothLempelCode α δ 3)
    rw [finrank_rothLempelCode (by decide) δ (by omega), Fintype.card_fin] at hdim
    rw [Fintype.card_fin] at hcov; omega
  by_cases hδ : δ = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ h]
    have hnot_le2 : ¬ coveringRadius (D : Set (Fin 6 → ZMod 5)) ≤ 2 := fun hle ↦ by
      let y₀ : Fin 6 → ZMod 5 := ![4, 0, 0, 4, 2, 0]
      obtain ⟨c, hcD, hcy₀⟩ := (coveringRadius_le_iff hD_ne).mp hle y₀
      rw [mem_hammingBall, hammingDist_comm, hammingDist_eq_hammingNorm_sub] at hcy₀
      have hsyn : H *ᵥ (y₀ - c) = H *ᵥ y₀ :=
        ((hDH.sub_mem_iff_mulVec_eq y₀ (y₀ - c)).mp (by simpa using hcD)).symm
      obtain ⟨i, j, hij⟩ := eq_add_single_of_hammingNorm_le_two hcy₀
      rw [hij, mulVec_add_single_eq_iff] at hsyn
      have hno : ∀ i j : Fin 6, ∀ a b : ZMod 5,
          ¬ IsTwoColComb (rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) 0 3) i j a b
              ((rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) 0 3 *ᵥ y₀) 0)
              ((rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) 0 3 *ᵥ y₀) 1)
              ((rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) 0 3 *ᵥ y₀) 2) := by
        simp_rw [rothLempelMatrix_def]; decide
      exact hno i j ((y₀ - c) i) ((y₀ - c) j) (by simpa [H, α, hδ] using hsyn)
    exact le_antisymm hub3 (Nat.lt_of_not_le hnot_le2)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ]
    have hub2 : coveringRadius (D : Set (Fin 6 → ZMod 5)) ≤ 2 := by
      rw [coveringRadius_le_iff hD_ne]; intro y
      have hsurj : ∀ (d s₀ s₁ s₂ : ZMod 5), d ≠ 0 → ∃ i j : Fin 6,
          IsTwoColComb (rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3) i j
            (twoColA (rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3) d i j s₀ s₁ s₂)
            (twoColB (rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3) i j s₀ s₁ s₂)
            s₀ s₁ s₂ := by simp_rw [rothLempelMatrix_def]; decide
      have hwt2 : ∀ (i j : Fin 6) (a b : ZMod 5),
          hammingNorm ((Pi.single i a : Fin 6 → ZMod 5) + Pi.single j b) ≤ 2 := by decide
      obtain ⟨i, j, heq⟩ := hsurj δ ((H *ᵥ y) 0) ((H *ᵥ y) 1) ((H *ᵥ y) 2) hδ
      let a := twoColA H δ i j ((H *ᵥ y) 0) ((H *ᵥ y) 1) ((H *ᵥ y) 2)
      let b := twoColB H i j ((H *ᵥ y) 0) ((H *ᵥ y) 1) ((H *ᵥ y) 2)
      let e : Fin 6 → ZMod 5 := (Pi.single i a : Fin 6 → ZMod 5) + Pi.single j b
      refine ⟨y - e, (hDH.sub_mem_iff_mulVec_eq y e).mpr
        ((mulVec_add_single_eq_iff H i j a b (H *ᵥ y)).mpr heq).symm, ?_⟩
      rw [mem_hammingBall, hammingDist_comm, hammingDist_eq_hammingNorm_sub, sub_sub_cancel]
      exact hwt2 i j a b
    have hnot_le1 : ¬ coveringRadius (D : Set (Fin 6 → ZMod 5)) ≤ 1 := fun hle ↦ by
      let y₁ : Fin 6 → ZMod 5 := ![1, 0, 0, 0, 1, 0]
      obtain ⟨c, hcD, hcy₁⟩ := (coveringRadius_le_iff hD_ne).mp hle y₁
      rw [mem_hammingBall, hammingDist_comm, hammingDist_eq_hammingNorm_sub] at hcy₁
      have hsyn : H *ᵥ (y₁ - c) = H *ᵥ y₁ :=
        ((hDH.sub_mem_iff_mulVec_eq y₁ (y₁ - c)).mp (by simpa using hcD)).symm
      obtain ⟨i, hi⟩ := eq_single_of_hammingNorm_le_one hcy₁
      have hi0 : y₁ - c = (Pi.single i ((y₁ - c) i) : Fin 6 → ZMod 5) + Pi.single 0 0 := by
        simpa using hi
      rw [hi0, mulVec_add_single_eq_iff] at hsyn
      have hno1 : ∀ d : ZMod 5, ∀ i : Fin 6, ∀ a : ZMod 5,
          ¬ IsTwoColComb (rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3) i 0 a 0
              ((rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3 *ᵥ y₁) 0)
              ((rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3 *ᵥ y₁) 1)
              ((rothLempelMatrix (![1, 2, 3, 4] : Fin 4 → ZMod 5) d 3 *ᵥ y₁) 2) := by
        simp_rw [rothLempelMatrix_def]; decide
      exact hno1 δ i ((y₁ - c) i) hsyn
    exact le_antisymm hub2 (Nat.lt_of_not_le hnot_le1)

/-- Concrete non-vacuity witness for Theorem 13(1) over $\mathrm{GF}(8)$ ($\gamma^3 + \gamma + 1 =
0$). -/
theorem isOptimallyExtendable_grsVandermonde_three_gf8
    {γ : GaloisField 2 3} (hγ : γ ^ 3 + γ + 1 = 0) :
    IsOptimallyExtendable
      (grsVandermonde (![1, γ, γ ^ 2, γ ^ 3] : Fin 4 → GaloisField 2 3) 1 3) := by
  let f := privGF8Hom γ hγ
  have hf : Function.Injective f := f.injective
  have hfγ : f privGF8Gamma = γ := privGF8Hom_gamma γ hγ
  have hα : (![1, γ, γ ^ 2, γ ^ 3] : Fin 4 → GaloisField 2 3) =
      f ∘ ![1, privGF8Gamma, privGF8Gamma ^ 2, privGF8Gamma ^ 3] := by
    ext i; fin_cases i <;> simp [hfγ]
  rw [hα, isOptimallyExtendable_grsVandermonde_three_iff le_rfl (hf.comp (by decide))]
  have hpriv : (∀ i : Fin 4, (![1, privGF8Gamma, privGF8Gamma ^ 2, privGF8Gamma ^ 3] :
      Fin 4 → PrivGF8) i ≠ 0) ∧
      (∀ i j : Fin 4, i < j →
        (![1, privGF8Gamma, privGF8Gamma ^ 2, privGF8Gamma ^ 3] : Fin 4 → PrivGF8) i +
          (![1, privGF8Gamma, privGF8Gamma ^ 2, privGF8Gamma ^ 3] : Fin 4 → PrivGF8) j ≠ 0) := by
    decide
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [Function.comp_apply, map_zero] using hf.ne (hpriv.1 i)
  · simpa [Function.comp_apply, map_add, map_zero] using hf.ne (hpriv.2 i j hij)

/-- Concrete non-vacuity witness for Theorem 13(2) over $\mathrm{GF}(5)$. -/
theorem isAlmostOptimallyExtendable_grsVandermonde_three_zmod5 :
    IsAlmostOptimallyExtendable (grsVandermonde (![1, 2, 3, 4] : Fin 4 → ZMod 5) 1 3) := by
  rw [isAlmostOptimallyExtendable_grsVandermonde_three_iff le_rfl (by decide)]; decide

end Papers.arxiv_2401_03391

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v1,
   https://arxiv.org/abs/2409.00390v1, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.NALAlgebras
public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Structure Theory and Central Extensions of `NAL`-Algebras

Formalization of Section 4 (Part 2: operator identities, `symmSquareSubalgebra`, admissibility,
nilpotency, central extension Proposition 4.15, Remark 4.16, four-condition characterization
Proposition 4.17, and Corollaries 4.10–4.14) of E. Barreiro, S. Benayadi, and C. Rizzo
(`arXiv:2409.00390v1`), `main.tex` lines `1021–1226`, under standard
Lean axioms. Errata: none in Section 4.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open PaperLib (NormSymAlg)
open scoped NearlyAssociative

private lemma four_mul_invOf_two_sq {K : Type*} [CommRing K] [Invertible (2 : K)] :
    (4 : K) * (⅟(2 : K) * ⅟(2 : K)) = 1 := by
  calc (4 : K) * (⅟(2 : K) * ⅟(2 : K)) = (2 * ⅟(2 : K)) * (2 * ⅟(2 : K)) := by ring
    _ = 1 := by rw [mul_invOf_self, one_mul]

private lemma inv_four_smul_eq_zero {K M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] {w : M} (h : (4 : K) • w = 0) : w = 0 := by
  have h' := congrArg ((⅟(2 : K) * ⅟(2 : K)) • ·) h
  rwa [smul_smul, mul_comm, four_mul_invOf_two_sq, one_smul, smul_zero] at h'

/-! ### 4. Operator identities, `symmSquareSubalgebra`, admissibility, and nilpotency -/

section StructureTheory
section AuxInvTwo
variable {K A : Type*} [CommRing K] [Invertible (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A]

private lemma nal_normSkew_normSym_eq_zero (x y z : A) :
    NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew
      ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) * NormSymAlg.toNormSym K z) =
      0 := by
  apply inv_four_smul_eq_zero (K := K)
  simp only [NormSymAlg.ofNormSym_mul, NormSkewAlg.ofNormSkew_bracket,
    NormSymAlg.ofNormSym_toNormSym, NormSkewAlg.ofNormSkew_toNormSkew, smul_mul_assoc,
    mul_smul_comm, ← smul_add, smul_smul, sub_mul, mul_sub, four_mul_invOf_two_sq, one_smul,
    IsNALAlgebra.quasi_comm x y z, IsNALAlgebra.quasi_comm y x z]
  abel

private lemma nal_two_smul_associator_normSymAlg (x y z : A) :
    (2 : K) • NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym K x)
        (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z)) = associator x y z := by
  rw [IsNearlyAssociative.associator_normSymAlg_eq,
    IsNearlyAssociative.associator_eq_two_smul_bracket (R := K)]
  congr 2; apply NormSkewAlg.ext; apply sub_eq_zero.mp; apply inv_four_smul_eq_zero (K := K)
  have h42 : (4 : K) * ⅟(2 : K) = 2 := by
    calc (4 : K) * ⅟(2 : K) = 2 * (2 * ⅟(2 : K)) := by ring
      _ = 2 := by rw [mul_invOf_self, mul_one]
  rw [smul_sub]; simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, four_mul_invOf_two_sq, one_smul, h42,
    two_smul K, mul_sub, sub_mul, IsNALAlgebra.quasi_comm z x y, IsNALAlgebra.quasi_comm x z y]
  abel
end AuxInvTwo

private lemma lcs_two_le_of_bracket {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (S : LieSubmodule K L L) (h : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ ∈ S) :
    LieModule.lowerCentralSeries K L L 2 ≤ S := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]; intro x _ m hm
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm
  induction hm using Submodule.span_induction with
  | mem _ hzw => rcases hzw with ⟨y, -, z, -, rfl⟩; exact h x y z
  | zero => simp
  | add _ _ _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | smul r _ _ hu => rw [lie_smul]; exact SMulMemClass.smul_mem r hu

private lemma mem_lcs_two {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (x y z : L) :
    ⁅x, ⁅y, z⁆⁆ ∈ LieModule.lowerCentralSeries K L L 2 := by
  rw [LieModule.lowerCentralSeries_succ]; refine LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _)
    (by rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero];
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))

/-- Proposition 4.7 (`pro:LR cond NAL`, equations (4.1)–(4.2), `main.tex:1021`). -/
theorem nal_mulLeft_mulRight_identities {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A] (x y : A) :
    (LinearMap.mulLeft K x ∘ₗ LinearMap.mulLeft K y =
        LinearMap.mulLeft K y ∘ₗ LinearMap.mulLeft K x ∧
      LinearMap.mulLeft K y ∘ₗ LinearMap.mulLeft K x =
        LinearMap.mulRight K x ∘ₗ LinearMap.mulRight K y ∧
      LinearMap.mulRight K x ∘ₗ LinearMap.mulRight K y =
        LinearMap.mulRight K y ∘ₗ LinearMap.mulRight K x) ∧
    (LinearMap.mulLeft K y ∘ₗ LinearMap.mulRight K x = LinearMap.mulLeft K (x * y) ∧
      LinearMap.mulLeft K (x * y) = LinearMap.mulRight K (y * x) ∧
      LinearMap.mulRight K (y * x) = LinearMap.mulRight K y ∘ₗ LinearMap.mulLeft K x) :=
  ⟨⟨(NearlyAssociative.isLAlgebra_iff_mulLeft_comm K).mp inferInstance x y,
      (isNearlyAssociative_iff_mulLeft_comp K).mp inferInstance y x,
      (NearlyAssociative.isRAlgebra_iff_mulRight_comm K).mp inferInstance x y⟩,
    (isNearlyAssociative_iff_mulLeft_mulRight K).mp inferInstance y x,
    LinearMap.ext fun z ↦ IsNALAlgebra.quasi_comm x y z,
    ((isNearlyAssociative_iff_mulRight_mulLeft K).mp inferInstance y x).symm⟩

/-- Remark 4.8 (`rmk: NAL quasi-comm`, `main.tex:1040`): `(x * y) * z = z * (y * x)`. -/
theorem nal_quasi_comm {A : Type*} [Mul A] [IsNALAlgebra A] (x y z : A) :
    x * y * z = z * (y * x) := IsNALAlgebra.quasi_comm x y z

section SymmSubalg
variable (K A : Type*) [CommRing K] [Invertible (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
/-- The symmetric square `A • A` as a non-unital `K`-subalgebra of `NormSymAlg K A`. -/
def symmSquareSubalgebra : NonUnitalSubalgebra K (NormSymAlg K A) :=
  (NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)).toNonUnitalSubalgebra fun a b _ _ ↦
    NonAssocAlgebra.mul_mem_squareSubmodule a b
/-- Underlying `Submodule` of `symmSquareSubalgebra K A`. -/
theorem symmSquareSubalgebra_toSubmodule :
    (symmSquareSubalgebra K A).toSubmodule =
      NonAssocAlgebra.squareSubmodule K (NormSymAlg K A) := by rfl
/-- Membership characterization for `symmSquareSubalgebra K A`. -/
@[simp, grind =] theorem mem_symmSquareSubalgebra_iff (a : NormSymAlg K A) :
    a ∈ symmSquareSubalgebra K A ↔
      a ∈ NonAssocAlgebra.squareSubmodule K (NormSymAlg K A) := by rfl
end SymmSubalg

section InvTwo
variable {K A : Type*} [CommRing K] [Invertible (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A]

private lemma mem_center_of_mem_symmSquare {z : NormSymAlg K A}
    (hz : z ∈ NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)) :
    NormSkewAlg.toNormSkew K (NormSymAlg.ofNormSym z) ∈ LieAlgebra.center K (NormSkewAlg K A) := by
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, -, b, -, rfl⟩
    rw [← NormSymAlg.toNormSym_ofNormSym a, ← NormSymAlg.toNormSym_ofNormSym b]
    exact (IsNearlyAssociative.isFlexible_iff_symm_mem_center (R := K)).mp inferInstance _ _
  | zero => simp
  | add _ _ _ _ hu hv =>
    rw [NormSymAlg.ofNormSym_add, NormSkewAlg.toNormSkew_add]; exact add_mem hu hv
  | smul r _ _ hu =>
    rw [NormSymAlg.ofNormSym_smul, NormSkewAlg.toNormSkew_smul]; exact SMulMemClass.smul_mem r hu

private lemma associator_symm_left {x y z : NormSymAlg K A}
    (hx : x ∈ NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)) :
    associator x y z = 0 := by
  apply NormSymAlg.ext; rw [NormSymAlg.ofNormSym_zero, ← NormSymAlg.toNormSym_ofNormSym x,
    ← NormSymAlg.toNormSym_ofNormSym y, ← NormSymAlg.toNormSym_ofNormSym z,
    IsNearlyAssociative.associator_normSymAlg_eq (R := K),
    (LieModule.mem_maxTrivSubmodule K _ _ _).mp (mem_center_of_mem_symmSquare hx) _,
    lie_zero, NormSkewAlg.ofNormSkew_zero]

private lemma associator_symm_right {x y z : NormSymAlg K A}
    (hz : z ∈ NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)) :
    associator x y z = 0 := by
  have hswap : associator x y z = -associator z y x := by
    simp only [associator_apply]
    rw [mul_comm x y, mul_comm y z, mul_comm (y * x) z, mul_comm x (z * y)]; abel
  rw [hswap, associator_symm_left hz, neg_zero]

private lemma associator_symm_middle {x y z : NormSymAlg K A}
    (hy : y ∈ NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)) :
    associator x y z = 0 := by
  have hcyc : associator x y z + associator y z x + associator z x y = 0 := by
    simp only [associator_apply]; rw [mul_comm (x * y) z, mul_comm (y * z) x, mul_comm (z * x) y]
    abel
  rw [associator_symm_left hy, associator_symm_right hy, add_zero, add_zero] at hcyc; exact hcyc

private lemma nal_lcs_three_eq_bot :
    LieModule.lowerCentralSeries K (NormSkewAlg K A) (NormSkewAlg K A) 3 = ⊥ := by
  have h2 : LieModule.lowerCentralSeries K (NormSkewAlg K A) (NormSkewAlg K A) 2 ≤
      LieAlgebra.center K (NormSkewAlg K A) := by
    refine lcs_two_le_of_bracket _ fun y z w ↦ (LieModule.mem_maxTrivSubmodule K _ _ _).mpr
      fun x ↦ NormSkewAlg.ext ?_
    rw [← NormSkewAlg.toNormSkew_ofNormSkew ⁅z, w⁆, ← NormSkewAlg.toNormSkew_ofNormSkew y,
      ← NormSkewAlg.toNormSkew_ofNormSkew x, ← IsNearlyAssociative.associator_normSymAlg_eq,
      NormSkewAlg.ofNormSkew_zero, associator_apply, NormSymAlg.ofNormSym_sub]
    have h0 := nal_normSkew_normSym_eq_zero (K := K) (NormSkewAlg.ofNormSkew z)
      (NormSkewAlg.ofNormSkew w)
    have hl : NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew ⁅z, w⁆) *
        NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew x)) = 0 := by
      simpa [NormSkewAlg.toNormSkew_ofNormSkew] using h0 (NormSkewAlg.ofNormSkew x)
    have hr : NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew ⁅z, w⁆) *
        (NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew x) *
          NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew y))) = 0 := by
      simpa [NormSkewAlg.toNormSkew_ofNormSkew, NormSymAlg.toNormSym_ofNormSym] using
        h0 (NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew x) *
          NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew y)))
    rw [← NormSymAlg.toNormSym_ofNormSym (NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew ⁅z, w⁆) *
      NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew x)), hl, NormSymAlg.toNormSym_zero,
      zero_mul, NormSymAlg.ofNormSym_zero, hr, sub_zero]
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ]
  exact (LieSubmodule.mono_lie_right ⊤ h2).trans_eq
    (LieModule.ideal_oper_maxTrivSubmodule_eq_bot K (NormSkewAlg K A) (NormSkewAlg K A) ⊤)
end InvTwo

/-- `(symmSquareSubalgebra K A, •)` is a commutative associative non-unital `K`-algebra. -/
instance instNonUnitalCommRingSymmSquareSubalgebra (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNALAlgebra A] : NonUnitalCommRing (symmSquareSubalgebra K A) where
  __ := (symmSquareSubalgebra K A).toNonUnitalSubsemiring
  __ := (symmSquareSubalgebra K A).toNonUnitalNonAssocRing
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp <| by
    change (a.1 * b.1) * c.1 - a.1 * (b.1 * c.1) = 0; rw [← associator_apply]
    exact associator_symm_left a.2

/-- Corollary 4.11 (`main.tex:1096`): every `NAL`-algebra is flexible. -/
theorem nal_isFlexible (A : Type*) [Mul A] [IsNALAlgebra A] : IsFlexible A :=
  IsNALAlgebra.toIsFlexible

section CharZeroField
variable {K A : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A]

/-- Proposition 4.9 (`pro:cons of NAL`, `main.tex:1050`). -/
theorem nal_structure_consequences :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    ((NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)).map
          ((NormSkewAlg.linearEquiv K).toLinearMap ∘ₗ
            (NormSymAlg.linearEquiv K).symm.toLinearMap) ≤
        (LieAlgebra.center K (NormSkewAlg K A)).toSubmodule) ∧
      (skewSquareSubmodule K A ≤ NonAssocAlgebra.annihilator K (NormSymAlg K A)) ∧
      (∀ x y z : A, NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym K x)
            (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z)) = (2 : K)⁻¹ • associator x y z ∧
        (2 : K)⁻¹ • associator x y z = NormSkewAlg.ofNormSkew
          ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K (z * x)⁆) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨(isFlexible_iff_squareSubmodule_le_center).mp inferInstance, ?_, fun x y z ↦ ?_⟩
  · rw [skewSquareSubmodule_def, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, NonAssocAlgebra.mem_annihilator_iff]; intro z
    have hz := nal_normSkew_normSym_eq_zero (K := K) x y (NormSymAlg.ofNormSym z)
    rw [NormSymAlg.toNormSym_ofNormSym] at hz
    have hl := NormSymAlg.ext (hz.trans NormSymAlg.ofNormSym_zero.symm)
    exact ⟨hl, (mul_comm _ _).trans hl⟩
  · have hinv : NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym K x)
        (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z)) = (2 : K)⁻¹ • associator x y z := by
      have h' := congrArg ((2 : K)⁻¹ • ·) (nal_two_smul_associator_normSymAlg (K := K) x y z)
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h'
    refine ⟨hinv, hinv.symm.trans ?_⟩
    rw [IsNearlyAssociative.associator_normSymAlg_eq (R := K)]
    have hz := (LieModule.mem_maxTrivSubmodule K _ _ _).mp
      ((IsNearlyAssociative.isFlexible_iff_symm_mem_center (R := K)).mp inferInstance z x)
      (NormSkewAlg.toNormSkew K y)
    conv_rhs => rw [mul_eq_normSym_add_normSkew K z x, NormSkewAlg.toNormSkew_add,
      NormSkewAlg.bracket_add, NormSkewAlg.toNormSkew_ofNormSkew, hz, zero_add]

/-- Corollary 4.10 (`main.tex:1084`). -/
theorem nal_associator_normSymAlg_symmSquare :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    (∀ x y z t : A,
      associator (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K t)
          (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z) = 0 ∧
      associator (NormSymAlg.toNormSym K x)
          (NormSymAlg.toNormSym K y * NormSymAlg.toNormSym K t) (NormSymAlg.toNormSym K z) = 0 ∧
      associator (NormSymAlg.toNormSym K x) (NormSymAlg.toNormSym K y)
          (NormSymAlg.toNormSym K z * NormSymAlg.toNormSym K t) = 0) ∧
    (∀ a b c : symmSquareSubalgebra K A, a * b * c = a * (b * c)) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact ⟨fun x y z t ↦
    ⟨associator_symm_left
        (NonAssocAlgebra.mul_mem_squareSubmodule (NormSymAlg.toNormSym K x)
          (NormSymAlg.toNormSym K t)),
      associator_symm_middle
        (NonAssocAlgebra.mul_mem_squareSubmodule (NormSymAlg.toNormSym K y)
          (NormSymAlg.toNormSym K t)),
      associator_symm_right
        (NonAssocAlgebra.mul_mem_squareSubmodule (NormSymAlg.toNormSym K z)
          (NormSymAlg.toNormSym K t))⟩,
    fun a b c ↦ mul_assoc a b c⟩
/-- Corollary 4.12 (`cor: NAL Lie-poisson-Jordan`, `main.tex:1101`). -/
theorem nal_isLiePoissonJordanAdmissible :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    IsLiePoissonJordanAdmissible K A := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact IsNearlyAssociative.isLiePoissonJordanAdmissible_of_isFlexible
/-- Corollary 4.13 (`main.tex:1108`): `NormSkewAlg K A` is `3`-nilpotent. -/
theorem nal_normSkewAlg_three_nilpotent :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    LieModule.lowerCentralSeries K (NormSkewAlg K A) (NormSkewAlg K A) 3 = ⊥ ∧
      (∀ x y z t : NormSkewAlg K A, ⁅⁅⁅x, y⁆, z⁆, t⁆ = 0) ∧
      LieRing.IsNilpotent (NormSkewAlg K A) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨nal_lcs_three_eq_bot, fun x y z t ↦ ?_,
    (LieModule.isNilpotent_iff K _ _).mpr ⟨3, nal_lcs_three_eq_bot⟩⟩
  have h3 : ⁅t, ⁅z, ⁅y, x⁆⁆⁆ ∈
      LieModule.lowerCentralSeries K (NormSkewAlg K A) (NormSkewAlg K A) 3 :=
    LieModule.lowerCentralSeries_succ (R := K) (L := NormSkewAlg K A) (M := NormSkewAlg K A) 2 ▸
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (mem_lcs_two z y x)
  rw [nal_lcs_three_eq_bot, LieSubmodule.mem_bot] at h3
  rw [NormSkewAlg.bracket_skew x y, NormSkewAlg.neg_bracket, NormSkewAlg.bracket_skew _ z,
    neg_neg, NormSkewAlg.bracket_skew _ t, h3, neg_zero]
/-- Corollary 4.14 (`main.tex:1115`): equivalence of associativity of `A`, associativity of `A⁺`,
and `2`-nilpotency of `A⁻`. -/
theorem nal_associative_tfae :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    List.TFAE
      [∀ x y z : A, associator x y z = 0, ∀ x y z : NormSymAlg K A, associator x y z = 0,
       LieModule.lowerCentralSeries K (NormSkewAlg K A) (NormSkewAlg K A) 2 = ⊥] := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  tfae_have 1 → 2 := fun h a b c ↦ NormSymAlg.ext <| sub_eq_zero.mp <| by
    have h2 : (2 : K) • (NormSymAlg.ofNormSym (associator a b c) - 0) = 0 := by
      rw [sub_zero, ← NormSymAlg.toNormSym_ofNormSym a, ← NormSymAlg.toNormSym_ofNormSym b,
        ← NormSymAlg.toNormSym_ofNormSym c, nal_two_smul_associator_normSymAlg, h]
    simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0)] using
      congrArg ((2 : K)⁻¹ • ·) h2
  tfae_have 2 → 3 := fun h ↦ by
    rw [← le_bot_iff]; refine lcs_two_le_of_bracket ⊥ fun y z x ↦ NormSkewAlg.ext ?_
    rw [← NormSkewAlg.toNormSkew_ofNormSkew y, ← NormSkewAlg.toNormSkew_ofNormSkew z,
      ← NormSkewAlg.toNormSkew_ofNormSkew x, ← IsNearlyAssociative.associator_normSymAlg_eq,
      h, NormSymAlg.ofNormSym_zero, NormSkewAlg.ofNormSkew_zero]
  tfae_have 3 → 1 := fun h x y z ↦ by
    have hyzx := mem_lcs_two (K := K) (NormSkewAlg.toNormSkew K y)
      (NormSkewAlg.toNormSkew K z) (NormSkewAlg.toNormSkew K x)
    rw [h, LieSubmodule.mem_bot] at hyzx
    have hs : associator (NormSymAlg.toNormSym K x) (NormSymAlg.toNormSym K y)
        (NormSymAlg.toNormSym K z) = 0 := NormSymAlg.ext <| by
      rw [IsNearlyAssociative.associator_normSymAlg_eq (R := K), hyzx,
        NormSkewAlg.ofNormSkew_zero, NormSymAlg.ofNormSym_zero]
    rw [← nal_two_smul_associator_normSymAlg (K := K) x y z, hs,
      NormSymAlg.ofNormSym_zero, smul_zero]
  tfae_finish
/-- Equivalence between `lowerCentralSeries ... 2 = ⊥` and `∀ x y z, ⁅⁅x, y⁆, z⁆ = 0`. -/
theorem nal_associative_iff_two_nilpotent_bracket :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    LieModule.lowerCentralSeries K (NormSkewAlg K A) (NormSkewAlg K A) 2 = ⊥ ↔
      ∀ x y z : NormSkewAlg K A, ⁅⁅x, y⁆, z⁆ = 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have hxyz := mem_lcs_two (K := K) z x y
    rw [h, LieSubmodule.mem_bot] at hxyz; rw [NormSkewAlg.bracket_skew, hxyz, neg_zero]
  · rw [← le_bot_iff]; refine lcs_two_le_of_bracket ⊥ fun y z w ↦ ?_
    rw [LieSubmodule.mem_bot, ← lie_skew, h z w y, neg_zero]
end CharZeroField
end StructureTheory

/-! ### 5. Central extension structure and four-condition characterization -/

section CentralExt
section IdealDefs
variable (K A : Type*) [CommRing K] [Invertible (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A]
/-- The symmetric square `A • A` as a central `LieIdeal` of `NormSkewAlg K A`. -/
def symmSquareLieIdeal : LieIdeal K (NormSkewAlg K A) :=
  { (NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)).comap
        ((NormSymAlg.linearEquiv K).toLinearMap ∘ₗ
          (NormSkewAlg.linearEquiv K).symm.toLinearMap) with
    lie_mem := fun {x y} hy ↦ by
      have hz : ⁅x, y⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule K _ _ _).mp (mem_center_of_mem_symmSquare hy) x
      change NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew ⁅x, y⁆) ∈
        NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)
      rw [hz, NormSkewAlg.ofNormSkew_zero, NormSymAlg.toNormSym_zero]; exact zero_mem _ }
/-- Membership characterization for `symmSquareLieIdeal K A`. -/
@[simp, grind =] theorem mem_symmSquareLieIdeal_iff (x : NormSkewAlg K A) :
    x ∈ symmSquareLieIdeal K A ↔
      NormSymAlg.toNormSym K (NormSkewAlg.ofNormSkew x) ∈
        NonAssocAlgebra.squareSubmodule K (NormSymAlg K A) := by rfl
/-- `symmSquareLieIdeal K A` lies in the Lie center of `NormSkewAlg K A`. -/
theorem symmSquareLieIdeal_le_center :
    symmSquareLieIdeal K A ≤ LieAlgebra.center K (NormSkewAlg K A) :=
  fun _ hx ↦ mem_center_of_mem_symmSquare hx
instance instIsLieAbelianSymmSquareLieIdeal : IsLieAbelian (symmSquareLieIdeal K A) :=
  LieAlgebra.abelian_of_le_center K (NormSkewAlg K A) (symmSquareLieIdeal K A)
    (symmSquareLieIdeal_le_center K A)
/-- Short exact sequence `0 → symmSquareLieIdeal K A → NormSkewAlg K A →
NormSkewAlg K A ⧸ symmSquareLieIdeal K A → 0`. -/
noncomputable def centralExtension :
    LieAlgebra.Extension K (symmSquareLieIdeal K A) (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) :=
  (⟨LieIdeal.ker_incl _, LieIdeal.range_mkQ _,
    by rw [LieIdeal.incl_range, LieIdeal.mkQ_ker]⟩ :
      LieAlgebra.IsExtension (symmSquareLieIdeal K A).incl (symmSquareLieIdeal K A).mkQ).extension
/-- Identification of `NormSkewAlg K A` with `(centralExtension K A).L`. -/
noncomputable def centralExtensionEquiv : NormSkewAlg K A ≃ₗ⁅K⁆ (centralExtension K A).L :=
  LieEquiv.refl
end IdealDefs

section CentralCharZero
variable {K A : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A]

/-- Proposition 4.15 (`pro: A^- central extension`, complement-explicit form). -/
theorem nal_normSkewAlg_centralExtension_of_isCompl (g : Submodule K (NormSkewAlg K A))
    (hg : let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      IsCompl (symmSquareLieIdeal K A).toSubmodule g) :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let := (centralExtension K A).ringModuleOf
    let := (centralExtension K A).lieModuleOf
    (symmSquareLieIdeal K A).mkQ.IsCentralExtension ∧
      LieModule.IsTrivial (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) (symmSquareLieIdeal K A) ∧
      ∃ c : LieModule.Cohomology.twoCocycle K
          (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) (symmSquareLieIdeal K A),
        ∃ e : NormSkewAlg K A ≃ₗ⁅K⁆ LieAlgebra.ofTwoCocycle c,
          (LieAlgebra.ofTwoCocycle.proj c).comp e.toLieHom = (symmSquareLieIdeal K A).mkQ := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let := (centralExtension K A).ringModuleOf; let := (centralExtension K A).lieModuleOf
  have hce : (symmSquareLieIdeal K A).mkQ.IsCentralExtension :=
    ⟨LieIdeal.surjective_mkQ _, by rw [LieIdeal.mkQ_ker]; exact symmSquareLieIdeal_le_center K A⟩
  have htriv :
      LieModule.IsTrivial (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) (symmSquareLieIdeal K A) := by
    refine ⟨fun q m ↦ ?_⟩; obtain ⟨z, rfl⟩ := LieIdeal.surjective_mkQ (symmSquareLieIdeal K A) q
    change ⁅(centralExtension K A).proj (centralExtensionEquiv K A z), m⁆ = 0
    rw [(centralExtension K A).ringModuleOf_bracket_proj m (centralExtensionEquiv K A z),
      show ⁅centralExtensionEquiv K A z, (centralExtension K A).toKer m⁆ = 0 from
        Subtype.ext <| (LieModule.mem_maxTrivSubmodule K _ _ _).mp
          (symmSquareLieIdeal_le_center K A m.2) z, map_zero]
  let E := centralExtension K A
  let s : (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) →ₗ[K] E.L :=
    (centralExtensionEquiv K A).toLinearMap ∘ₗ g.subtype ∘ₗ
      ((symmSquareLieIdeal K A).toSubmodule.quotientEquivOfIsCompl g hg).toLinearMap
  have hs : Function.LeftInverse E.proj s := fun q ↦ Submodule.mk_quotientEquivOfIsCompl_apply hg q
  refine ⟨hce, htriv, E.twoCocycleOf hs,
    (centralExtensionEquiv K A).trans (E.ofTwoCocycleEquiv hs).symm, ?_⟩
  ext x; have hproj := E.proj_ofTwoCocycleEquiv hs
    ((E.ofTwoCocycleEquiv hs).symm (centralExtensionEquiv K A x))
  rwa [LieEquiv.apply_symm_apply, eq_comm] at hproj
/-- Proposition 4.15 (`pro: A^- central extension`, `main.tex:1146`). -/
theorem nal_normSkewAlg_centralExtension :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let := (centralExtension K A).ringModuleOf
    let := (centralExtension K A).lieModuleOf
    (symmSquareLieIdeal K A).mkQ.IsCentralExtension ∧
      LieModule.IsTrivial (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) (symmSquareLieIdeal K A) ∧
      ∃ c : LieModule.Cohomology.twoCocycle K
          (NormSkewAlg K A ⧸ symmSquareLieIdeal K A) (symmSquareLieIdeal K A),
        ∃ e : NormSkewAlg K A ≃ₗ⁅K⁆ LieAlgebra.ofTwoCocycle c,
          (LieAlgebra.ofTwoCocycle.proj c).comp e.toLieHom = (symmSquareLieIdeal K A).mkQ := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨g, hg⟩ := Submodule.exists_isCompl (symmSquareLieIdeal K A).toSubmodule
  exact nal_normSkewAlg_centralExtension_of_isCompl g hg
/-- Remark 4.16 (`main.tex:1176`): quotient isomorphism with `pr_g([x, y])`. -/
theorem nal_centralExtension_quotient_iso (g : Submodule K (NormSkewAlg K A))
    (hg : let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      IsCompl (symmSquareLieIdeal K A).toSubmodule g) :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let p := (symmSquareLieIdeal K A).toSubmodule.quotientEquivOfIsCompl g hg
    let br : g → g → g := fun x y ↦ p (LieIdeal.mkQ (symmSquareLieIdeal K A) ⁅(x : NormSkewAlg K A),
      (y : NormSkewAlg K A)⁆)
    Nonempty ((NormSkewAlg K A ⧸ symmSquareLieIdeal K A) ≃ₗ[K] g) ∧
      (∀ x y : g, (LieIdeal.mkQ (symmSquareLieIdeal K A) (br x y : NormSkewAlg K A)) =
        ⁅LieIdeal.mkQ (symmSquareLieIdeal K A) x, LieIdeal.mkQ (symmSquareLieIdeal K A) y⁆) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨⟨(symmSquareLieIdeal K A).toSubmodule.quotientEquivOfIsCompl g hg⟩, fun x y ↦ ?_⟩
  rw [← LieHom.map_lie]; exact Submodule.mk_quotientEquivOfIsCompl_apply hg _
end CentralCharZero
private lemma mul_polarized_of_ann_center {K A : Type*} [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A]
    (hsymZ : ∀ x y z : A, ⁅NormSkewAlg.toNormSkew K (NormSymAlg.ofNormSym
      (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K y)), NormSkewAlg.toNormSkew K z⁆ = 0)
    (hskewAnn : ∀ x y z : A, NormSymAlg.ofNormSym (NormSymAlg.toNormSym K
      (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) *
      NormSymAlg.toNormSym K z) = 0) (x y z : A) :
    x * (y * z) = NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x,
        ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K z⁆⁆ +
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym K x *
        (NormSymAlg.toNormSym K y * NormSymAlg.toNormSym K z)) := by
  rw [mul_eq_normSym_add_normSkew K y z, mul_add, mul_eq_normSym_add_normSkew K x
      (NormSymAlg.ofNormSym (NormSymAlg.toNormSym K y * NormSymAlg.toNormSym K z)),
    mul_eq_normSym_add_normSkew K x (NormSkewAlg.ofNormSkew
      ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K z⁆),
    NormSymAlg.toNormSym_ofNormSym, NormSkewAlg.toNormSkew_ofNormSkew,
    show NormSymAlg.ofNormSym (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K
      (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K z⁆)) = 0 by
        rw [mul_comm]; exact hskewAnn y z x,
    show NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K
      (NormSymAlg.ofNormSym (NormSymAlg.toNormSym K y * NormSymAlg.toNormSym K z))⁆ = 0 by
        rw [NormSkewAlg.bracket_skew, hsymZ y z x, neg_zero, NormSkewAlg.ofNormSkew_zero],
    zero_add, add_zero, add_comm]

/-- Proposition 4.17 (`pro: characterization NAL`, `main.tex:1186`): four-condition
characterization of `NAL`-algebras over a characteristic-zero field `K`. -/
theorem isNALAlgebra_iff_four_conditions {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    IsNALAlgebra A ↔ IsLieAdmissible K A ∧
      ((NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)).map
          ((NormSkewAlg.linearEquiv K).toLinearMap ∘ₗ
            (NormSymAlg.linearEquiv K).symm.toLinearMap) ≤ skewCenter K A) ∧
      (skewSquareSubmodule K A ≤ NonAssocAlgebra.annihilator K (NormSymAlg K A)) ∧
      (∀ x y z : A, NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym K x)
        (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z)) =
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K (z * x)⁆) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  dsimp only; refine ⟨fun hnal ↦ ?_, fun ⟨hadm, hsymZ, hskewAnn, hasso⟩ ↦ ?_⟩
  · have hcons := nal_structure_consequences (K := K) (A := A)
    exact ⟨⟨fun x y z ↦ leibniz_lie x y z⟩, skewCenter_eq_center K A ▸ hcons.1, hcons.2.1,
      fun x y z ↦ (hcons.2.2 x y z).1.trans (hcons.2.2 x y z).2⟩
  · have hjac := (isLieAdmissible_iff_jacobi_sum K A).mp hadm
    have hsymZ' (x y z : A) : ⁅NormSkewAlg.toNormSkew K (NormSymAlg.ofNormSym
        (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K y)), NormSkewAlg.toNormSkew K z⁆ = 0 :=
      mem_skewCenter_iff.mp
        (hsymZ ⟨_, NonAssocAlgebra.mul_mem_squareSubmodule (NormSymAlg.toNormSym K x)
          (NormSymAlg.toNormSym K y), rfl⟩)
        (NormSkewAlg.toNormSkew K z)
    have hskewAnn' (x y z : A) : NormSymAlg.ofNormSym (NormSymAlg.toNormSym K
        (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) *
        NormSymAlg.toNormSym K z) = 0 := congrArg NormSymAlg.ofNormSym
      (NonAssocAlgebra.mem_annihilator_iff.mp
        (hskewAnn (skew_mul_mem_skewSquareSubmodule x y)) (NormSymAlg.toNormSym K z)).1
    have hasso' (x y z : A) : NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym K x)
        (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z)) = NormSkewAlg.ofNormSkew
        ⁅NormSkewAlg.toNormSkew K y, ⁅NormSkewAlg.toNormSkew K z, NormSkewAlg.toNormSkew K x⁆⁆ := by
      rw [hasso x y z, mul_eq_normSym_add_normSkew K z x, NormSkewAlg.toNormSkew_add,
        NormSkewAlg.bracket_add, show ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K
          (NormSymAlg.ofNormSym (NormSymAlg.toNormSym K z * NormSymAlg.toNormSym K x))⁆ = 0 by
            rw [NormSkewAlg.bracket_skew, hsymZ' z x y, neg_zero],
        zero_add, NormSkewAlg.toNormSkew_ofNormSkew]
    have hna : IsNearlyAssociative A :=
      (NearlyAssociative.isNearlyAssociative_iff_normSkewAlg_lie_and_symm K).mpr ⟨hjac, hasso',
        fun x y z ↦ by rw [hskewAnn' x y z, hskewAnn' x z y, hsymZ' x y z, hsymZ' x z y,
          NormSkewAlg.ofNormSkew_zero]; abel⟩
    have hl : IsLAlgebra A := by
      rw [NearlyAssociative.isLAlgebra_iff]; intro x y z
      rw [← sub_eq_zero, mul_polarized_of_ann_center hsymZ' hskewAnn' x y z,
        mul_polarized_of_ann_center hsymZ' hskewAnn' y x z]
      let sx := NormSymAlg.toNormSym K x; let sy := NormSymAlg.toNormSym K y
      let sz := NormSymAlg.toNormSym K z; let kx := NormSkewAlg.toNormSkew K x
      let ky := NormSkewAlg.toNormSkew K y; let kz := NormSkewAlg.toNormSkew K z
      have hsym_diff : NormSymAlg.ofNormSym (sx * (sy * sz)) -
          NormSymAlg.ofNormSym (sy * (sx * sz)) = NormSkewAlg.ofNormSkew ⁅kz, ⁅kx, ky⁆⁆ := by
        have hass := hasso' y z x
        rwa [associator_apply, mul_comm sz sx, mul_comm (sy * sz) sx,
          NormSymAlg.ofNormSym_sub] at hass
      have hjac_flip : ⁅kx, ⁅ky, kz⁆⁆ + ⁅ky, ⁅kz, kx⁆⁆ + ⁅kz, ⁅kx, ky⁆⁆ = 0 := by
        have hj := hjac kx ky kz
        rw [NormSkewAlg.bracket_skew ⁅kx, ky⁆, NormSkewAlg.bracket_skew ⁅ky, kz⁆,
          NormSkewAlg.bracket_skew ⁅kz, kx⁆] at hj; exact neg_eq_zero.mp (by rw [← hj]; abel)
      rw [show (NormSkewAlg.ofNormSkew ⁅kx, ⁅ky, kz⁆⁆ + NormSymAlg.ofNormSym (sx * (sy * sz))) -
          (NormSkewAlg.ofNormSkew ⁅ky, ⁅kx, kz⁆⁆ + NormSymAlg.ofNormSym (sy * (sx * sz))) =
          NormSkewAlg.ofNormSkew ⁅kx, ⁅ky, kz⁆⁆ + NormSkewAlg.ofNormSkew (-⁅ky, ⁅kx, kz⁆⁆) +
            (NormSymAlg.ofNormSym (sx * (sy * sz)) - NormSymAlg.ofNormSym (sy * (sx * sz))) by
          rw [NormSkewAlg.ofNormSkew_neg]; abel,
        show -⁅ky, ⁅kx, kz⁆⁆ = ⁅ky, ⁅kz, kx⁆⁆ by
          rw [NormSkewAlg.bracket_skew kx kz, NormSkewAlg.bracket_neg, neg_neg],
        hsym_diff, ← NormSkewAlg.ofNormSkew_add, ← NormSkewAlg.ofNormSkew_add, hjac_flip,
        NormSkewAlg.ofNormSkew_zero]
    exact { hna, hl with }
end CentralExt
end Papers.arxiv_2409_00390
end

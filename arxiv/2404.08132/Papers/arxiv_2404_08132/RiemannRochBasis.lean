/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Mosallaei, Farzaneh Ghanbari,
   Sepideh Farivar, Vahid Nourozi, "Goppa Codes: Key to High Efficiency and Reliability in
   Communications", arXiv:2404.08132 (v1), https://arxiv.org/abs/2404.08132. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_08132/README.md.
-/

public import PaperLib.FieldTheory.FunctionField.WeierstrassSemigroup
public import Papers.arxiv_2404_08132.RationalPoints

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# AG Codes, Riemann–Roch Bases, and Dimension Formulas on `y ^ q + y = x ^ ((q + 1) / 2)`

Section 2.1 and non-refuted / Case-1-repaired Section 3 of `arXiv:2404.08132v1` on
`𝒳 : y ^ q + y = x ^ ((q + 1) / 2)` (`Nat.card k = q ^ 2`, `q` odd;
`access.tex:125-158, 161-173, 191-200, 206-212`): `agCode`, duals, `hermitianInnerT`, `Lemma 3.1`
disproof + `trueRiemannRochBasis` / `symRiemannRochBasis`, `H(P_∞) = ⟨q, (q + 1) / 2⟩`, Dimension
Proposition `(1)–(5)` repairs/disproofs, and principal-shift monomial equivalence.
-/

public section

namespace Papers.arxiv_2404_08132

noncomputable section

open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

/-! ### 1. AG codes, designed distances, Euclidean duals, and Hermitian inner product -/

section AGCParameters

private lemma three_le_odd {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : 3 ≤ q := by
  have := FiniteField.one_lt_of_natCard_eq_sq hq; obtain ⟨r, rfl⟩ := hq_odd; omega

private lemma fintypeCard_affinePoint_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Fintype.card (AffinePoint k q) = (q ^ 3 + q) / 2 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_affinePoint_eq k q hq hq_odd

private lemma genus_odd_eq (r : ℕ) : (2 * r + 1 - 1) ^ 2 / 4 = r ^ 2 := by
  rw [show 2 * r + 1 - 1 = 2 * r by omega, show (2 * r) ^ 2 = 4 * r ^ 2 by ring]; omega

section
variable (k : Type*) [Field k] [Finite k] (q : ℕ) (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
  [Fact (Irreducible (equationPolynomial k q))]

private lemma degree_zsmul_inftyPlace (m : ℤ) :
    Divisor.degree (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) = m := by
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, degree_inftyPlace, Nat.cast_one, mul_one]

/-- The evaluation divisor `affineEvalDivisor` equals `Divisor.goppaEvalDivisor affinePlace`. -/
theorem affineEvalDivisor_eq_goppaEvalDivisor :
    affineEvalDivisor k q hq hq_odd = Divisor.goppaEvalDivisor (affinePlace k q hq hq_odd) := by
  refine (Divisor.eq_of_le_of_degree_eq (isFunctionField k q) ?_ ?_).symm
  · rw [WeilDivisor.le_iff]; intro R
    by_cases hR : ∃ pt : AffinePoint k q, affinePlace k q hq hq_odd pt = R
    · obtain ⟨pt, rfl⟩ := hR; rw [Divisor.coeff_goppaEvalDivisor_apply
        (affinePlace_injective k q hq hq_odd), coeff_affineEvalDivisor_affinePlace]
    · push Not at hR; rw [Divisor.coeff_goppaEvalDivisor_of_forall_ne (fun pt h ↦ hR pt h.symm)]
      rcases eq_or_ne R (inftyPlace k q hq hq_odd) with rfl | hRinf
      · rw [coeff_affineEvalDivisor_inftyPlace]
      · have hprin := congrArg (·.coeff R) (principal_genX_pow_sub_genX k q hq hq_odd)
        rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne hRinf, mul_zero, sub_zero] at hprin
        have hX := genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hRinf
        exact hprin ▸ (Place.mem_integers_iff_ord_nonneg R).mp (sub_mem (pow_mem hX _) hX)
  · rw [Divisor.degree_goppaEvalDivisor (degree_affinePlace k q hq hq_odd),
      fintypeCard_affinePoint_eq k q hq hq_odd, degree_affineEvalDivisor]

/-- The divisor `m • P_∞` is disjoint from every affine evaluation place. -/
theorem coeff_zsmul_inftyPlace_affinePlace (m : ℤ) (pt : AffinePoint k q) :
    (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)).coeff
      (affinePlace k q hq hq_odd pt) = 0 := by
  rw [WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne (affinePlace_ne_inftyPlace k q hq hq_odd pt), mul_zero]

/-- The one-point algebraic geometry Goppa code `C_m = C_L(D, m P_∞)` on
`y ^ q + y = x ^ ((q + 1) / 2)`. -/
def agCode (m : ℤ) : LinearCode k (AffinePoint k q) :=
  Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd)
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)

/-- Definitional formula for `agCode`. -/
theorem agCode_def (m : ℤ) :
    agCode k q hq hq_odd m = Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd)
      (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) := by rfl

/-- Dimension formula `dim C_L(D, G) = ℓ(G) - ℓ(G - D)` for any divisor `G` disjoint from `D`. -/
theorem finrank_goppaEvalCode_curve {G : Divisor k (FunctionField k q)}
    (hG : ∀ pt, G.coeff (affinePlace k q hq hq_odd pt) = 0) :
    Module.finrank k (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG) =
      G.dim - Divisor.dim (G - affineEvalDivisor k q hq hq_odd) := by
  rw [affineEvalDivisor_eq_goppaEvalDivisor]
  exact Divisor.finrank_goppaEvalCode (isFunctionField k q)
    (affinePlace_injective k q hq hq_odd) (degree_affinePlace k q hq hq_odd) hG

/-- Nonspecial dimension `dim C_L(D, G) = deg G + 1 - g` when `2g - 2 < deg G < n_aff`. -/
theorem finrank_goppaEvalCode_curve_of_nonspecial {G : Divisor k (FunctionField k q)}
    (hG : ∀ pt, G.coeff (affinePlace k q hq hq_odd pt) = 0)
    (hlow : 2 * (genus k (FunctionField k q) : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card (AffinePoint k q)) :
    (Module.finrank k (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG) : ℤ) =
      Divisor.degree G + 1 - genus k (FunctionField k q) :=
  Divisor.finrank_goppaEvalCode_of_nonspecial (isFunctionField k q)
    (isIntegrallyClosedIn k q hq hq_odd) (affinePlace_injective k q hq hq_odd)
    (degree_affinePlace k q hq hq_odd) hG hlow hhigh

/-- Euclidean dual code identity `C_L(D, G)^⊥ = C_Ω(D, G)`. -/
theorem euclideanDual_goppaEvalCode_curve {G : Divisor k (FunctionField k q)}
    (hG : ∀ pt, G.coeff (affinePlace k q hq hq_odd pt) = 0) :
    Submodule.euclideanDual (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG) =
      Divisor.goppaDiffCode (affinePlace k q hq hq_odd) G :=
  (Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode (isFunctionField k q)
    (isIntegrallyClosedIn k q hq hq_odd) (affinePlace_injective k q hq hq_odd)
    (degree_affinePlace k q hq hq_odd) hG).symm

/-- Dimension of the Euclidean dual code `C_L(D, G)^⊥`: `k^⊥ = n_aff - k`. -/
theorem finrank_euclideanDual_goppaEvalCode_curve {G : Divisor k (FunctionField k q)}
    (hG : ∀ pt, G.coeff (affinePlace k q hq hq_odd pt) = 0) :
    Module.finrank k
        (Submodule.euclideanDual (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG)) =
      Fintype.card (AffinePoint k q) -
        Module.finrank k (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG) := by
  have := Submodule.finrank_add_finrank_euclideanDual
    (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG); omega

/-- Exact dimension formula for `agCode`: `dim C_m = ℓ(m P_∞) - ℓ(m P_∞ - D)`. -/
theorem finrank_agCode (m : ℤ) :
    Module.finrank k (agCode k q hq hq_odd m) =
      Divisor.dim (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) -
        Divisor.dim (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd) -
          affineEvalDivisor k q hq hq_odd) :=
  finrank_goppaEvalCode_curve k q hq hq_odd (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)

/-- When `m < n_aff`, the evaluation map on `L(m P_∞)` is injective and `dim C_m = ℓ(m P_∞)`. -/
theorem finrank_agCode_of_lt {m : ℤ} (hm : m < (((q ^ 3 + q) / 2 : ℕ) : ℤ)) :
    Module.finrank k (agCode k q hq hq_odd m) =
      Divisor.dim (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) :=
  Divisor.finrank_goppaEvalCode_of_degree_lt (isFunctionField k q)
    (affinePlace_injective k q hq hq_odd) (degree_affinePlace k q hq hq_odd)
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)
    (by rwa [degree_zsmul_inftyPlace, fintypeCard_affinePoint_eq k q hq hq_odd])

/-- Dimension of the Euclidean dual code of `agCode`: `dim C_m^⊥ = n_aff - dim C_m`. -/
theorem finrank_euclideanDual_agCode (m : ℤ) :
    Module.finrank k (Submodule.euclideanDual (agCode k q hq hq_odd m)) =
      Fintype.card (AffinePoint k q) - Module.finrank k (agCode k q hq hq_odd m) :=
  finrank_euclideanDual_goppaEvalCode_curve k q hq hq_odd
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)

end

/-- Characterization of codewords in `agCode k q hq hq_odd m`. -/
@[simp]
theorem mem_agCode_iff {k : Type*} [Field k] [Finite k] {q : ℕ} (hq : Nat.card k = q ^ 2)
    {hq_odd : Odd q} [Fact (Irreducible (equationPolynomial k q))] {m : ℤ}
    {c : AffinePoint k q → k} :
    c ∈ agCode k q hq hq_odd m ↔
      ∃ f : riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)),
        Divisor.goppaEvalLinearMap (degree_affinePlace k q hq hq_odd)
          (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) f = c :=
  Divisor.mem_goppaEvalCode_iff

/-- Designed minimum distance `n_aff - deg G ≤ d(C_L(D, G))` when `C_L(D, G) ≠ ⊥`. -/
theorem designedDistance_goppaEvalCode_curve (k : Type*) [Field k] [Finite k] [DecidableEq k]
    (q : ℕ) (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] {G : Divisor k (FunctionField k q)}
    (hG : ∀ pt, G.coeff (affinePlace k q hq hq_odd pt) = 0)
    (hne : Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG ≠ ⊥) :
    (Fintype.card (AffinePoint k q) : ℤ) - Divisor.degree G ≤
      (Set.hammingMinDist (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG :
        Set (AffinePoint k q → k)) : ℤ) :=
  Divisor.sub_degree_le_hammingMinDist_goppaEvalCode (isFunctionField k q)
    (affinePlace_injective k q hq hq_odd) (degree_affinePlace k q hq hq_odd) hG hne

/-- Dual designed minimum distance `deg G - (2g - 2) ≤ d(C_L(D, G)^⊥)` when nonzero. -/
theorem designedDistance_euclideanDual_goppaEvalCode_curve (k : Type*) [Field k] [Finite k]
    [DecidableEq k] (q : ℕ) (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] {G : Divisor k (FunctionField k q)}
    (hG : ∀ pt, G.coeff (affinePlace k q hq hq_odd pt) = 0)
    (hne : Submodule.euclideanDual
      (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG) ≠ ⊥) :
    Divisor.degree G - (2 * (genus k (FunctionField k q) : ℤ) - 2) ≤
      (Set.hammingMinDist (Submodule.euclideanDual
        (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd) hG) :
          Set (AffinePoint k q → k)) : ℤ) := by
  rw [euclideanDual_goppaEvalCode_curve] at hne ⊢
  exact Divisor.degree_sub_two_mul_genus_sub_two_le_hammingMinDist_goppaDiffCode
    (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd)
    (affinePlace_injective k q hq hq_odd) (degree_affinePlace k q hq hq_odd) hG hne

/-- Designed minimum distance of `agCode`: `n_aff - m ≤ d(C_m)` when `C_m ≠ ⊥`. -/
theorem designedDistance_agCode {k : Type*} [Field k] [Finite k] [DecidableEq k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))]
    {m : ℤ} (hne : agCode k q hq hq_odd m ≠ ⊥) :
    (((q ^ 3 + q) / 2 : ℕ) : ℤ) - m ≤
      (Set.hammingMinDist (agCode k q hq hq_odd m : Set (AffinePoint k q → k)) : ℤ) := by
  have h := designedDistance_goppaEvalCode_curve k q hq hq_odd
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) hne
  rwa [fintypeCard_affinePoint_eq k q hq hq_odd, degree_zsmul_inftyPlace] at h

/-- Designed dual minimum distance of `agCode`: `m - (2g - 2) ≤ d(C_m^⊥)` when `C_m^⊥ ≠ ⊥`. -/
theorem designedDistance_euclideanDual_agCode {k : Type*} [Field k] [Finite k] [DecidableEq k]
    {q : ℕ} (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] {m : ℤ}
    (hne : Submodule.euclideanDual (agCode k q hq hq_odd m) ≠ ⊥) :
    m - (2 * (genus k (FunctionField k q) : ℤ) - 2) ≤
      (Set.hammingMinDist
        (Submodule.euclideanDual (agCode k q hq hq_odd m) : Set (AffinePoint k q → k)) : ℤ) := by
  have h := designedDistance_euclideanDual_goppaEvalCode_curve k q hq hq_odd
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) hne
  rwa [degree_zsmul_inftyPlace] at h

/-- The right-conjugate Hermitian pairing `<a, b>_T = ∑ i, a_i b_i^q` as written in the paper. -/
def hermitianInnerT {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ) (a b : ι → F) : F :=
  ∑ i, a i * (b i) ^ q

/-- Definitional formula for `hermitianInnerT`. -/
theorem hermitianInnerT_def {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ) (a b : ι → F) :
    hermitianInnerT q a b = ∑ i, a i * (b i) ^ q := by rfl

/-- `hermitianInnerT q a b` coincides with `CodingTheory.hermitianInner q b a`. -/
theorem hermitianInnerT_eq_hermitianInner_swap {F ι : Type*} [CommSemiring F] [Fintype ι]
    (q : ℕ) (a b : ι → F) : hermitianInnerT q a b = CodingTheory.hermitianInner q b a := by
  rw [hermitianInnerT_def, CodingTheory.hermitianInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section
variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- Over a finite field of order `q ^ 2`, vanishing of `<a, b>_T` is equivalent to vanishing of
`CodingTheory.hermitianInner q a b`. -/
theorem hermitianInnerT_eq_zero_iff {q : ℕ} (hq : Nat.card F = q ^ 2) (a b : ι → F) :
    hermitianInnerT q a b = 0 ↔ CodingTheory.hermitianInner q a b = 0 := by
  rw [hermitianInnerT_eq_hermitianInner_swap]; exact CodingTheory.hermitianInner_eq_zero_comm hq b a

/-- Membership in `Submodule.hermitianDual q hq C` characterized via `hermitianInnerT`. -/
theorem mem_hermitianDual_iff_hermitianInnerT {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} {v : ι → F} :
    v ∈ Submodule.hermitianDual q hq C ↔ ∀ c ∈ C, hermitianInnerT q v c = 0 := by
  rw [Submodule.mem_hermitianDual]
  exact forall₂_congr fun c _ ↦ (hermitianInnerT_eq_zero_iff hq v c).symm

/-- Hermitian self-orthogonality characterized via `hermitianInnerT`. -/
theorem isHermitianSelfOrthogonal_iff_hermitianInnerT {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} :
    Submodule.IsHermitianSelfOrthogonal q hq C ↔ ∀ a ∈ C, ∀ b ∈ C, hermitianInnerT q a b = 0 := by
  rw [Submodule.isHermitianSelfOrthogonal_iff]
  exact forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ (hermitianInnerT_eq_zero_iff hq a b).symm

end

end AGCParameters

/-! ### 2. Monomial bases of `L(m P_∞)`, Weierstrass semigroup, and disproof of Lemma 3.1 -/

section MonomialBases

/-- The monomial `x ^ i * y ^ j` in `FunctionField k q`. -/
def monomialFn (k : Type*) [Field k] (q : ℕ) (p : ℕ × ℕ) : FunctionField k q :=
  genX k q ^ p.1 * genY k q ^ p.2

/-- Definitional formula for `monomialFn`. -/
theorem monomialFn_def (k : Type*) [Field k] (q : ℕ) (p : ℕ × ℕ) :
    monomialFn k q p = genX k q ^ p.1 * genY k q ^ p.2 := by rfl

/-- The true basis index set `{(i, j) | 0 ≤ j < q ∧ i * q + j * ((q + 1) / 2) ≤ m}` for
`L(m P_∞)`. -/
def trueMonomialIdx (q : ℕ) (m : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range (m.toNat + 1) ×ˢ Finset.range q).filter
    fun p ↦ ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m

/-- Membership characterization for `trueMonomialIdx` when `1 ≤ q`. -/
@[simp]
theorem mem_trueMonomialIdx_iff {q : ℕ} (hq1 : 1 ≤ q) {m : ℤ} {p : ℕ × ℕ} :
    p ∈ trueMonomialIdx q m ↔ p.2 < q ∧ ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m := by
  simp only [trueMonomialIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun ⟨hj, hm⟩ ↦ ⟨⟨?_, hj⟩, hm⟩⟩
  have := Nat.le_mul_of_pos_right p.1 hq1; omega

/-- The paper's restricted index set `{(i, j) | 0 ≤ j ≤ (q - 1) / 2 ∧ i q + j (q + 1) / 2 ≤ m}`
from `Lemma 3.1`. -/
def paperMonomialIdx (q : ℕ) (m : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range (m.toNat + 1) ×ˢ Finset.range ((q - 1) / 2 + 1)).filter
    fun p ↦ ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m

/-- Membership characterization for `paperMonomialIdx` when `1 ≤ q`. -/
@[simp]
theorem mem_paperMonomialIdx_iff {q : ℕ} (hq1 : 1 ≤ q) {m : ℤ} {p : ℕ × ℕ} :
    p ∈ paperMonomialIdx q m ↔
      p.2 ≤ (q - 1) / 2 ∧ ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m := by
  simp only [paperMonomialIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  refine ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun ⟨hj, hm⟩ ↦ ⟨⟨?_, hj⟩, hm⟩⟩
  have := Nat.le_mul_of_pos_right p.1 hq1; omega

/-- The alternative symmetric index set `{(i, j) | 0 ≤ i < (q + 1) / 2 ∧ i q + j (q + 1) / 2 ≤ m}`
for `L(m P_∞)`. -/
def symMonomialIdx (q : ℕ) (m : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range ((q + 1) / 2) ×ˢ Finset.range (m.toNat + 1)).filter
    fun p ↦ ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m

/-- Membership characterization for `symMonomialIdx` when `1 ≤ q`. -/
@[simp]
theorem mem_symMonomialIdx_iff {q : ℕ} (hq1 : 1 ≤ q) {m : ℤ} {p : ℕ × ℕ} :
    p ∈ symMonomialIdx q m ↔
      p.1 < (q + 1) / 2 ∧ ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m := by
  simp only [symMonomialIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hi, hm⟩ ↦ ⟨⟨hi, ?_⟩, hm⟩⟩
  have := Nat.le_mul_of_pos_right p.2 (by omega : 1 ≤ (q + 1) / 2); omega

private lemma coprime_q_half_succ {q : ℕ} (hq_odd : Odd q) : Nat.Coprime q ((q + 1) / 2) := by
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ hp.not_dvd_one ((Nat.dvd_add_right hd1).mp ?_)
  rw [← Nat.mul_div_cancel' (Even.two_dvd (hq_odd.add_odd odd_one))]; exact hd2.mul_left 2

private lemma nat_eq_of_coprime_mul_eq {a b x₁ x₂ y₁ y₂ : ℕ} (hcop : Nat.Coprime a b)
    (hy₁ : y₁ < a) (hy₂ : y₂ < a) (heq : x₁ * a + y₁ * b = x₂ * a + y₂ * b) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hy : y₁ = y₂ := by
    wlog hle : y₁ ≤ y₂ generalizing x₁ x₂ y₁ y₂
    · exact (this hy₂ hy₁ heq.symm (le_of_not_ge hle)).symm
    have hx : x₂ ≤ x₁ := by nlinarith
    have hdvd : a ∣ (y₂ - y₁) * b := ⟨x₁ - x₂, by zify [hle, hx]; linarith⟩
    have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvd) (by omega); omega
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hy₁) (by rw [hy] at heq; omega), hy⟩

private lemma weight_inj_of_lt_q {q : ℕ} (hq_odd : Odd q) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.2 < q) (hp₂ : p₂.2 < q)
    (heq : p₁.1 * q + p₁.2 * ((q + 1) / 2) = p₂.1 * q + p₂.2 * ((q + 1) / 2)) : p₁ = p₂ :=
  let h := nat_eq_of_coprime_mul_eq (coprime_q_half_succ hq_odd) hp₁ hp₂ heq; Prod.ext h.1 h.2

private lemma weight_inj_of_lt_half {q : ℕ} (hq_odd : Odd q) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < (q + 1) / 2) (hp₂ : p₂.1 < (q + 1) / 2)
    (heq : p₁.1 * q + p₁.2 * ((q + 1) / 2) = p₂.1 * q + p₂.2 * ((q + 1) / 2)) : p₁ = p₂ :=
  let h := nat_eq_of_coprime_mul_eq (coprime_q_half_succ hq_odd).symm hp₁ hp₂ (by linarith)
  Prod.ext h.2 h.1

private lemma card_trueMonomialIdx_of_two_mul_genus_le {q M : ℕ}
    (hq_odd : Odd q) (hM : 2 * ((q - 1) ^ 2 / 4) ≤ M) :
    (trueMonomialIdx q (M : ℤ)).card = M + 1 - (q - 1) ^ 2 / 4 := by
  classical
  have hq0 : 0 < q := hq_odd.pos
  let a : ℕ := (q + 1) / 2; let g : ℕ := (q - 1) ^ 2 / 4
  let R : Fin q → Fin q := fun j ↦ ⟨(j.1 * a) % q, Nat.mod_lt _ hq0⟩
  let Q : Fin q → ℕ := fun j ↦ (j.1 * a) / q
  have hdivmod : ∀ j : Fin q, j.1 * a = Q j * q + (R j).1 := fun j ↦ by
    rw [mul_comm (Q j) q]; exact (Nat.div_add_mod (j.1 * a) q).symm
  have hR_inj : Function.Injective R := fun j₁ j₂ h ↦ by
    have heq : Q j₁ * q + j₂.1 * a = Q j₂ * q + j₁.1 * a := by
      have := congrArg Fin.val h; linarith [hdivmod j₁, hdivmod j₂]
    exact Fin.ext (nat_eq_of_coprime_mul_eq (coprime_q_half_succ hq_odd)
      j₂.isLt j₁.isLt heq).2.symm
  let eR : Fin q ≃ Fin q :=
    Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hR_inj, rfl⟩)
  let img : Finset ℕ := (trueMonomialIdx q (M : ℤ)).image fun p ↦ p.1 * q + p.2 * a
  have himg_card : img.card = (trueMonomialIdx q (M : ℤ)).card :=
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ ↦ weight_inj_of_lt_q hq_odd
      ((mem_trueMonomialIdx_iff hq0).mp hp₁).1 ((mem_trueMonomialIdx_iff hq0).mp hp₂).1
  have himg_sub : img ⊆ Finset.range (M + 1) := Finset.image_subset_iff.mpr fun p hp ↦
    Finset.mem_range.mpr (by have := ((mem_trueMonomialIdx_iff hq0).mp hp).2; dsimp [a]; omega)
  have hQ_sum : ∑ j : Fin q, Q j = g := by
    obtain ⟨r, rfl⟩ := hq_odd
    have hsum_id : ∑ j : Fin (2 * r + 1), j.1 = (2 * r + 1) * r := by
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x), Finset.sum_range_id, Nat.add_sub_cancel,
        show (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) by ring]; omega
    have hsum_R : ∑ j : Fin (2 * r + 1), (R j).1 = (2 * r + 1) * r :=
      (Equiv.sum_comp eR Fin.val).trans hsum_id
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (2 * r + 1)))) rfl
      fun j _ ↦ hdivmod j
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_id, hsum_R,
      show a = r + 1 by dsimp [a]; omega] at htot
    exact (Nat.mul_left_cancel hq0 (by linarith)).trans (genus_odd_eq r).symm
  have hgap_bound : ∀ (j : Fin q) (t : Fin (Q j)), t.1 * q + (R j).1 < M + 1 := fun j t ↦ by
    obtain ⟨r, rfl⟩ := hq_odd; have hdiv := hdivmod j
    have hMg : 2 * r ^ 2 ≤ M := by rwa [← genus_odd_eq r]
    have ht1 : t.1 + 1 ≤ Q j := t.isLt; have hj1 : j.1 ≤ 2 * r := Nat.lt_succ_iff.mp j.isLt
    rw [show a = r + 1 by dsimp [a]; omega] at hdiv; nlinarith
  have hmod_inj : ∀ {t₁ t₂ : ℕ} {j₁ j₂ : Fin q},
      t₁ * q + (R j₁).1 = t₂ * q + (R j₂).1 → j₁ = j₂ := fun {t₁ t₂ j₁ j₂} heq ↦ by
    have hmod := congrArg (· % q) heq
    rw [add_comm (t₁ * q), Nat.add_mul_mod_self_right, add_comm (t₂ * q),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (R j₁).isLt,
      Nat.mod_eq_of_lt (R j₂).isLt] at hmod
    exact hR_inj (Fin.ext hmod)
  have hgap_card : (Finset.range (M + 1) \ img).card = g := by
    rw [← show (Finset.univ.sigma fun j : Fin q ↦ Finset.range (Q j)).card = g by
      rw [Finset.card_sigma]; simpa [Finset.card_range] using hQ_sum]
    refine (Finset.card_bij (fun x _ ↦ x.2 * q + (R x.1).1) ?_ ?_ ?_).symm
    · rintro ⟨j, t⟩ hx; have ht : t < Q j := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hgap_bound j ⟨t, ht⟩), fun hmem ↦ ?_⟩
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hmem; dsimp only at heq
      let pj : Fin q := ⟨p.2, ((mem_trueMonomialIdx_iff hq0).mp hp).1⟩
      have hdiv := hdivmod pj; dsimp [pj] at hdiv
      have hp2j : p.2 = j.1 := congrArg Fin.val
        (hmod_inj (t₁ := p.1 + Q pj) (t₂ := t) (j₁ := pj) (j₂ := j) (by linarith))
      rw [hp2j, hdivmod j] at heq
      have : p.1 + Q j = t := Nat.eq_of_mul_eq_mul_right hq0 (by linarith); omega
    · rintro ⟨j₁, t₁⟩ _ ⟨j₂, t₂⟩ _ heq; obtain rfl : j₁ = j₂ := hmod_inj heq
      obtain rfl : t₁ = t₂ := Nat.eq_of_mul_eq_mul_right hq0 (by dsimp only at heq; omega); rfl
    · intro n hn; let j : Fin q := eR.symm ⟨n % q, Nat.mod_lt _ hq0⟩
      have hRj : (R j).1 = n % q := congrArg Fin.val (eR.apply_symm_apply _)
      refine ⟨⟨j, n / q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        by dsimp only; rw [hRj]; linarith [Nat.div_add_mod n q]⟩
      by_contra hge; rw [not_lt] at hge
      have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1)
      have hn_eq : (n / q - Q j) * q + j.1 * a = n := by
        rw [Nat.sub_mul, hdivmod j, hRj, ← add_assoc,
          Nat.sub_add_cancel (Nat.mul_le_mul_right q hge), mul_comm (n / q) q, Nat.div_add_mod]
      exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_image.mpr ⟨(n / q - Q j, j.1),
        (mem_trueMonomialIdx_iff hq0).mpr
          ⟨j.isLt, by dsimp [a] at hn_eq ⊢; exact_mod_cast hn_eq.symm ▸ hnM⟩, hn_eq⟩)
  have hsum := Finset.card_sdiff_add_card_eq_card himg_sub
  rw [Finset.card_range, himg_card, hgap_card] at hsum; omega

private lemma symMonomialIdx_card_eq (q : ℕ) (hq_odd : Odd q) (hq1 : 1 ≤ q) (m : ℤ) :
    (symMonomialIdx q m).card = (trueMonomialIdx q m).card := by
  let a : ℕ := (q + 1) / 2; have ha : 0 < a := by dsimp [a]; omega
  refine Finset.card_bij (fun p _ ↦ (p.1 + (p.2 / q) * a, p.2 % q))
    (fun p hp ↦ (mem_trueMonomialIdx_iff hq1).mpr ⟨Nat.mod_lt p.2 hq1, ?_⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun r hr ↦ ?_)
  · have := ((mem_symMonomialIdx_iff hq1).mp hp).2
    exact (by nlinarith [Nat.div_add_mod p.2 q] :
      (p.1 + (p.2 / q) * a) * q + (p.2 % q) * a = p.1 * q + p.2 * a) ▸ this
  · have hwt : p₁.1 * q + p₁.2 * a = p₂.1 * q + p₂.2 * a := by
      have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
      nlinarith [Nat.div_add_mod p₁.2 q, Nat.div_add_mod p₂.2 q]
    exact weight_inj_of_lt_half hq_odd ((mem_symMonomialIdx_iff hq1).mp hp₁).1
      ((mem_symMonomialIdx_iff hq1).mp hp₂).1 hwt
  · obtain ⟨hr2, hm⟩ := (mem_trueMonomialIdx_iff hq1).mp hr
    refine ⟨(r.1 % a, r.2 + (r.1 / a) * q), (mem_symMonomialIdx_iff hq1).mpr
      ⟨Nat.mod_lt r.1 ha, (by nlinarith [Nat.div_add_mod r.1 a] :
        (r.1 % a) * q + (r.2 + (r.1 / a) * q) * a = r.1 * q + r.2 * a) ▸ hm⟩, Prod.ext ?_ ?_⟩
    · dsimp only; rw [Nat.add_mul_div_right _ _ hq1, Nat.div_eq_of_lt hr2, zero_add]
      linarith [Nat.div_add_mod r.1 a]
    · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]

/-- Every monomial `x ^ i * y ^ j` is nonzero in `FunctionField k q`. -/
theorem monomialFn_ne_zero (k : Type*) [Field k] [Finite k] (q : ℕ) (hq : Nat.card k = q ^ 2)
    (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))] (p : ℕ × ℕ) :
    monomialFn k q p ≠ 0 :=
  mul_ne_zero (pow_ne_zero p.1 (genX_ne_zero k q)) (pow_ne_zero p.2 (genY_ne_zero k q hq hq_odd))

section
variable (k : Type*) [Field k] [Finite k] (q : ℕ) (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
  [Fact (Irreducible (equationPolynomial k q))]

/-- Exact order of `x ^ i * y ^ j` at `P_∞`: `-(i * q + j * ((q + 1) / 2))`. -/
@[simp]
theorem ord_inftyPlace_monomialFn (p : ℕ × ℕ) :
    (inftyPlace k q hq hq_odd).ord (monomialFn k q p) =
      -((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) := by
  rw [monomialFn_def, Place.ord_mul _ (pow_ne_zero _ (genX_ne_zero k q))
      (pow_ne_zero _ (genY_ne_zero k q hq hq_odd)), Place.ord_pow, Place.ord_pow,
    ord_inftyPlace_genX, ord_inftyPlace_genY]; push_cast; ring

/-- Every monomial `x ^ i * y ^ j` is regular away from `P_∞`. -/
theorem monomialFn_mem_integers_of_ne_inftyPlace {Q : Place k (FunctionField k q)}
    (hQ : Q ≠ inftyPlace k q hq hq_odd) (p : ℕ × ℕ) : monomialFn k q p ∈ Q.integers :=
  mul_mem (pow_mem (genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hQ) _)
    (pow_mem (genY_mem_integers_of_ne_inftyPlace k q hq hq_odd hQ) _)

/-- Any monomial with `i * q + j * ((q + 1) / 2) ≤ m` belongs to `L(m P_∞)`. -/
theorem monomialFn_mem_riemannRochSpace {m : ℤ} {p : ℕ × ℕ}
    (hp : ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m) :
    monomialFn k q p ∈ riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) := by
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff (monomialFn_ne_zero k q hq hq_odd p)]
  exact ⟨by rw [ord_inftyPlace_monomialFn]; omega, fun Q hQ ↦
    (Place.mem_integers_iff_ord_nonneg Q).mp
      (monomialFn_mem_integers_of_ne_inftyPlace k q hq hq_odd hQ p)⟩

private lemma monomialIdx_linearIndependent (m : ℤ) (idx : Finset (ℕ × ℕ))
    (hle : ∀ p ∈ idx, ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m)
    (hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * q + p.2 * ((q + 1) / 2)) idx) :
    LinearIndependent k (fun p : idx ↦
      (⟨monomialFn k q p.1, monomialFn_mem_riemannRochSpace k q hq hq_odd (hle p.1 p.2)⟩ :
        riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)))) := by
  refine LinearIndependent.of_comp (riemannRochSpace _).subtype
    (Place.linearIndependent_of_injective_ord (P := inftyPlace k q hq hq_odd)
      (fun p ↦ monomialFn_ne_zero k q hq hq_odd p.1) fun p₁ p₂ hord ↦ ?_)
  simp only [Function.comp_apply, Submodule.coe_subtype, ord_inftyPlace_monomialFn, neg_inj,
    Nat.cast_inj] at hord
  exact Subtype.ext (hinj p₁.2 p₂.2 hord)

private lemma ord_algebraMap_mul_monomialFn {c : k} (hc : c ≠ 0) (p : ℕ × ℕ) :
    (inftyPlace k q hq hq_odd).ord (c • monomialFn k q p) =
      -((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) := by
  rw [Algebra.smul_def, Place.ord_mul _ ((map_ne_zero (algebraMap k (FunctionField k q))).mpr hc)
      (monomialFn_ne_zero k q hq hq_odd p), Place.ord_algebraMap, zero_add,
    ord_inftyPlace_monomialFn]

private lemma span_monomialIdx_eq_top (idx : ℤ → Finset (ℕ × ℕ))
    (hle : ∀ m p, p ∈ idx m → ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m)
    (hmono : ∀ {m₁ m₂ : ℤ} {p : ℕ × ℕ}, m₁ ≤ m₂ → p ∈ idx m₂ →
      ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m₁ → p ∈ idx m₁)
    (hinj : ∀ m, Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * q + p.2 * ((q + 1) / 2)) (idx m))
    (hcard_high : ∀ M : ℕ, 2 * genus k (FunctionField k q) ≤ M →
      (idx (M : ℤ)).card = M + 1 - genus k (FunctionField k q)) (m : ℤ) :
    Submodule.span k (Set.range fun p : idx m ↦
      (⟨monomialFn k q p.1, monomialFn_mem_riemannRochSpace k q hq hq_odd (hle m p.1 p.2)⟩ :
        riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)))) = ⊤ := by
  classical
  let Pinf := WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)
  let M : ℕ := max m.toNat (2 * genus k (FunctionField k q))
  have hmM : m ≤ (M : ℤ) := by omega
  have := finiteDimensional_riemannRochSpace (isFunctionField k q) ((M : ℤ) • Pinf)
  have hcardM : Fintype.card (idx (M : ℤ)) =
      Module.finrank k (riemannRochSpace ((M : ℤ) • Pinf)) := by
    have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd)
      (by rw [show Divisor.degree ((M : ℤ) • Pinf) = M from degree_zsmul_inftyPlace ..]; omega)
    rw [show Divisor.degree ((M : ℤ) • Pinf) = M from degree_zsmul_inftyPlace ..,
      Divisor.dim_def] at hdim
    rw [Fintype.card_coe, hcard_high M (le_max_right _ _)]; omega
  let B := basisOfLinearIndependentOfCardEqFinrank' _
    (monomialIdx_linearIndependent k q hq hq_odd (M : ℤ) (idx (M : ℤ)) (hle _) (hinj _)) hcardM
  rw [eq_top_iff]; rintro ⟨f, hf⟩ _; rcases eq_or_ne f 0 with rfl | hf0
  · exact Submodule.zero_mem _
  let fM : riemannRochSpace ((M : ℤ) • Pinf) :=
    ⟨f, riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) hmM) hf⟩
  have hf_sum : f = ∑ p : idx (M : ℤ), B.repr fM p • monomialFn k q p.1 := by
    simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank', Submodule.coe_sum,
      Submodule.coe_smul] using congrArg Subtype.val (B.sum_repr fM).symm
  let S : Finset (idx (M : ℤ)) := Finset.univ.filter fun p ↦ B.repr fM p ≠ 0
  have hfS : f = ∑ p ∈ S, B.repr fM p • monomialFn k q p.1 := hf_sum.trans
    (Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by simp_all [S]).symm
  obtain ⟨p₀, hp₀S, hp₀max⟩ := Finset.exists_max_image S
    (fun p ↦ p.1.1 * q + p.1.2 * ((q + 1) / 2))
    (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hf0 (by rw [hfS, h, Finset.sum_empty]))
  have hp₀c : B.repr fM p₀ ≠ 0 := (Finset.mem_filter.mp hp₀S).2
  have hord_eq : (inftyPlace k q hq hq_odd).ord f =
      -((p₀.1.1 * q + p₀.1.2 * ((q + 1) / 2) : ℕ) : ℤ) := by
    rw [hfS, (inftyPlace k q hq hq_odd).ord_sum_eq_of_forall_lt hp₀S
      (smul_ne_zero hp₀c (monomialFn_ne_zero k q hq hq_odd p₀.1)) fun p hpS hne ↦ ?_,
      ord_algebraMap_mul_monomialFn k q hq hq_odd hp₀c]
    rw [ord_algebraMap_mul_monomialFn k q hq hq_odd hp₀c,
      ord_algebraMap_mul_monomialFn k q hq hq_odd (Finset.mem_filter.mp hpS).2]
    have hwt := mt (fun heq ↦ Subtype.ext (hinj (M : ℤ) p.2 p₀.2 heq)) hne
    have := hp₀max p hpS; dsimp only at hwt; omega
  have hm_ge := ((mem_riemannRochSpace_zsmul_ofPoint_iff hf0).mp hf).1; rw [hord_eq] at hm_ge
  have hp_mem : ∀ p ∈ S, p.1 ∈ idx m :=
    fun p hpS ↦ hmono hmM p.2 (by have := hp₀max p hpS; omega)
  suffices (⟨f, hf⟩ : riemannRochSpace (m • Pinf)) = ∑ p ∈ S.attach, B.repr fM p.1 •
      ⟨monomialFn k q p.1.1, monomialFn_mem_riemannRochSpace k q hq hq_odd
        (hle m p.1.1 (hp_mem p.1 p.2))⟩ from this ▸ Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p.1.1, hp_mem p.1 p.2⟩, rfl⟩)
  apply Subtype.ext; change f = _; rw [hfS, Submodule.coe_sum]
  simpa [Submodule.coe_smul] using
    (Finset.sum_attach S (fun p ↦ B.repr fM p • monomialFn k q p.1)).symm

private def monomialIdxBasis (idx : ℤ → Finset (ℕ × ℕ))
    (hle : ∀ m p, p ∈ idx m → ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m)
    (hmono : ∀ {m₁ m₂ : ℤ} {p : ℕ × ℕ}, m₁ ≤ m₂ → p ∈ idx m₂ →
      ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m₁ → p ∈ idx m₁)
    (hinj : ∀ m, Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * q + p.2 * ((q + 1) / 2)) (idx m))
    (hcard_high : ∀ M : ℕ, 2 * genus k (FunctionField k q) ≤ M →
      (idx (M : ℤ)).card = M + 1 - genus k (FunctionField k q)) (m : ℤ) :
    Module.Basis (idx m) k
      (riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd))) :=
  Module.Basis.mk (monomialIdx_linearIndependent k q hq hq_odd m (idx m) (hle m) (hinj m))
    (span_monomialIdx_eq_top k q hq hq_odd idx hle hmono hinj hcard_high m).ge

/-- **Sharp repair of Lemma 3.1**: the monomials `x ^ i * y ^ j` indexed by
`trueMonomialIdx q m = {(i, j) | 0 ≤ j < q ∧ i * q + j * ((q + 1) / 2) ≤ m}` form a `k`-basis
of `L(m P_∞)` for every `m : ℤ`. -/
def trueRiemannRochBasis (m : ℤ) :
    Module.Basis (trueMonomialIdx q m) k
      (riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd))) :=
  have h1 : 1 ≤ q := Nat.le_of_lt (FiniteField.one_lt_of_natCard_eq_sq hq)
  monomialIdxBasis k q hq hq_odd (trueMonomialIdx q)
    (fun _ _ hp ↦ ((mem_trueMonomialIdx_iff h1).mp hp).2)
    (fun _ hp hle ↦ (mem_trueMonomialIdx_iff h1).mpr ⟨((mem_trueMonomialIdx_iff h1).mp hp).1, hle⟩)
    (fun _ _ hp₁ _ hp₂ ↦ weight_inj_of_lt_q hq_odd ((mem_trueMonomialIdx_iff h1).mp hp₁).1
      ((mem_trueMonomialIdx_iff h1).mp hp₂).1)
    (fun M hM ↦ card_trueMonomialIdx_of_two_mul_genus_le hq_odd
      (genus_eq k q hq hq_odd ▸ hM) |>.trans (by rw [genus_eq k q hq hq_odd])) m

/-- Applying `trueRiemannRochBasis` evaluates to the monomial `monomialFn k q p.1`. -/
@[simp]
theorem trueRiemannRochBasis_apply (m : ℤ) (p : trueMonomialIdx q m) :
    (trueRiemannRochBasis k q hq hq_odd m p : FunctionField k q) = monomialFn k q p.1 := by
  unfold trueRiemannRochBasis monomialIdxBasis; rw [Module.Basis.mk_apply]

/-- **Alternative symmetric basis of `L(m P_∞)`**: the monomials `x ^ i * y ^ j` indexed by
`symMonomialIdx q m = {(i, j) | 0 ≤ i < (q + 1) / 2 ∧ i * q + j * ((q + 1) / 2) ≤ m}` also form
a `k`-basis of `L(m P_∞)` for every `m : ℤ`. -/
def symRiemannRochBasis (m : ℤ) :
    Module.Basis (symMonomialIdx q m) k
      (riemannRochSpace (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd))) :=
  have h1 : 1 ≤ q := Nat.le_of_lt (FiniteField.one_lt_of_natCard_eq_sq hq)
  monomialIdxBasis k q hq hq_odd (symMonomialIdx q)
    (fun _ _ hp ↦ ((mem_symMonomialIdx_iff h1).mp hp).2)
    (fun _ hp hle ↦ (mem_symMonomialIdx_iff h1).mpr ⟨((mem_symMonomialIdx_iff h1).mp hp).1, hle⟩)
    (fun _ _ hp₁ _ hp₂ ↦ weight_inj_of_lt_half hq_odd ((mem_symMonomialIdx_iff h1).mp hp₁).1
      ((mem_symMonomialIdx_iff h1).mp hp₂).1)
    (fun M hM ↦ (symMonomialIdx_card_eq q hq_odd h1 _).trans <|
      (card_trueMonomialIdx_of_two_mul_genus_le hq_odd (genus_eq k q hq hq_odd ▸ hM)).trans
        (by rw [genus_eq k q hq hq_odd])) m

/-- Applying `symRiemannRochBasis` evaluates to the monomial `monomialFn k q p.1`. -/
@[simp]
theorem symRiemannRochBasis_apply (m : ℤ) (p : symMonomialIdx q m) :
    (symRiemannRochBasis k q hq hq_odd m p : FunctionField k q) = monomialFn k q p.1 := by
  unfold symRiemannRochBasis monomialIdxBasis; rw [Module.Basis.mk_apply]

/-- Exact Riemann–Roch dimension `ℓ(m P_∞) = #(trueMonomialIdx q m)` for all `m : ℤ`. -/
theorem dim_zsmul_inftyPlace (m : ℤ) :
    Divisor.dim (m • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) =
      (trueMonomialIdx q m).card := by
  rw [Divisor.dim_def, Module.finrank_eq_card_basis (trueRiemannRochBasis k q hq hq_odd m),
    Fintype.card_coe]

/-- Membership in `H(P_∞)` is exact integer linear combination of `q` and `(q + 1) / 2`. -/
theorem mem_weierstrassSemigroup_inftyPlace_iff (n : ℕ) :
    n ∈ (inftyPlace k q hq hq_odd).weierstrassSemigroup ↔
      ∃ i j : ℕ, n = i * q + j * ((q + 1) / 2) := by
  have h1 : 1 ≤ q := hq_odd.pos; refine ⟨fun hn ↦ ?_, fun ⟨i, j, h⟩ ↦ ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · exact ⟨0, 0, by simp⟩
    rw [Place.mem_weierstrassSemigroup_iff, Place.isPoleNumber_iff_dim_lt (isFunctionField k q)
      _ hn_pos, dim_zsmul_inftyPlace, dim_zsmul_inftyPlace] at hn
    by_contra hnot; push Not at hnot
    rw [show trueMonomialIdx q (n : ℤ) = trueMonomialIdx q (((n - 1 : ℕ) : ℤ)) from by
      ext p; simp only [mem_trueMonomialIdx_iff h1]
      exact and_congr_right fun _ ↦
        ⟨fun _ ↦ by have := hnot p.1 p.2; omega, fun _ ↦ by omega⟩] at hn
    exact lt_irrefl _ hn
  · subst h; rw [Place.mem_weierstrassSemigroup_iff, Place.isPoleNumber_iff]
    exact ⟨monomialFn k q (i, j), monomialFn_ne_zero k q hq hq_odd (i, j),
      ord_inftyPlace_monomialFn k q hq hq_odd (i, j), fun Q hQ ↦
        (Place.mem_integers_iff_ord_nonneg Q).mp
          (monomialFn_mem_integers_of_ne_inftyPlace k q hq hq_odd hQ (i, j))⟩

/-- **Weierstrass semigroup at `P_∞`**: `H(P_∞) = ⟨q, (q + 1) / 2⟩`. -/
theorem weierstrassSemigroup_inftyPlace :
    (inftyPlace k q hq hq_odd).weierstrassSemigroup = AddSubmonoid.closure {q, (q + 1) / 2} := by
  ext n; rw [mem_weierstrassSemigroup_inftyPlace_iff k q hq hq_odd n, AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul, eq_comm]

/-- `y ^ ((q + 1) / 2)` belongs to `L(((q + 1) / 2) ^ 2 • P_∞)`. -/
theorem genY_pow_half_succ_mem_riemannRochSpace :
    genY k q ^ ((q + 1) / 2) ∈
      riemannRochSpace
        (((((q + 1) / 2) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) := by
  have h := monomialFn_mem_riemannRochSpace k q hq hq_odd
    (m := ((((q + 1) / 2) ^ 2 : ℕ) : ℤ)) (p := (0, (q + 1) / 2)) (by simp [sq])
  rw [monomialFn_def] at h; dsimp only at h; rwa [pow_zero, one_mul] at h

/-- **Dimension discrepancy of `Lemma 3.1` (`access.tex:165-171`)**: for every odd prime power
`q ≥ 3`, at `m = ((q + 1) / 2) ^ 2`, the paper's restricted monomial set is strictly smaller than
`ℓ(m P_∞)`. -/
theorem card_paperMonomialIdx_lt_dim :
    (paperMonomialIdx q ((((q + 1) / 2) ^ 2 : ℕ) : ℤ)).card <
      Divisor.dim
        (((((q + 1) / 2) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) := by
  have h3 := three_le_odd hq hq_odd; rw [dim_zsmul_inftyPlace]
  refine Finset.card_lt_card ⟨fun p hp ↦ (mem_trueMonomialIdx_iff (by omega)).mpr
      ⟨by have := ((mem_paperMonomialIdx_iff (by omega)).mp hp).1; omega,
        ((mem_paperMonomialIdx_iff (by omega)).mp hp).2⟩, fun hsub ↦ ?_⟩
  have := ((mem_paperMonomialIdx_iff (by omega)).mp (hsub <|
    (mem_trueMonomialIdx_iff (by omega) (p := (0, (q + 1) / 2))).mpr
      ⟨by omega, by simp [sq]⟩)).1
  omega

end

/-- **Case 1 Disproof of `Lemma 3.1` (`access.tex:165-171`)**: for every odd prime power `q ≥ 3`,
at `m = ((q + 1) / 2) ^ 2`, `y ^ ((q + 1) / 2) ∈ L(m P_∞)` does not lie in the `k`-span of the
restricted monomials `{x ^ i y ^ j | 0 ≤ j ≤ (q - 1) / 2, i q + j (q + 1) / 2 ≤ m}`. -/
theorem not_mem_span_paperMonomial_at_sq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))] :
    genY k q ^ ((q + 1) / 2) ∉
      Submodule.span k
        ((monomialFn k q) '' (paperMonomialIdx q ((((q + 1) / 2) ^ 2 : ℕ) : ℤ) : Set (ℕ × ℕ))) := by
  have h3 := three_le_odd hq hq_odd; let m₀ : ℕ := ((q + 1) / 2) ^ 2
  have hsub : Submodule.span k
      ((monomialFn k q) '' (paperMonomialIdx q (m₀ : ℤ) : Set (ℕ × ℕ))) ≤
      riemannRochSpace (((m₀ - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) := by
    rw [Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp2, hle⟩ := (mem_paperMonomialIdx_iff (by omega)).mp hp
    have hne : p.1 * q + p.2 * ((q + 1) / 2) ≠ m₀ := fun heq ↦ by
      have := (nat_eq_of_coprime_mul_eq (coprime_q_half_succ hq_odd) (x₁ := p.1) (x₂ := 0)
        (y₁ := p.2) (y₂ := (q + 1) / 2) (by omega) (by omega)
        (by dsimp [m₀] at heq; rw [sq] at heq; linarith)).2; omega
    have hle' : p.1 * q + p.2 * ((q + 1) / 2) ≤ m₀ := by dsimp [m₀] at hle; exact_mod_cast hle
    exact monomialFn_mem_riemannRochSpace k q hq hq_odd (by exact_mod_cast (by omega : _ ≤ m₀ - 1))
  intro hmem
  have hord := ((mem_riemannRochSpace_zsmul_ofPoint_iff
    (pow_ne_zero _ (genY_ne_zero k q hq hq_odd))).mp (hsub hmem)).1
  have h1 : 1 ≤ m₀ := Nat.one_le_pow 2 _ (by omega)
  rw [Place.ord_pow, ord_inftyPlace_genY, Nat.cast_sub h1, Nat.cast_one,
    show (m₀ : ℤ) = (((q + 1) / 2 : ℕ) : ℤ) * (((q + 1) / 2 : ℕ) : ℤ) by
      dsimp [m₀]; norm_cast; ring] at hord
  nlinarith

end MonomialBases

/-! ### 3. Dimension Proposition (`access.tex:191-200`): repairs and Case 1 disproofs -/

section DimensionProposition

private lemma odd_aff_eq (r : ℕ) :
    ((2 * r + 1) ^ 3 + (2 * r + 1)) / 2 = 4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 1 := by
  rw [show (2 * r + 1) ^ 3 + (2 * r + 1) = 2 * (4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 1) by ring]; omega

private lemma odd_aff_gt_q {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q) : q < (q ^ 3 + q) / 2 := by
  obtain ⟨r, rfl⟩ := hq_odd; rw [odd_aff_eq]; nlinarith

section
variable (k : Type*) [Field k] [Finite k] (q : ℕ) (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
  [Fact (Irreducible (equationPolynomial k q))]

/-- **Proposition `(1)` (`access.tex:194`)**: if `m < 0`, then `dim C_m = 0`. -/
theorem finrank_agCode_of_neg {m : ℤ} (hm : m < 0) :
    Module.finrank k (agCode k q hq hq_odd m) = 0 := by
  rw [finrank_agCode_of_lt k q hq hq_odd (hm.trans_le (Nat.cast_nonneg _))]
  exact Divisor.dim_eq_zero_of_degree_neg (isFunctionField k q) (by rwa [degree_zsmul_inftyPlace])

/-- **Proposition `(2)` (`access.tex:195`)**: if `0 ≤ m ≤ q`, then `dim C_m` equals
`#(paperMonomialIdx q m)` (true because `((q + 1) / 2) ^ 2 > q`). -/
theorem finrank_agCode_of_nonneg_le_q {m : ℤ} (hm0 : 0 ≤ m) (hmq : m ≤ q) :
    Module.finrank k (agCode k q hq hq_odd m) = (paperMonomialIdx q m).card := by
  lift m to ℕ using hm0; have h3 := three_le_odd hq hq_odd
  rw [finrank_agCode_of_lt k q hq hq_odd (hmq.trans_lt (by exact_mod_cast odd_aff_gt_q hq_odd h3)),
    dim_zsmul_inftyPlace]
  congr 1; ext p; rw [mem_trueMonomialIdx_iff (by omega), mem_paperMonomialIdx_iff (by omega)]
  refine and_congr_left fun hle ↦ ⟨fun _ ↦ ?_, fun _ ↦ by omega⟩
  by_contra hgt; obtain ⟨r, rfl⟩ := hq_odd
  have hle' : p.2 * (r + 1) ≤ 2 * r + 1 := by
    rw [← show (2 * r + 1 + 1) / 2 = r + 1 by omega]; omega
  have := Nat.mul_le_mul_right (r + 1) (by omega : r + 1 ≤ p.2); nlinarith

/-- **Proposition `(3)` (repaired, integer form, `access.tex:196`)**: when `2g - 2 < m < n_aff`,
`(dim C_m : ℤ) = m + 1 - g`. -/
theorem intCast_finrank_agCode_of_nonspecial {m : ℤ}
    (hlow : 2 * (genus k (FunctionField k q) : ℤ) - 2 < m)
    (hhigh : m < Fintype.card (AffinePoint k q)) :
    (Module.finrank k (agCode k q hq hq_odd m) : ℤ) = m + 1 - genus k (FunctionField k q) := by
  have h := finrank_goppaEvalCode_curve_of_nonspecial k q hq hq_odd
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)
    (by rwa [degree_zsmul_inftyPlace]) (by rwa [degree_zsmul_inftyPlace])
  rwa [degree_zsmul_inftyPlace] at h

/-- **Proposition `(3)` (repaired, `ℕ` form, `access.tex:196`)**: when `2g - 2 < m < n_aff`,
`dim C_m = (m + 1 - g).toNat`. -/
theorem finrank_agCode_of_nonspecial {m : ℤ} (hlow : 2 * (genus k (FunctionField k q) : ℤ) - 2 < m)
    (hhigh : m < Fintype.card (AffinePoint k q)) :
    Module.finrank k (agCode k q hq hq_odd m) = (m + 1 - genus k (FunctionField k q)).toNat := by
  have := intCast_finrank_agCode_of_nonspecial k q hq hq_odd hlow hhigh; omega

private lemma two_mul_genus_sub_one_le_card (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    2 * (genus k (FunctionField k q) : ℤ) - 1 ≤ Fintype.card (AffinePoint k q) := by
  rw [fintypeCard_affinePoint_eq k q hq hq_odd, genus_eq k q hq hq_odd]
  obtain ⟨r, rfl⟩ := hq_odd; rw [odd_aff_eq, genus_odd_eq]; push_cast; nlinarith

private lemma intCast_finrank_agCode_of_card_le {m : ℤ}
    (hlow : (Fintype.card (AffinePoint k q) : ℤ) ≤ m) :
    (Module.finrank k (agCode k q hq hq_odd m) : ℤ) =
      (Fintype.card (AffinePoint k q) : ℤ) -
        Divisor.dim (((Fintype.card (AffinePoint k q) : ℤ) +
          2 * genus k (FunctionField k q) - 2 - m) •
            WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) := by
  let Pinf := WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)
  let n := Fintype.card (AffinePoint k q); let g := genus k (FunctionField k q)
  have hdim_m := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd)
    (by rw [show Divisor.degree (m • Pinf) = m from degree_zsmul_inftyPlace ..]
        exact (two_mul_genus_sub_one_le_card k q hq hq_odd).trans hlow)
  rw [show Divisor.degree (m • Pinf) = m from degree_zsmul_inftyPlace ..] at hdim_m
  let uS : (FunctionField k q)ˣ := Units.mk0 _ (genX_pow_sub_genX_ne_zero k q hq hq_odd)
  have hdim_sub : Divisor.dim (m • Pinf - affineEvalDivisor k q hq hq_odd) =
      Divisor.dim ((m - n) • Pinf) := by
    rw [show m • Pinf - affineEvalDivisor k q hq hq_odd =
        (m - n) • Pinf - Divisor.principal (isFunctionField k q) uS by
        rw [principal_genX_pow_sub_genX k q hq hq_odd]; dsimp only [n]
        rw [fintypeCard_affinePoint_eq k q hq hq_odd, sub_smul]; abel, Divisor.dim_sub_principal]
  have := isSeparable_adjoin_genX k q hq hq_odd
  have hcan : Divisor.IsRiemannRochDivisor ((2 * (g : ℤ) - 2) • Pinf) g := by
    rw [← weilDifferentialDivisor_dx k q hq hq_odd]
    exact isRiemannRochDivisor_weilDifferentialDivisor (isFunctionField k q)
      (isIntegrallyClosedIn k q hq hq_odd) _ _
  have hrr := Divisor.isRiemannRochDivisor_iff.mp hcan ((m - n) • Pinf)
  rw [show Divisor.degree ((m - n) • Pinf) = m - n from degree_zsmul_inftyPlace .., ← sub_smul,
    show 2 * (g : ℤ) - 2 - (m - n) = (n : ℤ) + 2 * g - 2 - m by ring] at hrr
  dsimp only [n, g, Pinf] at hdim_m hdim_sub hrr
  have hfin := Divisor.intCast_finrank_goppaEvalCode (isFunctionField k q)
    (affinePlace_injective k q hq hq_odd) (degree_affinePlace k q hq hq_odd)
    (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)
  rw [← agCode_def, ← affineEvalDivisor_eq_goppaEvalDivisor, hdim_m, hdim_sub, hrr] at hfin; omega

/-- **Proposition `(4)` (repaired, `access.tex:197`)**: for `n_aff ≤ m ≤ n_aff + 2g - 2`,
`dim C_m = n_aff - #(trueMonomialIdx q (n_aff + 2g - 2 - m))`. -/
theorem finrank_agCode_of_card_le_add_two_mul_genus_sub_two {m : ℤ}
    (hlow : (Fintype.card (AffinePoint k q) : ℤ) ≤ m)
    (hhigh : m ≤ (Fintype.card (AffinePoint k q) : ℤ) + 2 * genus k (FunctionField k q) - 2) :
    Module.finrank k (agCode k q hq hq_odd m) =
      Fintype.card (AffinePoint k q) -
        (trueMonomialIdx q ((Fintype.card (AffinePoint k q) : ℤ) +
          2 * genus k (FunctionField k q) - 2 - m)).card := by
  have h := intCast_finrank_agCode_of_card_le k q hq hq_odd hlow
  have hbd := @Divisor.dim_le_degree_posPart_add_one k (FunctionField k q) _ _ _
    (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd)
    (((Fintype.card (AffinePoint k q) : ℤ) + 2 * genus k (FunctionField k q) - 2 - m) •
      WeilDivisor.ofPoint (inftyPlace k q hq hq_odd))
  rw [posPart_eq_self.mpr (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (sub_nonneg.mpr hhigh)),
    degree_zsmul_inftyPlace, dim_zsmul_inftyPlace] at hbd
  have hle_n : (trueMonomialIdx q ((Fintype.card (AffinePoint k q) : ℤ) +
      2 * genus k (FunctionField k q) - 2 - m)).card ≤ Fintype.card (AffinePoint k q) := by
    have := two_mul_genus_sub_one_le_card k q hq hq_odd; omega
  rw [dim_zsmul_inftyPlace, ← Nat.cast_sub hle_n] at h; exact Nat.cast_inj.mp h

/-- **Proposition `(5)` (`access.tex:198`)**: if `m > n_aff + 2g - 2`, then `dim C_m = n_aff`. -/
theorem finrank_agCode_of_high_degree {m : ℤ}
    (hm : (Fintype.card (AffinePoint k q) : ℤ) + 2 * genus k (FunctionField k q) - 2 < m) :
    Module.finrank k (agCode k q hq hq_odd m) = Fintype.card (AffinePoint k q) := by
  have hg : 1 ≤ genus k (FunctionField k q) := by
    have h3 := three_le_odd hq hq_odd; rw [genus_eq k q hq hq_odd]
    obtain ⟨r, rfl⟩ := hq_odd; rw [genus_odd_eq]; nlinarith
  have h := intCast_finrank_agCode_of_card_le k q hq hq_odd (m := m) (by omega)
  have h0 : Divisor.dim (((Fintype.card (AffinePoint k q) : ℤ) +
      2 * genus k (FunctionField k q) - 2 - m) •
        WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)) = 0 :=
    Divisor.dim_eq_zero_of_degree_neg (isFunctionField k q) (by rw [degree_zsmul_inftyPlace]; omega)
  rw [h0] at h; omega

end

/-- **Case 1 Disproof of Proposition `(3)` (`access.tex:196`)**: for every odd prime power `q ≥ 5`,
at `m = q + 1`, we have `q < m < n_aff` and `dim C_m = 4`, whereas `(m + 1 - g : ℤ) ≠ 4` (and
`m.toNat + 1 - g ≠ 4`). -/
theorem not_finrank_agCode_eq_of_q_lt (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (hq5 : 5 ≤ q)
    [Fact (Irreducible (equationPolynomial k q))] :
    let m : ℤ := (q : ℤ) + 1
    (q : ℤ) < m ∧ m < Fintype.card (AffinePoint k q) ∧
      Module.finrank k (agCode k q hq hq_odd m) = 4 ∧
      (Module.finrank k (agCode k q hq hq_odd m) : ℤ) ≠ m + 1 - genus k (FunctionField k q) ∧
      Module.finrank k (agCode k q hq hq_odd m) ≠ m.toNat + 1 - genus k (FunctionField k q) := by
  intro m; have hodd : Odd q := hq_odd; obtain ⟨r, rfl⟩ := hq_odd; have hr2 : 2 ≤ r := by omega
  have hm_lt : m < ((((2 * r + 1) ^ 3 + (2 * r + 1)) / 2 : ℕ) : ℤ) := by
    dsimp [m]; exact_mod_cast (by rw [odd_aff_eq]; nlinarith :
      2 * r + 1 + 1 < ((2 * r + 1) ^ 3 + (2 * r + 1)) / 2)
  have hcard : Module.finrank k (agCode k (2 * r + 1) hq hodd m) = 4 := by
    rw [finrank_agCode_of_lt k (2 * r + 1) hq hodd hm_lt, dim_zsmul_inftyPlace]
    rw [show trueMonomialIdx (2 * r + 1) m = {(0, 0), (0, 1), (0, 2), (1, 0)} from by
      ext ⟨i, j⟩; rw [mem_trueMonomialIdx_iff (by omega), show (2 * r + 1 + 1) / 2 = r + 1 by omega]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun h ↦ ?_⟩
      · have : i * (2 * r + 1) + j * (r + 1) ≤ 2 * r + 2 := by dsimp [m] at hle; exact_mod_cast hle
        rcases eq_or_ne i 0 with rfl | hi0
        · have : j < 3 := (by nlinarith); omega
        · have : 1 ≤ i := (by omega); have : i = 1 ∧ j = 0 := ⟨by nlinarith, by nlinarith⟩; omega
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by omega, by dsimp [m]; omega⟩]
    decide
  refine ⟨by dsimp [m]; omega, by rwa [fintypeCard_affinePoint_eq k _ hq hodd], hcard, ?_, ?_⟩
  · rw [hcard, genus_eq k _ hq hodd, genus_odd_eq r]; dsimp [m]; nlinarith
  · rw [hcard, genus_eq k _ hq hodd, show m.toNat = 2 * r + 2 by dsimp [m]; omega,
      genus_odd_eq r]
    rcases eq_or_lt_of_le hr2 with rfl | hr3
    · decide
    · have : 2 * r + 3 ≤ r ^ 2 := (by nlinarith); omega

/-- **Case 1 Disproof of Proposition `(4)` (`access.tex:197`)**: for every odd prime power `q ≥ 7`,
at `m = n_aff + 2g - 2 - ((q + 1) / 2) ^ 2`, `n_aff ≤ m ≤ n_aff + 2g - 2` holds while the
paper's `0 ≤ j ≤ (q - 1) / 2` cardinality formula gives the wrong dimension. -/
theorem not_finrank_agCode_eq_paper_sub_of_seven_le (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (hq7 : 7 ≤ q)
    [Fact (Irreducible (equationPolynomial k q))] :
    let n : ℕ := Fintype.card (AffinePoint k q)
    let m : ℤ := (n : ℤ) + 2 * genus k (FunctionField k q) - 2 - ((((q + 1) / 2) ^ 2 : ℕ) : ℤ)
    (n : ℤ) ≤ m ∧ m ≤ (n : ℤ) + 2 * genus k (FunctionField k q) - 2 ∧
      Module.finrank k (agCode k q hq hq_odd m) ≠
        n - (paperMonomialIdx q ((n : ℤ) + 2 * genus k (FunctionField k q) - 2 - m)).card := by
  intro n m
  have hm0_le : ((((q + 1) / 2) ^ 2 : ℕ) : ℤ) ≤ 2 * (genus k (FunctionField k q) : ℤ) - 2 := by
    rw [genus_eq k q hq hq_odd]; obtain ⟨r, rfl⟩ := hq_odd; have hr3 : 3 ≤ r := by omega
    rw [genus_odd_eq r, show (2 * r + 1 + 1) / 2 = r + 1 by omega]; push_cast; nlinarith
  have hlow : (n : ℤ) ≤ m :=
    (show m = (n : ℤ) + (2 * (genus k (FunctionField k q) : ℤ) - 2 -
      ((((q + 1) / 2) ^ 2 : ℕ) : ℤ)) by dsimp [m]; ring) ▸
      le_add_of_nonneg_right (sub_nonneg.mpr hm0_le)
  have hhigh : m ≤ (n : ℤ) + 2 * genus k (FunctionField k q) - 2 :=
    sub_le_self _ (Nat.cast_nonneg _)
  refine ⟨hlow, hhigh, ?_⟩
  rw [finrank_agCode_of_card_le_add_two_mul_genus_sub_two k q hq hq_odd hlow hhigh,
    show (n : ℤ) + 2 * genus k (FunctionField k q) - 2 - m = ((((q + 1) / 2) ^ 2 : ℕ) : ℤ) by
      dsimp [m]; ring]
  have hlt := card_paperMonomialIdx_lt_dim k q hq hq_odd; rw [dim_zsmul_inftyPlace] at hlt
  have hbd := @Divisor.dim_le_degree_posPart_add_one k (FunctionField k q) _ _ _
    (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd)
    (((((q + 1) / 2) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd))
  rw [posPart_eq_self.mpr (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (Nat.cast_nonneg _)),
    degree_zsmul_inftyPlace, dim_zsmul_inftyPlace] at hbd
  have hn_big : (((q + 1) / 2) ^ 2 : ℕ) + 1 ≤ n := by
    rw [show n = (q ^ 3 + q) / 2 from fintypeCard_affinePoint_eq k q hq hq_odd]
    obtain ⟨r, rfl⟩ := hq_odd; rw [odd_aff_eq, show (2 * r + 1 + 1) / 2 = r + 1 by omega]; nlinarith
  omega

end DimensionProposition

/-! ### 4. One-point code equality and general principal-shift monomial equivalence -/

section CodeEquivalence

/-- **Proposition (`access.tex:206-212`)**: `agCode k q hq hq_odd m` equals the one-point Goppa
evaluation code `C_L(D, m P_∞)`. -/
theorem agCode_eq_onePointCode (k : Type*) [Field k] [Finite k] (q : ℕ) (hq : Nat.card k = q ^ 2)
    (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))] (m : ℤ) :
    agCode k q hq hq_odd m = Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd)
      (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) := by rfl

section
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private lemma mem_integers_of_ord_eq_zero {P : Place k F} {z : F} (hz : P.ord z = 0) :
    z ∈ P.integers := (Place.mem_integers_iff_ord_nonneg P).mpr (by omega)

private lemma evalAtRational_ne_zero_of_ord_eq_zero {P : Place k F} (hP : P.degree = 1) {z : F}
    (hz0 : z ≠ 0) (hz : P.ord z = 0) :
    P.evalAtRational hP ⟨z, mem_integers_of_ord_eq_zero hz⟩ ≠ 0 := fun h0 ↦ by
  have := (P.valuation_lt_one_iff_ord_pos hz0).mp
    ((P.evalAtRational_eq_zero_iff_valuation_lt_one hP _).mp h0); omega

/-- If `z : Fˣ` has order `0` at every evaluation place `P i`, then `(G - div z)(P i) = 0`. -/
theorem coeff_sub_principal_eq_zero (hF : IsFunctionField k F) {P : ι → Place k F}
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ}
    (hz : ∀ i, (P i).ord (z : F) = 0) (i : ι) : (G - Divisor.principal hF z).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_sub, hG i, Divisor.coeff_principal, hz i, sub_zero]

/-- Coordinatewise nonzero multiplier induced by evaluating a function `z : Fˣ` with
`(P i).ord z = 0` at every rational evaluation place `P i`. -/
def evalUnitsOfOrdZero {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {z : Fˣ}
    (hz : ∀ i, (P i).ord (z : F) = 0) (i : ι) : kˣ :=
  Units.mk0 ((P i).evalAtRational (hP i) ⟨(z : F), mem_integers_of_ord_eq_zero (hz i)⟩)
    (evalAtRational_ne_zero_of_ord_eq_zero (hP i) z.ne_zero (hz i))

private lemma goppaEval_sub_principal_eq (hF : IsFunctionField k F) {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ}
    (hz : ∀ i, (P i).ord (z : F) = 0) (f : riemannRochSpace G) :
    monomialEquiv (evalUnitsOfOrdZero hP hz) (Equiv.refl ι) (Divisor.goppaEvalLinearMap hP hG f) =
      Divisor.goppaEvalLinearMap hP (coeff_sub_principal_eq_zero hF hG hz)
        (riemannRochSpaceEquivSubPrincipal hF z G f) := by
  ext i; rw [monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
    Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply]
  refine Eq.trans (map_mul ((P i).evalAtRational (hP i))
    ⟨(z : F), mem_integers_of_ord_eq_zero (hz i)⟩
    ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace (hG i) f.2⟩).symm ?_
  exact congrArg _ (Subtype.ext (riemannRochSpaceEquivSubPrincipal_apply hF z G f).symm)

/-- Under a principal divisor shift `G ↦ G - div z` with `(P i).ord z = 0` on all evaluation
places, the monomial transformation with multipliers `evalUnitsOfOrdZero hP hz` maps
`C_L(P, G)` onto `C_L(P, G - div z)`. -/
theorem goppaEvalCode_map_monomialEquiv_sub_principal (hF : IsFunctionField k F) {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ}
    (hz : ∀ i, (P i).ord (z : F) = 0) :
    (Divisor.goppaEvalCode hP hG).map
        (monomialEquiv (evalUnitsOfOrdZero hP hz) (Equiv.refl ι) : (ι → k) →ₗ[k] (ι → k)) =
      Divisor.goppaEvalCode hP (coeff_sub_principal_eq_zero hF hG hz) := by
  ext c; rw [Submodule.mem_map, Divisor.mem_goppaEvalCode_iff]; constructor
  · rintro ⟨w, hw, rfl⟩; obtain ⟨f, rfl⟩ := Divisor.mem_goppaEvalCode_iff.mp hw
    exact ⟨riemannRochSpaceEquivSubPrincipal hF z G f,
      (goppaEval_sub_principal_eq hF hP hG hz f).symm⟩
  · rintro ⟨g, rfl⟩; let f := (riemannRochSpaceEquivSubPrincipal hF z G).symm g
    refine ⟨Divisor.goppaEvalLinearMap hP hG f, Divisor.mem_goppaEvalCode_iff.mpr ⟨f, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, goppaEval_sub_principal_eq hF hP hG hz f,
      (riemannRochSpaceEquivSubPrincipal hF z G).apply_symm_apply]

/-- **General monomial equivalence for principal divisor shifts**: if `(P i).ord z = 0` at every
evaluation place, then `C_L(P, G)` and `C_L(P, G - div z)` are monomially equivalent. -/
theorem isMonomialEquivalent_goppaEvalCode_sub_principal (hF : IsFunctionField k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ} (hz : ∀ i, (P i).ord (z : F) = 0) :
    IsMonomialEquivalent (Divisor.goppaEvalCode hP hG)
      (Divisor.goppaEvalCode hP (coeff_sub_principal_eq_zero hF hG hz)) :=
  isMonomialEquivalent_iff.mpr ⟨evalUnitsOfOrdZero hP hz, Equiv.refl ι,
    goppaEvalCode_map_monomialEquiv_sub_principal hF hP hG hz⟩

/-- Bundled linear equivalence `C_L(P, G) ≃ₗ[k] C_L(P, G - div z)` induced by the monomial map
when `(P i).ord z = 0` at every evaluation place. -/
def goppaEvalCodeSubPrincipalEquiv (hF : IsFunctionField k F) {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ}
    (hz : ∀ i, (P i).ord (z : F) = 0) :
    Divisor.goppaEvalCode hP hG ≃ₗ[k]
      Divisor.goppaEvalCode hP (coeff_sub_principal_eq_zero hF hG hz) :=
  monomialCodeEquiv (evalUnitsOfOrdZero hP hz) (Equiv.refl ι)
    (goppaEvalCode_map_monomialEquiv_sub_principal hF hP hG hz)

/-- `goppaEvalCodeSubPrincipalEquiv` preserves Hamming distance between codewords. -/
theorem hammingDist_goppaEvalCodeSubPrincipalEquiv [Fintype ι] [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ} (hz : ∀ i, (P i).ord (z : F) = 0)
    (x y : Divisor.goppaEvalCode hP hG) :
    hammingDist (goppaEvalCodeSubPrincipalEquiv hF hP hG hz x : ι → k)
        (goppaEvalCodeSubPrincipalEquiv hF hP hG hz y : ι → k) = hammingDist (x : ι → k) y := by
  simp [goppaEvalCodeSubPrincipalEquiv, coe_monomialCodeEquiv_apply]

/-- `goppaEvalCodeSubPrincipalEquiv` preserves Hamming weight of codewords. -/
theorem hammingNorm_goppaEvalCodeSubPrincipalEquiv [Fintype ι] [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {z : Fˣ} (hz : ∀ i, (P i).ord (z : F) = 0)
    (x : Divisor.goppaEvalCode hP hG) :
    hammingNorm (goppaEvalCodeSubPrincipalEquiv hF hP hG hz x : ι → k) =
      hammingNorm (x : ι → k) := by
  simp [goppaEvalCodeSubPrincipalEquiv, coe_monomialCodeEquiv_apply]

end

/-- Specialization of principal-shift monomial equivalence to `agCode k q hq hq_odd m`. -/
theorem isMonomialEquivalent_agCode_sub_principal (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))]
    (m : ℤ) {z : (FunctionField k q)ˣ}
    (hz : ∀ pt : AffinePoint k q,
      (affinePlace k q hq hq_odd pt).ord (z : FunctionField k q) = 0) :
    IsMonomialEquivalent (agCode k q hq hq_odd m)
      (Divisor.goppaEvalCode (degree_affinePlace k q hq hq_odd)
        (coeff_sub_principal_eq_zero (isFunctionField k q)
          (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) hz)) :=
  isMonomialEquivalent_goppaEvalCode_sub_principal (isFunctionField k q)
    (degree_affinePlace k q hq hq_odd) (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m) hz

end CodeEquivalence

/-! ### 5. Concrete finite-field witnesses for the Case 1 repairs and disproofs -/

section Witnesses

/-- Concrete joint witness on `𝔽_9 = GaloisField 3 2` (`q = 3`), `𝔽_{25} = GaloisField 5 2`
(`q = 5`), and `𝔽_{49} = GaloisField 7 2` (`q = 7`) confirming non-vacuity of the disproofs of
`Lemma 3.1` (`m = 4`), Proposition `(3)` (`m = 6`), and Proposition `(4)` (`m = 175`). -/
theorem witness_case1_discrepancies :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     have hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
     have hodd : Odd 3 := by decide
     have : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) := factIrreducible hq hodd
     (paperMonomialIdx 3 4).card = 3 ∧
       Divisor.dim ((4 : ℤ) • WeilDivisor.ofPoint (inftyPlace (GaloisField 3 2) 3 hq hodd)) = 4 ∧
       genY (GaloisField 3 2) 3 ^ 2 ∉
         Submodule.span (GaloisField 3 2)
           ((monomialFn (GaloisField 3 2) 3) '' (paperMonomialIdx 3 4 : Set (ℕ × ℕ)))) ∧
    (have : Fact (Nat.Prime 5) := ⟨by decide⟩
     have hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
     have hodd : Odd 5 := by decide
     have : Fact (Irreducible (equationPolynomial (GaloisField 5 2) 5)) := factIrreducible hq hodd
     Module.finrank (GaloisField 5 2) (agCode (GaloisField 5 2) 5 hq hodd 6) = 4 ∧
       (Module.finrank (GaloisField 5 2) (agCode (GaloisField 5 2) 5 hq hodd 6) : ℤ) ≠
         6 + 1 - genus (GaloisField 5 2) (FunctionField (GaloisField 5 2) 5)) ∧
    (have : Fact (Nat.Prime 7) := ⟨by decide⟩
     have hq : Nat.card (GaloisField 7 2) = 7 ^ 2 := GaloisField.card 7 2 (by decide)
     have hodd : Odd 7 := by decide
     have : Fact (Irreducible (equationPolynomial (GaloisField 7 2) 7)) := factIrreducible hq hodd
     Fintype.card (AffinePoint (GaloisField 7 2) 7) = 175 ∧
       Module.finrank (GaloisField 7 2) (agCode (GaloisField 7 2) 7 hq hodd 175) = 166 ∧
       175 - (paperMonomialIdx 7 16).card = 167) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hq3 := GaloisField.card 3 2 (by decide); have hq5 := GaloisField.card 5 2 (by decide)
  have hq7 := GaloisField.card 7 2 (by decide)
  have hodd3 : Odd 3 := ⟨1, rfl⟩; have hodd5 : Odd 5 := ⟨2, rfl⟩; have hodd7 : Odd 7 := ⟨3, rfl⟩
  have : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) := factIrreducible hq3 hodd3
  have : Fact (Irreducible (equationPolynomial (GaloisField 5 2) 5)) := factIrreducible hq5 hodd5
  have : Fact (Irreducible (equationPolynomial (GaloisField 7 2) 7)) := factIrreducible hq7 hodd7
  have h5 := not_finrank_agCode_eq_of_q_lt (GaloisField 5 2) 5 hq5 hodd5 (by decide)
  have hcard7 := fintypeCard_affinePoint_eq (GaloisField 7 2) 7 hq7 hodd7
  have hdim := finrank_agCode_of_card_le_add_two_mul_genus_sub_two (GaloisField 7 2) 7 hq7 hodd7
    (m := 175) (by rw [hcard7]; decide) (by rw [hcard7, genus_eq _ 7 hq7 hodd7]; decide)
  refine ⟨⟨by decide, by rw [dim_zsmul_inftyPlace]; decide,
      by simpa using not_mem_span_paperMonomial_at_sq (GaloisField 3 2) 3 hq3 hodd3⟩,
    ⟨h5.2.2.1, h5.2.2.2.1⟩, by omega, ?_, by rw [show (paperMonomialIdx 7 16).card = 8 by decide]⟩
  rw [hdim, hcard7, genus_eq _ 7 hq7 hodd7, show ((7 ^ 3 + 7) / 2 : ℕ) = 175 by decide,
    show (7 - 1) ^ 2 / 4 = 9 by decide,
    show ((175 : ℕ) : ℤ) + 2 * ((9 : ℕ) : ℤ) - 2 - 175 = 16 by norm_num,
    show (trueMonomialIdx 7 16).card = 9 by decide]

end Witnesses

end

end Papers.arxiv_2404_08132

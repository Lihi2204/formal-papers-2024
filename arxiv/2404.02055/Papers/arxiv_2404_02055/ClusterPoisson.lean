module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonglun Cao, "On Hamiltonian Structures of
   Partial Difference Equations", arXiv:2404.02055 (v1), https://arxiv.org/abs/2404.02055.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2404_02055.ClusterQuivers
public import Papers.arxiv_2404_02055.DifferenceHamiltonian

import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Log-Canonical Poisson Brackets and Cluster Mutation Compatibility

This module formalizes Subsection 3.2 of Zhonglun Cao, *On Hamiltonian Structures of Partial
Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms:

1. Extension of log-canonical Poisson brackets from `MvPolynomial I ℚ` to
   `FractionRing (MvPolynomial I ℚ)` (`Definition 3.6`, `\label{equ:poisson1}`).
2. Monomial, quotient, and Laurent-ratio derivation calculus for bilinear brackets satisfying
   left and right Leibniz rules.
3. Mutation compatibility (`Definition 3.7`) and `Theorem 3.1` (`\label{thm:pmutation}`,
   `\label{equ:pmutation}`): compatibility holds iff `P B` is diagonal, with induced matrix
   `matrixPoissonMutation P hB k` and matrix factorization via `ePlus B k`.
4. Poisson structure along mutation (`Definition 3.8`), left-inverse annihilation criteria, and
   `Theorem 3.2` (`\label{thm:pb0}`), together with a concrete infinite-index witness on `ℤ`.

## Main declarations

* `Papers.«arxiv-2404.02055».IsSkewSymmetricRat`,
  `Papers.«arxiv-2404.02055».logCanonicalFractionBracket`,
  `Papers.«arxiv-2404.02055».isPoissonBracket_logCanonicalFractionBracket`.
* `Papers.«arxiv-2404.02055».finiteColMul`, `Papers.«arxiv-2404.02055».IsDiagonalRatMatrix`,
  `Papers.«arxiv-2404.02055».IsMutationCompatible`,
  `Papers.«arxiv-2404.02055».matrixPoissonMutation`, `Papers.«arxiv-2404.02055».ePlus`.
* `Papers.«arxiv-2404.02055».isMutationCompatible_logCanonicalFractionBracket_iff`,
  `Papers.«arxiv-2404.02055».logCanonicalFractionBracket_mutated_eq_matrixPoissonMutation`,
  `Papers.«arxiv-2404.02055».finiteColMul_matrixPoissonMutation_eq_zero`.
* `Papers.«arxiv-2404.02055».mutatePoissonWord`,
  `Papers.«arxiv-2404.02055».HasPoissonStructureAlongMutation`,
  `Papers.«arxiv-2404.02055».IsLeftInverse`,
  `Papers.«arxiv-2404.02055».no_nontrivial_left_annihilator_of_isLeftInverse`,
  `Papers.«arxiv-2404.02055».hasPoissonStructureAlongMutation_of_skew_mul_eq_zero`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_02055

section LogCanonicalFractionBracket

/-- A rational matrix `P : I → I → ℚ` is skew-symmetric if `P i j = -P j i` for all `i, j`. -/
def IsSkewSymmetricRat {I : Type*} (P : I → I → ℚ) : Prop :=
  ∀ i j : I, P i j = -P j i

theorem isSkewSymmetricRat_def {I : Type*} (P : I → I → ℚ) :
    IsSkewSymmetricRat P = ∀ i j : I, P i j = -P j i := by rfl

theorem IsSkewSymmetricRat.apply {I : Type*} {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) (i j : I) : P i j = -P j i := by
  rw [isSkewSymmetricRat_def] at hP; exact hP i j

theorem IsSkewSymmetricRat.apply_self {I : Type*} {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) (i : I) : P i i = 0 := by
  have h := hP.apply i i; linarith

theorem IsSkewSymmetricRat.neg {I : Type*} {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) : IsSkewSymmetricRat (fun i j ↦ -P i j) := by
  intro i j; simp [hP.apply i j]

theorem IsSkewSymmetricRat.submatrix {I I' : Type*} {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) (e : I' → I) :
    IsSkewSymmetricRat (fun i j ↦ P (e i) (e j)) := fun i j ↦ hP.apply (e i) (e j)

private noncomputable def logCanonicalRightDer (I : Type*) (p : I → I → ℚ)
    (f : MvPolynomial I ℚ) : Derivation ℚ (MvPolynomial I ℚ) (MvPolynomial I ℚ) :=
  Derivation.mk' (logCanonicalBracket ℚ I p f) fun g₁ g₂ ↦ by
    rw [logCanonicalBracket_mul_right]; simp [smul_eq_mul]; ring

private noncomputable def logCanonicalBaseDer (I : Type*) (p : I → I → ℚ) :
    Derivation ℚ (MvPolynomial I ℚ)
      (Derivation ℚ (FractionRing (MvPolynomial I ℚ)) (FractionRing (MvPolynomial I ℚ))) :=
  let P := MvPolynomial I ℚ
  let F := FractionRing P
  let S := nonZeroDivisors P
  Derivation.mk'
    { toFun := fun f ↦ (logCanonicalRightDer I p f).localization S F
      map_add' := fun f₁ f₂ ↦ by
        have hadd : logCanonicalRightDer I p (f₁ + f₂) =
            logCanonicalRightDer I p f₁ + logCanonicalRightDer I p f₂ :=
          Derivation.ext fun g ↦ by simp [logCanonicalRightDer]
        rw [hadd, Derivation.localization_add]
      map_smul' := fun c f ↦ by
        have hsmul : logCanonicalRightDer I p (c • f) = c • logCanonicalRightDer I p f :=
          Derivation.ext fun g ↦ by simp [logCanonicalRightDer]
        rw [hsmul, Derivation.localization_smul_of_tower, RingHom.id_apply] }
    fun f₁ f₂ ↦ by
      have hmul : logCanonicalRightDer I p (f₁ * f₂) =
          f₁ • logCanonicalRightDer I p f₂ + f₂ • logCanonicalRightDer I p f₁ :=
        Derivation.ext fun g ↦ by
          simp only [logCanonicalRightDer, Derivation.coe_mk', FunLike.coe_add, FunLike.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, logCanonicalBracket_mul_left]
          ring
      change (logCanonicalRightDer I p (f₁ * f₂)).localization S F =
        f₁ • (logCanonicalRightDer I p f₂).localization S F +
          f₂ • (logCanonicalRightDer I p f₁).localization S F
      rw [hmul, Derivation.localization_add, Derivation.localization_smul,
        Derivation.localization_smul, algebraMap_smul, algebraMap_smul]

/-- The log-canonical bracket on `FractionRing (MvPolynomial I ℚ)` associated to `p : I → I → ℚ`
(`Definition 3.6`, `\label{equ:poisson1}`). -/
noncomputable def logCanonicalFractionBracket (I : Type*) (p : I → I → ℚ) :
    FractionRing (MvPolynomial I ℚ) →ₗ[ℚ] FractionRing (MvPolynomial I ℚ) →ₗ[ℚ]
      FractionRing (MvPolynomial I ℚ) where
  toFun u :=
    ((logCanonicalBaseDer I p).extendOfIsLocalization (nonZeroDivisors (MvPolynomial I ℚ))
      u).toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem logCanonicalFractionBracket_algebraMap (I : Type*) (p : I → I → ℚ)
    (f g : MvPolynomial I ℚ) :
    logCanonicalFractionBracket I p
        (algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) f)
        (algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) g) =
      algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
        (logCanonicalBracket ℚ I p f g) := by
  change ((logCanonicalBaseDer I p).extendOfIsLocalization (nonZeroDivisors _)
      (algebraMap _ _ f)) (algebraMap _ _ g) = _
  rw [Derivation.extendOfIsLocalization_algebraMap]
  change (logCanonicalRightDer I p f).localization (nonZeroDivisors _)
    (FractionRing (MvPolynomial I ℚ)) (algebraMap _ _ g) = _
  rw [Derivation.localization_algebraMap]
  rfl

theorem logCanonicalFractionBracket_X_X (I : Type*) (p : I → I → ℚ) (i j : I) :
    logCanonicalFractionBracket I p (initialClusterVars I i) (initialClusterVars I j) =
      algebraMap ℚ (FractionRing (MvPolynomial I ℚ)) (p i j) *
        initialClusterVars I i * initialClusterVars I j := by
  rw [initialClusterVars_apply, initialClusterVars_apply, logCanonicalFractionBracket_algebraMap,
    logCanonicalBracket_X_X, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

theorem logCanonicalFractionBracket_leibniz_right (I : Type*) (p : I → I → ℚ)
    (u v₁ v₂ : FractionRing (MvPolynomial I ℚ)) :
    logCanonicalFractionBracket I p u (v₁ * v₂) =
      logCanonicalFractionBracket I p u v₁ * v₂ + v₁ * logCanonicalFractionBracket I p u v₂ := by
  have h := ((logCanonicalBaseDer I p).extendOfIsLocalization
    (nonZeroDivisors (MvPolynomial I ℚ)) u).leibniz v₁ v₂
  change logCanonicalFractionBracket I p u (v₁ * v₂) =
    v₁ • logCanonicalFractionBracket I p u v₂ +
      v₂ • logCanonicalFractionBracket I p u v₁ at h
  rw [h, smul_eq_mul, smul_eq_mul]; ring

theorem logCanonicalFractionBracket_leibniz_left (I : Type*) (p : I → I → ℚ)
    (u₁ u₂ v : FractionRing (MvPolynomial I ℚ)) :
    logCanonicalFractionBracket I p (u₁ * u₂) v =
      u₁ * logCanonicalFractionBracket I p u₂ v + logCanonicalFractionBracket I p u₁ v * u₂ := by
  have h := Derivation.congr_fun
    (((logCanonicalBaseDer I p).extendOfIsLocalization
      (nonZeroDivisors (MvPolynomial I ℚ))).leibniz u₁ u₂) v
  change logCanonicalFractionBracket I p (u₁ * u₂) v =
    u₁ * logCanonicalFractionBracket I p u₂ v +
      u₂ * logCanonicalFractionBracket I p u₁ v at h
  rw [h]; ring

theorem logCanonicalFractionBracket_eq_localization {I : Type*} {p : I → I → ℚ}
    (hp : IsSkewSymmetricRat p) :
    logCanonicalFractionBracket I p =
      (isPoissonBracket_logCanonicalBracket p hp.apply_self hp.apply).localization
        (nonZeroDivisors (MvPolynomial I ℚ)) (FractionRing (MvPolynomial I ℚ)) := by
  let S := nonZeroDivisors (MvPolynomial I ℚ)
  let F := FractionRing (MvPolynomial I ℚ)
  let hP := isPoissonBracket_logCanonicalBracket p hp.apply_self hp.apply
  let BL := hP.localization S F
  have hL : BL.IsPoissonBracket := hP.isPoissonBracket_localization S F
  have h1 : ∀ (f : MvPolynomial I ℚ) (v : F),
      logCanonicalFractionBracket I p (algebraMap _ F f) v = BL (algebraMap _ F f) v := fun f ↦
    congr_fun <| IsLocalization.eq_of_leibniz S
      (δ₁ := logCanonicalFractionBracket I p (algebraMap _ F f)) (δ₂ := BL (algebraMap _ F f))
      (fun v₁ v₂ ↦ by simp only [logCanonicalFractionBracket_leibniz_right, smul_eq_mul]; ring)
      (fun v₁ v₂ ↦ by simp only [hL.leibniz_right, smul_eq_mul]; ring)
      fun g ↦ by rw [logCanonicalFractionBracket_algebraMap, hP.localization_algebraMap]
  ext u v
  exact congr_fun (IsLocalization.eq_of_leibniz S
    (δ₁ := fun w ↦ logCanonicalFractionBracket I p w v) (δ₂ := fun w ↦ BL w v)
    (fun w₁ w₂ ↦ by simp only [logCanonicalFractionBracket_leibniz_left, smul_eq_mul]; ring)
    (fun w₁ w₂ ↦ by simp only [hL.leibniz_left, smul_eq_mul]; ring)
    fun f ↦ h1 f v) u

/-- Any skew-symmetric rational matrix `p` defines a Poisson bracket on
`FractionRing (MvPolynomial I ℚ)` (`Definition 3.6`). -/
theorem isPoissonBracket_logCanonicalFractionBracket {I : Type*} {p : I → I → ℚ}
    (hp : IsSkewSymmetricRat p) :
    (logCanonicalFractionBracket I p).IsPoissonBracket := by
  rw [logCanonicalFractionBracket_eq_localization hp]
  exact (isPoissonBracket_logCanonicalBracket p hp.apply_self
    hp.apply).isPoissonBracket_localization _ _

end LogCanonicalFractionBracket

section BracketCalculus

private lemma bideriv_one_right {F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂) (u : F) :
    β u 1 = 0 := by
  have h := hright u 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

private lemma bideriv_one_left {F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hleft : ∀ u₁ u₂ v : F, β (u₁ * u₂) v = u₁ * β u₂ v + β u₁ v * u₂) (v : F) :
    β 1 v = 0 := by
  have h := hleft 1 1 v
  simp only [mul_one, one_mul] at h
  linear_combination -h

private lemma bideriv_div_right {F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    (u w : F) {z : F} (hz : z ≠ 0) :
    β u (w / z) = (z * β u w - w * β u z) / z ^ 2 := by
  have hw := hright u (w / z) z
  rw [div_mul_cancel₀ _ hz] at hw
  field_simp at hw ⊢
  linear_combination -hw

private lemma bideriv_div_left {F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hleft : ∀ u₁ u₂ v : F, β (u₁ * u₂) v = u₁ * β u₂ v + β u₁ v * u₂)
    (u : F) {v : F} (hv : v ≠ 0) (w : F) :
    β (u / v) w = (v * β u w - u * β v w) / v ^ 2 := by
  have hu := hleft (u / v) v w
  rw [div_mul_cancel₀ _ hv] at hu
  field_simp at hu ⊢
  linear_combination -hu

private lemma bideriv_pow_right {F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    (u y : F) (c : ℚ) (huy : β u y = algebraMap ℚ F c * u * y) (n : ℕ) :
    β u (y ^ n) = algebraMap ℚ F ((n : ℚ) * c) * u * y ^ n := by
  induction n with
  | zero => simp [bideriv_one_right hright u]
  | succ n ih =>
    rw [pow_succ', hright, huy, ih, Nat.cast_succ, add_mul, one_mul, map_add]
    ring

/-- Monomial bracket rule: `{y_i, ∏_{j ∈ s} y_j^{e_j}} = (∑_{j ∈ s} e_j P_{ij}) y_i M`
whenever `{y_i, y_j} = P_{ij} y_i y_j`. -/
theorem bideriv_prod_pow_right {I F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    {y : I → F} {P : I → I → ℚ} (i : I) (s : Finset I) (e : I → ℕ)
    (hy : ∀ j ∈ s, β (y i) (y j) = algebraMap ℚ F (P i j) * y i * y j) :
    β (y i) (∏ j ∈ s, y j ^ e j) =
      algebraMap ℚ F (∑ j ∈ s, (e j : ℚ) * P i j) * y i * (∏ j ∈ s, y j ^ e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bideriv_one_right hright]
  | insert a s ha ih =>
    have hys : ∀ j ∈ s, β (y i) (y j) = algebraMap ℚ F (P i j) * y i * y j :=
      fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)
    have hya := hy a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, hright, bideriv_pow_right hright _ _ _ hya, ih hys,
      Finset.sum_insert ha, map_add]
    ring

/-- General Laurent/monomial ratio bracket formula: if `β` satisfies Leibniz and brackets
`(M₁, N₁)` against `(M₂, N₂)` log-canonically, then `{M₁ / N₁, M₂ / N₂}` is a rational multiple
of `(M₁ / N₁) * (M₂ / N₂)`. -/
theorem bideriv_ratio_ratio {F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hleft : ∀ u₁ u₂ v : F, β (u₁ * u₂) v = u₁ * β u₂ v + β u₁ v * u₂)
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    {M₁ N₁ M₂ N₂ : F} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) {c₁₁ c₁₂ c₂₁ c₂₂ : ℚ}
    (h11 : β M₁ M₂ = algebraMap ℚ F c₁₁ * M₁ * M₂)
    (h12 : β M₁ N₂ = algebraMap ℚ F c₁₂ * M₁ * N₂)
    (h21 : β N₁ M₂ = algebraMap ℚ F c₂₁ * N₁ * M₂)
    (h22 : β N₁ N₂ = algebraMap ℚ F c₂₂ * N₁ * N₂) :
    β (M₁ / N₁) (M₂ / N₂) =
      algebraMap ℚ F (c₁₁ - c₁₂ - c₂₁ + c₂₂) * (M₁ / N₁) * (M₂ / N₂) := by
  rw [bideriv_div_right hright _ _ hN₂, bideriv_div_left hleft _ hN₁,
    bideriv_div_left hleft _ hN₁, h11, h12, h21, h22]
  simp only [map_add, map_sub]
  field_simp
  ring

/-- Column-support product `(P * B)_{ik}` for a locally-finite skew-symmetric matrix `B`. -/
noncomputable def finiteColMul {I : Type*} (P : I → I → ℚ) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i k : I) : ℚ :=
  ∑ l ∈ hB.colSupport k, P i l * (B l k : ℚ)

theorem finiteColMul_def {I : Type*} (P : I → I → ℚ) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i k : I) :
    finiteColMul P hB i k = ∑ l ∈ hB.colSupport k, P i l * (B l k : ℚ) := by rfl

/-- Coefficient of `x_i M_+ / x_k` in `{x_i, x'_k}`. -/
noncomputable def posColBracketCoeff {I : Type*} (P : I → I → ℚ) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i k : I) : ℚ :=
  -P i k + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l

theorem posColBracketCoeff_def {I : Type*} (P : I → I → ℚ) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i k : I) :
    posColBracketCoeff P hB i k = -P i k + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l := by
  rfl

/-- Coefficient of `x_i M_- / x_k` in `{x_i, x'_k}`. -/
noncomputable def negColBracketCoeff {I : Type*} (P : I → I → ℚ) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i k : I) : ℚ :=
  -P i k + ∑ l ∈ hB.negColSupport k, (-B l k : ℚ) * P i l

theorem negColBracketCoeff_def {I : Type*} (P : I → I → ℚ) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i k : I) :
    negColBracketCoeff P hB i k =
      -P i k + ∑ l ∈ hB.negColSupport k, (-B l k : ℚ) * P i l := by rfl

theorem posColBracketCoeff_sub_negColBracketCoeff {I : Type*} (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (i k : I) :
    posColBracketCoeff P hB i k - negColBracketCoeff P hB i k = finiteColMul P hB i k := by
  classical
  rw [posColBracketCoeff_def, negColBracketCoeff_def, finiteColMul_def,
    ← hB.posColSupport_union_negColSupport k,
    Finset.sum_union (hB.disjoint_posColSupport_negColSupport k)]
  have h1 : ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l =
      ∑ l ∈ hB.posColSupport k, P i l * (B l k : ℚ) :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have h2 : ∑ l ∈ hB.negColSupport k, (-B l k : ℚ) * P i l =
      -(∑ l ∈ hB.negColSupport k, P i l * (B l k : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, h2]; ring

private lemma posPart_toNat_cast_rat_of_mem {I : Type*} {B : Matrix I I ℤ}
    {hB : IsLocallyFiniteSkewMatrix B} {l k : I} (hl : l ∈ hB.posColSupport k) :
    (((B l k)⁺.toNat : ℕ) : ℚ) = (B l k : ℚ) := by
  rw [hB.mem_posColSupport] at hl
  have hpos : (B l k)⁺ = B l k := posPart_eq_self.mpr (le_of_lt hl)
  have hnat : ((B l k)⁺.toNat : ℤ) = (B l k)⁺ := Int.toNat_of_nonneg (posPart_nonneg _)
  exact_mod_cast hnat.trans hpos

private lemma negPart_toNat_cast_rat_of_mem {I : Type*} {B : Matrix I I ℤ}
    {hB : IsLocallyFiniteSkewMatrix B} {l k : I} (hl : l ∈ hB.negColSupport k) :
    (((B l k)⁻.toNat : ℕ) : ℚ) = (-B l k : ℚ) := by
  rw [hB.mem_negColSupport] at hl
  have hneg : (B l k)⁻ = -B l k := negPart_eq_neg.mpr (le_of_lt hl)
  have hnat : ((B l k)⁻.toNat : ℤ) = (B l k)⁻ := Int.toNat_of_nonneg (negPart_nonneg _)
  exact_mod_cast hnat.trans hneg

private theorem bideriv_lfPosMonomial {I F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    {y : I → F} {P : I → I → ℚ} {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (i k : I)
    (hy : ∀ a b : I, β (y a) (y b) = algebraMap ℚ F (P a b) * y a * y b) :
    β (y i) (lfPosMonomial y hB k) =
      algebraMap ℚ F (∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l) *
        y i * lfPosMonomial y hB k := by
  rw [lfPosMonomial_def, bideriv_prod_pow_right hright i _ _ fun j _ ↦ hy i j]
  have hsum : (∑ l ∈ hB.posColSupport k, (((B l k)⁺.toNat : ℕ) : ℚ) * P i l) =
      ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l :=
    Finset.sum_congr rfl fun l hl ↦ by rw [posPart_toNat_cast_rat_of_mem hl]
  rw [hsum]

private theorem bideriv_lfNegMonomial {I F : Type*} [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    {y : I → F} {P : I → I → ℚ} {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (i k : I)
    (hy : ∀ a b : I, β (y a) (y b) = algebraMap ℚ F (P a b) * y a * y b) :
    β (y i) (lfNegMonomial y hB k) =
      algebraMap ℚ F (∑ l ∈ hB.negColSupport k, (-B l k : ℚ) * P i l) *
        y i * lfNegMonomial y hB k := by
  rw [lfNegMonomial_def, bideriv_prod_pow_right hright i _ _ fun j _ ↦ hy i j]
  have hsum : (∑ l ∈ hB.negColSupport k, (((B l k)⁻.toNat : ℕ) : ℚ) * P i l) =
      ∑ l ∈ hB.negColSupport k, (-B l k : ℚ) * P i l :=
    Finset.sum_congr rfl fun l hl ↦ by rw [negPart_toNat_cast_rat_of_mem hl]
  rw [hsum]

theorem bideriv_lfClusterTupleMutation_same {I F : Type*} [DecidableEq I] [Field F] [Algebra ℚ F]
    {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    {y : I → F} {P : I → I → ℚ} {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    (i k : I) (hyk : y k ≠ 0)
    (hy : ∀ a b : I, β (y a) (y b) = algebraMap ℚ F (P a b) * y a * y b) :
    β (y i) (lfClusterTupleMutation y hB k k) =
      algebraMap ℚ F (posColBracketCoeff P hB i k) * y i * (lfPosMonomial y hB k / y k) +
        algebraMap ℚ F (negColBracketCoeff P hB i k) * y i * (lfNegMonomial y hB k / y k) := by
  have hsplit : lfClusterTupleMutation y hB k k =
      lfPosMonomial y hB k / y k + lfNegMonomial y hB k / y k := by
    rw [lfClusterTupleMutation_apply_same, lfExchangeBinomial_def, inv_mul_eq_div, add_div]
  rw [hsplit, map_add,
    bideriv_div_right hright _ _ hyk, bideriv_div_right hright _ _ hyk,
    bideriv_lfPosMonomial hright hB i k hy, bideriv_lfNegMonomial hright hB i k hy, hy i k,
    posColBracketCoeff_def, negColBracketCoeff_def]
  simp only [map_add, map_neg]
  field_simp
  ring

end BracketCalculus

section MutationCompatibilityAndThm31

/-- A rational matrix `A : I → I → ℚ` is diagonal if `A i j = 0` for all `i ≠ j`. -/
def IsDiagonalRatMatrix {I : Type*} (A : I → I → ℚ) : Prop :=
  ∀ i j : I, i ≠ j → A i j = 0

theorem isDiagonalRatMatrix_def {I : Type*} (A : I → I → ℚ) :
    IsDiagonalRatMatrix A = ∀ i j : I, i ≠ j → A i j = 0 := by rfl

/-- Mutation compatibility of a bracket `β` with a seed `(x, B)` at direction `k`
(`Definition 3.7`). -/
def IsMutationCompatibleAt {I F : Type*} [DecidableEq I] [Field F] [Algebra ℚ F]
    (β : F →ₗ[ℚ] F →ₗ[ℚ] F) (x : I → F) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (k : I) : Prop :=
  ∃ P' : I → I → ℚ, ∀ i j : I,
    β (lfClusterTupleMutation x hB k i) (lfClusterTupleMutation x hB k j) =
      algebraMap ℚ F (P' i j) * lfClusterTupleMutation x hB k i * lfClusterTupleMutation x hB k j

theorem isMutationCompatibleAt_def {I F : Type*} [DecidableEq I] [Field F] [Algebra ℚ F]
    (β : F →ₗ[ℚ] F →ₗ[ℚ] F) (x : I → F) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    IsMutationCompatibleAt β x hB k =
      (∃ P' : I → I → ℚ, ∀ i j : I,
        β (lfClusterTupleMutation x hB k i) (lfClusterTupleMutation x hB k j) =
          algebraMap ℚ F (P' i j) *
            lfClusterTupleMutation x hB k i * lfClusterTupleMutation x hB k j) := by rfl

/-- Mutation compatibility of a bracket `β` with a seed `(x, B)` at all vertices
(`Definition 3.7`). -/
def IsMutationCompatible {I F : Type*} [DecidableEq I] [Field F] [Algebra ℚ F]
    (β : F →ₗ[ℚ] F →ₗ[ℚ] F) (x : I → F) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) : Prop :=
  ∀ k : I, IsMutationCompatibleAt β x hB k

theorem isMutationCompatible_def {I F : Type*} [DecidableEq I] [Field F] [Algebra ℚ F]
    (β : F →ₗ[ℚ] F →ₗ[ℚ] F) (x : I → F) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) :
    IsMutationCompatible β x hB = ∀ k : I, IsMutationCompatibleAt β x hB k := by rfl

/-- Induced Poisson matrix `P'` under mutation at `k` (`Theorem 3.1(ii)`, `\label{equ:pmutation}`).
-/
noncomputable def matrixPoissonMutation {I : Type*} [DecidableEq I] (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k i j : I) : ℚ :=
  if i ≠ k ∧ j = k then -P i k + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l
  else if i = k ∧ j ≠ k then -P k j + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P l j
  else P i j

theorem matrixPoissonMutation_def {I : Type*} [DecidableEq I] (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k i j : I) :
    matrixPoissonMutation P hB k i j =
      if i ≠ k ∧ j = k then -P i k + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l
      else if i = k ∧ j ≠ k then -P k j + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P l j
      else P i j := by rfl

theorem matrixPoissonMutation_apply_ne_eq {I : Type*} [DecidableEq I] (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k i : I} (hi : i ≠ k) :
    matrixPoissonMutation P hB k i k = posColBracketCoeff P hB i k := by
  rw [matrixPoissonMutation_def, posColBracketCoeff_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hi, rfl⟩)]

theorem matrixPoissonMutation_apply_eq_ne {I : Type*} [DecidableEq I] (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k j : I} (hj : j ≠ k) :
    matrixPoissonMutation P hB k k j =
      -P k j + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P l j := by
  rw [matrixPoissonMutation_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (h.1 rfl),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hj⟩)]

theorem matrixPoissonMutation_apply_ne_ne {I : Type*} [DecidableEq I] (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k i j : I}
    (hi : i ≠ k) (hj : j ≠ k) :
    matrixPoissonMutation P hB k i j = P i j := by
  rw [matrixPoissonMutation_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hj h.2),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hi h.1)]

@[simp]
theorem matrixPoissonMutation_apply_same {I : Type*} [DecidableEq I] (P : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    matrixPoissonMutation P hB k k k = P k k := by
  rw [matrixPoissonMutation_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (h.1 rfl),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h.2 rfl)]

theorem isSkewSymmetricRat_matrixPoissonMutation {I : Type*} [DecidableEq I] {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    IsSkewSymmetricRat (matrixPoissonMutation P hB k) := by
  intro i j
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik hjk; simp [hP.apply_self]
  · subst hik
    rw [matrixPoissonMutation_apply_eq_ne P hB hjk, matrixPoissonMutation_apply_ne_eq P hB hjk,
      posColBracketCoeff_def]
    have hsum : ∑ l ∈ hB.posColSupport i, (B l i : ℚ) * P l j =
        -(∑ l ∈ hB.posColSupport i, (B l i : ℚ) * P j l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hP.apply l j]; ring
    rw [hsum, hP.apply i j]; ring
  · subst hjk
    rw [matrixPoissonMutation_apply_ne_eq P hB hik, matrixPoissonMutation_apply_eq_ne P hB hik,
      posColBracketCoeff_def]
    have hsum : ∑ l ∈ hB.posColSupport j, (B l j : ℚ) * P l i =
        -(∑ l ∈ hB.posColSupport j, (B l j : ℚ) * P i l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hP.apply l i]; ring
    rw [hsum, hP.apply i j]; ring
  · rw [matrixPoissonMutation_apply_ne_ne P hB hik hjk,
      matrixPoissonMutation_apply_ne_ne P hB hjk hik, hP.apply i j]

/-- Single-step Poisson mutation identity for arbitrary skew-symmetric biderivations `β` over a
field `F` whenever `y k ≠ 0` and `(P B)_{ik} = 0` for `i ≠ k`. -/
theorem bideriv_lfClusterTupleMutation_eq_matrixPoissonMutation {I F : Type*} [DecidableEq I]
    [Field F] [Algebra ℚ F] {β : F →ₗ[ℚ] F →ₗ[ℚ] F}
    (hright : ∀ u v₁ v₂ : F, β u (v₁ * v₂) = β u v₁ * v₂ + v₁ * β u v₂)
    (hskew : ∀ u v : F, β u v = -β v u)
    {y : I → F} {P : I → I → ℚ} (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) {k : I} (hyk : y k ≠ 0)
    (hy : ∀ a b : I, β (y a) (y b) = algebraMap ℚ F (P a b) * y a * y b)
    (hPB : ∀ i : I, i ≠ k → finiteColMul P hB i k = 0) (i j : I) :
    β (lfClusterTupleMutation y hB k i) (lfClusterTupleMutation y hB k j) =
      algebraMap ℚ F (matrixPoissonMutation P hB k i j) *
        lfClusterTupleMutation y hB k i * lfClusterTupleMutation y hB k j := by
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst i j
    have hself : β (lfClusterTupleMutation y hB k k) (lfClusterTupleMutation y hB k k) = 0 := by
      have hs := hskew (lfClusterTupleMutation y hB k k) (lfClusterTupleMutation y hB k k)
      have h0 : (2 : ℚ) • β (lfClusterTupleMutation y hB k k)
          (lfClusterTupleMutation y hB k k) = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hs
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [hself, matrixPoissonMutation_apply_same, hP.apply_self, map_zero, zero_mul, zero_mul]
  · subst i
    rw [lfClusterTupleMutation_apply_of_ne y hB hjk, matrixPoissonMutation_apply_eq_ne P hB hjk]
    have hcalc := bideriv_lfClusterTupleMutation_same hright hB j k hyk hy
    have hcoeff : negColBracketCoeff P hB j k = posColBracketCoeff P hB j k := by
      have hs := posColBracketCoeff_sub_negColBracketCoeff P hB j k
      rw [hPB j hjk] at hs
      linarith
    rw [hcoeff] at hcalc
    have hadd : (lfPosMonomial y hB k / y k + lfNegMonomial y hB k / y k) =
        lfClusterTupleMutation y hB k k := by
      rw [lfClusterTupleMutation_apply_same, lfExchangeBinomial_def, inv_mul_eq_div, add_div]
    have hmul : algebraMap ℚ F (posColBracketCoeff P hB j k) * y j * (lfPosMonomial y hB k / y k) +
          algebraMap ℚ F (posColBracketCoeff P hB j k) * y j * (lfNegMonomial y hB k / y k) =
        algebraMap ℚ F (posColBracketCoeff P hB j k) * y j *
          lfClusterTupleMutation y hB k k := by
      rw [← mul_add, hadd]
    rw [hmul] at hcalc
    have hp : -posColBracketCoeff P hB j k =
        -P k j + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P l j := by
      rw [posColBracketCoeff_def, neg_add, neg_neg, hP.apply j k, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hP.apply j l]; ring
    rw [hskew, hcalc, ← hp, map_neg]
    ring
  · subst j
    rw [lfClusterTupleMutation_apply_of_ne y hB hik, matrixPoissonMutation_apply_ne_eq P hB hik]
    have hcalc := bideriv_lfClusterTupleMutation_same hright hB i k hyk hy
    have hcoeff : negColBracketCoeff P hB i k = posColBracketCoeff P hB i k := by
      have hs := posColBracketCoeff_sub_negColBracketCoeff P hB i k
      rw [hPB i hik] at hs
      linarith
    rw [hcoeff] at hcalc
    have hadd : (lfPosMonomial y hB k / y k + lfNegMonomial y hB k / y k) =
        lfClusterTupleMutation y hB k k := by
      rw [lfClusterTupleMutation_apply_same, lfExchangeBinomial_def, inv_mul_eq_div, add_div]
    rw [hcalc, ← mul_add, hadd]
  · rw [lfClusterTupleMutation_apply_of_ne y hB hik,
      lfClusterTupleMutation_apply_of_ne y hB hjk,
      matrixPoissonMutation_apply_ne_ne P hB hik hjk, hy i j]

private lemma prod_X_pow_eq_monomial {I : Type*} (s : Finset I) (e : I → ℕ) :
    (∏ l ∈ s, (MvPolynomial.X l : MvPolynomial I ℚ) ^ e l) =
      MvPolynomial.monomial (∑ l ∈ s, Finsupp.single l (e l)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.X_pow_eq_monomial, ih,
      MvPolynomial.monomial_mul_monomial, one_mul, Finset.sum_insert ha]

private lemma sum_finsupp_single_apply {I : Type*} [DecidableEq I] (s : Finset I) (e : I → ℕ)
    (l : I) : (∑ i ∈ s, Finsupp.single i (e i)) l = if l ∈ s then e l else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
    by_cases hla : l = a
    · subst hla; simp [ha]
    · simp [hla, Ne.symm hla]

/-- `Theorem 3.1(i)` at a single vertex `k` (`\label{thm:pmutation}`): the log-canonical Poisson
bracket for `P` is mutation compatible at `k` iff `(P B)_{ik} = 0` for all `i ≠ k`. -/
theorem isMutationCompatibleAt_logCanonicalFractionBracket_iff {I : Type*} [DecidableEq I]
    {P : I → I → ℚ} (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    IsMutationCompatibleAt (logCanonicalFractionBracket I P) (initialClusterVars I) hB k ↔
      ∀ i : I, i ≠ k → finiteColMul P hB i k = 0 := by
  constructor
  · rintro ⟨P', hP'⟩ i hik
    by_cases hzero : ∀ l : I, B l k = 0
    · rw [finiteColMul_def]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hzero l]
    · push Not at hzero
      obtain ⟨l₀, hl₀⟩ := hzero
      let Mpos : MvPolynomial I ℚ := ∏ l ∈ hB.posColSupport k, MvPolynomial.X l ^ (B l k)⁺.toNat
      let Mneg : MvPolynomial I ℚ := ∏ l ∈ hB.negColSupport k, MvPolynomial.X l ^ (B l k)⁻.toNat
      have hMpos : algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) Mpos =
          lfPosMonomial (initialClusterVars I) hB k := by
        simp [Mpos, lfPosMonomial_def, map_prod]
      have hMneg : algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) Mneg =
          lfNegMonomial (initialClusterVars I) hB k := by
        simp [Mneg, lfNegMonomial_def, map_prod]
      have hXk : initialClusterVars I k ≠ 0 := (isPosAtOne_initialClusterVars I k).ne_zero
      have hbr := hP' i k
      rw [lfClusterTupleMutation_apply_of_ne _ hB hik] at hbr
      have hcalc := bideriv_lfClusterTupleMutation_same
        (logCanonicalFractionBracket_leibniz_right I P) hB i k hXk
        (fun a b ↦ logCanonicalFractionBracket_X_X I P a b)
      rw [hbr, lfClusterTupleMutation_apply_same, lfExchangeBinomial_def, inv_mul_eq_div] at hcalc
      have hclear := congrArg (· * initialClusterVars I k) hcalc
      simp only [add_div, add_mul, mul_assoc, div_mul_cancel₀ _ hXk] at hclear
      have hfrac : algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
          (MvPolynomial.C (posColBracketCoeff P hB i k - P' i k) * MvPolynomial.X i * Mpos +
            MvPolynomial.C (negColBracketCoeff P hB i k - P' i k) * MvPolynomial.X i * Mneg) =
          0 := by
        simp only [map_add, map_mul, map_sub, hMpos, hMneg]
        simp only [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
          ← initialClusterVars_apply]
        linear_combination -hclear
      have hpoly : MvPolynomial.C (posColBracketCoeff P hB i k - P' i k) *
            MvPolynomial.X i * Mpos +
          MvPolynomial.C (negColBracketCoeff P hB i k - P' i k) *
            MvPolynomial.X i * Mneg = 0 :=
        IsFractionRing.injective (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
          (by simpa using hfrac)
      have hlin : MvPolynomial.C (posColBracketCoeff P hB i k - P' i k) * Mpos +
          MvPolynomial.C (negColBracketCoeff P hB i k - P' i k) * Mneg = 0 :=
        (mul_eq_zero.mp (show MvPolynomial.X i *
          (MvPolynomial.C (posColBracketCoeff P hB i k - P' i k) * Mpos +
            MvPolynomial.C (negColBracketCoeff P hB i k - P' i k) * Mneg) = 0 by
          linear_combination hpoly)).resolve_left (MvPolynomial.X_ne_zero i)
      let dpos := ∑ l ∈ hB.posColSupport k, Finsupp.single l (B l k)⁺.toNat
      let dneg := ∑ l ∈ hB.negColSupport k, Finsupp.single l (B l k)⁻.toNat
      have hMpos' : Mpos = MvPolynomial.monomial dpos 1 := prod_X_pow_eq_monomial _ _
      have hMneg' : Mneg = MvPolynomial.monomial dneg 1 := prod_X_pow_eq_monomial _ _
      rw [hMpos', hMneg', MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        mul_one, mul_one] at hlin
      have hne : dpos ≠ dneg := by
        intro heq
        have hl := congrArg (fun d : I →₀ ℕ ↦ d l₀) heq
        simp only [dpos, dneg, sum_finsupp_single_apply] at hl
        rcases lt_or_gt_of_ne hl₀ with hlt | hgt
        · have h1 : l₀ ∉ hB.posColSupport k := by rw [hB.mem_posColSupport]; omega
          have h2 : l₀ ∈ hB.negColSupport k := (hB.mem_negColSupport l₀ k).mpr hlt
          rw [ite_eq_right h1, ite_eq_left h2] at hl
          have hpos : 0 < (B l₀ k)⁻.toNat := by
            have hn : (B l₀ k)⁻ = -B l₀ k := negPart_eq_neg.mpr (le_of_lt hlt); omega
          omega
        · have h1 : l₀ ∈ hB.posColSupport k := (hB.mem_posColSupport l₀ k).mpr hgt
          have h2 : l₀ ∉ hB.negColSupport k := by rw [hB.mem_negColSupport]; omega
          rw [ite_eq_left h1, ite_eq_right h2] at hl
          have hpos : 0 < (B l₀ k)⁺.toNat := by
            have hp : (B l₀ k)⁺ = B l₀ k := posPart_eq_self.mpr (le_of_lt hgt); omega
          omega
      have hc1 : posColBracketCoeff P hB i k - P' i k = 0 := by
        have h := congrArg (MvPolynomial.coeffAddMonoidHom dpos) hlin
        simpa [MvPolynomial.coeff_monomial, hne.symm] using h
      have hc2 : negColBracketCoeff P hB i k - P' i k = 0 := by
        have h := congrArg (MvPolynomial.coeffAddMonoidHom dneg) hlin
        simpa [MvPolynomial.coeff_monomial, hne] using h
      rw [← posColBracketCoeff_sub_negColBracketCoeff P hB i k]
      linarith
  · intro hPB
    refine ⟨matrixPoissonMutation P hB k, fun i j ↦ ?_⟩
    exact bideriv_lfClusterTupleMutation_eq_matrixPoissonMutation
      (logCanonicalFractionBracket_leibniz_right I P)
      ((isPoissonBracket_logCanonicalFractionBracket hP).skew)
      hP hB (isPosAtOne_initialClusterVars I k).ne_zero
      (fun a b ↦ logCanonicalFractionBracket_X_X I P a b) hPB i j

/-- `Theorem 3.1(i)` (`\label{thm:pmutation}`): the log-canonical Poisson bracket for `P` is
mutation compatible if and only if `P B` is a diagonal matrix. -/
theorem isMutationCompatible_logCanonicalFractionBracket_iff {I : Type*} [DecidableEq I]
    {P : I → I → ℚ} (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) :
    IsMutationCompatible (logCanonicalFractionBracket I P) (initialClusterVars I) hB ↔
      IsDiagonalRatMatrix (finiteColMul P hB) := by
  rw [isMutationCompatible_def, isDiagonalRatMatrix_def]
  exact ⟨fun h i k hik ↦ (isMutationCompatibleAt_logCanonicalFractionBracket_iff hP hB k).mp
      (h k) i hik,
    fun h k ↦ (isMutationCompatibleAt_logCanonicalFractionBracket_iff hP hB k).mpr
      fun i hik ↦ h i k hik⟩

/-- `Theorem 3.1(ii)` (`\label{equ:pmutation}`): whenever `P B` is diagonal, the mutated cluster
variables satisfy `{x'_i, x'_j} = P'_{ij} x'_i x'_j` with `P' = matrixPoissonMutation P hB k`. -/
theorem logCanonicalFractionBracket_mutated_eq_matrixPoissonMutation {I : Type*} [DecidableEq I]
    {P : I → I → ℚ} (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (hdiag : IsDiagonalRatMatrix (finiteColMul P hB))
    (k i j : I) :
    logCanonicalFractionBracket I P
        (lfClusterTupleMutation (initialClusterVars I) hB k i)
        (lfClusterTupleMutation (initialClusterVars I) hB k j) =
      algebraMap ℚ (FractionRing (MvPolynomial I ℚ)) (matrixPoissonMutation P hB k i j) *
        lfClusterTupleMutation (initialClusterVars I) hB k i *
        lfClusterTupleMutation (initialClusterVars I) hB k j :=
  bideriv_lfClusterTupleMutation_eq_matrixPoissonMutation
    (logCanonicalFractionBracket_leibniz_right I P)
    ((isPoissonBracket_logCanonicalFractionBracket hP).skew)
    hP hB (isPosAtOne_initialClusterVars I k).ne_zero
    (fun a b ↦ logCanonicalFractionBracket_X_X I P a b) (fun i hi ↦ hdiag i k hi) i j

/-- Transition matrix `E_+(B, k)` factorizing `P' = E_+^T P E_+` and `B' = E_+ B E_+^T`. -/
def ePlus {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k i j : I) : ℚ :=
  if i = k ∧ j = k then -1
  else if j = k then (((B i k)⁺ : ℤ) : ℚ)
  else if i = j then 1
  else 0

theorem ePlus_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k i j : I) :
    ePlus B k i j =
      if i = k ∧ j = k then -1
      else if j = k then (((B i k)⁺ : ℤ) : ℚ)
      else if i = j then 1
      else 0 := by rfl

theorem ePlus_apply_self_self {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I) :
    ePlus B k k k = -1 := by simp [ePlus_def]

theorem ePlus_apply_ne_self {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) {k i : I}
    (hi : i ≠ k) : ePlus B k i k = (((B i k)⁺ : ℤ) : ℚ) := by
  rw [ePlus_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h.1)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

theorem ePlus_apply_col_ne {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) {k i j : I}
    (hj : j ≠ k) : ePlus B k i j = if i = j then 1 else 0 := by
  rw [ePlus_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h.2)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]

private lemma sum_ePlus_mul {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) {k u : I}
    {s : Finset I} (hk : k ∈ s) (hu : u ∈ s) (f : I → ℚ) :
    ∑ l ∈ s, ePlus B k u l * f l =
      if u = k then -f k else f u + (((B u k)⁺ : ℤ) : ℚ) * f k := by
  by_cases huk : u = k
  · subst u
    rw [ite_eq_left rfl, Finset.sum_eq_single k]
    · rw [ePlus_apply_self_self]; ring
    · intro l _ hlk
      rw [ePlus_apply_col_ne B hlk, ite_eq_right (Ne.symm hlk), zero_mul]
    · intro hnk; exact False.elim (hnk hk)
  · rw [ite_eq_right huk, ← Finset.sum_erase_add s _ hk, Finset.sum_eq_single u]
    · rw [ePlus_apply_col_ne B huk, ite_eq_left rfl, one_mul, ePlus_apply_ne_self B huk]
    · intro l hl hlu
      rw [ePlus_apply_col_ne B (Finset.mem_erase.mp hl).1, ite_eq_right (Ne.symm hlu), zero_mul]
    · intro hnu; exact False.elim (hnu (Finset.mem_erase.mpr ⟨huk, hu⟩))

private lemma sum_ePlus_transpose_mul {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) {k u : I} {s : Finset I}
    (hk : k ∈ s) (hpos : hB.posColSupport k ⊆ s) (hu : u ∈ s) (f : I → ℚ) :
    ∑ a ∈ s, ePlus B k a u * f a =
      if u = k then -f k + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * f l else f u := by
  by_cases huk : u = k
  · subst u
    rw [ite_eq_left rfl, ← Finset.sum_erase_add s _ hk, add_comm]
    have hterm : ePlus B k k k * f k = -f k := by rw [ePlus_apply_self_self]; ring
    rw [hterm]
    congr 1
    rw [Finset.sum_congr rfl fun l hl ↦ by rw [ePlus_apply_ne_self B (Finset.mem_erase.mp hl).1]]
    refine (Finset.sum_subset (Finset.subset_erase.mpr ⟨hpos, hB.notMem_posColSupport_self k⟩)
      fun l _ hl ↦ ?_).symm.trans (Finset.sum_congr rfl fun l hl ↦ ?_)
    · rw [hB.mem_posColSupport, not_lt] at hl
      rw [posPart_eq_zero.mpr hl, Int.cast_zero, zero_mul]
    · rw [posPart_eq_self.mpr (le_of_lt ((hB.mem_posColSupport l k).mp hl))]
  · rw [ite_eq_right huk, Finset.sum_eq_single u]
    · rw [ePlus_apply_col_ne B huk, ite_eq_left rfl, one_mul]
    · intro a _ hau; rw [ePlus_apply_col_ne B huk, ite_eq_right hau, zero_mul]
    · intro hnu; exact False.elim (hnu hu)

theorem ePlus_mul_ePlus_eq_ite {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I)
    {s : Finset I} {i : I} (hi : i ∈ s) (hk : k ∈ s) (j : I) :
    ∑ l ∈ s, ePlus B k i l * ePlus B k l j = if i = j then 1 else 0 := by
  rw [sum_ePlus_mul B hk hi]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst i j; simp [ePlus_apply_self_self]
  · subst i
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hjk), ePlus_apply_col_ne B hjk,
      ite_eq_right (Ne.symm hjk), neg_zero]
  · subst j
    rw [ite_eq_right hik, ite_eq_right hik, ePlus_apply_ne_self B hik, ePlus_apply_self_self]
    ring
  · rw [ite_eq_right hik, ePlus_apply_col_ne B hjk, ePlus_apply_col_ne B hjk,
      ite_eq_right (Ne.symm hjk)]
    ring

theorem matrixPoissonMutation_eq_ePlus {I : Type*} [DecidableEq I] {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    {k : I} {s : Finset I} (hk : k ∈ s) (hpos : hB.posColSupport k ⊆ s)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    matrixPoissonMutation P hB k i j =
      ∑ a ∈ s, ∑ b ∈ s, ePlus B k a i * P a b * ePlus B k b j := by
  have hswap : (∑ a ∈ s, ∑ b ∈ s, ePlus B k a i * P a b * ePlus B k b j) =
      ∑ a ∈ s, ePlus B k a i * ∑ b ∈ s, P a b * ePlus B k b j :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst i j
    rw [matrixPoissonMutation_apply_same, hP.apply_self]
    have hskew_sum : ∀ f : I → ℚ, (∑ a ∈ s, f a * ∑ b ∈ s, P a b * f b) = 0 := fun f ↦ by
      have h1 : (∑ a ∈ s, f a * ∑ b ∈ s, P a b * f b) =
          -(∑ b ∈ s, f b * ∑ a ∈ s, P b a * f a) := by
        calc (∑ a ∈ s, f a * ∑ b ∈ s, P a b * f b)
            = ∑ a ∈ s, ∑ b ∈ s, f a * P a b * f b :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ b ∈ s, ∑ a ∈ s, f a * P a b * f b := Finset.sum_comm
          _ = ∑ b ∈ s, ∑ a ∈ s, -(f b * P b a * f a) :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
                rw [hP.apply a b]; ring
          _ = ∑ b ∈ s, -(∑ a ∈ s, f b * P b a * f a) :=
              Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_neg_distrib]
          _ = -(∑ b ∈ s, ∑ a ∈ s, f b * P b a * f a) := by rw [Finset.sum_neg_distrib]
          _ = -(∑ b ∈ s, f b * ∑ a ∈ s, P b a * f a) := by
              congr 1
              exact Finset.sum_congr rfl fun b _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      linarith
    exact (hskew_sum (fun a ↦ ePlus B k a k)).symm
  · have hinner : ∀ a : I, ∑ b ∈ s, P a b * ePlus B k b j = P a j := fun a ↦ by
      have heq : ∑ b ∈ s, P a b * ePlus B k b j = -(∑ b ∈ s, ePlus B k b j * P b a) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hP.apply a b]; ring
      rw [heq, sum_ePlus_transpose_mul hB hk hpos hj, ite_eq_right hjk, hP.apply j a, neg_neg]
    subst i
    simp_rw [hinner]
    rw [matrixPoissonMutation_apply_eq_ne P hB hjk,
      sum_ePlus_transpose_mul hB hk hpos hk, ite_eq_left rfl]
  · have hinner : ∀ a : I, ∑ b ∈ s, P a b * ePlus B k b k =
        -P a k + ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P a l := fun a ↦ by
      have heq : ∑ b ∈ s, P a b * ePlus B k b k = -(∑ b ∈ s, ePlus B k b k * P b a) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hP.apply a b]; ring
      rw [heq, sum_ePlus_transpose_mul hB hk hpos hk, ite_eq_left rfl,
        hP.apply a k, neg_add, neg_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [hP.apply l a]; ring
    subst j
    simp_rw [hinner]
    rw [matrixPoissonMutation_apply_ne_eq P hB hik, posColBracketCoeff_def,
      sum_ePlus_transpose_mul hB hk hpos hi, ite_eq_right hik]
  · have hinner : ∀ a : I, ∑ b ∈ s, P a b * ePlus B k b j = P a j := fun a ↦ by
      have heq : ∑ b ∈ s, P a b * ePlus B k b j = -(∑ b ∈ s, ePlus B k b j * P b a) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hP.apply a b]; ring
      rw [heq, sum_ePlus_transpose_mul hB hk hpos hj, ite_eq_right hjk, hP.apply j a, neg_neg]
    simp_rw [hinner]
    rw [matrixPoissonMutation_apply_ne_ne P hB hik hjk,
      sum_ePlus_transpose_mul hB hk hpos hi, ite_eq_right hik]

theorem skewMatrixMutation_eq_ePlus {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) {k : I} {s : Finset I} (hk : k ∈ s)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    (skewMatrixMutation B k i j : ℚ) =
      ∑ a ∈ s, ∑ b ∈ s, ePlus B k i a * (B a b : ℚ) * ePlus B k j b := by
  have hswap : (∑ a ∈ s, ∑ b ∈ s, ePlus B k i a * (B a b : ℚ) * ePlus B k j b) =
      ∑ b ∈ s, ePlus B k j b * ∑ a ∈ s, ePlus B k i a * (B a b : ℚ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  simp_rw [sum_ePlus_mul B hk hi]
  rw [sum_ePlus_mul B hk hj]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst i j; rw [skewMatrixMutation_apply_row]; simp [hB.apply_self]
  · subst i; rw [skewMatrixMutation_apply_row]; simp [hjk, hB.apply_self]
  · subst j; rw [skewMatrixMutation_apply_col]; simp [hik, hB.apply_self]
  · rw [skewMatrixMutation_apply_paper, ite_eq_right (fun h ↦ h.elim hik hjk)]
    simp only [hik, hjk, ite_false, hB.apply_self, Int.cast_zero, mul_zero, add_zero]
    have ha : (B i k : ℚ) = (((B i k)⁺ : ℤ) : ℚ) - (((B i k)⁻ : ℤ) : ℚ) := by
      exact_mod_cast (posPart_sub_negPart (B i k)).symm
    have hb : (B k j : ℚ) = (((B k j)⁺ : ℤ) : ℚ) - (((B k j)⁻ : ℤ) : ℚ) := by
      exact_mod_cast (posPart_sub_negPart (B k j)).symm
    have hjk_neg : (B j k)⁺ = (B k j)⁻ := by
      rw [(isSkewSymmetricMatrix_iff B).mp hB j k, posPart_neg]
    push_cast
    rw [hjk_neg, ha, hb]
    ring

/-- `P B = O` is preserved under single-step mutation `(P', B')` (`Theorem 3.2`). -/
theorem finiteColMul_matrixPoissonMutation_eq_zero {I : Type*} [DecidableEq I] {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    (hPB : ∀ i j : I, finiteColMul P hB i j = 0) (k i j : I) :
    finiteColMul (matrixPoissonMutation P hB k) (hB.skewMatrixMutation k) i j = 0 := by
  let s : Finset I := insert k (insert i (insert j (hB.colSupport j ∪ hB.colSupport k)))
  have hk : k ∈ s := Finset.mem_insert_self _ _
  have hi : i ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hj : j ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcol_j : hB.colSupport j ⊆ s := fun l hl ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)))
  have hcol_k : hB.colSupport k ⊆ s := fun l hl ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hl)))
  have hpos : hB.posColSupport k ⊆ s := fun l hl ↦
    hcol_k ((hB.mem_colSupport l k).mpr (ne_of_gt ((hB.mem_posColSupport l k).mp hl)))
  have hcol'_j : (hB.skewMatrixMutation k).colSupport j ⊆ s :=
    (hB.colSupport_skewMatrixMutation_subset k j).trans (Finset.union_subset hcol_j hcol_k)
  let u : I → ℚ := fun b ↦ ∑ a ∈ s, ePlus B k a i * P a b
  let v : I → ℚ := fun c ↦ ∑ d ∈ s, (B c d : ℚ) * ePlus B k j d
  have hP' : ∀ l ∈ s, matrixPoissonMutation P hB k i l = ∑ b ∈ s, u b * ePlus B k b l :=
    fun l hl ↦ by
      rw [matrixPoissonMutation_eq_ePlus hP hB hk hpos hi hl, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
  have hB' : ∀ l ∈ s, (skewMatrixMutation B k l j : ℚ) = ∑ c ∈ s, ePlus B k l c * v c :=
    fun l hl ↦ by
      rw [skewMatrixMutation_eq_ePlus hB.skew hk hl hj]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [finiteColMul_def, ← (hB.skewMatrixMutation k).sum_colSupport_eq_of_subset hcol'_j _
    (fun l hl ↦ by rw [hl, Int.cast_zero, mul_zero])]
  have hstep1 :
      (∑ l ∈ s, matrixPoissonMutation P hB k i l * (skewMatrixMutation B k l j : ℚ)) =
        ∑ l ∈ s, ∑ b ∈ s, ∑ c ∈ s, u b * v c * (ePlus B k b l * ePlus B k l c) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hP' l hl, hB' l hl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      (∑ b ∈ s, ∑ l ∈ s, ∑ c ∈ s, u b * v c * (ePlus B k b l * ePlus B k l c)) =
        ∑ b ∈ s, u b * v b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.sum_comm]
    have hinner :
        (∑ c ∈ s, ∑ l ∈ s, u b * v c * (ePlus B k b l * ePlus B k l c)) =
          ∑ c ∈ s, u b * v c * (if b = c then 1 else 0) :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [← Finset.mul_sum, ePlus_mul_ePlus_eq_ite B k hb hk c]
    rw [hinner]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hb, ite_true]
  rw [hstep2]
  have hstep3 : (∑ b ∈ s, u b * v b) =
      ∑ a ∈ s, ∑ d ∈ s, ePlus B k a i * ePlus B k j d * (∑ b ∈ s, P a b * (B b d : ℚ)) := by
    have h1 : (∑ b ∈ s, u b * v b) =
        ∑ b ∈ s, ∑ a ∈ s, ∑ d ∈ s, ePlus B k a i * ePlus B k j d * (P a b * (B b d : ℚ)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [u, v]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [← Finset.mul_sum]
  rw [hstep3]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  by_cases hdk : d = k
  · subst d
    rw [hB.sum_colSupport_eq_of_subset hcol_k _ (fun b hb ↦ by rw [hb, Int.cast_zero, mul_zero]),
      ← finiteColMul_def, hPB a k, mul_zero]
  · by_cases hdj : d = j
    · subst d
      rw [hB.sum_colSupport_eq_of_subset hcol_j _
        (fun b hb ↦ by rw [hb, Int.cast_zero, mul_zero]), ← finiteColMul_def, hPB a j, mul_zero]
    · rw [ePlus_apply_col_ne B hdk, ite_eq_right (Ne.symm hdj), mul_zero, zero_mul]

theorem matrixPoissonMutation_ne_zero {I : Type*} [DecidableEq I] {P : I → I → ℚ}
    (hP : IsSkewSymmetricRat P) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    (hPne : P ≠ 0) (k : I) : matrixPoissonMutation P hB k ≠ 0 := by
  intro hzero
  have hval : ∀ a b : I, matrixPoissonMutation P hB k a b = 0 :=
    fun a b ↦ congr_fun (congr_fun hzero a) b
  have hne : ∀ i j : I, i ≠ k → j ≠ k → P i j = 0 := fun i j hi hj ↦ by
    have h := hval i j; rwa [matrixPoissonMutation_apply_ne_ne P hB hi hj] at h
  have hcol : ∀ i : I, i ≠ k → P i k = 0 := fun i hi ↦ by
    have h := hval i k
    rw [matrixPoissonMutation_apply_ne_eq P hB hi, posColBracketCoeff_def] at h
    have hsum : ∑ l ∈ hB.posColSupport k, (B l k : ℚ) * P i l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [hne i l hi (fun heq ↦ hB.notMem_posColSupport_self k (heq ▸ hl)), mul_zero]
    rw [hsum, add_zero, neg_eq_zero] at h
    exact h
  have hP0 : P = 0 := by
    ext i j
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst i j; exact hP.apply_self k
    · subst i; rw [hP.apply k j, hcol j hjk, neg_zero]; rfl
    · subst j; exact hcol i hik
    · exact hne i j hik hjk
  exact hPne hP0

end MutationCompatibilityAndThm31

section PoissonAlongMutationAndThm32

/-- Iterated skew-symmetric matrix mutation along a finite word `w : List I`. -/
def skewMatrixMutateWord {I : Type*} [DecidableEq I] :
    Matrix I I ℤ → List I → Matrix I I ℤ
  | B, [] => B
  | B, k :: w => skewMatrixMutateWord (skewMatrixMutation B k) w

@[simp]
theorem skewMatrixMutateWord_nil {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    skewMatrixMutateWord B [] = B := by rfl

@[simp]
theorem skewMatrixMutateWord_cons {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I)
    (w : List I) :
    skewMatrixMutateWord B (k :: w) = skewMatrixMutateWord (skewMatrixMutation B k) w := by rfl

theorem skewMatrixMutateWord_singleton {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I) :
    skewMatrixMutateWord B [k] = skewMatrixMutation B k := by rfl

theorem skewMatrixMutateWord_append {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (w₁ w₂ : List I) :
    skewMatrixMutateWord B (w₁ ++ w₂) =
      skewMatrixMutateWord (skewMatrixMutateWord B w₁) w₂ := by
  induction w₁ generalizing B with
  | nil => rfl
  | cons k w₁ ih => simp [ih]

theorem skewMatrixMutateWord_concat {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (w : List I) (k : I) :
    skewMatrixMutateWord B (w ++ [k]) = skewMatrixMutation (skewMatrixMutateWord B w) k := by
  rw [skewMatrixMutateWord_append, skewMatrixMutateWord_singleton]

theorem IsLocallyFiniteSkewMatrix.skewMatrixMutateWord {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (w : List I) :
    IsLocallyFiniteSkewMatrix
      (_root_.Papers.arxiv_2404_02055.skewMatrixMutateWord B w) := by
  induction w generalizing B with
  | nil => exact hB
  | cons k w ih =>
    rw [_root_.Papers.arxiv_2404_02055.skewMatrixMutateWord_cons]
    exact ih (hB.skewMatrixMutation k)

@[simp]
theorem lfSeedMutateWord_B {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (w : List I) :
    (lfSeedMutateWord s hs w).B = skewMatrixMutateWord s.B w := by
  induction w generalizing s with
  | nil => rw [lfSeedMutateWord_nil, skewMatrixMutateWord_nil]
  | cons k w ih => rw [lfSeedMutateWord_cons, skewMatrixMutateWord_cons, ih, lfSeedMutate_B]

/-- Iterated mutation of the Poisson bracket matrix `P` along a finite word `w : List I`
(`Definition 3.8`). -/
noncomputable def mutatePoissonWord {I : Type*} [DecidableEq I] :
    (B : Matrix I I ℤ) → IsLocallyFiniteSkewMatrix B → (I → I → ℚ) → List I →
      I → I → ℚ
  | _, _, P, [] => P
  | B, hB, P, k :: w =>
      mutatePoissonWord (skewMatrixMutation B k) (hB.skewMatrixMutation k)
        (matrixPoissonMutation P hB k) w

@[simp]
theorem mutatePoissonWord_nil {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) (P : I → I → ℚ) :
    mutatePoissonWord B hB P [] = P := by rfl

@[simp]
theorem mutatePoissonWord_cons {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) (P : I → I → ℚ) (k : I) (w : List I) :
    mutatePoissonWord B hB P (k :: w) =
      mutatePoissonWord (skewMatrixMutation B k) (hB.skewMatrixMutation k)
        (matrixPoissonMutation P hB k) w := by rfl

theorem mutatePoissonWord_singleton {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) (P : I → I → ℚ) (k : I) :
    mutatePoissonWord B hB P [k] = matrixPoissonMutation P hB k := by rfl

theorem mutatePoissonWord_append {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) (P : I → I → ℚ) (w₁ w₂ : List I) :
    mutatePoissonWord B hB P (w₁ ++ w₂) =
      mutatePoissonWord (skewMatrixMutateWord B w₁) (hB.skewMatrixMutateWord w₁)
        (mutatePoissonWord B hB P w₁) w₂ := by
  induction w₁ generalizing B P with
  | nil => rfl
  | cons k w₁ ih =>
    simp only [List.cons_append, mutatePoissonWord_cons]
    have h := ih (skewMatrixMutation B k) (hB.skewMatrixMutation k)
      (matrixPoissonMutation P hB k)
    convert h using 2
    rw [skewMatrixMutateWord_cons]

theorem mutatePoissonWord_concat {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) (P : I → I → ℚ) (w : List I) (k : I) :
    mutatePoissonWord B hB P (w ++ [k]) =
      matrixPoissonMutation (mutatePoissonWord B hB P w) (hB.skewMatrixMutateWord w) k := by
  rw [mutatePoissonWord_append, mutatePoissonWord_singleton]

theorem isSkewSymmetricRat_mutatePoissonWord {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) {P : I → I → ℚ} (hP : IsSkewSymmetricRat P)
    (w : List I) : IsSkewSymmetricRat (mutatePoissonWord B hB P w) := by
  induction w generalizing B P with
  | nil => exact hP
  | cons k w ih =>
    rw [mutatePoissonWord_cons]
    exact ih (skewMatrixMutation B k) (hB.skewMatrixMutation k)
      (isSkewSymmetricRat_matrixPoissonMutation hP hB k)

theorem finiteColMul_mutatePoissonWord_eq_zero {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) {P : I → I → ℚ} (hP : IsSkewSymmetricRat P)
    (hPB : ∀ i j : I, finiteColMul P hB i j = 0) (w : List I) (i j : I) :
    finiteColMul (mutatePoissonWord B hB P w) (hB.skewMatrixMutateWord w) i j = 0 := by
  induction w generalizing B P with
  | nil => exact hPB i j
  | cons k w ih =>
    rw [mutatePoissonWord_cons]
    have h := ih (skewMatrixMutation B k) (hB.skewMatrixMutation k)
      (isSkewSymmetricRat_matrixPoissonMutation hP hB k)
      (finiteColMul_matrixPoissonMutation_eq_zero hP hB hPB k)
    convert h using 2
    rw [skewMatrixMutateWord_cons]

theorem mutatePoissonWord_ne_zero {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : IsLocallyFiniteSkewMatrix B) {P : I → I → ℚ} (hP : IsSkewSymmetricRat P)
    (hPne : P ≠ 0) (w : List I) : mutatePoissonWord B hB P w ≠ 0 := by
  induction w generalizing B P with
  | nil => exact hPne
  | cons k w ih =>
    rw [mutatePoissonWord_cons]
    exact ih (skewMatrixMutation B k) (hB.skewMatrixMutation k)
      (isSkewSymmetricRat_matrixPoissonMutation hP hB k)
      (matrixPoissonMutation_ne_zero hP hB hPne k)

/-- Existence of a compatible log-canonical Poisson structure along every finite mutation word
from `(initialClusterVars I, B₀)` with initial Poisson matrix `P₀` (`Definition 3.8`). -/
def HasPoissonStructureAlongMutation {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) (P₀ : I → I → ℚ) : Prop :=
  IsSkewSymmetricRat P₀ ∧
    ∀ w : List I,
      let hBw := hB₀.skewMatrixMutateWord w
      let Pw := mutatePoissonWord B₀ hB₀ P₀ w
      let xw := (lfSeedMutateWord (initialClusterSeed B₀)
        (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x
      IsSkewSymmetricRat Pw ∧
        IsDiagonalRatMatrix (finiteColMul Pw hBw) ∧
        IsMutationCompatible (logCanonicalFractionBracket I P₀) xw hBw ∧
        ∀ i j : I,
          logCanonicalFractionBracket I P₀ (xw i) (xw j) =
            algebraMap ℚ (FractionRing (MvPolynomial I ℚ)) (Pw i j) * xw i * xw j

theorem hasPoissonStructureAlongMutation_def {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) (P₀ : I → I → ℚ) :
    HasPoissonStructureAlongMutation hB₀ P₀ =
      (IsSkewSymmetricRat P₀ ∧
        ∀ w : List I,
          let hBw := hB₀.skewMatrixMutateWord w
          let Pw := mutatePoissonWord B₀ hB₀ P₀ w
          let xw := (lfSeedMutateWord (initialClusterSeed B₀)
            (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x
          IsSkewSymmetricRat Pw ∧
            IsDiagonalRatMatrix (finiteColMul Pw hBw) ∧
            IsMutationCompatible (logCanonicalFractionBracket I P₀) xw hBw ∧
            ∀ i j : I,
              logCanonicalFractionBracket I P₀ (xw i) (xw j) =
                algebraMap ℚ (FractionRing (MvPolynomial I ℚ)) (Pw i j) * xw i * xw j) := by rfl

/-- `M : I → I → ℚ` is a left inverse of a locally-finite skew-symmetric matrix `B` if
`M B = id_I`. -/
def IsLeftInverse {I : Type*} [DecidableEq I] (M : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) : Prop :=
  ∀ i k : I, finiteColMul M hB i k = if i = k then 1 else 0

theorem isLeftInverse_def {I : Type*} [DecidableEq I] (M : I → I → ℚ)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) :
    IsLeftInverse M hB = ∀ i k : I, finiteColMul M hB i k = if i = k then 1 else 0 := by rfl

/-- If `B` has a row-finite left inverse `M`, then `P B = O` forces `P = 0`. -/
theorem no_nontrivial_left_annihilator_of_isLeftInverse {I : Type*} [DecidableEq I]
    {M : I → I → ℚ} (hMfin : ∀ j : I, { r : I | M j r ≠ 0 }.Finite)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (hM : IsLeftInverse M hB)
    {P : I → I → ℚ} (hPB : ∀ i j : I, finiteColMul P hB i j = 0) : P = 0 := by
  ext i j
  let rowSupp : Finset I := (hMfin j).toFinset
  let L : Finset I := insert j (rowSupp.biUnion hB.colSupport)
  have hjL : j ∈ L := Finset.mem_insert_self _ _
  have hsubL : ∀ r ∈ rowSupp, hB.colSupport r ⊆ L := fun r hr l hl ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, hl⟩)
  have hzero : (∑ r ∈ rowSupp, M j r * finiteColMul P hB i r) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hPB i r, mul_zero]
  have hswap : (∑ r ∈ rowSupp, M j r * finiteColMul P hB i r) =
      ∑ l ∈ L, P i l * (∑ r ∈ rowSupp, M j r * (B l r : ℚ)) := by
    have h1 : (∑ r ∈ rowSupp, M j r * finiteColMul P hB i r) =
        ∑ r ∈ rowSupp, ∑ l ∈ L, M j r * (P i l * (B l r : ℚ)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [finiteColMul_def, ← hB.sum_colSupport_eq_of_subset (hsubL r hr) _
          (fun l hl ↦ by rw [hl, Int.cast_zero, mul_zero]), Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner : ∀ l ∈ L, (∑ r ∈ rowSupp, M j r * (B l r : ℚ)) = -(if j = l then 1 else 0) :=
    fun l _ ↦ by
      have hskew : (∑ r ∈ rowSupp, M j r * (B l r : ℚ)) =
          -(∑ r ∈ rowSupp, M j r * (B r l : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [(isSkewSymmetricMatrix_iff B).mp hB.skew l r]; push_cast; ring
      have hunion : (∑ r ∈ rowSupp, M j r * (B r l : ℚ)) =
          ∑ r ∈ rowSupp ∪ hB.colSupport l, M j r * (B r l : ℚ) :=
        Finset.sum_subset Finset.subset_union_left fun r _ hr ↦ by
          have hMr : M j r = 0 := by
            by_contra hne
            exact hr ((Set.Finite.mem_toFinset (hMfin j)).mpr hne)
          rw [hMr, zero_mul]
      have hcol : (∑ r ∈ rowSupp ∪ hB.colSupport l, M j r * (B r l : ℚ)) =
          finiteColMul M hB j l := by
        rw [finiteColMul_def]
        exact (Finset.sum_subset Finset.subset_union_right fun r _ hr ↦ by
          rw [hB.mem_colSupport, not_not] at hr
          rw [hr, Int.cast_zero, mul_zero]).symm
      rw [hskew, hunion, hcol, hM j l]
  rw [hswap] at hzero
  have hcalc : (∑ l ∈ L, P i l * (∑ r ∈ rowSupp, M j r * (B l r : ℚ))) = -P i j := by
    calc (∑ l ∈ L, P i l * (∑ r ∈ rowSupp, M j r * (B l r : ℚ)))
        = ∑ l ∈ L, P i l * (-(if j = l then 1 else 0)) :=
          Finset.sum_congr rfl fun l hl ↦ by rw [hinner l hl]
      _ = -(∑ l ∈ L, if j = l then P i l else 0) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = -P i j := by simp [hjL]
  rw [hcalc, neg_eq_zero] at hzero
  exact hzero

/-- If `B` has a nontrivial finitely-supported right kernel vector `v` on `s`, then `B` has no
left inverse `M : I → I → ℚ` whatsoever (even without row-finiteness on `M`). -/
theorem not_isLeftInverse_of_finite_kernel {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (s : Finset I) (v : I → ℚ)
    (hv_ker : ∀ l : I, ∑ r ∈ s, (B l r : ℚ) * v r = 0) {i₀ : I} (hi₀ : i₀ ∈ s)
    (hv_ne : v i₀ ≠ 0) (M : I → I → ℚ) : ¬ IsLeftInverse M hB := by
  intro hM
  have h1 : (∑ r ∈ s, finiteColMul M hB i₀ r * v r) = v i₀ := by
    have heq : (∑ r ∈ s, finiteColMul M hB i₀ r * v r) =
        ∑ r ∈ s, if i₀ = r then v r else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hM i₀ r]; split_ifs <;> ring
    rw [heq]; simp [hi₀]
  let L : Finset I := s.biUnion hB.colSupport
  have hsub : ∀ r ∈ s, hB.colSupport r ⊆ L := fun r hr l hl ↦
    Finset.mem_biUnion.mpr ⟨r, hr, hl⟩
  have h2 : (∑ r ∈ s, finiteColMul M hB i₀ r * v r) = 0 := by
    have heq : (∑ r ∈ s, finiteColMul M hB i₀ r * v r) =
        ∑ r ∈ s, ∑ l ∈ L, M i₀ l * ((B l r : ℚ) * v r) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [finiteColMul_def, ← hB.sum_colSupport_eq_of_subset (hsub r hr) _
          (fun l hl ↦ by rw [hl, Int.cast_zero, mul_zero]), Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.mul_sum, hv_ker l, mul_zero]
  exact hv_ne (h1.symm.trans h2)

/-- Existence of a Poisson structure along all finite mutations from `(B₀, P₀)` whenever `P₀` is
skew-symmetric and `P₀ B₀ = O` (`Theorem 3.2`). -/
theorem hasPoissonStructureAlongMutation_of_skew_mul_eq_zero {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) {P₀ : I → I → ℚ}
    (hP₀ : IsSkewSymmetricRat P₀) (hPB₀ : ∀ i j : I, finiteColMul P₀ hB₀ i j = 0) :
    HasPoissonStructureAlongMutation hB₀ P₀ := by
  refine ⟨hP₀, fun w ↦ ?_⟩
  have hPw := isSkewSymmetricRat_mutatePoissonWord B₀ hB₀ hP₀ w
  have hPBw := finiteColMul_mutatePoissonWord_eq_zero B₀ hB₀ hP₀ hPB₀ w
  have hdiag : IsDiagonalRatMatrix
      (finiteColMul (mutatePoissonWord B₀ hB₀ P₀ w) (hB₀.skewMatrixMutateWord w)) :=
    fun i j _ ↦ hPBw i j
  have hbr : ∀ i j : I,
      logCanonicalFractionBracket I P₀
          ((lfSeedMutateWord (initialClusterSeed B₀)
            (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x i)
          ((lfSeedMutateWord (initialClusterSeed B₀)
            (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x j) =
        algebraMap ℚ (FractionRing (MvPolynomial I ℚ))
            (mutatePoissonWord B₀ hB₀ P₀ w i j) *
          (lfSeedMutateWord (initialClusterSeed B₀)
            (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x i *
          (lfSeedMutateWord (initialClusterSeed B₀)
            (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x j := by
    suffices h : ∀ (u : List I) (s : TauCeti.ClusterSeed I (FractionRing (MvPolynomial I ℚ)))
        (hs : IsLocallyFiniteSkewMatrix s.B) (P : I → I → ℚ),
        IsSkewSymmetricRat P → (∀ a b : I, finiteColMul P hs a b = 0) →
        (∀ a : I, IsPosAtOne I (s.x a)) →
        (∀ a b : I, logCanonicalFractionBracket I P₀ (s.x a) (s.x b) =
          algebraMap ℚ (FractionRing (MvPolynomial I ℚ)) (P a b) * s.x a * s.x b) →
        ∀ a b : I, logCanonicalFractionBracket I P₀ ((lfSeedMutateWord s hs u).x a)
            ((lfSeedMutateWord s hs u).x b) =
          algebraMap ℚ (FractionRing (MvPolynomial I ℚ))
              (mutatePoissonWord s.B hs P u a b) *
            (lfSeedMutateWord s hs u).x a * (lfSeedMutateWord s hs u).x b by
      simpa only [initialClusterSeed_B, initialClusterSeed_x] using
        h w (initialClusterSeed B₀) (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) P₀
          hP₀ (fun a b ↦ by simpa only [initialClusterSeed_B] using hPB₀ a b)
          (fun a ↦ by rw [initialClusterSeed_x]; exact isPosAtOne_initialClusterVars I a)
          (fun a b ↦ by
            simpa only [initialClusterSeed_x] using logCanonicalFractionBracket_X_X I P₀ a b)
    intro u
    induction u with
    | nil =>
      intro s hs P _ _ _ hxy a b
      rw [lfSeedMutateWord_nil, mutatePoissonWord_nil]
      exact hxy a b
    | cons k u ih =>
      intro s hs P hP hPB hxpos hxy a b
      rw [lfSeedMutateWord_cons, mutatePoissonWord_cons]
      have hs' := isLocallyFiniteSkewMatrix_lfSeedMutate hs k
      have hP' := isSkewSymmetricRat_matrixPoissonMutation hP hs k
      have hPB' := finiteColMul_matrixPoissonMutation_eq_zero hP hs hPB k
      have hxpos' : ∀ a' : I, IsPosAtOne I ((lfSeedMutate s hs k).x a') := fun a' ↦ by
        rw [lfSeedMutate_x]; exact isPosAtOne_lfClusterTupleMutation hxpos hs k a'
      have hxy' : ∀ a' b' : I, logCanonicalFractionBracket I P₀ ((lfSeedMutate s hs k).x a')
            ((lfSeedMutate s hs k).x b') =
          algebraMap ℚ (FractionRing (MvPolynomial I ℚ)) (matrixPoissonMutation P hs k a' b') *
            (lfSeedMutate s hs k).x a' * (lfSeedMutate s hs k).x b' := fun a' b' ↦ by
        rw [lfSeedMutate_x]
        exact bideriv_lfClusterTupleMutation_eq_matrixPoissonMutation
          (logCanonicalFractionBracket_leibniz_right I P₀)
          ((isPoissonBracket_logCanonicalFractionBracket hP₀).skew)
          hP hs (hxpos k).ne_zero hxy (fun i _ ↦ hPB i k) a' b'
      have hih := ih (lfSeedMutate s hs k) hs' (matrixPoissonMutation P hs k) hP'
        (fun a' b' ↦ by simpa only [lfSeedMutate_B] using hPB' a' b') hxpos' hxy' a b
      simpa only [lfSeedMutate_B] using hih
  refine ⟨hPw, hdiag, ?_, hbr⟩
  intro k
  refine ⟨matrixPoissonMutation (mutatePoissonWord B₀ hB₀ P₀ w)
      (hB₀.skewMatrixMutateWord w) k, fun i j ↦ ?_⟩
  exact bideriv_lfClusterTupleMutation_eq_matrixPoissonMutation
    (logCanonicalFractionBracket_leibniz_right I P₀)
    ((isPoissonBracket_logCanonicalFractionBracket hP₀).skew)
    hPw (hB₀.skewMatrixMutateWord w)
    (initialClusterSeed_mutateWord_x_ne_zero hB₀ w k) hbr (fun i' _ ↦ hPBw i' k) i j

/-- `Theorem 3.2` (`\label{thm:pb0}`): a nontrivial skew-symmetric matrix `P₀` with `P₀ B₀ = O`
induces a nontrivial Poisson structure along all finite mutations, precludes any row-finite left
inverse of `B₀`, and preserves `P_w ≠ 0` and `P_w B_w = O` at every step. -/
theorem thm_poisson_along_mutation_of_mul_eq_zero {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) {P₀ : I → I → ℚ}
    (hP₀ : IsSkewSymmetricRat P₀) (hP₀ne : P₀ ≠ 0)
    (hPB₀ : ∀ i j : I, finiteColMul P₀ hB₀ i j = 0) :
    HasPoissonStructureAlongMutation hB₀ P₀ ∧
      (¬ ∃ M : I → I → ℚ, (∀ j : I, { r : I | M j r ≠ 0 }.Finite) ∧ IsLeftInverse M hB₀) ∧
      ∀ w : List I,
        mutatePoissonWord B₀ hB₀ P₀ w ≠ 0 ∧
        ∀ i j : I,
          finiteColMul (mutatePoissonWord B₀ hB₀ P₀ w) (hB₀.skewMatrixMutateWord w) i j = 0 := by
  refine ⟨hasPoissonStructureAlongMutation_of_skew_mul_eq_zero hB₀ hP₀ hPB₀, ?_, fun w ↦ ?_⟩
  · rintro ⟨M, hMfin, hM⟩
    exact hP₀ne (no_nontrivial_left_annihilator_of_isLeftInverse hMfin hB₀ hM hPB₀)
  · exact ⟨mutatePoissonWord_ne_zero B₀ hB₀ hP₀ hP₀ne w,
      finiteColMul_mutatePoissonWord_eq_zero B₀ hB₀ hP₀ hPB₀ w⟩

/-- Period-3 cyclic `3×3`-block skew-symmetric matrix on `ℤ` (`Theorem 3.2` infinite witness). -/
def threeBlockMatrix : Matrix ℤ ℤ ℤ := fun i j ↦
  if i / 3 = j / 3 then
    if (j - i) % 3 = 1 then 1 else if (j - i) % 3 = 2 then -1 else 0
  else 0

theorem threeBlockMatrix_def (i j : ℤ) :
    threeBlockMatrix i j =
      if i / 3 = j / 3 then
        if (j - i) % 3 = 1 then 1 else if (j - i) % 3 = 2 then -1 else 0
      else 0 := by rfl

theorem isLocallyFiniteSkewMatrix_threeBlockMatrix :
    IsLocallyFiniteSkewMatrix threeBlockMatrix := by
  rw [isLocallyFiniteSkewMatrix_iff, isSkewSymmetricMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [threeBlockMatrix_def]
    split_ifs <;> omega
  · refine ({3 * (j / 3), 3 * (j / 3) + 1, 3 * (j / 3) + 2} : Finset ℤ).finite_toSet.subset ?_
    intro i hi
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rw [threeBlockMatrix_def] at hi
    split_ifs at hi
    all_goals first | exact absurd rfl hi | omega

theorem threeBlockMatrix_ne_zero : threeBlockMatrix ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [threeBlockMatrix_def] at h01

theorem not_isLeftInverse_threeBlockMatrix (M : ℤ → ℤ → ℚ) :
    ¬ IsLeftInverse M isLocallyFiniteSkewMatrix_threeBlockMatrix := by
  refine not_isLeftInverse_of_finite_kernel isLocallyFiniteSkewMatrix_threeBlockMatrix
    {0, 1, 2} (fun _ ↦ 1) (fun l ↦ ?_) (i₀ := 0) (by simp) one_ne_zero M
  have hsum : (∑ r ∈ ({0, 1, 2} : Finset ℤ), (threeBlockMatrix l r : ℚ) * 1) =
      ((threeBlockMatrix l 0 + threeBlockMatrix l 1 + threeBlockMatrix l 2 : ℤ) : ℚ) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; ring
  rw [hsum]
  norm_cast
  simp only [threeBlockMatrix_def]
  have hd : l / 3 = 0 ∨ l / 3 ≠ 0 := eq_or_ne (l / 3) 0
  rcases hd with hl0 | hlne
  · have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hl with rfl | rfl | rfl <;> decide
  · have h0 : (0 : ℤ) / 3 = 0 := by decide
    have h1 : (1 : ℤ) / 3 = 0 := by decide
    have h2 : (2 : ℤ) / 3 = 0 := by decide
    simp [hlne, h0, h1, h2]

/-- Skew-symmetric rational matrix `P` satisfying `P * threeBlockMatrix = O`. -/
def threeBlockPoisson (i j : ℤ) : ℚ :=
  if i / 3 < j / 3 then 1 else if j / 3 < i / 3 then -1 else 0

theorem threeBlockPoisson_def (i j : ℤ) :
    threeBlockPoisson i j =
      if i / 3 < j / 3 then 1 else if j / 3 < i / 3 then -1 else 0 := by rfl

theorem isSkewSymmetricRat_threeBlockPoisson : IsSkewSymmetricRat threeBlockPoisson := by
  intro i j
  rw [threeBlockPoisson_def, threeBlockPoisson_def]
  split_ifs <;> linarith

theorem threeBlockPoisson_ne_zero : threeBlockPoisson ≠ 0 := by
  intro h
  have h03 := congr_fun (congr_fun h 0) 3
  simp [threeBlockPoisson_def] at h03

theorem finiteColMul_threeBlockPoisson_eq_zero (i k : ℤ) :
    finiteColMul threeBlockPoisson isLocallyFiniteSkewMatrix_threeBlockMatrix i k = 0 := by
  let q := k / 3
  let s : Finset ℤ := {3 * q, 3 * q + 1, 3 * q + 2}
  have hsub : isLocallyFiniteSkewMatrix_threeBlockMatrix.colSupport k ⊆ s := by
    intro l hl
    rw [IsLocallyFiniteSkewMatrix.mem_colSupport, threeBlockMatrix_def] at hl
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hl
    all_goals first | exact absurd rfl hl | omega
  rw [finiteColMul_def, ← isLocallyFiniteSkewMatrix_threeBlockMatrix.sum_colSupport_eq_of_subset
    hsub _ (fun l hl ↦ by rw [hl, Int.cast_zero, mul_zero])]
  have hconst : ∀ l ∈ s, threeBlockPoisson i l = threeBlockPoisson i k := fun l hl ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hl
    have hdiv : l / 3 = k / 3 := by rcases hl with rfl | rfl | rfl <;> omega
    simp only [threeBlockPoisson_def, hdiv]
  have hfact : (∑ l ∈ s, threeBlockPoisson i l * (threeBlockMatrix l k : ℚ)) =
      threeBlockPoisson i k * ∑ l ∈ s, (threeBlockMatrix l k : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hconst l hl]
  rw [hfact]
  have hcol0 : (∑ l ∈ s, (threeBlockMatrix l k : ℚ)) = 0 := by
    have h01 : (3 * q : ℤ) ∉ ({3 * q + 1, 3 * q + 2} : Finset ℤ) := by simp
    have h12 : (3 * q + 1 : ℤ) ∉ ({3 * q + 2} : Finset ℤ) := by simp
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    norm_cast
    simp only [threeBlockMatrix_def]
    have hd0 : (3 * q) / 3 = k / 3 := by omega
    have hd1 : (3 * q + 1) / 3 = k / 3 := by omega
    have hd2 : (3 * q + 2) / 3 = k / 3 := by omega
    simp only [hd0, hd1, hd2, ite_true]
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hq0 : k - 3 * q = k % 3 := by omega
    have hq1 : k - (3 * q + 1) = k % 3 - 1 := by omega
    have hq2 : k - (3 * q + 2) = k % 3 - 2 := by omega
    rw [hq0, hq1, hq2]
    rcases hr with h | h | h <;> rw [h] <;> decide
  rw [hcol0, mul_zero]

/-- Concrete infinite-index witness on `ℤ` satisfying all hypotheses and conclusions of
`Theorem 3.2`. -/
theorem hasPoissonStructureAlongMutation_threeBlock :
    HasPoissonStructureAlongMutation isLocallyFiniteSkewMatrix_threeBlockMatrix threeBlockPoisson ∧
      ∀ w : List ℤ,
        mutatePoissonWord threeBlockMatrix isLocallyFiniteSkewMatrix_threeBlockMatrix
          threeBlockPoisson w ≠ 0 :=
  ⟨hasPoissonStructureAlongMutation_of_skew_mul_eq_zero isLocallyFiniteSkewMatrix_threeBlockMatrix
      isSkewSymmetricRat_threeBlockPoisson finiteColMul_threeBlockPoisson_eq_zero,
    fun w ↦ mutatePoissonWord_ne_zero threeBlockMatrix isLocallyFiniteSkewMatrix_threeBlockMatrix
      isSkewSymmetricRat_threeBlockPoisson threeBlockPoisson_ne_zero w⟩

end PoissonAlongMutationAndThm32

end Papers.arxiv_2404_02055

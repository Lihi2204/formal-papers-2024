module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Papers.arxiv_2410_19161.Preorder

import Papers.arxiv_2410_19161.Duality
import Papers.arxiv_2410_19161.GeneralizedIndexZero
import Papers.arxiv_2410_19161.ModifiedBoundedness
import Papers.arxiv_2410_19161.UnboundedPaths

/-!
# Orthogonal Subalgebras, Nilpotent Characterizations, and Modifiers Equivalent to the Identity

This module formalizes Section 2.7, the Hadamard supremum theorem of Section 3.3, and Introduction
Theorems 1.4 and 1.7 of Falkowski and Lidgren (`arXiv:2410.19161v1`) under standard Lean axioms.

Given a non-unital orthogonal subalgebra `𝒯 ⊆ X →L[ℂ] X` on a complex Hilbert space `X` (where
`S * T = 0` for all `S, T ∈ 𝒯`), its common kernel `orthAlgImg 𝒯 = ⨅ S ∈ 𝒯, ker S` and orthogonal
complement `orthAlgKer 𝒯 = (orthAlgImg 𝒯)ᗮ` split `X` so that every `T ∈ 𝒯` is strictly upper
triangular (`blockOp 0 T₁₂ 0 0`) and satisfies `T = Z * T * C` for orthogonal projections `Z, C`
with `IsGenIndexZero Z` and `C ∈ frakCInv Z`. Specializing to `ℂ ∙ T` characterizes square-zero
operators `T ^ 2 = 0` as products `Z * A * C` (and `Z * T * C`), characterizes annihilator equality
`frakSCMod φ C Z = frakSC C Z` via injectivity of `φ` on square-zero operators, and proves the
unconditional finite-dimensional equivalence between `∀ Z, frakSCup (H ⊙ ·) Z = frakSIdCup Z`,
non-vanishing off-diagonal entries of `H`, and `ModEquiv (H ⊙ ·) id`.

## Main declarations

* `Papers.«arxiv-2410.19161».IsOrthogonalSubalgebra`,
  `Papers.«arxiv-2410.19161».orthAlgImg`, `Papers.«arxiv-2410.19161».orthAlgKer`,
  `Papers.«arxiv-2410.19161».orthAlgDecomp`,
  `Papers.«arxiv-2410.19161».orthAlg_blockOp_decomposition`,
  `Papers.«arxiv-2410.19161».exists_isGenIndexZero_mul_eq_self_of_isOrthogonalSubalgebra`:
  orthogonal subalgebras of `X →L[ℂ] X`, block decomposition, and universal projection pair
  `(Z, C)` with `IsGenIndexZero Z` and `C ∈ frakCInv Z`.
* `Papers.«arxiv-2410.19161».sq_eq_zero_iff_exists_isGenIndexZero_mul_self`,
  `Papers.«arxiv-2410.19161».sq_eq_zero_iff_exists_isGenIndexZero_mul`: characterization of
  square-zero bounded operators on Hilbert spaces as `Z * T * C` and `Z * A * C`.
* `Papers.«arxiv-2410.19161».forall_isGenIndexZero_frakSCMod_eq_of_frakSCup_eq`,
  `Papers.«arxiv-2410.19161».forall_isGenIndexZero_frakSCMod_eq_iff_sq_eq_zero_map_eq_zero`,
  `Papers.«arxiv-2410.19161».sq_eq_zero_map_eq_zero_of_forall_frakSCup_eq`: unconditional
  implications `(i) → (ii)` and `(ii) ↔ (iii)` (hence `(i) → (iii)`) relating `frakSCup φ =
  frakSIdCup`, `frakSCMod φ = frakSC`, and non-vanishing of `φ` on non-zero square-zero operators.
* `Papers.«arxiv-2410.19161».map_eq_zero_iff_of_modEquiv_id_of_sq_eq_zero`,
  `Papers.«arxiv-2410.19161».eq_zero_of_hadamard_eq_zero_of_sq_eq_zero`,
  `Papers.«arxiv-2410.19161».hadamardModOfBasis_frakSCup_eq_iff_offDiag_ne_zero`,
  `Papers.«arxiv-2410.19161».hadamardModOfBasis_offDiag_ne_zero_iff_modEquiv_id`,
  `Papers.«arxiv-2410.19161».hadamardModOfBasis_equiv_id_tfae`: unconditional Hadamard equivalence
  to `id` in any basis of `ℂ^n` and nilpotent Hadamard injectivity.
* `Papers.«arxiv-2410.19161».frakSCup_eq_frakSKer_of_mem_classJ`,
  `Papers.«arxiv-2410.19161».frakSCap_eq_scalar_of_mem_classJ_of_not_isUnit`,
  `Papers.«arxiv-2410.19161».hadamard_sup_classJ`,
  `Papers.«arxiv-2410.19161».intro_hadamard_cap_classification`,
  `Papers.«arxiv-2410.19161».intro_modifiers_equiv_id_summary`,
  `Papers.«arxiv-2410.19161».exists_nondegenerate_orthogonal_subalgebra_and_classJ`: local
  infimum/supremum classification for `classJ` and general non-vanishing off-diagonal Hadamard
  modifiers, Introduction summaries, and a non-degenerate `ℂ²` witness.

## Source correspondence

* Intro Theorem 1.4 (`conjugating-by-singular-operators-v11.tex`, lines 179–185):
  `intro_modifiers_equiv_id_summary`.
* Intro Theorem 1.7 (lines 206–209): `intro_hadamard_cap_classification`.
* `thm:hadamard-local-infimum-J-theorem` (`frakS_∪^φ(Z) = frakS_ker(Z)` clause, lines 1296–1301):
  `frakSCup_eq_frakSKer_of_mem_classJ`.
* Orthogonal algebra Definition & `prop:orthogonal-subalgebra-of-B(X)-decomposition`
  (lines 1463–1482): `IsOrthogonalSubalgebra`, `orthAlgImg`, `orthAlgKer`, `orthAlgDecomp`,
  `range_le_orthAlgImg_and_orthAlgImg_le_ker`, `orthAlg_blockOp_decomposition`,
  `orthAlg_starProjection_properties`,
  `exists_isGenIndexZero_mul_eq_self_of_isOrthogonalSubalgebra`.
* `lemma:2nd-order-nilpotents-are-ZAC` (lines 1484–1491): `sq_mul_cInv_eq_zero`,
  `sq_eq_zero_iff_exists_isGenIndexZero_mul_self`, `sq_eq_zero_iff_exists_isGenIndexZero_mul`.
* `thm:S_V^phi=S_V-implies-phi(2nd-ord-nilp)-nonzero` (lines 1493–1510):
  `forall_isGenIndexZero_frakSCMod_eq_of_frakSCup_eq`,
  `forall_isGenIndexZero_frakSCMod_eq_iff_sq_eq_zero_map_eq_zero`,
  `sq_eq_zero_map_eq_zero_of_forall_frakSCup_eq`.
* `corollary:hadamard-phis-equiv-to-id` & Remark (lines 1511–1536):
  `map_eq_zero_iff_of_modEquiv_id_of_sq_eq_zero`,
  `map_eq_zero_iff_of_modEquiv_id_of_sq_eq_zero_euclidean`,
  `eq_zero_of_hadamard_eq_zero_of_sq_eq_zero`,
  `hadamardModOfBasis_frakSCup_eq_iff_offDiag_ne_zero`,
  `hadamardModOfBasis_offDiag_ne_zero_iff_modEquiv_id`,
  `hadamardModOfBasis_frakSCup_eq_iff_modEquiv_id`, `hadamardModOfBasis_equiv_id_tfae`,
  `hadamardStdMod_frakSCup_eq_iff_offDiag_ne_zero`,
  `hadamardStdMod_offDiag_ne_zero_iff_modEquiv_id`.
* `thm:hadamard-sup-version-J-class` (lines 1778–1785):
  `frakSCap_eq_scalar_of_mem_classJ_of_not_isUnit`, `hadamard_sup_classJ`,
  `frakSCap_hadamardModOfBasis_eq_of_offDiag_ne_zero`.

## Formalization notes

* In `thm:S_V^phi=S_V-implies-phi(2nd-ord-nilp)-nonzero` (and the first sentence of Introduction
  Theorem 1.4), `(i) → (ii)` and `(ii) ↔ (iii)` hold unconditionally on any complex Hilbert space
  `X` and normed/Banach space `Y` (proved below), whereas `(ii) → (i)` quoted
  `prop:S_V^phi=S_V-iff-S_C^phi=S_C` (which depends on Conjecture 2.57) and fails when
  `dim_ℂ X ≥ 3` (witnessed on `ℂ³` in `Refutations.lean`; `(iii) → (i)` holds whenever
  `dim_ℂ (ker Z) ≤ 1` or `Z = 0`, in particular for all `Z` when `dim_ℂ X ≤ 2`, in
  `ModifiedBoundedness.lean`). By contrast, `corollary:hadamard-phis-equiv-to-id` (and the Hadamard
  clause of Introduction Theorem 1.4) holds unconditionally in every finite dimension `n : ℕ`.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### Orthogonal Subalgebras and Block Decomposition on Hilbert Spaces -/

section OrthogonalSubalgebras

/-- A non-unital `ℂ`-subalgebra `𝒯` of a non-unital semiring `R` is an *orthogonal subalgebra*
when `x * y = 0` for all `x, y ∈ 𝒯`. -/
def IsOrthogonalSubalgebra {R : Type*} [NonUnitalSemiring R] [Module ℂ R]
    (𝒯 : NonUnitalSubalgebra ℂ R) : Prop :=
  ∀ x ∈ 𝒯, ∀ y ∈ 𝒯, x * y = 0

/-- Definitional unfolding of `IsOrthogonalSubalgebra`. -/
theorem isOrthogonalSubalgebra_def {R : Type*} [NonUnitalSemiring R] [Module ℂ R]
    (𝒯 : NonUnitalSubalgebra ℂ R) :
    IsOrthogonalSubalgebra 𝒯 = (∀ x ∈ 𝒯, ∀ y ∈ 𝒯, x * y = 0) := by rfl

/-- Membership-wise characterization of `IsOrthogonalSubalgebra`. -/
@[simp, grind =]
theorem isOrthogonalSubalgebra_iff {R : Type*} [NonUnitalSemiring R] [Module ℂ R]
    (𝒯 : NonUnitalSubalgebra ℂ R) :
    IsOrthogonalSubalgebra 𝒯 ↔ ∀ x ∈ 𝒯, ∀ y ∈ 𝒯, x * y = 0 := by rfl

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Common-kernel subspace `im(𝒯) := ⨅ S ∈ 𝒯, ker S` associated to a non-unital subalgebra
`𝒯 ⊆ X →L[ℂ] X`. -/
def orthAlgImg (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) : Submodule ℂ X :=
  ⨅ S ∈ 𝒯, LinearMap.ker (S : X →ₗ[ℂ] X)

/-- Definitional unfolding of `orthAlgImg`. -/
theorem orthAlgImg_def (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :
    orthAlgImg 𝒯 = ⨅ S ∈ 𝒯, LinearMap.ker (S : X →ₗ[ℂ] X) := by rfl

/-- A vector `x : X` lies in `orthAlgImg 𝒯` if and only if `S x = 0` for every `S ∈ 𝒯`. -/
@[simp, grind =]
theorem mem_orthAlgImg_iff (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) (x : X) :
    x ∈ orthAlgImg 𝒯 ↔ ∀ S ∈ 𝒯, S x = 0 := by
  simp [orthAlgImg]

/-- `orthAlgImg 𝒯` is always a closed subspace of `X`. -/
theorem isClosed_orthAlgImg (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :
    IsClosed (orthAlgImg 𝒯 : Set X) := by
  rw [orthAlgImg_def, Submodule.coe_iInf]
  refine isClosed_iInter fun S ↦ ?_
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ ↦ ContinuousLinearMap.isClosed_ker S

/-- Orthogonal-complement subspace `ker(𝒯) := (orthAlgImg 𝒯)ᗮ` associated to `𝒯 ⊆ X →L[ℂ] X`. -/
def orthAlgKer (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) : Submodule ℂ X :=
  (orthAlgImg 𝒯)ᗮ

/-- Definitional unfolding of `orthAlgKer`. -/
theorem orthAlgKer_def (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :
    orthAlgKer 𝒯 = (orthAlgImg 𝒯)ᗮ := by rfl

/-- Membership in `orthAlgKer 𝒯` coincides with orthogonality to `orthAlgImg 𝒯`. -/
@[simp, grind =]
theorem mem_orthAlgKer_iff (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) (x : X) :
    x ∈ orthAlgKer 𝒯 ↔ x ∈ (orthAlgImg 𝒯)ᗮ := by rfl

/-- `orthAlgKer 𝒯` is always a closed subspace of `X`. -/
theorem isClosed_orthAlgKer (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :
    IsClosed (orthAlgKer 𝒯 : Set X) :=
  (orthAlgImg 𝒯).isClosed_orthogonal

/-- On a complete complex inner product space `X`, `orthAlgImg 𝒯` is complete. -/
instance instCompleteSpaceOrthAlgImg [CompleteSpace X]
    (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) : CompleteSpace (orthAlgImg 𝒯) :=
  (isClosed_orthAlgImg 𝒯).completeSpace_coe

/-- On a complete complex inner product space `X`, `orthAlgKer 𝒯` is complete. -/
instance instCompleteSpaceOrthAlgKer [CompleteSpace X]
    (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) : CompleteSpace (orthAlgKer 𝒯) :=
  (isClosed_orthAlgKer 𝒯).completeSpace_coe

/-- Orthogonal direct-sum decomposition `X ≃ₗᵢ[ℂ] WithLp 2 (orthAlgImg 𝒯 × orthAlgKer 𝒯)` of a
complex Hilbert space `X` associated to `𝒯 ⊆ X →L[ℂ] X`. -/
def orthAlgDecomp [CompleteSpace X] (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :
    X ≃ₗᵢ[ℂ] WithLp 2 (orthAlgImg 𝒯 × orthAlgKer 𝒯) :=
  (orthAlgImg 𝒯).orthogonalDecomposition

/-- Forward evaluation of `orthAlgDecomp 𝒯` into orthogonal projections onto `orthAlgImg 𝒯` and
`orthAlgKer 𝒯`. -/
@[simp]
theorem orthAlgDecomp_apply [CompleteSpace X] (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) (x : X) :
    orthAlgDecomp 𝒯 x =
      WithLp.toLp 2 ((orthAlgImg 𝒯).orthogonalProjectionOnto x,
        (orthAlgKer 𝒯).orthogonalProjectionOnto x) := by
  exact (orthAlgImg 𝒯).orthogonalDecomposition_apply x

/-- Inverse evaluation of `orthAlgDecomp 𝒯` as vector addition in `X`. -/
@[simp]
theorem orthAlgDecomp_symm_apply [CompleteSpace X] (𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X))
    (p : WithLp 2 (orthAlgImg 𝒯 × orthAlgKer 𝒯)) :
    (orthAlgDecomp 𝒯).symm p = (p.fst : X) + (p.snd : X) := by
  rfl

/-- For every element `T` of an orthogonal subalgebra `𝒯 ⊆ X →L[ℂ] X`,
`range T ≤ orthAlgImg 𝒯 ≤ ker T`. -/
theorem range_le_orthAlgImg_and_orthAlgImg_le_ker
    {𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} (h𝒯 : IsOrthogonalSubalgebra 𝒯)
    {T : X →L[ℂ] X} (hT : T ∈ 𝒯) :
    LinearMap.range (T : X →ₗ[ℂ] X) ≤ orthAlgImg 𝒯 ∧
      orthAlgImg 𝒯 ≤ LinearMap.ker (T : X →ₗ[ℂ] X) := by
  refine ⟨?_, fun x hx ↦ (mem_orthAlgImg_iff 𝒯 x).mp hx T hT⟩
  rintro _ ⟨x, rfl⟩
  rw [mem_orthAlgImg_iff]
  intro S hS
  have hST : S * T = 0 := h𝒯 S hS T hT
  exact DFunLike.congr_fun hST x

/-- Under `orthAlgDecomp 𝒯 : X ≃ₗᵢ[ℂ] WithLp 2 (orthAlgImg 𝒯 × orthAlgKer 𝒯)`, every operator
`T` in an orthogonal subalgebra `𝒯` on a complex Hilbert space `X` has strictly upper-triangular
block matrix `ContinuousLinearMap.blockOp 0 T₁₂ 0 0`. -/
theorem orthAlg_blockOp_decomposition [CompleteSpace X]
    {𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} (h𝒯 : IsOrthogonalSubalgebra 𝒯)
    {T : X →L[ℂ] X} (hT : T ∈ 𝒯) :
    ∃ T₁₂ : orthAlgKer 𝒯 →L[ℂ] orthAlgImg 𝒯,
      ((orthAlgDecomp 𝒯).toContinuousLinearEquiv :
          X →L[ℂ] WithLp 2 (orthAlgImg 𝒯 × orthAlgKer 𝒯)) ∘L
        T ∘L ((orthAlgDecomp 𝒯).symm.toContinuousLinearEquiv :
          WithLp 2 (orthAlgImg 𝒯 × orthAlgKer 𝒯) →L[ℂ] X) =
        ContinuousLinearMap.blockOp 0 T₁₂ 0 0 := by
  obtain ⟨hrange, hker⟩ := range_le_orthAlgImg_and_orthAlgImg_le_ker h𝒯 hT
  let T₁₂ : orthAlgKer 𝒯 →L[ℂ] orthAlgImg 𝒯 :=
    (T.comp (orthAlgKer 𝒯).subtypeL).codRestrict (orthAlgImg 𝒯) fun z ↦
      hrange (LinearMap.mem_range_self _ (z : X))
  refine ⟨T₁₂, ?_⟩
  apply ContinuousLinearMap.ext
  intro p
  have hTp₁ : T (p.fst : X) = 0 := hker p.fst.2
  have hTp₂_mem : T (p.snd : X) ∈ orthAlgImg 𝒯 :=
    hrange (LinearMap.mem_range_self _ (p.snd : X))
  have hTp_eq : T ((p.fst : X) + (p.snd : X)) = T (p.snd : X) := by
    rw [map_add, hTp₁, zero_add]
  have hproj1 :
      (orthAlgImg 𝒯).orthogonalProjectionOnto (T (p.snd : X)) = ⟨T (p.snd : X), hTp₂_mem⟩ :=
    (orthAlgImg 𝒯).orthogonalProjectionOnto_mem_subspace_eq_self ⟨T (p.snd : X), hTp₂_mem⟩
  have hproj2 :
      (orthAlgKer 𝒯).orthogonalProjectionOnto (T (p.snd : X)) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      ((orthAlgImg 𝒯).le_orthogonal_orthogonal hTp₂_mem)
  change orthAlgDecomp 𝒯 (T ((orthAlgDecomp 𝒯).symm p)) = ContinuousLinearMap.blockOp 0 T₁₂ 0 0 p
  rw [orthAlgDecomp_symm_apply, hTp_eq, orthAlgDecomp_apply, hproj1, hproj2,
    ContinuousLinearMap.blockOp_apply]
  simp [T₁₂]
  rfl

/-- For an orthogonal subalgebra `𝒯 ⊆ X →L[ℂ] X` on a complex Hilbert space `X`, the orthogonal
projections `Z := (orthAlgImg 𝒯).starProjection` and `C := (orthAlgKer 𝒯).starProjection` satisfy
`IsGenIndexZero Z`, `C ∈ frakCInv Z`, and `T = Z * T * C` for every `T ∈ 𝒯`. -/
theorem orthAlg_starProjection_properties [CompleteSpace X]
    {𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} (h𝒯 : IsOrthogonalSubalgebra 𝒯) :
    IsGenIndexZero (orthAlgImg 𝒯).starProjection ∧
      (orthAlgKer 𝒯).starProjection ∈ frakCInv (orthAlgImg 𝒯).starProjection ∧
      ∀ T ∈ 𝒯,
        T = (orthAlgImg 𝒯).starProjection * T * (orthAlgKer 𝒯).starProjection := by
  let Z : X →L[ℂ] X := (orthAlgImg 𝒯).starProjection
  let C : X →L[ℂ] X := (orthAlgKer 𝒯).starProjection
  have hC_prime : C ∈ frakCPrime Z := by
    rw [mem_frakCPrime_iff]
    refine ⟨?_, ?_⟩
    · change (orthAlgKer 𝒯).starProjection.range = (orthAlgImg 𝒯).starProjection.ker
      rw [Submodule.range_starProjection, Submodule.ker_starProjection, orthAlgKer_def]
    · change (orthAlgKer 𝒯).starProjection.ker = (orthAlgImg 𝒯).starProjection.range
      rw [Submodule.ker_starProjection, Submodule.range_starProjection, orthAlgKer_def,
        Submodule.orthogonal_orthogonal]
  have hZ : IsGenIndexZero Z :=
    (isGenIndexZero_iff_frakCPrime_nonempty Z).mpr ⟨C, hC_prime⟩
  have hC : C ∈ frakCInv Z := by
    rw [frakCInv_eq_frakCPrime hZ]
    exact hC_prime
  refine ⟨hZ, hC, fun T hT ↦ ?_⟩
  obtain ⟨hrange, hker⟩ := range_le_orthAlgImg_and_orthAlgImg_le_ker h𝒯 hT
  ext x
  have hCx : C x = x - Z x := by
    change (orthAlgImg 𝒯)ᗮ.starProjection x = x - (orthAlgImg 𝒯).starProjection x
    exact Submodule.starProjection_orthogonal_val x
  have hTZx : T (Z x) = 0 := hker ((orthAlgImg 𝒯).starProjection_apply_mem x)
  have hTCx : T (C x) = T x := by
    rw [hCx, map_sub, hTZx, sub_zero]
  have hTx_mem : T x ∈ orthAlgImg 𝒯 := hrange (LinearMap.mem_range_self _ x)
  change T x = Z (T (C x))
  rw [hTCx]
  exact (Submodule.starProjection_eq_self_iff.mpr hTx_mem).symm

/-- For every orthogonal subalgebra `𝒯 ⊆ X →L[ℂ] X` on a complex Hilbert space `X`, there exist
`Z : X →L[ℂ] X` of generalized index zero and `C ∈ frakCInv Z` such that `T = Z * T * C` for all
`T ∈ 𝒯`. -/
theorem exists_isGenIndexZero_mul_eq_self_of_isOrthogonalSubalgebra [CompleteSpace X]
    {𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} (h𝒯 : IsOrthogonalSubalgebra 𝒯) :
    ∃ Z : X →L[ℂ] X, IsGenIndexZero Z ∧
      ∃ C ∈ frakCInv Z, ∀ T ∈ 𝒯, T = Z * T * C := by
  obtain ⟨hZ, hC, hfac⟩ := orthAlg_starProjection_properties h𝒯
  exact ⟨(orthAlgImg 𝒯).starProjection, hZ, (orthAlgKer 𝒯).starProjection, hC, hfac⟩

end OrthogonalSubalgebras

/-! ### Square-Zero Operators and Modified Annihilator Equivalence -/

section NilpotentsAndModifiers

/-- In any normed `ℂ`-algebra `V`, if `c ∈ frakCInv z`, then `(z * a * c) ^ 2 = 0` for every
`a : V`. -/
theorem sq_mul_cInv_eq_zero {V : Type*} [NormedRing V] [NormedAlgebra ℂ V]
    {z c : V} (hc : c ∈ frakCInv z) (a : V) :
    (z * a * c) ^ 2 = 0 := by
  have hcz : c * z = 0 := (cInv_mul_and_mul_cInv_of_mem_frakCInv hc).1
  calc
    (z * a * c) ^ 2 = (z * a * c) * (z * a * c) := sq _
    _ = z * a * (c * z) * a * c := by simp only [mul_assoc]
    _ = 0 := by rw [hcz, mul_zero, zero_mul, zero_mul]

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- On a complex Hilbert space `X`, a bounded operator `T : X →L[ℂ] X` satisfies `T ^ 2 = 0` if
and only if `T = Z * T * C` for some `Z` of generalized index zero and `C ∈ frakCInv Z`. -/
theorem sq_eq_zero_iff_exists_isGenIndexZero_mul_self (T : X →L[ℂ] X) :
    T ^ 2 = 0 ↔
      ∃ Z : X →L[ℂ] X, IsGenIndexZero Z ∧ ∃ C ∈ frakCInv Z, T = Z * T * C := by
  constructor
  · intro hT2
    have hmul_zero : ∀ x ∈ Submodule.span ℂ ({T} : Set (X →L[ℂ] X)),
        ∀ y ∈ Submodule.span ℂ ({T} : Set (X →L[ℂ] X)), x * y = 0 := by
      intro x hx y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_mul_smul, ← sq, hT2, smul_zero]
    let 𝒯 : NonUnitalSubalgebra ℂ (X →L[ℂ] X) :=
      (Submodule.span ℂ ({T} : Set (X →L[ℂ] X))).toNonUnitalSubalgebra fun x y hx hy ↦ by
        rw [hmul_zero x hx y hy]
        exact zero_mem _
    have h𝒯 : IsOrthogonalSubalgebra 𝒯 := fun x hx y hy ↦ hmul_zero x hx y hy
    have hT_mem : T ∈ 𝒯 := Submodule.mem_span_singleton_self T
    obtain ⟨Z, hZ, C, hC, hfac⟩ := exists_isGenIndexZero_mul_eq_self_of_isOrthogonalSubalgebra h𝒯
    exact ⟨Z, hZ, C, hC, hfac T hT_mem⟩
  · rintro ⟨Z, _, C, hC, hfac⟩
    rw [hfac]
    exact sq_mul_cInv_eq_zero hC T

/-- On a complex Hilbert space `X`, `T ^ 2 = 0` if and only if `T = Z * A * C` for some `Z` of
generalized index zero, `C ∈ frakCInv Z`, and `A : X →L[ℂ] X`. -/
theorem sq_eq_zero_iff_exists_isGenIndexZero_mul (T : X →L[ℂ] X) :
    T ^ 2 = 0 ↔
      ∃ Z : X →L[ℂ] X, IsGenIndexZero Z ∧
        ∃ C ∈ frakCInv Z, ∃ A : X →L[ℂ] X, T = Z * A * C := by
  constructor
  · intro hT2
    obtain ⟨Z, hZ, C, hC, hfac⟩ :=
      (sq_eq_zero_iff_exists_isGenIndexZero_mul_self T).mp hT2
    exact ⟨Z, hZ, C, hC, T, hfac⟩
  · rintro ⟨Z, _, C, hC, A, rfl⟩
    exact sq_mul_cInv_eq_zero hC A

/-- Unconditional implication `(i) → (ii)`: if `frakSCup φ Z = frakSIdCup Z` for all generalized
index zero operators `Z : X →L[ℂ] X`, then `frakSCMod φ C Z = frakSC C Z` for all generalized index
zero `Z` and `C ∈ frakCInv Z`. -/
theorem forall_isGenIndexZero_frakSCMod_eq_of_frakSCup_eq (φ : (X →L[ℂ] X) →L[ℂ] Y)
    (hcup : ∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z) :
    ∀ Z : X →L[ℂ] X, IsGenIndexZero Z →
      ∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z := by
  intro Z hZ C hC
  refine Set.Subset.antisymm ?_ (frakSC_subset_frakSCMod φ C Z)
  calc
    frakSCMod φ C Z ⊆ frakSCup φ Z := frakSCMod_subset_frakSCup φ hC
    _ = frakSIdCup Z := hcup Z hZ
    _ = frakSC C Z := frakSIdCup_eq_frakSC_of_mem_frakCInv hC

/-- Unconditional equivalence `(ii) ↔ (iii)`: for any bounded linear map `φ : (X →L[ℂ] X) →L[ℂ] Y`,
`frakSCMod φ C Z = frakSC C Z` holds for all generalized index zero `Z` and `C ∈ frakCInv Z` if and
only if `φ T = 0 ↔ T = 0` for all square-zero operators `T : X →L[ℂ] X`. -/
theorem forall_isGenIndexZero_frakSCMod_eq_iff_sq_eq_zero_map_eq_zero
    (φ : (X →L[ℂ] X) →L[ℂ] Y) :
    (∀ Z : X →L[ℂ] X, IsGenIndexZero Z →
      ∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z) ↔
      (∀ T : X →L[ℂ] X, T ^ 2 = 0 → (φ T = 0 ↔ T = 0)) := by
  constructor
  · intro hmod T hT2
    refine ⟨fun hφT ↦ ?_, fun hT0 ↦ by rw [hT0, map_zero]⟩
    obtain ⟨Z, hZ, C, hC, hfac⟩ :=
      (sq_eq_zero_iff_exists_isGenIndexZero_mul_self T).mp hT2
    have hmem_mod : T ∈ frakSCMod φ C Z := by
      rw [mem_frakSCMod_iff, ← hfac]
      exact hφT
    have hmem_sc : T ∈ frakSC C Z := hmod Z hZ C hC ▸ hmem_mod
    rw [mem_frakSC_iff, ← hfac] at hmem_sc
    exact hmem_sc
  · intro hnil Z _ C hC
    ext A
    rw [mem_frakSCMod_iff, mem_frakSC_iff]
    exact hnil (Z * A * C) (sq_mul_cInv_eq_zero hC A)

/-- Unconditional implication `(i) → (iii)`: if `frakSCup φ Z = frakSIdCup Z` for all generalized
index zero `Z : X →L[ℂ] X`, then `φ T = 0 ↔ T = 0` for every square-zero operator `T`. -/
theorem sq_eq_zero_map_eq_zero_of_forall_frakSCup_eq (φ : (X →L[ℂ] X) →L[ℂ] Y)
    (hcup : ∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z)
    {T : X →L[ℂ] X} (hT2 : T ^ 2 = 0) :
    φ T = 0 ↔ T = 0 :=
  (forall_isGenIndexZero_frakSCMod_eq_iff_sq_eq_zero_map_eq_zero φ).mp
    (forall_isGenIndexZero_frakSCMod_eq_of_frakSCup_eq φ hcup) T hT2

/-- Every bounded linear map `φ : V →L[ℂ] W` from a normed `ℂ`-algebra `V` satisfies
`ModLe φ (.id ℂ V)`. -/
theorem modLe_id_right {V W : Type*} [NormedRing V] [NormedAlgebra ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : V →L[ℂ] W) :
    ModLe φ (.id ℂ V) := by
  simpa using modLe_comp_left (.id ℂ V) φ

/-- If `φ : (X →L[ℂ] X) →L[ℂ] Y` is `ModEquiv`-equivalent to `.id ℂ (X →L[ℂ] X)` and `T ^ 2 = 0`,
then `φ T = 0 ↔ T = 0`. -/
theorem map_eq_zero_iff_of_modEquiv_id_of_sq_eq_zero {φ : (X →L[ℂ] X) →L[ℂ] Y}
    (hφ : ModEquiv φ (.id ℂ (X →L[ℂ] X))) {T : X →L[ℂ] X} (hT2 : T ^ 2 = 0) :
    φ T = 0 ↔ T = 0 := by
  refine sq_eq_zero_map_eq_zero_of_forall_frakSCup_eq φ (fun Z _ ↦ ?_) hT2
  rw [frakSIdCup_def]
  exact ((frakSCap_and_frakSCup_eq_of_modEquiv hφ Z).2).symm

/-- Finite-dimensional specialization on `EuclideanSpace ℂ (Fin n)`: if `ModEquiv φ (.id ℂ _)` and
`T ^ 2 = 0`, then `φ T = 0 ↔ T = 0`. -/
theorem map_eq_zero_iff_of_modEquiv_id_of_sq_eq_zero_euclidean {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : ModEquiv φ (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))))
    {T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hT2 : T ^ 2 = 0) :
    φ T = 0 ↔ T = 0 :=
  map_eq_zero_iff_of_modEquiv_id_of_sq_eq_zero hφ hT2

end NilpotentsAndModifiers

/-! ### Unconditional Hadamard Equivalence to the Identity and `classJ` Supremum Classification -/

section HadamardEquivAndCap

/-- If all off-diagonal entries of `H : Matrix (Fin n) (Fin n) ℂ` are non-zero, then for every
square-zero matrix `M` (`M ^ 2 = 0`), `H ⊙ M = 0` implies `M = 0` (since `M` is diagonal and
nilpotent). -/
theorem eq_zero_of_hadamard_eq_zero_of_sq_eq_zero {n : ℕ}
    {H M : Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ i j : Fin n, i ≠ j → H i j ≠ 0) (hM2 : M ^ 2 = 0) (hHM : H ⊙ M = 0) :
    M = 0 := by
  have hoff : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
    intro i j hij
    have h0 : H i j * M i j = 0 := by
      simpa [Matrix.hadamard_apply] using congrFun (congrFun hHM i) j
    exact (mul_eq_zero.mp h0).resolve_left (hH i j hij)
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag0 : (M * M) i i = 0 := by
      rw [← sq, hM2]
      rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by rw [hoff i k hki.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hdiag0
    exact mul_self_eq_zero.mp hdiag0
  · exact hoff i j hij

/-- Operator form of nilpotent Hadamard injectivity: if all off-diagonal entries of `H` are
non-zero and `T ^ 2 = 0`, then `hadamardModOfBasis b H T = 0 ↔ T = 0`. -/
theorem hadamardModOfBasis_eq_zero_iff_of_sq_eq_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j : Fin n, i ≠ j → H i j ≠ 0)
    {T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hT2 : T ^ 2 = 0) :
    hadamardModOfBasis b H T = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hT0 ↦ by rw [hT0, map_zero]⟩
  let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b T.toLinearMap
  have hM2 : M ^ 2 = 0 := by
    rw [sq, ← LinearMap.toMatrix_mul, ← ContinuousLinearMap.toLinearMap_mul, ← sq, hT2,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hHM : H ⊙ M = 0 := by
    rw [← toMatrix_hadamardModOfBasis b H T, h0, ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hM0 : M = 0 := eq_zero_of_hadamard_eq_zero_of_sq_eq_zero hH hM2 hHM
  apply ContinuousLinearMap.coe_injective
  exact (LinearMap.toMatrix b b).injective (by simpa [M] using hM0)

private lemma offDiag_ne_zero_of_forall_frakSCup_eq {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {H : Matrix (Fin n) (Fin n) ℂ}
    (hcup : ∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      frakSCup (hadamardModOfBasis b H) Z = frakSIdCup Z) :
    ∀ i j : Fin n, i ≠ j → H i j ≠ 0 := by
  intro i j hij hHij
  let Emat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0
  have hEmat_sq : Emat * Emat = 0 := by
    ext r s
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Emat, Matrix.of_apply]
    by_cases hkj : k = j
    · subst hkj
      have hki : k ≠ i := hij.symm
      simp [hki]
    · simp [hkj]
  let Eop : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Matrix.toLin b b Emat).toContinuousLinearMap
  have htoMat_Eop : LinearMap.toMatrix b b Eop.toLinearMap = Emat := by
    simp [Eop]
  have hEop_sq : Eop ^ 2 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix b b).injective
    rw [sq, ContinuousLinearMap.toLinearMap_mul, LinearMap.toMatrix_mul, htoMat_Eop, hEmat_sq,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hEop_ne : Eop ≠ 0 := by
    intro h0
    have hentry : Emat i j = 0 := by
      rw [← htoMat_Eop, h0, ContinuousLinearMap.toLinearMap_zero, map_zero, Matrix.zero_apply]
    simp [Emat] at hentry
  have hφEop : hadamardModOfBasis b H Eop = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix b b).injective
    rw [toMatrix_hadamardModOfBasis, htoMat_Eop, ContinuousLinearMap.toLinearMap_zero, map_zero]
    ext r s
    simp only [Emat, Matrix.hadamard_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hrs : r = i ∧ s = j
    · rcases hrs with ⟨rfl, rfl⟩
      simp [hHij]
    · simp [hrs]
  have hiff := sq_eq_zero_map_eq_zero_of_forall_frakSCup_eq (hadamardModOfBasis b H)
    (fun Z _ ↦ hcup Z) hEop_sq
  exact hEop_ne (hiff.mp hφEop)

private lemma modEquiv_id_of_offDiag_ne_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j : Fin n, i ≠ j → H i j ≠ 0) :
    ModEquiv (hadamardModOfBasis b H)
      (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  let φ := hadamardModOfBasis b H
  let K : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = j then 0 else (H i j)⁻¹
  have hcomp : (hadamardModOfBasis b K).comp φ = hadamardModOfBasis b (offDiagOnesMatrix n) := by
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix b b).injective
    rw [ContinuousLinearMap.comp_apply, toMatrix_hadamardModOfBasis,
      toMatrix_hadamardModOfBasis, toMatrix_hadamardModOfBasis]
    ext i j
    simp only [K, Matrix.hadamard_apply, Matrix.of_apply, offDiagOnesMatrix_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, inv_mul_cancel_left₀ (hH i j hij)]
  have hle_J_φ : ModLe (hadamardModOfBasis b (offDiagOnesMatrix n)) φ := by
    rw [← hcomp]
    exact modLe_comp_left φ (hadamardModOfBasis b K)
  have hle_id_J :
      ModLe (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
        (hadamardModOfBasis b (offDiagOnesMatrix n)) :=
    ((modEquiv_iff _ _).mp (modEquiv_hadamardModOfBasis_offDiagOnes_id b)).2
  exact (modEquiv_iff _ _).mpr ⟨modLe_id φ, modLe_trans hle_id_J hle_J_φ⟩

/-- Unconditional Hadamard `frakSCup` characterization in any basis `b` of `ℂ^n`:
`∀ Z, frakSCup (hadamardModOfBasis b H) Z = frakSIdCup Z` if and only if all off-diagonal entries
of `H` are non-zero. -/
theorem hadamardModOfBasis_frakSCup_eq_iff_offDiag_ne_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      frakSCup (hadamardModOfBasis b H) Z = frakSIdCup Z) ↔
      ∀ i j : Fin n, i ≠ j → H i j ≠ 0 := by
  refine ⟨offDiag_ne_zero_of_forall_frakSCup_eq b, fun hH Z ↦ ?_⟩
  rw [frakSIdCup_def]
  exact ((frakSCap_and_frakSCup_eq_of_modEquiv (modEquiv_id_of_offDiag_ne_zero b hH) Z).2).symm

/-- Unconditional Hadamard `ModEquiv` characterization in any basis `b` of `ℂ^n`: all off-diagonal
entries of `H` are non-zero if and only if `ModEquiv (hadamardModOfBasis b H) (.id ℂ _)`. -/
theorem hadamardModOfBasis_offDiag_ne_zero_iff_modEquiv_id {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ i j : Fin n, i ≠ j → H i j ≠ 0) ↔
      ModEquiv (hadamardModOfBasis b H)
        (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  refine ⟨modEquiv_id_of_offDiag_ne_zero b, fun heq ↦ ?_⟩
  refine offDiag_ne_zero_of_forall_frakSCup_eq b fun Z ↦ ?_
  rw [frakSIdCup_def]
  exact ((frakSCap_and_frakSCup_eq_of_modEquiv heq Z).2).symm

/-- Equivalence between `∀ Z, frakSCup (hadamardModOfBasis b H) Z = frakSIdCup Z` and
`ModEquiv (hadamardModOfBasis b H) (.id ℂ _)`. -/
theorem hadamardModOfBasis_frakSCup_eq_iff_modEquiv_id {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      frakSCup (hadamardModOfBasis b H) Z = frakSIdCup Z) ↔
      ModEquiv (hadamardModOfBasis b H)
        (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
  (hadamardModOfBasis_frakSCup_eq_iff_offDiag_ne_zero b H).trans
    (hadamardModOfBasis_offDiag_ne_zero_iff_modEquiv_id b H)

/-- Three-way equivalence (`List.TFAE`) for Hadamard modifiers `hadamardModOfBasis b H` on
`End(ℂ^n)`: `(1)` `∀ Z, frakSCup φ Z = frakSIdCup Z`, `(2)` all off-diagonal entries of `H` are
non-zero, and `(3)` `ModEquiv φ (.id ℂ _)`. -/
theorem hadamardModOfBasis_equiv_id_tfae {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) :
    List.TFAE
      [∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
          frakSCup (hadamardModOfBasis b H) Z = frakSIdCup Z,
        ∀ i j : Fin n, i ≠ j → H i j ≠ 0,
        ModEquiv (hadamardModOfBasis b H)
          (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))] := by
  tfae_have 1 ↔ 2 := hadamardModOfBasis_frakSCup_eq_iff_offDiag_ne_zero b H
  tfae_have 2 ↔ 3 := hadamardModOfBasis_offDiag_ne_zero_iff_modEquiv_id b H
  tfae_finish

/-- Standard-basis specialization: `∀ Z, frakSCup (hadamardStdMod H) Z = frakSIdCup Z` if and only
if all off-diagonal entries of `H` are non-zero. -/
theorem hadamardStdMod_frakSCup_eq_iff_offDiag_ne_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      frakSCup (hadamardStdMod H) Z = frakSIdCup Z) ↔
      ∀ i j : Fin n, i ≠ j → H i j ≠ 0 := by
  rw [hadamardStdMod_def]
  exact hadamardModOfBasis_frakSCup_eq_iff_offDiag_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis H

/-- Standard-basis specialization: all off-diagonal entries of `H` are non-zero if and only if
`ModEquiv (hadamardStdMod H) (.id ℂ _)`. -/
theorem hadamardStdMod_offDiag_ne_zero_iff_modEquiv_id {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ i j : Fin n, i ≠ j → H i j ≠ 0) ↔
      ModEquiv (hadamardStdMod H)
        (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  rw [hadamardStdMod_def]
  exact hadamardModOfBasis_offDiag_ne_zero_iff_modEquiv_id
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis H

/-- Standard-basis specialization: `∀ Z, frakSCup (hadamardStdMod H) Z = frakSIdCup Z` if and only
if `ModEquiv (hadamardStdMod H) (.id ℂ _)`. -/
theorem hadamardStdMod_equiv_id_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      frakSCup (hadamardStdMod H) Z = frakSIdCup Z) ↔
      ModEquiv (hadamardStdMod H)
        (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
  (hadamardStdMod_frakSCup_eq_iff_offDiag_ne_zero H).trans
    (hadamardStdMod_offDiag_ne_zero_iff_modEquiv_id H)

/-- For every modifier `φ ∈ classJ n` and `Z : End(ℂ^n)`,
`frakSCup φ Z = frakSIdCup Z` and `frakSCup φ Z = frakSKer Z`. -/
theorem frakSCup_eq_frakSKer_of_mem_classJ {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : φ ∈ classJ n) (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCup φ Z = frakSIdCup Z ∧ frakSCup φ Z = frakSKer Z :=
  let h := frakSCup_eq_frakSIdCup_of_mem_classJ hφ Z
  ⟨h, h.trans (frakSIdCup_eq_frakSKer_euclidean Z)⟩

/-- For every modifier `φ ∈ classJ n` and singular operator `Z : End(ℂ^n)`,
`frakSCap φ Z = {c • 1 | c : ℂ}`. -/
theorem frakSCap_eq_scalar_of_mem_classJ_of_not_isUnit {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : φ ∈ classJ n)
    {Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hZ_sing : ¬ IsUnit Z) :
    frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1) := by
  rw [frakSCap_eq_frakSIdCap_of_mem_classJ hφ Z]
  exact frakSIdCap_eq_scalar_of_not_isUnit_finiteDimensional hZ_sing

/-- Combined `classJ` local supremum classification: for every `φ ∈ classJ n` and `Z : End(ℂ^n)`,
`frakSCap φ Z = frakSIdCap Z`, and when `Z` is singular, `frakSCap φ Z = {c • 1 | c : ℂ}`. -/
theorem hadamard_sup_classJ {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : φ ∈ classJ n) (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCap φ Z = frakSIdCap Z ∧
      (¬ IsUnit Z → frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1)) :=
  ⟨frakSCap_eq_frakSIdCap_of_mem_classJ hφ Z,
    frakSCap_eq_scalar_of_mem_classJ_of_not_isUnit hφ⟩

/-- General Hadamard local supremum classification in any basis `b` of `ℂ^n`: if all off-diagonal
entries of `J` are non-zero, then `frakSCap (hadamardModOfBasis b J) Z = frakSIdCap Z`, and for
singular `Z`, `frakSCap (hadamardModOfBasis b J) Z = {c • 1 | c : ℂ}`. -/
theorem frakSCap_hadamardModOfBasis_eq_of_offDiag_ne_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : ∀ i j : Fin n, i ≠ j → J i j ≠ 0)
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCap (hadamardModOfBasis b J) Z = frakSIdCap Z ∧
      (¬ IsUnit Z →
        frakSCap (hadamardModOfBasis b J) Z = Set.range (fun c : ℂ ↦ c • 1)) := by
  have heq : frakSCap (hadamardModOfBasis b J) Z = frakSIdCap Z := by
    rw [frakSIdCap_def]
    exact ((frakSCap_and_frakSCup_eq_of_modEquiv (modEquiv_id_of_offDiag_ne_zero b hJ) Z).1).symm
  refine ⟨heq, fun hZ_sing ↦ ?_⟩
  rw [heq]
  exact frakSIdCap_eq_scalar_of_not_isUnit_finiteDimensional hZ_sing

/-- Local supremum classification for standard-basis Hadamard multiplication `A ↦ J ⊙ A` by any
matrix `J` whose off-diagonal entries are all non-zero: `frakSCap (hadamardStdMod J) Z =
frakSIdCap Z`, and when `Z` is singular, `frakSCap (hadamardStdMod J) Z = {c • 1 | c : ℂ}`. -/
theorem intro_hadamard_cap_classification {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : ∀ i j : Fin n, i ≠ j → J i j ≠ 0)
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCap (hadamardStdMod J) Z = frakSIdCap Z ∧
      (¬ IsUnit Z → frakSCap (hadamardStdMod J) Z = Set.range (fun c : ℂ ↦ c • 1)) := by
  rw [hadamardStdMod_def]
  exact frakSCap_hadamardModOfBasis_eq_of_offDiag_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis hJ Z

/-- Summary of identity-equivalent modifiers: `(1)` on any complex Hilbert space `X` and Banach
space `Y`, if `frakSCup φ Z = frakSIdCup Z` for all generalized-index-zero `Z`, then `φ T ≠ 0` for
every non-zero square-zero operator `T`; `(2)` on `ℂ^n`, Hadamard multiplication `A ↦ H ⊙ A`
satisfies `∀ Z, frakSCup φ Z = frakSIdCup Z` if and only if all off-diagonal entries of `H` are
non-zero. -/
theorem intro_modifiers_equiv_id_summary :
    (∀ {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (φ : (X →L[ℂ] X) →L[ℂ] Y),
      (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z) →
      ∀ T : X →L[ℂ] X, T ≠ 0 → T ^ 2 = 0 → φ T ≠ 0) ∧
    (∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ),
      (∀ Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        frakSCup (hadamardStdMod H) Z = frakSIdCup Z) ↔
      ∀ i j : Fin n, i ≠ j → H i j ≠ 0) := by
  refine ⟨?_, fun H ↦ hadamardStdMod_frakSCup_eq_iff_offDiag_ne_zero H⟩
  intro _ _ _ _ _ _ _ _ φ hcup T hT_ne hT2 hφT
  exact hT_ne ((sq_eq_zero_map_eq_zero_of_forall_frakSCup_eq φ hcup hT2).mp hφT)

/-- Non-degenerate standing-hypothesis witness on `EuclideanSpace ℂ (Fin 2)`: there exist a
nontrivial orthogonal subalgebra `𝒯 ⊆ End(ℂ²)` containing a nonzero square-zero operator `T` and
a nontrivial modifier `φ ∈ classJ 2` (`φ ≠ 0` and `φ ≠ 1`). -/
theorem exists_nondegenerate_orthogonal_subalgebra_and_classJ :
    ∃ (𝒯 : NonUnitalSubalgebra ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      IsOrthogonalSubalgebra 𝒯 ∧ (∃ T ∈ 𝒯, T ≠ 0 ∧ T ^ 2 = 0) ∧
      φ ∈ classJ 2 ∧ φ ≠ 0 ∧ φ ≠ 1 := by
  let E := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let Emat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r s ↦ if r = 0 ∧ s = 1 then 1 else 0
  have hEmat_sq : Emat * Emat = 0 := by
    ext r s
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Emat, Matrix.of_apply]
    by_cases hk1 : k = 1
    · subst hk1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [hne]
    · simp [hk1]
  let T : E := (Matrix.toLin b₂ b₂ Emat).toContinuousLinearMap
  have htoMat_T : LinearMap.toMatrix b₂ b₂ T.toLinearMap = Emat := by simp [T]
  have hT_sq : T ^ 2 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix b₂ b₂).injective
    rw [sq, ContinuousLinearMap.toLinearMap_mul, LinearMap.toMatrix_mul, htoMat_T, hEmat_sq,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hT_ne : T ≠ 0 := by
    intro h0
    have hentry : Emat 0 1 = 0 := by
      rw [← htoMat_T, h0, ContinuousLinearMap.toLinearMap_zero, map_zero, Matrix.zero_apply]
    simp [Emat] at hentry
  have hmul_zero : ∀ x ∈ Submodule.span ℂ ({T} : Set E),
      ∀ y ∈ Submodule.span ℂ ({T} : Set E), x * y = 0 := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_smul, ← sq, hT_sq, smul_zero]
  let 𝒯 : NonUnitalSubalgebra ℂ E :=
    (Submodule.span ℂ ({T} : Set E)).toNonUnitalSubalgebra fun x y hx hy ↦ by
      rw [hmul_zero x hx y hy]
      exact zero_mem _
  have h𝒯 : IsOrthogonalSubalgebra 𝒯 := fun x hx y hy ↦ hmul_zero x hx y hy
  have hT_mem : T ∈ 𝒯 := Submodule.mem_span_singleton_self T
  let φ : E →L[ℂ] E := hadamardStdMod (offDiagOnesMatrix 2)
  have hφ_mem : φ ∈ classJ 2 := hadamardStdMod_offDiagOnes_mem_classJ 2
  have hφ_ne_zero : φ ≠ 0 := by
    intro h0
    have hmat : LinearMap.toMatrix b₂ b₂ (φ T).toLinearMap = 0 := by rw [h0]; simp
    rw [show φ = hadamardStdMod (offDiagOnesMatrix 2) from rfl, hadamardStdMod_def,
      toMatrix_hadamardModOfBasis, htoMat_T] at hmat
    have h01 := congrFun (congrFun hmat 0) 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp [Matrix.hadamard_apply, offDiagOnesMatrix_apply, Emat, hne] at h01
  have hφ_ne_one : φ ≠ 1 := by
    intro h1
    have hmat : LinearMap.toMatrix b₂ b₂ (φ (1 : E)).toLinearMap =
        LinearMap.toMatrix b₂ b₂ (1 : E).toLinearMap := by
      rw [h1]; rfl
    rw [show φ = hadamardStdMod (offDiagOnesMatrix 2) from rfl, hadamardStdMod_def,
      toMatrix_hadamardModOfBasis, ContinuousLinearMap.toLinearMap_one,
      LinearMap.toMatrix_one] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    simp [Matrix.hadamard_apply, offDiagOnesMatrix_apply] at h00
  exact ⟨𝒯, φ, h𝒯, ⟨T, hT_mem, hT_ne, hT_sq⟩, hφ_mem, hφ_ne_zero, hφ_ne_one⟩

end HadamardEquivAndCap

end

end Papers.arxiv_2410_19161

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_10489.ComplexLyapunov
public import Papers.arxiv_2402_10489.ControllabilityEquivalence

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Resolvent Gramian Sum Positivity and Invertibility via Lagrange Interpolation

This module formalizes the resolvent block matrix, resolvent Gramian sum, full-generality Lagrange
interpolation rank equivalence, and invertibility lemma from Section 2 of Ionut Munteanu, *A simple
pole-shifting gain matrix $K$ which avoids solving Lyapunov equations* (`arXiv:2402.10489`):

1. **Resolvent block matrices and Gramian sums**: `resolventColumnBlock`, `gramResolventBlock`,
   `gramResolventSum`, positive semidefiniteness, quadratic-form identity, and kernel equivalence.
2. **Lagrange interpolation rank bridge**: for any $K \ge |n|$ and injective
   $\gamma : \mathrm{Fin}\,K \to \mathbb{C}$ with $A + \gamma_k I$ invertible, the column space of
   `resolventColumnBlock A B γ` equals `Matrix.controllabilitySubspace A B`, yielding
   `posDef_gramResolventSum_iff`, `posDef_gramResolventSum`, `isUnit_gramResolventSum`, and the
   paper-exact Lemma `\label{l}` (`lemma_resolvent_sum_posDef`, `lemma_resolvent_sum_isUnit`).
3. **Existence of admissible shifts**: `exists_strictMono_pos_isUnit_add_smul`, constructing
   $0 < \gamma_1 < \dots < \gamma_K$ making every $A + \gamma_k I$ invertible.

## Main declarations

- `Papers.arxiv_2402_10489.resolventColumnBlock`,
  `Papers.arxiv_2402_10489.gramResolventBlock`,
  `Papers.arxiv_2402_10489.gramResolventSum`,
  `Papers.arxiv_2402_10489.posSemidef_gramResolventBlock`,
  `Papers.arxiv_2402_10489.posSemidef_gramResolventSum`,
  `Papers.arxiv_2402_10489.re_dotProduct_gramResolventSum_mulVec`,
  `Papers.arxiv_2402_10489.gramResolventSum_mulVec_eq_zero_iff`.
- `Papers.arxiv_2402_10489.range_resolventColumnBlock_eq_controllabilitySubspace`,
  `Papers.arxiv_2402_10489.rank_resolventColumnBlock_eq_controllabilityRank`,
  `Papers.arxiv_2402_10489.posDef_gramResolventSum_iff`,
  `Papers.arxiv_2402_10489.posDef_gramResolventSum`,
  `Papers.arxiv_2402_10489.isUnit_gramResolventSum`,
  `Papers.arxiv_2402_10489.lemma_resolvent_sum_posDef`,
  `Papers.arxiv_2402_10489.lemma_resolvent_sum_isUnit`.
- `Papers.arxiv_2402_10489.exists_strictMono_pos_isUnit_add_smul`.

## Source correspondence

Corresponds to `main.tex`, Section 2, Lemma `\label{l}` (lines
207–209), lines 188–189 and 197 (positivity of $B_k$ and $C$), lines 213–222 (kernel and row
linear-combination step), and the existence of sufficiently large positive shifts $\gamma_k$
stated in Theorem `\label{t}` (line 183) and Lemma `\label{l}` (line 208).

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2402_10489

/-! ### 1. Resolvent Column Blocks and Gramian Sums -/

section ResolventDefinitions

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Horizontal block matrix `[(A + γ 0 • 1)⁻¹ * B | ... | (A + γ (K - 1) • 1)⁻¹ * B]` of size
`n × (Fin K × m)`. -/
noncomputable def resolventColumnBlock (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℂ) : Matrix n (Fin K × m) ℂ :=
  Matrix.of fun i p ↦ ((A + γ p.1 • (1 : Matrix n n ℂ))⁻¹ * B) i p.2

/-- Definitional expansion of `resolventColumnBlock`. -/
theorem resolventColumnBlock_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ} (γ : Fin K → ℂ) :
    resolventColumnBlock A B γ =
      Matrix.of fun i p ↦ ((A + γ p.1 • (1 : Matrix n n ℂ))⁻¹ * B) i p.2 := by rfl

@[simp, grind =]
theorem resolventColumnBlock_apply (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ} (γ : Fin K → ℂ)
    (i : n) (p : Fin K × m) :
    resolventColumnBlock A B γ i p = ((A + γ p.1 • (1 : Matrix n n ℂ))⁻¹ * B) i p.2 := by rfl

private lemma conjTranspose_nonsing_inv_add_smul (A : Matrix n n ℂ) (γ : ℂ) :
    ((A + γ • (1 : Matrix n n ℂ))⁻¹)ᴴ = (Aᴴ + star γ • (1 : Matrix n n ℂ))⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]

private lemma resolventColumnBlock_conjTranspose_mulVec (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {K : ℕ} (γ : Fin K → ℂ) (z : n → ℂ) (k : Fin K) (j : m) :
    ((resolventColumnBlock A B γ)ᴴ *ᵥ z) (k, j) =
      (Bᴴ *ᵥ ((Aᴴ + star (γ k) • (1 : Matrix n n ℂ))⁻¹ *ᵥ z)) j := by
  have hcol : ((resolventColumnBlock A B γ)ᴴ *ᵥ z) (k, j) =
      (((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B)ᴴ *ᵥ z) j := by
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, resolventColumnBlock_apply]
  rw [hcol, Matrix.conjTranspose_mul, conjTranspose_nonsing_inv_add_smul, Matrix.mulVec_mulVec]

variable [Fintype m]

/-- Single resolvent Gramian summand
`(A + γ • 1)⁻¹ * B * Bᴴ * (Aᴴ + star γ • 1)⁻¹`. -/
noncomputable def gramResolventBlock (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : ℂ) :
    Matrix n n ℂ :=
  (A + γ • (1 : Matrix n n ℂ))⁻¹ * B * Bᴴ * (Aᴴ + star γ • (1 : Matrix n n ℂ))⁻¹

/-- Definitional expansion of `gramResolventBlock`. -/
theorem gramResolventBlock_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : ℂ) :
    gramResolventBlock A B γ =
      (A + γ • (1 : Matrix n n ℂ))⁻¹ * B * Bᴴ * (Aᴴ + star γ • (1 : Matrix n n ℂ))⁻¹ := by rfl

/-- Sum of resolvent Gramian blocks `∑ k, gramResolventBlock A B (γ k)`. -/
noncomputable def gramResolventSum (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℂ) : Matrix n n ℂ :=
  ∑ k : Fin K, gramResolventBlock A B (γ k)

/-- Definitional expansion of `gramResolventSum`. -/
theorem gramResolventSum_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ} (γ : Fin K → ℂ) :
    gramResolventSum A B γ = ∑ k : Fin K, gramResolventBlock A B (γ k) := by rfl

/-- Factorization of `gramResolventBlock A B γ` as `X * Xᴴ` with `X = (A + γ • 1)⁻¹ * B`. -/
theorem gramResolventBlock_eq_mul_conjTranspose (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : ℂ) :
    gramResolventBlock A B γ =
      ((A + γ • (1 : Matrix n n ℂ))⁻¹ * B) * ((A + γ • (1 : Matrix n n ℂ))⁻¹ * B)ᴴ := by
  rw [gramResolventBlock_def, Matrix.conjTranspose_mul, conjTranspose_nonsing_inv_add_smul]
  simp only [Matrix.mul_assoc]

/-- Each summand `gramResolventBlock A B γ` is positive semidefinite. -/
theorem posSemidef_gramResolventBlock (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : ℂ) :
    (gramResolventBlock A B γ).PosSemidef := by
  rw [gramResolventBlock_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- `gramResolventSum A B γ` is positive semidefinite. -/
theorem posSemidef_gramResolventSum (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℂ) :
    (gramResolventSum A B γ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ posSemidef_gramResolventBlock A B (γ k)

/-- Quadratic-form identity for `gramResolventSum`:
`(star z ⬝ᵥ (gramResolventSum A B γ *ᵥ z)).re = ∑ k, ‖Bᴴ *ᵥ (Aᴴ + star (γ k) • 1)⁻¹ *ᵥ z‖₂²`. -/
theorem re_dotProduct_gramResolventSum_mulVec (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℂ) (z : n → ℂ) :
    (star z ⬝ᵥ (gramResolventSum A B γ *ᵥ z)).re =
      ∑ k : Fin K,
        euclideanNormSq (Bᴴ *ᵥ ((Aᴴ + star (γ k) • (1 : Matrix n n ℂ))⁻¹ *ᵥ z)) := by
  rw [gramResolventSum_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gramResolventBlock_eq_mul_conjTranspose]
  set X : Matrix n m ℂ := (A + γ k • (1 : Matrix n n ℂ))⁻¹ * B
  set w : m → ℂ := Xᴴ *ᵥ z
  have hw : w = Bᴴ *ᵥ ((Aᴴ + star (γ k) • (1 : Matrix n n ℂ))⁻¹ *ᵥ z) := by
    dsimp [w, X]
    rw [Matrix.conjTranspose_mul, conjTranspose_nonsing_inv_add_smul, Matrix.mulVec_mulVec]
    rfl
  have hstar : star w = star z ᵥ* X := by
    dsimp [w]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar, ← euclideanNormSq_eq_re_dotProduct,
    hw]

/-- Kernel characterization of `gramResolventSum A B γ`: `C *ᵥ z = 0` if and only if
`(resolventColumnBlock A B γ)ᴴ *ᵥ z = 0`. -/
theorem gramResolventSum_mulVec_eq_zero_iff (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℂ) (z : n → ℂ) :
    gramResolventSum A B γ *ᵥ z = 0 ↔ (resolventColumnBlock A B γ)ᴴ *ᵥ z = 0 := by
  have hpsd := posSemidef_gramResolventSum A B γ
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  constructor
  · intro hz
    have hre : (star z ⬝ᵥ (gramResolventSum A B γ *ᵥ z)).re = 0 := by rw [hz, Complex.zero_re]
    rw [re_dotProduct_gramResolventSum_mulVec,
      Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ euclideanNormSq_nonneg _] at hre
    ext ⟨k, j⟩
    have hk := (euclideanNormSq_eq_zero_iff _).mp (hre k (Finset.mem_univ _))
    rw [resolventColumnBlock_conjTranspose_mulVec]
    exact congrFun hk j
  · intro hz
    have hre : (star z ⬝ᵥ (gramResolventSum A B γ *ᵥ z)).re = 0 := by
      rw [re_dotProduct_gramResolventSum_mulVec]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [euclideanNormSq_eq_zero_iff]
      ext j
      rw [← resolventColumnBlock_conjTranspose_mulVec]
      exact congrFun hz (k, j)
    have him : (star z ⬝ᵥ (gramResolventSum A B γ *ᵥ z)).im = 0 :=
      hpsd.isHermitian.im_star_dotProduct_mulVec_self z
    exact Complex.ext hre him

end ResolventDefinitions

/-! ### 2. Lagrange Interpolation Rank Bridge and Resolvent Invertibility -/

section LagrangeBridge

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma resolvent_mulVec_mem_reachableSubmodule (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {γ : ℂ} (hunit : IsUnit (A + γ • (1 : Matrix n n ℂ))) (u : m → ℂ) :
    ((A + γ • (1 : Matrix n n ℂ))⁻¹ * B) *ᵥ u ∈ Matrix.reachableSubmodule A B := by
  let U : Submodule ℂ (n → ℂ) := Matrix.reachableSubmodule A B
  let T : Module.End ℂ (n → ℂ) := (A + γ • (1 : Matrix n n ℂ)).mulVecLin
  have hT_mem : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    change (A + γ • (1 : Matrix n n ℂ)) *ᵥ x ∈ U
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact U.add_mem (Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨x, hx, rfl⟩)
      (U.smul_mem γ hx)
  let TU : Module.End ℂ U := T.restrict hT_mem
  have hT_inj : Function.Injective T := Matrix.mulVec_injective_of_isUnit hunit
  have hTU_inj : Function.Injective TU := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦
    Subtype.ext (hT_inj (congrArg Subtype.val hxy))
  have hTU_surj : Function.Surjective TU :=
    LinearMap.injective_iff_surjective.mp hTU_inj
  have hBu : B *ᵥ u ∈ U := Matrix.mulVec_mem_reachableSubmodule A B u
  obtain ⟨⟨w, hwU⟩, hw⟩ := hTU_surj ⟨B *ᵥ u, hBu⟩
  have hw_eq : (A + γ • (1 : Matrix n n ℂ)) *ᵥ w = B *ᵥ u := congrArg Subtype.val hw
  have hsol : w = ((A + γ • (1 : Matrix n n ℂ))⁻¹ * B) *ᵥ u := by
    let _ : Invertible (A + γ • (1 : Matrix n n ℂ)) := hunit.invertible
    rw [← Matrix.mulVec_mulVec, ← hw_eq, Matrix.mulVec_mulVec,
      Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rwa [← hsol]

/-- The column space of `resolventColumnBlock A B γ` is contained in
`Matrix.controllabilitySubspace A B` whenever each `A + γ k • 1` is invertible. -/
theorem range_resolventColumnBlock_le_controllabilitySubspace (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) {K : ℕ} {γ : Fin K → ℂ}
    (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    LinearMap.range (resolventColumnBlock A B γ).mulVecLin ≤
      Matrix.controllabilitySubspace A B := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
  rintro _ ⟨v, rfl⟩
  have hsum : (resolventColumnBlock A B γ) *ᵥ v =
      ∑ k : Fin K, ((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B) *ᵥ (fun j ↦ v (k, j)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, resolventColumnBlock_apply]
  change (resolventColumnBlock A B γ) *ᵥ v ∈ Matrix.reachableSubmodule A B
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ ↦ resolvent_mulVec_mem_reachableSubmodule A B (hunit k) _

private lemma isUnit_aeval_finset_prod_add {K : ℕ} (A : Matrix n n ℂ) (γ : Fin K → ℂ)
    (t : Finset (Fin K)) (hunit : ∀ k ∈ t, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    IsUnit (Polynomial.aeval A (∏ k ∈ t, (Polynomial.X + Polynomial.C (γ k)))) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul]
    refine IsUnit.mul ?_ (ih fun k hk ↦ hunit k (Finset.mem_insert_of_mem hk))
    simpa [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using
      hunit a (Finset.mem_insert_self a s)

private lemma isUnit_conjTranspose_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit Mᴴ := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨(u : Matrix n n ℂ)ᴴ, ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  · rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]

/-- When `Fintype.card n ≤ K`, `γ` is injective, and each `A + γ k • 1` is invertible, the rank of
`resolventColumnBlock A B γ` is at least `A.controllabilityRank B`. -/
theorem controllabilityRank_le_rank_resolventColumnBlock (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {K : ℕ} {γ : Fin K → ℂ} (hNK : Fintype.card n ≤ K) (hinj : Function.Injective γ)
    (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    A.controllabilityRank B ≤ (resolventColumnBlock A B γ).rank := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hcard0 | _
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard0
    have h0 : A.controllabilityRank B = 0 := by
      rw [Matrix.controllabilityRank_def]
      exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    omega
  · let s : Finset (Fin K) := Finset.univ.image (Fin.castLE hNK)
    have hs_card : s.card = Fintype.card n := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hNK), Finset.card_fin]
    let f : Fin K → Polynomial ℂ := fun k ↦ Polynomial.X + Polynomial.C (γ k)
    let q : Polynomial ℂ := ∏ k ∈ s, f k
    let Q : Matrix n n ℂ := Polynomial.aeval A q
    have hQ_unit : IsUnit Q := isUnit_aeval_finset_prod_add A γ s fun k _ ↦ hunit k
    have hQ_inv_unit : IsUnit (Q⁻¹)ᴴ :=
      isUnit_conjTranspose_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hQ_unit)
    have hker_map : ∀ z ∈ LinearMap.ker (resolventColumnBlock A B γ)ᴴ.mulVecLin,
        (Q⁻¹)ᴴ *ᵥ z ∈ LinearMap.ker (Matrix.controllabilityMatrix A B)ᴴ.mulVecLin := by
      intro z hz
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
      let w : n → ℂ := (Q⁻¹)ᴴ *ᵥ z
      have hz_block : ∀ k : Fin K, Bᴴ *ᵥ ((A + γ k • (1 : Matrix n n ℂ))⁻¹ᴴ *ᵥ z) = 0 := by
        intro k
        ext j
        rw [conjTranspose_nonsing_inv_add_smul, ← resolventColumnBlock_conjTranspose_mulVec]
        exact congrFun hz (k, j)
      have hbasis_zero : ∀ k ∈ s,
          Bᴴ *ᵥ ((Polynomial.aeval A (Lagrange.basis s (-γ) k))ᴴ *ᵥ w) = 0 := by
        intro k hk
        let rₖ : Polynomial ℂ := ∏ j ∈ s.erase k, f j
        have hbasis_eq : Lagrange.basis s (-γ) k =
            Polynomial.C (∏ j ∈ s.erase k, (-γ k - (-γ j))⁻¹) * rₖ := by
          rw [Lagrange.basis]
          simp_rw [Lagrange.basisDivisor]
          rw [Finset.prod_mul_distrib, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [f, sub_neg_eq_add]
        have hpoly : Polynomial.aeval A (Lagrange.basis s (-γ) k) =
            (∏ j ∈ s.erase k, (-γ k - (-γ j))⁻¹) • Polynomial.aeval A rₖ := by
          rw [hbasis_eq, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            Matrix.smul_mul, Matrix.one_mul]
        have hr_mul : Polynomial.aeval A rₖ * (A + γ k • (1 : Matrix n n ℂ)) = Q := by
          have hq_poly : rₖ * f k = q := by
            rw [mul_comm]
            exact Finset.mul_prod_erase s f hk
          have hq_mat := congrArg (Polynomial.aeval A) hq_poly
          rw [map_mul] at hq_mat
          simpa [f, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using hq_mat
        have hQinv_r : (Polynomial.aeval A rₖ)ᴴ * Q⁻¹ᴴ =
            ((A + γ k • (1 : Matrix n n ℂ))⁻¹)ᴴ := by
          let _ : Invertible Q := hQ_unit.invertible
          let _ : Invertible (A + γ k • (1 : Matrix n n ℂ)) := (hunit k).invertible
          have hmat : Q⁻¹ * Polynomial.aeval A rₖ = (A + γ k • (1 : Matrix n n ℂ))⁻¹ := by
            calc Q⁻¹ * Polynomial.aeval A rₖ
                = Q⁻¹ * (Polynomial.aeval A rₖ *
                    ((A + γ k • (1 : Matrix n n ℂ)) * (A + γ k • (1 : Matrix n n ℂ))⁻¹)) := by
                    rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
              _ = (Q⁻¹ * Q) * (A + γ k • (1 : Matrix n n ℂ))⁻¹ := by
                    rw [← Matrix.mul_assoc (Polynomial.aeval A rₖ), hr_mul, Matrix.mul_assoc]
              _ = (A + γ k • (1 : Matrix n n ℂ))⁻¹ := by
                    rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
          rw [← Matrix.conjTranspose_mul, hmat]
        have hr_z : (Polynomial.aeval A rₖ)ᴴ *ᵥ w =
            (A + γ k • (1 : Matrix n n ℂ))⁻¹ᴴ *ᵥ z := by
          simp only [w, Matrix.mulVec_mulVec, hQinv_r]
        rw [hpoly, Matrix.conjTranspose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, hr_z,
          hz_block k, smul_zero]
      have hpow_zero : ∀ p : Fin (Fintype.card n), Bᴴ *ᵥ ((A ^ (p : ℕ))ᴴ *ᵥ w) = 0 := by
        intro p
        have hdeg : (Polynomial.X ^ (p : ℕ) : Polynomial ℂ).degree < s.card := by
          rw [hs_card, Polynomial.degree_X_pow]
          exact WithBot.coe_lt_coe.mpr p.2
        have hinj_neg : Set.InjOn (-γ) s := fun a _ b _ h ↦ hinj (neg_inj.mp h)
        have hinterp : (Polynomial.X ^ (p : ℕ) : Polynomial ℂ) =
            ∑ k ∈ s, Polynomial.C ((-γ k) ^ (p : ℕ)) * Lagrange.basis s (-γ) k := by
          have h := Lagrange.eq_interpolate (f := (Polynomial.X ^ (p : ℕ) : Polynomial ℂ))
            hinj_neg hdeg
          simpa [Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X] using h
        have hAp : A ^ (p : ℕ) =
            ∑ k ∈ s, ((-γ k) ^ (p : ℕ)) • Polynomial.aeval A (Lagrange.basis s (-γ) k) := by
          have h := congrArg (Polynomial.aeval A) hinterp
          rw [map_pow, Polynomial.aeval_X, map_sum] at h
          simp_rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.one_mul] at h
          exact h
        rw [hAp, Matrix.conjTranspose_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          hbasis_zero k hk, smul_zero]
      ext ⟨p, j⟩
      have hcol : ((Matrix.controllabilityMatrix A B)ᴴ *ᵥ w) (p, j) =
          (((A ^ (p : ℕ) * B)ᴴ) *ᵥ w) j := by
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Matrix.controllabilityMatrix_apply]
      rw [hcol, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
      exact (congrFun (hpow_zero p) j).trans rfl
    let φ : LinearMap.ker (resolventColumnBlock A B γ)ᴴ.mulVecLin →ₗ[ℂ]
        LinearMap.ker (Matrix.controllabilityMatrix A B)ᴴ.mulVecLin :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨(Q⁻¹)ᴴ *ᵥ z, hker_map z hz⟩
        map_add' := fun ⟨z₁, _⟩ ⟨z₂, _⟩ ↦ Subtype.ext (Matrix.mulVec_add _ z₁ z₂)
        map_smul' := fun c ⟨z, _⟩ ↦ Subtype.ext (Matrix.mulVec_smul _ c z) }
    have hf_inj : Function.Injective φ := by
      intro ⟨z₁, _⟩ ⟨z₂, _⟩ h12
      exact Subtype.ext ((Matrix.mulVec_injective_of_isUnit hQ_inv_unit) (congrArg Subtype.val h12))
    have hfin_ker :
        Module.finrank ℂ (LinearMap.ker (resolventColumnBlock A B γ)ᴴ.mulVecLin) ≤
          Module.finrank ℂ (LinearMap.ker (Matrix.controllabilityMatrix A B)ᴴ.mulVecLin) :=
      LinearMap.finrank_le_finrank_of_injective hf_inj
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (resolventColumnBlock A B γ)ᴴ.mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker
      (Matrix.controllabilityMatrix A B)ᴴ.mulVecLin
    have hcard_dom1 : Module.finrank ℂ (n → ℂ) = Fintype.card n := Module.finrank_pi ℂ
    rw [hcard_dom1] at hrn1 hrn2
    rw [Matrix.controllabilityRank_eq_rank, ← Matrix.rank_conjTranspose_of_field,
      ← Matrix.rank_conjTranspose_of_field (resolventColumnBlock A B γ),
      Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      ← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin]
    omega

/-- Full column-space equality: when `Fintype.card n ≤ K`, `γ` is injective, and each
`A + γ k • 1` is invertible, the column space of `resolventColumnBlock A B γ` equals
`Matrix.controllabilitySubspace A B`. -/
theorem range_resolventColumnBlock_eq_controllabilitySubspace (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) {K : ℕ} {γ : Fin K → ℂ} (hNK : Fintype.card n ≤ K)
    (hinj : Function.Injective γ) (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    LinearMap.range (resolventColumnBlock A B γ).mulVecLin =
      Matrix.controllabilitySubspace A B := by
  refine Submodule.eq_of_le_of_finrank_eq
    (range_resolventColumnBlock_le_controllabilitySubspace A B hunit) ?_
  have hle : Module.finrank ℂ (LinearMap.range (resolventColumnBlock A B γ).mulVecLin) ≤
      Matrix.controllabilityRank A B := by
    rw [Matrix.controllabilityRank_def]
    exact Submodule.finrank_mono (range_resolventColumnBlock_le_controllabilitySubspace A B hunit)
  have hge : Matrix.controllabilityRank A B ≤
      Module.finrank ℂ (LinearMap.range (resolventColumnBlock A B γ).mulVecLin) := by
    have h1 := controllabilityRank_le_rank_resolventColumnBlock A B hNK hinj hunit
    rwa [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin] at h1
  exact le_antisymm hle hge

/-- Rank equality `(resolventColumnBlock A B γ).rank = A.controllabilityRank B` under
`Fintype.card n ≤ K`, injectivity of `γ`, and invertibility of each `A + γ k • 1`. -/
theorem rank_resolventColumnBlock_eq_controllabilityRank (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {K : ℕ} {γ : Fin K → ℂ} (hNK : Fintype.card n ≤ K) (hinj : Function.Injective γ)
    (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    (resolventColumnBlock A B γ).rank = A.controllabilityRank B := by
  rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin,
    range_resolventColumnBlock_eq_controllabilitySubspace A B hNK hinj hunit,
    ← Matrix.controllabilityRank_def]

/-- Full-range characterization of `resolventColumnBlock A B γ`. -/
theorem range_resolventColumnBlock_eq_top_iff (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {K : ℕ} {γ : Fin K → ℂ} (hNK : Fintype.card n ≤ K) (hinj : Function.Injective γ)
    (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    LinearMap.range (resolventColumnBlock A B γ).mulVecLin = ⊤ ↔ A.IsControllable B := by
  rw [range_resolventColumnBlock_eq_controllabilitySubspace A B hNK hinj hunit,
    Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.isControllable_iff]

/-- Equivalence between `PosDef (gramResolventSum A B γ)` and `A.IsControllable B` for general
injective `γ : Fin K → ℂ` with `Fintype.card n ≤ K` and invertible `A + γ k • 1`. -/
theorem posDef_gramResolventSum_iff (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    {γ : Fin K → ℂ} (hNK : Fintype.card n ≤ K) (hinj : Function.Injective γ)
    (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    (gramResolventSum A B γ).PosDef ↔ A.IsControllable B := by
  rw [(posSemidef_gramResolventSum A B γ).posDef_iff_mulVec_injective,
    ← Matrix.controllabilityRank_eq_card_iff_isControllable,
    ← rank_resolventColumnBlock_eq_controllabilityRank A B hNK hinj hunit,
    ← Matrix.rank_conjTranspose_of_field,
    Matrix.rank_eq_card_iff_mulVec_injective]
  simp only [Function.Injective]
  constructor <;> intro h v₁ v₂ hv
  · rw [← sub_eq_zero]
    have h0 : (resolventColumnBlock A B γ)ᴴ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have h1 := (gramResolventSum_mulVec_eq_zero_iff A B γ (v₁ - v₂)).mpr h0
    have h2 : gramResolventSum A B γ *ᵥ (v₁ - v₂) = gramResolventSum A B γ *ᵥ 0 := by
      rw [h1, Matrix.mulVec_zero]
    exact h h2
  · rw [← sub_eq_zero]
    have h0 : gramResolventSum A B γ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have h1 := (gramResolventSum_mulVec_eq_zero_iff A B γ (v₁ - v₂)).mp h0
    have h2 :
        (resolventColumnBlock A B γ)ᴴ *ᵥ (v₁ - v₂) = (resolventColumnBlock A B γ)ᴴ *ᵥ 0 := by
      rw [h1, Matrix.mulVec_zero]
    exact h h2

/-- Positive definiteness of `gramResolventSum A B γ` when `(A, B)` is controllable. -/
theorem posDef_gramResolventSum {A : Matrix n n ℂ} {B : Matrix n m ℂ} {K : ℕ}
    {γ : Fin K → ℂ} (hctrl : A.IsControllable B) (hNK : Fintype.card n ≤ K)
    (hinj : Function.Injective γ) (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    (gramResolventSum A B γ).PosDef :=
  (posDef_gramResolventSum_iff A B hNK hinj hunit).mpr hctrl

/-- Invertibility of `gramResolventSum A B γ` when `(A, B)` is controllable. -/
theorem isUnit_gramResolventSum {A : Matrix n n ℂ} {B : Matrix n m ℂ} {K : ℕ}
    {γ : Fin K → ℂ} (hctrl : A.IsControllable B) (hNK : Fintype.card n ≤ K)
    (hinj : Function.Injective γ) (hunit : ∀ k : Fin K, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    IsUnit (gramResolventSum A B γ) :=
  (posDef_gramResolventSum hctrl hNK hinj hunit).isUnit

/-- If `(A, B)` is controllable in time `T > 0` and `γ : Fin |n| → ℝ` is strictly monotone with
every `A + γ k • 1` invertible, then the resolvent Gramian sum is positive definite. -/
theorem lemma_resolvent_sum_posDef {A : Matrix n n ℂ} {B : Matrix n m ℂ} {T : ℝ}
    (hctrl : IsControllableInTime A B T) {γ : Fin (Fintype.card n) → ℝ}
    (hγ_mono : StrictMono γ)
    (hunit : ∀ k : Fin (Fintype.card n), IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    (gramResolventSum A B (fun k ↦ (γ k : ℂ))).PosDef :=
  posDef_gramResolventSum
    ((isControllableInTime_iff_isControllable A B ((isControllableInTime_def A B T).mp hctrl).1).mp
      hctrl)
    le_rfl (Complex.ofReal_injective.comp hγ_mono.injective) hunit

/-- If `(A, B)` is controllable in time `T > 0` and `γ : Fin |n| → ℝ` is strictly monotone with
every `A + γ k • 1` invertible, then the resolvent Gramian sum is invertible. -/
theorem lemma_resolvent_sum_isUnit {A : Matrix n n ℂ} {B : Matrix n m ℂ} {T : ℝ}
    (hctrl : IsControllableInTime A B T) {γ : Fin (Fintype.card n) → ℝ}
    (hγ_mono : StrictMono γ)
    (hunit : ∀ k : Fin (Fintype.card n), IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    IsUnit (gramResolventSum A B (fun k ↦ (γ k : ℂ))) :=
  (lemma_resolvent_sum_posDef hctrl hγ_mono hunit).isUnit

end LagrangeBridge

/-! ### 3. Existence of Admissible Positive Shift Parameters -/

section ShiftExistence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every square matrix `A : Matrix n n ℂ` and every `K : ℕ`, there exist strictly increasing
positive shifts `γ : Fin K → ℝ` such that `A + (γ k : ℂ) • 1` is invertible for all `k`. -/
theorem exists_strictMono_pos_isUnit_add_smul (A : Matrix n n ℂ) (K : ℕ) :
    ∃ γ : Fin K → ℝ, (∀ k : Fin K, 0 < γ k) ∧ StrictMono γ ∧
      ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ)) := by
  let ρ : ℝ := 1 + (A.charpoly.roots.map fun w : ℂ ↦ |w.re|).sum
  have hsum_nn : 0 ≤ (A.charpoly.roots.map fun w : ℂ ↦ |w.re|).sum :=
    Multiset.sum_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨w, _, rfl⟩
      exact abs_nonneg _
  have hρ_pos : 0 < ρ := by linarith
  let γ : Fin K → ℝ := fun k ↦ ρ + (k : ℝ)
  refine ⟨γ, fun k ↦ by dsimp [γ]; positivity, ?_, fun k ↦ ?_⟩
  · intro i j hij
    dsimp [γ]
    linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    have hmat : A + (γ k : ℂ) • (1 : Matrix n n ℂ) =
        -(((-(γ k : ℂ)) • (1 : Matrix n n ℂ)) - A) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    rw [hmat, Matrix.det_neg, mul_eq_zero] at hdet
    have hneg_ne : (-1 : ℂ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hdetA : (((-(γ k : ℂ)) • (1 : Matrix n n ℂ)) - A).det = 0 := hdet.resolve_left hneg_ne
    have hroot : -(γ k : ℂ) ∈ A.charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero, Polynomial.IsRoot,
        Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
      exact hdetA
    have hle : |(-(γ k : ℂ)).re| ≤ (A.charpoly.roots.map fun w : ℂ ↦ |w.re|).sum :=
      Multiset.single_le_sum (fun r hr ↦ by
        rcases Multiset.mem_map.mp hr with ⟨w, _, rfl⟩
        exact abs_nonneg _) _ (Multiset.mem_map.mpr ⟨_, hroot, rfl⟩)
    have hre : |-(γ k)| ≤ ρ - 1 := by simpa [ρ, Complex.neg_re, Complex.ofReal_re] using hle
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hγ_ge : ρ ≤ γ k := le_add_of_nonneg_right hk0
    linarith [neg_le_abs (-(γ k))]

end ShiftExistence

end Papers.arxiv_2402_10489

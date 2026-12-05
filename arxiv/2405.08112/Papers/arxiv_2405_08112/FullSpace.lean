module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Eliseo Sarmiento, Ivan Soprunov, "On the affine permutation group of certain decreasing
   Cartesian codes", arXiv:2405.08112, https://arxiv.org/abs/2405.08112. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2405_08112.Defs

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Section 3: Affine Permutations of Decreasing Codes on the Full Space

This module formalizes Section III ("All the points") of Camps-Moreno, López, Sarmiento, and
Soprunov (`arXiv:2405.08112`):

* **Example 6**: equivalence between full-space Cartesian evaluation codes of bounded degree and
  generalized Reed–Muller codes `TauCeti.reedMullerCode`, showing that the affine permutation group
  consists of all bijective affine transformations and connecting to `TauCeti.aglFuncRep` and
  `TauCeti.permutationAut`.
* **Remark 7 & Theorem 5**: decreasing Borel codes (`IsDivisibilityClosed` and `HasBorelProperty`)
  contain all invertible lower triangular affine transformations (`LTA_m`).
* **Example 10**: over $\mathbb{F}_9 = \mathrm{GaloisField}\, 3\, 2$, the decreasing code
  $L = L_1 \cup L_2$ does not satisfy the Borel property ($x_1^2 x_2^2 \notin L$), yet every
  lower triangular matrix is $L$-stable in characteristic $3$ and induces an affine permutation.
* **Theorem 9**: for any divisibility-closed exponent set $L \subseteq \Delta$, every invertible
  $L$-stable matrix $A \in M_L$ and translation $b \in \mathbb{F}_q^m$ define an affine permutation
  of $L(\mathbb{F}_q^m)$, proved via multinomial expansion, Pardue's carry-free digit criterion,
  and a downward base-$p$ digit-by-digit cycle-peeling decomposition into valid $p$-Borel movements.

## Main declarations

* `Papers.arxiv_2405_08112.cartesianSetUnivEquiv`,
  `Papers.arxiv_2405_08112.reedMuller_cartesianCode_equiv`,
  `Papers.arxiv_2405_08112.example6_reedMuller_isAffinePermutation_iff`,
  `Papers.arxiv_2405_08112.example6_reedMuller_isAffinePermutation_iff_bijective`,
  `Papers.arxiv_2405_08112.example6_agl_mem_reedMullerCode`.
* `Papers.arxiv_2405_08112.IsDecreasingBorel`,
  `Papers.arxiv_2405_08112.theorem5_lta_subset_affinePerm`,
  `Papers.arxiv_2405_08112.theorem5_lta_mem_permutationAut`.
* `Papers.arxiv_2405_08112.card_galoisField_three_two`,
  `Papers.arxiv_2405_08112.ringChar_galoisField_three_two`,
  `Papers.arxiv_2405_08112.example10L₁`, `Papers.arxiv_2405_08112.example10L₂`,
  `Papers.arxiv_2405_08112.example10L`, `Papers.arxiv_2405_08112.example10L_subset`,
  `Papers.arxiv_2405_08112.example10L_isDivisibilityClosed`,
  `Papers.arxiv_2405_08112.example10L_not_hasBorelProperty`,
  `Papers.arxiv_2405_08112.example10_isLStableMatrix`,
  `Papers.arxiv_2405_08112.example10_explicit_homog_formulas`,
  `Papers.arxiv_2405_08112.example10_isAffinePermutation`.
* `Papers.arxiv_2405_08112.lStable_affinePoly_mem_span`,
  `Papers.arxiv_2405_08112.theorem9_lStable_affinePerm`,
  `Papers.arxiv_2405_08112.theorem9_lStable_mem_permutationAut`.

## Source correspondence

* `ISIT.tex` (`arXiv:2405.08112`, Section III, lines 169–289):
  Example 6 (`ISIT.tex:172-174`), Remark 7 (`ISIT.tex:178-180`),
  Theorem 5 `\label{24.01.20}` (`ISIT.tex:189-199`),
  Example 10 (`ISIT.tex:203-221`), and Theorem 9 `\label{nice theorem}` (`ISIT.tex:238-265`).

## Formalization Notes

None for Section III.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08112

open CodingTheory Finset MvPolynomial Submodule TauCeti
open scoped BigOperators Matrix

/-! ### 1. Full-space equivalence and Example 6 (Reed–Muller codes) -/

section ExampleSix

/-- Canonical equivalence identifying the full-space Cartesian locus `cartesianSet (fun _ ↦ univ)`
with `Fin m → F`. -/
def cartesianSetUnivEquiv (F : Type*) (m : ℕ) :
    ↥(cartesianSet (fun _ : Fin m ↦ (Set.univ : Set F))) ≃ (Fin m → F) where
  toFun P := P.1
  invFun x := ⟨x, mem_cartesianSet_iff.mpr fun _ ↦ Set.mem_univ _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Evaluation formula for `cartesianSetUnivEquiv`. -/
@[simp]
theorem cartesianSetUnivEquiv_apply (F : Type*) (m : ℕ)
    (P : ↥(cartesianSet (fun _ : Fin m ↦ (Set.univ : Set F)))) :
    cartesianSetUnivEquiv F m P = P.1 :=
  (rfl)

/-- Inverse evaluation formula for `cartesianSetUnivEquiv`. -/
@[simp]
theorem cartesianSetUnivEquiv_symm_apply (F : Type*) (m : ℕ) (x : Fin m → F) :
    ((cartesianSetUnivEquiv F m).symm x).1 = x :=
  (rfl)

private lemma image_cartesianSet_univ_eq {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (hdet : IsUnit A.det) :
    affineVec A b '' cartesianSet (fun _ : Fin m ↦ (Set.univ : Set F)) =
      cartesianSet (fun _ : Fin m ↦ (Set.univ : Set F)) := by
  have hbij := (affineVec_bijective_iff A b).mpr hdet
  have huniv : cartesianSet (fun _ : Fin m ↦ (Set.univ : Set F)) = Set.univ := by
    ext P
    simp
  rw [huniv, Set.image_univ]
  exact hbij.2.range_eq

private lemma reducedExponentsLE_subset_cartesianReducedExponents (F : Type*) [Fintype F]
    (r : ℤ) (m : ℕ) :
    (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ)) ⊆
      cartesianReducedExponents (fun _ : Fin m ↦ (Set.univ : Set F)) := by
  intro ν hν
  rw [Finset.mem_coe, cartesianReducedExponents_univ_eq_reducedExponents,
    mem_reducedExponents_iff]
  rw [Finset.mem_coe, mem_reducedExponentsLE_iff] at hν
  exact hν.1

private lemma totalDegree_affinePoly_cartesianMonomial_le {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (ν : Fin m → ℕ) :
    (affinePoly A b (cartesianMonomial F ν)).totalDegree ≤ ∑ i : Fin m, ν i := by
  rw [affinePoly_monomial]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hlin :
      ((∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) +
        MvPolynomial.C (b i)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : F)
  simpa using Nat.mul_le_mul_left (ν i) hlin

/-- Identifying `↥(cartesianSet (fun _ ↦ Set.univ))` with `Fin m → F` maps the full-space
Cartesian code for `reducedExponentsLE |F| r m` directly onto `TauCeti.reedMullerCode F r m`. -/
theorem reedMuller_cartesianCode_equiv (F : Type*) [Field F] [Fintype F] (r : ℤ) (m : ℕ) :
    (cartesianCode (fun _ : Fin m ↦ (Set.univ : Set F))
        (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ))).map
      (LinearEquiv.funCongrLeft F F (cartesianSetUnivEquiv F m).symm :
        (↥(cartesianSet (fun _ : Fin m ↦ (Set.univ : Set F))) → F) →ₗ[F] ((Fin m → F) → F)) =
      reedMullerCode F r m := by
  rw [cartesianCode_def, reedMullerCode_def, Submodule.map_span, Set.image_image]
  congr 1
  ext f
  simp only [Set.mem_image, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν, hν, ?_⟩
    ext x
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, cartesianEvalLinearMap_apply]
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν, hν, ?_⟩
    ext x
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, cartesianEvalLinearMap_apply]

/-- **Example 6**: an affine map $T(x) = Ax + b$ is an affine permutation of the generalized
Reed–Muller code $\mathcal{R}_q(r, m)$ on $\mathbb{F}_q^m$ if and only if $A$ is invertible. -/
theorem example6_reedMuller_isAffinePermutation_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (r : ℤ) (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    IsAffinePermutation (fun _ : Fin m ↦ (Set.univ : Set F))
        (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ)) A b ↔
      IsUnit A.det := by
  let Aset : Fin m → Set F := fun _ ↦ Set.univ
  let L : Set (Fin m → ℕ) := (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ))
  constructor
  · intro hperm
    have hcard : ∀ i : Fin m, (Aset i).Nontrivial := fun _ ↦
      ⟨0, Set.mem_univ _, 1, Set.mem_univ _, zero_ne_one⟩
    exact isUnit_det_of_image_cartesianSet_eq Aset hcard (isAffinePermutation_iff.mp hperm).1
  · intro hdet
    have hL := reducedExponentsLE_subset_cartesianReducedExponents F r m
    rw [isAffinePermutation_iff_mem_code hL]
    refine ⟨image_cartesianSet_univ_eq A b hdet, fun ν hν ↦ ?_⟩
    have hν' := mem_reducedExponentsLE_iff.mp (Finset.mem_coe.mp hν)
    have hsum_nonneg : (0 : ℤ) ≤ ∑ i : Fin m, (ν i : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_int : (∑ i : Fin m, (ν i : ℤ)) ≤ r := by
      simpa [Nat.cast_sum] using hν'.2
    have hr0 : 0 ≤ r := hsum_nonneg.trans hsum_int
    have hsum_nat : ∑ i : Fin m, ν i ≤ r.toNat := by
      rw [← Int.toNat_of_nonneg hr0, ← Nat.cast_sum] at hsum_int
      exact Int.ofNat_le.mp hsum_int
    have hdeg : (affinePoly A b (cartesianMonomial F ν)).totalDegree ≤ r.toNat :=
      (totalDegree_affinePoly_cartesianMonomial_le A b ν).trans hsum_nat
    have hev_rm :
        evalFuncLinearMap F m (affinePoly A b (cartesianMonomial F ν)) ∈
          reedMullerCode F r m := by
      rw [← Int.toNat_of_nonneg hr0]
      exact eval_mem_reedMullerCode_of_totalDegree_le F hdeg
    let e := LinearEquiv.funCongrLeft F F (cartesianSetUnivEquiv F m).symm
    have he_eq :
        e (cartesianEvalLinearMap Aset (affinePoly A b (cartesianMonomial F ν))) =
          evalFuncLinearMap F m (affinePoly A b (cartesianMonomial F ν)) := by
      ext x
      simp [e, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        cartesianEvalLinearMap_apply, evalFuncLinearMap_apply]
    have hmem_map :
        e (cartesianEvalLinearMap Aset (affinePoly A b (cartesianMonomial F ν))) ∈
          (cartesianCode Aset L).map (e : _ →ₗ[F] _) := by
      rw [reedMuller_cartesianCode_equiv F r m, he_eq]
      exact hev_rm
    rcases Submodule.mem_map.mp hmem_map with ⟨c, hc, hce⟩
    exact e.injective hce ▸ hc

/-- **Example 6 (bijective-map form)**: an affine map $T(x) = Ax + b$ is an affine permutation of
the generalized Reed–Muller code $\mathcal{R}_q(r, m)$ on $\mathbb{F}_q^m$ if and only if $T$ is
bijective on $\mathbb{F}_q^m$. -/
theorem example6_reedMuller_isAffinePermutation_iff_bijective {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (r : ℤ) (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    IsAffinePermutation (fun _ : Fin m ↦ (Set.univ : Set F))
        (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ)) A b ↔
      Function.Bijective (affineVec A b) :=
  (example6_reedMuller_isAffinePermutation_iff r A b).trans (affineVec_bijective_iff A b).symm

/-- Bridge between `IsAffinePermutation` / `isAffinePermutation_mem_permutationAut` and
`TauCeti.aglFuncRep_mem_reedMullerCode`: every element $\sigma \in \mathrm{AGL}(m, F)$ acts as an
affine permutation of the full-space Reed–Muller code and belongs to `TauCeti.permutationAut`. -/
theorem example6_agl_mem_reedMullerCode {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (r : ℤ) (σ : affineGeneralLinearGroup m F) :
    IsAffinePermutation (fun _ : Fin m ↦ (Set.univ : Set F))
        (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ))
        (aglLinearPartHom σ).valᵀ (aglTranslationVec σ) ∧
      (∀ f ∈ reedMullerCode F r m, aglFuncRep F m σ f ∈ reedMullerCode F r m) ∧
      LinearEquiv.funCongrLeft F F (Equiv.ofBijective (aglActVec σ) (aglActVec_bijective σ)) ∈
        permutationAut (reedMullerCode F r m) := by
  let Aset : Fin m → Set F := fun _ ↦ Set.univ
  let L : Set (Fin m → ℕ) := (reducedExponentsLE (Fintype.card F) r m : Set (Fin m → ℕ))
  let A : Matrix (Fin m) (Fin m) F := (aglLinearPartHom σ).valᵀ
  let b : Fin m → F := aglTranslationVec σ
  have hdet : IsUnit A.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp ⟨aglLinearPartHom σ, rfl⟩
  have hperm : IsAffinePermutation Aset L A b :=
    (example6_reedMuller_isAffinePermutation_iff r A b).mpr hdet
  have hL := reducedExponentsLE_subset_cartesianReducedExponents F r m
  have haut := isAffinePermutation_mem_permutationAut hL hperm
  have hag_eq : ∀ x : Fin m → F, aglActVec σ x = affineVec A b x := fun x ↦ by
    ext i
    simp [aglActVec_def, affineVec_apply, Matrix.vecMul, dotProduct, A, b, mul_comm]
  let eSet : ↥(cartesianSet Aset) ≃ (Fin m → F) := cartesianSetUnivEquiv F m
  let eCode := LinearEquiv.funCongrLeft F F eSet.symm
  let π := affinePermEquiv Aset A b (isAffinePermutation_iff.mp hperm).1
  let πRM : Equiv.Perm (Fin m → F) := Equiv.ofBijective (aglActVec σ) (aglActVec_bijective σ)
  have hπ_conj : ∀ x : Fin m → F, eSet (π (eSet.symm x)) = πRM x := fun x ↦ by
    dsimp only [πRM, π, eSet]
    rw [Equiv.ofBijective_apply, cartesianSetUnivEquiv_apply, affinePermEquiv_apply,
      cartesianSetUnivEquiv_symm_apply]
    exact (hag_eq x).symm
  have heCode_eq : ∀ c : ↥(cartesianSet Aset) → F,
      eCode (LinearEquiv.funCongrLeft F F π c) =
        LinearEquiv.funCongrLeft F F πRM (eCode c) := fun c ↦ by
    ext x
    simp only [eCode, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    have hinv : eSet.symm (πRM x) = π (eSet.symm x) :=
      eSet.injective (by simpa using (hπ_conj x).symm)
    rw [hinv]
  have hmem_permAut : LinearEquiv.funCongrLeft F F πRM ∈ permutationAut (reedMullerCode F r m) := by
    rw [mem_permutationAut]
    refine ⟨funCongrLeft_mem_permutationGroup πRM.symm, ?_⟩
    rw [← reedMuller_cartesianCode_equiv F r m]
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have hc' : LinearEquiv.funCongrLeft F F π c ∈ cartesianCode Aset L :=
        apply_mem_of_mem_permutationAut haut hc
      exact ⟨LinearEquiv.funCongrLeft F F π c, hc', heCode_eq c⟩
    · rintro ⟨c, hc, rfl⟩
      have haut_inv := Subgroup.inv_mem (permutationAut (cartesianCode Aset L)) haut
      have hinv_eq : (LinearEquiv.funCongrLeft F F π : _ ≃ₗ[F] _)⁻¹ =
          LinearEquiv.funCongrLeft F F π.symm := rfl
      have hc_inv : LinearEquiv.funCongrLeft F F π.symm c ∈ cartesianCode Aset L := by
        rw [← hinv_eq]
        exact apply_mem_of_mem_permutationAut haut_inv hc
      refine ⟨eCode (LinearEquiv.funCongrLeft F F π.symm c),
        ⟨LinearEquiv.funCongrLeft F F π.symm c, hc_inv, rfl⟩, ?_⟩
      ext x
      simp only [eCode, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      have hconj : π.symm (eSet.symm (πRM x)) = eSet.symm x := by
        apply π.injective
        rw [π.apply_symm_apply]
        exact eSet.injective (by simpa using (hπ_conj x).symm)
      rw [hconj]
  exact ⟨hperm, fun f hf ↦ aglFuncRep_mem_reedMullerCode F σ hf, hmem_permAut⟩

end ExampleSix

/-! ### 2. Remark 7 and Theorem 5 (`LTA_m ⊆ Perm_A(L(F_q^m))`) -/

section TheoremFive

/-- **Remark 7**: a monomial exponent set $L$ is a *decreasing Borel set* if it is closed under
divisibility (`IsDivisibilityClosed L`) and satisfies the Borel property (`HasBorelProperty L`). -/
def IsDecreasingBorel {m : ℕ} (L : Set (Fin m → ℕ)) : Prop :=
  IsDivisibilityClosed L ∧ HasBorelProperty L

/-- Definitional characterization of `IsDecreasingBorel`. -/
theorem isDecreasingBorel_def {m : ℕ} (L : Set (Fin m → ℕ)) :
    IsDecreasingBorel L ↔ IsDivisibilityClosed L ∧ HasBorelProperty L :=
  Iff.rfl

/-- Characterization of `IsDecreasingBorel` as divisibility closure and the Borel property. -/
@[simp]
theorem isDecreasingBorel_iff {m : ℕ} {L : Set (Fin m → ℕ)} :
    IsDecreasingBorel L ↔ IsDivisibilityClosed L ∧ HasBorelProperty L :=
  Iff.rfl

/-- **Theorem 5**: if $L \subseteq \Delta$ is a decreasing code with the Borel
property on $\mathbb{F}_q^m$, then every invertible lower triangular affine transformation
$T(x) = Ax + b$ is an affine permutation of $L(\mathbb{F}_q^m)$. -/
theorem theorem5_lta_subset_affinePerm {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents (fun _ : Fin m ↦ (Set.univ : Set F)))
    (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} (hA_tri : Matrix.IsLowerTriangular A) (hA_det : IsUnit A.det)
    (b : Fin m → F) :
    IsAffinePermutation (fun _ : Fin m ↦ (Set.univ : Set F)) L A b :=
  isAffinePermutation_of_span hL (image_cartesianSet_univ_eq A b hA_det)
    fun _ hν ↦ lower_triangular_affinePoly_mem_span hdec hB hA_tri b hν

/-- Every invertible lower triangular affine transformation of a decreasing Borel code on
$\mathbb{F}_q^m$ induces a permutation automorphism in `TauCeti.permutationAut`. -/
theorem theorem5_lta_mem_permutationAut {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents (fun _ : Fin m ↦ (Set.univ : Set F)))
    (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} (hA_tri : Matrix.IsLowerTriangular A) (hA_det : IsUnit A.det)
    (b : Fin m → F) :
    LinearEquiv.funCongrLeft F F
        (affinePermEquiv (fun _ : Fin m ↦ (Set.univ : Set F)) A b
          (isAffinePermutation_iff.mp
            (theorem5_lta_subset_affinePerm hL hdec hB hA_tri hA_det b)).1) ∈
      permutationAut (cartesianCode (fun _ : Fin m ↦ (Set.univ : Set F)) L) :=
  isAffinePermutation_mem_permutationAut hL
    (theorem5_lta_subset_affinePerm hL hdec hB hA_tri hA_det b)

end TheoremFive

/-! ### 3. Theorem 9 (`{Ax + b : A invertible, A ∈ M_L} ⊆ Perm_A(L(F_q^m))`) -/

section TheoremNine

private lemma sum_pow_mul_digit_eq {p R : ℕ} :
    ∀ (a : ℕ), a < p ^ R → ∑ r ∈ Finset.range R, p ^ r * (a / p ^ r % p) = a := by
  induction R with
  | zero =>
    intro a ha
    rw [pow_zero, Nat.lt_one_iff] at ha
    rw [Finset.range_zero, Finset.sum_empty, ha]
  | succ R ih =>
    intro a ha
    rw [Finset.sum_range_succ']
    have ha_div : a / p < p ^ R := by
      rw [pow_succ'] at ha
      exact Nat.div_lt_of_lt_mul ha
    have hrest : ∑ x ∈ Finset.range R, p ^ (x + 1) * (a / p ^ (x + 1) % p) = p * (a / p) := by
      have hterm : ∀ x ∈ Finset.range R,
          p ^ (x + 1) * (a / p ^ (x + 1) % p) = p * (p ^ x * ((a / p) / p ^ x % p)) := by
        intro x _
        rw [pow_succ', Nat.div_div_eq_div_mul, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih (a / p) ha_div]
    rw [hrest, pow_zero, Nat.div_one, one_mul]
    exact Nat.div_add_mod a p

private lemma pBorelStep_mul_pow {m p : ℕ} (hp : 2 ≤ p) {L : Set (Fin m → ℕ)}
    {u : Fin m → ℕ} {i j : Fin m} {d r : ℕ} (hd_pos : 0 < d) (hd_lt : d < p)
    (hedge : pBorelEdge p L i j) (hdu : d ≤ u i / p ^ r % p) :
    pBorelStep p L u (pBorelMove u i j (d * p ^ r)) := by
  have hp0 : 0 < p := by omega
  have hdig : Nat.padicDigitLE p (d * p ^ r) (u i) :=
    (Nat.padicDigitLE_single_digit_pow_mul hp0 hd_lt).mpr hdu
  have hle : d * p ^ r ≤ u i := Nat.padicDigitLE_le hp hdig
  have hpos_mul : 0 < d * p ^ r := Nat.mul_pos hd_pos (Nat.pow_pos hp0)
  exact pBorelStep_iff.mpr ⟨i, j, d * p ^ r, hedge, lt_of_lt_of_le hpos_mul hle, hdig, rfl⟩

private lemma div_pow_mod_pBorelMove_of_lt {m p : ℕ} (u : Fin m → ℕ)
    {i j : Fin m} (hij : i ≠ j) {d r : ℕ} (hle : d * p ^ r ≤ u i)
    (k : Fin m) {s : ℕ} (hsr : s < r) :
    pBorelMove u i j (d * p ^ r) k / p ^ s % p = u k / p ^ s % p := by
  simp only [pBorelMove_apply]
  split_ifs with hkj hki hki2
  · exact absurd (hkj.symm.trans hki).symm hij
  · simp only [Nat.sub_zero]
    exact Nat.div_pow_mod_add_mul_pow_of_lt p (u k) d s r hsr
  · simp only [add_zero]
    have hle' : d * p ^ r ≤ u k := hki2 ▸ hle
    have hadd : u k - d * p ^ r + d * p ^ r = u k := Nat.sub_add_cancel hle'
    calc
      (u k - d * p ^ r) / p ^ s % p
          = (u k - d * p ^ r + d * p ^ r) / p ^ s % p :=
            (Nat.div_pow_mod_add_mul_pow_of_lt p (u k - d * p ^ r) d s r hsr).symm
      _ = u k / p ^ s % p := by rw [hadd]
  · simp

private lemma stage_move_exists {m p : ℕ} (hp : 2 ≤ p) (L : Set (Fin m → ℕ)) (r : ℕ) :
    ∀ (M : ℕ) (u : Fin m → ℕ) (D : Fin m → Fin m → ℕ),
      (∑ i : Fin m, ∑ j : Fin m, D i j) ≤ M →
      (∀ i : Fin m, D i i = 0) →
      (∀ i j : Fin m, 0 < D i j → pBorelEdge p L i j) →
      (∀ i : Fin m, ∑ j : Fin m, D i j ≤ u i / p ^ r % p) →
      ∃ u' : Fin m → ℕ,
        IsValidPBorelMovement p L u u' ∧
        (∀ (k : Fin m) (s : ℕ), s < r → u' k / p ^ s % p = u k / p ^ s % p) ∧
        (∀ k : Fin m, (u' k : ℤ) - (u k : ℤ) =
          (p ^ r : ℤ) * ((∑ i : Fin m, (D i k : ℤ)) - ∑ j : Fin m, (D k j : ℤ))) := by
  classical
  have hp0 : 0 < p := by omega
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro u D hM hdiag hedges hrow
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < ∑ j : Fin m, D i j
    by_cases hS_empty : S = ∅
    · have hD0 : ∀ i j : Fin m, D i j = 0 := by
        intro i j
        have hi_not : i ∉ S := hS_empty ▸ Finset.notMem_empty i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi_not
        exact Nat.eq_zero_of_le_zero
          (hi_not ▸ Finset.single_le_sum (f := fun j' ↦ D i j') (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j))
      refine ⟨u, isValidPBorelMovement_refl p L u, fun _ _ _ ↦ rfl, fun k ↦ ?_⟩
      simp [hD0]
    · by_cases hsink : ∃ i ∈ S, ∀ j : Fin m, 0 < D i j → j ∉ S
      · obtain ⟨i₀, hi₀S, hi₀_sink⟩ := hsink
        have hsum_pos : 0 < ∑ j : Fin m, D i₀ j := (Finset.mem_filter.mp hi₀S).2
        have hex_j : ∃ j₀ ∈ (Finset.univ : Finset (Fin m)), D i₀ j₀ ≠ 0 :=
          Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
        obtain ⟨j₀, _, hj₀_ne⟩ := hex_j
        have hj₀_pos : 0 < D i₀ j₀ := Nat.pos_of_ne_zero hj₀_ne
        have hij : i₀ ≠ j₀ := by
          intro h
          subst h
          exact hj₀_ne (hdiag i₀)
        have hj₀_notS : j₀ ∉ S := hi₀_sink j₀ hj₀_pos
        have hj₀_row0 : ∀ t : Fin m, D j₀ t = 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hj₀_notS
          intro t
          exact Nat.eq_zero_of_le_zero
            (hj₀_notS ▸ Finset.single_le_sum (f := fun t' ↦ D j₀ t') (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ t))
        let d : ℕ := D i₀ j₀
        have hd_le_row : d ≤ ∑ j : Fin m, D i₀ j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        have hd_le_dig : d ≤ u i₀ / p ^ r % p := hd_le_row.trans (hrow i₀)
        have hd_lt : d < p := lt_of_le_of_lt hd_le_dig (Nat.mod_lt _ hp0)
        have hdig : Nat.padicDigitLE p (d * p ^ r) (u i₀) :=
          (Nat.padicDigitLE_single_digit_pow_mul hp0 hd_lt).mpr hd_le_dig
        have hle_ui₀ : d * p ^ r ≤ u i₀ := Nat.padicDigitLE_le hp hdig
        let u₁ : Fin m → ℕ := pBorelMove u i₀ j₀ (d * p ^ r)
        let D' : Fin m → Fin m → ℕ := fun i j ↦ if i = i₀ ∧ j = j₀ then 0 else D i j
        have hstep : pBorelStep p L u u₁ :=
          pBorelStep_mul_pow hp hj₀_pos hd_lt (hedges i₀ j₀ hj₀_pos) hd_le_dig
        have hrow_i₀ : ∑ j : Fin m, D' i₀ j + d = ∑ j : Fin m, D i₀ j := by
          rw [← Finset.add_sum_erase _ (fun j ↦ D i₀ j) (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ (fun j ↦ D' i₀ j) (Finset.mem_univ j₀)]
          have h0 : D' i₀ j₀ = 0 := by simp [D']
          have hrest : ∑ j ∈ Finset.univ.erase j₀, D' i₀ j =
              ∑ j ∈ Finset.univ.erase j₀, D i₀ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              simp [D', hne]
          rw [h0, zero_add, hrest, add_comm]
        have hM'_lt : ∑ i : Fin m, ∑ j : Fin m, D' i j < M := by
          have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin m, D' i j =
              ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin m, D i j :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              simp [D', hne]
          have htot : (∑ i : Fin m, ∑ j : Fin m, D' i j) + d =
              ∑ i : Fin m, ∑ j : Fin m, D i j := by
            rw [← Finset.add_sum_erase _ (fun i ↦ ∑ j, D' i j) (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ (fun i ↦ ∑ j, D i j) (Finset.mem_univ i₀), hrest,
              ← hrow_i₀]
            omega
          omega
        have hdiag' : ∀ i : Fin m, D' i i = 0 := fun i ↦ by
          dsimp only [D']
          split_ifs
          · rfl
          · exact hdiag i
        have hedges' : ∀ i j : Fin m, 0 < D' i j → pBorelEdge p L i j := fun i j h ↦ by
          dsimp only [D'] at h
          split_ifs at h
          · omega
          · exact hedges i j h
        have hrow' : ∀ i : Fin m, ∑ j : Fin m, D' i j ≤ u₁ i / p ^ r % p := fun i ↦ by
          by_cases hii₀ : i = i₀
          · subst hii₀
            have hsub_u : u₁ i / p ^ r % p = u i / p ^ r % p - d := by
              have hu1 : u₁ i = u i - d * p ^ r := by
                simp only [u₁, pBorelMove_apply, ↓reduceIte]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero]
              rw [hu1, Nat.div_pow_mod_sub_of_padicDigitLE hp hdig,
                Nat.div_pow_mod_single_digit_pow_mul hp0 hd_lt r,
                ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
            have := hrow i
            omega
          · by_cases hij₀ : i = j₀
            · subst hij₀
              have hsum0 : ∑ j : Fin m, D' i j = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  dsimp only [D']
                  split_ifs <;> simp [hj₀_row0 j]
              rw [hsum0]
              exact Nat.zero_le _
            · have hu1 : u₁ i = u i := by simp [u₁, pBorelMove_apply, hii₀, hij₀]
              have hD' : ∑ j : Fin m, D' i j = ∑ j : Fin m, D i j :=
                Finset.sum_congr rfl fun j _ ↦ by simp [D', hii₀]
              rw [hu1, hD']
              exact hrow i
        obtain ⟨u', hvalid', hdigs', hbal'⟩ :=
          ih (∑ i : Fin m, ∑ j : Fin m, D' i j) hM'_lt u₁ D' le_rfl hdiag' hedges' hrow'
        refine ⟨u', isValidPBorelMovement_trans (isValidPBorelMovement_single hstep) hvalid',
          fun k s hsr ↦ ?_, fun k ↦ ?_⟩
        · rw [hdigs' k s hsr]
          exact div_pow_mod_pBorelMove_of_lt u hij hle_ui₀ k hsr
        · have hstep_bal : (u₁ k : ℤ) - (u k : ℤ) =
              (p ^ r : ℤ) *
                ((if k = j₀ then (d : ℤ) else 0) - (if k = i₀ then (d : ℤ) else 0)) := by
            simp only [u₁, pBorelMove_apply]
            split_ifs with hkj hki hki2
            · exact absurd (hkj.symm.trans hki).symm hij
            · rw [Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
              ring
            · rw [add_zero, Nat.cast_sub (hki2 ▸ hle_ui₀), Nat.cast_mul, Nat.cast_pow]
              ring
            · simp
          have hcol_eq : (∑ i : Fin m, (D i k : ℤ)) =
              (∑ i : Fin m, (D' i k : ℤ)) + (if k = j₀ then (d : ℤ) else 0) := by
            by_cases hkj₀ : k = j₀
            · subst hkj₀
              rw [ite_eq_left rfl,
                ← Finset.add_sum_erase _ (fun i ↦ (D i k : ℤ)) (Finset.mem_univ i₀),
                ← Finset.add_sum_erase _ (fun i ↦ (D' i k : ℤ)) (Finset.mem_univ i₀)]
              have h0 : (D' i₀ k : ℤ) = 0 := by simp [D']
              have hrest : ∑ i ∈ Finset.univ.erase i₀, (D' i k : ℤ) =
                  ∑ i ∈ Finset.univ.erase i₀, (D i k : ℤ) :=
                Finset.sum_congr rfl fun i hi ↦ by simp [D', (Finset.mem_erase.mp hi).1]
              rw [h0, zero_add, hrest, add_comm]
            · rw [ite_eq_right hkj₀, add_zero]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [D', hkj₀]
          have hrow_eq : (∑ j : Fin m, (D k j : ℤ)) =
              (∑ j : Fin m, (D' k j : ℤ)) + (if k = i₀ then (d : ℤ) else 0) := by
            by_cases hki₀ : k = i₀
            · subst hki₀
              rw [ite_eq_left rfl,
                ← Finset.add_sum_erase _ (fun j ↦ (D k j : ℤ)) (Finset.mem_univ j₀),
                ← Finset.add_sum_erase _ (fun j ↦ (D' k j : ℤ)) (Finset.mem_univ j₀)]
              have h0 : (D' k j₀ : ℤ) = 0 := by simp [D']
              have hrest : ∑ j ∈ Finset.univ.erase j₀, (D' k j : ℤ) =
                  ∑ j ∈ Finset.univ.erase j₀, (D k j : ℤ) :=
                Finset.sum_congr rfl fun j hj ↦ by simp [D', (Finset.mem_erase.mp hj).1]
              rw [h0, zero_add, hrest, add_comm]
            · rw [ite_eq_right hki₀, add_zero]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [D', hki₀]
          have hbal_k := hbal' k
          rw [hcol_eq, hrow_eq]
          linarith
      · push Not at hsink
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
        choose next hnext_pos hnext_S using fun (i : S) ↦ hsink i.1 i.2
        let next' : Fin m → Fin m := fun i ↦ if hi : i ∈ S then next ⟨i, hi⟩ else i
        let f : ℕ → Fin m := fun n ↦ Nat.iterate next' n s₀
        have hf_S : ∀ n : ℕ, f n ∈ S ∧ 0 < D (f n) (f (n + 1)) := by
          intro n
          induction n with
          | zero =>
            refine ⟨hs₀, ?_⟩
            simpa [f, next', hs₀] using hnext_pos ⟨s₀, hs₀⟩
          | succ n ihn =>
            have hfS : f (n + 1) ∈ S := by
              have : f (n + 1) = next' (f n) := Function.iterate_succ_apply' next' n s₀
              rw [this]
              simp only [next', ihn.1, ↓reduceDIte]
              exact hnext_S ⟨f n, ihn.1⟩
            refine ⟨hfS, ?_⟩
            have hnext_eq : f (n + 2) = next' (f (n + 1)) :=
              Function.iterate_succ_apply' next' (n + 1) s₀
            rw [hnext_eq]
            simp only [next', hfS, ↓reduceDIte]
            exact hnext_pos ⟨f (n + 1), hfS⟩
        have hex_period : ∃ d₀ : ℕ, 0 < d₀ ∧ ∃ a₀ : ℕ, f a₀ = f (a₀ + d₀) := by
          have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
          obtain ⟨a, b, hab, hfab⟩ :=
            Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (m + 1) ↦ f x.1) hcard
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
          · refine ⟨b.1 - a.1, by omega, a.1, ?_⟩
            rw [Nat.add_sub_cancel' hlt.le]
            exact hfab
          · refine ⟨a.1 - b.1, by omega, b.1, ?_⟩
            rw [Nat.add_sub_cancel' hgt.le]
            exact hfab.symm
        let d₀ : ℕ := Nat.find hex_period
        have hd₀_spec : 0 < d₀ ∧ ∃ a₀ : ℕ, f a₀ = f (a₀ + d₀) := Nat.find_spec hex_period
        have hd₀_pos : 0 < d₀ := hd₀_spec.1
        obtain ⟨a₀, ha₀_eq⟩ := hd₀_spec.2
        have hinj : ∀ t₁ ∈ Finset.Ico a₀ (a₀ + d₀), ∀ t₂ ∈ Finset.Ico a₀ (a₀ + d₀),
            f t₁ = f t₂ → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ hft
          rw [Finset.mem_Ico] at ht₁ ht₂
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_d : t₂ - t₁ < d₀ := by omega
            have hP : 0 < t₂ - t₁ ∧ ∃ a : ℕ, f a = f (a + (t₂ - t₁)) :=
              ⟨by omega, t₁, by rw [Nat.add_sub_cancel' hlt.le]; exact hft⟩
            exact Nat.find_min hex_period hlt_d hP
          · have hlt_d : t₁ - t₂ < d₀ := by omega
            have hP : 0 < t₁ - t₂ ∧ ∃ a : ℕ, f a = f (a + (t₁ - t₂)) :=
              ⟨by omega, t₂, by rw [Nat.add_sub_cancel' hgt.le]; exact hft.symm⟩
            exact Nat.find_min hex_period hlt_d hP
        let D' : Fin m → Fin m → ℕ := fun i j ↦
          if ∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = i ∧ f (t + 1) = j then D i j - 1 else D i j
        have hD'_eq_of_not : ∀ i j : Fin m,
            (¬ ∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = i ∧ f (t + 1) = j) → D' i j = D i j :=
          fun i j h ↦ by dsimp only [D']; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h
        have hD'_eq_of_mem : ∀ i j : Fin m,
            (∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = i ∧ f (t + 1) = j) → D' i j = D i j - 1 :=
          fun i j h ↦ by dsimp only [D']; exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'
        have hD'_le : ∀ i j : Fin m, D' i j ≤ D i j := fun i j ↦ by
          dsimp only [D']
          split_ifs <;> omega
        have hM'_lt : ∑ i : Fin m, ∑ j : Fin m, D' i j < M := by
          have ha₀_mem : a₀ ∈ Finset.Ico a₀ (a₀ + d₀) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          have hpos_edge : 0 < D (f a₀) (f (a₀ + 1)) := (hf_S a₀).2
          have hlt_edge : D' (f a₀) (f (a₀ + 1)) < D (f a₀) (f (a₀ + 1)) := by
            rw [hD'_eq_of_mem _ _ ⟨a₀, ha₀_mem, rfl, rfl⟩]
            omega
          have hrow_lt : ∑ j : Fin m, D' (f a₀) j < ∑ j : Fin m, D (f a₀) j :=
            Finset.sum_lt_sum (fun j _ ↦ hD'_le (f a₀) j)
              ⟨f (a₀ + 1), Finset.mem_univ _, hlt_edge⟩
          have htot_lt : ∑ i : Fin m, ∑ j : Fin m, D' i j < ∑ i : Fin m, ∑ j : Fin m, D i j :=
            Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hD'_le i j)
              ⟨f a₀, Finset.mem_univ _, hrow_lt⟩
          omega
        have hdiag' : ∀ i : Fin m, D' i i = 0 := fun i ↦
          Nat.eq_zero_of_le_zero ((hD'_le i i).trans (hdiag i).le)
        have hedges' : ∀ i j : Fin m, 0 < D' i j → pBorelEdge p L i j := fun i j h ↦
          hedges i j (lt_of_lt_of_le h (hD'_le i j))
        have hrow' : ∀ i : Fin m, ∑ j : Fin m, D' i j ≤ u i / p ^ r % p := fun i ↦
          (Finset.sum_le_sum fun j _ ↦ hD'_le i j).trans (hrow i)
        obtain ⟨u', hvalid', hdigs', hbal'⟩ :=
          ih (∑ i : Fin m, ∑ j : Fin m, D' i j) hM'_lt u D' le_rfl hdiag' hedges' hrow'
        refine ⟨u', hvalid', hdigs', fun k ↦ ?_⟩
        have hbal_k := hbal' k
        have hdiff_eq : (∑ i : Fin m, (D' i k : ℤ)) - (∑ j : Fin m, (D' k j : ℤ)) =
            (∑ i : Fin m, (D i k : ℤ)) - (∑ j : Fin m, (D k j : ℤ)) := by
          by_cases hk : ∃ t₀ ∈ Finset.Ico a₀ (a₀ + d₀), f t₀ = k
          · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hk
            have ht₀_b : a₀ ≤ t₀ ∧ t₀ < a₀ + d₀ := Finset.mem_Ico.mp ht₀_mem
            have hrow_k : ∑ j : Fin m, (D' k j : ℤ) = (∑ j : Fin m, (D k j : ℤ)) - 1 := by
              let j₁ : Fin m := f (t₀ + 1)
              have hj₁_pos : 0 < D k j₁ := ht₀_eq ▸ (hf_S t₀).2
              have hj₁_eq : (D' k j₁ : ℤ) = (D k j₁ : ℤ) - 1 := by
                rw [hD'_eq_of_mem k j₁ ⟨t₀, ht₀_mem, ht₀_eq, rfl⟩]
                omega
              have hrest_eq : ∀ j ∈ Finset.univ.erase j₁, (D' k j : ℤ) = (D k j : ℤ) := by
                intro j hj
                have hne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
                have hno : ¬ ∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = k ∧ f (t + 1) = j := by
                  rintro ⟨t, ht, htk, htj⟩
                  have ht_eq : t = t₀ := hinj t ht t₀ ht₀_mem (htk.trans ht₀_eq.symm)
                  subst ht_eq
                  exact hne htj.symm
                rw [hD'_eq_of_not k j hno]
              rw [← Finset.add_sum_erase _ (fun j ↦ (D' k j : ℤ)) (Finset.mem_univ j₁),
                ← Finset.add_sum_erase _ (fun j ↦ (D k j : ℤ)) (Finset.mem_univ j₁),
                hj₁_eq, Finset.sum_congr rfl hrest_eq]
              ring
            have hcol_k : ∑ i : Fin m, (D' i k : ℤ) = (∑ i : Fin m, (D i k : ℤ)) - 1 := by
              let t₁ : ℕ := if t₀ = a₀ then a₀ + d₀ - 1 else t₀ - 1
              have ht₁_mem : t₁ ∈ Finset.Ico a₀ (a₀ + d₀) := by
                rw [Finset.mem_Ico]
                dsimp only [t₁]
                split_ifs <;> omega
              have ht₁_succ : f (t₁ + 1) = k := by
                dsimp only [t₁]
                split_ifs with hta
                · have hadd : a₀ + d₀ - 1 + 1 = a₀ + d₀ := by omega
                  rw [hadd, ← ha₀_eq, ← hta, ht₀_eq]
                · have hsub : t₀ - 1 + 1 = t₀ := by omega
                  rw [hsub, ht₀_eq]
              let i₁ : Fin m := f t₁
              have hi₁_pos : 0 < D i₁ k := ht₁_succ ▸ (hf_S t₁).2
              have hi₁_eq : (D' i₁ k : ℤ) = (D i₁ k : ℤ) - 1 := by
                rw [hD'_eq_of_mem i₁ k ⟨t₁, ht₁_mem, rfl, ht₁_succ⟩]
                omega
              have hrest_eq : ∀ i ∈ Finset.univ.erase i₁, (D' i k : ℤ) = (D i k : ℤ) := by
                intro i hi
                have hne : i ≠ i₁ := (Finset.mem_erase.mp hi).1
                have hno : ¬ ∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = i ∧ f (t + 1) = k := by
                  rintro ⟨t, ht, hti, htk⟩
                  rw [Finset.mem_Ico] at ht
                  let φt : ℕ := if t + 1 = a₀ + d₀ then a₀ else t + 1
                  have hφt_mem : φt ∈ Finset.Ico a₀ (a₀ + d₀) := by
                    rw [Finset.mem_Ico]
                    dsimp only [φt]
                    split_ifs <;> omega
                  have hfφt : f φt = f t₀ := by
                    dsimp only [φt]
                    split_ifs with hlast
                    · rw [ha₀_eq, ← hlast, htk, ht₀_eq]
                    · rw [htk, ht₀_eq]
                  have hφt_eq : φt = t₀ := hinj φt hφt_mem t₀ ht₀_mem hfφt
                  have htt₁ : t = t₁ := by
                    dsimp only [φt] at hφt_eq
                    dsimp only [t₁]
                    split_ifs at hφt_eq ⊢ <;> omega
                  exact hne (hti.symm.trans (htt₁ ▸ rfl))
                rw [hD'_eq_of_not i k hno]
              rw [← Finset.add_sum_erase _ (fun i ↦ (D' i k : ℤ)) (Finset.mem_univ i₁),
                ← Finset.add_sum_erase _ (fun i ↦ (D i k : ℤ)) (Finset.mem_univ i₁),
                hi₁_eq, Finset.sum_congr rfl hrest_eq]
              ring
            rw [hcol_k, hrow_k]
            ring
          · have hrow_eq : ∑ j : Fin m, (D' k j : ℤ) = ∑ j : Fin m, (D k j : ℤ) :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hno : ¬ ∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = k ∧ f (t + 1) = j :=
                  fun ⟨t, ht, htk, _⟩ ↦ hk ⟨t, ht, htk⟩
                rw [hD'_eq_of_not k j hno]
            have hcol_eq : ∑ i : Fin m, (D' i k : ℤ) = ∑ i : Fin m, (D i k : ℤ) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have hno : ¬ ∃ t ∈ Finset.Ico a₀ (a₀ + d₀), f t = i ∧ f (t + 1) = k := by
                  rintro ⟨t, ht, _, htk⟩
                  rw [Finset.mem_Ico] at ht
                  by_cases hlast : t + 1 = a₀ + d₀
                  · exact hk ⟨a₀, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ha₀_eq ▸ hlast ▸ htk⟩
                  · exact hk ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, htk⟩
                rw [hD'_eq_of_not i k hno]
            rw [hcol_eq, hrow_eq]
        rw [hbal_k, hdiff_eq]

private lemma validPBorelMovement_of_multinomial_coeff {m p : ℕ} [Fact p.Prime]
    {L : Set (Fin m → ℕ)} (hdec : IsDivisibilityClosed L) {ν : Fin m → ℕ} (hν : ν ∈ L)
    (k : Fin m → Option (Fin m) → ℕ)
    (hsum : ∀ i : Fin m, ∑ t : Option (Fin m), k i t = ν i)
    (hmult : ∀ i : Fin m, ¬ p ∣ Nat.multinomial Finset.univ (k i))
    (hedge : ∀ i j : Fin m, 0 < k i (some j) → pBorelEdge p L i j) :
    (fun j : Fin m ↦ ∑ i : Fin m, k i (some j)) ∈ L := by
  have hp : p.Prime := Fact.out
  let v' : Fin m → ℕ := fun i ↦ ∑ j : Fin m, k i (some j)
  let w : Fin m → ℕ := fun j ↦ ∑ i : Fin m, k i (some j)
  have hv'_le : ∀ i : Fin m, v' i ≤ ν i := fun i ↦ by
    have hopt := Fintype.sum_option (k i)
    have hsi := hsum i
    dsimp only [v']
    omega
  have hv'_mem : v' ∈ L := (isDivisibilityClosed_iff.mp hdec) hν hv'_le
  have hdigit_sum : ∀ (i : Fin m) (r : ℕ),
      v' i / p ^ r % p = ∑ j : Fin m, k i (some j) / p ^ r % p := by
    intro i
    have hlt_opt : ∀ r : ℕ, ∑ t : Option (Fin m), k i t / p ^ r % p < p :=
      (Nat.not_prime_dvd_multinomial_iff Finset.univ (k i)).mp (hmult i)
    have hlt_fin : ∀ r : ℕ, ∑ j : Fin m, k i (some j) / p ^ r % p < p := fun r ↦ by
      have hopt := hlt_opt r
      rw [Fintype.sum_option] at hopt
      omega
    have hndvd : ¬ p ∣ Nat.multinomial Finset.univ (fun j : Fin m ↦ k i (some j)) :=
      (Nat.not_prime_dvd_multinomial_iff Finset.univ (fun j : Fin m ↦ k i (some j))).mpr hlt_fin
    exact (Nat.not_prime_dvd_multinomial_iff_eq_sum Finset.univ
      (fun j : Fin m ↦ k i (some j))).mp hndvd
  let B : ℕ := 1 + ∑ i : Fin m, ∑ j : Fin m, k i (some j)
  have hB_pow : B < p ^ B := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le B)
  have hk_lt_pow : ∀ i j : Fin m, k i (some j) < p ^ B := fun i j ↦ by
    have h1 : k i (some j) ≤ ∑ j' : Fin m, k i (some j') :=
      Finset.single_le_sum (f := fun j' ↦ k i (some j')) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j' : Fin m, k i (some j') ≤ ∑ i' : Fin m, ∑ j' : Fin m, k i' (some j') :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, k i' (some j'))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hstage : ∀ n : ℕ, n ≤ B → ∃ u : Fin m → ℕ,
      IsValidPBorelMovement p L v' u ∧
      (∀ (q : Fin m) (t : ℕ), t < B - n → u q / p ^ t % p = v' q / p ^ t % p) ∧
      (∀ q : Fin m, (u q : ℤ) - (v' q : ℤ) =
        ∑ r ∈ Finset.Ico (B - n) B, (p ^ r : ℤ) *
          ((∑ i : Fin m, ((k i (some q) / p ^ r % p : ℕ) : ℤ)) -
            ∑ j : Fin m, ((k q (some j) / p ^ r % p : ℕ) : ℤ))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨v', isValidPBorelMovement_refl p L v', fun _ _ _ ↦ rfl, fun q ↦ ?_⟩
      simp
    | succ n ih =>
      intro hn_le
      obtain ⟨u, hu_valid, hu_digs, hu_bal⟩ := ih (Nat.le_of_succ_le hn_le)
      let r : ℕ := B - (n + 1)
      have hsucc_eq : B - n = r + 1 := by omega
      let D : Fin m → Fin m → ℕ := fun i j ↦ if j = i then 0 else k i (some j) / p ^ r % p
      have hdiag : ∀ i : Fin m, D i i = 0 := fun i ↦ by simp [D]
      have hedges : ∀ i j : Fin m, 0 < D i j → pBorelEdge p L i j := fun i j hij ↦ by
        dsimp only [D] at hij
        split_ifs at hij
        · omega
        · have hk_pos : 0 < k i (some j) := by
            by_contra! hk0
            have h0 : k i (some j) = 0 := Nat.eq_zero_of_le_zero hk0
            simp [h0] at hij
          exact hedge i j hk_pos
      have hrow : ∀ i : Fin m, ∑ j : Fin m, D i j ≤ u i / p ^ r % p := fun i ↦ by
        have hur : u i / p ^ r % p = v' i / p ^ r % p := hu_digs i r (by omega)
        rw [hur, hdigit_sum i r]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [D]
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
      obtain ⟨u', hu'_valid, hu'_digs, hu'_bal⟩ :=
        stage_move_exists hp.two_le L r (∑ i : Fin m, ∑ j : Fin m, D i j) u D le_rfl
          hdiag hedges hrow
      refine ⟨u', isValidPBorelMovement_trans hu_valid hu'_valid, fun q t ht ↦ ?_, fun q ↦ ?_⟩
      · rw [hu'_digs q t ht, hu_digs q t (by omega)]
      · have hcancel : (∑ i : Fin m, (D i q : ℤ)) - (∑ j : Fin m, (D q j : ℤ)) =
            (∑ i : Fin m, ((k i (some q) / p ^ r % p : ℕ) : ℤ)) -
              (∑ j : Fin m, ((k q (some j) / p ^ r % p : ℕ) : ℤ)) := by
          have hcol : (∑ i : Fin m, (D i q : ℤ)) =
              (∑ i : Fin m, ((k i (some q) / p ^ r % p : ℕ) : ℤ)) -
                ((k q (some q) / p ^ r % p : ℕ) : ℤ) := by
            rw [← Finset.add_sum_erase _ (fun i ↦ (D i q : ℤ)) (Finset.mem_univ q),
              ← Finset.add_sum_erase _ (fun i ↦ ((k i (some q) / p ^ r % p : ℕ) : ℤ))
                (Finset.mem_univ q)]
            have h0 : (D q q : ℤ) = 0 := by simp [D]
            have hrest : ∑ i ∈ Finset.univ.erase q, (D i q : ℤ) =
                ∑ i ∈ Finset.univ.erase q, ((k i (some q) / p ^ r % p : ℕ) : ℤ) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hne : q ≠ i := (Finset.mem_erase.mp hi).1.symm
                simp [D, hne]
            rw [h0, zero_add, hrest]
            ring
          have hrow_z : (∑ j : Fin m, (D q j : ℤ)) =
              (∑ j : Fin m, ((k q (some j) / p ^ r % p : ℕ) : ℤ)) -
                ((k q (some q) / p ^ r % p : ℕ) : ℤ) := by
            rw [← Finset.add_sum_erase _ (fun j ↦ (D q j : ℤ)) (Finset.mem_univ q),
              ← Finset.add_sum_erase _ (fun j ↦ ((k q (some j) / p ^ r % p : ℕ) : ℤ))
                (Finset.mem_univ q)]
            have h0 : (D q q : ℤ) = 0 := by simp [D]
            have hrest : ∑ j ∈ Finset.univ.erase q, (D q j : ℤ) =
                ∑ j ∈ Finset.univ.erase q, ((k q (some j) / p ^ r % p : ℕ) : ℤ) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hne : j ≠ q := (Finset.mem_erase.mp hj).1
                simp [D, hne]
            rw [h0, zero_add, hrest]
            ring
          rw [hcol, hrow_z]
          ring
        have hr_lt_B : r < B := by omega
        have hsum_ico := Finset.sum_eq_sum_Ico_succ_bot hr_lt_B
          (fun s ↦ (p ^ s : ℤ) * ((∑ i : Fin m, ((k i (some q) / p ^ s % p : ℕ) : ℤ)) -
            ∑ j : Fin m, ((k q (some j) / p ^ s % p : ℕ) : ℤ)))
        rw [← hsucc_eq] at hsum_ico
        rw [hsum_ico, ← hu_bal q, ← hcancel, ← hu'_bal q]
        ring
  obtain ⟨u, hu_valid, _, hu_bal⟩ := hstage B le_rfl
  have hu_eq_w : u = w := by
    ext q
    have hq := hu_bal q
    have hico : Finset.Ico (B - B) B = Finset.range B := by
      rw [Nat.sub_self]
      exact Nat.Ico_zero_eq_range B
    rw [hico] at hq
    have hsplit : (∑ r ∈ Finset.range B, (p ^ r : ℤ) *
          ((∑ i : Fin m, ((k i (some q) / p ^ r % p : ℕ) : ℤ)) -
            ∑ j : Fin m, ((k q (some j) / p ^ r % p : ℕ) : ℤ))) =
        (∑ i : Fin m, ∑ r ∈ Finset.range B,
            (p ^ r : ℤ) * ((k i (some q) / p ^ r % p : ℕ) : ℤ)) -
          (∑ j : Fin m, ∑ r ∈ Finset.range B,
            (p ^ r : ℤ) * ((k q (some j) / p ^ r % p : ℕ) : ℤ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_comm
    have hreconst_col : ∀ i : Fin m,
        ∑ r ∈ Finset.range B, (p ^ r : ℤ) * ((k i (some q) / p ^ r % p : ℕ) : ℤ) =
          (k i (some q) : ℤ) :=
      fun i ↦ by
        have hnat := sum_pow_mul_digit_eq (k i (some q)) (hk_lt_pow i q)
        exact_mod_cast hnat
    have hreconst_row : ∀ j : Fin m,
        ∑ r ∈ Finset.range B, (p ^ r : ℤ) * ((k q (some j) / p ^ r % p : ℕ) : ℤ) =
          (k q (some j) : ℤ) :=
      fun j ↦ by
        have hnat := sum_pow_mul_digit_eq (k q (some j)) (hk_lt_pow q j)
        exact_mod_cast hnat
    rw [hsplit, Finset.sum_congr rfl (fun i _ ↦ hreconst_col i),
      Finset.sum_congr rfl (fun j _ ↦ hreconst_row j)] at hq
    have hw_cast : (∑ i : Fin m, (k i (some q) : ℤ)) = (w q : ℤ) := by
      simp [w]
    have hv'_cast : (∑ j : Fin m, (k q (some j) : ℤ)) = (v' q : ℤ) := by
      simp [v']
    rw [hw_cast, hv'_cast] at hq
    omega
  change w ∈ L
  rw [← hu_eq_w]
  exact mem_of_isValidPBorelMovement hv'_mem hu_valid

private lemma prod_sum_eq_sum_piFinset {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (t : ι → Finset α) (f : ι → α → R) :
    ∏ i : ι, ∑ a ∈ t i, f i a = ∑ g ∈ Fintype.piFinset t, ∏ i : ι, f i (g i) := by
  classical
  have hs : ∀ s : Finset ι, ∏ i ∈ s, ∑ a ∈ t i, f i a =
      ∑ g ∈ s.pi t, ∏ i ∈ s.attach, f i.1 (g i.1 i.2) := fun s ↦ Finset.prod_sum s t f
  rw [hs Finset.univ]
  refine Finset.sum_bij (fun g hg i ↦ g i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Fintype.mem_piFinset]
    intro i
    exact (Finset.mem_pi.mp hg) i (Finset.mem_univ i)
  · intro g₁ _ g₂ _ heq
    ext i _
    exact congrFun heq i
  · intro g hg
    refine ⟨fun i _ ↦ g i, Finset.mem_pi.mpr fun i _ ↦ Fintype.mem_piFinset.mp hg i, rfl⟩
  · intro g _
    exact Finset.prod_attach Finset.univ (fun i ↦ f i (g i (Finset.mem_univ i)))

/-- **Key invariance lemma for Theorem 9**: if $L$ is closed under divisibility and $A$ is an
$L$-stable matrix over a finite field $F$ (`ringChar F`-stable), then for every $b \in F^m$ and
$x^\nu \in L$, the affine image $T(x^\nu)$ lies in $\mathrm{Span}_F(L)$. -/
theorem lStable_affinePoly_mem_span {F : Type*} [Field F] [Finite F] {m : ℕ}
    {L : Set (Fin m → ℕ)} (hdec : IsDivisibilityClosed L)
    {A : Matrix (Fin m) (Fin m) F} (hstab : IsLStableMatrix (ringChar F) L A)
    (b : Fin m → F) {ν : Fin m → ℕ} (hν : ν ∈ L) :
    affinePoly A b (cartesianMonomial F ν) ∈ cartesianSpanOfExponents F L := by
  classical
  let p : ℕ := ringChar F
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let term : Fin m → Option (Fin m) → MvPolynomial (Fin m) F := fun i t ↦
    Option.elim t (MvPolynomial.C (b i)) (fun j ↦ MvPolynomial.C (A i j) * MvPolynomial.X j)
  have hexpand_row : ∀ i : Fin m,
      ((∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (b i)) ^ ν i =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Option (Fin m))) (ν i),
          (Nat.multinomial Finset.univ k : MvPolynomial (Fin m) F) *
            ∏ t : Option (Fin m), term i t ^ k t := fun i ↦ by
    have hsum_term : (∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) +
        MvPolynomial.C (b i) = ∑ t : Option (Fin m), term i t := by
      rw [Fintype.sum_option, add_comm]
      rfl
    rw [hsum_term, Finset.sum_pow_eq_sum_piAntidiag]
  rw [affinePoly_monomial]
  simp_rw [hexpand_row]
  rw [prod_sum_eq_sum_piFinset]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  rw [Fintype.mem_piFinset] at hg
  let c : F := ∏ i : Fin m,
    (Nat.multinomial Finset.univ (g i) : F) * (b i ^ g i none) * ∏ j : Fin m, A i j ^ g i (some j)
  let w : Fin m → ℕ := fun j ↦ ∑ i : Fin m, g i (some j)
  have hterm_eq : (∏ i : Fin m, (Nat.multinomial Finset.univ (g i) : MvPolynomial (Fin m) F) *
        ∏ t : Option (Fin m), term i t ^ g i t) = c • cartesianMonomial F w := by
    have hrow : ∀ i : Fin m, (Nat.multinomial Finset.univ (g i) : MvPolynomial (Fin m) F) *
        ∏ t : Option (Fin m), term i t ^ g i t =
          MvPolynomial.C ((Nat.multinomial Finset.univ (g i) : F) * (b i ^ g i none) *
            ∏ j : Fin m, A i j ^ g i (some j)) *
            ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ g i (some j) := by
      intro i
      rw [Fintype.prod_option]
      simp only [term, Option.elim_none, Option.elim_some, mul_pow, Finset.prod_mul_distrib,
        map_pow, map_prod, map_natCast, map_mul]
      ring
    rw [Finset.prod_congr rfl (fun i _ ↦ hrow i), Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_comm]
    have hprod_x : (∏ j : Fin m, ∏ i : Fin m,
        (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ g i (some j)) = cartesianMonomial F w := by
      have hpow : ∀ j : Fin m, (∏ i : Fin m,
          (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ g i (some j)) =
            (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ w j := fun j ↦ by
        rw [Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_congr rfl (fun j _ ↦ hpow j), cartesianMonomial_def,
        MvPolynomial.monomial_eq, map_one, one_mul]
      exact (Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm w)
        (fun j e ↦ (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ e) (fun _ ↦ pow_zero _)).symm
    rw [hprod_x, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hterm_eq]
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · have hsum_g : ∀ i : Fin m, ∑ t : Option (Fin m), g i t = ν i := fun i ↦
      (Finset.mem_piAntidiag.mp (hg i)).1
    have hmult_g : ∀ i : Fin m, ¬ p ∣ Nat.multinomial Finset.univ (g i) := by
      intro i hdvd
      have h0 : (Nat.multinomial Finset.univ (g i) : F) = 0 :=
        (CharP.cast_eq_zero_iff F p _).mpr hdvd
      apply hc
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
    have hedge_g : ∀ i j : Fin m, 0 < g i (some j) → pBorelEdge p L i j := by
      intro i j hpos
      have hA_ne : A i j ≠ 0 := by
        intro hA0
        apply hc
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hprod0 : ∏ j' : Fin m, A i j' ^ g i (some j') = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hA0, zero_pow hpos.ne'])
        simp [hprod0]
      by_contra hnot
      exact hA_ne ((isLStableMatrix_iff.mp hstab) i j hnot)
    have hw_mem : w ∈ L :=
      validPBorelMovement_of_multinomial_coeff hdec hν g hsum_g hmult_g hedge_g
    rw [cartesianSpanOfExponents_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨w, hw_mem, rfl⟩)

/-- **Theorem 9**: if $L \subseteq \Delta$ is closed under divisibility
on $\mathbb{F}_q^m$, then every affine transformation $T(x) = Ax + b$ with $A$ invertible and
$L$-stable (`IsLStableMatrix (ringChar F) L A`) is an affine permutation of $L(\mathbb{F}_q^m)$. -/
theorem theorem9_lStable_affinePerm {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents (fun _ : Fin m ↦ (Set.univ : Set F)))
    (hdec : IsDivisibilityClosed L) {A : Matrix (Fin m) (Fin m) F} (hdet : IsUnit A.det)
    (hstab : IsLStableMatrix (ringChar F) L A) (b : Fin m → F) :
    IsAffinePermutation (fun _ : Fin m ↦ (Set.univ : Set F)) L A b :=
  isAffinePermutation_of_span hL (image_cartesianSet_univ_eq A b hdet)
    fun _ hν ↦ lStable_affinePoly_mem_span hdec hstab b hν

/-- Every invertible $L$-stable affine transformation of a decreasing code on $\mathbb{F}_q^m$
induces a permutation automorphism in `TauCeti.permutationAut`. -/
theorem theorem9_lStable_mem_permutationAut {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents (fun _ : Fin m ↦ (Set.univ : Set F)))
    (hdec : IsDivisibilityClosed L) {A : Matrix (Fin m) (Fin m) F} (hdet : IsUnit A.det)
    (hstab : IsLStableMatrix (ringChar F) L A) (b : Fin m → F) :
    LinearEquiv.funCongrLeft F F
        (affinePermEquiv (fun _ : Fin m ↦ (Set.univ : Set F)) A b
          (isAffinePermutation_iff.mp
            (theorem9_lStable_affinePerm hL hdec hdet hstab b)).1) ∈
      permutationAut (cartesianCode (fun _ : Fin m ↦ (Set.univ : Set F)) L) :=
  isAffinePermutation_mem_permutationAut hL
    (theorem9_lStable_affinePerm hL hdec hdet hstab b)

end TheoremNine

/-! ### 4. Example 10: $L$-stability without the Borel property over $\mathbb{F}_9$ -/

section ExampleTen

local instance instFactThreeFullSpace : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Finite type instance on $\mathbb{F}_9 = \mathrm{GaloisField}\, 3\, 2$. -/
local instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite (GaloisField 3 2)

/-- The Galois field $\mathbb{F}_9 = \mathrm{GaloisField}\, 3\, 2$ has cardinality $9$. -/
theorem card_galoisField_three_two :
    Fintype.card (GaloisField 3 2) = 9 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
  norm_num

/-- The ring characteristic of $\mathbb{F}_9 = \mathrm{GaloisField}\, 3\, 2$ is $3$. -/
theorem ringChar_galoisField_three_two :
    ringChar (GaloisField 3 2) = 3 :=
  ringChar.eq_iff.mpr inferInstance

/-- Monomials in two variables of total degree at most $3$. -/
def example10L₁ : Set (Fin 2 → ℕ) :=
  {ν : Fin 2 → ℕ | ∑ i : Fin 2, ν i ≤ 3}

/-- Definitional formula for `example10L₁`. -/
theorem example10L₁_def :
    example10L₁ = {ν : Fin 2 → ℕ | ∑ i : Fin 2, ν i ≤ 3} :=
  (rfl)

/-- Membership characterization for `example10L₁`. -/
@[simp]
theorem mem_example10L₁_iff {ν : Fin 2 → ℕ} :
    ν ∈ example10L₁ ↔ ∑ i : Fin 2, ν i ≤ 3 :=
  Iff.rfl

/-- Degree-$4$ monomials $\{x_2^4, x_1 x_2^3, x_1^3 x_2, x_1^4\}$ in Example 10. -/
def example10L₂ : Set (Fin 2 → ℕ) :=
  ({![0, 4], ![1, 3], ![3, 1], ![4, 0]} : Finset (Fin 2 → ℕ))

/-- Definitional formula for `example10L₂`. -/
theorem example10L₂_def :
    example10L₂ = ({![0, 4], ![1, 3], ![3, 1], ![4, 0]} : Finset (Fin 2 → ℕ)) :=
  (rfl)

/-- Membership characterization for `example10L₂`. -/
@[simp]
theorem mem_example10L₂_iff {ν : Fin 2 → ℕ} :
    ν ∈ example10L₂ ↔ ν = ![0, 4] ∨ ν = ![1, 3] ∨ ν = ![3, 1] ∨ ν = ![4, 0] := by
  simp [example10L₂_def]

/-- Exponent set $L = L_1 \cup L_2$ of Example 10 in $\mathbb{F}_9[x_1, x_2]$. -/
def example10L : Set (Fin 2 → ℕ) :=
  example10L₁ ∪ example10L₂

/-- Definitional formula for `example10L`. -/
theorem example10L_def :
    example10L = example10L₁ ∪ example10L₂ :=
  (rfl)

/-- Membership characterization for `example10L`. -/
@[simp]
theorem mem_example10L_iff {ν : Fin 2 → ℕ} :
    ν ∈ example10L ↔ ν ∈ example10L₁ ∨ ν ∈ example10L₂ :=
  Iff.rfl

/-- Every exponent tuple in `example10L` is reduced over $\mathbb{F}_9$. -/
theorem example10L_subset :
    example10L ⊆
      cartesianReducedExponents (fun _ : Fin 2 ↦ (Set.univ : Set (GaloisField 3 2))) := by
  intro ν hν
  rw [Finset.mem_coe, cartesianReducedExponents_univ_eq_reducedExponents,
    mem_reducedExponents_iff, card_galoisField_three_two]
  intro i
  rcases mem_example10L_iff.mp hν with h1 | h2
  · have hsum := mem_example10L₁_iff.mp h1
    have hi : ν i ≤ ∑ j : Fin 2, ν j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · rcases mem_example10L₂_iff.mp h2 with rfl | rfl | rfl | rfl <;> fin_cases i <;> decide

/-- The exponent set `example10L` is closed under divisibility. -/
theorem example10L_isDivisibilityClosed :
    IsDivisibilityClosed example10L := by
  rw [isDivisibilityClosed_iff]
  intro u v hu hvu
  rcases mem_example10L_iff.mp hu with h1 | h2
  · exact mem_example10L_iff.mpr
      (Or.inl ((isDivisibilityClosed_iff.mp (isDivisibilityClosed_sum_le 3)) h1 hvu))
  · by_cases heq : v = u
    · exact mem_example10L_iff.mpr (Or.inr (heq ▸ h2))
    · have hex : ∃ i : Fin 2, v i < u i := by
        by_contra hall
        push Not at hall
        exact heq (funext fun i ↦ le_antisymm (hvu i) (hall i))
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt : ∑ i : Fin 2, v i < ∑ i : Fin 2, u i :=
        Finset.sum_lt_sum (fun i _ ↦ hvu i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      have hu4 : ∑ i : Fin 2, u i = 4 := by
        rcases mem_example10L₂_iff.mp h2 with rfl | rfl | rfl | rfl <;> decide
      exact mem_example10L_iff.mpr (Or.inl (mem_example10L₁_iff.mpr (by omega)))

/-- `example10L` fails the Borel property because `![2, 2] = borelMove ![1, 3] 1 0 ∉ example10L`. -/
theorem example10L_not_hasBorelProperty :
    ¬ HasBorelProperty example10L := by
  intro hB
  have h13 : (![1, 3] : Fin 2 → ℕ) ∈ example10L :=
    mem_example10L_iff.mpr (Or.inr (mem_example10L₂_iff.mpr (Or.inr (Or.inl rfl))))
  have hmove : borelMove ![1, 3] 1 0 ∈ example10L :=
    hasBorelProperty_iff.mp hB h13 (by decide : (0 : Fin 2) < 1)
      (by decide : 0 < (![1, 3] : Fin 2 → ℕ) 1)
  have heq : borelMove ![1, 3] 1 0 = ![2, 2] := by
    ext k
    simp only [borelMove_apply]
    fin_cases k <;> decide
  rw [heq] at hmove
  rcases mem_example10L_iff.mp hmove with h1 | h2
  · rw [mem_example10L₁_iff, Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    omega
  · rw [mem_example10L₂_iff] at h2
    rcases h2 with h | h | h | h <;> exact absurd h (by decide)

/-- Every lower triangular $2 \times 2$ matrix is `example10L`-stable in characteristic $3$. -/
theorem example10_isLStableMatrix {F : Type*} [Zero F] {A : Matrix (Fin 2) (Fin 2) F}
    (hA : Matrix.IsLowerTriangular A) :
    IsLStableMatrix 3 example10L A := by
  have h10 : pBorelEdge 3 example10L 1 0 := by
    rw [pBorelEdge_iff]
    intro u hu hu1 ℓ hℓ
    have hℓ_le : ℓ ≤ u 1 := Nat.padicDigitLE_le (by decide : 2 ≤ 3) hℓ
    have hmove : pBorelMove u 1 0 ℓ = ![u 0 + ℓ, u 1 - ℓ] := by
      ext k
      simp only [pBorelMove_apply]
      fin_cases k <;> simp
    rcases mem_example10L_iff.mp hu with h1 | h2
    · refine mem_example10L_iff.mpr (Or.inl (mem_example10L₁_iff.mpr ?_))
      rw [sum_pBorelMove hℓ_le]
      exact mem_example10L₁_iff.mp h1
    · refine mem_example10L_iff.mpr (Or.inr (mem_example10L₂_iff.mpr ?_))
      rcases mem_example10L₂_iff.mp h2 with rfl | rfl | rfl | rfl
      · have hℓ4 : ℓ ≤ 4 := by simpa using hℓ_le
        interval_cases ℓ
        · rw [hmove]; exact Or.inl (by ext k; fin_cases k <;> decide)
        · rw [hmove]; exact Or.inr (Or.inl (by ext k; fin_cases k <;> decide))
        · exact absurd hℓ (by decide)
        · rw [hmove]; exact Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> decide)))
        · rw [hmove]; exact Or.inr (Or.inr (Or.inr (by ext k; fin_cases k <;> decide)))
      · have hℓ3 : ℓ ≤ 3 := by simpa using hℓ_le
        interval_cases ℓ
        · rw [hmove]; exact Or.inr (Or.inl (by ext k; fin_cases k <;> decide))
        · exact absurd hℓ (by decide)
        · exact absurd hℓ (by decide)
        · rw [hmove]; exact Or.inr (Or.inr (Or.inr (by ext k; fin_cases k <;> decide)))
      · have hℓ1 : ℓ ≤ 1 := by simpa using hℓ_le
        interval_cases ℓ
        · rw [hmove]; exact Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> decide)))
        · rw [hmove]; exact Or.inr (Or.inr (Or.inr (by ext k; fin_cases k <;> decide)))
      · simp at hu1
  rw [isLStableMatrix_iff]
  intro i j hnot
  fin_cases i <;> fin_cases j
  · exact (hnot (pBorelEdge_self 3 example10L 0)).elim
  · exact hA (by decide : (0 : Fin 2) < 1)
  · exact (hnot h10).elim
  · exact (hnot (pBorelEdge_self 3 example10L 1)).elim

/-- Explicit characteristic-$3$ polynomial formulas for a homogeneous lower triangular affine map
$T(x) = \begin{pmatrix} a & 0 \\ b & c \end{pmatrix} x$ acting on the four degree-$4$ monomials of
`example10L₂` over $\mathbb{F}_9$. -/
theorem example10_explicit_homog_formulas (a b c : GaloisField 3 2) :
    let A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2) := Matrix.of ![![a, 0], ![b, c]]
    let x₀ : MvPolynomial (Fin 2) (GaloisField 3 2) := MvPolynomial.X 0
    let x₁ : MvPolynomial (Fin 2) (GaloisField 3 2) := MvPolynomial.X 1
    affinePoly A 0 (cartesianMonomial (GaloisField 3 2) ![0, 4]) =
      MvPolynomial.C (b ^ 4) * x₀ ^ 4 + MvPolynomial.C (b ^ 3 * c) * x₁ * x₀ ^ 3 +
        MvPolynomial.C (b * c ^ 3) * x₁ ^ 3 * x₀ + MvPolynomial.C (c ^ 4) * x₁ ^ 4 ∧
    affinePoly A 0 (cartesianMonomial (GaloisField 3 2) ![1, 3]) =
      MvPolynomial.C (a * b ^ 3) * x₀ ^ 4 + MvPolynomial.C (a * c ^ 3) * x₀ * x₁ ^ 3 ∧
    affinePoly A 0 (cartesianMonomial (GaloisField 3 2) ![3, 1]) =
      MvPolynomial.C (a ^ 3 * b) * x₀ ^ 4 + MvPolynomial.C (a ^ 3 * c) * x₀ ^ 3 * x₁ ∧
    affinePoly A 0 (cartesianMonomial (GaloisField 3 2) ![4, 0]) =
      MvPolynomial.C (a ^ 4) * x₀ ^ 4 := by
  intro A x₀ x₁
  have h3F : (3 : GaloisField 3 2) = 0 := by
    simpa using CharP.cast_eq_zero (GaloisField 3 2) 3
  have h3 : (3 : MvPolynomial (Fin 2) (GaloisField 3 2)) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (R := GaloisField 3 2)) 3, h3F, map_zero]
  have hpoly : ∀ ν : Fin 2 → ℕ,
      affinePoly A 0 (cartesianMonomial (GaloisField 3 2) ν) =
        (MvPolynomial.C a * x₀) ^ ν 0 * (MvPolynomial.C b * x₀ + MvPolynomial.C c * x₁) ^ ν 1 :=
    fun ν ↦ by
      rw [affinePoly_monomial, Fin.prod_univ_two]
      simp [A, x₀, x₁, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpoly ![0, 4]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero,
      one_mul, map_pow, map_mul]
    have hid : (MvPolynomial.C b * x₀ + MvPolynomial.C c * x₁) ^ 4 -
        (MvPolynomial.C b ^ 4 * x₀ ^ 4 + MvPolynomial.C b ^ 3 * MvPolynomial.C c * x₁ * x₀ ^ 3 +
          MvPolynomial.C b * MvPolynomial.C c ^ 3 * x₁ ^ 3 * x₀ + MvPolynomial.C c ^ 4 * x₁ ^ 4) =
        3 * (MvPolynomial.C b ^ 3 * MvPolynomial.C c * x₁ * x₀ ^ 3 +
          2 * MvPolynomial.C b ^ 2 * MvPolynomial.C c ^ 2 * x₁ ^ 2 * x₀ ^ 2 +
          MvPolynomial.C b * MvPolynomial.C c ^ 3 * x₁ ^ 3 * x₀) := by ring
    exact sub_eq_zero.mp (by rw [hid, h3, zero_mul])
  · rw [hpoly ![1, 3]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one,
      map_pow, map_mul]
    have hid : (MvPolynomial.C a * x₀) * (MvPolynomial.C b * x₀ + MvPolynomial.C c * x₁) ^ 3 -
        (MvPolynomial.C a * MvPolynomial.C b ^ 3 * x₀ ^ 4 +
          MvPolynomial.C a * MvPolynomial.C c ^ 3 * x₀ * x₁ ^ 3) =
        3 * (MvPolynomial.C a * MvPolynomial.C b ^ 2 * MvPolynomial.C c * x₀ ^ 3 * x₁ +
          MvPolynomial.C a * MvPolynomial.C b * MvPolynomial.C c ^ 2 * x₀ ^ 2 * x₁ ^ 2) := by ring
    exact sub_eq_zero.mp (by rw [hid, h3, zero_mul])
  · rw [hpoly ![3, 1]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one,
      map_pow, map_mul]
    ring
  · rw [hpoly ![4, 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero,
      mul_one, map_pow]
    ring

/-- **Example 10 conclusion**: over $\mathbb{F}_9$, every invertible lower triangular affine
transformation $T(x) = Ax + b$ is an affine permutation of `example10L(F₉²)`, even though
`example10L` does not satisfy the Borel property. -/
theorem example10_isAffinePermutation {A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)}
    (hA_tri : Matrix.IsLowerTriangular A) (hA_det : IsUnit A.det) (b : Fin 2 → GaloisField 3 2) :
    IsAffinePermutation (fun _ : Fin 2 ↦ (Set.univ : Set (GaloisField 3 2))) example10L A b := by
  have hstab : IsLStableMatrix (ringChar (GaloisField 3 2)) example10L A := by
    rw [ringChar_galoisField_three_two]
    exact example10_isLStableMatrix hA_tri
  exact theorem9_lStable_affinePerm example10L_subset example10L_isDivisibilityClosed hA_det hstab b

end ExampleTen

end Papers.arxiv_2405_08112

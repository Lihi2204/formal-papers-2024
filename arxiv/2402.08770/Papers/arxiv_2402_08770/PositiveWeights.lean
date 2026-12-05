module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Unitarily equivalent
   bilateral weighted shifts with operator weights", arXiv:2402.08770,
   https://arxiv.org/abs/2402.08770, DOI: https://doi.org/10.7494/OpMath.2024.44.5.651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08770.GeneralCharacterization
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Unitary Equivalence of Bilateral Shifts with Positive Commuting Weights

This module formalizes the diagonal-support and positive-weight results for bilateral weighted
shifts on `ℓ²(ℤ, H)` over `ℂ`, together with the sharp `k`-diagonal example and concrete
non-vacuity witnesses.

## Main declarations

* `nonzeroDiagonals`: the set of diagonals `d : ℤ` on which an operator `U : l2Z H →L[ℂ] l2Z H`
  has a nonzero matrix entry `matrixEntry U i j ≠ 0` with `i - j = d`, measured via `Set.encard`.
* `matrixEntry_add_one_eq_of_comp_bilateralShift_eq`: a unitary operator intertwining two
  bilateral weighted shifts with strictly positive operator weights is constant on diagonals.
* `inner_matrixEntry_zero_col_ne_zero_left`, `inner_matrixEntry_zero_col_ne_zero_right`,
  `zero_col_basis_inner_ne_zero_of_comp_bilateralShift_eq`: every basis vector has nonzero
  correlation with the zeroth column of a constant-diagonal unitary in both directions.
* `exists_perm_inner_matrixEntry_ne_zero_of_constant_diagonals`,
  `exists_perm_inner_matrixEntry_ne_zero_of_comp_bilateralShift_eq`: existence of a matching
  permutation on `Fin 2` and diagonal indices pairing orthonormal bases through column `0`.
* `unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals`: on `ℂ²`, two bilateral
  weighted shifts with commuting strictly positive weights (where the target weights have distinct
  eigenvalues) are unitarily equivalent iff they are intertwined by a unitary with at most `2`
  nonzero diagonals.
* `diagFinOp`, `exampleShiftS`, `exampleShiftT`, `example_exists_unitary_encard_eq`,
  `example_le_encard_nonzeroDiagonals`, `example_unitaryEquivalence_sharp`: construction of a
  pair of unitarily equivalent shifts on `ℂ^k` (`k ≥ 2`) with commuting strictly positive weights
  such that every intertwining unitary has at least `k` nonzero diagonals, realized sharply at `k`.
* `exampleWeights` and concrete non-vacuity instantiations on `ℂ^k` and `ℂ²`.

## Source correspondence

Formalizes the positive-weights portion of Section 3 (`unitary_equivalence.tex`, from the lemma on
constant diagonals of unitaries intertwining shifts with positive weights through the sharp
`k`-diagonal example) of `arXiv:2402.08770`, together with concrete non-vacuity witnesses.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08770

open scoped InnerProduct InnerProductSpace ENNReal ComplexOrder lp
open ContinuousLinearMap

/-! ### Diagonal support of operators on `l2Z H` -/

section NonzeroDiagonals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The set of diagonals `d : ℤ` on which `U : l2Z H →L[ℂ] l2Z H` has at least one nonzero
matrix entry `matrixEntry U i j ≠ 0` with `i - j = d`. -/
def nonzeroDiagonals (U : l2Z H →L[ℂ] l2Z H) : Set ℤ :=
  {d : ℤ | ∃ i j : ℤ, i - j = d ∧ matrixEntry U i j ≠ 0}

/-- Definitional unfolding of `nonzeroDiagonals`. -/
theorem nonzeroDiagonals_def {U : l2Z H →L[ℂ] l2Z H} :
    nonzeroDiagonals U = {d : ℤ | ∃ i j : ℤ, i - j = d ∧ matrixEntry U i j ≠ 0} :=
  rfl

/-- Membership in `nonzeroDiagonals U` in terms of shifted column indices `j + d` and `j`. -/
theorem mem_nonzeroDiagonals_iff {U : l2Z H →L[ℂ] l2Z H} (d : ℤ) :
    d ∈ nonzeroDiagonals U ↔ ∃ j : ℤ, matrixEntry U (j + d) j ≠ 0 := by
  rw [nonzeroDiagonals_def]
  constructor
  · rintro ⟨i, j, rfl, hij⟩
    exact ⟨j, by simpa only [add_sub_cancel] using hij⟩
  · rintro ⟨j, hj⟩
    exact ⟨j + d, j, add_sub_cancel_left j d, hj⟩

/-- Any matrix entry off `nonzeroDiagonals U` vanishes. -/
theorem matrixEntry_eq_zero_of_notMem_nonzeroDiagonals {U : l2Z H →L[ℂ] l2Z H} {i j : ℤ}
    (h : i - j ∉ nonzeroDiagonals U) : matrixEntry U i j = 0 :=
  by_contra fun hne ↦ h ⟨i, j, rfl, hne⟩

/-- An operator constant on unit diagonal shifts (`U_{i+1,j+1} = U_{i,j}`) is constant along every
diagonal shift `k : ℤ`. -/
theorem matrixEntry_add_eq_of_add_one_eq {U : l2Z H →L[ℂ] l2Z H}
    (hc : ∀ i j : ℤ, matrixEntry U (i + 1) (j + 1) = matrixEntry U i j) (i j k : ℤ) :
    matrixEntry U (i + k) (j + k) = matrixEntry U i j := by
  induction k using Int.induction_on with
  | zero => simp only [add_zero]
  | succ k ih =>
    rw [← add_assoc, ← add_assoc, hc, ih]
  | pred k ih =>
    have hstep : matrixEntry U (i + (-(k : ℤ) - 1)) (j + (-(k : ℤ) - 1)) =
        matrixEntry U (i + (-(k : ℤ) - 1) + 1) (j + (-(k : ℤ) - 1) + 1) :=
      (hc _ _).symm
    have hi : i + (-(k : ℤ) - 1) + 1 = i + -(k : ℤ) := by ring
    have hj : j + (-(k : ℤ) - 1) + 1 = j + -(k : ℤ) := by ring
    rwa [hi, hj, ih] at hstep

/-- An operator constant on diagonals reduces every matrix entry `(i, j)` to column `0` entry
`(i - j, 0)`. -/
theorem matrixEntry_eq_sub_zero_of_add_one_eq {U : l2Z H →L[ℂ] l2Z H}
    (hc : ∀ i j : ℤ, matrixEntry U (i + 1) (j + 1) = matrixEntry U i j) (i j : ℤ) :
    matrixEntry U i j = matrixEntry U (i - j) 0 := by
  have h := matrixEntry_add_eq_of_add_one_eq hc i j (-j)
  simpa only [sub_eq_add_neg, add_neg_cancel] using h.symm

/-- For an operator constant on diagonals, diagonal `d` is nonzero iff `matrixEntry U d 0 ≠ 0`. -/
theorem mem_nonzeroDiagonals_iff_of_constant {U : l2Z H →L[ℂ] l2Z H}
    (hc : ∀ i j : ℤ, matrixEntry U (i + 1) (j + 1) = matrixEntry U i j) (d : ℤ) :
    d ∈ nonzeroDiagonals U ↔ matrixEntry U d 0 ≠ 0 := by
  rw [mem_nonzeroDiagonals_iff]
  constructor
  · rintro ⟨j, hj⟩
    rwa [matrixEntry_eq_sub_zero_of_add_one_eq hc, add_sub_cancel_left] at hj
  · intro h0
    exact ⟨0, by simpa only [zero_add] using h0⟩

/-- Cardinality upper bound on `nonzeroDiagonals U` from inclusion in `s : Finset ℤ`. -/
theorem encard_nonzeroDiagonals_le_of_subset {U : l2Z H →L[ℂ] l2Z H} {s : Finset ℤ}
    (hs : nonzeroDiagonals U ⊆ (s : Set ℤ)) :
    (nonzeroDiagonals U).encard ≤ s.card :=
  (Set.encard_le_encard hs).trans (Set.encard_coe_eq_coe_finsetCard s).le

/-- Any operator of diagonal form has at most `1` nonzero diagonal. -/
theorem encard_nonzeroDiagonals_le_one_of_isDiagonalForm [CompleteSpace H]
    {U : l2Z H →L[ℂ] l2Z H} (hU : IsDiagonalForm U) :
    (nonzeroDiagonals U).encard ≤ 1 := by
  obtain ⟨k, hk⟩ := isDiagonalForm_iff.1 hU
  have hsub : nonzeroDiagonals U ⊆ ({k} : Set ℤ) := by
    rintro d ⟨i, j, rfl, hij⟩
    by_contra hne
    exact hij (hk i j hne)
  simpa only [Set.encard_singleton] using Set.encard_le_encard hsub

end NonzeroDiagonals

/-! ### Constant diagonals for unitaries intertwining shifts with positive weights -/

section ConstantDiagonals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary operator intertwining two bilateral weighted shifts with strictly positive weights is
constant on diagonals: `matrixEntry U (i + 1) (j + 1) = matrixEntry U i j`. -/
theorem matrixEntry_add_one_eq_of_comp_bilateralShift_eq
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (i j : ℤ) :
    matrixEntry U (i + 1) (j + 1) = matrixEntry U i j := by
  have hmod := comp_modulus_eq_modulus_comp_of_mem_unitary hU hUST
  rw [bilateralShift_modulus, bilateralShift_modulus] at hmod
  have hdiagS : diagOp (fun k ↦ (S (k + 1)).modulus) (hS.shift 1).modulus =
      diagOp (fun k ↦ S (k + 1)) (hS.shift 1) :=
    diagOp_congr (funext fun k ↦ (hpS (k + 1)).modulus_eq) _ _
  have hdiagT : diagOp (fun k ↦ (T (k + 1)).modulus) (hT.shift 1).modulus =
      diagOp (fun k ↦ T (k + 1)) (hT.shift 1) :=
    diagOp_congr (funext fun k ↦ (hpT (k + 1)).modulus_eq) _ _
  rw [hdiagS, hdiagT] at hmod
  have hm := (comp_diagOp_eq_iff U _ _ (hS.shift 1) (hT.shift 1)).1 hmod i j
  have hi := (comp_bilateralShift_eq_iff U S T hS hT).1 hUST i j
  exact (hpS (j + 1)).isQuasiInvertible.eq_of_comp_eq (hi.trans hm.symm)

/-- A unitary operator intertwining two bilateral weighted shifts with strictly positive weights is
constant along every integer diagonal shift `k : ℤ`. -/
theorem matrixEntry_add_eq_of_comp_bilateralShift_eq
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (i j k : ℤ) :
    matrixEntry U (i + k) (j + k) = matrixEntry U i j :=
  matrixEntry_add_eq_of_add_one_eq
    (matrixEntry_add_one_eq_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST) i j k

/-- Reduction of every matrix entry `(i, j)` of a unitary intertwining shifts with strictly
positive weights to the zeroth column entry `(i - j, 0)`. -/
theorem matrixEntry_eq_sub_zero_of_comp_bilateralShift_eq
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (i j : ℤ) :
    matrixEntry U i j = matrixEntry U (i - j) 0 :=
  matrixEntry_eq_sub_zero_of_add_one_eq
    (matrixEntry_add_one_eq_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST) i j

/-- Intertwining relation between the `i`-th entry of the zeroth column of `U` and the weights
`S k` and `T (i + k)`. -/
theorem matrixEntry_zero_col_comp_weight_eq
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (i k : ℤ) :
    matrixEntry U i 0 ∘L S k = T (i + k) ∘L matrixEntry U i 0 := by
  have hi := (comp_bilateralShift_eq_iff U S T hS hT).1 hUST (i + k - 1) (k - 1)
  have hL : matrixEntry U (i + k - 1 + 1) (k - 1 + 1) = matrixEntry U i 0 := by
    rw [matrixEntry_eq_sub_zero_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST]
    exact congrArg (fun m ↦ matrixEntry U m 0) (by ring)
  have hR : matrixEntry U (i + k - 1) (k - 1) = matrixEntry U i 0 := by
    rw [matrixEntry_eq_sub_zero_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST]
    exact congrArg (fun m ↦ matrixEntry U m 0) (by ring)
  have hk1 : k - 1 + 1 = k := by ring
  have hik : i + k - 1 + 1 = i + k := by ring
  rwa [hL, hR, hk1, hik] at hi

end ConstantDiagonals

/-! ### Zeroth-column correlation lemmas and Hall-type bijection on `ℂ²` -/

section DimTwoLemmas

private theorem exists_inner_basis_ne_zero {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (w : OrthonormalBasis ι ℂ H)
    {y : H} (hy : y ≠ 0) : ∃ k : ι, ⟪y, w k⟫_ℂ ≠ 0 := by
  by_contra h
  push Not at h
  apply hy
  rw [← w.sum_repr' y]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hwk : ⟪w k, y⟫_ℂ = 0 := inner_eq_zero_symm.2 (h k)
  rw [hwk, zero_smul]

private theorem exists_matrixEntry_zero_col_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    {x : H} (hx : ‖x‖ = 1) : ∃ i : ℤ, matrixEntry U i 0 x ≠ 0 := by
  have hnorm : ‖U (lp.single 2 0 x)‖ = 1 := by
    simpa only [colOp_apply, hx] using norm_colOp_apply hU 0 x
  have htsum : ∑' i : ℤ, ‖matrixEntry U i 0 x‖ ^ 2 = 1 := by
    rw [← norm_sq_apply_eq_tsum_matrixEntry U 0 x, hnorm, one_pow]
  by_contra hzero
  push Not at hzero
  have hsum0 : ∑' i : ℤ, ‖matrixEntry U i 0 x‖ ^ 2 = 0 := by
    simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero]
  rw [hsum0] at htsum
  exact zero_ne_one htsum

/-- Left basis correlation for column `0` of any unitary on `l2Z (EuclideanSpace ℂ (Fin 2))`. -/
theorem inner_matrixEntry_zero_col_ne_zero_left
    {U : l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))}
    (hU : U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))))
    (v w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (j : Fin 2) :
    ∃ (k : Fin 2) (i : ℤ), ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_matrixEntry_zero_col_ne_zero hU (v.norm_eq_one j)
  obtain ⟨k, hk⟩ := exists_inner_basis_ne_zero w hi
  exact ⟨k, i, hk⟩

/-- Right basis correlation for column `0` of any unitary on `l2Z (EuclideanSpace ℂ (Fin 2))`
that is constant on diagonals. -/
theorem inner_matrixEntry_zero_col_ne_zero_right
    {U : l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))}
    (hU : U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))))
    (hconst : ∀ i j : ℤ, matrixEntry U (i + 1) (j + 1) = matrixEntry U i j)
    (v w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (k : Fin 2) :
    ∃ (j : Fin 2) (i : ℤ), ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0 := by
  have hUadj :
      U† ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))) := by
    simpa only [← star_eq_adjoint] using Unitary.star_mem hU
  obtain ⟨i₀, hi₀⟩ := exists_matrixEntry_zero_col_ne_zero hUadj (w.norm_eq_one k)
  rw [matrixEntry_adjoint, matrixEntry_eq_sub_zero_of_add_one_eq hconst 0 i₀, zero_sub] at hi₀
  obtain ⟨j, hj⟩ := exists_inner_basis_ne_zero v hi₀
  refine ⟨j, -i₀, ?_⟩
  intro hzero
  apply hj
  rw [inner_eq_zero_symm, adjoint_inner_right]
  exact hzero

/-- Combined zeroth-column basis correlation lemma for a unitary intertwining two bilateral shifts
on `ℂ²` with strictly positive weights (generalizing the paper statement to strictly positive
weights and arbitrary orthonormal bases). -/
theorem zero_col_basis_inner_ne_zero_of_comp_bilateralShift_eq
    {S T : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    {U : l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))}
    (hU : U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U)
    (v w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) :
    (∀ j : Fin 2, ∃ (k : Fin 2) (i : ℤ), ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0) ∧
      (∀ k : Fin 2, ∃ (j : Fin 2) (i : ℤ), ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0) :=
  ⟨inner_matrixEntry_zero_col_ne_zero_left hU v w,
    inner_matrixEntry_zero_col_ne_zero_right hU
      (matrixEntry_add_one_eq_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST) v w⟩

private theorem exists_perm_of_inner_ne_zero
    {U : l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))}
    {v w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))}
    (hL : ∀ j : Fin 2, ∃ (k : Fin 2) (i : ℤ), ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0)
    (hR : ∀ k : Fin 2, ∃ (j : Fin 2) (i : ℤ), ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 2)) (τ : Fin 2 → ℤ),
      ∀ j : Fin 2, ⟪matrixEntry U (τ j) 0 (v j), w (σ j)⟫_ℂ ≠ 0 := by
  let P : Fin 2 → Fin 2 → Prop := fun j k ↦ ∃ i : ℤ, ⟪matrixEntry U i 0 (v j), w k⟫_ℂ ≠ 0
  have hL0 : P 0 0 ∨ P 0 1 := by
    obtain ⟨k, hk⟩ := hL 0
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have hL1 : P 1 0 ∨ P 1 1 := by
    obtain ⟨k, hk⟩ := hL 1
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have hR0 : P 0 0 ∨ P 1 0 := by
    obtain ⟨j, hj⟩ := hR 0
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  have hR1 : P 0 1 ∨ P 1 1 := by
    obtain ⟨j, hj⟩ := hR 1
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  have hmatch : ∃ σ : Equiv.Perm (Fin 2), ∀ j : Fin 2, P j (σ j) := by
    by_cases h00 : P 0 0
    · by_cases h11 : P 1 1
      · refine ⟨Equiv.refl (Fin 2), fun j ↦ ?_⟩
        fin_cases j <;> assumption
      · have h10 : P 1 0 := hL1.resolve_right h11
        have h01 : P 0 1 := hR1.resolve_right h11
        refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
        fin_cases j
        · simpa using h01
        · simpa using h10
    · have h01 : P 0 1 := hL0.resolve_left h00
      have h10 : P 1 0 := hR0.resolve_left h00
      refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
      fin_cases j
      · simpa using h01
      · simpa using h10
  obtain ⟨σ, hσ⟩ := hmatch
  choose τ hτ using hσ
  exact ⟨σ, τ, hτ⟩

/-- Existence of a permutation `σ : Equiv.Perm (Fin 2)` and diagonal offsets `τ : Fin 2 → ℤ`
pairing orthonormal bases through column `0` of a constant-diagonal unitary. -/
theorem exists_perm_inner_matrixEntry_ne_zero_of_constant_diagonals
    {U : l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))}
    (hU : U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))))
    (hconst : ∀ i j : ℤ, matrixEntry U (i + 1) (j + 1) = matrixEntry U i j)
    (v w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) :
    ∃ (σ : Equiv.Perm (Fin 2)) (τ : Fin 2 → ℤ),
      ∀ j : Fin 2, ⟪matrixEntry U (τ j) 0 (v j), w (σ j)⟫_ℂ ≠ 0 :=
  exists_perm_of_inner_ne_zero
    (inner_matrixEntry_zero_col_ne_zero_left hU v w)
    (inner_matrixEntry_zero_col_ne_zero_right hU hconst v w)

/-- Existence of a permutation `σ : Equiv.Perm (Fin 2)` and diagonal offsets `τ : Fin 2 → ℤ`
pairing orthonormal bases through column `0` of a unitary intertwining two bilateral shifts on
`ℂ²` with strictly positive weights. -/
theorem exists_perm_inner_matrixEntry_ne_zero_of_comp_bilateralShift_eq
    {S T : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    {U : l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))}
    (hU : U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U)
    (v w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) :
    ∃ (σ : Equiv.Perm (Fin 2)) (τ : Fin 2 → ℤ),
      ∀ j : Fin 2, ⟪matrixEntry U (τ j) 0 (v j), w (σ j)⟫_ℂ ≠ 0 := by
  have hcorr := zero_col_basis_inner_ne_zero_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST v w
  exact exists_perm_of_inner_ne_zero hcorr.1 hcorr.2

end DimTwoLemmas

/-! ### Shared finite-dimensional column-builder helper for `ℂ^k` -/

section ColBasisMapHelper

private noncomputable def colBasisMap {k : ℕ}
    (v w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → ℤ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k)) :=
  ∑ j : Fin k, coordSingleZ (τ j) ∘L (innerSL ℂ (v j)).smulRight (w (σ j))

private theorem colBasisMap_apply {k : ℕ}
    (v w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → ℤ) (x : EuclideanSpace ℂ (Fin k)) :
    colBasisMap v w σ τ x =
      ∑ j : Fin k, ⟪v j, x⟫_ℂ • coordSingleZ (τ j) (w (σ j)) := by
  rw [colBasisMap, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [comp_apply, smulRight_apply, map_smul]
  rfl

private theorem colBasisMap_apply_basis {k : ℕ}
    (v w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → ℤ) (j₀ : Fin k) :
    colBasisMap v w σ τ (v j₀) = coordSingleZ (τ j₀) (w (σ j₀)) := by
  rw [colBasisMap_apply, Finset.sum_eq_single j₀]
  · rw [v.inner_eq_one, one_smul]
  · intro j _ hj
    rw [v.inner_eq_zero hj, zero_smul]
  · intro hmem
    exact (hmem (Finset.mem_univ j₀)).elim

private theorem isometry_colBasisMap {k : ℕ}
    (v w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → ℤ) :
    Isometry (colBasisMap v w σ τ) := by
  refine (AddMonoidHomClass.isometry_iff_norm (colBasisMap v w σ τ)).2 fun x ↦ ?_
  have hortho : ∀ j₁ j₂ : Fin k,
      ⟪coordSingleZ (τ j₁) (w (σ j₁)), coordSingleZ (τ j₂) (w (σ j₂))⟫_ℂ =
        if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · rw [ite_eq_left rfl, coordSingleZ_apply, lp.inner_single_left,
        lp.single_apply_self, w.inner_eq_one]
    · rw [ite_eq_right hj, coordSingleZ_apply, coordSingleZ_apply, lp.inner_single_left,
        lp.single_apply]
      rcases eq_or_ne (τ j₁) (τ j₂) with hτ | hτ
      · rw [hτ, Pi.single_eq_same]
        exact w.inner_eq_zero (σ.injective.ne hj)
      · rw [Pi.single_eq_of_ne hτ]
        exact inner_zero_right _
  have hinner : ⟪colBasisMap v w σ τ x, colBasisMap v w σ τ x⟫_ℂ =
      ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [colBasisMap_apply, sum_inner]
    have hterm : ∀ j₁ : Fin k,
        ⟪⟪v j₁, x⟫_ℂ • coordSingleZ (τ j₁) (w (σ j₁)),
          ∑ j₂ : Fin k, ⟪v j₂, x⟫_ℂ • coordSingleZ (τ j₂) (w (σ j₂))⟫_ℂ =
          ((‖⟪v j₁, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro j₁
      rw [inner_sum, Finset.sum_eq_single j₁]
      · rw [inner_smul_left, inner_smul_right, hortho j₁ j₁, ite_eq_left rfl, mul_one,
          Complex.conj_mul', ← Complex.ofReal_pow]
      · intro j₂ _ hj₂
        rw [inner_smul_left, inner_smul_right, hortho j₁ j₂, ite_eq_right hj₂.symm, mul_zero,
          mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ j₁)).elim
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, v.sum_sq_norm_inner_right x]
  have hsq : ‖colBasisMap v w σ τ x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem posProd_apply_eigenvector {k : ℕ}
    {T : ℤ → EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)}
    (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i)) (hcT : ∀ i j : ℤ, Commute (T i) (T j))
    (w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (lamT : ℤ → Fin k → ℂ) (hw : ∀ i r, T i (w r) = lamT i r • w r)
    (a : ℤ) (n : ℕ) (r : Fin k) :
    ∃ c : ℂ, c ≠ 0 ∧ posProd T a n (w r) = c • w r := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp only [posProd_zero, one_apply_eq_self, one_smul]⟩
  | succ n ih =>
    obtain ⟨c, _, hc⟩ := ih
    have hinj := (posProd_isStrictPositiveOp hpT hcT a (n + 1)).injective
    have hne_w : w r ≠ 0 := by
      intro h0
      have hn := w.norm_eq_one r
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hne : posProd T a (n + 1) (w r) ≠ 0 := by
      intro h0
      exact hne_w (hinj (h0.trans (map_zero _).symm))
    have hval : posProd T a (n + 1) (w r) = (c * lamT (a + n + 1) r) • w r := by
      rw [posProd_succ, comp_apply, hc, map_smul, hw, smul_smul]
    refine ⟨c * lamT (a + n + 1) r, fun h0 ↦ hne ?_, hval⟩
    rw [hval, h0, zero_smul]

private theorem shiftPow_colBasisMap_apply_basis {k : ℕ}
    {T : ℤ → EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)}
    (hT : IsUniformlyBounded T) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    (hcT : ∀ i j : ℤ, Commute (T i) (T j))
    (v w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (lamT : ℤ → Fin k → ℂ) (hw : ∀ i r, T i (w r) = lamT i r • w r)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → ℤ) (m : ℤ) (j : Fin k) :
    ∃ c : ℂ, c ≠ 0 ∧
      shiftPow (bilateralShift T hT) m (colBasisMap v w σ τ (v j)) =
        coordSingleZ (τ j + m) (c • w (σ j)) := by
  rw [colBasisMap_apply_basis, coordSingleZ_apply, shiftPow_bilateralShift_single]
  split_ifs with hm1 hm2
  · obtain ⟨c, hc0, hc⟩ := posProd_apply_eigenvector hpT hcT w lamT hw (τ j) m.toNat (σ j)
    exact ⟨c, hc0, by rw [hc, coordSingleZ_apply]⟩
  · obtain ⟨c, hc0, hc⟩ :=
      posProd_apply_eigenvector hpT hcT w lamT hw (τ j + m) (-m).toNat (σ j)
    have hadj : (posProd T (τ j + m) (-m).toNat)† = posProd T (τ j + m) (-m).toNat :=
      (posProd_isStrictPositiveOp hpT hcT (τ j + m) (-m).toNat).isSelfAdjoint.adjoint_eq
    exact ⟨c, hc0, by rw [hadj, hc, coordSingleZ_apply]⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨1, one_ne_zero, by simp only [add_zero, one_smul, coordSingleZ_apply]⟩

private theorem exists_unitary_of_colBasisMap {k : ℕ}
    {S T : ℤ → EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    (hcS : ∀ i j : ℤ, Commute (S i) (S j)) (hcT : ∀ i j : ℤ, Commute (T i) (T j))
    (v w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)))
    (lamS lamT : ℤ → Fin k → ℂ)
    (hv : ∀ i j, S i (v j) = lamS i j • v j) (hw : ∀ i r, T i (w r) = lamT i r • w r)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → ℤ)
    (hmatch : ∀ i j, lamT (τ j + i) (σ j) = lamS i j) :
    ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift S hS = bilateralShift T hT ∘L U ∧
        colOp U 0 = colBasisMap v w σ τ := by
  let U₀ := colBasisMap v w σ τ
  have hU₀ : Isometry U₀ := isometry_colBasisMap v w σ τ
  have hweight : ∀ i : ℤ,
      U₀ ∘L S i = diagOp (fun r ↦ T (r + i)) (hT.shift i) ∘L U₀ := by
    intro i
    refine ContinuousLinearMap.coe_injective (v.toBasis.ext fun j ↦ ?_)
    change U₀ (S i (v j)) = diagOp (fun r ↦ T (r + i)) (hT.shift i) (U₀ (v j))
    rw [hv i j, map_smul, colBasisMap_apply_basis, coordSingleZ_apply, diagOp_single,
      hw (τ j + i) (σ j), hmatch i j, ← lp.single_smul]
  have hPosProd : ∀ n : ℕ,
      U₀ ∘L posProd S 0 n =
        diagOp (fun r ↦ posProd T r n) (posProd_isUniformlyBounded hT n) ∘L U₀ := by
    intro n
    induction n with
    | zero =>
      simp only [posProd_zero, one_def, diagOp_id, id_comp, comp_id]
    | succ n ih =>
      rw [posProd_succ, zero_add, ← comp_assoc, hweight (n + 1), comp_assoc, ih, ← comp_assoc,
        diagOp_comp]
      refine congrArg (· ∘L U₀) (diagOp_congr (funext fun r ↦ ?_) _ _)
      rw [posProd_succ, add_assoc]
  have hNegProd : ∀ n : ℕ,
      U₀ ∘L posProd S (-n) n =
        diagOp (fun r ↦ posProd T (r - n) n)
          ((posProd_isUniformlyBounded hT n).comp_index (· - n)) ∘L U₀ := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, sub_zero, posProd_zero, one_def, diagOp_id, id_comp,
        comp_id]
    | succ n ih =>
      have hidxS : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      have hidxT : ∀ r : ℤ, r - ((n + 1 : ℕ) : ℤ) + 1 = r - (n : ℤ) := fun r ↦ by push_cast; ring
      rw [posProd_succ_left, hidxS, ← comp_assoc, ih, comp_assoc, hweight (-(n : ℤ)),
        ← comp_assoc, diagOp_comp]
      refine congrArg (· ∘L U₀) (diagOp_congr (funext fun r ↦ ?_) _ _)
      rw [posProd_succ_left, hidxT r, sub_eq_add_neg]
  have hPos : ∀ n : ℕ, 1 ≤ n →
      U₀ ∘L (posProd S 0 n).modulus =
        diagOp (fun r ↦ (posProd T r n).modulus) (posProd_isUniformlyBounded hT n).modulus ∘L
          U₀ := by
    intro n _
    rw [(posProd_isStrictPositiveOp hpS hcS 0 n).modulus_eq,
      diagOp_congr (funext fun r ↦ (posProd_isStrictPositiveOp hpT hcT r n).modulus_eq) _ _]
    exact hPosProd n
  have hNeg : ∀ n : ℕ, 1 ≤ n →
      U₀ ∘L ((posProd S (-n) n)†).modulus =
        diagOp (fun r ↦ ((posProd T (r - n) n)†).modulus)
          ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀ := by
    intro n _
    have hSmod : ((posProd S (-n) n)†).modulus = posProd S (-n) n := by
      rw [(posProd_isStrictPositiveOp hpS hcS (-n) n).isSelfAdjoint.adjoint_eq,
        (posProd_isStrictPositiveOp hpS hcS (-n) n).modulus_eq]
    have hTmod : ∀ r : ℤ, ((posProd T (r - n) n)†).modulus = posProd T (r - n) n := fun r ↦ by
      rw [(posProd_isStrictPositiveOp hpT hcT (r - n) n).isSelfAdjoint.adjoint_eq,
        (posProd_isStrictPositiveOp hpT hcT (r - n) n).modulus_eq]
    rw [hSmod, diagOp_congr (funext hTmod) _ _]
    exact hNegProd n
  have hWand : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ →
      (shiftPow (bilateralShift T hT) m₁ ∘L U₀).range ⟂
        (shiftPow (bilateralShift T hT) m₂ ∘L U₀).range := by
    intro m₁ m₂ hm
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change ⟪shiftPow (bilateralShift T hT) m₁ (U₀ x),
      shiftPow (bilateralShift T hT) m₂ (U₀ y)⟫_ℂ = 0
    rw [← v.sum_repr' x, ← v.sum_repr' y, map_sum, map_sum, map_sum, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right]
    obtain ⟨c₁, _, hc₁⟩ := shiftPow_colBasisMap_apply_basis hT hpT hcT v w lamT hw σ τ m₁ j₁
    obtain ⟨c₂, _, hc₂⟩ := shiftPow_colBasisMap_apply_basis hT hpT hcT v w lamT hw σ τ m₂ j₂
    change _ * (_ * ⟪shiftPow (bilateralShift T hT) m₁ (U₀ (v j₁)),
      shiftPow (bilateralShift T hT) m₂ (U₀ (v j₂))⟫_ℂ) = 0
    rw [hc₁, hc₂, coordSingleZ_apply, coordSingleZ_apply, lp.inner_single_left, lp.single_apply]
    rcases eq_or_ne (τ j₁ + m₁) (τ j₂ + m₂) with hidx | hidx
    · rw [hidx, Pi.single_eq_same]
      have hjne : j₁ ≠ j₂ := by
        intro heq
        subst heq
        exact hm (by omega)
      rw [inner_smul_left, inner_smul_right, w.inner_eq_zero (σ.injective.ne hjne), mul_zero,
        mul_zero, mul_zero, mul_zero]
    · rw [Pi.single_eq_of_ne hidx, inner_zero_right, mul_zero, mul_zero]
  have hSpan :
      (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    have hmem : ∀ n : ℤ, coordSingleZ n (y n) ∈
        (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure := by
      intro n
      have hy : coordSingleZ n (y n) =
          ∑ j : Fin k, ⟪w (σ j), y n⟫_ℂ • coordSingleZ n (w (σ j)) := by
        have hsum : ∑ j : Fin k, ⟪w (σ j), y n⟫_ℂ • w (σ j) = y n := by
          rw [Equiv.sum_comp σ fun r ↦ ⟪w r, y n⟫_ℂ • w r, w.sum_repr']
        calc coordSingleZ n (y n)
            = coordSingleZ n (∑ j : Fin k, ⟪w (σ j), y n⟫_ℂ • w (σ j)) := by rw [hsum]
          _ = ∑ j : Fin k, ⟪w (σ j), y n⟫_ℂ • coordSingleZ n (w (σ j)) := by
            simp only [map_sum, map_smul]
      rw [hy]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (n - τ j) ?_)
      obtain ⟨c, hc0, hc⟩ :=
        shiftPow_colBasisMap_apply_basis hT hpT hcT v w lamT hw σ τ (n - τ j) j
      have hidx : τ j + (n - τ j) = n := by ring
      rw [hidx] at hc
      refine ⟨c⁻¹ • v j, ?_⟩
      change shiftPow (bilateralShift T hT) (n - τ j) (U₀ (c⁻¹ • v j)) = coordSingleZ n (w (σ j))
      rw [map_smul, map_smul, hc, map_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (lp.hasSum_single ENNReal.ofNat_ne_top y)
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ hmem n)
  exact exists_unitary_comp_bilateralShift_eq_and_colOp_zero_eq hS hT
    (fun i ↦ (hpS i).isQuasiInvertible) (fun i ↦ (hpT i).isQuasiInvertible)
    hU₀ hPos hNeg hWand hSpan

end ColBasisMapHelper

/-! ### Two-dimensional theorem: at most two nonzero diagonals -/

section DimTwoTheorem

private theorem ne_eigenvalues_basis_of_exists_distinct
    {T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (w : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    (lam : Fin 2 → ℂ) (hw : ∀ r, T (w r) = lam r • w r)
    (heig : ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧
      Module.End.HasEigenvalue T.toLinearMap μ₁ ∧
      Module.End.HasEigenvalue T.toLinearMap μ₂) :
    lam 0 ≠ lam 1 := by
  intro heq
  obtain ⟨μ₁, μ₂, hne, hμ₁, hμ₂⟩ := heig
  have hscalar : ∀ x : EuclideanSpace ℂ (Fin 2), T x = lam 0 • x := by
    intro x
    calc T x
        = T (∑ r : Fin 2, ⟪w r, x⟫_ℂ • w r) := by rw [w.sum_repr' x]
      _ = ∑ r : Fin 2, (lam 0 * ⟪w r, x⟫_ℂ) • w r := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, hw r]
          have hr : lam r = lam 0 := by fin_cases r <;> simp [heq]
          rw [hr, smul_smul, mul_comm]
      _ = lam 0 • ∑ r : Fin 2, ⟪w r, x⟫_ℂ • w r := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_smul]
      _ = lam 0 • x := by rw [w.sum_repr' x]
  have huniq : ∀ μ : ℂ, Module.End.HasEigenvalue T.toLinearMap μ → μ = lam 0 := by
    intro μ hμ
    obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
    have hz1 : T z = μ • z := hz.apply_eq_smul
    rw [hscalar z] at hz1
    exact (smul_left_injective ℂ hz.2 hz1).symm
  exact hne ((huniq μ₁ hμ₁).trans (huniq μ₂ hμ₂).symm)

/-- On `ℂ²`, two bilateral weighted shifts with commuting strictly positive weights (such that
each target weight `T j` has two distinct eigenvalues) are unitarily equivalent if and only if
they are intertwined by a unitary operator having at most `2` nonzero diagonals (generalizing the
paper statement by not requiring distinct eigenvalues for each `S j`). -/
theorem unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals
    {S T : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hpS : ∀ i : ℤ, IsStrictPositiveOp (S i)) (hpT : ∀ i : ℤ, IsStrictPositiveOp (T i))
    (hcS : ∀ i j : ℤ, Commute (S i) (S j)) (hcT : ∀ i j : ℤ, Commute (T i) (T j))
    (heigT : ∀ j : ℤ, ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧
      Module.End.HasEigenvalue (T j).toLinearMap μ₁ ∧
      Module.End.HasEigenvalue (T j).toLinearMap μ₂) :
    IsUnitarilyEquivalent (bilateralShift T hT) (bilateralShift S hS) ↔
      ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))),
        U ∘L bilateralShift S hS = bilateralShift T hT ∘L U ∧
          (nonzeroDiagonals U).encard ≤ 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, hUST⟩
    have hnS : ∀ i : ℤ, IsStarNormal (S i).toLinearMap := fun i ↦
      ((ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff (S i)).2
        (hpS i).isSelfAdjoint).isStarNormal
    have hnT : ∀ i : ℤ, IsStarNormal (T i).toLinearMap := fun i ↦
      ((ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff (T i)).2
        (hpT i).isSelfAdjoint).isStarNormal
    have hcS_lm : Pairwise fun i j : ℤ ↦ Commute (S i).toLinearMap (S j).toLinearMap :=
      fun i j _ ↦ by
        dsimp only
        rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp,
          ← mul_def, ← mul_def, (hcS i j).eq]
    have hcT_lm : Pairwise fun i j : ℤ ↦ Commute (T i).toLinearMap (T j).toLinearMap :=
      fun i j _ ↦ by
        dsimp only
        rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp,
          ← mul_def, ← mul_def, (hcT i j).eq]
    have hcard : Fintype.card (Fin 2) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by simp
    obtain ⟨v, lamS, hv_lm⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (fun i : ℤ ↦ (S i).toLinearMap) hnS hcS_lm hcard
    obtain ⟨w, lamT, hw_lm⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (fun i : ℤ ↦ (T i).toLinearMap) hnT hcT_lm hcard
    have hv : ∀ (i : ℤ) (j : Fin 2), S i (v j) = lamS i j • v j := hv_lm
    have hw : ∀ (i : ℤ) (r : Fin 2), T i (w r) = lamT i r • w r := hw_lm
    obtain ⟨σ, τ, hστ⟩ :=
      exists_perm_inner_matrixEntry_ne_zero_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST v w
    have hTne : ∀ m : ℤ, lamT m 0 ≠ lamT m 1 := fun m ↦
      ne_eigenvalues_basis_of_exists_distinct w (lamT m) (hw m) (heigT m)
    have hcol_smul : ∀ j : Fin 2, ∃ μ : ℂ, μ ≠ 0 ∧
        matrixEntry U (τ j) 0 (v j) = μ • w (σ j) := by
      intro j
      let y := matrixEntry U (τ j) 0 (v j)
      have hlam_eq : ∀ r : Fin 2,
          lamT (τ j + 0) r * ⟪w r, y⟫_ℂ = lamS 0 j * ⟪w r, y⟫_ℂ := by
        intro r
        have hinter := congrArg (fun M ↦ M (v j))
          (matrixEntry_zero_col_comp_weight_eq hS hT hpS hpT hU hUST (τ j) 0)
        simp only [comp_apply] at hinter
        rw [hv 0 j, map_smul] at hinter
        have hlhs : ⟪w r, T (τ j + 0) y⟫_ℂ = lamT (τ j + 0) r * ⟪w r, y⟫_ℂ := by
          calc ⟪w r, T (τ j + 0) y⟫_ℂ
              = ⟪w r, T (τ j + 0) (∑ q : Fin 2, ⟪w q, y⟫_ℂ • w q)⟫_ℂ := by rw [w.sum_repr' y]
            _ = ∑ q : Fin 2, ⟪w r, (⟪w q, y⟫_ℂ * lamT (τ j + 0) q) • w q⟫_ℂ := by
                rw [map_sum, inner_sum]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [map_smul, hw (τ j + 0) q, smul_smul]
            _ = lamT (τ j + 0) r * ⟪w r, y⟫_ℂ := by
                rw [Finset.sum_eq_single r]
                · rw [inner_smul_right, w.inner_eq_one, mul_one, mul_comm]
                · intro q _ hq
                  rw [inner_smul_right, w.inner_eq_zero hq.symm, mul_zero]
                · intro hmem
                  exact (hmem (Finset.mem_univ r)).elim
        have hrhs : ⟪w r, lamS 0 j • y⟫_ℂ = lamS 0 j * ⟪w r, y⟫_ℂ := inner_smul_right _ _ _
        have hinner := congrArg (fun z ↦ ⟪w r, z⟫_ℂ) hinter
        rw [hrhs, hlhs] at hinner
        exact hinner.symm
      have hμ0 : ⟪w (σ j), y⟫_ℂ ≠ 0 := fun h0 ↦ hστ j (inner_eq_zero_symm.1 h0)
      have hlam_s : lamT (τ j + 0) (σ j) = lamS 0 j := mul_right_cancel₀ hμ0 (hlam_eq (σ j))
      refine ⟨⟪w (σ j), y⟫_ℂ, hμ0, ?_⟩
      have hy_sum : ∑ q : Fin 2, ⟪w q, y⟫_ℂ • w q = y := w.sum_repr' y
      rw [Finset.sum_eq_single (σ j)] at hy_sum
      · exact hy_sum.symm
      · intro r _ hr
        have hdiff : (lamT (τ j + 0) r - lamT (τ j + 0) (σ j)) * ⟪w r, y⟫_ℂ = 0 := by
          rw [sub_mul, hlam_eq r, hlam_s, sub_self]
        have hne_eig : lamT (τ j + 0) r - lamT (τ j + 0) (σ j) ≠ 0 := by
          rw [sub_ne_zero]
          have h01 := hTne (τ j + 0)
          have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
          intro heq
          apply hr
          rcases hcases r with rfl | rfl <;> rcases hcases (σ j) with hσ | hσ
          · exact hσ.symm
          · exact absurd (hσ ▸ heq) h01
          · exact absurd (hσ ▸ heq).symm h01
          · exact hσ.symm
        rw [(mul_eq_zero.1 hdiff).resolve_left hne_eig, zero_smul]
      · intro hmem
        exact (hmem (Finset.mem_univ (σ j))).elim
    have hmatch : ∀ i : ℤ, ∀ j : Fin 2, lamT (τ j + i) (σ j) = lamS i j := by
      intro i j
      obtain ⟨μ, hμ0, hμ⟩ := hcol_smul j
      have hinter := congrArg (fun M ↦ M (v j))
        (matrixEntry_zero_col_comp_weight_eq hS hT hpS hpT hU hUST (τ j) i)
      simp only [comp_apply] at hinter
      rw [hv i j, map_smul, hμ, map_smul, hw (τ j + i) (σ j), smul_smul, smul_smul] at hinter
      have hw_ne : w (σ j) ≠ 0 := by
        intro h0
        have hn := w.norm_eq_one (σ j)
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hsc : lamS i j * μ = μ * lamT (τ j + i) (σ j) := smul_left_injective ℂ hw_ne hinter
      exact (mul_left_cancel₀ hμ0 (by rw [← hsc, mul_comm])).symm
    obtain ⟨U', hU', hU'ST, hcol0⟩ := exists_unitary_of_colBasisMap hS hT hpS hpT hcS hcT v w lamS
      lamT hv hw σ τ hmatch
    refine ⟨U', hU', hU'ST, ?_⟩
    have hconst' := matrixEntry_add_one_eq_of_comp_bilateralShift_eq hS hT hpS hpT hU' hU'ST
    have hsub : nonzeroDiagonals U' ⊆ (({τ 0, τ 1} : Finset ℤ) : Set ℤ) := by
      intro d hd
      rw [mem_nonzeroDiagonals_iff_of_constant hconst'] at hd
      by_contra hdmem
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hdmem
      apply hd
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [matrixEntry_eq_coordProjZ_comp_colOp, hcol0, comp_apply, coordProjZ_apply,
        colBasisMap_apply, Fin.sum_univ_two, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
        coordSingleZ_apply, coordSingleZ_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hdmem.1,
        Pi.single_eq_of_ne hdmem.2, smul_zero, smul_zero, add_zero, zero_apply]
    have hcard_le : (({τ 0, τ 1} : Finset ℤ).card : ℕ∞) ≤ 2 := by
      exact_mod_cast (Finset.card_le_two (a := τ 0) (b := τ 1))
    exact (encard_nonzeroDiagonals_le_of_subset hsub).trans hcard_le
  · rintro ⟨U, hU, hUST, _⟩
    exact ⟨U, hU, hUST⟩

end DimTwoTheorem

/-! ### Sharp `k`-diagonal example and diagonal operators on `ℂ^k` -/

section DiagFinOp

/-- Diagonal linear operator on `EuclideanSpace ℂ (Fin k)` scaling coordinate `i` by `d i`. -/
noncomputable def diagFinOp {k : ℕ} (d : Fin k → ℂ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
      map_add' := fun x y ↦ by
        ext i
        change d i * (x i + y i) = d i * x i + d i * y i
        ring
      map_smul' := fun c x ↦ by
        ext i
        change d i * (c * x i) = c * (d i * x i)
        ring }
    ‖d‖
    (fun x ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg d) (norm_nonneg x))).1 ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖d i * x i‖ ^ 2 ≤ ‖d‖ ^ 2 * ‖x i‖ ^ 2
      rw [norm_mul, mul_pow]
      gcongr
      exact norm_le_pi_norm d i)

/-- Coordinatewise action of `diagFinOp`. -/
@[simp]
theorem diagFinOp_apply {k : ℕ} (d : Fin k → ℂ) (x : EuclideanSpace ℂ (Fin k)) (i : Fin k) :
    diagFinOp d x i = d i * x i :=
  rfl

/-- Action of `diagFinOp d` on the standard orthonormal basis vectors of
`EuclideanSpace ℂ (Fin k)`. -/
theorem diagFinOp_basisFun {k : ℕ} (d : Fin k → ℂ) (i : Fin k) :
    diagFinOp d (EuclideanSpace.basisFun (Fin k) ℂ i) =
      d i • EuclideanSpace.basisFun (Fin k) ℂ i := by
  ext j
  change d j * (EuclideanSpace.basisFun (Fin k) ℂ i j) =
    d i * (EuclideanSpace.basisFun (Fin k) ℂ i j)
  simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rcases eq_or_ne j i with rfl | hij
  · simp only [ite_true, mul_one]
  · rw [ite_eq_right hij, mul_zero, mul_zero]

/-- Operator norm bound on `diagFinOp d` in terms of `‖d‖`. -/
theorem norm_diagFinOp_le {k : ℕ} (d : Fin k → ℂ) : ‖diagFinOp d‖ ≤ ‖d‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg d) _

/-- Operator norm bound on `diagFinOp d` from a uniform entrywise bound `∀ i, ‖d i‖ ≤ C`. -/
theorem norm_diagFinOp_le_of_forall_le {k : ℕ} {d : Fin k → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : Fin k, ‖d i‖ ≤ C) : ‖diagFinOp d‖ ≤ C :=
  (norm_diagFinOp_le d).trans ((pi_norm_le_iff_of_nonneg hC0).2 hC)

/-- Composition of two `diagFinOp` operators is the `diagFinOp` of the pointwise products. -/
@[simp]
theorem diagFinOp_comp {k : ℕ} (d₁ d₂ : Fin k → ℂ) :
    diagFinOp d₁ ∘L diagFinOp d₂ = diagFinOp (fun i ↦ d₁ i * d₂ i) := by
  ext x i
  simp only [comp_apply, diagFinOp_apply, mul_assoc]

/-- The `diagFinOp` with constant `1` entries is the identity operator `1`. -/
@[simp]
theorem diagFinOp_one {k : ℕ} : diagFinOp (fun _ : Fin k ↦ (1 : ℂ)) = 1 := by
  ext x i
  simp only [diagFinOp_apply, one_mul, one_apply_eq_self]

/-- Any two `diagFinOp` operators commute. -/
theorem diagFinOp_commute {k : ℕ} (d₁ d₂ : Fin k → ℂ) :
    Commute (diagFinOp d₁) (diagFinOp d₂) := by
  rw [Commute, SemiconjBy, mul_def, mul_def, diagFinOp_comp, diagFinOp_comp]
  refine congrArg diagFinOp (funext fun i ↦ mul_comm (d₁ i) (d₂ i))

/-- A `diagFinOp` with strictly positive real diagonal entries is strictly positive. -/
theorem diagFinOp_isStrictPositiveOp {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i : Fin k, 0 < r i) :
    IsStrictPositiveOp (diagFinOp fun i ↦ (r i : ℂ)) := by
  intro x hx
  have hre_pos : 0 < ∑ i : Fin k, r i * ‖x i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, x i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (by ext i; exact h0 i)
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hr i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, ?_⟩
    exact mul_pos (hr i₀) (sq_pos_iff.2 (norm_ne_zero_iff.2 hi₀))
  have hinner : ⟪diagFinOp (fun i ↦ (r i : ℂ)) x, x⟫_ℂ =
      ((∑ i : Fin k, r i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪(r i : ℂ) • x i, x i⟫_ℂ = ((r i * ‖x i‖ ^ 2 : ℝ) : ℂ)
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hinner, Complex.pos_iff]
  exact ⟨by simpa only [Complex.ofReal_re] using hre_pos, (Complex.ofReal_im _).symm⟩

/-- A `diagFinOp` with nowhere-zero diagonal entries is a unit in the operator algebra. -/
theorem diagFinOp_isUnit_of_ne_zero {k : ℕ} {d : Fin k → ℂ} (hd : ∀ i : Fin k, d i ≠ 0) :
    IsUnit (diagFinOp d) := by
  refine ⟨⟨diagFinOp d, diagFinOp (fun i ↦ (d i)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [mul_def, diagFinOp_comp]
    simpa only [mul_inv_cancel₀ (hd _)] using diagFinOp_one (k := k)
  · rw [mul_def, diagFinOp_comp]
    simpa only [inv_mul_cancel₀ (hd _)] using diagFinOp_one (k := k)

end DiagFinOp

section SharpExample

/-- Weight sequence `S_n` for the sharp `k`-diagonal example, diagonal with entries `x n i`. -/
noncomputable def exampleShiftS {k : ℕ} (x : ℤ → Fin k → ℝ) (n : ℤ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  diagFinOp fun i ↦ (x n i : ℂ)

/-- Weight sequence `T_n` for the sharp `k`-diagonal example, diagonal with entries
`x (n - ((i : ℤ) + 1)) i`. -/
noncomputable def exampleShiftT {k : ℕ} (x : ℤ → Fin k → ℝ) (n : ℤ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  diagFinOp fun i ↦ (x (n - ((i : ℤ) + 1)) i : ℂ)

/-- Strict positivity of `exampleShiftS x n` when `x` is strictly positive. -/
theorem exampleShiftS_isStrictPositiveOp {k : ℕ} {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i) (n : ℤ) :
    IsStrictPositiveOp (exampleShiftS x n) :=
  diagFinOp_isStrictPositiveOp (hx_pos n)

/-- Strict positivity of `exampleShiftT x n` when `x` is strictly positive. -/
theorem exampleShiftT_isStrictPositiveOp {k : ℕ} {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i) (n : ℤ) :
    IsStrictPositiveOp (exampleShiftT x n) :=
  diagFinOp_isStrictPositiveOp fun i ↦ hx_pos (n - ((i : ℤ) + 1)) i

/-- Uniform boundedness of `exampleShiftS x` when `x` is positive and bounded above. -/
theorem exampleShiftS_isUniformlyBounded {k : ℕ} {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i)
    (hx_bdd : BddAbove (Set.range (Function.uncurry x))) :
    IsUniformlyBounded (exampleShiftS x) := by
  obtain ⟨C, hC⟩ := hx_bdd
  refine isUniformlyBounded_iff.2 ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
  refine norm_diagFinOp_le_of_forall_le (le_max_right _ _) fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hx_pos n i).le]
  exact (hC ⟨(n, i), rfl⟩).trans (le_max_left _ _)

/-- Uniform boundedness of `exampleShiftT x` when `x` is positive and bounded above. -/
theorem exampleShiftT_isUniformlyBounded {k : ℕ} {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i)
    (hx_bdd : BddAbove (Set.range (Function.uncurry x))) :
    IsUniformlyBounded (exampleShiftT x) := by
  obtain ⟨C, hC⟩ := hx_bdd
  refine isUniformlyBounded_iff.2 ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
  refine norm_diagFinOp_le_of_forall_le (le_max_right _ _) fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hx_pos (n - ((i : ℤ) + 1)) i).le]
  exact (hC ⟨(n - ((i : ℤ) + 1), i), rfl⟩).trans (le_max_left _ _)

/-- Existence of a unitary intertwining `exampleShiftS x` and `exampleShiftT x` with exactly `k`
nonzero diagonals. -/
theorem example_exists_unitary_encard_eq {k : ℕ} {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i)
    (hx_bdd : BddAbove (Set.range (Function.uncurry x))) :
    ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS x) (exampleShiftS_isUniformlyBounded hx_pos hx_bdd) =
        bilateralShift (exampleShiftT x) (exampleShiftT_isUniformlyBounded hx_pos hx_bdd) ∘L U ∧
        (nonzeroDiagonals U).encard = k := by
  let hS := exampleShiftS_isUniformlyBounded hx_pos hx_bdd
  let hT := exampleShiftT_isUniformlyBounded hx_pos hx_bdd
  let hpS := exampleShiftS_isStrictPositiveOp hx_pos
  let hpT := exampleShiftT_isStrictPositiveOp hx_pos
  let e := EuclideanSpace.basisFun (Fin k) ℂ
  let τ : Fin k → ℤ := fun j ↦ (j : ℤ) + 1
  have hmatch : ∀ (i : ℤ) (j : Fin k),
      ((x (τ j + i - ((j : ℤ) + 1)) j : ℝ) : ℂ) = (x i j : ℂ) := fun i j ↦ by
    congr 2
    dsimp only [τ]
    ring
  obtain ⟨U, hU, hUST, hcol0⟩ := exists_unitary_of_colBasisMap hS hT hpS hpT
    (fun i j ↦ diagFinOp_commute _ _) (fun i j ↦ diagFinOp_commute _ _)
    e e (fun i j ↦ (x i j : ℂ)) (fun i j ↦ (x (i - ((j : ℤ) + 1)) j : ℂ))
    (fun i j ↦ diagFinOp_basisFun _ j) (fun i j ↦ diagFinOp_basisFun _ j)
    (Equiv.refl (Fin k)) τ hmatch
  refine ⟨U, hU, hUST, ?_⟩
  have hconst := matrixEntry_add_one_eq_of_comp_bilateralShift_eq hS hT hpS hpT hU hUST
  let Simg : Finset ℤ := Finset.univ.image τ
  have hdiag_eq : nonzeroDiagonals U = (Simg : Set ℤ) := by
    ext d
    rw [mem_nonzeroDiagonals_iff_of_constant hconst, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hd
      by_contra hnot
      apply hd
      refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun j ↦ ?_)
      have hdj : d ≠ τ j := fun h ↦ hnot ⟨j, Finset.mem_univ _, h.symm⟩
      change matrixEntry U d 0 (e j) = 0
      rw [matrixEntry_eq_coordProjZ_comp_colOp, hcol0, comp_apply, coordProjZ_apply,
        colBasisMap_apply_basis, coordSingleZ_apply, lp.single_apply, Pi.single_eq_of_ne hdj]
    · rintro ⟨j, _, rfl⟩
      intro h0
      have hv := congrArg (fun M : _ →L[ℂ] _ ↦ M (e j)) h0
      rw [matrixEntry_eq_coordProjZ_comp_colOp, hcol0, comp_apply, coordProjZ_apply,
        colBasisMap_apply_basis, coordSingleZ_apply, lp.single_apply_self, zero_apply,
        Equiv.refl_apply] at hv
      have hnorm : ‖e j‖ = 1 := e.norm_eq_one j
      rw [hv, norm_zero] at hnorm
      exact zero_ne_one hnorm
  have hτ_inj : Function.Injective τ := fun a b hab ↦
    Fin.ext (Int.ofNat.inj (add_right_cancel hab))
  rw [hdiag_eq, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hτ_inj,
    Finset.card_univ, Fintype.card_fin]

/-- Universal lower bound: every unitary intertwining `exampleShiftS x` and `exampleShiftT x` has
at least `k` nonzero diagonals when the real weights `x` are strictly positive and pairwise
distinct. -/
theorem example_le_encard_nonzeroDiagonals {k : ℕ} {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i)
    (hx_inj : Function.Injective (Function.uncurry x))
    (hx_bdd : BddAbove (Set.range (Function.uncurry x)))
    {U : l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))}
    (hU : U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))))
    (hUST : U ∘L bilateralShift (exampleShiftS x) (exampleShiftS_isUniformlyBounded hx_pos hx_bdd) =
      bilateralShift (exampleShiftT x) (exampleShiftT_isUniformlyBounded hx_pos hx_bdd) ∘L U) :
    (k : ℕ∞) ≤ (nonzeroDiagonals U).encard := by
  let hS := exampleShiftS_isUniformlyBounded hx_pos hx_bdd
  let hT := exampleShiftT_isUniformlyBounded hx_pos hx_bdd
  let hpS := exampleShiftS_isStrictPositiveOp hx_pos
  let hpT := exampleShiftT_isStrictPositiveOp hx_pos
  let e := EuclideanSpace.basisFun (Fin k) ℂ
  let τ : Fin k → ℤ := fun j ↦ (j : ℤ) + 1
  have hmem : ∀ j : Fin k, τ j ∈ nonzeroDiagonals U := by
    intro j
    obtain ⟨d, hd⟩ := exists_matrixEntry_zero_col_ne_zero hU (e.norm_eq_one j)
    have hdj : d = τ j := by
      obtain ⟨i, hi⟩ : ∃ i : Fin k, matrixEntry U d 0 (e j) i ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hd (by ext i; exact h0 i)
      have hinter := congrArg (fun M ↦ (M (e j)) i)
        (matrixEntry_zero_col_comp_weight_eq hS hT hpS hpT hU hUST d 0)
      have hS0 : exampleShiftS x 0 (e j) = (x 0 j : ℂ) • e j := diagFinOp_basisFun _ j
      rw [comp_apply, hS0, map_smul, comp_apply] at hinter
      change (x 0 j : ℂ) * matrixEntry U d 0 (e j) i =
        (x (d + 0 - ((i : ℤ) + 1)) i : ℂ) * matrixEntry U d 0 (e j) i at hinter
      have heq_c : (x 0 j : ℂ) = (x (d + 0 - ((i : ℤ) + 1)) i : ℂ) :=
        mul_right_cancel₀ hi hinter
      have heq_r : x 0 j = x (d + 0 - ((i : ℤ) + 1)) i := Complex.ofReal_injective heq_c
      have hpair : ((0 : ℤ), j) = (d + 0 - ((i : ℤ) + 1), i) := hx_inj heq_r
      have hij : j = i := congrArg Prod.snd hpair
      have hfst : (0 : ℤ) = d + 0 - ((i : ℤ) + 1) := congrArg Prod.fst hpair
      subst hij
      dsimp only [τ]
      omega
    subst hdj
    rw [mem_nonzeroDiagonals_iff]
    exact ⟨0, by simpa only [zero_add] using fun h0 ↦ hd (by rw [h0, zero_apply])⟩
  let Simg : Finset ℤ := Finset.univ.image τ
  have hsub : (Simg : Set ℤ) ⊆ nonzeroDiagonals U := by
    rintro d hd
    rw [Finset.mem_coe, Finset.mem_image] at hd
    obtain ⟨j, _, rfl⟩ := hd
    exact hmem j
  have hτ_inj : Function.Injective τ := fun a b hab ↦
    Fin.ext (Int.ofNat.inj (add_right_cancel hab))
  have hcard : (Simg.card : ℕ∞) = k := by
    rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard hsub

/-- Sharp `k`-diagonal example: for `k ≥ 2` and positive, pairwise distinct, uniformly bounded
weights `x : ℤ → Fin k → ℝ`, the shifts `exampleShiftS x` and `exampleShiftT x` are unitarily
equivalent via a unitary with exactly `k` nonzero diagonals, every intertwining unitary has at least
`k` nonzero diagonals, and no intertwining unitary has at most `k - 1` nonzero diagonals. -/
theorem example_unitaryEquivalence_sharp {k : ℕ} (hk : 2 ≤ k) {x : ℤ → Fin k → ℝ}
    (hx_pos : ∀ (n : ℤ) (i : Fin k), 0 < x n i)
    (hx_inj : Function.Injective (Function.uncurry x))
    (hx_bdd : BddAbove (Set.range (Function.uncurry x))) :
    (∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS x) (exampleShiftS_isUniformlyBounded hx_pos hx_bdd) =
        bilateralShift (exampleShiftT x) (exampleShiftT_isUniformlyBounded hx_pos hx_bdd) ∘L U ∧
        (nonzeroDiagonals U).encard = k ∧ (k : ℕ∞) ≤ (nonzeroDiagonals U).encard) ∧
    (∀ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS x) (exampleShiftS_isUniformlyBounded hx_pos hx_bdd) =
        bilateralShift (exampleShiftT x) (exampleShiftT_isUniformlyBounded hx_pos hx_bdd) ∘L U →
      (k : ℕ∞) ≤ (nonzeroDiagonals U).encard) ∧
    (¬ ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS x) (exampleShiftS_isUniformlyBounded hx_pos hx_bdd) =
        bilateralShift (exampleShiftT x) (exampleShiftT_isUniformlyBounded hx_pos hx_bdd) ∘L U ∧
        (nonzeroDiagonals U).encard ≤ ((k - 1 : ℕ) : ℕ∞)) := by
  obtain ⟨U₀, hU₀, hU₀ST, hcard⟩ := example_exists_unitary_encard_eq hx_pos hx_bdd
  have hlb : ∀ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS x) (exampleShiftS_isUniformlyBounded hx_pos hx_bdd) =
        bilateralShift (exampleShiftT x) (exampleShiftT_isUniformlyBounded hx_pos hx_bdd) ∘L U →
      (k : ℕ∞) ≤ (nonzeroDiagonals U).encard := fun U hU hUST ↦
    example_le_encard_nonzeroDiagonals hx_pos hx_inj hx_bdd hU hUST
  refine ⟨⟨U₀, hU₀, hU₀ST, hcard, hcard.symm.le⟩, hlb, ?_⟩
  rintro ⟨U, hU, hUST, hle⟩
  have hge := hlb U hU hUST
  have hnat : k ≤ k - 1 := Nat.cast_le.1 (hge.trans hle)
  have hlt : k - 1 < k := Nat.sub_lt (lt_of_lt_of_le (by norm_num) hk) Nat.one_pos
  exact Nat.not_le_of_lt hlt hnat

end SharpExample

/-! ### Concrete non-vacuity and inhabitation witnesses -/

section NonVacuityWitnesses

/-- Standard bijection-like encoding of `ℤ` into `ℕ` used for concrete injective weight tables. -/
def zCode (n : ℤ) : ℕ :=
  if 0 ≤ n then 2 * n.toNat else 2 * (-n).toNat - 1

/-- Injectivity of `zCode`. -/
theorem zCode_injective : Function.Injective zCode := by
  intro a b hab
  dsimp only [zCode] at hab
  split_ifs at hab with ha hb hb <;> omega

/-- Concrete positive, injective, uniformly bounded weight family `(n, i) ↦ (k * zCode n + i + 1)⁻¹`
on `ℤ × Fin k`. -/
noncomputable def exampleWeights (k : ℕ) (n : ℤ) (i : Fin k) : ℝ :=
  ((k * zCode n + i.val + 1 : ℕ) : ℝ)⁻¹

/-- Positivity of `exampleWeights`. -/
theorem exampleWeights_pos (k : ℕ) (n : ℤ) (i : Fin k) : 0 < exampleWeights k n i := by
  rw [exampleWeights]
  positivity

/-- Pairwise distinctness of `exampleWeights k` on `ℤ × Fin k`. -/
theorem exampleWeights_injective (k : ℕ) :
    Function.Injective (Function.uncurry (exampleWeights k)) := by
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  simp only [Function.uncurry, exampleWeights, inv_inj, Nat.cast_inj] at h
  have hsum : k * zCode n₁ + i₁.val = k * zCode n₂ + i₂.val := by omega
  have hz : zCode n₁ = zCode n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : k * zCode n₁ + i₁.val < k * zCode n₁ + k := Nat.add_lt_add_left i₁.isLt _
      have h2 : k * zCode n₁ + k = k * (zCode n₁ + 1) := by ring
      have h3 : k * (zCode n₁ + 1) ≤ k * zCode n₂ := Nat.mul_le_mul_left k hlt
      have h4 : k * zCode n₂ ≤ k * zCode n₂ + i₂.val := Nat.le_add_right _ _
      omega
    · have h1 : k * zCode n₂ + i₂.val < k * zCode n₂ + k := Nat.add_lt_add_left i₂.isLt _
      have h2 : k * zCode n₂ + k = k * (zCode n₂ + 1) := by ring
      have h3 : k * (zCode n₂ + 1) ≤ k * zCode n₁ := Nat.mul_le_mul_left k hgt
      have h4 : k * zCode n₁ ≤ k * zCode n₁ + i₁.val := Nat.le_add_right _ _
      omega
  have hi : i₁ = i₂ := Fin.ext (by rw [hz] at hsum; omega)
  have hn : n₁ = n₂ := zCode_injective hz
  subst hi
  subst hn
  rfl

/-- Uniform upper bound (`≤ 1`) for `exampleWeights k`. -/
theorem exampleWeights_bddAbove (k : ℕ) :
    BddAbove (Set.range (Function.uncurry (exampleWeights k))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨n, i⟩, rfl⟩
  simp only [Function.uncurry, exampleWeights]
  refine inv_le_one_of_one_le₀ ?_
  exact_mod_cast (by omega : 1 ≤ k * zCode n + i.val + 1)

/-- Non-vacuity instantiation of `example_unitaryEquivalence_sharp` on `exampleWeights k` for any
`k ≥ 2`. -/
theorem exampleWeights_sharp {k : ℕ} (hk : 2 ≤ k) :
    (∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS (exampleWeights k))
          (exampleShiftS_isUniformlyBounded (exampleWeights_pos k) (exampleWeights_bddAbove k)) =
        bilateralShift (exampleShiftT (exampleWeights k))
          (exampleShiftT_isUniformlyBounded (exampleWeights_pos k) (exampleWeights_bddAbove k)) ∘L
          U ∧
        (nonzeroDiagonals U).encard = k ∧ (k : ℕ∞) ≤ (nonzeroDiagonals U).encard) ∧
    (∀ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS (exampleWeights k))
          (exampleShiftS_isUniformlyBounded (exampleWeights_pos k) (exampleWeights_bddAbove k)) =
        bilateralShift (exampleShiftT (exampleWeights k))
          (exampleShiftT_isUniformlyBounded (exampleWeights_pos k) (exampleWeights_bddAbove k)) ∘L
          U →
      (k : ℕ∞) ≤ (nonzeroDiagonals U).encard) ∧
    (¬ ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin k)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin k))),
      U ∘L bilateralShift (exampleShiftS (exampleWeights k))
          (exampleShiftS_isUniformlyBounded (exampleWeights_pos k) (exampleWeights_bddAbove k)) =
        bilateralShift (exampleShiftT (exampleWeights k))
          (exampleShiftT_isUniformlyBounded (exampleWeights_pos k) (exampleWeights_bddAbove k)) ∘L
          U ∧
        (nonzeroDiagonals U).encard ≤ ((k - 1 : ℕ) : ℕ∞)) :=
  example_unitaryEquivalence_sharp hk (exampleWeights_pos k) (exampleWeights_injective k)
    (exampleWeights_bddAbove k)

/-- Non-vacuity instantiation of `example_unitaryEquivalence_sharp` at `k = 2`. -/
theorem exampleWeights_two_sharp :
    (∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))),
      U ∘L bilateralShift (exampleShiftS (exampleWeights 2))
          (exampleShiftS_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)) =
        bilateralShift (exampleShiftT (exampleWeights 2))
          (exampleShiftT_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)) ∘L
          U ∧
        (nonzeroDiagonals U).encard = 2) ∧
    (¬ ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))),
      U ∘L bilateralShift (exampleShiftS (exampleWeights 2))
          (exampleShiftS_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)) =
        bilateralShift (exampleShiftT (exampleWeights 2))
          (exampleShiftT_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)) ∘L
          U ∧
        (nonzeroDiagonals U).encard ≤ 1) := by
  obtain ⟨⟨U, hU, hUST, hcard, _⟩, _, hno⟩ := exampleWeights_sharp (k := 2) le_rfl
  exact ⟨⟨U, hU, hUST, hcard⟩, by simpa only [Nat.reduceSub, Nat.cast_one] using hno⟩

/-- Concrete `ℂ²` non-vacuity witness for
`unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals` using `exampleWeights 2`: all
target weights have distinct eigenvalues, the shifts are unitarily equivalent via a unitary with
`= 2` nonzero diagonals, and no unitary of diagonal form intertwines them. -/
theorem exampleWeights_two_dimTwo_witness :
    (∀ j : ℤ, ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧
      Module.End.HasEigenvalue (exampleShiftT (exampleWeights 2) j).toLinearMap μ₁ ∧
      Module.End.HasEigenvalue (exampleShiftT (exampleWeights 2) j).toLinearMap μ₂) ∧
    (IsUnitarilyEquivalent
      (bilateralShift (exampleShiftT (exampleWeights 2))
        (exampleShiftT_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)))
      (bilateralShift (exampleShiftS (exampleWeights 2))
        (exampleShiftS_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2))) ∧
      ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))),
        U ∘L bilateralShift (exampleShiftS (exampleWeights 2))
            (exampleShiftS_isUniformlyBounded (exampleWeights_pos 2)
              (exampleWeights_bddAbove 2)) =
          bilateralShift (exampleShiftT (exampleWeights 2))
            (exampleShiftT_isUniformlyBounded (exampleWeights_pos 2)
              (exampleWeights_bddAbove 2)) ∘L U ∧
          (nonzeroDiagonals U).encard = 2) ∧
    (¬ ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))),
      IsDiagonalForm U ∧
        U ∘L bilateralShift (exampleShiftS (exampleWeights 2))
            (exampleShiftS_isUniformlyBounded (exampleWeights_pos 2)
              (exampleWeights_bddAbove 2)) =
          bilateralShift (exampleShiftT (exampleWeights 2))
            (exampleShiftT_isUniformlyBounded (exampleWeights_pos 2)
              (exampleWeights_bddAbove 2)) ∘L U) := by
  let S := exampleShiftS (exampleWeights 2)
  let T := exampleShiftT (exampleWeights 2)
  let hS := exampleShiftS_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)
  let hT := exampleShiftT_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have heigT : ∀ j : ℤ, ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧
      Module.End.HasEigenvalue (T j).toLinearMap μ₁ ∧
      Module.End.HasEigenvalue (T j).toLinearMap μ₂ := by
    intro j
    refine ⟨(exampleWeights 2 (j - 1) 0 : ℂ), (exampleWeights 2 (j - 2) 1 : ℂ), ?_, ?_, ?_⟩
    · intro h
      have hr := Complex.ofReal_injective h
      have hp := exampleWeights_injective 2 (a₁ := (j - 1, 0)) (a₂ := (j - 2, 1)) hr
      have h0 : (0 : Fin 2) = 1 := congrArg Prod.snd hp
      exact absurd h0 (by decide)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := e 0) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        change T j (e 0) = (exampleWeights 2 (j - 1) 0 : ℂ) • e 0
        simpa only [T, exampleShiftT, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
          zero_add] using
          diagFinOp_basisFun (fun i ↦ (exampleWeights 2 (j - ((i : ℤ) + 1)) i : ℂ)) 0
      · exact fun h0 ↦ absurd (congrArg norm h0) (by simp [e.norm_eq_one 0])
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := e 1) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        change T j (e 1) = (exampleWeights 2 (j - 2) 1 : ℂ) • e 1
        simpa only [T, exampleShiftT, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one,
          one_add_one_eq_two] using
          diagFinOp_basisFun (fun i ↦ (exampleWeights 2 (j - ((i : ℤ) + 1)) i : ℂ)) 1
      · exact fun h0 ↦ absurd (congrArg norm h0) (by simp [e.norm_eq_one 1])
  obtain ⟨⟨U₀, hU₀, hU₀ST, hcard⟩, hno⟩ := exampleWeights_two_sharp
  have hequiv : IsUnitarilyEquivalent (bilateralShift T hT) (bilateralShift S hS) :=
    (unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals hS hT
      (exampleShiftS_isStrictPositiveOp (exampleWeights_pos 2))
      (exampleShiftT_isStrictPositiveOp (exampleWeights_pos 2))
      (fun i j ↦ diagFinOp_commute _ _) (fun i j ↦ diagFinOp_commute _ _) heigT).2
      ⟨U₀, hU₀, hU₀ST, hcard.le⟩
  refine ⟨heigT, ⟨hequiv, U₀, hU₀, hU₀ST, hcard⟩, ?_⟩
  rintro ⟨U, hU, hdiag, hUST⟩
  exact hno ⟨U, hU, hUST, encard_nonzeroDiagonals_le_one_of_isDiagonalForm hdiag⟩

/-- Concrete non-vacuity witness for
`unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis` on `ℂ²` using `exampleWeights 2`
and its `p = 1` shifted copy. -/
theorem exampleWeights_two_diagonalForm_witness :
    let S : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      exampleShiftS (exampleWeights 2)
    let T : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun n ↦ exampleShiftS (exampleWeights 2) (n - 1)
    ∃ (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T),
      ∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin 2)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin 2))),
        IsDiagonalForm U ∧ U ∘L bilateralShift S hS = bilateralShift T hT ∘L U := by
  let S := exampleShiftS (exampleWeights 2)
  let T : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun n ↦ S (n - 1)
  have hS : IsUniformlyBounded S :=
    exampleShiftS_isUniformlyBounded (exampleWeights_pos 2) (exampleWeights_bddAbove 2)
  have hT : IsUniformlyBounded T := hS.comp_index (· - 1)
  have hpS := exampleShiftS_isStrictPositiveOp (exampleWeights_pos 2)
  have hnS : ∀ i : ℤ, IsStarNormal (S i) := fun i ↦ (hpS i).isSelfAdjoint.isStarNormal
  have hnT : ∀ i : ℤ, IsStarNormal (T i) := fun i ↦ hnS (i - 1)
  have huS : ∀ i : ℤ, IsUnit (S i) := fun i ↦
    diagFinOp_isUnit_of_ne_zero fun j ↦
      Complex.ofReal_ne_zero.2 (exampleWeights_pos 2 i j).ne'
  have huT : ∀ i : ℤ, IsUnit (T i) := fun i ↦ huS (i - 1)
  have hcS : ∀ i j : ℤ, Commute (S i) (S j) := fun i j ↦ diagFinOp_commute _ _
  have hcT : ∀ i j : ℤ, Commute (T i) (T j) := fun i j ↦ hcS (i - 1) (j - 1)
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hiff :=
    (unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis hS hT hnS hnT huS huT hcS hcT).2
  refine ⟨hS, hT, hiff ⟨1, e, e, ?_, ?_, ?_⟩⟩
  · intro i n
    exact ⟨(exampleWeights 2 i n : ℂ), by rw [(hpS i).modulus_eq]; exact diagFinOp_basisFun _ n⟩
  · intro i n
    exact ⟨(exampleWeights 2 (i - 1) n : ℂ), by
      rw [(hpS (i - 1)).modulus_eq]; exact diagFinOp_basisFun _ n⟩
  · intro lam n i
    have hTeq : (T (i + 1)).modulus = (S i).modulus := by
      simp only [T, add_sub_cancel_right]
    rw [hTeq]

end NonVacuityWitnesses

end Papers.arxiv_2402_08770

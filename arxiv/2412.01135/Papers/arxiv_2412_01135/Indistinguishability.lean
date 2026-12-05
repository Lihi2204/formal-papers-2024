module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.Forests
public import Papers.arxiv_2412_01135.InputOutput

/-!
# Graph-Based Indistinguishability Proofs for Skeletal Path Models

Graph-theoretic input-output coefficient formulas, parameter bijections, permutation
indistinguishability theorems, and output-leak sharpness for single-leak and return-cycle
skeletal path models in Cashous Bortner, John Gilliana, Dev Patel, and Zaia Tamras, *Graph-Based
Proofs of Indistinguishability of Linear Compartmental Models* (`arXiv:2412.01135`, submitted
2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.LinearCompartmentalModel.ioCoeffC_pathLeakModel`,
  `LinearCompartmentalModel.ioCoeffC_pathLeakModel_zero`,
  `LinearCompartmentalModel.ioCoeffDAt_pathLeakModel`,
  `LinearCompartmentalModel.satisfiesInputOutputODE_pathLeakModel`,
  `LinearCompartmentalModel.pathLeakModel_io_equation`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.ioCoeffC_pathCycleModel`,
  `LinearCompartmentalModel.ioCoeffC_pathCycleModel_zero`,
  `LinearCompartmentalModel.ioCoeffDAt_pathCycleModel`,
  `LinearCompartmentalModel.satisfiesInputOutputODE_pathCycleModel`,
  `LinearCompartmentalModel.pathCycleModel_io_equation`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.pathLeakToCycleEquiv`,
  `LinearCompartmentalModel.isPermIndistinguishableVia_pathLeakModel_last_pathCycleModel`,
  `LinearCompartmentalModel.isPermIndistinguishable_pathLeakModel_last_pathCycleModel`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.pathLeakSwapEquiv`,
  `LinearCompartmentalModel.isPermIndistinguishableVia_pathLeakModel`,
  `LinearCompartmentalModel.isPermIndistinguishable_pathLeakModel`,
  `LinearCompartmentalModel.isPermIndistinguishable_pathLeakModel_of_lt`,
  `LinearCompartmentalModel.isPermIndistinguishable_pathLeakModel_pathCycleModel`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.ioCoeffC_pathLeakModel_last_zero_ne_zero`,
  `LinearCompartmentalModel.not_isPermIndistinguishable_pathLeakModel_last`,
  `LinearCompartmentalModel.not_isPermIndistinguishable_pathLeakModel_last_cycle`

## Source correspondence

- `indist-ug.tex` (Section 3):
  - Proposition 3.1: `ioCoeffC_pathLeakModel`,
    `ioCoeffC_pathLeakModel_zero`, `ioCoeffDAt_pathLeakModel`,
    `satisfiesInputOutputODE_pathLeakModel`, `pathLeakModel_io_equation`.
  - Proposition 3.3: `ioCoeffC_pathCycleModel`,
    `ioCoeffC_pathCycleModel_zero`, `ioCoeffDAt_pathCycleModel`,
    `satisfiesInputOutputODE_pathCycleModel`, `pathCycleModel_io_equation`.
  - Theorem 2.4 / Theorem 3.4: `pathLeakToCycleEquiv`,
    `isPermIndistinguishableVia_pathLeakModel_last_pathCycleModel`,
    `isPermIndistinguishable_pathLeakModel_last_pathCycleModel`.
  - Theorem 2.3 / Theorem 3.5 (`indist-ug.tex:1272-1274`): `pathLeakSwapEquiv`,
    `isPermIndistinguishableVia_pathLeakModel`, `isPermIndistinguishable_pathLeakModel`,
    `isPermIndistinguishable_pathLeakModel_of_lt`.
  - Transitivity remark (`indist-ug.tex:929`):
    `isPermIndistinguishable_pathLeakModel_pathCycleModel`.
  - Sharpness at excluded output leak `i = n - 1`: `ioCoeffC_pathLeakModel_last_zero_ne_zero`,
    `not_isPermIndistinguishable_pathLeakModel_last`,
    `not_isPermIndistinguishable_pathLeakModel_last_cycle`.

## Formalization Notes

- None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_01135

namespace LinearCompartmentalModel

/-! ### Input-Output Equations of `pathLeakModel` and `pathCycleModel` -/

section PathLeakIO

variable (n : ℕ) (hn : 0 < n) (i : Fin n) (hi : i.val + 1 < n)

/-- Left-hand input-output coefficient `j` (`j ≤ n`) of `pathLeakModel n hn i` (`i.val + 1 < n`),
expressed via elementary symmetric polynomials minus the conflicting outgoing pair at `i`. -/
theorem ioCoeffC_pathLeakModel (R : Type*) [CommRing R] {j : ℕ} (hj : j ≤ n) :
    (pathLeakModel n hn i).ioCoeffC R j =
      elemSymmOn R ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLeakRateParam n hn i) *
          MvPolynomial.X (pathNextEdgeParam n hn i hi)) *
          elemSymmOn R ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLeakRateParam n hn i, pathNextEdgeParam n hn i hi}) := by
  rw [ioCoeffC_eq_sum_incomingForests _ R (by simpa using hj), Fintype.card_fin]
  exact sum_incomingForests_pathLeakModel n hn i hi R hj

/-- The degree-`0` left-hand coefficient `c_0` of `pathLeakModel n hn i` (`i.val + 1 < n`) is `0`.
-/
@[simp]
theorem ioCoeffC_pathLeakModel_zero (hi : i.val + 1 < n) (R : Type*) [CommRing R] :
    (pathLeakModel n hn i).ioCoeffC R 0 = 0 := by
  rw [ioCoeffC_eq_sum_incomingForests _ R (Nat.zero_le _), Fintype.card_fin, Nat.sub_zero]
  exact sum_incomingForests_card_pathLeakModel_eq_zero n hn i hi R

/-- Right-hand input-output coefficient `k` of `pathLeakModel n hn i` (`i.val + 1 < n`) equals the
product of all forward path parameters at `k = 0` and vanishes for `k > 0`. -/
theorem ioCoeffDAt_pathLeakModel (hi : i.val + 1 < n) (R : Type*) [CommRing R] (k : ℕ) :
    (pathLeakModel n hn i).ioCoeffDAt R ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ k =
      if k = 0 then ∏ m : Fin (n - 1), MvPolynomial.X (pathLeakEdgeParam n hn i m) else 0 := by
  by_cases hk : k < n
  · rw [ioCoeffDAt_eq_sum_incomingForestsPath _ R (pathLeakModel_outputs n hn i)
        (by simpa using hk),
      Fintype.card_fin, sum_incomingForestsPath_pathLeakModel n hn i hi R]
    have hiff : n - k - 1 = n - 1 ↔ k = 0 := by omega
    simp only [hiff]
  · have hge : Fintype.card (Fin n) ≤ k := by simpa using not_lt.mp hk
    rw [ioCoeffDAt_eq_zero_of_card_le _ R _ _ hge, ite_eq_right (by omega : k ≠ 0)]

/-- Specialization of `ioCoeffDAt_pathLeakModel` at `k = 0`. -/
@[simp]
theorem ioCoeffDAt_pathLeakModel_zero (hi : i.val + 1 < n) (R : Type*) [CommRing R] :
    (pathLeakModel n hn i).ioCoeffDAt R ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0 =
      ∏ m : Fin (n - 1), MvPolynomial.X (pathLeakEdgeParam n hn i m) := by
  simp [ioCoeffDAt_pathLeakModel n hn i hi R 0]

/-- Every $C^n$ trajectory `(x, u, y)` of `pathLeakModel n hn i` (`i.val + 1 < n`) satisfies the
explicit elementary-symmetric `SatisfiesInputOutputODE`. -/
theorem satisfiesInputOutputODE_pathLeakModel {a : (pathLeakModel n hn i).Param → ℝ}
    {x u y : ℝ → Fin n → ℝ} (htraj : (pathLeakModel n hn i).IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ n (fun t ↦ x t v)) (hu : ∀ v, ContDiff ℝ n (fun t ↦ u t v)) :
    SatisfiesInputOutputODE n
      (fun j ↦ MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLeakRateParam n hn i) *
          MvPolynomial.X (pathNextEdgeParam n hn i hi)) *
          elemSymmOn ℝ ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLeakRateParam n hn i, pathNextEdgeParam n hn i hi})))
      (fun k ↦ if k = 0 then ∏ m : Fin (n - 1), a (pathLeakEdgeParam n hn i m) else 0)
      (fun t ↦ u t ⟨0, hn⟩) (fun t ↦ y t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  have h := satisfiesInputOutputODE_of_isCompartmentalTrajectory
    (pathLeakModel_inputs n hn i)
    ((pathLeakModel_outputs n hn i) ▸ Finset.mem_singleton_self _)
    htraj (by simpa using hx) (by simpa using hu)
  rw [Fintype.card_fin] at h
  rw [satisfiesInputOutputODE_iff] at h ⊢
  intro t
  have ht := h t
  have hL : ∑ j ∈ Finset.range n,
      MvPolynomial.eval a ((pathLeakModel n hn i).ioCoeffC ℝ j) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) t =
      ∑ j ∈ Finset.range n, MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLeakRateParam n hn i) *
          MvPolynomial.X (pathNextEdgeParam n hn i hi)) *
          elemSymmOn ℝ ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLeakRateParam n hn i, pathNextEdgeParam n hn i hi})) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) t :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [ioCoeffC_pathLeakModel n hn i hi ℝ (Finset.mem_range.mp hj).le]
  have hR : ∑ k ∈ Finset.range n,
      MvPolynomial.eval a
          ((pathLeakModel n hn i).ioCoeffDAt ℝ ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ k) *
        iteratedDeriv k (fun s ↦ u s ⟨0, hn⟩) t =
      ∑ k ∈ Finset.range n,
        (if k = 0 then ∏ m : Fin (n - 1), a (pathLeakEdgeParam n hn i m) else 0) *
          iteratedDeriv k (fun s ↦ u s ⟨0, hn⟩) t :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [ioCoeffDAt_pathLeakModel n hn i hi ℝ k]
      split_ifs <;> simp [map_prod]
  rw [hL, hR] at ht
  exact ht

/-- Cleared input-output equation of `pathLeakModel n hn i` (`i.val + 1 < n`) over `Finset.Ico 1 n`
with single right-hand term $d_0 u_1$. -/
theorem pathLeakModel_io_equation {a : (pathLeakModel n hn i).Param → ℝ} {x u y : ℝ → Fin n → ℝ}
    (htraj : (pathLeakModel n hn i).IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ n (fun t ↦ x t v)) (hu : ∀ v, ContDiff ℝ n (fun t ↦ u t v)) (t : ℝ) :
    iteratedDeriv n (fun s ↦ y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) t +
        ∑ j ∈ Finset.Ico 1 n, MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
          (MvPolynomial.X (pathLeakRateParam n hn i) *
            MvPolynomial.X (pathNextEdgeParam n hn i hi)) *
            elemSymmOn ℝ ((n : ℤ) - j - 2)
              (Finset.univ \ {pathLeakRateParam n hn i, pathNextEdgeParam n hn i hi})) *
          iteratedDeriv j (fun s ↦ y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) t =
      (∏ m : Fin (n - 1), a (pathLeakEdgeParam n hn i m)) * u t ⟨0, hn⟩ := by
  have h := satisfiesInputOutputODE_of_isCompartmentalTrajectory
    (pathLeakModel_inputs n hn i)
    ((pathLeakModel_outputs n hn i) ▸ Finset.mem_singleton_self _)
    htraj (by simpa using hx) (by simpa using hu)
  rw [Fintype.card_fin, satisfiesInputOutputODE_iff] at h
  have ht := h t
  have hsplitL : ∑ j ∈ Finset.range n,
      MvPolynomial.eval a ((pathLeakModel n hn i).ioCoeffC ℝ j) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) t =
      ∑ j ∈ Finset.Ico 1 n, MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLeakRateParam n hn i) *
          MvPolynomial.X (pathNextEdgeParam n hn i hi)) *
          elemSymmOn ℝ ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLeakRateParam n hn i, pathNextEdgeParam n hn i hi})) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) t := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn,
      ioCoeffC_pathLeakModel_zero n hn i hi, map_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ioCoeffC_pathLeakModel n hn i hi ℝ (Finset.mem_Ico.mp hj).2.le]
  have hsplitR : ∑ k ∈ Finset.range n,
      MvPolynomial.eval a
          ((pathLeakModel n hn i).ioCoeffDAt ℝ ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ k) *
        iteratedDeriv k (fun s ↦ u s ⟨0, hn⟩) t =
      (∏ m : Fin (n - 1), a (pathLeakEdgeParam n hn i m)) * u t ⟨0, hn⟩ := by
    rw [Finset.sum_eq_single 0]
    · simp [ioCoeffDAt_pathLeakModel_zero n hn i hi ℝ, map_prod, iteratedDeriv_zero]
    · intro k _ hk0
      simp [ioCoeffDAt_pathLeakModel n hn i hi ℝ k, hk0]
    · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim
  rw [hsplitL, hsplitR] at ht
  exact ht

end PathLeakIO

section PathCycleIO

variable (n : ℕ) (hn : 2 ≤ n)

/-- Left-hand input-output coefficient `j` (`j ≤ n`) of `pathCycleModel n hn` (`2 ≤ n`),
expressed via elementary symmetric polynomials minus the 2-cycle edge pair at `n - 2, n - 1`. -/
theorem ioCoeffC_pathCycleModel (R : Type*) [CommRing R] {j : ℕ} (hj : j ≤ n) :
    (pathCycleModel n hn).ioCoeffC R j =
      elemSymmOn R ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLastForwardParam n hn) *
          MvPolynomial.X (pathReturnEdgeParam n hn)) *
          elemSymmOn R ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLastForwardParam n hn, pathReturnEdgeParam n hn}) := by
  rw [ioCoeffC_eq_sum_incomingForests _ R (by simpa using hj), Fintype.card_fin]
  exact sum_incomingForests_pathCycleModel n hn R hj

/-- The degree-`0` left-hand coefficient `c_0` of `pathCycleModel n hn` (`2 ≤ n`) is `0`. -/
@[simp]
theorem ioCoeffC_pathCycleModel_zero (R : Type*) [CommRing R] :
    (pathCycleModel n hn).ioCoeffC R 0 = 0 := by
  rw [ioCoeffC_eq_sum_incomingForests _ R (Nat.zero_le _), Fintype.card_fin, Nat.sub_zero]
  exact sum_incomingForests_card_pathCycleModel_eq_zero n hn R

/-- Right-hand input-output coefficient `k` of `pathCycleModel n hn` (`2 ≤ n`) equals the product
of all forward path parameters at `k = 0` and vanishes for `k > 0`. -/
theorem ioCoeffDAt_pathCycleModel (R : Type*) [CommRing R] (k : ℕ) :
    (pathCycleModel n hn).ioCoeffDAt R ⟨0, by omega⟩ ⟨n - 1, by omega⟩ k =
      if k = 0 then ∏ m : Fin (n - 1), MvPolynomial.X (pathCycleEdgeParam n hn m) else 0 := by
  by_cases hk : k < n
  · rw [ioCoeffDAt_eq_sum_incomingForestsPath _ R (pathCycleModel_outputs n hn) (by simpa using hk),
      Fintype.card_fin, sum_incomingForestsPath_pathCycleModel n hn R]
    have hiff : n - k - 1 = n - 1 ↔ k = 0 := by omega
    simp only [hiff]
  · have hge : Fintype.card (Fin n) ≤ k := by simpa using not_lt.mp hk
    rw [ioCoeffDAt_eq_zero_of_card_le _ R _ _ hge, ite_eq_right (by omega : k ≠ 0)]

/-- Specialization of `ioCoeffDAt_pathCycleModel` at `k = 0`. -/
@[simp]
theorem ioCoeffDAt_pathCycleModel_zero (R : Type*) [CommRing R] :
    (pathCycleModel n hn).ioCoeffDAt R ⟨0, by omega⟩ ⟨n - 1, by omega⟩ 0 =
      ∏ m : Fin (n - 1), MvPolynomial.X (pathCycleEdgeParam n hn m) := by
  simp [ioCoeffDAt_pathCycleModel n hn R 0]

/-- Every $C^n$ trajectory `(x, u, y)` of `pathCycleModel n hn` (`2 ≤ n`) satisfies the explicit
elementary-symmetric `SatisfiesInputOutputODE`. -/
theorem satisfiesInputOutputODE_pathCycleModel {a : (pathCycleModel n hn).Param → ℝ}
    {x u y : ℝ → Fin n → ℝ} (htraj : (pathCycleModel n hn).IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ n (fun t ↦ x t v)) (hu : ∀ v, ContDiff ℝ n (fun t ↦ u t v)) :
    SatisfiesInputOutputODE n
      (fun j ↦ MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLastForwardParam n hn) *
          MvPolynomial.X (pathReturnEdgeParam n hn)) *
          elemSymmOn ℝ ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLastForwardParam n hn, pathReturnEdgeParam n hn})))
      (fun k ↦ if k = 0 then ∏ m : Fin (n - 1), a (pathCycleEdgeParam n hn m) else 0)
      (fun t ↦ u t ⟨0, by omega⟩) (fun t ↦ y t ⟨n - 1, by omega⟩) := by
  have h := satisfiesInputOutputODE_of_isCompartmentalTrajectory
    (pathCycleModel_inputs n hn)
    ((pathCycleModel_outputs n hn) ▸ Finset.mem_singleton_self _)
    htraj (by simpa using hx) (by simpa using hu)
  rw [Fintype.card_fin] at h
  rw [satisfiesInputOutputODE_iff] at h ⊢
  intro t
  have ht := h t
  have hL : ∑ j ∈ Finset.range n,
      MvPolynomial.eval a ((pathCycleModel n hn).ioCoeffC ℝ j) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, by omega⟩) t =
      ∑ j ∈ Finset.range n, MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLastForwardParam n hn) *
          MvPolynomial.X (pathReturnEdgeParam n hn)) *
          elemSymmOn ℝ ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLastForwardParam n hn, pathReturnEdgeParam n hn})) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, by omega⟩) t :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [ioCoeffC_pathCycleModel n hn ℝ (Finset.mem_range.mp hj).le]
  have hR : ∑ k ∈ Finset.range n,
      MvPolynomial.eval a ((pathCycleModel n hn).ioCoeffDAt ℝ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ k) *
        iteratedDeriv k (fun s ↦ u s ⟨0, by omega⟩) t =
      ∑ k ∈ Finset.range n,
        (if k = 0 then ∏ m : Fin (n - 1), a (pathCycleEdgeParam n hn m) else 0) *
          iteratedDeriv k (fun s ↦ u s ⟨0, by omega⟩) t :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [ioCoeffDAt_pathCycleModel n hn ℝ k]
      split_ifs <;> simp [map_prod]
  rw [hL, hR] at ht
  exact ht

/-- Cleared input-output equation of `pathCycleModel n hn` (`2 ≤ n`) over `Finset.Ico 1 n` with
single right-hand term $d_0 u_1$. -/
theorem pathCycleModel_io_equation {a : (pathCycleModel n hn).Param → ℝ} {x u y : ℝ → Fin n → ℝ}
    (htraj : (pathCycleModel n hn).IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ n (fun t ↦ x t v)) (hu : ∀ v, ContDiff ℝ n (fun t ↦ u t v)) (t : ℝ) :
    iteratedDeriv n (fun s ↦ y s ⟨n - 1, by omega⟩) t +
        ∑ j ∈ Finset.Ico 1 n, MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
          (MvPolynomial.X (pathLastForwardParam n hn) *
            MvPolynomial.X (pathReturnEdgeParam n hn)) *
            elemSymmOn ℝ ((n : ℤ) - j - 2)
              (Finset.univ \ {pathLastForwardParam n hn, pathReturnEdgeParam n hn})) *
          iteratedDeriv j (fun s ↦ y s ⟨n - 1, by omega⟩) t =
      (∏ m : Fin (n - 1), a (pathCycleEdgeParam n hn m)) * u t ⟨0, by omega⟩ := by
  have h := satisfiesInputOutputODE_of_isCompartmentalTrajectory
    (pathCycleModel_inputs n hn)
    ((pathCycleModel_outputs n hn) ▸ Finset.mem_singleton_self _)
    htraj (by simpa using hx) (by simpa using hu)
  rw [Fintype.card_fin, satisfiesInputOutputODE_iff] at h
  have ht := h t
  have hsplitL : ∑ j ∈ Finset.range n,
      MvPolynomial.eval a ((pathCycleModel n hn).ioCoeffC ℝ j) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, by omega⟩) t =
      ∑ j ∈ Finset.Ico 1 n, MvPolynomial.eval a (elemSymmOn ℝ ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLastForwardParam n hn) *
          MvPolynomial.X (pathReturnEdgeParam n hn)) *
          elemSymmOn ℝ ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLastForwardParam n hn, pathReturnEdgeParam n hn})) *
        iteratedDeriv j (fun s ↦ y s ⟨n - 1, by omega⟩) t := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
      ioCoeffC_pathCycleModel_zero n hn, map_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ioCoeffC_pathCycleModel n hn ℝ (Finset.mem_Ico.mp hj).2.le]
  have hsplitR : ∑ k ∈ Finset.range n,
      MvPolynomial.eval a ((pathCycleModel n hn).ioCoeffDAt ℝ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ k) *
        iteratedDeriv k (fun s ↦ u s ⟨0, by omega⟩) t =
      (∏ m : Fin (n - 1), a (pathCycleEdgeParam n hn m)) * u t ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single 0]
    · simp [ioCoeffDAt_pathCycleModel_zero n hn ℝ, map_prod, iteratedDeriv_zero]
    · intro k _ hk0
      simp [ioCoeffDAt_pathCycleModel n hn ℝ k, hk0]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  rw [hsplitL, hsplitR] at ht
  exact ht

end PathCycleIO

/-! ### Permutation Indistinguishability of Skeletal Path Models -/

section IndistinguishabilityTheorems

private lemma rename_elemSymmOn_sub_pair {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (R : Type*) [CommRing R] (Φ : σ ≃ τ) (k : ℤ) (p₁ p₂ : σ) :
    MvPolynomial.rename Φ (elemSymmOn R k Finset.univ -
        (MvPolynomial.X p₁ * MvPolynomial.X p₂) * elemSymmOn R (k - 2) (Finset.univ \ {p₁, p₂})) =
      elemSymmOn R k Finset.univ -
        (MvPolynomial.X (Φ p₁) * MvPolynomial.X (Φ p₂)) *
          elemSymmOn R (k - 2) (Finset.univ \ {Φ p₁, Φ p₂}) := by
  have huniv : Finset.univ.map Φ.toEmbedding = (Finset.univ : Finset τ) := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  have hsdiff : (Finset.univ \ {p₁, p₂}).map Φ.toEmbedding = Finset.univ \ {Φ p₁, Φ p₂} := by
    ext y; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, Equiv.coe_toEmbedding, not_or]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨Φ.symm y,
      ⟨fun h ↦ h1 (by rw [← Φ.apply_symm_apply y, h]),
        fun h ↦ h2 (by rw [← Φ.apply_symm_apply y, h])⟩,
      Φ.apply_symm_apply y⟩⟩
    rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨fun h ↦ hx1 (Φ.injective h), fun h ↦ hx2 (Φ.injective h)⟩
  simp only [map_sub, map_mul, MvPolynomial.rename_X, rename_elemSymmOn, huniv, hsdiff]

/-- Parameter bijection $\Phi$ between $\mathcal{M}_{n-1} = (P_n, \{1\}, \{n\}, \{n-1\})$ and
$\mathcal{M}_n = (H, \{1\}, \{n\}, \emptyset)$, sending the leak parameter $a_{0(n-1)}$ to the
return edge $b_{(n-1)n}$ and preserving every forward path parameter. -/
def pathLeakToCycleEquiv (n : ℕ) (hn : 2 ≤ n) :
    (pathLeakModel n (by omega) ⟨n - 2, by omega⟩).Param ≃ (pathCycleModel n hn).Param :=
  (pathLeakParamEquivSum n (by omega) ⟨n - 2, by omega⟩).trans (pathCycleParamEquivSum n hn).symm

lemma pathLeakToCycleEquiv_def (n : ℕ) (hn : 2 ≤ n) :
    pathLeakToCycleEquiv n hn =
      (pathLeakParamEquivSum n (by omega) ⟨n - 2, by omega⟩).trans
        (pathCycleParamEquivSum n hn).symm := by
  unfold pathLeakToCycleEquiv; rfl

@[simp]
theorem pathLeakToCycleEquiv_edge (n : ℕ) (hn : 2 ≤ n) (m : Fin (n - 1)) :
    pathLeakToCycleEquiv n hn (pathLeakEdgeParam n (by omega) ⟨n - 2, by omega⟩ m) =
      pathCycleEdgeParam n hn m := by
  simp [pathLeakToCycleEquiv_def]

@[simp]
theorem pathLeakToCycleEquiv_next (n : ℕ) (hn : 2 ≤ n) :
    pathLeakToCycleEquiv n hn
        (pathNextEdgeParam n (by omega) ⟨n - 2, by omega⟩ (by dsimp; omega)) =
      pathLastForwardParam n hn := by
  rw [pathNextEdgeParam_eq_pathLeakEdgeParam, pathLeakToCycleEquiv_edge,
    pathLastForwardParam_eq_pathCycleEdgeParam]

@[simp]
theorem pathLeakToCycleEquiv_leak (n : ℕ) (hn : 2 ≤ n) :
    pathLeakToCycleEquiv n hn (pathLeakRateParam n (by omega) ⟨n - 2, by omega⟩) =
      pathReturnEdgeParam n hn := by
  simp [pathLeakToCycleEquiv_def]

/-- `pathLeakModel n (by omega) ⟨n - 2, by omega⟩` and `pathCycleModel n hn` are permutation
indistinguishable via `pathLeakToCycleEquiv n hn`. -/
theorem isPermIndistinguishableVia_pathLeakModel_last_pathCycleModel (n : ℕ) (hn : 2 ≤ n) :
    (pathLeakModel n (by omega) ⟨n - 2, by omega⟩).IsPermIndistinguishableVia
      (pathCycleModel n hn) (pathLeakToCycleEquiv n hn) := by
  rw [isPermIndistinguishableVia_singleton_iff
    (pathLeakModel_inputs n (by omega) ⟨n - 2, by omega⟩)
    (pathLeakModel_outputs n (by omega) ⟨n - 2, by omega⟩)
    (pathCycleModel_inputs n hn) (pathCycleModel_outputs n hn)]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hk : k ≤ n
    · rw [ioCoeffC_pathLeakModel n (by omega) ⟨n - 2, by omega⟩ (by dsimp; omega) ℤ hk,
        ioCoeffC_pathCycleModel n hn ℤ hk, rename_elemSymmOn_sub_pair,
        pathLeakToCycleEquiv_leak, pathLeakToCycleEquiv_next,
        mul_comm (MvPolynomial.X (pathReturnEdgeParam n hn)),
        Finset.pair_comm (pathReturnEdgeParam n hn)]
    · have hlt : Fintype.card (Fin n) < k := by simpa using not_le.mp hk
      rw [ioCoeffC_eq_zero_of_card_lt _ ℤ hlt, map_zero, ioCoeffC_eq_zero_of_card_lt _ ℤ hlt]
  · rw [ioCoeffDAt_pathLeakModel n (by omega) ⟨n - 2, by omega⟩ (by dsimp; omega) ℤ k,
      ioCoeffDAt_pathCycleModel n hn ℤ k]
    split_ifs with hk0
    · simp [map_prod]
    · exact map_zero _

/-- The skeletal path model $\mathcal{M}_{n-1} = (P_n, \{1\}, \{n\}, \{n - 1\})$ and the return
model $\mathcal{M}_n = (P_n \cup \{n \to n - 1\}, \{1\}, \{n\}, \emptyset)$ (`2 ≤ n`) are
permutation indistinguishable. -/
theorem isPermIndistinguishable_pathLeakModel_last_pathCycleModel (n : ℕ) (hn : 2 ≤ n) :
    (pathLeakModel n (by omega) ⟨n - 2, by omega⟩).IsPermIndistinguishable
      (pathCycleModel n hn) := by
  rw [isPermIndistinguishable_iff]
  exact ⟨pathLeakToCycleEquiv n hn,
    isPermIndistinguishableVia_pathLeakModel_last_pathCycleModel n hn⟩

/-- Parameter bijection $\Phi$ between $\mathcal{M}_i$ (`i.val + 1 < n`) and $\mathcal{M}_k$
(`k.val + 1 < n`), sending leak $a_{0i}$ to leak $b_{0k}$ and swapping the outgoing path edges
$a_{(i+1)i}$ and $a_{(k+1)k}$. -/
def pathLeakSwapEquiv (n : ℕ) (hn : 0 < n) {i k : Fin n} (hi : i.val + 1 < n)
    (hk : k.val + 1 < n) : (pathLeakModel n hn i).Param ≃ (pathLeakModel n hn k).Param :=
  (pathLeakParamEquivSum n hn i).trans
    ((Equiv.sumCongr (Equiv.swap ⟨i.val, by omega⟩ ⟨k.val, by omega⟩) (Equiv.refl Unit)).trans
      (pathLeakParamEquivSum n hn k).symm)

lemma pathLeakSwapEquiv_def (n : ℕ) (hn : 0 < n) {i k : Fin n} (hi : i.val + 1 < n)
    (hk : k.val + 1 < n) :
    pathLeakSwapEquiv n hn hi hk = (pathLeakParamEquivSum n hn i).trans
      ((Equiv.sumCongr (Equiv.swap ⟨i.val, by omega⟩ ⟨k.val, by omega⟩) (Equiv.refl Unit)).trans
        (pathLeakParamEquivSum n hn k).symm) := by
  unfold pathLeakSwapEquiv; rfl

@[simp]
theorem pathLeakSwapEquiv_edge (n : ℕ) (hn : 0 < n) {i k : Fin n} (hi : i.val + 1 < n)
    (hk : k.val + 1 < n) (m : Fin (n - 1)) :
    pathLeakSwapEquiv n hn hi hk (pathLeakEdgeParam n hn i m) =
      pathLeakEdgeParam n hn k (Equiv.swap ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ m) := by
  rw [pathLeakSwapEquiv_def, Equiv.trans_apply, Equiv.trans_apply, pathLeakParamEquivSum_edge,
    Equiv.sumCongr_apply, Sum.map_inl, pathLeakParamEquivSum_symm_inl]

@[simp]
theorem pathLeakSwapEquiv_next (n : ℕ) (hn : 0 < n) {i k : Fin n} (hi : i.val + 1 < n)
    (hk : k.val + 1 < n) :
    pathLeakSwapEquiv n hn hi hk (pathNextEdgeParam n hn i hi) =
      pathNextEdgeParam n hn k hk := by
  rw [pathNextEdgeParam_eq_pathLeakEdgeParam, pathLeakSwapEquiv_edge, Equiv.swap_apply_left,
    ← pathNextEdgeParam_eq_pathLeakEdgeParam]

theorem pathLeakSwapEquiv_other_next (n : ℕ) (hn : 0 < n) {i k : Fin n} (hi : i.val + 1 < n)
    (hk : k.val + 1 < n) :
    pathLeakSwapEquiv n hn hi hk (pathLeakEdgeParam n hn i ⟨k.val, by omega⟩) =
      pathLeakEdgeParam n hn k ⟨i.val, by omega⟩ := by
  rw [pathLeakSwapEquiv_edge, Equiv.swap_apply_right]

@[simp]
theorem pathLeakSwapEquiv_leak (n : ℕ) (hn : 0 < n) {i k : Fin n} (hi : i.val + 1 < n)
    (hk : k.val + 1 < n) :
    pathLeakSwapEquiv n hn hi hk (pathLeakRateParam n hn i) = pathLeakRateParam n hn k := by
  rw [pathLeakSwapEquiv_def, Equiv.trans_apply, Equiv.trans_apply, pathLeakParamEquivSum_leak,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, pathLeakParamEquivSum_symm_inr]

/-- `pathLeakModel n hn i` and `pathLeakModel n hn k` (`i.val + 1 < n`, `k.val + 1 < n`) are
permutation indistinguishable via `pathLeakSwapEquiv n hn hi hk`. -/
theorem isPermIndistinguishableVia_pathLeakModel (n : ℕ) (hn : 0 < n) {i k : Fin n}
    (hi : i.val + 1 < n) (hk : k.val + 1 < n) :
    (pathLeakModel n hn i).IsPermIndistinguishableVia (pathLeakModel n hn k)
      (pathLeakSwapEquiv n hn hi hk) := by
  rw [isPermIndistinguishableVia_singleton_iff
    (pathLeakModel_inputs n hn i) (pathLeakModel_outputs n hn i)
    (pathLeakModel_inputs n hn k) (pathLeakModel_outputs n hn k)]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j ≤ n
    · rw [ioCoeffC_pathLeakModel n hn i hi ℤ hj, ioCoeffC_pathLeakModel n hn k hk ℤ hj,
        rename_elemSymmOn_sub_pair, pathLeakSwapEquiv_leak, pathLeakSwapEquiv_next]
    · have hlt : Fintype.card (Fin n) < j := by simpa using not_le.mp hj
      rw [ioCoeffC_eq_zero_of_card_lt _ ℤ hlt, map_zero, ioCoeffC_eq_zero_of_card_lt _ ℤ hlt]
  · rw [ioCoeffDAt_pathLeakModel n hn i hi ℤ j, ioCoeffDAt_pathLeakModel n hn k hk ℤ j]
    split_ifs with hj0
    · simp only [map_prod, MvPolynomial.rename_X, pathLeakSwapEquiv_edge]
      exact (Equiv.swap (⟨i.val, by omega⟩ : Fin (n - 1)) ⟨k.val, by omega⟩).prod_comp
        Finset.univ (fun m : Fin (n - 1) ↦
          (MvPolynomial.X (pathLeakEdgeParam n hn k m) :
            MvPolynomial (pathLeakModel n hn k).Param ℤ))
        (fun _ _ ↦ Finset.mem_univ _)
    · exact map_zero _

/-- Any two non-output single-leak skeletal path models `pathLeakModel n hn i` and
`pathLeakModel n hn k` (`i.val + 1 < n`, `k.val + 1 < n`) are permutation indistinguishable. -/
theorem isPermIndistinguishable_pathLeakModel (n : ℕ) (hn : 0 < n) {i k : Fin n}
    (hi : i.val + 1 < n) (hk : k.val + 1 < n) :
    (pathLeakModel n hn i).IsPermIndistinguishable (pathLeakModel n hn k) := by
  rw [isPermIndistinguishable_iff]
  exact ⟨pathLeakSwapEquiv n hn hi hk, isPermIndistinguishableVia_pathLeakModel n hn hi hk⟩

/-- Any two single-leak skeletal path models `pathLeakModel n hn i` and `pathLeakModel n hn k` with
`i.val < k.val` and `k.val + 1 < n` are permutation indistinguishable. -/
theorem isPermIndistinguishable_pathLeakModel_of_lt (n : ℕ) (hn : 0 < n) {i k : Fin n}
    (hik : i.val < k.val) (hk : k.val + 1 < n) :
    (pathLeakModel n hn i).IsPermIndistinguishable (pathLeakModel n hn k) :=
  isPermIndistinguishable_pathLeakModel n hn (by omega) hk

/-- By transitivity, every non-output single-leak skeletal path model `pathLeakModel n (by omega) i`
(`i.val + 1 < n`, `2 ≤ n`) is permutation indistinguishable from `pathCycleModel n hn`. -/
theorem isPermIndistinguishable_pathLeakModel_pathCycleModel (n : ℕ) (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val + 1 < n) :
    (pathLeakModel n (by omega) i).IsPermIndistinguishable (pathCycleModel n hn) :=
  (isPermIndistinguishable_pathLeakModel n (by omega) hi (by dsimp; omega :
    (⟨n - 2, by omega⟩ : Fin n).val + 1 < n)).trans
    (isPermIndistinguishable_pathLeakModel_last_pathCycleModel n hn)

end IndistinguishabilityTheorems

/-! ### Sharpness at the Output Leak `i = n - 1` -/

section OutputLeakSharpness

private lemma isIncomingForest_arcFinset_pathLeakModel_last (n : ℕ) (hn : 0 < n) :
    IsIncomingForest
      (arcFinset (pathLeakModel n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).associatedGraph) := by
  rw [isIncomingForest_iff]
  refine ⟨isForest_restrictGraph_pathLeakModel n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
    fun x y₁ y₂ h₁ h₂ ↦ ?_⟩
  have ha₁ := mem_arcFinset.mp h₁; have ha₂ := mem_arcFinset.mp h₂
  rcases x with _ | u
  · simp at ha₁
  · rcases y₁ with _ | v₁ <;> rcases y₂ with _ | v₂
    · rfl
    · have hu : u = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by simpa using ha₁
      have hval : u.val + 1 = v₂.val := by simpa [Digraph.orientedPath_adj] using ha₂
      have hu_val : u.val = n - 1 := by simpa using congrArg Fin.val hu
      omega
    · have hu : u = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by simpa using ha₂
      have hval : u.val + 1 = v₁.val := by simpa [Digraph.orientedPath_adj] using ha₁
      have hu_val : u.val = n - 1 := by simpa using congrArg Fin.val hu
      omega
    · have hv₁ : u.val + 1 = v₁.val := by simpa [Digraph.orientedPath_adj] using ha₁
      have hv₂ : u.val + 1 = v₂.val := by simpa [Digraph.orientedPath_adj] using ha₂
      exact congrArg some (Fin.ext (hv₁.symm.trans hv₂))

/-- When the single leak sits at the output vertex `n - 1` (`0 < n`), the degree-`0` left-hand
input-output coefficient `c_0` is nonzero (specifically `∏ p, MvPolynomial.X p`). -/
theorem ioCoeffC_pathLeakModel_last_zero_ne_zero (n : ℕ) (hn : 0 < n) :
    (pathLeakModel n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).ioCoeffC ℤ 0 ≠ 0 := by
  set M := pathLeakModel n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hcard : (arcFinset M.associatedGraph).card = n := by
    rw [card_arcFinset_associatedGraph, card_param_pathLeakModel]
  have hfor : incomingForests M.associatedGraph n = {arcFinset M.associatedGraph} := by
    ext F; simp only [mem_incomingForests, Finset.mem_singleton]
    refine ⟨fun ⟨hsub, _, hc⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by omega), ?_⟩
    rintro rfl
    exact ⟨Finset.Subset.rfl, isIncomingForest_arcFinset_pathLeakModel_last n hn, hcard⟩
  have hc0 : M.ioCoeffC ℤ 0 =
      ∑ F ∈ incomingForests M.associatedGraph n, productivity (M.associatedEdgeWeight ℤ) F := by
    rw [ioCoeffC_eq_sum_incomingForests M ℤ (Nat.zero_le _), Fintype.card_fin, Nat.sub_zero]
  rw [hc0, hfor, Finset.sum_singleton, productivity_def]
  intro hzero
  have hev := congrArg (MvPolynomial.eval (fun _ : M.Param ↦ (1 : ℤ))) hzero
  simp only [map_prod, map_zero] at hev
  have hprod : ∏ e ∈ arcFinset M.associatedGraph,
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (M.associatedEdgeWeight ℤ e) = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    have hadj := mem_arcFinset.mp he
    rcases e with ⟨_ | u, _ | v⟩
    · simp at hadj
    · simp at hadj
    · have hu : u ∈ M.leaks := by simpa using hadj
      simp [associatedEdgeWeight_some_none_of_mem M ℤ hu]
    · have huv : M.graph.Adj u v := by simpa using hadj
      simp [associatedEdgeWeight_some_some_of_adj M ℤ huv]
  exact one_ne_zero (hprod.symm.trans hev)

/-- Sharpness of the bound `i < n`: for `2 ≤ n` and `k.val + 1 < n`, the output-leak model
`pathLeakModel n (by omega) ⟨n - 1, by omega⟩` is not permutation indistinguishable from
`pathLeakModel n (by omega) k`. -/
theorem not_isPermIndistinguishable_pathLeakModel_last (n : ℕ) (hn : 2 ≤ n) {k : Fin n}
    (hk : k.val + 1 < n) :
    ¬ (pathLeakModel n (by omega) ⟨n - 1, by omega⟩).IsPermIndistinguishable
        (pathLeakModel n (by omega) k) := by
  intro h
  rw [isPermIndistinguishable_iff] at h
  obtain ⟨Φ, hvia⟩ := h
  have hC := hvia.rename_ioCoeffC ℤ 0
  rw [ioCoeffC_pathLeakModel_zero n (by omega) k hk ℤ] at hC
  exact ioCoeffC_pathLeakModel_last_zero_ne_zero n (by omega)
    ((map_eq_zero_iff (MvPolynomial.rename Φ) (MvPolynomial.rename_injective Φ Φ.injective)).mp hC)

/-- Sharpness of the bound `i < n`: for `2 ≤ n`, the output-leak model
`pathLeakModel n (by omega) ⟨n - 1, by omega⟩` is not permutation indistinguishable from
`pathCycleModel n hn`. -/
theorem not_isPermIndistinguishable_pathLeakModel_last_cycle (n : ℕ) (hn : 2 ≤ n) :
    ¬ (pathLeakModel n (by omega) ⟨n - 1, by omega⟩).IsPermIndistinguishable
        (pathCycleModel n hn) := by
  intro h
  rw [isPermIndistinguishable_iff] at h
  obtain ⟨Φ, hvia⟩ := h
  have hC := hvia.rename_ioCoeffC ℤ 0
  rw [ioCoeffC_pathCycleModel_zero n hn ℤ] at hC
  exact ioCoeffC_pathLeakModel_last_zero_ne_zero n (by omega)
    ((map_eq_zero_iff (MvPolynomial.rename Φ) (MvPolynomial.rename_injective Φ Φ.injective)).mp hC)

end OutputLeakSharpness

end LinearCompartmentalModel

end Papers.arxiv_2412_01135

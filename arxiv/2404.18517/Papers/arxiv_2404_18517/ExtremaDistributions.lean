module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joanna N. Chen, Sergey Kitaev, and Philip B.
Zhang, "Distributions of statistics on separable permutations", arXiv:2404.18517v1,
https://arxiv.org/abs/2404.18517v1.
Original paper copyright (c) 2024 Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18517.FunctionalEquations
public import Papers.arxiv_2404_18517.PowerSeriesSqrt

/-!
# Distributions of Extrema Statistics and Pairs on Separable Permutations

Formalization under standard Lean axioms of the closed-form radical and rational generating
series for single record statistics (`lmax`, `rmax`, `lmin`, `rmin`) and pairs of record statistics
across all, sum-irreducible, and sum-reducible separable permutations from Sections 1.1–1.3 and
2.2–2.4 of Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang, *Distributions of statistics on
separable permutations* (`arXiv:2404.18517v1`).

## Main declarations

- **Unrefined radical generating series**: `sepGenSeries_ones_eq_radical`,
  `irrSepGenSeries_ones_eq_X_add_half`, `irrSepGenSeries_ones_eq_radical`.
- **Single record statistic generating series**: `sepSingleRecordSeries`, `irrRmaxSeries`,
  `statTupleGenSeries_separable_singleton_eq`, `sepSingleRecordSeries_sub_irrRmaxSeries_eq`,
  `sepSingleRecordSeries_quadratic_eq`, `irrRmaxSeries_quadratic_eq`,
  `sepStatRadicalDen_mul_sepSingleRecordSeries`,
  `sepStatRadicalDen_mul_statTupleGenSeries_singleton`, `coe_sepSingleRecordSeries_eq_div`,
  `coe_statTupleGenSeries_singleton_eq_div`.
- **Single-record irreducible/reducible distributions & Table 1**: `irrRmaxSeries_eq_invOfUnit`,
  `irrSepGenSeries_lmax_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit`,
  `coeff_statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_table1`,
  `coeff_statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_table1`, field-inverse counterparts
  (`*_eq_inv`), and size-`1` discrepancy witnesses `table1_reducible_lmax_discrepancy`,
  `table1_irreducible_lmax_discrepancy`, `table1_reducible_lmax_discrepancy_rat`,
  `table1_irreducible_lmax_discrepancy_rat`.
- **Joint distribution of pairs in `{(lmax, rmax), (lmin, rmin), (lmin, lmax), (rmin, rmax)}`**:
  `sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq`, `sepGenSeries_lmax_rmax_eq`,
  `irrSepGenSeries_lmax_rmax_eq`, `areEquidistributedOn_irrSeparable_pair_set2`,
  `areEquidistributedOn_redSeparable_pair_set2`,
  `statTupleGenSeries_separable_pair_set2_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_pair_set2_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_pair_set2_eq_invOfUnit`, field-inverse counterparts
  (`*_eq_inv`), and initial coefficients (`n = 1..4` for `S` and `n = 1..5` for `I`).
- **Joint distribution of pairs in `{(rmax, lmin), (lmax, rmin)}` & Table 2**:
  `sepSingleRecordSeries_mul_irrRmaxSeries_comm`, `sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq`,
  `sepGenSeries_rmax_lmin_eq`, `irrSepGenSeries_rmax_lmin_eq`,
  `statTupleGenSeries_separable_pair_set1_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_rmax_lmin_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_rmax_lmin_eq`,
  `statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_lmax_rmin_eq`,
  `coeff_statTupleGenSeries_redSeparable_lmax_rmin_eq_table2`,
  `coeff_statTupleGenSeries_irrSeparable_lmax_rmin_eq_table2`, field-inverse counterparts
  (`*_eq_inv`), size-`1` discrepancy witnesses `table2_reducible_lmax_rmin_discrepancy`,
  `table2_irreducible_lmax_rmin_discrepancy`, `table2_reducible_lmax_rmin_discrepancy_rat`,
  `table2_irreducible_lmax_rmin_discrepancy_rat`, and initial coefficients (`n = 1..4` for `S` and
  `n = 1..5` for `I`).

## Source correspondence

`arXiv:2404.18517v1`, Sections 1.1, 1.3, and 2.2–2.4 (see `README.md` for formalization notes):
- Section 1.1 (generating series for `S(t)` and `I(t)`, lines 167–173, 239):
  `sepGenSeries_ones_eq_radical`, `irrSepGenSeries_ones_eq_X_add_half`,
  `irrSepGenSeries_ones_eq_radical`.
- Theorem 5 (lines 248–253) & Section 2.2 (lines 415–429): `sepSingleRecordSeries`,
  `irrRmaxSeries`, `statTupleGenSeries_separable_singleton_eq`,
  `sepSingleRecordSeries_sub_irrRmaxSeries_eq`, `sepSingleRecordSeries_quadratic_eq`,
  `irrRmaxSeries_quadratic_eq`, `sepStatRadicalDen_mul_statTupleGenSeries_singleton`,
  `coe_statTupleGenSeries_singleton_eq_div`.
- Table 1 (lines 255–268):
  `statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit`,
  `coeff_statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_table1`,
  `coeff_statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_table1`,
  `statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_inv`,
  `statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_inv`,
  `statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_inv`,
  `statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_inv`.
- Theorem 6 (lines 285–289) & Section 2.3 (lines 430–457):
  `sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq`, `sepGenSeries_lmax_rmax_eq`,
  `irrSepGenSeries_lmax_rmax_eq`, `statTupleGenSeries_separable_pair_set2_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_pair_set2_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_pair_set2_eq_invOfUnit`,
  `statTupleGenSeries_separable_pair_set2_eq_inv`,
  `statTupleGenSeries_irrSeparable_pair_set2_eq_inv`,
  `statTupleGenSeries_redSeparable_pair_set2_eq_inv`, `coeff_one_sepGenSeries_lmax_rmax`,
  `coeff_two_sepGenSeries_lmax_rmax`, `coeff_three_sepGenSeries_lmax_rmax`,
  `coeff_four_sepGenSeries_lmax_rmax`, `coeff_two_irrSepGenSeries_lmax_rmax`,
  `coeff_three_irrSepGenSeries_lmax_rmax`, `coeff_four_irrSepGenSeries_lmax_rmax`,
  `coeff_five_irrSepGenSeries_lmax_rmax`.
- Theorem 7 (lines 291–293), Table 2 (lines 325–338), & Section 2.4 (lines 460–484):
  `sepSingleRecordSeries_mul_irrRmaxSeries_comm`, `sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq`,
  `sepGenSeries_rmax_lmin_eq`, `irrSepGenSeries_rmax_lmin_eq`,
  `statTupleGenSeries_separable_pair_set1_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_rmax_lmin_eq_invOfUnit`,
  `statTupleGenSeries_redSeparable_rmax_lmin_eq`,
  `statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit`,
  `statTupleGenSeries_irrSeparable_lmax_rmin_eq`,
  `statTupleGenSeries_separable_pair_set1_eq_inv`,
  `statTupleGenSeries_irrSeparable_rmax_lmin_eq_inv`,
  `statTupleGenSeries_redSeparable_lmax_rmin_eq_inv`, `coeff_one_sepGenSeries_rmax_lmin`,
  `coeff_two_sepGenSeries_rmax_lmin`, `coeff_three_sepGenSeries_rmax_lmin`,
  `coeff_four_sepGenSeries_rmax_lmin`, `coeff_two_irrSepGenSeries_rmax_lmin`,
  `coeff_three_irrSepGenSeries_rmax_lmin`, `coeff_four_irrSepGenSeries_rmax_lmin`,
  `coeff_five_irrSepGenSeries_rmax_lmin`.
-/

@[expose] public section

open scoped PowerSeries
open PowerSeries (X C)
open PatternPerm

namespace Papers.arxiv_2404_18517

/-! ### 1. Radical generating series for all and sum-irreducible separable permutations -/

section RadicalUnrefined

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Closed-form radical generating series `S(t) = (1 - t - √(1 - 6 t + t^2)) / 2` for separable
permutations over any commutative `ℚ`-algebra `R`. -/
theorem sepGenSeries_ones_eq_radical :
    sepGenSeries (1 : R) 1 1 1 1 1 =
      (1 - X - unitSqrt (schroderDiscr R)) *
        C (algebraMap ℚ R (1 / 2)) := by
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ R))
    sepGenSeries_ones_eq_X_mul_largeSchroderSeries
  rw [map_sepGenSeries, map_one, map_mul, PowerSeries.map_X] at hmap
  exact hmap.trans X_mul_map_largeSchroderSeries

/-- Linear relation `I(t) = t + (S(t) - t) / 2` between sum-irreducible and all separable
permutation generating series over any commutative `ℚ`-algebra `R`. -/
theorem irrSepGenSeries_ones_eq_X_add_half :
    irrSepGenSeries (1 : R) 1 1 1 1 1 =
      X + C (algebraMap ℚ R (1 / 2)) * (sepGenSeries (1 : R) 1 1 1 1 1 - X) := by
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) irrSepGenSeries_ones_eq
  simpa only [map_irrSepGenSeries, map_sepGenSeries, map_one, map_add, map_mul, map_sub,
    PowerSeries.map_X, PowerSeries.map_C] using hmap

/-- Closed-form radical generating series `I(t) = (1 + t - √(1 - 6 t + t^2)) / 4` for
sum-irreducible separable permutations over any commutative `ℚ`-algebra `R`. -/
theorem irrSepGenSeries_ones_eq_radical :
    irrSepGenSeries (1 : R) 1 1 1 1 1 =
      (1 + X - unitSqrt (schroderDiscr R)) *
        C (algebraMap ℚ R (1 / 4)) := by
  have hS := congrArg (PowerSeries.map (algebraMap ℚ R))
    sepGenSeries_ones_eq_X_mul_largeSchroderSeries
  rw [map_sepGenSeries, map_one, map_mul, PowerSeries.map_X] at hS
  rw [irrSepGenSeries_ones_eq_X_add_half, hS]
  exact X_add_half_mul_X_mul_map_largeSchroderSeries_sub_X

end RadicalUnrefined

/-! ### 2. Single record statistic: quadratic equations, radical solution, and Table 1 -/

section SingleRecordSemiring

variable {R : Type*} [CommSemiring R]

/-- Single-record generating series `S(t, z) := S(t, 1, 1, 1, z, 1, 1) ∈ R⟦X⟧` on separable
permutations. -/
noncomputable def sepSingleRecordSeries (z : R) : R⟦X⟧ := sepGenSeries 1 1 1 z 1 1
theorem sepSingleRecordSeries_def (z : R) :
    sepSingleRecordSeries z = sepGenSeries 1 1 1 z 1 1 := rfl

/-- Right-to-left maximum generating series `I(t, z) := I(t, 1, 1, 1, z, 1, 1) ∈ R⟦X⟧` on
sum-irreducible separable permutations. -/
noncomputable def irrRmaxSeries (z : R) : R⟦X⟧ := irrSepGenSeries 1 1 1 z 1 1
theorem irrRmaxSeries_def (z : R) : irrRmaxSeries z = irrSepGenSeries 1 1 1 z 1 1 := rfl

@[simp, grind =] theorem coeff_sepSingleRecordSeries (z : R) (n : ℕ) :
    PowerSeries.coeff n (sepSingleRecordSeries z) = ∑ π ∈ separablePermsOfSize n, z ^ π.rmax := by
  simp [sepSingleRecordSeries_def, sepPermWeight_def]
@[simp, grind =] theorem coeff_irrRmaxSeries (z : R) (n : ℕ) :
    PowerSeries.coeff n (irrRmaxSeries z) = ∑ π ∈ irrSeparablePermsOfSize n, z ^ π.rmax := by
  simp [irrRmaxSeries_def, sepPermWeight_def]
@[simp, grind =] theorem constantCoeff_sepSingleRecordSeries (z : R) :
    PowerSeries.constantCoeff (sepSingleRecordSeries z) = 0 :=
  constantCoeff_sepGenSeries 1 1 1 z 1 1
@[simp, grind =] theorem constantCoeff_irrRmaxSeries (z : R) :
    PowerSeries.constantCoeff (irrRmaxSeries z) = 0 := constantCoeff_irrSepGenSeries 1 1 1 z 1 1
/-- Linear coefficient `[X^1] S(t, z) = z` of the single-record generating series on separable
permutations. -/
theorem coeff_one_sepSingleRecordSeries (z : R) :
    PowerSeries.coeff 1 (sepSingleRecordSeries z) = z := by
  rw [sepSingleRecordSeries_def, coeff_one_sepGenSeries]; ring

/-- Linear coefficient `[X^1] I(t, z) = z` of the right-to-left maximum generating series on
sum-irreducible separable permutations. -/
theorem coeff_one_irrRmaxSeries (z : R) : PowerSeries.coeff 1 (irrRmaxSeries z) = z := by
  rw [irrRmaxSeries_def, coeff_one_irrSepGenSeries]; ring
@[simp] theorem map_sepSingleRecordSeries {S : Type*} [CommSemiring S] (f : R →+* S) (z : R) :
    PowerSeries.map f (sepSingleRecordSeries z) = sepSingleRecordSeries (f z) := by
  rw [sepSingleRecordSeries_def, map_sepGenSeries, map_one]; rfl
@[simp] theorem map_irrRmaxSeries {S : Type*} [CommSemiring S] (f : R →+* S) (z : R) :
    PowerSeries.map f (irrRmaxSeries z) = irrRmaxSeries (f z) := by
  rw [irrRmaxSeries_def, map_irrSepGenSeries, map_one]; rfl

private lemma statTupleGenSeries_singleton_rmax_eq (F : ℕ → Finset PatternPerm) (z : R) :
    statTupleGenSeries F ![rmax] ![z] =
      PowerSeries.mk fun n ↦ ∑ π ∈ F n, sepPermWeight 1 1 1 z 1 1 π := by
  ext n; simp [sepPermWeight_def]

/-- Every classical record statistic `stat ∈ {lmax, rmax, lmin, rmin}` has generating series
`sepSingleRecordSeries z` on separable permutations. -/
theorem statTupleGenSeries_separable_singleton_eq {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) (z : R) :
    statTupleGenSeries separablePermsOfSize ![stat] ![z] = sepSingleRecordSeries z := by
  have hmem : (![stat] : Fin 1 → PatternPerm → ℕ) ∈
      ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ)) := by
    rcases hstat with rfl | rfl | rfl | rfl <;> simp
  rw [statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_singleton_record (s' := ![rmax]) hmem (by simp))
    ![z],
    statTupleGenSeries_singleton_rmax_eq, ← sepGenSeries_def, ← sepSingleRecordSeries_def]

private lemma sepGenSeries_lmax_eq_sepSingleRecordSeries (z : R) :
    sepGenSeries 1 1 z 1 1 1 = sepSingleRecordSeries z := by
  rw [← statTupleGenSeries_separable_singleton_eq (stat := lmax) (by simp) z]
  ext n; simp [sepPermWeight_def]

private lemma sepGenSeries_lmin_eq_sepSingleRecordSeries (z : R) :
    sepGenSeries 1 1 1 1 z 1 = sepSingleRecordSeries z := by
  rw [← statTupleGenSeries_separable_singleton_eq (stat := lmin) (by simp) z]
  ext n; simp [sepPermWeight_def]

/-- Over any nontrivial commutative semiring, `1 + sepSingleRecordSeries z` has nonzero constant
coefficient (`= 1`). -/
theorem constantCoeff_one_add_sepSingleRecordSeries_ne_zero [Nontrivial R] (z : R) :
    PowerSeries.constantCoeff (1 + sepSingleRecordSeries z) ≠ 0 := by simp

end SingleRecordSemiring

section RevComplementEquidist

private lemma mem_irrSep_revComplement {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ irrSeparablePermsOfSize n) : π.revComplement ∈ irrSeparablePermsOfSize n :=
  let ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
  mem_irrSeparablePermsOfSize.mpr ⟨(size_revComplement π).trans hsz,
    (isSeparablePerm_revComplement_iff π).mpr hsep, (isSumIrreducible_revComplement_iff π).mpr hirr⟩

private lemma mem_redSep_revComplement {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ redSeparablePermsOfSize n) : π.revComplement ∈ redSeparablePermsOfSize n :=
  let ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
  mem_redSeparablePermsOfSize.mpr ⟨(size_revComplement π).trans hsz,
    (isSeparablePerm_revComplement_iff π).mpr hsep, (isSumReducible_revComplement_iff π).mpr hred⟩

private lemma mem_irrSep_inv {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ irrSeparablePermsOfSize n) : π.inv ∈ irrSeparablePermsOfSize n :=
  let ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
  mem_irrSeparablePermsOfSize.mpr ⟨(size_inv π).trans hsz,
    (isSeparablePerm_inv_iff π).mpr hsep, (isSumIrreducible_inv_iff π).mpr hirr⟩

private lemma mem_redSep_inv {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ redSeparablePermsOfSize n) : π.inv ∈ redSeparablePermsOfSize n :=
  let ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
  mem_redSeparablePermsOfSize.mpr ⟨(size_inv π).trans hsz,
    (isSeparablePerm_inv_iff π).mpr hsep, (isSumReducible_inv_iff π).mpr hred⟩

private lemma areEquidistributedOn_irrSeparable_lmin_rmax :
    AreEquidistributedOn irrSeparablePermsOfSize ![lmin] ![rmax] :=
  areEquidistributedOn_of_involutive (fun _ ↦ revComplement) (fun _ ↦ revComplement_revComplement)
    (fun _ _ ↦ mem_irrSep_revComplement) fun _ π i ↦ by fin_cases i; simp

private lemma areEquidistributedOn_redSeparable_lmin_rmax :
    AreEquidistributedOn redSeparablePermsOfSize ![lmin] ![rmax] :=
  areEquidistributedOn_of_involutive (fun _ ↦ revComplement) (fun _ ↦ revComplement_revComplement)
    (fun _ _ ↦ mem_redSep_revComplement) fun _ π i ↦ by fin_cases i; simp

end RevComplementEquidist

section SingleRecordRing

variable {R : Type*} [CommRing R]

/-- Both factorizations `S(t, y) - I(t, y) = I(t) S(t, y) = I(t, y) S(t)` of the reducible
`rmax` generating series on separable permutations. -/
theorem sepSingleRecordSeries_sub_irrRmaxSeries_eq (y : R) :
    sepSingleRecordSeries y - irrRmaxSeries y =
        irrSepGenSeries 1 1 1 1 1 1 * sepSingleRecordSeries y ∧
      sepSingleRecordSeries y - irrRmaxSeries y =
        irrRmaxSeries y * sepGenSeries 1 1 1 1 1 1 := by
  obtain ⟨h1, h2⟩ := sepGenSeries_sub_irrSepGenSeries_eq (1 : R) 1 1 y 1 1
  rw [map_one, one_mul, ← sepSingleRecordSeries_def, ← irrRmaxSeries_def] at h1 h2
  exact ⟨h1, h2⟩

/-- Quadratic functional equation `S(t, y) = y t (S(t, y) + 1) + I(t) (S(t, y) + 1) S(t, y)` for
the single-record generating series on separable permutations. -/
theorem sepSingleRecordSeries_quadratic_eq (y : R) :
    sepSingleRecordSeries y =
      C y * X * (sepSingleRecordSeries y + 1) +
        irrSepGenSeries 1 1 1 1 1 1 * (sepSingleRecordSeries y + 1) * sepSingleRecordSeries y := by
  have hS := sepGenSeries_eq (1 : R) 1 1 y 1 1
  rw [ ← irrRmaxSeries_def, ← sepSingleRecordSeries_def y] at hS
  simp only [one_mul, mul_one, map_one] at hS
  obtain ⟨h1, h2⟩ := sepSingleRecordSeries_sub_irrRmaxSeries_eq y
  rw [mul_comm (sepGenSeries 1 1 1 1 1 1), ← h2, h1] at hS
  linear_combination hS

/-- Functional equation `I(t, y) = y t (S(t, y) + 1) + (S(t, y) - I(t, y)) S(t, y)` for the
sum-irreducible `rmax` generating series on separable permutations. -/
theorem irrRmaxSeries_quadratic_eq (y : R) :
    irrRmaxSeries y =
      C y * X * (sepSingleRecordSeries y + 1) +
        (sepSingleRecordSeries y - irrRmaxSeries y) * sepSingleRecordSeries y := by
  have hI := irrSepGenSeries_eq (1 : R) 1 1 y 1 1
  simp only [one_mul, mul_one, map_one, ← sepSingleRecordSeries_def, ← irrRmaxSeries_def] at hI
  linear_combination hI

/-- Rational expression `I(t, z) = S(t, z)^2 (1 + S(t, z))⁻¹ + z t` for `irrRmaxSeries z` over
any commutative ring via `PowerSeries.invOfUnit`. -/
theorem irrRmaxSeries_eq_invOfUnit (z : R) :
    irrRmaxSeries z =
      sepSingleRecordSeries z ^ 2 * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 +
        C z * X := by
  have hunit : (1 + sepSingleRecordSeries z) *
      PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hlin : (1 + sepSingleRecordSeries z) * irrRmaxSeries z =
      sepSingleRecordSeries z ^ 2 + C z * X * (1 + sepSingleRecordSeries z) := by
    linear_combination irrRmaxSeries_quadratic_eq z
  linear_combination
    PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 * hlin +
    (C z * X - irrRmaxSeries z) * hunit

/-- For `stat ∈ {rmax, lmin}`, the generating series on sum-irreducible separable permutations is
`S(t, z)^2 (1 + S(t, z))⁻¹ + z t`. -/
theorem statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_invOfUnit
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) (z : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z ^ 2 * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 +
        C z * X := by
  have hrmax : statTupleGenSeries irrSeparablePermsOfSize ![rmax] ![z] = irrRmaxSeries z := by
    rw [statTupleGenSeries_singleton_rmax_eq, ← irrSepGenSeries_def, ← irrRmaxSeries_def]
  rcases hstat with rfl | rfl
  · exact hrmax.trans (irrRmaxSeries_eq_invOfUnit z)
  · rw [statTupleGenSeries_eq_of_areEquidistributedOn
      areEquidistributedOn_irrSeparable_lmin_rmax ![z], hrmax]
    exact irrRmaxSeries_eq_invOfUnit z

/-- For `stat ∈ {rmax, lmin}`, the generating series on sum-reducible separable permutations is
`S(t, z) (1 + S(t, z))⁻¹ - z t`. -/
theorem statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_invOfUnit
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) (z : R) :
    statTupleGenSeries redSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 -
        C z * X := by
  have hunit : (1 + sepSingleRecordSeries z) *
      PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hrmax : statTupleGenSeries redSeparablePermsOfSize ![rmax] ![z] =
      sepSingleRecordSeries z - irrRmaxSeries z := by
    rw [statTupleGenSeries_singleton_rmax_eq, ← redSepGenSeries_def,
      ← sepGenSeries_sub_irrSepGenSeries, ← sepSingleRecordSeries_def, ← irrRmaxSeries_def]
  have hval : sepSingleRecordSeries z - irrRmaxSeries z =
      sepSingleRecordSeries z * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 -
        C z * X := by
    rw [irrRmaxSeries_eq_invOfUnit]
    linear_combination -sepSingleRecordSeries z * hunit
  rcases hstat with rfl | rfl
  · exact hrmax.trans hval
  · rw [statTupleGenSeries_eq_of_areEquidistributedOn
      areEquidistributedOn_redSeparable_lmin_rmax ![z], hrmax]
    exact hval

/-- For `stat ∈ {lmax, rmin}`, the generating series on sum-reducible separable permutations is
`S(t, z)^2 (1 + S(t, z))⁻¹` (differing from the `{rmax, lmin}` irreducible formula by `-z t`). -/
theorem statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) (z : R) :
    statTupleGenSeries redSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z ^ 2 * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 := by
  have htr : (∀ π (i : Fin 1), (![stat] : Fin 1 → _) i π = (![rmax] : Fin 1 → _) i π.reverse) ∨
      (∀ π (i : Fin 1), (![stat] : Fin 1 → _) i π = (![rmax] : Fin 1 → _) i π.complement) := by
    rcases hstat with rfl | rfl
    · exact Or.inl fun π i ↦ by fin_cases i; simp
    · exact Or.inr fun π i ↦ by fin_cases i; simp
  rw [statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats htr
    (fun i ↦ by fin_cases i; simp) ![z],
    statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_invOfUnit (by simp) z,
    Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, add_sub_cancel_right]

/-- For `stat ∈ {lmax, rmin}`, the generating series on sum-irreducible separable permutations is
`S(t, z) (1 + S(t, z))⁻¹` (differing from the `{rmax, lmin}` reducible formula by `+z t`). -/
theorem statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) (z : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 := by
  have htr : (∀ π (i : Fin 1), (![stat] : Fin 1 → _) i π = (![rmax] : Fin 1 → _) i π.reverse) ∨
      (∀ π (i : Fin 1), (![stat] : Fin 1 → _) i π = (![rmax] : Fin 1 → _) i π.complement) := by
    rcases hstat with rfl | rfl
    · exact Or.inl fun π i ↦ by fin_cases i; simp
    · exact Or.inr fun π i ↦ by fin_cases i; simp
  rw [statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats htr
    (fun i ↦ by fin_cases i; simp) ![z],
    statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_invOfUnit (by simp) z,
    Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, sub_add_cancel]

/-- Rational expression `I_{lmax}(t, x) = S(t, x) (1 + S(t, x))⁻¹` for `irrSepGenSeries 1 1 x 1 1 1`
used in solving the `(lmax, rmax)` functional equation. -/
theorem irrSepGenSeries_lmax_eq_invOfUnit (x : R) :
    irrSepGenSeries 1 1 x 1 1 1 =
      sepSingleRecordSeries x * PowerSeries.invOfUnit (1 + sepSingleRecordSeries x) 1 := by
  rw [← statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit (stat := lmax) (by simp) x]
  ext n; simp [sepPermWeight_def]

/-- For every `n ≥ 2` and `stat ∈ {lmax, rmin}`, the degree-`n` coefficient on sum-reducible
separable permutations agrees with `S(t, z)^2 (1 + S(t, z))⁻¹ + z t`. -/
theorem coeff_statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_table1
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) (z : R)
    {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (statTupleGenSeries redSeparablePermsOfSize ![stat] ![z]) =
      PowerSeries.coeff n
        (sepSingleRecordSeries z ^ 2 * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 +
          C z * X) := by
  rw [statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit hstat z, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega : n ≠ 1), mul_zero,
    add_zero]

/-- For every `n ≥ 2` and `stat ∈ {lmax, rmin}`, the degree-`n` coefficient on sum-irreducible
separable permutations agrees with `S(t, z) (1 + S(t, z))⁻¹ - z t`. -/
theorem coeff_statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_table1
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) (z : R)
    {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (statTupleGenSeries irrSeparablePermsOfSize ![stat] ![z]) =
      PowerSeries.coeff n
        (sepSingleRecordSeries z * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 -
          C z * X) := by
  rw [statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit hstat z, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega : n ≠ 1), mul_zero,
    sub_zero]

/-- Whenever `z ≠ 0`, the reducible `lmax` generating series differs from
`S(t, z)^2 (1 + S(t, z))⁻¹ + z t` at degree `1`. -/
theorem table1_reducible_lmax_discrepancy {z : R} (hz : z ≠ 0) :
    statTupleGenSeries redSeparablePermsOfSize ![lmax] ![z] ≠
      sepSingleRecordSeries z ^ 2 * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 +
        C z * X := by
  rw [statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit (by simp) z]
  intro h
  have hc := congrArg (PowerSeries.coeff 1) (show C z * X = 0 by linear_combination -h)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one, map_zero] at hc
  exact hz hc

/-- Whenever `z ≠ 0`, the irreducible `lmax` generating series differs from
`S(t, z) (1 + S(t, z))⁻¹ - z t` at degree `1`. -/
theorem table1_irreducible_lmax_discrepancy {z : R} (hz : z ≠ 0) :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax] ![z] ≠
      sepSingleRecordSeries z * PowerSeries.invOfUnit (1 + sepSingleRecordSeries z) 1 -
        C z * X := by
  rw [statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit (by simp) z]
  intro h
  have hc := congrArg (PowerSeries.coeff 1) (show C z * X = 0 by linear_combination h)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one, map_zero] at hc
  exact hz hc

end SingleRecordRing

section SingleRecordTable1Rat

/-- Concrete `z = 1` over `ℚ` witness that the reducible `lmax` generating series differs from
`S(t, 1)^2 (1 + S(t, 1))⁻¹ + t`. -/
theorem table1_reducible_lmax_discrepancy_rat :
    statTupleGenSeries redSeparablePermsOfSize ![lmax] ![(1 : ℚ)] ≠
      sepSingleRecordSeries (1 : ℚ) ^ 2 *
          PowerSeries.invOfUnit (1 + sepSingleRecordSeries (1 : ℚ)) 1 +
        C (1 : ℚ) * X :=
  table1_reducible_lmax_discrepancy one_ne_zero

/-- Concrete `z = 1` over `ℚ` witness that the irreducible `lmax` generating series differs from
`S(t, 1) (1 + S(t, 1))⁻¹ - t`. -/
theorem table1_irreducible_lmax_discrepancy_rat :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax] ![(1 : ℚ)] ≠
      sepSingleRecordSeries (1 : ℚ) *
          PowerSeries.invOfUnit (1 + sepSingleRecordSeries (1 : ℚ)) 1 -
        C (1 : ℚ) * X :=
  table1_irreducible_lmax_discrepancy one_ne_zero

end SingleRecordTable1Rat

section SingleRecordField

variable {K : Type*} [Field K]

/-- Rational expression `I(t, z) = S(t, z)^2 (1 + S(t, z))⁻¹ + z t` over a field `K`. -/
theorem irrRmaxSeries_eq_inv (z : K) :
    irrRmaxSeries z =
      sepSingleRecordSeries z ^ 2 * (1 + sepSingleRecordSeries z)⁻¹ + C z * X := by
  rw [irrRmaxSeries_eq_invOfUnit z,
    PowerSeries.invOfUnit_eq' (1 + sepSingleRecordSeries z) 1 (by simp)]

/-- Over a field `K`, for `stat ∈ {rmax, lmin}`, the irreducible separable generating series is
`S(t, z)^2 (1 + S(t, z))⁻¹ + z t`. -/
theorem statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_inv
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) (z : K) :
    statTupleGenSeries irrSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z ^ 2 * (1 + sepSingleRecordSeries z)⁻¹ + C z * X := by
  rw [statTupleGenSeries_irrSeparable_singleton_rmax_lmin_eq_invOfUnit hstat z,
    PowerSeries.invOfUnit_eq' (1 + sepSingleRecordSeries z) 1 (by simp)]

/-- Over a field `K`, for `stat ∈ {rmax, lmin}`, the reducible separable generating series is
`S(t, z) (1 + S(t, z))⁻¹ - z t`. -/
theorem statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_inv
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) (z : K) :
    statTupleGenSeries redSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z * (1 + sepSingleRecordSeries z)⁻¹ - C z * X := by
  rw [statTupleGenSeries_redSeparable_singleton_rmax_lmin_eq_invOfUnit hstat z,
    PowerSeries.invOfUnit_eq' (1 + sepSingleRecordSeries z) 1 (by simp)]

/-- Over a field `K`, for `stat ∈ {lmax, rmin}`, the reducible separable generating series is
`S(t, z)^2 (1 + S(t, z))⁻¹`. -/
theorem statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_inv
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) (z : K) :
    statTupleGenSeries redSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z ^ 2 * (1 + sepSingleRecordSeries z)⁻¹ := by
  rw [statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit hstat z,
    PowerSeries.invOfUnit_eq' (1 + sepSingleRecordSeries z) 1 (by simp)]

/-- Over a field `K`, for `stat ∈ {lmax, rmin}`, the irreducible separable generating series is
`S(t, z) (1 + S(t, z))⁻¹`. -/
theorem statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_inv
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) (z : K) :
    statTupleGenSeries irrSeparablePermsOfSize ![stat] ![z] =
      sepSingleRecordSeries z * (1 + sepSingleRecordSeries z)⁻¹ := by
  rw [statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit hstat z,
    PowerSeries.invOfUnit_eq' (1 + sepSingleRecordSeries z) 1 (by simp)]

end SingleRecordField

section SingleRecordRadicalDomain

variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R]

/-- Cleared-denominator nested-radical formula
`sepStatRadicalDen R * sepSingleRecordSeries z = sepStatRadicalNum z` over any integral domain
`ℚ`-algebra `R`. -/
theorem sepStatRadicalDen_mul_sepSingleRecordSeries (z : R) :
    sepStatRadicalDen R * sepSingleRecordSeries z =
      sepStatRadicalNum z := by
  refine sepStatRadicalDen_mul_eq_sepStatRadicalNum ?_
  rw [← irrSepGenSeries_ones_eq_radical]
  exact sepSingleRecordSeries_quadratic_eq z

/-- Cleared-denominator nested-radical formula for the generating series of every classical record
statistic `stat ∈ {lmax, rmax, lmin, rmin}` on separable permutations over any integral domain
`ℚ`-algebra `R`. -/
theorem sepStatRadicalDen_mul_statTupleGenSeries_singleton
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ)))
    (z : R) :
    sepStatRadicalDen R * statTupleGenSeries separablePermsOfSize ![stat] ![z] =
      sepStatRadicalNum z := by
  rw [statTupleGenSeries_separable_singleton_eq hstat z]
  exact sepStatRadicalDen_mul_sepSingleRecordSeries z

end SingleRecordRadicalDomain

section SingleRecordRadicalLaurent

variable {K : Type*} [Field K] [CharZero K]

/-- Nested-radical Laurent-series quotient formula for `sepSingleRecordSeries z` over any
characteristic-zero field `K` (with `coe_sepStatRadicalDen_ne_zero`). -/
theorem coe_sepSingleRecordSeries_eq_div (z : K) :
    (sepSingleRecordSeries z : LaurentSeries K) =
      (sepStatRadicalNum z : LaurentSeries K) /
        (sepStatRadicalDen K : LaurentSeries K) := by
  refine coe_eq_sepStatRadicalNum_div_sepStatRadicalDen z ?_
  rw [← irrSepGenSeries_ones_eq_radical]
  exact sepSingleRecordSeries_quadratic_eq z

/-- Nested-radical Laurent-series quotient formula for the generating series of every classical
record statistic `stat ∈ {lmax, rmax, lmin, rmin}` on separable permutations over any
characteristic-zero field `K`, alongside `(sepStatRadicalDen K : LaurentSeries K) ≠ 0`
(`coe_sepStatRadicalDen_ne_zero`). -/
theorem coe_statTupleGenSeries_singleton_eq_div
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ)))
    (z : K) :
    (statTupleGenSeries separablePermsOfSize ![stat] ![z] : LaurentSeries K) =
      (sepStatRadicalNum z : LaurentSeries K) /
        (sepStatRadicalDen K : LaurentSeries K) := by
  rw [statTupleGenSeries_separable_singleton_eq hstat z]
  exact coe_sepSingleRecordSeries_eq_div z

end SingleRecordRadicalLaurent

/-! ### 3. Joint distribution of pairs in set (2) -/

section PairSet2Equidist

private lemma areEquidistributedOn_pair_set2_of_closed {F : ℕ → Finset PatternPerm}
    (hinvF : ∀ n, ∀ π ∈ F n, π.inv ∈ F n) (hrcF : ∀ n, ∀ π ∈ F n, π.revComplement ∈ F n)
    {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) :
    AreEquidistributedOn F s s' := by
  have hinv := areEquidistributedOn_of_involutive (F := F) (s := ![rmin, rmax])
    (s' := ![lmax, rmax]) (fun _ ↦ PatternPerm.inv) (fun _ ↦ PatternPerm.inv_inv) hinvF
    fun _ π i ↦ by fin_cases i <;> simp
  have hrc1 := areEquidistributedOn_of_involutive (F := F) (s := ![lmax, lmin])
    (s' := ![rmin, rmax]) (fun _ ↦ revComplement) (fun _ ↦ revComplement_revComplement) hrcF
    fun _ π i ↦ by fin_cases i <;> simp
  have hrc2 := areEquidistributedOn_of_involutive (F := F) (s := ![rmin, lmin])
    (s' := ![lmax, rmax]) (fun _ ↦ revComplement) (fun _ ↦ revComplement_revComplement) hrcF
    fun _ π i ↦ by fin_cases i <;> simp
  have hb : ∀ t ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ)), AreEquidistributedOn F t ![lmax, rmax] := by
    rintro t (rfl | rfl | rfl | rfl); exacts [.refl _ _, hrc1.trans hinv, hinv, hrc2]
  exact (hb s hs).trans (hb s' hs').symm

/-- Ordered pairs `{(lmax, rmax), (lmax, lmin), (rmin, rmax), (rmin, lmin)}` are pairwise
equidistributed on `irrSeparablePermsOfSize` via inversion and reverse-complement. -/
theorem areEquidistributedOn_irrSeparable_pair_set2 {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) :
    AreEquidistributedOn irrSeparablePermsOfSize s s' :=
  areEquidistributedOn_pair_set2_of_closed (fun _ _ ↦ mem_irrSep_inv)
    (fun _ _ ↦ mem_irrSep_revComplement) hs hs'

/-- Ordered pairs `{(lmax, rmax), (lmax, lmin), (rmin, rmax), (rmin, lmin)}` are pairwise
equidistributed on `redSeparablePermsOfSize` via inversion and reverse-complement. -/
theorem areEquidistributedOn_redSeparable_pair_set2 {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) :
    AreEquidistributedOn redSeparablePermsOfSize s s' :=
  areEquidistributedOn_pair_set2_of_closed (fun _ _ ↦ mem_redSep_inv)
    (fun _ _ ↦ mem_redSep_revComplement) hs hs'

end PairSet2Equidist

section PairSet2Ring

variable {R : Type*} [CommRing R]

private lemma statTupleGenSeries_lmax_rmax_eq (F : ℕ → Finset PatternPerm) (x y : R) :
    statTupleGenSeries F ![lmax, rmax] ![x, y] =
      PowerSeries.mk fun n ↦ ∑ π ∈ F n, sepPermWeight 1 1 x y 1 1 π := by
  ext n; simp [Fin.prod_univ_two, sepPermWeight_def]

/-- Both factorizations `S(t, x, y) - I(t, x, y) = S(t, x) I(t, x, y) = S(t, x, y) I(t, x)` for the
joint `(lmax, rmax)` generating series on separable permutations. -/
theorem sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq (x y : R) :
    sepGenSeries 1 1 x y 1 1 - irrSepGenSeries 1 1 x y 1 1 =
        sepSingleRecordSeries x * irrSepGenSeries 1 1 x y 1 1 ∧
      sepGenSeries 1 1 x y 1 1 - irrSepGenSeries 1 1 x y 1 1 =
        sepGenSeries 1 1 x y 1 1 * irrSepGenSeries 1 1 x 1 1 1 := by
  obtain ⟨h1, h2⟩ := sepGenSeries_sub_irrSepGenSeries_eq (1 : R) 1 x y 1 1
  rw [map_one, one_mul] at h1 h2
  rw [sepGenSeries_lmax_eq_sepSingleRecordSeries] at h2
  exact ⟨by linear_combination h2, by linear_combination h1⟩

/-- Functional equation `S(t, x, y) = x y t (S(t, y) + 1) + S(t, x, y) I(t, x) (S(t, y) + 1)` for
the joint `(lmax, rmax)` generating series on separable permutations. -/
theorem sepGenSeries_lmax_rmax_eq (x y : R) :
    sepGenSeries 1 1 x y 1 1 =
      C (x * y) * X * (sepSingleRecordSeries y + 1) +
        sepGenSeries 1 1 x y 1 1 * irrSepGenSeries 1 1 x 1 1 1 * (sepSingleRecordSeries y + 1) := by
  have hS := sepGenSeries_eq (1 : R) 1 x y 1 1
  simp only [one_mul, mul_one, map_one, sepGenSeries_lmax_eq_sepSingleRecordSeries,
    ← sepSingleRecordSeries_def] at hS
  obtain ⟨h1, h2⟩ := sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y
  linear_combination hS - h1 + (1 + sepSingleRecordSeries y) * h2

/-- Functional equation `I(t, x, y) = x y t (S(t, y) + 1) + (S(t, x, y) - I(t, x, y)) S(t, y)` for
the sum-irreducible `(lmax, rmax)` generating series on separable permutations. -/
theorem irrSepGenSeries_lmax_rmax_eq (x y : R) :
    irrSepGenSeries 1 1 x y 1 1 =
      C (x * y) * X * (sepSingleRecordSeries y + 1) +
        (sepGenSeries 1 1 x y 1 1 - irrSepGenSeries 1 1 x y 1 1) * sepSingleRecordSeries y := by
  have hI := irrSepGenSeries_eq (1 : R) 1 x y 1 1
  simp only [one_mul, mul_one, map_one, ← sepSingleRecordSeries_def] at hI
  linear_combination hI

private lemma sepGenSeries_lmax_rmax_mul_one_sub (x y : R) :
    sepGenSeries 1 1 x y 1 1 * (1 - sepSingleRecordSeries x * sepSingleRecordSeries y) =
      (sepSingleRecordSeries x + 1) * (sepSingleRecordSeries y + 1) * C (x * y) * X := by
  have hIx : (1 + sepSingleRecordSeries x) * irrSepGenSeries 1 1 x 1 1 1 =
      sepSingleRecordSeries x := by
    rw [irrSepGenSeries_lmax_eq_invOfUnit]
    have hunit : (1 + sepSingleRecordSeries x) *
        PowerSeries.invOfUnit (1 + sepSingleRecordSeries x) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    linear_combination sepSingleRecordSeries x * hunit
  have hS := sepGenSeries_lmax_rmax_eq x y
  linear_combination
    (1 + sepSingleRecordSeries x) * hS +
    sepGenSeries 1 1 x y 1 1 * (sepSingleRecordSeries y + 1) * hIx

private lemma irrSepGenSeries_lmax_rmax_mul_one_sub (x y : R) :
    irrSepGenSeries 1 1 x y 1 1 * (1 - sepSingleRecordSeries x * sepSingleRecordSeries y) =
      (sepSingleRecordSeries y + 1) * C (x * y) * X := by
  have hrel : sepGenSeries 1 1 x y 1 1 =
      (sepSingleRecordSeries x + 1) * irrSepGenSeries 1 1 x y 1 1 := by
    linear_combination (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y).1
  have hprod : (1 + sepSingleRecordSeries x) *
      (irrSepGenSeries 1 1 x y 1 1 * (1 - sepSingleRecordSeries x * sepSingleRecordSeries y) -
        (sepSingleRecordSeries y + 1) * C (x * y) * X) = 0 := by
    linear_combination
      -(1 - sepSingleRecordSeries x * sepSingleRecordSeries y) * hrel +
      sepGenSeries_lmax_rmax_mul_one_sub x y
  have hunit : PowerSeries.invOfUnit (1 + sepSingleRecordSeries x) 1 *
      (1 + sepSingleRecordSeries x) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  linear_combination
    PowerSeries.invOfUnit (1 + sepSingleRecordSeries x) 1 * hprod -
    (irrSepGenSeries 1 1 x y 1 1 * (1 - sepSingleRecordSeries x * sepSingleRecordSeries y) -
      (sepSingleRecordSeries y + 1) * C (x * y) * X) * hunit

/-- Joint generating series on separable permutations for every pair
`s ∈ {(lmax, rmax), (lmin, rmin), (lmin, lmax), (rmin, rmax)}` over any commutative ring `R`. -/
theorem statTupleGenSeries_separable_pair_set2_eq_invOfUnit {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : R) :
    statTupleGenSeries separablePermsOfSize s ![z₁, z₂] =
      (sepSingleRecordSeries z₁ + 1) * (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 := by
  rw [statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_pair_set2 (s' := ![lmax, rmax]) hs (by simp))
    ![z₁, z₂],
    statTupleGenSeries_lmax_rmax_eq, ← sepGenSeries_def]
  have hunit : (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) *
      PowerSeries.invOfUnit (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  linear_combination
    PowerSeries.invOfUnit (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 *
      sepGenSeries_lmax_rmax_mul_one_sub z₁ z₂ -
    sepGenSeries 1 1 z₁ z₂ 1 1 * hunit

/-- Joint generating series on sum-irreducible separable permutations for every pair
`s ∈ {(lmax, rmax), (lmax, lmin), (rmin, rmax), (rmin, lmin)}` over any commutative ring `R`. -/
theorem statTupleGenSeries_irrSeparable_pair_set2_eq_invOfUnit {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : R) :
    statTupleGenSeries irrSeparablePermsOfSize s ![z₁, z₂] =
      (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 := by
  rw [statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_irrSeparable_pair_set2 (s' := ![lmax, rmax]) hs (by simp)) ![z₁, z₂],
    statTupleGenSeries_lmax_rmax_eq, ← irrSepGenSeries_def]
  have hunit : (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) *
      PowerSeries.invOfUnit (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  linear_combination
    PowerSeries.invOfUnit (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 *
      irrSepGenSeries_lmax_rmax_mul_one_sub z₁ z₂ -
    irrSepGenSeries 1 1 z₁ z₂ 1 1 * hunit

/-- Joint generating series on sum-reducible separable permutations for every pair
`s ∈ {(lmax, rmax), (lmax, lmin), (rmin, rmax), (rmin, lmin)}` over any commutative ring `R`. -/
theorem statTupleGenSeries_redSeparable_pair_set2_eq_invOfUnit {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : R) :
    statTupleGenSeries redSeparablePermsOfSize s ![z₁, z₂] =
      sepSingleRecordSeries z₁ * (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 := by
  rw [statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_redSeparable_pair_set2 (s' := ![lmax, rmax]) hs (by simp)) ![z₁, z₂],
    statTupleGenSeries_lmax_rmax_eq, ← redSepGenSeries_def, ← sepGenSeries_sub_irrSepGenSeries,
    (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq z₁ z₂).1]
  have hI : irrSepGenSeries 1 1 z₁ z₂ 1 1 =
      (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 := by
    rw [← statTupleGenSeries_irrSeparable_pair_set2_eq_invOfUnit (s := ![lmax, rmax]) (by simp)]
    exact (statTupleGenSeries_lmax_rmax_eq irrSeparablePermsOfSize z₁ z₂).symm
  rw [hI]; ring

/-- Over any nontrivial commutative ring, `1 - S(t, z₁) S(t, z₂)` has nonzero constant term. -/
theorem constantCoeff_one_sub_mul_sepSingleRecordSeries_ne_zero [Nontrivial R] (z₁ z₂ : R) :
    PowerSeries.constantCoeff
      (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) ≠ 0 := by simp

end PairSet2Ring

section PairSet2Field

variable {K : Type*} [Field K]

/-- Joint generating series on separable permutations for every pair
`s ∈ {(lmax, rmax), (lmin, rmin), (lmin, lmax), (rmin, rmax)}` over a field `K`. -/
theorem statTupleGenSeries_separable_pair_set2_eq_inv {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : K) :
    statTupleGenSeries separablePermsOfSize s ![z₁, z₂] =
      (sepSingleRecordSeries z₁ + 1) * (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂)⁻¹ := by
  rw [statTupleGenSeries_separable_pair_set2_eq_invOfUnit hs z₁ z₂,
    PowerSeries.invOfUnit_eq' (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 (by simp)]

/-- Joint generating series on sum-irreducible separable permutations for every pair
`s ∈ {(lmax, rmax), (lmax, lmin), (rmin, rmax), (rmin, lmin)}` over a field `K`. -/
theorem statTupleGenSeries_irrSeparable_pair_set2_eq_inv {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : K) :
    statTupleGenSeries irrSeparablePermsOfSize s ![z₁, z₂] =
      (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂)⁻¹ := by
  rw [statTupleGenSeries_irrSeparable_pair_set2_eq_invOfUnit hs z₁ z₂,
    PowerSeries.invOfUnit_eq' (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 (by simp)]

/-- Joint generating series on sum-reducible separable permutations for every pair
`s ∈ {(lmax, rmax), (lmax, lmin), (rmin, rmax), (rmin, lmin)}` over a field `K`. -/
theorem statTupleGenSeries_redSeparable_pair_set2_eq_inv {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmax, lmin], ![rmin, rmax], ![rmin, lmin]} :
      Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : K) :
    statTupleGenSeries redSeparablePermsOfSize s ![z₁, z₂] =
      sepSingleRecordSeries z₁ * (sepSingleRecordSeries z₂ + 1) * C (z₁ * z₂) * X *
        (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂)⁻¹ := by
  rw [statTupleGenSeries_redSeparable_pair_set2_eq_invOfUnit hs z₁ z₂,
    PowerSeries.invOfUnit_eq' (1 - sepSingleRecordSeries z₁ * sepSingleRecordSeries z₂) 1 (by simp)]

end PairSet2Field

/-! ### 4. Joint distribution of pairs in `{(rmax, lmin), (lmax, rmin)}` and Table 2 -/

section PairSet1Ring

variable {R : Type*} [CommRing R]

private lemma statTupleGenSeries_rmax_lmin_eq (F : ℕ → Finset PatternPerm) (y u : R) :
    statTupleGenSeries F ![rmax, lmin] ![y, u] =
      PowerSeries.mk fun n ↦ ∑ π ∈ F n, sepPermWeight 1 1 1 y u 1 π := by
  ext n; simp [Fin.prod_univ_two, sepPermWeight_def]

private lemma irrSepGenSeries_lmin_eq_irrRmaxSeries (u : R) :
    irrSepGenSeries 1 1 1 1 u 1 = irrRmaxSeries u := by
  have heq := statTupleGenSeries_eq_of_areEquidistributedOn
    areEquidistributedOn_irrSeparable_lmin_rmax ![u]
  rw [statTupleGenSeries_singleton_rmax_eq, ← irrSepGenSeries_def, ← irrRmaxSeries_def] at heq
  rw [← heq]; ext n; simp [sepPermWeight_def]

/-- Both factorizations `S(t, y, u) - I(t, y, u) = I(t, u) S(t, y) = S(t, u) I(t, y)` of the
reducible `(rmax, lmin)` generating series on separable permutations. -/
theorem sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq (y u : R) :
    sepGenSeries 1 1 1 y u 1 - irrSepGenSeries 1 1 1 y u 1 =
        irrRmaxSeries u * sepSingleRecordSeries y ∧
      sepGenSeries 1 1 1 y u 1 - irrSepGenSeries 1 1 1 y u 1 =
        sepSingleRecordSeries u * irrRmaxSeries y := by
  obtain ⟨h1, h2⟩ := sepGenSeries_sub_irrSepGenSeries_eq (1 : R) 1 1 y u 1
  rw [map_one, one_mul, irrSepGenSeries_lmin_eq_irrRmaxSeries, ← sepSingleRecordSeries_def] at h1
  rw [map_one, one_mul, ← irrRmaxSeries_def, sepGenSeries_lmin_eq_sepSingleRecordSeries] at h2
  exact ⟨h1, by linear_combination h2⟩

/-- Symmetry relation `S(t, u) I(t, y) = I(t, u) S(t, y)` between `sepSingleRecordSeries` and
`irrRmaxSeries`. -/
theorem sepSingleRecordSeries_mul_irrRmaxSeries_comm (u y : R) :
    sepSingleRecordSeries u * irrRmaxSeries y = irrRmaxSeries u * sepSingleRecordSeries y := by
  obtain ⟨h1, h2⟩ := sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq y u
  exact h2.symm.trans h1

/-- Functional equation
`S(t, y, u) = y u t + S(t, u) I(t, y) + (S(t, y, u) - I(t, y, u) + y u t) S(t, y, u)` for the
joint `(rmax, lmin)` generating series on separable permutations. -/
theorem sepGenSeries_rmax_lmin_eq (y u : R) :
    sepGenSeries 1 1 1 y u 1 =
      C (y * u) * X + sepSingleRecordSeries u * irrRmaxSeries y +
        (sepGenSeries 1 1 1 y u 1 - irrSepGenSeries 1 1 1 y u 1 + C (y * u) * X) *
          sepGenSeries 1 1 1 y u 1 := by
  have hS := sepGenSeries_eq (1 : R) 1 1 y u 1
  simp only [one_mul, mul_one, map_one, sepGenSeries_lmin_eq_sepSingleRecordSeries,
    ← irrRmaxSeries_def] at hS
  exact hS

/-- Functional equation `I(t, y, u) = y u t + (S(t, y, u) - I(t, y, u) + y u t) S(t, y, u)` for
the sum-irreducible `(rmax, lmin)` generating series on separable permutations. -/
theorem irrSepGenSeries_rmax_lmin_eq (y u : R) :
    irrSepGenSeries 1 1 1 y u 1 =
      C (y * u) * X +
        (sepGenSeries 1 1 1 y u 1 - irrSepGenSeries 1 1 1 y u 1 + C (y * u) * X) *
          sepGenSeries 1 1 1 y u 1 := by
  have hI := irrSepGenSeries_eq (1 : R) 1 1 y u 1
  simp only [one_mul, mul_one, map_one] at hI
  exact hI

private lemma sepGenSeries_rmax_lmin_eq_invOfUnit_aux (z₁ z₂ : R) :
    sepGenSeries 1 1 1 z₁ z₂ 1 =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 := by
  have hsub : sepGenSeries 1 1 1 z₁ z₂ 1 - irrSepGenSeries 1 1 1 z₁ z₂ 1 =
      sepSingleRecordSeries z₁ * irrRmaxSeries z₂ := by
    linear_combination (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq z₁ z₂).1
  have hlin : sepGenSeries 1 1 1 z₁ z₂ 1 *
      (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) =
        sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X := by
    have hS := sepGenSeries_rmax_lmin_eq z₁ z₂
    have hcomm := sepSingleRecordSeries_mul_irrRmaxSeries_comm z₂ z₁
    rw [hcomm, hsub] at hS
    linear_combination hS
  have hunit : (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) *
      PowerSeries.invOfUnit
        (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  linear_combination
    PowerSeries.invOfUnit
      (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 * hlin -
    sepGenSeries 1 1 1 z₁ z₂ 1 * hunit

/-- Joint generating series on separable permutations for every pair
`s ∈ {(rmax, lmin), (lmax, rmin)}` over any commutative ring `R`. -/
theorem statTupleGenSeries_separable_pair_set1_eq_invOfUnit {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : R) :
    statTupleGenSeries separablePermsOfSize s ![z₁, z₂] =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 := by
  rw [statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_pair_set1 (s' := ![rmax, lmin]) hs (by simp))
    ![z₁, z₂],
    statTupleGenSeries_rmax_lmin_eq, ← sepGenSeries_def]
  exact sepGenSeries_rmax_lmin_eq_invOfUnit_aux z₁ z₂

/-- For `(rmax, lmin)`, the generating series on sum-reducible separable permutations is
`S(t, z₁) I(t, z₂)`. -/
theorem statTupleGenSeries_redSeparable_rmax_lmin_eq (z₁ z₂ : R) :
    statTupleGenSeries redSeparablePermsOfSize ![rmax, lmin] ![z₁, z₂] =
      sepSingleRecordSeries z₁ * irrRmaxSeries z₂ := by
  rw [statTupleGenSeries_rmax_lmin_eq, ← redSepGenSeries_def, ← sepGenSeries_sub_irrSepGenSeries]
  linear_combination (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq z₁ z₂).1

/-- For `(rmax, lmin)`, the generating series on sum-irreducible separable permutations is
`(S(t, z₁) I(t, z₂) + t z₁ z₂) (1 - S(t, z₁) I(t, z₂) - t z₁ z₂)⁻¹ - S(t, z₁) I(t, z₂)`. -/
theorem statTupleGenSeries_irrSeparable_rmax_lmin_eq_invOfUnit (z₁ z₂ : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![rmax, lmin] ![z₁, z₂] =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 -
        sepSingleRecordSeries z₁ * irrRmaxSeries z₂ := by
  rw [statTupleGenSeries_rmax_lmin_eq, ← irrSepGenSeries_def]
  have hS := sepGenSeries_rmax_lmin_eq_invOfUnit_aux z₁ z₂
  have hsub := (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq z₁ z₂).1
  linear_combination hS - hsub

/-- For `(lmax, rmin)`, the generating series on sum-reducible separable permutations is
`(S₁ I₂ + t z₁ z₂) (1 - S₁ I₂ - t z₁ z₂)⁻¹ - S₁ I₂ - z₁ z₂ t` (differing from the `(rmax, lmin)`
irreducible formula by `-z₁ z₂ t`). -/
theorem statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit (z₁ z₂ : R) :
    statTupleGenSeries redSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂] =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 -
        sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X := by
  have htr : (∀ π (i : Fin 2), (![lmax, rmin] : Fin 2 → _) i π =
      (![rmax, lmin] : Fin 2 → _) i π.reverse) ∨
      (∀ π (i : Fin 2), (![lmax, rmin] : Fin 2 → _) i π =
      (![rmax, lmin] : Fin 2 → _) i π.complement) :=
    Or.inl fun π i ↦ by fin_cases i <;> simp
  rw [statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats htr
    (fun i ↦ by fin_cases i <;> simp) ![z₁, z₂],
    statTupleGenSeries_irrSeparable_rmax_lmin_eq_invOfUnit z₁ z₂, Fin.prod_univ_two]
  rfl

/-- For `(lmax, rmin)`, the generating series on sum-irreducible separable permutations is
`S(t, z₁) I(t, z₂) + z₁ z₂ t` (differing from the `(rmax, lmin)` reducible formula by
`+z₁ z₂ t`). -/
theorem statTupleGenSeries_irrSeparable_lmax_rmin_eq (z₁ z₂ : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂] =
      sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X := by
  have htr : (∀ π (i : Fin 2), (![lmax, rmin] : Fin 2 → _) i π =
      (![rmax, lmin] : Fin 2 → _) i π.reverse) ∨
      (∀ π (i : Fin 2), (![lmax, rmin] : Fin 2 → _) i π =
      (![rmax, lmin] : Fin 2 → _) i π.complement) :=
    Or.inl fun π i ↦ by fin_cases i <;> simp
  rw [statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats htr
    (fun i ↦ by fin_cases i <;> simp) ![z₁, z₂],
    statTupleGenSeries_redSeparable_rmax_lmin_eq z₁ z₂, Fin.prod_univ_two]
  rfl

/-- For every `n ≥ 2`, the degree-`n` coefficient of `(lmax, rmin)` on sum-reducible separable
permutations agrees with `(S₁ I₂ + t z₁ z₂) (1 - S₁ I₂ - t z₁ z₂)⁻¹ - S₁ I₂`. -/
theorem coeff_statTupleGenSeries_redSeparable_lmax_rmin_eq_table2 (z₁ z₂ : R) {n : ℕ}
    (hn : 2 ≤ n) :
    PowerSeries.coeff n (statTupleGenSeries redSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂]) =
      PowerSeries.coeff n
        ((sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
          PowerSeries.invOfUnit
            (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 -
          sepSingleRecordSeries z₁ * irrRmaxSeries z₂) := by
  rw [statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, ite_eq_right (by omega : n ≠ 1), mul_zero, sub_zero]

/-- For every `n ≥ 2`, the degree-`n` coefficient of `(lmax, rmin)` on sum-irreducible separable
permutations agrees with `S(t, z₁) I(t, z₂)`. -/
theorem coeff_statTupleGenSeries_irrSeparable_lmax_rmin_eq_table2 (z₁ z₂ : R) {n : ℕ}
    (hn : 2 ≤ n) :
    PowerSeries.coeff n (statTupleGenSeries irrSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂]) =
      PowerSeries.coeff n (sepSingleRecordSeries z₁ * irrRmaxSeries z₂) := by
  rw [statTupleGenSeries_irrSeparable_lmax_rmin_eq, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, ite_eq_right (by omega : n ≠ 1), mul_zero, add_zero]

/-- Whenever `z₁ * z₂ ≠ 0`, the reducible `(lmax, rmin)` generating series differs from
`(S₁ I₂ + t z₁ z₂) (1 - S₁ I₂ - t z₁ z₂)⁻¹ - S₁ I₂` at degree `1`. -/
theorem table2_reducible_lmax_rmin_discrepancy {z₁ z₂ : R} (hz : z₁ * z₂ ≠ 0) :
    statTupleGenSeries redSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂] ≠
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 -
        sepSingleRecordSeries z₁ * irrRmaxSeries z₂ := by
  rw [statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit]
  intro h
  have hc := congrArg (PowerSeries.coeff 1) (show C (z₁ * z₂) * X = 0 by linear_combination -h)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one, map_zero] at hc
  exact hz hc

/-- Whenever `z₁ * z₂ ≠ 0`, the irreducible `(lmax, rmin)` generating series differs from
`S(t, z₁) I(t, z₂)` at degree `1`. -/
theorem table2_irreducible_lmax_rmin_discrepancy {z₁ z₂ : R} (hz : z₁ * z₂ ≠ 0) :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂] ≠
      sepSingleRecordSeries z₁ * irrRmaxSeries z₂ := by
  rw [statTupleGenSeries_irrSeparable_lmax_rmin_eq]
  intro h
  have hc := congrArg (PowerSeries.coeff 1) (show C (z₁ * z₂) * X = 0 by linear_combination h)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one, map_zero] at hc
  exact hz hc

/-- Over any nontrivial commutative ring, `1 - S(t, z₁) I(t, z₂) - z₁ z₂ t` has nonzero constant
coefficient (`= 1`). -/
theorem constantCoeff_one_sub_sepRmaxLminKernel_ne_zero [Nontrivial R] (z₁ z₂ : R) :
    PowerSeries.constantCoeff
      (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) ≠ 0 := by simp

end PairSet1Ring

section PairSet1Table2Rat

/-- Concrete `z₁ = 1, z₂ = 1` over `ℚ` witness that the reducible `(lmax, rmin)` generating series
differs from `(S₁ I₂ + t) (1 - S₁ I₂ - t)⁻¹ - S₁ I₂`. -/
theorem table2_reducible_lmax_rmin_discrepancy_rat :
    statTupleGenSeries redSeparablePermsOfSize ![lmax, rmin] ![(1 : ℚ), 1] ≠
      (sepSingleRecordSeries (1 : ℚ) * irrRmaxSeries (1 : ℚ) + C ((1 : ℚ) * 1) * X) *
        PowerSeries.invOfUnit
          (1 - sepSingleRecordSeries (1 : ℚ) * irrRmaxSeries (1 : ℚ) -
            C ((1 : ℚ) * 1) * X) 1 -
        sepSingleRecordSeries (1 : ℚ) * irrRmaxSeries (1 : ℚ) :=
  table2_reducible_lmax_rmin_discrepancy (by norm_num)

/-- Concrete `z₁ = 1, z₂ = 1` over `ℚ` witness that the irreducible `(lmax, rmin)` generating
series differs from `S(t, 1) I(t, 1)`. -/
theorem table2_irreducible_lmax_rmin_discrepancy_rat :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax, rmin] ![(1 : ℚ), 1] ≠
      sepSingleRecordSeries (1 : ℚ) * irrRmaxSeries (1 : ℚ) :=
  table2_irreducible_lmax_rmin_discrepancy (by norm_num)

end PairSet1Table2Rat

section PairSet1Field

variable {K : Type*} [Field K]

/-- Joint generating series on separable permutations for every pair
`s ∈ {(rmax, lmin), (lmax, rmin)}` over a field `K`. -/
theorem statTupleGenSeries_separable_pair_set1_eq_inv {s : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ))) (z₁ z₂ : K) :
    statTupleGenSeries separablePermsOfSize s ![z₁, z₂] =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X)⁻¹ := by
  rw [statTupleGenSeries_separable_pair_set1_eq_invOfUnit hs z₁ z₂,
    PowerSeries.invOfUnit_eq'
      (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 (by simp)]

/-- Over a field `K`, for `(rmax, lmin)`, the generating series on sum-irreducible separable
permutations is `(S₁ I₂ + t z₁ z₂) (1 - S₁ I₂ - t z₁ z₂)⁻¹ - S₁ I₂`. -/
theorem statTupleGenSeries_irrSeparable_rmax_lmin_eq_inv (z₁ z₂ : K) :
    statTupleGenSeries irrSeparablePermsOfSize ![rmax, lmin] ![z₁, z₂] =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X)⁻¹ -
        sepSingleRecordSeries z₁ * irrRmaxSeries z₂ := by
  rw [statTupleGenSeries_irrSeparable_rmax_lmin_eq_invOfUnit z₁ z₂,
    PowerSeries.invOfUnit_eq'
      (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 (by simp)]

/-- Over a field `K`, for `(lmax, rmin)`, the generating series on sum-reducible separable
permutations is `(S₁ I₂ + t z₁ z₂) (1 - S₁ I₂ - t z₁ z₂)⁻¹ - S₁ I₂ - z₁ z₂ t`. -/
theorem statTupleGenSeries_redSeparable_lmax_rmin_eq_inv (z₁ z₂ : K) :
    statTupleGenSeries redSeparablePermsOfSize ![lmax, rmin] ![z₁, z₂] =
      (sepSingleRecordSeries z₁ * irrRmaxSeries z₂ + C (z₁ * z₂) * X) *
        (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X)⁻¹ -
        sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X := by
  rw [statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit z₁ z₂,
    PowerSeries.invOfUnit_eq'
      (1 - sepSingleRecordSeries z₁ * irrRmaxSeries z₂ - C (z₁ * z₂) * X) 1 (by simp)]

end PairSet1Field

/-! ### 5. Initial coefficient verifications (`n = 1..4` for `S` and `n = 1..5` for `I`) -/

section InitialCoefficients

variable {R : Type*} [CommRing R]

private lemma coeff_one_mul_of_constantCoeff_zero {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 1 (f * g) = 0 := by
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hf, hg]

private lemma coeff_two_mul_of_constantCoeff_zero {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 g := by
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hf, hg]

private lemma coeff_three_mul_of_constantCoeff_zero {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 3 (f * g) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 1 g := by
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg, zero_mul, mul_zero, zero_add, add_zero]

private lemma coeff_four_mul_of_constantCoeff_zero {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 4 (f * g) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 3 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 3 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero]; simp [hf, hg, ← add_assoc]

private lemma coeff_five_mul_of_constantCoeff_zero {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 5 (f * g) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 4 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 3 g +
        PowerSeries.coeff 3 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 4 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]; simp [hf, hg, ← add_assoc]

private lemma coeff_C_mul_X_one (c : R) : PowerSeries.coeff 1 (C c * X) = c := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one]

private lemma coeff_C_mul_X_of_ne_one (c : R) {n : ℕ} (hn : n ≠ 1) :
    PowerSeries.coeff n (C c * X) = 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hn, mul_zero]

private lemma coeff_succ_C_mul_X_mul_add_one (c : R) (f : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff (n + 1) (C c * X * (f + 1)) = c * PowerSeries.coeff n f := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add,
    PowerSeries.coeff_one, ite_eq_right hn, add_zero]

private lemma coeff_two_C_mul_X_mul (c : R) (f : R⟦X⟧) :
    PowerSeries.coeff 2 (C c * X * f) = c * PowerSeries.coeff 1 f := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma coeff_three_C_mul_X_mul (c : R) (f : R⟦X⟧) :
    PowerSeries.coeff 3 (C c * X * f) = c * PowerSeries.coeff 2 f := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma coeff_two_sepSingleRecordSeries (y : R) :
    PowerSeries.coeff 2 (sepSingleRecordSeries y) = y ^ 2 + y := by
  have hS := sepSingleRecordSeries_quadratic_eq y
  have hc := congrArg (PowerSeries.coeff 2) hS
  rw [map_add, coeff_two_C_mul_X_mul, map_add, coeff_one_sepSingleRecordSeries,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, add_zero,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp), mul_add, mul_one, map_add,
    coeff_one_mul_of_constantCoeff_zero (by simp) (by simp), zero_add,
    coeff_one_irrSepGenSeries, coeff_one_sepSingleRecordSeries] at hc
  linear_combination hc

private lemma coeff_two_irrRmaxSeries (y : R) :
    PowerSeries.coeff 2 (irrRmaxSeries y) = y ^ 2 := by
  have hI := irrRmaxSeries_quadratic_eq y
  have hsub := (sepSingleRecordSeries_sub_irrRmaxSeries_eq y).1
  have hc := congrArg (PowerSeries.coeff 2) hI
  rw [hsub, map_add, coeff_two_C_mul_X_mul, map_add, coeff_one_sepSingleRecordSeries,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, add_zero,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp),
    coeff_one_mul_of_constantCoeff_zero (by simp) (by simp), zero_mul] at hc
  linear_combination hc

/-- Linear coefficient `[X^1] S(t, x, y) = x y` and `[X^1] I(t, x, y) = x y`. -/
theorem coeff_one_sepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 1 (sepGenSeries 1 1 x y 1 1) = x * y ∧
      PowerSeries.coeff 1 (irrSepGenSeries 1 1 x y 1 1) = x * y := by
  refine ⟨?_, ?_⟩ <;> [rw [coeff_one_sepGenSeries]; rw [coeff_one_irrSepGenSeries]] <;> ring

/-- Quadratic coefficient `[X^2] I(t, x, y) = x y^2` of the irreducible `(lmax, rmax)` series. -/
theorem coeff_two_irrSepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 2 (irrSepGenSeries 1 1 x y 1 1) = x * y ^ 2 := by
  have hI := irrSepGenSeries_lmax_rmax_eq x y
  have hsub := (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y).1
  have hc := congrArg (PowerSeries.coeff 2) hI
  rw [hsub, map_add, coeff_two_C_mul_X_mul, map_add, coeff_one_sepSingleRecordSeries,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, add_zero,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp),
    coeff_one_mul_of_constantCoeff_zero (by simp) (by simp), zero_mul] at hc
  linear_combination hc

/-- Quadratic coefficient `[X^2] S(t, x, y) = x^2 y + x y^2` of the `(lmax, rmax)` series. -/
theorem coeff_two_sepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 2 (sepGenSeries 1 1 x y 1 1) = x ^ 2 * y + x * y ^ 2 := by
  have hsub := congrArg (PowerSeries.coeff 2) (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y).1
  rw [map_sub, coeff_two_irrSepGenSeries_lmax_rmax,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    (coeff_one_sepGenSeries_lmax_rmax x y).2] at hsub
  linear_combination hsub

/-- Cubic coefficient `[X^3] I(t, x, y) = x^2 y^2 + x y^3 + x y^2` of the irreducible
`(lmax, rmax)` series. -/
theorem coeff_three_irrSepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 3 (irrSepGenSeries 1 1 x y 1 1) = x ^ 2 * y ^ 2 + x * y ^ 3 + x * y ^ 2 := by
  have hI := irrSepGenSeries_lmax_rmax_eq x y
  have hsub := (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y).1
  have hc := congrArg (PowerSeries.coeff 3) hI
  rw [hsub, map_add, coeff_three_C_mul_X_mul, map_add, coeff_two_sepSingleRecordSeries,
    PowerSeries.coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0), add_zero,
    coeff_three_mul_of_constantCoeff_zero (by simp) (by simp),
    coeff_one_mul_of_constantCoeff_zero (by simp) (by simp), zero_mul, zero_add,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_one_sepSingleRecordSeries, (coeff_one_sepGenSeries_lmax_rmax x y).2] at hc
  linear_combination hc

/-- Cubic coefficient `[X^3] S(t, x, y) = x^3 y + 2 x^2 y^2 + x y^3 + x^2 y + x y^2` of the
`(lmax, rmax)` series. -/
theorem coeff_three_sepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 3 (sepGenSeries 1 1 x y 1 1) =
      x ^ 3 * y + 2 * x ^ 2 * y ^ 2 + x * y ^ 3 + x ^ 2 * y + x * y ^ 2 := by
  have hsub := congrArg (PowerSeries.coeff 3) (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y).1
  rw [map_sub, coeff_three_irrSepGenSeries_lmax_rmax,
    coeff_three_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_two_sepSingleRecordSeries, coeff_two_irrSepGenSeries_lmax_rmax,
    (coeff_one_sepGenSeries_lmax_rmax x y).2] at hsub
  linear_combination hsub

private lemma coeff_three_sepSingleRecordSeries (y : R) :
    PowerSeries.coeff 3 (sepSingleRecordSeries y) = y ^ 3 + 3 * y ^ 2 + 2 * y := by
  rw [sepSingleRecordSeries_def, coeff_three_sepGenSeries_lmax_rmax]; ring

private lemma coeff_three_irrRmaxSeries (y : R) :
    PowerSeries.coeff 3 (irrRmaxSeries y) = y ^ 3 + 2 * y ^ 2 := by
  rw [irrRmaxSeries_def, coeff_three_irrSepGenSeries_lmax_rmax]; ring

/-- Quartic coefficient
`[X^4] I(t, x, y) = x^3 y^2 + 2 x^2 y^3 + x y^4 + 2 x^2 y^2 + 3 x y^3 + 2 x y^2` of the irreducible
`(lmax, rmax)` series. -/
theorem coeff_four_irrSepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 4 (irrSepGenSeries 1 1 x y 1 1) =
      x ^ 3 * y ^ 2 + 2 * x ^ 2 * y ^ 3 + x * y ^ 4 + 2 * x ^ 2 * y ^ 2 + 3 * x * y ^ 3 +
        2 * x * y ^ 2 := by
  rw [irrSepGenSeries_lmax_rmax_eq, map_add, coeff_succ_C_mul_X_mul_add_one _ _ (by decide),
    coeff_four_mul_of_constantCoeff_zero (by simp) (by simp), map_sub, map_sub, map_sub,
    (coeff_one_sepGenSeries_lmax_rmax x y).1, (coeff_one_sepGenSeries_lmax_rmax x y).2,
    coeff_two_sepGenSeries_lmax_rmax, coeff_two_irrSepGenSeries_lmax_rmax,
    coeff_three_sepGenSeries_lmax_rmax, coeff_three_irrSepGenSeries_lmax_rmax,
    coeff_one_sepSingleRecordSeries, coeff_two_sepSingleRecordSeries,
    coeff_three_sepSingleRecordSeries]; ring

/-- Quartic coefficient of the `(lmax, rmax)` series `S(t, x, y)` on separable permutations. -/
theorem coeff_four_sepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 4 (sepGenSeries 1 1 x y 1 1) =
      x ^ 4 * y + 3 * x ^ 3 * y ^ 2 + 3 * x ^ 2 * y ^ 3 + x * y ^ 4 + 3 * x ^ 3 * y +
        4 * x ^ 2 * y ^ 2 + 3 * x * y ^ 3 + 2 * x ^ 2 * y + 2 * x * y ^ 2 := by
  have hsub := congrArg (PowerSeries.coeff 4) (sepGenSeries_lmax_rmax_sub_irrSepGenSeries_eq x y).1
  rw [map_sub, coeff_four_irrSepGenSeries_lmax_rmax,
    coeff_four_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_two_sepSingleRecordSeries, coeff_three_sepSingleRecordSeries,
    (coeff_one_sepGenSeries_lmax_rmax x y).2, coeff_two_irrSepGenSeries_lmax_rmax,
    coeff_three_irrSepGenSeries_lmax_rmax] at hsub
  linear_combination hsub

private lemma coeff_four_sepSingleRecordSeries (y : R) :
    PowerSeries.coeff 4 (sepSingleRecordSeries y) = y ^ 4 + 6 * y ^ 3 + 9 * y ^ 2 + 6 * y := by
  rw [sepSingleRecordSeries_def, coeff_four_sepGenSeries_lmax_rmax]; ring

/-- Quintic coefficient of the irreducible `(lmax, rmax)` series `I(t, x, y)` on sum-irreducible
separable permutations. -/
theorem coeff_five_irrSepGenSeries_lmax_rmax (x y : R) :
    PowerSeries.coeff 5 (irrSepGenSeries 1 1 x y 1 1) =
      x ^ 4 * y ^ 2 + 3 * x ^ 3 * y ^ 3 + 3 * x ^ 2 * y ^ 4 + x * y ^ 5 + 4 * x ^ 3 * y ^ 2 +
        7 * x ^ 2 * y ^ 3 + 6 * x * y ^ 4 + 5 * x ^ 2 * y ^ 2 + 9 * x * y ^ 3 +
        6 * x * y ^ 2 := by
  rw [irrSepGenSeries_lmax_rmax_eq, map_add, coeff_succ_C_mul_X_mul_add_one _ _ (by decide),
    coeff_five_mul_of_constantCoeff_zero (by simp) (by simp), map_sub, map_sub, map_sub, map_sub,
    (coeff_one_sepGenSeries_lmax_rmax x y).1, (coeff_one_sepGenSeries_lmax_rmax x y).2,
    coeff_two_sepGenSeries_lmax_rmax, coeff_two_irrSepGenSeries_lmax_rmax,
    coeff_three_sepGenSeries_lmax_rmax, coeff_three_irrSepGenSeries_lmax_rmax,
    coeff_four_sepGenSeries_lmax_rmax, coeff_four_irrSepGenSeries_lmax_rmax,
    coeff_one_sepSingleRecordSeries, coeff_two_sepSingleRecordSeries,
    coeff_three_sepSingleRecordSeries, coeff_four_sepSingleRecordSeries]; ring

/-- Linear coefficient `[X^1] S(t, y, u) = u y` and `[X^1] I(t, y, u) = u y`. -/
theorem coeff_one_sepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 1 (sepGenSeries 1 1 1 y u 1) = u * y ∧
      PowerSeries.coeff 1 (irrSepGenSeries 1 1 1 y u 1) = u * y := by
  refine ⟨?_, ?_⟩ <;> [rw [coeff_one_sepGenSeries]; rw [coeff_one_irrSepGenSeries]] <;> ring

/-- Quadratic coefficient `[X^2] I(t, y, u) = u^2 y^2` of the irreducible `(rmax, lmin)` series. -/
theorem coeff_two_irrSepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 2 (irrSepGenSeries 1 1 1 y u 1) = u ^ 2 * y ^ 2 := by
  have hI := irrSepGenSeries_rmax_lmin_eq y u
  have hsub := (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq y u).2
  have hc := congrArg (PowerSeries.coeff 2) hI
  rw [hsub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    ite_eq_right (by decide : (2 : ℕ) ≠ 1), mul_zero, zero_add, add_mul, map_add,
    coeff_two_C_mul_X_mul, (coeff_one_sepGenSeries_rmax_lmin y u).1,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp),
    coeff_one_mul_of_constantCoeff_zero (by simp) (by simp), zero_mul] at hc
  linear_combination hc

/-- Quadratic coefficient `[X^2] S(t, y, u) = u^2 y^2 + u y` of the `(rmax, lmin)` series. -/
theorem coeff_two_sepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 2 (sepGenSeries 1 1 1 y u 1) = u ^ 2 * y ^ 2 + u * y := by
  have hsub := congrArg (PowerSeries.coeff 2) (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq y u).2
  rw [map_sub, coeff_two_irrSepGenSeries_rmax_lmin,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_one_irrRmaxSeries] at hsub
  linear_combination hsub

/-- Cubic coefficient `[X^3] I(t, y, u) = u^3 y^3 + 2 u^2 y^2` of the irreducible `(rmax, lmin)`
series. -/
theorem coeff_three_irrSepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 3 (irrSepGenSeries 1 1 1 y u 1) = u ^ 3 * y ^ 3 + 2 * u ^ 2 * y ^ 2 := by
  have hI := irrSepGenSeries_rmax_lmin_eq y u
  have hsub := (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq y u).2
  have hc := congrArg (PowerSeries.coeff 3) hI
  rw [hsub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    ite_eq_right (by decide : (3 : ℕ) ≠ 1), mul_zero, zero_add, add_mul, map_add,
    coeff_three_C_mul_X_mul, coeff_two_sepGenSeries_rmax_lmin,
    coeff_three_mul_of_constantCoeff_zero (by simp) (by simp),
    coeff_one_mul_of_constantCoeff_zero (by simp) (by simp), zero_mul, zero_add,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_one_irrRmaxSeries, (coeff_one_sepGenSeries_rmax_lmin y u).1] at hc
  linear_combination hc

/-- Cubic coefficient `[X^3] S(t, y, u) = u^3 y^3 + 2 u^2 y^2 + u^2 y + u y^2 + u y` of the
`(rmax, lmin)` series. -/
theorem coeff_three_sepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 3 (sepGenSeries 1 1 1 y u 1) =
      u ^ 3 * y ^ 3 + 2 * u ^ 2 * y ^ 2 + u ^ 2 * y + u * y ^ 2 + u * y := by
  have hsub := congrArg (PowerSeries.coeff 3) (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq y u).2
  rw [map_sub, coeff_three_irrSepGenSeries_rmax_lmin,
    coeff_three_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_two_irrRmaxSeries, coeff_two_sepSingleRecordSeries, coeff_one_irrRmaxSeries] at hsub
  linear_combination hsub

/-- Quartic coefficient
`[X^4] I(t, y, u) = u^4 y^4 + 3 u^3 y^3 + 2 u^3 y^2 + 2 u^2 y^3 + 3 u^2 y^2` of the irreducible
`(rmax, lmin)` series. -/
theorem coeff_four_irrSepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 4 (irrSepGenSeries 1 1 1 y u 1) =
      u ^ 4 * y ^ 4 + 3 * u ^ 3 * y ^ 3 + 2 * u ^ 3 * y ^ 2 + 2 * u ^ 2 * y ^ 3 +
        3 * u ^ 2 * y ^ 2 := by
  rw [irrSepGenSeries_rmax_lmin_eq, map_add, coeff_C_mul_X_of_ne_one _ (by decide), zero_add,
    coeff_four_mul_of_constantCoeff_zero (by simp) (by simp),
    map_add, map_add, map_add, map_sub, map_sub, map_sub,
    coeff_C_mul_X_one, coeff_C_mul_X_of_ne_one _ (by decide), coeff_C_mul_X_of_ne_one _ (by decide),
    (coeff_one_sepGenSeries_rmax_lmin y u).1, (coeff_one_sepGenSeries_rmax_lmin y u).2,
    coeff_two_sepGenSeries_rmax_lmin, coeff_two_irrSepGenSeries_rmax_lmin,
    coeff_three_sepGenSeries_rmax_lmin, coeff_three_irrSepGenSeries_rmax_lmin]; ring

/-- Quartic coefficient of the `(rmax, lmin)` series `S(t, y, u)` on separable permutations. -/
theorem coeff_four_sepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 4 (sepGenSeries 1 1 1 y u 1) =
      u ^ 4 * y ^ 4 + 3 * u ^ 3 * y ^ 3 + 2 * u ^ 3 * y ^ 2 + 2 * u ^ 2 * y ^ 3 + u ^ 3 * y +
        4 * u ^ 2 * y ^ 2 + u * y ^ 3 + 3 * u ^ 2 * y + 3 * u * y ^ 2 + 2 * u * y := by
  have hsub := congrArg (PowerSeries.coeff 4) (sepGenSeries_rmax_lmin_sub_irrSepGenSeries_eq y u).2
  rw [map_sub, coeff_four_irrSepGenSeries_rmax_lmin,
    coeff_four_mul_of_constantCoeff_zero (by simp) (by simp), coeff_one_sepSingleRecordSeries,
    coeff_two_sepSingleRecordSeries, coeff_three_sepSingleRecordSeries, coeff_one_irrRmaxSeries,
    coeff_two_irrRmaxSeries, coeff_three_irrRmaxSeries] at hsub
  linear_combination hsub

/-- Quintic coefficient of the irreducible `(rmax, lmin)` series `I(t, y, u)` on sum-irreducible
separable permutations. -/
theorem coeff_five_irrSepGenSeries_rmax_lmin (y u : R) :
    PowerSeries.coeff 5 (irrSepGenSeries 1 1 1 y u 1) =
      u ^ 5 * y ^ 5 + 4 * u ^ 4 * y ^ 4 + 3 * u ^ 4 * y ^ 3 + 3 * u ^ 3 * y ^ 4 +
        2 * u ^ 4 * y ^ 2 + 8 * u ^ 3 * y ^ 3 + 2 * u ^ 2 * y ^ 4 + 8 * u ^ 3 * y ^ 2 +
        8 * u ^ 2 * y ^ 3 + 6 * u ^ 2 * y ^ 2 := by
  rw [irrSepGenSeries_rmax_lmin_eq, map_add, coeff_C_mul_X_of_ne_one _ (by decide), zero_add,
    coeff_five_mul_of_constantCoeff_zero (by simp) (by simp),
    map_add, map_add, map_add, map_add, map_sub, map_sub, map_sub, map_sub,
    coeff_C_mul_X_one, coeff_C_mul_X_of_ne_one _ (by decide), coeff_C_mul_X_of_ne_one _ (by decide),
    coeff_C_mul_X_of_ne_one _ (by decide),
    (coeff_one_sepGenSeries_rmax_lmin y u).1, (coeff_one_sepGenSeries_rmax_lmin y u).2,
    coeff_two_sepGenSeries_rmax_lmin, coeff_two_irrSepGenSeries_rmax_lmin,
    coeff_three_sepGenSeries_rmax_lmin, coeff_three_irrSepGenSeries_rmax_lmin,
    coeff_four_sepGenSeries_rmax_lmin, coeff_four_irrSepGenSeries_rmax_lmin]; ring

end InitialCoefficients

end Papers.arxiv_2404_18517

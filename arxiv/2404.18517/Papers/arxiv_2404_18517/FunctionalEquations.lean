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

public import PaperLib.Combinatorics.PermutationPattern.SeparableRecord
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Functional Equations for Permutation Statistics on Separable Permutations

Formalization under standard Lean axioms of the seven-variable formal generating series,
dihedral and inversion equidistribution classes, reducibility transformation formulas, master
functional equations, joint ascent-descent algebraic equations, and unrefined Schröder series
identities from Sections 1–2.1 of Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang,
*Distributions of statistics on separable permutations* (`arXiv:2404.18517v1`).

## Main declarations

- **Seven-variable formal generating series**: `sepPermWeight`, `sepGenSeries`, `irrSepGenSeries`,
  `redSepGenSeries`, `mvSepGenSeries`, `mvIrrSepGenSeries`, `mvRedSepGenSeries`,
  `finSuccEquiv_mvSepGenSeries`, `finSuccEquiv_mvIrrSepGenSeries`,
  `finSuccEquiv_mvRedSepGenSeries`.
- **Statistic-tuple generating series and equidistribution**: `mvStatTupleGenSeries`,
  `statTupleGenSeries`, `AreEquidistributedOn`, `areEquidistributedOn_iff_card_filter_eq`,
  `areEquidistributedOn_iff_statTupleGenSeries_eq`, `areEquidistributedOn_of_involutive`, and
  record-statistic equidistributions on `permsOfSize` and `separablePermsOfSize`.
- **Sum-irreducibility symmetries and non-separable counterexample**:
  `isSumIrreducible_iff_inv_and_reverse_and_complement_of_isSeparablePerm` (alongside
  `PatternPerm.isSumIrreducible_inv_iff`,
  `PatternPerm.isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm`,
  `PatternPerm.isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm`) and
  `exists_size_ge_two_isSumIrreducible_and_reverse_complement_isSumIrreducible`.
- **Master functional equations and reversal/complement series transformations**:
  `redSepGenSeries_eq_mul_irrSepGenSeries`, `redSepGenSeries_eq_irrSepGenSeries_mul`,
  `sepGenSeries_sub_irrSepGenSeries_eq`, `irrSepGenSeries_eq`, `sepGenSeries_eq`,
  `mvIrrSepGenSeries_eq`, `mvSepGenSeries_eq`, `statTupleGenSeries_redSeparablePermsOfSize_eq`,
  `statTupleGenSeries_irrSeparablePermsOfSize_eq`,
  `statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats`,
  `statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats`.
- **Joint ascent-descent cubic equation and Schröder specializations**: `sepAscDesSeries`,
  `irrSepAscDesSeries`, `sepAscDesSeries_cubic_eq`, `irrSepAscDesSeries_eq_mul_invOfUnit`,
  `constantCoeff_one_add_C_mul_sepAscDesSeries_ne_zero`, `irrSepAscDesSeries_eq_mul_inv`,
  `sepAscDesSeries_one_left_cubic_eq`, `sepGenSeries_ones_eq_X_mul_largeSchroderSeries`,
  `irrSepGenSeries_ones_eq`.

## Source correspondence

`arXiv:2404.18517v1`, Sections 1.1–2.1 (see `README.md` for formalization notes):
- Section 1.1 (generating series for `S(t)` and `I(t)`):
  `sepGenSeries_ones_eq_X_mul_largeSchroderSeries`, `sepGenSeries_ones_discriminant_eq`,
  `irrSepGenSeries_ones_eq`, `irrSepGenSeries_ones_discriminant_eq`.
- Section 1.2 (Fu–Lin–Zeng descent cubic): `sepAscDesSeries_one_left_cubic_eq`.
- Lemma 1 (equidistribution orbits): `areEquidistributedOn_permsOfSize_singleton_record`,
  `areEquidistributedOn_separablePermsOfSize_singleton_record`,
  `areEquidistributedOn_permsOfSize_pair_set2`,
  `areEquidistributedOn_separablePermsOfSize_pair_set2`,
  `areEquidistributedOn_permsOfSize_pair_set1`,
  `areEquidistributedOn_separablePermsOfSize_pair_set1`,
  `areEquidistributedOn_permsOfSize_triple_record`,
  `areEquidistributedOn_separablePermsOfSize_triple_record`.
- Remark 2: `PatternPerm.isSumIrreducible_inv_iff`,
  `PatternPerm.isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm`,
  `PatternPerm.isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm`,
  `isSumIrreducible_iff_inv_and_reverse_and_complement_of_isSeparablePerm`,
  `exists_size_ge_two_isSumIrreducible_and_reverse_complement_isSumIrreducible`.
- Theorem 3 (master functional equations): `irrSepGenSeries_eq`, `sepGenSeries_eq`,
  `mvIrrSepGenSeries_eq`, `mvSepGenSeries_eq`.
- Theorem 10 (reducible factorizations): `redSepGenSeries_eq_mul_irrSepGenSeries`,
  `redSepGenSeries_eq_irrSepGenSeries_mul`, `sepGenSeries_sub_irrSepGenSeries_eq`.
- Theorem 11 (reversal/complement shift transformation):
  `statTupleGenSeries_redSeparablePermsOfSize_eq_general`,
  `statTupleGenSeries_irrSeparablePermsOfSize_eq_general`,
  `statTupleGenSeries_redSeparablePermsOfSize_eq`,
  `statTupleGenSeries_irrSeparablePermsOfSize_eq`,
  `statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats`,
  `statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats`.
- Theorem 4 (joint ascent-descent equations): `sepAscDesSeries_cubic_eq`,
  `irrSepAscDesSeries_eq_mul_invOfUnit`, `constantCoeff_one_add_C_mul_sepAscDesSeries_ne_zero`,
  `irrSepAscDesSeries_eq_mul_inv`.
-/

@[expose] public section

open PatternPerm PaperLib.PatternPerm

namespace Papers.arxiv_2404_18517

/-! ### 1. Seven-variable formal generating series -/

section GenSeriesSemiring

variable {R : Type*} [CommSemiring R]

/-- Six-statistic monomial weight
$p^{\mathrm{asc}(\pi)} q^{\mathrm{des}(\pi)} x^{\mathrm{lmax}(\pi)} y^{\mathrm{rmax}(\pi)}
u^{\mathrm{lmin}(\pi)} v^{\mathrm{rmin}(\pi)}$ of $\pi$. -/
def sepPermWeight (p q x y u v : R) (π : PatternPerm) : R :=
  p ^ π.asc * q ^ π.des * x ^ π.lmax * y ^ π.rmax * u ^ π.lmin * v ^ π.rmin
theorem sepPermWeight_def (p q x y u v : R) (π : PatternPerm) :
    sepPermWeight p q x y u v π =
      p ^ π.asc * q ^ π.des * x ^ π.lmax * y ^ π.rmax * u ^ π.lmin * v ^ π.rmin := rfl
@[simp, grind =] theorem sepPermWeight_perm1 (p q x y u v : R) :
    sepPermWeight p q x y u v perm1 = x * y * u * v := by simp [sepPermWeight_def]
@[simp, grind =] theorem sepPermWeight_ones (π : PatternPerm) :
    sepPermWeight (1 : R) 1 1 1 1 1 π = 1 := by simp [sepPermWeight_def]

/-- Ring homomorphisms preserve `sepPermWeight`. -/
theorem map_sepPermWeight {S : Type*} [CommSemiring S] (f : R →+* S) (p q x y u v : R)
    (π : PatternPerm) :
    f (sepPermWeight p q x y u v π) = sepPermWeight (f p) (f q) (f x) (f y) (f u) (f v) π := by
  simp [sepPermWeight_def]

/-- Direct-sum factorization of `sepPermWeight`. -/
theorem sepPermWeight_directSum (p q x y u v : R) (σ τ : PatternPerm) :
    sepPermWeight p q x y u v (σ.directSum τ) =
      p * sepPermWeight p q x 1 u v σ * sepPermWeight p q x y 1 v τ := by
  simp only [sepPermWeight_def, asc_directSum, des_directSum, lmax_directSum, rmax_directSum,
    lmin_directSum, rmin_directSum, one_pow]; ring

/-- Skew-sum factorization of `sepPermWeight`. -/
theorem sepPermWeight_skewSum (p q x y u v : R) (σ τ : PatternPerm) :
    sepPermWeight p q x y u v (σ.skewSum τ) =
      q * sepPermWeight p q x y u 1 σ * sepPermWeight p q 1 y u v τ := by
  simp only [sepPermWeight_def, asc_skewSum, des_skewSum, lmax_skewSum, rmax_skewSum,
    lmin_skewSum, rmin_skewSum, one_pow]; ring

/-- Formal power series $S(t, p, q, x, y, u, v) \in R⟦X⟧$ for separable permutations. -/
noncomputable def sepGenSeries (p q x y u v : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ π ∈ separablePermsOfSize n, sepPermWeight p q x y u v π
theorem sepGenSeries_def (p q x y u v : R) :
    sepGenSeries p q x y u v =
      PowerSeries.mk fun n ↦ ∑ π ∈ separablePermsOfSize n, sepPermWeight p q x y u v π := rfl

/-- Formal power series $I(t, p, q, x, y, u, v) \in R⟦X⟧$ for sum-irreducible separable
permutations. -/
noncomputable def irrSepGenSeries (p q x y u v : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ π ∈ irrSeparablePermsOfSize n, sepPermWeight p q x y u v π
theorem irrSepGenSeries_def (p q x y u v : R) :
    irrSepGenSeries p q x y u v =
      PowerSeries.mk fun n ↦ ∑ π ∈ irrSeparablePermsOfSize n, sepPermWeight p q x y u v π := rfl

/-- Formal power series in $R⟦X⟧$ for sum-reducible separable permutations. -/
noncomputable def redSepGenSeries (p q x y u v : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ π ∈ redSeparablePermsOfSize n, sepPermWeight p q x y u v π
theorem redSepGenSeries_def (p q x y u v : R) :
    redSepGenSeries p q x y u v =
      PowerSeries.mk fun n ↦ ∑ π ∈ redSeparablePermsOfSize n, sepPermWeight p q x y u v π := rfl

@[simp, grind =] theorem coeff_sepGenSeries (p q x y u v : R) (n : ℕ) :
    PowerSeries.coeff n (sepGenSeries p q x y u v) =
      ∑ π ∈ separablePermsOfSize n, sepPermWeight p q x y u v π := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_irrSepGenSeries (p q x y u v : R) (n : ℕ) :
    PowerSeries.coeff n (irrSepGenSeries p q x y u v) =
      ∑ π ∈ irrSeparablePermsOfSize n, sepPermWeight p q x y u v π := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_redSepGenSeries (p q x y u v : R) (n : ℕ) :
    PowerSeries.coeff n (redSepGenSeries p q x y u v) =
      ∑ π ∈ redSeparablePermsOfSize n, sepPermWeight p q x y u v π := PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_sepGenSeries (p q x y u v : R) :
    PowerSeries.constantCoeff (sepGenSeries p q x y u v) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sepGenSeries,
    separablePermsOfSize_zero, Finset.sum_empty]
@[simp, grind =] theorem constantCoeff_irrSepGenSeries (p q x y u v : R) :
    PowerSeries.constantCoeff (irrSepGenSeries p q x y u v) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_irrSepGenSeries,
    irrSeparablePermsOfSize_def, separablePermsOfSize_zero, Finset.filter_empty, Finset.sum_empty]
@[simp, grind =] theorem constantCoeff_redSepGenSeries (p q x y u v : R) :
    PowerSeries.constantCoeff (redSepGenSeries p q x y u v) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_redSepGenSeries,
    redSeparablePermsOfSize_def, separablePermsOfSize_zero, Finset.filter_empty, Finset.sum_empty]

/-- The linear coefficient of `sepGenSeries p q x y u v` equals `x * y * u * v` (contributed by
`perm1`). -/
theorem coeff_one_sepGenSeries (p q x y u v : R) :
    PowerSeries.coeff 1 (sepGenSeries p q x y u v) = x * y * u * v := by simp

/-- The linear coefficient of `irrSepGenSeries p q x y u v` equals `x * y * u * v` (contributed by
`perm1`). -/
theorem coeff_one_irrSepGenSeries (p q x y u v : R) :
    PowerSeries.coeff 1 (irrSepGenSeries p q x y u v) = x * y * u * v := by simp

/-- The linear coefficient of `redSepGenSeries p q x y u v` is `0`, since `perm1` is
sum-irreducible. -/
theorem coeff_one_redSepGenSeries (p q x y u v : R) :
    PowerSeries.coeff 1 (redSepGenSeries p q x y u v) = 0 := by simp

/-- Sum-irreducible and sum-reducible separable generating series sum to `sepGenSeries`. -/
@[simp] theorem irrSepGenSeries_add_redSepGenSeries (p q x y u v : R) :
    irrSepGenSeries p q x y u v + redSepGenSeries p q x y u v = sepGenSeries p q x y u v := by
  ext n
  rw [map_add, coeff_irrSepGenSeries, coeff_redSepGenSeries, coeff_sepGenSeries,
    ← Finset.sum_union (disjoint_irr_red n), irr_union_red_eq_separablePermsOfSize]

@[simp] theorem map_sepGenSeries {S : Type*} [CommSemiring S] (f : R →+* S) (p q x y u v : R) :
    PowerSeries.map f (sepGenSeries p q x y u v) =
      sepGenSeries (f p) (f q) (f x) (f y) (f u) (f v) := by ext n; simp [map_sepPermWeight]
@[simp] theorem map_irrSepGenSeries {S : Type*} [CommSemiring S] (f : R →+* S) (p q x y u v : R) :
    PowerSeries.map f (irrSepGenSeries p q x y u v) =
      irrSepGenSeries (f p) (f q) (f x) (f y) (f u) (f v) := by ext n; simp [map_sepPermWeight]
@[simp] theorem map_redSepGenSeries {S : Type*} [CommSemiring S] (f : R →+* S) (p q x y u v : R) :
    PowerSeries.map f (redSepGenSeries p q x y u v) =
      redSepGenSeries (f p) (f q) (f x) (f y) (f u) (f v) := by ext n; simp [map_sepPermWeight]

end GenSeriesSemiring

section GenSeriesRing

variable {R : Type*} [CommRing R]

/-- Subtracting `irrSepGenSeries` from `sepGenSeries` yields `redSepGenSeries`. -/
@[simp] theorem sepGenSeries_sub_irrSepGenSeries (p q x y u v : R) :
    sepGenSeries p q x y u v - irrSepGenSeries p q x y u v = redSepGenSeries p q x y u v := by
  rw [← irrSepGenSeries_add_redSepGenSeries p q x y u v, add_sub_cancel_left]

end GenSeriesRing

section MvGenSeries

/-- Seven-variable formal generating series $S(t, p, q, x, y, u, v)$ in
`MvPowerSeries (Fin 7) R` for separable permutations (`0:t, 1:p, 2:q, 3:x, 4:y, 5:u, 6:v`). -/
def mvSepGenSeries (R : Type*) [CommSemiring R] : MvPowerSeries (Fin 7) R :=
  fun e ↦ (((separablePermsOfSize (e 0)).filter fun π ↦ π.asc = e 1 ∧ π.des = e 2 ∧
    π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧ π.rmin = e 6).card : R)
theorem mvSepGenSeries_def (R : Type*) [CommSemiring R] :
    mvSepGenSeries R = fun e ↦ (((separablePermsOfSize (e 0)).filter fun π ↦ π.asc = e 1 ∧
      π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧ π.rmin = e 6).card : R) := rfl

/-- Seven-variable formal generating series $I(t, p, q, x, y, u, v)$ in
`MvPowerSeries (Fin 7) R` for sum-irreducible separable permutations. -/
def mvIrrSepGenSeries (R : Type*) [CommSemiring R] : MvPowerSeries (Fin 7) R :=
  fun e ↦ (((irrSeparablePermsOfSize (e 0)).filter fun π ↦ π.asc = e 1 ∧ π.des = e 2 ∧
    π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧ π.rmin = e 6).card : R)
theorem mvIrrSepGenSeries_def (R : Type*) [CommSemiring R] :
    mvIrrSepGenSeries R = fun e ↦ (((irrSeparablePermsOfSize (e 0)).filter fun π ↦ π.asc = e 1 ∧
      π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧ π.rmin = e 6).card : R) := rfl

/-- Seven-variable formal generating series in `MvPowerSeries (Fin 7) R` for sum-reducible
separable permutations. -/
def mvRedSepGenSeries (R : Type*) [CommSemiring R] : MvPowerSeries (Fin 7) R :=
  fun e ↦ (((redSeparablePermsOfSize (e 0)).filter fun π ↦ π.asc = e 1 ∧ π.des = e 2 ∧
    π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧ π.rmin = e 6).card : R)
theorem mvRedSepGenSeries_def (R : Type*) [CommSemiring R] :
    mvRedSepGenSeries R = fun e ↦ (((redSeparablePermsOfSize (e 0)).filter fun π ↦ π.asc = e 1 ∧
      π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧ π.rmin = e 6).card : R) := rfl

@[simp, grind =] theorem coeff_mvSepGenSeries (R : Type*) [CommSemiring R] (e : Fin 7 →₀ ℕ) :
    MvPowerSeries.coeff e (mvSepGenSeries R) = (((separablePermsOfSize (e 0)).filter fun π ↦
      π.asc = e 1 ∧ π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧
        π.rmin = e 6).card : R) := rfl
@[simp, grind =] theorem coeff_mvIrrSepGenSeries (R : Type*) [CommSemiring R] (e : Fin 7 →₀ ℕ) :
    MvPowerSeries.coeff e (mvIrrSepGenSeries R) = (((irrSeparablePermsOfSize (e 0)).filter fun π ↦
      π.asc = e 1 ∧ π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧
        π.rmin = e 6).card : R) := rfl
@[simp, grind =] theorem coeff_mvRedSepGenSeries (R : Type*) [CommSemiring R] (e : Fin 7 →₀ ℕ) :
    MvPowerSeries.coeff e (mvRedSepGenSeries R) = (((redSeparablePermsOfSize (e 0)).filter fun π ↦
      π.asc = e 1 ∧ π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧
        π.rmin = e 6).card : R) := rfl

@[simp, grind =] theorem constantCoeff_mvSepGenSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.constantCoeff (mvSepGenSeries R) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvSepGenSeries]; simp
@[simp, grind =] theorem constantCoeff_mvIrrSepGenSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.constantCoeff (mvIrrSepGenSeries R) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvIrrSepGenSeries,
    irrSeparablePermsOfSize_def]; simp
@[simp, grind =] theorem constantCoeff_mvRedSepGenSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.constantCoeff (mvRedSepGenSeries R) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvRedSepGenSeries,
    redSeparablePermsOfSize_def]; simp

@[simp] theorem mvIrrSepGenSeries_add_mvRedSepGenSeries (R : Type*) [CommSemiring R] :
    mvIrrSepGenSeries R + mvRedSepGenSeries R = mvSepGenSeries R := by
  ext e
  rw [map_add, coeff_mvIrrSepGenSeries, coeff_mvRedSepGenSeries, coeff_mvSepGenSeries,
    ← Nat.cast_add, ← Finset.card_union_of_disjoint ((disjoint_irr_red (e 0)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    ← Finset.filter_union, irr_union_red_eq_separablePermsOfSize]

@[simp] theorem mvSepGenSeries_sub_mvIrrSepGenSeries (R : Type*) [CommRing R] :
    mvSepGenSeries R - mvIrrSepGenSeries R = mvRedSepGenSeries R := by
  rw [← mvIrrSepGenSeries_add_mvRedSepGenSeries R, add_sub_cancel_left]

private lemma coeff_sepPermWeight_mvX {R : Type*} [CommSemiring R] (d : Fin 6 →₀ ℕ)
    (π : PatternPerm) :
    MvPowerSeries.coeff d
        (sepPermWeight (MvPowerSeries.X (0 : Fin 6) : MvPowerSeries (Fin 6) R)
          (MvPowerSeries.X 1) (MvPowerSeries.X 2) (MvPowerSeries.X 3)
          (MvPowerSeries.X 4) (MvPowerSeries.X 5) π) =
      if π.asc = d 0 ∧ π.des = d 1 ∧ π.lmax = d 2 ∧ π.rmax = d 3 ∧ π.lmin = d 4 ∧ π.rmin = d 5
      then 1 else 0 := by
  classical
  let m : Fin 6 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![π.asc, π.des, π.lmax, π.rmax, π.lmin, π.rmin]
  have hmon : sepPermWeight (MvPowerSeries.X (0 : Fin 6) : MvPowerSeries (Fin 6) R)
      (MvPowerSeries.X 1) (MvPowerSeries.X 2) (MvPowerSeries.X 3)
      (MvPowerSeries.X 4) (MvPowerSeries.X 5) π = MvPowerSeries.monomial m 1 := by
    rw [sepPermWeight_def, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq]
    simp only [MvPowerSeries.monomial_mul_monomial, mul_one]
    congr 2; ext i; fin_cases i <;> simp [m]
  rw [hmon, MvPowerSeries.coeff_monomial]
  refine if_ctx_congr ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · ext i; fin_cases i <;> simp [m, h0, h1, h2, h3, h4, h5]

private lemma finSuccEquiv_mvGenSeries_aux {R : Type*} [CommSemiring R]
    (F : ℕ → Finset PatternPerm) :
    MvPowerSeries.finSuccEquiv R 6
        (show MvPowerSeries (Fin (6 + 1)) R from fun e ↦ (((F (e 0)).filter fun π ↦
          π.asc = e 1 ∧ π.des = e 2 ∧ π.lmax = e 3 ∧ π.rmax = e 4 ∧ π.lmin = e 5 ∧
            π.rmin = e 6).card : R)) =
      PowerSeries.mk fun k ↦ ∑ π ∈ F k,
        sepPermWeight (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
          (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5) π := by
  ext k d
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, PowerSeries.coeff_mk, map_sum]
  change (((F k).filter fun π ↦ π.asc = d 0 ∧ π.des = d 1 ∧ π.lmax = d 2 ∧ π.rmax = d 3 ∧
    π.lmin = d 4 ∧ π.rmin = d 5).card : R) = _
  simp_rw [coeff_sepPermWeight_mvX, Finset.sum_boole]

/-- Under `MvPowerSeries.finSuccEquiv R 6`, `mvSepGenSeries R` corresponds to `sepGenSeries`
evaluated at `X 0, ..., X 5` in `MvPowerSeries (Fin 6) R`. -/
theorem finSuccEquiv_mvSepGenSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.finSuccEquiv R 6 (mvSepGenSeries R) =
      sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
        (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5) :=
  finSuccEquiv_mvGenSeries_aux separablePermsOfSize

/-- Under `MvPowerSeries.finSuccEquiv R 6`, `mvIrrSepGenSeries R` corresponds to `irrSepGenSeries`
evaluated at `X 0, ..., X 5`. -/
theorem finSuccEquiv_mvIrrSepGenSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.finSuccEquiv R 6 (mvIrrSepGenSeries R) =
      irrSepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
        (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5) :=
  finSuccEquiv_mvGenSeries_aux irrSeparablePermsOfSize

/-- Under `MvPowerSeries.finSuccEquiv R 6`, `mvRedSepGenSeries R` corresponds to `redSepGenSeries`
evaluated at `X 0, ..., X 5`. -/
theorem finSuccEquiv_mvRedSepGenSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.finSuccEquiv R 6 (mvRedSepGenSeries R) =
      redSepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
        (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5) :=
  finSuccEquiv_mvGenSeries_aux redSeparablePermsOfSize

end MvGenSeries

/-! ### 2. Statistic-tuple generating series and equidistribution -/

section Equidistribution

/-- Multivariate formal generating series in `MvPowerSeries (Option (Fin k)) R` for `F` and a
$k$-tuple of statistics `s`, where `none` records $t$ and `some i` records $t_i$. -/
def mvStatTupleGenSeries {k : ℕ} (R : Type*) [CommSemiring R] (F : ℕ → Finset PatternPerm)
    (s : Fin k → PatternPerm → ℕ) : MvPowerSeries (Option (Fin k)) R :=
  fun e ↦ (((F (e none)).filter fun π ↦ ∀ i : Fin k, s i π = e (some i)).card : R)
theorem mvStatTupleGenSeries_def {k : ℕ} (R : Type*) [CommSemiring R] (F : ℕ → Finset PatternPerm)
    (s : Fin k → PatternPerm → ℕ) :
    mvStatTupleGenSeries R F s =
      fun e ↦ (((F (e none)).filter fun π ↦ ∀ i : Fin k, s i π = e (some i)).card : R) := rfl
@[simp, grind =] theorem coeff_mvStatTupleGenSeries {k : ℕ} (R : Type*) [CommSemiring R]
    (F : ℕ → Finset PatternPerm) (s : Fin k → PatternPerm → ℕ) (e : Option (Fin k) →₀ ℕ) :
    MvPowerSeries.coeff e (mvStatTupleGenSeries R F s) =
      (((F (e none)).filter fun π ↦ ∀ i : Fin k, s i π = e (some i)).card : R) := rfl

/-- Univariate-in-$t$ formal generating series $\sum_{n \ge 0} \left(\sum_{\pi \in F(n)}
\prod_i z_i^{s_i(\pi)}\right) X^n \in R⟦X⟧$ for a $k$-tuple of statistics `s`. -/
noncomputable def statTupleGenSeries {R : Type*} [CommSemiring R] {k : ℕ}
    (F : ℕ → Finset PatternPerm) (s : Fin k → PatternPerm → ℕ) (z : Fin k → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ π ∈ F n, ∏ i, z i ^ s i π
theorem statTupleGenSeries_def {R : Type*} [CommSemiring R] {k : ℕ}
    (F : ℕ → Finset PatternPerm) (s : Fin k → PatternPerm → ℕ) (z : Fin k → R) :
    statTupleGenSeries F s z = PowerSeries.mk fun n ↦ ∑ π ∈ F n, ∏ i, z i ^ s i π := rfl
@[simp, grind =] theorem coeff_statTupleGenSeries {R : Type*} [CommSemiring R] {k : ℕ}
    (F : ℕ → Finset PatternPerm) (s : Fin k → PatternPerm → ℕ) (z : Fin k → R) (n : ℕ) :
    PowerSeries.coeff n (statTupleGenSeries F s z) = ∑ π ∈ F n, ∏ i, z i ^ s i π :=
  PowerSeries.coeff_mk n _

/-- Two $k$-tuples of permutation statistics `s` and `s'` are equidistributed on `F` when their
multivariate generating series over `ℤ` coincide. -/
def AreEquidistributedOn {k : ℕ} (F : ℕ → Finset PatternPerm)
    (s s' : Fin k → PatternPerm → ℕ) : Prop :=
  mvStatTupleGenSeries ℤ F s = mvStatTupleGenSeries ℤ F s'
theorem areEquidistributedOn_def {k : ℕ} (F : ℕ → Finset PatternPerm)
    (s s' : Fin k → PatternPerm → ℕ) :
    AreEquidistributedOn F s s' ↔ mvStatTupleGenSeries ℤ F s = mvStatTupleGenSeries ℤ F s' :=
  Iff.rfl

/-- Equidistribution on `F` is equivalent to equality of all joint fiber cardinalities. -/
theorem areEquidistributedOn_iff_card_filter_eq {k : ℕ} (F : ℕ → Finset PatternPerm)
    (s s' : Fin k → PatternPerm → ℕ) :
    AreEquidistributedOn F s s' ↔
      ∀ (n : ℕ) (v : Fin k → ℕ),
        ((F n).filter fun π ↦ ∀ i, s i π = v i).card =
          ((F n).filter fun π ↦ ∀ i, s' i π = v i).card := by
  rw [areEquidistributedOn_def]
  refine ⟨fun h n v ↦ ?_, fun h ↦ ?_⟩
  · let e : Option (Fin k) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun o ↦ Option.casesOn o n v)
    have he := MvPowerSeries.ext_iff.mp h e
    simp only [coeff_mvStatTupleGenSeries, Nat.cast_inj] at he; simpa [e] using he
  · ext e; simp only [coeff_mvStatTupleGenSeries, Nat.cast_inj]
    exact h (e none) (fun i ↦ e (some i))

private lemma sum_fiberwise_statTuple {R : Type*} [CommSemiring R] {k : ℕ}
    (S : Finset PatternPerm) (vals : Finset (Fin k → ℕ))
    (s : Fin k → PatternPerm → ℕ) (hmaps : ∀ π ∈ S, (fun i ↦ s i π) ∈ vals) (z : Fin k → R) :
    ∑ π ∈ S, ∏ i, z i ^ s i π =
      ∑ v ∈ vals, ((S.filter fun π ↦ ∀ i, s i π = v i).card) • ∏ i, z i ^ v i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfilt : (S.filter fun π ↦ (fun i ↦ s i π) = v) = S.filter fun π ↦ ∀ i, s i π = v i := by
    ext π; simp [funext_iff]
  rw [← hfilt, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun π hπ ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [congrFun (Finset.mem_filter.mp hπ).2 i]

/-- If `s` and `s'` are equidistributed on `F`, then `statTupleGenSeries F s z` and
`statTupleGenSeries F s' z` agree over every commutative semiring `R` and `z : Fin k → R`. -/
theorem statTupleGenSeries_eq_of_areEquidistributedOn {R : Type*} [CommSemiring R] {k : ℕ}
    {F : ℕ → Finset PatternPerm} {s s' : Fin k → PatternPerm → ℕ}
    (h : AreEquidistributedOn F s s') (z : Fin k → R) :
    statTupleGenSeries F s z = statTupleGenSeries F s' z := by
  classical
  have hcard := (areEquidistributedOn_iff_card_filter_eq F s s').mp h
  ext n
  let vals : Finset (Fin k → ℕ) :=
    (F n).image (fun π i ↦ s i π) ∪ (F n).image (fun π i ↦ s' i π)
  rw [coeff_statTupleGenSeries, coeff_statTupleGenSeries,
    sum_fiberwise_statTuple (F n) vals s
      (fun _ hπ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hπ)) z,
    sum_fiberwise_statTuple (F n) vals s'
      (fun _ hπ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hπ)) z]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hcard n v]

private lemma mvPowerSeries_prod_monomial_one {ι σ R : Type*} [CommSemiring R]
    (u : Finset ι) (g : ι → σ →₀ ℕ) :
    (∏ i ∈ u, (MvPowerSeries.monomial (g i) 1 : MvPowerSeries σ R)) =
      MvPowerSeries.monomial (∑ i ∈ u, g i) 1 := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, MvPowerSeries.monomial_mul_monomial, mul_one]

/-- Equidistribution on `F` is equivalent to equality of `statTupleGenSeries F s z` and
`statTupleGenSeries F s' z` across all commutative semirings `R` and tuples `z : Fin k → R`. -/
theorem areEquidistributedOn_iff_statTupleGenSeries_eq.{u} {k : ℕ} (F : ℕ → Finset PatternPerm)
    (s s' : Fin k → PatternPerm → ℕ) :
    AreEquidistributedOn F s s' ↔
      ∀ (R : Type u) [CommSemiring R] (z : Fin k → R),
        statTupleGenSeries F s z = statTupleGenSeries F s' z := by
  refine ⟨fun h R _ z ↦ statTupleGenSeries_eq_of_areEquidistributedOn h z, fun h ↦ ?_⟩
  classical
  rw [areEquidistributedOn_iff_card_filter_eq]; intro n v
  have hz := PowerSeries.ext_iff.mp
    (h (MvPowerSeries (ULift.{u} (Fin k)) ℕ) (fun i ↦ MvPowerSeries.X (ULift.up i))) n
  rw [coeff_statTupleGenSeries, coeff_statTupleGenSeries] at hz
  let mOf : (Fin k → ℕ) → (ULift.{u} (Fin k) →₀ ℕ) :=
    fun w ↦ ∑ i : Fin k, Finsupp.single (ULift.up i) (w i)
  have hprod : ∀ w : Fin k → ℕ,
      (∏ i : Fin k, (MvPowerSeries.X (ULift.up i) : MvPowerSeries (ULift.{u} (Fin k)) ℕ) ^ w i) =
        MvPowerSeries.monomial (mOf w) 1 := fun w ↦ by
    simp_rw [MvPowerSeries.X_pow_eq]; exact mvPowerSeries_prod_monomial_one Finset.univ _
  have hsum_app : ∀ (u : Finset (Fin k)) (w : Fin k → ℕ) (x : ULift.{u} (Fin k)),
      (∑ b ∈ u, Finsupp.single (ULift.up b) (w b)) x =
        ∑ b ∈ u, (Finsupp.single (ULift.up b) (w b)) x := fun u w x ↦ by
    induction u using Finset.cons_induction <;> simp [*]
  have hmOf_apply : ∀ (w : Fin k → ℕ) (i : Fin k), mOf w (ULift.up i) = w i := fun w i ↦ by
    rw [hsum_app Finset.univ w (ULift.up i), Finset.sum_eq_single i
      (fun b _ hbi ↦ Finsupp.single_eq_of_ne (by simpa using hbi.symm)) (by simp),
      Finsupp.single_eq_same]
  simp_rw [hprod] at hz
  have hc := congrArg (MvPowerSeries.coeff (mOf v)) hz
  simp only [map_sum, MvPowerSeries.coeff_monomial, Finset.sum_boole, Nat.cast_id] at hc
  have hiff : ∀ w : Fin k → ℕ, (mOf v = mOf w) ↔ ∀ i, w i = v i := fun w ↦
    ⟨fun hm i ↦ by
      have hi := (DFunLike.congr_fun hm (ULift.up i)).symm
      rwa [hmOf_apply, hmOf_apply] at hi,
     fun hw ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hw i]⟩
  simpa only [hiff] using hc

/-- Equidistribution on `F` is reflexive. -/
@[refl] theorem AreEquidistributedOn.refl {k : ℕ} (F : ℕ → Finset PatternPerm)
    (s : Fin k → PatternPerm → ℕ) : AreEquidistributedOn F s s := rfl

/-- Equidistribution on `F` is symmetric. -/
@[symm] theorem AreEquidistributedOn.symm {k : ℕ} {F : ℕ → Finset PatternPerm}
    {s s' : Fin k → PatternPerm → ℕ} (h : AreEquidistributedOn F s s') :
    AreEquidistributedOn F s' s := Eq.symm h

/-- Equidistribution on `F` is transitive. -/
@[trans] theorem AreEquidistributedOn.trans {k : ℕ} {F : ℕ → Finset PatternPerm}
    {s₁ s₂ s₃ : Fin k → PatternPerm → ℕ} (h₁ : AreEquidistributedOn F s₁ s₂)
    (h₂ : AreEquidistributedOn F s₂ s₃) : AreEquidistributedOn F s₁ s₃ := Eq.trans h₁ h₂

/-- Involutive bijection transfer: if for each `n`, `e n` is an involution preserving `F n` that
pulls `s'` back to `s`, then `s` and `s'` are equidistributed on `F`. -/
theorem areEquidistributedOn_of_involutive {k : ℕ} {F : ℕ → Finset PatternPerm}
    {s s' : Fin k → PatternPerm → ℕ} (e : ℕ → PatternPerm → PatternPerm)
    (hinv : ∀ n, Function.Involutive (e n)) (hmem : ∀ n, ∀ π ∈ F n, e n π ∈ F n)
    (hstat : ∀ n π i, s' i (e n π) = s i π) :
    AreEquidistributedOn F s s' := by
  rw [areEquidistributedOn_iff_card_filter_eq]; intro n v
  refine Finset.card_bij (fun π _ ↦ e n π)
    (fun π hπ ↦ let ⟨hF, hv⟩ := Finset.mem_filter.mp hπ
      Finset.mem_filter.mpr ⟨hmem n π hF, fun i ↦ (hstat n π i).trans (hv i)⟩)
    (fun _ _ _ _ h ↦ (hinv n).injective h) fun ρ hρ ↦ ?_
  obtain ⟨hF, hv⟩ := Finset.mem_filter.mp hρ
  refine ⟨e n ρ, Finset.mem_filter.mpr ⟨hmem n ρ hF, fun i ↦ ?_⟩, hinv n ρ⟩
  have hs := hstat n (e n ρ) i; rw [hinv n ρ] at hs; exact hs.symm.trans (hv i)

private structure IsSymmClosedFamily (F : ℕ → Finset PatternPerm) : Prop where
  rev : ∀ n, ∀ π ∈ F n, π.reverse ∈ F n
  comp : ∀ n, ∀ π ∈ F n, π.complement ∈ F n
  inv : ∀ n, ∀ π ∈ F n, π.inv ∈ F n

private lemma isSymmClosedFamily_permsOfSize : IsSymmClosedFamily permsOfSize where
  rev _ π hπ := mem_permsOfSize.mpr ((size_reverse π).trans (mem_permsOfSize.mp hπ))
  comp _ π hπ := mem_permsOfSize.mpr ((size_complement π).trans (mem_permsOfSize.mp hπ))
  inv _ π hπ := mem_permsOfSize.mpr ((size_inv π).trans (mem_permsOfSize.mp hπ))

private lemma isSymmClosedFamily_separablePermsOfSize :
    IsSymmClosedFamily separablePermsOfSize where
  rev _ π hπ := let ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπ
    mem_separablePermsOfSize.mpr ⟨(size_reverse π).trans hsz,
      (isSeparablePerm_reverse_iff π).mpr hsep⟩
  comp _ π hπ := let ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπ
    mem_separablePermsOfSize.mpr ⟨(size_complement π).trans hsz,
      (isSeparablePerm_complement_iff π).mpr hsep⟩
  inv _ π hπ := let ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπ
    mem_separablePermsOfSize.mpr ⟨(size_inv π).trans hsz, (isSeparablePerm_inv_iff π).mpr hsep⟩

private lemma equidist_singleton_of_closed {F : ℕ → Finset PatternPerm}
    (hF : IsSymmClosedFamily F) {s s' : Fin 1 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ))) :
    AreEquidistributedOn F s s' := by
  have h1 := areEquidistributedOn_of_involutive (s := ![lmax]) (s' := ![rmax])
    (fun _ ↦ reverse) (fun _ ↦ reverse_reverse) hF.rev fun _ π i ↦ by fin_cases i; simp
  have h2 := areEquidistributedOn_of_involutive (s := ![rmin]) (s' := ![rmax])
    (fun _ ↦ complement) (fun _ ↦ complement_complement) hF.comp fun _ π i ↦ by fin_cases i; simp
  have h3 := areEquidistributedOn_of_involutive (s := ![lmin]) (s' := ![rmin])
    (fun _ ↦ reverse) (fun _ ↦ reverse_reverse) hF.rev fun _ π i ↦ by fin_cases i; simp
  have hb : ∀ t ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ)),
      AreEquidistributedOn F t ![rmax] := by
    rintro t (rfl | rfl | rfl | rfl); exacts [h1, .refl F _, h3.trans h2, h2]
  exact (hb s hs).trans (hb s' hs').symm

private lemma equidist_pair_set2_of_closed {F : ℕ → Finset PatternPerm}
    (hF : IsSymmClosedFamily F) {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ))) : AreEquidistributedOn F s s' := by
  have h1 := areEquidistributedOn_of_involutive (s := ![lmin, rmin]) (s' := ![lmax, rmax])
    (fun _ ↦ complement) (fun _ ↦ complement_complement) hF.comp fun _ π i ↦ by fin_cases i <;> simp
  have h2 := areEquidistributedOn_of_involutive (s := ![rmin, rmax]) (s' := ![lmax, rmax])
    (fun _ ↦ PatternPerm.inv) (fun _ ↦ PatternPerm.inv_inv) hF.inv fun _ π i ↦ by
      fin_cases i <;> simp
  have h3 := areEquidistributedOn_of_involutive (s := ![lmin, lmax]) (s' := ![rmin, rmax])
    (fun _ ↦ reverse) (fun _ ↦ reverse_reverse) hF.rev fun _ π i ↦ by fin_cases i <;> simp
  have hb : ∀ t ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ)), AreEquidistributedOn F t ![lmax, rmax] := by
    rintro t (rfl | rfl | rfl | rfl); exacts [.refl F _, h1, h3.trans h2, h2]
  exact (hb s hs).trans (hb s' hs').symm

private lemma equidist_pair_set1_of_closed {F : ℕ → Finset PatternPerm}
    (hF : IsSymmClosedFamily F) {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ))) :
    AreEquidistributedOn F s s' := by
  have h1 := areEquidistributedOn_of_involutive (s := ![rmax, lmin]) (s' := ![lmax, rmin])
    (fun _ ↦ reverse) (fun _ ↦ reverse_reverse) hF.rev fun _ π i ↦ by fin_cases i <;> simp
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  exacts [.refl F _, h1, h1.symm, .refl F _]

private lemma equidist_triple_of_closed {F : ℕ → Finset PatternPerm}
    (hF : IsSymmClosedFamily F) {s s' : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ))) : AreEquidistributedOn F s s' := by
  have hB := areEquidistributedOn_of_involutive (s := ![lmin, rmin, lmax])
    (s' := ![lmax, rmax, lmin]) (fun _ ↦ complement) (fun _ ↦ complement_complement) hF.comp
    fun _ π i ↦ by fin_cases i <;> simp
  have hC := areEquidistributedOn_of_involutive (s := ![rmin, rmax, lmin])
    (s' := ![lmax, rmax, lmin]) (fun _ ↦ PatternPerm.inv) (fun _ ↦ PatternPerm.inv_inv) hF.inv
    fun _ π i ↦ by fin_cases i <;> simp
  have hD := areEquidistributedOn_of_involutive (s := ![rmax, rmin, lmax])
    (s' := ![rmin, rmax, lmin]) (fun _ ↦ complement) (fun _ ↦ complement_complement) hF.comp
    fun _ π i ↦ by fin_cases i <;> simp
  have hb : ∀ t ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)),
      AreEquidistributedOn F t ![lmax, rmax, lmin] := by
    rintro t (rfl | rfl | rfl | rfl); exacts [.refl F _, hB, hC, hD.trans hC]
  exact (hb s hs).trans (hb s' hs').symm

/-- Single record statistics `{lmax, rmax, lmin, rmin}` are pairwise equidistributed on
`permsOfSize`. -/
theorem areEquidistributedOn_permsOfSize_singleton_record {s s' : Fin 1 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ))) :
    AreEquidistributedOn permsOfSize s s' :=
  equidist_singleton_of_closed isSymmClosedFamily_permsOfSize hs hs'

/-- Single record statistics `{lmax, rmax, lmin, rmin}` are pairwise equidistributed on
`separablePermsOfSize`. -/
theorem areEquidistributedOn_separablePermsOfSize_singleton_record {s s' : Fin 1 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax], ![rmax], ![lmin], ![rmin]} : Set (Fin 1 → PatternPerm → ℕ))) :
    AreEquidistributedOn separablePermsOfSize s s' :=
  equidist_singleton_of_closed isSymmClosedFamily_separablePermsOfSize hs hs'

/-- Ordered pairs `{(lmax, rmax), (lmin, rmin), (lmin, lmax), (rmin, rmax)}` are pairwise
equidistributed on `permsOfSize`. -/
theorem areEquidistributedOn_permsOfSize_pair_set2 {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ))) : AreEquidistributedOn permsOfSize s s' :=
  equidist_pair_set2_of_closed isSymmClosedFamily_permsOfSize hs hs'

/-- Ordered pairs `{(lmax, rmax), (lmin, rmin), (lmin, lmax), (rmin, rmax)}` are pairwise
equidistributed on `separablePermsOfSize`. -/
theorem areEquidistributedOn_separablePermsOfSize_pair_set2 {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax], ![lmin, rmin], ![lmin, lmax], ![rmin, rmax]} :
      Set (Fin 2 → PatternPerm → ℕ))) : AreEquidistributedOn separablePermsOfSize s s' :=
  equidist_pair_set2_of_closed isSymmClosedFamily_separablePermsOfSize hs hs'

/-- Ordered pairs `{(rmax, lmin), (lmax, rmin)}` are pairwise equidistributed on `permsOfSize`. -/
theorem areEquidistributedOn_permsOfSize_pair_set1 {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ))) :
    AreEquidistributedOn permsOfSize s s' :=
  equidist_pair_set1_of_closed isSymmClosedFamily_permsOfSize hs hs'

/-- Ordered pairs `{(rmax, lmin), (lmax, rmin)}` are pairwise equidistributed on
`separablePermsOfSize`. -/
theorem areEquidistributedOn_separablePermsOfSize_pair_set1 {s s' : Fin 2 → PatternPerm → ℕ}
    (hs : s ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![rmax, lmin], ![lmax, rmin]} : Set (Fin 2 → PatternPerm → ℕ))) :
    AreEquidistributedOn separablePermsOfSize s s' :=
  equidist_pair_set1_of_closed isSymmClosedFamily_separablePermsOfSize hs hs'

/-- Ordered triples `{(lmax, rmax, lmin), (lmin, rmin, lmax), (rmin, rmax, lmin),
(rmax, rmin, lmax)}` are pairwise equidistributed on `permsOfSize`. -/
theorem areEquidistributedOn_permsOfSize_triple_record {s s' : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ))) :
    AreEquidistributedOn permsOfSize s s' :=
  equidist_triple_of_closed isSymmClosedFamily_permsOfSize hs hs'

/-- Ordered triples `{(lmax, rmax, lmin), (lmin, rmin, lmax), (rmin, rmax, lmin),
(rmax, rmin, lmax)}` are pairwise equidistributed on `separablePermsOfSize`. -/
theorem areEquidistributedOn_separablePermsOfSize_triple_record {s s' : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)))
    (hs' : s' ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ))) :
    AreEquidistributedOn separablePermsOfSize s s' :=
  equidist_triple_of_closed isSymmClosedFamily_separablePermsOfSize hs hs'

end Equidistribution

/-! ### 3. Sum-irreducibility symmetries and non-separable counterexample -/

section IrreducibilityRemark

/-- Combined symmetry characterization for separable permutations of size at least `2`:
sum-irreducibility of `π` is equivalent to sum-irreducibility of `π.inv`, sum-reducibility of
`π.reverse`, and sum-reducibility of `π.complement`. -/
theorem isSumIrreducible_iff_inv_and_reverse_and_complement_of_isSeparablePerm
    {π : PatternPerm} (hsep : π.IsSeparablePerm) (hsz : 2 ≤ π.size) :
    (π.IsSumIrreducible ↔ π.inv.IsSumIrreducible) ∧
      (π.IsSumIrreducible ↔ π.reverse.IsSumReducible) ∧
      (π.IsSumIrreducible ↔ π.complement.IsSumReducible) :=
  ⟨(isSumIrreducible_inv_iff π).symm,
   isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm hsep hsz,
   isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm hsep hsz⟩

/-- Separability cannot be omitted from the reversal and complement characterizations of
sum-irreducibility at size at least `2`: witnessed by `perm2413`. -/
theorem exists_size_ge_two_isSumIrreducible_and_reverse_complement_isSumIrreducible :
    ∃ π : PatternPerm, 2 ≤ π.size ∧ π.IsSumIrreducible ∧
      π.reverse.IsSumIrreducible ∧ π.complement.IsSumIrreducible :=
  ⟨perm2413, by decide, isSumIrreducible_perm2413,
   isSumIrreducible_reverse_perm2413, isSumIrreducible_complement_perm2413⟩

end IrreducibilityRemark

/-! ### 4. Master functional equations and reversal/complement transformations -/

section ConvolutionSemiring

variable {R : Type*} [CommSemiring R]

private lemma coeff_C_mul_series_mul (c : R) (F₁ F₂ : ℕ → Finset PatternPerm)
    (w₁ w₂ : PatternPerm → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * (PowerSeries.mk fun k ↦ ∑ σ ∈ F₁ k, w₁ σ) *
        (PowerSeries.mk fun k ↦ ∑ τ ∈ F₂ k, w₂ τ)) =
      ∑ q ∈ (Finset.antidiagonal n).sigma (fun ab ↦ F₁ ab.1 ×ˢ F₂ ab.2),
        c * w₁ q.2.1 * w₂ q.2.2 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  have h1 : ∀ ab : ℕ × ℕ,
      PowerSeries.coeff ab.1 (PowerSeries.mk fun k ↦ ∑ σ ∈ F₁ k, w₁ σ) *
        PowerSeries.coeff ab.2 (PowerSeries.mk fun k ↦ ∑ τ ∈ F₂ k, w₂ τ) =
      ∑ p ∈ F₁ ab.1 ×ˢ F₂ ab.2, w₁ p.1 * w₂ p.2 := fun ab ↦ by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [h1, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_sigma']

private lemma sum_antidiagonal_equiv_eq {c : R} {n : ℕ}
    {P : PatternPerm → Prop} {Q : PatternPerm × PatternPerm → Prop}
    {F₁ F₂ : ℕ → Finset PatternPerm} {G : Finset PatternPerm} {w₁ w₂ w : PatternPerm → R}
    (op : PatternPerm → PatternPerm → PatternPerm)
    (e : {π : PatternPerm // P π} ≃ {p : PatternPerm × PatternPerm // Q p})
    (he : ∀ σ τ (hq : Q (σ, τ)), (e.symm ⟨(σ, τ), hq⟩).1 = op σ τ)
    (hsz : ∀ σ τ, (op σ τ).size = σ.size + τ.size)
    (hw : ∀ σ τ, w (op σ τ) = c * w₁ σ * w₂ τ)
    (hF₁ : ∀ a, ∀ σ ∈ F₁ a, σ.size = a) (hF₂ : ∀ b, ∀ τ ∈ F₂ b, τ.size = b)
    (hQ : ∀ a b, ∀ σ ∈ F₁ a, ∀ τ ∈ F₂ b, Q (σ, τ))
    (hmem : ∀ a b, a + b = n → ∀ σ ∈ F₁ a, ∀ τ ∈ F₂ b, op σ τ ∈ G)
    (hG : ∀ π ∈ G, ∃ hP : P π,
      (e ⟨π, hP⟩).1.1 ∈ F₁ (e ⟨π, hP⟩).1.1.size ∧
      (e ⟨π, hP⟩).1.2 ∈ F₂ (e ⟨π, hP⟩).1.2.size ∧ π.size = n) :
    ∑ π ∈ G, w π =
      ∑ q ∈ (Finset.antidiagonal n).sigma (fun ab ↦ F₁ ab.1 ×ˢ F₂ ab.2),
        c * w₁ q.2.1 * w₂ q.2.2 := by
  symm
  refine Finset.sum_bij (fun q _ ↦ op q.2.1 q.2.2) (fun q hq ↦ ?_)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun π hπ ↦ ?_) (fun q _ ↦ (hw q.2.1 q.2.2).symm)
  · rcases Finset.mem_sigma.mp hq with ⟨hab, hp⟩; rcases Finset.mem_product.mp hp with ⟨hσ, hτ⟩
    exact hmem q.1.1 q.1.2 (Finset.mem_antidiagonal.mp hab) q.2.1 hσ q.2.2 hτ
  · rcases q₁ with ⟨⟨a₁, b₁⟩, σ₁, τ₁⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, σ₂, τ₂⟩
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hq₁).2 with ⟨hσ₁, hτ₁⟩
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hq₂).2 with ⟨hσ₂, hτ₂⟩
    have hinj : (⟨(σ₁, τ₁), hQ a₁ b₁ σ₁ hσ₁ τ₁ hτ₁⟩ : {p // Q p}) =
        ⟨(σ₂, τ₂), hQ a₂ b₂ σ₂ hσ₂ τ₂ hτ₂⟩ :=
      e.symm.injective (Subtype.ext ((he σ₁ τ₁ _).trans (heq.trans (he σ₂ τ₂ _).symm)))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg Subtype.val hinj)
    obtain rfl : a₁ = a₂ := (hF₁ a₁ σ₁ hσ₁).symm.trans (hF₁ a₂ σ₁ hσ₂)
    obtain rfl : b₁ = b₂ := (hF₂ b₁ τ₁ hτ₁).symm.trans (hF₂ b₂ τ₁ hτ₂)
    rfl
  · obtain ⟨hP, h1, h2, hπn⟩ := hG π hπ; let s := e ⟨π, hP⟩
    have heq : op s.1.1 s.1.2 = π :=
      (he s.1.1 s.1.2 s.2).symm.trans (congrArg Subtype.val (e.symm_apply_apply ⟨π, hP⟩))
    exact ⟨⟨(s.1.1.size, s.1.2.size), (s.1.1, s.1.2)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_antidiagonal.mpr (by rw [← hsz, heq, hπn]),
       Finset.mem_product.mpr ⟨h1, h2⟩⟩, heq⟩

/-- Reducible separable permutations decompose uniquely into a separable prefix direct-summed with
a last sum-irreducible separable component:
$R(t,p,q,x,y,u,v) = p\,S(t,p,q,x,1,u,v)\,I(t,p,q,x,y,1,v)$. -/
theorem redSepGenSeries_eq_mul_irrSepGenSeries (p q x y u v : R) :
    redSepGenSeries p q x y u v =
      PowerSeries.C p * sepGenSeries p q x 1 u v * irrSepGenSeries p q x y 1 v := by
  ext n
  rw [coeff_redSepGenSeries, sepGenSeries_def, irrSepGenSeries_def, coeff_C_mul_series_mul]
  refine sum_antidiagonal_equiv_eq directSum sumLastSplitEquiv
    (fun σ τ hq ↦ congrArg Subtype.val (sumLastSplitEquiv_symm_apply σ τ hq)) size_directSum
    (sepPermWeight_directSum p q x y u v)
    (fun _ _ h ↦ (mem_separablePermsOfSize.mp h).1)
    (fun _ _ h ↦ (mem_irrSeparablePermsOfSize.mp h).1)
    (fun _ _ _ _ _ hτ ↦ (mem_irrSeparablePermsOfSize.mp hτ).2.2)
    (fun _ _ hab σ hσ τ hτ ↦ mem_redSeparablePermsOfSize.mpr
      ⟨by rw [size_directSum, (mem_separablePermsOfSize.mp hσ).1,
          (mem_irrSeparablePermsOfSize.mp hτ).1, hab],
       (isSeparablePerm_directSum_iff _ _).mpr
         ⟨(mem_separablePermsOfSize.mp hσ).2, (mem_irrSeparablePermsOfSize.mp hτ).2.1⟩,
       isSumReducible_directSum _ _⟩) fun π hπ ↦ ?_
  obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
  let s := sumLastSplitEquiv ⟨π, hred⟩
  have heq : s.1.1.directSum s.1.2 = π := directSum_sumLastSplitEquiv ⟨π, hred⟩
  obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_directSum_iff s.1.1 s.1.2).mp (heq.symm ▸ hsep)
  exact ⟨hred, mem_separablePermsOfSize.mpr ⟨rfl, hσsep⟩,
    mem_irrSeparablePermsOfSize.mpr ⟨rfl, hτsep, s.2⟩, hsz⟩

/-- Reducible separable permutations decompose uniquely into a first sum-irreducible separable
component direct-summed with a separable suffix:
$R(t,p,q,x,y,u,v) = p\,I(t,p,q,x,1,u,v)\,S(t,p,q,x,y,1,v)$. -/
theorem redSepGenSeries_eq_irrSepGenSeries_mul (p q x y u v : R) :
    redSepGenSeries p q x y u v =
      PowerSeries.C p * irrSepGenSeries p q x 1 u v * sepGenSeries p q x y 1 v := by
  ext n
  rw [coeff_redSepGenSeries, irrSepGenSeries_def, sepGenSeries_def, coeff_C_mul_series_mul]
  refine sum_antidiagonal_equiv_eq directSum sumFirstSplitEquiv
    (fun σ τ hq ↦ congrArg Subtype.val (sumFirstSplitEquiv_symm_apply σ τ hq)) size_directSum
    (sepPermWeight_directSum p q x y u v)
    (fun _ _ h ↦ (mem_irrSeparablePermsOfSize.mp h).1)
    (fun _ _ h ↦ (mem_separablePermsOfSize.mp h).1)
    (fun _ _ _ hσ _ _ ↦ (mem_irrSeparablePermsOfSize.mp hσ).2.2)
    (fun _ _ hab σ hσ τ hτ ↦ mem_redSeparablePermsOfSize.mpr
      ⟨by rw [size_directSum, (mem_irrSeparablePermsOfSize.mp hσ).1,
          (mem_separablePermsOfSize.mp hτ).1, hab],
       (isSeparablePerm_directSum_iff _ _).mpr
         ⟨(mem_irrSeparablePermsOfSize.mp hσ).2.1, (mem_separablePermsOfSize.mp hτ).2⟩,
       isSumReducible_directSum _ _⟩) fun π hπ ↦ ?_
  obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
  let s := sumFirstSplitEquiv ⟨π, hred⟩
  have heq : s.1.1.directSum s.1.2 = π := directSum_sumFirstSplitEquiv ⟨π, hred⟩
  obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_directSum_iff s.1.1 s.1.2).mp (heq.symm ▸ hsep)
  exact ⟨hred, mem_irrSeparablePermsOfSize.mpr ⟨rfl, hσsep, s.2⟩,
    mem_separablePermsOfSize.mpr ⟨rfl, hτsep⟩, hsz⟩

private def skewIrrSeparablePermsOfSize (n : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize n).filter IsSkewIrreducible

private lemma mem_skewIrrSeparablePermsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ skewIrrSeparablePermsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm ∧ π.IsSkewIrreducible := by
  simp [skewIrrSeparablePermsOfSize, and_assoc]

private lemma skewIrrSeparablePermsOfSize_genSeries (p q x y u : R) :
    (PowerSeries.mk fun k ↦ ∑ σ ∈ skewIrrSeparablePermsOfSize k, sepPermWeight p q x y u 1 σ) =
      redSepGenSeries p q x y u 1 + PowerSeries.C (x * y * u) * PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_mk, map_add, coeff_redSepGenSeries, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases eq_or_ne n 1 with rfl | hn1
  · have h1 : skewIrrSeparablePermsOfSize 1 = {perm1} := by
      ext π; simp only [mem_skewIrrSeparablePermsOfSize, Finset.mem_singleton]
      exact ⟨fun ⟨hsz, _⟩ ↦ eq_perm1_of_size_eq_one hsz,
        fun h ↦ h ▸ ⟨rfl, by decide, isSkewIrreducible_perm1⟩⟩
    rw [h1, redSeparablePermsOfSize_one, Finset.sum_empty, Finset.sum_singleton,
      sepPermWeight_perm1, mul_one, ite_eq_left rfl, mul_one, zero_add]
  · have hne : skewIrrSeparablePermsOfSize n = redSeparablePermsOfSize n := by
      ext π; simp only [mem_skewIrrSeparablePermsOfSize, mem_redSeparablePermsOfSize]
      refine and_congr_right fun hsz ↦ and_congr_right fun hsep ↦ ?_
      rw [isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hsep]
      exact ⟨fun h ↦ h.resolve_left fun hp ↦ hn1 (hsz.symm.trans (hp ▸ size_perm1)), Or.inr⟩
    rw [hne, ite_eq_right hn1, mul_zero, add_zero]

/-- Semiring-level functional equation for sum-irreducible separable permutations via
`skewFirstSplitEquiv`. -/
theorem irrSepGenSeries_eq_of_redSepGenSeries (p q x y u v : R) :
    irrSepGenSeries p q x y u v =
      PowerSeries.C (x * y * u * v) * PowerSeries.X +
        PowerSeries.C q *
          (redSepGenSeries p q x y u 1 + PowerSeries.C (x * y * u) * PowerSeries.X) *
          sepGenSeries p q 1 y u v := by
  rw [← skewIrrSeparablePermsOfSize_genSeries]; ext n
  rw [coeff_irrSepGenSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    sepGenSeries_def, coeff_C_mul_series_mul]
  rcases n with _ | _ | m
  · have hemp : ((Finset.antidiagonal 0).sigma fun ab ↦
        skewIrrSeparablePermsOfSize ab.1 ×ˢ separablePermsOfSize ab.2) = ∅ := by
      simp [skewIrrSeparablePermsOfSize]
    rw [hemp, Finset.sum_empty, irrSeparablePermsOfSize_def, separablePermsOfSize_zero]; simp
  · have hemp : ((Finset.antidiagonal 1).sigma fun ab ↦
        skewIrrSeparablePermsOfSize ab.1 ×ˢ separablePermsOfSize ab.2) = ∅ := by
      ext ⟨⟨a, b⟩, σ, τ⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_skewIrrSeparablePermsOfSize, mem_separablePermsOfSize, Finset.notMem_empty, iff_false]
      rintro ⟨hab, ⟨rfl, _⟩, ⟨rfl, _⟩⟩; have := σ.size_pos; have := τ.size_pos; omega
    rw [hemp, Finset.sum_empty, add_zero, ite_eq_left rfl, mul_one, irrSeparablePermsOfSize_one,
      Finset.sum_singleton, sepPermWeight_perm1]
  · rw [ite_eq_right (by omega : m + 1 + 1 ≠ 1), mul_zero, zero_add]
    refine sum_antidiagonal_equiv_eq skewSum skewFirstSplitEquiv
      (fun σ τ hq ↦ congrArg Subtype.val (skewFirstSplitEquiv_symm_apply σ τ hq)) size_skewSum
      (sepPermWeight_skewSum p q x y u v)
      (fun _ _ h ↦ (mem_skewIrrSeparablePermsOfSize.mp h).1)
      (fun _ _ h ↦ (mem_separablePermsOfSize.mp h).1)
      (fun _ _ _ hσ _ _ ↦ (mem_skewIrrSeparablePermsOfSize.mp hσ).2.2)
      (fun _ _ hab σ hσ τ hτ ↦ ?_) fun π hπ ↦ ?_
    · have hsep : (σ.skewSum τ).IsSeparablePerm :=
        (isSeparablePerm_skewSum_iff _ _).mpr
          ⟨(mem_skewIrrSeparablePermsOfSize.mp hσ).2.1, (mem_separablePermsOfSize.mp hτ).2⟩
      exact mem_irrSeparablePermsOfSize.mpr
        ⟨by rw [size_skewSum, (mem_skewIrrSeparablePermsOfSize.mp hσ).1,
            (mem_separablePermsOfSize.mp hτ).1, hab],
         hsep, (isSumIrreducible_iff_eq_perm1_or_isSkewReducible_of_isSeparablePerm hsep).mpr
           (Or.inr (isSkewReducible_skewSum _ _))⟩
    · obtain ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
      have hskew : π.IsSkewReducible :=
        (isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep (by omega)).mp hirr
      let s := skewFirstSplitEquiv ⟨π, hskew⟩
      have heq : s.1.1.skewSum s.1.2 = π := skewSum_skewFirstSplitEquiv ⟨π, hskew⟩
      obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_skewSum_iff s.1.1 s.1.2).mp (heq.symm ▸ hsep)
      exact ⟨hskew, mem_skewIrrSeparablePermsOfSize.mpr ⟨rfl, hσsep, s.2⟩,
        mem_separablePermsOfSize.mpr ⟨rfl, hτsep⟩, hsz⟩

end ConvolutionSemiring

section MasterEquationsRing

variable {R : Type*} [CommRing R]

/-- Both factorizations of $S(t,p,q,x,y,u,v) - I(t,p,q,x,y,u,v)$ into products of $I$ and $S$
with $y = 1$ and $u = 1$ respectively. -/
theorem sepGenSeries_sub_irrSepGenSeries_eq (p q x y u v : R) :
    sepGenSeries p q x y u v - irrSepGenSeries p q x y u v =
        PowerSeries.C p * irrSepGenSeries p q x 1 u v * sepGenSeries p q x y 1 v ∧
      sepGenSeries p q x y u v - irrSepGenSeries p q x y u v =
        PowerSeries.C p * irrSepGenSeries p q x y 1 v * sepGenSeries p q x 1 u v := by
  rw [sepGenSeries_sub_irrSepGenSeries]
  exact ⟨redSepGenSeries_eq_irrSepGenSeries_mul p q x y u v,
    (redSepGenSeries_eq_mul_irrSepGenSeries p q x y u v).trans (by ring)⟩

/-- Master functional equation for $I(t, p, q, x, y, u, v)$ in $R⟦X⟧$. -/
theorem irrSepGenSeries_eq (p q x y u v : R) :
    irrSepGenSeries p q x y u v =
      PowerSeries.C (x * y * u * v) * PowerSeries.X +
        PowerSeries.C q *
          (sepGenSeries p q x y u 1 - irrSepGenSeries p q x y u 1 +
            PowerSeries.C (x * y * u) * PowerSeries.X) *
          sepGenSeries p q 1 y u v := by
  rw [sepGenSeries_sub_irrSepGenSeries]; exact irrSepGenSeries_eq_of_redSepGenSeries p q x y u v

/-- Master functional equation for $S(t, p, q, x, y, u, v)$ in $R⟦X⟧$. -/
theorem sepGenSeries_eq (p q x y u v : R) :
    sepGenSeries p q x y u v =
      PowerSeries.C (x * y * u * v) * PowerSeries.X +
        PowerSeries.C p * sepGenSeries p q x 1 u v * irrSepGenSeries p q x y 1 v +
        PowerSeries.C q *
          (sepGenSeries p q x y u 1 - irrSepGenSeries p q x y u 1 +
            PowerSeries.C (x * y * u) * PowerSeries.X) *
          sepGenSeries p q 1 y u v := by
  rw [← irrSepGenSeries_add_redSepGenSeries p q x y u v,
    irrSepGenSeries_eq p q x y u v, redSepGenSeries_eq_mul_irrSepGenSeries p q x y u v]; ring

/-- Seven-variable formal power series functional equation for `mvIrrSepGenSeries R` in
`MvPowerSeries (Fin 7) R`. -/
theorem mvIrrSepGenSeries_eq :
    mvIrrSepGenSeries R =
      MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 * MvPowerSeries.X 6 *
        MvPowerSeries.X 0 +
      MvPowerSeries.X 2 *
        ((MvPowerSeries.finSuccEquiv R 6).symm
            (sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
              (MvPowerSeries.X 3) (MvPowerSeries.X 4) 1) -
          (MvPowerSeries.finSuccEquiv R 6).symm
            (irrSepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
              (MvPowerSeries.X 3) (MvPowerSeries.X 4) 1) +
          MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 * MvPowerSeries.X 0) *
        (MvPowerSeries.finSuccEquiv R 6).symm
          (sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) 1
            (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5)) := by
  apply (MvPowerSeries.finSuccEquiv R 6).injective
  rw [finSuccEquiv_mvIrrSepGenSeries]
  simp only [map_add, map_sub, map_mul, AlgEquiv.apply_symm_apply,
    MvPowerSeries.finSuccEquiv_X_zero]
  have h2 : MvPowerSeries.finSuccEquiv R 6 (MvPowerSeries.X 2) =
      PowerSeries.C (MvPowerSeries.X 1) := MvPowerSeries.finSuccEquiv_X_succ 1
  have h3 : MvPowerSeries.finSuccEquiv R 6 (MvPowerSeries.X 3) =
      PowerSeries.C (MvPowerSeries.X 2) := MvPowerSeries.finSuccEquiv_X_succ 2
  have h4 : MvPowerSeries.finSuccEquiv R 6 (MvPowerSeries.X 4) =
      PowerSeries.C (MvPowerSeries.X 3) := MvPowerSeries.finSuccEquiv_X_succ 3
  have h5 : MvPowerSeries.finSuccEquiv R 6 (MvPowerSeries.X 5) =
      PowerSeries.C (MvPowerSeries.X 4) := MvPowerSeries.finSuccEquiv_X_succ 4
  have h6 : MvPowerSeries.finSuccEquiv R 6 (MvPowerSeries.X 6) =
      PowerSeries.C (MvPowerSeries.X 5) := MvPowerSeries.finSuccEquiv_X_succ 5
  rw [h2, h3, h4, h5, h6, ← map_mul, ← map_mul, ← map_mul]
  exact irrSepGenSeries_eq (R := MvPowerSeries (Fin 6) R)
    (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
    (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5)

/-- Seven-variable formal power series functional equation for `mvSepGenSeries R` in
`MvPowerSeries (Fin 7) R`. -/
theorem mvSepGenSeries_eq :
    mvSepGenSeries R =
      MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 * MvPowerSeries.X 6 *
        MvPowerSeries.X 0 +
      MvPowerSeries.X 1 *
        (MvPowerSeries.finSuccEquiv R 6).symm
          (sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
            1 (MvPowerSeries.X 4) (MvPowerSeries.X 5)) *
        (MvPowerSeries.finSuccEquiv R 6).symm
          (irrSepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
            (MvPowerSeries.X 3) 1 (MvPowerSeries.X 5)) +
      MvPowerSeries.X 2 *
        ((MvPowerSeries.finSuccEquiv R 6).symm
            (sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
              (MvPowerSeries.X 3) (MvPowerSeries.X 4) 1) -
          (MvPowerSeries.finSuccEquiv R 6).symm
            (irrSepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
              (MvPowerSeries.X 3) (MvPowerSeries.X 4) 1) +
          MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 * MvPowerSeries.X 0) *
        (MvPowerSeries.finSuccEquiv R 6).symm
          (sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) 1
            (MvPowerSeries.X 3) (MvPowerSeries.X 4) (MvPowerSeries.X 5)) := by
  have hred : mvRedSepGenSeries R =
      MvPowerSeries.X 1 *
        (MvPowerSeries.finSuccEquiv R 6).symm
          (sepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
            1 (MvPowerSeries.X 4) (MvPowerSeries.X 5)) *
        (MvPowerSeries.finSuccEquiv R 6).symm
          (irrSepGenSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2)
            (MvPowerSeries.X 3) 1 (MvPowerSeries.X 5)) := by
    apply (MvPowerSeries.finSuccEquiv R 6).injective
    rw [finSuccEquiv_mvRedSepGenSeries]; simp only [map_mul, AlgEquiv.apply_symm_apply]
    have h1 : MvPowerSeries.finSuccEquiv R 6 (MvPowerSeries.X 1) =
        PowerSeries.C (MvPowerSeries.X 0) := MvPowerSeries.finSuccEquiv_X_succ 0
    rw [h1]; exact redSepGenSeries_eq_mul_irrSepGenSeries _ _ _ _ _ _
  have hirr := mvIrrSepGenSeries_eq (R := R)
  have hsum := (mvIrrSepGenSeries_add_mvRedSepGenSeries R).symm
  linear_combination hsum + hirr + hred

end MasterEquationsRing

section TransformationTheorem

variable {R : Type*} [CommRing R]

private lemma sum_redSep_eq_sum_irrSep_of_symm {m n : ℕ} {s s' : Fin m → PatternPerm → ℕ}
    {f : PatternPerm → PatternPerm} (hinv : Function.Involutive f)
    (hsz : ∀ π, (f π).size = π.size) (hsep : ∀ π, (f π).IsSeparablePerm ↔ π.IsSeparablePerm)
    (hirr : ∀ π : PatternPerm, π.IsSeparablePerm → 2 ≤ π.size →
      (π.IsSumIrreducible ↔ (f π).IsSumReducible))
    (hn : 2 ≤ n) (hstat : ∀ π i, s' i π = s i (f π)) (z : Fin m → R) :
    ∑ π ∈ redSeparablePermsOfSize n, ∏ i, z i ^ s' i π =
      ∑ σ ∈ irrSeparablePermsOfSize n, ∏ i, z i ^ s i σ := by
  have hRI : ∀ π ∈ redSeparablePermsOfSize n, f π ∈ irrSeparablePermsOfSize n := fun π hπ ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_redSeparablePermsOfSize.mp hπ
    refine mem_irrSeparablePermsOfSize.mpr ⟨(hsz π).trans h1, (hsep π).mpr h2, ?_⟩
    rwa [hirr (f π) ((hsep π).mpr h2) (by rw [hsz, h1]; exact hn), hinv π]
  have hIR : ∀ π ∈ irrSeparablePermsOfSize n, f π ∈ redSeparablePermsOfSize n := fun π hπ ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_irrSeparablePermsOfSize.mp hπ
    exact mem_redSeparablePermsOfSize.mpr ⟨(hsz π).trans h1, (hsep π).mpr h2,
      (hirr π h2 (h1 ▸ hn)).mp h3⟩
  exact Finset.sum_bij (fun π _ ↦ f π) hRI (fun _ _ _ _ h ↦ hinv.injective h)
    (fun σ hσ ↦ ⟨f σ, hIR σ hσ, hinv σ⟩) fun π _ ↦
      Finset.prod_congr rfl fun i _ ↦ by rw [hstat π i]

/-- General reversal/complement transformation from sum-irreducible to sum-reducible separable
generating series without normalization assumptions on `perm1`. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_eq_general {m : ℕ}
    {s s' : Fin m → PatternPerm → ℕ}
    (h : (∀ π i, s' i π = s i π.reverse) ∨ (∀ π i, s' i π = s i π.complement))
    (z : Fin m → R) :
    statTupleGenSeries redSeparablePermsOfSize s' z =
      statTupleGenSeries irrSeparablePermsOfSize s z -
        PowerSeries.C (∏ i, z i ^ s i perm1) * PowerSeries.X := by
  ext n
  rw [coeff_statTupleGenSeries, map_sub, coeff_statTupleGenSeries, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases n with _ | _ | k
  · simp [redSeparablePermsOfSize_def, irrSeparablePermsOfSize_def]
  · simp
  · rw [ite_eq_right (by omega : k + 1 + 1 ≠ 1), mul_zero, sub_zero]
    rcases h with hrev | hcomp
    · exact sum_redSep_eq_sum_irrSep_of_symm reverse_reverse size_reverse
        isSeparablePerm_reverse_iff
        (fun _ ↦ isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm) (by omega) hrev z
    · exact sum_redSep_eq_sum_irrSep_of_symm complement_complement size_complement
        isSeparablePerm_complement_iff
        (fun _ ↦ isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm)
        (by omega) hcomp z

/-- General reversal/complement transformation from sum-reducible to sum-irreducible separable
generating series without normalization assumptions on `perm1`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_eq_general {m : ℕ}
    {s s' : Fin m → PatternPerm → ℕ}
    (h : (∀ π i, s' i π = s i π.reverse) ∨ (∀ π i, s' i π = s i π.complement))
    (z : Fin m → R) :
    statTupleGenSeries irrSeparablePermsOfSize s' z =
      statTupleGenSeries redSeparablePermsOfSize s z +
        PowerSeries.C (∏ i, z i ^ s i perm1) * PowerSeries.X := by
  have hsymm : (∀ π i, s i π = s' i π.reverse) ∨ (∀ π i, s i π = s' i π.complement) :=
    h.imp (fun hr π i ↦ by rw [hr π.reverse i, reverse_reverse])
      (fun hc π i ↦ by rw [hc π.complement i, complement_complement])
  have hp1 : (∏ i, z i ^ s' i perm1) = ∏ i, z i ^ s i perm1 :=
    Finset.prod_congr rfl fun i _ ↦ by
      rcases h with hr | hc <;> [rw [hr perm1 i, reverse_perm1]; rw [hc perm1 i, complement_perm1]]
  have hred := statTupleGenSeries_redSeparablePermsOfSize_eq_general hsymm z
  rw [hp1] at hred; exact eq_add_of_sub_eq hred.symm

/-- Reversal/complement transformation for sum-reducible separable generating series when
`∀ i, s i perm1 = 1`: $R_{s'}(t, z) = I_s(t, z) - (z_1 \cdots z_m)\,t$. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_eq {m : ℕ} {s s' : Fin m → PatternPerm → ℕ}
    (h : (∀ π i, s' i π = s i π.reverse) ∨ (∀ π i, s' i π = s i π.complement))
    (hs1 : ∀ i, s i perm1 = 1) (z : Fin m → R) :
    statTupleGenSeries redSeparablePermsOfSize s' z =
      statTupleGenSeries irrSeparablePermsOfSize s z -
        PowerSeries.C (∏ i, z i) * PowerSeries.X := by
  simpa [hs1] using statTupleGenSeries_redSeparablePermsOfSize_eq_general h z

/-- Reversal/complement transformation for sum-irreducible separable generating series when
`∀ i, s i perm1 = 1`: $I_{s'}(t, z) = R_s(t, z) + (z_1 \cdots z_m)\,t$. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_eq {m : ℕ} {s s' : Fin m → PatternPerm → ℕ}
    (h : (∀ π i, s' i π = s i π.reverse) ∨ (∀ π i, s' i π = s i π.complement))
    (hs1 : ∀ i, s i perm1 = 1) (z : Fin m → R) :
    statTupleGenSeries irrSeparablePermsOfSize s' z =
      statTupleGenSeries redSeparablePermsOfSize s z +
        PowerSeries.C (∏ i, z i) * PowerSeries.X := by
  simpa [hs1] using statTupleGenSeries_irrSeparablePermsOfSize_eq_general h z

private lemma apply_perm1_eq_one_of_mem_recordStats {st : PatternPerm → ℕ}
    (hst : st ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) : st perm1 = 1 := by
  rcases hst with rfl | rfl | rfl | rfl <;> simp

/-- Reversal/complement transformation for sum-reducible separable generating series of any tuple
of classical record statistics `s i ∈ {lmax, rmax, lmin, rmin}`. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats {m : ℕ}
    {s s' : Fin m → PatternPerm → ℕ}
    (h : (∀ π i, s' i π = s i π.reverse) ∨ (∀ π i, s' i π = s i π.complement))
    (hs : ∀ i, s i ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) (z : Fin m → R) :
    statTupleGenSeries redSeparablePermsOfSize s' z =
      statTupleGenSeries irrSeparablePermsOfSize s z -
        PowerSeries.C (∏ i, z i) * PowerSeries.X :=
  statTupleGenSeries_redSeparablePermsOfSize_eq h
    (fun i ↦ apply_perm1_eq_one_of_mem_recordStats (hs i)) z

/-- Reversal/complement transformation for sum-irreducible separable generating series of any
tuple of classical record statistics `s i ∈ {lmax, rmax, lmin, rmin}`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats {m : ℕ}
    {s s' : Fin m → PatternPerm → ℕ}
    (h : (∀ π i, s' i π = s i π.reverse) ∨ (∀ π i, s' i π = s i π.complement))
    (hs : ∀ i, s i ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) (z : Fin m → R) :
    statTupleGenSeries irrSeparablePermsOfSize s' z =
      statTupleGenSeries redSeparablePermsOfSize s z +
        PowerSeries.C (∏ i, z i) * PowerSeries.X :=
  statTupleGenSeries_irrSeparablePermsOfSize_eq h
    (fun i ↦ apply_perm1_eq_one_of_mem_recordStats (hs i)) z

end TransformationTheorem

/-! ### 5. Joint ascent-descent algebraic equations and Schröder series -/

section AscDesSemiring

variable {R : Type*} [CommSemiring R]

/-- Joint ascent-descent generating series $S(t, p, q) := S(t, p, q, 1, 1, 1, 1) \in R⟦X⟧$ on
separable permutations. -/
noncomputable def sepAscDesSeries (p q : R) : PowerSeries R := sepGenSeries p q 1 1 1 1
theorem sepAscDesSeries_def (p q : R) : sepAscDesSeries p q = sepGenSeries p q 1 1 1 1 := rfl

/-- Joint ascent-descent generating series $I(t, p, q) := I(t, p, q, 1, 1, 1, 1) \in R⟦X⟧$ on
sum-irreducible separable permutations. -/
noncomputable def irrSepAscDesSeries (p q : R) : PowerSeries R := irrSepGenSeries p q 1 1 1 1
theorem irrSepAscDesSeries_def (p q : R) :
    irrSepAscDesSeries p q = irrSepGenSeries p q 1 1 1 1 := rfl

@[simp, grind =] theorem coeff_sepAscDesSeries (p q : R) (n : ℕ) :
    PowerSeries.coeff n (sepAscDesSeries p q) =
      ∑ π ∈ separablePermsOfSize n, p ^ π.asc * q ^ π.des := by
  simp [sepAscDesSeries_def, sepPermWeight_def]
@[simp, grind =] theorem coeff_irrSepAscDesSeries (p q : R) (n : ℕ) :
    PowerSeries.coeff n (irrSepAscDesSeries p q) =
      ∑ π ∈ irrSeparablePermsOfSize n, p ^ π.asc * q ^ π.des := by
  simp [irrSepAscDesSeries_def, sepPermWeight_def]
@[simp, grind =] theorem constantCoeff_sepAscDesSeries (p q : R) :
    PowerSeries.constantCoeff (sepAscDesSeries p q) = 0 := constantCoeff_sepGenSeries p q 1 1 1 1
@[simp, grind =] theorem constantCoeff_irrSepAscDesSeries (p q : R) :
    PowerSeries.constantCoeff (irrSepAscDesSeries p q) = 0 :=
  constantCoeff_irrSepGenSeries p q 1 1 1 1

end AscDesSemiring

section AscDesRing

variable {R : Type*} [CommRing R]

private lemma one_add_C_mul_sepAscDesSeries_mul_irrSepAscDesSeries (p q : R) :
    (1 + PowerSeries.C q * sepAscDesSeries p q) * irrSepAscDesSeries p q =
      PowerSeries.X + PowerSeries.C q * (PowerSeries.X + sepAscDesSeries p q) *
        sepAscDesSeries p q := by
  have hI := irrSepGenSeries_eq p q 1 1 1 1
  simp only [mul_one, map_one, one_mul, ← sepAscDesSeries_def, ← irrSepAscDesSeries_def] at hI
  linear_combination hI

/-- Cubic algebraic functional equation for the joint ascent-descent generating series
$S(t, p, q)$ of separable permutations over any commutative ring `R`:
$p q S^3 + p q X S^2 + ((p + q) X - 1) S + X = 0$. -/
theorem sepAscDesSeries_cubic_eq (p q : R) :
    PowerSeries.C (p * q) * sepAscDesSeries p q ^ 3 +
      PowerSeries.C (p * q) * PowerSeries.X * sepAscDesSeries p q ^ 2 +
      (PowerSeries.C (p + q) * PowerSeries.X - 1) * sepAscDesSeries p q +
      PowerSeries.X = 0 := by
  have h10 := (sepGenSeries_sub_irrSepGenSeries_eq p q 1 1 1 1).1
  simp only [← sepAscDesSeries_def, ← irrSepAscDesSeries_def] at h10
  have hI := one_add_C_mul_sepAscDesSeries_mul_irrSepAscDesSeries p q
  rw [map_mul, map_add]
  linear_combination
    -(1 + PowerSeries.C p * sepAscDesSeries p q) * hI -
    (1 + PowerSeries.C q * sepAscDesSeries p q) * h10

/-- Rational expression for $I(t, p, q)$ in terms of $S(t, p, q)$ over any commutative ring `R`
via `PowerSeries.invOfUnit`. -/
theorem irrSepAscDesSeries_eq_mul_invOfUnit (p q : R) :
    irrSepAscDesSeries p q =
      (PowerSeries.X + PowerSeries.C q * (PowerSeries.X + sepAscDesSeries p q) *
        sepAscDesSeries p q) *
        PowerSeries.invOfUnit (1 + PowerSeries.C q * sepAscDesSeries p q) 1 := by
  have hunit : (1 + PowerSeries.C q * sepAscDesSeries p q) *
      PowerSeries.invOfUnit (1 + PowerSeries.C q * sepAscDesSeries p q) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc
    irrSepAscDesSeries p q
      = irrSepAscDesSeries p q * ((1 + PowerSeries.C q * sepAscDesSeries p q) *
          PowerSeries.invOfUnit (1 + PowerSeries.C q * sepAscDesSeries p q) 1) := by
        rw [hunit, mul_one]
    _ = ((1 + PowerSeries.C q * sepAscDesSeries p q) * irrSepAscDesSeries p q) *
          PowerSeries.invOfUnit (1 + PowerSeries.C q * sepAscDesSeries p q) 1 := by ring
    _ = (PowerSeries.X + PowerSeries.C q * (PowerSeries.X + sepAscDesSeries p q) *
          sepAscDesSeries p q) *
          PowerSeries.invOfUnit (1 + PowerSeries.C q * sepAscDesSeries p q) 1 := by
        rw [one_add_C_mul_sepAscDesSeries_mul_irrSepAscDesSeries]

/-- Fu–Lin–Zeng cubic equation ($p = 1$) for the descent generating series of separable
permutations: $q S^3 + q X S^2 + ((1 + q) X - 1) S + X = 0$. -/
theorem sepAscDesSeries_one_left_cubic_eq (q : R) :
    PowerSeries.C q * sepAscDesSeries 1 q ^ 3 +
      PowerSeries.C q * PowerSeries.X * sepAscDesSeries 1 q ^ 2 +
      (PowerSeries.C (1 + q) * PowerSeries.X - 1) * sepAscDesSeries 1 q +
      PowerSeries.X = 0 := by
  simpa only [one_mul] using sepAscDesSeries_cubic_eq 1 q

end AscDesRing

section AscDesField

variable {K : Type*} [Field K]

/-- Over a field `K`, $1 + q S(t, p, q)$ has nonzero constant term (`= 1`), so its formal power
series inverse is genuine. -/
theorem constantCoeff_one_add_C_mul_sepAscDesSeries_ne_zero (p q : K) :
    PowerSeries.constantCoeff (1 + PowerSeries.C q * sepAscDesSeries p q) ≠ 0 := by simp

/-- Rational expression $I(t, p, q) = (X + q (X + S) S) (1 + q S)^{-1}$ over a field `K`. -/
theorem irrSepAscDesSeries_eq_mul_inv (p q : K) :
    irrSepAscDesSeries p q =
      (PowerSeries.X + PowerSeries.C q * (PowerSeries.X + sepAscDesSeries p q) *
        sepAscDesSeries p q) *
        (1 + PowerSeries.C q * sepAscDesSeries p q)⁻¹ := by
  rw [irrSepAscDesSeries_eq_mul_invOfUnit p q,
    PowerSeries.invOfUnit_eq' (1 + PowerSeries.C q * sepAscDesSeries p q) 1 (by simp)]

end AscDesField

section UnrefinedSchroder

/-- Unrefined separable permutation generating series over `ℚ`: setting all six statistic weights
to `1` yields $X$ times `Nat.largeSchroderSeries`. -/
theorem sepGenSeries_ones_eq_X_mul_largeSchroderSeries :
    sepGenSeries (1 : ℚ) 1 1 1 1 1 = PowerSeries.X * Nat.largeSchroderSeries := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_sepGenSeries, PowerSeries.coeff_succ_X_mul, Nat.coeff_largeSchroderSeries,
      ← card_separablePermsOfSize m]
    simp

/-- Unrefined sum-irreducible separable permutation generating series over `ℚ`:
$I(t) = t + \frac{1}{2}(S(t) - t)$. -/
theorem irrSepGenSeries_ones_eq :
    irrSepGenSeries (1 : ℚ) 1 1 1 1 1 =
      PowerSeries.X + PowerSeries.C (1 / 2 : ℚ) *
        (sepGenSeries (1 : ℚ) 1 1 1 1 1 - PowerSeries.X) := by
  ext n
  rcases n with _ | _ | m
  · simp [irrSeparablePermsOfSize_def]
  · simp
  · have h2 : 2 * (irrSeparablePermsOfSize (m + 2)).card =
        (separablePermsOfSize (m + 2)).card := by
      have hsum := card_irr_add_card_red_eq_card_separablePermsOfSize (m + 2)
      have heq :=
        card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize (by omega : 2 ≤ m + 2)
      omega
    have hq : ((separablePermsOfSize (m + 1 + 1)).card : ℚ) =
        2 * ((irrSeparablePermsOfSize (m + 1 + 1)).card : ℚ) := by exact_mod_cast h2.symm
    rw [coeff_irrSepGenSeries, map_add, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_X,
      ite_eq_right (by omega : m + 1 + 1 ≠ 1), coeff_sepGenSeries]
    simp only [sepPermWeight_ones, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add, sub_zero, hq]
    ring

/-- Discriminant identity $(1 - X - 2 S(X))^2 = 1 - 6 X + X^2$. -/
theorem sepGenSeries_ones_discriminant_eq :
    (1 - PowerSeries.X - 2 * sepGenSeries (1 : ℚ) 1 1 1 1 1) ^ 2 =
      1 - 6 * PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [sepGenSeries_ones_eq_X_mul_largeSchroderSeries, ← mul_assoc]
  exact Nat.largeSchroderSeries_discriminant_eq

/-- Discriminant identity $(1 + X - 4 I(X))^2 = 1 - 6 X + X^2$. -/
theorem irrSepGenSeries_ones_discriminant_eq :
    (1 + PowerSeries.X - 4 * irrSepGenSeries (1 : ℚ) 1 1 1 1 1) ^ 2 =
      1 - 6 * PowerSeries.X + PowerSeries.X ^ 2 := by
  have hI := irrSepGenSeries_ones_eq
  have hC : PowerSeries.C (1 / 2 : ℚ) * 4 = (2 : PowerSeries ℚ) := by
    rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat PowerSeries.C 4).symm,
      show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul]
    norm_num
  have hlin : 1 + PowerSeries.X - 4 * irrSepGenSeries (1 : ℚ) 1 1 1 1 1 =
      1 - PowerSeries.X - 2 * sepGenSeries (1 : ℚ) 1 1 1 1 1 := by
    linear_combination -4 * hI - (sepGenSeries (1 : ℚ) 1 1 1 1 1 - PowerSeries.X) * hC
  rw [hlin]
  exact sepGenSeries_ones_discriminant_eq

end UnrefinedSchroder

end Papers.arxiv_2404_18517

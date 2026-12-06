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

/-!
# Joint Distributions of Three and Four Extrema Statistics on Separable Permutations

Formalization under standard Lean axioms of the joint generating series for ordered triples and
for the full quadruple of classical record statistics (`lmax`, `rmax`, `lmin`, `rmin`) on
separable, sum-irreducible separable, and sum-reducible separable permutations from Sections 1.3
and 2.5–2.6 of Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang, *Distributions of statistics on
separable permutations* (`arXiv:2404.18517v1`).

## Main declarations

- **Auxiliary rational series**: `sepTripleAuxE`, `sepTripleAuxA`, `constantCoeff_sepTripleAuxE`,
  `constantCoeff_sepTripleAuxA`, `sepTripleAuxE_swap`, `sepTripleAuxE_eq_field`,
  `sepTripleAuxA_eq_field`.
- **Three-statistic functional system and explicit distributions**:
  `sepTripleLmaxRmaxLmin_functional_eq`, `irrTripleLmaxRmaxLmin_functional_eq`,
  `sepTripleLmaxRmaxLmin_eq_mul_add_irr`, `irrTripleLmaxRmaxLmin_eq_mul_invOfUnit`,
  `irrTripleLmaxRmaxLmin_eq_mul_inv`, `sepTripleLmaxRmaxLmin_system_iff`,
  `statTupleGenSeries_separablePermsOfSize_triple_eq`,
  `statTupleGenSeries_separablePermsOfSize_triple_eq_field`,
  `statTupleGenSeries_redSeparablePermsOfSize_triple_lmin_eq`,
  `statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq`,
  `statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq_field`,
  `statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_eq`,
  `statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq`,
  `statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq_field`.
- **Four-statistic joint generating series and explicit formulas**: `sepFourRecordSeries`,
  `irrFourRecordSeries`, `redFourRecordSeries`, `sepFourRecordSeries_functional_eq`,
  `irrFourRecordSeries_functional_eq`, `sepFourRecordSeries_eq_irr_add_mul`,
  `irrFourRecordSeries_eq`, `redFourRecordSeries_eq`, `redFourRecordSeries_eq_swap`,
  `sepFourRecordSeries_eq`, `sepFourRecordSeries_eq_swap`, `sepFourRecordSeries_eq_closed`,
  `sepFourRecordSeries_eq_field`.
- **Initial power-series expansions and discrepancy witnesses**:
  `sepTripleLmaxRmaxLmin_coeff_one`..`sepTripleLmaxRmaxLmin_coeff_four`,
  `irrTripleLmaxRmaxLmin_coeff_one`..`irrTripleLmaxRmaxLmin_coeff_four`,
  `sepFourRecordSeries_coeff_one`..`sepFourRecordSeries_coeff_four`,
  `irrFourRecordSeries_coeff_one`..`irrFourRecordSeries_coeff_four`,
  `fourRecord_unadjusted_reducible_discrepancy`, `fourRecord_unadjusted_total_discrepancy`.

## Source correspondence

`arXiv:2404.18517v1`, Sections 1.3 and 2.5–2.6 (see `README.md` for formalization notes):
- Section 1.3 (auxiliary functions `E(t, z₁, z₂, z₃)` and `A(z₂, z₃)`): `sepTripleAuxE`,
  `sepTripleAuxA`, `sepTripleAuxE_swap`, `sepTripleAuxE_eq_field`, `sepTripleAuxA_eq_field`.
- Section 2.5 (three-statistic functional system): `sepTripleLmaxRmaxLmin_functional_eq`,
  `irrTripleLmaxRmaxLmin_functional_eq`, `sepTripleLmaxRmaxLmin_eq_mul_add_irr`,
  `irrTripleLmaxRmaxLmin_eq_mul_invOfUnit`, `irrTripleLmaxRmaxLmin_eq_mul_inv`,
  `sepTripleLmaxRmaxLmin_system_iff`.
- Theorem 8 (plus Section 2.5 initial terms, lines 534–545):
  `statTupleGenSeries_separablePermsOfSize_triple_eq`,
  `statTupleGenSeries_separablePermsOfSize_triple_eq_field`,
  `statTupleGenSeries_redSeparablePermsOfSize_triple_lmin_eq`,
  `statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq`,
  `statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq_field`,
  `statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_eq`,
  `statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq`,
  `statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq_field`,
  `sepTripleLmaxRmaxLmin_coeff_one`..`sepTripleLmaxRmaxLmin_coeff_four`,
  `irrTripleLmaxRmaxLmin_coeff_one`..`irrTripleLmaxRmaxLmin_coeff_four`.
- Theorem 9 & Section 2.6 (plus initial terms, lines 569–584):
  `sepFourRecordSeries_functional_eq`, `irrFourRecordSeries_functional_eq`,
  `sepFourRecordSeries_eq_irr_add_mul`, `irrFourRecordSeries_eq`, `redFourRecordSeries_eq`,
  `redFourRecordSeries_eq_swap`, `sepFourRecordSeries_eq`, `sepFourRecordSeries_eq_swap`,
  `sepFourRecordSeries_eq_closed`, `sepFourRecordSeries_eq_field`,
  `sepFourRecordSeries_coeff_one`..`sepFourRecordSeries_coeff_four`,
  `irrFourRecordSeries_coeff_one`..`irrFourRecordSeries_coeff_four`.
-/

@[expose] public section

open PatternPerm

namespace Papers.arxiv_2404_18517

/-! ### 1. Auxiliary series $E(t, z_1, z_2, z_3)$ and $A(z_2, z_3)$ -/

section TripleAuxRing
variable {R : Type*} [CommRing R]

/-- Auxiliary formal power series $E(t, z_1, z_2, z_3) \in R⟦X⟧$ defined by
$z_1 z_2 z_3 X + (S(z_1)+1)(S(z_2)+1)(S(z_3)+1) z_1^2 z_2 z_3 X^2
((1 - S(z_1) S(z_3))(1 - S(z_1) S(z_2)))^{-1}$, where $S(z) = S(t, 1, 1, 1, z, 1, 1)$. -/
noncomputable def sepTripleAuxE (z₁ z₂ z₃ : R) : PowerSeries R :=
  PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
    (sepGenSeries 1 1 1 z₁ 1 1 + 1) * (sepGenSeries 1 1 1 z₂ 1 1 + 1) *
      (sepGenSeries 1 1 1 z₃ 1 1 + 1) * PowerSeries.C (z₁ ^ 2 * z₂ * z₃) * PowerSeries.X ^ 2 *
      PowerSeries.invOfUnit ((1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₃ 1 1) *
        (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₂ 1 1)) 1
theorem sepTripleAuxE_def (z₁ z₂ z₃ : R) : sepTripleAuxE z₁ z₂ z₃ =
    PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
      (sepGenSeries 1 1 1 z₁ 1 1 + 1) * (sepGenSeries 1 1 1 z₂ 1 1 + 1) *
        (sepGenSeries 1 1 1 z₃ 1 1 + 1) * PowerSeries.C (z₁ ^ 2 * z₂ * z₃) * PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit ((1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₃ 1 1) *
          (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₂ 1 1)) 1 := rfl

/-- Auxiliary formal power series $A(z_2, z_3) \in R⟦X⟧$ defined by
$S(z_2)\,(z_3 X + S(z_3)^2 (S(z_3) + 1)^{-1})$, where $S(z) = S(t, 1, 1, 1, z, 1, 1)$. -/
noncomputable def sepTripleAuxA (z₂ z₃ : R) : PowerSeries R :=
  sepGenSeries 1 1 1 z₂ 1 1 * (PowerSeries.C z₃ * PowerSeries.X +
    sepGenSeries 1 1 1 z₃ 1 1 ^ 2 * PowerSeries.invOfUnit (sepGenSeries 1 1 1 z₃ 1 1 + 1) 1)
theorem sepTripleAuxA_def (z₂ z₃ : R) : sepTripleAuxA z₂ z₃ =
    sepGenSeries 1 1 1 z₂ 1 1 * (PowerSeries.C z₃ * PowerSeries.X +
      sepGenSeries 1 1 1 z₃ 1 1 ^ 2 *
        PowerSeries.invOfUnit (sepGenSeries 1 1 1 z₃ 1 1 + 1) 1) := rfl

@[simp, grind =] theorem constantCoeff_sepTripleAuxE (z₁ z₂ z₃ : R) :
    PowerSeries.constantCoeff (sepTripleAuxE z₁ z₂ z₃) = 0 := by simp [sepTripleAuxE_def]
@[simp, grind =] theorem constantCoeff_sepTripleAuxA (z₂ z₃ : R) :
    PowerSeries.constantCoeff (sepTripleAuxA z₂ z₃) = 0 := by simp [sepTripleAuxA_def]

/-- Symmetry $E(t, z_1, z_2, z_3) = E(t, z_1, z_3, z_2)$ in the second and third parameters. -/
theorem sepTripleAuxE_swap (z₁ z₂ z₃ : R) : sepTripleAuxE z₁ z₂ z₃ = sepTripleAuxE z₁ z₃ z₂ := by
  rw [sepTripleAuxE_def, sepTripleAuxE_def]
  have h1 : z₁ * z₂ * z₃ = z₁ * z₃ * z₂ := by ring
  have h2 : z₁ ^ 2 * z₂ * z₃ = z₁ ^ 2 * z₃ * z₂ := by ring
  have h3 : (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₃ 1 1) *
      (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₂ 1 1) =
    (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₂ 1 1) *
      (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₃ 1 1) := by ring
  rw [h1, h2, h3]; ring
end TripleAuxRing

section TripleAuxField
variable {K : Type*} [Field K]

/-- Over `K`, $(1 - S(z_1) S(z_3))(1 - S(z_1) S(z_2))$ has nonzero constant coefficient. -/
theorem sepTripleAuxE_den_constantCoeff_ne_zero (z₁ z₂ z₃ : K) :
    PowerSeries.constantCoeff ((1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₃ 1 1) *
      (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₂ 1 1)) ≠ 0 := by simp

/-- Over `K`, $S(z_3) + 1$ has nonzero constant coefficient. -/
theorem sepTripleAuxA_den_constantCoeff_ne_zero (z₃ : K) :
    PowerSeries.constantCoeff (sepGenSeries 1 1 1 z₃ 1 1 + 1) ≠ 0 := by simp

/-- Over `K`, $1 - A(z_2, z_3) - z_2 z_3 X$ has nonzero constant coefficient. -/
theorem sepTriple_den_constantCoeff_ne_zero (z₂ z₃ : K) :
    PowerSeries.constantCoeff
      (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X) ≠ 0 := by simp

/-- Field-inverse representation of `sepTripleAuxE` in $K⟦X⟧$. -/
@[simp] theorem sepTripleAuxE_eq_field (z₁ z₂ z₃ : K) : sepTripleAuxE z₁ z₂ z₃ =
    PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
      (sepGenSeries 1 1 1 z₁ 1 1 + 1) * (sepGenSeries 1 1 1 z₂ 1 1 + 1) *
        (sepGenSeries 1 1 1 z₃ 1 1 + 1) * PowerSeries.C (z₁ ^ 2 * z₂ * z₃) *
        PowerSeries.X ^ 2 * ((1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₃ 1 1) *
          (1 - sepGenSeries 1 1 1 z₁ 1 1 * sepGenSeries 1 1 1 z₂ 1 1))⁻¹ := by
  rw [sepTripleAuxE_def, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Field-inverse representation of `sepTripleAuxA` in $K⟦X⟧$. -/
@[simp] theorem sepTripleAuxA_eq_field (z₂ z₃ : K) : sepTripleAuxA z₂ z₃ =
    sepGenSeries 1 1 1 z₂ 1 1 * (PowerSeries.C z₃ * PowerSeries.X +
      sepGenSeries 1 1 1 z₃ 1 1 ^ 2 * (sepGenSeries 1 1 1 z₃ 1 1 + 1)⁻¹) := by
  rw [sepTripleAuxA_def, PowerSeries.invOfUnit_eq' _ 1 (by simp)]
end TripleAuxField

/-! ### 2. Statistic-tuple bridges and lower-order rational specializations -/

section TripleBridges
variable {R : Type*} [CommSemiring R]

private lemma statTupleGenSeries_eq_mk_weight {k : ℕ} (F : ℕ → Finset PatternPerm)
    (s : Fin k → PatternPerm → ℕ) (z : Fin k → R) (p q x y u v : R)
    (hw : ∀ π : PatternPerm, (∏ i, z i ^ s i π) = sepPermWeight p q x y u v π) :
    statTupleGenSeries F s z = PowerSeries.mk fun n ↦ ∑ π ∈ F n, sepPermWeight p q x y u v π := by
  ext n; rw [coeff_statTupleGenSeries, PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun π _ ↦ hw π

private lemma prod_triple_lmax_rmax_lmin (x y u : R) (π : PatternPerm) :
    (∏ i : Fin 3, (![x, y, u] i) ^ (![lmax, rmax, lmin] i π)) = sepPermWeight 1 1 x y u 1 π := by
  rw [Fin.prod_univ_three, sepPermWeight_def]; simp [mul_assoc]

/-- `statTupleGenSeries` for `(lmax, rmax, lmin)` on `separablePermsOfSize`. -/
theorem statTupleGenSeries_separablePermsOfSize_triple_lmax_rmax_lmin (x y u : R) :
    statTupleGenSeries separablePermsOfSize ![lmax, rmax, lmin] ![x, y, u] =
      sepGenSeries 1 1 x y u 1 :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ (prod_triple_lmax_rmax_lmin x y u)

/-- `statTupleGenSeries` for `(lmax, rmax, lmin)` on `irrSeparablePermsOfSize`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_rmax_lmin (x y u : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax, rmax, lmin] ![x, y, u] =
      irrSepGenSeries 1 1 x y u 1 :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ (prod_triple_lmax_rmax_lmin x y u)

/-- `statTupleGenSeries` for `(lmax, rmax, lmin)` on `redSeparablePermsOfSize`. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_rmax_lmin (x y u : R) :
    statTupleGenSeries redSeparablePermsOfSize ![lmax, rmax, lmin] ![x, y, u] =
      redSepGenSeries 1 1 x y u 1 :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ (prod_triple_lmax_rmax_lmin x y u)

/-- `statTupleGenSeries` for `(lmin, rmin, lmax)` at `(u, v, x)` on `separablePermsOfSize`. -/
theorem statTupleGenSeries_separablePermsOfSize_triple_lmin_rmin_lmax (u v x : R) :
    statTupleGenSeries separablePermsOfSize ![lmin, rmin, lmax] ![u, v, x] =
      sepGenSeries 1 1 x 1 u v :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun π ↦ by
    rw [Fin.prod_univ_three, sepPermWeight_def]; simp; ring

/-- `statTupleGenSeries` for `(rmin, rmax, lmin)` at `(v, y, u)` on `separablePermsOfSize`. -/
theorem statTupleGenSeries_separablePermsOfSize_triple_rmin_rmax_lmin (v y u : R) :
    statTupleGenSeries separablePermsOfSize ![rmin, rmax, lmin] ![v, y, u] =
      sepGenSeries 1 1 1 y u v :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun π ↦ by
    rw [Fin.prod_univ_three, sepPermWeight_def]; simp; ring

/-- `statTupleGenSeries` for `(rmax, rmin, lmax)` at `(y, v, x)` on `irrSeparablePermsOfSize`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_triple_rmax_rmin_lmax (y v x : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![rmax, rmin, lmax] ![y, v, x] =
      irrSepGenSeries 1 1 x y 1 v :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun π ↦ by
    rw [Fin.prod_univ_three, sepPermWeight_def]; simp; ring
end TripleBridges

section PrivateLowerExtrema
variable {R : Type*} [CommRing R]

private lemma sepGenSeries_lmax_eq_rmax (z : R) :
    sepGenSeries 1 1 z 1 1 1 = sepGenSeries 1 1 1 z 1 1 := by
  have h1 : statTupleGenSeries separablePermsOfSize ![lmax] ![z] = sepGenSeries 1 1 z 1 1 1 :=
    statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun _ ↦ by
      rw [Fin.prod_univ_one, sepPermWeight_def]; simp
  have h2 : statTupleGenSeries separablePermsOfSize ![rmax] ![z] = sepGenSeries 1 1 1 z 1 1 :=
    statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun _ ↦ by
      rw [Fin.prod_univ_one, sepPermWeight_def]; simp
  rw [← h1, ← h2]
  exact statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_singleton_record (by simp) (by simp)) ![z]

private lemma sepGenSeries_lmin_eq_rmax (z : R) :
    sepGenSeries 1 1 1 1 z 1 = sepGenSeries 1 1 1 z 1 1 := by
  have h1 : statTupleGenSeries separablePermsOfSize ![lmin] ![z] = sepGenSeries 1 1 1 1 z 1 :=
    statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun _ ↦ by
      rw [Fin.prod_univ_one, sepPermWeight_def]; simp
  have h2 : statTupleGenSeries separablePermsOfSize ![rmax] ![z] = sepGenSeries 1 1 1 z 1 1 :=
    statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun _ ↦ by
      rw [Fin.prod_univ_one, sepPermWeight_def]; simp
  rw [← h1, ← h2]
  exact statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_singleton_record (by simp) (by simp)) ![z]

private lemma sepGenSeries_lmax_lmin_eq_lmax_rmax (x u : R) :
    sepGenSeries 1 1 x 1 u 1 = sepGenSeries 1 1 u x 1 1 := by
  have h1 : statTupleGenSeries separablePermsOfSize ![lmin, lmax] ![u, x] =
      sepGenSeries 1 1 x 1 u 1 :=
    statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun _ ↦ by
      rw [Fin.prod_univ_two, sepPermWeight_def]; simp; ring
  have h2 : statTupleGenSeries separablePermsOfSize ![lmax, rmax] ![u, x] =
      sepGenSeries 1 1 u x 1 1 :=
    statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ fun _ ↦ by
      rw [Fin.prod_univ_two, sepPermWeight_def]; simp
  rw [← h1, ← h2]
  exact statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_pair_set2 (by simp) (by simp)) ![u, x]

private lemma irrSepGenSeries_lmin_eq (u : R) : irrSepGenSeries 1 1 1 1 u 1 =
    PowerSeries.C u * PowerSeries.X +
      sepGenSeries 1 1 1 u 1 1 ^ 2 * PowerSeries.invOfUnit (sepGenSeries 1 1 1 u 1 1 + 1) 1 := by
  have hI := irrSepGenSeries_eq 1 1 1 1 u 1
  simp only [one_mul, mul_one, map_one, sepGenSeries_lmin_eq_rmax] at hI
  have hunit : (sepGenSeries 1 1 1 u 1 1 + 1) *
      PowerSeries.invOfUnit (sepGenSeries 1 1 1 u 1 1 + 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  linear_combination hI * PowerSeries.invOfUnit (sepGenSeries 1 1 1 u 1 1 + 1) 1 -
    (irrSepGenSeries 1 1 1 1 u 1 - PowerSeries.C u * PowerSeries.X) * hunit

private lemma sepGenSeries_rmax_lmin_den_mul (y u : R) :
    (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1 =
      sepTripleAuxA y u + PowerSeries.C (y * u) * PowerSeries.X := by
  have hsub := (sepGenSeries_sub_irrSepGenSeries_eq 1 1 1 y u 1).1
  simp only [map_one, one_mul, irrSepGenSeries_lmin_eq] at hsub
  have hA : sepGenSeries 1 1 1 y u 1 - irrSepGenSeries 1 1 1 y u 1 = sepTripleAuxA y u := by
    rw [sepTripleAuxA_def]; linear_combination hsub
  have hI := irrSepGenSeries_eq 1 1 1 y u 1
  simp only [one_mul, mul_one, map_one] at hI
  linear_combination hI + (1 + sepGenSeries 1 1 1 y u 1) * hA

private lemma sepGenSeries_rmax_lmin_eq (y u : R) : sepGenSeries 1 1 1 y u 1 =
    (sepTripleAuxA y u + PowerSeries.C (y * u) * PowerSeries.X) *
      PowerSeries.invOfUnit (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X) 1 := by
  set D := 1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X
  have hunit : D * PowerSeries.invOfUnit D 1 = 1 := PowerSeries.mul_invOfUnit D 1 (by simp [D])
  linear_combination sepGenSeries_rmax_lmin_den_mul y u * PowerSeries.invOfUnit D 1 -
    sepGenSeries 1 1 1 y u 1 * hunit

private lemma irrSepGenSeries_lmax_rmax_den_mul (x y : R) :
    (1 - sepGenSeries 1 1 1 x 1 1 * sepGenSeries 1 1 1 y 1 1) * irrSepGenSeries 1 1 x y 1 1 =
      (sepGenSeries 1 1 1 y 1 1 + 1) * PowerSeries.C (x * y) * PowerSeries.X := by
  have hsub := (sepGenSeries_sub_irrSepGenSeries_eq 1 1 x y 1 1).2
  simp only [map_one, one_mul, sepGenSeries_lmax_eq_rmax] at hsub
  have hI := irrSepGenSeries_eq 1 1 x y 1 1; simp only [mul_one, map_one, one_mul] at hI
  linear_combination hI + sepGenSeries 1 1 1 y 1 1 * hsub

private lemma sepGenSeries_lmax_rmax_den_mul (x y : R) :
    (1 - sepGenSeries 1 1 1 x 1 1 * sepGenSeries 1 1 1 y 1 1) * sepGenSeries 1 1 x y 1 1 =
      (sepGenSeries 1 1 1 x 1 1 + 1) * (sepGenSeries 1 1 1 y 1 1 + 1) *
        PowerSeries.C (x * y) * PowerSeries.X := by
  have hsub := (sepGenSeries_sub_irrSepGenSeries_eq 1 1 x y 1 1).2
  simp only [map_one, one_mul, sepGenSeries_lmax_eq_rmax] at hsub
  linear_combination (sepGenSeries 1 1 1 x 1 1 + 1) * irrSepGenSeries_lmax_rmax_den_mul x y +
    (1 - sepGenSeries 1 1 1 x 1 1 * sepGenSeries 1 1 1 y 1 1) * hsub

private lemma sepGenSeries_lmax_lmin_mul_irrSepGenSeries_lmax_rmax (x y u : R) :
    sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1 =
      sepTripleAuxE x y u - PowerSeries.C (x * y * u) * PowerSeries.X := by
  have hS : (1 - sepGenSeries 1 1 1 x 1 1 * sepGenSeries 1 1 1 u 1 1) * sepGenSeries 1 1 x 1 u 1 =
      (sepGenSeries 1 1 1 x 1 1 + 1) * (sepGenSeries 1 1 1 u 1 1 + 1) *
        PowerSeries.C (x * u) * PowerSeries.X := by
    rw [sepGenSeries_lmax_lmin_eq_lmax_rmax, show x * u = u * x by ring]
    linear_combination sepGenSeries_lmax_rmax_den_mul u x
  have hmul := congrArg₂ (· * ·) hS (irrSepGenSeries_lmax_rmax_den_mul x y)
  have hC : PowerSeries.C (x * u) * PowerSeries.C (x * y) = PowerSeries.C (x ^ 2 * y * u) := by
    rw [← map_mul]; congr 1; ring
  set D := (1 - sepGenSeries 1 1 1 x 1 1 * sepGenSeries 1 1 1 u 1 1) *
    (1 - sepGenSeries 1 1 1 x 1 1 * sepGenSeries 1 1 1 y 1 1)
  have hprod : D * (sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1) =
      (sepGenSeries 1 1 1 x 1 1 + 1) * (sepGenSeries 1 1 1 y 1 1 + 1) *
        (sepGenSeries 1 1 1 u 1 1 + 1) * PowerSeries.C (x ^ 2 * y * u) * PowerSeries.X ^ 2 := by
    dsimp only [D]
    linear_combination hmul + (sepGenSeries 1 1 1 x 1 1 + 1) * (sepGenSeries 1 1 1 y 1 1 + 1) *
      (sepGenSeries 1 1 1 u 1 1 + 1) * PowerSeries.X ^ 2 * hC
  have hunit : D * PowerSeries.invOfUnit D 1 = 1 := PowerSeries.mul_invOfUnit D 1 (by simp [D])
  rw [sepTripleAuxE_def]
  linear_combination hprod * PowerSeries.invOfUnit D 1 -
    sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1 * hunit
end PrivateLowerExtrema

/-! ### 3. Joint distribution of three record statistics -/

section TripleDistributionRing
variable {R : Type*} [CommRing R]

/-- Functional equation for $S(t, 1, 1, x, y, u, 1)$ recording $(\mathrm{lmax}, \mathrm{rmax},
\mathrm{lmin})$ on separable permutations. -/
theorem sepTripleLmaxRmaxLmin_functional_eq (x y u : R) : sepGenSeries 1 1 x y u 1 =
    PowerSeries.C (x * y * u) * PowerSeries.X +
      sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1 +
      (sepGenSeries 1 1 x y u 1 - irrSepGenSeries 1 1 x y u 1 +
        PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1 := by
  simpa only [mul_one, map_one, one_mul] using sepGenSeries_eq 1 1 x y u 1

/-- Functional equation for $I(t, 1, 1, x, y, u, 1)$ recording $(\mathrm{lmax}, \mathrm{rmax},
\mathrm{lmin})$ on sum-irreducible separable permutations. -/
theorem irrTripleLmaxRmaxLmin_functional_eq (x y u : R) : irrSepGenSeries 1 1 x y u 1 =
    PowerSeries.C (x * y * u) * PowerSeries.X +
      (sepGenSeries 1 1 x y u 1 - irrSepGenSeries 1 1 x y u 1 +
        PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1 := by
  simpa only [mul_one, map_one, one_mul] using irrSepGenSeries_eq 1 1 x y u 1

/-- Decomposition $S(t, x, y, u) = S(t, x, u)\,I(t, x, y) + I(t, x, y, u)$ for
$(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin})$. -/
theorem sepTripleLmaxRmaxLmin_eq_mul_add_irr (x y u : R) : sepGenSeries 1 1 x y u 1 =
    sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1 + irrSepGenSeries 1 1 x y u 1 := by
  linear_combination
    sepTripleLmaxRmaxLmin_functional_eq x y u - irrTripleLmaxRmaxLmin_functional_eq x y u

/-- Rational expression for $I(t, x, y, u)$ in terms of $S(t, x, y, u)$ and $S(t, y, u)$ via
`PowerSeries.invOfUnit`. -/
theorem irrTripleLmaxRmaxLmin_eq_mul_invOfUnit (x y u : R) : irrSepGenSeries 1 1 x y u 1 =
    (PowerSeries.C (x * y * u) * PowerSeries.X +
      (sepGenSeries 1 1 x y u 1 + PowerSeries.C (x * y * u) * PowerSeries.X) *
        sepGenSeries 1 1 1 y u 1) * PowerSeries.invOfUnit (sepGenSeries 1 1 1 y u 1 + 1) 1 := by
  have hunit : (sepGenSeries 1 1 1 y u 1 + 1) *
      PowerSeries.invOfUnit (sepGenSeries 1 1 1 y u 1 + 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  linear_combination irrTripleLmaxRmaxLmin_functional_eq x y u *
    PowerSeries.invOfUnit (sepGenSeries 1 1 1 y u 1 + 1) 1 - irrSepGenSeries 1 1 x y u 1 * hunit

/-- Equivalence between the unreduced and reduced $2 \times 2$ functional systems for
$(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin})$ over any commutative ring `R`. -/
theorem sepTripleLmaxRmaxLmin_system_iff (x y u : R) (S₃ I₃ : PowerSeries R) :
    (S₃ = PowerSeries.C (x * y * u) * PowerSeries.X +
        sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1 +
        (S₃ - I₃ + PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1 ∧
      I₃ = PowerSeries.C (x * y * u) * PowerSeries.X +
        (S₃ - I₃ + PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1) ↔
    (S₃ = sepGenSeries 1 1 x 1 u 1 * irrSepGenSeries 1 1 x y 1 1 + I₃ ∧
      I₃ = (PowerSeries.C (x * y * u) * PowerSeries.X +
        (S₃ + PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1) *
          PowerSeries.invOfUnit (sepGenSeries 1 1 1 y u 1 + 1) 1) := by
  have hunit : (sepGenSeries 1 1 1 y u 1 + 1) *
      PowerSeries.invOfUnit (sepGenSeries 1 1 1 y u 1 + 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  refine ⟨fun ⟨hS, hI⟩ ↦ ⟨by linear_combination hS - hI, ?_⟩, fun ⟨hS, hI⟩ ↦ ?_⟩
  · linear_combination hI * PowerSeries.invOfUnit (sepGenSeries 1 1 1 y u 1 + 1) 1 - I₃ * hunit
  · have hI' : I₃ = PowerSeries.C (x * y * u) * PowerSeries.X +
        (S₃ - I₃ + PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1 := by
      linear_combination hI * (sepGenSeries 1 1 1 y u 1 + 1) +
        (PowerSeries.C (x * y * u) * PowerSeries.X +
          (S₃ + PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u 1) * hunit
    exact ⟨by linear_combination hS + hI', hI'⟩

/-- Explicit formula $R(t, x, y, u) = E(t, x, y, u) - x y u X$ for $(\mathrm{lmax}, \mathrm{rmax},
\mathrm{lmin})$ on sum-reducible separable permutations. -/
theorem redTripleLmaxRmaxLmin_eq (x y u : R) : redSepGenSeries 1 1 x y u 1 =
    sepTripleAuxE x y u - PowerSeries.C (x * y * u) * PowerSeries.X := by
  rw [redSepGenSeries_eq_mul_irrSepGenSeries, map_one, one_mul,
    sepGenSeries_lmax_lmin_mul_irrSepGenSeries_lmax_rmax]

/-- Explicit formula for $I(t, x, y, u)$ recording $(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin})$
on sum-irreducible separable permutations over `R`. -/
theorem irrTripleLmaxRmaxLmin_eq (x y u : R) : irrSepGenSeries 1 1 x y u 1 =
    PowerSeries.invOfUnit (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X) 1 *
      (PowerSeries.C (x * y * u) * PowerSeries.X +
        (sepTripleAuxA y u + PowerSeries.C (y * u) * PowerSeries.X) *
          (sepTripleAuxE x y u - PowerSeries.C (x * y * u) * PowerSeries.X)) := by
  have hI := irrTripleLmaxRmaxLmin_functional_eq x y u
  rw [sepGenSeries_sub_irrSepGenSeries, redTripleLmaxRmaxLmin_eq, sepGenSeries_rmax_lmin_eq] at hI
  set D := 1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X
  have hunit : D * PowerSeries.invOfUnit D 1 = 1 := PowerSeries.mul_invOfUnit D 1 (by simp [D])
  linear_combination hI - PowerSeries.C (x * y * u) * PowerSeries.X * hunit

/-- Explicit formula $S(t, x, y, u) = E(t, x, y, u)\,(1 - A(y, u) - y u X)^{-1}$ for
$(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin})$ on separable permutations over `R`. -/
theorem sepTripleLmaxRmaxLmin_eq (x y u : R) : sepGenSeries 1 1 x y u 1 = sepTripleAuxE x y u *
    PowerSeries.invOfUnit (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X) 1 := by
  rw [← irrSepGenSeries_add_redSepGenSeries 1 1 x y u 1, irrTripleLmaxRmaxLmin_eq,
    redTripleLmaxRmaxLmin_eq]
  set D := 1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X
  have hunit : D * PowerSeries.invOfUnit D 1 = 1 := PowerSeries.mul_invOfUnit D 1 (by simp [D])
  linear_combination -(sepTripleAuxE x y u - PowerSeries.C (x * y * u) * PowerSeries.X) * hunit

private lemma areEquidistributedOn_irr_triple_inv :
    AreEquidistributedOn irrSeparablePermsOfSize ![rmin, rmax, lmin] ![lmax, rmax, lmin] :=
  areEquidistributedOn_of_involutive (fun _ ↦ PatternPerm.inv) (fun _ ↦ PatternPerm.inv_inv)
    (fun _ π hπ ↦ let ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
      mem_irrSeparablePermsOfSize.mpr ⟨(size_inv π).trans hsz,
        (isSeparablePerm_inv_iff π).mpr hsep, (isSumIrreducible_inv_iff π).mpr hirr⟩)
    (fun _ _ i ↦ by fin_cases i <;> simp)

private lemma areEquidistributedOn_red_triple_inv :
    AreEquidistributedOn redSeparablePermsOfSize ![rmin, rmax, lmin] ![lmax, rmax, lmin] :=
  areEquidistributedOn_of_involutive (fun _ ↦ PatternPerm.inv) (fun _ ↦ PatternPerm.inv_inv)
    (fun _ π hπ ↦ let ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
      mem_redSeparablePermsOfSize.mpr ⟨(size_inv π).trans hsz,
        (isSeparablePerm_inv_iff π).mpr hsep, (isSumReducible_inv_iff π).mpr hred⟩)
    (fun _ _ i ↦ by fin_cases i <;> simp)

private lemma prod_fin3_vec (z₁ z₂ z₃ : R) : (∏ i : Fin 3, ![z₁, z₂, z₃] i) = z₁ * z₂ * z₃ := by
  rw [Fin.prod_univ_three]; simp [mul_assoc]

/-- Joint generating series on separable permutations for every ordered triple
$s \in \{(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin}), (\mathrm{lmin}, \mathrm{rmin},
\mathrm{lmax}), (\mathrm{rmin}, \mathrm{rmax}, \mathrm{lmin}), (\mathrm{rmax}, \mathrm{rmin},
\mathrm{lmax})\}$ over any commutative ring `R`. -/
theorem statTupleGenSeries_separablePermsOfSize_triple_eq {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ))) (z₁ z₂ z₃ : R) :
    statTupleGenSeries separablePermsOfSize s ![z₁, z₂, z₃] = sepTripleAuxE z₁ z₂ z₃ *
      PowerSeries.invOfUnit
        (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X) 1 := by
  rw [statTupleGenSeries_eq_of_areEquidistributedOn
    (areEquidistributedOn_separablePermsOfSize_triple_record
      (s' := ![lmax, rmax, lmin]) hs (by simp)) ![z₁, z₂, z₃],
    statTupleGenSeries_separablePermsOfSize_triple_lmax_rmax_lmin, sepTripleLmaxRmaxLmin_eq]

/-- Joint generating series on sum-reducible separable permutations for
$s \in \{(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin}), (\mathrm{rmin}, \mathrm{rmax},
\mathrm{lmin})\}$ over `R`: $R_s(t, z_1, z_2, z_3) = E(t, z_1, z_2, z_3) - z_1 z_2 z_3 X$. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_triple_lmin_eq {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![rmin, rmax, lmin]} : Set (Fin 3 → PatternPerm → ℕ)))
    (z₁ z₂ z₃ : R) : statTupleGenSeries redSeparablePermsOfSize s ![z₁, z₂, z₃] =
      sepTripleAuxE z₁ z₂ z₃ - PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X := by
  rcases hs with rfl | rfl
  · rw [statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_rmax_lmin, redTripleLmaxRmaxLmin_eq]
  · rw [statTupleGenSeries_eq_of_areEquidistributedOn areEquidistributedOn_red_triple_inv,
      statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_rmax_lmin, redTripleLmaxRmaxLmin_eq]

/-- Joint generating series on sum-irreducible separable permutations for
$s \in \{(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin}), (\mathrm{rmin}, \mathrm{rmax},
\mathrm{lmin})\}$ over `R`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![rmin, rmax, lmin]} : Set (Fin 3 → PatternPerm → ℕ)))
    (z₁ z₂ z₃ : R) : statTupleGenSeries irrSeparablePermsOfSize s ![z₁, z₂, z₃] =
      PowerSeries.invOfUnit (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X) 1 *
        (PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
          (sepTripleAuxA z₂ z₃ + PowerSeries.C (z₂ * z₃) * PowerSeries.X) *
            (sepTripleAuxE z₁ z₂ z₃ - PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X)) := by
  rcases hs with rfl | rfl
  · rw [statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_rmax_lmin, irrTripleLmaxRmaxLmin_eq]
  · rw [statTupleGenSeries_eq_of_areEquidistributedOn areEquidistributedOn_irr_triple_inv,
      statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_rmax_lmin, irrTripleLmaxRmaxLmin_eq]

/-- Joint generating series on sum-irreducible separable permutations for
$s \in \{(\mathrm{lmin}, \mathrm{rmin}, \mathrm{lmax}), (\mathrm{rmax}, \mathrm{rmin},
\mathrm{lmax})\}$ over `R`: $I_s(t, z_1, z_2, z_3) = E(t, z_1, z_2, z_3)$. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_eq {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmin, rmin, lmax], ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)))
    (z₁ z₂ z₃ : R) :
    statTupleGenSeries irrSeparablePermsOfSize s ![z₁, z₂, z₃] = sepTripleAuxE z₁ z₂ z₃ := by
  rcases hs with rfl | rfl <;>
    [rw [statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats (s := ![lmax, rmax, lmin])
        (Or.inr fun π i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)];
     rw [statTupleGenSeries_irrSeparablePermsOfSize_eq_of_mem_recordStats (s := ![rmin, rmax, lmin])
        (Or.inr fun π i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)]] <;>
    (rw [statTupleGenSeries_redSeparablePermsOfSize_triple_lmin_eq (by simp), prod_fin3_vec]; abel)

/-- Joint generating series on sum-reducible separable permutations for
$s \in \{(\mathrm{lmin}, \mathrm{rmin}, \mathrm{lmax}), (\mathrm{rmax}, \mathrm{rmin},
\mathrm{lmax})\}$ over `R`. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmin, rmin, lmax], ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)))
    (z₁ z₂ z₃ : R) : statTupleGenSeries redSeparablePermsOfSize s ![z₁, z₂, z₃] =
      -PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
        PowerSeries.invOfUnit
          (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X) 1 *
          (PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
            (sepTripleAuxA z₂ z₃ + PowerSeries.C (z₂ * z₃) * PowerSeries.X) *
              (sepTripleAuxE z₁ z₂ z₃ - PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X)) := by
  rcases hs with rfl | rfl <;>
    [rw [statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats (s := ![lmax, rmax, lmin])
        (Or.inr fun π i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)];
     rw [statTupleGenSeries_redSeparablePermsOfSize_eq_of_mem_recordStats (s := ![rmin, rmax, lmin])
        (Or.inr fun π i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)]] <;>
    (rw [statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq (by simp), prod_fin3_vec]; ring)
end TripleDistributionRing

section TripleDistributionField
variable {K : Type*} [Field K]

/-- Over `K`, $S(t, 1, 1, 1, y, u, 1) + 1$ has nonzero constant coefficient. -/
theorem irrTripleLmaxRmaxLmin_den_constantCoeff_ne_zero (y u : K) :
    PowerSeries.constantCoeff (sepGenSeries 1 1 1 y u 1 + 1) ≠ 0 := by simp

/-- Field-inverse rational expression for $I(t, x, y, u)$ over `K`. -/
theorem irrTripleLmaxRmaxLmin_eq_mul_inv (x y u : K) : irrSepGenSeries 1 1 x y u 1 =
    (PowerSeries.C (x * y * u) * PowerSeries.X +
      (sepGenSeries 1 1 x y u 1 + PowerSeries.C (x * y * u) * PowerSeries.X) *
        sepGenSeries 1 1 1 y u 1) * (sepGenSeries 1 1 1 y u 1 + 1)⁻¹ := by
  rw [irrTripleLmaxRmaxLmin_eq_mul_invOfUnit, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Field-inverse form of the joint generating series on separable permutations for all four
ordered triples in the equivalence class over `K`. -/
theorem statTupleGenSeries_separablePermsOfSize_triple_eq_field {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![lmin, rmin, lmax], ![rmin, rmax, lmin],
      ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ))) (z₁ z₂ z₃ : K) :
    statTupleGenSeries separablePermsOfSize s ![z₁, z₂, z₃] = sepTripleAuxE z₁ z₂ z₃ *
      (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X)⁻¹ := by
  rw [statTupleGenSeries_separablePermsOfSize_triple_eq hs,
    PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Field-inverse form of the joint generating series on sum-irreducible separable permutations for
$s \in \{(\mathrm{lmax}, \mathrm{rmax}, \mathrm{lmin}), (\mathrm{rmin}, \mathrm{rmax},
\mathrm{lmin})\}$ over `K`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq_field
    {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmax, rmax, lmin], ![rmin, rmax, lmin]} : Set (Fin 3 → PatternPerm → ℕ)))
    (z₁ z₂ z₃ : K) : statTupleGenSeries irrSeparablePermsOfSize s ![z₁, z₂, z₃] =
      (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X)⁻¹ *
        (PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
          (sepTripleAuxA z₂ z₃ + PowerSeries.C (z₂ * z₃) * PowerSeries.X) *
            (sepTripleAuxE z₁ z₂ z₃ - PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X)) := by
  rw [statTupleGenSeries_irrSeparablePermsOfSize_triple_lmin_eq hs,
    PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Field-inverse form of the joint generating series on sum-reducible separable permutations for
$s \in \{(\mathrm{lmin}, \mathrm{rmin}, \mathrm{lmax}), (\mathrm{rmax}, \mathrm{rmin},
\mathrm{lmax})\}$ over `K`. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq_field
    {s : Fin 3 → PatternPerm → ℕ}
    (hs : s ∈ ({![lmin, rmin, lmax], ![rmax, rmin, lmax]} : Set (Fin 3 → PatternPerm → ℕ)))
    (z₁ z₂ z₃ : K) : statTupleGenSeries redSeparablePermsOfSize s ![z₁, z₂, z₃] =
      -PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
        (1 - sepTripleAuxA z₂ z₃ - PowerSeries.C (z₂ * z₃) * PowerSeries.X)⁻¹ *
          (PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X +
            (sepTripleAuxA z₂ z₃ + PowerSeries.C (z₂ * z₃) * PowerSeries.X) *
              (sepTripleAuxE z₁ z₂ z₃ - PowerSeries.C (z₁ * z₂ * z₃) * PowerSeries.X)) := by
  rw [statTupleGenSeries_redSeparablePermsOfSize_triple_lmax_eq hs,
    PowerSeries.invOfUnit_eq' _ 1 (by simp)]
end TripleDistributionField

/-! ### 4. Joint distribution of all four record statistics -/

section FourRecordSemiring
variable {R : Type*} [CommSemiring R]

/-- Joint generating series $S(t, x, y, u, v) := S(t, 1, 1, x, y, u, v) \in R⟦X⟧$ of all four
record statistics on separable permutations. -/
noncomputable def sepFourRecordSeries (x y u v : R) : PowerSeries R := sepGenSeries 1 1 x y u v
theorem sepFourRecordSeries_def (x y u v : R) :
    sepFourRecordSeries x y u v = sepGenSeries 1 1 x y u v := rfl

/-- Joint generating series $I(t, x, y, u, v) := I(t, 1, 1, x, y, u, v) \in R⟦X⟧$ of all four
record statistics on sum-irreducible separable permutations. -/
noncomputable def irrFourRecordSeries (x y u v : R) : PowerSeries R := irrSepGenSeries 1 1 x y u v
theorem irrFourRecordSeries_def (x y u v : R) :
    irrFourRecordSeries x y u v = irrSepGenSeries 1 1 x y u v := rfl

/-- Joint generating series $R(t, x, y, u, v) := R(t, 1, 1, x, y, u, v) \in R⟦X⟧$ of all four
record statistics on sum-reducible separable permutations. -/
noncomputable def redFourRecordSeries (x y u v : R) : PowerSeries R := redSepGenSeries 1 1 x y u v
theorem redFourRecordSeries_def (x y u v : R) :
    redFourRecordSeries x y u v = redSepGenSeries 1 1 x y u v := rfl

@[simp, grind =] theorem coeff_sepFourRecordSeries (x y u v : R) (n : ℕ) :
    PowerSeries.coeff n (sepFourRecordSeries x y u v) =
      ∑ π ∈ separablePermsOfSize n, x ^ π.lmax * y ^ π.rmax * u ^ π.lmin * v ^ π.rmin := by
  simp [sepFourRecordSeries_def, sepPermWeight_def]
@[simp, grind =] theorem coeff_irrFourRecordSeries (x y u v : R) (n : ℕ) :
    PowerSeries.coeff n (irrFourRecordSeries x y u v) =
      ∑ π ∈ irrSeparablePermsOfSize n, x ^ π.lmax * y ^ π.rmax * u ^ π.lmin * v ^ π.rmin := by
  simp [irrFourRecordSeries_def, sepPermWeight_def]
@[simp, grind =] theorem coeff_redFourRecordSeries (x y u v : R) (n : ℕ) :
    PowerSeries.coeff n (redFourRecordSeries x y u v) =
      ∑ π ∈ redSeparablePermsOfSize n, x ^ π.lmax * y ^ π.rmax * u ^ π.lmin * v ^ π.rmin := by
  simp [redFourRecordSeries_def, sepPermWeight_def]
@[simp, grind =] theorem constantCoeff_sepFourRecordSeries (x y u v : R) :
    PowerSeries.constantCoeff (sepFourRecordSeries x y u v) = 0 :=
  constantCoeff_sepGenSeries 1 1 x y u v
@[simp, grind =] theorem constantCoeff_irrFourRecordSeries (x y u v : R) :
    PowerSeries.constantCoeff (irrFourRecordSeries x y u v) = 0 :=
  constantCoeff_irrSepGenSeries 1 1 x y u v
@[simp, grind =] theorem constantCoeff_redFourRecordSeries (x y u v : R) :
    PowerSeries.constantCoeff (redFourRecordSeries x y u v) = 0 :=
  constantCoeff_redSepGenSeries 1 1 x y u v
@[simp] theorem irrFourRecordSeries_add_redFourRecordSeries (x y u v : R) :
    irrFourRecordSeries x y u v + redFourRecordSeries x y u v = sepFourRecordSeries x y u v :=
  irrSepGenSeries_add_redSepGenSeries 1 1 x y u v

private lemma prod_four_record (x y u v : R) (π : PatternPerm) :
    (∏ i : Fin 4, (![x, y, u, v] i) ^ (![lmax, rmax, lmin, rmin] i π)) =
      sepPermWeight 1 1 x y u v π := by
  rw [Fin.prod_univ_four, sepPermWeight_def]; simp [mul_assoc]

/-- `statTupleGenSeries` for `(lmax, rmax, lmin, rmin)` on `separablePermsOfSize`. -/
theorem statTupleGenSeries_separablePermsOfSize_eq_sepFourRecordSeries (x y u v : R) :
    statTupleGenSeries separablePermsOfSize ![lmax, rmax, lmin, rmin] ![x, y, u, v] =
      sepFourRecordSeries x y u v :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ (prod_four_record x y u v)

/-- `statTupleGenSeries` for `(lmax, rmax, lmin, rmin)` on `irrSeparablePermsOfSize`. -/
theorem statTupleGenSeries_irrSeparablePermsOfSize_eq_irrFourRecordSeries (x y u v : R) :
    statTupleGenSeries irrSeparablePermsOfSize ![lmax, rmax, lmin, rmin] ![x, y, u, v] =
      irrFourRecordSeries x y u v :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ (prod_four_record x y u v)

/-- `statTupleGenSeries` for `(lmax, rmax, lmin, rmin)` on `redSeparablePermsOfSize`. -/
theorem statTupleGenSeries_redSeparablePermsOfSize_eq_redFourRecordSeries (x y u v : R) :
    statTupleGenSeries redSeparablePermsOfSize ![lmax, rmax, lmin, rmin] ![x, y, u, v] =
      redFourRecordSeries x y u v :=
  statTupleGenSeries_eq_mk_weight _ _ _ _ _ _ _ _ _ (prod_four_record x y u v)
end FourRecordSemiring

section FourRecordRing
variable {R : Type*} [CommRing R]

@[simp] theorem sepFourRecordSeries_sub_irrFourRecordSeries (x y u v : R) :
    sepFourRecordSeries x y u v - irrFourRecordSeries x y u v = redFourRecordSeries x y u v :=
  sepGenSeries_sub_irrSepGenSeries 1 1 x y u v

/-- Functional equation for `sepFourRecordSeries x y u v` obtained by specializing $p = q = 1$. -/
theorem sepFourRecordSeries_functional_eq (x y u v : R) : sepFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepGenSeries 1 1 x 1 u v * irrSepGenSeries 1 1 x y 1 v +
      (sepGenSeries 1 1 x y u 1 - irrSepGenSeries 1 1 x y u 1 +
        PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u v := by
  rw [sepFourRecordSeries_def]; simpa only [map_one, one_mul] using sepGenSeries_eq 1 1 x y u v

/-- Functional equation for `irrFourRecordSeries x y u v` obtained by specializing $p = q = 1$. -/
theorem irrFourRecordSeries_functional_eq (x y u v : R) : irrFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      (sepGenSeries 1 1 x y u 1 - irrSepGenSeries 1 1 x y u 1 +
        PowerSeries.C (x * y * u) * PowerSeries.X) * sepGenSeries 1 1 1 y u v := by
  rw [irrFourRecordSeries_def]; simpa only [map_one, one_mul] using irrSepGenSeries_eq 1 1 x y u v

/-- Additive decomposition $S(t, x, y, u, v) = I(t, x, y, u, v) + S(t, x, 1, u, v)\,
I(t, x, y, 1, v)$. -/
theorem sepFourRecordSeries_eq_irr_add_mul (x y u v : R) : sepFourRecordSeries x y u v =
    irrFourRecordSeries x y u v + sepGenSeries 1 1 x 1 u v * irrSepGenSeries 1 1 x y 1 v := by
  linear_combination sepFourRecordSeries_functional_eq x y u v -
    irrFourRecordSeries_functional_eq x y u v

/-- Factorization $R(t, x, y, u, v) = S(t, x, 1, u, v)\,I(t, x, y, 1, v)$. -/
theorem redFourRecordSeries_eq_mul_irr (x y u v : R) :
    redFourRecordSeries x y u v = sepGenSeries 1 1 x 1 u v * irrSepGenSeries 1 1 x y 1 v := by
  rw [redFourRecordSeries_def, redSepGenSeries_eq_mul_irrSepGenSeries, map_one, one_mul]

/-- The three-variable sum-irreducible factor $I(t, 1, 1, x, y, 1, v)$ equals
`sepTripleAuxE y v x`. -/
theorem irrTripleLmaxRmaxRmin_eq (x y v : R) :
    irrSepGenSeries 1 1 x y 1 v = sepTripleAuxE y v x := by
  rw [← statTupleGenSeries_irrSeparablePermsOfSize_triple_rmax_rmin_lmax,
    statTupleGenSeries_irrSeparablePermsOfSize_triple_lmax_eq (by simp)]

/-- By `sepTripleAuxE_swap`, $I(t, 1, 1, x, y, 1, v)$ also equals `sepTripleAuxE y x v`. -/
theorem irrTripleLmaxRmaxRmin_eq_swap (x y v : R) :
    irrSepGenSeries 1 1 x y 1 v = sepTripleAuxE y x v := by
  rw [irrTripleLmaxRmaxRmin_eq, sepTripleAuxE_swap]

/-- Explicit closed form for $S(t, 1, 1, 1, y, u, v)$ via $(\mathrm{rmin}, \mathrm{rmax},
\mathrm{lmin})$ at $(v, y, u)$. -/
theorem sepTripleRmaxLminRmin_eq (y u v : R) : sepGenSeries 1 1 1 y u v = sepTripleAuxE v y u *
    PowerSeries.invOfUnit (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X) 1 := by
  rw [← statTupleGenSeries_separablePermsOfSize_triple_rmin_rmax_lmin,
    statTupleGenSeries_separablePermsOfSize_triple_eq (by simp)]

/-- Explicit closed form for $S(t, 1, 1, x, 1, u, v)$ via $(\mathrm{lmin}, \mathrm{rmin},
\mathrm{lmax})$ at $(u, v, x)$. -/
theorem sepTripleLmaxLminRmin_eq (x u v : R) : sepGenSeries 1 1 x 1 u v = sepTripleAuxE u v x *
    PowerSeries.invOfUnit (1 - sepTripleAuxA v x - PowerSeries.C (v * x) * PowerSeries.X) 1 := by
  rw [← statTupleGenSeries_separablePermsOfSize_triple_lmin_rmin_lmax,
    statTupleGenSeries_separablePermsOfSize_triple_eq (by simp)]

/-- Four-record joint generating series on sum-irreducible separable permutations:
$I(t, x, y, u, v) = x y u v X + E(t, x, y, u)\,S(t, 1, 1, 1, y, u, v)$. -/
theorem irrFourRecordSeries_eq (x y u v : R) : irrFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepTripleAuxE x y u * sepGenSeries 1 1 1 y u v := by
  rw [irrFourRecordSeries_functional_eq, sepGenSeries_sub_irrSepGenSeries,
    redTripleLmaxRmaxLmin_eq]; ring

/-- Four-record joint generating series on sum-reducible separable permutations:
$R(t, x, y, u, v) = E(t, y, v, x)\,S(t, 1, 1, x, 1, u, v)$. -/
theorem redFourRecordSeries_eq (x y u v : R) :
    redFourRecordSeries x y u v = sepTripleAuxE y v x * sepGenSeries 1 1 x 1 u v := by
  rw [redFourRecordSeries_eq_mul_irr, irrTripleLmaxRmaxRmin_eq, mul_comm]

/-- Equivalent form $R(t, x, y, u, v) = E(t, y, x, v)\,S(t, 1, 1, x, 1, u, v)$. -/
theorem redFourRecordSeries_eq_swap (x y u v : R) :
    redFourRecordSeries x y u v = sepTripleAuxE y x v * sepGenSeries 1 1 x 1 u v := by
  rw [redFourRecordSeries_eq, sepTripleAuxE_swap]

/-- Four-record joint generating series on separable permutations:
$S(t, x, y, u, v) = x y u v X + E(t, x, y, u)\,S(t, 1, 1, 1, y, u, v) +
E(t, y, v, x)\,S(t, 1, 1, x, 1, u, v)$. -/
theorem sepFourRecordSeries_eq (x y u v : R) : sepFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepTripleAuxE x y u * sepGenSeries 1 1 1 y u v +
      sepTripleAuxE y v x * sepGenSeries 1 1 x 1 u v := by
  rw [← irrFourRecordSeries_add_redFourRecordSeries x y u v, irrFourRecordSeries_eq,
    redFourRecordSeries_eq, add_assoc]

/-- Equivalent form $S(t, x, y, u, v) = x y u v X + E(t, x, y, u)\,S(t, 1, 1, 1, y, u, v) +
E(t, y, x, v)\,S(t, 1, 1, x, 1, u, v)$. -/
theorem sepFourRecordSeries_eq_swap (x y u v : R) : sepFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepTripleAuxE x y u * sepGenSeries 1 1 1 y u v +
      sepTripleAuxE y x v * sepGenSeries 1 1 x 1 u v := by
  rw [sepFourRecordSeries_eq, sepTripleAuxE_swap y v x]

/-- Expanded formula for `sepFourRecordSeries` in terms of `sepTripleAuxE` and `sepTripleAuxA`. -/
theorem sepFourRecordSeries_eq_closed (x y u v : R) : sepFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepTripleAuxE x y u * sepTripleAuxE v y u *
        PowerSeries.invOfUnit
          (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X) 1 +
      sepTripleAuxE y v x * sepTripleAuxE u v x *
        PowerSeries.invOfUnit
          (1 - sepTripleAuxA v x - PowerSeries.C (v * x) * PowerSeries.X) 1 := by
  rw [sepFourRecordSeries_eq, sepTripleRmaxLminRmin_eq, sepTripleLmaxLminRmin_eq]; ring
end FourRecordRing

section FourRecordField
variable {K : Type*} [Field K]

/-- Field-inverse closed form for `irrFourRecordSeries x y u v` in $K⟦X⟧$. -/
theorem irrFourRecordSeries_eq_field (x y u v : K) : irrFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepTripleAuxE x y u * sepTripleAuxE v y u *
        (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X)⁻¹ := by
  rw [irrFourRecordSeries_eq, sepTripleRmaxLminRmin_eq, PowerSeries.invOfUnit_eq' _ 1 (by simp)]
  ring

/-- Field-inverse closed form for `redFourRecordSeries x y u v` in $K⟦X⟧$. -/
theorem redFourRecordSeries_eq_field (x y u v : K) : redFourRecordSeries x y u v =
    sepTripleAuxE y v x * sepTripleAuxE u v x *
      (1 - sepTripleAuxA v x - PowerSeries.C (v * x) * PowerSeries.X)⁻¹ := by
  rw [redFourRecordSeries_eq, sepTripleLmaxLminRmin_eq, PowerSeries.invOfUnit_eq' _ 1 (by simp)]
  ring

/-- Field-inverse closed form for `sepFourRecordSeries x y u v` in $K⟦X⟧$. -/
theorem sepFourRecordSeries_eq_field (x y u v : K) : sepFourRecordSeries x y u v =
    PowerSeries.C (x * y * u * v) * PowerSeries.X +
      sepTripleAuxE x y u * sepTripleAuxE v y u *
        (1 - sepTripleAuxA y u - PowerSeries.C (y * u) * PowerSeries.X)⁻¹ +
      sepTripleAuxE y v x * sepTripleAuxE u v x *
        (1 - sepTripleAuxA v x - PowerSeries.C (v * x) * PowerSeries.X)⁻¹ := by
  rw [sepFourRecordSeries_eq_closed, PowerSeries.invOfUnit_eq' _ 1 (by simp),
    PowerSeries.invOfUnit_eq' _ 1 (by simp)]
end FourRecordField

/-! ### 5. Initial power-series coefficients and four-record discrepancy witnesses -/

section InitialTermsAndDiscrepancy
section CoeffRing
variable {R : Type*} [CommRing R]

private lemma coeff_two_mul_of_constantCoeff_zero {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero]; simp [hf, hg]

private lemma coeff_three_mul_of_constantCoeff_zero {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 3 (f * g) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]; simp [hf, hg]

private lemma coeff_four_mul_of_constantCoeff_zero {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 4 (f * g) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 3 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 3 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero]; simp [hf, hg, ← add_assoc]

private lemma coeff_C_mul_X_one (c : R) :
    PowerSeries.coeff 1 (PowerSeries.C c * PowerSeries.X) = c := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; simp

private lemma coeff_C_mul_X_of_ne_one (c : R) {n : ℕ} (hn : n ≠ 1) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X) = 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hn, mul_zero]

/-- Degree-`1` coefficient of `sepFourRecordSeries x y u v`. -/
theorem sepFourRecordSeries_coeff_one (x y u v : R) :
    PowerSeries.coeff 1 (sepFourRecordSeries x y u v) = u * v * x * y := by
  rw [sepFourRecordSeries_def, coeff_one_sepGenSeries]; ring

/-- Degree-`1` coefficient of `irrFourRecordSeries x y u v`. -/
theorem irrFourRecordSeries_coeff_one (x y u v : R) :
    PowerSeries.coeff 1 (irrFourRecordSeries x y u v) = u * v * x * y := by
  rw [irrFourRecordSeries_def, coeff_one_irrSepGenSeries]; ring

/-- Degree-`1` coefficient of `redFourRecordSeries x y u v`. -/
theorem redFourRecordSeries_coeff_one (x y u v : R) :
    PowerSeries.coeff 1 (redFourRecordSeries x y u v) = 0 := by
  rw [redFourRecordSeries_def, coeff_one_redSepGenSeries]

/-- Degree-`2` coefficient of `redFourRecordSeries x y u v`. -/
theorem redFourRecordSeries_coeff_two (x y u v : R) :
    PowerSeries.coeff 2 (redFourRecordSeries x y u v) = u * v ^ 2 * x ^ 2 * y := by
  rw [redFourRecordSeries_eq_mul_irr, coeff_two_mul_of_constantCoeff_zero (by simp) (by simp),
    coeff_one_sepGenSeries, coeff_one_irrSepGenSeries]; ring

/-- Degree-`2` coefficient of `irrFourRecordSeries x y u v`. -/
theorem irrFourRecordSeries_coeff_two (x y u v : R) :
    PowerSeries.coeff 2 (irrFourRecordSeries x y u v) = u ^ 2 * v * x * y ^ 2 := by
  rw [irrFourRecordSeries_functional_eq, sepGenSeries_sub_irrSepGenSeries,
    ← redFourRecordSeries_def, ← sepFourRecordSeries_def, map_add,
    coeff_C_mul_X_of_ne_one _ (by decide), zero_add,
    coeff_two_mul_of_constantCoeff_zero (by simp) (by simp), map_add,
    redFourRecordSeries_coeff_one, coeff_C_mul_X_one, sepFourRecordSeries_coeff_one]; ring

/-- Degree-`2` coefficient of `sepFourRecordSeries x y u v`. -/
theorem sepFourRecordSeries_coeff_two (x y u v : R) :
    PowerSeries.coeff 2 (sepFourRecordSeries x y u v) =
      u * v ^ 2 * x ^ 2 * y + u ^ 2 * v * x * y ^ 2 := by
  rw [← irrFourRecordSeries_add_redFourRecordSeries x y u v, map_add,
    irrFourRecordSeries_coeff_two, redFourRecordSeries_coeff_two]; ring

/-- Degree-`3` coefficient of `redFourRecordSeries x y u v`. -/
theorem redFourRecordSeries_coeff_three (x y u v : R) :
    PowerSeries.coeff 3 (redFourRecordSeries x y u v) =
      u * v ^ 3 * x ^ 3 * y + u ^ 2 * v ^ 2 * x ^ 2 * y + u * v ^ 2 * x ^ 2 * y ^ 2 := by
  rw [redFourRecordSeries_eq_mul_irr, ← sepFourRecordSeries_def, ← irrFourRecordSeries_def,
    coeff_three_mul_of_constantCoeff_zero (by simp) (by simp), sepFourRecordSeries_coeff_one,
    sepFourRecordSeries_coeff_two, irrFourRecordSeries_coeff_one, irrFourRecordSeries_coeff_two]
  ring

/-- Degree-`3` coefficient of `irrFourRecordSeries x y u v`. -/
theorem irrFourRecordSeries_coeff_three (x y u v : R) :
    PowerSeries.coeff 3 (irrFourRecordSeries x y u v) =
      u ^ 3 * v * x * y ^ 3 + u ^ 2 * v ^ 2 * x * y ^ 2 + u ^ 2 * v * x ^ 2 * y ^ 2 := by
  rw [irrFourRecordSeries_functional_eq, sepGenSeries_sub_irrSepGenSeries,
    ← redFourRecordSeries_def, ← sepFourRecordSeries_def, map_add,
    coeff_C_mul_X_of_ne_one _ (by decide), zero_add,
    coeff_three_mul_of_constantCoeff_zero (by simp) (by simp), map_add, map_add,
    redFourRecordSeries_coeff_one, redFourRecordSeries_coeff_two, coeff_C_mul_X_one,
    coeff_C_mul_X_of_ne_one _ (by decide), sepFourRecordSeries_coeff_one,
    sepFourRecordSeries_coeff_two]; ring

/-- Degree-`3` coefficient of `sepFourRecordSeries x y u v`. -/
theorem sepFourRecordSeries_coeff_three (x y u v : R) :
    PowerSeries.coeff 3 (sepFourRecordSeries x y u v) =
      u * v ^ 3 * x ^ 3 * y + u ^ 3 * v * x * y ^ 3 + u ^ 2 * v ^ 2 * x ^ 2 * y +
        u ^ 2 * v ^ 2 * x * y ^ 2 + u ^ 2 * v * x ^ 2 * y ^ 2 + u * v ^ 2 * x ^ 2 * y ^ 2 := by
  rw [← irrFourRecordSeries_add_redFourRecordSeries x y u v, map_add,
    irrFourRecordSeries_coeff_three, redFourRecordSeries_coeff_three]; ring

/-- Degree-`4` coefficient of `irrFourRecordSeries x y u v`. -/
theorem irrFourRecordSeries_coeff_four (x y u v : R) :
    PowerSeries.coeff 4 (irrFourRecordSeries x y u v) =
      u ^ 4 * v * x * y ^ 4 + u ^ 3 * v ^ 2 * x * y ^ 3 + u ^ 3 * v * x ^ 2 * y ^ 3 +
        u ^ 3 * v ^ 2 * x * y ^ 2 + u ^ 2 * v ^ 3 * x * y ^ 2 + u ^ 3 * v * x ^ 2 * y ^ 2 +
        u ^ 2 * v ^ 2 * x ^ 2 * y ^ 2 + u ^ 2 * v * x ^ 3 * y ^ 2 + u ^ 3 * v * x * y ^ 3 +
        u ^ 2 * v ^ 2 * x * y ^ 3 + u ^ 2 * v * x ^ 2 * y ^ 3 := by
  rw [irrFourRecordSeries_functional_eq, sepGenSeries_sub_irrSepGenSeries,
    ← redFourRecordSeries_def, ← sepFourRecordSeries_def, map_add,
    coeff_C_mul_X_of_ne_one _ (by decide), zero_add,
    coeff_four_mul_of_constantCoeff_zero (by simp) (by simp), map_add, map_add, map_add,
    redFourRecordSeries_coeff_one, redFourRecordSeries_coeff_two, redFourRecordSeries_coeff_three,
    coeff_C_mul_X_one, coeff_C_mul_X_of_ne_one _ (by decide),
    coeff_C_mul_X_of_ne_one _ (by decide), sepFourRecordSeries_coeff_one,
    sepFourRecordSeries_coeff_two, sepFourRecordSeries_coeff_three]; ring

/-- Degree-`4` coefficient of `sepFourRecordSeries x y u v`. -/
theorem sepFourRecordSeries_coeff_four (x y u v : R) :
    PowerSeries.coeff 4 (sepFourRecordSeries x y u v) =
      u * v ^ 4 * x ^ 4 * y + u ^ 4 * v * x * y ^ 4 + u ^ 2 * v ^ 3 * x ^ 3 * y +
        u * v ^ 3 * x ^ 3 * y ^ 2 + u ^ 3 * v ^ 2 * x * y ^ 3 + u ^ 3 * v * x ^ 2 * y ^ 3 +
        u ^ 3 * v ^ 2 * x ^ 2 * y + u ^ 2 * v ^ 3 * x ^ 2 * y + u ^ 2 * v ^ 2 * x ^ 3 * y +
        u * v ^ 3 * x ^ 3 * y + u ^ 3 * v ^ 2 * x * y ^ 2 + u ^ 2 * v ^ 3 * x * y ^ 2 +
        u ^ 3 * v * x ^ 2 * y ^ 2 + 2 * u ^ 2 * v ^ 2 * x ^ 2 * y ^ 2 +
        u * v ^ 3 * x ^ 2 * y ^ 2 + u ^ 2 * v * x ^ 3 * y ^ 2 + u * v ^ 2 * x ^ 3 * y ^ 2 +
        u ^ 3 * v * x * y ^ 3 + u ^ 2 * v ^ 2 * x * y ^ 3 + u ^ 2 * v * x ^ 2 * y ^ 3 +
        u * v ^ 2 * x ^ 2 * y ^ 3 := by
  have hred4 : PowerSeries.coeff 4 (redFourRecordSeries x y u v) =
      u * v ^ 4 * x ^ 4 * y + u ^ 2 * v ^ 3 * x ^ 3 * y + u * v ^ 3 * x ^ 3 * y ^ 2 +
        u ^ 3 * v ^ 2 * x ^ 2 * y + u ^ 2 * v ^ 3 * x ^ 2 * y + u ^ 2 * v ^ 2 * x ^ 3 * y +
        u * v ^ 3 * x ^ 3 * y + u ^ 2 * v ^ 2 * x ^ 2 * y ^ 2 + u * v ^ 3 * x ^ 2 * y ^ 2 +
        u * v ^ 2 * x ^ 3 * y ^ 2 + u * v ^ 2 * x ^ 2 * y ^ 3 := by
    rw [redFourRecordSeries_eq_mul_irr, ← sepFourRecordSeries_def, ← irrFourRecordSeries_def,
      coeff_four_mul_of_constantCoeff_zero (by simp) (by simp), sepFourRecordSeries_coeff_one,
      sepFourRecordSeries_coeff_two, sepFourRecordSeries_coeff_three,
      irrFourRecordSeries_coeff_one, irrFourRecordSeries_coeff_two, irrFourRecordSeries_coeff_three]
    ring
  rw [← irrFourRecordSeries_add_redFourRecordSeries x y u v, map_add,
    irrFourRecordSeries_coeff_four, hred4]; ring

/-- Degree-`1` coefficient of $S(t, 1, 1, x, y, u, 1)$. -/
theorem sepTripleLmaxRmaxLmin_coeff_one (x y u : R) :
    PowerSeries.coeff 1 (sepGenSeries 1 1 x y u 1) = u * x * y := by
  rw [← sepFourRecordSeries_def, sepFourRecordSeries_coeff_one]; ring

/-- Degree-`2` coefficient of $S(t, 1, 1, x, y, u, 1)$. -/
theorem sepTripleLmaxRmaxLmin_coeff_two (x y u : R) :
    PowerSeries.coeff 2 (sepGenSeries 1 1 x y u 1) = u ^ 2 * x * y ^ 2 + u * x ^ 2 * y := by
  rw [← sepFourRecordSeries_def, sepFourRecordSeries_coeff_two]; ring

/-- Degree-`3` coefficient of $S(t, 1, 1, x, y, u, 1)$. -/
theorem sepTripleLmaxRmaxLmin_coeff_three (x y u : R) :
    PowerSeries.coeff 3 (sepGenSeries 1 1 x y u 1) =
      u ^ 3 * x * y ^ 3 + u ^ 2 * x ^ 2 * y ^ 2 + u ^ 2 * x ^ 2 * y + u * x ^ 3 * y +
        u ^ 2 * x * y ^ 2 + u * x ^ 2 * y ^ 2 := by
  rw [← sepFourRecordSeries_def, sepFourRecordSeries_coeff_three]; ring

/-- Degree-`4` coefficient of $S(t, 1, 1, x, y, u, 1)$. -/
theorem sepTripleLmaxRmaxLmin_coeff_four (x y u : R) :
    PowerSeries.coeff 4 (sepGenSeries 1 1 x y u 1) =
      u ^ 4 * x * y ^ 4 + u ^ 3 * x ^ 2 * y ^ 3 + u ^ 3 * x ^ 2 * y ^ 2 + u ^ 2 * x ^ 3 * y ^ 2 +
        2 * u ^ 3 * x * y ^ 3 + u ^ 2 * x ^ 2 * y ^ 3 + u ^ 3 * x ^ 2 * y +
        2 * u ^ 2 * x ^ 3 * y + u * x ^ 4 * y + u ^ 3 * x * y ^ 2 + 2 * u ^ 2 * x ^ 2 * y ^ 2 +
        2 * u * x ^ 3 * y ^ 2 + u ^ 2 * x * y ^ 3 + u * x ^ 2 * y ^ 3 + u ^ 2 * x ^ 2 * y +
        u * x ^ 3 * y + u ^ 2 * x * y ^ 2 + u * x ^ 2 * y ^ 2 := by
  rw [← sepFourRecordSeries_def, sepFourRecordSeries_coeff_four]; ring

/-- Degree-`1` coefficient of $I(t, 1, 1, x, y, u, 1)$. -/
theorem irrTripleLmaxRmaxLmin_coeff_one (x y u : R) :
    PowerSeries.coeff 1 (irrSepGenSeries 1 1 x y u 1) = u * x * y := by
  rw [← irrFourRecordSeries_def, irrFourRecordSeries_coeff_one]; ring

/-- Degree-`2` coefficient of $I(t, 1, 1, x, y, u, 1)$. -/
theorem irrTripleLmaxRmaxLmin_coeff_two (x y u : R) :
    PowerSeries.coeff 2 (irrSepGenSeries 1 1 x y u 1) = u ^ 2 * x * y ^ 2 := by
  rw [← irrFourRecordSeries_def, irrFourRecordSeries_coeff_two]; ring

/-- Degree-`3` coefficient of $I(t, 1, 1, x, y, u, 1)$. -/
theorem irrTripleLmaxRmaxLmin_coeff_three (x y u : R) :
    PowerSeries.coeff 3 (irrSepGenSeries 1 1 x y u 1) =
      u ^ 3 * x * y ^ 3 + u ^ 2 * x ^ 2 * y ^ 2 + u ^ 2 * x * y ^ 2 := by
  rw [← irrFourRecordSeries_def, irrFourRecordSeries_coeff_three]; ring

/-- Degree-`4` coefficient of $I(t, 1, 1, x, y, u, 1)$. -/
theorem irrTripleLmaxRmaxLmin_coeff_four (x y u : R) :
    PowerSeries.coeff 4 (irrSepGenSeries 1 1 x y u 1) =
      u ^ 4 * x * y ^ 4 + u ^ 3 * x ^ 2 * y ^ 3 + u ^ 3 * x ^ 2 * y ^ 2 +
        u ^ 2 * x ^ 3 * y ^ 2 + 2 * u ^ 3 * x * y ^ 3 + u ^ 2 * x ^ 2 * y ^ 3 +
        u ^ 3 * x * y ^ 2 + u ^ 2 * x ^ 2 * y ^ 2 + u ^ 2 * x * y ^ 3 +
        u ^ 2 * x * y ^ 2 := by
  rw [← irrFourRecordSeries_def, irrFourRecordSeries_coeff_four]; ring

private lemma coeff_three_unadjusted_reducible (x y u v : R) :
    PowerSeries.coeff 3 (sepTripleAuxE x y v * sepGenSeries 1 1 x 1 u v) =
      u * v ^ 3 * x ^ 3 * y + u ^ 2 * v ^ 2 * x ^ 2 * y + u * v ^ 2 * x ^ 3 * y := by
  have hE : sepTripleAuxE x y v =
      redFourRecordSeries x y v 1 + PowerSeries.C (x * y * v) * PowerSeries.X := by
    rw [redFourRecordSeries_def, redTripleLmaxRmaxLmin_eq]; abel
  rw [← sepFourRecordSeries_def, coeff_three_mul_of_constantCoeff_zero (by simp) (by simp), hE,
    map_add, map_add, redFourRecordSeries_coeff_one, redFourRecordSeries_coeff_two,
    coeff_C_mul_X_one, coeff_C_mul_X_of_ne_one _ (by decide), sepFourRecordSeries_coeff_one,
    sepFourRecordSeries_coeff_two]; ring
end CoeffRing

/-- Discrepancy witness for the unadjusted reducible four-record formula
$E(t, x, y, v)\,S(t, x, 1, u, v)$: at $(x, y, u, v) = (2, 1, 1, 1)$ over `ℚ`, the actual
$t^3$-coefficient of `redFourRecordSeries 2 1 1 1` is `16`, whereas the unadjusted product has
$t^3$-coefficient `20`. -/
theorem fourRecord_unadjusted_reducible_discrepancy :
    PowerSeries.coeff 3 (redFourRecordSeries (2 : ℚ) 1 1 1) = 16 ∧
      PowerSeries.coeff 3
        (sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 (2 : ℚ) 1 1 1) = 20 ∧
      redFourRecordSeries (2 : ℚ) 1 1 1 ≠
        sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 (2 : ℚ) 1 1 1 := by
  have h1 : PowerSeries.coeff 3 (redFourRecordSeries (2 : ℚ) 1 1 1) = 16 := by
    rw [redFourRecordSeries_coeff_three]; norm_num
  have h2 : PowerSeries.coeff 3
      (sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 (2 : ℚ) 1 1 1) = 20 := by
    rw [coeff_three_unadjusted_reducible]; norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hc := congrArg (PowerSeries.coeff 3) heq
  rw [h1, h2] at hc; norm_num at hc

/-- Discrepancy witness for the unadjusted total four-record formula
$x y u v X + E(t, x, y, u)\,S(t, 1, y, u, v) + E(t, x, y, v)\,S(t, x, 1, u, v)$: at
$(x, y, u, v) = (2, 1, 1, 1)$ over `ℚ`, the actual $t^3$-coefficient of
`sepFourRecordSeries 2 1 1 1` is `24`, whereas the unadjusted expression has $t^3$-coefficient
`28`. -/
theorem fourRecord_unadjusted_total_discrepancy :
    PowerSeries.coeff 3 (sepFourRecordSeries (2 : ℚ) 1 1 1) = 24 ∧
      PowerSeries.coeff 3
        (PowerSeries.C ((2 : ℚ) * 1 * 1 * 1) * PowerSeries.X +
          sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 1 (1 : ℚ) 1 1 +
          sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 (2 : ℚ) 1 1 1) = 28 ∧
      sepFourRecordSeries (2 : ℚ) 1 1 1 ≠
        PowerSeries.C ((2 : ℚ) * 1 * 1 * 1) * PowerSeries.X +
          sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 1 (1 : ℚ) 1 1 +
          sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 (2 : ℚ) 1 1 1 := by
  have h1 : PowerSeries.coeff 3 (sepFourRecordSeries (2 : ℚ) 1 1 1) = 24 := by
    rw [sepFourRecordSeries_coeff_three]; norm_num
  have h2 : PowerSeries.coeff 3
      (PowerSeries.C ((2 : ℚ) * 1 * 1 * 1) * PowerSeries.X +
        sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 1 (1 : ℚ) 1 1 +
        sepTripleAuxE (2 : ℚ) 1 1 * sepGenSeries 1 1 (2 : ℚ) 1 1 1) = 28 := by
    rw [map_add, ← irrFourRecordSeries_eq (2 : ℚ) 1 1 1, irrFourRecordSeries_coeff_three,
      coeff_three_unadjusted_reducible]; norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hc := congrArg (PowerSeries.coeff 3) heq
  rw [h1, h2] at hc; norm_num at hc

end InitialTermsAndDiscrepancy

end Papers.arxiv_2404_18517

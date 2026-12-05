module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Papers.arxiv_2406_16401.BianeBijection

/-!
# Sign-Imbalance for Permutation Depth and Excedances

This module formalizes the sign-imbalance enumeration for permutations and derangements weighted by
excedance number and permutation depth in *Bijective Enumeration and Sign-Imbalance for Permutation
Depth and Excedances* by Sen-Peng Eu, Tung-Shan Fu, and Yuan-Hsun Lo (`arXiv:2406.16401v1`).

Specializing the four-statistic Jacobi continued fraction at $q = -1$ causes the $q$-integer
$[2]_{-1} = 1 + (-1) = 0$ to vanish, truncating the infinite continued fraction to a rational
generating function of depth at most two:

1. **Permutation sign-imbalance** ($q = -1, p = 1$): the signed generating polynomial over
   $\mathfrak{S}_n$ collapses to $(1 - s t)^{n - 1}$ for all $n \ge 1$.
2. **Derangement sign-imbalance** ($q = -1, p = 0$): the signed generating polynomial
   $F_n(s, t) = \sum_{\sigma \in \mathcal{D}_n} (-1)^{\mathrm{inv}(\sigma)} s^{\mathrm{exc}(\sigma)}
   t^{\mathrm{depth}(\sigma)}$ satisfies the rational generating function identity
   $(1 + (1 + s) t X + s t X^2) \sum_{n \ge 1} F_n(s, t) X^n = -s t X^2$, a two-step linear
   recurrence, an explicit binomial closed form, and the bivariate formal power series identity
   regrouping $\sum_{n \ge 1} F_n(s, t) z^n$ by powers of $t$.

## Main declarations

* `permSignImbalance_functional_eq`, `sum_perm_sign_imbalance_zero`,
  `sum_perm_sign_imbalance_eq_one_sub_pow`, `sum_perm_sign_mul_pow_eq_one_sub_pow`: rational
  generating series and closed-form sign-imbalance $(1 - s t)^{n - 1}$ over $\mathfrak{S}_n$.
* `derangementSignImbalance`, `derangementSignImbalance_def`,
  `derangementSignImbalance_eq_sum_sign`, `derangementSignImbalance_eq_sum_perm_zero_pow`,
  `derangementSignImbalance_zero`, `derangementSignImbalanceUnivariateSeries`,
  `derangementSignImbalanceUnivariateSeries_def`, `coeff_derangementSignImbalanceUnivariateSeries`,
  `derangementSignImbalanceUnivariateSeries_eq_sub_one`, `derangementSignImbalance_functional_eq`,
  `derangementSignImbalance_one`, `derangementSignImbalance_two`,
  `derangementSignImbalance_add_three`: derangement sign-imbalance polynomials $F_n(s, t)$, their
  rational generating series, and their two-step recurrence.
* `derangementSignImbalance_eq_sum`, `derangementDepthCoeff`, `derangementDepthCoeff_def`,
  `derangementDepthCoeff_eq`, `derangementDepthCoeff_eq_zero_of_le`,
  `derangementSignImbalance_eq_sum_derangementDepthCoeff`: closed-form binomial sum for $F_n(s, t)$
  and coefficient extraction of $t^k$.
* `derangementSignImbalance_three` .. `derangementSignImbalance_nine`,
  `derangementDepthCoeff_two` .. `derangementDepthCoeff_nine`: explicit low-order polynomials
  $F_1(s, t), \dots, F_9(s, t)$ and step-by-step depth coefficients for $2 \le n \le 9$.
* `derangementBivariateLHS`, `derangementBivariateLHS_def`, `coeff_derangementBivariateLHS`,
  `derangementBivariateRHS`, `derangementBivariateRHS_def`, `coeff_derangementBivariateRHS`,
  `derangementBivariateLHS_eq_derangementBivariateRHS`,
  `hasSum_derangementSignImbalance_bivariate`, `summable_derangementSignImbalance_bivariate`,
  `hasSum_derangementDepth_bivariate`, `summable_derangementDepth_bivariate`,
  `tsum_derangementSignImbalance_bivariate_eq`: topology-free and infinite-sum bivariate formal
  power series identities in `MvPowerSeries (Fin 2) R`.
* `derangementSignImbalance_fin4_witness`, `derangementSignImbalance_fin5_witness`: concrete
  non-degenerate witnesses on `derangements (Fin 4)` and `derangements (Fin 5)`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex`
  (`arXiv:2406.16401v1`, Section 1.2):
  - Theorem 1.3, Equation (1.7), lines 233–238:
    `permSignImbalance_functional_eq`, `sum_perm_sign_imbalance_eq_one_sub_pow`,
    `sum_perm_sign_mul_pow_eq_one_sub_pow`.
  - Equation (1.8) and initial polynomials $F_1, \dots, F_5$, lines 240–252:
    `derangementSignImbalance`, `derangementSignImbalanceUnivariateSeries`,
    `derangementSignImbalance_functional_eq`, `derangementSignImbalance_add_three`,
    `derangementSignImbalance_one` .. `derangementSignImbalance_five`.
  - Table 1, lines 256–274:
    `derangementSignImbalance_two` .. `derangementSignImbalance_nine`,
    `derangementDepthCoeff_two` .. `derangementDepthCoeff_nine`.
  - Theorem 1.4, lines 290–295:
    `derangementSignImbalance_eq_sum`, `derangementDepthCoeff_eq`,
    `derangementBivariateLHS_eq_derangementBivariateRHS`,
    `hasSum_derangementSignImbalance_bivariate`, `hasSum_derangementDepth_bivariate`,
    `tsum_derangementSignImbalance_bivariate_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16401

open scoped PowerSeries
open Equiv (Perm)

/-! ### Permutation sign-imbalance -/

section PermutationSignImbalance

private lemma qInt_neg_one_zero {R : Type*} [CommRing R] :
    QAnalogue.qInt (-1 : R) 0 = 0 := by
  rw [QAnalogue.qInt_def, Finset.range_zero, Finset.sum_empty]

private lemma qInt_neg_one_one {R : Type*} [CommRing R] :
    QAnalogue.qInt (-1 : R) 1 = 1 := by
  rw [QAnalogue.qInt_def, Finset.range_one, Finset.sum_singleton, pow_zero]

private lemma qInt_neg_one_two {R : Type*} [CommRing R] :
    QAnalogue.qInt (-1 : R) 2 = 0 := by
  rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  ring

/-- Rational functional equation for the $(q, p) = (-1, 1)$ specialization of `permWeightSeries`
in `R⟦X⟧`: $(1 - (1 - s t) X) \sum_{n \ge 0} (\sum_{\sigma \in \mathfrak{S}_n}
(-1)^{\mathrm{inv}(\sigma)} s^{\mathrm{exc}(\sigma)} t^{\mathrm{depth}(\sigma)}) X^n = 1 + s t X$.
-/
theorem permSignImbalance_functional_eq {R : Type*} [CommRing R] (s t : R) :
    (1 - PowerSeries.C (1 - s * t) * PowerSeries.X) * permWeightSeries (-1 : R) 1 s t =
      1 + PowerSeries.C (s * t) * PowerSeries.X := by
  let γ : ℕ → R := fun h ↦
    ((1 + s) * QAnalogue.qInt (-1 : R) h + (1 : R) * (-1 : R) ^ h) * ((-1 : R) * t) ^ h
  let lam : ℕ → R := fun h ↦
    s * QAnalogue.qInt (-1 : R) h ^ 2 * ((-1 : R) * t) ^ (2 * h - 1)
  have hser : permWeightSeries (-1 : R) 1 s t = PowerSeries.jacobiFraction γ lam :=
    permWeightSeries_eq_jacobiFraction (-1 : R) 1 s t
  have hlam2 : lam 2 = 0 := by dsimp only [lam]; rw [qInt_neg_one_two]; ring
  have hγ0 : γ 0 = 1 := by dsimp only [γ]; rw [qInt_neg_one_zero]; ring
  have hγ1 : γ 1 = -(s * t) := by dsimp only [γ]; rw [qInt_neg_one_one]; ring
  have hlam1 : lam 1 = -(s * t) := by dsimp only [lam]; rw [qInt_neg_one_one]; ring
  have hj := PowerSeries.jacobiFraction_eq_of_lam_two_eq_zero (γ := γ) (lam := lam) hlam2
  rw [hγ0, hγ1, hlam1] at hj
  have hlhs :
      (1 - PowerSeries.C (1 - s * t) * PowerSeries.X) =
        (1 - (PowerSeries.C (1 : R)) * PowerSeries.X) *
          (1 - PowerSeries.C (-(s * t)) * PowerSeries.X) -
          PowerSeries.C (-(s * t)) * PowerSeries.X ^ 2 := by
    simp only [map_one, map_neg, map_sub]; ring
  have hrhs :
      (1 : R⟦X⟧) - PowerSeries.C (-(s * t)) * PowerSeries.X =
        1 + PowerSeries.C (s * t) * PowerSeries.X := by
    simp only [map_neg]; ring
  rw [hser, hlhs, hj, hrhs]

/-- On `Perm (Fin 0)`, the signed depth-excedance sum equals `1`. -/
theorem sum_perm_sign_imbalance_zero {R : Type*} [CommRing R] (s t : R) :
    (∑ σ : Perm (Fin 0),
        (-1 : R) ^ inversionCount σ * s ^ σ.excedanceCount * t ^ depth σ) = 1 := by
  simp

private lemma coeff_permSignImbalance_succ {R : Type*} [CommRing R] (s t : R) :
    ∀ m : ℕ,
      PowerSeries.coeff (m + 1) (permWeightSeries (-1 : R) 1 s t) = (1 - s * t) ^ m
  | 0 => by
    have h := congrArg (PowerSeries.coeff 1) (permSignImbalance_functional_eq s t)
    have hlhs : PowerSeries.coeff 1
        ((1 - PowerSeries.C (1 - s * t) * PowerSeries.X) *
          permWeightSeries (-1 : R) 1 s t) =
        PowerSeries.coeff 1 (permWeightSeries (-1 : R) 1 s t) -
          (1 - s * t) * PowerSeries.coeff 0 (permWeightSeries (-1 : R) 1 s t) := by
      have hexp :
          (1 - PowerSeries.C (1 - s * t) * PowerSeries.X) *
              permWeightSeries (-1 : R) 1 s t =
            permWeightSeries (-1 : R) 1 s t -
              PowerSeries.C (1 - s * t) *
                (permWeightSeries (-1 : R) 1 s t * PowerSeries.X ^ 1) := by ring
      rw [hexp, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow (permWeightSeries (-1 : R) 1 s t) 1 0]
    have hc0 : PowerSeries.coeff 0 (permWeightSeries (-1 : R) 1 s t) = 1 := by
      rw [coeff_permWeightSeries]
      simp
    have hrhs : PowerSeries.coeff 1 (1 + PowerSeries.C (s * t) * PowerSeries.X) = s * t := by
      simp [PowerSeries.coeff_one]
    rw [hlhs, hc0, hrhs] at h
    rw [pow_zero]
    linear_combination h
  | m + 1 => by
    have ih := coeff_permSignImbalance_succ s t m
    have h := congrArg (PowerSeries.coeff (m + 2)) (permSignImbalance_functional_eq s t)
    have hlhs : PowerSeries.coeff (m + 2)
        ((1 - PowerSeries.C (1 - s * t) * PowerSeries.X) *
          permWeightSeries (-1 : R) 1 s t) =
        PowerSeries.coeff (m + 2) (permWeightSeries (-1 : R) 1 s t) -
          (1 - s * t) * PowerSeries.coeff (m + 1) (permWeightSeries (-1 : R) 1 s t) := by
      have hexp :
          (1 - PowerSeries.C (1 - s * t) * PowerSeries.X) *
              permWeightSeries (-1 : R) 1 s t =
            permWeightSeries (-1 : R) 1 s t -
              PowerSeries.C (1 - s * t) *
                (permWeightSeries (-1 : R) 1 s t * PowerSeries.X ^ 1) := by ring
      rw [hexp, map_sub, PowerSeries.coeff_C_mul,
        show m + 2 = (m + 1) + 1 from rfl,
        PowerSeries.coeff_mul_X_pow (permWeightSeries (-1 : R) 1 s t) 1 (m + 1)]
    have hrhs :
        PowerSeries.coeff (m + 2) (1 + PowerSeries.C (s * t) * PowerSeries.X) = 0 := by
      simp [PowerSeries.coeff_one]
    rw [hlhs, ih, hrhs] at h
    rw [pow_succ']
    linear_combination h

/-- Over any commutative ring `R`, for `1 ≤ n`, the sign-imbalance polynomial of permutations in
`Perm (Fin n)` weighted by excedance count and depth equals `(1 - s * t) ^ (n - 1)`. -/
theorem sum_perm_sign_imbalance_eq_one_sub_pow {R : Type*} [CommRing R] (s t : R) {n : ℕ}
    (hn : 1 ≤ n) :
    (∑ σ : Perm (Fin n),
        (-1 : R) ^ inversionCount σ * s ^ σ.excedanceCount * t ^ depth σ) =
      (1 - s * t) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := coeff_permSignImbalance_succ s t m
  rw [coeff_permWeightSeries] at h
  simpa using h

/-- Sign-character formulation of permutation sign-imbalance: for `1 ≤ n`,
$\sum_{\sigma \in \mathfrak{S}_n} \mathrm{sign}(\sigma)\, s^{\mathrm{exc}(\sigma)}
t^{\mathrm{depth}(\sigma)} = (1 - s t)^{n - 1}$. -/
theorem sum_perm_sign_mul_pow_eq_one_sub_pow {R : Type*} [CommRing R] (s t : R) {n : ℕ}
    (hn : 1 ≤ n) :
    (∑ σ : Perm (Fin n),
        ((Perm.sign σ : ℤ) : R) * s ^ σ.excedanceCount * t ^ depth σ) =
      (1 - s * t) ^ (n - 1) := by
  simp_rw [← neg_one_pow_inversionCount_eq_sign]
  exact sum_perm_sign_imbalance_eq_one_sub_pow s t hn

end PermutationSignImbalance

/-! ### Derangement sign-imbalance, rational generating series, and two-step recurrence -/

section DerangementSignImbalance

/-- The signed excedance-depth polynomial $F_n(s, t) = \sum_{\sigma \in \mathcal{D}_n}
(-1)^{\mathrm{inv}(\sigma)} s^{\mathrm{exc}(\sigma)} t^{\mathrm{depth}(\sigma)}$ over
`derangements (Fin n)`. -/
def derangementSignImbalance {R : Type*} [CommRing R] (s t : R) (n : ℕ) : R :=
  ∑ σ : derangements (Fin n),
    (-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount * t ^ depth σ.1

/-- Definitional expansion of `derangementSignImbalance`. -/
theorem derangementSignImbalance_def {R : Type*} [CommRing R] (s t : R) (n : ℕ) :
    derangementSignImbalance s t n =
      ∑ σ : derangements (Fin n),
        (-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount * t ^ depth σ.1 := by
  rfl

/-- Sign-character expansion of `derangementSignImbalance` via `Perm.sign`. -/
theorem derangementSignImbalance_eq_sum_sign {R : Type*} [CommRing R] (s t : R) (n : ℕ) :
    derangementSignImbalance s t n =
      ∑ σ : derangements (Fin n),
        ((Perm.sign σ.1 : ℤ) : R) * s ^ σ.1.excedanceCount * t ^ depth σ.1 := by
  rw [derangementSignImbalance_def]
  simp_rw [neg_one_pow_inversionCount_eq_sign]

private lemma fixedPointCount_eq_zero_iff_mem_derangements {n : ℕ} (σ : Perm (Fin n)) :
    σ.fixedPointCount = 0 ↔ σ ∈ derangements (Fin n) := by
  rw [Equiv.Perm.fixedPointCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x hx ↦ h x (Equiv.Perm.mem_fixedPointFinset_iff.mpr hx),
    fun h x hx ↦ h x (Equiv.Perm.mem_fixedPointFinset_iff.mp hx)⟩

/-- Bridge from `derangementSignImbalance` to the $(q, p) = (-1, 0)$ specialization of the
four-statistic sum over `Perm (Fin n)` using `0 ^ σ.fixedPointCount`. -/
theorem derangementSignImbalance_eq_sum_perm_zero_pow {R : Type*} [CommRing R]
    (s t : R) (n : ℕ) :
    derangementSignImbalance s t n =
      ∑ σ : Perm (Fin n),
        (-1 : R) ^ inversionCount σ * (0 : R) ^ σ.fixedPointCount *
          s ^ σ.excedanceCount * t ^ depth σ := by
  have hsub := Finset.sum_subtype (Finset.univ.filter (· ∈ derangements (Fin n)))
    (p := (· ∈ derangements (Fin n))) (F := inferInstanceAs (Fintype (derangements (Fin n))))
    (by simp)
    (fun σ : Perm (Fin n) ↦ (-1 : R) ^ inversionCount σ * s ^ σ.excedanceCount * t ^ depth σ)
  rw [derangementSignImbalance_def, ← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [zero_pow_eq]
  simp only [fixedPointCount_eq_zero_iff_mem_derangements]
  split_ifs <;> ring

/-- On `derangements (Fin 0)`, the empty permutation contributes `1`. -/
@[simp, grind =]
theorem derangementSignImbalance_zero {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 0 = 1 := by
  rw [derangementSignImbalance_eq_sum_perm_zero_pow, Fintype.sum_subsingleton _ (1 : Perm (Fin 0)),
    inversionCount_one, Equiv.Perm.excedanceCount_one, depth_one]
  have hfix : (1 : Perm (Fin 0)).fixedPointCount = 0 := by
    rw [fixedPointCount_eq_zero_iff_mem_derangements, mem_derangements_iff_fixedPoints_eq_empty]
    exact Set.eq_empty_of_isEmpty _
  rw [hfix]
  ring

/-- Ordinary generating series $\sum_{n \ge 1} F_n(s, t) X^n$ in `R⟦X⟧` of derangement
sign-imbalance polynomials with zero constant term. -/
noncomputable def derangementSignImbalanceUnivariateSeries {R : Type*} [CommRing R]
    (s t : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else derangementSignImbalance s t n

/-- Definitional expansion of `derangementSignImbalanceUnivariateSeries`. -/
theorem derangementSignImbalanceUnivariateSeries_def {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalanceUnivariateSeries s t =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else derangementSignImbalance s t n := by
  rfl

/-- Degree-`n` coefficient of `derangementSignImbalanceUnivariateSeries s t`. -/
@[simp, grind =]
theorem coeff_derangementSignImbalanceUnivariateSeries {R : Type*} [CommRing R]
    (s t : R) (n : ℕ) :
    PowerSeries.coeff n (derangementSignImbalanceUnivariateSeries s t) =
      if n = 0 then 0 else derangementSignImbalance s t n := by
  rw [derangementSignImbalanceUnivariateSeries_def, PowerSeries.coeff_mk]

/-- `derangementSignImbalanceUnivariateSeries s t` equals `permWeightSeries (-1) 0 s t - 1`. -/
theorem derangementSignImbalanceUnivariateSeries_eq_sub_one {R : Type*} [CommRing R]
    (s t : R) :
    derangementSignImbalanceUnivariateSeries s t = permWeightSeries (-1 : R) 0 s t - 1 := by
  ext n
  rw [coeff_derangementSignImbalanceUnivariateSeries, map_sub, coeff_permWeightSeries,
    ← derangementSignImbalance_eq_sum_perm_zero_pow, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- Rational functional equation for `derangementSignImbalanceUnivariateSeries` in `R⟦X⟧`:
$(1 + (1 + s) t X + s t X^2) \sum_{n \ge 1} F_n(s, t) X^n = -s t X^2$. -/
theorem derangementSignImbalance_functional_eq {R : Type*} [CommRing R] (s t : R) :
    (1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
        PowerSeries.C (s * t) * PowerSeries.X ^ 2) *
      derangementSignImbalanceUnivariateSeries s t =
      -PowerSeries.C (s * t) * PowerSeries.X ^ 2 := by
  let γ : ℕ → R := fun h ↦
    ((1 + s) * QAnalogue.qInt (-1 : R) h + (0 : R) * (-1 : R) ^ h) * ((-1 : R) * t) ^ h
  let lam : ℕ → R := fun h ↦
    s * QAnalogue.qInt (-1 : R) h ^ 2 * ((-1 : R) * t) ^ (2 * h - 1)
  have hser : permWeightSeries (-1 : R) 0 s t = PowerSeries.jacobiFraction γ lam :=
    permWeightSeries_eq_jacobiFraction (-1 : R) 0 s t
  have hlam2 : lam 2 = 0 := by dsimp only [lam]; rw [qInt_neg_one_two]; ring
  have hγ0 : γ 0 = 0 := by dsimp only [γ]; rw [qInt_neg_one_zero]; ring
  have hγ1 : γ 1 = -((1 + s) * t) := by dsimp only [γ]; rw [qInt_neg_one_one]; ring
  have hlam1 : lam 1 = -(s * t) := by dsimp only [lam]; rw [qInt_neg_one_one]; ring
  have hj := PowerSeries.jacobiFraction_eq_of_lam_two_eq_zero (γ := γ) (lam := lam) hlam2
  rw [hγ0, hγ1, hlam1] at hj
  have hlhs :
      (1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
          PowerSeries.C (s * t) * PowerSeries.X ^ 2) =
        (1 - PowerSeries.C (0 : R) * PowerSeries.X) *
          (1 - PowerSeries.C (-((1 + s) * t)) * PowerSeries.X) -
          PowerSeries.C (-(s * t)) * PowerSeries.X ^ 2 := by
    simp only [map_zero, map_neg]; ring
  rw [derangementSignImbalanceUnivariateSeries_eq_sub_one, mul_sub, mul_one, hser]
  calc
    (1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
        PowerSeries.C (s * t) * PowerSeries.X ^ 2) * PowerSeries.jacobiFraction γ lam -
      (1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
        PowerSeries.C (s * t) * PowerSeries.X ^ 2)
      = (1 - PowerSeries.C (-((1 + s) * t)) * PowerSeries.X) -
          (1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
            PowerSeries.C (s * t) * PowerSeries.X ^ 2) := by rw [hlhs, hj, ← hlhs]
    _ = -PowerSeries.C (s * t) * PowerSeries.X ^ 2 := by simp only [map_neg]; ring

private lemma coeff_quad_mul_univariate {R : Type*} [CommRing R] (s t : R) (n : ℕ) :
    PowerSeries.coeff n
      ((1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
          PowerSeries.C (s * t) * PowerSeries.X ^ 2) *
        derangementSignImbalanceUnivariateSeries s t) =
      PowerSeries.coeff n (derangementSignImbalanceUnivariateSeries s t) +
        (1 + s) * t *
          (if 1 ≤ n then
            PowerSeries.coeff (n - 1) (derangementSignImbalanceUnivariateSeries s t) else 0) +
        s * t *
          (if 2 ≤ n then
            PowerSeries.coeff (n - 2) (derangementSignImbalanceUnivariateSeries s t) else 0) := by
  let G := derangementSignImbalanceUnivariateSeries s t
  have hexp :
      (1 + PowerSeries.C ((1 + s) * t) * PowerSeries.X +
          PowerSeries.C (s * t) * PowerSeries.X ^ 2) * G =
        G + PowerSeries.C ((1 + s) * t) * (G * PowerSeries.X ^ 1) +
          PowerSeries.C (s * t) * (G * PowerSeries.X ^ 2) := by ring
  rw [hexp, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']

/-- At `n = 1`, there are no derangements on `Fin 1`, so `derangementSignImbalance s t 1 = 0`. -/
@[simp, grind =]
theorem derangementSignImbalance_one {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 1 = 0 := by
  have h := congrArg (PowerSeries.coeff 1) (derangementSignImbalance_functional_eq s t)
  rw [coeff_quad_mul_univariate] at h
  have hrhs : PowerSeries.coeff 1 (-PowerSeries.C (s * t) * PowerSeries.X ^ 2) = 0 := by
    have : -PowerSeries.C (s * t) * PowerSeries.X ^ 2 =
        PowerSeries.C (-(s * t)) * (1 * PowerSeries.X ^ 2) := by simp only [map_neg]; ring
    rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    norm_num
  rw [hrhs] at h
  norm_num [coeff_derangementSignImbalanceUnivariateSeries] at h
  exact h

/-- At `n = 2`, the unique derangement `(0 1)` gives `derangementSignImbalance s t 2 = -s * t`. -/
theorem derangementSignImbalance_two {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 2 = -s * t := by
  have h := congrArg (PowerSeries.coeff 2) (derangementSignImbalance_functional_eq s t)
  rw [coeff_quad_mul_univariate] at h
  have hrhs : PowerSeries.coeff 2 (-PowerSeries.C (s * t) * PowerSeries.X ^ 2) = -s * t := by
    have : -PowerSeries.C (s * t) * PowerSeries.X ^ 2 =
        PowerSeries.C (-s * t) * (1 * PowerSeries.X ^ 2) := by simp only [map_neg, map_mul]; ring
    rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    simp
  rw [hrhs] at h
  norm_num [coeff_derangementSignImbalanceUnivariateSeries, derangementSignImbalance_one] at h
  linear_combination h

/-- Two-step linear recurrence for `derangementSignImbalance`: for all `m : ℕ`,
$F_{m + 3}(s, t) = -(1 + s) t F_{m + 2}(s, t) - s t F_{m + 1}(s, t)$. -/
theorem derangementSignImbalance_add_three {R : Type*} [CommRing R] (s t : R) (m : ℕ) :
    derangementSignImbalance s t (m + 3) =
      -(1 + s) * t * derangementSignImbalance s t (m + 2) -
        s * t * derangementSignImbalance s t (m + 1) := by
  have h := congrArg (PowerSeries.coeff (m + 3)) (derangementSignImbalance_functional_eq s t)
  rw [coeff_quad_mul_univariate] at h
  have hrhs : PowerSeries.coeff (m + 3) (-PowerSeries.C (s * t) * PowerSeries.X ^ 2) = 0 := by
    have : -PowerSeries.C (s * t) * PowerSeries.X ^ 2 =
        PowerSeries.C (-s * t) * (1 * PowerSeries.X ^ 2) := by simp only [map_neg, map_mul]; ring
    rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    have hm2 : 2 ≤ m + 3 := by omega
    simp [hm2, PowerSeries.coeff_one]
  rw [hrhs] at h
  have h1 : 1 ≤ m + 3 := by omega
  have h2 : 2 ≤ m + 3 := by omega
  have hn0 : m + 3 ≠ 0 := by omega
  have hn1 : m + 3 - 1 = m + 2 := by omega
  have hn2 : m + 3 - 2 = m + 1 := by omega
  simp only [h1, h2, ↓reduceIte, hn1, hn2, coeff_derangementSignImbalanceUnivariateSeries, hn0,
    Nat.succ_ne_zero] at h
  linear_combination h

end DerangementSignImbalance

/-! ### Closed-form binomial sum, depth-coefficient polynomials, and low-order evaluations -/

section ClosedFormAndTable

private def derangementClosedTerm {R : Type*} [CommRing R] (s t : R) (n i : ℕ) : R :=
  (-1 : R) ^ (n - 1 - i) * ((n - 2 - i).choose i : R) *
    s ^ (1 + i) * (1 + s) ^ (n - 2 - 2 * i) * t ^ (n - 1 - i)

private lemma derangementSignImbalance_eq_sum_aux {R : Type*} [CommRing R] (s t : R) :
    ∀ n : ℕ, 1 ≤ n →
      derangementSignImbalance s t n =
        ∑ i ∈ Finset.range (n / 2), derangementClosedTerm s t n i
  | 0, hn => by omega
  | 1, _ => by simp
  | 2, _ => by
    rw [derangementSignImbalance_two, show (2 : ℕ) / 2 = 1 from rfl, Finset.range_one,
      Finset.sum_singleton]
    dsimp only [derangementClosedTerm]
    norm_num
  | 3, _ => by
    have h3 := derangementSignImbalance_add_three s t 0
    rw [derangementSignImbalance_two, derangementSignImbalance_one] at h3
    rw [h3, show (3 : ℕ) / 2 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
    dsimp only [derangementClosedTerm]
    norm_num
    ring
  | m + 4, _ => by
    have ih1 := derangementSignImbalance_eq_sum_aux s t (m + 3) (by omega)
    have ih2 := derangementSignImbalance_eq_sum_aux s t (m + 2) (by omega)
    rw [show m + 4 = (m + 1) + 3 from by omega, derangementSignImbalance_add_three s t (m + 1)]
    rw [show (m + 1) + 2 = m + 3 from by omega, show (m + 1) + 1 = m + 2 from by omega, ih1, ih2]
    let f1 : ℕ → R := fun i ↦
      (-1 : R) ^ (m + 3 - i) * ((m + 1 - i).choose i : R) *
        s ^ (1 + i) * (1 + s) ^ (m + 2 - 2 * i) * t ^ (m + 3 - i)
    have hmul1 :
        -(1 + s) * t * (∑ i ∈ Finset.range ((m + 3) / 2), derangementClosedTerm s t (m + 3) i) =
          ∑ i ∈ Finset.range (((m + 1) + 3) / 2), f1 i := by
      rw [Finset.mul_sum]
      have hterm1 :
          (∑ i ∈ Finset.range ((m + 3) / 2),
              -(1 + s) * t * derangementClosedTerm s t (m + 3) i) =
            ∑ i ∈ Finset.range ((m + 3) / 2), f1 i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        dsimp only [derangementClosedTerm, f1]
        have he1 : m + 3 - i = (m + 3 - 1 - i) + 1 := by omega
        have he2 : m + 2 - 2 * i = (m + 3 - 2 - 2 * i) + 1 := by omega
        have he3 : m + 3 - 2 - i = m + 1 - i := by omega
        rw [he1, he2, he3, pow_succ, pow_succ, pow_succ]
        ring
      rw [hterm1]
      have hdiv : ((m + 1) + 3) / 2 = (m + 3) / 2 ∨ ((m + 1) + 3) / 2 = (m + 3) / 2 + 1 := by
        omega
      rcases hdiv with hdiv | hdiv
      · rw [hdiv]
      · rw [hdiv, Finset.sum_range_succ]
        have hlt : m + 1 - (m + 3) / 2 < (m + 3) / 2 := by omega
        have hzero : f1 ((m + 3) / 2) = 0 := by
          dsimp only [f1]
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
          ring
        rw [hzero, add_zero]
    let f2 : ℕ → R := fun j ↦
      (-1 : R) ^ (m + 3 - (j + 1)) * ((m - j).choose j : R) *
        s ^ (1 + (j + 1)) * (1 + s) ^ (m + 2 - 2 * (j + 1)) * t ^ (m + 3 - (j + 1))
    have hmul2 :
        -(s * t * ∑ j ∈ Finset.range ((m + 2) / 2), derangementClosedTerm s t (m + 2) j) =
          ∑ j ∈ Finset.range ((m + 2) / 2), f2 j := by
      rw [show -(s * t * ∑ j ∈ Finset.range ((m + 2) / 2), derangementClosedTerm s t (m + 2) j) =
          (-s * t) * ∑ j ∈ Finset.range ((m + 2) / 2), derangementClosedTerm s t (m + 2) j
        from by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      dsimp only [derangementClosedTerm, f2]
      have he1 : m + 3 - (j + 1) = (m + 2 - 1 - j) + 1 := by omega
      have he2 : 1 + (j + 1) = (1 + j) + 1 := by omega
      have he3 : m + 2 - 2 * (j + 1) = m + 2 - 2 - 2 * j := by omega
      have he4 : m + 2 - 2 - j = m - j := by omega
      rw [he1, he2, he3, he4, pow_succ, pow_succ, pow_succ]
      ring
    rw [sub_eq_add_neg, hmul1, hmul2]
    have hdiv2 : ((m + 1) + 3) / 2 = (m + 2) / 2 + 1 := by omega
    rw [hdiv2, Finset.sum_range_succ' f1, Finset.sum_range_succ' (derangementClosedTerm s t _)]
    have hf0 : f1 0 = derangementClosedTerm s t ((m + 1) + 3) 0 := by
      dsimp only [f1, derangementClosedTerm]
      have h1 : (m + 1) + 3 - 1 - 0 = m + 3 := by omega
      have h2 : (m + 1) + 3 - 2 - 0 = m + 2 := by omega
      rw [h1, h2]
      simp
    have hcomb :
        (∑ k ∈ Finset.range ((m + 2) / 2), f1 (k + 1)) +
          ∑ j ∈ Finset.range ((m + 2) / 2), f2 j =
          ∑ k ∈ Finset.range ((m + 2) / 2), derangementClosedTerm s t ((m + 1) + 3) (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      dsimp only [f1, f2, derangementClosedTerm]
      have hc1 : m + 1 - (j + 1) = m - j := by omega
      have hc2 : (m + 1) + 3 - 2 - (j + 1) = (m - j) + 1 := by omega
      have hc3 : (m + 1) + 3 - 1 - (j + 1) = m + 3 - (j + 1) := by omega
      have hc4 : (m + 1) + 3 - 2 - 2 * (j + 1) = m + 2 - 2 * (j + 1) := by omega
      rw [hc1, hc2, hc3, hc4, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hf0, add_right_comm, hcomb]

/-- Closed-form binomial sum for `derangementSignImbalance`: for `1 ≤ n`,
$$F_n(s, t) = \sum_{i = 0}^{\lfloor n / 2 \rfloor - 1}
(-1)^{n - 1 - i} \binom{n - 2 - i}{i} s^{1 + i} (1 + s)^{n - 2 - 2 i} t^{n - 1 - i}.$$ -/
theorem derangementSignImbalance_eq_sum {R : Type*} [CommRing R] (s t : R) {n : ℕ}
    (hn : 1 ≤ n) :
    derangementSignImbalance s t n =
      ∑ i ∈ Finset.range (n / 2),
        (-1 : R) ^ (n - 1 - i) * ((n - 2 - i).choose i : R) *
          s ^ (1 + i) * (1 + s) ^ (n - 2 - 2 * i) * t ^ (n - 1 - i) :=
  derangementSignImbalance_eq_sum_aux s t n hn

/-- Coefficient of $t^k$ in $F_n(s, t)$, defined combinatorially as the signed excedance sum over
derangements $\sigma \in \mathcal{D}_n$ of depth $k$. -/
def derangementDepthCoeff {R : Type*} [CommRing R] (s : R) (n k : ℕ) : R :=
  ∑ σ : derangements (Fin n),
    if depth σ.1 = k then (-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount else 0

/-- Definitional expansion of `derangementDepthCoeff`. -/
theorem derangementDepthCoeff_def {R : Type*} [CommRing R] (s : R) (n k : ℕ) :
    derangementDepthCoeff s n k =
      ∑ σ : derangements (Fin n),
        if depth σ.1 = k then (-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount else 0 := by
  rfl

private lemma coeff_derangementSignImbalance_poly {R : Type*} [CommRing R] (s : R) (n k : ℕ) :
    (derangementSignImbalance (Polynomial.C s) Polynomial.X n).coeff k =
      derangementDepthCoeff s n k := by
  rw [← Polynomial.lcoeff_apply, derangementSignImbalance_def, derangementDepthCoeff_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.lcoeff_apply]
  have hcast :
      (-1 : Polynomial R) ^ inversionCount σ.1 * (Polynomial.C s) ^ σ.1.excedanceCount *
        Polynomial.X ^ depth σ.1 =
        Polynomial.C ((-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount) *
          Polynomial.X ^ depth σ.1 := by
    simp [map_mul, map_pow]
  rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases eq_or_ne (depth σ.1) k with hk | hk
  · simp [hk]
  · simp [hk, hk.symm]

/-- Exact closed form of the depth-$k$ derangement sign-imbalance polynomial
`derangementDepthCoeff s n k` for `1 ≤ n`: equal to
$(-1)^k \binom{k - 1}{n - 1 - k} s^{n - k} (1 + s)^{2 k - n}$ when
`1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k`, and `0` otherwise. -/
theorem derangementDepthCoeff_eq {R : Type*} [CommRing R] (s : R) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    derangementDepthCoeff s n k =
      if 1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k then
        (-1 : R) ^ k * ((k - 1).choose (n - 1 - k) : R) * s ^ (n - k) *
          (1 + s) ^ (2 * k - n)
      else 0 := by
  rw [← coeff_derangementSignImbalance_poly,
    derangementSignImbalance_eq_sum (Polynomial.C s) Polynomial.X hn,
    ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ i ∈ Finset.range (n / 2),
      Polynomial.lcoeff R k
        ((-1 : Polynomial R) ^ (n - 1 - i) * (((n - 2 - i).choose i : ℕ) : Polynomial R) *
          (Polynomial.C s) ^ (1 + i) * (1 + Polynomial.C s) ^ (n - 2 - 2 * i) *
          Polynomial.X ^ (n - 1 - i)) =
        if k = n - 1 - i then
          (-1 : R) ^ (n - 1 - i) * ((n - 2 - i).choose i : R) *
            s ^ (1 + i) * (1 + s) ^ (n - 2 - 2 * i)
        else 0 := by
    intro i _
    rw [Polynomial.lcoeff_apply]
    have hC :
        (-1 : Polynomial R) ^ (n - 1 - i) * (((n - 2 - i).choose i : ℕ) : Polynomial R) *
            (Polynomial.C s) ^ (1 + i) * (1 + Polynomial.C s) ^ (n - 2 - 2 * i) *
            Polynomial.X ^ (n - 1 - i) =
          Polynomial.C ((-1 : R) ^ (n - 1 - i) * ((n - 2 - i).choose i : R) *
              s ^ (1 + i) * (1 + s) ^ (n - 2 - 2 * i)) *
            Polynomial.X ^ (n - 1 - i) := by
      simp [map_mul, map_pow, map_add]
    rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : 1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k
  · rw [ite_eq_left hcond]
    have hi_mem : n - 1 - k ∈ Finset.range (n / 2) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (n - 1 - k)]
    · have hk : k = n - 1 - (n - 1 - k) := by omega
      rw [ite_eq_left hk]
      have e1 : n - 1 - (n - 1 - k) = k := by omega
      have e2 : n - 2 - (n - 1 - k) = k - 1 := by omega
      have e3 : 1 + (n - 1 - k) = n - k := by omega
      have e4 : n - 2 - 2 * (n - 1 - k) = 2 * k - n := by omega
      rw [e1, e2, e3, e4]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hkne : k ≠ n - 1 - i := by omega
      rw [ite_eq_right hkne]
    · intro hnot
      exact absurd hi_mem hnot
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hkne : k ≠ n - 1 - i := by omega
    rw [ite_eq_right hkne]

/-- Cancellation of large-depth derangements: for `1 ≤ n` and `n ≤ k`, the signed excedance sum
over derangements of `Fin n` of depth `k` vanishes. -/
theorem derangementDepthCoeff_eq_zero_of_le {R : Type*} [CommRing R] (s : R) {n k : ℕ}
    (hn : 1 ≤ n) (hk : n ≤ k) :
    derangementDepthCoeff s n k = 0 := by
  rw [derangementDepthCoeff_eq s hn k, ite_eq_right (by omega)]

/-- Decomposition of $F_n(s, t)$ into powers $t^0, \dots, t^{n - 1}$ for `1 ≤ n`:
$F_n(s, t) = \sum_{k = 0}^{n - 1} \mathrm{derangementDepthCoeff}(s, n, k)\, t^k$. -/
theorem derangementSignImbalance_eq_sum_derangementDepthCoeff {R : Type*} [CommRing R]
    (s t : R) {n : ℕ} (hn : 1 ≤ n) :
    derangementSignImbalance s t n =
      ∑ k ∈ Finset.range n, derangementDepthCoeff s n k * t ^ k := by
  let P : Polynomial R := derangementSignImbalance (Polynomial.C s) Polynomial.X n
  have heval : Polynomial.evalRingHom t P = derangementSignImbalance s t n := by
    dsimp only [P]
    rw [derangementSignImbalance_def, derangementSignImbalance_def, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Polynomial.coe_evalRingHom]
  have hP : P = ∑ k ∈ Finset.range n, Polynomial.C (derangementDepthCoeff s n k) *
      Polynomial.X ^ k := by
    ext k
    rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum, Polynomial.lcoeff_apply]
    have hck : P.coeff k = derangementDepthCoeff s n k := coeff_derangementSignImbalance_poly s n k
    rw [hck]
    by_cases hkn : k < n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (Ne.symm hjk), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hkn) hnot
    · rw [derangementDepthCoeff_eq_zero_of_le s hn (not_lt.mp hkn)]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hkj : k ≠ j := by omega
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right hkj, mul_zero]
  rw [← heval, hP, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coe_evalRingHom]

/-- Explicit evaluation of $F_3(s, t) = s (1 + s) t^2$. -/
theorem derangementSignImbalance_three {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 3 = s * (1 + s) * t ^ 2 := by
  have h := derangementSignImbalance_add_three s t 0
  rw [derangementSignImbalance_two, derangementSignImbalance_one] at h
  linear_combination h

/-- Explicit evaluation of $F_4(s, t) = s^2 t^2 - s (1 + s)^2 t^3$. -/
theorem derangementSignImbalance_four {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 4 = s ^ 2 * t ^ 2 - s * (1 + s) ^ 2 * t ^ 3 := by
  have h := derangementSignImbalance_add_three s t 1
  rw [show (1 : ℕ) + 3 = 4 from rfl, show (1 : ℕ) + 2 = 3 from rfl,
    show (1 : ℕ) + 1 = 2 from rfl, derangementSignImbalance_three,
    derangementSignImbalance_two] at h
  linear_combination h

/-- Explicit evaluation of $F_5(s, t) = -2 s^2 (1 + s) t^3 + s (1 + s)^3 t^4$. -/
theorem derangementSignImbalance_five {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 5 =
      -2 * s ^ 2 * (1 + s) * t ^ 3 + s * (1 + s) ^ 3 * t ^ 4 := by
  have h := derangementSignImbalance_add_three s t 2
  rw [show (2 : ℕ) + 3 = 5 from rfl, show (2 : ℕ) + 2 = 4 from rfl,
    show (2 : ℕ) + 1 = 3 from rfl, derangementSignImbalance_four,
    derangementSignImbalance_three] at h
  linear_combination h

/-- Explicit evaluation of $F_6(s, t) = -s^3 t^3 + 3 s^2 (1 + s)^2 t^4 - s (1 + s)^4 t^5$. -/
theorem derangementSignImbalance_six {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 6 =
      -s ^ 3 * t ^ 3 + 3 * s ^ 2 * (1 + s) ^ 2 * t ^ 4 - s * (1 + s) ^ 4 * t ^ 5 := by
  have h := derangementSignImbalance_add_three s t 3
  rw [show (3 : ℕ) + 3 = 6 from rfl, show (3 : ℕ) + 2 = 5 from rfl,
    show (3 : ℕ) + 1 = 4 from rfl, derangementSignImbalance_five,
    derangementSignImbalance_four] at h
  linear_combination h

/-- Explicit evaluation of
$F_7(s, t) = 3 s^3 (1 + s) t^4 - 4 s^2 (1 + s)^3 t^5 + s (1 + s)^5 t^6$. -/
theorem derangementSignImbalance_seven {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 7 =
      3 * s ^ 3 * (1 + s) * t ^ 4 - 4 * s ^ 2 * (1 + s) ^ 3 * t ^ 5 +
        s * (1 + s) ^ 5 * t ^ 6 := by
  have h := derangementSignImbalance_add_three s t 4
  rw [show (4 : ℕ) + 3 = 7 from rfl, show (4 : ℕ) + 2 = 6 from rfl,
    show (4 : ℕ) + 1 = 5 from rfl, derangementSignImbalance_six,
    derangementSignImbalance_five] at h
  linear_combination h

/-- Explicit evaluation of
$F_8(s, t) = s^4 t^4 - 6 s^3 (1 + s)^2 t^5 + 5 s^2 (1 + s)^4 t^6 - s (1 + s)^6 t^7$. -/
theorem derangementSignImbalance_eight {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 8 =
      s ^ 4 * t ^ 4 - 6 * s ^ 3 * (1 + s) ^ 2 * t ^ 5 +
        5 * s ^ 2 * (1 + s) ^ 4 * t ^ 6 - s * (1 + s) ^ 6 * t ^ 7 := by
  have h := derangementSignImbalance_add_three s t 5
  rw [show (5 : ℕ) + 3 = 8 from rfl, show (5 : ℕ) + 2 = 7 from rfl,
    show (5 : ℕ) + 1 = 6 from rfl, derangementSignImbalance_seven,
    derangementSignImbalance_six] at h
  linear_combination h

/-- Explicit evaluation of $F_9(s, t) = -4 s^4 (1 + s) t^5 + 10 s^3 (1 + s)^3 t^6
- 6 s^2 (1 + s)^5 t^7 + s (1 + s)^7 t^8$. -/
theorem derangementSignImbalance_nine {R : Type*} [CommRing R] (s t : R) :
    derangementSignImbalance s t 9 =
      -4 * s ^ 4 * (1 + s) * t ^ 5 + 10 * s ^ 3 * (1 + s) ^ 3 * t ^ 6 -
        6 * s ^ 2 * (1 + s) ^ 5 * t ^ 7 + s * (1 + s) ^ 7 * t ^ 8 := by
  have h := derangementSignImbalance_add_three s t 6
  rw [show (6 : ℕ) + 3 = 9 from rfl, show (6 : ℕ) + 2 = 8 from rfl,
    show (6 : ℕ) + 1 = 7 from rfl, derangementSignImbalance_eight,
    derangementSignImbalance_seven] at h
  linear_combination h

private lemma eval_depthCoeff {R : Type*} [CommRing R] (s : R) {n k c : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k) (hc : (k - 1).choose (n - 1 - k) = c) :
    derangementDepthCoeff s n k =
      (-1 : R) ^ k * (c : R) * s ^ (n - k) * (1 + s) ^ (2 * k - n) := by
  rw [derangementDepthCoeff_eq s hn k, ite_eq_left hk, hc]

private lemma eval_depthCoeff_zero {R : Type*} [CommRing R] (s : R) {n k : ℕ} (hn : 1 ≤ n)
    (hk : ¬ (1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k)) :
    derangementDepthCoeff s n k = 0 := by
  rw [derangementDepthCoeff_eq s hn k, ite_eq_right hk]

/-- Depth-coefficient profile of `derangements (Fin 2)`. -/
theorem derangementDepthCoeff_two {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 2 0 = 0 ∧
      derangementDepthCoeff s 2 1 = -s ∧
      ∀ k, 2 ≤ k → derangementDepthCoeff s 2 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega), ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 3)`. -/
theorem derangementDepthCoeff_three {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 3 0 = 0 ∧
      derangementDepthCoeff s 3 1 = 0 ∧
      derangementDepthCoeff s 3 2 = s * (1 + s) ∧
      ∀ k, 3 ≤ k → derangementDepthCoeff s 3 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 4)`. -/
theorem derangementDepthCoeff_four {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 4 0 = 0 ∧
      derangementDepthCoeff s 4 1 = 0 ∧
      derangementDepthCoeff s 4 2 = s ^ 2 ∧
      derangementDepthCoeff s 4 3 = -s * (1 + s) ^ 2 ∧
      ∀ k, 4 ≤ k → derangementDepthCoeff s 4 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_, ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 5)`. -/
theorem derangementDepthCoeff_five {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 5 0 = 0 ∧
      derangementDepthCoeff s 5 1 = 0 ∧
      derangementDepthCoeff s 5 2 = 0 ∧
      derangementDepthCoeff s 5 3 = -2 * s ^ 2 * (1 + s) ∧
      derangementDepthCoeff s 5 4 = s * (1 + s) ^ 3 ∧
      ∀ k, 5 ≤ k → derangementDepthCoeff s 5 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_, ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  · rw [eval_depthCoeff s (c := 2) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 6)`. -/
theorem derangementDepthCoeff_six {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 6 0 = 0 ∧
      derangementDepthCoeff s 6 1 = 0 ∧
      derangementDepthCoeff s 6 2 = 0 ∧
      derangementDepthCoeff s 6 3 = -s ^ 3 ∧
      derangementDepthCoeff s 6 4 = 3 * s ^ 2 * (1 + s) ^ 2 ∧
      derangementDepthCoeff s 6 5 = -s * (1 + s) ^ 4 ∧
      ∀ k, 6 ≤ k → derangementDepthCoeff s 6 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_, ?_, ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 3) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 7)`. -/
theorem derangementDepthCoeff_seven {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 7 0 = 0 ∧
      derangementDepthCoeff s 7 1 = 0 ∧
      derangementDepthCoeff s 7 2 = 0 ∧
      derangementDepthCoeff s 7 3 = 0 ∧
      derangementDepthCoeff s 7 4 = 3 * s ^ 3 * (1 + s) ∧
      derangementDepthCoeff s 7 5 = -4 * s ^ 2 * (1 + s) ^ 3 ∧
      derangementDepthCoeff s 7 6 = s * (1 + s) ^ 5 ∧
      ∀ k, 7 ≤ k → derangementDepthCoeff s 7 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_, ?_, ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  · rw [eval_depthCoeff s (c := 3) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 4) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 8)`. -/
theorem derangementDepthCoeff_eight {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 8 0 = 0 ∧
      derangementDepthCoeff s 8 1 = 0 ∧
      derangementDepthCoeff s 8 2 = 0 ∧
      derangementDepthCoeff s 8 3 = 0 ∧
      derangementDepthCoeff s 8 4 = s ^ 4 ∧
      derangementDepthCoeff s 8 5 = -6 * s ^ 3 * (1 + s) ^ 2 ∧
      derangementDepthCoeff s 8 6 = 5 * s ^ 2 * (1 + s) ^ 4 ∧
      derangementDepthCoeff s 8 7 = -s * (1 + s) ^ 6 ∧
      ∀ k, 8 ≤ k → derangementDepthCoeff s 8 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_, ?_, ?_, ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 6) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 5) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

/-- Depth-coefficient profile of `derangements (Fin 9)`. -/
theorem derangementDepthCoeff_nine {R : Type*} [CommRing R] (s : R) :
    derangementDepthCoeff s 9 0 = 0 ∧
      derangementDepthCoeff s 9 1 = 0 ∧
      derangementDepthCoeff s 9 2 = 0 ∧
      derangementDepthCoeff s 9 3 = 0 ∧
      derangementDepthCoeff s 9 4 = 0 ∧
      derangementDepthCoeff s 9 5 = -4 * s ^ 4 * (1 + s) ∧
      derangementDepthCoeff s 9 6 = 10 * s ^ 3 * (1 + s) ^ 3 ∧
      derangementDepthCoeff s 9 7 = -6 * s ^ 2 * (1 + s) ^ 5 ∧
      derangementDepthCoeff s 9 8 = s * (1 + s) ^ 7 ∧
      ∀ k, 9 ≤ k → derangementDepthCoeff s 9 k = 0 := by
  refine ⟨eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega),
    eval_depthCoeff_zero s (by omega) (by omega), ?_, ?_, ?_, ?_,
    fun k hk ↦ derangementDepthCoeff_eq_zero_of_le s (by omega) hk⟩
  · rw [eval_depthCoeff s (c := 4) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 10) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 6) (by omega) (by omega) (by decide)]; push_cast; ring
  · rw [eval_depthCoeff s (c := 1) (by omega) (by omega) (by decide)]; push_cast; ring

end ClosedFormAndTable

/-! ### Bivariate formal power series identity for derangement sign-imbalance -/

section BivariateSeries

/-- Left-hand bivariate formal power series $\sum_{n \ge 1} F_n(s, t) z^n$ in
`MvPowerSeries (Fin 2) R` (with variable `0` representing $z$ and variable `1` representing $t$),
constructed without topological hypotheses via `MvPowerSeries.finSuccEquiv`. -/
noncomputable def derangementBivariateLHS {R : Type*} [CommRing R] (s : R) :
    MvPowerSeries (Fin 2) R :=
  (MvPowerSeries.finSuccEquiv R 1).symm <|
    PowerSeries.mk fun n ↦
      if n = 0 then 0
      else derangementSignImbalance (MvPowerSeries.C s) (MvPowerSeries.X (0 : Fin 1)) n

/-- Definitional expansion of `derangementBivariateLHS`. -/
theorem derangementBivariateLHS_def {R : Type*} [CommRing R] (s : R) :
    derangementBivariateLHS s =
      (MvPowerSeries.finSuccEquiv R 1).symm
        (PowerSeries.mk fun n ↦
          if n = 0 then 0
          else derangementSignImbalance (MvPowerSeries.C s) (MvPowerSeries.X (0 : Fin 1)) n) := by
  rfl

private lemma cons_single_eq_symm_pair (n k : ℕ) :
    (Finsupp.single (0 : Fin 1) k).cons n = Finsupp.equivFunOnFinite.symm ![n, k] := by
  ext j
  fin_cases j
  · simp
  · change (Finsupp.cons n (Finsupp.single (0 : Fin 1) k)) (0 : Fin 1).succ =
      (Finsupp.equivFunOnFinite.symm ![n, k]) 1
    rw [Finsupp.cons_succ]
    simp

private lemma finsindle_fin1_inj {a b : ℕ} :
    Finsupp.single (0 : Fin 1) a = Finsupp.single (0 : Fin 1) b ↔ a = b :=
  ⟨fun h ↦ by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h, fun h ↦ by rw [h]⟩

/-- Coefficient of $z^n t^k$ in `derangementBivariateLHS s`. -/
@[simp]
theorem coeff_derangementBivariateLHS {R : Type*} [CommRing R] (s : R) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n, k]) (derangementBivariateLHS s) =
      if n = 0 then 0 else derangementDepthCoeff s n k := by
  rw [← cons_single_eq_symm_pair, ← MvPowerSeries.coeff_coeff_finSuccEquiv,
    derangementBivariateLHS_def, AlgEquiv.apply_symm_apply, PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, ite_eq_right hn, derangementSignImbalance_def, derangementDepthCoeff_def,
      map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hC :
        (-1 : MvPowerSeries (Fin 1) R) ^ inversionCount σ.1 *
            (MvPowerSeries.C s) ^ σ.1.excedanceCount *
            MvPowerSeries.X (0 : Fin 1) ^ depth σ.1 =
          MvPowerSeries.C ((-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount) *
            MvPowerSeries.X (0 : Fin 1) ^ depth σ.1 := by
      simp [map_mul, map_pow]
    rw [hC, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
    simp only [finsindle_fin1_inj]
    rcases eq_or_ne (depth σ.1) k with hk | hk
    · simp [hk]
    · simp [hk, hk.symm]

/-- Right-hand bivariate formal power series
$\sum_{k \ge 1} (-1)^k (\sum_{i = 0}^{k - 1} \binom{k - 1}{i} s^{1 + i} (1 + s)^{k - 1 - i}
z^{k + 1 + i}) t^k$ in `MvPowerSeries (Fin 2) R` (with variable `0` representing $z$ and variable
`1` representing $t$), constructed without topological hypotheses. -/
noncomputable def derangementBivariateRHS {R : Type*} [CommRing R] (s : R) :
    MvPowerSeries (Fin 2) R :=
  MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) <|
    (MvPowerSeries.finSuccEquiv R 1).symm <|
      PowerSeries.mk fun k ↦
        if k = 0 then 0
        else
          (-1 : MvPowerSeries (Fin 1) R) ^ k *
            ∑ i ∈ Finset.range k,
              ((k - 1).choose i : MvPowerSeries (Fin 1) R) *
                MvPowerSeries.C s ^ (1 + i) *
                (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
                MvPowerSeries.X (0 : Fin 1) ^ (k + 1 + i)

/-- Definitional expansion of `derangementBivariateRHS`. -/
theorem derangementBivariateRHS_def {R : Type*} [CommRing R] (s : R) :
    derangementBivariateRHS s =
      MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1)
        ((MvPowerSeries.finSuccEquiv R 1).symm
          (PowerSeries.mk fun k ↦
            if k = 0 then 0
            else
              (-1 : MvPowerSeries (Fin 1) R) ^ k *
                ∑ i ∈ Finset.range k,
                  ((k - 1).choose i : MvPowerSeries (Fin 1) R) *
                    MvPowerSeries.C s ^ (1 + i) *
                    (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
                    MvPowerSeries.X (0 : Fin 1) ^ (k + 1 + i))) := by
  rfl

private lemma embDomain_swap_symm_pair (k n : ℕ) :
    Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.equivFunOnFinite.symm ![k, n]) =
      Finsupp.equivFunOnFinite.symm ![n, k] := by
  ext j
  fin_cases j <;> simp [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_equiv_apply]

/-- Coefficient of $z^n t^k$ in `derangementBivariateRHS s`. -/
@[simp]
theorem coeff_derangementBivariateRHS {R : Type*} [CommRing R] (s : R) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n, k]) (derangementBivariateRHS s) =
      if 1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k then
        (-1 : R) ^ k * ((k - 1).choose (n - 1 - k) : R) * s ^ (n - k) *
          (1 + s) ^ (2 * k - n)
      else 0 := by
  rw [derangementBivariateRHS_def, ← embDomain_swap_symm_pair k n]
  change MvPowerSeries.coeff
      (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.equivFunOnFinite.symm ![k, n]))
      (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1).toEmbedding _) = _
  rw [MvPowerSeries.coeff_embDomain_rename, ← cons_single_eq_symm_pair k n,
    ← MvPowerSeries.coeff_coeff_finSuccEquiv, AlgEquiv.apply_symm_apply, PowerSeries.coeff_mk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [ite_eq_right hk0, Finset.mul_sum, map_sum]
    have hterm : ∀ i ∈ Finset.range k,
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n)
          ((-1 : MvPowerSeries (Fin 1) R) ^ k *
            (((k - 1).choose i : MvPowerSeries (Fin 1) R) *
              MvPowerSeries.C s ^ (1 + i) *
              (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
              MvPowerSeries.X (0 : Fin 1) ^ (k + 1 + i))) =
          if n = k + 1 + i then
            (-1 : R) ^ k * ((k - 1).choose i : R) * s ^ (1 + i) * (1 + s) ^ (k - 1 - i)
          else 0 := by
      intro i _
      have hC :
          (-1 : MvPowerSeries (Fin 1) R) ^ k *
              (((k - 1).choose i : MvPowerSeries (Fin 1) R) *
                MvPowerSeries.C s ^ (1 + i) *
                (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
                MvPowerSeries.X (0 : Fin 1) ^ (k + 1 + i)) =
            MvPowerSeries.C ((-1 : R) ^ k * ((k - 1).choose i : R) *
                s ^ (1 + i) * (1 + s) ^ (k - 1 - i)) *
              MvPowerSeries.X (0 : Fin 1) ^ (k + 1 + i) := by
        simp [map_mul, map_pow, map_add, mul_assoc]
      rw [hC, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
      simp only [finsindle_fin1_inj]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hcond : 1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ 2 * k
    · rw [ite_eq_left hcond]
      have hi_mem : n - 1 - k ∈ Finset.range k := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single (n - 1 - k)]
      · have hn_eq : n = k + 1 + (n - 1 - k) := by omega
        rw [ite_eq_left hn_eq]
        have e1 : 1 + (n - 1 - k) = n - k := by omega
        have e2 : k - 1 - (n - 1 - k) = 2 * k - n := by omega
        rw [e1, e2]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [ite_eq_right (by omega)]
      · intro hnot
        exact absurd hi_mem hnot
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega)]

private lemma fin2_finsupp_eq_symm (d : Fin 2 →₀ ℕ) :
    d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] := by
  ext j
  fin_cases j <;> simp

/-- Topology-free bivariate generating function identity for derangement sign-imbalance in
`MvPowerSeries (Fin 2) R`: `derangementBivariateLHS s = derangementBivariateRHS s`. -/
theorem derangementBivariateLHS_eq_derangementBivariateRHS {R : Type*} [CommRing R] (s : R) :
    derangementBivariateLHS s = derangementBivariateRHS s := by
  ext d
  rw [fin2_finsupp_eq_symm d, coeff_derangementBivariateLHS, coeff_derangementBivariateRHS]
  by_cases hd0 : d 0 = 0
  · rw [ite_eq_left hd0, ite_eq_right (by omega)]
  · rw [ite_eq_right hd0, derangementDepthCoeff_eq s (by omega) (d 1)]

section InfiniteSums

open scoped MvPowerSeries.WithPiTopology

private lemma coeff_C_mul_X1_pow_mul_X0_pow {R : Type*} [CommRing R] (a : R) (n k b c : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n, k])
      (MvPowerSeries.C a * MvPowerSeries.X (1 : Fin 2) ^ b *
        MvPowerSeries.X (0 : Fin 2) ^ c) =
      if c = n ∧ b = k then a else 0 := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.coeff_monomial]
  have hidx :
      (Finsupp.equivFunOnFinite.symm ![n, k] =
        0 + Finsupp.single (1 : Fin 2) b + Finsupp.single (0 : Fin 2) c) ↔
        c = n ∧ b = k := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      ext j
      fin_cases j <;> simp
  rw [mul_one, mul_one]
  by_cases hc : c = n ∧ b = k
  · rw [ite_eq_left (hidx.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hidx.mp hc), ite_eq_right hc]

private lemma coeff_lhs_bivariate_term {R : Type*} [CommRing R] (s : R) (n₀ k₀ m : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n₀, k₀])
      (derangementSignImbalance (MvPowerSeries.C s) (MvPowerSeries.X (1 : Fin 2)) m *
        MvPowerSeries.X (0 : Fin 2) ^ m) =
      if m = n₀ then derangementDepthCoeff s m k₀ else 0 := by
  rw [derangementSignImbalance_def, Finset.sum_mul, map_sum]
  have hterm : ∀ σ : derangements (Fin m),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n₀, k₀])
        ((-1 : MvPowerSeries (Fin 2) R) ^ inversionCount σ.1 *
          MvPowerSeries.C s ^ σ.1.excedanceCount *
          MvPowerSeries.X (1 : Fin 2) ^ depth σ.1 *
          MvPowerSeries.X (0 : Fin 2) ^ m) =
        if m = n₀ ∧ depth σ.1 = k₀ then
          (-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount
        else 0 := by
    intro σ
    have hC :
        (-1 : MvPowerSeries (Fin 2) R) ^ inversionCount σ.1 *
            MvPowerSeries.C s ^ σ.1.excedanceCount *
            MvPowerSeries.X (1 : Fin 2) ^ depth σ.1 *
            MvPowerSeries.X (0 : Fin 2) ^ m =
          MvPowerSeries.C ((-1 : R) ^ inversionCount σ.1 * s ^ σ.1.excedanceCount) *
            MvPowerSeries.X (1 : Fin 2) ^ depth σ.1 *
            MvPowerSeries.X (0 : Fin 2) ^ m := by
      simp [map_mul, map_pow]
    rw [hC, coeff_C_mul_X1_pow_mul_X0_pow]
  simp_rw [hterm]
  by_cases hm : m = n₀
  · rw [ite_eq_left hm, derangementDepthCoeff_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [hm]
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun σ _ ↦ by simp [hm]

/-- In `MvPowerSeries (Fin 2) R` equipped with the coefficientwise topology, the series
$\sum_{n \ge 1} F_n(s, T) Z^n$ (with $Z = X_0$ and $T = X_1$) has unconditional sum
`derangementBivariateLHS s`. -/
theorem hasSum_derangementSignImbalance_bivariate {R : Type*} [CommRing R]
    [TopologicalSpace R] (s : R) :
    HasSum
      (fun n : {n : ℕ // 1 ≤ n} ↦
        derangementSignImbalance (MvPowerSeries.C s) (MvPowerSeries.X (1 : Fin 2)) n.1 *
          MvPowerSeries.X (0 : Fin 2) ^ n.1)
      (derangementBivariateLHS s) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [fin2_finsupp_eq_symm d]
  simp_rw [coeff_lhs_bivariate_term, coeff_derangementBivariateLHS]
  by_cases hd0 : d 0 = 0
  · rw [ite_eq_left hd0]
    have hzero : (fun n : {n : ℕ // 1 ≤ n} ↦
        if n.1 = d 0 then derangementDepthCoeff s n.1 (d 1) else 0) = fun _ ↦ 0 := by
      ext ⟨n, hn⟩
      have hne : n ≠ d 0 := by omega
      rw [ite_eq_right hne]
    rw [hzero]
    exact hasSum_zero
  · rw [ite_eq_right hd0]
    have hd_pos : 1 ≤ d 0 := by omega
    convert hasSum_single (⟨d 0, hd_pos⟩ : {n : ℕ // 1 ≤ n}) ?_ using 1
    · simp
    · intro ⟨n, hn⟩ hne
      have hne' : n ≠ d 0 := fun h ↦ hne (Subtype.ext h)
      rw [ite_eq_right hne']

/-- Summability of $\sum_{n \ge 1} F_n(s, T) Z^n$ in `MvPowerSeries (Fin 2) R`. -/
theorem summable_derangementSignImbalance_bivariate {R : Type*} [CommRing R]
    [TopologicalSpace R] (s : R) :
    Summable fun n : {n : ℕ // 1 ≤ n} ↦
      derangementSignImbalance (MvPowerSeries.C s) (MvPowerSeries.X (1 : Fin 2)) n.1 *
        MvPowerSeries.X (0 : Fin 2) ^ n.1 :=
  (hasSum_derangementSignImbalance_bivariate s).summable

private lemma coeff_rhs_bivariate_term {R : Type*} [CommRing R] (s : R) (n₀ k₀ k : ℕ)
    (hk : 1 ≤ k) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n₀, k₀])
      ((-1 : MvPowerSeries (Fin 2) R) ^ k *
        (∑ i ∈ Finset.range k,
          ((k - 1).choose i : MvPowerSeries (Fin 2) R) *
            MvPowerSeries.C s ^ (1 + i) *
            (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
            MvPowerSeries.X (0 : Fin 2) ^ (k + 1 + i)) *
        MvPowerSeries.X (1 : Fin 2) ^ k) =
      if k = k₀ then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n₀, k₀]) (derangementBivariateRHS s)
      else 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  have hterm : ∀ i ∈ Finset.range k,
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n₀, k₀])
        ((-1 : MvPowerSeries (Fin 2) R) ^ k *
          (((k - 1).choose i : MvPowerSeries (Fin 2) R) *
            MvPowerSeries.C s ^ (1 + i) *
            (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
            MvPowerSeries.X (0 : Fin 2) ^ (k + 1 + i)) *
          MvPowerSeries.X (1 : Fin 2) ^ k) =
        if k + 1 + i = n₀ ∧ k = k₀ then
          (-1 : R) ^ k * ((k - 1).choose i : R) * s ^ (1 + i) * (1 + s) ^ (k - 1 - i)
        else 0 := by
    intro i _
    have hC :
        (-1 : MvPowerSeries (Fin 2) R) ^ k *
            (((k - 1).choose i : MvPowerSeries (Fin 2) R) *
              MvPowerSeries.C s ^ (1 + i) *
              (1 + MvPowerSeries.C s) ^ (k - 1 - i) *
              MvPowerSeries.X (0 : Fin 2) ^ (k + 1 + i)) *
            MvPowerSeries.X (1 : Fin 2) ^ k =
          MvPowerSeries.C ((-1 : R) ^ k * ((k - 1).choose i : R) *
              s ^ (1 + i) * (1 + s) ^ (k - 1 - i)) *
            MvPowerSeries.X (1 : Fin 2) ^ k *
            MvPowerSeries.X (0 : Fin 2) ^ (k + 1 + i) := by
      simp only [map_mul, map_pow, map_add, map_one, map_neg, map_natCast]
      ring
    rw [hC, coeff_C_mul_X1_pow_mul_X0_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkk : k = k₀
  · subst hkk
    rw [ite_eq_left rfl, coeff_derangementBivariateRHS]
    by_cases hcond : 1 ≤ k ∧ k + 1 ≤ n₀ ∧ n₀ ≤ 2 * k
    · rw [ite_eq_left hcond]
      have hi_mem : n₀ - 1 - k ∈ Finset.range k := by rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (n₀ - 1 - k)]
      · have hhit : k + 1 + (n₀ - 1 - k) = n₀ ∧ k = k := ⟨by omega, rfl⟩
        rw [ite_eq_left hhit]
        have e1 : 1 + (n₀ - 1 - k) = n₀ - k := by omega
        have e2 : k - 1 - (n₀ - 1 - k) = 2 * k - n₀ := by omega
        rw [e1, e2]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [ite_eq_right (by omega)]
      · intro hnot
        exact absurd hi_mem hnot
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hkk]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hkk]

/-- In `MvPowerSeries (Fin 2) R` equipped with the coefficientwise topology, the series
$\sum_{k \ge 1} (-1)^k (\sum_{i = 0}^{k - 1} \binom{k - 1}{i} s^{1 + i} (1 + s)^{k - 1 - i}
Z^{k + 1 + i}) T^k$ has unconditional sum `derangementBivariateRHS s`. -/
theorem hasSum_derangementDepth_bivariate {R : Type*} [CommRing R]
    [TopologicalSpace R] (s : R) :
    HasSum
      (fun k : {k : ℕ // 1 ≤ k} ↦
        (-1 : MvPowerSeries (Fin 2) R) ^ k.1 *
          (∑ i ∈ Finset.range k.1,
            ((k.1 - 1).choose i : MvPowerSeries (Fin 2) R) *
              MvPowerSeries.C s ^ (1 + i) *
              (1 + MvPowerSeries.C s) ^ (k.1 - 1 - i) *
              MvPowerSeries.X (0 : Fin 2) ^ (k.1 + 1 + i)) *
          MvPowerSeries.X (1 : Fin 2) ^ k.1)
      (derangementBivariateRHS s) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [fin2_finsupp_eq_symm d]
  have hfun :
      (fun k : {k : ℕ // 1 ≤ k} ↦
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![d 0, d 1])
          ((-1 : MvPowerSeries (Fin 2) R) ^ k.1 *
            (∑ i ∈ Finset.range k.1,
              ((k.1 - 1).choose i : MvPowerSeries (Fin 2) R) *
                MvPowerSeries.C s ^ (1 + i) *
                (1 + MvPowerSeries.C s) ^ (k.1 - 1 - i) *
                MvPowerSeries.X (0 : Fin 2) ^ (k.1 + 1 + i)) *
            MvPowerSeries.X (1 : Fin 2) ^ k.1)) =
      fun k : {k : ℕ // 1 ≤ k} ↦
        if k.1 = d 1 then
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![d 0, d 1])
            (derangementBivariateRHS s)
        else 0 := by
    ext ⟨k, hk⟩
    exact coeff_rhs_bivariate_term s (d 0) (d 1) k hk
  rw [hfun]
  by_cases hd1 : d 1 = 0
  · have hrhs0 :
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![d 0, d 1])
          (derangementBivariateRHS s) = 0 := by
      rw [coeff_derangementBivariateRHS, ite_eq_right (by omega)]
    rw [hrhs0]
    have hzero : (fun k : {k : ℕ // 1 ≤ k} ↦ (if k.1 = d 1 then (0 : R) else 0)) = fun _ ↦ 0 := by
      ext _; simp
    rw [hzero]
    exact hasSum_zero
  · have hd_pos : 1 ≤ d 1 := by omega
    convert hasSum_single (⟨d 1, hd_pos⟩ : {k : ℕ // 1 ≤ k}) ?_ using 1
    · simp
    · intro ⟨k, hk⟩ hne
      have hne' : k ≠ d 1 := fun h ↦ hne (Subtype.ext h)
      rw [ite_eq_right hne']

/-- Summability of $\sum_{k \ge 1} (-1)^k (\sum_{i = 0}^{k - 1} \binom{k - 1}{i} s^{1 + i}
(1 + s)^{k - 1 - i} Z^{k + 1 + i}) T^k$ in `MvPowerSeries (Fin 2) R`. -/
theorem summable_derangementDepth_bivariate {R : Type*} [CommRing R]
    [TopologicalSpace R] (s : R) :
    Summable fun k : {k : ℕ // 1 ≤ k} ↦
      (-1 : MvPowerSeries (Fin 2) R) ^ k.1 *
        (∑ i ∈ Finset.range k.1,
          ((k.1 - 1).choose i : MvPowerSeries (Fin 2) R) *
            MvPowerSeries.C s ^ (1 + i) *
            (1 + MvPowerSeries.C s) ^ (k.1 - 1 - i) *
            MvPowerSeries.X (0 : Fin 2) ^ (k.1 + 1 + i)) *
        MvPowerSeries.X (1 : Fin 2) ^ k.1 :=
  (hasSum_derangementDepth_bivariate s).summable

/-- Bivariate infinite-series identity for derangement sign-imbalance in `MvPowerSeries (Fin 2) R`
(with $Z = X_0$ and $T = X_1$):
$$\sum_{n \ge 1} F_n(s, T)\, Z^n = \sum_{k \ge 1} (-1)^k
\left(\sum_{i = 0}^{k - 1} \binom{k - 1}{i} s^{1 + i} (1 + s)^{k - 1 - i} Z^{k + 1 + i}\right)
T^k.$$ -/
theorem tsum_derangementSignImbalance_bivariate_eq {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (s : R) :
    (∑' n : {n : ℕ // 1 ≤ n},
        derangementSignImbalance (MvPowerSeries.C s) (MvPowerSeries.X (1 : Fin 2)) n.1 *
          MvPowerSeries.X (0 : Fin 2) ^ n.1) =
      ∑' k : {k : ℕ // 1 ≤ k},
        (-1 : MvPowerSeries (Fin 2) R) ^ k.1 *
          (∑ i ∈ Finset.range k.1,
            ((k.1 - 1).choose i : MvPowerSeries (Fin 2) R) *
              MvPowerSeries.C s ^ (1 + i) *
              (1 + MvPowerSeries.C s) ^ (k.1 - 1 - i) *
              MvPowerSeries.X (0 : Fin 2) ^ (k.1 + 1 + i)) *
          MvPowerSeries.X (1 : Fin 2) ^ k.1 := by
  rw [(hasSum_derangementSignImbalance_bivariate s).tsum_eq,
    (hasSum_derangementDepth_bivariate s).tsum_eq,
    derangementBivariateLHS_eq_derangementBivariateRHS]

end InfiniteSums

end BivariateSeries

/-! ### Non-degenerate witnesses on `derangements (Fin 4)` and `derangements (Fin 5)` -/

section Witnesses

/-- Non-degenerate witness on `derangements (Fin 4)`: `|𝒟_4| = 9`, the involution `(0 3)(1 2)` is a
derangement of depth `4` whose signed excedance contribution cancels in `derangementDepthCoeff s 4 4
= 0`, `derangementSignImbalance 2 3 4 = -450`, and the full permutation sign-imbalance on
`Perm (Fin 4)` at `(s, t) = (2, 3)` equals `-125`. -/
theorem derangementSignImbalance_fin4_witness :
    let σ₀ : Perm (Fin 4) := Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2
    Fintype.card (derangements (Fin 4)) = 9 ∧
      σ₀ ∈ derangements (Fin 4) ∧
      depth σ₀ = 4 ∧
      derangementDepthCoeff (2 : ℤ) 4 4 = 0 ∧
      derangementSignImbalance (2 : ℤ) 3 4 = -450 ∧
      (∑ σ : Perm (Fin 4),
          (-1 : ℤ) ^ inversionCount σ * (2 : ℤ) ^ σ.excedanceCount * (3 : ℤ) ^ depth σ) = -125 := by
  intro σ₀
  have hcard : Fintype.card (derangements (Fin 4)) = 9 := by
    rw [card_derangements_eq_numDerangements]; decide
  have hmem : σ₀ ∈ derangements (Fin 4) := by
    rw [← fixedPointCount_eq_zero_iff_mem_derangements]; decide
  have hdep : depth σ₀ = 4 := by rw [depth_def]; decide
  have hcancel : derangementDepthCoeff (2 : ℤ) 4 4 = 0 :=
    derangementDepthCoeff_eq_zero_of_le (2 : ℤ) (by omega) (by omega)
  have hf4 : derangementSignImbalance (2 : ℤ) 3 4 = -450 := by
    rw [derangementSignImbalance_four]; norm_num
  have hp4 : (∑ σ : Perm (Fin 4),
      (-1 : ℤ) ^ inversionCount σ * (2 : ℤ) ^ σ.excedanceCount * (3 : ℤ) ^ depth σ) = -125 := by
    rw [sum_perm_sign_imbalance_eq_one_sub_pow (2 : ℤ) 3 (by omega)]; norm_num
  exact ⟨hcard, hmem, hdep, hcancel, hf4, hp4⟩

/-- Non-degenerate witness on `derangements (Fin 5)`: `|𝒟_5| = 44`, the 5-cycle `finRotate 5` is a
derangement with `(inv, exc, depth) = (4, 4, 4)`, and `derangementSignImbalance 2 3 5 = 3726`. -/
theorem derangementSignImbalance_fin5_witness :
    let σ₁ : Perm (Fin 5) := finRotate 5
    Fintype.card (derangements (Fin 5)) = 44 ∧
      σ₁ ∈ derangements (Fin 5) ∧
      inversionCount σ₁ = 4 ∧
      σ₁.excedanceCount = 4 ∧
      depth σ₁ = 4 ∧
      derangementSignImbalance (2 : ℤ) 3 5 = 3726 := by
  intro σ₁
  have hcard : Fintype.card (derangements (Fin 5)) = 44 := by
    rw [card_derangements_eq_numDerangements]; decide
  have hmem : σ₁ ∈ derangements (Fin 5) := by
    rw [← fixedPointCount_eq_zero_iff_mem_derangements]; decide
  have hinv : inversionCount σ₁ = 4 := by rw [inversionCount_eq_card_filter]; decide
  have hexc : σ₁.excedanceCount = 4 := by decide
  have hdep : depth σ₁ = 4 := by rw [depth_def]; decide
  have hf5 : derangementSignImbalance (2 : ℤ) 3 5 = 3726 := by
    rw [derangementSignImbalance_five]; norm_num
  exact ⟨hcard, hmem, hinv, hexc, hdep, hf5⟩

end Witnesses

end Papers.arxiv_2406_16401

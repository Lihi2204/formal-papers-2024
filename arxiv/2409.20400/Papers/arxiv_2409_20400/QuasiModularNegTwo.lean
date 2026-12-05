module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.PowerSums

import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Umbral Power-Sum Expansions and Level-One Quasimodularity at $a = -2$

Formalization of Section 6.1 ($a = -2$) of Amdeberhan–Andrews–Tauraso, *Further study on
MacMahon-type sums of divisors* (`arXiv:2409.20400v1`). Building on the general power-sum
series
$H_r(a, q)$ and Newton–Girard recurrences in `PowerSums.lean`, we establish the umbral expansion
$(2r - 1)!\,H_r(-2, q) = P_r(\mathbf{S})$, prove Andrews–Rose level-one
quasimodularity under standard Lean axioms, and refute the misprinted $-1/2$ prefactor in
Proposition 6.1 while proving the sharp $-1/12$ repair.

## Main declarations

- `lambertMomentSeries`, `lambertMoment`,
  `lambertMomentUpper`, `hasSum_lambertMomentSeries`,
  `negTwoUmbralPoly`, `coeff_negTwoUmbralPoly_two_mul`,
  `coeff_negTwoUmbralPoly_one`, `eval_negTwoUmbralPoly_natCast`,
  `factorial_mul_macMahonPowerSumSeries_neg_two`,
  `factorial_mul_macMahonPowerSum_neg_two`,
  `factorial_mul_macMahonPowerSumUpper_neg_two`: Lambert moments $\mathbf{S}_j$, umbral
  polynomials, and the $a = -2$ umbral expansion.
- `lambertMomentUpper_one_eq_sub_E2_div`,
  `lambertMomentUpper_odd_of_pos_eq_sub_E`,
  `macMahonPowerSumUpper_neg_two_mem_mixedQuasiModularSubmodule`,
  `quasiModularDerivE2_macMahonPowerSumUpper_neg_two`,
  `macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule`,
  `macMahonUpper_neg_two_mem_range_evalE₂E₄E₆`: proof under standard Lean axioms of Andrews–Rose
  level-one quasimodularity and $\partial_{E_2} H_r(-2)$.
- `quasiModularDerivE2_macMahonUpper_neg_two_one`,
  `quasiModularDerivE2_macMahonUpper_neg_two_one_ne_verbatim`,
  `not_forall_quasiModularDerivE2_macMahonUpper_neg_two_verbatim`,
  `quasiModularDerivE2_macMahonUpper_neg_two_subalgebra`,
  `quasiModularDerivE2_macMahonUpper_neg_two`,
  `macMahonUpper_neg_two_two_eq`,
  `quasiModularDerivE2_macMahonUpper_neg_two_two`,
  `quasiModularDerivE2_macMahonUpper_neg_two_two_ne_const`: disproof of the $-1/2$
  prefactor, repaired $-1/12$ formula for $\partial_{E_2} U_t(-2, q)$, and $t = 2$ depth-$2$
  witness.

## Source correspondence

- `main.tex`:
  - Section 6.1, `\label{umbral1}` (lines 419–423): `lambertMomentSeries`,
    `lambertMoment`, `lambertMomentUpper`, `negTwoUmbralPoly`,
    `macMahonPowerSum_neg_two_eq_tsum`,
    `factorial_mul_macMahonPowerSumSeries_neg_two`,
    `factorial_mul_macMahonPowerSum_neg_two`,
    `factorial_mul_macMahonPowerSumUpper_neg_two`.
  - Section 6.1, Andrews–Rose level-one quasimodularity (lines 427–428):
    `lambertMomentUpper_one_eq_sub_E2_div`,
    `lambertMomentUpper_odd_of_pos_eq_sub_E`,
    `macMahonPowerSumUpper_neg_two_mem_mixedQuasiModularSubmodule`,
    `macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule`,
    `macMahonUpper_neg_two_mem_range_evalE₂E₄E₆`.
  - Section 6.1, Proposition 6.1 (lines 430–445):
    `quasiModularDerivE2_macMahonPowerSumUpper_neg_two`,
    `quasiModularDerivE2_macMahonUpper_neg_two_one`,
    `quasiModularDerivE2_macMahonUpper_neg_two_one_ne_verbatim`,
    `not_forall_quasiModularDerivE2_macMahonUpper_neg_two_verbatim`,
    `quasiModularDerivE2_macMahonUpper_neg_two_subalgebra`,
    `quasiModularDerivE2_macMahonUpper_neg_two`,
    `macMahonUpper_neg_two_two_eq`,
    `quasiModularDerivE2_macMahonUpper_neg_two_two`.

## Formalization Notes

- **Proposition 6.1 (`main.tex` line 431 vs line 444)**: the proposition statement prints prefactor
  $-1/2$ in $\partial_{E_2} U_t(-2, q)$, whereas its own proof on line 444 derives $-1/12$. At
  $t = 1$, $\partial_{E_2} U_1(-2, q) = -1/24 \neq -1/4$
  (`quasiModularDerivE2_macMahonUpper_neg_two_one_ne_verbatim`,
  `not_forall_quasiModularDerivE2_macMahonUpper_neg_two_verbatim`); the repaired
  $-1/12$ identity holds for all $t \in \mathbb{N}$
  (`quasiModularDerivE2_macMahonUpper_neg_two`).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Matrix.SpecialLinearGroup ModularGroup EisensteinSeries
open scoped ArithmeticFunction.sigma Manifold MatrixGroups ModularForm Polynomial Topology

namespace Papers.arxiv_2409_20400

open ModularForm

/-! ### 1. Lambert Moments $\mathbf{S}_j$ and the Umbral Expansion for $H_r(-2, q)$ -/

section UmbralExpansion

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ m ∈ Finset.Icc 1 N, f m) = ∑ k ∈ Finset.range N, f (k + 1) :=
  Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
      by omega⟩)
    (fun m hm ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1])

private lemma upperHalfPlane_qExpansion_props {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c n * q ^ n) (g q)) :
    (∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n)
        (g (Function.Periodic.qParam 1 τ))) ∧
      IsBoundedAtImInfty (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∧
      Function.Periodic ((fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∘ ofComplex) 1 ∧
      MDiff (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∧
      qExpansion 1 (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) = PowerSeries.mk c := by
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n)
      (g (Function.Periodic.qParam 1 τ)) :=
    fun τ ↦ hc (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) :=
    UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos fun τ ↦ by
      simpa [smul_eq_mul] using hsum τ
  have hper : Function.Periodic ((fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) ∘ ofComplex) 1 :=
    TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex.comp g
  have hfp := hasFPowerSeriesOnBall_of_hasSum_unitDisk hc
  have hmdiff : MDiff (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ)) := fun τ ↦ by
    rw [mdifferentiableAt_iff]
    have hq_mem : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, Metric.mem_ball, dist_zero_right]
      exact Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hcomp_diff : DifferentiableAt ℂ (fun w : ℂ ↦ g (Function.Periodic.qParam 1 w)) (τ : ℂ) :=
      ((hfp.analyticAt_of_mem hq_mem).differentiableAt).comp (τ : ℂ)
        (Function.Periodic.differentiable_qParam (τ : ℂ))
    refine hcomp_diff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  have hana : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ g (Function.Periodic.qParam 1 τ))) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hmdiff hbdd
  refine ⟨hsum, hbdd, hper, hmdiff, ?_⟩
  ext n; rw [PowerSeries.coeff_mk]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana
    (fun τ ↦ by simpa [smul_eq_mul] using hsum τ) n).symm

/-- The formal Lambert divisor-moment series
$\mathbf{S}_j(X) = \sum_{n \ge 1} \sigma_j(n) X^n \in R\llbracket X \rrbracket$ over any
commutative ring $R$. -/
def lambertMomentSeries (R : Type*) [CommRing R] (j : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ d ∈ n.divisors, (d : R) ^ j
/-- Explicit definition of `lambertMomentSeries`. -/
theorem lambertMomentSeries_def (R : Type*) [CommRing R] (j : ℕ) : lambertMomentSeries R j =
    PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ d ∈ n.divisors, (d : R) ^ j := (rfl)
/-- Degree-$n$ coefficient of `lambertMomentSeries`. -/
@[simp, grind =] theorem coeff_lambertMomentSeries (R : Type*) [CommRing R] (j n : ℕ) :
    (lambertMomentSeries R j).coeff n =
      if n = 0 then 0 else ∑ d ∈ n.divisors, (d : R) ^ j := by simp [lambertMomentSeries]
/-- Vanishing constant coefficient of `lambertMomentSeries`. -/
@[simp] theorem constantCoeff_lambertMomentSeries (R : Type*) [CommRing R] (j : ℕ) :
    PowerSeries.constantCoeff (lambertMomentSeries R j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- Identification of the degree-$n$ coefficient of `lambertMomentSeries R j` with $\sigma_j(n)$. -/
theorem coeff_lambertMomentSeries_eq_sigma (R : Type*) [CommRing R] (j n : ℕ) :
    (lambertMomentSeries R j).coeff n = (σ j n : R) := by
  rw [coeff_lambertMomentSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, ArithmeticFunction.sigma_apply]
/-- Ring-homomorphism functoriality of `lambertMomentSeries`. -/
@[simp] theorem map_lambertMomentSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (j : ℕ) : PowerSeries.map f (lambertMomentSeries R j) = lambertMomentSeries S j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- The analytic Lambert divisor-moment series
$\mathbf{S}_j(q) = \sum_{k=0}^\infty (k + 1)^j q^{k+1} / (1 - q^{k+1})$. -/
def lambertMoment (j : ℕ) (q : ℂ) : ℂ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ j * q ^ (k + 1) / (1 - q ^ (k + 1))
/-- Explicit definition of `lambertMoment`. -/
theorem lambertMoment_def (j : ℕ) (q : ℂ) : lambertMoment j q =
    ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ j * q ^ (k + 1) / (1 - q ^ (k + 1)) := (rfl)
@[simp] theorem lambertMoment_zero_q (j : ℕ) : lambertMoment j 0 = 0 := by
  have h0 : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ j * (0 : ℂ) ^ (k + 1) / (1 - (0 : ℂ) ^ (k + 1))) =
      fun _ : ℕ ↦ (0 : ℂ) := by
    ext k; rw [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div]
  rw [lambertMoment, h0, tsum_zero]
/-- Summability of the defining Lambert series of `lambertMoment j q` on $\|q\| < 1$. -/
theorem summable_lambertMomentTerm (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ j * q ^ (k + 1) / (1 - q ^ (k + 1))) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℂ) ^ j * q ^ n / (1 - q ^ n)) 1).mpr
    (summable_norm_pow_mul_geometric_div_one_sub j hq)
/-- Formal-to-analytic `HasSum` bridge for `lambertMoment` on the open unit disk $\|q\| < 1$:
$\sum_{n=0}^\infty ([X^n]\mathbf{S}_j(X))\,q^n = \mathbf{S}_j(q)$. -/
theorem hasSum_lambertMomentSeries (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (lambertMomentSeries ℂ j).coeff n * q ^ n) (lambertMoment j q) := by
  have hsigma_sum : Summable (fun n : ℕ ↦ (σ j n : ℂ) * q ^ n) := by
    refine Summable.of_norm_bounded
      (summable_norm_pow_mul_geometric_of_norm_lt_one (j + 1) hq) fun n ↦ ?_
    simp only [norm_mul, Complex.norm_natCast, norm_pow]; gcongr
    exact mod_cast ArithmeticFunction.sigma_le_pow_succ j n
  have hcoeff_eq : (fun n : ℕ ↦ (lambertMomentSeries ℂ j).coeff n * q ^ n) =
      fun n : ℕ ↦ (σ j n : ℂ) * q ^ n :=
    funext fun n ↦ by rw [coeff_lambertMomentSeries_eq_sigma]
  rw [hcoeff_eq]
  have hpnat := tsum_pow_div_one_sub_eq_tsum_sigma hq j
  have h1 : (∑' n : ℕ+, (n : ℂ) ^ j * q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) = lambertMoment j q := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (n : ℂ) ^ j * q ^ n / (1 - q ^ n)),
      lambertMoment_def]
  have h2 : (∑' n : ℕ+, (σ j n : ℂ) * q ^ (n : ℕ)) = ∑' n : ℕ, (σ j n : ℂ) * q ^ n := by
    rw [← tsum_zero_pnat_eq_tsum_nat hsigma_sum]; simp
  rw [← h1, hpnat, h2]; exact hsigma_sum.hasSum

/-- The upper half-plane lift $\tau \mapsto \mathbf{S}_j(e^{2\pi i \tau})$ of `lambertMoment`. -/
def lambertMomentUpper (j : ℕ) (τ : ℍ) : ℂ :=
  lambertMoment j (Function.Periodic.qParam 1 τ)
/-- Explicit function-level definition of `lambertMomentUpper`. -/
theorem lambertMomentUpper_def (j : ℕ) :
    lambertMomentUpper j = fun τ : ℍ ↦ lambertMoment j (Function.Periodic.qParam 1 τ) := (rfl)
@[simp, grind =] theorem lambertMomentUpper_apply (j : ℕ) (τ : ℍ) :
    lambertMomentUpper j τ = lambertMoment j (Function.Periodic.qParam 1 τ) := (rfl)
/-- Convergent $q$-expansion of `lambertMomentUpper j` on $\mathbb{H}$. -/
theorem hasSum_qExpansion_lambertMomentUpper (j : ℕ) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (lambertMomentSeries ℂ j).coeff n * Function.Periodic.qParam 1 τ ^ n)
      (lambertMomentUpper j τ) :=
  (upperHalfPlane_qExpansion_props (hasSum_lambertMomentSeries j)).1 τ
/-- Boundedness of `lambertMomentUpper j` at $i\infty$. -/
theorem isBoundedAtImInfty_lambertMomentUpper (j : ℕ) :
    IsBoundedAtImInfty (lambertMomentUpper j) :=
  (upperHalfPlane_qExpansion_props (hasSum_lambertMomentSeries j)).2.1
/-- Period-$1$ translation invariance of `lambertMomentUpper j` on $\mathbb{H}$. -/
theorem periodic_lambertMomentUpper_comp_ofComplex (j : ℕ) :
    Function.Periodic (lambertMomentUpper j ∘ ofComplex) 1 :=
  (upperHalfPlane_qExpansion_props (hasSum_lambertMomentSeries j)).2.2.1
/-- Holomorphy of `lambertMomentUpper j` on $\mathbb{H}$. -/
theorem mdifferentiable_lambertMomentUpper (j : ℕ) : MDiff (lambertMomentUpper j) :=
  (upperHalfPlane_qExpansion_props (hasSum_lambertMomentSeries j)).2.2.2.1
/-- Identification of `qExpansion 1 (lambertMomentUpper j)` with `lambertMomentSeries ℂ j`. -/
theorem qExpansion_lambertMomentUpper (j : ℕ) :
    qExpansion 1 (lambertMomentUpper j) = lambertMomentSeries ℂ j := by
  rw [lambertMomentUpper_def,
    (upperHalfPlane_qExpansion_props (hasSum_lambertMomentSeries j)).2.2.2.2]
  ext n; simp

/-- Explicit rational-series form $H_r(-2, q) = \sum_{k=0}^\infty q^{r(k+1)} / (1 - q^{k+1})^{2r}$
for $r \ge 1$. -/
theorem macMahonPowerSum_neg_two_eq_tsum {r : ℕ} (hr : 1 ≤ r) (q : ℂ) :
    macMahonPowerSum (-2) r q = ∑' k : ℕ, q ^ (r * (k + 1)) / (1 - q ^ (k + 1)) ^ (2 * r) := by
  rw [macMahonPowerSum_of_pos (-2) hr q]
  refine tsum_congr fun k ↦ ?_
  rw [macMahonTerm_def, show 1 + (-2 : ℂ) * q ^ (k + 1) + q ^ (2 * (k + 1)) =
      (1 - q ^ (k + 1)) ^ 2 by rw [mul_comm 2 (k + 1), pow_mul]; ring,
    div_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) r]

/-- The odd umbral polynomial
$P_r(X) = X \prod_{\ell=1}^{r-1} (X^2 - \ell^2) \in \mathbb{Z}[X]$. -/
def negTwoUmbralPoly (r : ℕ) : Polynomial ℤ :=
  Polynomial.X * ∏ l ∈ Finset.Icc 1 (r - 1), (Polynomial.X ^ 2 - (l : Polynomial ℤ) ^ 2)
/-- Explicit definition of `negTwoUmbralPoly`. -/
theorem negTwoUmbralPoly_def (r : ℕ) : negTwoUmbralPoly r =
    Polynomial.X * ∏ l ∈ Finset.Icc 1 (r - 1), (Polynomial.X ^ 2 - (l : Polynomial ℤ) ^ 2) := (rfl)
@[simp] theorem negTwoUmbralPoly_zero : negTwoUmbralPoly 0 = Polynomial.X := by
  simp [negTwoUmbralPoly]
@[simp] theorem negTwoUmbralPoly_one : negTwoUmbralPoly 1 = Polynomial.X := by
  simp [negTwoUmbralPoly]
/-- Multiplicative recurrence $P_{r+1}(X) = P_r(X) (X^2 - r^2)$ for $r \ge 1$. -/
theorem negTwoUmbralPoly_succ {r : ℕ} (hr : 1 ≤ r) :
    negTwoUmbralPoly (r + 1) =
      negTwoUmbralPoly r * (Polynomial.X ^ 2 - (r : Polynomial ℤ) ^ 2) := by
  rw [negTwoUmbralPoly, negTwoUmbralPoly, Nat.add_sub_cancel]
  conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
  rw [show (r - 1) + 1 = r by omega, mul_assoc]

private lemma monic_and_natDegree_negTwoUmbralPoly {r : ℕ} (hr : 1 ≤ r) :
    (negTwoUmbralPoly r).Monic ∧ (negTwoUmbralPoly r).natDegree = 2 * r - 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · obtain ⟨hmon, hdeg⟩ := ih (Nat.one_le_iff_ne_zero.mpr hr0)
      have hfac_eq : (Polynomial.X ^ 2 - (r : Polynomial ℤ) ^ 2) =
          Polynomial.X ^ 2 - Polynomial.C ((r : ℤ) ^ 2) := by simp
      have hfac_mon : (Polynomial.X ^ 2 - (r : Polynomial ℤ) ^ 2).Monic :=
        hfac_eq ▸ Polynomial.monic_X_pow_sub_C ((r : ℤ) ^ 2) two_ne_zero
      have hfac_deg : (Polynomial.X ^ 2 - (r : Polynomial ℤ) ^ 2).natDegree = 2 :=
        hfac_eq ▸ Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (r : ℤ) ^ 2)
      rw [negTwoUmbralPoly_succ (Nat.one_le_iff_ne_zero.mpr hr0)]
      exact ⟨hmon.mul hfac_mon, by rw [hmon.natDegree_mul hfac_mon, hdeg, hfac_deg]; omega⟩

/-- Every `negTwoUmbralPoly r` ($r \ge 1$) is monic of degree $2r - 1$. -/
theorem natDegree_negTwoUmbralPoly {r : ℕ} (hr : 1 ≤ r) :
    (negTwoUmbralPoly r).natDegree = 2 * r - 1 :=
  (monic_and_natDegree_negTwoUmbralPoly hr).2

/-- Oddness of `negTwoUmbralPoly r`: all even-degree coefficients vanish. -/
@[simp] theorem coeff_negTwoUmbralPoly_two_mul (r k : ℕ) :
    (negTwoUmbralPoly r).coeff (2 * k) = 0 := by
  induction r generalizing k with
  | zero => simp [Polynomial.coeff_X]; omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [Polynomial.coeff_X]; omega
    · rw [negTwoUmbralPoly_succ (Nat.one_le_iff_ne_zero.mpr hr0), mul_sub, Polynomial.coeff_sub,
        show (r : Polynomial ℤ) ^ 2 = Polynomial.C ((r : ℤ) ^ 2) by simp,
        Polynomial.coeff_mul_C, ih k, zero_mul, sub_zero]
      rcases k with _ | k
      · simp
      · rw [show 2 * (k + 1) = 2 * k + 2 by ring, Polynomial.coeff_mul_X_pow]; exact ih k

/-- Linear coefficient `[X^1] P_r(X) = (-1)^{r-1} ((r - 1)!)^2` for $r \ge 1$. -/
theorem coeff_negTwoUmbralPoly_one {r : ℕ} (hr : 1 ≤ r) :
    (negTwoUmbralPoly r).coeff 1 = (-1) ^ (r - 1) * ((r - 1).factorial : ℤ) ^ 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hp : (-1 : ℤ) ^ r = -((-1 : ℤ) ^ (r - 1)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        ring
      rw [negTwoUmbralPoly_succ hr1, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
        ite_eq_right (by omega : ¬ 2 ≤ 1), zero_sub,
        show (r : Polynomial ℤ) ^ 2 = Polynomial.C ((r : ℤ) ^ 2) by simp,
        Polynomial.coeff_mul_C, ih hr1, Nat.add_sub_cancel, ← Nat.mul_factorial_pred hr0, hp,
        Nat.cast_mul]
      ring
/-- Binomial evaluation $P_r(m) = (2r - 1)! \binom{m + r - 1}{2r - 1}$ for all $r \ge 1$ and
$m \in \mathbb{N}$. -/
theorem eval_negTwoUmbralPoly_natCast {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (negTwoUmbralPoly r).eval (m : ℤ) =
      ((2 * r - 1).factorial : ℤ) * ((m + r - 1).choose (2 * r - 1) : ℤ) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      rw [negTwoUmbralPoly_succ hr1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_natCast, ih hr1]
      by_cases hmr : m ≤ r
      · rcases hmr.eq_or_lt with rfl | hlt
        · rw [sub_self, mul_zero,
            Nat.choose_eq_zero_of_lt (by omega : m + (m + 1) - 1 < 2 * (m + 1) - 1)]; simp
        · rw [Nat.choose_eq_zero_of_lt (by omega : m + r - 1 < 2 * r - 1),
            Nat.choose_eq_zero_of_lt (by omega : m + (r + 1) - 1 < 2 * (r + 1) - 1)]; simp
      · push Not at hmr
        have hsub : (m : ℤ) ^ 2 - (r : ℤ) ^ 2 = (((m + r) * (m - r) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hmr.le]; ring
        rw [hsub]; norm_cast
        rw [← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
          ← Nat.descFactorial_eq_factorial_mul_choose]
        set k := m + r - 1; set d := 2 * r - 1
        rw [show m + (r + 1) - 1 = k + 1 by omega, show 2 * (r + 1) - 1 = d + 1 + 1 by omega,
          Nat.descFactorial_succ, show k + 1 - (d + 1) = m - r by omega,
          Nat.succ_descFactorial_succ, show k + 1 = m + r by omega]; ring
private lemma one_sub_X_pow_mul_chooseSeries :
    ∀ d : ℕ, (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 1) *
      PowerSeries.mk (fun m ↦ ((m + d).choose d : ℤ)) = 1
  | 0 => by
    rw [zero_add, pow_one]; ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    rcases m with _ | m
    · simp
    · simp [PowerSeries.coeff_succ_X_mul]
  | d + 1 => by
    have hstep : (1 - PowerSeries.X : PowerSeries ℤ) *
        PowerSeries.mk (fun m ↦ ((m + (d + 1)).choose (d + 1) : ℤ)) =
        PowerSeries.mk (fun m ↦ ((m + d).choose d : ℤ)) := by
      ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
      rcases m with _ | m
      · simp
      · have hc : (m + 1 + (d + 1)).choose (d + 1) =
            (m + (d + 1)).choose d + (m + (d + 1)).choose (d + 1) := by
          rw [show m + 1 + (d + 1) = (m + (d + 1)) + 1 by omega]
          exact Nat.choose_succ_succ (m + (d + 1)) d
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hc,
          show m + 1 + d = m + (d + 1) by omega, Nat.cast_add]; ring
    calc (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 2) *
          PowerSeries.mk (fun m ↦ ((m + (d + 1)).choose (d + 1) : ℤ))
        = (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 1) * ((1 - PowerSeries.X : PowerSeries ℤ) *
            PowerSeries.mk (fun m ↦ ((m + (d + 1)).choose (d + 1) : ℤ))) := by rw [pow_succ]; ring
      _ = 1 := by rw [hstep, one_sub_X_pow_mul_chooseSeries d]

private lemma macMahonFactorSeries_neg_two_pow_eq_expand {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    macMahonFactorSeries ℤ (-2) k ^ r =
      PowerSeries.expand k (Nat.pos_iff_ne_zero.mp hk)
        (PowerSeries.X ^ r *
          PowerSeries.mk (fun m ↦ ((m + (2 * r - 1)).choose (2 * r - 1) : ℤ))) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  let F : PowerSeries ℤ :=
    PowerSeries.X ^ r * PowerSeries.mk (fun m ↦ ((m + (2 * r - 1)).choose (2 * r - 1) : ℤ))
  have hbase : (1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * r) * F = PowerSeries.X ^ r := by
    calc (1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * r) * F
        = PowerSeries.X ^ r * ((1 - PowerSeries.X : PowerSeries ℤ) ^ ((2 * r - 1) + 1) *
            PowerSeries.mk (fun m ↦ ((m + (2 * r - 1)).choose (2 * r - 1) : ℤ))) := by
          dsimp [F]; rw [show (2 * r - 1) + 1 = 2 * r by omega]; ring
      _ = PowerSeries.X ^ r := by rw [one_sub_X_pow_mul_chooseSeries (2 * r - 1), mul_one]
  have hexp := congrArg (PowerSeries.expand k hk0) hbase
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.expand_X] at hexp
  let D : PowerSeries ℤ := (1 - PowerSeries.X ^ k) ^ (2 * r)
  have hQ : D * (macMahonFactorSeries ℤ (-2) k ^ r) = (PowerSeries.X ^ k) ^ r := by
    have h1 := mul_macMahonFactorSeries ℤ (-2) hk
    rw [show 1 + PowerSeries.C (-2 : ℤ) * PowerSeries.X ^ k + PowerSeries.X ^ (2 * k) =
      (1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ 2 by
      rw [map_neg, map_ofNat, mul_comm 2 k, pow_mul]; ring] at h1
    calc D * (macMahonFactorSeries ℤ (-2) k ^ r)
        = (((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ 2) * macMahonFactorSeries ℤ (-2) k) ^ r := by
          dsimp [D]; rw [mul_pow, ← pow_mul]
      _ = (PowerSeries.X ^ k) ^ r := by rw [h1]
  have hD_unit : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by
    simp [D, PowerSeries.constantCoeff_X, zero_pow hk0]
  have hinv := congrArg (PowerSeries.invOfUnit D 1 * ·) (hQ.trans hexp.symm)
  rw [← mul_assoc, PowerSeries.invOfUnit_mul D 1 hD_unit, one_mul,
    ← mul_assoc, PowerSeries.invOfUnit_mul D 1 hD_unit, one_mul] at hinv
  exact hinv
private lemma coeff_X_pow_mul_chooseSeries {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (PowerSeries.X ^ r *
        PowerSeries.mk (fun l ↦ ((l + (2 * r - 1)).choose (2 * r - 1) : ℤ))).coeff m =
      ((m + r - 1).choose (2 * r - 1) : ℤ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hrm
  · rw [PowerSeries.coeff_mk, show m - r + (2 * r - 1) = m + r - 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + r - 1 < 2 * r - 1), Nat.cast_zero]
/-- **Formal umbral identity** over any commutative ring $R$: for every
$r \ge 1$, $(2r - 1)!\,H_r(-2, X) = \sum_{j=1}^{2r-1} ([X^j] P_r(X))\,\mathbf{S}_j(X)$ in
$R\llbracket X \rrbracket$. -/
theorem factorial_mul_macMahonPowerSumSeries_neg_two (R : Type*) [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) :
    ((2 * r - 1).factorial : PowerSeries R) * macMahonPowerSumSeries R (-2) r =
      ∑ j ∈ Finset.Icc 1 (2 * r - 1),
        PowerSeries.C ((negTwoUmbralPoly r).coeff j : R) * lambertMomentSeries R j := by
  suffices hℤ : ((2 * r - 1).factorial : PowerSeries ℤ) * macMahonPowerSumSeries ℤ (-2) r =
      ∑ j ∈ Finset.Icc 1 (2 * r - 1),
        PowerSeries.C ((negTwoUmbralPoly r).coeff j) * lambertMomentSeries ℤ j by
    simpa [map_macMahonPowerSumSeries, map_lambertMomentSeries] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hℤ
  ext n
  rw [show ((2 * r - 1).factorial : PowerSeries ℤ) =
      PowerSeries.C ((2 * r - 1).factorial : ℤ) by simp,
    PowerSeries.coeff_C_mul, coeff_macMahonPowerSumSeries_of_pos ℤ (-2) hr n, map_sum]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rw [Finset.mul_sum]
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
        ((2 * r - 1).factorial : ℤ) * (macMahonFactorSeries ℤ (-2) k ^ r).coeff n) =
      ∑ d ∈ n.divisors, (negTwoUmbralPoly r).eval (d : ℤ) := by
    have hdiv_eq : n.divisors = (Finset.Icc 1 n).filter (· ∣ n) := by
      ext k; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq, hn0,
        not_false_eq_true, and_true]
      exact ⟨fun hk ↦ ⟨⟨Nat.pos_of_dvd_of_pos hk hn1, Nat.le_of_dvd hn1 hk⟩, hk⟩,
        fun ⟨_, hk⟩ ↦ hk⟩
    have hfilt : (∑ k ∈ Finset.Icc 1 n,
          ((2 * r - 1).factorial : ℤ) * (macMahonFactorSeries ℤ (-2) k ^ r).coeff n) =
        ∑ k ∈ n.divisors,
          ((2 * r - 1).factorial : ℤ) * ((n / k + r - 1).choose (2 * r - 1) : ℤ) := by
      rw [hdiv_eq, Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [macMahonFactorSeries_neg_two_pow_eq_expand hr (Finset.mem_Icc.mp hk).1,
        PowerSeries.coeff_expand]
      split_ifs with hdvd
      · rw [coeff_X_pow_mul_chooseSeries hr]
      · simp
    rw [hfilt, Nat.sum_div_divisors n (fun d ↦
      ((2 * r - 1).factorial : ℤ) * ((d + r - 1).choose (2 * r - 1) : ℤ))]
    exact Finset.sum_congr rfl fun d _ ↦ (eval_negTwoUmbralPoly_natCast hr d).symm
  rw [hlhs]
  have hpoly_eval (d : ℕ) : (negTwoUmbralPoly r).eval (d : ℤ) =
      ∑ j ∈ Finset.Icc 1 (2 * r - 1), (negTwoUmbralPoly r).coeff j * (d : ℤ) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_negTwoUmbralPoly hr).le :
        (negTwoUmbralPoly r).natDegree < (2 * r - 1) + 1),
      Finset.sum_range_succ', coeff_negTwoUmbralPoly_two_mul r 0, zero_mul, add_zero,
      ← sum_Icc_one_eq_sum_range (2 * r - 1) (fun j ↦ (negTwoUmbralPoly r).coeff j * (d : ℤ) ^ j)]
  simp_rw [hpoly_eval, PowerSeries.coeff_C_mul, coeff_lambertMomentSeries, ite_eq_right hn0,
    Finset.mul_sum]; exact Finset.sum_comm
/-- **Analytic umbral identity** on the open unit disk $\|q\| < 1$: for every
$r \ge 1$, $(2r - 1)!\,H_r(-2, q) = \sum_{j=1}^{2r-1} ([X^j] P_r(X))\,\mathbf{S}_j(q)$. -/
theorem factorial_mul_macMahonPowerSum_neg_two {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq : ‖q‖ < 1) :
    ((2 * r - 1).factorial : ℂ) * macMahonPowerSum (-2) r q =
      ∑ j ∈ Finset.Icc 1 (2 * r - 1), ((negTwoUmbralPoly r).coeff j : ℂ) * lambertMoment j q := by
  have hLHS : HasSum (fun n : ℕ ↦ (((2 * r - 1).factorial : PowerSeries ℂ) *
        macMahonPowerSumSeries ℂ (-2) r).coeff n * q ^ n)
      (((2 * r - 1).factorial : ℂ) * macMahonPowerSum (-2) r q) := by
    have h1 := (hasSum_macMahonPowerSumSeries_of_abs_le_two
      (a := (-2 : ℝ)) (by norm_num) r hq).mul_left ((2 * r - 1).factorial : ℂ)
    push_cast at h1; refine h1.congr_fun fun n ↦ ?_
    rw [show ((2 * r - 1).factorial : PowerSeries ℂ) =
      PowerSeries.C ((2 * r - 1).factorial : ℂ) by simp, PowerSeries.coeff_C_mul, mul_assoc]
  have hRHS : HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 (2 * r - 1),
        PowerSeries.C ((negTwoUmbralPoly r).coeff j : ℂ) * lambertMomentSeries ℂ j).coeff n *
        q ^ n)
      (∑ j ∈ Finset.Icc 1 (2 * r - 1),
        ((negTwoUmbralPoly r).coeff j : ℂ) * lambertMoment j q) := by
    refine (hasSum_sum fun j (_ : j ∈ Finset.Icc 1 (2 * r - 1)) ↦
      (hasSum_lambertMomentSeries j hq).mul_left ((negTwoUmbralPoly r).coeff j : ℂ)).congr_fun
      fun n ↦ ?_
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_C_mul, mul_assoc]
  rw [factorial_mul_macMahonPowerSumSeries_neg_two ℂ hr] at hLHS; exact hLHS.unique hRHS
/-- **Upper half-plane umbral identity**: for every $r \ge 1$ and
$\tau \in \mathbb{H}$,
$(2r - 1)!\,H_r(-2, q(\tau)) = \sum_{j=1}^{2r-1} ([X^j] P_r(X))\,\mathbf{S}_j(q(\tau))$. -/
theorem factorial_mul_macMahonPowerSumUpper_neg_two {r : ℕ} (hr : 1 ≤ r) (τ : ℍ) :
    ((2 * r - 1).factorial : ℂ) * macMahonPowerSumUpper (-2) r τ =
      ∑ j ∈ Finset.Icc 1 (2 * r - 1),
        ((negTwoUmbralPoly r).coeff j : ℂ) * lambertMomentUpper j τ := by
  rw [macMahonPowerSumUpper_apply]; simp_rw [lambertMomentUpper_apply]
  exact factorial_mul_macMahonPowerSum_neg_two hr
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
/-- Base case $r = 1$ of `\label{umbral1}`: $U_1(-2, q) = H_1(-2, q) = \mathbf{S}_1(q)$ for
$\|q\| < 1$. -/
theorem macMahonSeries_neg_two_one_eq_lambertMoment {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-2) 1 q = lambertMoment 1 q := by
  simpa using factorial_mul_macMahonPowerSum_neg_two le_rfl hq
end UmbralExpansion

/-! ### 3. Proof Under Standard Lean Axioms of Andrews–Rose Level-One Quasimodularity -/
section AndrewsRoseQuasiModularity
/-- Weight-$2$ Eisenstein relation $E_2(\tau) = 1 - 24\,\mathbf{S}_1(q(\tau))$ on $\mathbb{H}$. -/
theorem E2_eq_one_sub_twenty_four_mul_lambertMomentUpper_one (τ : ℍ) :
    EisensteinSeries.E2 τ = 1 - 24 * lambertMomentUpper 1 τ := by
  have h1 : HasSum (fun m : ℕ ↦
      (if m = 0 then (1 : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ m) 1 := by
    simpa using hasSum_single 0
      (f := fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ m)
      fun m hm ↦ by simp [hm]
  have hsub := h1.sub ((hasSum_qExpansion_lambertMomentUpper 1 τ).mul_left (24 : ℂ))
  have hE2 : HasSum (fun m : ℕ ↦
      (if m = 0 then 1 else -24 * (σ 1 m : ℂ)) * Function.Periodic.qParam 1 τ ^ m)
      (EisensteinSeries.E2 τ) := by
    simpa [Function.Periodic.qParam, Complex.ofReal_one, div_one, smul_eq_mul] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  refine hE2.unique (hsub.congr_fun fun m ↦ ?_)
  rw [coeff_lambertMomentSeries_eq_sigma]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]; ring

/-- Inverse weight-$2$ relation $\mathbf{S}_1(q(\tau)) = (1 - E_2(\tau)) / 24$ on $\mathbb{H}$. -/
theorem lambertMomentUpper_one_eq_sub_E2_div (τ : ℍ) :
    lambertMomentUpper 1 τ = (1 - EisensteinSeries.E2 τ) / 24 := by
  rw [E2_eq_one_sub_twenty_four_mul_lambertMomentUpper_one τ]; ring
/-- Membership $\mathbf{S}_1 \in \widetilde{M}_{\le 2}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem lambertMomentUpper_one_mem_mixedQuasiModularSubmodule :
    lambertMomentUpper 1 ∈ mixedQuasiModularSubmodule ⊤ 2 := by
  have hfun : lambertMomentUpper 1 = (24⁻¹ : ℂ) • ((1 : ℍ → ℂ) - EisensteinSeries.E2) := by
    ext τ; rw [lambertMomentUpper_one_eq_sub_E2_div τ]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring
  rw [hfun]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (one_mem_mixedQuasiModularSubmodule ⊤ 2) ?_)
  exact mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl
    (E2_mem_quasiModularSubmodule ⊤)
/-- Membership $\mathbf{S}_1 \in \mathbb{C}[E_2, E_4, E_6]$. -/
theorem lambertMomentUpper_one_mem_range_evalE₂E₄E₆ :
    lambertMomentUpper 1 ∈ evalE₂E₄E₆.range :=
  mem_range_evalE₂E₄E₆_of_mem_mixedQuasiModularSubmodule
    lambertMomentUpper_one_mem_mixedQuasiModularSubmodule
/-- Evaluation $\partial_{E_2} \mathbf{S}_1 = -1/24$ in $\mathbb{C}[E_2, E_4, E_6]$. -/
theorem quasiModularDerivE2_lambertMomentUpper_one :
    quasiModularDerivE2 ⟨lambertMomentUpper 1, lambertMomentUpper_one_mem_range_evalE₂E₄E₆⟩ =
      algebraMap ℂ evalE₂E₄E₆.range (-1 / 24) := by
  let P : MvPolynomial (Fin 3) ℂ := (24⁻¹ : ℂ) • (1 - MvPolynomial.X 0)
  have hP_eval : evalE₂E₄E₆ P = lambertMomentUpper 1 := by
    ext τ; rw [lambertMomentUpper_one_eq_sub_E2_div τ]; simp [P]; ring
  have heq : (⟨lambertMomentUpper 1, lambertMomentUpper_one_mem_range_evalE₂E₄E₆⟩ :
      evalE₂E₄E₆.range) = ⟨evalE₂E₄E₆ P, AlgHom.mem_range_self evalE₂E₄E₆ P⟩ := by
    ext τ; simp [hP_eval]
  rw [heq, quasiModularDerivE2_mk_evalE₂E₄E₆]
  ext τ; simp [P, MvPolynomial.pderiv_X, div_eq_inv_mul]
private lemma bernoulli_two_mul_add_two_ne_zero {i : ℕ} (hi : 1 ≤ i) :
    (bernoulli (2 * i + 2) : ℂ) ≠ 0 := by
  intro hb
  have hm : i + 1 ≠ 0 := by omega
  have hzeta_ne : riemannZeta (2 * ((i + 1 : ℕ) : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_cast; omega)
  have hzeta := riemannZeta_two_mul_nat hm
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, hb, mul_zero, zero_div] at hzeta
  exact hzeta_ne (by simpa [Nat.cast_mul] using hzeta)
/-- For $i \ge 1$, the odd Lambert moment $\mathbf{S}_{2i+1}(q(\tau))$ is an affine multiple of the
normalized level-one Eisenstein modular form $E_{2i+2}(\tau)$:
$\mathbf{S}_{2i+1}(q(\tau)) = \frac{B_{2i+2}}{4i + 4}\,(1 - E_{2i+2}(\tau))$. -/
theorem lambertMomentUpper_odd_of_pos_eq_sub_E {i : ℕ} (hi : 1 ≤ i) (τ : ℍ) :
    lambertMomentUpper (2 * i + 1) τ =
      ((bernoulli (2 * i + 2) : ℂ) / (2 * (2 * i + 2 : ℕ))) *
        (1 - ModularForm.E (by omega : 3 ≤ 2 * i + 2) τ) := by
  have hk : 3 ≤ 2 * i + 2 := by omega
  have hE := EisensteinSeries.q_expansion_bernoulli hk ⟨i + 1, by omega⟩ τ
  have htsum : (∑' n : ℕ+, (σ (2 * i + 1) n : ℂ) *
        Complex.exp (2 * π * I * τ) ^ (n : ℤ)) = lambertMomentUpper (2 * i + 1) τ := by
    rw [← (hasSum_qExpansion_lambertMomentUpper (2 * i + 1) τ).tsum_eq,
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
        (σ (2 * i + 1) n : ℂ) * Complex.exp (2 * π * I * τ) ^ (n : ℤ)),
      ← tsum_zero_pnat_eq_tsum_nat
        (hasSum_qExpansion_lambertMomentUpper (2 * i + 1) τ).summable]
    simp only [coeff_lambertMomentSeries, ↓reduceIte, zero_mul, zero_add]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
      (if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℂ) ^ (2 * i + 1)) *
        Function.Periodic.qParam 1 τ ^ n)]
    refine tsum_congr fun m ↦ ?_
    rw [← coeff_lambertMomentSeries, coeff_lambertMomentSeries_eq_sigma, zpow_natCast]
    simp [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [show 2 * i + 2 - 1 = 2 * i + 1 by omega, htsum] at hE
  have hsub : 1 - ModularForm.E hk τ =
      (2 * ((2 * i + 2 : ℕ) : ℂ) / (bernoulli (2 * i + 2) : ℂ)) *
        lambertMomentUpper (2 * i + 1) τ := by linear_combination -hE
  have hb : (bernoulli (2 * i + 2) : ℂ) ≠ 0 := bernoulli_two_mul_add_two_ne_zero hi
  have hk0 : ((2 * i + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub]; field_simp [hb, hk0]
/-- Every odd Lambert moment $\mathbf{S}_{2i+1}$ ($i \in \mathbb{N}$) belongs to
$\widetilde{M}_{\le 2i+2}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem lambertMomentUpper_odd_mem_mixedQuasiModularSubmodule (i : ℕ) :
    lambertMomentUpper (2 * i + 1) ∈ mixedQuasiModularSubmodule ⊤ (2 * i + 2) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · exact lambertMomentUpper_one_mem_mixedQuasiModularSubmodule
  have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
  have hk : 3 ≤ 2 * i + 2 := by omega
  have hfun : lambertMomentUpper (2 * i + 1) =
      ((bernoulli (2 * i + 2) : ℂ) / (2 * (2 * i + 2 : ℕ))) •
        ((1 : ℍ → ℂ) - ⇑(ModularForm.E hk)) := by
    ext τ; rw [lambertMomentUpper_odd_of_pos_eq_sub_E hi τ]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  rw [hfun]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (one_mem_mixedQuasiModularSubmodule ⊤ _) ?_)
  exact mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (p := 0)
    (mem_quasiModularSubmodule_zero_iff.mpr
      ⟨(ModularForm.E hk).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm, rfl⟩)
/-- Every odd Lambert moment $\mathbf{S}_{2i+1}$ belongs to $\mathbb{C}[E_2, E_4, E_6]$. -/
theorem lambertMomentUpper_odd_mem_range_evalE₂E₄E₆ (i : ℕ) :
    lambertMomentUpper (2 * i + 1) ∈ evalE₂E₄E₆.range :=
  mem_range_evalE₂E₄E₆_of_mem_mixedQuasiModularSubmodule
    (lambertMomentUpper_odd_mem_mixedQuasiModularSubmodule i)
/-- Vanishing $\partial_{E_2} \mathbf{S}_{2i+1} = 0$ for all $i \ge 1$. -/
theorem quasiModularDerivE2_lambertMomentUpper_odd_of_pos {i : ℕ} (hi : 1 ≤ i) :
    quasiModularDerivE2
      ⟨lambertMomentUpper (2 * i + 1), lambertMomentUpper_odd_mem_range_evalE₂E₄E₆ i⟩ = 0 := by
  have hk : 3 ≤ 2 * i + 2 := by omega
  set c : ℂ := (bernoulli (2 * i + 2) : ℂ) / (2 * (2 * i + 2 : ℕ))
  let eMF : evalE₂E₄E₆.range :=
    ⟨⇑(ModularForm.E hk), modularForm_mem_range_evalE₂E₄E₆ (ModularForm.E hk)⟩
  have heq : (⟨lambertMomentUpper (2 * i + 1),
        lambertMomentUpper_odd_mem_range_evalE₂E₄E₆ i⟩ : evalE₂E₄E₆.range) =
      c • ((1 : evalE₂E₄E₆.range) - eMF) := by
    ext τ; change lambertMomentUpper (2 * i + 1) τ = c * (1 - ModularForm.E hk τ)
    exact lambertMomentUpper_odd_of_pos_eq_sub_E hi τ
  rw [heq, Derivation.map_smul, map_sub, Derivation.map_one_eq_zero,
    quasiModularDerivE2_modularForm (ModularForm.E hk), sub_zero, smul_zero]
private lemma factorial_smul_macMahonPowerSumUpper_neg_two_eq_odd_sum {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r - 1).factorial : ℂ) • macMahonPowerSumUpper (-2) r =
      ∑ i ∈ Finset.range r,
        ((negTwoUmbralPoly r).coeff (2 * i + 1) : ℂ) • lambertMomentUpper (2 * i + 1) := by
  ext τ
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    factorial_mul_macMahonPowerSumUpper_neg_two hr τ]
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ ↦ 2 * i + 1)
    (fun i hi _ ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
    (fun _ _ _ _ _ _ h ↦ by omega) (fun j hj hne ↦ ?_) (fun _ _ _ ↦ rfl)
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · exfalso; rw [coeff_negTwoUmbralPoly_two_mul] at hne; simp at hne
  · exact ⟨k, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), hne, rfl⟩
/-- Membership $H_r(-2) \in \widetilde{M}_{\le 2r}(\mathrm{SL}_2(\mathbb{Z}))$ for every
$r \in \mathbb{N}$. -/
theorem macMahonPowerSumUpper_neg_two_mem_mixedQuasiModularSubmodule (r : ℕ) :
    macMahonPowerSumUpper (-2) r ∈ mixedQuasiModularSubmodule ⊤ (2 * r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  have hfac_ne : ((2 * r - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum_mem : (((2 * r - 1).factorial : ℂ) • macMahonPowerSumUpper (-2) r) ∈
      mixedQuasiModularSubmodule ⊤ (2 * r) := by
    rw [factorial_smul_macMahonPowerSumUpper_neg_two_eq_odd_sum hr]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact mono_weight_mixedQuasiModularSubmodule (by rw [Finset.mem_range] at hi; omega)
      (lambertMomentUpper_odd_mem_mixedQuasiModularSubmodule i)
  simpa [smul_smul, inv_mul_cancel₀ hfac_ne] using
    Submodule.smul_mem (mixedQuasiModularSubmodule ⊤ (2 * r))
      (((2 * r - 1).factorial : ℂ)⁻¹) hsum_mem
/-- Membership $H_r(-2) \in \mathbb{C}[E_2, E_4, E_6]$ for every $r \in \mathbb{N}$. -/
theorem macMahonPowerSumUpper_neg_two_mem_range_evalE₂E₄E₆ (r : ℕ) :
    macMahonPowerSumUpper (-2) r ∈ evalE₂E₄E₆.range :=
  mem_range_evalE₂E₄E₆_of_mem_mixedQuasiModularSubmodule
    (macMahonPowerSumUpper_neg_two_mem_mixedQuasiModularSubmodule r)

/-- Exact evaluation $\partial_{E_2} H_r(-2) = (-1)^r ((r - 1)!)^2 / (24 (2r - 1)!)$ in
$\mathbb{C}[E_2, E_4, E_6]$ for every $r \ge 1$. -/
theorem quasiModularDerivE2_macMahonPowerSumUpper_neg_two {r : ℕ} (hr : 1 ≤ r) :
    quasiModularDerivE2
        ⟨macMahonPowerSumUpper (-2) r, macMahonPowerSumUpper_neg_two_mem_range_evalE₂E₄E₆ r⟩ =
      algebraMap ℂ evalE₂E₄E₆.range
        (((-1 : ℂ) ^ r * ((r - 1).factorial : ℂ) ^ 2) /
          (24 * ((2 * r - 1).factorial : ℂ))) := by
  have hfac_ne : ((2 * r - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrel : ((2 * r - 1).factorial : ℂ) •
        (⟨macMahonPowerSumUpper (-2) r,
          macMahonPowerSumUpper_neg_two_mem_range_evalE₂E₄E₆ r⟩ : evalE₂E₄E₆.range) =
      ∑ i ∈ Finset.range r, ((negTwoUmbralPoly r).coeff (2 * i + 1) : ℂ) •
        ⟨lambertMomentUpper (2 * i + 1), lambertMomentUpper_odd_mem_range_evalE₂E₄E₆ i⟩ := by
    ext τ
    simpa [Finset.sum_apply] using
      congrFun (factorial_smul_macMahonPowerSumUpper_neg_two_eq_odd_sum hr) τ
  have hderiv := congrArg quasiModularDerivE2 hrel
  rw [Derivation.map_smul, map_sum, Finset.sum_eq_single 0] at hderiv
  · have h0_sub : (⟨lambertMomentUpper (2 * 0 + 1),
        lambertMomentUpper_odd_mem_range_evalE₂E₄E₆ 0⟩ : evalE₂E₄E₆.range) =
      ⟨lambertMomentUpper 1, lambertMomentUpper_one_mem_range_evalE₂E₄E₆⟩ := rfl
    rw [Derivation.map_smul, h0_sub, show 2 * 0 + 1 = 1 from rfl,
      quasiModularDerivE2_lambertMomentUpper_one, coeff_negTwoUmbralPoly_one hr] at hderiv
    have hinv := congrArg (((2 * r - 1).factorial : ℂ)⁻¹ • ·) hderiv
    rw [smul_smul, inv_mul_cancel₀ hfac_ne, one_smul, smul_smul, Algebra.algebraMap_eq_smul_one,
      smul_smul, ← Algebra.algebraMap_eq_smul_one] at hinv
    rw [hinv]; congr 1
    have hr1 : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r - 1)) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    push_cast; rw [hr1]; field_simp [hfac_ne]
  · intro i _ hi0
    rw [Derivation.map_smul, quasiModularDerivE2_lambertMomentUpper_odd_of_pos
      (Nat.one_le_iff_ne_zero.mpr hi0), smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr hr) h0
/-- **Andrews–Rose level-one quasimodularity**: for every $t \in \mathbb{N}$, the MacMahon-type
divisor multisum $U_t(-2, q(\tau))$ belongs to the mixed-weight quasimodular space
$\widetilde{M}_{\le 2t}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule (t : ℕ) :
    macMahonUpper (-2) t ∈ mixedQuasiModularSubmodule ⊤ (2 * t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [macMahonUpper_zero, mul_zero]; exact const_mem_mixedQuasiModularSubmodule ⊤ 0 1
    have ht_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht0
    have hsum_mem : ((t : ℂ) • macMahonUpper (-2) t) ∈ mixedQuasiModularSubmodule ⊤ (2 * t) := by
      rw [mul_macMahonUpper_eq_sum_macMahonPowerSumUpper (-2) t]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
      have hprod := mul_mem_mixedQuasiModularSubmodule (ih (t - j) (by omega))
        (macMahonPowerSumUpper_neg_two_mem_mixedQuasiModularSubmodule j)
      rwa [show 2 * (t - j) + 2 * j = 2 * t by omega] at hprod
    simpa [smul_smul, inv_mul_cancel₀ ht_ne] using
      Submodule.smul_mem (mixedQuasiModularSubmodule ⊤ (2 * t)) ((t : ℂ)⁻¹) hsum_mem
/-- Every $U_t(-2, q(\tau))$ ($t \in \mathbb{N}$) lies in the level-one quasimodular polynomial
algebra $\mathbb{C}[E_2, E_4, E_6]$. -/
theorem macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ (t : ℕ) :
    macMahonUpper (-2) t ∈ evalE₂E₄E₆.range :=
  mem_range_evalE₂E₄E₆_of_mem_mixedQuasiModularSubmodule
    (macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule t)
end AndrewsRoseQuasiModularity

/-! ### 4. Formal $E_2$-Derivative of $U_t(-2, q)$: Erratum Disproof and Sharp Repair -/
section QuasiModularDerivNegTwo
private lemma derivation_of_newton_girard {A : Type*} [CommRing A] [Algebra ℂ A]
    (δ : Derivation ℂ A A) {u h : ℕ → A} (hu0 : u 0 = 1)
    (hng : ∀ k : ℕ, (k : ℂ) • u k = ∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (j - 1) • (u (k - j) * h j))
    (t : ℕ) :
    δ (u t) = -∑ j ∈ Finset.Icc 1 t, ((-1 : ℂ) ^ j / (j : ℂ)) • (u (t - j) * δ (h j)) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hu0]
    have ht_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht0
    have hstep := congrArg δ (hng t)
    rw [Derivation.map_smul, map_sum] at hstep
    have hleib (j : ℕ) (_ : j ∈ Finset.Icc 1 t) :
        δ ((-1 : ℂ) ^ (j - 1) • (u (t - j) * h j)) =
          (-1 : ℂ) ^ (j - 1) • (u (t - j) * δ (h j)) +
          (-1 : ℂ) ^ (j - 1) • (h j * δ (u (t - j))) := by
      rw [Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add,
        mul_comm (h j)]
    rw [Finset.sum_congr rfl hleib, Finset.sum_add_distrib] at hstep
    have hdouble : (∑ j ∈ Finset.Icc 1 t, (-1 : ℂ) ^ (j - 1) • (h j * δ (u (t - j)))) =
        ∑ i ∈ Finset.Icc 1 t,
          (-((-1 : ℂ) ^ i * ((t : ℂ) - (i : ℂ)) / (i : ℂ))) • (u (t - i) * δ (h i)) := by
      have hexpand (j : ℕ) (hj : j ∈ Finset.Icc 1 t) :
          (-1 : ℂ) ^ (j - 1) • (h j * δ (u (t - j))) = ∑ i ∈ Finset.Icc 1 (t - j),
            (-((-1 : ℂ) ^ (j - 1) * ((-1 : ℂ) ^ i / (i : ℂ)))) •
              (u (t - j - i) * h j * δ (h i)) := by
        obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
        rw [ih (t - j) (by omega), mul_neg, smul_neg, Finset.mul_sum, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm, smul_smul, ← _root_.neg_smul, ← mul_assoc, mul_comm (h j)]
      rw [Finset.sum_congr rfl hexpand, ← Finset.sum_sigma (f := fun p : (j : ℕ) × ℕ ↦
        (-((-1 : ℂ) ^ (p.1 - 1) * ((-1 : ℂ) ^ p.2 / (p.2 : ℂ)))) •
          (u (t - p.1 - p.2) * h p.1 * δ (h p.2)))]
      have hbij : (∑ p ∈ (Finset.Icc 1 t).sigma (fun j ↦ Finset.Icc 1 (t - j)),
            (-((-1 : ℂ) ^ (p.1 - 1) * ((-1 : ℂ) ^ p.2 / (p.2 : ℂ)))) •
              (u (t - p.1 - p.2) * h p.1 * δ (h p.2))) =
          ∑ q ∈ (Finset.Icc 1 t).sigma (fun i ↦ Finset.Icc 1 (t - i)),
            (-((-1 : ℂ) ^ (q.2 - 1) * ((-1 : ℂ) ^ q.1 / (q.1 : ℂ)))) •
              (u (t - q.1 - q.2) * h q.2 * δ (h q.1)) :=
        Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega, rfl⟩)
          (fun p _ ↦ by rw [show t - p.1 - p.2 = t - p.2 - p.1 by omega])
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨_, hit⟩ := Finset.mem_Icc.mp hi
      have hinner : (∑ j ∈ Finset.Icc 1 (t - i), (-1 : ℂ) ^ (j - 1) • (u (t - i - j) * h j)) =
          ((t : ℂ) - (i : ℂ)) • u (t - i) := by rw [← hng (t - i), Nat.cast_sub hit]
      have hpull : (∑ j ∈ Finset.Icc 1 (t - i),
            (-((-1 : ℂ) ^ (j - 1) * ((-1 : ℂ) ^ i / (i : ℂ)))) •
              (u (t - i - j) * h j * δ (h i))) =
          (-((-1 : ℂ) ^ i / (i : ℂ))) •
            ((∑ j ∈ Finset.Icc 1 (t - i), (-1 : ℂ) ^ (j - 1) • (u (t - i - j) * h j)) *
              δ (h i)) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, smul_smul]; congr 1; ring
      rw [hpull, hinner, smul_mul_assoc, smul_smul]; congr 1; ring
    rw [hdouble, ← Finset.sum_add_distrib] at hstep
    have hcomb : (∑ i ∈ Finset.Icc 1 t,
          ((-1 : ℂ) ^ (i - 1) • (u (t - i) * δ (h i)) +
            (-((-1 : ℂ) ^ i * ((t : ℂ) - (i : ℂ)) / (i : ℂ))) • (u (t - i) * δ (h i)))) =
        (t : ℂ) • (-∑ i ∈ Finset.Icc 1 t, ((-1 : ℂ) ^ i / (i : ℂ)) • (u (t - i) * δ (h i))) := by
      rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hi_ne : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hi_pow : (-1 : ℂ) ^ i = -((-1 : ℂ) ^ (i - 1)) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        ring
      rw [← add_smul, ← _root_.neg_smul, smul_smul]; congr 1; rw [hi_pow]; field_simp [hi_ne]; ring
    rw [hcomb] at hstep
    simpa [smul_smul, inv_mul_cancel₀ ht_ne] using congrArg ((t : ℂ)⁻¹ • ·) hstep
private lemma neg_two_deriv_coeff_eq {j : ℕ} (hj : 1 ≤ j) :
    -((-1 : ℂ) ^ j / (j : ℂ) *
        (((-1 : ℂ) ^ j * ((j - 1).factorial : ℂ) ^ 2) / (24 * ((2 * j - 1).factorial : ℂ)))) =
      -(1 / 12 : ℂ) * (1 / ((j : ℂ) ^ 2 * ((2 * j).choose j : ℂ))) := by
  have hjC : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfacC : ((2 * j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchooseC : ((2 * j).choose j : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnat : 12 * j ^ 2 * (2 * j).choose j * ((j - 1).factorial) ^ 2 =
      24 * j * (2 * j - 1).factorial := by
    have hcm := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
    rw [show 2 * j - j = j by omega, ← Nat.mul_factorial_pred (by omega : j ≠ 0),
      ← Nat.mul_factorial_pred (by omega : 2 * j ≠ 0)] at hcm
    linear_combination 12 * hcm
  have hcast : (12 : ℂ) * (j : ℂ) ^ 2 * ((2 * j).choose j : ℂ) *
      ((j - 1).factorial : ℂ) ^ 2 =
      24 * (j : ℂ) * ((2 * j - 1).factorial : ℂ) := by exact_mod_cast hnat
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hd1 : (24 : ℂ) * (j : ℂ) * ((2 * j - 1).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hjC) hfacC
  have hd2 : (12 : ℂ) * (j : ℂ) ^ 2 * ((2 * j).choose j : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hjC)) hchooseC
  have hlhs1 : -((-1 : ℂ) ^ j / (j : ℂ) *
        (((-1 : ℂ) ^ j * ((j - 1).factorial : ℂ) ^ 2) / (24 * ((2 * j - 1).factorial : ℂ)))) =
      -(((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * ((j - 1).factorial : ℂ) ^ 2 /
        (24 * (j : ℂ) * ((2 * j - 1).factorial : ℂ))) := by ring
  have hdiv : ((j - 1).factorial : ℂ) ^ 2 / (24 * (j : ℂ) * ((2 * j - 1).factorial : ℂ)) =
      1 / (12 * (j : ℂ) ^ 2 * ((2 * j).choose j : ℂ)) := by
    rw [div_eq_div_iff hd1 hd2]; linear_combination hcast
  rw [hlhs1, hsign, one_mul, hdiv]; ring
/-- **Repaired $\partial_{E_2} U_t(-2, q)$ formula (subalgebra form)**: for every
$t \in \mathbb{N}$,
$\partial_{E_2} U_t(-2, q) = -\frac{1}{12} \sum_{j=1}^t \frac{U_{t-j}(-2, q)}{j^2 \binom{2j}{j}}$
in $\mathbb{C}[E_2, E_4, E_6]$. -/
theorem quasiModularDerivE2_macMahonUpper_neg_two_subalgebra (t : ℕ) :
    quasiModularDerivE2
        ⟨macMahonUpper (-2) t, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ t⟩ =
      -(1 / 12 : ℂ) • ∑ j ∈ Finset.Icc 1 t,
        (1 / ((j : ℂ) ^ 2 * ((2 * j).choose j : ℂ))) •
          ⟨macMahonUpper (-2) (t - j), macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ (t - j)⟩ := by
  let u : ℕ → evalE₂E₄E₆.range :=
    fun k ↦ ⟨macMahonUpper (-2) k, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ k⟩
  let h : ℕ → evalE₂E₄E₆.range :=
    fun j ↦ ⟨macMahonPowerSumUpper (-2) j, macMahonPowerSumUpper_neg_two_mem_range_evalE₂E₄E₆ j⟩
  have hu0 : u 0 = 1 := by ext τ; simp [u]
  have hng : ∀ k : ℕ,
      (k : ℂ) • u k = ∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (j - 1) • (u (k - j) * h j) := fun k ↦ by
    ext τ; simpa [u, h, Finset.sum_apply] using
      congrFun (mul_macMahonUpper_eq_sum_macMahonPowerSumUpper (-2) k) τ
  have hder := derivation_of_newton_girard quasiModularDerivE2 hu0 hng t
  change quasiModularDerivE2 (u t) = _
  rw [hder, _root_.neg_smul (1 / 12 : ℂ), Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
  rw [show quasiModularDerivE2 (h j) = algebraMap ℂ evalE₂E₄E₆.range
      (((-1 : ℂ) ^ j * ((j - 1).factorial : ℂ) ^ 2) / (24 * ((2 * j - 1).factorial : ℂ))) from
    quasiModularDerivE2_macMahonPowerSumUpper_neg_two hj1]
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, smul_smul,
    ← _root_.neg_smul, ← _root_.neg_smul, neg_two_deriv_coeff_eq hj1, neg_mul, _root_.neg_smul]
/-- **Repaired $\partial_{E_2} U_t(-2, q)$ formula (function form)**: for every $t \in \mathbb{N}$,
$\partial_{E_2} U_t(-2, q) = -\frac{1}{12} \sum_{j=1}^t \frac{U_{t-j}(-2, q)}{j^2 \binom{2j}{j}}$
as functions $\mathbb{H} \to \mathbb{C}$. -/
theorem quasiModularDerivE2_macMahonUpper_neg_two (t : ℕ) :
    (quasiModularDerivE2
        ⟨macMahonUpper (-2) t, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ t⟩ : ℍ → ℂ) =
      -(1 / 12 : ℂ) • ∑ j ∈ Finset.Icc 1 t,
        ((1 / ((j : ℂ) ^ 2 * ((2 * j).choose j : ℂ))) • macMahonUpper (-2) (t - j)) := by
  ext τ
  simpa [Finset.sum_apply] using congrFun
    (congrArg Subtype.val (quasiModularDerivE2_macMahonUpper_neg_two_subalgebra t)) τ
/-- Explicit $t = 1$ evaluation $\partial_{E_2} U_1(-2, q) = -1/24$ in
$\mathbb{C}[E_2, E_4, E_6]$. -/
theorem quasiModularDerivE2_macMahonUpper_neg_two_one :
    quasiModularDerivE2
        ⟨macMahonUpper (-2) 1, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ 1⟩ =
      algebraMap ℂ evalE₂E₄E₆.range (-1 / 24) := by
  rw [quasiModularDerivE2_macMahonUpper_neg_two_subalgebra 1]; ext τ; simp; norm_num
/-- **Erratum counterexample at $t = 1$**: the printed prefactor $-1/2$ evaluates at $t = 1$ to
$-1/4$, which differs from the true derivative $\partial_{E_2} U_1(-2, q) = -1/24$. -/
theorem quasiModularDerivE2_macMahonUpper_neg_two_one_ne_verbatim :
    (quasiModularDerivE2
        ⟨macMahonUpper (-2) 1, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ 1⟩ : ℍ → ℂ) ≠
      -(1 / 2 : ℂ) • ∑ j ∈ Finset.Icc (1 : ℕ) 1,
        ((1 / ((j : ℂ) ^ 2 * ((2 * j).choose j : ℂ))) • macMahonUpper (-2) (1 - j)) := by
  intro h
  have hI := congrFun h UpperHalfPlane.I
  rw [congrArg Subtype.val quasiModularDerivE2_macMahonUpper_neg_two_one] at hI
  simp at hI; norm_num at hI
/-- **Negation of the verbatim $-1/2$ claim**: the printed prefactor $-1/2$ fails to hold for all
$t \in \mathbb{N}$ (already at $t = 1$). -/
theorem not_forall_quasiModularDerivE2_macMahonUpper_neg_two_verbatim :
    ¬ ∀ t : ℕ,
      (quasiModularDerivE2
          ⟨macMahonUpper (-2) t, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ t⟩ : ℍ → ℂ) =
        -(1 / 2 : ℂ) • ∑ j ∈ Finset.Icc 1 t,
          ((1 / ((j : ℂ) ^ 2 * ((2 * j).choose j : ℂ))) • macMahonUpper (-2) (t - j)) :=
  fun h ↦ quasiModularDerivE2_macMahonUpper_neg_two_one_ne_verbatim (h 1)
private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by decide +kernel

/-- Explicit polynomial representation of the depth-$2$ benchmark
$U_2(-2) = (27 - 30 E_2 + 5 E_2^2 - 2 E_4) / 5760$ on $\mathbb{H}$. -/
theorem macMahonUpper_neg_two_two_eq (τ : ℍ) :
    macMahonUpper (-2) 2 τ =
      (27 - 30 * EisensteinSeries.E2 τ + 5 * EisensteinSeries.E2 τ ^ 2 - 2 * E₄ τ) / 5760 := by
  have hng := congrFun (mul_macMahonUpper_eq_sum_macMahonPowerSumUpper (-2) 2) τ
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc2] at hng
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at hng
  have hU1 : macMahonUpper (-2) 1 τ = (1 - EisensteinSeries.E2 τ) / 24 := by
    rw [macMahonUpper_apply, macMahonSeries_neg_two_one_eq_lambertMoment
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos), ← lambertMomentUpper_apply,
      lambertMomentUpper_one_eq_sub_E2_div]
  have hH1 : macMahonPowerSumUpper (-2) 1 τ = (1 - EisensteinSeries.E2 τ) / 24 := by
    rw [macMahonPowerSumUpper_one, hU1]
  have hS3 : lambertMomentUpper 3 τ = (E₄ τ - 1) / 240 := by
    have h3 := lambertMomentUpper_odd_of_pos_eq_sub_E (i := 1) le_rfl τ
    rw [bernoulli_four_eq] at h3
    change lambertMomentUpper 3 τ = (((-1 / 30 : ℚ) : ℂ) / (2 * (4 : ℕ))) * (1 - E₄ τ) at h3
    push_cast at h3; linear_combination h3
  have hH2 : 6 * macMahonPowerSumUpper (-2) 2 τ =
      lambertMomentUpper 3 τ - lambertMomentUpper 1 τ := by
    have hum := factorial_mul_macMahonPowerSumUpper_neg_two (r := 2) (by decide) τ
    have hIcc3 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
    have hc1 : (negTwoUmbralPoly 2).coeff 1 = -1 := by
      simpa using coeff_negTwoUmbralPoly_one (r := 2) (by decide)
    have hc2 : (negTwoUmbralPoly 2).coeff 2 = 0 := coeff_negTwoUmbralPoly_two_mul 2 1
    have hc3 : (negTwoUmbralPoly 2).coeff 3 = 1 := by
      obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_negTwoUmbralPoly (r := 2) (by decide)
      rw [show (3 : ℕ) = (negTwoUmbralPoly 2).natDegree by omega, ← Polynomial.leadingCoeff]
      exact hmon.leadingCoeff
    rw [show (2 * 2 - 1 : ℕ).factorial = 6 by decide, hIcc3] at hum
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      hc1, hc2, hc3] at hum
    push_cast at hum; linear_combination hum
  rw [pow_zero, pow_one, macMahonUpper_zero, Function.const_apply, hU1, hH1, Nat.cast_two] at hng
  rw [hS3, lambertMomentUpper_one_eq_sub_E2_div] at hH2
  linear_combination hng / 2 - hH2 / 12
/-- Explicit $t = 2$ evaluation $\partial_{E_2} U_2(-2) = (-3 + E_2) / 576$ on $\mathbb{H}$. -/
theorem quasiModularDerivE2_macMahonUpper_neg_two_two (τ : ℍ) :
    (quasiModularDerivE2
        ⟨macMahonUpper (-2) 2, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ 2⟩ : ℍ → ℂ) τ =
      (-3 + EisensteinSeries.E2 τ) / 576 := by
  have h := congrFun (quasiModularDerivE2_macMahonUpper_neg_two 2) τ
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hU1 : macMahonUpper (-2) 1 τ = (1 - EisensteinSeries.E2 τ) / 24 := by
    rw [macMahonUpper_apply, macMahonSeries_neg_two_one_eq_lambertMoment
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos), ← lambertMomentUpper_apply,
      lambertMomentUpper_one_eq_sub_E2_div]
  rw [h, hIcc2]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, hU1, macMahonUpper_zero,
    Function.const_apply, show (2 * 1 : ℕ).choose 1 = 2 by decide,
    show (2 * 2 : ℕ).choose 2 = 6 by decide]
  push_cast; ring
/-- Non-constancy of $\partial_{E_2} U_2(-2)$: unlike $t = 1$, the $E_2$-derivative at $t = 2$ is
non-constant on $\mathbb{H}$, witnessing genuine depth-$2$ quasimodularity of $U_2(-2)$. -/
theorem quasiModularDerivE2_macMahonUpper_neg_two_two_ne_const (c : ℂ) :
    (quasiModularDerivE2
        ⟨macMahonUpper (-2) 2, macMahonUpper_neg_two_mem_range_evalE₂E₄E₆ 2⟩ : ℍ → ℂ) ≠
      Function.const ℍ c := by
  intro hc
  have hE2_const : EisensteinSeries.E2 = Function.const ℍ (576 * c + 3) := by
    ext τ
    have hτ := congrFun hc τ
    rw [quasiModularDerivE2_macMahonUpper_neg_two_two τ, Function.const_apply] at hτ
    rw [Function.const_apply]; linear_combination 576 * hτ
  have heval : evalE₂E₄E₆ (MvPolynomial.X 0) = evalE₂E₄E₆ (MvPolynomial.C (576 * c + 3)) := by
    rw [evalE₂E₄E₆_X_zero, hE2_const, evalE₂E₄E₆_apply, MvPolynomial.aeval_C]
    ext τ; simp
  have hinj := evalE₂E₄E₆_injective heval
  have h0 := congrArg (MvPolynomial.eval ![0, 0, 0]) hinj
  have h1 := congrArg (MvPolynomial.eval ![1, 0, 0]) hinj
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero] at h0 h1
  exact one_ne_zero (h1.trans h0.symm)
end QuasiModularDerivNegTwo
end Papers.arxiv_2409_20400
end

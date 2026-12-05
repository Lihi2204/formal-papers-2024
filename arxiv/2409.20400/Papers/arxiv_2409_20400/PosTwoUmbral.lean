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

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2409_20400.Defs

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProductExt

/-!
# Triangular Series, Umbral Polynomials, and Differential Identities at $a = 2$

Formalization of Lemmas 6.1 and 6.2 (`\label{lemma1_in_2}` and `\label{lemma2_in_2}`) and the
differential recurrence for $T_t(q)$ in Section 6.2 of Amdeberhan–Andrews–Tauraso, *Further study
on MacMahon-type sums of divisors* (`arXiv:2409.20400v1`), all proved under standard Lean
axioms.

## Main declarations

- `oddTriangularPowerSeries`, `gaussTriangularPowerSeries`,
  `iterate_add_eight_X_mul_derivative_gaussTriangularPowerSeries`: formal odd-moment triangular
  series $A_t(X)$, Gauss triangular series $B(X)$, and the formal operator identity
  $(1 + 8 X \frac{d}{dX})^t B(X) = A_{2t}(X)$.
- `oddTriangularSeries`, `gaussTriangularSeries`, `gaussTriangularSeries_ne_zero`,
  `oddTriangularUpper`, `gaussTriangularUpper`, `gaussShiftedProdUpper`,
  `gaussShiftedProdUpper_eq_cexp_mul_gaussTriangularUpper`,
  `pow_eight_mul_cexp_neg_mul_iterate_deriv_gaussShiftedProdUpper`,
  `iterate_add_eight_smul_deriv_gaussTriangularUpper`, `eight_mul_deriv_gaussTriangularUpper`:
  analytic and upper half-plane triangular series and Lemma 6.1.
- `posTwoFactorialSeries`, `posTwoFactorialUpper`, `posTwoUmbralPoly`,
  `four_pow_mul_descFactorial_eq_prod`, `eval_posTwoUmbralPoly_two_mul_add_one`,
  `posTwoFactorialSeries_eq_sum_oddTriangularSeries`,
  `posTwoFactorialUpper_eq_sum_oddTriangularUpper`,
  `posTwoFactorialUpper_one_eq_eight_mul_deriv_gaussTriangularUpper`,
  `posTwoFactorialUpper_eq_eight_deriv_sub`: falling-factorial triangular series $T_t(q)$,
  Lemma 6.2, and the differential recurrence
  $T_t = (8 D - 4 t(t - 1)) T_{t - 1}$.

## Source correspondence

- `main.tex`, Section 6.2 (lines 451–471, 490–493):
  - Lemma 6.1 (`\label{lemma1_in_2}`, lines 451–462): `oddTriangularPowerSeries`,
    `gaussTriangularPowerSeries`, `iterate_add_eight_X_mul_derivative_gaussTriangularPowerSeries`,
    `oddTriangularSeries`, `gaussTriangularSeries`, `oddTriangularUpper`, `gaussTriangularUpper`,
    `gaussShiftedProdUpper`, `gaussShiftedProdUpper_eq_cexp_mul_gaussTriangularUpper`,
    `pow_eight_mul_cexp_neg_mul_iterate_deriv_gaussShiftedProdUpper`,
    `iterate_add_eight_smul_deriv_gaussTriangularUpper`.
  - Lemma 6.2 (`\label{lemma2_in_2}`, lines 465–471): `posTwoFactorialSeries`,
    `posTwoFactorialUpper`, `posTwoUmbralPoly`, `four_pow_mul_descFactorial_eq_prod`,
    `posTwoFactorialSeries_eq_sum_oddTriangularSeries`,
    `posTwoFactorialUpper_eq_sum_oddTriangularUpper`.
  - Theorem 6.1 auxiliary recurrence (lines 490–493): `posTwoFactorialUpper_eq_eight_deriv_sub`.

## Formalization Notes

None.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Derivative
open scoped Manifold ModularForm Polynomial Topology

namespace Papers.arxiv_2409_20400

/-! ### 1. Triangular Series and Lemma 6.1 -/

section TriangularAndLemmaOne

private lemma nat_le_triangular (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have h : 2 * n ≤ n * (n + 1) := by cases n <;> nlinarith
  omega

private lemma one_add_eight_mul_triangular (n : ℕ) :
    1 + 8 * (n * (n + 1) / 2) = (2 * n + 1) ^ 2 := by
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  linarith

private lemma triangular_strictMono : StrictMono (fun n : ℕ ↦ n * (n + 1) / 2) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h2 : 2 * ((n + 1) * ((n + 1) + 1) / 2) = (n + 1) * ((n + 1) + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
  nlinarith

private lemma coeff_X_mul_derivative {R : Type*} [CommRing R] (f : PowerSeries R) (m : ℕ) :
    (PowerSeries.X * PowerSeries.derivative f).coeff m = f.coeff m * (m : R) := by
  rcases m with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

/-- The formal odd-moment triangular power series
$A_t(X) = \sum_{n \ge 0} (2n + 1)^t X^{n(n + 1)/2} \in R\llbracket X \rrbracket$. -/
def oddTriangularPowerSeries (R : Type*) [CommRing R] (t : ℕ) : PowerSeries R :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1), if n * (n + 1) / 2 = m then (2 * (n : R) + 1) ^ t else 0

/-- Explicit definition of `oddTriangularPowerSeries`. -/
theorem oddTriangularPowerSeries_def (R : Type*) [CommRing R] (t : ℕ) :
    oddTriangularPowerSeries R t = PowerSeries.mk fun m ↦
      ∑ n ∈ Finset.range (m + 1), if n * (n + 1) / 2 = m then (2 * (n : R) + 1) ^ t else 0 := (rfl)

/-- Degree-$m$ coefficient of `oddTriangularPowerSeries`. -/
@[simp, grind =] theorem coeff_oddTriangularPowerSeries (R : Type*) [CommRing R] (t m : ℕ) :
    (oddTriangularPowerSeries R t).coeff m =
      ∑ n ∈ Finset.range (m + 1), if n * (n + 1) / 2 = m then (2 * (n : R) + 1) ^ t else 0 := by
  simp [oddTriangularPowerSeries]

/-- Coefficient of `oddTriangularPowerSeries R t` at the triangular degree $n(n + 1)/2$. -/
theorem coeff_oddTriangularPowerSeries_triangular (R : Type*) [CommRing R] (t n : ℕ) :
    (oddTriangularPowerSeries R t).coeff (n * (n + 1) / 2) = (2 * (n : R) + 1) ^ t := by
  rw [coeff_oddTriangularPowerSeries, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; exact ite_eq_right fun hk ↦ hkn (triangular_strictMono.injective hk)
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (nat_le_triangular n))) hn

/-- The formal Gauss triangular power series
$B(X) = \sum_{n \ge 0} X^{n(n + 1)/2} \in R\llbracket X \rrbracket$. -/
def gaussTriangularPowerSeries (R : Type*) [CommRing R] : PowerSeries R :=
  oddTriangularPowerSeries R 0

/-- Explicit definition of `gaussTriangularPowerSeries`. -/
theorem gaussTriangularPowerSeries_def (R : Type*) [CommRing R] :
    gaussTriangularPowerSeries R = oddTriangularPowerSeries R 0 := (rfl)

/-- **Formal Lemma 6.1**: over any commutative ring $R$,
$(1 + 8 X \frac{d}{dX})^t B(X) = A_{2t}(X)$ in $R\llbracket X \rrbracket$. -/
theorem iterate_add_eight_X_mul_derivative_gaussTriangularPowerSeries (R : Type*) [CommRing R]
    (t : ℕ) :
    ((fun f : PowerSeries R ↦ f + 8 * (PowerSeries.X * PowerSeries.derivative f))^[t]
        (gaussTriangularPowerSeries R)) =
      oddTriangularPowerSeries R (2 * t) := by
  induction t with
  | zero => simp [gaussTriangularPowerSeries_def]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    ext m
    rw [map_add, ← map_ofNat PowerSeries.C 8, PowerSeries.coeff_C_mul, coeff_X_mul_derivative,
      coeff_oddTriangularPowerSeries, coeff_oddTriangularPowerSeries, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hnm
    · subst hnm
      have hsq : (1 : R) + 8 * ((n * (n + 1) / 2 : ℕ) : R) = (2 * (n : R) + 1) ^ 2 := by
        simpa using congrArg (Nat.cast (R := R)) (one_add_eight_mul_triangular n)
      calc (2 * (n : R) + 1) ^ (2 * t) +
            8 * ((2 * (n : R) + 1) ^ (2 * t) * ((n * (n + 1) / 2 : ℕ) : R))
          = (1 + 8 * ((n * (n + 1) / 2 : ℕ) : R)) * (2 * (n : R) + 1) ^ (2 * t) := by ring
        _ = (2 * (n : R) + 1) ^ 2 * (2 * (n : R) + 1) ^ (2 * t) := by rw [hsq]
        _ = (2 * (n : R) + 1) ^ (2 * (t + 1)) := by rw [← pow_add]; ring_nf
    · simp

private lemma summable_pow_mul_triangular {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (d : ℕ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d) * r ^ (n * (n + 1) / 2)) := by
  have hbase : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d) * r ^ n) := by
    rcases eq_or_ne r 0 with rfl | hr0'
    · exact (hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]).summable
    · have h1 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n) 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hr0]))
      have h2 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d * r ^ n) * r) :=
        h1.congr fun n ↦ by push_cast; rw [pow_succ]; ring
      exact (summable_mul_right_iff hr0').mp h2
  refine hbase.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr.le (nat_le_triangular n))
    (by positivity)

private lemma triangular_mdiff_and_hasSum_deriv {c : ℕ → ℂ} {C : ℝ} {d : ℕ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ C * (n + 1 : ℝ) ^ d) :
    (∀ {q : ℂ}, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖c n * q ^ (n * (n + 1) / 2)‖)) ∧
      MDiff (fun τ : ℍ ↦ ∑' n : ℕ, c n * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)) ∧
      (∀ τ : ℍ, HasSum
        (fun n : ℕ ↦ ((n * (n + 1) / 2 : ℕ) : ℂ) * c n *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
        (D (fun τ : ℍ ↦ ∑' n : ℕ, c n * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)) τ)) := by
  have hsum_r : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ ‖c n‖ * r ^ (n * (n + 1) / 2)) := fun hr0 hr ↦ by
    refine ((summable_pow_mul_triangular hr0 hr d).mul_left C).of_nonneg_of_le
      (fun n ↦ by positivity) fun n ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hr0 _)
  have hsum_q : ∀ {q : ℂ}, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖c n * q ^ (n * (n + 1) / 2)‖) := fun hq ↦ by
    simpa only [norm_mul, norm_pow] using hsum_r (norm_nonneg _) hq
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * cexp (2 * π * I * w) ^ (n * (n + 1) / 2)
  have hF_aux : ∀ {z : ℂ}, 0 < z.im → DifferentiableAt ℂ F z ∧
      HasSum (fun n : ℕ ↦ c n * (2 * π * I * ((n * (n + 1) / 2 : ℕ) : ℂ) *
        cexp (2 * π * I * z) ^ (n * (n + 1) / 2))) (deriv F z) := fun {z} hz ↦ by
    set ε := z.im / 2
    have hε : 0 < ε := half_pos hz
    have hU : IsOpen {w : ℂ | ε < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hzU : z ∈ {w : ℂ | ε < w.im} := half_lt_self hz
    set r : ℝ := Real.exp (-2 * π * ε)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hu := hsum_r hr_pos.le hr
    have hdiff (n : ℕ) : DifferentiableOn ℂ
        (fun w : ℂ ↦ c n * cexp (2 * π * I * w) ^ (n * (n + 1) / 2)) {w : ℂ | ε < w.im} :=
      (((((differentiable_id.const_mul _).cexp).pow _).const_mul _)).differentiableOn
    have hle (n : ℕ) (w : ℂ) (hw : w ∈ {w : ℂ | ε < w.im}) :
        ‖c n * cexp (2 * π * I * w) ^ (n * (n + 1) / 2)‖ ≤ ‖c n‖ * r ^ (n * (n + 1) / 2) := by
      have hw' : ε < w.im := hw
      rw [norm_mul, norm_pow]; gcongr
      have hre : (2 * π * I * w).re = -2 * π * w.im := by simp [Complex.mul_re, Complex.mul_im]
      rw [Complex.norm_exp, hre]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hw'])
    refine ⟨(differentiableOn_tsum_of_summable_norm hu hdiff hU hle).differentiableAt
      (hU.mem_nhds hzU), ?_⟩
    convert hasSum_deriv_of_summable_norm hu hdiff hU hle hzU using 2 with n
    have hpow : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * w) ^ (n * (n + 1) / 2))
        (2 * π * I * ((n * (n + 1) / 2 : ℕ) : ℂ) *
          cexp (2 * π * I * z) ^ (n * (n + 1) / 2)) z := by
      have heq : (fun w : ℂ ↦ cexp (2 * π * I * w) ^ (n * (n + 1) / 2)) =
          fun w : ℂ ↦ cexp (((n * (n + 1) / 2 : ℕ) : ℂ) * (2 * π * I * w)) :=
        funext fun w ↦ (Complex.exp_nat_mul _ _).symm
      rw [heq]
      have hd : HasDerivAt (fun w : ℂ ↦ cexp (((n * (n + 1) / 2 : ℕ) : ℂ) * (2 * π * I * w)))
          (cexp (((n * (n + 1) / 2 : ℕ) : ℂ) * (2 * π * I * z)) *
            (((n * (n + 1) / 2 : ℕ) : ℂ) * (2 * π * I * 1))) z :=
        (((hasDerivAt_id z).const_mul (2 * π * I)).const_mul
          ((n * (n + 1) / 2 : ℕ) : ℂ)).cexp
      convert hd using 1
      rw [Complex.exp_nat_mul]; ring
    exact ((hpow.const_mul (c n)).deriv).symm
  have hev (τ : ℍ) :
      (fun u : ℍ ↦ ∑' n : ℕ, c n * cexp (2 * π * I * (u : ℂ)) ^ (n * (n + 1) / 2)) ∘ ofComplex =ᶠ[
        𝓝 (τ : ℂ)] F := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [F, ofComplex_apply_of_im_pos hw]
  refine ⟨hsum_q, fun τ ↦ mdifferentiableAt_iff.mpr
    ((hF_aux τ.im_pos).1.congr_of_eventuallyEq (hev τ)), fun τ ↦ ?_⟩
  rw [Derivative.normalizedDerivOfComplex, (hev τ).deriv_eq]
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  convert (hF_aux τ.im_pos).2.mul_left (2 * (π : ℂ) * I)⁻¹ using 2 with n
  field_simp [h2piI]

/-- The odd-moment triangular series
$A_t(q) = \sum_{n = 0}^\infty (2n + 1)^t q^{n(n + 1)/2}$. -/
def oddTriangularSeries (t : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (2 * n + 1 : ℂ) ^ t * q ^ (n * (n + 1) / 2)
/-- Explicit definition of `oddTriangularSeries`. -/
theorem oddTriangularSeries_def (t : ℕ) (q : ℂ) :
    oddTriangularSeries t q = ∑' n : ℕ, (2 * n + 1 : ℂ) ^ t * q ^ (n * (n + 1) / 2) := (rfl)
private lemma norm_oddTriangular_coeff_le (t n : ℕ) :
    ‖(2 * (n : ℂ) + 1) ^ t‖ ≤ (3 : ℝ) ^ t * (n + 1 : ℝ) ^ t := by
  have h1 : ‖(2 * (n : ℂ) + 1)‖ ≤ 3 * (n + 1 : ℝ) := by
    have hnat : (2 * (n : ℂ) + 1) = (((2 * n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hnat, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast; linarith
  calc ‖(2 * (n : ℂ) + 1) ^ t‖ = ‖(2 * (n : ℂ) + 1)‖ ^ t := norm_pow _ t
    _ ≤ (3 * (n + 1 : ℝ)) ^ t := pow_le_pow_left₀ (norm_nonneg _) h1 t
    _ = (3 : ℝ) ^ t * (n + 1 : ℝ) ^ t := mul_pow _ _ t
/-- Absolute summability of the defining series of `oddTriangularSeries t q` on $\|q\| < 1$. -/
theorem summable_norm_oddTriangularTerm (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(2 * n + 1 : ℂ) ^ t * q ^ (n * (n + 1) / 2)‖) :=
  (triangular_mdiff_and_hasSum_deriv (norm_oddTriangular_coeff_le t)).1 hq

/-- Gauss's triangular series $B(q) = \sum_{n = 0}^\infty q^{n(n + 1)/2}$. -/
def gaussTriangularSeries (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)
/-- Explicit definition of `gaussTriangularSeries`. -/
theorem gaussTriangularSeries_def (q : ℂ) :
    gaussTriangularSeries q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := (rfl)
/-- Coincidence $B(q) = A_0(q)$. -/
theorem gaussTriangularSeries_eq_oddTriangularSeries_zero (q : ℂ) :
    gaussTriangularSeries q = oddTriangularSeries 0 q := by
  simp [gaussTriangularSeries_def, oddTriangularSeries_def]
/-- Nonvanishing of Gauss's triangular series $B(q) \neq 0$ everywhere on $\|q\| < 1$. -/
theorem gaussTriangularSeries_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : gaussTriangularSeries q ≠ 0 := by
  rw [gaussTriangularSeries_def, ← Complex.tprod_gauss_triangular hq]
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hm1 : Multipliable (fun m : ℕ ↦ 1 + q ^ (m + 1)) := TauCeti.multipliable_one_add_pow hq
  have hm2 : Multipliable (fun m : ℕ ↦ 1 - q ^ (2 * (m + 1))) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 1).congr fun _ ↦ by ring
  rw [hm1.tprod_mul hm2]
  have h1 : (∏' m : ℕ, (1 + q ^ (m + 1))) ≠ 0 := by
    have heq : (∏' m : ℕ, (1 + q ^ (m + 1))) = ∏' m : ℕ, (1 - q ^ (m + 1) * (-1)) :=
      tprod_congr fun _ ↦ by ring
    rw [heq]
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hq fun m hm ↦ ?_
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    have hneg : q ^ (m + 1) = -1 := by linear_combination hm
    rw [hneg, norm_neg, norm_one] at hqm
    exact lt_irrefl 1 hqm
  have h2 : (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) ≠ 0 := by
    have heq : (∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) = ∏' m : ℕ, (1 - (q ^ 2) ^ (m + 1)) :=
      tprod_congr fun _ ↦ by ring
    rw [heq]
    exact TauCeti.tprod_one_sub_pow_ne_zero hq2
  exact mul_ne_zero h1 h2

/-- Upper half-plane lift $A_t(e^{2\pi i \tau})$ of `oddTriangularSeries`. -/
def oddTriangularUpper (t : ℕ) (τ : ℍ) : ℂ :=
  oddTriangularSeries t (cexp (2 * π * I * (τ : ℂ)))
/-- Explicit function-level definition of `oddTriangularUpper`. -/
theorem oddTriangularUpper_def (t : ℕ) :
    oddTriangularUpper t = fun τ : ℍ ↦ oddTriangularSeries t (cexp (2 * π * I * (τ : ℂ))) := (rfl)
@[simp, grind =] theorem oddTriangularUpper_apply (t : ℕ) (τ : ℍ) :
    oddTriangularUpper t τ = oddTriangularSeries t (cexp (2 * π * I * (τ : ℂ))) := (rfl)
/-- Holomorphy of `oddTriangularUpper t` on $\mathbb{H}$. -/
theorem mdifferentiable_oddTriangularUpper (t : ℕ) : MDiff (oddTriangularUpper t) :=
  (triangular_mdiff_and_hasSum_deriv (norm_oddTriangular_coeff_le t)).2.1
/-- Termwise action of $D = (2\pi i)^{-1} d/d\tau$ on `oddTriangularUpper t`. -/
theorem hasSum_normalizedDerivOfComplex_oddTriangularUpper (t : ℕ) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((n * (n + 1) / 2 : ℕ) : ℂ) * (2 * n + 1 : ℂ) ^ t *
        cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
      (D (oddTriangularUpper t) τ) :=
  (triangular_mdiff_and_hasSum_deriv (norm_oddTriangular_coeff_le t)).2.2 τ

/-- Upper half-plane lift $B(e^{2\pi i \tau})$ of Gauss's triangular series. -/
def gaussTriangularUpper (τ : ℍ) : ℂ :=
  gaussTriangularSeries (cexp (2 * π * I * (τ : ℂ)))
/-- Explicit function-level definition of `gaussTriangularUpper`. -/
theorem gaussTriangularUpper_def :
    gaussTriangularUpper = fun τ : ℍ ↦ gaussTriangularSeries (cexp (2 * π * I * (τ : ℂ))) := (rfl)
@[simp, grind =] theorem gaussTriangularUpper_apply (τ : ℍ) :
    gaussTriangularUpper τ = gaussTriangularSeries (cexp (2 * π * I * (τ : ℂ))) := (rfl)
/-- Coincidence $B = A_0$ on $\mathbb{H}$. -/
theorem gaussTriangularUpper_eq_oddTriangularUpper_zero :
    gaussTriangularUpper = oddTriangularUpper 0 :=
  funext fun _ ↦ gaussTriangularSeries_eq_oddTriangularSeries_zero _
/-- Holomorphy of `gaussTriangularUpper` on $\mathbb{H}$. -/
theorem mdifferentiable_gaussTriangularUpper : MDiff gaussTriangularUpper := by
  rw [gaussTriangularUpper_eq_oddTriangularUpper_zero]
  exact mdifferentiable_oddTriangularUpper 0
/-- Nonvanishing of `gaussTriangularUpper τ` for every $\tau \in \mathbb{H}$. -/
theorem gaussTriangularUpper_ne_zero (τ : ℍ) : gaussTriangularUpper τ ≠ 0 :=
  gaussTriangularSeries_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)

/-- The shifted triangular infinite product on $\mathbb{H}$:
$C(\tau) = e^{2\pi i \tau / 8} \prod_{m = 0}^\infty (1 + q^{m+1})(1 - q^{2(m+1)})$. -/
def gaussShiftedProdUpper (τ : ℍ) : ℂ :=
  cexp (2 * π * I * (τ : ℂ) / 8) *
    ∏' m : ℕ, (1 + cexp (2 * π * I * (τ : ℂ)) ^ (m + 1)) *
      (1 - cexp (2 * π * I * (τ : ℂ)) ^ (2 * (m + 1)))
/-- Explicit function-level definition of `gaussShiftedProdUpper`. -/
theorem gaussShiftedProdUpper_def :
    gaussShiftedProdUpper = fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8) *
      ∏' m : ℕ, (1 + cexp (2 * π * I * (τ : ℂ)) ^ (m + 1)) *
        (1 - cexp (2 * π * I * (τ : ℂ)) ^ (2 * (m + 1))) := (rfl)
@[simp, grind =] theorem gaussShiftedProdUpper_apply (τ : ℍ) :
    gaussShiftedProdUpper τ = cexp (2 * π * I * (τ : ℂ) / 8) *
      ∏' m : ℕ, (1 + cexp (2 * π * I * (τ : ℂ)) ^ (m + 1)) *
        (1 - cexp (2 * π * I * (τ : ℂ)) ^ (2 * (m + 1))) := (rfl)
/-- Base identity ($t = 0$ of Lemma 6.1): $C(\tau) = e^{2\pi i \tau / 8} B(\tau)$ on $\mathbb{H}$,
via Gauss's triangular identity (`Complex.tprod_gauss_triangular`). -/
theorem gaussShiftedProdUpper_eq_cexp_mul_gaussTriangularUpper (τ : ℍ) :
    gaussShiftedProdUpper τ = cexp (2 * π * I * (τ : ℂ) / 8) * gaussTriangularUpper τ := by
  rw [gaussShiftedProdUpper_apply, gaussTriangularUpper_apply, gaussTriangularSeries_def,
    Complex.tprod_gauss_triangular (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)]
private lemma mdifferentiable_cexp_div_eight :
    MDiff (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8)) := fun τ ↦ by
  rw [mdifferentiableAt_iff]
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w / 8)) (τ : ℂ) :=
    (((differentiableAt_id.const_mul _).div_const 8)).cexp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
  simp [ofComplex_apply_of_im_pos hw]
private lemma normalizedDerivOfComplex_cexp_div_eight :
    D (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8)) =
      (1 / 8 : ℂ) • (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8)) := by
  ext τ
  have hev : ((fun u : ℍ ↦ cexp (2 * π * I * (u : ℂ) / 8)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ cexp (2 * π * I * w / 8) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  have hderiv : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * w / 8))
      (cexp (2 * π * I * (τ : ℂ) / 8) * (2 * π * I * 1 / 8)) (τ : ℂ) :=
    (((hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I)).div_const 8).cexp
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq, hderiv.deriv]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [h2piI]
/-- Holomorphy of `gaussShiftedProdUpper` on $\mathbb{H}$. -/
theorem mdifferentiable_gaussShiftedProdUpper : MDiff gaussShiftedProdUpper := by
  have heq : gaussShiftedProdUpper =
      (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8)) * gaussTriangularUpper :=
    funext gaussShiftedProdUpper_eq_cexp_mul_gaussTriangularUpper
  rw [heq]
  exact mdifferentiable_cexp_div_eight.mul mdifferentiable_gaussTriangularUpper
private lemma iterate_deriv_cexp_div_eight_mul {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ t : ℕ, MDiff ((fun g ↦ g + (8 : ℂ) • D g)^[t] f) ∧
      D^[t] ((fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8)) * f) =
        (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) / 8)) *
          ((1 / 8 : ℂ) ^ t • ((fun g ↦ g + (8 : ℂ) • D g)^[t] f))
  | 0 => ⟨hf, by simp⟩
  | t + 1 => by
    obtain ⟨hmd, ih⟩ := iterate_deriv_cexp_div_eight_mul hf t
    set g : ℍ → ℂ := (fun h ↦ h + (8 : ℂ) • D h)^[t] f
    set E : ℍ → ℂ := fun τ ↦ cexp (2 * π * I * (τ : ℂ) / 8)
    have hmd' : MDiff (g + (8 : ℂ) • D g) :=
      hmd.add ((normalizedDerivOfComplex_mdifferentiable hmd).const_smul 8)
    refine ⟨by rwa [Function.iterate_succ_apply'], ?_⟩
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hpull : E * ((1 / 8 : ℂ) ^ t • g) = (1 / 8 : ℂ) ^ t • (E * g) := by
      ext τ; simp [Pi.mul_apply, Pi.smul_apply]; ring
    rw [hpull, normalizedDerivOfComplex_smul _ _ (mdifferentiable_cexp_div_eight.mul hmd),
      normalizedDerivOfComplex_mul _ _ mdifferentiable_cexp_div_eight hmd,
      normalizedDerivOfComplex_cexp_div_eight]
    ext τ
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul, pow_succ]
    ring

/-- **Lemma 6.1, first equality**: for all $t \in \mathbb{N}$ and
$\tau \in \mathbb{H}$,
$8^t e^{-2\pi i \tau / 8} D^t C(\tau) = ((1 + 8 D)^t B)(\tau)$. -/
theorem pow_eight_mul_cexp_neg_mul_iterate_deriv_gaussShiftedProdUpper (t : ℕ) (τ : ℍ) :
    (8 : ℂ) ^ t * cexp (-(2 * π * I * (τ : ℂ) / 8)) * (D^[t] gaussShiftedProdUpper) τ =
      ((fun f ↦ f + (8 : ℂ) • D f)^[t] gaussTriangularUpper) τ := by
  have hC : gaussShiftedProdUpper =
      (fun u : ℍ ↦ cexp (2 * π * I * (u : ℂ) / 8)) * gaussTriangularUpper :=
    funext gaussShiftedProdUpper_eq_cexp_mul_gaussTriangularUpper
  rw [hC, (iterate_deriv_cexp_div_eight_mul mdifferentiable_gaussTriangularUpper t).2]
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  have hexp : cexp (-(2 * π * I * (τ : ℂ) / 8)) * cexp (2 * π * I * (τ : ℂ) / 8) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h8 : (8 : ℂ) ^ t * (1 / 8 : ℂ) ^ t = 1 := by rw [← mul_pow]; norm_num
  calc (8 : ℂ) ^ t * cexp (-(2 * π * I * (τ : ℂ) / 8)) *
        (cexp (2 * π * I * (τ : ℂ) / 8) *
          ((1 / 8 : ℂ) ^ t * ((fun f ↦ f + (8 : ℂ) • D f)^[t] gaussTriangularUpper) τ))
      = ((8 : ℂ) ^ t * (1 / 8 : ℂ) ^ t) *
          (cexp (-(2 * π * I * (τ : ℂ) / 8)) * cexp (2 * π * I * (τ : ℂ) / 8)) *
          ((fun f ↦ f + (8 : ℂ) • D f)^[t] gaussTriangularUpper) τ := by ring
    _ = ((fun f ↦ f + (8 : ℂ) • D f)^[t] gaussTriangularUpper) τ := by rw [h8, hexp]; ring

private lemma add_eight_smul_deriv_oddTriangularUpper (s : ℕ) :
    oddTriangularUpper s + (8 : ℂ) • D (oddTriangularUpper s) = oddTriangularUpper (s + 2) := by
  ext τ
  have hq : ‖cexp (2 * π * I * (τ : ℂ))‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hs0 : HasSum
      (fun n : ℕ ↦ (2 * n + 1 : ℂ) ^ s * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
      (oddTriangularUpper s τ) :=
    (summable_norm_oddTriangularTerm s hq).of_norm.hasSum
  have hs1 := (hasSum_normalizedDerivOfComplex_oddTriangularUpper s τ).mul_left (8 : ℂ)
  have hadd := hs0.add hs1
  have hs2 : HasSum
      (fun n : ℕ ↦ (2 * n + 1 : ℂ) ^ (s + 2) * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
      (oddTriangularUpper (s + 2) τ) :=
    (summable_norm_oddTriangularTerm (s + 2) hq).of_norm.hasSum
  refine (hadd.congr_fun fun n ↦ ?_).unique hs2
  have hsq : (1 : ℂ) + 8 * ((n * (n + 1) / 2 : ℕ) : ℂ) = (2 * (n : ℂ) + 1) ^ 2 := by
    exact_mod_cast one_add_eight_mul_triangular n
  symm
  calc (2 * (n : ℂ) + 1) ^ s * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2) +
        8 * (((n * (n + 1) / 2 : ℕ) : ℂ) * (2 * (n : ℂ) + 1) ^ s *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
      = (1 + 8 * ((n * (n + 1) / 2 : ℕ) : ℂ)) * (2 * (n : ℂ) + 1) ^ s *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2) := by ring
    _ = (2 * (n : ℂ) + 1) ^ 2 * (2 * (n : ℂ) + 1) ^ s *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2) := by rw [hsq]
    _ = (2 * (n : ℂ) + 1) ^ (s + 2) * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2) := by
          rw [← pow_add, add_comm 2 s]

/-- **Lemma 6.1, second equality**: for all $t \in \mathbb{N}$ and
$\tau \in \mathbb{H}$, $((1 + 8 D)^t B)(\tau) = A_{2t}(\tau)$. -/
theorem iterate_add_eight_smul_deriv_gaussTriangularUpper (t : ℕ) (τ : ℍ) :
    ((fun f ↦ f + (8 : ℂ) • D f)^[t] gaussTriangularUpper) τ = oddTriangularUpper (2 * t) τ := by
  have hfun : ((fun f ↦ f + (8 : ℂ) • D f)^[t] gaussTriangularUpper) =
      oddTriangularUpper (2 * t) := by
    induction t with
    | zero => simpa using gaussTriangularUpper_eq_oddTriangularUpper_zero
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, add_eight_smul_deriv_oddTriangularUpper,
        show 2 * t + 2 = 2 * (t + 1) by ring]
  exact congrFun hfun τ

/-- The $t = 1$ derivative identity $8 D B(\tau) = A_2(\tau) - B(\tau)$ on $\mathbb{H}$. -/
theorem eight_mul_deriv_gaussTriangularUpper (τ : ℍ) :
    8 * D gaussTriangularUpper τ = oddTriangularUpper 2 τ - gaussTriangularUpper τ := by
  have h := iterate_add_eight_smul_deriv_gaussTriangularUpper 1 τ
  simp only [Function.iterate_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h
  linear_combination h

end TriangularAndLemmaOne

/-! ### 2. Falling-Factorial Triangular Series, Lemma 6.2, and Differential Recurrence -/

section UmbralPosTwo

/-- The falling-factorial triangular series
$T_t(q) = 4^t \sum_{n = 0}^\infty (n + t)_{2t}\, q^{n(n + 1)/2}$, where
$(n + t)_{2t} = \frac{(n + t)!}{(n - t)!}$ for $n \ge t$ and $0$ for $n < t$. -/
def posTwoFactorialSeries (t : ℕ) (q : ℂ) : ℂ :=
  (4 : ℂ) ^ t * ∑' n : ℕ, (Nat.descFactorial (n + t) (2 * t) : ℂ) * q ^ (n * (n + 1) / 2)
/-- Explicit definition of `posTwoFactorialSeries`. -/
theorem posTwoFactorialSeries_def (t : ℕ) (q : ℂ) :
    posTwoFactorialSeries t q =
      (4 : ℂ) ^ t * ∑' n : ℕ, (Nat.descFactorial (n + t) (2 * t) : ℂ) * q ^ (n * (n + 1) / 2) :=
  (rfl)
/-- Base value $T_0(q) = B(q)$. -/
@[simp] theorem posTwoFactorialSeries_zero (q : ℂ) :
    posTwoFactorialSeries 0 q = gaussTriangularSeries q := by
  simp [posTwoFactorialSeries_def, gaussTriangularSeries_def]
private lemma norm_posTwoFactorial_coeff_le (t n : ℕ) :
    ‖(Nat.descFactorial (n + t) (2 * t) : ℂ)‖ ≤
      ((t + 1 : ℝ) ^ (2 * t)) * (n + 1 : ℝ) ^ (2 * t) := by
  rw [Complex.norm_natCast]
  have hle : (n + t).descFactorial (2 * t) ≤ (n + t) ^ (2 * t) := Nat.descFactorial_le_pow _ _
  have hnt : (n + t : ℝ) ≤ (t + 1 : ℝ) * (n + 1 : ℝ) := by nlinarith
  calc ((n + t).descFactorial (2 * t) : ℝ) ≤ ((n + t : ℕ) : ℝ) ^ (2 * t) := by exact_mod_cast hle
    _ = (n + t : ℝ) ^ (2 * t) := by push_cast; rfl
    _ ≤ ((t + 1 : ℝ) * (n + 1 : ℝ)) ^ (2 * t) := pow_le_pow_left₀ (by positivity) hnt _
    _ = (t + 1 : ℝ) ^ (2 * t) * (n + 1 : ℝ) ^ (2 * t) := mul_pow _ _ _
/-- Absolute summability of the defining series of `posTwoFactorialSeries t q` on $\|q\| < 1$. -/
theorem summable_norm_posTwoFactorialTerm (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(Nat.descFactorial (n + t) (2 * t) : ℂ) * q ^ (n * (n + 1) / 2)‖) :=
  (triangular_mdiff_and_hasSum_deriv (norm_posTwoFactorial_coeff_le t)).1 hq

/-- Upper half-plane lift $T_t(e^{2\pi i \tau})$ of `posTwoFactorialSeries`. -/
def posTwoFactorialUpper (t : ℕ) (τ : ℍ) : ℂ :=
  posTwoFactorialSeries t (cexp (2 * π * I * (τ : ℂ)))
/-- Explicit function-level definition of `posTwoFactorialUpper`. -/
theorem posTwoFactorialUpper_def (t : ℕ) :
    posTwoFactorialUpper t = fun τ : ℍ ↦ posTwoFactorialSeries t (cexp (2 * π * I * (τ : ℂ))) :=
  (rfl)
@[simp, grind =] theorem posTwoFactorialUpper_apply (t : ℕ) (τ : ℍ) :
    posTwoFactorialUpper t τ = posTwoFactorialSeries t (cexp (2 * π * I * (τ : ℂ))) := (rfl)
/-- Base value $T_0 = B$ on $\mathbb{H}$. -/
@[simp] theorem posTwoFactorialUpper_zero : posTwoFactorialUpper 0 = gaussTriangularUpper :=
  funext fun _ ↦ posTwoFactorialSeries_zero _
/-- Holomorphy of `posTwoFactorialUpper t` on $\mathbb{H}$. -/
theorem mdifferentiable_posTwoFactorialUpper (t : ℕ) : MDiff (posTwoFactorialUpper t) := by
  have hfun : posTwoFactorialUpper t = (4 : ℂ) ^ t •
      (fun τ : ℍ ↦ ∑' n : ℕ, (Nat.descFactorial (n + t) (2 * t) : ℂ) *
        cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)) := rfl
  rw [hfun]
  exact ((triangular_mdiff_and_hasSum_deriv (norm_posTwoFactorial_coeff_le t)).2.1).const_smul _

/-- The even umbral polynomial
$\prod_{\ell = 1}^t (X^2 - (2\ell - 1)^2) \in \mathbb{Z}[X]$ of Lemma 6.2. -/
def posTwoUmbralPoly (t : ℕ) : Polynomial ℤ :=
  ∏ l ∈ Finset.Icc 1 t, (Polynomial.X ^ 2 - Polynomial.C ((2 * (l : ℤ) - 1) ^ 2))
/-- Explicit definition of `posTwoUmbralPoly`. -/
theorem posTwoUmbralPoly_def (t : ℕ) :
    posTwoUmbralPoly t =
      ∏ l ∈ Finset.Icc 1 t, (Polynomial.X ^ 2 - Polynomial.C ((2 * (l : ℤ) - 1) ^ 2)) := (rfl)
@[simp] theorem posTwoUmbralPoly_zero : posTwoUmbralPoly 0 = 1 := by simp [posTwoUmbralPoly]
@[simp] theorem posTwoUmbralPoly_one : posTwoUmbralPoly 1 = Polynomial.X ^ 2 - 1 := by
  simp [posTwoUmbralPoly]; norm_num
/-- Multiplicative recurrence for `posTwoUmbralPoly`. -/
theorem posTwoUmbralPoly_succ (t : ℕ) :
    posTwoUmbralPoly (t + 1) =
      posTwoUmbralPoly t * (Polynomial.X ^ 2 - Polynomial.C ((2 * ((t + 1 : ℕ) : ℤ) - 1) ^ 2)) := by
  rw [posTwoUmbralPoly_def, posTwoUmbralPoly_def, Finset.prod_Icc_succ_top (Nat.le_add_left 1 t)]
private lemma monic_and_natDegree_posTwoUmbralPoly (t : ℕ) :
    (posTwoUmbralPoly t).Monic ∧ (posTwoUmbralPoly t).natDegree = 2 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [posTwoUmbralPoly_succ]
    have hmon : (Polynomial.X ^ 2 - Polynomial.C ((2 * ((t + 1 : ℕ) : ℤ) - 1) ^ 2)).Monic :=
      Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C ((2 * ((t + 1 : ℕ) : ℤ) - 1) ^ 2)).natDegree = 2 :=
      Polynomial.natDegree_X_pow_sub_C _
    exact ⟨ih.1.mul hmon, by rw [ih.1.natDegree_mul hmon, ih.2, hdeg]; ring⟩
/-- Every `posTwoUmbralPoly t` has degree $2t$. -/
theorem natDegree_posTwoUmbralPoly (t : ℕ) : (posTwoUmbralPoly t).natDegree = 2 * t :=
  (monic_and_natDegree_posTwoUmbralPoly t).2
/-- Evenness of `posTwoUmbralPoly t`: every odd-degree coefficient vanishes. -/
@[simp] theorem coeff_posTwoUmbralPoly_two_mul_add_one (t k : ℕ) :
    (posTwoUmbralPoly t).coeff (2 * k + 1) = 0 := by
  induction t generalizing k with
  | zero => simp [Polynomial.coeff_one]
  | succ t ih =>
    rw [posTwoUmbralPoly_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, ih k,
      zero_mul, sub_zero]
    rcases k with _ | k
    · rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega : ¬ 2 ≤ 2 * 0 + 1)]
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Polynomial.coeff_mul_X_pow]; exact ih k

/-- Elementary factorial-product identity (proof of Lemma 6.2, `main.tex` line 470):
$4^t (n + t)_{2t} = \prod_{\ell = 1}^t ((2n + 1)^2 - (2\ell - 1)^2)$ for $t, n \in \mathbb{N}$. -/
theorem four_pow_mul_descFactorial_eq_prod (t n : ℕ) :
    (4 : ℤ) ^ t * (Nat.descFactorial (n + t) (2 * t) : ℤ) =
      ∏ l ∈ Finset.Icc 1 t, ((2 * (n : ℤ) + 1) ^ 2 - (2 * (l : ℤ) - 1) ^ 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 t), ← ih]
    by_cases hnt : n ≤ t
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n + (t + 1) < 2 * (t + 1)),
        Nat.cast_zero, mul_zero]
      rcases hnt.eq_or_lt with rfl | hlt
      · push_cast; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n + t < 2 * t),
          Nat.cast_zero, mul_zero, zero_mul]
    · push Not at hnt
      have hstep : (n + (t + 1)).descFactorial (2 * (t + 1)) =
          (n + t + 1) * (n - t) * (n + t).descFactorial (2 * t) := by
        rw [show n + (t + 1) = (n + t) + 1 by omega, show 2 * (t + 1) = (2 * t + 1) + 1 by omega,
          Nat.succ_descFactorial_succ, Nat.descFactorial_succ, show n + t - 2 * t = n - t by omega]
        ring
      have hdiff : (2 * (n : ℤ) + 1) ^ 2 - (2 * ((t + 1 : ℕ) : ℤ) - 1) ^ 2 =
          4 * ((n + t + 1 : ℕ) : ℤ) * ((n - t : ℕ) : ℤ) := by
        rw [Nat.cast_sub hnt.le]; push_cast; ring
      rw [hstep, hdiff]; push_cast; ring
/-- Evaluation of `posTwoUmbralPoly t` at $2n + 1$. -/
theorem eval_posTwoUmbralPoly_two_mul_add_one (t n : ℕ) :
    (posTwoUmbralPoly t).eval (2 * (n : ℤ) + 1) =
      (4 : ℤ) ^ t * (Nat.descFactorial (n + t) (2 * t) : ℤ) := by
  rw [posTwoUmbralPoly_def, Polynomial.eval_prod]
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using
    (four_pow_mul_descFactorial_eq_prod t n).symm
/-- **Lemma 6.2** on the open unit disk $\|q\| < 1$:
$T_t(q) = \sum_{j = 0}^t ([X^{2j}] P_t^{\mathrm{pos}}(X))\, A_{2j}(q)$. -/
theorem posTwoFactorialSeries_eq_sum_oddTriangularSeries (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    posTwoFactorialSeries t q =
      ∑ j ∈ Finset.range (t + 1),
        ((posTwoUmbralPoly t).coeff (2 * j) : ℂ) * oddTriangularSeries (2 * j) q := by
  have heval (n : ℕ) : (4 : ℂ) ^ t * (Nat.descFactorial (n + t) (2 * t) : ℂ) =
      ∑ j ∈ Finset.range (t + 1),
        ((posTwoUmbralPoly t).coeff (2 * j) : ℂ) * (2 * (n : ℂ) + 1) ^ (2 * j) := by
    have hZ : (posTwoUmbralPoly t).eval (2 * (n : ℤ) + 1) =
        ∑ j ∈ Finset.range (t + 1),
          (posTwoUmbralPoly t).coeff (2 * j) * (2 * (n : ℤ) + 1) ^ (2 * j) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_posTwoUmbralPoly t).le)]
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ ↦ 2 * j)
        (fun j hj _ ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun _ _ _ _ _ _ h ↦ by omega) (fun k hk hne ↦ ?_) (fun _ _ _ ↦ rfl)
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact ⟨j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), hne, rfl⟩
      · exfalso; rw [coeff_posTwoUmbralPoly_two_mul_add_one, zero_mul] at hne; exact hne rfl
    have hcast : (((4 : ℤ) ^ t * (Nat.descFactorial (n + t) (2 * t) : ℤ) : ℤ) : ℂ) =
        (((posTwoUmbralPoly t).eval (2 * (n : ℤ) + 1) : ℤ) : ℂ) := by
      rw [eval_posTwoUmbralPoly_two_mul_add_one]
    rw [hZ] at hcast
    simpa [Int.cast_sum] using hcast
  rw [posTwoFactorialSeries_def, ← tsum_mul_left]
  have hcongr : (∑' n : ℕ, (4 : ℂ) ^ t * ((Nat.descFactorial (n + t) (2 * t) : ℂ) *
        q ^ (n * (n + 1) / 2))) =
      ∑' n : ℕ, ∑ j ∈ Finset.range (t + 1),
        ((posTwoUmbralPoly t).coeff (2 * j) : ℂ) *
          ((2 * (n : ℂ) + 1) ^ (2 * j) * q ^ (n * (n + 1) / 2)) := by
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, heval n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, Summable.tsum_finsetSum fun j _ ↦
    ((summable_norm_oddTriangularTerm (2 * j) hq).of_norm.mul_left _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left, oddTriangularSeries_def]
/-- **Lemma 6.2** on the upper half-plane $\mathbb{H}$. -/
theorem posTwoFactorialUpper_eq_sum_oddTriangularUpper (t : ℕ) (τ : ℍ) :
    posTwoFactorialUpper t τ =
      ∑ j ∈ Finset.range (t + 1),
        ((posTwoUmbralPoly t).coeff (2 * j) : ℂ) * oddTriangularUpper (2 * j) τ :=
  posTwoFactorialSeries_eq_sum_oddTriangularSeries t (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
/-- The $t = 1$ identity $T_1(\tau) = 8 D B(\tau)$ on $\mathbb{H}$. -/
theorem posTwoFactorialUpper_one_eq_eight_mul_deriv_gaussTriangularUpper (τ : ℍ) :
    posTwoFactorialUpper 1 τ = 8 * D gaussTriangularUpper τ := by
  rw [posTwoFactorialUpper_eq_sum_oddTriangularUpper 1 τ, Finset.sum_range_succ,
    Finset.sum_range_one, posTwoUmbralPoly_one, eight_mul_deriv_gaussTriangularUpper,
    ← gaussTriangularUpper_eq_oddTriangularUpper_zero]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]; ring
/-- Differential recurrence $T_t(\tau) = 8 D T_{t-1}(\tau) - 4 t (t - 1) T_{t-1}(\tau)$ for
$t \ge 1$ (`main.tex` line 490). -/
theorem posTwoFactorialUpper_eq_eight_deriv_sub {t : ℕ} (ht : 1 ≤ t) (τ : ℍ) :
    posTwoFactorialUpper t τ =
      8 * D (posTwoFactorialUpper (t - 1)) τ -
        4 * (t : ℂ) * ((t : ℂ) - 1) * posTwoFactorialUpper (t - 1) τ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hq : ‖cexp (2 * π * I * (τ : ℂ))‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  let g : ℍ → ℂ := fun u ↦ ∑' n : ℕ, (Nat.descFactorial (n + s) (2 * s) : ℂ) *
    cexp (2 * π * I * (u : ℂ)) ^ (n * (n + 1) / 2)
  have hg_mdiff : MDiff g :=
    (triangular_mdiff_and_hasSum_deriv (norm_posTwoFactorial_coeff_le s)).2.1
  have hT_eq : posTwoFactorialUpper s = (4 : ℂ) ^ s • g := rfl
  have hDg : HasSum (fun n : ℕ ↦ ((n * (n + 1) / 2 : ℕ) : ℂ) *
        (Nat.descFactorial (n + s) (2 * s) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
      (D g τ) :=
    (triangular_mdiff_and_hasSum_deriv (norm_posTwoFactorial_coeff_le s)).2.2 τ
  have hDT : D (posTwoFactorialUpper s) τ = (4 : ℂ) ^ s * D g τ := by
    rw [hT_eq, normalizedDerivOfComplex_smul _ _ hg_mdiff]; rfl
  have hsum_s : HasSum (fun n : ℕ ↦ (Nat.descFactorial (n + s) (2 * s) : ℂ) *
      cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)) (g τ) :=
    (summable_norm_posTwoFactorialTerm s hq).of_norm.hasSum
  have hsum_rhs := (hDg.mul_left (8 * (4 : ℂ) ^ s)).sub
    (hsum_s.mul_left (4 * ((s + 1 : ℕ) : ℂ) * (((s + 1 : ℕ) : ℂ) - 1) * (4 : ℂ) ^ s))
  have hsum_lhs : HasSum (fun n : ℕ ↦ (4 : ℂ) ^ (s + 1) *
        ((Nat.descFactorial (n + (s + 1)) (2 * (s + 1)) : ℂ) *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)))
      (posTwoFactorialUpper (s + 1) τ) :=
    (summable_norm_posTwoFactorialTerm (s + 1) hq).of_norm.hasSum.mul_left ((4 : ℂ) ^ (s + 1))
  have hrhs_val : 8 * (4 : ℂ) ^ s * D g τ -
      4 * ((s + 1 : ℕ) : ℂ) * (((s + 1 : ℕ) : ℂ) - 1) * (4 : ℂ) ^ s * g τ =
      8 * D (posTwoFactorialUpper s) τ -
        4 * ((s + 1 : ℕ) : ℂ) * (((s + 1 : ℕ) : ℂ) - 1) * posTwoFactorialUpper s τ := by
    rw [hDT, hT_eq]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [← hrhs_val]
  refine hsum_lhs.unique (hsum_rhs.congr_fun fun n ↦ ?_)
  have hcoeff : (4 : ℂ) ^ (s + 1) * (Nat.descFactorial (n + (s + 1)) (2 * (s + 1)) : ℂ) =
      (8 * ((n * (n + 1) / 2 : ℕ) : ℂ) - 4 * ((s + 1 : ℕ) : ℂ) * (((s + 1 : ℕ) : ℂ) - 1)) *
        ((4 : ℂ) ^ s * (Nat.descFactorial (n + s) (2 * s) : ℂ)) := by
    have hZ1 := four_pow_mul_descFactorial_eq_prod (s + 1) n
    have hZ0 := four_pow_mul_descFactorial_eq_prod s n
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 s), ← hZ0] at hZ1
    have hcast : ((4 : ℂ) ^ (s + 1) * (Nat.descFactorial (n + (s + 1)) (2 * (s + 1)) : ℂ)) =
        ((4 : ℂ) ^ s * (Nat.descFactorial (n + s) (2 * s) : ℂ)) *
          ((2 * (n : ℂ) + 1) ^ 2 - (2 * ((s + 1 : ℕ) : ℂ) - 1) ^ 2) := by
      exact_mod_cast hZ1
    have hsq : (1 : ℂ) + 8 * ((n * (n + 1) / 2 : ℕ) : ℂ) = (2 * (n : ℂ) + 1) ^ 2 := by
      exact_mod_cast one_add_eight_mul_triangular n
    rw [hcast, ← hsq]; push_cast; ring
  symm
  calc 8 * (4 : ℂ) ^ s * (((n * (n + 1) / 2 : ℕ) : ℂ) * (Nat.descFactorial (n + s) (2 * s) : ℂ) *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)) -
        4 * ((s + 1 : ℕ) : ℂ) * (((s + 1 : ℕ) : ℂ) - 1) * (4 : ℂ) ^ s *
          ((Nat.descFactorial (n + s) (2 * s) : ℂ) *
            cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2))
      = (8 * ((n * (n + 1) / 2 : ℕ) : ℂ) - 4 * ((s + 1 : ℕ) : ℂ) * (((s + 1 : ℕ) : ℂ) - 1)) *
          ((4 : ℂ) ^ s * (Nat.descFactorial (n + s) (2 * s) : ℂ)) *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2) := by ring
    _ = (4 : ℂ) ^ (s + 1) * ((Nat.descFactorial (n + (s + 1)) (2 * (s + 1)) : ℂ) *
          cexp (2 * π * I * (τ : ℂ)) ^ (n * (n + 1) / 2)) := by rw [← hcoeff, mul_assoc]

end UmbralPosTwo

end Papers.arxiv_2409_20400

end

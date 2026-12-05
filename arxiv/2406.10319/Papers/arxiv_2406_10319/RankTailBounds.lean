module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.AsymptoticHelpers
public import Papers.arxiv_2406_10319.MatchingBounds
public import Papers.arxiv_2406_10319.Model
public import Papers.arxiv_2406_10319.RankGenerating
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2406_10319.EdgeSplit
import Papers.arxiv_2406_10319.ExpectedCountBounds
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Rank-Tail Generating, Gamma, and Kernel Bounds

Develops the common Stirling factorial bounds, unit-cube `y`-integration Chernoff reductions for
`rankGenPoly` lower and upper tails, `(0, ℓ)`-to-`(0, p ℓ)` scaling, Gamma-integral upper bounds,
and `psiKernel` monotonicity and AM-GM estimates used in the asymptotic total-rank theorems
(`arXiv:2406.10319`, Section 1.4).

## Main declarations

1. Elementary Stirling upper bounds: `factorial_le_exp_mul_add_one`,
   `factorial_sub_one_le_exp_mul`.
2. Rank-tail cube integrability and `y`-integration bounds: `integrableOn_rankTail_lower_cube`,
   `integrableOn_rankTail_upper_cube`, `rankTail_lower_inner_y_le`, `rankTail_upper_inner_y_le`.
3. Scaling and Gamma-piece bounds: `integrableOn_Ioo_scale_mul_left`,
   `integral_Ioo_scale_mul_left`, `rankTail_gamma_piece_le`.
4. Exponential-ratio kernel `psiKernel`: `psiKernel`, `psiKernel_def`, `psiKernel_apply`,
   `psiKernel_nonneg`, `psiKernel_at_le`, `psiKernel_le_amgm`, `psiKernel_monoOn`,
   `psiKernel_antiOn`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open MeasureTheory Filter Polynomial Set
open scoped BigOperators

/-! ### 1. Elementary Stirling Upper Bounds -/

private lemma exp_one_le_div_pow (m : ℕ) :
    Real.exp 1 ≤ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (m + 2) := by
  set t : ℝ := (m : ℝ) + 1
  have ht1 : 0 < t + 1 := by positivity
  have hx : 0 < (t + 1) / t := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  rw [show 1 - ((t + 1) / t)⁻¹ = 1 / (t + 1) by field_simp; ring] at hlog
  have hmul : 1 ≤ (t + 1) * Real.log ((t + 1) / t) := by
    simpa [mul_inv_cancel₀ ht1.ne'] using mul_le_mul_of_nonneg_left hlog ht1.le
  have hpow_log : (1 : ℝ) ≤ Real.log (((t + 1) / t) ^ (m + 2)) := by
    rw [Real.log_pow]
    convert hmul using 2; dsimp only [t]; push_cast; ring
  calc Real.exp 1
      ≤ Real.exp (Real.log (((t + 1) / t) ^ (m + 2))) := Real.exp_le_exp.mpr hpow_log
    _ = (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (m + 2) := by
        rw [Real.exp_log (pow_pos hx _)]; dsimp only [t]; ring_nf

private lemma factorial_le_add_one_pow_mul_exp_neg (m : ℕ) :
    (m.factorial : ℝ) ≤ ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-(m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hexp_eq : Real.exp (-(m : ℝ)) = Real.exp 1 * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hstep := exp_one_le_div_pow m
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((m : ℝ) + 1) * (m.factorial : ℝ)
        ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ (m + 1) * Real.exp (-(m : ℝ))) := by gcongr
      _ = ((m : ℝ) + 1) ^ (m + 2) * (Real.exp 1 * Real.exp (-((m + 1 : ℕ) : ℝ))) := by
          rw [pow_succ', hexp_eq]; ring
      _ ≤ ((m : ℝ) + 1) ^ (m + 2) *
            ((((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (m + 2) * Real.exp (-((m + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = (((m : ℝ) + 1) + 1) ^ (m + 1 + 1) * Real.exp (-((m : ℝ) + 1)) := by
          rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hm1_pos.ne']
          congr 2 <;> [ring; (push_cast; ring)]

/-- Elementary Stirling upper bound `m! ≤ e * (m + 1) * (m / e)^m` for all `m : ℕ`. -/
theorem factorial_le_exp_mul_add_one (m : ℕ) :
    (m.factorial : ℝ) ≤ Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) / Real.exp 1) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.one_le_exp zero_le_one]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hdiv_pos : 0 < ((m : ℝ) + 1) / (m : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [show ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) by field_simp; ring] at hlog
    have hmul : Real.log ((((m : ℝ) + 1) / (m : ℝ)) ^ m) ≤ 1 := by
      rw [Real.log_pow]
      simpa [mul_inv_cancel₀ hm_pos.ne'] using mul_le_mul_of_nonneg_left hlog hm_pos.le
    have hpow_le : (((m : ℝ) + 1) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      rw [← Real.exp_log (pow_pos hdiv_pos _)]; exact Real.exp_le_exp.mpr hmul
    have hm_pow : ((m : ℝ) + 1) ^ m ≤ Real.exp 1 * (m : ℝ) ^ m := by
      have h := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hm_pos.le m)
      rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hm_pos.ne')] at h
    have hexp_inv : Real.exp (-(m : ℝ)) = ((Real.exp 1)⁻¹) ^ m := by
      rw [Real.exp_neg, ← mul_one (m : ℝ), Real.exp_nat_mul, inv_pow]
    calc (m.factorial : ℝ)
        ≤ ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-(m : ℝ)) :=
          factorial_le_add_one_pow_mul_exp_neg m
      _ = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ m * ((Real.exp 1)⁻¹) ^ m := by
          rw [pow_succ', hexp_inv]
      _ ≤ ((m : ℝ) + 1) * (Real.exp 1 * (m : ℝ) ^ m) * ((Real.exp 1)⁻¹) ^ m := by gcongr
      _ = Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) / Real.exp 1) ^ m := by
          rw [div_eq_mul_inv, mul_pow]; ring

/-- Stirling upper bound `(k - 1)! ≤ 2 * e * (k / e)^k` for `1 ≤ k`. -/
theorem factorial_sub_one_le_exp_mul {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1).factorial : ℝ) ≤ 2 * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfac_eq : ((k - 1).factorial : ℝ) = (k.factorial : ℝ) / (k : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_left₀ _ hk_pos.ne']
  have hratio : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hk_pos]; linarith
  rw [hfac_eq]
  calc (k.factorial : ℝ) / (k : ℝ)
      ≤ (Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) / Real.exp 1) ^ k) / (k : ℝ) :=
        div_le_div_of_nonneg_right (factorial_le_exp_mul_add_one k) hk_pos.le
    _ = Real.exp 1 * (((k : ℝ) + 1) / (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by ring
    _ ≤ Real.exp 1 * 2 * ((k : ℝ) / Real.exp 1) ^ k := by gcongr
    _ = 2 * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k := by ring

/-! ### 2. Cube Integrability and `y`-Integration Tail Bounds -/

private lemma continuous_rankGenPoly_coeff (ℓ r : ℕ) (p : ℝ) :
    Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ (rankGenPoly ℓ p xy.1 xy.2).coeff r := by
  have hfun : (fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ (rankGenPoly ℓ p xy.1 xy.2).coeff r) =
      fun xy ↦
        ∑ S ∈ (Finset.univ : Finset {ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2}).powersetCard r,
          (∏ e ∈ S, p * xy.1 e.1.1 * (1 - xy.2 e.1.2)) *
            (∏ e ∈ Finset.univ \ S, (1 - p * xy.1 e.1.1)) := by
    ext xy
    exact coeff_rankGenPoly_eq_sum_powersetCard ℓ p xy.1 xy.2 r
  rw [hfun]
  fun_prop

private lemma integrableOn_rankTail_set_cube (ℓ n : ℕ) (p : ℝ) (T : Finset ℕ) :
    IntegrableOn
      (fun x : Fin ℓ → ℝ ↦
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          (∑ m ∈ T, (rankGenPoly ℓ p x y).coeff (m - ℓ)) *
            (∏ i : Fin ℓ, (1 - p * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - p * y j) ^ (n - ℓ)))
      (Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) := by
  refine integrableOn_integral_cube ?_
  have hcoeff : ∀ m : ℕ, Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
      (rankGenPoly ℓ p xy.1 xy.2).coeff (m - ℓ) := fun m ↦
    continuous_rankGenPoly_coeff ℓ (m - ℓ) p
  fun_prop

/-- Cube integrability of the inner `y`-integral for the lower-tail rank sum. -/
theorem integrableOn_rankTail_lower_cube (ℓ k n : ℕ) (p : ℝ) :
    IntegrableOn
      (fun x : Fin ℓ → ℝ ↦
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          (∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ p x y).coeff (m - ℓ)) *
            (∏ i : Fin ℓ, (1 - p * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - p * y j) ^ (n - ℓ)))
      (Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) :=
  integrableOn_rankTail_set_cube ℓ n p (Finset.Icc ℓ k)

/-- Cube integrability of the inner `y`-integral for the upper-tail rank sum. -/
theorem integrableOn_rankTail_upper_cube (ℓ k n : ℕ) (p : ℝ) :
    IntegrableOn
      (fun x : Fin ℓ → ℝ ↦
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          (∑ m ∈ Finset.Icc (max ℓ k) (ℓ ^ 2), (rankGenPoly ℓ p x y).coeff (m - ℓ)) *
            (∏ i : Fin ℓ, (1 - p * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - p * y j) ^ (n - ℓ)))
      (Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) :=
  integrableOn_rankTail_set_cube ℓ n p (Finset.Icc (max ℓ k) (ℓ ^ 2))

private lemma rankTail_inner_y_exp_le {ℓ k n : ℕ} (hℓn : ℓ ≤ n) (p : unitInterval)
    (hp_pos : 0 < (p : ℝ)) {x : Fin ℓ → ℝ}
    (hx : x ∈ Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hpxξ : ∀ j : Fin ℓ, (p : ℝ) * ξ * x j ≤ 1) (T : Finset ℕ)
    (hcoeff : ∀ y ∈ Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      ∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ) ≤
        ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
          Real.exp (-∑ j : Fin ℓ, (p : ℝ) * ((∑ i : Fin ℓ, x i) - x j) * (1 - ξ + ξ * y j))) :
    ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
        (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤
      Real.exp 2 * ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp (-((n : ℝ) - 1 - ξ * ((ℓ : ℝ) - 1)) * (p : ℝ) * ∑ i, x i) *
        (kernelF ((p : ℝ) * ξ * ∑ i, x i + (p : ℝ) * ((n - ℓ : ℕ) : ℝ))) ^ ℓ := by
  let Cube : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have hcompactCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  set s : ℝ := ∑ i : Fin ℓ, x i
  let C : ℝ := ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
    Real.exp (-((n : ℝ) - 1 - ξ * ((ℓ : ℝ) - 1)) * (p : ℝ) * s)
  let g : Fin ℓ → ℝ → ℝ := fun j t ↦
    Real.exp (-(t * ((p : ℝ) * ξ * (s - x j) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ))))
  have hC_nn : 0 ≤ C := mul_nonneg (zpow_nonneg hξ0.le _) (Real.exp_pos _).le
  have hx_mem : ∀ i : Fin ℓ, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hx i trivial
  have hpx_bd : ∀ i : Fin ℓ,
      0 ≤ 1 - (p : ℝ) * x i ∧ 1 - (p : ℝ) * x i ≤ Real.exp (-((p : ℝ) * x i)) := fun i ↦
    ⟨sub_nonneg.mpr (by nlinarith [p.2.1, p.2.2, (hx_mem i).1, (hx_mem i).2]),
      Real.one_sub_le_exp_neg _⟩
  have hprodX : ∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ) ≤
      Real.exp (-((n - ℓ : ℕ) : ℝ) * (p : ℝ) * s) := by
    calc ∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)
        ≤ ∏ i : Fin ℓ, (Real.exp (-((p : ℝ) * x i))) ^ (n - ℓ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hpx_bd i).1 _)
            fun i _ ↦ pow_le_pow_left₀ (hpx_bd i).1 (hpx_bd i).2 _
      _ = ∏ i : Fin ℓ, Real.exp (-((n - ℓ : ℕ) : ℝ) * ((p : ℝ) * x i)) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-((n - ℓ : ℕ) : ℝ) * (p : ℝ) * s) := by
          rw [← Real.exp_sum]; congr 1; simp_rw [← Finset.mul_sum]; dsimp only [s]; ring
  have hsum_sx : ∑ j : Fin ℓ, (s - x j) = ((ℓ : ℝ) - 1) * s := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change (ℓ : ℝ) * s - s = ((ℓ : ℝ) - 1) * s; ring
  have hpt : ∀ y ∈ Cube,
      (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
          (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤
        C * ∏ j : Fin ℓ, g j (y j) := by
    intro y hy
    have hy_mem : ∀ j : Fin ℓ, y j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hy j trivial
    have hpy_bd : ∀ j : Fin ℓ,
        0 ≤ 1 - (p : ℝ) * y j ∧ 1 - (p : ℝ) * y j ≤ Real.exp (-((p : ℝ) * y j)) := fun j ↦
      ⟨sub_nonneg.mpr (by nlinarith [p.2.1, p.2.2, (hy_mem j).1, (hy_mem j).2]),
        Real.one_sub_le_exp_neg _⟩
    have hprodY : ∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ) ≤
        ∏ j : Fin ℓ, Real.exp (-((n - ℓ : ℕ) : ℝ) * ((p : ℝ) * y j)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hpy_bd j).1 _) fun j _ ↦
        (pow_le_pow_left₀ (hpy_bd j).1 (hpy_bd j).2 _).trans_eq (by
          rw [← Real.exp_nat_mul]; congr 1; ring)
    have hc_nn : 0 ≤ ∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ) :=
      Finset.sum_nonneg fun m _ ↦ coeff_rankGenPoly_nonneg p.2 hx_mem hy_mem _
    have hX_nn : 0 ≤ ∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpx_bd i).1 _
    have hY_nn : 0 ≤ ∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ) :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpy_bd j).1 _
    calc (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
            (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))
        ≤ (ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
              Real.exp (-∑ j : Fin ℓ, (p : ℝ) * (s - x j) * (1 - ξ + ξ * y j))) *
            Real.exp (-((n - ℓ : ℕ) : ℝ) * (p : ℝ) * s) *
            ∏ j : Fin ℓ, Real.exp (-((n - ℓ : ℕ) : ℝ) * ((p : ℝ) * y j)) :=
          mul_le_mul (mul_le_mul (hcoeff y hy) hprodX hX_nn (mul_nonneg (zpow_nonneg hξ0.le _)
            (Real.exp_pos _).le)) hprodY hY_nn (mul_nonneg (mul_nonneg
            (zpow_nonneg hξ0.le _) (Real.exp_pos _).le) (Real.exp_pos _).le)
      _ = C * ∏ j : Fin ℓ, g j (y j) := by
          dsimp only [C, g]
          rw [mul_assoc, mul_assoc (ξ ^ ((ℓ : ℤ) - (k : ℤ))), ← Real.exp_sum, ← Real.exp_add,
            ← Real.exp_add, mul_assoc (ξ ^ ((ℓ : ℤ) - (k : ℤ))), ← Real.exp_sum, ← Real.exp_add]
          congr 2
          have h1 : (∑ j : Fin ℓ, (p : ℝ) * (s - x j) * (1 - ξ + ξ * y j)) =
              (p : ℝ) * (1 - ξ) * ((ℓ : ℝ) - 1) * s +
                ∑ j : Fin ℓ, y j * ((p : ℝ) * ξ * (s - x j)) := by
            have hd : ∀ j : Fin ℓ, (p : ℝ) * (s - x j) * (1 - ξ + ξ * y j) =
                (p : ℝ) * (1 - ξ) * (s - x j) + y j * ((p : ℝ) * ξ * (s - x j)) := fun j ↦ by ring
            simp_rw [hd, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sx]; ring
          have h2 : (∑ j : Fin ℓ,
                -(y j * ((p : ℝ) * ξ * (s - x j) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ)))) =
              -(∑ j : Fin ℓ, y j * ((p : ℝ) * ξ * (s - x j))) +
                ∑ j : Fin ℓ, -((n - ℓ : ℕ) : ℝ) * ((p : ℝ) * y j) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hnl : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓn
          rw [h1, h2]; nth_rw 1 [hnl]; ring
  have hcontL : Continuous fun y : Fin ℓ → ℝ ↦
      (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
        (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) := by
    have hcoeff_y : ∀ m : ℕ, Continuous fun y : Fin ℓ → ℝ ↦
        (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ) := fun m ↦
      (continuous_rankGenPoly_coeff ℓ (m - ℓ) (p : ℝ)).comp
        (continuous_const.prodMk continuous_id)
    fun_prop
  have hcontR : Continuous fun y : Fin ℓ → ℝ ↦ C * ∏ j : Fin ℓ, g j (y j) := by
    dsimp only [g]; fun_prop
  have hint_prod : ∫ y in Cube, ∏ j : Fin ℓ, g j (y j) =
      ∏ j : Fin ℓ, kernelF ((p : ℝ) * ξ * (s - x j) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ)) := by
    rw [integral_cube_prod_eq_prod g]
    exact Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [g]; rw [integral_Icc_eq_integral_Ioc, integral_exp_neg_mul_Ioc_zero_one]
  have hpk := prod_kernelF_le_exp_mul_pow (fun j ↦ (hx_mem j).1) (mul_pos hp_pos hξ0)
    (b := (p : ℝ) * ((n - ℓ : ℕ) : ℝ)) (mul_nonneg p.2.1 (Nat.cast_nonneg (n - ℓ))) hpxξ
  calc ∫ y in Cube,
        (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
          (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))
      ≤ ∫ y in Cube, C * ∏ j : Fin ℓ, g j (y j) :=
        setIntegral_mono_on (hcontL.continuousOn.integrableOn_compact hcompactCube)
          (hcontR.continuousOn.integrableOn_compact hcompactCube) hmeasCube hpt
    _ = C * ∫ y in Cube, ∏ j : Fin ℓ, g j (y j) := integral_const_mul _ _
    _ = C * ∏ j : Fin ℓ, kernelF ((p : ℝ) * ξ * (s - x j) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ)) := by
        rw [hint_prod]
    _ ≤ C * (Real.exp 2 * (kernelF ((p : ℝ) * ξ * s + (p : ℝ) * ((n - ℓ : ℕ) : ℝ))) ^ ℓ) :=
        mul_le_mul_of_nonneg_left hpk hC_nn
    _ = Real.exp 2 * ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
          Real.exp (-((n : ℝ) - 1 - ξ * ((ℓ : ℝ) - 1)) * (p : ℝ) * s) *
          (kernelF ((p : ℝ) * ξ * s + (p : ℝ) * ((n - ℓ : ℕ) : ℝ))) ^ ℓ := by
        dsimp only [C]; ring

/-- Lower-tail `y`-integration bound combining polynomial Chernoff (`0 < ξ ≤ 1`) with `kernelF`
and leave-one-out smoothing. -/
theorem rankTail_lower_inner_y_le {ℓ k n : ℕ} (hℓn : ℓ ≤ n) (hk : ℓ ≤ k) (p : unitInterval)
    (hp_pos : 0 < (p : ℝ)) {x : Fin ℓ → ℝ}
    (hx : x ∈ Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1) :
    ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      (∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
        (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤
      Real.exp 2 * ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp (-((n : ℝ) - 1 - ξ * ((ℓ : ℝ) - 1)) * (p : ℝ) * ∑ i, x i) *
        (kernelF ((p : ℝ) * ξ * ∑ i, x i + (p : ℝ) * ((n - ℓ : ℕ) : ℝ))) ^ ℓ := by
  refine rankTail_inner_y_exp_le hℓn p hp_pos hx hξ0 (fun j ↦ ?_) (Finset.Icc ℓ k) fun y hy ↦ ?_
  · have hpξ : (p : ℝ) * ξ ≤ 1 := (mul_le_of_le_one_right p.2.1 hξ1).trans p.2.2
    exact (mul_le_of_le_one_right (mul_nonneg p.2.1 hξ0.le) (hx j trivial).2).trans hpξ
  · exact sum_coeff_rankGenPoly_le_of_le_one p.2 hξ0 hξ1 (fun i ↦ hx i trivial)
      (fun j ↦ hy j trivial) hk

/-- Upper-tail `y`-integration bound combining polynomial Chernoff (`1 ≤ ξ` and
`∀ j, p * ξ * x j ≤ 1`) with `kernelF` and leave-one-out smoothing. -/
theorem rankTail_upper_inner_y_le {ℓ k n : ℕ} (hℓn : ℓ ≤ n) (p : unitInterval)
    (hp_pos : 0 < (p : ℝ)) {x : Fin ℓ → ℝ}
    (hx : x ∈ Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) {ξ : ℝ} (hξ1 : 1 ≤ ξ)
    (hpxξ : ∀ j : Fin ℓ, (p : ℝ) * ξ * x j ≤ 1) :
    ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      (∑ m ∈ Finset.Icc (max ℓ k) (ℓ ^ 2), (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
        (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤
      Real.exp 2 * ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp (-((n : ℝ) - 1 - ξ * ((ℓ : ℝ) - 1)) * (p : ℝ) * ∑ i, x i) *
        (kernelF ((p : ℝ) * ξ * ∑ i, x i + (p : ℝ) * ((n - ℓ : ℕ) : ℝ))) ^ ℓ := by
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ1
  refine rankTail_inner_y_exp_le hℓn p hp_pos hx hξ0 hpxξ (Finset.Icc (max ℓ k) (ℓ ^ 2))
    fun y hy ↦ ?_
  refine (sum_coeff_rankGenPoly_ge_le_of_one_le p.2 hξ1 (fun i ↦ hx i trivial)
    (fun j ↦ hy j trivial) (le_max_left ℓ k)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ hξ1 (by have := le_max_right ℓ k; omega)) (Real.exp_pos _).le

/-! ### 3. Scaling and Gamma-Integral Piece Bounds -/

/-- Rescaling integrability from `(0, p * ℓ)` to `(0, ℓ)` under `u = p * s`. -/
theorem integrableOn_Ioo_scale_mul_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun u ↦ u ^ (ℓ - 1) * g u) (Set.Ioo (0 : ℝ) (p * (ℓ : ℝ)))) :
    IntegrableOn (fun s ↦ s ^ (ℓ - 1) * g (p * s)) (Set.Ioo (0 : ℝ) (ℓ : ℝ)) := by
  have hint_iv : IntervalIntegrable (fun u ↦ u ^ (ℓ - 1) * g u) volume 0 (p * (ℓ : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mpr hg
  have hcomp := (hint_iv.comp_mul_left (c := p)).const_mul ((p ^ (ℓ - 1))⁻¹)
  rw [zero_div, mul_div_cancel_left₀ _ hp.ne'] at hcomp
  have hfun : (fun s ↦ (p ^ (ℓ - 1))⁻¹ * ((p * s) ^ (ℓ - 1) * g (p * s))) =
      fun s ↦ s ^ (ℓ - 1) * g (p * s) := by
    ext s; rw [mul_pow]; field_simp [hp.ne']
  rw [hfun] at hcomp
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hcomp

/-- Scaling identity `∫_{0}^{ℓ} s^{ℓ - 1} g(p s) ds = p^{-ℓ} ∫_{0}^{p ℓ} u^{ℓ - 1} g(u) du`. -/
theorem integral_Ioo_scale_mul_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (_hg : IntegrableOn (fun u ↦ u ^ (ℓ - 1) * g u) (Set.Ioo (0 : ℝ) (p * (ℓ : ℝ)))) :
    ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * g (p * s) =
      p ^ (-(ℓ : ℤ)) * ∫ u in Set.Ioo (0 : ℝ) (p * (ℓ : ℝ)), u ^ (ℓ - 1) * g u := by
  have hfun : (fun s ↦ s ^ (ℓ - 1) * g (p * s)) =
      fun s ↦ (p ^ (ℓ - 1))⁻¹ * ((p * s) ^ (ℓ - 1) * g (p * s)) := by
    ext s; rw [mul_pow]; field_simp [hp.ne']
  have hpow_eq : (p ^ (ℓ - 1))⁻¹ * p⁻¹ = p ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← mul_inv, ← pow_succ, Nat.sub_add_cancel hℓ]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity), hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ u ^ (ℓ - 1) * g u) hp.ne',
    mul_zero, smul_eq_mul, ← mul_assoc, hpow_eq]

/-- Gamma-tail upper bound combining `integral_pow_mul_exp_neg_Ioi` and
`factorial_sub_one_le_exp_mul`, keeping `(1 - exp (-(u₀ + p * j))) ^ ℓ` explicitly. -/
theorem rankTail_gamma_piece_le {ℓ k n j : ℕ} (hℓ : 1 ≤ ℓ) (hk : ℓ ≤ k) (hn : 2 ≤ n)
    {u₀ p a b : ℝ} (hu₀ : u₀ = (k : ℝ) / (ℓ : ℝ)) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    (kernelF (u₀ + p * (j : ℝ))) ^ ℓ * u₀ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        ∫ u in Set.Ioo a b, u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u) ≤
      2 * Real.exp 1 * (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ *
        ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k * (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) := by
  have hk1 : 1 ≤ k := hℓ.trans hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hu₀_pos : 0 < u₀ := by rw [hu₀]; positivity
  have hupj_pos : 0 < u₀ + p * (j : ℝ) := by positivity
  have h1_pos : 0 < 1 + p * (j : ℝ) / u₀ := by positivity
  have hker_eq : (kernelF (u₀ + p * (j : ℝ))) ^ ℓ * u₀ ^ ((ℓ : ℤ) - (k : ℤ)) =
      (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ * ((ℓ : ℝ) / (k : ℝ)) ^ k *
        (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) := by
    have hsplit : u₀ + p * (j : ℝ) = u₀ * (1 + p * (j : ℝ) / u₀) := by
      field_simp [hu₀_pos.ne']
    have hzpow_u0 : u₀ ^ (-(ℓ : ℤ)) * u₀ ^ ((ℓ : ℤ) - (k : ℤ)) = ((ℓ : ℝ) / (k : ℝ)) ^ k := by
      rw [← zpow_add₀ hu₀_pos.ne', show -(ℓ : ℤ) + ((ℓ : ℤ) - (k : ℤ)) = -(k : ℤ) by ring,
        zpow_neg, zpow_natCast, hu₀, ← inv_pow, inv_div, div_pow]
    rw [kernelF_of_ne_zero hupj_pos.ne', div_pow]
    nth_rw 2 [hsplit]
    rw [mul_pow, div_eq_mul_inv, mul_inv,
      show (u₀ ^ ℓ)⁻¹ = u₀ ^ (-(ℓ : ℤ)) by rw [zpow_neg, zpow_natCast],
      show ((1 + p * (j : ℝ) / u₀) ^ ℓ)⁻¹ = (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) by
        rw [zpow_neg, zpow_natCast]]
    calc (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ *
            (u₀ ^ (-(ℓ : ℤ)) * (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ))) * u₀ ^ ((ℓ : ℤ) - (k : ℤ))
        = (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ *
            (u₀ ^ (-(ℓ : ℤ)) * u₀ ^ ((ℓ : ℤ) - (k : ℤ))) *
            (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) := by ring
      _ = _ := by rw [hzpow_u0]
  have hint_le : ∫ u in Set.Ioo a b, u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u) ≤
      2 * Real.exp 1 * ((k : ℝ) / ((n : ℝ) - 1)) ^ k * Real.exp (-(k : ℝ)) := by
    have hmono : ∫ u in Set.Ioo a b, u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u) ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ (k - 1) * Real.exp (-(((n : ℝ) - 1) * u)) := by
      rw [show (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u)) =
          fun u ↦ u ^ (k - 1) * Real.exp (-(((n : ℝ) - 1) * u)) from funext fun _ ↦ by rw [neg_mul]]
      refine setIntegral_mono_set (integrableOn_pow_mul_exp_neg_Ioi (k - 1) hn1_pos)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
        (Eventually.of_forall fun u (hu : u ∈ Set.Ioo a b) ↦ lt_of_le_of_lt ha hu.1)
    have hexp_k : ((Real.exp 1)⁻¹) ^ k = Real.exp (-(k : ℝ)) := by
      rw [inv_pow, ← mul_one (k : ℝ), ← Real.exp_nat_mul, Real.exp_neg, mul_one]
    calc ∫ u in Set.Ioo a b, u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u)
        ≤ ((k - 1).factorial : ℝ) / ((n : ℝ) - 1) ^ k :=
          hmono.trans_eq (integral_pow_mul_exp_neg_Ioi hk1 hn1_pos)
      _ ≤ (2 * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) / ((n : ℝ) - 1) ^ k :=
          div_le_div_of_nonneg_right (factorial_sub_one_le_exp_mul hk1) (pow_nonneg hn1_pos.le k)
      _ = 2 * Real.exp 1 * ((k : ℝ) / ((n : ℝ) - 1)) ^ k * Real.exp (-(k : ℝ)) := by
          rw [← hexp_k, div_eq_mul_inv (k : ℝ) (Real.exp 1), mul_pow, div_pow]; ring
  have hexp_le_one : Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Real.exp (-(k : ℝ)) ≤ 1 := by
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    rw [show (k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ) + -(k : ℝ) = -((k : ℝ) / (ℓ : ℝ)) by
      field_simp; ring]
    linarith [div_nonneg hk_pos.le hℓ_pos.le]
  have h1e_nn : 0 ≤ (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ :=
    pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hupj_pos.le))) ℓ
  have hpre_nn : 0 ≤ (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ * ((ℓ : ℝ) / (k : ℝ)) ^ k *
      (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) * Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg h1e_nn (pow_nonneg (by positivity) _))
      (zpow_nonneg h1_pos.le _)) (Real.exp_pos _).le
  have hpow_cancel : ((ℓ : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / ((n : ℝ) - 1)) ^ k =
      ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k := by
    rw [← mul_pow, div_mul_div_cancel₀ hk_pos.ne']
  calc (kernelF (u₀ + p * (j : ℝ))) ^ ℓ * u₀ ^ ((ℓ : ℤ) - (k : ℤ)) *
          Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
          ∫ u in Set.Ioo a b, u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u)
      ≤ ((1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ * ((ℓ : ℝ) / (k : ℝ)) ^ k *
            (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) *
            Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ))) *
          (2 * Real.exp 1 * ((k : ℝ) / ((n : ℝ) - 1)) ^ k * Real.exp (-(k : ℝ))) := by
        rw [hker_eq]; exact mul_le_mul_of_nonneg_left hint_le hpre_nn
    _ = 2 * Real.exp 1 * (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ *
          (((ℓ : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / ((n : ℝ) - 1)) ^ k) *
          (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) *
          (Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Real.exp (-(k : ℝ))) := by ring
    _ ≤ 2 * Real.exp 1 * (1 - Real.exp (-(u₀ + p * (j : ℝ)))) ^ ℓ *
          ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k * (1 + p * (j : ℝ) / u₀) ^ (-(ℓ : ℤ)) * 1 := by
        rw [hpow_cancel]
        exact mul_le_mul_of_nonneg_left hexp_le_one (mul_nonneg (mul_nonneg (mul_nonneg
          (by positivity) h1e_nn) (pow_nonneg (by positivity) _)) (zpow_nonneg h1_pos.le _))
    _ = _ := mul_one _

/-! ### 4. Exponential-Ratio Kernel `psiKernel` -/

/-- Log-concave integrand kernel `ψ(u) = exp (-j u) * (u / (u + p j))^{ℓ - 1}` for
lower/upper tail sub-integrals (`\eqref{16.03}`). -/
noncomputable def psiKernel (ℓ j : ℕ) (p u : ℝ) : ℝ :=
  Real.exp (-((j : ℝ) * u)) * (u / (u + p * (j : ℝ))) ^ (ℓ - 1)

/-- Unapplied definitional equality for `psiKernel`. -/
theorem psiKernel_def :
    psiKernel = fun (ℓ j : ℕ) (p u : ℝ) ↦
      Real.exp (-((j : ℝ) * u)) * (u / (u + p * (j : ℝ))) ^ (ℓ - 1) := by rfl

/-- Pointwise evaluation of `psiKernel`. -/
@[simp, grind =]
theorem psiKernel_apply (ℓ j : ℕ) (p u : ℝ) :
    psiKernel ℓ j p u = Real.exp (-((j : ℝ) * u)) * (u / (u + p * (j : ℝ))) ^ (ℓ - 1) := by rfl

/-- `psiKernel` is nonnegative for `p ≥ 0` and `u ≥ 0`. -/
theorem psiKernel_nonneg {ℓ j : ℕ} {p u : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) :
    0 ≤ psiKernel ℓ j p u := by
  rw [psiKernel_apply]
  exact mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (div_nonneg hu (add_nonneg hu (mul_nonneg hp (Nat.cast_nonneg j)))) _)

/-- Pointwise exponential upper bound for `psiKernel` via `1 - z ≤ exp (-z)`. -/
theorem psiKernel_at_le {ℓ j : ℕ} {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    psiKernel ℓ j p u ≤
      Real.exp (-((j : ℝ) * (u + ((ℓ - 1 : ℕ) : ℝ) * p / (u + p * (j : ℝ))))) := by
  have hupj_pos : 0 < u + p * (j : ℝ) :=
    add_pos_of_pos_of_nonneg hu (mul_nonneg hp (Nat.cast_nonneg j))
  have hratio_le : u / (u + p * (j : ℝ)) ≤ Real.exp (-(p * (j : ℝ) / (u + p * (j : ℝ)))) := by
    rw [show u / (u + p * (j : ℝ)) = 1 - p * (j : ℝ) / (u + p * (j : ℝ)) by field_simp; ring]
    exact Real.one_sub_le_exp_neg _
  have hpow_le : (u / (u + p * (j : ℝ))) ^ (ℓ - 1) ≤
      Real.exp (-(((ℓ - 1 : ℕ) : ℝ) * (p * (j : ℝ) / (u + p * (j : ℝ))))) := by
    calc (u / (u + p * (j : ℝ))) ^ (ℓ - 1)
        ≤ (Real.exp (-(p * (j : ℝ) / (u + p * (j : ℝ))))) ^ (ℓ - 1) :=
          pow_le_pow_left₀ (div_nonneg hu.le hupj_pos.le) hratio_le _
      _ = Real.exp (-(((ℓ - 1 : ℕ) : ℝ) * (p * (j : ℝ) / (u + p * (j : ℝ))))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  rw [psiKernel_apply]
  calc Real.exp (-((j : ℝ) * u)) * (u / (u + p * (j : ℝ))) ^ (ℓ - 1)
      ≤ Real.exp (-((j : ℝ) * u)) *
          Real.exp (-(((ℓ - 1 : ℕ) : ℝ) * (p * (j : ℝ) / (u + p * (j : ℝ))))) := by gcongr
    _ = Real.exp (-((j : ℝ) * (u + ((ℓ - 1 : ℕ) : ℝ) * p / (u + p * (j : ℝ))))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Uniform AM-GM upper bound for `psiKernel` valid for all `u > 0` and `p ≥ 0`. -/
theorem psiKernel_le_amgm {ℓ j : ℕ} {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    psiKernel ℓ j p u ≤
      Real.exp (-2 * (j : ℝ) * Real.sqrt (p * ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p) := by
  have hupj_pos : 0 < u + p * (j : ℝ) :=
    add_pos_of_pos_of_nonneg hu (mul_nonneg hp (Nat.cast_nonneg j))
  let m : ℝ := ((ℓ - 1 : ℕ) : ℝ)
  have hb_nn : 0 ≤ m * p / (u + p * (j : ℝ)) := by positivity
  have hamgm : 2 * Real.sqrt (p * m) ≤ (u + p * (j : ℝ)) + m * p / (u + p * (j : ℝ)) := by
    have hsq : 0 ≤ (Real.sqrt (u + p * (j : ℝ)) - Real.sqrt (m * p / (u + p * (j : ℝ)))) ^ 2 :=
      sq_nonneg _
    have hmul_eq : (u + p * (j : ℝ)) * (m * p / (u + p * (j : ℝ))) = p * m := by
      field_simp [hupj_pos.ne']
    have hrt : Real.sqrt (u + p * (j : ℝ)) * Real.sqrt (m * p / (u + p * (j : ℝ))) =
        Real.sqrt (p * m) := by rw [← Real.sqrt_mul hupj_pos.le, hmul_eq]
    have hs1 : Real.sqrt (u + p * (j : ℝ)) ^ 2 = u + p * (j : ℝ) := Real.sq_sqrt hupj_pos.le
    have hs2 : Real.sqrt (m * p / (u + p * (j : ℝ))) ^ 2 = m * p / (u + p * (j : ℝ)) :=
      Real.sq_sqrt hb_nn
    nlinarith
  have hlin : -((j : ℝ) * (u + m * p / (u + p * (j : ℝ)))) ≤
      -2 * (j : ℝ) * Real.sqrt (p * m) + (j : ℝ) ^ 2 * p := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 2 * Real.sqrt (p * m) - p * (j : ℝ) ≤ u + m * p / (u + p * (j : ℝ)) by linarith)
      (Nat.cast_nonneg j)
    linarith
  exact (psiKernel_at_le hp hu).trans (Real.exp_le_exp.mpr hlin)

private noncomputable def logPsiKernel (ℓ j : ℕ) (p u : ℝ) : ℝ :=
  -((j : ℝ) * u) + ((ℓ - 1 : ℕ) : ℝ) * (Real.log u - Real.log (u + p * (j : ℝ)))

private lemma exp_logPsiKernel_eq {ℓ j : ℕ} {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    Real.exp (logPsiKernel ℓ j p u) = psiKernel ℓ j p u := by
  have hupj_pos : 0 < u + p * (j : ℝ) :=
    add_pos_of_pos_of_nonneg hu (mul_nonneg hp (Nat.cast_nonneg j))
  dsimp only [logPsiKernel]
  rw [Real.exp_add, Real.exp_nat_mul, ← Real.log_div hu.ne' hupj_pos.ne',
    Real.exp_log (div_pos hu hupj_pos), psiKernel_apply]

private lemma hasDerivAt_logPsiKernel {ℓ j : ℕ} {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    HasDerivAt (logPsiKernel ℓ j p) ((j : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * p -
      u * (u + p * (j : ℝ))) / (u * (u + p * (j : ℝ)))) u := by
  have hupj_pos : 0 < u + p * (j : ℝ) :=
    add_pos_of_pos_of_nonneg hu (mul_nonneg hp (Nat.cast_nonneg j))
  have h1 : HasDerivAt (fun t : ℝ ↦ -((j : ℝ) * t)) (-(j : ℝ)) u := by
    simpa using ((hasDerivAt_id' u).const_mul (j : ℝ)).fun_neg
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (t + p * (j : ℝ))) (u + p * (j : ℝ))⁻¹ u := by
    simpa using ((hasDerivAt_id' u).add_const (p * (j : ℝ))).log hupj_pos.ne'
  refine (h1.fun_add (((Real.hasDerivAt_log hu.ne').fun_sub h3).const_mul
    ((ℓ - 1 : ℕ) : ℝ))).congr_deriv ?_
  field_simp [hu.ne', hupj_pos.ne']; ring

/-- On `(0, u₀]`, `psiKernel ℓ j p` is monotone when `u₀ * (u₀ + p * j) ≤ p * (ℓ - 1)`. -/
theorem psiKernel_monoOn {ℓ j : ℕ} {p u₀ : ℝ} (hp : 0 ≤ p) (hu₀ : 0 < u₀)
    (hbd : u₀ * (u₀ + p * (j : ℝ)) ≤ p * ((ℓ - 1 : ℕ) : ℝ)) :
    MonotoneOn (psiKernel ℓ j p) (Set.Ioc 0 u₀) := by
  have hg_mono : MonotoneOn (logPsiKernel ℓ j p) (Set.Ioc 0 u₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₀)
      (fun u hu ↦ (hasDerivAt_logPsiKernel hp hu.1).continuousAt.continuousWithinAt)
      (by rw [interior_Ioc]; exact fun u hu ↦
        (hasDerivAt_logPsiKernel hp hu.1).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ioc] at hu; rw [(hasDerivAt_logPsiKernel hp hu.1).deriv]
    have hupj_pos : 0 < u + p * (j : ℝ) :=
      add_pos_of_pos_of_nonneg hu.1 (mul_nonneg hp (Nat.cast_nonneg j))
    have h1 : u * (u + p * (j : ℝ)) ≤ u₀ * (u₀ + p * (j : ℝ)) :=
      mul_le_mul hu.2.le (by linarith [hu.2]) hupj_pos.le hu₀.le
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr (by linarith)))
      (mul_pos hu.1 hupj_pos).le
  intro u hu v hv huv
  rw [← exp_logPsiKernel_eq hp hu.1, ← exp_logPsiKernel_eq hp hv.1]
  exact Real.exp_le_exp.mpr (hg_mono hu hv huv)

/-- On `[u₀, ∞)`, `psiKernel ℓ j p` is antitone when `p * (ℓ - 1) ≤ u₀ ^ 2`. -/
theorem psiKernel_antiOn {ℓ j : ℕ} {p u₀ : ℝ} (hp : 0 ≤ p) (hu₀ : 0 < u₀)
    (hbd : p * ((ℓ - 1 : ℕ) : ℝ) ≤ u₀ ^ 2) :
    AntitoneOn (psiKernel ℓ j p) (Set.Ici u₀) := by
  have hg_anti : AntitoneOn (logPsiKernel ℓ j p) (Set.Ici u₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici u₀)
      (fun u hu ↦
        (hasDerivAt_logPsiKernel hp (lt_of_lt_of_le hu₀ hu)).continuousAt.continuousWithinAt)
      (by rw [interior_Ici]; exact fun u hu ↦
        (hasDerivAt_logPsiKernel hp (lt_trans hu₀ hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := lt_trans hu₀ hu
    rw [(hasDerivAt_logPsiKernel hp hu_pos).deriv]
    have hupj_pos : 0 < u + p * (j : ℝ) :=
      add_pos_of_pos_of_nonneg hu_pos (mul_nonneg hp (Nat.cast_nonneg j))
    have hpj : 0 ≤ p * (j : ℝ) := mul_nonneg hp (Nat.cast_nonneg j)
    have h1 : u₀ ^ 2 ≤ u * (u + p * (j : ℝ)) := by
      rw [sq]; exact mul_le_mul hu.le (by linarith [hu.le]) hu₀.le hu_pos.le
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (sub_nonpos.mpr (by linarith)))
      (mul_pos hu_pos hupj_pos).le
  intro u hu v hv huv
  rw [← exp_logPsiKernel_eq hp (lt_of_lt_of_le hu₀ hu),
    ← exp_logPsiKernel_eq hp (lt_of_lt_of_le hu₀ hv)]
  exact Real.exp_le_exp.mpr (hg_anti hu hv huv)

end Papers.arxiv_2406_10319

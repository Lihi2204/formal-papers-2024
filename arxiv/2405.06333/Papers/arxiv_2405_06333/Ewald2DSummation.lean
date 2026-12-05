module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.LatticeSummability

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Exact Parry--Hu Ewald2D Summation Formula

This module proves the absolute cellwise convergence of the charge-neutral quasi-2D Coulomb lattice
sum and establishes the exact Parry--Hu Ewald2D energy decomposition $U = U_{\mathrm{real}} +
U_{\mathrm{Fourier}}$ of Section 2.1 (`arXiv:2405.06333v1`, `new.tex:235--287`).

## Main declarations

- `Papers.arxiv_2405_06333.summable_coulombCellTermQ2D`: under total charge neutrality
  $\sum_i q_i = 0$, the quasi-2D Coulomb cell series is absolutely summable (`new.tex:286`).
- `Papers.arxiv_2405_06333.coulombEnergyQ2D_eq_ewald2D`: exact Ewald2D energy decomposition
  $U = U_{\mathrm{real}} + U_{\mathrm{Fourier}}$ (`new.tex:264--285`, Eqs. 2.5--2.9).

## Source correspondence

- `new.tex` `\label{eq:2dperiodicU}`--`\label{eq:ewald2d-j0}` (Section 2.1, L235--287):
  `summable_coulombCellTermQ2D`, `coulombEnergyQ2D_eq_ewald2D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Quadrupole cancellation bound for charge-neutral Gaussian lattice cells -/

private lemma abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ (1 / 2) * u ^ 2 * Real.exp (max 0 u) := by
  have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg hnn]
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_right hu]
    have hstep1 : ∀ s ∈ Icc 0 u, Real.exp s - 1 ≤ s * Real.exp u := by
      intro s hs
      have hderiv : ∀ t ∈ uIcc 0 s, HasDerivAt (fun t ↦ Real.exp t - 1) (Real.exp t) t :=
        fun t _ ↦ (Real.hasDerivAt_exp t).sub_const 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous Real.exp).intervalIntegrable 0 s)
      simp only [Real.exp_zero, sub_self, sub_zero] at hftc
      rw [← hftc]
      calc
        ∫ t in (0 : ℝ)..s, Real.exp t
            ≤ ∫ _ in (0 : ℝ)..s, Real.exp u := by
              refine intervalIntegral.integral_mono_on hs.1
                ((by fun_prop : Continuous Real.exp).intervalIntegrable 0 s)
                intervalIntegrable_const fun t ht ↦ ?_
              exact Real.exp_le_exp.mpr (ht.2.trans hs.2)
        _ = s * Real.exp u := by simp [smul_eq_mul]
    have hftc2 : ∫ s in (0 : ℝ)..u, (Real.exp s - 1) = Real.exp u - 1 - u := by
      have hd : ∀ s ∈ uIcc 0 u, HasDerivAt (fun s ↦ Real.exp s - s) (Real.exp s - 1) s :=
        fun s _ ↦ (Real.hasDerivAt_exp s).sub (hasDerivAt_id s)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s ↦ Real.exp s - 1)).intervalIntegrable 0 u)
      linarith [Real.exp_zero]
    have hftc3 : ∫ s in (0 : ℝ)..u, s * Real.exp u = (1 / 2) * u ^ 2 * Real.exp u := by
      have hd : ∀ s ∈ uIcc 0 u,
          HasDerivAt (fun s ↦ (1 / 2) * s ^ 2 * Real.exp u) (s * Real.exp u) s := fun s _ ↦ by
        convert ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const (Real.exp u) using 1
        ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s ↦ s * Real.exp u)).intervalIntegrable 0 u)
      linarith
    rw [← hftc2, ← hftc3]
    exact intervalIntegral.integral_mono_on hu
      ((by fun_prop : Continuous (fun s ↦ Real.exp s - 1)).intervalIntegrable 0 u)
      ((by fun_prop : Continuous (fun s ↦ s * Real.exp u)).intervalIntegrable 0 u) hstep1
  · rw [max_eq_left hu.le, Real.exp_zero, mul_one]
    let v : ℝ := -u
    have hv : 0 < v := by dsimp [v]; linarith
    have hstep1 : ∀ s ∈ Icc 0 v, 1 - Real.exp (-s) ≤ s := fun s _ ↦ by
      linarith [Real.add_one_le_exp (-s)]
    have hftc2 : ∫ s in (0 : ℝ)..v, (1 - Real.exp (-s)) = Real.exp u - 1 - u := by
      have hd : ∀ s ∈ uIcc 0 v,
          HasDerivAt (fun s ↦ s + Real.exp (-s)) (1 - Real.exp (-s)) s := fun s _ ↦
        ((hasDerivAt_id s).add ((hasDerivAt_id s).neg.exp)).congr_deriv (by dsimp; ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s ↦ 1 - Real.exp (-s))).intervalIntegrable 0 v)
      dsimp [v] at h
      rw [neg_neg, neg_zero, Real.exp_zero] at h
      linarith
    have hftc3 : ∫ s in (0 : ℝ)..v, s = (1 / 2) * u ^ 2 := by
      have hd : ∀ s ∈ uIcc 0 v, HasDerivAt (fun s ↦ (1 / 2) * s ^ 2) s s := fun s _ ↦ by
        convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1
        ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable 0 v)
      dsimp [v] at h
      nlinarith
    rw [← hftc2, ← hftc3]
    exact intervalIntegral.integral_mono_on hv.le
      ((by fun_prop : Continuous (fun s ↦ 1 - Real.exp (-s))).intervalIntegrable 0 v)
      (continuous_id.intervalIntegrable 0 v) hstep1

private lemma sum_mul_sum_const_eq_zero {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q) (c : ℝ) :
    ∑ i, ∑ j, q i * q j * c = 0 := by
  have hq0 : ∑ i, q i = 0 := (isChargeNeutral_iff q).mp hq
  calc
    (∑ i, ∑ j, q i * q j * c) = (∑ i, q i) * (∑ j, q j) * c := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = 0 := by rw [hq0, zero_mul, zero_mul]

private lemma charge_neutral_quadrupole_bound {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) {ℓ : EuclideanSpace ℝ (Fin 3)}
    (hℓ : 4 * (2 * (∑ i, ‖r i‖) + 1) ≤ ‖ℓ‖) (t : ℝ) :
    |∑ i, ∑ j, q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + ℓ‖ ^ 2)| ≤
      (∑ i, |q i|) ^ 2 * (2 * (∑ i, ‖r i‖) + 1) ^ 2 * (162 / ‖ℓ‖ ^ 2) *
        (1 + ((‖ℓ‖ / √6) * t) ^ 2)⁻¹ := by
  let R0 : ℝ := 2 * (∑ i, ‖r i‖) + 1
  let Q : ℝ := ∑ i, |q i|
  have hR0_pos : 1 ≤ R0 := by
    have : 0 ≤ ∑ i, ‖r i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [R0]; linarith
  have hℓ_pos : 0 < ‖ℓ‖ := by linarith
  have hq0 : ∑ i, q i = 0 := isChargeNeutral_iff q |>.mp hq
  have hzero_const : ∑ i, ∑ j, q i * q j * (1 : ℝ) = 0 := sum_mul_sum_const_eq_zero hq 1
  have hzero_lin : ∑ i, ∑ j, q i * q j * ⟪ℓ, r i - r j⟫ = 0 := by
    have h1 : (∑ i, ∑ j, (q i * ⟪ℓ, r i⟫) * q j) = (∑ i, q i * ⟪ℓ, r i⟫) * (∑ j, q j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i, ∑ j, q i * (q j * ⟪ℓ, r j⟫)) = (∑ i, q i) * (∑ j, q j * ⟪ℓ, r j⟫) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have h3 : ∀ i j : Fin N, q i * q j * ⟪ℓ, r i - r j⟫ =
        (q i * ⟪ℓ, r i⟫) * q j - q i * (q j * ⟪ℓ, r j⟫) := fun i j ↦ by
      rw [inner_sub_right]; ring
    simp_rw [h3, Finset.sum_sub_distrib, h1, h2, hq0, mul_zero, zero_mul, sub_self]
  have hrewrite : (∑ i, ∑ j, q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + ℓ‖ ^ 2)) =
      Real.exp (-t ^ 2 * ‖ℓ‖ ^ 2) *
        ∑ i, ∑ j, q i * q j *
          (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
            1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫) := by
    have hnorm_ij : ∀ i j : Fin N,
        Real.exp (-t ^ 2 * ‖r i - r j + ℓ‖ ^ 2) =
          Real.exp (-t ^ 2 * ‖ℓ‖ ^ 2) *
            Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) := fun i j ↦ by
      rw [← Real.exp_add, add_comm (r i - r j) ℓ, norm_add_sq_real]
      congr 1; ring
    simp_rw [hnorm_ij]
    have hsub0 : (∑ i, ∑ j, q i * q j *
        (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
          1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫)) =
        ∑ i, ∑ j, q i * q j *
          Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) := by
      have hsplit : ∀ i j : Fin N,
          q i * q j *
              (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
                1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫) =
            q i * q j * Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
              q i * q j * 1 + (2 * t ^ 2) * (q i * q j * ⟪ℓ, r i - r j⟫) := fun _ _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hzero_lin, hzero_const, mul_zero, add_zero, sub_zero]
    rw [hsub0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewrite, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hterm : ∀ i j : Fin N,
      |q i * q j *
          (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
            1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫)| ≤
        |q i| * |q j| *
          (R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
            Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2)) := by
    intro i j
    let δ := r i - r j
    have hδ : ‖δ‖ ≤ R0 := by
      have hi : ‖r i‖ ≤ ∑ m, ‖r m‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hj : ‖r j‖ ≤ ∑ m, ‖r m‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      dsimp [δ, R0]; linarith [norm_sub_le (r i) (r j)]
    have hcs : |⟪ℓ, δ⟫| ≤ ‖ℓ‖ * R0 :=
      (abs_real_inner_le_norm ℓ δ).trans (mul_le_mul_of_nonneg_left hδ (norm_nonneg ℓ))
    let u : ℝ := -t ^ 2 * (2 * ⟪ℓ, δ⟫ + ‖δ‖ ^ 2)
    have hu_le : max 0 u ≤ (1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2 := by
      refine max_le (by positivity) ?_
      have h1 : -2 * ⟪ℓ, δ⟫ ≤ 2 * (‖ℓ‖ * R0) := by linarith [(abs_le.mp hcs).1]
      have h2 : 2 * (‖ℓ‖ * R0) ≤ (1 / 2) * ‖ℓ‖ ^ 2 := by nlinarith
      dsimp [u]
      nlinarith [sq_nonneg ‖δ‖, sq_nonneg t]
    have hu_sq : u ^ 2 ≤ 9 * t ^ 4 * ‖ℓ‖ ^ 2 * R0 ^ 2 := by
      have habs : |2 * ⟪ℓ, δ⟫ + ‖δ‖ ^ 2| ≤ 3 * ‖ℓ‖ * R0 := by
        have h1 := abs_add_le (2 * ⟪ℓ, δ⟫) (‖δ‖ ^ 2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖δ‖)] at h1
        have hδ2 : ‖δ‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg δ) hδ 2
        nlinarith
      have hsq' : (2 * ⟪ℓ, δ⟫ + ‖δ‖ ^ 2) ^ 2 ≤ (3 * ‖ℓ‖ * R0) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      dsimp [u]
      calc
        (-t ^ 2 * (2 * ⟪ℓ, δ⟫ + ‖δ‖ ^ 2)) ^ 2
            = t ^ 4 * (2 * ⟪ℓ, δ⟫ + ‖δ‖ ^ 2) ^ 2 := by ring
        _ ≤ t ^ 4 * (3 * ‖ℓ‖ * R0) ^ 2 := by gcongr
        _ = 9 * t ^ 4 * ‖ℓ‖ ^ 2 * R0 ^ 2 := by ring
    have hsplit_u : Real.exp u - 1 + 2 * t ^ 2 * ⟪ℓ, δ⟫ =
        (Real.exp u - 1 - u) + (-t ^ 2 * ‖δ‖ ^ 2) := by dsimp [u]; ring
    have hbd_u : |Real.exp u - 1 + 2 * t ^ 2 * ⟪ℓ, δ⟫| ≤
        R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
          Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by
      rw [hsplit_u]
      have ht1 := abs_exp_sub_one_sub_le u
      have ht2 : |-t ^ 2 * ‖δ‖ ^ 2| ≤ t ^ 2 * R0 ^ 2 * Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg ‖δ‖)]
        have hδ2 : ‖δ‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg δ) hδ 2
        have he1 : 1 ≤ Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) :=
          Real.one_le_exp (by positivity)
        calc
          t ^ 2 * ‖δ‖ ^ 2 ≤ t ^ 2 * R0 ^ 2 * 1 := by rw [mul_one]; gcongr
          _ ≤ t ^ 2 * R0 ^ 2 * Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by gcongr
      calc
        |(Real.exp u - 1 - u) + (-t ^ 2 * ‖δ‖ ^ 2)|
            ≤ |Real.exp u - 1 - u| + |-t ^ 2 * ‖δ‖ ^ 2| := abs_add_le _ _
        _ ≤ (1 / 2) * u ^ 2 * Real.exp (max 0 u) +
              t ^ 2 * R0 ^ 2 * Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := add_le_add ht1 ht2
        _ ≤ (1 / 2) * (9 * t ^ 4 * ‖ℓ‖ ^ 2 * R0 ^ 2) *
              Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) +
              t ^ 2 * R0 ^ 2 * Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by
              gcongr
        _ = R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
              Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by ring
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hbd_u (by positivity)
  have hsum_le : |∑ i, ∑ j, q i * q j *
      (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
        1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫)| ≤
      Q ^ 2 * R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
        Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by
    calc
      |∑ i, ∑ j, q i * q j *
          (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
            1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫)|
          ≤ ∑ i, ∑ j, |q i * q j *
              (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
                1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |q i| * |q j| *
            (R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
              Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = Q ^ 2 * R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
            Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by
            dsimp [Q]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  let S : ℝ := ((‖ℓ‖ / √6) * t) ^ 2
  have hS_eq : S = (1 / 6) * t ^ 2 * ‖ℓ‖ ^ 2 := by
    dsimp [S]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hS_nn : 0 ≤ S := by positivity
  have hexp_S : Real.exp (-(1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) ≤ ((1 + S) ^ 3)⁻¹ := by
    have h1 : 1 + S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
    have h3 : (1 + S) ^ 3 ≤ (Real.exp S) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have h3e : (Real.exp S) ^ 3 = Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by
      rw [← Real.exp_nat_mul, hS_eq]; congr 1; push_cast; ring
    rw [h3e] at h3
    have hneg : -(1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2 = -((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2) := by ring
    rw [hneg, Real.exp_neg]
    exact inv_anti₀ (by positivity) h3
  have hrat : ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) * ((1 + S) ^ 3)⁻¹ ≤
      (162 / ‖ℓ‖ ^ 2) * (1 + S)⁻¹ := by
    have hnum : (9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2 =
        (162 * S ^ 2 + 6 * S) / ‖ℓ‖ ^ 2 := by
      rw [hS_eq]; field_simp [hℓ_pos.ne']; ring
    rw [hnum, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 162 * S ^ 2 + 6 * S ≤ 162 * (1 + S) ^ 2 := by nlinarith
    have hdiv : (162 * S ^ 2 + 6 * S) / ‖ℓ‖ ^ 2 ≤ (162 * (1 + S) ^ 2) / ‖ℓ‖ ^ 2 :=
      div_le_div_of_nonneg_right hpoly (sq_nonneg _)
    calc
      (162 * S ^ 2 + 6 * S) / ‖ℓ‖ ^ 2 * (1 + S)
          ≤ (162 * (1 + S) ^ 2) / ‖ℓ‖ ^ 2 * (1 + S) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 162 / ‖ℓ‖ ^ 2 * (1 + S) ^ 3 := by ring
  calc
    Real.exp (-t ^ 2 * ‖ℓ‖ ^ 2) *
        |∑ i, ∑ j, q i * q j *
          (Real.exp (-t ^ 2 * (2 * ⟪ℓ, r i - r j⟫ + ‖r i - r j‖ ^ 2)) -
            1 + 2 * t ^ 2 * ⟪ℓ, r i - r j⟫)|
        ≤ Real.exp (-t ^ 2 * ‖ℓ‖ ^ 2) *
            (Q ^ 2 * R0 ^ 2 * ((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
              Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = Q ^ 2 * R0 ^ 2 *
          (((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
            (Real.exp (-t ^ 2 * ‖ℓ‖ ^ 2) * Real.exp ((1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2))) := by ring
    _ = Q ^ 2 * R0 ^ 2 *
          (((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) *
            Real.exp (-(1 / 2) * t ^ 2 * ‖ℓ‖ ^ 2)) := by
          rw [← Real.exp_add]; congr 3; ring
    _ ≤ Q ^ 2 * R0 ^ 2 * (((9 / 2) * t ^ 4 * ‖ℓ‖ ^ 2 + t ^ 2) * ((1 + S) ^ 3)⁻¹) := by
          gcongr
    _ ≤ Q ^ 2 * R0 ^ 2 * ((162 / ‖ℓ‖ ^ 2) * (1 + S)⁻¹) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = Q ^ 2 * R0 ^ 2 * (162 / ‖ℓ‖ ^ 2) * (1 + S)⁻¹ := by ring

/-! ### 2. 2D Gaussian theta transformation and Parry--Hu Ewald2D derivation -/

private lemma gaussian_theta_2D_real {t Lx Ly : ℝ} (ht : 0 < t) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (δ : EuclideanSpace ℝ (Fin 3)) :
    (∑' n : ℤ × ℤ, Real.exp (-t ^ 2 * ‖δ + latticeShift2D Lx Ly n‖ ^ 2)) =
      (π / (t ^ 2 * Lx * Ly)) *
        (Real.exp (-t ^ 2 * coordZ δ ^ 2) +
          ∑' m : {m : ℤ × ℤ // m ≠ 0},
            Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * coordZ δ ^ 2) *
              Real.cos ⟪recipVec2D Lx Ly m.1, δ⟫) := by
  let x0 := coordX δ
  let y0 := coordY δ
  let z0 := coordZ δ
  have hnorm : ∀ n : ℤ × ℤ,
      Real.exp (-t ^ 2 * ‖δ + latticeShift2D Lx Ly n‖ ^ 2) =
        Real.exp (-t ^ 2 * z0 ^ 2) *
          (Real.exp (-t ^ 2 * (x0 + (n.1 : ℝ) * Lx) ^ 2) *
            Real.exp (-t ^ 2 * (y0 + (n.2 : ℝ) * Ly) ^ 2)) := fun n ↦ by
    rw [← Real.exp_add, ← Real.exp_add, norm_sq_eq_coord]
    simp only [coordX_add, coordY_add, coordZ_add, coordX_latticeShift2D, coordY_latticeShift2D,
      coordZ_latticeShift2D, add_zero, x0, y0, z0]
    congr 1; ring
  have hs_1d : ∀ {L : ℝ} (hL : 0 < L) (c : ℝ),
      Summable (fun m : ℤ ↦ Real.exp (-t ^ 2 * (c + (m : ℝ) * L) ^ 2)) := by
    intro L hL c
    have hdec : (fun v : ℝ ↦ Real.exp (-t ^ 2 * (c + v * L) ^ 2)) =O[cocompact ℝ]
        (|·| ^ (-2 : ℝ)) := by
      rw [isBigO_iff]
      refine ⟨(1 / t ^ 2 + 1) * (4 / L ^ 2), ?_⟩
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      have hbd : ∀ v : ℝ, max 1 (2 * |c| / L) ≤ |v| →
          Real.exp (-t ^ 2 * (c + v * L) ^ 2) ≤
            (1 / t ^ 2 + 1) * (4 / L ^ 2) * |v| ^ (-2 : ℝ) := by
        intro v hv
        have hv1 : 1 ≤ |v| := (le_max_left _ _).trans hv
        have hv2 : 2 * |c| ≤ |v| * L := (div_le_iff₀ hL).mp ((le_max_right _ _).trans hv)
        have htri : |v| * L / 2 ≤ |c + v * L| := by
          have h := abs_sub_abs_le_abs_sub (v * L) (-c)
          rw [sub_neg_eq_add, add_comm (v * L) c, abs_mul, abs_of_pos hL, abs_neg] at h
          linarith
        have hsq : (v * L) ^ 2 / 4 ≤ (c + v * L) ^ 2 := by
          have hsq' : (|v| * L / 2) ^ 2 ≤ |c + v * L| ^ 2 :=
            pow_le_pow_left₀ (by positivity) htri 2
          rw [div_pow, mul_pow, sq_abs, sq_abs] at hsq'
          linarith [hsq']
        have hrpow : |v| ^ (-2 : ℝ) = 1 / v ^ 2 := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
            abs_mul_abs_self, ← sq, one_div]
        rw [hrpow]
        have hv_pos : 0 < t ^ 2 * ((v * L) ^ 2 / 4) := by
          have : v ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hv1)
          positivity
        have hexp : t ^ 2 * ((v * L) ^ 2 / 4) ≤ Real.exp (t ^ 2 * (c + v * L) ^ 2) := by
          have : t ^ 2 * ((v * L) ^ 2 / 4) ≤ t ^ 2 * (c + v * L) ^ 2 := by gcongr
          linarith [Real.add_one_le_exp (t ^ 2 * (c + v * L) ^ 2)]
        calc
          Real.exp (-t ^ 2 * (c + v * L) ^ 2)
              ≤ (t ^ 2 * ((v * L) ^ 2 / 4))⁻¹ := by
                rw [neg_mul, Real.exp_neg]; exact inv_anti₀ hv_pos hexp
          _ = (1 / t ^ 2) * (4 / L ^ 2) * (1 / v ^ 2) := by field_simp [ht.ne', hL.ne']
          _ ≤ (1 / t ^ 2 + 1) * (4 / L ^ 2) * (1 / v ^ 2) := by gcongr; linarith
      have hm_pos : 0 < max 1 (2 * |c| / L) := lt_of_lt_of_le one_pos (le_max_left _ _)
      refine ⟨?_, ?_⟩
      · filter_upwards [eventually_le_atBot (-max 1 (2 * |c| / L))] with v hv
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
        have hv_neg : v < 0 := lt_of_le_of_lt hv (neg_lt_zero.mpr hm_pos)
        exact hbd v (by rw [abs_of_neg hv_neg]; linarith)
      · filter_upwards [eventually_ge_atTop (max 1 (2 * |c| / L))] with v hv
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
        have hv_pos : 0 < v := lt_of_lt_of_le hm_pos hv
        exact hbd v (by rw [abs_of_pos hv_pos]; exact hv)
    exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hdec.comp_tendsto Int.tendsto_coe_cofinite)
  have hsx_real := hs_1d hLx x0
  have hsy_real := hs_1d hLy y0
  let fx_hat : ℤ → ℂ := fun mx ↦
    (Real.exp (-π ^ 2 * (mx : ℝ) ^ 2 / (t ^ 2 * Lx ^ 2)) : ℂ) *
      Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x0 / Lx : ℝ) : ℂ))
  let fy_hat : ℤ → ℂ := fun my ↦
    (Real.exp (-π ^ 2 * (my : ℝ) ^ 2 / (t ^ 2 * Ly ^ 2)) : ℂ) *
      Complex.exp (2 * π * Complex.I * (my : ℂ) * ((y0 / Ly : ℝ) : ℂ))
  have hs_fx_hat : Summable (fun mx : ℤ ↦ ‖fx_hat mx‖) := by
    refine (summable_int_exp_neg_sq (γ := π ^ 2 / (t ^ 2 * Lx ^ 2)) (by positivity)).congr
      fun mx ↦ ?_
    dsimp [fx_hat]
    have hce : ‖Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x0 / Lx : ℝ) : ℂ))‖ = 1 := by
      have h1 : 2 * π * Complex.I * (mx : ℂ) * ((x0 / Lx : ℝ) : ℂ) =
          ((2 * π * (mx : ℝ) * (x0 / Lx) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hce, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1; ring
  have hs_fy_hat : Summable (fun my : ℤ ↦ ‖fy_hat my‖) := by
    refine (summable_int_exp_neg_sq (γ := π ^ 2 / (t ^ 2 * Ly ^ 2)) (by positivity)).congr
      fun my ↦ ?_
    dsimp [fy_hat]
    have hce : ‖Complex.exp (2 * π * Complex.I * (my : ℂ) * ((y0 / Ly : ℝ) : ℂ))‖ = 1 := by
      have h1 : 2 * π * Complex.I * (my : ℂ) * ((y0 / Ly : ℝ) : ℂ) =
          ((2 * π * (my : ℝ) * (y0 / Ly) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hce, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1; ring
  have hprod_c :
      ((∑' n : ℤ × ℤ, Real.exp (-t ^ 2 * ‖δ + latticeShift2D Lx Ly n‖ ^ 2) : ℝ) : ℂ) =
        ((π / (t ^ 2 * Lx * Ly) * Real.exp (-t ^ 2 * z0 ^ 2) : ℝ) : ℂ) *
          ∑' m : ℤ × ℤ, fx_hat m.1 * fy_hat m.2 := by
    simp_rw [hnorm, tsum_mul_left]
    have hmul_real : (∑' n : ℤ × ℤ,
        Real.exp (-t ^ 2 * (x0 + (n.1 : ℝ) * Lx) ^ 2) *
          Real.exp (-t ^ 2 * (y0 + (n.2 : ℝ) * Ly) ^ 2)) =
        (∑' nx : ℤ, Real.exp (-t ^ 2 * (x0 + (nx : ℝ) * Lx) ^ 2)) *
          (∑' ny : ℤ, Real.exp (-t ^ 2 * (y0 + (ny : ℝ) * Ly) ^ 2)) :=
      (tsum_mul_tsum_of_summable_norm
        (hsx_real.congr fun _ ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm)
        (hsy_real.congr fun _ ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm)).symm
    rw [hmul_real, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_tsum,
      Complex.ofReal_tsum, gaussian_theta_1D ht hLx x0, gaussian_theta_1D ht hLy y0]
    have hmul_hat : (∑' mx : ℤ, fx_hat mx) * (∑' my : ℤ, fy_hat my) =
        ∑' m : ℤ × ℤ, fx_hat m.1 * fy_hat m.2 :=
      tsum_mul_tsum_of_summable_norm hs_fx_hat hs_fy_hat
    dsimp [fx_hat, fy_hat] at hmul_hat ⊢
    calc
      (Real.exp (-t ^ 2 * z0 ^ 2) : ℂ) *
          (((√π / (t * Lx) : ℂ) * ∑' mx : ℤ, fx_hat mx) *
            ((√π / (t * Ly) : ℂ) * ∑' my : ℤ, fy_hat my))
          = ((Real.exp (-t ^ 2 * z0 ^ 2) : ℂ) * (√π / (t * Lx) : ℂ) * (√π / (t * Ly) : ℂ)) *
              ((∑' mx : ℤ, fx_hat mx) * (∑' my : ℤ, fy_hat my)) := by ring
      _ = ((π / (t ^ 2 * Lx * Ly) * Real.exp (-t ^ 2 * z0 ^ 2) : ℝ) : ℂ) *
            ∑' m : ℤ × ℤ, fx_hat m.1 * fy_hat m.2 := by
            rw [hmul_hat]
            congr 1
            have hsq_pi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
            push_cast
            have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
            have hLx0 : (Lx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLx.ne'
            have hLy0 : (Ly : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLy.ne'
            field_simp [ht0, hLx0, hLy0]
            have hsq_c : (√π : ℂ) ^ 2 = (π : ℂ) := by
              exact_mod_cast (by nlinarith [hsq_pi] : √π ^ 2 = π)
            rw [hsq_c]
  have hs_prod_hat : Summable (fun m : ℤ × ℤ ↦ fx_hat m.1 * fy_hat m.2) :=
    Summable.of_norm ((hs_fx_hat.mul_of_nonneg hs_fy_hat
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun m ↦ (norm_mul _ _).symm)
  have hre_tsum : (∑' m : ℤ × ℤ, fx_hat m.1 * fy_hat m.2).re =
      ∑' m : ℤ × ℤ, (fx_hat m.1 * fy_hat m.2).re :=
    Complex.reCLM.map_tsum hs_prod_hat
  have hre := congrArg Complex.re hprod_c
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, hre_tsum] at hre
  have hterm_re : ∀ m : ℤ × ℤ, (fx_hat m.1 * fy_hat m.2).re =
      Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) *
        Real.cos ⟪recipVec2D Lx Ly m, δ⟫ := by
    intro m
    dsimp [fx_hat, fy_hat]
    have hexp_re : (Real.exp (-π ^ 2 * (m.1 : ℝ) ^ 2 / (t ^ 2 * Lx ^ 2)) : ℂ) *
        Complex.exp (2 * π * Complex.I * (m.1 : ℂ) * ((x0 / Lx : ℝ) : ℂ)) *
        ((Real.exp (-π ^ 2 * (m.2 : ℝ) ^ 2 / (t ^ 2 * Ly ^ 2)) : ℂ) *
          Complex.exp (2 * π * Complex.I * (m.2 : ℂ) * ((y0 / Ly : ℝ) : ℂ))) =
        (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) : ℂ) *
          Complex.exp ((⟪recipVec2D Lx Ly m, δ⟫ : ℂ) * Complex.I) := by
      have h1 : Real.exp (-π ^ 2 * (m.1 : ℝ) ^ 2 / (t ^ 2 * Lx ^ 2)) *
          Real.exp (-π ^ 2 * (m.2 : ℝ) ^ 2 / (t ^ 2 * Ly ^ 2)) =
          Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) := by
        rw [← Real.exp_add, recipVec2D_def, norm_sq_vec3, zero_pow two_ne_zero, add_zero]
        congr 1; field_simp [ht.ne', hLx.ne', hLy.ne']; ring
      have h2 : 2 * π * Complex.I * (m.1 : ℂ) * ((x0 / Lx : ℝ) : ℂ) +
          2 * π * Complex.I * (m.2 : ℂ) * ((y0 / Ly : ℝ) : ℂ) =
          (⟪recipVec2D Lx Ly m, δ⟫ : ℂ) * Complex.I := by
        rw [inner_eq_coord]
        simp only [coordX_recipVec2D, coordY_recipVec2D, coordZ_recipVec2D, zero_mul, add_zero,
          x0, y0]
        push_cast; ring
      calc
        _ = ((Real.exp (-π ^ 2 * (m.1 : ℝ) ^ 2 / (t ^ 2 * Lx ^ 2)) *
              Real.exp (-π ^ 2 * (m.2 : ℝ) ^ 2 / (t ^ 2 * Ly ^ 2)) : ℝ) : ℂ) *
            (Complex.exp (2 * π * Complex.I * (m.1 : ℂ) * ((x0 / Lx : ℝ) : ℂ)) *
              Complex.exp (2 * π * Complex.I * (m.2 : ℂ) * ((y0 / Ly : ℝ) : ℂ))) := by
              push_cast; ring
        _ = (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) : ℂ) *
              Complex.exp ((⟪recipVec2D Lx Ly m, δ⟫ : ℂ) * Complex.I) := by
              rw [h1, ← Complex.exp_add, h2]
    rw [hexp_re, Complex.re_ofReal_mul, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hterm_re] at hre
  let gm : ℤ × ℤ → ℝ := fun m ↦
    Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) * Real.cos ⟪recipVec2D Lx Ly m, δ⟫
  have hs_gm : Summable gm := by
    have hs_exp := summable_exp_neg_mul_recipVec2D_norm hLx hLy (β := 1) one_pos
    have hs_dom := hs_exp.mul_left (Real.exp (t ^ 2))
    refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_)
    dsimp [gm]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc := Real.abs_cos_le_one ⟪recipVec2D Lx Ly m, δ⟫
    have hexp_le : Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) ≤
        Real.exp (t ^ 2) * Real.exp (-1 * ‖recipVec2D Lx Ly m‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq_nn : 0 ≤ (‖recipVec2D Lx Ly m‖ / (2 * t) - t) ^ 2 := sq_nonneg _
      have hexpand : (‖recipVec2D Lx Ly m‖ / (2 * t) - t) ^ 2 =
          ‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2) - ‖recipVec2D Lx Ly m‖ + t ^ 2 := by
        field_simp [ht.ne']; ring
      rw [neg_div, neg_one_mul]
      linarith
    calc
      Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) * |Real.cos ⟪recipVec2D Lx Ly m, δ⟫|
          ≤ Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) * 1 := by gcongr
      _ = Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * t ^ 2)) := mul_one _
      _ ≤ Real.exp (t ^ 2) * Real.exp (-1 * ‖recipVec2D Lx Ly m‖) := hexp_le
  have hsplit_m : (∑' m : ℤ × ℤ, gm m) = 1 + ∑' m : {m : ℤ × ℤ // m ≠ 0}, gm m.1 := by
    have h0 : gm 0 = 1 := by simp [gm]
    have hs_zero : Summable (fun m : ℤ × ℤ ↦ if m = 0 then gm 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
    have hs_ind : Summable (Set.indicator {m : ℤ × ℤ | m ≠ 0} gm) :=
      hs_gm.indicator {m : ℤ × ℤ | m ≠ 0}
    have hadd_fn : (fun m : ℤ × ℤ ↦ (if m = 0 then gm 0 else 0) +
        Set.indicator {m : ℤ × ℤ | m ≠ 0} gm m) = gm := by
      ext m; by_cases hm : m = 0 <;> simp [hm]
    have hsub : (∑' m : {m : ℤ × ℤ // m ≠ 0}, gm m.1) =
        ∑' m : ℤ × ℤ, Set.indicator {m : ℤ × ℤ | m ≠ 0} gm m :=
      tsum_subtype {m : ℤ × ℤ | m ≠ 0} gm
    rw [hsub, ← h0,
      show gm 0 = ∑' m : ℤ × ℤ, (if m = 0 then gm 0 else 0) from
        (tsum_ite_eq (0 : ℤ × ℤ) (fun _ : ℤ × ℤ ↦ gm 0)).symm,
      ← hs_zero.tsum_add hs_ind, hadd_fn]
  change (∑' n : ℤ × ℤ, Real.exp (-t ^ 2 * ‖δ + latticeShift2D Lx Ly n‖ ^ 2)) =
    π / (t ^ 2 * Lx * Ly) * Real.exp (-t ^ 2 * z0 ^ 2) * ∑' m : ℤ × ℤ, gm m at hre
  rw [hre, hsplit_m, mul_assoc, mul_add, mul_one, ← tsum_mul_left]
  refine congrArg ((π / (t ^ 2 * Lx * Ly)) * ·)
    (congrArg (Real.exp (-t ^ 2 * coordZ δ ^ 2) + ·) (tsum_congr fun m ↦ ?_))
  dsimp [gm, z0]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

private lemma summable_and_tsum_gaussian_screened {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    let W : ℤ × ℤ → ℝ := fun n ↦
      ∑ i, ∑ j, q i * q j *
        ((2 / √π) * ∫ t in Ioc 0 α, Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
    Summable W ∧
      (1 / 2 : ℝ) * (∑' n : ℤ × ℤ, W n) - (α / √π) * (∑ i, q i ^ 2) =
        ewald2DFourier Lx Ly α q r := by
  intro W
  let μ : Measure ℝ := volume.restrict (Ioc 0 α)
  let F : (ℤ × ℤ) → ℝ → ℝ := fun n t ↦
    ∑ i, ∑ j, q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2)
  have hfin_int_μ : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ → ℝ),
      (∀ i ∈ s, Integrable (g i) μ) →
        Integrable (fun t ↦ ∑ i ∈ s, g i t) μ ∧
          ∫ t, ∑ i ∈ s, g i t ∂μ = ∑ i ∈ s, ∫ t, g i t ∂μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        obtain ⟨hs_i, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        have ha_i := hg a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert ha]
        refine ⟨ha_i.add hs_i, ?_⟩
        have hadd := integral_add ha_i hs_i
        rw [hadd, hs_eq]
  have hint_ij : ∀ (n : ℤ × ℤ) (i j : Fin N), Integrable (fun t : ℝ ↦
      q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2)) μ :=
    fun n i j ↦ (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_int : ∀ n : ℤ × ℤ, Integrable (F n) μ := fun n ↦
    (hfin_int_μ Finset.univ
      (fun i t ↦ ∑ j, q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
      fun i _ ↦ (hfin_int_μ Finset.univ
        (fun j t ↦ q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
        fun j _ ↦ hint_ij n i j).1).1
  have hW_eq : ∀ n : ℤ × ℤ, W n = (2 / √π) * ∫ t, F n t ∂μ := by
    intro n
    dsimp [W, F, μ]
    rw [(hfin_int_μ Finset.univ
      (fun i t ↦ ∑ j, q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
      fun i _ ↦ (hfin_int_μ Finset.univ
        (fun j t ↦ q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
        fun j _ ↦ hint_ij n i j).1).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hfin_int_μ Finset.univ
      (fun j t ↦ q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
      fun j _ ↦ hint_ij n i j).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  let R0 : ℝ := 2 * (∑ i, ‖r i‖) + 1
  let Q : ℝ := ∑ i, |q i|
  have hmin : 0 < min Lx Ly := lt_min hLx hLy
  let K : ℕ := Nat.ceil (8 * R0 / min Lx Ly) + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hF_norm_sum : Summable (fun n : ℤ × ℤ ↦ ∫ t, ‖F n t‖ ∂μ) := by
    have htail_dom := (summable_inv_latticeShift2D_cube hLx hLy).mul_left
      (Q ^ 2 * R0 ^ 2 * 162 * √6 * π)
    have htail : Summable (fun n : ℤ × ℤ ↦
        if n ∈ box then (0 : ℝ) else ∫ t, ‖F n t‖ ∂μ) := by
      refine htail_dom.of_nonneg_of_le
        (fun n ↦ by
          by_cases hm : n ∈ box
          · simp only [hm, ↓reduceIte]; exact le_rfl
          · simp only [hm, ↓reduceIte]; exact integral_nonneg fun t ↦ norm_nonneg (F n t))
        fun n ↦ ?_
      by_cases hmem : n ∈ box
      · simp only [hmem, ↓reduceIte]
        exact mul_nonneg (by positivity)
          (by by_cases h0 : n = 0 <;> simp only [h0, ↓reduceIte] <;> positivity)
      · simp only [hmem, ↓reduceIte]
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hmem (by simp [box])
        have hout : (K : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
          by_contra hle_k
          push Not at hle_k
          apply hmem
          rw [Finset.mem_product]
          have h1 : |(n.1 : ℝ)| ≤ (K : ℝ) := by linarith [abs_nonneg (n.2 : ℝ)]
          have h2 : |(n.2 : ℝ)| ≤ (K : ℝ) := by linarith [abs_nonneg (n.1 : ℝ)]
          have hi1 : -(K : ℤ) ≤ n.1 ∧ n.1 ≤ (K : ℤ) := by exact_mod_cast abs_le.mp h1
          have hi2 : -(K : ℤ) ≤ n.2 ∧ n.2 ≤ (K : ℤ) := by exact_mod_cast abs_le.mp h2
          exact ⟨Finset.mem_Icc.mpr hi1, Finset.mem_Icc.mpr hi2⟩
        have hℓ_ge : 4 * R0 ≤ ‖latticeShift2D Lx Ly n‖ := by
          have hK_ge : 8 * R0 / min Lx Ly ≤ (K : ℝ) := by
            dsimp [K]; push_cast; linarith [Nat.le_ceil (8 * R0 / min Lx Ly)]
          have hmul : (min Lx Ly / 2) * (8 * R0 / min Lx Ly) ≤
              (min Lx Ly / 2) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|) :=
            mul_le_mul_of_nonneg_left (hK_ge.trans hout.le) (by positivity)
          have hsimp : (min Lx Ly / 2) * (8 * R0 / min Lx Ly) = 4 * R0 := by
            field_simp [hmin.ne']; ring
          linarith [norm_latticeShift2D_ge_sum_abs hLx hLy n]
        have hℓ_pos : 0 < ‖latticeShift2D Lx Ly n‖ := by
          have : 0 < R0 := by
            have : 0 ≤ ∑ i, ‖r i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            dsimp [R0]; linarith
          linarith
        let c0 : ℝ := ‖latticeShift2D Lx Ly n‖ / √6
        have hc0 : 0 < c0 := by dsimp [c0]; positivity
        have hdom_int : Integrable (fun t : ℝ ↦
            Q ^ 2 * R0 ^ 2 * (162 / ‖latticeShift2D Lx Ly n‖ ^ 2) *
              (1 + (c0 * t) ^ 2)⁻¹) volume :=
          (integrable_inv_one_add_sq.comp_mul_left' hc0.ne').const_mul _
        have hwhole : ∫ t : ℝ, Q ^ 2 * R0 ^ 2 * (162 / ‖latticeShift2D Lx Ly n‖ ^ 2) *
            (1 + (c0 * t) ^ 2)⁻¹ =
            (Q ^ 2 * R0 ^ 2 * 162 * √6 * π) * (1 / ‖latticeShift2D Lx Ly n‖ ^ 3) := by
          rw [integral_const_mul,
            Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) c0,
            integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr hc0)]
          dsimp [c0]
          field_simp [hℓ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
        simp only [hn0, ↓reduceIte]
        rw [← hwhole]
        calc
          ∫ t, ‖F n t‖ ∂μ
              ≤ ∫ t, Q ^ 2 * R0 ^ 2 * (162 / ‖latticeShift2D Lx Ly n‖ ^ 2) *
                  (1 + (c0 * t) ^ 2)⁻¹ ∂μ := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (hdom_int.mono_measure Measure.restrict_le_self)
                  (Eventually.of_forall fun t ↦ ?_)
                simpa [Real.norm_eq_abs, F, Q, R0, c0] using
                  charge_neutral_quadrupole_bound hq r hℓ_ge t
          _ ≤ ∫ t : ℝ, Q ^ 2 * R0 ^ 2 * (162 / ‖latticeShift2D Lx Ly n‖ ^ 2) *
                (1 + (c0 * t) ^ 2)⁻¹ :=
              setIntegral_le_integral hdom_int
                (Eventually.of_forall fun _ ↦ by positivity)
    have hfin : Summable (fun n : ℤ × ℤ ↦ if n ∈ box then ∫ t, ‖F n t‖ ∂μ else 0) :=
      summable_of_ne_finset_zero (s := box) fun n hn ↦ by simp [hn]
    exact (hfin.add htail).congr fun n ↦ by by_cases hm : n ∈ box <;> simp [hm]
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have hW_sum : Summable W :=
    (hhasSum.summable.mul_left (2 / √π)).congr fun n ↦ (hW_eq n).symm
  refine ⟨hW_sum, ?_⟩
  have hW_tsum : (∑' n : ℤ × ℤ, W n) = (2 / √π) * ∫ t, (∑' n : ℤ × ℤ, F n t) ∂μ := by
    rw [tsum_congr hW_eq, tsum_mul_left, hhasSum.tsum_eq]
  rw [hW_tsum]
  have hq0 : ∑ i, q i = 0 := isChargeNeutral_iff q |>.mp hq
  have hF_tsum : ∀ t ∈ Ioc 0 α,
      (∑' n : ℤ × ℤ, F n t) =
        (π / (Lx * Ly)) *
          ((∑ i, ∑ j, q i * q j *
              ((Real.exp (-t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / t ^ 2)) +
            ∑ i, ∑ j, q i * q j *
              ∑' m : {m : ℤ × ℤ // m ≠ 0},
                (1 / t ^ 2) *
                  Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
                    t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
                  Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hs_ij : ∀ i j : Fin N,
        Summable (fun n : ℤ × ℤ ↦
          q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2)) := by
      intro i j
      let c : ℝ := t ^ 2 * (min Lx Ly / 2)
      have hc : 0 < c := by dsimp [c]; positivity
      have hs1 := summable_int_exp_neg_abs hc
      have hdom := (hs1.mul_of_nonneg hs1
        (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left
        (|q i| * |q j| * Real.exp (t ^ 2 * (‖r i - r j‖ + 1) ^ 2))
      refine Summable.of_abs (hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlb := norm_latticeShift2D_ge_sum_abs hLx hLy n
      have htri :
          ‖latticeShift2D Lx Ly n‖ - ‖r i - r j‖ ≤ ‖r i - r j + latticeShift2D Lx Ly n‖ := by
        have h := norm_sub_norm_le (latticeShift2D Lx Ly n) (-(r i - r j))
        rw [sub_neg_eq_add, add_comm, norm_neg] at h; exact h
      have hexp_n : Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2) ≤
          Real.exp (t ^ 2 * (‖r i - r j‖ + 1) ^ 2) *
            (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_mul, neg_mul]
        rcases le_or_gt ‖latticeShift2D Lx Ly n‖ (‖r i - r j‖ + 1) with hle | hgt
        · have hcm : c * |(n.1 : ℝ)| + c * |(n.2 : ℝ)| ≤ t ^ 2 * (‖r i - r j‖ + 1) := by
            have hm := mul_le_mul_of_nonneg_left hlb (sq_nonneg t)
            dsimp [c] at hm ⊢; nlinarith
          have h1_sq : t ^ 2 * (‖r i - r j‖ + 1) ≤ t ^ 2 * (‖r i - r j‖ + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (r i - r j)]) (sq_nonneg t)
          have hnn : 0 ≤ t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2 := by positivity
          linarith
        · have h1 : 1 ≤ ‖latticeShift2D Lx Ly n‖ - ‖r i - r j‖ := by linarith
          have hsq1 : ‖latticeShift2D Lx Ly n‖ - ‖r i - r j‖ ≤
              (‖latticeShift2D Lx Ly n‖ - ‖r i - r j‖) ^ 2 := by nlinarith
          have hsq2 : (‖latticeShift2D Lx Ly n‖ - ‖r i - r j‖) ^ 2 ≤
              ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith) htri 2
          have hm : c * |(n.1 : ℝ)| + c * |(n.2 : ℝ)| ≤ t ^ 2 * ‖latticeShift2D Lx Ly n‖ := by
            have hm0 := mul_le_mul_of_nonneg_left hlb (sq_nonneg t)
            dsimp [c] at hm0 ⊢; linarith
          have hmul_sq := mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (sq_nonneg t)
          have hri_sq : t ^ 2 * ‖r i - r j‖ ≤ t ^ 2 * (‖r i - r j‖ + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (r i - r j)]) (sq_nonneg t)
          linarith
      calc
        |q i| * |q j| * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2)
            ≤ |q i| * |q j| *
                (Real.exp (t ^ 2 * (‖r i - r j‖ + 1) ^ 2) *
                  (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hexp_n (by positivity)
        _ = (|q i| * |q j| * Real.exp (t ^ 2 * (‖r i - r j‖ + 1) ^ 2)) *
              (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) := by ring
    have htsum_fin : ∀ (s : Finset (Fin N)) (g : Fin N → ℤ × ℤ → ℝ),
        (∀ a ∈ s, Summable (g a)) →
          Summable (fun n ↦ ∑ a ∈ s, g a n) ∧ (∑' n, ∑ a ∈ s, g a n) = ∑ a ∈ s, ∑' n, g a n := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          obtain ⟨hs_s, hs_eq⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
          have ha_s := hg a (Finset.mem_insert_self a s)
          simp_rw [Finset.sum_insert ha]
          exact ⟨ha_s.add hs_s, by rw [ha_s.tsum_add hs_s, hs_eq]⟩
    have hswap_ij : (∑' n : ℤ × ℤ, F n t) =
        ∑ i, ∑ j, q i * q j *
          ∑' n : ℤ × ℤ, Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2) := by
      dsimp [F]
      rw [(htsum_fin Finset.univ
        (fun i n ↦ ∑ j, q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
        fun i _ ↦ (htsum_fin Finset.univ
          (fun j n ↦ q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
          fun j _ ↦ hs_ij i j).1).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(htsum_fin Finset.univ
        (fun j n ↦ q i * q j * Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2))
        fun j _ ↦ hs_ij i j).2]
      refine Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
    rw [hswap_ij]
    simp_rw [gaussian_theta_2D_real ht_pos hLx hLy, coordZ_sub]
    have hzero_one : ∑ i, ∑ j, q i * q j * ((1 : ℝ) / t ^ 2) = 0 :=
      sum_mul_sum_const_eq_zero hq ((1 : ℝ) / t ^ 2)
    have hlhs_ij : ∀ i j : Fin N,
        q i * q j *
          ((π / (t ^ 2 * Lx * Ly)) *
            (Real.exp (-t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) +
              ∑' m : {m : ℤ × ℤ // m ≠ 0},
                Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
                  t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
                Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫)) =
        (π / (Lx * Ly)) *
          (q i * q j * ((Real.exp (-t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / t ^ 2) +
            q i * q j * ((1 : ℝ) / t ^ 2) +
            q i * q j *
              ∑' m : {m : ℤ × ℤ // m ≠ 0},
                (1 / t ^ 2) *
                  Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
                    t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
                  Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) := by
      intro i j
      have hts : (∑' m : {m : ℤ × ℤ // m ≠ 0},
            (1 / t ^ 2) *
              Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
                t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
              Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) =
          (1 / t ^ 2) * ∑' m : {m : ℤ × ℤ // m ≠ 0},
            Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
              t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
            Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫ := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by ring
      rw [hts]
      ring
    simp_rw [hlhs_ij, ← Finset.mul_sum, Finset.sum_add_distrib, hzero_one, add_zero]
  have hint_z0 : ∀ i j : Fin N, Integrable (fun t : ℝ ↦ q i * q j *
      ((Real.exp (-t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / t ^ 2)) μ := by
    intro i j
    let z := coordZ (r i) - coordZ (r j)
    have hcont : ContinuousOn (fun t : ℝ ↦ q i * q j *
        ((Real.exp (-t ^ 2 * z ^ 2) - 1) / t ^ 2)) (Ioc 0 α) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ pow_ne_zero 2 ht.1.ne')
    refine (integrableOn_const (C := |q i| * |q j| * z ^ 2)
      (hs := by simp [Real.volume_Ioc])).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun t ↦ ?_)
    change |q i * q j * ((Real.exp (-t ^ 2 * z ^ 2) - 1) / t ^ 2)| ≤ |q i| * |q j| * z ^ 2
    rw [abs_mul, abs_mul]
    by_cases ht : t = 0
    · subst ht
      simp only [zero_pow two_ne_zero, div_zero, mul_zero, abs_zero]
      positivity
    · have h1 : 1 - t ^ 2 * z ^ 2 ≤ Real.exp (-t ^ 2 * z ^ 2) := by
        linarith [Real.add_one_le_exp (-t ^ 2 * z ^ 2)]
      have h2 : Real.exp (-t ^ 2 * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hdiv : |(Real.exp (-t ^ 2 * z ^ 2) - 1) / t ^ 2| ≤ z ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_ne_zero ht), abs_of_nonpos (by linarith)]
        exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hmode_tsum_int : ∀ i j : Fin N,
      Integrable (fun t : ℝ ↦ ∑' m : {m : ℤ × ℤ // m ≠ 0},
        (1 / t ^ 2) *
          Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
            t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
          Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) μ ∧
      (∫ t, (∑' m : {m : ℤ × ℤ // m ≠ 0},
        (1 / t ^ 2) *
          Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
            t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
          Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) ∂μ) =
        ∑' m : {m : ℤ × ℤ // m ≠ 0},
          (√π / (2 * ‖recipVec2D Lx Ly m.1‖)) *
            ewald2DKernelG α ‖recipVec2D Lx Ly m.1‖ (coordZ (r i) - coordZ (r j)) *
            Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫ := by
    intro i j
    let z := coordZ (r i) - coordZ (r j)
    let δ := r i - r j
    let Gm : {m : ℤ × ℤ // m ≠ 0} → ℝ → ℝ := fun m t ↦
      (1 / t ^ 2) * Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) *
        Real.cos ⟪recipVec2D Lx Ly m.1, δ⟫
    have hpos_cont : ∀ m : {m : ℤ × ℤ // m ≠ 0}, ContinuousOn (fun t : ℝ ↦
        (1 / t ^ 2) * Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2))
        (Ioc 0 α) := fun m ↦
      ContinuousOn.mul
        (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ pow_ne_zero 2 ht.1.ne')
        (Real.continuous_exp.comp_continuousOn
          (ContinuousOn.sub
            (ContinuousOn.div continuousOn_const
              (continuousOn_const.mul (continuous_pow 2).continuousOn) fun t ht ↦
                mul_ne_zero (by norm_num) (pow_ne_zero 2 ht.1.ne'))
            ((continuous_pow 2).continuousOn.mul continuousOn_const)))
    have hGm_int : ∀ m : {m : ℤ × ℤ // m ≠ 0}, Integrable (Gm m) μ := by
      intro m
      have hm_pos : 0 < ‖recipVec2D Lx Ly m.1‖ := recipVec2D_norm_pos hLx hLy m.2
      have hm_cont : ContinuousOn (Gm m) (Ioc 0 α) :=
        (hpos_cont m).mul continuousOn_const
      refine (integrableOn_const (C := 4 / ‖recipVec2D Lx Ly m.1‖ ^ 2)
        (hs := by simp [Real.volume_Ioc])).mono'
        (hm_cont.aestronglyMeasurable measurableSet_Ioc)
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Gm]
      rw [Real.norm_eq_abs]
      by_cases ht : t = 0
      · subst ht
        simp only [zero_pow two_ne_zero, div_zero, zero_mul, abs_zero]
        positivity
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / t ^ 2),
          abs_of_pos (Real.exp_pos _)]
        have hc := Real.abs_cos_le_one ⟪recipVec2D Lx Ly m.1, δ⟫
        have h1 : Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) ≤
            (‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))⁻¹ := by
          have he1 : Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) ≤
              Real.exp (-(‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))) := by
            apply Real.exp_le_exp.mpr
            have hrew : -‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2 =
                -(‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2)) - t ^ 2 * z ^ 2 := by ring
            nlinarith [sq_nonneg (t * z)]
          rw [Real.exp_neg] at he1
          exact he1.trans (inv_anti₀ (by positivity)
            (by linarith [Real.add_one_le_exp (‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))]))
        calc
          1 / t ^ 2 * Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) *
              |Real.cos ⟪recipVec2D Lx Ly m.1, δ⟫|
              ≤ 1 / t ^ 2 * (‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))⁻¹ * 1 := by gcongr
          _ = 4 / ‖recipVec2D Lx Ly m.1‖ ^ 2 := by field_simp [ht, hm_pos.ne']
    have hGm_norm_sum : Summable (fun m : {m : ℤ × ℤ // m ≠ 0} ↦ ∫ t, ‖Gm m t‖ ∂μ) := by
      have hs_g := (summable_ewald2DKernelG_modes hLx hLy hα z).mul_left (√π / 2)
      refine hs_g.of_nonneg_of_le
        (fun m ↦ integral_nonneg fun t ↦ norm_nonneg (Gm m t)) fun m ↦ ?_
      have hm_pos : 0 < ‖recipVec2D Lx Ly m.1‖ := recipVec2D_norm_pos hLx hLy m.2
      have hpos_int : Integrable (fun t : ℝ ↦
          (1 / t ^ 2) * Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2))
          μ := by
        refine (integrableOn_const (C := 4 / ‖recipVec2D Lx Ly m.1‖ ^ 2)
          (hs := by simp [Real.volume_Ioc])).mono'
          ((hpos_cont m).aestronglyMeasurable measurableSet_Ioc)
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs]
        by_cases ht : t = 0
        · subst ht
          simp only [zero_pow two_ne_zero, div_zero, zero_mul, abs_zero]
          positivity
        · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / t ^ 2), abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) ≤
              (‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))⁻¹ := by
            have he0 : Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) ≤
                Real.exp (-(‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))) := by
              apply Real.exp_le_exp.mpr
              have hrew : -‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2 =
                  -(‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2)) - t ^ 2 * z ^ 2 := by ring
              nlinarith [sq_nonneg (t * z)]
            rw [Real.exp_neg] at he0
            exact he0.trans (inv_anti₀ (by positivity)
              (by linarith [Real.add_one_le_exp (‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))]))
          calc
            1 / t ^ 2 * Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2)
                ≤ 1 / t ^ 2 * (‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2))⁻¹ :=
                  mul_le_mul_of_nonneg_left he1 (by positivity)
            _ = 4 / ‖recipVec2D Lx Ly m.1‖ ^ 2 := by field_simp [ht, hm_pos.ne']
      calc
        ∫ t, ‖Gm m t‖ ∂μ
            ≤ ∫ t, (1 / t ^ 2) *
                Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                hpos_int (Eventually.of_forall fun t ↦ ?_)
              dsimp only [Gm]
              rw [Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (by positivity : 0 ≤ 1 / t ^ 2), abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        _ = (√π / 2) * (ewald2DKernelG α ‖recipVec2D Lx Ly m.1‖ z / ‖recipVec2D Lx Ly m.1‖) := by
              dsimp [μ]
              rw [integral_Ioc_nonzero_mode_gaussian hα hm_pos z]
              ring
    have htsum_eq := (integral_tsum_of_summable_integral_norm hGm_int hGm_norm_sum).symm
    have hsum_int : Integrable (fun t ↦ ∑' m, Gm m t) μ := by
      have hmeas : AEStronglyMeasurable (fun t ↦ ∑' m, Gm m t) μ :=
        (AEMeasurable.tsum fun m ↦ (hGm_int m).1.aemeasurable).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      have hle_lint : (∫⁻ t, ‖∑' m, Gm m t‖ₑ ∂μ) ≤ ∑' m, ∫⁻ t, ‖Gm m t‖ₑ ∂μ := by
        calc
          (∫⁻ t, ‖∑' m, Gm m t‖ₑ ∂μ)
              ≤ ∫⁻ t, ∑' m, ‖Gm m t‖ₑ ∂μ :=
                lintegral_mono fun t ↦ eNorm_tsum_le_tsum_eNorm
          _ = ∑' m, ∫⁻ t, ‖Gm m t‖ₑ ∂μ :=
                lintegral_tsum fun m ↦ (hGm_int m).1.eNorm
      refine lt_of_le_of_lt hle_lint ?_
      have heq_m : ∀ m, ∫⁻ t, ‖Gm m t‖ₑ ∂μ = ENNReal.ofReal (∫ t, ‖Gm m t‖ ∂μ) := fun m ↦ by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hGm_int m)]
      simp_rw [heq_m]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hGm_norm_sum]
      exact ENNReal.ofReal_lt_top
    refine ⟨hsum_int, ?_⟩
    rw [htsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hm_pos : 0 < ‖recipVec2D Lx Ly m.1‖ := recipVec2D_norm_pos hLx hLy m.2
    dsimp [Gm, μ]
    rw [integral_mul_const, integral_Ioc_nonzero_mode_gaussian hα hm_pos z]
  have hint_total : ∫ t, (∑' n : ℤ × ℤ, F n t) ∂μ =
      (π / (Lx * Ly)) *
        ((∑ i, ∑ j, q i * q j *
            (-((Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / α +
              √π * (coordZ (r i) - coordZ (r j)) *
                TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j)))))) +
          ∑ i, ∑ j, q i * q j *
            ∑' m : {m : ℤ × ℤ // m ≠ 0},
              (√π / (2 * ‖recipVec2D Lx Ly m.1‖)) *
                ewald2DKernelG α ‖recipVec2D Lx Ly m.1‖ (coordZ (r i) - coordZ (r j)) *
                Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) := by
    have hcongr : ∫ t, (∑' n : ℤ × ℤ, F n t) ∂μ =
        ∫ t, (π / (Lx * Ly)) *
          ((∑ i, ∑ j, q i * q j *
              ((Real.exp (-t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / t ^ 2)) +
            ∑ i, ∑ j, q i * q j *
              ∑' m : {m : ℤ × ℤ // m ≠ 0},
                (1 / t ^ 2) *
                  Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
                    t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
                  Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc hF_tsum
    rw [hcongr, integral_const_mul]
    congr 1
    let g1_ij : Fin N → Fin N → ℝ → ℝ := fun i j t ↦ q i * q j *
      ((Real.exp (-t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / t ^ 2)
    let g2_ij : Fin N → Fin N → ℝ → ℝ := fun i j t ↦ q i * q j *
      ∑' m : {m : ℤ × ℤ // m ≠ 0},
        (1 / t ^ 2) *
          Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * t ^ 2) -
            t ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) *
          Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫
    have hi1 := hfin_int_μ Finset.univ (fun i t ↦ ∑ j, g1_ij i j t)
      fun i _ ↦ (hfin_int_μ Finset.univ (g1_ij i) fun j _ ↦ hint_z0 i j).1
    have hi2 := hfin_int_μ Finset.univ (fun i t ↦ ∑ j, g2_ij i j t)
      fun i _ ↦ (hfin_int_μ Finset.univ (g2_ij i) fun j _ ↦
        (hmode_tsum_int i j).1.const_mul (q i * q j)).1
    change ∫ t, ((∑ i, ∑ j, g1_ij i j t) + ∑ i, ∑ j, g2_ij i j t) ∂μ = _
    rw [integral_add hi1.1 hi2.1, hi1.2, hi2.2]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hfin_int_μ Finset.univ (g1_ij i) fun j _ ↦ hint_z0 i j).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g1_ij, μ]
      rw [integral_const_mul, integral_Ioc_zero_mode_gaussian hα]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hfin_int_μ Finset.univ (g2_ij i) fun j _ ↦
        (hmode_tsum_int i j).1.const_mul (q i * q j)).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g2_ij]
      rw [integral_const_mul, (hmode_tsum_int i j).2]
  rw [hint_total, ewald2DFourier_def, ewald2DZeroMode_def]
  have hzero_inv_α : ∑ i, ∑ j, q i * q j * (1 / α) = 0 :=
    sum_mul_sum_const_eq_zero hq (1 / α)
  have hz0_simplify : (∑ i, ∑ j, q i * q j *
      (-((Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / α +
        √π * (coordZ (r i) - coordZ (r j)) *
          TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j)))))) =
      -√π * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r j)) *
            TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2)) := by
    have hpic : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hsplit : ∀ i j : Fin N,
        q i * q j *
          (-((Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2) - 1) / α +
            √π * (coordZ (r i) - coordZ (r j)) *
              TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))))) =
        q i * q j * (1 / α) +
          (-√π) * (q i * q j *
            ((coordZ (r i) - coordZ (r j)) *
                TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
              1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))) := by
      intro i j; field_simp [hα.ne', hpic]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, hzero_inv_α, zero_add, ← Finset.mul_sum]
  rw [hz0_simplify]
  have hpic : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hmode_reord : ∀ i j : Fin N,
      (∑' m : {m : ℤ × ℤ // m ≠ 0},
        (√π / (2 * ‖recipVec2D Lx Ly m.1‖)) *
          ewald2DKernelG α ‖recipVec2D Lx Ly m.1‖ (coordZ (r i) - coordZ (r j)) *
          Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) =
      (√π / 2) * ∑' m : {m : ℤ × ℤ // m ≠ 0},
        Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫ / ‖recipVec2D Lx Ly m.1‖ *
          ewald2DKernelG α ‖recipVec2D Lx Ly m.1‖ (coordZ (r i) - coordZ (r j)) := by
    intro i j
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ by ring
  have hmode_sum : (∑ i, ∑ j, q i * q j *
      ∑' m : {m : ℤ × ℤ // m ≠ 0},
        (√π / (2 * ‖recipVec2D Lx Ly m.1‖)) *
          ewald2DKernelG α ‖recipVec2D Lx Ly m.1‖ (coordZ (r i) - coordZ (r j)) *
          Real.cos ⟪recipVec2D Lx Ly m.1, r i - r j⟫) =
      (√π / 2) * ∑ i, ∑ j, q i * q j *
        ∑' m : {m : ℤ × ℤ // m ≠ 0},
          let h := recipVec2D Lx Ly m.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmode_reord]
    dsimp only
    ring
  rw [hmode_sum]
  generalize (∑ i, ∑ j, q i * q j *
    ∑' m : {m : ℤ × ℤ // m ≠ 0},
      let h := recipVec2D Lx Ly m.1
      Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
        ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) = S_modes
  generalize (∑ i, ∑ j, q i * q j *
    ((coordZ (r i) - coordZ (r j)) *
        TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
      1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))) = S_zero
  generalize (∑ i, q i ^ 2) = S_sq
  field_simp [hLx.ne', hLy.ne', hpic]
  ring

/-! ### 3. Main convergence and Ewald2D decomposition theorems -/

/-- Under total charge neutrality $\sum_i q_i = 0$, the quasi-2D Coulomb cell series
`coulombCellTermQ2D` is absolutely summable (`new.tex:286`). -/
theorem summable_coulombCellTermQ2D {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Summable (coulombCellTermQ2D Lx Ly q r) := by
  have hs_real := summable_ewald2DRealCellTerm hLx hLy one_pos q r
  have hs_W := (summable_and_tsum_gaussian_screened hLx hLy one_pos hq r).1
  let R0 : ℝ := 2 * (∑ i, ‖r i‖) + 1
  have hmin : 0 < min Lx Ly := lt_min hLx hLy
  let K : ℕ := Nat.ceil (4 * R0 / min Lx Ly) + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  refine (hs_real.add hs_W).congr_cofinite ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨(↑box : Set (ℤ × ℤ))ᶜ, box.finite_toSet.compl_mem_cofinite, fun n hn ↦ ?_⟩
  have hmem : n ∉ box := hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hmem (by simp [box])
  have hout : (K : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
    by_contra hle_k
    push Not at hle_k
    apply hmem
    rw [Finset.mem_product]
    have h1 : |(n.1 : ℝ)| ≤ (K : ℝ) := by linarith [abs_nonneg (n.2 : ℝ)]
    have h2 : |(n.2 : ℝ)| ≤ (K : ℝ) := by linarith [abs_nonneg (n.1 : ℝ)]
    have hi1 : -(K : ℤ) ≤ n.1 ∧ n.1 ≤ (K : ℤ) := by exact_mod_cast abs_le.mp h1
    have hi2 : -(K : ℤ) ≤ n.2 ∧ n.2 ≤ (K : ℤ) := by exact_mod_cast abs_le.mp h2
    exact ⟨Finset.mem_Icc.mpr hi1, Finset.mem_Icc.mpr hi2⟩
  have hℓ_ge : 2 * R0 ≤ ‖latticeShift2D Lx Ly n‖ := by
    have hK_ge : 4 * R0 / min Lx Ly ≤ (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Nat.le_ceil (4 * R0 / min Lx Ly)]
    have hmul :=
      mul_le_mul_of_nonneg_left (hK_ge.trans hout.le) (by positivity : 0 ≤ min Lx Ly / 2)
    have hsimp : (min Lx Ly / 2) * (4 * R0 / min Lx Ly) = 2 * R0 := by
      field_simp [hmin.ne']; ring
    linarith [norm_latticeShift2D_ge_sum_abs hLx hLy n]
  dsimp [Pi.add_apply]
  rw [coulombCellTermQ2D_def, ewald2DRealCellTerm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : ¬(i = j ∧ n = 0) := fun h ↦ hn0 h.2
  simp only [hij, ↓reduceIte]
  have hri : ‖r i - r j‖ ≤ R0 := by
    have hi : ‖r i‖ ≤ ∑ m, ‖r m‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hj : ‖r j‖ ≤ ∑ m, ‖r m‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    dsimp [R0]; linarith [norm_sub_le (r i) (r j)]
  have hd_pos : 0 < ‖r i - r j + latticeShift2D Lx Ly n‖ := by
    have htri := norm_sub_norm_le (latticeShift2D Lx Ly n) (-(r i - r j))
    rw [sub_neg_eq_add, add_comm, norm_neg] at htri
    have hR0_pos : 0 < R0 := by
      have : 0 ≤ ∑ m, ‖r m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [R0]; linarith
    linarith
  rw [← erf_div_eq_integral_Ioc one_pos hd_pos.ne']
  have hsplit := ewald_kernel_split 1 hd_pos.ne'
  linear_combination -(q i * q j) * hsplit

/-- Exact Parry--Hu Ewald2D energy decomposition (`new.tex:264--285`, Eqs. 2.5--2.9):
for a charge-neutral quasi-2D Coulomb system with pairwise distinct particle positions modulo 2D
periodic shifts and any splitting parameter $\alpha > 0$,
$U = U_{\mathrm{real}} + U_{\mathrm{Fourier}}$. -/
theorem coulombEnergyQ2D_eq_ewald2D {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : PairwiseDistinctMod2D Lx Ly r) :
    coulombEnergyQ2D Lx Ly q r =
      ewald2DReal Lx Ly α q r + ewald2DFourier Lx Ly α q r := by
  obtain ⟨hs_W, hW_val⟩ := summable_and_tsum_gaussian_screened hLx hLy hα hq r
  dsimp only at hW_val
  have hr' := (pairwiseDistinctMod2D_iff Lx Ly r).mp hr
  have hs_real := summable_ewald2DRealCellTerm hLx hLy hα q r
  let selfTerm : ℤ × ℤ → ℝ := fun n ↦
    if n = 0 then (2 * α / √π) * ∑ i, q i ^ 2 else 0
  have hs_self : Summable selfTerm :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp at hn
      dsimp [selfTerm]
      simp [hn]
  have hcell_eq : ∀ n : ℤ × ℤ,
      coulombCellTermQ2D Lx Ly q r n + selfTerm n =
        ewald2DRealCellTerm Lx Ly α q r n +
          ∑ i, ∑ j, q i * q j *
            ((2 / √π) * ∫ t in Ioc 0 α,
              Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2)) := by
    intro n
    dsimp [selfTerm]
    rw [coulombCellTermQ2D_def, ewald2DRealCellTerm_def]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte]
      have hdiag : (∑ i, q i ^ 2) = ∑ i, ∑ j, if i = j then q i * q j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_eq]
        simp [sq]
      rw [hdiag, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ↓reduceIte, sub_self, latticeShift2D_zero, add_zero, norm_zero,
          zero_pow two_ne_zero, mul_zero, Real.exp_zero, zero_add]
        have hint_const : ∫ _ in Ioc 0 α, (1 : ℝ) = α := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hα.le]
        rw [hint_const]
        ring
      · simp only [hij, false_and, ↓reduceIte, mul_zero, add_zero]
        have hd_ne : ‖r i - r j + latticeShift2D Lx Ly 0‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (hr' i j 0 (by simp [hij]))
        rw [← erf_div_eq_integral_Ioc hα hd_ne]
        have hsplit := ewald_kernel_split α hd_ne
        linear_combination (q i * q j) * hsplit
    · simp only [hn0, and_false, ↓reduceIte, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : ¬(i = j ∧ n = 0) := fun h ↦ hn0 h.2
      have hd_ne : ‖r i - r j + latticeShift2D Lx Ly n‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hr' i j n hij)
      rw [← erf_div_eq_integral_Ioc hα hd_ne]
      have hsplit := ewald_kernel_split α hd_ne
      linear_combination (q i * q j) * hsplit
  have hs_coul := summable_coulombCellTermQ2D hLx hLy hq r
  have htsum_eq : (∑' n : ℤ × ℤ, coulombCellTermQ2D Lx Ly q r n) + (∑' n : ℤ × ℤ, selfTerm n) =
      (∑' n : ℤ × ℤ, ewald2DRealCellTerm Lx Ly α q r n) +
        ∑' n : ℤ × ℤ, ∑ i, ∑ j, q i * q j *
          ((2 / √π) * ∫ t in Ioc 0 α,
            Real.exp (-t ^ 2 * ‖r i - r j + latticeShift2D Lx Ly n‖ ^ 2)) := by
    rw [← hs_coul.tsum_add hs_self, ← hs_real.tsum_add hs_W]
    exact tsum_congr hcell_eq
  have hself_val : ∑' n : ℤ × ℤ, selfTerm n = (2 * α / √π) * ∑ i, q i ^ 2 :=
    tsum_ite_eq 0 _
  have hself_rew : (2 * α / √π) * ∑ i, q i ^ 2 = 2 * ((α / √π) * ∑ i, q i ^ 2) := by ring
  rw [hself_val, hself_rew] at htsum_eq
  rw [coulombEnergyQ2D_def, ewald2DReal_def, ← hW_val]
  linarith

end Papers.arxiv_2405_06333

end

end

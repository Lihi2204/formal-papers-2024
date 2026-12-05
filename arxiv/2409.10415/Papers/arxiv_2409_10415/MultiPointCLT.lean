module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2409_10415.MultiPointHeight
public import Papers.arxiv_2409_10415.MultiPointMatrixScale
public import Papers.arxiv_2409_10415.RateFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2409_10415.QPochhammerAsymptotics

/-!
# Multi-Point Local Central Limit Theorem for the Mallows Measure

This module formalizes Section 4.4 of Alexey Bufetov and Kailun Chen, *Local central limit theorem
for Mallows measure* (`arXiv:2409.10415v1`): the perturbed single-point local central limit theorem
(Lemma 4.15 `\label{lem:K-gamma}`) together with its block-scale
generalization, the multi-point covariance matrix `multiPointCovMatrix` and strict monotonicity of
`heightLimit` in its second spatial coordinate, the multi-point local central limit theorem
(Theorem 4.16 `\label{th:CLT-multi}`), a probability-limit counterexample refuting the sign-flipped
literal covariance matrix at a genuine positive-determinant point, and an intended-domain
three-point non-vacuity check.

## Main declarations

* `Papers.arxiv_2409_10415.tendsto_scaled_perturbed_heightFun`: general block-scale local central
  limit theorem for the height function on a block of size $M_N = \theta N + O(1)$ under
  $q_N = 1 - \beta / N$ with $O(\sqrt{N})$ threshold perturbation.
* `Papers.arxiv_2409_10415.tendsto_perturbed_local_clt`: Lemma 4.15, the perturbed single-point
  local central limit theorem.
* `Papers.arxiv_2409_10415.multiPointCovMatrix`, `multiPointCovMatrix_def`,
  `multiPointCovMatrix_apply`, `multiPointCovMatrix_diag`, `multiPointCovMatrix_isSymm`,
  `det_multiPointCovMatrix_pos`: multi-point covariance matrix and its positive-definiteness API.
* `Papers.arxiv_2409_10415.strictMonoOn_heightLimit_right`: strict monotonicity of
  $y \mapsto h_\beta(x, y)$ on $(0, 1)$.
* `Papers.arxiv_2409_10415.tendsto_multiPoint_local_clt`: Theorem 4.16,
  the multi-point local central limit theorem for Mallows permutations.
* `Papers.arxiv_2409_10415.paper_flipped_multiPoint_clt_limit_ne`: probability-limit
  counterexample showing that even where the sign-flipped literal off-diagonal formula has strictly
  positive radicand and strictly positive $2 \times 2$ determinant, the resulting scaled
  probability limit at $\alpha = 0$ is strictly greater than $1 = e^0$.
* `Papers.arxiv_2409_10415.multiPoint_clt_nonvacuous_three`: three-point joint hypothesis,
  determinant, quadratic-form, and convergence check on $(0, 1)^3$.

## Source correspondence

* Section 4.4, Lemma 4.15:
  `tendsto_scaled_perturbed_heightFun`, `tendsto_perturbed_local_clt`.
* Section 4.4, Theorem 4.16:
  `multiPointCovMatrix`, `strictMonoOn_heightLimit_right`, `tendsto_multiPoint_local_clt`.

## Formalization Notes

In `arXiv:2409.10415v1`, Section 4.4, the displayed off-diagonal entry of $C_{y_1,\dots,y_r}$ omits
the $y_j$-dependent factor $w_\beta(y_j)^{-1}$ under the square root and reverses the numerator
sign. Even after reversing the numerator sign and choosing $(y_1, y_2) = (1/4, 1/2)$ at
$\beta = 1$, $x = 1/2$ so that both the radicand and the $2 \times 2$ determinant are strictly
positive (avoiding any square-root totalization), the scaled joint probability at $\alpha = 0$
converges to $\sqrt{(1 - w_1(1/4)) / (1 - w_1(1/4) / w_1(1/2))} > 1 = e^0$
(`paper_flipped_multiPoint_clt_limit_ne`). Defining `multiPointCovMatrix` via `scaledMinMatrix`
with profile $w_\beta(y)$ yields the exact positive-definite covariance matrix matching the Markov
factorization in the proof (`tendsto_multiPoint_local_clt`).
-/

public section

namespace Papers.arxiv_2409_10415

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology

/-! ### Block-Scale Perturbed One-Point Asymptotics and Perturbed Local CLT -/

section PerturbedOnePointCLT

private lemma tendsto_inv_sqrt_nat :
    Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg N)]

private lemma tendsto_zero_of_eventually_abs_le {f g : ℕ → ℝ}
    (h : ∀ᶠ N : ℕ in atTop, |f N| ≤ g N) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hg

private lemma eventually_le_of_perturbed_lt {a b c d B₁ B₂ : ℝ} (hac : a < c)
    {u v : ℕ → ℕ}
    (hu : ∀ᶠ N : ℕ in atTop, |(u N : ℝ) - (a * N + b * Real.sqrt N)| ≤ B₁)
    (hv : ∀ᶠ N : ℕ in atTop, |(v N : ℝ) - (c * N + d * Real.sqrt N)| ≤ B₂) :
    ∀ᶠ N : ℕ in atTop, u N ≤ v N := by
  have hrem : Tendsto (fun N : ℕ ↦ (|b - d| + |B₁| + |B₂|) * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (|b - d| + |B₁| + |B₂|)
  have hev := hrem.eventually (Iio_mem_nhds (sub_pos.mpr hac))
  filter_upwards [eventually_ge_atTop 1, hu, hv, hev] with N hN huN hvN hlt
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hs_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hmul : (|b - d| + |B₁| + |B₂|) * Real.sqrt N < (c - a) * N := by
    have h1 := mul_lt_mul_of_pos_right hlt hNpos
    have h2 : ((|b - d| + |B₁| + |B₂|) * (Real.sqrt N)⁻¹) * N =
        (|b - d| + |B₁| + |B₂|) * Real.sqrt N := by
      field_simp [hspos.ne']
      linear_combination (|b - d| + |B₁| + |B₂|) * hsq.symm
    linarith
  have hbd : (b - d) * Real.sqrt N ≤ |b - d| * Real.sqrt N :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hspos.le
  have hB1 : B₁ ≤ |B₁| * Real.sqrt N :=
    (le_abs_self B₁).trans (le_mul_of_one_le_right (abs_nonneg B₁) hs_ge1)
  have hB2 : B₂ ≤ |B₂| * Real.sqrt N :=
    (le_abs_self B₂).trans (le_mul_of_one_le_right (abs_nonneg B₂) hs_ge1)
  have hu_le : (u N : ℝ) ≤ a * N + b * Real.sqrt N + B₁ := by linarith [(abs_le.mp huN).2]
  have hv_ge : c * N + d * Real.sqrt N - B₂ ≤ (v N : ℝ) := by linarith [(abs_le.mp hvN).1]
  have hcast : (u N : ℝ) ≤ (v N : ℝ) := by linarith
  exact Nat.cast_le.mp hcast

private noncomputable def qPowApprox (β a b c d eu ev : ℝ) (N : ℕ) : ℝ :=
  -β * a * c * N - β * (a * d + b * c) * Real.sqrt N - (β ^ 2 / 2) * a * c -
    β * (b * d + a * ev + c * eu)

private lemma tendsto_log_one_sub_pow_mul_sub {β a b c d B₁ B₂ : ℝ} (hβ : 0 < β)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) {u v : ℕ → ℕ}
    (hu : ∀ᶠ N : ℕ in atTop, |(u N : ℝ) - (a * N + b * Real.sqrt N)| ≤ B₁)
    (hv : ∀ᶠ N : ℕ in atTop, |(v N : ℝ) - (c * N + d * Real.sqrt N)| ≤ B₂) :
    Tendsto (fun N : ℕ ↦
      Real.log ((1 - β / N) ^ (u N * v N)) -
        qPowApprox β a b c d ((u N : ℝ) - (a * N + b * Real.sqrt N))
          ((v N : ℝ) - (c * N + d * Real.sqrt N)) N)
      atTop (𝓝 0) := by
  let C_R : ℝ := |b| * B₂ + |d| * B₁ + B₁ * B₂
  let M_lin : ℝ := |a * d + b * c| + |b * d| + |a| * B₂ + |c| * B₁ + C_R
  let C_tot : ℝ := β * C_R + (β ^ 2 / 2) * M_lin +
    (|a| + |b| + B₁) * (|c| + |d| + B₂) * (2 / 3 * β ^ 3)
  have hdom : Tendsto (fun N : ℕ ↦ C_tot * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul C_tot
  refine tendsto_zero_of_eventually_abs_le ?_ hdom
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hu, hv] with N hN huN hvN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hs_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hNge1
  have hs_le_N : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]; exact ⟨hNpos.le, by nlinarith⟩
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  set t : ℝ := β / (N : ℝ)
  have ht0 : 0 < t := div_pos hβ hNpos
  have ht1 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos two_pos]; linarith
  have h1t : 0 < 1 - t := by linarith
  have hκ_bnd := neg_log_one_sub_bounds ht0.le ht1
  set r_κ : ℝ := -Real.log (1 - t) - (t + t ^ 2 / 2)
  have hr_κ0 : 0 ≤ r_κ := by dsimp only [r_κ]; linarith [hκ_bnd.1]
  have hr_κ1 : r_κ ≤ 2 / 3 * t ^ 3 := by dsimp only [r_κ]; linarith [hκ_bnd.2]
  set eu : ℝ := (u N : ℝ) - (a * N + b * Real.sqrt N)
  set ev : ℝ := (v N : ℝ) - (c * N + d * Real.sqrt N)
  set R₁ : ℝ := (b * ev + d * eu) * Real.sqrt N + eu * ev
  have hU_eq : (u N : ℝ) = a * N + b * Real.sqrt N + eu := by dsimp only [eu]; ring
  have hV_eq : (v N : ℝ) = c * N + d * Real.sqrt N + ev := by dsimp only [ev]; ring
  have hUV : (u N : ℝ) * (v N : ℝ) =
      a * c * (N : ℝ) ^ 2 + (a * d + b * c) * N * Real.sqrt N +
        (b * d + a * ev + c * eu) * N + R₁ := by
    rw [hU_eq, hV_eq]; dsimp only [R₁]; linear_combination b * d * hsq
  have hlog_pow : Real.log ((1 - β / N) ^ (u N * v N)) =
      ((u N : ℝ) * (v N : ℝ)) * Real.log (1 - t) := by
    rw [Real.log_pow, Nat.cast_mul]
  have hlog_eq : Real.log (1 - t) = -(t + t ^ 2 / 2) - r_κ := by dsimp only [r_κ]; ring
  have hdiff : Real.log ((1 - β / N) ^ (u N * v N)) - qPowApprox β a b c d eu ev N =
      -(β / N * R₁) -
        (β ^ 2 / (2 * (N : ℝ) ^ 2)) *
          ((a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁) -
        (u N : ℝ) * (v N : ℝ) * r_κ := by
    have hmain : ((u N : ℝ) * (v N : ℝ)) * (-(t + t ^ 2 / 2)) -
        qPowApprox β a b c d eu ev N =
        -(β / N * R₁) -
          (β ^ 2 / (2 * (N : ℝ) ^ 2)) *
            ((a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁) := by
      rw [hUV]
      dsimp only [qPowApprox, t]
      field_simp [hNpos.ne']
      ring
    rw [hlog_pow, hlog_eq]
    linear_combination hmain
  have hR₁_le : |R₁| ≤ C_R * Real.sqrt N := by
    have h1 : |(b * ev + d * eu) * Real.sqrt N| ≤ (|b| * B₂ + |d| * B₁) * Real.sqrt N := by
      rw [abs_mul, abs_of_pos hspos]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hspos.le
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hvN (abs_nonneg b))
        (mul_le_mul_of_nonneg_left huN (abs_nonneg d))
    have h2 : |eu * ev| ≤ (B₁ * B₂) * Real.sqrt N := by
      rw [abs_mul]
      exact (mul_le_mul huN hvN (abs_nonneg _) hB₁).trans
        (le_mul_of_one_le_right (mul_nonneg hB₁ hB₂) hs_ge1)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C_R]; ring))
  have hterm1 : |β / N * R₁| ≤ β * C_R * (Real.sqrt N)⁻¹ := by
    rw [abs_mul, abs_of_pos ht0]
    calc
      β / N * |R₁| ≤ β / N * (C_R * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hR₁_le ht0.le
      _ = β * C_R * (Real.sqrt N)⁻¹ := by
        set s := Real.sqrt N
        have hN_eq : (N : ℝ) = s * s := by rw [← sq, hsq]
        rw [hN_eq]
        field_simp [hspos.ne']
  have hlin_le : |(a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁| ≤
      M_lin * (N * Real.sqrt N) := by
    have ha1 : |(a * d + b * c) * N * Real.sqrt N| ≤ |a * d + b * c| * (N * Real.sqrt N) := by
      rw [abs_mul, abs_mul, abs_of_pos hNpos, abs_of_pos hspos, mul_assoc]
    have ha2 : |(b * d + a * ev + c * eu) * N| ≤
        (|b * d| + |a| * B₂ + |c| * B₁) * (N * Real.sqrt N) := by
      rw [abs_mul, abs_of_pos hNpos]
      have hmid : |b * d + a * ev + c * eu| ≤ |b * d| + |a| * B₂ + |c| * B₁ := by
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        rw [abs_mul a ev, abs_mul c eu]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvN (abs_nonneg a)))
          (mul_le_mul_of_nonneg_left huN (abs_nonneg c))
      calc
        |b * d + a * ev + c * eu| * N ≤ (|b * d| + |a| * B₂ + |c| * B₁) * N :=
          mul_le_mul_of_nonneg_right hmid hNpos.le
        _ ≤ (|b * d| + |a| * B₂ + |c| * B₁) * (N * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hNpos.le hs_ge1) (by positivity)
    have ha3 : |R₁| ≤ C_R * (N * Real.sqrt N) :=
      hR₁_le.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hspos.le hNge1) (by dsimp only [C_R]; positivity))
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ha1 ha2) ha3).trans_eq (by dsimp only [M_lin]; ring))
  have hterm2 : |(β ^ 2 / (2 * (N : ℝ) ^ 2)) *
      ((a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁)| ≤
      (β ^ 2 / 2) * M_lin * (Real.sqrt N)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < β ^ 2 / (2 * (N : ℝ) ^ 2))]
    calc
      (β ^ 2 / (2 * (N : ℝ) ^ 2)) *
          |(a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁| ≤
          (β ^ 2 / (2 * (N : ℝ) ^ 2)) * (M_lin * (N * Real.sqrt N)) :=
        mul_le_mul_of_nonneg_left hlin_le (by positivity)
      _ = (β ^ 2 / 2) * M_lin * (Real.sqrt N)⁻¹ := by
        have hN2 : (N : ℝ) ^ 2 = N * (Real.sqrt N * Real.sqrt N) := by rw [← sq, hsq, sq]
        rw [hN2]; field_simp [hNpos.ne', hspos.ne']
  have hU_abs : |(u N : ℝ)| ≤ (|a| + |b| + B₁) * N := by
    rw [hU_eq]
    have h1 : |a * N| ≤ |a| * N := by rw [abs_mul, abs_of_pos hNpos]
    have h2 : |b * Real.sqrt N| ≤ |b| * N := by
      rw [abs_mul, abs_of_pos hspos]; exact mul_le_mul_of_nonneg_left hs_le_N (abs_nonneg b)
    have h3 : |eu| ≤ B₁ * N := huN.trans (le_mul_of_one_le_right hB₁ hNge1)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have hV_abs : |(v N : ℝ)| ≤ (|c| + |d| + B₂) * N := by
    rw [hV_eq]
    have h1 : |c * N| ≤ |c| * N := by rw [abs_mul, abs_of_pos hNpos]
    have h2 : |d * Real.sqrt N| ≤ |d| * N := by
      rw [abs_mul, abs_of_pos hspos]; exact mul_le_mul_of_nonneg_left hs_le_N (abs_nonneg d)
    have h3 : |ev| ≤ B₂ * N := hvN.trans (le_mul_of_one_le_right hB₂ hNge1)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have hterm3 : |(u N : ℝ) * (v N : ℝ) * r_κ| ≤
      (|a| + |b| + B₁) * (|c| + |d| + B₂) * (2 / 3 * β ^ 3) * (Real.sqrt N)⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr_κ0]
    have hprod_UV : |(u N : ℝ)| * |(v N : ℝ)| ≤
        (|a| + |b| + B₁) * (|c| + |d| + B₂) * (N : ℝ) ^ 2 :=
      (mul_le_mul hU_abs hV_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hinv_le : (N : ℝ)⁻¹ ≤ (Real.sqrt N)⁻¹ := inv_anti₀ hspos hs_le_N
    calc
      |(u N : ℝ)| * |(v N : ℝ)| * r_κ ≤
          ((|a| + |b| + B₁) * (|c| + |d| + B₂) * (N : ℝ) ^ 2) * (2 / 3 * t ^ 3) :=
        mul_le_mul hprod_UV hr_κ1 hr_κ0 (by positivity)
      _ = (|a| + |b| + B₁) * (|c| + |d| + B₂) * (2 / 3 * β ^ 3) * (N : ℝ)⁻¹ := by
        dsimp only [t]; field_simp [hNpos.ne']
      _ ≤ (|a| + |b| + B₁) * (|c| + |d| + B₂) * (2 / 3 * β ^ 3) * (Real.sqrt N)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
  rw [hdiff]
  have htri : |-(β / N * R₁) -
      (β ^ 2 / (2 * (N : ℝ) ^ 2)) *
        ((a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁) -
      (u N : ℝ) * (v N : ℝ) * r_κ| ≤
      |β / N * R₁| +
        |(β ^ 2 / (2 * (N : ℝ) ^ 2)) *
          ((a * d + b * c) * N * Real.sqrt N + (b * d + a * ev + c * eu) * N + R₁)| +
        |(u N : ℝ) * (v N : ℝ) * r_κ| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
  dsimp only [C_tot]
  linarith [htri, hterm1, hterm2, hterm3]

private noncomputable def qPochApprox (β δ ξ e : ℝ) (N : ℕ) : ℝ :=
  -(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
    ξ * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
    ξ ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
    (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
    (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) -
    e * Real.log (1 - Real.exp (-β * δ))

private lemma tendsto_log_qPochhammerInf_sub_qPochApprox {β δ ξ B₁ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hB₁ : 0 ≤ B₁) {m : ℕ → ℕ}
    (hm : ∀ᶠ N : ℕ in atTop, |(m N : ℝ) - (δ * N + ξ * Real.sqrt N)| ≤ B₁) :
    Tendsto (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (m N + 1)) (1 - β / N)) -
        qPochApprox β δ ξ ((m N : ℝ) - (δ * N + ξ * Real.sqrt N)) N)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hδ hB₁
  have hξ_ev : ∀ᶠ N : ℕ in atTop, |ξ| * Real.sqrt N + B₁ ≤ (δ / 2) * N := by
    have hrem : Tendsto (fun N : ℕ ↦ (|ξ| + B₁) * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (|ξ| + B₁)
    filter_upwards [eventually_ge_atTop 1,
      hrem.eventually (Iio_mem_nhds (half_pos hδ))] with N hN hlt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hs_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
    have h1 := mul_lt_mul_of_pos_right hlt hNpos
    have h2 : ((|ξ| + B₁) * (Real.sqrt N)⁻¹) * N = (|ξ| + B₁) * Real.sqrt N := by
      field_simp [hspos.ne']
      linear_combination (|ξ| + B₁) * hsq.symm
    have hB1 : B₁ ≤ B₁ * Real.sqrt N := le_mul_of_one_le_right hB₁ hs_ge1
    linarith
  have hdom : Tendsto (fun N : ℕ ↦ C * (|ξ| + 1) ^ 3 * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (C * (|ξ| + 1) ^ 3)
  refine tendsto_zero_of_eventually_abs_le ?_ hdom
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hm, hξ_ev] with N hN hmN hξN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  exact (hbound N hN1 hβN (m N) ξ hmN hξN).trans_eq (by ring)

private lemma tendsto_log_qPochhammerInf_self_sub {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf (1 - β / N) (1 - β / N)) -
        (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
          (1 / 2) * Real.log (β / (2 * Real.pi * N))))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := abs_log_qPochhammerInf_self_sub_le hβ
  have hdom : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_zero_of_eventually_abs_le ?_ hdom
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  exact hbound N ((le_max_left _ _).trans hN)
    ((Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN))

private lemma qPochApprox_scale {β θ : ℝ} (hθ : 0 < θ) (c ζ e : ℝ) (N : ℕ) :
    qPochApprox β (θ * c) (ζ * Real.sqrt θ) e N =
      -(MultipleZeta.polylog 2 (Real.exp (-(β * θ) * c)) / (β * θ)) * (θ * N) -
        ζ * Real.log (1 - Real.exp (-(β * θ) * c)) * (Real.sqrt θ * Real.sqrt N) -
        ζ ^ 2 * (((β * θ) / 2) *
          (Real.exp (-(β * θ) * c) / (1 - Real.exp (-(β * θ) * c)))) +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-(β * θ) * c)) -
        (1 + c * (β * θ)) / 2 * Real.log (1 - Real.exp (-(β * θ) * c)) -
        e * Real.log (1 - Real.exp (-(β * θ) * c)) := by
  dsimp only [qPochApprox]
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  rw [show -β * (θ * c) = -(β * θ) * c by ring,
    show (ζ * Real.sqrt θ) ^ 2 = ζ ^ 2 * θ by rw [mul_pow, hsq],
    show (θ * c) * β = c * (β * θ) by ring,
    div_mul_eq_div_div]
  field_simp [hθ.ne']

private lemma qPowApprox_scale {β θ : ℝ} (hθ : 0 < θ) (x' y' δ' α' γ' eL eK es : ℝ) (N : ℕ) :
    qPowApprox β (θ * (y' - δ')) ((γ' - α') * Real.sqrt θ)
        (θ * (x' - δ')) (-α' * Real.sqrt θ) (eK - es) (eL - es) N =
      -(β * θ) * (x' - δ') * (y' - δ') * (θ * N) +
        (α' * (β * θ) * (x' + y' - 2 * δ') - (β * θ) * γ' * (x' - δ')) *
          (Real.sqrt θ * Real.sqrt N) -
        ((β * θ) ^ 2 / 2) * (x' - δ') * (y' - δ') +
        (β * θ) * γ' * α' - (β * θ) * α' ^ 2 -
        (β * θ) * (y' - δ') * (eL - es) - (β * θ) * (x' - δ') * (eK - es) := by
  dsimp only [qPowApprox]
  have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
  linear_combination -β * (γ' - α') * (-α') * hsq

private lemma log_prefactor_sub_selfApprox {β θ x' y' : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hx' : x' ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    Real.log (Real.sqrt (2 * Real.pi * θ * N) / sigmaBeta (β * θ) x' y') -
        (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
          (1 / 2) * Real.log (β / (2 * Real.pi * N))) =
      (1 / (β * θ)) * (Real.pi ^ 2 / 6) * (θ * N) - Real.pi ^ 2 / 12 -
        dBeta (β * θ) x' y' := by
  have hβ' : 0 < β * θ := mul_pos hβ hθ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2piN : 0 < 2 * Real.pi * N := by positivity
  have h2piθN : 0 < 2 * Real.pi * θ * N := by positivity
  have hσ_pos := sigmaBeta_pos hβ' hx' hy'
  rw [Real.log_div (Real.sqrt_pos.mpr h2piθN).ne' hσ_pos.ne',
    Real.log_sqrt h2piθN.le, sigmaBeta_eq_sqrt_mul_exp_dBeta hβ' hx' hy',
    Real.log_mul (Real.sqrt_pos.mpr hβ').ne' (Real.exp_pos _).ne',
    Real.log_sqrt hβ'.le, Real.log_exp]
  have hlog_prod : Real.log (2 * Real.pi * θ * N) + Real.log (β / (2 * Real.pi * N)) =
      Real.log (β * θ) := by
    rw [← Real.log_mul h2piθN.ne' (div_pos hβ h2piN).ne']
    congr 1
    field_simp [h2piN.ne']
  have hN_term : (Real.pi ^ 2 / (6 * β)) * N =
      (1 / (β * θ)) * (Real.pi ^ 2 / 6) * (θ * N) := by
    field_simp [hβ.ne', hθ.ne']
  linarith

private lemma approx_sum_eq_perturbed_exponent {β θ x' y' : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hx' : x' ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1) (α' γ' eM eL eK es : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    let β' := β * θ
    let δ' := heightLimit β' x' y'
    Real.log (Real.sqrt (2 * Real.pi * θ * N) / sigmaBeta β' x' y') +
      qPowApprox β (θ * (y' - δ')) ((γ' - α') * Real.sqrt θ)
        (θ * (x' - δ')) (-α' * Real.sqrt θ) (eK - es) (eL - es) N +
      qPochApprox β (θ * δ') (α' * Real.sqrt θ) es N +
      qPochApprox β θ 0 eM N +
      qPochApprox β (θ * (y' - δ')) ((γ' - α') * Real.sqrt θ) (eK - es) N +
      qPochApprox β (θ * (x' - δ')) (-α' * Real.sqrt θ) (eL - es) N +
      qPochApprox β (θ * (1 - x' - y' + δ')) ((α' - γ') * Real.sqrt θ)
        (eM + es - eK - eL) N -
      qPochApprox β (θ * y') (γ' * Real.sqrt θ) eK N -
      qPochApprox β (θ * x') 0 eL N -
      qPochApprox β (θ * (1 - y')) (-γ' * Real.sqrt θ) (eM - eK) N -
      qPochApprox β (θ * (1 - x')) 0 (eM - eL) N -
      (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
        (1 / 2) * Real.log (β / (2 * Real.pi * N))) =
      -(sigmaBeta β' x' y' ^ 2 / 2) * (α' - muBeta β' x' y' γ') ^ 2 := by
  intro β' δ'
  have hlog_pre := log_prefactor_sub_selfApprox hβ hθ hx' hy' hN
  have hpow_sc := qPowApprox_scale (β := β) hθ x' y' δ' α' γ' eL eK es N
  have hp1 := qPochApprox_scale (β := β) hθ δ' α' es N
  have hp2 : qPochApprox β θ 0 eM N =
      qPochApprox β (θ * 1) (0 * Real.sqrt θ) eM N := by rw [mul_one, zero_mul]
  rw [hp2]
  have hp2' := qPochApprox_scale (β := β) hθ 1 0 eM N
  have hp3 := qPochApprox_scale (β := β) hθ (y' - δ') (γ' - α') (eK - es) N
  have hp4 := qPochApprox_scale (β := β) hθ (x' - δ') (-α') (eL - es) N
  have hp5 := qPochApprox_scale (β := β) hθ (1 - x' - y' + δ') (α' - γ')
    (eM + es - eK - eL) N
  have hp6 := qPochApprox_scale (β := β) hθ y' γ' eK N
  have hp7 : qPochApprox β (θ * x') 0 eL N =
      qPochApprox β (θ * x') (0 * Real.sqrt θ) eL N := by rw [zero_mul]
  rw [hp7]
  have hp7' := qPochApprox_scale (β := β) hθ x' 0 eL N
  have hp8 := qPochApprox_scale (β := β) hθ (1 - y') (-γ') (eM - eK) N
  have hp9 : qPochApprox β (θ * (1 - x')) 0 (eM - eL) N =
      qPochApprox β (θ * (1 - x')) (0 * Real.sqrt θ) (eM - eL) N := by rw [zero_mul]
  rw [hp9]
  have hp9' := qPochApprox_scale (β := β) hθ (1 - x') 0 (eM - eL) N
  dsimp only [β', δ'] at hlog_pre hpow_sc hp1 hp2' hp3 hp4 hp5 hp6 hp7' hp8 hp9' ⊢
  set b := β * θ
  have hb : 0 < b := mul_pos hβ hθ
  rw [dBeta_def] at hlog_pre
  rw [hpow_sc, hp1, hp2', hp3, hp4, hp5, hp6, hp7', hp8, hp9']
  have hrf0 := rateFun_heightLimit_eq_zero hb hx' hy'
  rw [rateFun_def] at hrf0
  have hrf : b * rateFun b x' y' (heightLimit b x' y') = 0 := by
    rw [rateFun_heightLimit_eq_zero hb hx' hy', mul_zero]
  rw [rateFun_def, ← mul_assoc, mul_one_div_cancel (show b ≠ 0 from hb.ne'), one_mul] at hrf
  have hrfd := rateFunDeriv_heightLimit_eq_zero hb hx' hy'
  rw [rateFunDeriv_def] at hrfd
  have hsh_y := shift_log_heightLimit_eq_zero hb hx' hy'
  have hsh_x := shift_log_heightLimit_eq_zero hb hy' hx'
  rw [heightLimit_symm b y' x',
    show 1 - y' - x' + heightLimit b x' y' =
      1 - x' - y' + heightLimit b x' y' by ring] at hsh_x
  have hcomp := complement_log_heightLimit_eq_zero hb hx' hy'
  have hlin := log_heightLimit_linear_relation hb hx' hy'
  have huB := uBeta_eq hb hx' hy'
  have hvB := vBeta_eq hb hx' hy'
  have hsd := rateFunSecondDeriv_heightLimit_eq_sigmaBeta_sq hb hx' hy'
  rw [rateFunSecondDeriv_def] at hsd
  have hcsq := perturbed_exponent_complete_square hb hx' hy' α' γ'
  set d := heightLimit b x' y'
  -- Normalize `-c * b` to `-b * c` across all exponential arguments
  have n1 : -d * b = -b * d := by ring
  have n2 : -(x' - d) * b = -b * (x' - d) := by ring
  have n3 : -(y' - d) * b = -b * (y' - d) := by ring
  have n4 : -(1 - x' - y' + d) * b = -b * (1 - x' - y' + d) := by ring
  have n5 : -x' * b = -b * x' := by ring
  have n6 : -y' * b = -b * y' := by ring
  have n7 : -(1 - x') * b = -b * (1 - x') := by ring
  have n8 : -(1 - y') * b = -b * (1 - y') := by ring
  have n0 : -b * 1 = -b := mul_one (-b)
  simp only [n1, n2, n3, n4, n5, n6, n7, n8, n0]
    at hlog_pre hrfd hsh_y hsh_x hcomp hlin huB hvB hsd ⊢
  have hbinv : 1 / b * b = 1 := one_div_mul_cancel hb.ne'
  set T₁ := θ * (N : ℝ)
  set T₂ := Real.sqrt θ * Real.sqrt N
  linear_combination
    hlog_pre - T₁ * hrf0 + (b * (x' - d) * (y' - d) * T₁) * hbinv + (1 / 2) * hrf -
      (α' * T₂ + b * d / 2 + es) * hrfd -
      (γ' * T₂ + eK) * hsh_y - eL * hsh_x + eM * hcomp + hlin +
      (b * γ' * α') * huB - (γ' ^ 2 * b / 2) * hvB - (α' ^ 2 / 2) * hsd + hcsq

/-- General block-scale perturbed local central limit theorem for a single height evaluation:
for $q_N = 1 - \beta / N$, block scale $\theta \in (0, 1]$, interior coordinates
$x', y' \in (0, 1)$, and sequences $M_N, L_N, K_N, s_N$ within bounded distance $B$ of
$\theta N$, $\theta x' N$, $\theta y' N + \gamma' \sqrt{\theta N}$, and
$\theta h_{\beta\theta}(x', y') N + \alpha' \sqrt{\theta N}$ respectively, the scaled Mallows
point probability on $\mathfrak{S}_{M_N}$ converges to the conditional Gaussian density with
precision $\sigma_{\beta\theta}(x', y')$ and mean shift $\mu_{\beta\theta}(x', y'; \gamma')$. -/
theorem tendsto_scaled_perturbed_heightFun {β θ x' y' : ℝ} (hβ : 0 < β)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1)
    (α' γ' : ℝ) {B : ℝ} (hB : 0 ≤ B) {M L K s : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, |(M N : ℝ) - θ * N| ≤ B)
    (hL : ∀ᶠ N : ℕ in atTop, |(L N : ℝ) - θ * x' * N| ≤ B)
    (hK : ∀ᶠ N : ℕ in atTop, |(K N : ℝ) - (θ * y' * N + γ' * Real.sqrt (θ * N))| ≤ B)
    (hs : ∀ᶠ N : ℕ in atTop,
      |(s N : ℝ) - (θ * heightLimit (β * θ) x' y' * N + α' * Real.sqrt (θ * N))| ≤ B) :
    Tendsto
      (fun N : ℕ ↦
        (Real.sqrt (2 * Real.pi * θ * N) / sigmaBeta (β * θ) x' y') *
          (mallowsMeasure (1 - β / N) (M N)).real {τ | heightFun (L N) (K N) τ = s N})
      atTop
      (𝓝 (Real.exp (-(sigmaBeta (β * θ) x' y' ^ 2 / 2) *
        (α' - muBeta (β * θ) x' y' γ') ^ 2))) := by
  have hθ0 : 0 < θ := hθ.1
  have hβ' : 0 < β * θ := mul_pos hβ hθ0
  set δ' := heightLimit (β * θ) x' y'
  have hδ'_pos : 0 < δ' := heightLimit_pos hβ' hx' hy'
  have hδ'_lt_x : δ' < x' := heightLimit_lt_left hβ' hx' hy'
  have hδ'_lt_y : δ' < y' := heightLimit_lt_right hβ' hx' hy'
  have hδ'_gt_c : x' + y' - 1 < δ' := add_sub_one_lt_heightLimit hβ' hx' hy'
  have hM' : ∀ᶠ N : ℕ in atTop, |(M N : ℝ) - (θ * N + 0 * Real.sqrt N)| ≤ B := by
    simpa only [zero_mul, add_zero] using hM
  have hL' : ∀ᶠ N : ℕ in atTop, |(L N : ℝ) - (θ * x' * N + 0 * Real.sqrt N)| ≤ B := by
    simpa only [zero_mul, add_zero] using hL
  have hK' : ∀ᶠ N : ℕ in atTop,
      |(K N : ℝ) - (θ * y' * N + (γ' * Real.sqrt θ) * Real.sqrt N)| ≤ B := by
    refine hK.mono fun N hN ↦ ?_
    rwa [Real.sqrt_mul hθ0.le, ← mul_assoc] at hN
  have hs' : ∀ᶠ N : ℕ in atTop,
      |(s N : ℝ) - (θ * δ' * N + (α' * Real.sqrt θ) * Real.sqrt N)| ≤ B := by
    refine hs.mono fun N hN ↦ ?_
    rwa [Real.sqrt_mul hθ0.le, ← mul_assoc] at hN
  have hsL_ev : ∀ᶠ N : ℕ in atTop, s N ≤ L N :=
    eventually_le_of_perturbed_lt (mul_lt_mul_of_pos_left hδ'_lt_x hθ0) hs' hL'
  have hsK_ev : ∀ᶠ N : ℕ in atTop, s N ≤ K N :=
    eventually_le_of_perturbed_lt (mul_lt_mul_of_pos_left hδ'_lt_y hθ0) hs' hK'
  have hLM_ev : ∀ᶠ N : ℕ in atTop, L N ≤ M N :=
    eventually_le_of_perturbed_lt (by nlinarith [hx'.2]) hL' hM'
  have hKM_ev : ∀ᶠ N : ℕ in atTop, K N ≤ M N :=
    eventually_le_of_perturbed_lt (by nlinarith [hy'.2]) hK' hM'
  have hLKM_ev : ∀ᶠ N : ℕ in atTop, L N + K N ≤ M N + s N := by
    have hLK_bnd : ∀ᶠ N : ℕ in atTop,
        |((L N + K N : ℕ) : ℝ) -
          (θ * (x' + y') * N + (γ' * Real.sqrt θ) * Real.sqrt N)| ≤ 2 * B := by
      filter_upwards [hL', hK'] with N hLN hKN
      rw [Nat.cast_add, show ((L N : ℝ) + K N) -
          (θ * (x' + y') * N + (γ' * Real.sqrt θ) * Real.sqrt N) =
        ((L N : ℝ) - (θ * x' * N + 0 * Real.sqrt N)) +
          ((K N : ℝ) - (θ * y' * N + (γ' * Real.sqrt θ) * Real.sqrt N)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hMs_bnd : ∀ᶠ N : ℕ in atTop,
        |((M N + s N : ℕ) : ℝ) -
          (θ * (1 + δ') * N + (α' * Real.sqrt θ) * Real.sqrt N)| ≤ 2 * B := by
      filter_upwards [hM', hs'] with N hMN hsN
      rw [Nat.cast_add, show ((M N : ℝ) + s N) -
          (θ * (1 + δ') * N + (α' * Real.sqrt θ) * Real.sqrt N) =
        ((M N : ℝ) - (θ * N + 0 * Real.sqrt N)) +
          ((s N : ℝ) - (θ * δ' * N + (α' * Real.sqrt θ) * Real.sqrt N)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    exact eventually_le_of_perturbed_lt (by nlinarith [hδ'_gt_c]) hLK_bnd hMs_bnd
  have hKs_bnd : ∀ᶠ N : ℕ in atTop,
      |((K N - s N : ℕ) : ℝ) -
        (θ * (y' - δ') * N + ((γ' - α') * Real.sqrt θ) * Real.sqrt N)| ≤ 2 * B := by
    filter_upwards [hsK_ev, hK', hs'] with N hle hKN hsN
    rw [Nat.cast_sub hle, show ((K N : ℝ) - s N) -
        (θ * (y' - δ') * N + ((γ' - α') * Real.sqrt θ) * Real.sqrt N) =
      ((K N : ℝ) - (θ * y' * N + (γ' * Real.sqrt θ) * Real.sqrt N)) -
        ((s N : ℝ) - (θ * δ' * N + (α' * Real.sqrt θ) * Real.sqrt N)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hLs_bnd : ∀ᶠ N : ℕ in atTop,
      |((L N - s N : ℕ) : ℝ) -
        (θ * (x' - δ') * N + (-α' * Real.sqrt θ) * Real.sqrt N)| ≤ 2 * B := by
    filter_upwards [hsL_ev, hL', hs'] with N hle hLN hsN
    rw [Nat.cast_sub hle, show ((L N : ℝ) - s N) -
        (θ * (x' - δ') * N + (-α' * Real.sqrt θ) * Real.sqrt N) =
      ((L N : ℝ) - (θ * x' * N + 0 * Real.sqrt N)) -
        ((s N : ℝ) - (θ * δ' * N + (α' * Real.sqrt θ) * Real.sqrt N)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hMsKL_bnd : ∀ᶠ N : ℕ in atTop,
      |((M N + s N - K N - L N : ℕ) : ℝ) -
        (θ * (1 - x' - y' + δ') * N + ((α' - γ') * Real.sqrt θ) * Real.sqrt N)| ≤ 4 * B := by
    filter_upwards [hLKM_ev, hM', hs', hK', hL'] with N hle hMN hsN hKN hLN
    have hcast : ((M N + s N - K N - L N : ℕ) : ℝ) = (M N : ℝ) + s N - K N - L N := by
      rw [Nat.sub_sub, add_comm (K N) (L N), Nat.cast_sub hle, Nat.cast_add, Nat.cast_add]; ring
    rw [hcast, show ((M N : ℝ) + s N - K N - L N) -
        (θ * (1 - x' - y' + δ') * N + ((α' - γ') * Real.sqrt θ) * Real.sqrt N) =
      ((M N : ℝ) - (θ * N + 0 * Real.sqrt N)) +
        ((s N : ℝ) - (θ * δ' * N + (α' * Real.sqrt θ) * Real.sqrt N)) -
        ((K N : ℝ) - (θ * y' * N + (γ' * Real.sqrt θ) * Real.sqrt N)) -
        ((L N : ℝ) - (θ * x' * N + 0 * Real.sqrt N)) by ring]
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith
  have hMK_bnd : ∀ᶠ N : ℕ in atTop,
      |((M N - K N : ℕ) : ℝ) -
        (θ * (1 - y') * N + (-γ' * Real.sqrt θ) * Real.sqrt N)| ≤ 2 * B := by
    filter_upwards [hKM_ev, hM', hK'] with N hle hMN hKN
    rw [Nat.cast_sub hle, show ((M N : ℝ) - K N) -
        (θ * (1 - y') * N + (-γ' * Real.sqrt θ) * Real.sqrt N) =
      ((M N : ℝ) - (θ * N + 0 * Real.sqrt N)) -
        ((K N : ℝ) - (θ * y' * N + (γ' * Real.sqrt θ) * Real.sqrt N)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hML_bnd : ∀ᶠ N : ℕ in atTop,
      |((M N - L N : ℕ) : ℝ) - (θ * (1 - x') * N + 0 * Real.sqrt N)| ≤ 2 * B := by
    filter_upwards [hLM_ev, hM', hL'] with N hle hMN hLN
    rw [Nat.cast_sub hle, show ((M N : ℝ) - L N) - (θ * (1 - x') * N + 0 * Real.sqrt N) =
      ((M N : ℝ) - (θ * N + 0 * Real.sqrt N)) -
        ((L N : ℝ) - (θ * x' * N + 0 * Real.sqrt N)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  -- Apply asymptotic approximations to the q-power and all 10 qPochhammerInf factors
  have ht0 := tendsto_log_one_sub_pow_mul_sub hβ (by positivity) (by positivity) hKs_bnd hLs_bnd
  have ht1 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ (mul_pos hθ0 hδ'_pos) hB hs'
  have ht2 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ hθ0 hB hM'
  have ht3 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ
    (mul_pos hθ0 (sub_pos.mpr hδ'_lt_y)) (by positivity) hKs_bnd
  have ht4 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ
    (mul_pos hθ0 (sub_pos.mpr hδ'_lt_x)) (by positivity) hLs_bnd
  have ht5 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ
    (mul_pos hθ0 (by linarith [hδ'_gt_c])) (by positivity) hMsKL_bnd
  have ht6 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ (mul_pos hθ0 hy'.1) hB hK'
  have ht7 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ (mul_pos hθ0 hx'.1) hB hL'
  have ht8 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ
    (mul_pos hθ0 (sub_pos.mpr hy'.2)) (by positivity) hMK_bnd
  have ht9 := tendsto_log_qPochhammerInf_sub_qPochApprox hβ
    (mul_pos hθ0 (sub_pos.mpr hx'.2)) (by positivity) hML_bnd
  have ht10 := tendsto_log_qPochhammerInf_self_sub hβ
  have hsum_zero :=
    ((((((((((ht0.add ht1).add ht2).add ht3).add ht4).add ht5).sub ht6).sub ht7).sub ht8).sub
      ht9).sub ht10)
  simp only [add_zero, sub_zero] at hsum_zero
  set E := -(sigmaBeta (β * θ) x' y' ^ 2 / 2) * (α' - muBeta (β * θ) x' y' γ') ^ 2
  set F : ℕ → ℝ := fun N ↦
    (Real.sqrt (2 * Real.pi * θ * N) / sigmaBeta (β * θ) x' y') *
      (mallowsMeasure (1 - β / N) (M N)).real {τ | heightFun (L N) (K N) τ = s N}
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log (F N)) atTop (𝓝 E) := by
    have hE := hsum_zero.add_const E
    rw [zero_add] at hE
    refine hE.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))),
      hsL_ev, hsK_ev, hLM_ev, hKM_ev, hLKM_ev] with N hN hsL hsK hLM hKM hLKM
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hβN : 2 * β ≤ (N : ℝ) :=
      (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    set q : ℝ := 1 - β / N
    have hq_pos : 0 < q := by dsimp only [q]; rw [sub_pos, div_lt_one hNpos]; linarith
    have hq1 : q < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
    have hpre_pos : 0 < Real.sqrt (2 * Real.pi * θ * N) / sigmaBeta (β * θ) x' y' :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) (sigmaBeta_pos hβ' hx' hy')
    have hinf_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammerInf (q ^ (m + 1)) q := fun m ↦
      qPochhammerInf_pos_of_Ico
        ⟨pow_nonneg hq_pos.le _, pow_lt_one₀ hq_pos.le hq1 (Nat.succ_ne_zero m)⟩
        ⟨hq_pos.le, hq1⟩
    have hinf_q_pos : 0 < TauCeti.qPochhammerInf q q :=
      qPochhammerInf_pos_of_Ico ⟨hq_pos.le, hq1⟩ ⟨hq_pos.le, hq1⟩
    have hexp5 : M N + s N + 1 - K N - L N = M N + s N - K N - L N + 1 := by omega
    have hprob_eq := mallowsMeasure_real_heightFun_eq_qPochhammerInf hq_pos.le hq1
      hLM hKM hsL hsK hLKM
    dsimp only [F]
    rw [hprob_eq, hexp5]
    have hnum_pos : 0 < q ^ ((K N - s N) * (L N - s N)) *
        (TauCeti.qPochhammerInf (q ^ (s N + 1)) q *
          TauCeti.qPochhammerInf (q ^ (M N + 1)) q *
          TauCeti.qPochhammerInf (q ^ (K N - s N + 1)) q *
          TauCeti.qPochhammerInf (q ^ (L N - s N + 1)) q *
          TauCeti.qPochhammerInf (q ^ (M N + s N - K N - L N + 1)) q) := by
      have := hinf_pos (s N); have := hinf_pos (M N); have := hinf_pos (K N - s N)
      have := hinf_pos (L N - s N); have := hinf_pos (M N + s N - K N - L N)
      positivity
    have hden_pos : 0 < TauCeti.qPochhammerInf (q ^ (K N + 1)) q *
        TauCeti.qPochhammerInf (q ^ (L N + 1)) q *
        TauCeti.qPochhammerInf (q ^ (M N - K N + 1)) q *
        TauCeti.qPochhammerInf (q ^ (M N - L N + 1)) q *
        TauCeti.qPochhammerInf q q := by
      have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (M N - K N)
      have := hinf_pos (M N - L N)
      positivity
    rw [Real.log_mul hpre_pos.ne' (div_pos hnum_pos hden_pos).ne',
      Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_mul (pow_pos hq_pos _).ne' (by
        have := hinf_pos (s N); have := hinf_pos (M N); have := hinf_pos (K N - s N)
        have := hinf_pos (L N - s N); have := hinf_pos (M N + s N - K N - L N)
        positivity),
      Real.log_mul (by
        have := hinf_pos (s N); have := hinf_pos (M N); have := hinf_pos (K N - s N)
        have := hinf_pos (L N - s N); positivity) (hinf_pos _).ne',
      Real.log_mul (by
        have := hinf_pos (s N); have := hinf_pos (M N); have := hinf_pos (K N - s N)
        positivity) (hinf_pos _).ne',
      Real.log_mul (mul_pos (hinf_pos _) (hinf_pos _)).ne' (hinf_pos _).ne',
      Real.log_mul (hinf_pos _).ne' (hinf_pos _).ne',
      Real.log_mul (by
        have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (M N - K N)
        have := hinf_pos (M N - L N); positivity) hinf_q_pos.ne',
      Real.log_mul (by
        have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (M N - K N)
        positivity) (hinf_pos _).ne',
      Real.log_mul (mul_pos (hinf_pos _) (hinf_pos _)).ne' (hinf_pos _).ne',
      Real.log_mul (hinf_pos _).ne' (hinf_pos _).ne']
    set eM := (M N : ℝ) - θ * N
    set eL := (L N : ℝ) - θ * x' * N
    set eK := (K N : ℝ) - (θ * y' * N + (γ' * Real.sqrt θ) * Real.sqrt N)
    set es := (s N : ℝ) - (θ * δ' * N + (α' * Real.sqrt θ) * Real.sqrt N)
    have heM : (M N : ℝ) - (θ * N + 0 * Real.sqrt N) = eM := by dsimp only [eM]; ring
    have heL : (L N : ℝ) - (θ * x' * N + 0 * Real.sqrt N) = eL := by dsimp only [eL]; ring
    have heKs : ((K N - s N : ℕ) : ℝ) -
        (θ * (y' - δ') * N + ((γ' - α') * Real.sqrt θ) * Real.sqrt N) = eK - es := by
      rw [Nat.cast_sub hsK]; dsimp only [eK, es]; ring
    have heLs : ((L N - s N : ℕ) : ℝ) -
        (θ * (x' - δ') * N + (-α' * Real.sqrt θ) * Real.sqrt N) = eL - es := by
      rw [Nat.cast_sub hsL]; dsimp only [eL, es]; ring
    have he5 : ((M N + s N - K N - L N : ℕ) : ℝ) -
        (θ * (1 - x' - y' + δ') * N + ((α' - γ') * Real.sqrt θ) * Real.sqrt N) =
        eM + es - eK - eL := by
      rw [Nat.sub_sub, add_comm (K N) (L N), Nat.cast_sub hLKM, Nat.cast_add, Nat.cast_add]
      dsimp only [eM, es, eK, eL]; ring
    have heMK : ((M N - K N : ℕ) : ℝ) -
        (θ * (1 - y') * N + (-γ' * Real.sqrt θ) * Real.sqrt N) = eM - eK := by
      rw [Nat.cast_sub hKM]; dsimp only [eM, eK]; ring
    have heML : ((M N - L N : ℕ) : ℝ) - (θ * (1 - x') * N + 0 * Real.sqrt N) = eM - eL := by
      rw [Nat.cast_sub hLM]; dsimp only [eM, eL]; ring
    rw [heM, heL, heKs, heLs, he5, heMK, heML]
    have halg := approx_sum_eq_perturbed_exponent hβ hθ0 hx' hy' α' γ' eM eL eK es hN1
    dsimp only [δ', E, q] at halg ⊢
    linarith [halg]
  have hexp_tend := (Real.continuous_exp.tendsto E).comp hlog_tend
  refine hexp_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))),
    hsL_ev, hsK_ev, hLM_ev, hKM_ev, hLKM_ev] with N hN hsL hsK hLM hKM hLKM
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set q : ℝ := 1 - β / N
  have hq_pos : 0 < q := by dsimp only [q]; rw [sub_pos, div_lt_one hNpos]; linarith
  have hq1 : q < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
  have hinf_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammerInf (q ^ (m + 1)) q := fun m ↦
    qPochhammerInf_pos_of_Ico
      ⟨pow_nonneg hq_pos.le _, pow_lt_one₀ hq_pos.le hq1 (Nat.succ_ne_zero m)⟩
      ⟨hq_pos.le, hq1⟩
  have hinf_q_pos : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_of_Ico ⟨hq_pos.le, hq1⟩ ⟨hq_pos.le, hq1⟩
  have hexp5 : M N + s N + 1 - K N - L N = M N + s N - K N - L N + 1 := by omega
  have hF_pos : 0 < F N := by
    dsimp only [F]
    rw [mallowsMeasure_real_heightFun_eq_qPochhammerInf hq_pos.le hq1 hLM hKM hsL hsK hLKM,
      hexp5]
    have := sigmaBeta_pos hβ' hx' hy'
    have := hinf_pos (s N); have := hinf_pos (M N); have := hinf_pos (K N - s N)
    have := hinf_pos (L N - s N); have := hinf_pos (M N + s N - K N - L N)
    have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (M N - K N)
    have := hinf_pos (M N - L N)
    positivity
  exact Real.exp_log hF_pos

private lemma eventually_abs_natFloor_sub_le_one {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      |(Nat.floor (c * N + ξ * Real.sqrt N) : ℝ) - (c * N + ξ * Real.sqrt N)| ≤ 1 := by
  have hrem : Tendsto (fun N : ℕ ↦ |ξ| * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul |ξ|
  filter_upwards [eventually_ge_atTop 1, hrem.eventually (Iio_mem_nhds hc)] with N hN hlt
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have h1 := mul_lt_mul_of_pos_right hlt hNpos
  have h2 : (|ξ| * (Real.sqrt N)⁻¹) * N = |ξ| * Real.sqrt N := by
    field_simp [hspos.ne']
    linear_combination |ξ| * hsq.symm
  have hξ_neg : -|ξ| * Real.sqrt N ≤ ξ * Real.sqrt N :=
    mul_le_mul_of_nonneg_right (neg_abs_le ξ) hspos.le
  have hnn : 0 ≤ c * N + ξ * Real.sqrt N := by linarith
  have hfl_le := Nat.floor_le hnn
  have hfl_gt := Nat.lt_floor_add_one (c * N + ξ * Real.sqrt N)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Perturbed single-point local central limit theorem for the Mallows height function under
$q_N = 1 - \beta / N$ with vertical threshold $\lfloor y N + \gamma \sqrt{N} \rfloor$ and target
level $\lfloor h_\beta(x, y) N + \alpha \sqrt{N} \rfloor$. -/
theorem tendsto_perturbed_local_clt {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (α γ : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        (Real.sqrt (2 * Real.pi * N) / sigmaBeta β x y) *
          (mallowsMeasure (1 - β / N) N).real
            {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N + γ * Real.sqrt N)) w =
              Nat.floor (heightLimit β x y * N + α * Real.sqrt N)})
      atTop
      (𝓝 (Real.exp (-(sigmaBeta β x y ^ 2 / 2) * (α - muBeta β x y γ) ^ 2))) := by
  have hM : ∀ᶠ N : ℕ in atTop, |(N : ℝ) - 1 * N| ≤ 1 :=
    Filter.Eventually.of_forall fun N ↦ by simp
  have hL : ∀ᶠ N : ℕ in atTop, |(Nat.floor (x * N) : ℝ) - 1 * x * N| ≤ 1 := by
    simpa only [one_mul, zero_mul, add_zero] using eventually_abs_natFloor_sub_le_one hx.1 0
  have hK : ∀ᶠ N : ℕ in atTop,
      |(Nat.floor (y * N + γ * Real.sqrt N) : ℝ) -
        (1 * y * N + γ * Real.sqrt (1 * N))| ≤ 1 := by
    simpa only [one_mul] using eventually_abs_natFloor_sub_le_one hy.1 γ
  have hs : ∀ᶠ N : ℕ in atTop,
      |(Nat.floor (heightLimit β x y * N + α * Real.sqrt N) : ℝ) -
        (1 * heightLimit (β * 1) x y * N + α * Real.sqrt (1 * N))| ≤ 1 := by
    simpa only [one_mul, mul_one] using
      eventually_abs_natFloor_sub_le_one (heightLimit_pos hβ hx hy) α
  have hmain := tendsto_scaled_perturbed_heightFun hβ ⟨ zero_lt_one, le_rfl ⟩ hx hy α γ
    zero_le_one hM hL hK hs
  simpa only [mul_one] using hmain

end PerturbedOnePointCLT

/-! ### Multi-Point Covariance Matrix, Strict Monotonicity, and Multi-Point Local CLT -/

section MultiPointCLT

/-- The $r \times r$ positive-definite multi-point covariance matrix
$C_{y_1,\dots,y_r}(i, j) = \frac{\sqrt{w_\beta(y_{\min(i, j)}) / w_\beta(y_{\max(i, j)})}}
{\sigma_\beta(x, y_i) \sigma_\beta(x, y_j)}$ governing Gaussian fluctuations of the Mallows
height function at vertical cutoffs $0 < y_1 < \dots < y_r < 1$. -/
noncomputable def multiPointCovMatrix (β x : ℝ) {r : ℕ} (y : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  scaledMinMatrix (fun i ↦ wParam β (y i)) (fun i ↦ sigmaBeta β x (y i))

/-- Definitional unfolding of `multiPointCovMatrix` in terms of `scaledMinMatrix`. -/
theorem multiPointCovMatrix_def (β x : ℝ) {r : ℕ} (y : Fin r → ℝ) :
    multiPointCovMatrix β x y =
      scaledMinMatrix (fun i ↦ wParam β (y i)) (fun i ↦ sigmaBeta β x (y i)) := by
  rfl

/-- Entrywise evaluation of `multiPointCovMatrix`. -/
@[simp, grind =]
theorem multiPointCovMatrix_apply (β x : ℝ) {r : ℕ} (y : Fin r → ℝ) (i j : Fin r) :
    multiPointCovMatrix β x y i j =
      Real.sqrt (wParam β (y (min i j)) / wParam β (y (max i j))) /
        (sigmaBeta β x (y i) * sigmaBeta β x (y j)) := by
  simp [multiPointCovMatrix_def]

/-- Diagonal entries of `multiPointCovMatrix`: $C(i, i) = \sigma_\beta(x, y_i)^{-2}$ for
$\beta > 0$ and $y_i \in (0, 1)$. -/
theorem multiPointCovMatrix_diag {β : ℝ} (hβ : 0 < β) (x : ℝ) {r : ℕ} {y : Fin r → ℝ}
    {i : Fin r} (hyi : y i ∈ Ioo (0 : ℝ) 1) :
    multiPointCovMatrix β x y i i = (sigmaBeta β x (y i) ^ 2)⁻¹ := by
  rw [multiPointCovMatrix_def]
  exact scaledMinMatrix_diag _ (wParam_pos hβ hyi)

/-- Symmetry of `multiPointCovMatrix`. -/
theorem multiPointCovMatrix_isSymm (β x : ℝ) {r : ℕ} (y : Fin r → ℝ) :
    (multiPointCovMatrix β x y).IsSymm := by
  rw [multiPointCovMatrix_def]
  exact scaledMinMatrix_isSymm _ _

/-- Strict positivity of $\det(C_{y_1,\dots,y_r})$ for $\beta > 0$, $x \in (0, 1)$, and strictly
increasing cutoffs $y_i \in (0, 1)$. -/
theorem det_multiPointCovMatrix_pos {r : ℕ} {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) {y : Fin r → ℝ} (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) :
    0 < (multiPointCovMatrix β x y).det := by
  rw [multiPointCovMatrix_def]
  exact det_scaledMinMatrix_pos (fun i ↦ wParam_pos hβ (hy i))
    (fun i j hij ↦ strictMonoOn_wParam hβ (hy i) (hy j) (hy_mono hij))
    (fun i ↦ sigmaBeta_pos hβ hx (hy i))

/-- Strict monotonicity of the limiting height $y \mapsto h_\beta(x, y)$ on $(0, 1)$ for fixed
$\beta > 0$ and $x \in (0, 1)$. -/
theorem strictMonoOn_heightLimit_right {β x : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (heightLimit β x) (Ioo (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hpos := heightLimit_pos (mul_pos hβ h1y₁) (shift_left_mem_Ioo hβ hx hy₁)
    (shift_right_mem_Ioo hy₁ hy₂ hlt)
  rw [heightLimit_shift hβ hx hy₁ hy₂ hlt, div_pos_iff_of_pos_right h1y₁] at hpos
  linarith

private lemma shifted_prefactor_eq {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    Real.sqrt (1 - y₁) /
        sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
          ((x - heightLimit β x y₁) / (1 - y₁)) =
      Real.sqrt (1 - wParam β y₁ / wParam β y₂) / sigmaBeta β x y₂ := by
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hβ' : 0 < β * (1 - y₁) := mul_pos hβ h1y₁
  have hu' := shift_right_mem_Ioo hy₁ hy₂ hy12
  have hv' := shift_left_mem_Ioo hβ hx hy₁
  have hσ' := sigmaBeta_pos hβ' hu' hv'
  have hσ₂ := sigmaBeta_pos hβ hx hy₂
  have hw_lt : wParam β y₁ < wParam β y₂ := strictMonoOn_wParam hβ hy₁ hy₂ hy12
  have hw₂_pos : 0 < wParam β y₂ := wParam_pos hβ hy₂
  have h1w : 0 < 1 - wParam β y₁ / wParam β y₂ :=
    sub_pos.mpr ((div_lt_one hw₂_pos).mpr hw_lt)
  have hlhs_pos : 0 < Real.sqrt (1 - y₁) / sigmaBeta (β * (1 - y₁))
      ((y₂ - y₁) / (1 - y₁)) ((x - heightLimit β x y₁) / (1 - y₁)) := by positivity
  have hrhs_pos : 0 < Real.sqrt (1 - wParam β y₁ / wParam β y₂) / sigmaBeta β x y₂ := by
    positivity
  suffices hsq :
      (Real.sqrt (1 - y₁) /
        sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
          ((x - heightLimit β x y₁) / (1 - y₁))) ^ 2 =
      (Real.sqrt (1 - wParam β y₁ / wParam β y₂) / sigmaBeta β x y₂) ^ 2 by
    nlinarith
  rw [div_pow, div_pow, Real.sq_sqrt h1y₁.le, Real.sq_sqrt h1w.le]
  have hsh := congrArg Inv.inv (sigmaBeta_sq_shift hβ hx hy₁ hy₂ hy12)
  simpa only [inv_div] using hsh

private lemma shifted_exponent_eq {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) (a₁ a₂ : ℝ) :
    -(sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
          ((x - heightLimit β x y₁) / (1 - y₁)) ^ 2 / 2) *
        ((a₂ - a₁) / Real.sqrt (1 - y₁) -
          muBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
            ((x - heightLimit β x y₁) / (1 - y₁)) (-a₁ / Real.sqrt (1 - y₁))) ^ 2 =
      -(1 / 2) *
        ((sigmaBeta β x y₂ ^ 2 / (1 - wParam β y₁ / wParam β y₂)) *
          (a₂ - (sigmaBeta β x y₁ / sigmaBeta β x y₂) *
            Real.sqrt (wParam β y₁ / wParam β y₂) * a₁) ^ 2) := by
  set β' := β * (1 - y₁)
  set u' := (y₂ - y₁) / (1 - y₁)
  set v' := (x - heightLimit β x y₁) / (1 - y₁)
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hs1y : Real.sqrt (1 - y₁) ≠ 0 := (Real.sqrt_pos.mpr h1y₁).ne'
  have hdiff : (a₂ - a₁) / Real.sqrt (1 - y₁) -
      muBeta β' u' v' (-a₁ / Real.sqrt (1 - y₁)) =
      (a₂ - (sigmaBeta β x y₁ / sigmaBeta β x y₂) *
        Real.sqrt (wParam β y₁ / wParam β y₂) * a₁) / Real.sqrt (1 - y₁) := by
    rw [muBeta_def, ← muBeta_coeff_shift hβ hx hy₁ hy₂ hy12]
    dsimp only [β', u', v']
    field_simp [hs1y]
    ring
  rw [hdiff, div_pow, Real.sq_sqrt h1y₁.le]
  have hvar := sigmaBeta_sq_shift hβ hx hy₁ hy₂ hy12
  dsimp only [β', u', v']
  calc
    -(sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
          ((x - heightLimit β x y₁) / (1 - y₁)) ^ 2 / 2) *
        ((a₂ - (sigmaBeta β x y₁ / sigmaBeta β x y₂) *
          Real.sqrt (wParam β y₁ / wParam β y₂) * a₁) ^ 2 / (1 - y₁))
      = -(1 / 2) *
          ((sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
              ((x - heightLimit β x y₁) / (1 - y₁)) ^ 2 / (1 - y₁)) *
            (a₂ - (sigmaBeta β x y₁ / sigmaBeta β x y₂) *
              Real.sqrt (wParam β y₁ / wParam β y₂) * a₁) ^ 2) := by ring
    _ = _ := by rw [hvar]

/-- Multi-point local central limit theorem for the Mallows height function: for $\beta > 0$,
$x \in (0, 1)$, strictly increasing cutoffs $0 < y_1 < \dots < y_r < 1$, and
$\alpha \in \mathbb{R}^r$, the joint Mallows probability of
$H^{(N)}_{\lfloor x N \rfloor, \lfloor y_i N \rfloor}(w) =
\lfloor h_\beta(x, y_i) N + \alpha_i \sqrt{N} \rfloor$ ($1 \le i \le r$) under
$q_N = 1 - \beta / N$, rescaled by $(\sqrt{2\pi N})^r \sqrt{\det C_{y_1,\dots,y_r}}$,
converges to $\exp(-\frac{1}{2} \alpha^{\top} C_{y_1,\dots,y_r}^{-1} \alpha)$. -/
theorem tendsto_multiPoint_local_clt {r : ℕ} {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) {y : Fin r → ℝ} (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (α : Fin r → ℝ) :
    Tendsto
      (fun N : ℕ ↦
        (Real.sqrt (2 * Real.pi * N)) ^ r *
          Real.sqrt (multiPointCovMatrix β x y).det *
          (mallowsMeasure (1 - β / N) N).real
            {w | ∀ i : Fin r,
              heightFun (Nat.floor (x * N)) (Nat.floor (y i * N)) w =
                Nat.floor (heightLimit β x (y i) * N + α i * Real.sqrt N)})
      atTop
      (𝓝 (Real.exp (-(α ⬝ᵥ (multiPointCovMatrix β x y)⁻¹.mulVec α) / 2))) := by
  cases r with
  | zero =>
    have hdet : (multiPointCovMatrix β x y).det = 1 := by
      rw [multiPointCovMatrix_def]; exact det_scaledMinMatrix_zero _ _
    have hdot : α ⬝ᵥ (multiPointCovMatrix β x y)⁻¹.mulVec α = 0 := by simp [dotProduct]
    rw [hdet, Real.sqrt_one, hdot, neg_zero, zero_div, Real.exp_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil β))] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hβN : β ≤ (N : ℝ) :=
      (Nat.le_ceil β).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hq0 : 0 ≤ 1 - β / (N : ℝ) := by rw [sub_nonneg, div_le_one hNpos]; exact hβN
    have hq1 : 1 - β / (N : ℝ) < 1 := by rw [sub_lt_self_iff]; positivity
    have huniv : ({w : Equiv.Perm (Fin N) | ∀ i : Fin 0,
        heightFun (Nat.floor (x * N)) (Nat.floor (y i * N)) w =
          Nat.floor (heightLimit β x (y i) * N + α i * Real.sqrt N)} :
        Set (Equiv.Perm (Fin N))) = Set.univ := by
      ext w; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun i ↦ Fin.elim0 i
    have hprob := isProbabilityMeasure_mallowsMeasure hq0 hq1 N
    rw [huniv]
    simp [Measure.real]
  | succ m =>
    let L_N : ℕ → ℕ := fun N ↦ Nat.floor (x * N)
    let K_N : ℕ → Fin (m + 1) → ℕ := fun N i ↦ Nat.floor (y i * N)
    let s_N : ℕ → Fin (m + 1) → ℕ := fun N i ↦
      Nat.floor (heightLimit β x (y i) * N + α i * Real.sqrt N)
    have hL_bnd : ∀ᶠ N : ℕ in atTop, |(L_N N : ℝ) - (x * N + 0 * Real.sqrt N)| ≤ 1 := by
      simpa only [L_N, zero_mul, add_zero] using eventually_abs_natFloor_sub_le_one hx.1 0
    have hK_bnd : ∀ i : Fin (m + 1), ∀ᶠ N : ℕ in atTop,
        |(K_N N i : ℝ) - (y i * N + 0 * Real.sqrt N)| ≤ 1 := fun i ↦ by
      simpa only [K_N, zero_mul, add_zero] using eventually_abs_natFloor_sub_le_one (hy i).1 0
    have hs_bnd : ∀ i : Fin (m + 1), ∀ᶠ N : ℕ in atTop,
        |(s_N N i : ℝ) - (heightLimit β x (y i) * N + α i * Real.sqrt N)| ≤ 1 := fun i ↦
      eventually_abs_natFloor_sub_le_one (heightLimit_pos hβ hx (hy i)) (α i)
    have hs_mono_ev : ∀ᶠ N : ℕ in atTop, Monotone (s_N N) := by
      have hpairs : ∀ p : Fin (m + 1) × Fin (m + 1),
          ∀ᶠ N : ℕ in atTop, p.1 ≤ p.2 → s_N N p.1 ≤ s_N N p.2 := by
        rintro ⟨i, j⟩
        rcases lt_or_ge j i with hji | hij
        · exact Filter.Eventually.of_forall fun _ hle ↦ absurd hle (not_le.mpr hji)
        · rcases eq_or_lt_of_le hij with rfl | hlt
          · exact Filter.Eventually.of_forall fun _ _ ↦ le_rfl
          · have hh_lt := strictMonoOn_heightLimit_right hβ hx (hy i) (hy j) (hy_mono hlt)
            exact (eventually_le_of_perturbed_lt hh_lt (hs_bnd i) (hs_bnd j)).mono
              fun _ h _ ↦ h
      exact (eventually_all.mpr hpairs).mono fun N hN i j hij ↦ hN (i, j) hij
    have hsL_ev : ∀ j : Fin m, ∀ᶠ N : ℕ in atTop, s_N N j.castSucc ≤ L_N N := fun j ↦
      eventually_le_of_perturbed_lt (heightLimit_lt_left hβ hx (hy j.castSucc))
        (hs_bnd j.castSucc) hL_bnd
    -- Factor 0 limit
    have hlim0 : Tendsto
        (fun N : ℕ ↦
          (Real.sqrt (2 * Real.pi * N) / sigmaBeta β x (y 0)) *
            (mallowsMeasure (1 - β / N) N).real
              {τ | heightFun (K_N N 0) (L_N N) τ = s_N N 0})
        atTop
        (𝓝 (Real.exp (-(sigmaBeta β x (y 0) ^ 2 / 2) * (α 0) ^ 2))) := by
      have h0 := tendsto_perturbed_local_clt hβ (hy 0) hx (α 0) 0
      rw [heightLimit_symm β (y 0) x, sigmaBeta_symm β (y 0) x, muBeta_def,
        mul_zero, sub_zero] at h0
      simpa only [K_N, L_N, s_N, zero_mul, add_zero] using h0
    -- Factor j.succ limits for j : Fin m
    have hlim_succ : ∀ j : Fin m, Tendsto
        (fun N : ℕ ↦
          (Real.sqrt (2 * Real.pi * N) *
              (Real.sqrt (1 - wParam β (y j.castSucc) / wParam β (y j.succ)) /
                sigmaBeta β x (y j.succ))) *
            (mallowsMeasure (1 - β / N) (N - K_N N j.castSucc)).real
              {τ | heightFun (K_N N j.succ - K_N N j.castSucc)
                (L_N N - s_N N j.castSucc) τ = s_N N j.succ - s_N N j.castSucc})
        atTop
        (𝓝 (Real.exp (-(1 / 2) *
          ((sigmaBeta β x (y j.succ) ^ 2 /
              (1 - wParam β (y j.castSucc) / wParam β (y j.succ))) *
            (α j.succ - (sigmaBeta β x (y j.castSucc) / sigmaBeta β x (y j.succ)) *
              Real.sqrt (wParam β (y j.castSucc) / wParam β (y j.succ)) *
              α j.castSucc) ^ 2)))) := by
      intro j
      set j₀ := j.castSucc
      set j₁ := j.succ
      have hj_lt : y j₀ < y j₁ := hy_mono j.castSucc_lt_succ
      set θ := 1 - y j₀
      have hθ0 : 0 < θ := sub_pos.mpr (hy j₀).2
      have hθ_mem : θ ∈ Ioc (0 : ℝ) 1 := ⟨hθ0, by linarith [(hy j₀).1]⟩
      set u' := (y j₁ - y j₀) / θ
      set v' := (x - heightLimit β x (y j₀)) / θ
      have hu' : u' ∈ Ioo (0 : ℝ) 1 := shift_right_mem_Ioo (hy j₀) (hy j₁) hj_lt
      have hv' : v' ∈ Ioo (0 : ℝ) 1 := shift_left_mem_Ioo hβ hx (hy j₀)
      set α' := (α j₁ - α j₀) / Real.sqrt θ
      set γ' := -α j₀ / Real.sqrt θ
      have hM_j : ∀ᶠ N : ℕ in atTop, |((N - K_N N j₀ : ℕ) : ℝ) - θ * N| ≤ 2 := by
        filter_upwards [hK_bnd j₀] with N hKN
        have hKle : K_N N j₀ ≤ N := Nat.floor_le_of_le (by nlinarith [(hy j₀).2])
        rw [Nat.cast_sub hKle, show ((N : ℝ) - K_N N j₀) - θ * N =
          -((K_N N j₀ : ℝ) - (y j₀ * N + 0 * Real.sqrt N)) by dsimp only [θ]; ring, abs_neg]
        linarith
      have hL_j : ∀ᶠ N : ℕ in atTop,
          |((K_N N j₁ - K_N N j₀ : ℕ) : ℝ) - θ * u' * N| ≤ 2 := by
        filter_upwards [hK_bnd j₁, hK_bnd j₀] with N hK1 hK0
        have hKle : K_N N j₀ ≤ K_N N j₁ := Nat.floor_mono (by nlinarith [hj_lt])
        rw [Nat.cast_sub hKle, show θ * u' * N = y j₁ * N - y j₀ * N by
            dsimp only [u']; field_simp [hθ0.ne'],
          show ((K_N N j₁ : ℝ) - K_N N j₀) - (y j₁ * N - y j₀ * N) =
            ((K_N N j₁ : ℝ) - (y j₁ * N + 0 * Real.sqrt N)) -
              ((K_N N j₀ : ℝ) - (y j₀ * N + 0 * Real.sqrt N)) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hK_j : ∀ᶠ N : ℕ in atTop,
          |((L_N N - s_N N j₀ : ℕ) : ℝ) - (θ * v' * N + γ' * Real.sqrt (θ * N))| ≤ 2 := by
        filter_upwards [hsL_ev j, hL_bnd, hs_bnd j₀] with N hle hLN hs0
        have hsθ : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
        rw [Nat.cast_sub hle, Real.sqrt_mul hθ0.le,
          show θ * v' * N + γ' * (Real.sqrt θ * Real.sqrt N) =
            x * N - (heightLimit β x (y j₀) * N + α j₀ * Real.sqrt N) by
            dsimp only [v', γ']; field_simp [hθ0.ne', hsθ]; ring,
          show ((L_N N : ℝ) - s_N N j₀) -
              (x * N - (heightLimit β x (y j₀) * N + α j₀ * Real.sqrt N)) =
            ((L_N N : ℝ) - (x * N + 0 * Real.sqrt N)) -
              ((s_N N j₀ : ℝ) - (heightLimit β x (y j₀) * N + α j₀ * Real.sqrt N)) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hs_j : ∀ᶠ N : ℕ in atTop,
          |((s_N N j₁ - s_N N j₀ : ℕ) : ℝ) -
            (θ * heightLimit (β * θ) u' v' * N + α' * Real.sqrt (θ * N))| ≤ 2 := by
        filter_upwards [hs_mono_ev, hs_bnd j₁, hs_bnd j₀] with N hmono hs1 hs0
        have hle : s_N N j₀ ≤ s_N N j₁ := hmono j.castSucc_le_succ
        have hsθ : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
        rw [Nat.cast_sub hle, Real.sqrt_mul hθ0.le,
          heightLimit_shift_symm hβ hx (hy j₀) (hy j₁) hj_lt,
          show θ * ((heightLimit β x (y j₁) - heightLimit β x (y j₀)) / θ) * N +
              α' * (Real.sqrt θ * Real.sqrt N) =
            (heightLimit β x (y j₁) * N + α j₁ * Real.sqrt N) -
              (heightLimit β x (y j₀) * N + α j₀ * Real.sqrt N) by
            dsimp only [α']; field_simp [hθ0.ne', hsθ]; ring,
          show ((s_N N j₁ : ℝ) - s_N N j₀) -
              ((heightLimit β x (y j₁) * N + α j₁ * Real.sqrt N) -
                (heightLimit β x (y j₀) * N + α j₀ * Real.sqrt N)) =
            ((s_N N j₁ : ℝ) - (heightLimit β x (y j₁) * N + α j₁ * Real.sqrt N)) -
              ((s_N N j₀ : ℝ) - (heightLimit β x (y j₀) * N + α j₀ * Real.sqrt N)) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hraw := tendsto_scaled_perturbed_heightFun hβ hθ_mem hu' hv' α' γ'
        (by norm_num : (0 : ℝ) ≤ 2) hM_j hL_j hK_j hs_j
      rw [shifted_exponent_eq hβ hx (hy j₀) (hy j₁) hj_lt (α j₀) (α j₁)] at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      congr 1
      rw [show 2 * Real.pi * θ * N = (2 * Real.pi * N) * θ by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * N), mul_div_assoc,
        shifted_prefactor_eq hβ hx (hy j₀) (hy j₁) hj_lt]
    -- Combine factor 0 and the product over Fin m
    have hprod_succ : Tendsto
        (fun N : ℕ ↦ ∏ j : Fin m,
          (Real.sqrt (2 * Real.pi * N) *
              (Real.sqrt (1 - wParam β (y j.castSucc) / wParam β (y j.succ)) /
                sigmaBeta β x (y j.succ))) *
            (mallowsMeasure (1 - β / N) (N - K_N N j.castSucc)).real
              {τ | heightFun (K_N N j.succ - K_N N j.castSucc)
                (L_N N - s_N N j.castSucc) τ = s_N N j.succ - s_N N j.castSucc})
        atTop
        (𝓝 (∏ j : Fin m, Real.exp (-(1 / 2) *
          ((sigmaBeta β x (y j.succ) ^ 2 /
              (1 - wParam β (y j.castSucc) / wParam β (y j.succ))) *
            (α j.succ - (sigmaBeta β x (y j.castSucc) / sigmaBeta β x (y j.succ)) *
              Real.sqrt (wParam β (y j.castSucc) / wParam β (y j.succ)) *
              α j.castSucc) ^ 2)))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ hlim_succ j
    have hcomb := hlim0.mul hprod_succ
    -- Match the limit value with exp(-(α ⬝ᵥ C⁻¹ α) / 2)
    have hw_pos : ∀ i : Fin (m + 1), 0 < wParam β (y i) := fun i ↦ wParam_pos hβ (hy i)
    have hw_mono : StrictMono (fun i : Fin (m + 1) ↦ wParam β (y i)) :=
      fun i j hij ↦ strictMonoOn_wParam hβ (hy i) (hy j) (hy_mono hij)
    have hs_pos : ∀ i : Fin (m + 1), 0 < sigmaBeta β x (y i) :=
      fun i ↦ sigmaBeta_pos hβ hx (hy i)
    have hlim_eq :
        Real.exp (-(sigmaBeta β x (y 0) ^ 2 / 2) * (α 0) ^ 2) *
          (∏ j : Fin m, Real.exp (-(1 / 2) *
            ((sigmaBeta β x (y j.succ) ^ 2 /
                (1 - wParam β (y j.castSucc) / wParam β (y j.succ))) *
              (α j.succ - (sigmaBeta β x (y j.castSucc) / sigmaBeta β x (y j.succ)) *
                Real.sqrt (wParam β (y j.castSucc) / wParam β (y j.succ)) *
                α j.castSucc) ^ 2))) =
        Real.exp (-(α ⬝ᵥ (multiPointCovMatrix β x y)⁻¹.mulVec α) / 2) := by
      rw [← Real.exp_sum, ← Real.exp_add, multiPointCovMatrix_def,
        quadForm_inv_scaledMinMatrix (Nat.succ_pos m) hw_pos hw_mono hs_pos α]
      congr 1
      have h0_eq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
      have hsum_eq :
          (∑ j : Fin m,
            -(1 / 2) *
              ((sigmaBeta β x (y j.succ) ^ 2 /
                  (1 - wParam β (y j.castSucc) / wParam β (y j.succ))) *
                (α j.succ - (sigmaBeta β x (y j.castSucc) / sigmaBeta β x (y j.succ)) *
                  Real.sqrt (wParam β (y j.castSucc) / wParam β (y j.succ)) *
                  α j.castSucc) ^ 2)) =
          -(1 / 2) * ∑ i : Fin (m + 1 - 1),
            (sigmaBeta β x (y ⟨i.val + 1, by omega⟩) ^ 2 /
              (1 - wParam β (y ⟨i.val, by omega⟩) / wParam β (y ⟨i.val + 1, by omega⟩))) *
            (α ⟨i.val + 1, by omega⟩ -
              (sigmaBeta β x (y ⟨i.val, by omega⟩) /
                sigmaBeta β x (y ⟨i.val + 1, by omega⟩)) *
              Real.sqrt (wParam β (y ⟨i.val, by omega⟩) /
                wParam β (y ⟨i.val + 1, by omega⟩)) *
              α ⟨i.val, by omega⟩) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h0_eq, hsum_eq]
      ring
    -- Match the prefactor product with (√(2πN))^(m+1) * √(det C)
    have hdet_sqrt :
        Real.sqrt (multiPointCovMatrix β x y).det =
          (sigmaBeta β x (y 0))⁻¹ *
            ∏ j : Fin m,
              (Real.sqrt (1 - wParam β (y j.castSucc) / wParam β (y j.succ)) /
                sigmaBeta β x (y j.succ)) := by
      rw [multiPointCovMatrix_def, det_scaledMinMatrix (Nat.succ_pos m) hw_pos]
      have hp1_nn : 0 ≤ ∏ i : Fin (m + 1), (sigmaBeta β x (y i) ^ 2)⁻¹ :=
        Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (sq_nonneg _)
      have hp2_nn : ∀ j : Fin (m + 1 - 1),
          0 ≤ 1 - wParam β (y ⟨j.val, by omega⟩) / wParam β (y ⟨j.val + 1, by omega⟩) :=
        fun j ↦ sub_nonneg.mpr ((div_le_one (hw_pos j.succ)).mpr
          (hw_mono j.castSucc_lt_succ).le)
      rw [Real.sqrt_mul hp1_nn, Real.sqrt_prod _ fun i _ ↦ inv_nonneg.mpr (sq_nonneg _),
        Real.sqrt_prod _ fun j _ ↦ hp2_nn j, Fin.prod_univ_succ]
      have hsq_inv : ∀ i : Fin (m + 1),
          Real.sqrt ((sigmaBeta β x (y i) ^ 2)⁻¹) = (sigmaBeta β x (y i))⁻¹ := fun i ↦ by
        rw [Real.sqrt_inv, Real.sqrt_sq (hs_pos i).le]
      have hcast_prod :
          (∏ x_1 : Fin (m + 1 - 1),
              Real.sqrt (1 - wParam β (y ⟨x_1.val, by omega⟩) /
                wParam β (y ⟨x_1.val + 1, by omega⟩))) =
            ∏ j : Fin m,
              Real.sqrt (1 - wParam β (y j.castSucc) / wParam β (y j.succ)) := rfl
      rw [hcast_prod]
      simp_rw [hsq_inv, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil β)), hs_mono_ev] with N hN hs_mono
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hβN : β ≤ (N : ℝ) :=
      (Nat.le_ceil β).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hq0 : 0 ≤ 1 - β / (N : ℝ) := by rw [sub_nonneg, div_le_one hNpos]; exact hβN
    have hq1 : 1 - β / (N : ℝ) < 1 := by rw [sub_lt_self_iff]; positivity
    have hLN_le : L_N N ≤ N := Nat.floor_le_of_le (by nlinarith [hx.2])
    have hKN_le : ∀ i, K_N N i ≤ N := fun i ↦ Nat.floor_le_of_le (by nlinarith [(hy i).2])
    have hKN_mono : Monotone (K_N N) := fun i j hij ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_right (hy_mono.monotone hij) hNpos.le)
    have hfac :
        (mallowsMeasure (1 - β / N) N).real
            {w | ∀ i : Fin (m + 1),
              heightFun (Nat.floor (x * N)) (Nat.floor (y i * N)) w =
                Nat.floor (heightLimit β x (y i) * N + α i * Real.sqrt N)} =
          (mallowsMeasure (1 - β / N) N).real
              {τ | heightFun (K_N N 0) (L_N N) τ = s_N N 0} *
            ∏ j : Fin m,
              (mallowsMeasure (1 - β / N) (N - K_N N j.castSucc)).real
                {τ | heightFun (K_N N j.succ - K_N N j.castSucc)
                  (L_N N - s_N N j.castSucc) τ = s_N N j.succ - s_N N j.castSucc} := by
      have hf := mallowsMeasure_real_forall_heightFun_eq hq0 hq1 hLN_le hKN_mono hKN_le hs_mono
      rw [Fin.prod_univ_succ] at hf
      exact hf
    rw [hfac, hdet_sqrt, pow_succ', div_eq_mul_inv (Real.sqrt (2 * Real.pi * N))]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

end MultiPointCLT

/-! ### Probability-Limit Counterexample and Three-Point Non-Vacuity Check -/

section ErrataAndNonVacuity

/-- At $r = 2$, $\beta = 1$, $x = 1/2$, $y = (1/4, 1/2)$, and $\alpha = 0$, the sign-flipped
literal $2 \times 2$ covariance matrix $C_{\mathrm{flipped}}$ with off-diagonal entry
$\sqrt{w_1(1/4) / (\sigma_1(1/2, 1/4)^2 \sigma_1(1/2, 1/2)^2)}$ has strictly positive radicand
and strictly positive determinant (with zero square-root totalization), yet the scaled Mallows
joint probability converges to $\sqrt{(1 - w_1(1/4)) / (1 - w_1(1/4) / w_1(1/2))} > 1 = e^0$,
so it does not converge to $e^0$. -/
theorem paper_flipped_multiPoint_clt_limit_ne :
    let y : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let rad : ℝ :=
      wParam 1 (1 / 4) /
        (sigmaBeta 1 (1 / 2) (1 / 4) ^ 2 * sigmaBeta 1 (1 / 2) (1 / 2) ^ 2)
    let C_flipped : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = j then (sigmaBeta 1 (1 / 2) (y i) ^ 2)⁻¹ else Real.sqrt rad
    let limVal : ℝ :=
      Real.sqrt ((1 - wParam 1 (1 / 4)) / (1 - wParam 1 (1 / 4) / wParam 1 (1 / 2)))
    let seq : ℕ → ℝ := fun N ↦
      (Real.sqrt (2 * Real.pi * N)) ^ 2 * Real.sqrt C_flipped.det *
        (mallowsMeasure (1 - 1 / (N : ℝ)) N).real
          {w | ∀ i : Fin 2,
            heightFun (Nat.floor ((1 / 2 : ℝ) * N)) (Nat.floor (y i * N)) w =
              Nat.floor (heightLimit 1 (1 / 2) (y i) * N)}
    0 < rad ∧ 0 < C_flipped.det ∧ Tendsto seq atTop (𝓝 limVal) ∧
      Real.exp 0 < limVal ∧ ¬ Tendsto seq atTop (𝓝 (Real.exp 0)) := by
  intro y rad C_flipped limVal seq
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy0_mem : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy1_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := hx
  have hy : ∀ i : Fin 2, y i ∈ Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num [y]
  have hy_mono : StrictMono y := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    rw [hi, hj]
    norm_num [y]
  have hw1_pos : 0 < wParam 1 (1 / 4) := wParam_pos hβ hy0_mem
  have hw2_pos : 0 < wParam 1 (1 / 2) := wParam_pos hβ hy1_mem
  have hw12_lt : wParam 1 (1 / 4) < wParam 1 (1 / 2) :=
    strictMonoOn_wParam hβ hy0_mem hy1_mem (by norm_num)
  have hw2_eq : wParam 1 (1 / 2) = Real.exp (-(1 / 2 : ℝ)) := by
    rw [wParam_def]
    have h1 : (-1 : ℝ) * (1 - 1 / 2) = -(1 / 2 : ℝ) := by norm_num
    have h2 : Real.exp (-1 : ℝ) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hd : 1 - Real.exp (-(1 / 2 : ℝ)) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).ne'
    rw [h1, h2]
    field_simp [hd]
  have hw2_lt1 : wParam 1 (1 / 2) < 1 := by
    rw [hw2_eq, Real.exp_lt_one_iff]; norm_num
  have hw1_lt1 : wParam 1 (1 / 4) < 1 := hw12_lt.trans hw2_lt1
  have hs1_pos : 0 < sigmaBeta 1 (1 / 2) (1 / 4) := sigmaBeta_pos hβ hx hy0_mem
  have hs2_pos : 0 < sigmaBeta 1 (1 / 2) (1 / 2) := sigmaBeta_pos hβ hx hy1_mem
  have hrad_pos : 0 < rad := by dsimp only [rad]; positivity
  have hdet_flip_eq : C_flipped.det =
      (sigmaBeta 1 (1 / 2) (1 / 4) ^ 2)⁻¹ * (sigmaBeta 1 (1 / 2) (1 / 2) ^ 2)⁻¹ *
        (1 - wParam 1 (1 / 4)) := by
    have h00 : C_flipped 0 0 = (sigmaBeta 1 (1 / 2) (1 / 4) ^ 2)⁻¹ := by simp [C_flipped, y]
    have h11 : C_flipped 1 1 = (sigmaBeta 1 (1 / 2) (1 / 2) ^ 2)⁻¹ := by simp [C_flipped, y]
    have h01 : C_flipped 0 1 = Real.sqrt rad := by simp [C_flipped]
    have h10 : C_flipped 1 0 = Real.sqrt rad := by simp [C_flipped]
    rw [Matrix.det_fin_two, h00, h11, h01, h10, ← sq (Real.sqrt rad),
      Real.sq_sqrt hrad_pos.le]
    dsimp only [rad]
    field_simp [hs1_pos.ne', hs2_pos.ne']
  have hdet_flip_pos : 0 < C_flipped.det := by
    rw [hdet_flip_eq]
    have : 0 < 1 - wParam 1 (1 / 4) := sub_pos.mpr hw1_lt1
    positivity
  have hdet_true_eq : (multiPointCovMatrix 1 (1 / 2) y).det =
      (sigmaBeta 1 (1 / 2) (1 / 4) ^ 2)⁻¹ * (sigmaBeta 1 (1 / 2) (1 / 2) ^ 2)⁻¹ *
        (1 - wParam 1 (1 / 4) / wParam 1 (1 / 2)) := by
    rw [multiPointCovMatrix_def, det_scaledMinMatrix (by norm_num : 0 < 2)
      (fun i ↦ wParam_pos hβ (hy i)), Fin.prod_univ_two, Fin.prod_univ_one]
    simp [y]
  have hdet_true_pos : 0 < (multiPointCovMatrix 1 (1 / 2) y).det :=
    det_multiPointCovMatrix_pos hβ hx hy hy_mono
  have hratio : Real.sqrt C_flipped.det / Real.sqrt (multiPointCovMatrix 1 (1 / 2) y).det =
      limVal := by
    rw [← Real.sqrt_div hdet_flip_pos.le, hdet_flip_eq, hdet_true_eq]
    dsimp only [limVal]
    congr 1
    have hscale_ne : (sigmaBeta 1 (1 / 2) (1 / 4) ^ 2)⁻¹ *
        (sigmaBeta 1 (1 / 2) (1 / 2) ^ 2)⁻¹ ≠ 0 := by positivity
    exact mul_div_mul_left _ _ hscale_ne
  have hclt0 := tendsto_multiPoint_local_clt hβ hx hy hy_mono (0 : Fin 2 → ℝ)
  simp only [Pi.zero_apply, zero_mul, add_zero, Matrix.mulVec_zero, dotProduct_zero,
    neg_zero, zero_div, Real.exp_zero] at hclt0
  have hseq_tend : Tendsto seq atTop (𝓝 limVal) := by
    have hm := hclt0.const_mul
      (Real.sqrt C_flipped.det / Real.sqrt (multiPointCovMatrix 1 (1 / 2) y).det)
    rw [hratio, mul_one] at hm
    refine hm.congr fun N ↦ ?_
    dsimp only [seq]
    rw [← hratio]
    have hsq_ne : Real.sqrt (multiPointCovMatrix 1 (1 / 2) y).det ≠ 0 :=
      (Real.sqrt_pos.mpr hdet_true_pos).ne'
    field_simp [hsq_ne]
  have hlim_gt : Real.exp 0 < limVal := by
    rw [Real.exp_zero]
    dsimp only [limVal]
    have h1w12 : 0 < 1 - wParam 1 (1 / 4) / wParam 1 (1 / 2) :=
      sub_pos.mpr ((div_lt_one hw2_pos).mpr hw12_lt)
    have hw_div_gt : wParam 1 (1 / 4) < wParam 1 (1 / 4) / wParam 1 (1 / 2) :=
      (lt_div_iff₀ hw2_pos).mpr (by nlinarith)
    have hgt1 : 1 < (1 - wParam 1 (1 / 4)) / (1 - wParam 1 (1 / 4) / wParam 1 (1 / 2)) :=
      (one_lt_div h1w12).mpr (by linarith)
    exact Real.lt_sqrt_of_sq_lt (by simpa only [one_pow] using hgt1)
  have hnot_tend : ¬ Tendsto seq atTop (𝓝 (Real.exp 0)) := fun h0 ↦
    hlim_gt.ne (tendsto_nhds_unique h0 hseq_tend)
  exact ⟨hrad_pos, hdet_flip_pos, hseq_tend, hlim_gt, hnot_tend⟩

/-- Shared-carrier instantiation on `sigmaBeta`: for all $\beta > 0$ and $x, y_1, y_2 \in (0, 1)$,
the literal off-diagonal radicand in Section 4.4 of `main.tex` is strictly negative. -/
theorem paper_multiPoint_offdiag_radicand_neg {β x y₁ y₂ : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) :
    (Real.exp (-β) - Real.exp (-β * (1 - y₁))) /
      ((1 - Real.exp (-β * (1 - y₁))) * sigmaBeta β x y₁ ^ 2 * sigmaBeta β x y₂ ^ 2) < 0 := by
  have hbase := paper_offdiag_radicand_neg hβ hy₁.1 hy₁.2
  have hs₁ : 0 < sigmaBeta β x y₁ ^ 2 := sq_pos_of_pos (sigmaBeta_pos hβ hx hy₁)
  have hs₂ : 0 < sigmaBeta β x y₂ ^ 2 := sq_pos_of_pos (sigmaBeta_pos hβ hx hy₂)
  have hrew : (Real.exp (-β) - Real.exp (-β * (1 - y₁))) /
      ((1 - Real.exp (-β * (1 - y₁))) * sigmaBeta β x y₁ ^ 2 * sigmaBeta β x y₂ ^ 2) =
    ((Real.exp (-β) - Real.exp (-β * (1 - y₁))) / (1 - Real.exp (-β * (1 - y₁)))) /
      (sigmaBeta β x y₁ ^ 2 * sigmaBeta β x y₂ ^ 2) := by
    rw [div_div, mul_assoc]
  rw [hrew]
  exact div_neg_of_neg_of_pos hbase (mul_pos hs₁ hs₂)

/-- Shared-carrier instantiation on `sigmaBeta`: at $\beta = 1$, $y_1 = 3 / 4$, and any
$x \in (0, 1)$, $y_2 \in (3 / 4, 1)$, the $2 \times 2$ matrix with diagonal $\sigma_1(x, y_i)^{-2}$
and flipped-sign unnormalized off-diagonal entry has strictly negative determinant. -/
theorem paper_flipped_multiPoint_det_neg {x y₂ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Ioo (3 / 4 : ℝ) 1) :
    let s₁ := sigmaBeta 1 x (3 / 4)
    let s₂ := sigmaBeta 1 x y₂
    let off := Real.sqrt
      ((Real.exp (-1 * (1 - (3 / 4 : ℝ))) - Real.exp (-1)) /
        ((1 - Real.exp (-1 * (1 - (3 / 4 : ℝ)))) * s₁ ^ 2 * s₂ ^ 2))
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (s₁ ^ 2)⁻¹
      else if i = 1 ∧ j = 1 then (s₂ ^ 2)⁻¹
      else off).det < 0 :=
  paper_flipped_offdiag_det_neg
    (sigmaBeta_pos zero_lt_one hx ⟨by norm_num, by norm_num⟩)
    (sigmaBeta_pos zero_lt_one hx ⟨lt_trans (by norm_num) hy₂.1, hy₂.2⟩)

/-- Shared-carrier instantiation on `sigmaBeta`: for every $r \ge 1$, $\beta > 0$, $x \in (0, 1)$,
and strictly increasing $y : \mathrm{Fin}\;r \to (0, 1)$, the literal determinant formula in
Section 4.4 of `main.tex` is strictly negative. -/
theorem paper_multiPoint_det_formula_neg {r : ℕ} (hr : 0 < r) {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) {y : Fin r → ℝ} (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) :
    let f : ℝ → ℝ := fun t ↦
      (Real.exp (-β) - Real.exp (-β * (1 - t))) / (1 - Real.exp (-β * (1 - t)))
    f (y ⟨0, hr⟩) *
      (∏ i : Fin (r - 1), (f (y ⟨i.val, by omega⟩) - f (y ⟨i.val + 1, by omega⟩))) *
      (∏ i : Fin r, (sigmaBeta β x (y i) ^ 2)⁻¹) < 0 :=
  paper_det_formula_neg hr hβ (fun i ↦ (hy i).1) (fun i ↦ (hy i).2) hy_mono
    (fun i ↦ sigmaBeta_pos hβ hx (hy i))

/-- Three-point intended-domain non-vacuity check for `tendsto_multiPoint_local_clt` at
$r = 3$, $\beta = 1$, $x = 1/2$, $y = (1/4, 1/2, 3/4)$, and $\alpha = (1, -1, 1/2)$: all
domain hypotheses hold jointly, $\det C > 0$, the inverse-covariance quadratic form is strictly
positive, the Gaussian limit lies in $(0, 1)$, and the rescaled three-point Mallows probability
converges to that limit. -/
theorem multiPoint_clt_nonvacuous_three :
    let y : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let α : Fin 3 → ℝ := ![1, -1, 1 / 2]
    let C : Matrix (Fin 3) (Fin 3) ℝ := multiPointCovMatrix 1 (1 / 2) y
    StrictMono y ∧ (∀ i, y i ∈ Ioo (0 : ℝ) 1) ∧ 0 < C.det ∧
      0 < α ⬝ᵥ C⁻¹.mulVec α ∧
      0 < Real.exp (-(α ⬝ᵥ C⁻¹.mulVec α) / 2) ∧
      Tendsto
        (fun N : ℕ ↦
          (Real.sqrt (2 * Real.pi * N)) ^ 3 * Real.sqrt C.det *
            (mallowsMeasure (1 - 1 / (N : ℝ)) N).real
              {w | ∀ i : Fin 3,
                heightFun (Nat.floor ((1 / 2 : ℝ) * N)) (Nat.floor (y i * N)) w =
                  Nat.floor (heightLimit 1 (1 / 2) (y i) * N + α i * Real.sqrt N)})
        atTop
        (𝓝 (Real.exp (-(α ⬝ᵥ C⁻¹.mulVec α) / 2))) := by
  intro y α C
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy : ∀ i : Fin 3, y i ∈ Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num [y]
  have hy_mono : StrictMono y := by
    intro i j hij
    have hlt : i.val < j.val := hij
    rcases (show (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) by
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2)
        by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [y]
    · norm_num [y]
    · norm_num [y]
  have hdet : 0 < C.det := det_multiPointCovMatrix_pos hβ hx hy hy_mono
  have hw_pos : ∀ i : Fin 3, 0 < wParam 1 (y i) := fun i ↦ wParam_pos hβ (hy i)
  have hw_mono : StrictMono (fun i : Fin 3 ↦ wParam 1 (y i)) :=
    fun i j hij ↦ strictMonoOn_wParam hβ (hy i) (hy j) (hy_mono hij)
  have hs_pos : ∀ i : Fin 3, 0 < sigmaBeta 1 (1 / 2) (y i) :=
    fun i ↦ sigmaBeta_pos hβ hx (hy i)
  have hquad : 0 < α ⬝ᵥ C⁻¹.mulVec α := by
    dsimp only [C]
    rw [multiPointCovMatrix_def, quadForm_inv_scaledMinMatrix (by norm_num : 0 < 3)
      hw_pos hw_mono hs_pos α]
    have h0_pos : 0 < (sigmaBeta 1 (1 / 2) (y ⟨0, by norm_num⟩) * α ⟨0, by norm_num⟩) ^ 2 := by
      have ha0 : α ⟨0, by norm_num⟩ = 1 := rfl
      rw [ha0, mul_one]
      exact sq_pos_of_pos (hs_pos 0)
    have hsum_nn : 0 ≤ ∑ i : Fin 2,
        (sigmaBeta 1 (1 / 2) (y ⟨i.val + 1, by omega⟩) ^ 2 /
          (1 - wParam 1 (y ⟨i.val, by omega⟩) / wParam 1 (y ⟨i.val + 1, by omega⟩))) *
        (α ⟨i.val + 1, by omega⟩ -
          (sigmaBeta 1 (1 / 2) (y ⟨i.val, by omega⟩) /
            sigmaBeta 1 (1 / 2) (y ⟨i.val + 1, by omega⟩)) *
          Real.sqrt (wParam 1 (y ⟨i.val, by omega⟩) / wParam 1 (y ⟨i.val + 1, by omega⟩)) *
          α ⟨i.val, by omega⟩) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
      exact sub_nonneg.mpr ((div_le_one (hw_pos i.succ)).mpr
        (hw_mono i.castSucc_lt_succ).le)
    linarith
  exact ⟨hy_mono, hy, hdet, hquad, Real.exp_pos _,
    tendsto_multiPoint_local_clt hβ hx hy hy_mono α⟩

end ErrataAndNonVacuity

end Papers.arxiv_2409_10415

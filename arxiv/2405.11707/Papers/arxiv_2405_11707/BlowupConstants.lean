module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.InvariantRegion

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Blowup Constants, Comparison Remark 3.1(ii), and Power-ODE Bounds

This module defines the blowup constants and explicit bounds from Section 3 of Shao, Huang, and
O'Regan (`arXiv:2405.11707`), establishes the comparison inequality of Remark 3.1(ii) against
Lian–Wang–Xu (*J. Differential Equations* 269 (2020), Theorem 4.13), and provides the
one-dimensional power-law ODE integration bounds used in Theorems 3.1 and 3.2.

## Main declarations

* `Papers.«arxiv-2405.11707».energyGap`, `Papers.«arxiv-2405.11707».initialEnergyGap`: the energy
  gap $\mathcal{G}(\varphi)$ and initial gap $\mathcal{G}(0)$.
* `Papers.«arxiv-2405.11707».blowupExponentC1`, `Papers.«arxiv-2405.11707».blowupGrowthC2`: the
  blowup exponent $C_1$ (Eq. (3.4)) and exponential growth constant $C_2$ (Eq. (3.5)).
* `Papers.«arxiv-2405.11707».blowupTimeUpperBound`: upper bound on blowup time (Eq. (3.2)).
* `Papers.«arxiv-2405.11707».blowupRateUpperBound`: upper bound on blowup rate (Eq. (3.3),
  without the erroneous leading factor $1/2$; see `README.md#formalization-notes`).
* `Papers.«arxiv-2405.11707».blowupTimeLowerBound`: lower bound on blowup time (Theorem 3.2).
* `Papers.«arxiv-2405.11707».blowupRateLowerBound`: lower bound on blowup rate (Eq. (3.16)).
* `Papers.«arxiv-2405.11707».blowupTimeUpperBound_lt_lian`: Remark 3.1(ii).

## Source correspondence

* `main.tex`: Section 3, Eqs. (3.2)–(3.5), Remark 3.1, Theorem 3.2, and Eq. (3.16).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter intervalIntegral
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section Constants

variable {n : ℕ}

/-- The energy gap $\mathcal{G}(\varphi) = -J(\varphi)$ if $J(u_0) < 0$ and $d - J(\varphi)$
if $0 \le J(u_0) < d$ (Eq. (3.7)). -/
@[expose] def energyGap {Ω : Opens (Space n)} (p : ℝ) (u₀ φ : H10 Ω) : ℝ :=
  if energyJ p u₀ < 0 then - energyJ p φ else mountainPassLevel Ω p - energyJ p φ

/-- The initial energy gap $\mathcal{G}(0) = \mathcal{G}(u_0)$ (Theorem 3.1). -/
@[expose] def initialEnergyGap {Ω : Opens (Space n)} (p : ℝ) (u₀ : H10 Ω) : ℝ :=
  energyGap p u₀ u₀

/-- The blowup exponent constant $C_1$ (Eq. (3.4)):
$C_1 = p$ if $J(u_0) < 0$, and $C_1 = \frac{(\theta_0^p - 1)(p - 2)}{\theta_0^p} + 2$ if
$0 \le J(u_0) < d$. -/
@[expose] def blowupExponentC1 {Ω : Opens (Space n)} (p : ℝ) (u₀ : H10 Ω) : ℝ :=
  if energyJ p u₀ < 0 then p
  else ((thetaZero p u₀ ^ p - 1) * (p - 2)) / (thetaZero p u₀ ^ p) + 2

/-- The exponential growth constant $C_2$ (Eq. (3.5)):
$C_2 = \frac{p - 2}{C_{**} + 1}$ if $J(u_0) < 0$, and
$C_2 = \frac{(p - 2)(\theta_0^2 - 1)}{\theta_0^2 (C_{**} + 1)}$ if $0 \le J(u_0) < d$. -/
@[expose] def blowupGrowthC2 {Ω : Opens (Space n)} (p C_ss : ℝ) (u₀ : H10 Ω) : ℝ :=
  if energyJ p u₀ < 0 then (p - 2) / (C_ss + 1)
  else ((p - 2) * (thetaZero p u₀ ^ 2 - 1)) / (thetaZero p u₀ ^ 2 * (C_ss + 1))

/-- Upper bound for the blowup time (Eq. (3.2)):
$$\frac{1}{C_1 (C_1 - 2) \mathcal{G}(0)} \left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
\|\nabla u_0\|_2^2\right).$$ -/
@[expose] def blowupTimeUpperBound {Ω : Opens (Space n)} (s p : ℝ) (u₀ : H10 Ω) : ℝ :=
  (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) /
    (blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) * initialEnergyGap p u₀)

/-- Upper bound for the blowup rate (Eq. (3.3), without the erroneous leading factor $1/2$):
$$\left[\frac{C_1 (C_1 - 2) \mathcal{G}(0)}{\left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
\|\nabla u_0\|_2^2\right)^{C_1 / 2}}\right]^{\frac{2}{2 - C_1}} (T - t)^{-\frac{2}{C_1 - 2}}.$$ -/
@[expose] def blowupRateUpperBound {Ω : Opens (Space n)} (s p T t : ℝ) (u₀ : H10 Ω) : ℝ :=
  ((blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) * initialEnergyGap p u₀) /
      ((weightedL2Integral s u₀ + gradNorm u₀ ^ 2) ^ (blowupExponentC1 p u₀ / 2))) ^
      (2 / (2 - blowupExponentC1 p u₀)) *
    (T - t) ^ (-(2 / (blowupExponentC1 p u₀ - 2)))

/-- Lower bound for the blowup time (Theorem 3.2):
$$\frac{1}{C_*^p (p - 2)} \left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
\|\nabla u_0\|_2^2\right)^{\frac{2 - p}{2}}.$$ -/
@[expose] def blowupTimeLowerBound {Ω : Opens (Space n)} (s p : ℝ) (u₀ : H10 Ω) : ℝ :=
  (1 / (sobolevConst Ω p ^ p * (p - 2))) *
    (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) ^ ((2 - p) / 2)

/-- Lower bound for the blowup rate (Eq. (3.16)):
$$\frac{1}{C_*^{\frac{2p}{p - 2}} (p - 2)^{\frac{2}{p - 2}}} (T - t)^{-\frac{2}{p - 2}}.$$ -/
@[expose] def blowupRateLowerBound (Ω : Opens (Space n)) (p T t : ℝ) : ℝ :=
  (1 / (sobolevConst Ω p ^ (2 * p / (p - 2)) * (p - 2) ^ (2 / (p - 2)))) *
    (T - t) ^ (-(2 / (p - 2)))

end Constants

section ComparisonRemark

variable {n : ℕ} {Ω : Opens (Space n)}

/-- When $J(u_0) < 0$, the blowup time upper bound reduces to
$\frac{1}{p(p - 2)(-J(u_0))}\left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
\|\nabla u_0\|_2^2\right)$, coinciding with Lian–Wang–Xu (*J. Differential Equations* 269 (2020),
Theorem 4.11). -/
theorem blowupTimeUpperBound_of_energyJ_neg (s p : ℝ) {u₀ : H10 Ω} (hJ₀ : energyJ p u₀ < 0) :
    blowupTimeUpperBound s p u₀ =
      (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) / (p * (p - 2) * (- energyJ p u₀)) := by
  simp [blowupTimeUpperBound, blowupExponentC1, initialEnergyGap, energyGap, hJ₀]

private lemma C1_quad_lower_of_cond {p δ C1 : ℝ} (hp1 : 0 < p - 1) (hp2 : 0 < p - 2)
    (hδ_def : δ = (p - 1) / (p - 2) - Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1))))
    (hC1_gt : p - (p - 2) * δ < C1) :
    p * (p - 2) ^ 2 / (4 * (p - 1)) < C1 * (C1 - 2) := by
  have hp0 : 0 < p := by linarith
  have hδ_mul : (p - 2) * δ = (p - 1) - Real.sqrt (1 + p * (p - 2) ^ 2 / (4 * (p - 1))) := by
    rw [hδ_def]
    have h1 : (p - 2) * ((p - 1) / (p - 2) -
        Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1)))) =
        (p - 1) - (p - 2) * Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1))) := by
      field_simp [hp2.ne']
    rw [h1]
    congr 1
    have hmul_eq : (p - 2) ^ 2 * (1 / (p - 2) ^ 2 + p / (4 * (p - 1))) =
        1 + p * (p - 2) ^ 2 / (4 * (p - 1)) := by
      field_simp [hp2.ne']
    have h2 : (p - 2) * Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1))) =
        Real.sqrt (1 + p * (p - 2) ^ 2 / (4 * (p - 1))) := by
      calc (p - 2) * Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1)))
          = Real.sqrt ((p - 2) ^ 2) * Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1))) := by
              rw [Real.sqrt_sq hp2.le]
        _ = Real.sqrt ((p - 2) ^ 2 * (1 / (p - 2) ^ 2 + p / (4 * (p - 1)))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (1 + p * (p - 2) ^ 2 / (4 * (p - 1))) := by rw [hmul_eq]
    linarith
  have hrad_pos : 0 < 1 + p * (p - 2) ^ 2 / (4 * (p - 1)) := by positivity
  have hC1_sub1 : Real.sqrt (1 + p * (p - 2) ^ 2 / (4 * (p - 1))) < C1 - 1 := by
    linarith [hC1_gt, hδ_mul]
  have hsq : 1 + p * (p - 2) ^ 2 / (4 * (p - 1)) < (C1 - 1) ^ 2 := by
    calc 1 + p * (p - 2) ^ 2 / (4 * (p - 1))
        = (Real.sqrt (1 + p * (p - 2) ^ 2 / (4 * (p - 1)))) ^ 2 :=
          (Real.sq_sqrt hrad_pos.le).symm
      _ < (C1 - 1) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (1 + p * (p - 2) ^ 2 / (4 * (p - 1)))]
  linarith [show (C1 - 1) ^ 2 = C1 * (C1 - 2) + 1 by ring]

private lemma C1_gt_of_cond_aux {Ω : Opens (Space n)}
    {p ε δ : ℝ} (hp0 : 0 < p) (hp2 : 0 < p - 2) (hC_pos : 0 < sobolevConst Ω p)
    {u₀ : H10 Ω} (hJ₀_nonneg : 0 ≤ energyJ p u₀)
    (hd_eq : mountainPassLevel Ω p =
      ((p - 2) / (2 * p)) * sobolevConst Ω p ^ (-(2 * p / (p - 2))))
    (hd_pos : 0 < mountainPassLevel Ω p)
    (hε_ge : energyJ p u₀ / mountainPassLevel Ω p ≤ ε) (hε_lt : ε < 1)
    (hcond : (((1 - ε) * p + 2 * ε) / 2) ^ (-(p / (p - 2))) < δ) :
    p - (p - 2) * δ < blowupExponentC1 p u₀ := by
  set C_star := sobolevConst Ω p
  have hC_pow_pos : 0 < C_star ^ (2 * p / (p - 2)) := Real.rpow_pos_of_pos hC_pos _
  have hC_pow_neg : C_star ^ (-(2 * p / (p - 2))) = (C_star ^ (2 * p / (p - 2)))⁻¹ :=
    Real.rpow_neg hC_pos.le _
  have hbase_eq : p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀ =
      p / 2 - ((p - 2) / 2) * (energyJ p u₀ / mountainPassLevel Ω p) := by
    have h1 : p * C_star ^ (2 * p / (p - 2)) * mountainPassLevel Ω p = (p - 2) / 2 := by
      rw [hd_eq, hC_pow_neg]
      have hinv : C_star ^ (2 * p / (p - 2)) * (C_star ^ (2 * p / (p - 2)))⁻¹ = 1 :=
        mul_inv_cancel₀ hC_pow_pos.ne'
      calc p * C_star ^ (2 * p / (p - 2)) *
            (((p - 2) / (2 * p)) * (C_star ^ (2 * p / (p - 2)))⁻¹)
          = (C_star ^ (2 * p / (p - 2)) * (C_star ^ (2 * p / (p - 2)))⁻¹) *
              (p * ((p - 2) / (2 * p))) := by ring
        _ = p * ((p - 2) / (2 * p)) := by rw [hinv, one_mul]
        _ = (p - 2) / 2 := by field_simp [hp0.ne']
    calc p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀
        = p / 2 - (p * C_star ^ (2 * p / (p - 2)) * mountainPassLevel Ω p) *
            (energyJ p u₀ / mountainPassLevel Ω p) := by
            field_simp [hd_pos.ne']
      _ = p / 2 - ((p - 2) / 2) * (energyJ p u₀ / mountainPassLevel Ω p) := by rw [h1]
  let A : ℝ := ((1 - ε) * p + 2 * ε) / 2
  have hA_gt1 : 1 < A := by
    dsimp [A]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hbase_ge_A : A ≤ p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀ := by
    rw [hbase_eq]; dsimp [A]; nlinarith
  have hbase_pos : 0 < p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀ := by linarith
  have hθ₀_pos : 0 < thetaZero p u₀ := by
    dsimp [thetaZero]
    exact Real.rpow_pos_of_pos hbase_pos _
  have hθ₀_pow_p2 : thetaZero p u₀ ^ (p - 2) =
      p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀ := by
    dsimp [thetaZero]
    rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hp2.ne', Real.rpow_one]
  have hθ₀_neg_p : thetaZero p u₀ ^ (-p) ≤ A ^ (-(p / (p - 2))) := by
    have h1 : thetaZero p u₀ ^ (-p) = (thetaZero p u₀ ^ (p - 2)) ^ (-(p / (p - 2))) := by
      rw [← Real.rpow_mul hθ₀_pos.le]
      congr 1
      field_simp [hp2.ne']
    rw [h1, hθ₀_pow_p2]
    have hnonpos : -(p / (p - 2)) ≤ 0 := by linarith [div_pos hp0 hp2]
    exact Real.rpow_le_rpow_of_nonpos hA_pos hbase_ge_A hnonpos
  have hnot_lt : ¬ energyJ p u₀ < 0 := not_lt.2 hJ₀_nonneg
  have hC1_eq : blowupExponentC1 p u₀ = p - (p - 2) * thetaZero p u₀ ^ (-p) := by
    simp only [blowupExponentC1, hnot_lt, ↓reduceIte]
    rw [Real.rpow_neg hθ₀_pos.le]
    have hne : thetaZero p u₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos hθ₀_pos _).ne'
    field_simp [hne]
    ring
  rw [hC1_eq]
  have hmul : (p - 2) * thetaZero p u₀ ^ (-p) < (p - 2) * δ :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt hθ₀_neg_p hcond) hp2
  linarith

/-- When $0 < J(u_0) < d$ and $\varepsilon \in [J(u_0)/d, 1)$ satisfies
$$\left[\frac{(1 - \varepsilon)p + 2\varepsilon}{2}\right]^{-\frac{p}{p - 2}} <
\frac{p - 1}{p - 2} - \left[\frac{1}{(p - 2)^2} + \frac{p}{4(p - 1)}\right]^{\frac{1}{2}},$$
the blowup time upper bound (Eq. (3.2)) is strictly smaller than the concavity-method bound
$\frac{4(p - 1)\left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx + \|\nabla u_0\|_2^2\right)}
{p(p - 2)^2(d - J(u_0))}$ of Lian–Wang–Xu (*J. Differential Equations* 269 (2020), Theorem 4.13). -/
theorem blowupTimeUpperBound_lt_lian
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p ε : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω}
    (hJ₀_pos : 0 < energyJ p u₀)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hε_ge : energyJ p u₀ / mountainPassLevel Ω p ≤ ε)
    (hε_lt : ε < 1)
    (hcond : (((1 - ε) * p + 2 * ε) / 2) ^ (-(p / (p - 2))) <
      (p - 1) / (p - 2) - Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1)))) :
    blowupTimeUpperBound s p u₀ <
      (4 * (p - 1) * (weightedL2Integral s u₀ + gradNorm u₀ ^ 2)) /
        (p * (p - 2) ^ 2 * (mountainPassLevel Ω p - energyJ p u₀)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hC_pos : 0 < sobolevConst Ω p := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hd_eq : mountainPassLevel Ω p =
      ((p - 2) / (2 * p)) * sobolevConst Ω p ^ (-(2 * p / (p - 2))) :=
    mountainPassLevel_eq hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hd_pos : 0 < mountainPassLevel Ω p := by
    rw [hd_eq]; positivity
  have hnot_lt : ¬ energyJ p u₀ < 0 := not_lt.2 hJ₀_pos.le
  have hG0 : initialEnergyGap p u₀ = mountainPassLevel Ω p - energyJ p u₀ := by
    simp [initialEnergyGap, energyGap, hnot_lt]
  have hG0_pos : 0 < initialEnergyGap p u₀ := by linarith
  set δ : ℝ := (p - 1) / (p - 2) - Real.sqrt (1 / (p - 2) ^ 2 + p / (4 * (p - 1)))
  have hC1_gt : p - (p - 2) * δ < blowupExponentC1 p u₀ :=
    C1_gt_of_cond_aux hp0 hp2 hC_pos hJ₀_pos.le hd_eq hd_pos hε_ge hε_lt hcond
  have hC1_quad : p * (p - 2) ^ 2 / (4 * (p - 1)) <
      blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) :=
    C1_quad_lower_of_cond hp1 hp2 rfl hC1_gt
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    subst h
    rw [energyJ_zero hp0] at hJ₀_pos
    exact lt_irrefl 0 hJ₀_pos
  have hH0_pos : 0 < weightedL2Integral s u₀ + gradNorm u₀ ^ 2 := by
    have hg0 : gradNorm u₀ ≠ 0 := fun h ↦ hu₀_ne (eq_zero_of_gradNorm_eq_zero (by omega) hΩ_bdd h)
    linarith [weightedL2Integral_nonneg s u₀, sq_pos_of_ne_zero hg0]
  have hdenom_lt : p * (p - 2) ^ 2 * (mountainPassLevel Ω p - energyJ p u₀) <
      4 * (p - 1) *
        (blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) * initialEnergyGap p u₀) := by
    have h1 : p * (p - 2) ^ 2 <
        4 * (p - 1) * (blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2)) := by
      have hm := mul_lt_mul_of_pos_left hC1_quad (by positivity : 0 < 4 * (p - 1))
      have hlhs : 4 * (p - 1) * (p * (p - 2) ^ 2 / (4 * (p - 1))) = p * (p - 2) ^ 2 := by
        field_simp [hp1.ne']
      linarith
    have hm2 := mul_lt_mul_of_pos_right h1 hG0_pos
    rw [hG0] at hm2 ⊢
    linarith [show 4 * (p - 1) * (blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2)) *
        (mountainPassLevel Ω p - energyJ p u₀) =
      4 * (p - 1) * (blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) *
        (mountainPassLevel Ω p - energyJ p u₀)) by ring]
  dsimp [blowupTimeUpperBound]
  have hd1 : 0 < blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) * initialEnergyGap p u₀ := by
    have hC1_prod_pos : 0 < blowupExponentC1 p u₀ * (blowupExponentC1 p u₀ - 2) :=
      lt_trans (by positivity) hC1_quad
    positivity
  have hd2 : 0 < p * (p - 2) ^ 2 * (mountainPassLevel Ω p - energyJ p u₀) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

end ComparisonRemark

section PowerODEHelpers

/-- Power-law ODE lower comparison: if $H > 0$ is continuous on $[a, b]$, differentiable on $(a, b)$
with continuous derivative $H'(\tau) \ge K H(\tau)^\alpha$ ($\alpha > 1$), then
$H(b)^{1 - \alpha} + (\alpha - 1) K (b - a) \le H(a)^{1 - \alpha}$. -/
theorem ode_rpow_lower_bound {a b α K : ℝ} (hab : a ≤ b) (hα : 1 < α)
    {H H' : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc a b))
    (hH_pos : ∀ τ ∈ Icc a b, 0 < H τ)
    (hH_deriv : ∀ τ ∈ Ioo a b, HasDerivAt H (H' τ) τ)
    (hH'_cont : ContinuousOn H' (Icc a b))
    (h_ineq : ∀ τ ∈ Ioo a b, K * (H τ) ^ α ≤ H' τ) :
    (H b) ^ (1 - α) + (α - 1) * K * (b - a) ≤ (H a) ^ (1 - α) := by
  let Ψ : ℝ → ℝ := fun τ ↦ (H τ) ^ (1 - α)
  let Ψ' : ℝ → ℝ := fun τ ↦ (1 - α) * (H τ) ^ (-α) * H' τ
  have hΨ_cont : ContinuousOn Ψ (Icc a b) :=
    hH_cont.rpow_const fun τ hτ ↦ Or.inl (hH_pos τ hτ).ne'
  have hΨ'_cont : ContinuousOn Ψ' (Icc a b) :=
    (continuousOn_const.mul (hH_cont.rpow_const fun τ hτ ↦ Or.inl (hH_pos τ hτ).ne')).mul hH'_cont
  have hΨ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt Ψ (Ψ' τ) τ := fun τ hτ ↦ by
    refine ((hH_deriv τ hτ).rpow_const (p := 1 - α)
      (Or.inl (hH_pos τ (Ioo_subset_Icc_self hτ)).ne')).congr_deriv ?_
    dsimp [Ψ']
    rw [show (1 - α - 1 : ℝ) = -α by ring]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΨ_cont hΨ_deriv
    (hΨ'_cont.intervalIntegrable_of_Icc hab)
  have h_ub : ∀ τ ∈ Ioo a b, Ψ' τ ≤ (1 - α) * K := fun τ hτ ↦ by
    have hHτ_pos := hH_pos τ (Ioo_subset_Icc_self hτ)
    have hpow_pos : 0 < (H τ) ^ (-α) := Real.rpow_pos_of_pos hHτ_pos _
    have hneg_factor : (1 - α) * (H τ) ^ (-α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow_pos.le
    have h1 := mul_le_mul_of_nonpos_left (h_ineq τ hτ) hneg_factor
    have hid : (H τ) ^ (-α) * (H τ) ^ α = 1 := by
      rw [← Real.rpow_add hHτ_pos]
      simp
    calc Ψ' τ = (1 - α) * (H τ) ^ (-α) * H' τ := rfl
      _ ≤ (1 - α) * (H τ) ^ (-α) * (K * (H τ) ^ α) := h1
      _ = (1 - α) * K * ((H τ) ^ (-α) * (H τ) ^ α) := by ring
      _ = (1 - α) * K := by rw [hid, mul_one]
  have hint_le := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (hΨ'_cont.intervalIntegrable_of_Icc hab) (intervalIntegrable_const (μ := volume)) h_ub
  rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  dsimp [Ψ] at hint_le
  linarith

/-- Power-law ODE upper comparison: if $H > 0$ is continuous on $[a, b]$, differentiable on $(a, b)$
with continuous derivative $H'(\tau) \le K H(\tau)^\alpha$ ($\alpha > 1$), then
$H(a)^{1 - \alpha} \le H(b)^{1 - \alpha} + (\alpha - 1) K (b - a)$. -/
theorem ode_rpow_upper_bound {a b α K : ℝ} (hab : a ≤ b) (hα : 1 < α)
    {H H' : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc a b))
    (hH_pos : ∀ τ ∈ Icc a b, 0 < H τ)
    (hH_deriv : ∀ τ ∈ Ioo a b, HasDerivAt H (H' τ) τ)
    (hH'_cont : ContinuousOn H' (Icc a b))
    (h_ineq : ∀ τ ∈ Ioo a b, H' τ ≤ K * (H τ) ^ α) :
    (H a) ^ (1 - α) ≤ (H b) ^ (1 - α) + (α - 1) * K * (b - a) := by
  let Ψ : ℝ → ℝ := fun τ ↦ (H τ) ^ (1 - α)
  let Ψ' : ℝ → ℝ := fun τ ↦ (1 - α) * (H τ) ^ (-α) * H' τ
  have hΨ_cont : ContinuousOn Ψ (Icc a b) :=
    hH_cont.rpow_const fun τ hτ ↦ Or.inl (hH_pos τ hτ).ne'
  have hΨ'_cont : ContinuousOn Ψ' (Icc a b) :=
    (continuousOn_const.mul (hH_cont.rpow_const fun τ hτ ↦ Or.inl (hH_pos τ hτ).ne')).mul hH'_cont
  have hΨ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt Ψ (Ψ' τ) τ := fun τ hτ ↦ by
    refine ((hH_deriv τ hτ).rpow_const (p := 1 - α)
      (Or.inl (hH_pos τ (Ioo_subset_Icc_self hτ)).ne')).congr_deriv ?_
    dsimp [Ψ']
    rw [show (1 - α - 1 : ℝ) = -α by ring]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΨ_cont hΨ_deriv
    (hΨ'_cont.intervalIntegrable_of_Icc hab)
  have h_lb : ∀ τ ∈ Ioo a b, (1 - α) * K ≤ Ψ' τ := fun τ hτ ↦ by
    have hHτ_pos := hH_pos τ (Ioo_subset_Icc_self hτ)
    have hpow_pos : 0 < (H τ) ^ (-α) := Real.rpow_pos_of_pos hHτ_pos _
    have hneg_factor : (1 - α) * (H τ) ^ (-α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow_pos.le
    have h1 := mul_le_mul_of_nonpos_left (h_ineq τ hτ) hneg_factor
    have hid : (H τ) ^ (-α) * (H τ) ^ α = 1 := by
      rw [← Real.rpow_add hHτ_pos]
      simp
    calc (1 - α) * K = (1 - α) * K * ((H τ) ^ (-α) * (H τ) ^ α) := by rw [hid, mul_one]
      _ = (1 - α) * (H τ) ^ (-α) * (K * (H τ) ^ α) := by ring
      _ ≤ (1 - α) * (H τ) ^ (-α) * H' τ := h1
  have hint_le := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_const (μ := volume)) (hΨ'_cont.intervalIntegrable_of_Icc hab) h_lb
  rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  dsimp [Ψ] at hint_le
  linarith

end PowerODEHelpers

section DiscrepancyVerification

/-- Evaluating the printed right-hand side of Eq. (3.3) (with its spurious leading factor `1 / 2`)
at `t = 0` and `T = blowupTimeUpperBound s p u₀` gives `(1 / 2) * E₀ < E₀`, showing that the
leading factor `1 / 2` in `main.tex` Eq. (3.3) cannot hold in general. -/
theorem half_blowupRateUpperBound_lt_initial
    {n : ℕ} {Ω : Opens (Space n)} {s p : ℝ} {u₀ : H10 Ω}
    (hC1_gt2 : 2 < blowupExponentC1 p u₀)
    (hG0_pos : 0 < initialEnergyGap p u₀)
    (hE0_pos : 0 < weightedL2Integral s u₀ + gradNorm u₀ ^ 2) :
    let T := blowupTimeUpperBound s p u₀
    (1 / 2 : ℝ) * blowupRateUpperBound s p T 0 u₀ <
      weightedL2Integral s u₀ + gradNorm u₀ ^ 2 := by
  intro T
  set C₁ : ℝ := blowupExponentC1 p u₀
  set G₀ : ℝ := initialEnergyGap p u₀
  set E₀ : ℝ := weightedL2Integral s u₀ + gradNorm u₀ ^ 2
  have hC1_pos : 0 < C₁ := by linarith
  have hC1_sub2 : 0 < C₁ - 2 := by linarith
  have h2_sub_C1 : 2 - C₁ < 0 := by linarith
  have hrate_eq : blowupRateUpperBound s p T 0 u₀ = E₀ := by
    dsimp [blowupRateUpperBound]
    rw [sub_zero]
    let A : ℝ := C₁ * (C₁ - 2) * G₀
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hT_eq : T = E₀ / A := rfl
    have hpow1 : (A / E₀ ^ (C₁ / 2)) ^ (2 / (2 - C₁)) =
        A ^ (2 / (2 - C₁)) / (E₀ ^ (C₁ / 2)) ^ (2 / (2 - C₁)) :=
      Real.div_rpow hA_pos.le (Real.rpow_nonneg hE0_pos.le _) _
    have hT_rpow : T ^ (-(2 / (C₁ - 2))) = (E₀ / A) ^ (2 / (2 - C₁)) := by
      rw [hT_eq]
      congr 1
      field_simp [hC1_sub2.ne', h2_sub_C1.ne]
      ring
    rw [hpow1, hT_rpow, Real.div_rpow hE0_pos.le hA_pos.le _]
    have hA_ne : A ^ (2 / (2 - C₁)) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
    rw [div_mul_div_comm, mul_comm (A ^ (2 / (2 - C₁))) _,
      mul_div_mul_right _ _ hA_ne, ← Real.rpow_mul hE0_pos.le, ← Real.rpow_sub hE0_pos]
    have hexp : 2 / (2 - C₁) - C₁ / 2 * (2 / (2 - C₁)) = 1 := by
      calc 2 / (2 - C₁) - C₁ / 2 * (2 / (2 - C₁))
          = (2 - C₁) * (2 - C₁)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h2_sub_C1.ne
    rw [hexp, Real.rpow_one]
  rw [hrate_eq]
  linarith

/-- Concrete non-vacuous witness on the unit ball in `ℝ³` (`s = 1`, `p = 4`) satisfying all
hypotheses of `half_blowupRateUpperBound_lt_initial` with `J(u₀) < 0` and `I(u₀) < 0`. -/
theorem exists_blowupRateUpperBound_half_counterexample :
    ∃ (Ω : Opens (Space 3)) (u₀ : H10 Ω),
      Bornology.IsBounded (Ω : Set (Space 3)) ∧
      (Ω : Set (Space 3)).Nonempty ∧
      energyJ (4 : ℝ) u₀ < mountainPassLevel Ω 4 ∧
      nehariI (4 : ℝ) u₀ < 0 ∧
      0 < weightedL2Integral (1 : ℝ) u₀ + gradNorm u₀ ^ 2 ∧
      2 < blowupExponentC1 (4 : ℝ) u₀ ∧
      0 < initialEnergyGap (4 : ℝ) u₀ ∧
      let T := blowupTimeUpperBound (1 : ℝ) (4 : ℝ) u₀
      (1 / 2 : ℝ) * blowupRateUpperBound (1 : ℝ) (4 : ℝ) T 0 u₀ <
        weightedL2Integral (1 : ℝ) u₀ + gradNorm u₀ ^ 2 := by
  let Ω : Opens (Space 3) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (Space 3)) := Metric.isBounded_ball
  have hΩ_ne : (Ω : Set (Space 3)).Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  have hn : 2 < 3 := by omega
  have hp_gt : (2 : ℝ) < 4 := by norm_num
  have hp_lt : (4 : ℝ) < 2 * (3 : ℝ) / ((3 : ℝ) - 2) := by norm_num
  have hC_pos : 0 < sobolevConst Ω 4 := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hd_eq := mountainPassLevel_eq hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hd_pos : 0 < mountainPassLevel Ω 4 := by
    rw [hd_eq]
    positivity
  have hnehari_ne : (nehariManifold Ω 4).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h0 : mountainPassLevel Ω 4 = 0 := by
      simp [mountainPassLevel, h_empty]
    linarith
  obtain ⟨φ, hφ_mem⟩ := hnehari_ne
  have hφ_ne : φ ≠ 0 := hφ_mem.1
  have hφ_I : nehariI 4 φ = 0 := hφ_mem.2
  have hgrad_pos : 0 < gradNorm φ :=
    lt_of_le_of_ne (gradNorm_nonneg φ) fun h0 ↦
      hφ_ne (eq_zero_of_gradNorm_eq_zero (by omega) hΩ_bdd h0.symm)
  have hlp_eq : lpNorm 4 φ ^ (4 : ℝ) = gradNorm φ ^ 2 := (sub_eq_zero.1 hφ_I).symm
  let u₀ : H10 Ω := (2 : ℝ) • φ
  have h2_4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hJ₀_neg : energyJ 4 u₀ < 0 := by
    dsimp [u₀]
    rw [energyJ_smul (by norm_num : (0 : ℝ) ≤ 2) φ, hlp_eq, h2_4]
    nlinarith [sq_pos_of_pos hgrad_pos]
  have hJ₀_lt : energyJ (4 : ℝ) u₀ < mountainPassLevel Ω 4 := lt_trans hJ₀_neg hd_pos
  have hI₀_neg : nehariI (4 : ℝ) u₀ < 0 := by
    dsimp [u₀]
    rw [nehariI_smul (by norm_num : (0 : ℝ) ≤ 2) φ, hlp_eq, h2_4]
    nlinarith [sq_pos_of_pos hgrad_pos]
  have hC1_gt2 : 2 < blowupExponentC1 (4 : ℝ) u₀ := by
    simp [blowupExponentC1, hJ₀_neg]
    norm_num
  have hG0_pos : 0 < initialEnergyGap (4 : ℝ) u₀ := by
    simp [initialEnergyGap, energyGap, hJ₀_neg]
  have hE0_pos : 0 < weightedL2Integral (1 : ℝ) u₀ + gradNorm u₀ ^ 2 := by
    have hgrad_u0 : gradNorm u₀ = 2 * gradNorm φ := by
      dsimp [u₀]
      rw [gradNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hw_nonneg : 0 ≤ weightedL2Integral (1 : ℝ) u₀ := weightedL2Integral_nonneg 1 u₀
    rw [hgrad_u0]
    nlinarith [sq_pos_of_pos hgrad_pos]
  exact ⟨Ω, u₀, hΩ_bdd, hΩ_ne, hJ₀_lt, hI₀_neg, hE0_pos, hC1_gt2, hG0_pos,
    half_blowupRateUpperBound_lt_initial hC1_gt2 hG0_pos hE0_pos⟩

end DiscrepancyVerification

end Papers.arxiv_2405_11707

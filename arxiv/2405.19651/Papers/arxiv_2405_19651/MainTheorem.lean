module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.Step2AndStep3

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Step 4 / Theorem 1 and Remainder Properties for `G_p`

Formalizes Step 4 and Theorem 1 of `arXiv:2405.19651v1`, characterizing absolute
monotonicity of `± G_p` and `± G_p^(k)` on `(0, 1)`, together with the power-series, positivity,
monotonicity, and strict convexity/concavity API for the truncated remainder `R_{p,m}` used in
Section 3.

## Main declarations

* `Papers.arxiv_2405_19651.expEllipticCoeff_div_wallisRatio_lt_four`: strict bound
  `b_n / W_n < 4` for all `n ≥ 1`.
* `Papers.arxiv_2405_19651.four_lt_exp_pi_div_two`: `4 < exp(π / 2)`.
* `Papers.arxiv_2405_19651.theorem1_part_i_pos`,
  `Papers.arxiv_2405_19651.theorem1_part_i_neg`: Theorem 1(i).
* `Papers.arxiv_2405_19651.theorem1_part_ii_pos`,
  `Papers.arxiv_2405_19651.theorem1_part_ii_neg`,
  `Papers.arxiv_2405_19651.theorem1`: Theorem 1(ii) and bundled Theorem 1.
* `Papers.arxiv_2405_19651.hasSum_remG`, `Papers.arxiv_2405_19651.remG_pos_of_le`,
  `Papers.arxiv_2405_19651.remG_neg_of_ge`: remainder series and strict signs.
* `Papers.arxiv_2405_19651.strictConvexOn_remG_Ico`,
  `Papers.arxiv_2405_19651.strictConcaveOn_remG_Ico`: strict convexity/concavity of `R_{p,m}` on
  `[0, 1)`.
* `Papers.arxiv_2405_19651.strictAntiOn_remG_four_div_pow`,
  `Papers.arxiv_2405_19651.strictAntiOn_deriv_funcG_four`: strict monotonicity of
  `R_{4,m}(x) / x^(m+1)` and `G_4'(x)` on `(0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2405.19651v1`):
  - Theorem 1, Section 2.3 (Step 4): `theorem1_part_i_pos`, `theorem1_part_i_neg`,
    `theorem1_part_ii_pos`, `theorem1_part_ii_neg`, `theorem1`.
  - Section 3, Eq., monotonicity before Prop. 2, convexity before
    Prop. 3: `hasSum_remG`, `remG_pos_of_le`, `remG_neg_of_ge`,
    `strictAntiOn_remG_four_div_pow`, `strictConvexOn_remG_Ico`, `strictConcaveOn_remG_Ico`.

## Formalization Notes

None for the results in this file.
-/

namespace Papers.arxiv_2405_19651

open Finset Filter Real Set TauCeti.Real
open scoped ContDiff ENNReal Topology

public section

/-! ### Coefficient Ratio Bounds and Numerical Inequalities -/

/-- Strict upper bound `b_n / W_n < 4` for all `n ≥ 1`. -/
theorem expEllipticCoeff_div_wallisRatio_lt_four {n : ℕ} (hn : 1 ≤ n) :
    expEllipticCoeff n / wallisRatio n < 4 := by
  have hlt : expEllipticCoeff n / wallisRatio n <
      expEllipticCoeff (n + 1) / wallisRatio (n + 1) :=
    strictMonoOn_expEllipticCoeff_div_wallisRatio
      (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self n)
  have hle : expEllipticCoeff (n + 1) / wallisRatio (n + 1) ≤ 4 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_expEllipticCoeff_div_wallisRatio
      (eventually_atTop.mpr ⟨n + 1, fun m hm ↦
        strictMonoOn_expEllipticCoeff_div_wallisRatio.monotoneOn
          (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hm⟩)
  exact hlt.trans_le hle

/-- Strict bound `(π / 4) * exp(π / 2) < 4`. -/
theorem pi_div_four_mul_exp_pi_div_two_lt_four :
    (Real.pi / 4) * Real.exp (Real.pi / 2) < 4 := by
  simpa only [expEllipticCoeff_div_wallisRatio_one] using
    expEllipticCoeff_div_wallisRatio_lt_four le_rfl

/-- Strict bound `4 < exp(π / 2)`. -/
theorem four_lt_exp_pi_div_two : 4 < Real.exp (Real.pi / 2) := by
  have hsum : (4 : ℝ) < ∑ i ∈ range 5, (1.57 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial]
    norm_num
  have hexp1 : (4 : ℝ) < Real.exp 1.57 :=
    hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  have hpi : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  exact hexp1.trans (Real.exp_lt_exp.mpr hpi)

/-- Strict bound `exp(π / 2) < 6`. -/
theorem exp_pi_div_two_lt_six : Real.exp (Real.pi / 2) < 6 := by
  have h1 : Real.pi * Real.exp (Real.pi / 2) < 16 := by
    linarith [pi_div_four_mul_exp_pi_div_two_lt_four]
  have h2 : 3 * Real.exp (Real.pi / 2) < Real.pi * Real.exp (Real.pi / 2) :=
    mul_lt_mul_of_pos_right Real.pi_gt_three (Real.exp_pos _)
  linarith

/-- Strict nonnegativity/positivity of `c_n(p) = b_n - p * W_n` when `p ≤ b_k / W_k`. -/
theorem gCoeff_nonneg_of_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {p : ℝ} (hp : p ≤ expEllipticCoeff k / wallisRatio k) : 0 ≤ gCoeff p n := by
  have hmono : expEllipticCoeff k / wallisRatio k ≤ expEllipticCoeff n / wallisRatio n :=
    strictMonoOn_expEllipticCoeff_div_wallisRatio.monotoneOn
      (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr (hk.trans hkn)) hkn
  have hle : p ≤ expEllipticCoeff n / wallisRatio n := hp.trans hmono
  rw [gCoeff_def, sub_nonneg]
  exact (le_div_iff₀ (wallisRatio_pos n)).mp hle

/-- Strict positivity `c_n(p) > 0` when `1 ≤ k < n` and `p ≤ b_k / W_k`. -/
theorem gCoeff_pos_of_lt {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {p : ℝ} (hp : p ≤ expEllipticCoeff k / wallisRatio k) : 0 < gCoeff p n := by
  have hlt : expEllipticCoeff k / wallisRatio k < expEllipticCoeff n / wallisRatio n :=
    strictMonoOn_expEllipticCoeff_div_wallisRatio
      (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr (by omega)) hkn
  have hplt : p < expEllipticCoeff n / wallisRatio n := hp.trans_lt hlt
  rw [gCoeff_def, sub_pos]
  exact (lt_div_iff₀ (wallisRatio_pos n)).mp hplt

/-- Strict negativity `c_n(q) < 0` when `1 ≤ n` and `4 ≤ q`. -/
theorem gCoeff_neg_of_ge {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 4 ≤ q) :
    gCoeff q n < 0 := by
  have hlt : expEllipticCoeff n / wallisRatio n < q :=
    (expEllipticCoeff_div_wallisRatio_lt_four hn).trans_le hq
  rw [gCoeff_def, sub_neg]
  exact (div_lt_iff₀ (wallisRatio_pos n)).mp hlt

/-! ### Step 4: Theorem 1 -/

private noncomputable abbrev funcGAnalytic (p x : ℝ) : ℝ :=
  Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) -
    p / Real.sqrt (1 - x)

private lemma eqOn_funcG_analytic_Ioo (p : ℝ) :
    EqOn (funcG p) (funcGAnalytic p) (Ioo 0 1) :=
  (eqOn_funcG_analytic p).mono Ioo_subset_Ico_self

private lemma eqOn_neg_funcG_analytic_Ioo (p : ℝ) :
    EqOn (fun x : ℝ ↦ -funcG p x) (fun x : ℝ ↦ -funcGAnalytic p x) (Ioo 0 1) :=
  fun _ hx ↦ congrArg Neg.neg (eqOn_funcG_analytic_Ioo p hx)

private lemma absolutelyMonotoneOn_congr_Ioo {f g : ℝ → ℝ} (hfg : EqOn f g (Ioo 0 1)) :
    AbsolutelyMonotoneOn f (Ioo 0 1) ↔ AbsolutelyMonotoneOn g (Ioo 0 1) := by
  constructor <;> intro h
  · rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo 0 1)] at h ⊢
    refine ⟨h.1.congr fun x hx ↦ (hfg hx).symm, fun n x hx ↦ ?_⟩
    rw [iteratedDerivWithin_congr (fun y hy ↦ (hfg hy).symm) hx]
    exact h.2 n x hx
  · rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo 0 1)] at h ⊢
    refine ⟨h.1.congr hfg, fun n x hx ↦ ?_⟩
    rw [iteratedDerivWithin_congr hfg hx]
    exact h.2 n x hx

private lemma hasFPowerSeriesOnBall_neg_funcG (p : ℝ) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ -funcGAnalytic p x)
      (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ -gCoeff p n) 0 1 := by
  rw [← ENNReal.ofReal_one]
  refine hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun x hx ↦ ?_
  have h := (hasFPowerSeriesOnBall_funcG p).hasSum
    (mem_eball_zero_iff.mpr (by simpa [Real.eNorm_eq_ofReal_abs] using hx))
  rw [zero_add] at h
  refine h.neg.congr_fun fun n ↦ ?_
  simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]

private lemma iteratedDeriv_funcG_eqOn_analytic (p : ℝ) (k : ℕ) :
    EqOn (iteratedDeriv k (funcG p)) (iteratedDeriv k (funcGAnalytic p)) (Ioo 0 1) :=
  fun _ hx ↦ EqOn.iteratedDeriv_of_isOpen (eqOn_funcG_analytic_Ioo p) isOpen_Ioo k hx

/-- **Theorem 1(i), positive part**: `G_p` is absolutely monotonic on `(0, 1)`
if and only if `p ≤ (π / 4) * exp(π / 2)`. -/
theorem theorem1_part_i_pos (p : ℝ) :
    AbsolutelyMonotoneOn (funcG p) (Ioo 0 1) ↔ p ≤ (Real.pi / 4) * Real.exp (Real.pi / 2) := by
  rw [absolutelyMonotoneOn_congr_Ioo (eqOn_funcG_analytic_Ioo p),
    absolutelyMonotoneOn_Ioo_iff_coeff_nonneg (hasFPowerSeriesOnBall_funcG p)
      zero_lt_one ENNReal.ofReal_one.le]
  constructor
  · intro h
    have h1 := h 1
    rw [gCoeff_def, sub_nonneg, ← le_div_iff₀ (wallisRatio_pos 1),
      expEllipticCoeff_div_wallisRatio_one] at h1
    exact h1
  · intro hp n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [gCoeff_def, sub_nonneg, ← le_div_iff₀ (wallisRatio_pos 0),
        expEllipticCoeff_div_wallisRatio_zero]
      have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
      have hlt : (Real.pi / 4) * Real.exp (Real.pi / 2) < 1 * Real.exp (Real.pi / 2) :=
        mul_lt_mul_of_pos_right hpi4 (Real.exp_pos _)
      linarith
    · exact gCoeff_nonneg_of_le le_rfl hn (by rwa [expEllipticCoeff_div_wallisRatio_one])

/-- **Theorem 1(i), negative part**: `-G_p` is absolutely monotonic on `(0, 1)`
if and only if `exp(π / 2) ≤ p`. -/
theorem theorem1_part_i_neg (p : ℝ) :
    AbsolutelyMonotoneOn (fun x : ℝ ↦ -funcG p x) (Ioo 0 1) ↔ Real.exp (Real.pi / 2) ≤ p := by
  rw [absolutelyMonotoneOn_congr_Ioo (eqOn_neg_funcG_analytic_Ioo p),
    absolutelyMonotoneOn_Ioo_iff_coeff_nonneg (hasFPowerSeriesOnBall_neg_funcG p)
      zero_lt_one ENNReal.ofReal_one.le]
  constructor
  · intro h
    have h0 := h 0
    rw [neg_nonneg, gCoeff_def, sub_nonpos, ← div_le_iff₀ (wallisRatio_pos 0),
      expEllipticCoeff_div_wallisRatio_zero] at h0
    exact h0
  · intro hp n
    rw [neg_nonneg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [gCoeff_def, sub_nonpos, ← div_le_iff₀ (wallisRatio_pos 0),
        expEllipticCoeff_div_wallisRatio_zero]
      exact hp
    · exact (gCoeff_neg_of_ge hn (four_lt_exp_pi_div_two.le.trans hp)).le

/-- **Theorem 1(ii), positive part**: for `k ≥ 1`, `G_p^(k)` is absolutely
monotonic on `(0, 1)` if and only if `p ≤ b_k / W_k`. -/
theorem theorem1_part_ii_pos {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    AbsolutelyMonotoneOn (iteratedDeriv k (funcG p)) (Ioo 0 1) ↔
      p ≤ expEllipticCoeff k / wallisRatio k := by
  rw [absolutelyMonotoneOn_congr_Ioo (iteratedDeriv_funcG_eqOn_analytic p k),
    absolutelyMonotoneOn_Ioo_iteratedDeriv_iff (hasFPowerSeriesOnBall_funcG p)
      zero_lt_one ENNReal.ofReal_one.le k]
  constructor
  · intro h
    have hk' := h k le_rfl
    rwa [gCoeff_def, sub_nonneg, ← le_div_iff₀ (wallisRatio_pos k)] at hk'
  · intro hp n hkn
    exact gCoeff_nonneg_of_le hk hkn hp

/-- **Theorem 1(ii), negative part**: for `k ≥ 1`, `-G_p^(k)` is absolutely
monotonic on `(0, 1)` if and only if `4 ≤ p`. -/
theorem theorem1_part_ii_neg {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    AbsolutelyMonotoneOn (fun x : ℝ ↦ -iteratedDeriv k (funcG p) x) (Ioo 0 1) ↔ 4 ≤ p := by
  have heq : EqOn (fun x : ℝ ↦ -iteratedDeriv k (funcG p) x)
      (iteratedDeriv k (fun x : ℝ ↦ -funcGAnalytic p x)) (Ioo 0 1) := fun x hx ↦ by
    rw [show (fun x : ℝ ↦ -funcGAnalytic p x) = -(funcGAnalytic p) from rfl, iteratedDeriv_neg]
    exact congrArg Neg.neg (iteratedDeriv_funcG_eqOn_analytic p k hx)
  rw [absolutelyMonotoneOn_congr_Ioo heq,
    absolutelyMonotoneOn_Ioo_iteratedDeriv_iff (hasFPowerSeriesOnBall_neg_funcG p)
      zero_lt_one ENNReal.ofReal_one.le k]
  constructor
  · intro h
    have hle : ∀ n : ℕ, k ≤ n → expEllipticCoeff n / wallisRatio n ≤ p := fun n hkn ↦ by
      have hn := h n hkn
      rwa [neg_nonneg, gCoeff_def, sub_nonpos, ← div_le_iff₀ (wallisRatio_pos n)] at hn
    exact le_of_tendsto tendsto_expEllipticCoeff_div_wallisRatio
      (eventually_atTop.mpr ⟨k, hle⟩)
  · intro hp n hkn
    rw [neg_nonneg]
    exact (gCoeff_neg_of_ge (hk.trans hkn) hp).le

/-- **Theorem 1**: Complete characterization of the absolute monotonicity of
`± G_p` and `± G_p^(k)` (`k ≥ 1`) on `(0, 1)`. -/
theorem theorem1 (p : ℝ) :
    (AbsolutelyMonotoneOn (funcG p) (Ioo 0 1) ↔
        p ≤ (Real.pi / 4) * Real.exp (Real.pi / 2)) ∧
      (AbsolutelyMonotoneOn (fun x : ℝ ↦ -funcG p x) (Ioo 0 1) ↔
        Real.exp (Real.pi / 2) ≤ p) ∧
      (∀ k : ℕ, 1 ≤ k →
        (AbsolutelyMonotoneOn (iteratedDeriv k (funcG p)) (Ioo 0 1) ↔
          p ≤ expEllipticCoeff k / wallisRatio k) ∧
        (AbsolutelyMonotoneOn (fun x : ℝ ↦ -iteratedDeriv k (funcG p) x) (Ioo 0 1) ↔
          4 ≤ p)) :=
  ⟨theorem1_part_i_pos p, theorem1_part_i_neg p,
    fun _ hk ↦ ⟨theorem1_part_ii_pos hk p, theorem1_part_ii_neg hk p⟩⟩

/-! ### Truncated Taylor Remainder `R_{p,m}` API (Section 3) -/

/-- At `x = 0`, the truncated Taylor remainder vanishes: `R_{p,m}(0) = 0`. -/
@[simp]
theorem remG_zero (p : ℝ) (m : ℕ) : remG p m 0 = 0 := by
  rw [remG_def, funcG_def, Real.sqrt_zero, TauCeti.Real.legendreK_zero, sub_zero, Real.sqrt_one,
    div_one]
  have hsum : ∑ n ∈ range (m + 1), gCoeff p n * (0 : ℝ) ^ n = gCoeff p 0 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    have h0 : ∑ n ∈ Finset.Ico 1 (m + 1), gCoeff p n * (0 : ℝ) ^ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hn1 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
        simp [zero_pow hn1]
    simp [h0]
  rw [hsum, gCoeff_def, expEllipticCoeff_zero, wallisRatio_zero, mul_one]
  ring

/-- Power series representation on `[0, 1)`:
`R_{p,m}(x) = ∑_{n=0}^∞ c_{n+m+1}(p) x^{n+m+1}`. -/
theorem hasSum_remG {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (p : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ gCoeff p (n + (m + 1)) * x ^ (n + (m + 1))) (remG p m x) := by
  have hsum := hasSum_funcG hx0 hx1 p
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hsum
  rwa [← remG_def p m x] at htail

private noncomputable def remGAnalytic (p : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  funcGAnalytic p x - ∑ n ∈ range (m + 1), gCoeff p n * x ^ n

private noncomputable def remGCoeff (p : ℝ) (m n : ℕ) : ℝ :=
  if m + 1 ≤ n then gCoeff p n else 0

private lemma hasFPowerSeriesOnBall_remGAnalytic (p : ℝ) (m : ℕ) :
    HasFPowerSeriesOnBall (remGAnalytic p m)
      (FormalMultilinearSeries.ofScalars ℝ (remGCoeff p m)) 0 1 := by
  rw [← ENNReal.ofReal_one]
  refine hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun x hx ↦ ?_
  have hG := (hasFPowerSeriesOnBall_funcG p).hasSum
    (mem_eball_zero_iff.mpr (by simpa [Real.eNorm_eq_ofReal_abs] using hx))
  rw [zero_add] at hG
  have hG' : HasSum (fun n : ℕ ↦ gCoeff p n * x ^ n) (funcGAnalytic p x) :=
    hG.congr_fun fun n ↦ by
      simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hG'
  have htail' : HasSum (fun n : ℕ ↦ remGCoeff p m (n + (m + 1)) * x ^ (n + (m + 1)))
      (remGAnalytic p m x - ∑ i ∈ range (m + 1), remGCoeff p m i * x ^ i) := by
    rw [Finset.sum_eq_zero fun i hi ↦ by
      have hi' : ¬ m + 1 ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [remGCoeff, hi'], sub_zero]
    exact htail.congr_fun fun n ↦ by
      have hn : m + 1 ≤ n + (m + 1) := Nat.le_add_left _ _
      simp [remGCoeff, hn]
  exact (hasSum_nat_add_iff' (m + 1)).mp htail'

private lemma eqOn_remG_analytic (p : ℝ) (m : ℕ) :
    EqOn (remG p m) (remGAnalytic p m) (Ico 0 1) := fun x hx ↦ by
  rw [remG_def, remGAnalytic, eqOn_funcG_analytic p hx]

/-- Continuity of `R_{p,m}` on `[0, 1)`. -/
theorem continuousOn_remG (p : ℝ) (m : ℕ) : ContinuousOn (remG p m) (Ico 0 1) := by
  have hsub : Ico (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) 1 := fun x hx ↦ by
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1, ENNReal.ofReal_lt_one]
    exact hx.2
  exact ((hasFPowerSeriesOnBall_remGAnalytic p m).analyticOnNhd.continuousOn.mono hsub).congr
    fun x hx ↦ eqOn_remG_analytic p m hx

/-- Smoothness of `R_{p,m}` on `(0, 1)`. -/
theorem contDiffOn_remG (p : ℝ) (m : ℕ) : ContDiffOn ℝ ∞ (remG p m) (Ioo 0 1) := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) 1 := fun x hx ↦ by
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_one]
    exact hx.2
  exact ((hasFPowerSeriesOnBall_remGAnalytic p m).analyticOnNhd.contDiffOn_of_completeSpace.mono
    hsub).congr fun x hx ↦ eqOn_remG_analytic p m ⟨hx.1.le, hx.2⟩

/-- Strict positivity `R_{p,m}(x) > 0` for `x ∈ (0, 1)` when `p ≤ b_{m+1} / W_{m+1}`. -/
theorem remG_pos_of_le {m : ℕ} {p x : ℝ}
    (hp : p ≤ expEllipticCoeff (m + 1) / wallisRatio (m + 1)) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < remG p m x := by
  have hs := hasSum_remG hx0.le hx1 p m
  have hnonneg : ∀ n : ℕ, 0 ≤ gCoeff p (n + (m + 1)) * x ^ (n + (m + 1)) := fun n ↦
    mul_nonneg (gCoeff_nonneg_of_le (by omega) (by omega) hp) (pow_nonneg hx0.le _)
  have hpos1 : 0 < gCoeff p (1 + (m + 1)) * x ^ (1 + (m + 1)) :=
    mul_pos (gCoeff_pos_of_lt (by omega) (by omega) hp) (pow_pos hx0 _)
  rw [← hs.tsum_eq]
  exact hpos1.trans_le (hs.summable.le_tsum 1 fun k _ ↦ hnonneg k)

/-- Strict negativity `R_{q,m}(x) < 0` for `x ∈ (0, 1)` when `4 ≤ q`. -/
theorem remG_neg_of_ge {m : ℕ} {q x : ℝ} (hq : 4 ≤ q) (hx0 : 0 < x) (hx1 : x < 1) :
    remG q m x < 0 := by
  have hs := hasSum_remG hx0.le hx1 q m
  have hneg : ∀ n : ℕ, 0 ≤ -(gCoeff q (n + (m + 1)) * x ^ (n + (m + 1))) := fun n ↦
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (gCoeff_neg_of_ge (by omega) hq).le
      (pow_nonneg hx0.le _))
  have hpos0 : 0 < -(gCoeff q (0 + (m + 1)) * x ^ (0 + (m + 1))) :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (gCoeff_neg_of_ge (by omega) hq) (pow_pos hx0 _))
  have hneg_lt : 0 < -(remG q m x) := by
    rw [← hs.neg.tsum_eq]
    exact hpos0.trans_le (hs.summable.neg.le_tsum 0 fun k _ ↦ hneg k)
  linarith

private lemma hasSum_iteratedDeriv_remG {p x : ℝ} (m k : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) * remGCoeff p m (n + k) * x ^ n)
      (iteratedDeriv k (remG p m) x) := by
  have heq : EqOn (remGAnalytic p m) (remG p m) (Ioo 0 1) :=
    fun y hy ↦ (eqOn_remG_analytic p m ⟨hy.1.le, hy.2⟩).symm
  have hid : iteratedDeriv k (remGAnalytic p m) x = iteratedDeriv k (remG p m) x :=
    EqOn.iteratedDeriv_of_isOpen heq isOpen_Ioo k hx
  have hfps := hasFPowerSeriesOnBall_iteratedDeriv (hasFPowerSeriesOnBall_remGAnalytic p m)
    zero_lt_one ENNReal.ofReal_one.le k
  have hsum := hfps.hasSum (mem_eball_zero_iff.mpr (by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hx.2))
  rw [zero_add, hid] at hsum
  exact hsum.congr_fun fun n ↦ by
    simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]

private lemma deriv2_remG_pos {p x : ℝ} (hp : p ≤ expEllipticCoeff 2 / wallisRatio 2) (m : ℕ)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < (deriv^[2] (remG p m)) x := by
  have hs := hasSum_iteratedDeriv_remG (p := p) m 2 hx
  rw [iteratedDeriv_eq_iterate] at hs
  have hnonneg : ∀ n : ℕ, 0 ≤ ((n + 2).descFactorial 2 : ℝ) * remGCoeff p m (n + 2) * x ^ n :=
    fun n ↦ by
      dsimp only [remGCoeff]
      split_ifs with hkm
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (gCoeff_nonneg_of_le (by omega) (by omega) hp)) (pow_nonneg hx.1.le _)
      · simp
  have hpos_idx : 0 < (((m + 1 + 2).descFactorial 2 : ℝ) *
      remGCoeff p m (m + 1 + 2) * x ^ (m + 1)) := by
    have hdf : 0 < ((m + 1 + 2).descFactorial 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    dsimp only [remGCoeff]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
    exact mul_pos (mul_pos hdf (gCoeff_pos_of_lt (by omega) (by omega) hp)) (pow_pos hx.1 _)
  rw [← hs.tsum_eq]
  exact hpos_idx.trans_le (hs.summable.le_tsum (m + 1) fun n _ ↦ hnonneg n)

private lemma deriv2_remG_neg {q x : ℝ} (hq : 4 ≤ q) (m : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (deriv^[2] (remG q m)) x < 0 := by
  have hs := hasSum_iteratedDeriv_remG (p := q) m 2 hx
  rw [iteratedDeriv_eq_iterate] at hs
  have hnonneg : ∀ n : ℕ,
      0 ≤ -(((n + 2).descFactorial 2 : ℝ) * remGCoeff q m (n + 2) * x ^ n) := fun n ↦ by
    dsimp only [remGCoeff]
    split_ifs with hkm
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (gCoeff_neg_of_ge (by omega) hq).le) (pow_nonneg hx.1.le _))
    · simp
  have hpos_idx : 0 < -(((m + 2).descFactorial 2 : ℝ) * remGCoeff q m (m + 2) * x ^ m) := by
    have hdf : 0 < ((m + 2).descFactorial 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    dsimp only [remGCoeff]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdf
      (gCoeff_neg_of_ge (by omega) hq)) (pow_pos hx.1 _))
  have hneg_tsum : 0 < -(deriv^[2] (remG q m)) x := by
    rw [← hs.neg.tsum_eq]
    exact hpos_idx.trans_le (hs.summable.neg.le_tsum m fun n _ ↦ hnonneg n)
  linarith

/-- Strict convexity of `R_{p,m}` on `[0, 1)` when `p ≤ b_2 / W_2`. -/
theorem strictConvexOn_remG_Ico {p : ℝ} (hp : p ≤ expEllipticCoeff 2 / wallisRatio 2) (m : ℕ) :
    StrictConvexOn ℝ (Ico 0 1) (remG p m) :=
  strictConvexOn_of_deriv2_pos (convex_Ico 0 1) (continuousOn_remG p m) fun x hx ↦ by
    rw [interior_Ico] at hx; exact deriv2_remG_pos hp m hx

/-- Strict concavity of `R_{q,m}` on `[0, 1)` when `4 ≤ q`. -/
theorem strictConcaveOn_remG_Ico {q : ℝ} (hq : 4 ≤ q) (m : ℕ) :
    StrictConcaveOn ℝ (Ico 0 1) (remG q m) :=
  strictConcaveOn_of_deriv2_neg (convex_Ico 0 1) (continuousOn_remG q m) fun x hx ↦ by
    rw [interior_Ico] at hx; exact deriv2_remG_neg hq m hx

/-- Strict monotonicity (decreasing) of `R_{4,m}(x) / x^(m+1)` on `(0, 1)` (Section 3, before
Proposition 2). -/
theorem strictAntiOn_remG_four_div_pow (m : ℕ) :
    StrictAntiOn (fun x : ℝ ↦ remG 4 m x / x ^ (m + 1)) (Ioo 0 1) := by
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, gCoeff 4 (n + (m + 1)) * x ^ n
  have hsumm_S : ∀ {x : ℝ}, |x| < 1 → Summable fun n : ℕ ↦ gCoeff 4 (n + (m + 1)) * x ^ n := by
    intro x hx
    have hbound : Summable (fun n : ℕ ↦ (4 * 1 + Real.exp (Real.pi / 2)) * |x| ^ n) :=
      (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left _
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound).of_norm
    rw [Real.norm_eq_abs, abs_mul, abs_pow, gCoeff_def]
    have hb := (expEllipticCoeff_pos (n + (m + 1))).le
    have hble := expEllipticCoeff_le_exp_pi_div_two (n + (m + 1))
    have hw0 := wallisRatio_nonneg (n + (m + 1))
    have hw1 : wallisRatio (n + (m + 1)) ≤ 1 := by
      rw [wallisRatio_def]; exact Real.centralBinomHalf_le_one _
    have habs : |expEllipticCoeff (n + (m + 1)) - 4 * wallisRatio (n + (m + 1))| ≤
        4 * 1 + Real.exp (Real.pi / 2) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hb, abs_of_nonneg (by positivity)]; linarith)
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg (abs_nonneg x) n)
  have hS_fps : HasFPowerSeriesOnBall S
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ gCoeff 4 (n + (m + 1))) 0 1 := by
    rw [← ENNReal.ofReal_one]
    exact hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun x hx ↦ (hsumm_S hx).hasSum
  have hEq : EqOn (fun x : ℝ ↦ remG 4 m x / x ^ (m + 1)) S (Ioo 0 1) := fun x hx ↦ by
    have hxpow : x ^ (m + 1) ≠ 0 := (pow_pos hx.1 _).ne'
    have hs := hasSum_remG hx.1.le hx.2 4 m
    have hS : HasSum (fun n : ℕ ↦ gCoeff 4 (n + (m + 1)) * x ^ n) (S x) :=
      (hsumm_S (by rw [abs_of_pos hx.1]; exact hx.2)).hasSum
    have hmul : HasSum (fun n : ℕ ↦ gCoeff 4 (n + (m + 1)) * x ^ (n + (m + 1)))
        (S x * x ^ (m + 1)) := by
      refine (hS.mul_right (x ^ (m + 1))).congr_fun fun n ↦ ?_
      rw [pow_add]; ring
    dsimp only
    rw [hs.unique hmul, mul_div_cancel_right₀ _ hxpow]
  have hS_cont : ContinuousOn S (Ioo 0 1) := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) 1 := fun x hx ↦ by
      rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_one]
      exact hx.2
    exact hS_fps.analyticOnNhd.continuousOn.mono hsub
  have hS_anti : StrictAntiOn S (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hS_cont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hfps1 := hasFPowerSeriesOnBall_iteratedDeriv hS_fps zero_lt_one ENNReal.ofReal_one.le 1
    have hsum1 := hfps1.hasSum (mem_eball_zero_iff.mpr (by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact hx.2))
    rw [zero_add, iteratedDeriv_one] at hsum1
    have hsum1' : HasSum (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * gCoeff 4 (k + 1 + (m + 1)) * x ^ k) (deriv S x) :=
      hsum1.congr_fun fun k ↦ by
        simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
    have hnonneg : ∀ k : ℕ,
        0 ≤ -(((k + 1 : ℕ) : ℝ) * gCoeff 4 (k + 1 + (m + 1)) * x ^ k) := fun k ↦
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (gCoeff_neg_of_ge (by omega) le_rfl).le) (pow_nonneg hx.1.le _))
    have hpos0 : 0 < -(((0 + 1 : ℕ) : ℝ) * gCoeff 4 (0 + 1 + (m + 1)) * x ^ 0) := by
      simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, neg_pos]
      exact gCoeff_neg_of_ge (by omega) le_rfl
    have hneg_tsum : 0 < -deriv S x := by
      rw [← hsum1'.neg.tsum_eq]
      exact hpos0.trans_le (hsum1'.summable.neg.le_tsum 0 fun k _ ↦ hnonneg k)
    linarith
  intro x hx y hy hxy
  rw [hEq hx, hEq hy]
  exact hS_anti hx hy hxy

/-- Strict monotonicity (decreasing) of `G_4'(x)` on `(0, 1)`. -/
theorem strictAntiOn_deriv_funcG_four : StrictAntiOn (deriv (funcG 4)) (Ioo 0 1) := by
  have heq1 : EqOn (deriv (funcG 4)) (iteratedDeriv 1 (funcGAnalytic 4)) (Ioo 0 1) :=
    fun x hx ↦ by
      rw [← iteratedDeriv_one]
      exact iteratedDeriv_funcG_eqOn_analytic 4 1 hx
  have hcont : ContinuousOn (iteratedDeriv 1 (funcGAnalytic 4)) (Ioo 0 1) := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) 1 := fun x hx ↦ by
      rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_one]
      exact hx.2
    exact ((hasFPowerSeriesOnBall_funcG 4).analyticOnNhd.contDiffOn_of_completeSpace.mono
      hsub).continuousOn_iteratedDerivWithin (mod_cast le_top)
      (uniqueDiffOn_Ioo 0 1) |>.congr fun x hx ↦ by
        rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
  have hanti : StrictAntiOn (iteratedDeriv 1 (funcGAnalytic 4)) (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hfps2 := hasFPowerSeriesOnBall_iteratedDeriv (hasFPowerSeriesOnBall_funcG 4)
      zero_lt_one ENNReal.ofReal_one.le 2
    have hsum2 := hfps2.hasSum (mem_eball_zero_iff.mpr (by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact hx.2))
    rw [zero_add] at hsum2
    have hsum2' : HasSum (fun k : ℕ ↦
        ((k + 2).descFactorial 2 : ℝ) * gCoeff 4 (k + 2) * x ^ k)
        (deriv (iteratedDeriv 1 (funcGAnalytic 4)) x) := by
      have h2 : deriv (iteratedDeriv 1 (funcGAnalytic 4)) x =
          iteratedDeriv (1 + 1) (funcGAnalytic 4) x :=
        congrFun (iteratedDeriv_succ (n := 1) (f := funcGAnalytic 4)).symm x
      rw [h2]
      exact hsum2.congr_fun fun k ↦ by
        simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
    have hnonneg : ∀ k : ℕ,
        0 ≤ -(((k + 2).descFactorial 2 : ℝ) * gCoeff 4 (k + 2) * x ^ k) := fun k ↦
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (gCoeff_neg_of_ge (by omega) le_rfl).le) (pow_nonneg hx.1.le _))
    have hpos0 : 0 < -(((0 + 2).descFactorial 2 : ℝ) * gCoeff 4 (0 + 2) * x ^ 0) := by
      simp only [zero_add, Nat.descFactorial_self, Nat.factorial_two, Nat.cast_ofNat,
        pow_zero, mul_one, neg_pos]
      exact mul_neg_of_pos_of_neg (by norm_num) (gCoeff_neg_of_ge (by omega) le_rfl)
    have hneg_tsum : 0 < -deriv (iteratedDeriv 1 (funcGAnalytic 4)) x := by
      rw [← hsum2'.neg.tsum_eq]
      exact hpos0.trans_le (hsum2'.summable.neg.le_tsum 0 fun k _ ↦ hnonneg k)
    linarith
  intro x hx y hy hxy
  rw [heq1 hx, heq1 hy]
  exact hanti hx hy hxy

end

end Papers.arxiv_2405_19651

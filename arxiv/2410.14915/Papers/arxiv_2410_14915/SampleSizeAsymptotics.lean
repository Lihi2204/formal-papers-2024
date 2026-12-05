module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe E. Shiff, Noah A. Rosenberg,
   "Enumeration of rooted binary perfect phylogenies", arXiv:2410.14915 (v1),
   https://arxiv.org/abs/2410.14915v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import PaperLib.Combinatorics.Analytic.SaddlePoint
public import Papers.arxiv_2410_14915.SampleSizeEnumeration

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Asymptotic Enumeration of Rooted Binary Perfect Phylogenies (§3.3)

This module formalizes Theorem 5 (, eq. )
in Section 3.3 of Chloe E. Shiff and Noah A. Rosenberg,
*"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`):

$$b_s \sim \frac{\gamma}{2\sqrt{\pi}} \left(\frac{1}{r}\right)^s s^{-3/2}
  \approx \frac{0.3519\,(3.2599)^s}{s^{3/2}},$$

where $r \approx 0.3068$ is the unique root in $(0, 1/2)$ of the characteristic equation
$\frac{1}{2} + \frac{1}{2} B(r^2) + \frac{r}{1 - r} = 1$, and
$\gamma = \sqrt{2 r \left(r B'(r^2) + \frac{1}{(1 - r)^2}\right)} \approx 1.2476$. Four-decimal
rational enclosure bounds for $r$, $1/r$, $B'(r^2)$, $\gamma$, and $\gamma/(2\sqrt{\pi})$ are
proved in `Papers.arxiv_2410_14915.SampleSizeAsymptoticsBounds`.

## Main declarations

- `BAsympRadius`, `BAsympRadius_mem_Ioo`, `BAsympRadius_lt_one_third`, `BAsympRadius_eq`,
  `BAsympRadius_unique`: existence and uniqueness of the dominant singularity $r \in (0, 1/3)$
  solving $B(r^2) + \frac{2r}{1-r} = 1$.
- `BSeries_radius_eq`, `BSeries_onOpenDisc_radius`: exact radius of convergence
  `BSeries.radius = ENNReal.ofReal BAsympRadius`.
- `BAsympConst`, `BAsympConst_pos`: the singularity prefactor constant $\gamma > 0$.
- `b_asymptotics`, `b_asymptotics_div_rpow`: `Theorem 5` (, eq.
  ), proving
  `(fun s : ℕ ↦ (b s : ℝ)) ~[Filter.atTop] fun s ↦ (γ / (2 * √π)) * (1 / r) ^ s * s ^ (-3/2)`.

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 3.3 (, eq. ,
    eq. ): `BAsympRadius`, `BAsympRadius_eq`, `BSeries_radius_eq`,
    `BAsympConst`, `b_asymptotics`, `b_asymptotics_div_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter Finset PowerSeries
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2410_14915

/-! ### 1. Functional Equation on `(-1/4, 1/4)` and the Characteristic Root `r` -/

private noncomputable def BComplexSeries : ℂ⟦X⟧ :=
  BSeries.map (algebraMap ℝ ℂ)

private noncomputable def BComplex : ℂ → ℂ :=
  BComplexSeries.evalAt

private lemma BSeries_rad14 : ENNReal.ofReal (1 / 4) ≤ BSeries.radius := by
  simpa using BSeries_radius_ge_one_fourth

theorem BSeries_evalAt_eq_tsum (x : ℝ) :
    BSeries.evalAt x = ∑' s : ℕ, (b s : ℝ) * x ^ s := by
  rw [PowerSeries.evalAt_def]
  simp_rw [coeff_BSeries, smul_eq_mul]

private lemma BSeries_evalAt_sq_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ BSeries.evalAt (x ^ 2)) (Set.Ico 0 (1 / 2)) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hx2_lt : x ^ 2 < y ^ 2 := by nlinarith
  have hy2_lt : y ^ 2 < 1 / 4 := by
    have hy_lt : y < 1 / 2 := hy.2
    nlinarith
  have hy_norm : ‖y ^ 2‖ < 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg y)]
    exact hy2_lt
  have hx_norm : ‖x ^ 2‖ < 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    exact hx2_lt.trans hy2_lt
  have hsx : Summable fun s : ℕ ↦ (b s : ℝ) * (x ^ 2) ^ s := by
    simpa [coeff_BSeries, smul_eq_mul] using
      (BSeries_onOpenDisc_one_fourth.hasSum_evalAt hx_norm).summable
  have hsy : Summable fun s : ℕ ↦ (b s : ℝ) * (y ^ 2) ^ s := by
    simpa [coeff_BSeries, smul_eq_mul] using
      (BSeries_onOpenDisc_one_fourth.hasSum_evalAt hy_norm).summable
  rw [BSeries_evalAt_eq_tsum, BSeries_evalAt_eq_tsum]
  refine hsx.tsum_lt_tsum (i := 1) (fun s ↦ ?_) ?_ hsy
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hx2_lt.le s)
      (Nat.cast_nonneg _)
  · simp only [b_one, Nat.cast_one, one_mul, pow_one]
    exact hx2_lt

private lemma BSeries_evalAt_sq_continuousOn :
    ContinuousOn (fun x : ℝ ↦ BSeries.evalAt (x ^ 2)) (Set.Ico 0 (1 / 2)) := by
  have hcont_eval : ContinuousOn BSeries.evalAt (Metric.ball (0 : ℝ) (1 / 4)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    exact (BSeries_onOpenDisc_one_fourth.hasDerivAt_evalAt hu).continuousAt.continuousWithinAt
  refine hcont_eval.comp (continuous_pow 2).continuousOn fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg x)]
  have hx0 : 0 ≤ x := hx.1
  have hx2 : x < 1 / 2 := hx.2
  nlinarith

/-- Characteristic function $x \mapsto B(x^2) + \frac{2x}{1 - x}$ on $[0, 1/2)$. -/
noncomputable def charFunReal (x : ℝ) : ℝ :=
  BSeries.evalAt (x ^ 2) + 2 * x / (1 - x)

/-- Definitional unfolding of `charFunReal`. -/
@[simp]
theorem charFunReal_def (x : ℝ) :
    charFunReal x = BSeries.evalAt (x ^ 2) + 2 * x / (1 - x) :=
  rfl

/-- Strict monotonicity of `charFunReal` on `[0, 1/2)`. -/
theorem charFunReal_strictMonoOn : StrictMonoOn charFunReal (Set.Ico 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hrat : 2 * x / (1 - x) < 2 * y / (1 - y) := by
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  exact add_lt_add (BSeries_evalAt_sq_strictMonoOn hx hy hxy) hrat

private lemma charFunReal_continuousOn : ContinuousOn charFunReal (Set.Ico 0 (1 / 2)) := by
  refine BSeries_evalAt_sq_continuousOn.add ?_
  exact (continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.sub continuousOn_id) fun x hx ↦ by linarith [hx.2]

private lemma BSeries_evalAt_zero : BSeries.evalAt (0 : ℝ) = 0 := by
  rw [BSeries_evalAt_eq_tsum, tsum_eq_single 0 (fun s hs ↦ by simp [hs])]
  simp

private lemma charFunReal_zero : charFunReal 0 = 0 := by
  rw [charFunReal_def, zero_pow two_ne_zero, BSeries_evalAt_zero, mul_zero, zero_div, add_zero]

private lemma BSeries_evalAt_pos_of_pos {x : ℝ} (hx0 : 0 < x) (hx14 : x < 1 / 4) :
    0 < BSeries.evalAt x := by
  have hx_norm : ‖x‖ < 1 / 4 := by rwa [Real.norm_of_nonneg hx0.le]
  have hs : Summable fun s : ℕ ↦ (b s : ℝ) * x ^ s := by
    simpa [coeff_BSeries, smul_eq_mul] using
      (BSeries_onOpenDisc_one_fourth.hasSum_evalAt hx_norm).summable
  rw [BSeries_evalAt_eq_tsum]
  have hle : (b 1 : ℝ) * x ^ 1 ≤ ∑' s : ℕ, (b s : ℝ) * x ^ s :=
    hs.le_tsum 1 fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le s)
  have h1 : 0 < (b 1 : ℝ) * x ^ 1 := by simp [hx0]
  linarith

private lemma one_lt_charFunReal_one_third : 1 < charFunReal (1 / 3) := by
  have hB : 0 < BSeries.evalAt ((1 / 3 : ℝ) ^ 2) :=
    BSeries_evalAt_pos_of_pos (by norm_num) (by norm_num)
  have hrat : 2 * (1 / 3 : ℝ) / (1 - 1 / 3) = 1 := by norm_num
  rw [charFunReal, hrat]
  linarith

/-- Existence and uniqueness of the root `r ∈ [0, 1/2)` to `charFunReal r = 1`. -/
theorem existsUnique_charFunReal_eq_one :
    ∃! r : ℝ, r ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ charFunReal r = 1 := by
  have hsub : Set.Icc (0 : ℝ) (1 / 3) ⊆ Set.Ico (0 : ℝ) (1 / 2) := fun x hx ↦
    ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  have hivt := intermediate_value_Icc (a := (0 : ℝ)) (b := 1 / 3) (by norm_num)
    (charFunReal_continuousOn.mono hsub)
  have hmem : (1 : ℝ) ∈ Set.Icc (charFunReal 0) (charFunReal (1 / 3)) := by
    rw [charFunReal_zero]
    exact ⟨zero_le_one, one_lt_charFunReal_one_third.le⟩
  obtain ⟨r, hrIcc, hreq⟩ := hivt hmem
  exact ⟨r, ⟨hsub hrIcc, hreq⟩, fun r' ⟨hr', hreq'⟩ ↦
    charFunReal_strictMonoOn.injOn hr' (hsub hrIcc) (hreq'.trans hreq.symm)⟩

/-- The dominant positive real singularity $r \in (0, 1/2)$ of $B(z)$, defined as the unique
solution in $[0, 1/2)$ to the characteristic equation $B(r^2) + \frac{2r}{1 - r} = 1$
(equivalently $\frac{1}{2} + \frac{1}{2} B(r^2) + \frac{r}{1 - r} = 1$, eq. ). -/
noncomputable def BAsympRadius : ℝ :=
  Classical.choose existsUnique_charFunReal_eq_one

/-- Membership and characteristic equation for `BAsympRadius`. -/
theorem BAsympRadius_spec :
    BAsympRadius ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ charFunReal BAsympRadius = 1 :=
  (Classical.choose_spec existsUnique_charFunReal_eq_one).1

/-- The characteristic root `BAsympRadius` satisfies $B(r^2) + \frac{2r}{1 - r} = 1$
(eq. ). -/
theorem BAsympRadius_eq :
    BSeries.evalAt (BAsympRadius ^ 2) + 2 * BAsympRadius / (1 - BAsympRadius) = 1 :=
  BAsympRadius_spec.2

/-- The characteristic root `BAsympRadius` lies in `(0, 1 / 2)`. -/
theorem BAsympRadius_mem_Ioo : BAsympRadius ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨lt_of_le_of_ne BAsympRadius_spec.1.1 (fun h0 ↦ ?_), BAsympRadius_spec.1.2⟩
  have h := BAsympRadius_spec.2
  rw [← h0, charFunReal_zero] at h
  exact zero_ne_one h

/-- Strict positivity of `BAsympRadius`. -/
theorem BAsympRadius_pos : 0 < BAsympRadius :=
  BAsympRadius_mem_Ioo.1

/-- Upper bound `BAsympRadius < 1 / 3` (`Section 3.3`). -/
theorem BAsympRadius_lt_one_third : BAsympRadius < 1 / 3 := by
  by_contra hle
  push Not at hle
  have h13 : (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hmono : charFunReal (1 / 3) ≤ charFunReal BAsympRadius :=
    charFunReal_strictMonoOn.monotoneOn h13 BAsympRadius_spec.1 hle
  linarith [one_lt_charFunReal_one_third, BAsympRadius_spec.2]

/-- Uniqueness of the characteristic root `BAsympRadius` on `[0, 1 / 2)`. -/
theorem BAsympRadius_unique {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / 2))
    (heq : BSeries.evalAt (x ^ 2) + 2 * x / (1 - x) = 1) : x = BAsympRadius :=
  (Classical.choose_spec existsUnique_charFunReal_eq_one).2 x ⟨hx, heq⟩

/-! ### 2. Functional Equation of $B(z)$ and Analytic Continuation -/

private lemma BSeries_functional_eq_on_ball {x : ℝ} (hx : |x| < 1 / 4) :
    BSeries.evalAt x =
      (1 / 2 : ℝ) * (BSeries.evalAt x) ^ 2 + (1 / 2 : ℝ) * BSeries.evalAt (x ^ 2) +
        x / (1 - x) := by
  have hx_lt1 : |x| < 1 := by linarith
  have hx_bounds := abs_lt.mp hx
  have hx_norm : ‖x‖ < 1 / 4 := by rwa [Real.norm_eq_abs]
  have hx_sum : HasSum (fun s : ℕ ↦ (b s : ℝ) * x ^ s) (BSeries.evalAt x) := by
    simpa [coeff_BSeries, smul_eq_mul] using BSeries_onOpenDisc_one_fourth.hasSum_evalAt hx_norm
  have hsq_lt : x ^ 2 < 1 / 4 := by nlinarith [hx_bounds.1, hx_bounds.2]
  have hsq_norm : ‖x ^ 2‖ < 1 / 4 := by rwa [Real.norm_of_nonneg (sq_nonneg x)]
  have hx2_sum : HasSum (fun k : ℕ ↦ (b k : ℝ) * (x ^ 2) ^ k) (BSeries.evalAt (x ^ 2)) := by
    simpa [coeff_BSeries, smul_eq_mul] using BSeries_onOpenDisc_one_fourth.hasSum_evalAt hsq_norm
  have hmul : HasSum (fun s : ℕ ↦ ∑ p ∈ Finset.antidiagonal s,
      ((b p.1 : ℝ) * x ^ p.1) * ((b p.2 : ℝ) * x ^ p.2))
      (BSeries.evalAt x ^ 2) := by
    rw [sq, ← hx_sum.tsum_eq]
    refine (hasSum_sum_range_mul_of_summable_norm hx_sum.summable.norm
      hx_sum.summable.norm).congr_fun fun s ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((b i : ℝ) * x ^ i) * ((b j : ℝ) * x ^ j))]
  have heven_inj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun a b (h : 2 * a = 2 * b) ↦ by omega
  have heven : HasSum (fun s : ℕ ↦ if Even s then (b (s / 2) : ℝ) * x ^ s else 0)
      (BSeries.evalAt (x ^ 2)) := by
    rw [← heven_inj.hasSum_iff (f := fun s : ℕ ↦ if Even s then (b (s / 2) : ℝ) * x ^ s else 0)]
    · refine hx2_sum.congr_fun fun k ↦ ?_
      change (if Even (2 * k) then (b ((2 * k) / 2) : ℝ) * x ^ (2 * k) else 0) =
        (b k : ℝ) * (x ^ 2) ^ k
      have hev2 : Even (2 * k) := ⟨k, two_mul k⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h), Nat.mul_div_cancel_left k zero_lt_two,
        pow_mul]
    · intro s hs
      rw [Set.mem_range, not_exists] at hs
      have hne : ¬ Even s := fun ⟨k, hk⟩ ↦ hs k (by omega)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
  have hgeom : HasSum (fun s : ℕ ↦ (if s = 0 then (0 : ℝ) else 1) * x ^ s) (x / (1 - x)) := by
    have h0 : HasSum (fun s : ℕ ↦ x ^ s) (1 - x)⁻¹ :=
      hasSum_geometric_of_abs_lt_one hx_lt1
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simp only [Finset.sum_range_one, pow_zero] at h1
    have hval : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      have hx1 : 1 - x ≠ 0 := by linarith [hx_bounds.2]
      field_simp
      ring
    rw [hval] at h1
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    refine h1.congr_fun fun n ↦ ?_
    simp [pow_succ']
  have htot := ((hmul.mul_left (1 / 2 : ℝ)).add (heven.mul_left (1 / 2 : ℝ))).add hgeom
  refine hx_sum.unique (htot.congr_fun fun s ↦ ?_)
  cases s with
  | zero =>
    simp
  | succ m =>
    have hanti : (∑ p ∈ Finset.antidiagonal (m + 1),
        ((b p.1 : ℝ) * x ^ p.1) * ((b p.2 : ℝ) * x ^ p.2)) =
        (∑ i ∈ Finset.Ico 1 (m + 1), (b (m + 1 - i) : ℝ) * (b i : ℝ)) * x ^ (m + 1) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ']
      simp only [b_zero, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show 1 + k = k + 1 by omega]
      calc (b (k + 1) : ℝ) * x ^ (k + 1) * ((b (m + 1 - (k + 1)) : ℝ) * x ^ (m + 1 - (k + 1)))
          = (b (m + 1 - (k + 1)) : ℝ) * (b (k + 1) : ℝ) *
              (x ^ (k + 1) * x ^ (m + 1 - (k + 1))) := by ring
        _ = (b (m + 1 - (k + 1)) : ℝ) * (b (k + 1) : ℝ) * x ^ (m + 1) := by
            rw [← pow_add, show k + 1 + (m + 1 - (k + 1)) = m + 1 by omega]
    have hite : (1 / 2 : ℝ) * (if Even (m + 1) then (b ((m + 1) / 2) : ℝ) * x ^ (m + 1) else 0) =
        (if Even (m + 1) then (1 / 2 : ℝ) * (b ((m + 1) / 2) : ℝ) else 0) * x ^ (m + 1) := by
      split_ifs <;> ring
    have hrec := b_rec (s := m + 1) (by omega)
    have hrecR : (b (m + 1) : ℝ) =
        (1 / 2 : ℝ) * (∑ i ∈ Finset.Ico 1 (m + 1), (b (m + 1 - i) : ℝ) * (b i : ℝ)) +
          (if Even (m + 1) then (1 / 2 : ℝ) * (b ((m + 1) / 2) : ℝ) else 0) + 1 := by
      have hr : ((b (m + 1) : ℚ) : ℝ) =
          (((1 / 2 : ℚ) * (∑ i ∈ Finset.Ico 1 (m + 1), (b (m + 1 - i) : ℚ) * (b i : ℚ)) +
            (if Even (m + 1) then (1 / 2 : ℚ) * (b ((m + 1) / 2) : ℚ) else 0) + 1 : ℚ) : ℝ) :=
        congrArg Rat.cast hrec
      push_cast at hr
      rw [apply_ite Rat.cast, Rat.cast_zero] at hr
      push_cast at hr
      exact hr
    have hsucc0 : (if m + 1 = 0 then (0 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
    rw [hanti, hite, hsucc0, one_mul, hrecR]
    ring

private lemma analyticOnNhd_BComplex {R : ℝ} (hR : 0 < R)
    (hRad : ENNReal.ofReal R ≤ BSeries.radius) :
    AnalyticOnNhd ℂ BComplex (Metric.ball (0 : ℂ) R) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n BComplexSeries
  have hfc_rad : BComplexSeries.radius = BSeries.radius :=
    PowerSeries.radius_map _ Complex.norm_real
  have hp_rad : ENNReal.ofReal R ≤ p.radius := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ BComplexSeries, hfc_rad]
    exact hRad
  have hp_pos : 0 < p.radius := (ENNReal.ofReal_pos.mpr hR).trans_le hp_rad
  have hsum : BComplex = p.sum :=
    funext fun z ↦ PowerSeries.evalAt_eq_ofScalarsSum BComplexSeries z
  rw [hsum]
  exact (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.mono
    (Metric.eball_ofReal (x := (0 : ℂ)) (ε := R) ▸ Metric.eball_subset_eball hp_rad)

private noncomputable def charComplexFun (z : ℂ) : ℂ :=
  1 - BComplex (z ^ 2) - 2 * z / (1 - z)

private lemma analyticOnNhd_charComplexFun :
    AnalyticOnNhd ℂ charComplexFun (Metric.ball (0 : ℂ) (1 / 2)) := by
  have hB_an : AnalyticOnNhd ℂ BComplex (Metric.ball (0 : ℂ) (1 / 4)) :=
    analyticOnNhd_BComplex (by norm_num) BSeries_rad14
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    nlinarith [norm_nonneg z]
  have hz1 : 1 - z ≠ 0 := by
    intro h0
    have hnorm : ‖z‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z := by
    fun_prop
  have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ BComplex (w ^ 2)) z :=
    (hB_an (z ^ 2) hz2).comp (g := BComplex) (f := fun w : ℂ ↦ w ^ 2) hpow
  exact (analyticAt_const.sub hcomp).sub
    ((analyticAt_const.mul analyticAt_id).div (analyticAt_const.sub analyticAt_id) hz1)

private lemma charComplexFun_ofReal {x : ℝ} :
    charComplexFun (x : ℂ) = ((1 - charFunReal x : ℝ) : ℂ) := by
  have hB : BComplex ((x : ℂ) ^ 2) = ((BSeries.evalAt (x ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, BComplex, BComplexSeries, PowerSeries.evalAt_map_algebraMap]
    exact PowerSeries.evalAt_complex_ofReal BSeries (x ^ 2)
  rw [charComplexFun, hB, charFunReal, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma charComplexFun_eq_zero_iff_on_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) BAsympRadius) :
    charComplexFun z = 0 ↔ z = (BAsympRadius : ℂ) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hr_pos : 0 < BAsympRadius := BAsympRadius_pos
    have hr_13 : BAsympRadius < 1 / 3 := BAsympRadius_lt_one_third
    have hznorm : ‖z‖ ≤ BAsympRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz1 : 1 - z ≠ 0 := by
      intro h
      have : ‖z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
      linarith
    have heq1 : BComplex (z ^ 2) + 2 * z / (1 - z) = 1 := by
      have := sub_eq_zero.mp h0
      linear_combination -this
    have hB_le : ‖BComplex (z ^ 2)‖ ≤ BSeries.evalAt (BAsympRadius ^ 2) := by
      have hz2_lt : ‖z ^ 2‖ < 1 / 4 := by
        rw [norm_pow]
        nlinarith [norm_nonneg z]
      have hnorm_le : ‖BComplex (z ^ 2)‖ ≤ BSeries.evalAt ‖z ^ 2‖ :=
        PowerSeries.norm_evalAt_map_ofReal_le BSeries_onOpenDisc_one_fourth hz2_lt
      have hmono : BSeries.evalAt ‖z ^ 2‖ ≤ BSeries.evalAt (BAsympRadius ^ 2) :=
        PowerSeries.evalAt_mono BSeries_onOpenDisc_one_fourth (norm_nonneg _)
          (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hznorm 2)
          (by nlinarith)
      exact hnorm_le.trans hmono
    have h1z_lb : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) z
    have h1z_pos : 0 < 1 - ‖z‖ := by linarith
    have hrat_le : ‖2 * z / (1 - z)‖ ≤ 2 * BAsympRadius / (1 - BAsympRadius) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      calc 2 * ‖z‖ / ‖1 - z‖ ≤ 2 * ‖z‖ / (1 - ‖z‖) :=
            div_le_div_of_nonneg_left (by positivity) h1z_pos h1z_lb
        _ ≤ 2 * BAsympRadius / (1 - BAsympRadius) := by
            rw [div_le_div_iff₀ h1z_pos (by linarith)]
            nlinarith
    have htri : (1 : ℝ) ≤ ‖BComplex (z ^ 2)‖ + ‖2 * z / (1 - z)‖ := by
      have h1 : (1 : ℝ) = ‖BComplex (z ^ 2) + 2 * z / (1 - z)‖ := by rw [heq1, norm_one]
      exact h1 ▸ norm_add_le _ _
    have hsum1 : BSeries.evalAt (BAsympRadius ^ 2) + 2 * BAsympRadius / (1 - BAsympRadius) = 1 :=
      BAsympRadius_eq
    have hrat_eq : ‖2 * z / (1 - z)‖ = 2 * BAsympRadius / (1 - BAsympRadius) := by linarith
    have hnorm_eq : ‖z‖ = BAsympRadius := by
      by_contra hne
      have hlt : ‖z‖ < BAsympRadius := lt_of_le_of_ne hznorm hne
      have hstrict : 2 * ‖z‖ / (1 - ‖z‖) < 2 * BAsympRadius / (1 - BAsympRadius) := by
        rw [div_lt_div_iff₀ h1z_pos (by linarith)]
        nlinarith
      have hle' : ‖2 * z / (1 - z)‖ ≤ 2 * ‖z‖ / (1 - ‖z‖) := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_left (by positivity) h1z_pos h1z_lb
      linarith
    have h1z_eq : ‖1 - z‖ = 1 - BAsympRadius := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, hnorm_eq] at hrat_eq
      have hpos1 : 0 < 1 - BAsympRadius := by linarith
      have hpos2 : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
      rw [div_eq_div_iff hpos2.ne' hpos1.ne'] at hrat_eq
      nlinarith
    have hsq1 : Complex.normSq (1 - z) = (1 - BAsympRadius) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, h1z_eq]
    have hsqz : Complex.normSq z = BAsympRadius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hnorm_eq]
    rw [Complex.normSq_apply] at hsq1 hsqz
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq1
    have hre : z.re = BAsympRadius := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Complex.ext hre him
  · rintro rfl
    rw [charComplexFun_ofReal, BAsympRadius_spec.2, sub_self, Complex.ofReal_zero]

/-! ### 3. Derivative at `r`, Factoring the Simple Zero, and Radius `β = r` -/

/-- The asymptotic prefactor constant
$$\gamma = \sqrt{2 r \left(r B'(r^2) + \frac{1}{(1 - r)^2}\right)}$$
appearing in `Theorem 5`. -/
noncomputable def BAsympConst : ℝ :=
  Real.sqrt (2 * BAsympRadius *
    (BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) + 1 / (1 - BAsympRadius) ^ 2))

private lemma BSeries_deriv_sq_nonneg :
    0 ≤ (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) := by
  have hr2_lt : BAsympRadius ^ 2 < 1 / 4 := by
    have hr0 := BAsympRadius_pos
    have hr13 := BAsympRadius_lt_one_third
    nlinarith
  have hd_disc : (d⁄dX BSeries).OnOpenDisc (1 / 4) := BSeries_onOpenDisc_one_fourth.derivative
  exact PowerSeries.evalAt_nonneg hd_disc (sq_nonneg BAsympRadius) hr2_lt

/-- Square of the asymptotic prefactor constant `BAsympConst`. -/
theorem BAsympConst_sq :
    BAsympConst ^ 2 = 2 * BAsympRadius *
      (BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) + 1 / (1 - BAsympRadius) ^ 2) := by
  have hr0 := BAsympRadius_pos
  have hr12 := BAsympRadius_mem_Ioo.2
  have hd_nn := BSeries_deriv_sq_nonneg
  have hpos : 0 ≤ 2 * BAsympRadius *
      (BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) + 1 / (1 - BAsympRadius) ^ 2) := by
    positivity
  exact Real.sq_sqrt hpos

/-- Strict positivity of `BAsympConst` (`γ > 0`). -/
theorem BAsympConst_pos : 0 < BAsympConst := by
  have hr0 := BAsympRadius_pos
  have hr12 := BAsympRadius_mem_Ioo.2
  have hd_nn := BSeries_deriv_sq_nonneg
  have hden : 0 < 1 / (1 - BAsympRadius) ^ 2 :=
    one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr (by linarith)))
  have hpos : 0 < 2 * BAsympRadius *
      (BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) +
        1 / (1 - BAsympRadius) ^ 2) :=
    mul_pos (mul_pos two_pos hr0) (add_pos_of_nonneg_of_pos (mul_nonneg hr0.le hd_nn) hden)
  rw [BAsympConst, Real.sqrt_pos]
  exact hpos

private lemma deriv_BComplex_ofReal {x : ℝ} (hx : |x| < 1 / 4) :
    deriv BComplex (x : ℂ) = (((d⁄dX BSeries).evalAt x : ℝ) : ℂ) := by
  have hdR : HasDerivAt BSeries.evalAt ((d⁄dX BSeries).evalAt x) x :=
    BSeries_onOpenDisc_one_fourth.hasDerivAt_evalAt hx
  have hdRC : HasDerivAt (fun t : ℝ ↦ ((BSeries.evalAt t : ℝ) : ℂ))
      (((d⁄dX BSeries).evalAt x : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdR
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hB_diff : DifferentiableAt ℂ BComplex (x : ℂ) :=
    (analyticOnNhd_BComplex (by norm_num) BSeries_rad14 (x : ℂ) hx_ball).differentiableAt
  have hdC : HasDerivAt (fun t : ℝ ↦ BComplex (t : ℂ)) (deriv BComplex (x : ℂ)) x := by
    have h := hB_diff.hasDerivAt.comp x Complex.ofRealCLM.hasDerivAt
    simpa [Function.comp_def] using h
  have hfun : (fun t : ℝ ↦ BComplex (t : ℂ)) = fun t : ℝ ↦ ((BSeries.evalAt t : ℝ) : ℂ) := by
    ext t
    rw [BComplex, BComplexSeries, PowerSeries.evalAt_map_algebraMap]
    exact PowerSeries.evalAt_complex_ofReal BSeries t
  have hdC' : HasDerivAt (fun t : ℝ ↦ ((BSeries.evalAt t : ℝ) : ℂ))
      (deriv BComplex (x : ℂ)) x := hfun ▸ hdC
  exact hdC'.unique hdRC

private lemma deriv_charComplexFun_radius :
    deriv charComplexFun (BAsympRadius : ℂ) =
      -((2 * (BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) +
        1 / (1 - BAsympRadius) ^ 2) : ℝ) : ℂ) := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hr13 := BAsympRadius_lt_one_third
  have hr2_abs : |r ^ 2| < 1 / 4 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have hr2_ball : (r : ℂ) ^ 2 ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith
  have hB_diff : DifferentiableAt ℂ BComplex ((r : ℂ) ^ 2) :=
    (analyticOnNhd_BComplex (by norm_num) BSeries_rad14 ((r : ℂ) ^ 2) hr2_ball).differentiableAt
  have hpow2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (r : ℂ)) (r : ℂ) := by
    have h := hasDerivAt_pow 2 (r : ℂ)
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat] at h
    exact h
  have hB2 : HasDerivAt (fun z : ℂ ↦ BComplex (z ^ 2))
      (deriv BComplex ((r : ℂ) ^ 2) * (2 * (r : ℂ))) (r : ℂ) :=
    HasDerivAt.comp (r : ℂ) (h := fun z : ℂ ↦ z ^ 2) hB_diff.hasDerivAt hpow2
  have hr1 : (1 - (r : ℂ)) ≠ 0 := by
    intro h
    have h' : 1 - r = 0 := Complex.ofReal_injective (by simpa using h)
    linarith
  have hrat : HasDerivAt (fun z : ℂ ↦ 2 * z / (1 - z)) (2 / (1 - (r : ℂ)) ^ 2) (r : ℂ) := by
    have hnum : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 (r : ℂ) := by
      simpa using (hasDerivAt_id (r : ℂ)).const_mul (2 : ℂ)
    have hden : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) (r : ℂ) := by
      simpa using (hasDerivAt_id (r : ℂ)).const_sub (1 : ℂ)
    have hdiv := hnum.div hden hr1
    have halg : (2 * (1 - (r : ℂ)) - 2 * (r : ℂ) * (-1)) / (1 - (r : ℂ)) ^ 2 =
        2 / (1 - (r : ℂ)) ^ 2 := by
      field_simp
      ring
    rwa [halg] at hdiv
  have hH : HasDerivAt charComplexFun
      (-(deriv BComplex ((r : ℂ) ^ 2) * (2 * (r : ℂ))) - 2 / (1 - (r : ℂ)) ^ 2) (r : ℂ) :=
    (((hasDerivAt_const (r : ℂ) (1 : ℂ)).sub hB2).sub hrat).congr_deriv (by ring)
  rw [hH.deriv, ← Complex.ofReal_pow, deriv_BComplex_ofReal hr2_abs]
  push_cast
  ring

private lemma neg_radius_mul_deriv_charComplexFun :
    -(BAsympRadius : ℂ) * deriv charComplexFun (BAsympRadius : ℂ) =
      ((BAsympConst ^ 2 : ℝ) : ℂ) := by
  rw [deriv_charComplexFun_radius, BAsympConst_sq]
  push_cast
  ring

private lemma deriv_charComplexFun_ne_zero :
    deriv charComplexFun (BAsympRadius : ℂ) ≠ 0 := by
  intro h0
  have h := neg_radius_mul_deriv_charComplexFun
  rw [h0, mul_zero] at h
  have hsq : BAsympConst ^ 2 = 0 := Complex.ofReal_injective h.symm
  exact BAsympConst_pos.ne' (sq_eq_zero_iff.mp hsq)

private noncomputable def charQuotient (z : ℂ) : ℂ :=
  Complex.simpleZeroQuotient charComplexFun (BAsympRadius : ℂ) z

private lemma exists_ball_charQuotient_ne_zero :
    ∃ r₀ : ℝ, BAsympRadius < r₀ ∧ r₀ < 1 / 2 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0 := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hr13 := BAsympRadius_lt_one_third
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_ball12 : (r : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    linarith
  have hr_zero : charComplexFun (r : ℂ) = 0 := by
    rw [charComplexFun_ofReal, BAsympRadius_spec.2, sub_self, Complex.ofReal_zero]
  have hQ_diff : DifferentiableOn ℂ charQuotient (Metric.ball (0 : ℂ) (1 / 2)) :=
    Complex.differentiableOn_simpleZeroQuotient analyticOnNhd_charComplexFun.differentiableOn
      hr_ball12 hr_ne hr_zero
  have hQ_ne_cball : ∀ z ∈ Metric.closedBall (0 : ℂ) r, charQuotient z ≠ 0 := by
    intro z hz
    by_cases hzr : z = (r : ℂ)
    · subst hzr
      rw [charQuotient, Complex.simpleZeroQuotient_self]
      exact mul_ne_zero (neg_ne_zero.mpr hr_ne) deriv_charComplexFun_ne_zero
    · rw [charQuotient, Complex.simpleZeroQuotient_of_ne hzr]
      exact div_ne_zero
        (fun h0 ↦ hzr ((charComplexFun_eq_zero_iff_on_closedBall hz).mp h0))
        (fun h0 ↦ hzr ((div_eq_one_iff_eq hr_ne).mp (sub_eq_zero.mp h0).symm))
  have hcball_nonempty : (Metric.closedBall (0 : ℂ) r).Nonempty :=
    Metric.nonempty_closedBall.mpr hr0.le
  have hcball_sub12 : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (1 / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨zmin, hzmin_mem, hzmin_le⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn
    hcball_nonempty (hQ_diff.continuousOn.mono hcball_sub12).norm
  set ε : ℝ := ‖charQuotient zmin‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr (hQ_ne_cball zmin hzmin_mem))
  have hcball512_sub12 : Metric.closedBall (0 : ℂ) (5 / 12) ⊆ Metric.ball (0 : ℂ) (1 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have huc : UniformContinuousOn charQuotient (Metric.closedBall (0 : ℂ) (5 / 12)) :=
    (isCompact_closedBall (0 : ℂ) (5 / 12)).uniformContinuousOn_of_continuous
      (hQ_diff.continuousOn.mono hcball512_sub12)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  set r₀ : ℝ := min (5 / 12) (r + δ / 2)
  refine ⟨r₀, lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rcases le_or_gt ‖z‖ r with hzr | hzr
  · exact hQ_ne_cball z (by simpa [Metric.mem_closedBall, dist_zero_right] using hzr)
  · have hz0 : 0 < ‖z‖ := hr0.trans hzr
    set w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ r hz0.ne'
    have hw_cball : w ∈ Metric.closedBall (0 : ℂ) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm.le
    have hz_512 : z ∈ Metric.closedBall (0 : ℂ) (5 / 12) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.le.trans (min_le_left _ _)
    have hw_512 : w ∈ Metric.closedBall (0 : ℂ) (5 / 12) := by
      rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
      linarith
    have hzw_dist : dist z w < δ := by
      rw [dist_eq_norm]
      have hzw_eq : z - w = (((‖z‖ - r) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]
        push_cast
        have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
        field_simp
      rw [hzw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
      have hz_rδ : ‖z‖ < r + δ / 2 := hz.trans_le (min_le_right _ _)
      linarith
    have hQ_dist : ‖charQuotient z - charQuotient w‖ < ε := by
      simpa [dist_eq_norm] using hδ_uc z hz_512 w hw_512 hzw_dist
    have hQw_lb : 2 * ε ≤ ‖charQuotient w‖ := by
      have hmin : ‖charQuotient zmin‖ ≤ ‖charQuotient w‖ := hzmin_le hw_cball
      dsimp [ε]
      linarith
    have htri : ‖charQuotient w‖ - ‖charQuotient z - charQuotient w‖ ≤ ‖charQuotient z‖ := by
      have hsub := norm_sub_norm_le (charQuotient w) (charQuotient z)
      rw [norm_sub_rev] at hsub
      linarith
    exact norm_pos_iff.mp (by linarith)

private noncomputable def charLog (z : ℂ) : ℂ :=
  Complex.holomorphicLogOnBall charQuotient 0 z

private noncomputable def BExt (z : ℂ) : ℂ :=
  1 - (1 - z / (BAsympRadius : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp ((1 / 2 : ℂ) * charLog z)

private lemma charQuotient_ofReal_pos {x : ℝ} (hx0 : 0 ≤ x) (hxr : x < BAsympRadius) :
    0 < ((1 - charFunReal x) / (1 - x / BAsympRadius)) ∧
      charQuotient (x : ℂ) = (((1 - charFunReal x) / (1 - x / BAsympRadius) : ℝ) : ℂ) := by
  have h1xr : 0 < 1 - x / BAsympRadius := sub_pos.mpr ((div_lt_one BAsympRadius_pos).mpr hxr)
  have hcf : charFunReal x < 1 := by
    rw [← BAsympRadius_spec.2]
    exact charFunReal_strictMonoOn ⟨hx0, hxr.trans BAsympRadius_mem_Ioo.2⟩ BAsympRadius_spec.1 hxr
  refine ⟨div_pos (sub_pos.mpr hcf) h1xr, ?_⟩
  have hne : (x : ℂ) ≠ (BAsympRadius : ℂ) := fun h ↦ hxr.ne (Complex.ofReal_injective h)
  rw [charQuotient, Complex.simpleZeroQuotient_of_ne hne, charComplexFun_ofReal]
  push_cast
  rfl

private lemma differentiableOn_charQuotient {r₀ : ℝ} (hr₀12 : r₀ < 1 / 2) :
    DifferentiableOn ℂ charQuotient (Metric.ball (0 : ℂ) r₀) := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_ball12 : (r : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact BAsympRadius_mem_Ioo.2
  have hr_zero : charComplexFun (r : ℂ) = 0 := by
    rw [charComplexFun_ofReal, BAsympRadius_spec.2, sub_self, Complex.ofReal_zero]
  exact (Complex.differentiableOn_simpleZeroQuotient analyticOnNhd_charComplexFun.differentiableOn
    hr_ball12 hr_ne hr_zero).mono (Metric.ball_subset_ball hr₀12.le)

private lemma exp_charLog_zero : Complex.exp (0 : ℂ) = charQuotient 0 := by
  have hr_ne : (BAsympRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr BAsympRadius_pos.ne'
  rw [Complex.exp_zero, charQuotient, Complex.simpleZeroQuotient_zero hr_ne,
    show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
    charComplexFun_ofReal, charFunReal_zero, sub_zero, Complex.ofReal_one]

private lemma exp_charLog_eq {r₀ : ℝ} (hr₀12 : r₀ < 1 / 2)
    (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₀) :
    Complex.exp (charLog z) = charQuotient z :=
  Complex.exp_holomorphicLogOnBall (differentiableOn_charQuotient hr₀12) hQ_ne
    exp_charLog_zero hz

private lemma analyticOnNhd_charLog {r₀ : ℝ} (hr₀12 : r₀ < 1 / 2)
    (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0) :
    AnalyticOnNhd ℂ charLog (Metric.ball (0 : ℂ) r₀) :=
  Complex.analyticOnNhd_holomorphicLogOnBall (differentiableOn_charQuotient hr₀12) hQ_ne
    exp_charLog_zero

private lemma charLog_im_eq_zero_on_Icc {r₀ : ℝ} (hrr₀ : BAsympRadius < r₀) (hr₀12 : r₀ < 1 / 2)
    (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) BAsympRadius) :
    (charLog (x : ℂ)).im = 0 := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hL_cont : ContinuousOn (fun t : ℝ ↦ (charLog (t : ℂ)).im) (Set.Icc 0 r) := by
    refine Complex.continuous_im.continuousOn.comp
      ((Complex.continuousOn_holomorphicLogOnBall (L₀ := 0)
        (differentiableOn_charQuotient hr₀12) hQ_ne).comp
        Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_) (Set.mapsTo_image _ _)
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hrr₀
  have hsin_zero : ∀ t ∈ Set.Ico (0 : ℝ) r, Real.sin (charLog (t : ℂ)).im = 0 := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2.trans hrr₀
    have hexp := exp_charLog_eq hr₀12 hQ_ne ht_ball
    obtain ⟨_, hQt⟩ := charQuotient_ofReal_pos ht.1 ht.2
    rw [hQt] at hexp
    have him : (Complex.exp (charLog (t : ℂ))).im = 0 := by
      rw [hexp, Complex.ofReal_im]
    rw [Complex.exp_im] at him
    exact (mul_eq_zero.mp him).resolve_left (Real.exp_pos _).ne'
  have him_Ico : ∀ t ∈ Set.Ico (0 : ℝ) r, (charLog (t : ℂ)).im = 0 := by
    intro t ht
    by_contra ht0
    have h0_im : (charLog ((0 : ℝ) : ℂ)).im = 0 := by
      simp [charLog]
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hivt := intermediate_value_Icc' ht.1 (hL_cont.mono (Set.Icc_subset_Icc_right ht.2.le))
      rw [h0_im] at hivt
      set y : ℝ := max (charLog (t : ℂ)).im (-(Real.pi / 2))
      have hy_mem : y ∈ Set.Icc (charLog (t : ℂ)).im 0 :=
        ⟨le_max_left _ _, max_le hneg.le (by linarith [Real.pi_pos])⟩
      obtain ⟨s, hsIcc, hsy⟩ := hivt hy_mem
      have hsIco : s ∈ Set.Ico (0 : ℝ) r := ⟨hsIcc.1, hsIcc.2.trans_lt ht.2⟩
      have hsin_y : Real.sin y = 0 := hsy ▸ hsin_zero s hsIco
      have hy_neg : 0 < -y := by
        dsimp [y]
        have : max (charLog (t : ℂ)).im (-(Real.pi / 2)) < 0 :=
          max_lt hneg (by linarith [Real.pi_pos])
        linarith
      have hy_pi : -y < Real.pi := by
        dsimp [y]
        have : -(Real.pi / 2) ≤ max (charLog (t : ℂ)).im (-(Real.pi / 2)) := le_max_right _ _
        linarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (-y) := Real.sin_pos_of_pos_of_lt_pi hy_neg hy_pi
      rw [Real.sin_neg, hsin_y, neg_zero] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    · have hivt := intermediate_value_Icc ht.1 (hL_cont.mono (Set.Icc_subset_Icc_right ht.2.le))
      rw [h0_im] at hivt
      set y : ℝ := min (charLog (t : ℂ)).im (Real.pi / 2)
      have hy_mem : y ∈ Set.Icc 0 (charLog (t : ℂ)).im :=
        ⟨le_min hpos.le (by linarith [Real.pi_pos]), min_le_left _ _⟩
      obtain ⟨s, hsIcc, hsy⟩ := hivt hy_mem
      have hsIco : s ∈ Set.Ico (0 : ℝ) r := ⟨hsIcc.1, hsIcc.2.trans_lt ht.2⟩
      have hsin_y : Real.sin y = 0 := hsy ▸ hsin_zero s hsIco
      have hy_pos : 0 < y := lt_min hpos (by linarith [Real.pi_pos])
      have hy_pi : y < Real.pi :=
        (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
      exact (Real.sin_pos_of_pos_of_lt_pi hy_pos hy_pi).ne' hsin_y
  rcases eq_or_lt_of_le hx.2 with rfl | hxr
  · have hsub : Set.Ioo (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) r := fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
    have hlim : Tendsto (fun t : ℝ ↦ (charLog (t : ℂ)).im) (𝓝[Set.Ioo (0 : ℝ) r] r)
        (𝓝 (charLog (r : ℂ)).im) :=
      (hL_cont.continuousWithinAt ⟨hr0.le, le_rfl⟩).mono_left (nhdsWithin_mono r hsub)
    have hev : (fun t : ℝ ↦ (charLog (t : ℂ)).im) =ᶠ[𝓝[Set.Ioo (0 : ℝ) r] r] 0 :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ him_Ico t ⟨ht.1.le, ht.2⟩
    have : (𝓝[Set.Ioo (0 : ℝ) r] r).NeBot := right_nhdsWithin_Ioo_neBot hr0
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  · exact him_Ico x ⟨hx.1, hxr⟩

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_comm, mul_assoc, show (1 / 2 : ℂ) * (2 : ℂ) = 1 by norm_num, mul_one, Complex.exp_log hw]

private lemma norm_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hsq : ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = (‖w‖ ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← norm_pow, cpow_half_sq hw, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
      norm_num
    nlinarith [norm_nonneg (w ^ (1 / 2 : ℂ)), Real.rpow_nonneg (norm_nonneg w) (1 / 2 : ℝ)]

private lemma analyticOnNhd_BExt {r₀ : ℝ} (hrr₀ : BAsympRadius < r₀) (hr₀12 : r₀ < 1 / 2)
    (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0) :
    AnalyticOnNhd ℂ BExt (Metric.ball (0 : ℂ) BAsympRadius) := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hL_an : AnalyticOnNhd ℂ charLog (Metric.ball (0 : ℂ) r₀) :=
    analyticOnNhd_charLog hr₀12 hQ_ne
  intro z hz
  have hz_r₀ : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball hrr₀.le hz
  have hslit : 1 - z / (r : ℂ) ∈ Complex.slitPlane := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hnorm : ‖z / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
      exact hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : (z / (r : ℂ)).re ≤ ‖z / (r : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / (r : ℂ)) ^ (1 / 2 : ℂ)) z :=
    (analyticAt_const.sub ((analyticAt_id (𝕜 := ℂ)).div analyticAt_const hr_ne)).cpow
      analyticAt_const hslit
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * charLog w)) z :=
    (analyticAt_const.mul (hL_an z hz_r₀)).cexp
  exact analyticAt_const.sub (h1.mul h2)

private lemma one_sub_BExt_sq {r₀ : ℝ} (hrr₀ : BAsympRadius < r₀) (hr₀12 : r₀ < 1 / 2)
    (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) BAsympRadius) :
    (1 - BExt z) ^ 2 = charComplexFun z := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_zero : charComplexFun (r : ℂ) = 0 := by
    rw [charComplexFun_ofReal, BAsympRadius_spec.2, sub_self, Complex.ofReal_zero]
  have hz_r₀ : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball hrr₀.le hz
  have h1zr : 1 - z / (r : ℂ) ≠ 0 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    intro h0
    have heq : z = (r : ℂ) := (div_eq_one_iff_eq hr_ne).mp (sub_eq_zero.mp h0).symm
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hz
    exact lt_irrefl r hz
  have hsub : 1 - BExt z =
      (1 - z / (r : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp ((1 / 2 : ℂ) * charLog z) := by
    dsimp [BExt]
    ring
  rw [hsub, mul_pow, cpow_half_sq h1zr, ← Complex.exp_nat_mul]
  push_cast
  have hexp := exp_charLog_eq hr₀12 hQ_ne hz_r₀
  rw [← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul, hexp]
  exact Complex.one_sub_div_mul_simpleZeroQuotient hr_ne hr_zero

private lemma BExt_eq_BSeries_on_Ioo_min {r₀ : ℝ} (hrr₀ : BAsympRadius < r₀) (hr₀12 : r₀ < 1 / 2)
    (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0) :
    ∀ x ∈ Set.Ioo (0 : ℝ) (min (1 / 4) BAsympRadius),
      BExt (x : ℂ) = ((BSeries.evalAt x : ℝ) : ℂ) := by
  set r := BAsympRadius
  set m : ℝ := min (1 / 4) r
  have hm_pos : 0 < m := lt_min (by norm_num) BAsympRadius_pos
  have hcont_B : ContinuousOn (fun x : ℝ ↦ 1 - BSeries.evalAt x) (Set.Ico 0 m) := by
    refine continuousOn_const.sub fun x hx ↦ ?_
    have hx_abs : |x| < 1 / 4 := by
      rw [abs_of_nonneg hx.1]
      exact hx.2.trans_le (min_le_left _ _)
    exact (BSeries_onOpenDisc_one_fourth.hasDerivAt_evalAt hx_abs).continuousAt.continuousWithinAt
  have hpos_B : ∀ x ∈ Set.Ico (0 : ℝ) m, 0 < 1 - BSeries.evalAt x := by
    intro x hx
    have h0_val : (1 - BSeries.evalAt 0 : ℝ) = 1 := by
      rw [BSeries_evalAt_zero, sub_zero]
    have hne : ∀ y ∈ Set.Ico (0 : ℝ) m, (1 - BSeries.evalAt y : ℝ) ≠ 0 := by
      intro y hy h0
      have hy_abs : |y| < 1 / 4 := by
        rw [abs_of_nonneg hy.1]
        exact hy.2.trans_le (min_le_left _ _)
      have hfeq := BSeries_functional_eq_on_ball hy_abs
      have hsq : (1 - BSeries.evalAt y) ^ 2 = 1 - charFunReal y := by
        dsimp [charFunReal]
        linear_combination -2 * hfeq
      rw [h0, zero_pow two_ne_zero] at hsq
      have hy_r : y < r := hy.2.trans_le (min_le_right _ _)
      have hcf_lt : charFunReal y < 1 := by
        rw [← BAsympRadius_spec.2]
        exact charFunReal_strictMonoOn ⟨hy.1, hy_r.trans BAsympRadius_mem_Ioo.2⟩
          BAsympRadius_spec.1 hy_r
      linarith
    by_contra hle
    push Not at hle
    have hlt : 1 - BSeries.evalAt x < 0 := lt_of_le_of_ne hle (hne x hx)
    have hivt := intermediate_value_Icc' hx.1 (hcont_B.mono (Set.Icc_subset_Ico_right hx.2))
    rw [h0_val] at hivt
    obtain ⟨y, hyIcc, hy0⟩ := hivt ⟨hlt.le, zero_le_one⟩
    exact hne y ⟨hyIcc.1, hyIcc.2.trans_lt hx.2⟩ hy0
  intro x hx
  have hxm : x ∈ Set.Ico (0 : ℝ) m := ⟨hx.1.le, hx.2⟩
  have hxr : x < r := hx.2.trans_le (min_le_right _ _)
  have him_zero : (charLog (x : ℂ)).im = 0 :=
    charLog_im_eq_zero_on_Icc hrr₀ hr₀12 hQ_ne ⟨hx.1.le, hxr.le⟩
  have hL_real : charLog (x : ℂ) = ((charLog (x : ℂ)).re : ℂ) :=
    Complex.ext rfl him_zero
  have h1xr_pos : 0 < 1 - x / r := sub_pos.mpr ((div_lt_one BAsympRadius_pos).mpr hxr)
  set sR : ℝ := (1 - x / r) ^ (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * (charLog (x : ℂ)).re)
  have hsR_pos : 0 < sR := mul_pos (Real.rpow_pos_of_pos h1xr_pos _) (Real.exp_pos _)
  have hS_eq : (1 - (x : ℂ) / (r : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp ((1 / 2 : ℂ) * charLog (x : ℂ)) =
      (sR : ℂ) := by
    rw [hL_real]
    have hpow : (1 - (x : ℂ) / (r : ℂ)) ^ (1 / 2 : ℂ) =
        (((1 - x / r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      have hbase : (1 - (x : ℂ) / (r : ℂ)) = ((1 - x / r : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
      have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hbase, hexp, ← Complex.ofReal_cpow h1xr_pos.le]
    have hexp : Complex.exp ((1 / 2 : ℂ) * ((charLog (x : ℂ)).re : ℂ)) =
        ((Real.exp ((1 / 2 : ℝ) * (charLog (x : ℂ)).re) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) * ((charLog (x : ℂ)).re : ℂ) =
        (((1 / 2 : ℝ) * (charLog (x : ℂ)).re : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    rw [hpow, hexp, ← Complex.ofReal_mul]
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hxr
  have h1B_sq : ((1 - BExt (x : ℂ)) : ℂ) ^ 2 = ((1 - BSeries.evalAt x : ℝ) : ℂ) ^ 2 := by
    rw [one_sub_BExt_sq hrr₀ hr₀12 hQ_ne hx_ball, charComplexFun_ofReal]
    have hx_abs : |x| < 1 / 4 := by
      rw [abs_of_nonneg hx.1.le]
      exact hx.2.trans_le (min_le_left _ _)
    have hfeq := BSeries_functional_eq_on_ball hx_abs
    have hsqR : (1 - BSeries.evalAt x) ^ 2 = 1 - charFunReal x := by
      rw [charFunReal]
      linear_combination -2 * hfeq
    rw [← hsqR, Complex.ofReal_pow]
  have h1B_sub : 1 - BExt (x : ℂ) = (sR : ℂ) := by
    dsimp [BExt]
    rw [hS_eq]
    ring
  rw [h1B_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at h1B_sq
  have hsq_real : sR ^ 2 = (1 - BSeries.evalAt x) ^ 2 := Complex.ofReal_injective h1B_sq
  have hsR_eq : sR = 1 - BSeries.evalAt x := by
    nlinarith [hsR_pos, hpos_B x hxm]
  have hBExt_eq : BExt (x : ℂ) = 1 - (sR : ℂ) := by
    dsimp [BExt]
    rw [hS_eq]
  rw [hBExt_eq, hsR_eq, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma BSeries_radius_ge_and_eq_on_ball {r₀ : ℝ} (hrr₀ : BAsympRadius < r₀)
    (hr₀12 : r₀ < 1 / 2) (hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charQuotient z ≠ 0) :
    ENNReal.ofReal BAsympRadius ≤ BSeries.radius ∧
      Set.EqOn BExt BComplex (Metric.ball (0 : ℂ) BAsympRadius) := by
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hBExt_an : AnalyticOnNhd ℂ BExt (Metric.ball (0 : ℂ) r) :=
    analyticOnNhd_BExt hrr₀ hr₀12 hQ_ne
  have hm_pos : 0 < min (1 / 4) r := lt_min (by norm_num) hr0
  have heq_on_ball : ∀ R : ℝ, 0 < R → R ≤ r → ENNReal.ofReal R ≤ BSeries.radius →
      Set.EqOn BExt BComplex (Metric.ball (0 : ℂ) R) := by
    intro R hR0 hRr hRad
    have hB_an : AnalyticOnNhd ℂ BComplex (Metric.ball (0 : ℂ) R) :=
      analyticOnNhd_BComplex hR0 hRad
    have hBExt_anR : AnalyticOnNhd ℂ BExt (Metric.ball (0 : ℂ) R) :=
      hBExt_an.mono (Metric.ball_subset_ball hRr)
    set c : ℝ := min (1 / 4) R / 2
    have hc_pos : 0 < c := half_pos (lt_min (by norm_num) hR0)
    have hc_ball : (c : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      have hmR : min (1 / 4) R ≤ R := min_le_right _ _
      change min (1 / 4) R / 2 < R
      linarith
    have hfreq : ∃ᶠ z in 𝓝[≠] (c : ℂ), BExt z = BComplex z := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hW_open, hcW, hWV⟩ := hV
      obtain ⟨ε, hε_pos, hεW⟩ := Metric.isOpen_iff.mp hW_open (c : ℂ) hcW
      set y : ℝ := c + min (ε / 2) (min (1 / 4) R / 4)
      have hy_gt : c < y :=
        lt_add_of_pos_right c (lt_min (half_pos hε_pos) (by positivity))
      have hy_lt : y < min (1 / 4) r := by
        have h1 : min (ε / 2) (min (1 / 4) R / 4) ≤ min (1 / 4) R / 4 := min_le_right _ _
        have h2 : min (1 / 4) R ≤ min (1 / 4) r := min_le_min_left _ hRr
        change min (1 / 4) R / 2 + min (ε / 2) (min (1 / 4) R / 4) < min (1 / 4) r
        linarith
      have hy_pos : 0 < y := hc_pos.trans hy_gt
      have hy_W : (y : ℂ) ∈ W := by
        apply hεW
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy_gt)]
        have h1 : min (ε / 2) (min (1 / 4) R / 4) ≤ ε / 2 := min_le_left _ _
        have hy_eq : y - c = min (ε / 2) (min (1 / 4) R / 4) := by dsimp [y]; ring
        linarith
      have hy_ne : (y : ℂ) ≠ (c : ℂ) := Complex.ofReal_inj.not.mpr hy_gt.ne'
      refine ⟨(y : ℂ), hWV ⟨hy_W, hy_ne⟩, ?_⟩
      have hBC : BComplex (y : ℂ) = ((BSeries.evalAt y : ℝ) : ℂ) := by
        rw [BComplex, BComplexSeries, PowerSeries.evalAt_map_algebraMap]
        exact PowerSeries.evalAt_complex_ofReal BSeries y
      rw [BExt_eq_BSeries_on_Ioo_min hrr₀ hr₀12 hQ_ne y ⟨hy_pos, hy_lt⟩, hBC]
    exact hBExt_anR.eqOn_of_preconnected_of_frequently_eq hB_an
      (convex_ball (0 : ℂ) R).isPreconnected hc_ball hfreq
  have hrad_ge : ENNReal.ofReal r ≤ BSeries.radius := by
    by_contra hlt
    push Not at hlt
    have hne_top : BSeries.radius ≠ ⊤ := ne_top_of_lt hlt
    set β : ℝ := BSeries.radius.toReal
    have hβ_eq : BSeries.radius = ENNReal.ofReal β := (ENNReal.ofReal_toReal hne_top).symm
    have hβ_lt : β < r := (ENNReal.ofReal_lt_ofReal_iff hr0).mp (hβ_eq ▸ hlt)
    have h14_le : (1 / 4 : ℝ) ≤ β := by
      have h14 := BSeries_rad14
      rw [hβ_eq, ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)] at h14
      exact h14
    have hβ_pos : 0 < β := by linarith
    have heq_β := heq_on_ball β hβ_pos hβ_lt.le hβ_eq.symm.le
    have hβ_ball_r : (β : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
    have hBExt_an_β : AnalyticAt ℂ BExt (β : ℂ) := hBExt_an (β : ℂ) hβ_ball_r
    refine PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs hβ_pos hβ_eq
      ⟨BExt, hBExt_an_β, fun x hx ↦ ?_⟩
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) β := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact hx.2
    have hBC : BComplex (x : ℂ) = ((BSeries.evalAt x : ℝ) : ℂ) := by
      rw [BComplex, BComplexSeries, PowerSeries.evalAt_map_algebraMap]
      exact PowerSeries.evalAt_complex_ofReal BSeries x
    rw [heq_β hx_ball, hBC]
  exact ⟨hrad_ge, heq_on_ball r hr0 le_rfl hrad_ge⟩

/-- Exact radius of convergence of $B(z)$: `BSeries.radius = ENNReal.ofReal BAsympRadius`
(`Section 3.3`). -/
theorem BSeries_radius_eq : BSeries.radius = ENNReal.ofReal BAsympRadius := by
  obtain ⟨r₀, hrr₀, hr₀12, hQ_ne⟩ := exists_ball_charQuotient_ne_zero
  obtain ⟨hrad_ge, heq_ball⟩ := BSeries_radius_ge_and_eq_on_ball hrr₀ hr₀12 hQ_ne
  refine le_antisymm ?_ hrad_ge
  by_contra hlt
  push Not at hlt
  set r := BAsympRadius
  have hr0 := BAsympRadius_pos
  have hr12 := BAsympRadius_mem_Ioo.2
  have hlt12 : ENNReal.ofReal r < min BSeries.radius (ENNReal.ofReal (1 / 2)) :=
    lt_min hlt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr12)
  obtain ⟨r₁_e, hr_lt_r₁, hr₁_lt⟩ := exists_between hlt12
  have hr₁_ne_top : r₁_e ≠ ⊤ := ne_top_of_lt (hr₁_lt.trans_le (min_le_right _ _))
  set r₁ : ℝ := r₁_e.toReal
  have hr₁_eq : r₁_e = ENNReal.ofReal r₁ := (ENNReal.ofReal_toReal hr₁_ne_top).symm
  have hr₁_pos : 0 < r₁ :=
    ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hr0).trans (hr₁_eq ▸ hr_lt_r₁))
  have hrr₁ : r < r₁ := (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp (hr₁_eq ▸ hr_lt_r₁)
  have hr₁12 : r₁ < 1 / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp
      ((hr₁_eq ▸ hr₁_lt).trans_le (min_le_right _ _))
  have hr₁_rad : ENNReal.ofReal r₁ ≤ BSeries.radius :=
    (hr₁_eq ▸ hr₁_lt.le).trans (min_le_left _ _)
  have hB_an1 : AnalyticOnNhd ℂ BComplex (Metric.ball (0 : ℂ) r₁) :=
    analyticOnNhd_BComplex hr₁_pos hr₁_rad
  have hH_an1 : AnalyticOnNhd ℂ charComplexFun (Metric.ball (0 : ℂ) r₁) :=
    analyticOnNhd_charComplexFun.mono (Metric.ball_subset_ball hr₁12.le)
  have hsq_an1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - BComplex z) ^ 2) (Metric.ball (0 : ℂ) r₁) :=
    fun z hz ↦ (analyticAt_const.sub (hB_an1 z hz)).pow 2
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (1 - BComplex z) ^ 2 = charComplexFun z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    obtain ⟨ε, hε_pos, hεW⟩ := Metric.isOpen_iff.mp hW_open (0 : ℂ) h0W
    set y : ℂ := ((min (ε / 2) (r / 2) : ℝ) : ℂ)
    have hy_pos : 0 < min (ε / 2) (r / 2) := lt_min (half_pos hε_pos) (half_pos hr0)
    have hy_W : y ∈ W := by
      apply hεW
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    have hy_ne : y ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have hy_ball : y ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr0)
    refine ⟨y, hWV ⟨hy_W, hy_ne⟩, ?_⟩
    rw [← heq_ball hy_ball]
    exact one_sub_BExt_sq hrr₀ hr₀12 hQ_ne hy_ball
  have heq_r₁ : Set.EqOn (fun z : ℂ ↦ (1 - BComplex z) ^ 2) charComplexFun
      (Metric.ball (0 : ℂ) r₁) :=
    hsq_an1.eqOn_of_preconnected_of_frequently_eq hH_an1
      (convex_ball (0 : ℂ) r₁).isPreconnected (Metric.mem_ball_self hr₁_pos) hfreq
  have hr_ball1 : (r : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h1Br_zero : 1 - BComplex (r : ℂ) = 0 := by
    have hcont1 : Tendsto (fun t : ℝ ↦ 1 - BComplex (t : ℂ)) (𝓝[<] r)
        (𝓝 (1 - BComplex (r : ℂ))) :=
      (analyticAt_const.sub (hB_an1 (r : ℂ) hr_ball1)).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    have hcont2 : Tendsto (fun t : ℝ ↦ 1 - BExt (t : ℂ)) (𝓝[<] r) (𝓝 0) := by
      have hL_cont : ContinuousAt charLog (r : ℂ) := by
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        have hr_ball12 : (r : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact hr12
        have hr_zero : charComplexFun (r : ℂ) = 0 := by
          rw [charComplexFun_ofReal, BAsympRadius_spec.2, sub_self, Complex.ofReal_zero]
        have hQ_diff : DifferentiableOn ℂ charQuotient (Metric.ball (0 : ℂ) r₀) :=
          (Complex.differentiableOn_simpleZeroQuotient analyticOnNhd_charComplexFun.differentiableOn
            hr_ball12 hr_ne hr_zero).mono (Metric.ball_subset_ball hr₀12.le)
        exact (Complex.continuousOn_holomorphicLogOnBall (L₀ := 0) hQ_diff hQ_ne).continuousAt
          (Metric.isOpen_ball.mem_nhds (by
            rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]))
      have htend_base : Tendsto (fun t : ℝ ↦ (1 - (t : ℂ) / (r : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[<] r) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [norm_cpow_half]
        have h0_norm : Tendsto (fun t : ℝ ↦ ‖1 - (t : ℂ) / (r : ℂ)‖) (𝓝[<] r) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ ↦ ‖1 - (t : ℂ) / (r : ℂ)‖) r := by fun_prop
          have hr_ne' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
          exact hc.continuousWithinAt.trans_eq
            (congrArg 𝓝 (by dsimp only; rw [div_self hr_ne', sub_self, norm_zero]))
        exact ((Real.continuousAt_rpow_const (0 : ℝ) (1 / 2 : ℝ)
          (Or.inr (by norm_num))).tendsto.comp h0_norm).trans_eq (by simp)
      have htend_exp : Tendsto (fun t : ℝ ↦ Complex.exp ((1 / 2 : ℂ) * charLog (t : ℂ)))
          (𝓝[<] r) (𝓝 (Complex.exp ((1 / 2 : ℂ) * charLog (r : ℂ)))) :=
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul hL_cont)).comp_continuousWithinAt
          Complex.continuous_ofReal.continuousWithinAt
      have hmul_tend := htend_base.mul htend_exp
      rw [zero_mul] at hmul_tend
      refine hmul_tend.congr fun t ↦ ?_
      dsimp [BExt]
      ring
    have hev : (fun t : ℝ ↦ 1 - BComplex (t : ℂ)) =ᶠ[𝓝[<] r]
        fun t : ℝ ↦ 1 - BExt (t : ℂ) := by
      filter_upwards [Ioo_mem_nhdsLT hr0] with t ht
      have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact ht.2
      rw [heq_ball ht_ball]
    exact tendsto_nhds_unique hcont1 (hcont2.congr' hev.symm)
  have hev_eq : (fun z : ℂ ↦ (1 - BComplex z) ^ 2) =ᶠ[𝓝 (r : ℂ)] charComplexFun :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (0 : ℂ) r₁, Metric.isOpen_ball.mem_nhds hr_ball1, heq_r₁⟩
  have hderiv_sq : deriv (fun z : ℂ ↦ (1 - BComplex z) ^ 2) (r : ℂ) = 0 := by
    have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - BComplex z) (r : ℂ) :=
      (analyticAt_const.sub (hB_an1 (r : ℂ) hr_ball1)).differentiableAt
    have hd := (hasDerivAt_pow 2 (1 - BComplex (r : ℂ))).comp (r : ℂ) hdiff.hasDerivAt
    change deriv ((fun x : ℂ ↦ x ^ 2) ∘ fun z : ℂ ↦ 1 - BComplex z) (r : ℂ) = 0
    rw [hd.deriv, h1Br_zero]
    simp
  rw [hev_eq.deriv_eq] at hderiv_sq
  exact deriv_charComplexFun_ne_zero hderiv_sq

/-- `BSeries` lies on the open disc of radius `BAsympRadius`. -/
theorem BSeries_onOpenDisc_radius : BSeries.OnOpenDisc BAsympRadius := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr hrr
  refine PowerSeries.isRestricted_of_lt_radius ?_
  have hlt : ‖r‖ₑ < ENNReal.ofReal BAsympRadius := by
    have hrnn : (‖r‖₊ : ℝ) = r := by rw [coe_nnNorm, Real.norm_of_nonneg hr.le]
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, hrnn,
      ENNReal.ofReal_lt_ofReal_iff BAsympRadius_pos]
    exact hrr
  exact hlt.trans_eq BSeries_radius_eq.symm

/-! ### 4. $\Delta$-Domain Singularity Transfer and Theorem 5 (`thm: binary asymptotics`) -/

/-- `Theorem 5` (, eq. ):
the number $b_s$ of rooted binary perfect phylogenies with sample size $s$ satisfies
$$b_s \sim \frac{\gamma}{2\sqrt{\pi}} \left(\frac{1}{r}\right)^s s^{-3/2}$$
as $s \to \infty$, where $r =$ `BAsympRadius` and $\gamma =$ `BAsympConst`. -/
theorem b_asymptotics :
    (fun s : ℕ ↦ (b s : ℝ)) ~[Filter.atTop]
      fun s : ℕ ↦
        (BAsympConst / (2 * Real.sqrt Real.pi)) *
          (1 / BAsympRadius) ^ s * (s : ℝ) ^ (-3 / 2 : ℝ) := by
  set r := BAsympRadius
  set γ := BAsympConst
  have hr0 := BAsympRadius_pos
  have hr12 := BAsympRadius_mem_Ioo.2
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  obtain ⟨r₀, hrr₀, hr₀12, hQ_ne⟩ := exists_ball_charQuotient_ne_zero
  obtain ⟨_, heq_ball⟩ := BSeries_radius_ge_and_eq_on_ball hrr₀ hr₀12 hQ_ne
  set R_dom : ℝ := (r + r₀) / (2 * r)
  have hR_gt : 1 < R_dom := by
    dsimp [R_dom]
    rw [one_lt_div (by positivity)]
    linarith
  have hR_lt : R_dom < r₀ / r := by
    dsimp [R_dom]
    rw [div_lt_div_iff₀ (by positivity) hr0]
    nlinarith
  have hr_zero : charComplexFun (r : ℂ) = 0 := by
    rw [charComplexFun_ofReal, BAsympRadius_spec.2, sub_self, Complex.ofReal_zero]
  have hL_an : AnalyticOnNhd ℂ charLog (Metric.ball (0 : ℂ) r₀) :=
    analyticOnNhd_charLog hr₀12 hQ_ne
  have hdom_sub : Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom ⊆
      Metric.ball (0 : ℂ) r₀ := by
    intro z hz
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
      Combinatorics.Analytic.mem_deltaDomain_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr0.le] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hzr0 : ‖z‖ / r < r₀ / r := hz.1.trans hR_lt
    exact (div_lt_div_iff_of_pos_right hr0).mp hzr0
  have hf_diff : DifferentiableOn ℂ BExt
      (Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom) := by
    intro z hz
    have hz_ball := hdom_sub hz
    have hslit : 1 - z / (r : ℂ) ∈ Complex.slitPlane :=
      Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / (r : ℂ)) ^ (1 / 2 : ℂ)) z :=
      (analyticAt_const.sub ((analyticAt_id (𝕜 := ℂ)).div analyticAt_const hr_ne)).cpow
        analyticAt_const hslit
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * charLog w)) z :=
      (analyticAt_const.mul (hL_an z hz_ball)).cexp
    exact (analyticAt_const.sub (h1.mul h2)).differentiableAt.differentiableWithinAt
  have hexp_Lr : Complex.exp ((1 / 2 : ℂ) * charLog (r : ℂ)) = (γ : ℂ) := by
    have hr_ball0 : (r : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have huniq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, charComplexFun z = 0 → z = (r : ℂ) := by
      intro z hz h0
      have hznorm : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rcases le_or_gt ‖z‖ r with hzr | hzr
      · exact (charComplexFun_eq_zero_iff_on_closedBall
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hzr)).mp h0
      · exfalso
        have hzr' : z ≠ (r : ℂ) := by
          rintro rfl
          rw [Complex.norm_real, Real.norm_of_nonneg hr0.le] at hzr
          exact lt_irrefl r hzr
        have hQz : charQuotient z = 0 := by
          rw [charQuotient, Complex.simpleZeroQuotient_of_ne hzr', h0, zero_div]
        exact hQ_ne z hz hQz
    have hexp_full : Complex.exp (charLog (r : ℂ)) = ((γ ^ 2 : ℝ) : ℂ) := by
      rw [← neg_radius_mul_deriv_charComplexFun]
      have hr_ne' : (BAsympRadius : ℂ) ≠ 0 := hr_ne
      exact Complex.exp_holomorphicLogOnBall_simpleZeroQuotient_self
        (analyticOnNhd_charComplexFun.differentiableOn.mono (Metric.ball_subset_ball hr₀12.le))
        hr_ball0 hr_ne hr_zero deriv_charComplexFun_ne_zero huniq
        (by simpa [charQuotient, Complex.simpleZeroQuotient_zero hr_ne'] using exp_charLog_zero)
    have him : (charLog (r : ℂ)).im = 0 :=
      charLog_im_eq_zero_on_Icc hrr₀ hr₀12 hQ_ne ⟨hr0.le, le_rfl⟩
    have hL_real : charLog (r : ℂ) = ((charLog (r : ℂ)).re : ℂ) := Complex.ext rfl him
    rw [hL_real]
    have hre_sq : (Real.exp ((1 / 2 : ℝ) * (charLog (r : ℂ)).re)) ^ 2 = γ ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
      have hexpR : ((Real.exp (charLog (r : ℂ)).re : ℝ) : ℂ) = ((γ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← hL_real, hexp_full]
      exact Complex.ofReal_injective hexpR
    have hre_eq : Real.exp ((1 / 2 : ℝ) * (charLog (r : ℂ)).re) = γ := by
      nlinarith [Real.exp_pos ((1 / 2 : ℝ) * (charLog (r : ℂ)).re), BAsympConst_pos]
    rw [show (1 / 2 : ℂ) * ((charLog (r : ℂ)).re : ℂ) =
      (((1 / 2 : ℝ) * (charLog (r : ℂ)).re : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, hre_eq]
  have hf_exp : (fun z : ℂ ↦ BExt z - ((1 : ℝ) : ℂ) - ((-γ : ℝ) : ℂ) *
      (1 - z / (r : ℂ)) ^ (-((-(1 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom] (r : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (r : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) := by
    have hrem : ∀ z : ℂ, BExt z - ((1 : ℝ) : ℂ) - ((-γ : ℝ) : ℂ) *
        (1 - z / (r : ℂ)) ^ (-((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
        (1 - z / (r : ℂ)) ^ (1 / 2 : ℂ) *
          ((γ : ℂ) - Complex.exp ((1 / 2 : ℂ) * charLog z)) := by
      intro z
      rw [show -((-(1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
      simp only [BExt, Complex.ofReal_one, Complex.ofReal_neg]
      ring
    simp_rw [hrem]
    have hneg12 : -(-(1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hneg12]
    have htend_zero : Tendsto
        (fun z : ℂ ↦ (γ : ℂ) - Complex.exp ((1 / 2 : ℂ) * charLog z))
        (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom] (r : ℂ))
        (𝓝 0) := by
      have hr_ball0 : (r : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
        rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hcont : ContinuousAt
          (fun z : ℂ ↦ (γ : ℂ) - Complex.exp ((1 / 2 : ℂ) * charLog z)) (r : ℂ) :=
        continuousAt_const.sub
          (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (hL_an (r : ℂ) hr_ball0).continuousAt))
      have ht := hcont.mono_left (nhdsWithin_le_nhds
        (s := Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom))
      simpa only [hexp_Lr, sub_self] using ht
    have hlo := (Asymptotics.isBigO_refl
      (fun z : ℂ ↦ (1 - z / (r : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom]
        (r : ℂ))).mul_isLittleO
      (Asymptotics.isLittleO_id_one.comp_tendsto htend_zero)
    have hlo' : (fun z : ℂ ↦ (1 - z / (r : ℂ)) ^ (1 / 2 : ℂ) *
        ((γ : ℂ) - Complex.exp ((1 / 2 : ℂ) * charLog z)))
        =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom] (r : ℂ)]
        (fun z : ℂ ↦ (1 - z / (r : ℂ)) ^ (1 / 2 : ℂ) * (1 : ℂ)) := hlo
    have hlo2 : (fun z : ℂ ↦ (1 - z / (r : ℂ)) ^ (1 / 2 : ℂ) * (1 : ℂ)) =O[
        𝓝[Combinatorics.Analytic.rescaledDeltaDomain (r : ℂ) (Real.pi / 4) R_dom] (r : ℂ)]
        (fun z : ℂ ↦ ‖1 - z / (r : ℂ)‖ ^ (1 / 2 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
      rw [mul_one, one_mul, norm_cpow_half,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hlo'.trans_isBigO hlo2
  have ha_nhds : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((b n : ℝ) : ℂ) * z ^ n) (BExt z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)] with z hz
    rw [heq_ball hz, BComplex]
    have hB_disc : BComplexSeries.OnOpenDisc r := by
      rw [PowerSeries.onOpenDisc_iff]
      intro s hs hsr
      refine PowerSeries.isRestricted_of_lt_radius ?_
      have hfc_rad : BComplexSeries.radius = BSeries.radius :=
        PowerSeries.radius_map _ Complex.norm_real
      rw [hfc_rad, BSeries_radius_eq]
      have hsnn : (‖s‖₊ : ℝ) = s := by rw [coe_nnNorm, Real.norm_of_nonneg hs.le]
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, hsnn, ENNReal.ofReal_lt_ofReal_iff hr0]
      exact hsr
    have hz_norm : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    refine (hB_disc.hasSum_evalAt hz_norm).congr_fun fun n ↦ ?_
    simp [BComplexSeries, smul_eq_mul]
  have hα : ∀ k : ℕ, -(1 / 2 : ℝ) ≠ -(k : ℝ) := by
    intro k hk
    have hk' : (k : ℝ) = 1 / 2 := by linarith
    have hk2 : (2 * k : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
    omega
  have heq_raw := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    (φ := Real.pi / 4) (R := R_dom) (c := -γ) (ρ := r) (α := -(1 / 2 : ℝ)) (a₀ := 1)
    (by positivity) (by linarith [Real.pi_pos]) hR_gt (neg_ne_zero.mpr BAsympConst_pos.ne')
    hr0 hα ha_nhds hf_diff hf_exp
  have hgamma : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
    have hrec := Real.Gamma_add_one (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    have h12 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h12, Real.Gamma_one_half_eq] at hrec
    linarith
  refine heq_raw.congr_right (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [hgamma, show -(1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, one_div, inv_pow]
  ring

/-- Quotient form of `Theorem 5`:
$$b_s \sim \frac{[\gamma/(2\sqrt{\pi})](1/r)^s}{s^{3/2}}.$$ -/
theorem b_asymptotics_div_rpow :
    (fun s : ℕ ↦ (b s : ℝ)) ~[Filter.atTop]
      fun s : ℕ ↦
        ((BAsympConst / (2 * Real.sqrt Real.pi)) * (1 / BAsympRadius) ^ s) /
          (s : ℝ) ^ (3 / 2 : ℝ) := by
  refine b_asymptotics.congr_right (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg s),
    ← div_eq_mul_inv]

end Papers.arxiv_2410_14915

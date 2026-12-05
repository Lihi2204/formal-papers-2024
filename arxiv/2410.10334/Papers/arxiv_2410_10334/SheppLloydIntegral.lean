module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Integral $E_1$, Harmonic Partial Sums, Nodes, and Shepp–Lloyd Squeeze Integrals

Formalizes the analytic exponential-integral kernel $f(y) = \int_y^\infty z^{-1} e^{-z} \, dz$,
truncated harmonic series $\lambda_j(x)$, $\lambda_\infty(x) = -\log(1 - x)$, implicit
Shepp–Lloyd nodes $u_j(x)$, and the squeeze sums/integrals $S_L(x), S_M(x), S_U(x)$ converging
to $\gamma_m$ from Section 3 (`main.tex` L536–575) of Souvik Ray, *Component Spectrum of Large
Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Exponential integral $f(y) = \int_y^\infty z^{-1} e^{-z} \, dz$: `expIntegralE1`,
  `integrableOn_expIntegralE1`, `expIntegralE1_pos`, `strictAntiOn_expIntegralE1`,
  `hasDerivAt_expIntegralE1`, `tendsto_expIntegralE1_atTop`,
  `tendsto_expIntegralE1_nhdsGT_zero`, `expIntegralE1_sub_one_ge`,
  `integral_inv_mul_rpow_eq_expIntegralE1`.
* Harmonic partial sums and implicit nodes: `lambdaPartial`, `lambdaInf`, `sheppLloydNode`,
  `expIntegralE1_le_lambdaInf_sub_lambdaPartial`, `lambdaInf_sub_lambdaPartial_le_expIntegralE1`,
  `sheppLloydNode_le_node_succ`, `sheppLloydNode_lt_succ`, `sheppLloydNode_succ_sub_le`,
  `tendsto_sheppLloydNode_atTop`, `tendsto_sheppLloydNode_zero`.
* Shepp–Lloyd squeeze integrals and limit: `integrableOn_exp_neg_expIntegralE1_mul_rpow`,
  `sheppLloydGamma`, `sheppLloydGamma_pos`, `sheppLloydLower`, `sheppLloydMid`,
  `sheppLloydUpper`, `sheppLloydPieceIntegral_nonneg`, `summable_sheppLloydLower`,
  `summable_sheppLloydUpper`, `sheppLloydLower_le_sheppLloydMid`,
  `sheppLloydMid_le_sheppLloydUpper`, `tendsto_sheppLloydUpper_sub_sheppLloydLower`,
  `tendsto_sheppLloydMid`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 3):

* Harmonic series & $E_1$ (`L536–552`): `expIntegralE1`, `lambdaPartial`, `lambdaInf`,
  `integral_inv_mul_rpow_eq_expIntegralE1`, `expIntegralE1_le_lambdaInf_sub_lambdaPartial`,
  `lambdaInf_sub_lambdaPartial_le_expIntegralE1`, `sheppLloydNode`, `expIntegralE1_sheppLloydNode`,
  `sheppLloydNode_le_node_succ`.
* Squeeze sums & convergence (`L558–575`): `sheppLloydGamma`, `sheppLloydLower`,
  `sheppLloydMid`, `sheppLloydUpper`, `sheppLloydLower_le_sheppLloydMid`,
  `sheppLloydMid_le_sheppLloydUpper`, `tendsto_sheppLloydUpper_sub_sheppLloydLower`,
  `tendsto_sheppLloydMid`.

## Formalization Notes

None (the $j = 1$ remainder affecting L563 is recorded in `SheppLloydAnalytic`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Exponential Integral $f(y) = \int_y^\infty z^{-1} e^{-z} \, dz$ -/

section ExponentialIntegral

/-- Exponential integral $E_1(y) = f(y) = \int_y^\infty z^{-1} e^{-z} \, dz$. -/
noncomputable def expIntegralE1 (y : ℝ) : ℝ :=
  ∫ z in Set.Ioi y, z⁻¹ * Real.exp (-z)

/-- Definitional unfolding of `expIntegralE1`. -/
theorem expIntegralE1_def (y : ℝ) :
    expIntegralE1 y = ∫ z in Set.Ioi y, z⁻¹ * Real.exp (-z) := by rfl

/-- For `0 < y`, the integrand $z \mapsto z^{-1} e^{-z}$ is integrable on `(y, ∞)`. -/
theorem integrableOn_expIntegralE1 {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Set.Ioi y) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ z⁻¹ * Real.exp (-z))
      (volume.restrict (Set.Ioi y)) := by
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ continuous_neg.rexp.continuousOn)
      measurableSet_Ioi
    exact continuousOn_inv₀.mono fun z hz ↦ (hy.trans (Set.mem_Ioi.mp hz)).ne'
  refine ((integrableOn_exp_neg_Ioi y).const_mul y⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hzpos : 0 < z := hy.trans hz
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hzpos) (Real.exp_pos (-z)))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hy hz.le) (Real.exp_pos (-z)).le

/-- Increment identity on `0 < a ≤ b`:
$f(a) - f(b) = \int_a^b z^{-1} e^{-z} \, dz$. -/
theorem expIntegralE1_sub_expIntegralE1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    expIntegralE1 a - expIntegralE1 b = ∫ z in a..b, z⁻¹ * Real.exp (-z) := by
  have ha_int := integrableOn_expIntegralE1 ha
  have hb_int := integrableOn_expIntegralE1 (ha.trans_le hab)
  have hadd := intervalIntegral.integral_interval_add_Ioi ha_int hb_int
  rw [expIntegralE1_def, expIntegralE1_def]
  linarith

/-- Positivity of `expIntegralE1 y` for `0 < y`. -/
theorem expIntegralE1_pos {y : ℝ} (hy : 0 < y) : 0 < expIntegralE1 y := by
  have hsub : expIntegralE1 y - expIntegralE1 (y + 1) =
      ∫ z in y..(y + 1), z⁻¹ * Real.exp (-z) :=
    expIntegralE1_sub_expIntegralE1 hy (by linarith)
  have hnn : 0 ≤ expIntegralE1 (y + 1) := by
    rw [expIntegralE1_def]
    exact setIntegral_nonneg measurableSet_Ioi fun z hz ↦
      mul_nonneg (inv_nonneg.mpr (by linarith [mem_Ioi.mp hz])) (Real.exp_pos _).le
  have hpos_int : (y + 1)⁻¹ * Real.exp (-(y + 1)) ≤ ∫ z in y..(y + 1), z⁻¹ * Real.exp (-z) := by
    have hcont : ContinuousOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Set.uIcc y (y + 1)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine ContinuousOn.mul ?_ continuous_neg.rexp.continuousOn
      exact continuousOn_inv₀.mono fun z hz ↦ (hy.trans_le (Set.mem_Icc.mp hz).1).ne'
    have hi : IntervalIntegrable (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) volume y (y + 1) :=
      hcont.intervalIntegrable
    calc (y + 1)⁻¹ * Real.exp (-(y + 1))
      _ = ∫ _z in y..(y + 1), (y + 1)⁻¹ * Real.exp (-(y + 1)) := by
          rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ ∫ z in y..(y + 1), z⁻¹ * Real.exp (-z) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi ?_
          intro z hz
          have hz0 : 0 < z := hy.trans_le hz.1
          exact mul_le_mul (inv_anti₀ hz0 hz.2)
            (Real.exp_le_exp.mpr (by linarith [hz.2]))
            (Real.exp_pos _).le (inv_nonneg.mpr hz0.le)
  have hterm_pos : 0 < (y + 1)⁻¹ * Real.exp (-(y + 1)) := by
    exact mul_pos (inv_pos.mpr (by linarith)) (Real.exp_pos _)
  linarith

/-- Strict antitonicity of `expIntegralE1` on `(0, ∞)`. -/
theorem strictAntiOn_expIntegralE1 : StrictAntiOn expIntegralE1 (Set.Ioi 0) := by
  intro a ha b hb hab
  have hsub := expIntegralE1_sub_expIntegralE1 (mem_Ioi.mp ha) hab.le
  have hcont : ContinuousOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    refine ContinuousOn.mul ?_ continuous_neg.rexp.continuousOn
    exact continuousOn_inv₀.mono fun z hz ↦ ((mem_Ioi.mp ha).trans_le (Set.mem_Icc.mp hz).1).ne'
  have hpos_int : (b - a) * (b⁻¹ * Real.exp (-b)) ≤ ∫ z in a..b, z⁻¹ * Real.exp (-z) := by
    calc (b - a) * (b⁻¹ * Real.exp (-b))
      _ = ∫ _z in a..b, b⁻¹ * Real.exp (-b) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ z in a..b, z⁻¹ * Real.exp (-z) := by
          refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
            hcont.intervalIntegrable fun z hz ↦ ?_
          exact mul_le_mul (inv_anti₀ ((mem_Ioi.mp ha).trans_le hz.1) hz.2)
            (Real.exp_le_exp.mpr (by linarith [hz.2]))
            (Real.exp_pos _).le (inv_nonneg.mpr ((mem_Ioi.mp ha).trans_le hz.1).le)
  have hterm : 0 < (b - a) * (b⁻¹ * Real.exp (-b)) :=
    mul_pos (sub_pos.mpr hab) (mul_pos (inv_pos.mpr (mem_Ioi.mp hb)) (Real.exp_pos _))
  linarith

/-- Derivative of `expIntegralE1`: for `0 < y`,
$f'(y) = -y^{-1} e^{-y}$. -/
theorem hasDerivAt_expIntegralE1 {y : ℝ} (hy : 0 < y) :
    HasDerivAt expIntegralE1 (-y⁻¹ * Real.exp (-y)) y := by
  let a : ℝ := y / 2
  have ha : 0 < a := by positivity
  have hay : a < y := by dsimp [a]; linarith
  have hnhds : Set.Ioi a ∈ 𝓝 y := Ioi_mem_nhds hay
  have hsub_ev : ∀ᶠ x in 𝓝 y,
      expIntegralE1 x = expIntegralE1 a - ∫ z in a..x, z⁻¹ * Real.exp (-z) :=
    Filter.eventually_of_mem hnhds fun x hx ↦ by
      linarith [expIntegralE1_sub_expIntegralE1 ha (mem_Ioi.mp hx).le]
  have hcont_at : ContinuousAt (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) y :=
    (continuousAt_inv₀ hy.ne').mul continuous_neg.rexp.continuousAt
  have hcont_on : ContinuousOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Set.uIcc a y) := by
    rw [Set.uIcc_of_le hay.le]
    refine ContinuousOn.mul ?_ continuous_neg.rexp.continuousOn
    exact continuousOn_inv₀.mono fun z hz ↦ (ha.trans_le (Set.mem_Icc.mp hz).1).ne'
  have hmeas_near : AEStronglyMeasurable (fun z : ℝ ↦ z⁻¹ * Real.exp (-z))
      (volume.restrict (Set.Ioi a)) := by
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ continuous_neg.rexp.continuousOn)
      measurableSet_Ioi
    exact continuousOn_inv₀.mono fun z hz ↦ (ha.trans (Set.mem_Ioi.mp hz)).ne'
  have hFTC : HasDerivAt (fun x ↦ ∫ z in a..x, z⁻¹ * Real.exp (-z)) (y⁻¹ * Real.exp (-y)) y :=
    intervalIntegral.integral_hasDerivAt_right hcont_on.intervalIntegrable
      ⟨Set.Ioi a, hnhds, hmeas_near⟩ hcont_at
  have hderiv : HasDerivAt (fun x ↦ expIntegralE1 a - ∫ z in a..x, z⁻¹ * Real.exp (-z))
      (-y⁻¹ * Real.exp (-y)) y := by
    simpa [neg_mul] using hFTC.const_sub (expIntegralE1 a)
  exact hderiv.congr_of_eventuallyEq hsub_ev

/-- Limit at `∞`: `expIntegralE1 y → 0` as `y → ∞`. -/
theorem tendsto_expIntegralE1_atTop : Tendsto expIntegralE1 atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

/-- Lower bound on `(0, 1)` (`main.tex` L572): for $y \in (0, 1)$,
$f(y) - f(1) \ge -(\log y) / e$. -/
theorem expIntegralE1_sub_one_ge {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    expIntegralE1 y - expIntegralE1 1 ≥ -Real.log y / Real.exp 1 := by
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2.le
  rw [expIntegralE1_sub_expIntegralE1 hy0 hy1]
  have hcont : ContinuousOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Set.uIcc y 1) := by
    rw [Set.uIcc_of_le hy1]
    refine ContinuousOn.mul ?_ continuous_neg.rexp.continuousOn
    exact continuousOn_inv₀.mono fun z hz ↦ (hy0.trans_le (Set.mem_Icc.mp hz).1).ne'
  have hint_inv : IntervalIntegrable (fun z : ℝ ↦ z⁻¹ * Real.exp (-1)) volume y 1 := by
    have hcont' : ContinuousOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-1)) (Set.uIcc y 1) := by
      rw [Set.uIcc_of_le hy1]
      refine ContinuousOn.mul ?_ continuousOn_const
      exact continuousOn_inv₀.mono fun z hz ↦ (hy0.trans_le (Set.mem_Icc.mp hz).1).ne'
    exact hcont'.intervalIntegrable
  have hmono : ∫ z in y..1, z⁻¹ * Real.exp (-1) ≤ ∫ z in y..1, z⁻¹ * Real.exp (-z) := by
    refine intervalIntegral.integral_mono_on hy1 hint_inv hcont.intervalIntegrable fun z hz ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hz.2]))
      (inv_nonneg.mpr (hy0.trans_le hz.1).le)
  have heval : ∫ z in y..1, z⁻¹ * Real.exp (-1) = -Real.log y / Real.exp 1 := by
    rw [intervalIntegral.integral_mul_const, integral_inv_of_pos hy0 zero_lt_one, one_div,
      Real.log_inv, Real.exp_neg, div_eq_mul_inv]
  linarith

/-- Limit at `0⁺`: `expIntegralE1 y → ∞` as `y → 0⁺`. -/
theorem tendsto_expIntegralE1_nhdsGT_zero : Tendsto expIntegralE1 (𝓝[>] 0) atTop := by
  have hIoo : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hz ↦ ⟨hz.2, hz.1⟩⟩
  have hlog : Tendsto (fun y : ℝ ↦ expIntegralE1 1 - Real.log y / Real.exp 1)
      (𝓝[>] (0 : ℝ)) atTop := by
    have hneg : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz))
    have hdiv : Tendsto (fun y : ℝ ↦ -Real.log y / Real.exp 1) (𝓝[>] (0 : ℝ)) atTop :=
      hneg.atTop_div_const (Real.exp_pos 1)
    simpa [sub_eq_add_neg, neg_div] using tendsto_const_nhds.add_atTop hdiv
  refine tendsto_atTop_mono' _ (hIoo.mono fun y hy ↦ ?_) hlog
  have hge := expIntegralE1_sub_one_ge hy
  rw [neg_div] at hge
  linarith

/-- For `v > 0` and `x ∈ (0, 1)`, $u \mapsto u^{-1} x^u$ is integrable on `(v, ∞)`. -/
theorem integrableOn_inv_mul_rpow {v x : ℝ} (hv : 0 < v) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun u : ℝ ↦ u⁻¹ * x ^ u) (Set.Ioi v) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u⁻¹ * x ^ u)
      (volume.restrict (Set.Ioi v)) := by
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ ?_) measurableSet_Ioi
    · exact continuousOn_inv₀.mono fun u hu ↦ (hv.trans (Set.mem_Ioi.mp hu)).ne'
    · exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.1.ne').continuousOn
  refine ((integrableOn_exp_mul_Ioi (a := Real.log x) (Real.log_neg hx.1 hx.2) v).const_mul
    v⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hv.trans hu
  rw [Real.rpow_def_of_pos hx.1, mul_comm (Real.log x) u, Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr hu0) (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hv hu.le) (Real.exp_pos _).le

/-- Substitution identity (`main.tex` L547): for `v > 0` and `x ∈ (0, 1)`,
$\int_v^\infty u^{-1} x^u \, du = f(-v \log x)$. -/
theorem integral_inv_mul_rpow_eq_expIntegralE1 {v x : ℝ} (hv : 0 < v)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Ioi v, u⁻¹ * x ^ u = expIntegralE1 (-v * Real.log x) := by
  let c : ℝ := -Real.log x
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hcomp := integral_comp_mul_left_Ioi (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) v hc
  have hmul := congrArg (c * ·) hcomp
  rw [← integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
    show c * v = -v * Real.log x by dsimp [c]; ring, ← expIntegralE1_def] at hmul
  rw [← hmul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : u ≠ 0 := (hv.trans hu).ne'
  rw [Real.rpow_def_of_pos hx.1, mul_inv]
  have hce : -(c * u) = Real.log x * u := by dsimp [c]; ring
  rw [hce]
  field_simp [hc.ne', hu0]

end ExponentialIntegral

/-! ### 2. Harmonic Partial Sums $\lambda_j(x)$ and Implicit Nodes $u_j(x)$ -/

section HarmonicNodes

/-- Truncated harmonic series $\lambda_j(x) = \sum_{k=1}^j x^k / k$ (`main.tex` L536). -/
noncomputable def lambdaPartial (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 j, x ^ k / (k : ℝ)

/-- Definitional unfolding of `lambdaPartial`. -/
theorem lambdaPartial_def (j : ℕ) (x : ℝ) :
    lambdaPartial j x = ∑ k ∈ Finset.Icc 1 j, x ^ k / (k : ℝ) := by rfl

/-- At `j = 0`, `lambdaPartial 0 x = 0`. -/
@[simp]
theorem lambdaPartial_zero (x : ℝ) : lambdaPartial 0 x = 0 := by
  simp [lambdaPartial_def]

/-- Recurrence $\lambda_{j+1}(x) = \lambda_j(x) + x^{j+1}/(j+1)$. -/
theorem lambdaPartial_succ (j : ℕ) (x : ℝ) :
    lambdaPartial (j + 1) x = lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  rw [lambdaPartial_def, lambdaPartial_def, Finset.sum_Icc_succ_top (by omega)]

/-- Nonnegativity of `lambdaPartial j x` for `0 ≤ x`. -/
theorem lambdaPartial_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lambdaPartial j x := by
  rw [lambdaPartial_def]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg k)

/-- Limiting sum $\lambda_\infty(x) = -\log(1 - x)$ (`main.tex` L536). -/
noncomputable def lambdaInf (x : ℝ) : ℝ :=
  -Real.log (1 - x)

/-- Definitional unfolding of `lambdaInf`. -/
theorem lambdaInf_def (x : ℝ) : lambdaInf x = -Real.log (1 - x) := by rfl

/-- Positivity of `lambdaInf x` for `x ∈ (0, 1)`. -/
theorem lambdaInf_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < lambdaInf x := by
  rw [lambdaInf_def]
  exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1]))

/-- Summability of the tail series $\sum_{k \ge 0} x^{j+1+k}/(j+1+k)$ for `|x| < 1`. -/
theorem summable_pow_div_nat_add (j : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ x ^ (j + 1 + k) / ((j + 1 + k : ℕ) : ℝ)) := by
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hx).summable
  rw [← summable_nat_add_iff j] at hlog
  refine hlog.congr fun k ↦ ?_
  congr 2
  · omega
  · push_cast; ring

/-- Tail series representation: for `|x| < 1`,
$\lambda_\infty(x) - \lambda_j(x) = \sum_{k \ge 0} x^{j+1+k} / (j+1+k)$. -/
theorem lambdaInf_sub_lambdaPartial (j : ℕ) {x : ℝ} (hx : |x| < 1) :
    lambdaInf x - lambdaPartial j x =
      ∑' k : ℕ, x ^ (j + 1 + k) / ((j + 1 + k : ℕ) : ℝ) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have htail := (hasSum_nat_add_iff' j).mpr hlog
  have hsum_eq : ∑ i ∈ Finset.range j, x ^ (i + 1) / ((i : ℝ) + 1) = lambdaPartial j x := by
    rw [lambdaPartial_def]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun k _ ↦ by push_cast; rfl)
  rw [hsum_eq, ← lambdaInf_def] at htail
  rw [← htail.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  congr 2
  · omega
  · push_cast; ring

private lemma hasSum_integral_Ioc_add (a : ℝ) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi a)) :
    HasSum (fun m : ℕ ↦ ∫ u in (a + m)..(a + (m + 1 : ℕ)), f u) (∫ u in Set.Ioi a, f u) := by
  let S : ℕ → Set ℝ := fun m ↦ Set.Ioc (a + m) (a + (m + 1 : ℕ))
  have hU : Set.Ioi a = ⋃ m : ℕ, S m := by
    ext u; simp only [S, Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun hu ↦ ?_, fun ⟨m, hm, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    have hua : 0 < u - a := sub_pos.mpr hu
    have hpos : 1 ≤ ⌈u - a⌉₊ := Nat.ceil_pos.mpr hua
    refine ⟨⌈u - a⌉₊ - 1, ?_, ?_⟩
    · have hlt := Nat.ceil_lt_add_one hua.le
      rw [Nat.cast_sub hpos, Nat.cast_one]; linarith
    · rw [Nat.sub_add_cancel hpos]; linarith [Nat.le_ceil (u - a)]
  have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_left]
    rintro u ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
      linarith
    · have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast h
      linarith
  have hhas := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj (hU ▸ hf)
  rw [← hU] at hhas
  refine hhas.congr_fun fun m ↦ ?_
  rw [intervalIntegral.integral_of_le (by push_cast; linarith)]

private lemma integral_Ioc_nat_succ_inv_mul_rpow_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u⁻¹ * x ^ u ≤ x ^ k / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * x ^ u) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hk_le]
    refine ContinuousOn.mul ?_
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.1.ne').continuousOn
    exact continuousOn_inv₀.mono fun u hu ↦ (hk_pos.trans_le (Set.mem_Icc.mp hu).1).ne'
  calc ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u⁻¹ * x ^ u
    _ ≤ ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ k / (k : ℝ) := by
        refine intervalIntegral.integral_mono_on hk_le hcont.intervalIntegrable
          intervalIntegrable_const fun u hu ↦ ?_
        have hxpow : x ^ u ≤ x ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hu.1
        have hinv : u⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos hu.1
        rw [div_eq_mul_inv, mul_comm (x ^ k), ← Real.rpow_natCast x k]
        exact mul_le_mul hinv hxpow (Real.rpow_nonneg hx.1.le u) (inv_nonneg.mpr hk_pos.le)
    _ = x ^ k / (k : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring

private lemma div_le_integral_Ioc_nat_succ_inv_mul_rpow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u⁻¹ * x ^ u := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * x ^ u) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hk_le]
    refine ContinuousOn.mul ?_
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.1.ne').continuousOn
    exact continuousOn_inv₀.mono fun u hu ↦ (hk_pos.trans_le (Set.mem_Icc.mp hu).1).ne'
  calc x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
    _ = ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    _ ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u⁻¹ * x ^ u := by
        refine intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
          hcont.intervalIntegrable fun u hu ↦ ?_
        have hxpow : x ^ ((k + 1 : ℕ) : ℝ) ≤ x ^ u :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hu.2
        have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ u⁻¹ := inv_anti₀ (hk_pos.trans_le hu.1) hu.2
        rw [div_eq_mul_inv, mul_comm (x ^ (k + 1)), ← Real.rpow_natCast x (k + 1)]
        exact mul_le_mul hinv hxpow (Real.rpow_nonneg hx.1.le _)
          (inv_nonneg.mpr (hk_pos.trans_le hu.1).le)

/-- Integral lower bound (`main.tex` L544, L548): for all $j \in \mathbb{N}$ and $x \in (0, 1)$,
$f(-(j + 1)\log x) \le \lambda_\infty(x) - \lambda_j(x)$. -/
theorem expIntegralE1_le_lambdaInf_sub_lambdaPartial (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expIntegralE1 (-((j + 1 : ℕ) : ℝ) * Real.log x) ≤ lambdaInf x - lambdaPartial j x := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [lambdaInf_sub_lambdaPartial j hx_abs,
    ← integral_inv_mul_rpow_eq_expIntegralE1 (Nat.cast_pos.mpr (Nat.succ_pos j)) hx]
  have hint := integrableOn_inv_mul_rpow (v := ((j + 1 : ℕ) : ℝ))
    (Nat.cast_pos.mpr (Nat.succ_pos j)) hx
  have hsum_int := hasSum_integral_Ioc_add ((j + 1 : ℕ) : ℝ) hint
  have hsum_ser := (summable_pow_div_nat_add j hx_abs).hasSum
  refine hasSum_le (fun m ↦ ?_) hsum_int hsum_ser
  have hle := integral_Ioc_nat_succ_inv_mul_rpow_le (k := j + 1 + m) (by omega) hx
  convert hle using 2 <;> push_cast <;> ring

/-- At `j = 0`, $f(-\log x) \le \lambda_\infty(x)$ for $x \in (0, 1)$. -/
theorem expIntegralE1_le_lambdaInf {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expIntegralE1 (-Real.log x) ≤ lambdaInf x := by
  simpa using expIntegralE1_le_lambdaInf_sub_lambdaPartial 0 hx

/-- Integral upper bound (`main.tex` L544, L548): for $j \ge 1$ and $x \in (0, 1)$,
$\lambda_\infty(x) - \lambda_j(x) \le f(-j\log x)$. -/
theorem lambdaInf_sub_lambdaPartial_le_expIntegralE1 {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    lambdaInf x - lambdaPartial j x ≤ expIntegralE1 (-(j : ℝ) * Real.log x) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [lambdaInf_sub_lambdaPartial j hx_abs,
    ← integral_inv_mul_rpow_eq_expIntegralE1 (Nat.cast_pos.mpr hj) hx]
  have hint := integrableOn_inv_mul_rpow (v := (j : ℝ)) (Nat.cast_pos.mpr hj) hx
  have hsum_int := hasSum_integral_Ioc_add (j : ℝ) hint
  have hsum_ser := (summable_pow_div_nat_add j hx_abs).hasSum
  refine hasSum_le (fun m ↦ ?_) hsum_ser hsum_int
  have hle := div_le_integral_Ioc_nat_succ_inv_mul_rpow (k := j + m) (by omega) hx
  convert hle using 2 <;> push_cast <;> ring

/-- Existence of a positive real $u$ with $f(u) = \lambda_\infty(x) - \lambda_j(x)$
for $x \in (0, 1)$. -/
theorem exists_sheppLloydNode (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u : ℝ, 0 < u ∧ expIntegralE1 u = lambdaInf x - lambdaPartial j x := by
  have hc : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hcont : ContinuousOn expIntegralE1 (Set.Ioi 0) := fun y hy ↦
    (hasDerivAt_expIntegralE1 hy).continuousAt.continuousWithinAt
  have hhi : expIntegralE1 (-((j + 1 : ℕ) : ℝ) * Real.log x) ≤ lambdaInf x - lambdaPartial j x :=
    expIntegralE1_le_lambdaInf_sub_lambdaPartial j hx
  cases j with
  | zero =>
    have hhi0 : expIntegralE1 (-Real.log x) ≤ lambdaInf x := expIntegralE1_le_lambdaInf hx
    rw [lambdaPartial_zero, sub_zero]
    obtain ⟨δ, hδ_pos, hδ_lt, hδ_gt⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ < -Real.log x ∧ lambdaInf x ≤ expIntegralE1 δ := by
      have h1 := tendsto_expIntegralE1_nhdsGT_zero.eventually (eventually_ge_atTop (lambdaInf x))
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < -Real.log x :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
      have h3 := (h1.and (h2.and self_mem_nhdsWithin)).exists
      obtain ⟨δ, hge, hlt, hpos⟩ := h3
      exact ⟨δ, hpos, hlt, hge⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hδ_lt.le
      (hcont.mono (Set.Icc_subset_Ioi_iff hδ_lt.le |>.mpr hδ_pos)) ⟨hhi0, hδ_gt⟩
    exact ⟨u, hδ_pos.trans_le hu_mem.1, hu_eq⟩
  | succ k =>
    have hlo : lambdaInf x - lambdaPartial (k + 1) x ≤
        expIntegralE1 (-((k + 1 : ℕ) : ℝ) * Real.log x) :=
      lambdaInf_sub_lambdaPartial_le_expIntegralE1 (Nat.succ_pos k) hx
    let a : ℝ := -((k + 1 : ℕ) : ℝ) * Real.log x
    let b : ℝ := -((k + 2 : ℕ) : ℝ) * Real.log x
    have ha : 0 < a := by
      dsimp [a]; rw [neg_mul, ← mul_neg]; exact mul_pos (by positivity) hc
    have hab : a ≤ b := by
      dsimp [a, b]; push_cast
      have : 0 ≤ -Real.log x := hc.le
      linarith
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hab
      (hcont.mono ((Set.Icc_subset_Ioi_iff hab).mpr ha)) ⟨hhi, hlo⟩
    exact ⟨u, ha.trans_le hu_mem.1, hu_eq⟩

/-- Implicit Shepp–Lloyd node $u_j(x) \in (0, \infty)$ satisfying
$f(u_j(x)) = \lambda_\infty(x) - \lambda_j(x)$ for $x \in (0, 1)$ (`main.tex` L548).
Defaults to `0` outside `(0, 1)`. -/
noncomputable def sheppLloydNode (j : ℕ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo (0 : ℝ) 1 then (exists_sheppLloydNode j hx).choose else 0

/-- Definitional unfolding of `sheppLloydNode` on `(0, 1)`. -/
theorem sheppLloydNode_def (j : ℕ) (x : ℝ) :
    sheppLloydNode j x =
      if hx : x ∈ Set.Ioo (0 : ℝ) 1 then (exists_sheppLloydNode j hx).choose else 0 := by rfl

/-- Positivity of `sheppLloydNode j x` for `x ∈ (0, 1)`. -/
theorem sheppLloydNode_pos {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < sheppLloydNode j x := by
  rw [sheppLloydNode_def, dite_eq_left hx]
  exact (exists_sheppLloydNode j hx).choose_spec.1

/-- Defining equation $f(u_j(x)) = \lambda_\infty(x) - \lambda_j(x)$ for `x ∈ (0, 1)`. -/
theorem expIntegralE1_sheppLloydNode {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expIntegralE1 (sheppLloydNode j x) = lambdaInf x - lambdaPartial j x := by
  rw [sheppLloydNode_def, dite_eq_left hx]
  exact (exists_sheppLloydNode j hx).choose_spec.2

/-- Uniqueness of `sheppLloydNode j x` in `(0, ∞)`. -/
theorem eq_sheppLloydNode_of_expIntegralE1_eq {j : ℕ} {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hu : 0 < u) (heq : expIntegralE1 u = lambdaInf x - lambdaPartial j x) :
    u = sheppLloydNode j x :=
  strictAntiOn_expIntegralE1.injOn hu (sheppLloydNode_pos hx)
    (heq.trans (expIntegralE1_sheppLloydNode hx).symm)

/-- Lower bound `-j * log x ≤ sheppLloydNode j x` for all `j : ℕ` and `x ∈ (0, 1)`. -/
theorem neg_mul_log_le_sheppLloydNode {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    -(j : ℝ) * Real.log x ≤ sheppLloydNode j x := by
  cases j with
  | zero => simp [(sheppLloydNode_pos hx).le]
  | succ k =>
    have hc : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
    have ha : 0 < -((k + 1 : ℕ) : ℝ) * Real.log x := by
      rw [neg_mul, ← mul_neg]; exact mul_pos (by positivity) hc
    by_contra hlt
    have hlt' : sheppLloydNode (k + 1) x < -((k + 1 : ℕ) : ℝ) * Real.log x := not_le.mp hlt
    have hgt := strictAntiOn_expIntegralE1 (sheppLloydNode_pos hx) ha hlt'
    rw [expIntegralE1_sheppLloydNode hx] at hgt
    linarith [lambdaInf_sub_lambdaPartial_le_expIntegralE1 (Nat.succ_pos k) hx]

/-- Upper bound `sheppLloydNode j x ≤ -(j + 1) * log x` for all `j : ℕ` and `x ∈ (0, 1)`. -/
theorem sheppLloydNode_le_neg_succ_mul_log {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydNode j x ≤ -((j + 1 : ℕ) : ℝ) * Real.log x := by
  have hc : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hb : 0 < -((j + 1 : ℕ) : ℝ) * Real.log x := by
    rw [neg_mul, ← mul_neg]; exact mul_pos (by positivity) hc
  by_contra hlt
  have hlt' : -((j + 1 : ℕ) : ℝ) * Real.log x < sheppLloydNode j x := not_le.mp hlt
  have hgt := strictAntiOn_expIntegralE1 hb (sheppLloydNode_pos hx) hlt'
  rw [expIntegralE1_sheppLloydNode hx] at hgt
  linarith [expIntegralE1_le_lambdaInf_sub_lambdaPartial j hx]

/-- Base upper bound `sheppLloydNode 0 x ≤ -log x` for `x ∈ (0, 1)`. -/
theorem sheppLloydNode_zero_le {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydNode 0 x ≤ -Real.log x := by
  simpa using sheppLloydNode_le_neg_succ_mul_log (j := 0) hx

/-- Interlacing inequalities $u_j(x) \le -(j + 1)\log x \le u_{j+1}(x)$ (`main.tex` L562). -/
theorem sheppLloydNode_le_node_succ {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydNode j x ≤ -((j + 1 : ℕ) : ℝ) * Real.log x ∧
      -((j + 1 : ℕ) : ℝ) * Real.log x ≤ sheppLloydNode (j + 1) x :=
  ⟨sheppLloydNode_le_neg_succ_mul_log hx, neg_mul_log_le_sheppLloydNode hx⟩

/-- Strict monotonicity $u_j(x) < u_{j+1}(x)$ for `x ∈ (0, 1)`. -/
theorem sheppLloydNode_lt_succ {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydNode j x < sheppLloydNode (j + 1) x := by
  by_contra hle
  have hge := strictAntiOn_expIntegralE1.antitoneOn (sheppLloydNode_pos hx)
    (sheppLloydNode_pos hx) (not_lt.mp hle)
  rw [expIntegralE1_sheppLloydNode hx, expIntegralE1_sheppLloydNode hx, lambdaPartial_succ] at hge
  have hterm : 0 < x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) :=
    div_pos (pow_pos hx.1 _) (Nat.cast_pos.mpr (Nat.succ_pos j))
  linarith

/-- Gap bound $u_{j+1}(x) - u_j(x) \le -2\log x$ (`main.tex` L564). -/
theorem sheppLloydNode_succ_sub_le {j : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydNode (j + 1) x - sheppLloydNode j x ≤ -2 * Real.log x := by
  have h1 := neg_mul_log_le_sheppLloydNode (j := j) hx
  have h2 := sheppLloydNode_le_neg_succ_mul_log (j := j + 1) hx
  push_cast at h2
  linarith

/-- For fixed `x ∈ (0, 1)`, $u_j(x) \to \infty$ as `j → ∞`. -/
theorem tendsto_sheppLloydNode_atTop {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun j : ℕ ↦ sheppLloydNode j x) atTop atTop := by
  have hc : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hlin : Tendsto (fun j : ℕ ↦ -(j : ℝ) * Real.log x) atTop atTop := by
    simpa [neg_mul, mul_comm] using
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  exact tendsto_atTop_mono (fun j ↦ neg_mul_log_le_sheppLloydNode (j := j) hx) hlin

/-- Boundary behavior (`main.tex` L572): $u_0(x) \to 0$ as $x \to 1^-$. -/
theorem tendsto_sheppLloydNode_zero : Tendsto (sheppLloydNode 0) (𝓝[<] 1) (𝓝 0) := by
  have hIoo : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  have hneg : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[<] 1) (𝓝 0) := by
    simpa [Real.log_one, neg_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.neg).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg
    (hIoo.mono fun x hx ↦ (sheppLloydNode_pos hx).le)
    (hIoo.mono fun x hx ↦ sheppLloydNode_zero_le hx)

end HarmonicNodes

/-! ### 3. Shepp–Lloyd Integral Kernel, Squeeze Sums, and Limit -/

section SheppLloydSqueeze

private lemma continuousOn_exp_neg_expIntegralE1_mul_rpow (α : ℝ) :
    ContinuousOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v ^ α) (Set.Ioi (0 : ℝ)) := by
  have hf : ContinuousOn expIntegralE1 (Set.Ioi (0 : ℝ)) := fun v hv ↦
    (hasDerivAt_expIntegralE1 hv).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun v : ℝ ↦ v ^ α) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun v hv ↦ Or.inl (Set.mem_Ioi.mp hv).ne'
  exact ((hf.neg.div_const 2 |>.sub continuousOn_id).rexp).mul hr

/-- Integrability of $v \mapsto e^{-f(v)/2 - v} v^\alpha$ on `(0, ∞)` for
$\alpha > -1 - 1/(2e)$ (`main.tex` L572). -/
theorem integrableOn_exp_neg_expIntegralE1_mul_rpow {α : ℝ}
    (hα : -1 - 1 / (2 * Real.exp 1) < α) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v ^ α) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hcont := continuousOn_exp_neg_expIntegralE1_mul_rpow α
  constructor
  · let β : ℝ := α + 1 / (2 * Real.exp 1)
    have hβ : -1 < β := by dsimp [β]; linarith
    have hint_dom : IntegrableOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 1 / 2) * v ^ β)
        (Set.Ioc (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hβ)).const_mul _
    refine hint_dom.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : 0 < v := hv.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv0.le _))]
    rcases hv.2.eq_or_lt with rfl | hv1
    · simp only [Real.one_rpow, mul_one]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hge := expIntegralE1_sub_one_ge ⟨hv0, hv1⟩
      have hexp : -expIntegralE1 v / 2 - v ≤ -expIntegralE1 1 / 2 +
          Real.log v * (1 / (2 * Real.exp 1)) := by
        have hdiv : Real.log v * (1 / (2 * Real.exp 1)) = -(-Real.log v / Real.exp 1) / 2 := by
          ring
        linarith [hv0, hge, hdiv]
      calc Real.exp (-expIntegralE1 v / 2 - v) * v ^ α
        _ ≤ Real.exp (-expIntegralE1 1 / 2 + Real.log v * (1 / (2 * Real.exp 1))) * v ^ α :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg hv0.le _)
        _ = Real.exp (-expIntegralE1 1 / 2) * (v ^ (1 / (2 * Real.exp 1)) * v ^ α) := by
            rw [Real.exp_add, ← Real.rpow_def_of_pos hv0, mul_assoc]
        _ = Real.exp (-expIntegralE1 1 / 2) * v ^ β := by
            rw [← Real.rpow_add hv0, add_comm, show α + 1 / (2 * Real.exp 1) = β from rfl]
  · let s : ℝ := max 1 (α + 1)
    have hs : 0 < s := zero_lt_one.trans_le (le_max_left 1 (α + 1))
    have hαs : α ≤ s - 1 := by linarith [le_max_right (1 : ℝ) (α + 1)]
    have hint_dom : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ (s - 1)) (Set.Ioi (1 : ℝ)) :=
      (Real.GammaIntegral_convergent hs).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    refine hint_dom.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : (1 : ℝ) < v := hv
    have hv0 : 0 < v := zero_lt_one.trans hv1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv0.le _))]
    have hfpos : 0 < expIntegralE1 v := expIntegralE1_pos hv0
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hv1.le hαs) (Real.rpow_nonneg hv0.le _)
      (Real.exp_pos _).le

private lemma integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one (m : ℕ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1))
      (Set.Ioi (0 : ℝ)) := by
  have hα : -1 - 1 / (2 * Real.exp 1) < ((m - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp : 0 < 1 / (2 * Real.exp 1) := by positivity
    linarith
  refine (integrableOn_exp_neg_expIntegralE1_mul_rpow hα).congr_fun (fun v _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

private lemma integrableOn_exp_neg_expIntegralE1_mul_inv :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) (Set.Ioi (0 : ℝ)) := by
  have hα : -1 - 1 / (2 * Real.exp 1) < (-1 : ℝ) := by
    have hexp : 0 < 1 / (2 * Real.exp 1) := by positivity
    linarith
  refine (integrableOn_exp_neg_expIntegralE1_mul_rpow hα).congr_fun (fun v _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg_one]

/-- Shepp–Lloyd constant $\gamma_m = \frac{\sqrt{e}}{2} \int_0^\infty e^{-f(v)/2 - v} v^{m-1} \, dv$
(`main.tex` L575). -/
noncomputable def sheppLloydGamma (m : ℕ) : ℝ :=
  (Real.sqrt (Real.exp 1) / 2) *
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)

/-- Definitional unfolding of `sheppLloydGamma`. -/
theorem sheppLloydGamma_def (m : ℕ) :
    sheppLloydGamma m = (Real.sqrt (Real.exp 1) / 2) *
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1) := by rfl

/-- Positivity of `sheppLloydGamma m`. -/
theorem sheppLloydGamma_pos (m : ℕ) : 0 < sheppLloydGamma m := by
  rw [sheppLloydGamma_def]
  let g : ℝ → ℝ := fun v ↦ Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)
  have hint := integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one m
  have hc_pos : 0 < Real.exp (-expIntegralE1 1 / 2 - 2) := Real.exp_pos _
  have hinterval : Real.exp (-expIntegralE1 1 / 2 - 2) ≤ ∫ v in Set.Ioc (1 : ℝ) 2, g v := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hcont : ContinuousOn g (Set.uIcc (1 : ℝ) 2) := by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine ((continuousOn_exp_neg_expIntegralE1_mul_rpow ((m - 1 : ℕ) : ℝ)).mono
        (fun v (hv : v ∈ Set.Icc (1 : ℝ) 2) ↦ zero_lt_one.trans_le hv.1)).congr fun v _ ↦ ?_
      dsimp only [g]
      rw [Real.rpow_natCast]
    calc Real.exp (-expIntegralE1 1 / 2 - 2)
      _ = ∫ _v in (1 : ℝ)..2, Real.exp (-expIntegralE1 1 / 2 - 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      _ ≤ ∫ v in (1 : ℝ)..2, g v := by
          refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            hcont.intervalIntegrable fun v hv ↦ ?_
          have hanti : expIntegralE1 v ≤ expIntegralE1 1 :=
            strictAntiOn_expIntegralE1.antitoneOn zero_lt_one (zero_lt_one.trans_le hv.1) hv.1
          have hexp : Real.exp (-expIntegralE1 1 / 2 - 2) ≤
              Real.exp (-expIntegralE1 v / 2 - v) :=
            Real.exp_le_exp.mpr (by linarith [hv.2])
          have hpow : 1 ≤ v ^ (m - 1) := one_le_pow₀ hv.1
          calc Real.exp (-expIntegralE1 1 / 2 - 2)
            _ ≤ Real.exp (-expIntegralE1 v / 2 - v) := hexp
            _ = Real.exp (-expIntegralE1 v / 2 - v) * 1 := (mul_one _).symm
            _ ≤ Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1) :=
                mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have hle : ∫ v in Set.Ioc (1 : ℝ) 2, g v ≤ ∫ v in Set.Ioi (0 : ℝ), g v := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_mono
      ((hint.mono_set (Set.Ioc_subset_Ioi_self.trans
        (Set.Ioi_subset_Ioi zero_le_one))).integrable_indicator measurableSet_Ioc)
      (hint.integrable_indicator measurableSet_Ioi) fun v ↦ ?_
    by_cases hv : v ∈ Set.Ioc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (zero_lt_one.trans hv.1)]
    · rw [Set.indicator_of_notMem hv]
      by_cases hv0 : v ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hv0]
        exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Set.mem_Ioi.mp hv0).le _)
      · rw [Set.indicator_of_notMem hv0]
  have hint_pos : 0 < ∫ v in Set.Ioi (0 : ℝ), g v := lt_of_lt_of_le hc_pos (hinterval.trans hle)
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) two_pos) hint_pos

/-- Lower squeeze sum $S_L(x) = \frac{e^{x/2}}{2} \sum_{j \ge 1} u_{j-1}(x)^m
\int_{u_{j-1}(x)}^{u_j(x)} e^{-f(v)/2 - v} v^{-1} \, dv$ (`main.tex` L559). -/
noncomputable def sheppLloydLower (m : ℕ) (x : ℝ) : ℝ :=
  (Real.exp (x / 2) / 2) *
    ∑' j : ℕ, (sheppLloydNode j x) ^ m *
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹

/-- Definitional unfolding of `sheppLloydLower`. -/
theorem sheppLloydLower_def (m : ℕ) (x : ℝ) :
    sheppLloydLower m x = (Real.exp (x / 2) / 2) *
      ∑' j : ℕ, (sheppLloydNode j x) ^ m *
        ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
          Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by rfl

/-- Middle squeeze integral $S_M(x) = \frac{e^{x/2}}{2} \int_{u_0(x)}^\infty
e^{-f(v)/2 - v} v^{m-1} \, dv$ (`main.tex` L560). -/
noncomputable def sheppLloydMid (m : ℕ) (x : ℝ) : ℝ :=
  (Real.exp (x / 2) / 2) *
    ∫ v in Set.Ioi (sheppLloydNode 0 x), Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)

/-- Definitional unfolding of `sheppLloydMid`. -/
theorem sheppLloydMid_def (m : ℕ) (x : ℝ) :
    sheppLloydMid m x = (Real.exp (x / 2) / 2) *
      ∫ v in Set.Ioi (sheppLloydNode 0 x),
        Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1) := by rfl

/-- Upper squeeze sum $S_U(x) = \frac{e^{x/2}}{2} \sum_{j \ge 1} u_j(x)^m
\int_{u_{j-1}(x)}^{u_j(x)} e^{-f(v)/2 - v} v^{-1} \, dv$ (`main.tex` L561). -/
noncomputable def sheppLloydUpper (m : ℕ) (x : ℝ) : ℝ :=
  (Real.exp (x / 2) / 2) *
    ∑' j : ℕ, (sheppLloydNode (j + 1) x) ^ m *
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹

/-- Definitional unfolding of `sheppLloydUpper`. -/
theorem sheppLloydUpper_def (m : ℕ) (x : ℝ) :
    sheppLloydUpper m x = (Real.exp (x / 2) / 2) *
      ∑' j : ℕ, (sheppLloydNode (j + 1) x) ^ m *
        ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
          Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by rfl

private lemma sheppLloydNode_mono {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (fun j : ℕ ↦ sheppLloydNode j x) :=
  monotone_nat_of_le_succ fun _ ↦ (sheppLloydNode_lt_succ hx).le

private lemma hasSum_integral_sheppLloydNode {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, g v)
      (∫ v in Set.Ioi (sheppLloydNode 0 x), g v) := by
  let S : ℕ → Set ℝ := fun j ↦ Set.Ioc (sheppLloydNode j x) (sheppLloydNode (j + 1) x)
  have hmono := sheppLloydNode_mono hx
  have hU : Set.Ioi (sheppLloydNode 0 x) = ⋃ j : ℕ, S j := by
    ext v; simp only [S, Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun hv ↦ ?_, fun ⟨j, hj1, _⟩ ↦ (hmono (Nat.zero_le j)).trans_lt hj1⟩
    have hex : ∃ N : ℕ, v ≤ sheppLloydNode N x :=
      ((tendsto_sheppLloydNode_atTop hx).eventually (eventually_ge_atTop v)).exists
    classical
    let k : ℕ := Nat.find hex
    have hk_spec : v ≤ sheppLloydNode k x := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      linarith
    refine ⟨k - 1, ?_, ?_⟩
    · by_contra hle
      have hk_lt : k - 1 < k := by omega
      exact Nat.find_min hex hk_lt (not_lt.mp hle)
    · rwa [Nat.sub_add_cancel hk_pos]
  have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]
    rintro v ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (le_trans hi2 (hmono (by omega : i + 1 ≤ j))) (not_le.mpr hj1)
    · exact absurd (le_trans hj2 (hmono (by omega : j + 1 ≤ i))) (not_le.mpr hi1)
  have hg' : IntegrableOn g (Set.Ioi (sheppLloydNode 0 x)) :=
    hg.mono_set (Set.Ioi_subset_Ioi (sheppLloydNode_pos hx).le)
  have hhas := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj (hU ▸ hg')
  rw [← hU] at hhas
  refine hhas.congr_fun fun j ↦ ?_
  rw [intervalIntegral.integral_of_le (sheppLloydNode_lt_succ hx).le]

private lemma add_pow_le_two_pow_mul {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (add_nonneg ha hb) hmax k
  rw [mul_pow] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
  · rw [max_eq_left hba]; linarith [pow_nonneg hb k]

private lemma intervalIntegrable_exp_neg_expIntegralE1_mul_inv (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) volume
      (sheppLloydNode j x) (sheppLloydNode (j + 1) x) := by
  have hlt := sheppLloydNode_lt_succ hx (j := j)
  have hpos := sheppLloydNode_pos hx (j := j)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
  exact integrableOn_exp_neg_expIntegralE1_mul_inv.mono_set fun v hv ↦ hpos.trans hv.1

private lemma intervalIntegrable_exp_neg_expIntegralE1_mul_pow (j m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)) volume
      (sheppLloydNode j x) (sheppLloydNode (j + 1) x) := by
  have hlt := sheppLloydNode_lt_succ hx (j := j)
  have hpos := sheppLloydNode_pos hx (j := j)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
  exact (integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one m).mono_set
    fun v hv ↦ hpos.trans hv.1

/-- Nonnegativity of each piece integral
$\int_{u_j(x)}^{u_{j+1}(x)} e^{-f(v)/2 - v} v^{-1} \, dv$ for $x \in (0, 1)$. -/
theorem sheppLloydPieceIntegral_nonneg (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
      Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by
  refine intervalIntegral.integral_nonneg (sheppLloydNode_lt_succ hx).le fun v hv ↦ ?_
  have hv0 : 0 < v := (sheppLloydNode_pos hx).trans_le hv.1
  exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hv0.le)

private lemma piece_lower_le_mid_le_upper {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (sheppLloydNode j x) ^ m * ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ ≤
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1) ∧
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
          Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1) ≤
        (sheppLloydNode (j + 1) x) ^ m * ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
          Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by
  have hlt := sheppLloydNode_lt_succ hx (j := j)
  have hpos := sheppLloydNode_pos hx (j := j)
  have hi_inv := intervalIntegrable_exp_neg_expIntegralE1_mul_inv j hx
  have hi_pow := intervalIntegrable_exp_neg_expIntegralE1_mul_pow j m hx
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_mono_on hlt.le (hi_inv.const_mul _) hi_pow fun v hv ↦ ?_,
    intervalIntegral.integral_mono_on hlt.le hi_pow (hi_inv.const_mul _) fun v hv ↦ ?_⟩
  · have hv0 : 0 < v := hpos.trans_le hv.1
    have hpow : (sheppLloydNode j x) ^ m ≤ v ^ m := pow_le_pow_left₀ hpos.le hv.1 m
    have hvm : v ^ m * v⁻¹ = v ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hv0.ne', mul_one]
    calc (sheppLloydNode j x) ^ m * (Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹)
      _ = Real.exp (-expIntegralE1 v / 2 - v) * ((sheppLloydNode j x) ^ m * v⁻¹) := by ring
      _ ≤ Real.exp (-expIntegralE1 v / 2 - v) * (v ^ m * v⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hv0.le))
            (Real.exp_pos _).le
      _ = Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1) := by rw [hvm]
  · have hv0 : 0 < v := hpos.trans_le hv.1
    have hpow : v ^ m ≤ (sheppLloydNode (j + 1) x) ^ m := pow_le_pow_left₀ hv0.le hv.2 m
    have hvm : v ^ m * v⁻¹ = v ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hv0.ne', mul_one]
    calc Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)
      _ = Real.exp (-expIntegralE1 v / 2 - v) * (v ^ m * v⁻¹) := by rw [hvm]
      _ ≤ Real.exp (-expIntegralE1 v / 2 - v) * ((sheppLloydNode (j + 1) x) ^ m * v⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hv0.le))
            (Real.exp_pos _).le
      _ = (sheppLloydNode (j + 1) x) ^ m * (Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) := by ring

/-- Summability of the upper squeeze series terms for $m \ge 1$ and $x \in (0, 1)$. -/
theorem summable_sheppLloydUpper {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (sheppLloydNode (j + 1) x) ^ m *
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) := by
  let c : ℝ := -2 * Real.log x
  have hc : 0 ≤ c := by dsimp [c]; linarith [Real.log_neg hx.1 hx.2]
  have hsum1 : Summable (fun j : ℕ ↦ ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
      Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)) :=
    (hasSum_integral_sheppLloydNode (integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one m)
      hx).summable
  have hsum2 : Summable (fun j : ℕ ↦ ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
      Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) :=
    (hasSum_integral_sheppLloydNode integrableOn_exp_neg_expIntegralE1_mul_inv hx).summable
  have hdom : Summable (fun j : ℕ ↦
      (2 : ℝ) ^ m * (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)) +
      ((2 : ℝ) ^ m * c ^ m) * (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹)) :=
    (hsum1.mul_left _).add (hsum2.mul_left _)
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg (sheppLloydNode_pos hx).le m)
    (sheppLloydPieceIntegral_nonneg j hx)) (fun j ↦ ?_) hdom
  have hlt := sheppLloydNode_lt_succ hx (j := j)
  have hpos := sheppLloydNode_pos hx (j := j)
  have hi_inv := intervalIntegrable_exp_neg_expIntegralE1_mul_inv j hx
  have hi_pow := intervalIntegrable_exp_neg_expIntegralE1_mul_pow j m hx
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi_pow.const_mul _)
      (hi_inv.const_mul _)]
  refine intervalIntegral.integral_mono_on hlt.le (hi_inv.const_mul _)
    ((hi_pow.const_mul _).add (hi_inv.const_mul _)) fun v hv ↦ ?_
  have hv0 : 0 < v := hpos.trans_le hv.1
  have hgap := sheppLloydNode_succ_sub_le (j := j) hx
  have hle_v : sheppLloydNode (j + 1) x ≤ v + c := by dsimp [c]; linarith [hv.1]
  have hpow : (sheppLloydNode (j + 1) x) ^ m ≤ 2 ^ m * (v ^ m + c ^ m) :=
    (pow_le_pow_left₀ (sheppLloydNode_pos hx).le hle_v m).trans
      (add_pow_le_two_pow_mul hv0.le hc)
  have hvm : v ^ m * v⁻¹ = v ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [mul_assoc, mul_inv_cancel₀ hv0.ne', mul_one]
  calc (sheppLloydNode (j + 1) x) ^ m * (Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹)
    _ = Real.exp (-expIntegralE1 v / 2 - v) * ((sheppLloydNode (j + 1) x) ^ m * v⁻¹) := by ring
    _ ≤ Real.exp (-expIntegralE1 v / 2 - v) * ((2 ^ m * (v ^ m + c ^ m)) * v⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hv0.le))
          (Real.exp_pos _).le
    _ = 2 ^ m * (Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)) +
          2 ^ m * c ^ m * (Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) := by
        rw [← hvm]; ring

/-- Summability of the lower squeeze series terms for $m \ge 1$ and $x \in (0, 1)$. -/
theorem summable_sheppLloydLower {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (sheppLloydNode j x) ^ m *
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg (sheppLloydNode_pos hx).le m)
    (sheppLloydPieceIntegral_nonneg j hx)) (fun j ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sheppLloydNode_pos hx).le (sheppLloydNode_lt_succ hx).le m)
    (sheppLloydPieceIntegral_nonneg j hx)) (summable_sheppLloydUpper hm hx)

/-- Squeeze lower bound (`main.tex` L563): $S_L(x) \le S_M(x)$ for $m \ge 1$ and $x \in (0, 1)$. -/
theorem sheppLloydLower_le_sheppLloydMid {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydLower m x ≤ sheppLloydMid m x := by
  rw [sheppLloydLower_def, sheppLloydMid_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hasSum_le (fun j ↦ (piece_lower_le_mid_le_upper hm j hx).1)
    (summable_sheppLloydLower hm hx).hasSum
    (hasSum_integral_sheppLloydNode (integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one m) hx)

/-- Squeeze upper bound (`main.tex` L563): $S_M(x) \le S_U(x)$ for $m \ge 1$ and $x \in (0, 1)$. -/
theorem sheppLloydMid_le_sheppLloydUpper {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sheppLloydMid m x ≤ sheppLloydUpper m x := by
  rw [sheppLloydMid_def, sheppLloydUpper_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hasSum_le (fun j ↦ (piece_lower_le_mid_le_upper hm j hx).2)
    (hasSum_integral_sheppLloydNode (integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one m) hx)
    (summable_sheppLloydUpper hm hx).hasSum

private lemma pow_sub_pow_le_mul {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ m - b ^ m ≤ (m : ℝ) * a ^ (m - 1) * (a - b) := by
  have ha : 0 ≤ a := hb.trans hba
  have hid := geom_sum₂_mul a b m
  have hsum_le : ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) ≤ (m : ℝ) * a ^ (m - 1) := by
    have hterm : ∀ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) ≤ a ^ (m - 1) := fun i hi ↦ by
      have hi_lt : i < m := Finset.mem_range.mp hi
      calc a ^ i * b ^ (m - 1 - i)
        _ ≤ a ^ i * a ^ (m - 1 - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) (pow_nonneg ha i)
        _ = a ^ (i + (m - 1 - i)) := (pow_add a i (m - 1 - i)).symm
        _ = a ^ (m - 1) := by rw [Nat.add_sub_cancel' (by omega)]
    calc ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)
      _ ≤ ∑ _i ∈ Finset.range m, a ^ (m - 1) := Finset.sum_le_sum hterm
      _ = (m : ℝ) * a ^ (m - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc a ^ m - b ^ m
    _ = (∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) * (a - b) := hid.symm
    _ ≤ ((m : ℝ) * a ^ (m - 1)) * (a - b) := mul_le_mul_of_nonneg_right hsum_le (sub_nonneg.mpr hba)

/-- Vanishing squeeze gap (`main.tex` L565–572): $S_U(x) - S_L(x) \to 0$ as $x \to 1^-$. -/
theorem tendsto_sheppLloydUpper_sub_sheppLloydLower {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ sheppLloydUpper m x - sheppLloydLower m x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let w : ℝ → ℝ := fun v ↦ Real.exp (-expIntegralE1 v / 2 - v)
  let I1 : ℝ := ∫ v in Set.Ioi (0 : ℝ), w v * v ^ ((m : ℝ) - 2)
  let I2 : ℝ := ∫ v in Set.Ioi (0 : ℝ), w v * v⁻¹
  have hα1 : -1 - 1 / (2 * Real.exp 1) < (m : ℝ) - 2 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hexp : 0 < 1 / (2 * Real.exp 1) := by positivity
    linarith
  have hint1 : IntegrableOn (fun v : ℝ ↦ w v * v ^ ((m : ℝ) - 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_expIntegralE1_mul_rpow hα1
  have hint2 : IntegrableOn (fun v : ℝ ↦ w v * v⁻¹) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_expIntegralE1_mul_inv
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun v hv ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hv).le _)
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun v hv ↦
    mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Set.mem_Ioi.mp hv).le)
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  let B : ℝ → ℝ := fun x ↦
    (Real.exp (x / 2) / 2) * (m : ℝ) * (-2 * Real.log x) * 2 ^ (m - 1) *
      (I1 + (-2 * Real.log x) ^ (m - 1) * I2)
  have hbound : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ),
      0 ≤ sheppLloydUpper m x - sheppLloydLower m x ∧
        sheppLloydUpper m x - sheppLloydLower m x ≤ B x := by
    refine hIoo.mono fun x hx ↦ ?_
    have hlo_nn : 0 ≤ sheppLloydUpper m x - sheppLloydLower m x := by
      have h1 := sheppLloydLower_le_sheppLloydMid hm hx
      have h2 := sheppLloydMid_le_sheppLloydUpper hm hx
      linarith
    refine ⟨hlo_nn, ?_⟩
    rw [sheppLloydUpper_def, sheppLloydLower_def, ← mul_sub,
      ← (summable_sheppLloydUpper hm hx).tsum_sub (summable_sheppLloydLower hm hx)]
    let c : ℝ := -2 * Real.log x
    have hc : 0 ≤ c := by dsimp [c]; linarith [Real.log_neg hx.1 hx.2]
    have hpiece_le : ∀ j : ℕ,
        (sheppLloydNode (j + 1) x) ^ m *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹) -
          (sheppLloydNode j x) ^ m *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹) ≤
        ((m : ℝ) * c * 2 ^ (m - 1)) *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v ^ ((m : ℝ) - 2)) +
          ((m : ℝ) * c * 2 ^ (m - 1) * c ^ (m - 1)) *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹) := fun j ↦ by
      rw [← sub_mul]
      have hlt := sheppLloydNode_lt_succ hx (j := j)
      have hpos := sheppLloydNode_pos hx (j := j)
      have hgap := sheppLloydNode_succ_sub_le (j := j) hx
      have hdiff_pow : (sheppLloydNode (j + 1) x) ^ m - (sheppLloydNode j x) ^ m ≤
          (m : ℝ) * c * (sheppLloydNode (j + 1) x) ^ (m - 1) := by
        have hp := pow_sub_pow_le_mul hm hpos.le hlt.le
        have hm0 : 0 ≤ (m : ℝ) * (sheppLloydNode (j + 1) x) ^ (m - 1) :=
          mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (sheppLloydNode_pos hx).le _)
        calc (sheppLloydNode (j + 1) x) ^ m - (sheppLloydNode j x) ^ m
          _ ≤ (m : ℝ) * (sheppLloydNode (j + 1) x) ^ (m - 1) *
              (sheppLloydNode (j + 1) x - sheppLloydNode j x) := hp
          _ ≤ (m : ℝ) * (sheppLloydNode (j + 1) x) ^ (m - 1) * c :=
              mul_le_mul_of_nonneg_left hgap hm0
          _ = (m : ℝ) * c * (sheppLloydNode (j + 1) x) ^ (m - 1) := by ring
      have hstep1 : ((sheppLloydNode (j + 1) x) ^ m - (sheppLloydNode j x) ^ m) *
            ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹ ≤
          ((m : ℝ) * c) * ((sheppLloydNode (j + 1) x) ^ (m - 1) *
            ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹) := by
        calc _ ≤ ((m : ℝ) * c * (sheppLloydNode (j + 1) x) ^ (m - 1)) *
              ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹ :=
              mul_le_mul_of_nonneg_right hdiff_pow (sheppLloydPieceIntegral_nonneg j hx)
          _ = _ := by ring
      refine hstep1.trans ?_
      have hi1 : IntervalIntegrable (fun v : ℝ ↦ w v * v ^ ((m : ℝ) - 2)) volume
          (sheppLloydNode j x) (sheppLloydNode (j + 1) x) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
        exact hint1.mono_set fun v hv ↦ hpos.trans hv.1
      have hi2 := intervalIntegrable_exp_neg_expIntegralE1_mul_inv j hx
      have hfactor : ((m : ℝ) * c * 2 ^ (m - 1)) *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v ^ ((m : ℝ) - 2)) +
          ((m : ℝ) * c * 2 ^ (m - 1) * c ^ (m - 1)) *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹) =
          ((m : ℝ) * c) *
            (2 ^ (m - 1) *
                (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v ^ ((m : ℝ) - 2)) +
              (2 ^ (m - 1) * c ^ (m - 1)) *
                (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹)) := by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
          (hi1.const_mul _) (hi2.const_mul _)]
      refine intervalIntegral.integral_mono_on hlt.le
        (hi2.const_mul _) ((hi1.const_mul _).add (hi2.const_mul _)) fun v hv ↦ ?_
      have hv0 : 0 < v := hpos.trans_le hv.1
      have hle_v : sheppLloydNode (j + 1) x ≤ v + c := by dsimp [c]; linarith [hv.1]
      have hpow : (sheppLloydNode (j + 1) x) ^ (m - 1) ≤
          2 ^ (m - 1) * (v ^ (m - 1) + c ^ (m - 1)) :=
        (pow_le_pow_left₀ (sheppLloydNode_pos hx).le hle_v (m - 1)).trans
          (add_pow_le_two_pow_mul hv0.le hc)
      have hvm2 : v ^ (m - 1) * v⁻¹ = v ^ ((m : ℝ) - 2) := by
        rw [← Real.rpow_natCast v (m - 1), ← Real.rpow_neg_one v, ← Real.rpow_add hv0,
          Nat.cast_sub hm]
        congr 1; push_cast; ring
      calc (sheppLloydNode (j + 1) x) ^ (m - 1) * (w v * v⁻¹)
        _ = w v * ((sheppLloydNode (j + 1) x) ^ (m - 1) * v⁻¹) := by ring
        _ ≤ w v * ((2 ^ (m - 1) * (v ^ (m - 1) + c ^ (m - 1))) * v⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hv0.le))
              (Real.exp_pos _).le
        _ = 2 ^ (m - 1) * (w v * v ^ ((m : ℝ) - 2)) + 2 ^ (m - 1) * c ^ (m - 1) * (w v * v⁻¹) := by
            rw [← hvm2]; ring
    have hsum1 := hasSum_integral_sheppLloydNode hint1 hx
    have hsum2 := hasSum_integral_sheppLloydNode hint2 hx
    have hsum_dom := (hsum1.mul_left ((m : ℝ) * c * 2 ^ (m - 1))).add
      (hsum2.mul_left ((m : ℝ) * c * 2 ^ (m - 1) * c ^ (m - 1)))
    have hsum_diff : Summable (fun j : ℕ ↦
        (sheppLloydNode (j + 1) x) ^ m *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹) -
          (sheppLloydNode j x) ^ m *
            (∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x, w v * v⁻¹)) :=
      (summable_sheppLloydUpper hm hx).sub (summable_sheppLloydLower hm hx)
    have htsum_le := hasSum_le hpiece_le hsum_diff.hasSum hsum_dom
    have hint_le1 : ∫ v in Set.Ioi (sheppLloydNode 0 x), w v * v ^ ((m : ℝ) - 2) ≤ I1 := by
      dsimp only [I1]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_mono
        ((hint1.mono_set (Set.Ioi_subset_Ioi (sheppLloydNode_pos hx).le)).integrable_indicator
          measurableSet_Ioi) (hint1.integrable_indicator measurableSet_Ioi) fun v ↦ ?_
      by_cases hv : v ∈ Set.Ioi (sheppLloydNode 0 x)
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem ((sheppLloydNode_pos hx).trans hv)]
      · rw [Set.indicator_of_notMem hv]
        by_cases hv0 : v ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hv0]
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hv0).le _)
        · rw [Set.indicator_of_notMem hv0]
    have hint_le2 : ∫ v in Set.Ioi (sheppLloydNode 0 x), w v * v⁻¹ ≤ I2 := by
      dsimp only [I2]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_mono
        ((hint2.mono_set (Set.Ioi_subset_Ioi (sheppLloydNode_pos hx).le)).integrable_indicator
          measurableSet_Ioi) (hint2.integrable_indicator measurableSet_Ioi) fun v ↦ ?_
      by_cases hv : v ∈ Set.Ioi (sheppLloydNode 0 x)
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem ((sheppLloydNode_pos hx).trans hv)]
      · rw [Set.indicator_of_notMem hv]
        by_cases hv0 : v ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hv0]
          exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Set.mem_Ioi.mp hv0).le)
        · rw [Set.indicator_of_notMem hv0]
    have htotal : (m : ℝ) * c * 2 ^ (m - 1) *
          (∫ v in Set.Ioi (sheppLloydNode 0 x), w v * v ^ ((m : ℝ) - 2)) +
        (m : ℝ) * c * 2 ^ (m - 1) * c ^ (m - 1) *
          (∫ v in Set.Ioi (sheppLloydNode 0 x), w v * v⁻¹) ≤
        (m : ℝ) * c * 2 ^ (m - 1) * (I1 + c ^ (m - 1) * I2) := by
      have h1 := mul_le_mul_of_nonneg_left hint_le1 (by positivity : 0 ≤ (m : ℝ) * c * 2 ^ (m - 1))
      have h2 := mul_le_mul_of_nonneg_left hint_le2
        (by positivity : 0 ≤ (m : ℝ) * c * 2 ^ (m - 1) * c ^ (m - 1))
      linarith
    have htsum_final := htsum_le.trans htotal
    calc (Real.exp (x / 2) / 2) * ∑' j : ℕ, _
      _ ≤ (Real.exp (x / 2) / 2) * ((m : ℝ) * c * 2 ^ (m - 1) * (I1 + c ^ (m - 1) * I2)) :=
          mul_le_mul_of_nonneg_left htsum_final (by positivity)
      _ = B x := by dsimp only [B, c]; ring
  have hB_lim : Tendsto B (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hlog_lim : Tendsto (fun x : ℝ ↦ -2 * Real.log x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [Real.log_one] using
        ((tendsto_const_nhds (x := (-2 : ℝ))).mul
          ((Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds))
    have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (x / 2) / 2) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.exp (1 / 2) / 2)) :=
      ((Real.continuous_exp.continuousAt.tendsto.comp
        ((continuous_id.div_const 2).tendsto 1)).div_const 2).mono_left nhdsWithin_le_nhds
    have hpow_lim : Tendsto (fun x : ℝ ↦ (-2 * Real.log x) ^ (m - 1)) (𝓝[<] (1 : ℝ))
        (𝓝 ((0 : ℝ) ^ (m - 1))) := hlog_lim.pow (m - 1)
    have hlim_all : Tendsto B (𝓝[<] (1 : ℝ))
        (𝓝 ((Real.exp (1 / 2) / 2) * (m : ℝ) * 0 * 2 ^ (m - 1) *
          (I1 + (0 : ℝ) ^ (m - 1) * I2))) :=
      ((((hexp_lim.mul_const _).mul hlog_lim).mul_const _).mul
        (tendsto_const_nhds.add (hpow_lim.mul_const _)))
    simpa only [mul_zero, zero_mul] using hlim_all
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Limit of the middle integral (`main.tex` L573): $S_M(x) \to \gamma_m$ as $x \to 1^-$. -/
theorem tendsto_sheppLloydMid (m : ℕ) :
    Tendsto (sheppLloydMid m) (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
  let g : ℝ → ℝ := fun v ↦ Real.exp (-expIntegralE1 v / 2 - v) * v ^ (m - 1)
  have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_expIntegralE1_mul_pow_sub_one m
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  have hint_lim : Tendsto (fun x : ℝ ↦ ∫ v in Set.Ioi (sheppLloydNode 0 x), g v)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ v in Set.Ioi (0 : ℝ), g v)) := by
    have hdc : Tendsto (fun x : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ), (Set.Ioi (sheppLloydNode 0 x)).indicator g v)
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ v in Set.Ioi (0 : ℝ), g v)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖g v‖) ?_ ?_ hint.norm ?_
      · exact hIoo.mono fun _ _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi
      · exact hIoo.mono fun _ _ ↦ ae_of_all _ fun v ↦ norm_indicator_le_norm_self _ _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        have hev : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), sheppLloydNode 0 x < v :=
          tendsto_sheppLloydNode_zero.eventually (Iio_mem_nhds hv)
        refine tendsto_const_nhds.congr' (hev.mono fun x hx ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem hx]
    refine hdc.congr' (hIoo.mono fun x hx ↦ ?_)
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      max_eq_right (sheppLloydNode_pos hx).le]
  have hpre : Tendsto (fun x : ℝ ↦ Real.exp (x / 2) / 2) (𝓝[<] (1 : ℝ))
      (𝓝 (Real.sqrt (Real.exp 1) / 2)) := by
    have ht : Tendsto (fun x : ℝ ↦ Real.exp (x / 2) / 2) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.exp (1 / 2) / 2)) :=
      ((Real.continuous_exp.continuousAt.tendsto.comp
        ((continuous_id.div_const 2).tendsto 1)).div_const 2).mono_left nhdsWithin_le_nhds
    have hsq : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      norm_num
    rwa [hsq] at ht
  rw [sheppLloydGamma_def]
  exact (hpre.mul hint_lim).congr fun x ↦ (sheppLloydMid_def m x).symm

end SheppLloydSqueeze

end Papers.arxiv_2410_10334

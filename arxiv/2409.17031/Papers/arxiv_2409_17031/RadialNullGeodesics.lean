module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v1), https://arxiv.org/abs/2409.17031v1, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import Papers.arxiv_2409_17031.Horizons
public import Papers.arxiv_2409_17031.LagrangianGeodesics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LauricellaD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Radial Null Geodesics in the Global Monopole Black Hole Spacetime

Radial null geodesic equations of motion, exact repaired Lauricella $F_D^{(7)}$ (and reduced
$F_D^{(6)}$) Euler integral representations in both real-root and complex-conjugate-pair regimes,
and the horizon asymptotic dichotomy for affine parameter versus distant-observer coordinate time.

## Main declarations

- `MonopoleBHParams.radialAffineTime`, `MonopoleBHParams.radialCoordTime`: affine and coordinate
  time radial null geodesic integrals from `r` to `r_i`.
- `MonopoleBHParams.radial_null_affine_ode_sq`, `MonopoleBHParams.radial_null_coordTime_ode_sq`,
  `MonopoleBHParams.hasDerivAt_radialAffineTime`, `MonopoleBHParams.hasDerivAt_radialCoordTime`:
  radial null geodesic ODEs and FTC verification.
- `MonopoleBHParams.radialAffineTime_eq_lauricellaDEulerReal`,
  `MonopoleBHParams.radialCoordTime_eq_lauricellaDEulerReal`,
  `MonopoleBHParams.radialAffineTime_eq_lauricellaDEuler_of_discr_neg`,
  `MonopoleBHParams.radialCoordTime_eq_lauricellaDEuler_of_discr_neg`,
  `MonopoleBHParams.radialAffineTime_outerRedshift_eq_lauricellaDEulerReal`,
  `MonopoleBHParams.radialCoordTime_outerRedshift_eq_lauricellaDEulerReal`: exact repaired
  Lauricella representations across real-root, complex-conjugate-pair, and `r_i = r_5` regimes.
- `MonopoleBHParams.intervalIntegrable_sqrt_metricA_mul_lapseB`,
  `MonopoleBHParams.radialCoordTime_tendsto_atTop_of_eq`,
  `MonopoleBHParams.intervalIntegrable_radialCoordTime_of_outerRedshift_lt`,
  `MonopoleBHParams.intervalIntegrable_radialCoordTime_of_eventHorizon_lt`: horizon asymptotic
  dichotomy and non-vacuity check on `typicalMonopoleParams`.

## Source correspondence

Formalized from `arXiv:2409.17031v1` (`Article_main.tex`, Section 3.1 `subsec:radial`,
Eqs. (385)–(434)).

## Formalization Notes

In `arXiv:2409.17031v1` (Section 3.1, Eqs. (391)–(423)), the radial integrals specialize `r_i` to
`r_5` (`F_D^{(6)}`), omit scaling of `c_j` by `u`, and print `+3` instead of `-3` in `t(u)`. On
line 434, coordinate time diverges at `r_+` only when `r_5 = r_+`, remaining finite up to
`max r_+ r_5` whenever `r_5 ≠ r_+` (with simple outer root).
-/

public section

namespace Papers.arxiv_2409_17031

open Filter MeasureTheory Polynomial Set Topology
open scoped Interval

noncomputable section

namespace MonopoleBHParams

/-! ### 1. Radial Null Geodesic Equations and Integral Solutions -/

/-- Radial null geodesic affine-parameter integral `(1 / E) ∫ s in r..r_i, √(A(s) B(s))`. -/
def radialAffineTime (p : MonopoleBHParams) (E r_i r : ℝ) : ℝ :=
  (1 / E) * ∫ s in r..r_i, Real.sqrt (p.metricA s * p.lapseB s)

theorem radialAffineTime_def : MonopoleBHParams.radialAffineTime =
    fun p E r_i r ↦ (1 / E) * ∫ s in r..r_i, Real.sqrt (p.metricA s * p.lapseB s) := by rfl

@[simp] theorem radialAffineTime_apply (p : MonopoleBHParams) (E r_i r : ℝ) :
    p.radialAffineTime E r_i r =
      (1 / E) * ∫ s in r..r_i, Real.sqrt (p.metricA s * p.lapseB s) := by rfl

theorem radialAffineTime_self (p : MonopoleBHParams) (E r_i : ℝ) :
    p.radialAffineTime E r_i r_i = 0 := by simp

/-- Radial null geodesic coordinate-time integral `∫ s in r..r_i, √(A(s) / B(s))`. -/
def radialCoordTime (p : MonopoleBHParams) (r_i r : ℝ) : ℝ :=
  ∫ s in r..r_i, Real.sqrt (p.metricA s / p.lapseB s)

theorem radialCoordTime_def : MonopoleBHParams.radialCoordTime =
    fun p r_i r ↦ ∫ s in r..r_i, Real.sqrt (p.metricA s / p.lapseB s) := by rfl

@[simp] theorem radialCoordTime_apply (p : MonopoleBHParams) (r_i r : ℝ) :
    p.radialCoordTime r_i r = ∫ s in r..r_i, Real.sqrt (p.metricA s / p.lapseB s) := by rfl

theorem radialCoordTime_self (p : MonopoleBHParams) (r_i : ℝ) :
    p.radialCoordTime r_i r_i = 0 := by simp

/-- Positivity of both `invMetricA` and `lapseB` beyond `max eventHorizon outerRedshiftRadius`. -/
theorem exterior_pos_of_gt_max (p : MonopoleBHParams) {r : ℝ}
    (hr : max p.eventHorizon p.outerRedshiftRadius < r) :
    0 < p.invMetricA r ∧ 0 < p.lapseB r :=
  ⟨p.invMetricA_pos_of_gt_eventHorizon ((le_max_left _ _).trans_lt hr),
    p.lapseB_pos_of_gt_outerRedshiftRadius ((le_max_right _ _).trans_lt hr)⟩

/-- Radial null geodesic affine-parameter ODE `A(r) B(r) ṙ² = E²` and signed branches
`ṙ = ± E / √(A(r) B(r))` for equatorial radial (`ε = 0`, `L = 0`) null trajectories. -/
theorem radial_null_affine_ode_sq (p : MonopoleBHParams) {r t_dot r_dot phi_dot E : ℝ}
    (hr : r ≠ 0) (hinvA : 0 < p.invMetricA r) (hB : 0 < p.lapseB r)
    (hlag : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = 0)
    (ht : p.lapseB r * t_dot = E) (hphi : r ^ 2 * phi_dot = 0) :
    p.metricA r * p.lapseB r * r_dot ^ 2 = E ^ 2 ∧
      (r_dot = E / Real.sqrt (p.metricA r * p.lapseB r) ∨
        r_dot = -(E / Real.sqrt (p.metricA r * p.lapseB r))) := by
  have hsq := radial_affine_ode_sq p hr (ε := 0) (L := 0) (by simpa using hlag) ht hphi
  simp only [p.effectivePotential_apply, zero_pow two_ne_zero, zero_div, add_zero, mul_zero,
    sub_zero] at hsq
  have hA : 0 < p.metricA r := by rw [p.metricA_apply]; exact inv_pos.mpr hinvA
  exact ⟨hsq, sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [div_pow, Real.sq_sqrt (mul_pos hA hB).le, ← hsq]; field_simp [hA.ne', hB.ne'])⟩

/-- Radial null geodesic coordinate-time ODE `(dr/dt)² = B(r) / A(r)` and signed branches
`dr/dt = ± √(B(r) / A(r))` for equatorial radial (`ε = 0`, `L = 0`) null trajectories. -/
theorem radial_null_coordTime_ode_sq (p : MonopoleBHParams) {r t_dot r_dot phi_dot E : ℝ}
    (hr : r ≠ 0) (hinvA : 0 < p.invMetricA r) (hB : 0 < p.lapseB r) (hE : E ≠ 0)
    (hlag : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = 0)
    (ht : p.lapseB r * t_dot = E) (hphi : r ^ 2 * phi_dot = 0) :
    (r_dot / t_dot) ^ 2 = p.lapseB r / p.metricA r ∧
      (r_dot / t_dot = Real.sqrt (p.lapseB r / p.metricA r) ∨
        r_dot / t_dot = -Real.sqrt (p.lapseB r / p.metricA r)) := by
  have hA : 0 < p.metricA r := by rw [p.metricA_apply]; exact inv_pos.mpr hinvA
  have hsq := radial_coordTime_ode_sq p hr hA.ne' hB.ne' hE (ε := 0) (L := 0)
    (by simpa using hlag) ht hphi
  simp only [p.effectivePotential_apply, zero_pow two_ne_zero, zero_div, add_zero, mul_zero,
    sub_zero, mul_one] at hsq
  exact ⟨hsq, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, Real.sq_sqrt (div_pos hB hA).le])⟩

private lemma continuousOn_rationalCubic_Ioi (c0 c1 c2 c3 : ℝ) :
    ContinuousOn (fun x : ℝ ↦ c0 - c1 / x + c2 / x ^ 2 - c3 / x ^ 3) (Set.Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ (hx : 0 < _) ↦ by fun_prop (disch := simp [hx.ne'])

private lemma continuousOn_invMetricA_Ioi (p : MonopoleBHParams) :
    ContinuousOn p.invMetricA (Set.Ioi 0) :=
  (funext p.invMetricA_apply : p.invMetricA = _) ▸ continuousOn_rationalCubic_Ioi _ _ _ _

private lemma continuousOn_lapseB_Ioi (p : MonopoleBHParams) :
    ContinuousOn p.lapseB (Set.Ioi 0) :=
  (funext p.lapseB_apply : p.lapseB = _) ▸ continuousOn_rationalCubic_Ioi _ _ _ _

private lemma continuousOn_metricA_of_pos (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r) : ContinuousOn p.metricA (Set.Ioi r₀) :=
  (funext p.metricA_apply : p.metricA = _) ▸
    (p.continuousOn_invMetricA_Ioi.mono fun _ hx ↦ hr₀.trans hx).inv₀ fun x hx ↦ (hpos x hx).ne'

private lemma continuousOn_sqrt_metricA_mul_lapseB (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) :
    ContinuousOn (fun r ↦ Real.sqrt (p.metricA r * p.lapseB r)) (Set.Ioi r₀) :=
  ((p.continuousOn_metricA_of_pos hr₀ fun r hr ↦ (hpos r hr).1).mul
    (p.continuousOn_lapseB_Ioi.mono fun _ hx ↦ hr₀.trans hx)).sqrt

private lemma continuousOn_sqrt_metricA_div_lapseB (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) :
    ContinuousOn (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r)) (Set.Ioi r₀) :=
  ((p.continuousOn_metricA_of_pos hr₀ fun r hr ↦ (hpos r hr).1).div
    (p.continuousOn_lapseB_Ioi.mono fun _ hx ↦ hr₀.trans hx)
    fun r hr ↦ (hpos r hr).2.ne').sqrt

private lemma hasDerivAt_integral_sub_of_continuousOn {f : ℝ → ℝ} {r₀ r_i r : ℝ}
    (hf : ContinuousOn f (Set.Ioi r₀)) (hri : r₀ < r_i) (hr : r₀ < r) :
    HasDerivAt (fun x ↦ ∫ s in x..r_i, f s) (-f r) r := by
  have hd := (intervalIntegral.integral_hasDerivAt_right ((hf.mono fun x hx ↦ by
    rcases Set.mem_uIcc.mp hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hri.trans_le h;
      exact hr.trans_le h]).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hf.continuousAt (isOpen_Ioi.mem_nhds hr))).neg
  rwa [show (-fun x ↦ ∫ s in r_i..x, f s) = fun x ↦ ∫ s in x..r_i, f s from
    funext fun x ↦ (intervalIntegral.integral_symm r_i x).symm] at hd

/-- Fundamental theorem of calculus for `radialAffineTime` (ingoing derivative). -/
theorem hasDerivAt_radialAffineTime (p : MonopoleBHParams) (E : ℝ) {r_i r : ℝ}
    (hri : max p.eventHorizon p.outerRedshiftRadius < r_i)
    (hr : max p.eventHorizon p.outerRedshiftRadius < r) :
    HasDerivAt (fun x ↦ p.radialAffineTime E r_i x)
      (-(1 / E) * Real.sqrt (p.metricA r * p.lapseB r)) r := by
  have hd := (hasDerivAt_integral_sub_of_continuousOn (p.continuousOn_sqrt_metricA_mul_lapseB
    (lt_of_lt_of_le p.eventHorizon_pos (le_max_left _ _)) fun _ hs ↦ p.exterior_pos_of_gt_max hs)
    hri hr).const_mul (1 / E)
  rw [(funext fun x ↦ (p.radialAffineTime_apply E r_i x).symm :
    (fun x ↦ (1 / E) * ∫ s in x..r_i, Real.sqrt (p.metricA s * p.lapseB s)) = _)] at hd
  exact hd.congr_deriv (by ring)

/-- Outgoing FTC derivative for `-radialAffineTime` (`dτ/dr = +√(A B) / E`, `τ(r_i) = 0`). -/
theorem hasDerivAt_neg_radialAffineTime (p : MonopoleBHParams) (E : ℝ) {r_i r : ℝ}
    (hri : max p.eventHorizon p.outerRedshiftRadius < r_i)
    (hr : max p.eventHorizon p.outerRedshiftRadius < r) :
    HasDerivAt (fun x ↦ -p.radialAffineTime E r_i x)
      ((1 / E) * Real.sqrt (p.metricA r * p.lapseB r)) r :=
  ((p.hasDerivAt_radialAffineTime E hri hr).neg).congr_deriv (by ring)

/-- Fundamental theorem of calculus for `radialCoordTime` (ingoing derivative). -/
theorem hasDerivAt_radialCoordTime (p : MonopoleBHParams) {r_i r : ℝ}
    (hri : max p.eventHorizon p.outerRedshiftRadius < r_i)
    (hr : max p.eventHorizon p.outerRedshiftRadius < r) :
    HasDerivAt (fun x ↦ p.radialCoordTime r_i x) (-Real.sqrt (p.metricA r / p.lapseB r)) r := by
  have hd := hasDerivAt_integral_sub_of_continuousOn (p.continuousOn_sqrt_metricA_div_lapseB
    (lt_of_lt_of_le p.eventHorizon_pos (le_max_left _ _)) fun _ hs ↦ p.exterior_pos_of_gt_max hs)
    hri hr
  rwa [(funext fun x ↦ (p.radialCoordTime_apply r_i x).symm :
    (fun x ↦ ∫ s in x..r_i, Real.sqrt (p.metricA s / p.lapseB s)) = _)] at hd

/-- Outgoing FTC derivative for `-radialCoordTime` (`dt/dr = +√(A / B)`, `t(r_i) = 0`). -/
theorem hasDerivAt_neg_radialCoordTime (p : MonopoleBHParams) {r_i r : ℝ}
    (hri : max p.eventHorizon p.outerRedshiftRadius < r_i)
    (hr : max p.eventHorizon p.outerRedshiftRadius < r) :
    HasDerivAt (fun x ↦ -p.radialCoordTime r_i x) (Real.sqrt (p.metricA r / p.lapseB r)) r :=
  ((p.hasDerivAt_radialCoordTime hri hr).neg).congr_deriv (by ring)

/-! ### 2. Exact Repaired Lauricella `F_D^{(7)}` and `F_D^{(6)}` Representations -/

private lemma integral_eq_mul_integral_one_sub {f : ℝ → ℝ} {r_i : ℝ} (hri : r_i ≠ 0) (r : ℝ) :
    ∫ s in r..r_i, f s = r_i * ∫ z in (0 : ℝ)..(1 - r / r_i), f (r_i * (1 - z)) := by
  have hmul := intervalIntegral.smul_integral_comp_mul_left (fun y ↦ f (r_i - y)) r_i
    (a := 0) (b := 1 - r / r_i)
  rw [smul_eq_mul, mul_zero, show r_i * (1 - r / r_i) = r_i - r by field_simp,
    intervalIntegral.integral_comp_sub_left (f := f) r_i, sub_sub_cancel, sub_zero] at hmul
  exact hmul.symm.trans (congr_arg (r_i * ·)
    (intervalIntegral.integral_congr fun z _ ↦ by ring_nf))

private lemma integral_eq_sub_mul_integral_unit {f : ℝ → ℝ} {r_i : ℝ} (hri : r_i ≠ 0) (r : ℝ) :
    ∫ s in r..r_i, f s =
      (r_i - r) * ∫ t in (0 : ℝ)..1, f (r_i * (1 - (1 - r / r_i) * t)) := by
  have hmul := intervalIntegral.smul_integral_comp_mul_left (fun y ↦ f (r_i - y)) (r_i - r)
    (a := 0) (b := 1)
  rw [smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_comp_sub_left (f := f) r_i,
    sub_sub_cancel, sub_zero] at hmul
  exact hmul.symm.trans (congr_arg ((r_i - r) * ·) (intervalIntegral.integral_congr fun t _ ↦ by
    rw [show r_i - (r_i - r) * t = r_i * (1 - (1 - r / r_i) * t) by field_simp]))

private lemma metricA_mul_lapseB_eq_poly_div (p : MonopoleBHParams) {s : ℝ} (hs : s ≠ 0) :
    p.metricA s * p.lapseB s = p.redshiftCubic.toPoly.eval s / p.horizonCubic.toPoly.eval s := by
  rw [p.metricA_apply, p.horizonCubic_toPoly_eval hs, p.redshiftCubic_toPoly_eval hs]
  field_simp [pow_ne_zero 3 hs]

private lemma metricA_div_lapseB_eq_poly_div (p : MonopoleBHParams) {s : ℝ} (hs : s ≠ 0) :
    p.metricA s / p.lapseB s =
      s ^ 6 / (p.horizonCubic.toPoly.eval s * p.redshiftCubic.toPoly.eval s) := by
  rw [p.metricA_apply, p.horizonCubic_toPoly_eval hs, p.redshiftCubic_toPoly_eval hs]
  field_simp [pow_ne_zero 3 hs]

private lemma cubic_realRoots_le_realRoot3 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr) :
    P.realRoot1 ≤ P.realRoot3 ∧ P.realRoot2 ≤ P.realRoot3 := by
  rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt with h0 | hpos
  · simp only [Cubic.realRoot1_def, Cubic.realRoot2_def, Cubic.realRoot3_def, ← h0,
      Real.sqrt_zero, mul_zero, zero_mul, add_zero]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨Cubic.realRoot1_le_realRoot3 ha hdisc hpos, Cubic.realRoot2_le_realRoot3 ha hdisc hpos⟩

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

private lemma rpow_neg_neg_half_eq_sqrt (x : ℝ) : x ^ (-(-1 / 2 : ℝ)) = Real.sqrt x := by
  rw [show (-(-1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

private lemma prod_rpow_neg_half_eq {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ j, 0 < a j) :
    (∏ j : ι, a j ^ (-(1 / 2 : ℝ))) = (Real.sqrt (∏ j : ι, a j))⁻¹ := by
  classical
  have hsqrt : ∀ s : Finset ι, (∀ j ∈ s, 0 ≤ a j) →
      Real.sqrt (∏ j ∈ s, a j) = ∏ j ∈ s, Real.sqrt (a j) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      intro hs; rw [Finset.prod_insert hj, Finset.prod_insert hj,
        Real.sqrt_mul (hs _ (Finset.mem_insert_self _ _)),
        ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)]
  rw [hsqrt Finset.univ fun j _ ↦ (ha j).le, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ rpow_neg_half_eq_inv_sqrt (ha j)

private lemma prod_fin6_rpow_eq {a : Fin 6 → ℝ} (ha : ∀ j, 0 < a j) :
    (∏ j : Fin 6, a j ^ (-(![1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, -1 / 2] : Fin 6 → ℝ) j)) =
      Real.sqrt ((a 3 * a 4 * a 5) / (a 0 * a 1 * a 2)) := by
  rw [Fin.prod_univ_six]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rpow_neg_half_eq_inv_sqrt (ha 0), rpow_neg_half_eq_inv_sqrt (ha 1),
    rpow_neg_half_eq_inv_sqrt (ha 2), rpow_neg_neg_half_eq_sqrt,
    Real.sqrt_div (mul_nonneg (mul_nonneg (ha 3).le (ha 4).le) (ha 5).le),
    Real.sqrt_mul (mul_nonneg (ha 3).le (ha 4).le), Real.sqrt_mul (ha 3).le,
    Real.sqrt_mul (mul_nonneg (ha 0).le (ha 1).le), Real.sqrt_mul (ha 0).le]; ring

private lemma prod_fin2_rpow_signed {a : Fin 2 → ℝ} (ha0 : 0 < a 0) :
    (∏ i : Fin 2, a i ^ (-(![1 / 2, -1 / 2] : Fin 2 → ℝ) i)) =
      Real.sqrt (a 1) / Real.sqrt (a 0) := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [rpow_neg_half_eq_inv_sqrt ha0, rpow_neg_neg_half_eq_sqrt, div_eq_inv_mul]

private lemma prod_fin2_rpow_pos {a : Fin 2 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) :
    (∏ i : Fin 2, a i ^ (-(![1 / 2, 1 / 2] : Fin 2 → ℝ) i)) =
      (Real.sqrt (a 0) * Real.sqrt (a 1))⁻¹ := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rpow_neg_half_eq_inv_sqrt ha0, rpow_neg_half_eq_inv_sqrt ha1, mul_inv]

private lemma realRoots6_data (p : MonopoleBHParams)
    (hdiscA : 0 ≤ p.horizonCubic.discr) (hdiscB : 0 ≤ p.redshiftCubic.discr)
    {r_i r : ℝ} (hr : max p.eventHorizon p.outerRedshiftRadius < r) (hri : r ≤ r_i) :
    let roots : Fin 6 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3]
    let u : ℝ := 1 - r / r_i
    let ξ : Fin 6 → ℝ := fun j ↦ r_i / (r_i - roots j)
    0 < r ∧ 0 < r_i ∧ 0 ≤ u ∧ (∀ j : Fin 6, 0 < r_i - roots j) ∧
      ∀ z ∈ Set.Icc 0 u, let s := r_i * (1 - z)
        0 < s ∧ (∀ j : Fin 6, 0 < 1 - ξ j * z) ∧
          p.metricA s * p.lapseB s =
            (((r_i - roots 3) * (r_i - roots 4) * (r_i - roots 5)) /
              ((r_i - roots 0) * (r_i - roots 1) * (r_i - roots 2))) *
              (((1 - ξ 3 * z) * (1 - ξ 4 * z) * (1 - ξ 5 * z)) /
                ((1 - ξ 0 * z) * (1 - ξ 1 * z) * (1 - ξ 2 * z))) ∧
          p.metricA s / p.lapseB s = s ^ 6 /
            (p.delta ^ 2 * ((∏ j : Fin 6, (r_i - roots j)) * (∏ j : Fin 6, (1 - ξ j * z)))) := by
  intro roots u ξ
  have hr_pos : 0 < r := (lt_of_lt_of_le p.eventHorizon_pos (le_max_left _ _)).trans hr
  have hri_pos : 0 < r_i := hr_pos.trans_le hri
  have hA_le := cubic_realRoots_le_realRoot3 (p.horizonCubic_a ▸ p.delta_pos) hdiscA
  have hB_le := cubic_realRoots_le_realRoot3 (p.redshiftCubic_a ▸ p.delta_pos) hdiscB
  have hA3 := (p.eventHorizon_of_discr_nonneg hdiscA).symm
  have hB3 := (p.outerRedshiftRadius_of_discr_nonneg hdiscB).symm
  have hA_lt := (le_max_left _ _).trans_lt hr
  have hB_lt := (le_max_right _ _).trans_lt hr
  have hroot_lt_r : ∀ j : Fin 6, roots j < r := fun j ↦ by
    fin_cases j <;> [exact (hA_le.1.trans_eq hA3).trans_lt hA_lt;
      exact (hA_le.2.trans_eq hA3).trans_lt hA_lt; exact hA3.trans_lt hA_lt;
      exact (hB_le.1.trans_eq hB3).trans_lt hB_lt;
      exact (hB_le.2.trans_eq hB3).trans_lt hB_lt; exact hB3.trans_lt hB_lt]
  have hsub : ∀ j : Fin 6, 0 < r_i - roots j := fun j ↦ sub_pos.mpr ((hroot_lt_r j).trans_le hri)
  refine ⟨hr_pos, hri_pos, by simp only [u, sub_nonneg]; exact (div_le_one hri_pos).mpr hri,
    hsub, fun z hz ↦ ?_⟩; intro s
  have hs_ge : r ≤ s := (show r = r_i * (1 - u) by simp only [u]; field_simp; ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hri_pos.le)
  have hs_pos : 0 < s := hr_pos.trans_le hs_ge
  have hlin : ∀ j : Fin 6, s - roots j = (r_i - roots j) * (1 - ξ j * z) := fun j ↦ by
    simp only [s, ξ]; have hne := (hsub j).ne'; field_simp; ring
  have hfac : ∀ j : Fin 6, 0 < 1 - ξ j * z := fun j ↦
    pos_of_mul_pos_right (hlin j ▸ sub_pos.mpr ((hroot_lt_r j).trans_le hs_ge)) (hsub j).le
  have hPA : p.horizonCubic.toPoly.eval s =
      p.delta * (s - roots 0) * (s - roots 1) * (s - roots 2) := by
    rw [p.horizonCubic_toPoly_eq_mul_realRoots hdiscA]
    simp only [eval_mul, eval_sub, eval_X, eval_C]; rfl
  have hPB : p.redshiftCubic.toPoly.eval s =
      p.delta * (s - roots 3) * (s - roots 4) * (s - roots 5) := by
    rw [p.redshiftCubic_toPoly_eq_mul_realRoots hdiscB]
    simp only [eval_mul, eval_sub, eval_X, eval_C]; rfl
  refine ⟨hs_pos, hfac, ?_, ?_⟩
  · have hfac' : ∀ j : Fin 6, 1 - z * ξ j ≠ 0 := fun j ↦ by linarith [hfac j]
    rw [p.metricA_mul_lapseB_eq_poly_div hs_pos.ne', hPA, hPB, hlin 0, hlin 1, hlin 2, hlin 3,
      hlin 4, hlin 5]
    field_simp [p.delta_ne_zero, (hsub 0).ne', (hsub 1).ne', (hsub 2).ne', (hsub 3).ne',
      (hsub 4).ne', (hsub 5).ne', (hfac 0).ne', (hfac 1).ne', (hfac 2).ne',
      hfac' 0, hfac' 1, hfac' 2]
    simp only [mul_assoc, mul_div_cancel_left₀ _ p.delta_ne_zero]
  · have hprod_eq : (∏ j : Fin 6, (s - roots j)) =
        (∏ j : Fin 6, (r_i - roots j)) * (∏ j : Fin 6, (1 - ξ j * z)) :=
      (Finset.prod_congr rfl fun j _ ↦ hlin j).trans Finset.prod_mul_distrib
    rw [p.metricA_div_lapseB_eq_poly_div hs_pos.ne', hPA, hPB, ← hprod_eq, Fin.prod_univ_six]
    ring_nf

/-- Exact repaired Lauricella `F_D^{(7)}` representation for `radialAffineTime` in the real-roots
regime. Uses arbitrary `r_i ≥ r > max r_+ r_5` and all six roots `c_1..c_6`. -/
theorem radialAffineTime_eq_lauricellaDEulerReal (p : MonopoleBHParams)
    (hdiscA : 0 ≤ p.horizonCubic.discr) (hdiscB : 0 ≤ p.redshiftCubic.discr)
    {E r_i r : ℝ} (hr : max p.eventHorizon p.outerRedshiftRadius < r) (hri : r ≤ r_i) :
    let roots : Fin 6 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3]
    let u : ℝ := 1 - r / r_i
    let ξ : Fin 6 → ℝ := fun j ↦ r_i / (r_i - roots j)
    let b : Fin 6 → ℝ := ![1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, -1 / 2]
    let ell : ℝ :=
      ((r_i - roots 3) * (r_i - roots 4) * (r_i - roots 5)) /
        ((r_i - roots 0) * (r_i - roots 1) * (r_i - roots 2))
    p.radialAffineTime E r_i r =
      (r_i * u / E) * Real.sqrt ell *
        Hypergeometric.lauricellaDEulerReal 1 (Fin.snoc b 0) 2
          (Fin.snoc (fun j ↦ u * ξ j) u) := by
  intro roots u ξ b ell
  obtain ⟨_, hri_pos, hu0, hsub, hdata⟩ := p.realRoots6_data hdiscA hdiscB hr hri
  have hell_pos : 0 < ell := div_pos (mul_pos (mul_pos (hsub 3) (hsub 4)) (hsub 5))
    (mul_pos (mul_pos (hsub 0) (hsub 1)) (hsub 2))
  have hcongr : (∫ z in (0 : ℝ)..u,
      Real.sqrt (p.metricA (r_i * (1 - z)) * p.lapseB (r_i * (1 - z)))) =
      Real.sqrt ell * ∫ z in (0 : ℝ)..u, z ^ ((1 : ℝ) - 1) * (1 - z) ^ ((2 : ℝ) - 1 - 1) *
        ∏ j : Fin 6, (1 - ξ j * z) ^ (-b j) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    obtain ⟨_, hfac, hAB, _⟩ := hdata z (Set.uIcc_of_le hu0 ▸ hz)
    rw [show _ = _ from hAB, Real.sqrt_mul hell_pos.le]
    dsimp only [b]; rw [← prod_fin6_rpow_eq (a := fun j ↦ 1 - ξ j * z) hfac]
    simp only [sub_self, Real.rpow_zero, show (2 : ℝ) - 1 - 1 = 0 by norm_num, mul_one, one_mul]
  have hfd := Hypergeometric.integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal_snoc
    b 2 ξ one_pos hu0
  rw [show (1 + (1 : ℝ) - 2 : ℝ) = 0 by norm_num, show (1 + (1 : ℝ) : ℝ) = 2 by norm_num,
    show u ^ (1 : ℝ) / 1 = u by simp] at hfd
  rw [p.radialAffineTime_apply, integral_eq_mul_integral_one_sub hri_pos.ne' r, hcongr, hfd]; ring

/-- Exact repaired Lauricella `F_D^{(7)}` representation for `radialCoordTime` in the real-roots
regime (`b_7 = -3` via `c = 5`, `a = 1`, and arbitrary `r_i ≥ r > max r_+ r_5`). -/
theorem radialCoordTime_eq_lauricellaDEulerReal (p : MonopoleBHParams)
    (hdiscA : 0 ≤ p.horizonCubic.discr) (hdiscB : 0 ≤ p.redshiftCubic.discr)
    {r_i r : ℝ} (hr : max p.eventHorizon p.outerRedshiftRadius < r) (hri : r ≤ r_i) :
    let roots : Fin 6 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3]
    let u : ℝ := 1 - r / r_i
    let ξ : Fin 6 → ℝ := fun j ↦ r_i / (r_i - roots j)
    let b : Fin 6 → ℝ := fun _ ↦ 1 / 2
    p.radialCoordTime r_i r =
      (r_i ^ 4 * u / (p.delta * Real.sqrt (∏ j : Fin 6, (r_i - roots j)))) *
        Hypergeometric.lauricellaDEulerReal 1 (Fin.snoc b (-3)) 2
          (Fin.snoc (fun j ↦ u * ξ j) u) := by
  intro roots u ξ b
  obtain ⟨_, hri_pos, hu0, hsub, hdata⟩ := p.realRoots6_data hdiscA hdiscB hr hri
  have hprod_ri_pos : 0 < ∏ j : Fin 6, (r_i - roots j) := Finset.prod_pos fun j _ ↦ hsub j
  have hcongr : (∫ z in (0 : ℝ)..u,
      Real.sqrt (p.metricA (r_i * (1 - z)) / p.lapseB (r_i * (1 - z)))) =
      (r_i ^ 3 / (p.delta * Real.sqrt (∏ j : Fin 6, (r_i - roots j)))) *
        ∫ z in (0 : ℝ)..u, z ^ ((1 : ℝ) - 1) * (1 - z) ^ ((5 : ℝ) - 1 - 1) *
          ∏ j : Fin 6, (1 - ξ j * z) ^ (-b j) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_; set s := r_i * (1 - z)
    obtain ⟨hs_pos, hfac, _, hdiv⟩ := hdata z (Set.uIcc_of_le hu0 ▸ hz)
    rw [show p.metricA s / p.lapseB s = s ^ 6 / (p.delta ^ 2 *
          ((∏ j : Fin 6, (r_i - roots j)) * (∏ j : Fin 6, (1 - ξ j * z)))) from hdiv,
      Real.sqrt_div (pow_nonneg hs_pos.le 6), show s ^ 6 = (s ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hs_pos.le 3), Real.sqrt_mul (sq_nonneg p.delta),
      Real.sqrt_sq p.delta_pos.le, Real.sqrt_mul hprod_ri_pos.le,
      show s ^ 3 = r_i ^ 3 * (1 - z) ^ ((5 : ℝ) - 1 - 1) by
        rw [show (5 : ℝ) - 1 - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]; dsimp only [s]; ring,
      show (∏ j : Fin 6, (1 - ξ j * z) ^ (-b j)) = (Real.sqrt (∏ j : Fin 6, (1 - ξ j * z)))⁻¹ by
        simpa [b] using prod_rpow_neg_half_eq (a := fun j ↦ 1 - ξ j * z) hfac,
      sub_self, Real.rpow_zero, one_mul]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hfd := Hypergeometric.integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal_snoc
    b 5 ξ one_pos hu0
  rw [show (1 + (1 : ℝ) - 5 : ℝ) = -3 by norm_num, show (1 + (1 : ℝ) : ℝ) = 2 by norm_num,
    show u ^ (1 : ℝ) / 1 = u by simp] at hfd
  rw [p.radialCoordTime_apply, integral_eq_mul_integral_one_sub hri_pos.ne' r, hcongr, hfd]; ring

private lemma real_cubic_eval_of_complex_factorization {P : Cubic ℝ} {r₀ : ℝ} {z : ℂ}
    (hmap : P.toPoly.map (algebraMap ℝ ℂ) =
      C (P.a : ℂ) * (X - C (r₀ : ℂ)) * (X - C z) * (X - C (star z))) (s : ℝ) :
    P.toPoly.eval s = P.a * (s - r₀) * Complex.normSq ((s : ℂ) - z) := by
  have hev := congr_arg (Polynomial.eval (s : ℂ)) hmap
  rw [Polynomial.eval_map, show (s : ℂ) = algebraMap ℝ ℂ s from rfl, Polynomial.eval₂_at_apply,
    show algebraMap ℝ ℂ = Complex.ofReal from rfl] at hev
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_assoc _ ((s : ℂ) - z),
    show (s : ℂ) - star z = (starRingEnd ℂ) ((s : ℂ) - z) by simp, Complex.mul_conj] at hev
  exact Complex.ofReal_injective (hev.trans (by push_cast; ring))

private lemma normSq_ofReal_sub_pos {r_i : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    0 < Complex.normSq ((r_i : ℂ) - z) :=
  Complex.normSq_pos.mpr (mt (fun h ↦ by simpa using congr_arg Complex.im h) (neg_ne_zero.mpr hz))

private lemma im_ofReal_div_sub_ne_zero {r_i : ℝ} (hri : r_i ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    ((r_i : ℂ) / ((r_i : ℂ) - z)).im ≠ 0 := by
  rw [Complex.div_im]; simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    zero_mul, zero_div, zero_sub]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hri (neg_ne_zero.mpr hz))
    (normSq_ofReal_sub_pos hz).ne')

private lemma normSq_rescaled_sub_eq (r_i : ℝ) (z : ℂ) (w t : ℝ) (hz : z.im ≠ 0) :
    let u := (r_i : ℂ) / ((r_i : ℂ) - z)
    Complex.normSq ((r_i * (1 - w * t) : ℝ) - z) = Complex.normSq ((r_i : ℂ) - z) *
      (1 - 2 * w * u.re * t + w ^ 2 * Complex.normSq u * t ^ 2) := by
  intro u
  have hu : ((r_i : ℂ) - z) * u = (r_i : ℂ) :=
    mul_div_cancel₀ _ (Complex.normSq_pos.mp (normSq_ofReal_sub_pos hz))
  rw [show ((r_i * (1 - w * t) : ℝ) : ℂ) - z = ((r_i : ℂ) - z) * (1 - (w : ℂ) * u * (t : ℂ)) by
    push_cast
    rw [show ((r_i : ℂ) - z) * (1 - (w : ℂ) * u * (t : ℂ)) =
        ((r_i : ℂ) - z) - (w : ℂ) * (((r_i : ℂ) - z) * u) * (t : ℂ) by ring, hu]
    ring, Complex.normSq_mul]
  congr 1; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma rescaled_lin_lt_one {r₀ r_i r : ℝ} (hr₀ : r₀ < r) (hr_pos : 0 < r)
    (hri : r ≤ r_i) : (1 - r / r_i) * (r_i / (r_i - r₀)) < 1 := by
  rw [show (1 - r / r_i) * (r_i / (r_i - r₀)) = (r_i - r) / (r_i - r₀) by
      have : 0 < r_i := hr_pos.trans_le hri; field_simp,
    div_lt_one (sub_pos.mpr (hr₀.trans_le hri))]; linarith

private lemma rescaled_cubic_eval_of_discr_neg {P : Cubic ℝ} {p : MonopoleBHParams}
    (ha : P.a = p.delta) {r₀ r_i r : ℝ} {z : ℂ}
    (hfac : P.toPoly.map (algebraMap ℝ ℂ) =
      C (p.delta : ℂ) * (X - C (r₀ : ℂ)) * (X - C z) * (X - C (star z)))
    (hr₀ : r₀ < r) (hri : r ≤ r_i) (hri_pos : 0 < r_i) (hz : z.im ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let u := 1 - r / r_i; let ξ := r_i / (r_i - r₀); let uC := (r_i : ℂ) / ((r_i : ℂ) - z)
    let f := 1 - (u * ξ) * t
    let q := 1 - 2 * u * uC.re * t + u ^ 2 * Complex.normSq uC * t ^ 2
    0 < f ∧ 0 < q ∧ P.toPoly.eval (r_i * (1 - u * t)) =
      p.delta * (r_i - r₀) * Complex.normSq ((r_i : ℂ) - z) * f * q := by
  intro u ξ uC f q; set s := r_i * (1 - u * t)
  have hr₀_sub : 0 < r_i - r₀ := sub_pos.mpr (hr₀.trans_le hri)
  have hu0 : 0 ≤ u := by simp only [u, sub_nonneg]; exact (div_le_one hri_pos).mpr hri
  have hs_ge : r ≤ s := (show r = r_i * (1 - u) by simp only [u]; field_simp; ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right hu0 ht.2]) hri_pos.le)
  have hlin : s - r₀ = (r_i - r₀) * f := by simp only [s, f, ξ, u]; field_simp [hr₀_sub.ne']; ring
  have hq := normSq_rescaled_sub_eq r_i z u t hz
  have hq_pos : 0 < q := pos_of_mul_pos_right (hq ▸ (normSq_ofReal_sub_pos hz :
    0 < Complex.normSq (((r_i * (1 - u * t) : ℝ) : ℂ) - z))) (normSq_ofReal_sub_pos hz).le
  rw [← ha] at hfac; have hev := real_cubic_eval_of_complex_factorization hfac s
  rw [ha, hlin] at hev; dsimp only [s] at hev; rw [hq] at hev
  exact ⟨pos_of_mul_pos_right (hlin ▸ sub_pos.mpr (hr₀.trans_le hs_ge)) hr₀_sub.le, hq_pos,
    by rw [hev]; ring⟩

private lemma mul5_mul5 (d a b f0 q0 c e f1 q1 : ℝ) :
    (d * a * b * f0 * q0) * (d * c * e * f1 * q1) =
      d ^ 2 * (a * b * c * e * (f0 * f1 * (q0 * q1))) := by ring

private lemma mul5_div_mul5 (d a b f0 q0 c e f1 q1 : ℝ)
    (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf0 : f0 ≠ 0) (hq0 : q0 ≠ 0) :
    (d * c * e * f1 * q1) / (d * a * b * f0 * q0) =
      (c * e / (a * b)) * (f1 / f0) * (q1 / q0) := by field_simp

private lemma discr_neg_rescaled_setup (p : MonopoleBHParams) {r_i r : ℝ}
    (hr : max p.eventHorizon p.outerRedshiftRadius < r) (hri : r ≤ r_i) {zA zB : ℂ}
    (hzA : 0 < zA.im) (hzB : 0 < zB.im)
    (hfacA : (p.horizonCubic.toPoly).map (algebraMap ℝ ℂ) =
      C (p.delta : ℂ) * (X - C (p.eventHorizon : ℂ)) * (X - C zA) * (X - C (star zA)))
    (hfacB : (p.redshiftCubic.toPoly).map (algebraMap ℝ ℂ) =
      C (p.delta : ℂ) * (X - C (p.outerRedshiftRadius : ℂ)) * (X - C zB) * (X - C (star zB))) :
    let u : ℝ := 1 - r / r_i
    let ξ : Fin 2 → ℝ := ![r_i / (r_i - p.eventHorizon), r_i / (r_i - p.outerRedshiftRadius)]
    let uC : Fin 2 → ℂ := ![(r_i : ℂ) / ((r_i : ℂ) - zA), (r_i : ℂ) / ((r_i : ℂ) - zB)]
    let ell := ((r_i - p.outerRedshiftRadius) * Complex.normSq ((r_i : ℂ) - zB)) /
      ((r_i - p.eventHorizon) * Complex.normSq ((r_i : ℂ) - zA))
    let base := (r_i - p.eventHorizon) * Complex.normSq ((r_i : ℂ) - zA) *
      (r_i - p.outerRedshiftRadius) * Complex.normSq ((r_i : ℂ) - zB)
    0 < r_i ∧ u < 1 ∧ r_i - r = r_i * u ∧ 0 < ell ∧ 0 < base ∧
      (∀ i : Fin 2, u * ξ i < 1) ∧ (∀ j : Fin 2, (uC j).im ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let s := r_i * (1 - u * t)
        let f0 := 1 - (u * ξ 0) * t; let f1 := 1 - (u * ξ 1) * t
        let q0 := 1 - 2 * u * (uC 0).re * t + u ^ 2 * Complex.normSq (uC 0) * t ^ 2
        let q1 := 1 - 2 * u * (uC 1).re * t + u ^ 2 * Complex.normSq (uC 1) * t ^ 2
        0 < s ∧ 0 < f0 ∧ 0 < f1 ∧ 0 < q0 ∧ 0 < q1 ∧
          p.metricA s * p.lapseB s = ell * (f1 / f0) * (q1 / q0) ∧
          p.metricA s / p.lapseB s = s ^ 6 / (p.delta ^ 2 * (base * (f0 * f1 * (q0 * q1)))) := by
  intro u ξ uC ell base
  have hr_pos : 0 < r := (lt_of_lt_of_le p.eventHorizon_pos (le_max_left _ _)).trans hr
  have hri_pos : 0 < r_i := hr_pos.trans_le hri
  have hA_lt_r : p.eventHorizon < r := (le_max_left _ _).trans_lt hr
  have hB_lt_r : p.outerRedshiftRadius < r := (le_max_right _ _).trans_lt hr
  have hA_sub : 0 < r_i - p.eventHorizon := sub_pos.mpr (hA_lt_r.trans_le hri)
  have hB_sub : 0 < r_i - p.outerRedshiftRadius := sub_pos.mpr (hB_lt_r.trans_le hri)
  have hnsA := normSq_ofReal_sub_pos (r_i := r_i) hzA.ne'
  have hnsB := normSq_ofReal_sub_pos (r_i := r_i) hzB.ne'
  refine ⟨hri_pos, by simp only [u]; linarith [div_pos hr_pos hri_pos],
    by simp only [u]; field_simp, div_pos (mul_pos hB_sub hnsB) (mul_pos hA_sub hnsA),
    mul_pos (mul_pos (mul_pos hA_sub hnsA) hB_sub) hnsB, fun i ↦ by
      fin_cases i; exacts [rescaled_lin_lt_one hA_lt_r hr_pos hri,
        rescaled_lin_lt_one hB_lt_r hr_pos hri], ?_, ?_⟩
  · intro j; fin_cases j
    exacts [im_ofReal_div_sub_ne_zero hri_pos.ne' hzA.ne',
      im_ofReal_div_sub_ne_zero hri_pos.ne' hzB.ne']
  · intro t ht s f0 f1 q0 q1
    have hu0 : 0 ≤ u := by simp only [u, sub_nonneg]; exact (div_le_one hri_pos).mpr hri
    have hs_ge : r ≤ s := (show r = r_i * (1 - u) by simp only [u]; field_simp; ring).trans_le
      (mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right hu0 ht.2]) hri_pos.le)
    obtain ⟨hf0, hq0, hevA⟩ :=
      rescaled_cubic_eval_of_discr_neg p.horizonCubic_a hfacA hA_lt_r hri hri_pos hzA.ne' ht
    obtain ⟨hf1, hq1, hevB⟩ :=
      rescaled_cubic_eval_of_discr_neg p.redshiftCubic_a hfacB hB_lt_r hri hri_pos hzB.ne' ht
    have hs_pos : 0 < s := hr_pos.trans_le hs_ge
    refine ⟨hs_pos, hf0, hf1, hq0, hq1, ?_, ?_⟩
    · rw [p.metricA_mul_lapseB_eq_poly_div hs_pos.ne']; dsimp only [s, ell]; rw [hevA, hevB]
      exact mul5_div_mul5 _ _ _ _ _ _ _ _ _ p.delta_ne_zero hA_sub.ne' hnsA.ne' hf0.ne' hq0.ne'
    · rw [p.metricA_div_lapseB_eq_poly_div hs_pos.ne']; dsimp only [s, base]
      rw [hevA, hevB, mul5_mul5]; rfl

private lemma discr_neg_integral_eq_lauricella {b₀ : ℂ} {bR : Fin 2 → ℝ} (b2 : Fin 2 → ℂ)
    (c : ℝ) (hb₀ : ((1 + (1 : ℝ) - c : ℝ) : ℂ) = b₀) (hb2 : (fun i ↦ (bR i : ℂ)) = b2)
    {u : ℝ} (hu : u < 1) {ξ : Fin 2 → ℝ} (hξ : ∀ i, u * ξ i < 1) {uC : Fin 2 → ℂ}
    (huC : ∀ j, (uC j).im ≠ 0) (pref : ℝ) :
    ((pref * ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - u * t) ^ (c - 1 - 1) *
        (∏ i : Fin 2, (1 - (u * ξ i) * t) ^ (-bR i)) * ∏ j : Fin 2,
          (1 - 2 * u * (uC j).re * t + u ^ 2 * Complex.normSq (uC j) * t ^ 2) ^ (-bR j) :
        ℝ) : ℂ) =
      (pref : ℂ) * Hypergeometric.lauricellaDEuler 1
        (Option.elim' b₀ (Sum.elim b2 (Sum.elim b2 b2))) 2
        (Option.elim' (u : ℂ)
          (Sum.elim (fun i ↦ ((u * ξ i : ℝ) : ℂ))
            (Sum.elim (fun j ↦ (u : ℂ) * uC j) (fun j ↦ (u : ℂ) * star (uC j))))) := by
  have hfd := Hypergeometric.integral_rescaled_incompleteEuler_quad_eq_lauricellaDEuler
    bR bR c ξ (w := u) (u := uC) one_pos hu hξ huC
  rw [hb2, hb₀, show (((1 : ℝ) : ℂ) + 1 : ℂ) = 2 by norm_num, Complex.ofReal_one, div_one,
    one_mul] at hfd
  rw [Complex.ofReal_mul, hfd]

/-- Exact repaired Lauricella `F_D^{(7)}` representation for `radialAffineTime` in the
complex-conjugate-pair regime (`horizonCubic.discr < 0` and `redshiftCubic.discr < 0`). -/
theorem radialAffineTime_eq_lauricellaDEuler_of_discr_neg (p : MonopoleBHParams)
    (hdiscA : p.horizonCubic.discr < 0) (hdiscB : p.redshiftCubic.discr < 0)
    {E r_i r : ℝ} (hr : max p.eventHorizon p.outerRedshiftRadius < r) (hri : r ≤ r_i) :
    ∃ zA zB : ℂ, 0 < zA.im ∧ 0 < zB.im ∧
      (p.horizonCubic.toPoly).map (algebraMap ℝ ℂ) =
        C (p.delta : ℂ) * (X - C (p.eventHorizon : ℂ)) * (X - C zA) * (X - C (star zA)) ∧
      (p.redshiftCubic.toPoly).map (algebraMap ℝ ℂ) =
        C (p.delta : ℂ) * (X - C (p.outerRedshiftRadius : ℂ)) *
          (X - C zB) * (X - C (star zB)) ∧
      let u : ℝ := 1 - r / r_i
      let ξ : Fin 2 → ℝ := ![r_i / (r_i - p.eventHorizon), r_i / (r_i - p.outerRedshiftRadius)]
      let uC : Fin 2 → ℂ := ![(r_i : ℂ) / ((r_i : ℂ) - zA), (r_i : ℂ) / ((r_i : ℂ) - zB)]
      let b2 : Fin 2 → ℂ := ![1 / 2, -1 / 2]
      let ell : ℝ :=
        ((r_i - p.outerRedshiftRadius) * Complex.normSq ((r_i : ℂ) - zB)) /
          ((r_i - p.eventHorizon) * Complex.normSq ((r_i : ℂ) - zA))
      ((p.radialAffineTime E r_i r : ℝ) : ℂ) =
        (((r_i * u / E) * Real.sqrt ell : ℝ) : ℂ) *
          Hypergeometric.lauricellaDEuler 1
            (Option.elim' 0 (Sum.elim b2 (Sum.elim b2 b2))) 2
            (Option.elim' (u : ℂ)
              (Sum.elim (fun i ↦ ((u * ξ i : ℝ) : ℂ))
                (Sum.elim (fun j ↦ (u : ℂ) * uC j) (fun j ↦ (u : ℂ) * star (uC j))))) := by
  obtain ⟨zA, hzA, hfacA⟩ := p.horizonCubic_toPoly_complex_factorization_of_discr_neg hdiscA
  obtain ⟨zB, hzB, hfacB⟩ := p.redshiftCubic_toPoly_complex_factorization_of_discr_neg hdiscB
  refine ⟨zA, zB, hzA, hzB, hfacA, hfacB, ?_⟩
  intro u ξ uC b2 ell; set bR : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  obtain ⟨hri_pos, hu_lt, hriu, hell_pos, _, hξ_lt, huC_im, htdata⟩ :=
    p.discr_neg_rescaled_setup hr hri hzA hzB hfacA hfacB
  set I := ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - u * t) ^ ((2 : ℝ) - 1 - 1) *
    (∏ i : Fin 2, (1 - (u * ξ i) * t) ^ (-bR i)) * ∏ j : Fin 2,
      (1 - 2 * u * (uC j).re * t + u ^ 2 * Complex.normSq (uC j) * t ^ 2) ^ (-bR j)
  have hcongr : (∫ t in (0 : ℝ)..1,
      Real.sqrt (p.metricA (r_i * (1 - u * t)) * p.lapseB (r_i * (1 - u * t)))) =
      Real.sqrt ell * I := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    obtain ⟨_, hf0, hf1, hq0, hq1, hAB, _⟩ :=
      htdata t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    dsimp only [bR]
    rw [hAB, Real.sqrt_mul (mul_nonneg hell_pos.le (div_pos hf1 hf0).le),
      Real.sqrt_mul hell_pos.le, Real.sqrt_div hf1.le, Real.sqrt_div hq1.le,
      prod_fin2_rpow_signed (a := fun i : Fin 2 ↦ 1 - (u * ξ i) * t) hf0,
      prod_fin2_rpow_signed (a := fun j : Fin 2 ↦
        1 - 2 * u * (uC j).re * t + u ^ 2 * Complex.normSq (uC j) * t ^ 2) hq0,
      sub_self, Real.rpow_zero, show (2 : ℝ) - 1 - 1 = 0 by norm_num, Real.rpow_zero,
      mul_one, one_mul]; ring
  rw [show p.radialAffineTime E r_i r = ((r_i * u / E) * Real.sqrt ell) * I by
    rw [p.radialAffineTime_apply, integral_eq_sub_mul_integral_unit hri_pos.ne' r, hcongr, hriu]
    ring]
  exact discr_neg_integral_eq_lauricella b2 2 (by norm_num)
    (by ext i; fin_cases i <;> simp [bR, b2]) hu_lt hξ_lt huC_im _

private lemma div_mul_prod4 (A B d b x y z w : ℝ) :
    A * B / (d * (b * (x * y * (z * w)))) = (A / (d * b)) * (B * (x * y)⁻¹ * (z * w)⁻¹) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact repaired Lauricella `F_D^{(7)}` representation for `radialCoordTime` in the
complex-conjugate-pair regime (`horizonCubic.discr < 0` and `redshiftCubic.discr < 0`). -/
theorem radialCoordTime_eq_lauricellaDEuler_of_discr_neg (p : MonopoleBHParams)
    (hdiscA : p.horizonCubic.discr < 0) (hdiscB : p.redshiftCubic.discr < 0)
    {r_i r : ℝ} (hr : max p.eventHorizon p.outerRedshiftRadius < r) (hri : r ≤ r_i) :
    ∃ zA zB : ℂ, 0 < zA.im ∧ 0 < zB.im ∧
      (p.horizonCubic.toPoly).map (algebraMap ℝ ℂ) =
        C (p.delta : ℂ) * (X - C (p.eventHorizon : ℂ)) * (X - C zA) * (X - C (star zA)) ∧
      (p.redshiftCubic.toPoly).map (algebraMap ℝ ℂ) =
        C (p.delta : ℂ) * (X - C (p.outerRedshiftRadius : ℂ)) *
          (X - C zB) * (X - C (star zB)) ∧
      let u : ℝ := 1 - r / r_i
      let ξ : Fin 2 → ℝ := ![r_i / (r_i - p.eventHorizon), r_i / (r_i - p.outerRedshiftRadius)]
      let uC : Fin 2 → ℂ := ![(r_i : ℂ) / ((r_i : ℂ) - zA), (r_i : ℂ) / ((r_i : ℂ) - zB)]
      let b2 : Fin 2 → ℂ := ![1 / 2, 1 / 2]
      let denom : ℝ := p.delta * Real.sqrt ((r_i - p.eventHorizon) *
        Complex.normSq ((r_i : ℂ) - zA) * (r_i - p.outerRedshiftRadius) *
          Complex.normSq ((r_i : ℂ) - zB))
      ((p.radialCoordTime r_i r : ℝ) : ℂ) =
        ((r_i ^ 4 * u / denom : ℝ) : ℂ) *
          Hypergeometric.lauricellaDEuler 1
            (Option.elim' (-3) (Sum.elim b2 (Sum.elim b2 b2))) 2
            (Option.elim' (u : ℂ)
              (Sum.elim (fun i ↦ ((u * ξ i : ℝ) : ℂ))
                (Sum.elim (fun j ↦ (u : ℂ) * uC j) (fun j ↦ (u : ℂ) * star (uC j))))) := by
  obtain ⟨zA, hzA, hfacA⟩ := p.horizonCubic_toPoly_complex_factorization_of_discr_neg hdiscA
  obtain ⟨zB, hzB, hfacB⟩ := p.redshiftCubic_toPoly_complex_factorization_of_discr_neg hdiscB
  refine ⟨zA, zB, hzA, hzB, hfacA, hfacB, ?_⟩
  intro u ξ uC b2 denom; set bR : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set base := (r_i - p.eventHorizon) * Complex.normSq ((r_i : ℂ) - zA) *
    (r_i - p.outerRedshiftRadius) * Complex.normSq ((r_i : ℂ) - zB)
  have hdenom : denom = p.delta * Real.sqrt base := rfl
  obtain ⟨hri_pos, hu_lt, hriu, _, hbase_pos, hξ_lt, huC_im, htdata⟩ :=
    p.discr_neg_rescaled_setup hr hri hzA hzB hfacA hfacB
  set I := ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - u * t) ^ ((5 : ℝ) - 1 - 1) *
    (∏ i : Fin 2, (1 - (u * ξ i) * t) ^ (-bR i)) * ∏ j : Fin 2,
      (1 - 2 * u * (uC j).re * t + u ^ 2 * Complex.normSq (uC j) * t ^ 2) ^ (-bR j)
  have hcongr : (∫ t in (0 : ℝ)..1,
      Real.sqrt (p.metricA (r_i * (1 - u * t)) / p.lapseB (r_i * (1 - u * t)))) =
      (r_i ^ 3 / denom) * I := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; set s := r_i * (1 - u * t)
    obtain ⟨hs_pos, hf0, hf1, hq0, hq1, _, hdiv⟩ :=
      htdata t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    dsimp only [bR]
    rw [hdiv, Real.sqrt_div (pow_nonneg hs_pos.le 6), show s ^ 6 = (s ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hs_pos.le 3), Real.sqrt_mul (sq_nonneg p.delta),
      Real.sqrt_sq p.delta_pos.le, Real.sqrt_mul hbase_pos.le,
      Real.sqrt_mul (mul_pos hf0 hf1).le, Real.sqrt_mul hf0.le, Real.sqrt_mul hq0.le,
      prod_fin2_rpow_pos (a := fun i : Fin 2 ↦ 1 - (u * ξ i) * t) hf0 hf1,
      prod_fin2_rpow_pos (a := fun j : Fin 2 ↦
        1 - 2 * u * (uC j).re * t + u ^ 2 * Complex.normSq (uC j) * t ^ 2) hq0 hq1,
      show s ^ 3 = r_i ^ 3 * (1 - u * t) ^ ((5 : ℝ) - 1 - 1) by
        rw [show (5 : ℝ) - 1 - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]; dsimp only [s]; ring,
      sub_self, Real.rpow_zero, one_mul, hdenom]
    exact div_mul_prod4 _ _ _ _ _ _ _ _
  rw [show p.radialCoordTime r_i r = (r_i ^ 4 * u / denom) * I by
    rw [p.radialCoordTime_apply, integral_eq_sub_mul_integral_unit hri_pos.ne' r, hcongr, hriu]
    ring]
  exact discr_neg_integral_eq_lauricella b2 5 (by norm_num)
    (by ext i; fin_cases i <;> simp [bR, b2]) hu_lt hξ_lt huC_im _

private def optionFin5EquivFin6 : Option (Fin 5) ≃ Fin 6 where
  toFun := Option.elim' (Fin.last 5) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv x := by cases x with | none => rfl | some j => fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma lauricellaDEulerReal_optionFin5_eq_snoc (a : ℝ) (b : Fin 5 → ℝ) (b₀ c : ℝ)
    (z : Fin 5 → ℝ) (z₀ : ℝ) :
    Hypergeometric.lauricellaDEulerReal a (Option.elim' b₀ b) c (Option.elim' z₀ z) =
      Hypergeometric.lauricellaDEulerReal a (Fin.snoc b b₀) c (Fin.snoc z z₀) := by
  have hcomp (f : Fin 5 → ℝ) (x₀ : ℝ) :
      Fin.snoc f x₀ ∘ optionFin5EquivFin6 = Option.elim' x₀ f := by
    ext y; cases y with | none => rfl | some j => fin_cases j <;> rfl
  rw [← hcomp b b₀, ← hcomp z z₀]
  exact Hypergeometric.lauricellaDEulerReal_comp_equiv optionFin5EquivFin6 _ _ _ _

private lemma prod_fin5_rpow_eq {a : Fin 5 → ℝ} (ha : ∀ j, 0 < a j) :
    (∏ j : Fin 5, a j ^ (-(![1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 5 → ℝ) j)) =
      Real.sqrt ((a 3 * a 4) / (a 0 * a 1 * a 2)) := by
  rw [Fin.prod_univ_five]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [rpow_neg_half_eq_inv_sqrt (ha 0), rpow_neg_half_eq_inv_sqrt (ha 1),
    rpow_neg_half_eq_inv_sqrt (ha 2), rpow_neg_neg_half_eq_sqrt, rpow_neg_neg_half_eq_sqrt,
    Real.sqrt_div (mul_nonneg (ha 3).le (ha 4).le), Real.sqrt_mul (ha 3).le,
    Real.sqrt_mul (mul_nonneg (ha 0).le (ha 1).le), Real.sqrt_mul (ha 0).le]; ring

private lemma outerRedshift_rescaled_data (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) {r : ℝ} (hr : p.outerRedshiftRadius < r) :
    let r5 := p.outerRedshiftRadius; let u := 1 - r / r5
    let roots5 : Fin 5 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2]
    let c5 : Fin 5 → ℝ := fun j ↦ r5 / (r5 - roots5 j)
    let ellA := r5 * ((r5 - roots5 3) * (r5 - roots5 4)) /
      ((r5 - roots5 0) * (r5 - roots5 1) * (r5 - roots5 2))
    0 < r5 ∧ 0 < -u ∧ r - r5 = r5 * (-u) ∧ (∀ j : Fin 5, 0 < r5 - roots5 j) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, let s := r5 * (1 - u * t)
        0 < s ∧ (∀ j : Fin 5, 0 < 1 - (u * c5 j) * t) ∧
          p.metricA s * p.lapseB s = (ellA * (-u)) * t *
            (((1 - (u * c5 3) * t) * (1 - (u * c5 4) * t)) /
              ((1 - (u * c5 0) * t) * (1 - (u * c5 1) * t) * (1 - (u * c5 2) * t))) ∧
          p.metricA s / p.lapseB s = s ^ 6 / (p.delta ^ 2 *
            (((∏ j : Fin 5, (r5 - roots5 j)) * (r5 * (-u))) *
              (t * ∏ j : Fin 5, (1 - (u * c5 j) * t)))) := by
  intro r5 u roots5 c5 ellA
  have hdiscA := (p.horizonCubic_discr_pos_of_coupling_neg hΔ hα).le
  have hdiscB := (p.redshiftCubic_discr_pos_of_coupling_neg hΔ hα).le
  have hordA := p.horizonCubic_roots_ordered_of_coupling_neg hΔ hα
  have hordB := p.redshiftCubic_roots_ordered_of_coupling_neg hΔ hα
  have hA3 : p.horizonCubic.realRoot3 < r5 := (p.eventHorizon_of_discr_nonneg hdiscA).symm ▸
    p.eventHorizon_lt_outerRedshiftRadius_of_coupling_neg hΔ hα
  have hB3 : p.redshiftCubic.realRoot3 = r5 := (p.outerRedshiftRadius_of_discr_nonneg hdiscB).symm
  have hroot_lt : ∀ j : Fin 5, roots5 j < r5 := fun j ↦ by
    fin_cases j <;> dsimp only [roots5] <;> [
      exact (hordA.1.trans hordA.2.1).trans (hordA.2.2.trans hA3);
      exact hordA.2.2.trans hA3; exact hA3;
      exact (hordB.1.trans hordB.2.1).trans (hordB.2.2.trans_eq hB3);
      exact hordB.2.2.trans_eq hB3]
  have hr5_pos : 0 < r5 := p.outerRedshiftRadius_pos
  have hsub : ∀ j : Fin 5, 0 < r5 - roots5 j := fun j ↦ sub_pos.mpr (hroot_lt j)
  refine ⟨hr5_pos, by simp only [u, neg_sub, sub_pos]; exact (one_lt_div hr5_pos).mpr hr,
    by simp only [u]; field_simp; ring, hsub, fun t ht ↦ ?_⟩; intro s
  have hs_eq : s = r5 + (r - r5) * t := by simp only [s, u]; field_simp; ring
  have hs_ge : r5 ≤ s := by rw [hs_eq]; linarith [mul_nonneg (sub_pos.mpr hr).le ht.1]
  have hs_pos : 0 < s := hr5_pos.trans_le hs_ge
  have hs_sub5 : s - r5 = r5 * (-u) * t := by
    rw [hs_eq, show r - r5 = r5 * (-u) by simp only [u]; field_simp; ring]; ring
  have hlin : ∀ j : Fin 5, s - roots5 j = (r5 - roots5 j) * (1 - (u * c5 j) * t) := fun j ↦ by
    simp only [s, c5]; have hne := (hsub j).ne'; field_simp; ring
  have hfac : ∀ j : Fin 5, 0 < 1 - (u * c5 j) * t := fun j ↦
    pos_of_mul_pos_right (hlin j ▸ sub_pos.mpr ((hroot_lt j).trans_le hs_ge)) (hsub j).le
  have hPA : p.horizonCubic.toPoly.eval s =
      p.delta * (s - roots5 0) * (s - roots5 1) * (s - roots5 2) := by
    rw [p.horizonCubic_toPoly_eq_mul_realRoots hdiscA]
    simp only [eval_mul, eval_sub, eval_X, eval_C]; rfl
  have hPB : p.redshiftCubic.toPoly.eval s =
      p.delta * (s - roots5 3) * (s - roots5 4) * (s - r5) := by
    rw [p.redshiftCubic_toPoly_eq_mul_realRoots hdiscB]
    simp only [eval_mul, eval_sub, eval_X, eval_C, hB3]; rfl
  refine ⟨hs_pos, hfac, ?_, ?_⟩
  · dsimp only [ellA]
    have hfac' : ∀ j : Fin 5, 1 - u * t * c5 j ≠ 0 := fun j ↦ by linarith [hfac j]
    rw [p.metricA_mul_lapseB_eq_poly_div hs_pos.ne', hPA, hPB, hs_sub5, hlin 0, hlin 1, hlin 2,
      hlin 3, hlin 4]
    field_simp [p.delta_ne_zero, (hsub 0).ne', (hsub 1).ne', (hsub 2).ne', (hsub 3).ne',
      (hsub 4).ne', (hfac 0).ne', (hfac 1).ne', (hfac 2).ne', hfac' 0, hfac' 1, hfac' 2]
    simp only [mul_assoc, mul_div_cancel_left₀ _ p.delta_ne_zero]
  · have hprod_eq : (∏ j : Fin 5, (s - roots5 j)) =
        (∏ j : Fin 5, (r5 - roots5 j)) * (∏ j : Fin 5, (1 - (u * c5 j) * t)) :=
      (Finset.prod_congr rfl fun j _ ↦ hlin j).trans Finset.prod_mul_distrib
    rw [p.metricA_div_lapseB_eq_poly_div hs_pos.ne', hPA, hPB,
      show (p.delta * (s - roots5 0) * (s - roots5 1) * (s - roots5 2)) *
        (p.delta * (s - roots5 3) * (s - roots5 4) * (s - r5)) =
        p.delta ^ 2 * ((∏ j : Fin 5, (s - roots5 j)) * (s - r5)) by
          rw [Fin.prod_univ_five]; ring,
      hprod_eq, hs_sub5]; ring

/-- Six-parameter Lauricella `F_D^{(6)}` reduction of outgoing affine parameter from `r_5`
to `r > r_5` when `coupling < 0` and `0 < deficit` (`a = 3/2`, `c = 5/2`). -/
theorem radialAffineTime_outerRedshift_eq_lauricellaDEulerReal (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.coupling < 0) {E r : ℝ} (hr : p.outerRedshiftRadius < r) :
    let r5 := p.outerRedshiftRadius
    let u := 1 - r / r5
    let roots5 : Fin 5 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2]
    let c5 : Fin 5 → ℝ := fun j ↦ r5 / (r5 - roots5 j)
    let ell5 : ℝ := r5 * ((r5 - roots5 3) * (r5 - roots5 4)) /
      ((r5 - roots5 0) * (r5 - roots5 1) * (r5 - roots5 2));
    -p.radialAffineTime E r5 r =
      (2 * r5 * Real.sqrt (ell5 * (-u) ^ 3) / (3 * E)) *
        Hypergeometric.lauricellaDEulerReal (3 / 2)
          (Fin.snoc ![1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2] 0) (5 / 2)
          (Fin.snoc (fun j ↦ u * c5 j) u) := by
  intro r5 u roots5 c5 ell5; set b5 : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2]
  obtain ⟨hr5_pos, hneg_u_pos, hr_sub_r5, hr5_sub_pos, hdata⟩ :=
    p.outerRedshift_rescaled_data hΔ hα hr
  have hell5_pos : 0 < ell5 :=
    div_pos (mul_pos hr5_pos (mul_pos (hr5_sub_pos 3) (hr5_sub_pos 4)))
      (mul_pos (mul_pos (hr5_sub_pos 0) (hr5_sub_pos 1)) (hr5_sub_pos 2))
  have hcongr : (∫ t in (0 : ℝ)..1,
      Real.sqrt (p.metricA (r5 * (1 - u * t)) * p.lapseB (r5 * (1 - u * t)))) =
      Real.sqrt (ell5 * (-u)) * ∫ t in (0 : ℝ)..1, t ^ ((3 / 2 : ℝ) - 1) *
        (1 - u * t) ^ ((5 / 2 : ℝ) - 3 / 2 - 1) *
          ∏ j : Fin 5, (1 - (u * c5 j) * t) ^ (-b5 j) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht; obtain ⟨_, hfac, hAB, _⟩ := hdata t ht
    rw [show p.metricA (r5 * (1 - u * t)) * p.lapseB (r5 * (1 - u * t)) = _ from hAB,
      Real.sqrt_mul (mul_nonneg (mul_nonneg hell5_pos.le hneg_u_pos.le) ht.1),
      Real.sqrt_mul (mul_nonneg hell5_pos.le hneg_u_pos.le)]
    dsimp only [b5]
    rw [← prod_fin5_rpow_eq (a := fun j ↦ 1 - (u * c5 j) * t) hfac,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (5 / 2 : ℝ) - 3 / 2 - 1 = 0 by norm_num, Real.rpow_zero, mul_one]; ring
  have hfd := Hypergeometric.integral_rescaled_incompleteEulerReal_eq_lauricellaDEulerReal
    b5 (5 / 2) u c5 (by norm_num : (0 : ℝ) < 3 / 2)
  rw [show (1 + (3 / 2 : ℝ) - 5 / 2 : ℝ) = 0 by norm_num,
    show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, lauricellaDEulerReal_optionFin5_eq_snoc] at hfd
  have hrt : Real.sqrt (ell5 * (-u) ^ 3) = (-u) * Real.sqrt (ell5 * (-u)) := by
    rw [show ell5 * (-u) ^ 3 = (-u) ^ 2 * (ell5 * (-u)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hneg_u_pos.le]
  rw [show -p.radialAffineTime E r5 r = (1 / E) * ((r - r5) * ∫ t in (0 : ℝ)..1,
      Real.sqrt (p.metricA (r5 * (1 - u * t)) * p.lapseB (r5 * (1 - u * t)))) by
    rw [p.radialAffineTime_apply, integral_eq_sub_mul_integral_unit hr5_pos.ne' r]; ring,
    hcongr, hfd, hr_sub_r5, hrt]; ring

private lemma div_mul_prod3 (A B d b x y : ℝ) :
    A * B / (d * (b * (x * y))) = (A / (d * b)) * (x⁻¹ * B * y⁻¹) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma outerRedshift_coord_pref (r5 d l s L : ℝ)
    (hr5 : r5 ≠ 0) (hd : d ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    r5 * (s * s) * (r5 ^ 3 / (d * (r5 ^ 3 * (l * s))) * (1 / (1 / 2) * L)) =
      2 * r5 / d * (s / l) * L := by field_simp

/-- Six-parameter Lauricella `F_D^{(6)}` reduction of outgoing coordinate time from `r_5`
to `r > r_5` when `coupling < 0` and `0 < deficit` (`a = 1/2`, `c = 9/2`, `1 + a - c = -3`). -/
theorem radialCoordTime_outerRedshift_eq_lauricellaDEulerReal (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.coupling < 0) {r : ℝ} (hr : p.outerRedshiftRadius < r) :
    let r5 := p.outerRedshiftRadius
    let u := 1 - r / r5
    let roots5 : Fin 5 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2]
    let c5 : Fin 5 → ℝ := fun j ↦ r5 / (r5 - roots5 j)
    let ell5 : ℝ := (∏ j : Fin 5, (r5 - roots5 j)) / r5 ^ 5;
    -p.radialCoordTime r5 r =
      (2 * r5 / p.delta * Real.sqrt (-u / ell5)) *
        Hypergeometric.lauricellaDEulerReal (1 / 2) (Fin.snoc (fun _ : Fin 5 ↦ 1 / 2) (-3))
          (3 / 2) (Fin.snoc (fun j ↦ u * c5 j) u) := by
  intro r5 u roots5 c5 ell5; set b5 : Fin 5 → ℝ := fun _ ↦ 1 / 2
  obtain ⟨hr5_pos, hneg_u_pos, hr_sub_r5, hr5_sub_pos, hdata⟩ :=
    p.outerRedshift_rescaled_data hΔ hα hr
  have hell5_pos : 0 < ell5 :=
    div_pos (Finset.prod_pos fun j _ ↦ hr5_sub_pos j) (pow_pos hr5_pos 5)
  have hprod_ell5 : (∏ j : Fin 5, (r5 - roots5 j)) = r5 ^ 5 * ell5 := by
    dsimp only [ell5]; rw [mul_div_cancel₀ _ (pow_ne_zero 5 hr5_pos.ne')]
  have hcongr : (∫ t in (0 : ℝ)..1,
      Real.sqrt (p.metricA (r5 * (1 - u * t)) / p.lapseB (r5 * (1 - u * t)))) =
      (r5 ^ 3 / (p.delta * Real.sqrt (r5 ^ 5 * ell5 * (r5 * (-u))))) * ∫ t in (0 : ℝ)..1,
        t ^ ((1 / 2 : ℝ) - 1) * (1 - u * t) ^ ((9 / 2 : ℝ) - 1 / 2 - 1) *
          ∏ j : Fin 5, (1 - (u * c5 j) * t) ^ (-b5 j) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht; set s := r5 * (1 - u * t)
    obtain ⟨hs_pos, hfac, _, hdiv⟩ := hdata t ht
    have hbase_pos : 0 < r5 ^ 5 * ell5 * (r5 * (-u)) :=
      mul_pos (mul_pos (pow_pos hr5_pos 5) hell5_pos) (mul_pos hr5_pos hneg_u_pos)
    rw [show p.metricA s / p.lapseB s = _ from hdiv,
      hprod_ell5, Real.sqrt_div (pow_nonneg hs_pos.le 6), show s ^ 6 = (s ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hs_pos.le 3), Real.sqrt_mul (sq_nonneg p.delta),
      Real.sqrt_sq p.delta_pos.le, Real.sqrt_mul hbase_pos.le, Real.sqrt_mul ht.1,
      show s ^ 3 = r5 ^ 3 * (1 - u * t) ^ ((9 / 2 : ℝ) - 1 / 2 - 1) by
        rw [show (9 / 2 : ℝ) - 1 / 2 - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
        dsimp only [s]; ring,
      show (∏ j : Fin 5, (1 - (u * c5 j) * t) ^ (-b5 j)) =
          (Real.sqrt (∏ j : Fin 5, (1 - (u * c5 j) * t)))⁻¹ by
        simpa [b5] using prod_rpow_neg_half_eq (a := fun j ↦ 1 - (u * c5 j) * t) hfac,
      show t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.1,
          Real.sqrt_eq_rpow] ]
    exact div_mul_prod3 _ _ _ _ _ _
  have hfd := Hypergeometric.integral_rescaled_incompleteEulerReal_eq_lauricellaDEulerReal
    b5 (9 / 2) u c5 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 + (1 / 2 : ℝ) - 9 / 2 : ℝ) = -3 by norm_num,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, lauricellaDEulerReal_optionFin5_eq_snoc] at hfd
  have hrt1 : Real.sqrt (r5 ^ 5 * ell5 * (r5 * (-u))) =
      r5 ^ 3 * (Real.sqrt ell5 * Real.sqrt (-u)) := by
    rw [show r5 ^ 5 * ell5 * (r5 * (-u)) = (r5 ^ 3) ^ 2 * (ell5 * (-u)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr5_pos.le 3),
      Real.sqrt_mul hell5_pos.le]
  rw [show -p.radialCoordTime r5 r = (r - r5) * ∫ t in (0 : ℝ)..1,
      Real.sqrt (p.metricA (r5 * (1 - u * t)) / p.lapseB (r5 * (1 - u * t))) by
    rw [p.radialCoordTime_apply, integral_eq_sub_mul_integral_unit hr5_pos.ne' r]; ring,
    hcongr, hfd, show r - r5 = r5 * (Real.sqrt (-u) * Real.sqrt (-u)) by
      rw [hr_sub_r5, Real.mul_self_sqrt hneg_u_pos.le], hrt1, Real.sqrt_div hneg_u_pos.le]
  exact outerRedshift_coord_pref r5 p.delta (Real.sqrt ell5) (Real.sqrt (-u)) _
    hr5_pos.ne' p.delta_ne_zero (Real.sqrt_pos.mpr hell5_pos).ne'
    (Real.sqrt_pos.mpr hneg_u_pos).ne'

/-! ### 3. Horizon Asymptotic Dichotomy and Non-Vacuity Check -/

private lemma sqrt_mul_inv_eq_rpow {C x : ℝ} (hC : 0 ≤ C) (hx : 0 < x) :
    Real.sqrt (C * x⁻¹) = Real.sqrt C * x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_mul hC, Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx.le]

private lemma intervalIntegrable_of_le_sub_rpow_neg_half {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Ioc a b))
    (hle : ∀ s ∈ Set.Ioc a b, 0 ≤ f s ∧ f s ≤ C * (s - a) ^ (-(1 / 2 : ℝ))) :
    IntervalIntegrable f volume a b := by
  have hsub : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (-(1 / 2 : ℝ))) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)) :
      IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 (b - a)).comp_sub_right
      a (by simp)
  rw [← Set.uIoc_of_le hab] at hf hle
  exact (hsub.const_mul C).mono_fun' (hf.aestronglyMeasurable measurableSet_uIoc)
    (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hle s hs).1]; exact (hle s hs).2)

private lemma cubic_deriv_pos_of_discr_neg (p : MonopoleBHParams) {P : Cubic ℝ} {r₀ : ℝ}
    (hfac : ∃ z : ℂ, 0 < z.im ∧ P.toPoly.map (algebraMap ℝ ℂ) =
      C (p.delta : ℂ) * (X - C (r₀ : ℂ)) * (X - C z) * (X - C (star z))) :
    0 < P.toPoly.derivative.eval r₀ := by
  obtain ⟨z, hz, hmap⟩ := hfac
  let Q : ℂ[X] := C (p.delta : ℂ) * (X - C z) * (X - C (star z))
  have hder := congr_arg (Polynomial.eval (r₀ : ℂ) ∘ Polynomial.derivative)
    (show P.toPoly.map (algebraMap ℝ ℂ) = Q * (X - C (r₀ : ℂ)) by rw [hmap]; dsimp [Q]; ring)
  simp only [Function.comp_apply, Polynomial.derivative_map, derivative_mul, derivative_sub,
    derivative_X, derivative_C, sub_zero, mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, mul_zero, zero_add] at hder
  rw [show (P.toPoly.derivative.map (algebraMap ℝ ℂ)).eval (r₀ : ℂ) =
      ((P.toPoly.derivative.eval r₀ : ℝ) : ℂ) by
    rw [Polynomial.eval_map, show (r₀ : ℂ) = algebraMap ℝ ℂ r₀ from rfl,
      Polynomial.eval₂_at_apply]; rfl,
    show Q.eval (r₀ : ℂ) = ((p.delta * Complex.normSq ((r₀ : ℂ) - z) : ℝ) : ℂ) by
      simp only [Q, eval_mul, eval_C, eval_sub, eval_X, mul_assoc,
        show (r₀ : ℂ) - star z = (starRingEnd ℂ) ((r₀ : ℂ) - z) by simp, Complex.mul_conj]
      push_cast; rfl] at hder
  rw [Complex.ofReal_injective hder]; exact mul_pos p.delta_pos (normSq_ofReal_sub_pos hz.ne')

private lemma redshiftCubic_deriv_pos_of_discr_pos (p : MonopoleBHParams)
    (hdisc : 0 < p.redshiftCubic.discr) :
    0 < p.redshiftCubic.toPoly.derivative.eval p.outerRedshiftRadius := by
  have ha : 0 < p.redshiftCubic.a := p.redshiftCubic_a ▸ p.delta_pos
  have hr3 := p.outerRedshiftRadius_of_discr_nonneg hdisc.le
  have hder := congr_arg (Polynomial.eval p.outerRedshiftRadius ∘ Polynomial.derivative)
    (p.redshiftCubic_toPoly_eq_mul_realRoots hdisc.le)
  simp only [Function.comp_apply, derivative_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C, hr3, sub_self, mul_zero,
    zero_add] at hder
  rw [hr3, hder]; exact mul_pos (mul_pos p.delta_pos
    (sub_pos.mpr (Cubic.realRoot1_lt_realRoot3_of_discr_pos ha hdisc)))
    (sub_pos.mpr (Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc))

private lemma exists_pos_le_rationalCubic_of_deriv_pos (p : MonopoleBHParams) {P : Cubic ℝ}
    {f : ℝ → ℝ} (ha : P.a = p.delta) {r₀ r_i : ℝ} (hr₀ : 0 < r₀) (hri : r₀ ≤ r_i)
    (hnonneg : 0 ≤ P.discr → P.realRoot3 = r₀ ∧
      P.toPoly = C p.delta * (X - C P.realRoot1) * (X - C P.realRoot2) * (X - C P.realRoot3))
    (hneg : P.discr < 0 → ∃ z : ℂ, 0 < z.im ∧ P.toPoly.map (algebraMap ℝ ℂ) =
      C (p.delta : ℂ) * (X - C (r₀ : ℂ)) * (X - C z) * (X - C (star z)))
    (heval : ∀ s : ℝ, s ≠ 0 → P.toPoly.eval s = s ^ 3 * f s)
    (hderiv : 0 < P.toPoly.derivative.eval r₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Set.Ioc r₀ r_i, c * (s - r₀) ≤ f s := by
  have hpoly : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s : ℝ, r₀ ≤ s → c₀ * (s - r₀) ≤ P.toPoly.eval s := by
    by_cases hdisc : 0 ≤ P.discr
    · obtain ⟨hr3, hfac⟩ := hnonneg hdisc
      have hle := cubic_realRoots_le_realRoot3 (ha ▸ p.delta_pos) hdisc; rw [hr3] at hle hfac
      rw [show P.toPoly.derivative.eval r₀ = p.delta * (r₀ - P.realRoot1) * (r₀ - P.realRoot2) by
        rw [hfac, derivative_mul, derivative_sub, derivative_X, derivative_C]; simp] at hderiv
      refine ⟨p.delta * (r₀ - P.realRoot1) * (r₀ - P.realRoot2), hderiv, fun s hs ↦ ?_⟩
      rw [show P.toPoly.eval s = p.delta * (s - P.realRoot1) * (s - P.realRoot2) * (s - r₀) by
        simpa only [eval_mul, eval_sub, eval_X, eval_C] using congr_arg (Polynomial.eval s) hfac]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith)
        p.delta_pos.le) (by linarith) (sub_nonneg.mpr hle.2)
        (mul_nonneg p.delta_pos.le (sub_nonneg.mpr (hle.1.trans hs)))) (sub_nonneg.mpr hs)
    · push Not at hdisc; obtain ⟨z, hz, hmap⟩ := hneg hdisc; rw [← ha] at hmap
      refine ⟨p.delta * z.im ^ 2, mul_pos p.delta_pos (sq_pos_of_pos hz), fun s hs ↦ ?_⟩
      have hns : z.im ^ 2 ≤ Complex.normSq ((s : ℂ) - z) := by
        rw [Complex.normSq_apply]; simp [← sq]; nlinarith [sq_nonneg (s - z.re)]
      rw [real_cubic_eval_of_complex_factorization hmap s, ha]
      exact (mul_le_mul_of_nonneg_left hns
        (mul_nonneg p.delta_pos.le (sub_nonneg.mpr hs))).trans_eq' (by ring)
  obtain ⟨c₀, hc₀, hpoly⟩ := hpoly
  refine ⟨c₀ / r_i ^ 3, div_pos hc₀ (pow_pos (hr₀.trans_le hri) 3), fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hr₀.trans hs.1
  have h1 := (div_le_div_of_nonneg_left (mul_nonneg hc₀.le (sub_nonneg.mpr hs.1.le))
    (pow_pos hs_pos 3) (pow_le_pow_left₀ hs_pos.le hs.2 3)).trans
    (div_le_div_of_nonneg_right (hpoly s hs.1.le) (pow_pos hs_pos 3).le)
  rw [heval s hs_pos.ne', mul_div_cancel_left₀ _ (pow_ne_zero 3 hs_pos.ne')] at h1
  linarith [show (c₀ / r_i ^ 3) * (s - r₀) = c₀ * (s - r₀) / r_i ^ 3 by ring]

private lemma exists_pos_le_invMetricA_of_deriv_pos (p : MonopoleBHParams)
    (hderiv : 0 < p.horizonCubic.toPoly.derivative.eval p.eventHorizon) {r_i : ℝ}
    (hri : p.eventHorizon ≤ r_i) :
    ∃ c : ℝ, 0 < c ∧
      ∀ s ∈ Set.Ioc p.eventHorizon r_i, c * (s - p.eventHorizon) ≤ p.invMetricA s :=
  p.exists_pos_le_rationalCubic_of_deriv_pos p.horizonCubic_a p.eventHorizon_pos hri
    (fun h ↦ ⟨(p.eventHorizon_of_discr_nonneg h).symm, p.horizonCubic_toPoly_eq_mul_realRoots h⟩)
    p.horizonCubic_toPoly_complex_factorization_of_discr_neg
    (fun _ hs ↦ p.horizonCubic_toPoly_eval hs) hderiv

private lemma exists_pos_le_lapseB_of_deriv_pos (p : MonopoleBHParams)
    (hderiv : 0 < p.redshiftCubic.toPoly.derivative.eval p.outerRedshiftRadius) {r_i : ℝ}
    (hri : p.outerRedshiftRadius ≤ r_i) :
    ∃ c : ℝ, 0 < c ∧
      ∀ s ∈ Set.Ioc p.outerRedshiftRadius r_i, c * (s - p.outerRedshiftRadius) ≤ p.lapseB s :=
  p.exists_pos_le_rationalCubic_of_deriv_pos p.redshiftCubic_a p.outerRedshiftRadius_pos hri
    (fun h ↦ ⟨(p.outerRedshiftRadius_of_discr_nonneg h).symm,
      p.redshiftCubic_toPoly_eq_mul_realRoots h⟩)
    p.redshiftCubic_toPoly_complex_factorization_of_discr_neg
    (fun _ hs ↦ p.redshiftCubic_toPoly_eval hs) hderiv

private lemma invMetricA_eq_lapseB_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) {s : ℝ} (hs : s ≠ 0) : p.invMetricA s = p.lapseB s := by
  have hev := congr_arg (Polynomial.eval s)
    ((p.horizonCubic_toPoly_of_coupling_mul_deficit_zero h0).trans
      (p.redshiftCubic_toPoly_of_coupling_mul_deficit_zero h0).symm)
  rw [p.horizonCubic_toPoly_eval hs, p.redshiftCubic_toPoly_eval hs] at hev
  exact mul_left_cancel₀ (pow_ne_zero 3 hs) hev

private lemma eq_alphaStar_or_coupling_mul_deficit_zero_of_eventHorizon_eq (p : MonopoleBHParams)
    (heq : p.eventHorizon = p.outerRedshiftRadius) :
    p.coupling * p.deficit = 0 ∨
      (p.coupling = p.alphaStar ∧ p.eventHorizon = p.schwarzschildRadius) := by
  have hdiff := p.redshiftCubic_eval_sub_horizonCubic_eval p.eventHorizon
  rw [p.horizonCubic_eval_eventHorizon, sub_zero, heq,
    p.redshiftCubic_eval_outerRedshiftRadius, ← heq] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with h6 | hrs
  · exact Or.inl (by linarith)
  · have hr_eq : p.eventHorizon = p.schwarzschildRadius := sub_eq_zero.mp hrs
    by_cases h0 : p.coupling * p.deficit = 0
    · exact Or.inl h0
    · have h5 := p.horizonCubic_eval_schwarzschildRadius
      rw [← hr_eq, p.horizonCubic_eval_eventHorizon] at h5
      rcases mul_eq_zero.mp h5.symm with hpos | hα
      · exact absurd (hr_eq ▸ hpos) (mul_ne_zero (mul_ne_zero (by norm_num)
          fun h ↦ h0 (by rw [h, mul_zero])) p.schwarzschildRadius_ne_zero)
      · exact Or.inr ⟨sub_eq_zero.mp hα, hr_eq⟩

private def alphaStarQ (p : MonopoleBHParams) (c s : ℝ) : ℝ :=
  p.delta * s ^ 2 - p.schwarzschildRadius * p.deficit * s +
    c * p.schwarzschildRadius ^ 2 * p.deficit

private lemma continuous_alphaStarQ (p : MonopoleBHParams) (c : ℝ) :
    Continuous (p.alphaStarQ c) :=
  show Continuous fun s ↦ p.delta * s ^ 2 - p.schwarzschildRadius * p.deficit * s +
    c * p.schwarzschildRadius ^ 2 * p.deficit from by fun_prop

private lemma alphaStar_quadratic_factors (p : MonopoleBHParams) (hα : p.coupling = p.alphaStar)
    (s : ℝ) :
    p.horizonCubic.toPoly.eval s = (s - p.schwarzschildRadius) * p.alphaStarQ (9 / 5) s ∧
      p.redshiftCubic.toPoly.eval s = (s - p.schwarzschildRadius) * p.alphaStarQ 3 s ∧
      p.alphaStarQ 3 s =
        p.alphaStarQ (9 / 5) s + (6 / 5) * p.schwarzschildRadius ^ 2 * p.deficit := by
  have h1 : p.coupling = p.schwarzschildRadius ^ 2 / 5 := by
    rw [hα, p.alphaStar_apply, p.schwarzschildRadius_apply]; ring
  rw [alphaStarQ, alphaStarQ, Cubic.eval_toPoly, Cubic.eval_toPoly, horizonCubic_a,
    horizonCubic_b, horizonCubic_c, horizonCubic_d, redshiftCubic_a, redshiftCubic_b,
    redshiftCubic_c, redshiftCubic_d, h1]
  have hδ : p.delta + p.deficit = 1 := by rw [p.delta_apply]; ring
  refine ⟨?_, ?_, by ring⟩ <;> linear_combination (s ^ 2 * p.schwarzschildRadius) * hδ

private lemma alphaStar_Q_pos (p : MonopoleBHParams) (hα : p.coupling = p.alphaStar)
    (heq : p.eventHorizon = p.schwarzschildRadius) {s : ℝ} (hs : p.schwarzschildRadius ≤ s) :
    0 < p.alphaStarQ (9 / 5) s ∧ 0 < p.alphaStarQ 3 s := by
  obtain ⟨hPA, _, hQB_eq⟩ := p.alphaStar_quadratic_factors hα s
  have hQA : 0 < p.alphaStarQ (9 / 5) s := by
    rcases hs.eq_or_lt with rfl | hgt
    · rw [show p.alphaStarQ (9 / 5) p.schwarzschildRadius = p.schwarzschildRadius ^ 2 *
          (1 - p.deficit / 5) by rw [alphaStarQ, p.delta_apply]; ring]
      exact mul_pos (sq_pos_of_pos p.schwarzschildRadius_pos) (by linarith [p.deficit_lt_one])
    · have hpoly : 0 < p.horizonCubic.toPoly.eval s := by
        rw [p.horizonCubic_toPoly_eval (p.schwarzschildRadius_pos.trans hgt).ne']
        exact mul_pos (pow_pos (p.schwarzschildRadius_pos.trans hgt) 3)
          (p.invMetricA_pos_of_gt_eventHorizon (heq ▸ hgt))
      exact pos_of_mul_pos_right (hPA ▸ hpoly) (sub_pos.mpr hgt).le
  have := p.deficit_nonneg; exact ⟨hQA, by rw [hQB_eq]; positivity⟩

private lemma intervalIntegrable_sqrt_metricA_mul_lapseB_of_eq (p : MonopoleBHParams)
    (heq : p.eventHorizon = p.outerRedshiftRadius) {r_i : ℝ} (hri : p.eventHorizon ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r * p.lapseB r))
      volume p.eventHorizon r_i := by
  rcases eq_or_lt_of_le hri with rfl | _
  · exact IntervalIntegrable.refl
  · rcases p.eq_alphaStar_or_coupling_mul_deficit_zero_of_eventHorizon_eq heq with h0 | ⟨hα, hrs⟩
    · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ))
          (Set.uIcc p.eventHorizon r_i)).intervalIntegrable.congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
      rw [Set.uIoc_of_le hri] at hs; dsimp only
      rw [p.metricA_apply, p.invMetricA_eq_lapseB_of_coupling_mul_deficit_zero h0
        (p.eventHorizon_pos.trans hs.1).ne',
        inv_mul_cancel₀ (p.lapseB_pos_of_gt_outerRedshiftRadius (heq ▸ hs.1)).ne', Real.sqrt_one]
    · refine ((Set.uIcc_of_le hri ▸ ((p.continuous_alphaStarQ 3).continuousOn.div
          (p.continuous_alphaStarQ (9 / 5)).continuousOn
          fun s hs ↦ (p.alphaStar_Q_pos hα hrs (hrs ▸ hs.1)).1.ne').sqrt :
          ContinuousOn (fun s ↦ Real.sqrt (p.alphaStarQ 3 s / p.alphaStarQ (9 / 5) s))
            (Set.uIcc p.eventHorizon r_i))).intervalIntegrable.congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
      rw [Set.uIoc_of_le hri] at hs; dsimp only
      obtain ⟨hPA, hPB, _⟩ := p.alphaStar_quadratic_factors hα s
      rw [p.metricA_mul_lapseB_eq_poly_div (p.eventHorizon_pos.trans hs.1).ne', hPA, hPB,
        mul_div_mul_left _ _ (sub_ne_zero.mpr (hrs ▸ hs.1).ne')]

/-- Unconditional affine-parameter integrability up to `outerRedshiftRadius` whenever
`eventHorizon ≤ outerRedshiftRadius`. -/
theorem intervalIntegrable_sqrt_metricA_mul_lapseB_of_eventHorizon_le (p : MonopoleBHParams)
    (hle : p.eventHorizon ≤ p.outerRedshiftRadius) {r_i : ℝ} (hri : p.outerRedshiftRadius ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r * p.lapseB r))
      volume p.outerRedshiftRadius r_i := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq] at hri ⊢; exact p.intervalIntegrable_sqrt_metricA_mul_lapseB_of_eq heq hri
  · exact ((((p.continuousOn_metricA_of_pos p.eventHorizon_pos fun _ hr ↦
      p.invMetricA_pos_of_gt_eventHorizon hr).mul (p.continuousOn_lapseB_Ioi.mono fun _ hr ↦
        p.eventHorizon_pos.trans hr)).sqrt).mono fun s hs ↦ by
          rw [Set.uIcc_of_le hri] at hs; exact hlt.trans_le hs.1).intervalIntegrable

/-- Affine-parameter integrability on `[max eventHorizon outerRedshiftRadius, r_i]`
(whenever `r_+` is simple in the case `outerRedshiftRadius < eventHorizon`). -/
theorem intervalIntegrable_sqrt_metricA_mul_lapseB (p : MonopoleBHParams) {r_i : ℝ}
    (hri : max p.eventHorizon p.outerRedshiftRadius ≤ r_i)
    (hsimp : p.outerRedshiftRadius < p.eventHorizon →
      0 < p.horizonCubic.toPoly.derivative.eval p.eventHorizon) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r * p.lapseB r))
      volume (max p.eventHorizon p.outerRedshiftRadius) r_i := by
  by_cases hle : p.eventHorizon ≤ p.outerRedshiftRadius
  · rw [max_eq_right hle] at hri ⊢
    exact p.intervalIntegrable_sqrt_metricA_mul_lapseB_of_eventHorizon_le hle hri
  · push Not at hle; rw [max_eq_left hle.le] at hri ⊢
    rcases hri.eq_or_lt with rfl | _
    · exact IntervalIntegrable.refl
    · obtain ⟨c, hc, hinv⟩ := p.exists_pos_le_invMetricA_of_deriv_pos (hsimp hle) hri
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (p.continuousOn_lapseB_Ioi.mono fun s hs ↦ p.eventHorizon_pos.trans_le hs.1 :
          ContinuousOn p.lapseB (Set.Icc p.eventHorizon r_i))
      have hMpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine intervalIntegrable_of_le_sub_rpow_neg_half (C := Real.sqrt (max M 1 / c)) hri
        ((p.continuousOn_sqrt_metricA_mul_lapseB p.eventHorizon_pos fun _ hs ↦
          ⟨p.invMetricA_pos_of_gt_eventHorizon hs,
            p.lapseB_pos_of_gt_outerRedshiftRadius (hle.trans hs)⟩).mono fun _ hs ↦ hs.1)
        fun s hs ↦ ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (by
          rw [p.metricA_apply, inv_mul_eq_div]
          exact (div_le_div₀ hMpos.le ((le_abs_self _).trans ((hM s ⟨hs.1.le, hs.2⟩).trans
            (le_max_left _ _))) (mul_pos hc (sub_pos.mpr hs.1)) (hinv s hs)).trans_eq
            (by field_simp [hc.ne', (sub_pos.mpr hs.1).ne']))).trans_eq
          (sqrt_mul_inv_eq_rpow (div_pos hMpos hc).le (sub_pos.mpr hs.1))⟩

/-- Convenience version of `intervalIntegrable_sqrt_metricA_mul_lapseB` when
`horizonCubic.discr < 0`. -/
theorem intervalIntegrable_sqrt_metricA_mul_lapseB_of_discr_neg (p : MonopoleBHParams)
    (hdiscA : p.horizonCubic.discr < 0) {r_i : ℝ}
    (hri : max p.eventHorizon p.outerRedshiftRadius ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r * p.lapseB r))
      volume (max p.eventHorizon p.outerRedshiftRadius) r_i :=
  p.intervalIntegrable_sqrt_metricA_mul_lapseB hri fun _ ↦
    p.cubic_deriv_pos_of_discr_neg
      (p.horizonCubic_toPoly_complex_factorization_of_discr_neg hdiscA)

/-- Horizon freezing dichotomy (equality case `eventHorizon = outerRedshiftRadius`):
coordinate time diverges to `+∞` as `r → r_+^+`. -/
theorem radialCoordTime_tendsto_atTop_of_eq (p : MonopoleBHParams)
    (heq : p.eventHorizon = p.outerRedshiftRadius) {r_i : ℝ} (hri : p.eventHorizon < r_i) :
    Tendsto (p.radialCoordTime r_i) (𝓝[>] p.eventHorizon) atTop := by
  have h_lower : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Set.Ioc p.eventHorizon r_i,
      c * (s - p.eventHorizon)⁻¹ ≤ Real.sqrt (p.metricA s / p.lapseB s) := by
    rcases p.eq_alphaStar_or_coupling_mul_deficit_zero_of_eventHorizon_eq heq with h0 | ⟨hα, hrs⟩
    · refine ⟨p.eventHorizon / p.delta, div_pos p.eventHorizon_pos p.delta_pos, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := p.eventHorizon_pos.trans hs.1
      have hB : 0 < p.lapseB s := p.lapseB_pos_of_gt_outerRedshiftRadius (heq ▸ hs.1)
      have hB_eq : p.lapseB s = p.delta * (s - p.eventHorizon) / s := by
        have hev := congr_arg (Polynomial.eval s)
          (p.redshiftCubic_toPoly_of_coupling_mul_deficit_zero h0)
        rw [p.redshiftCubic_toPoly_eval hs_pos.ne'] at hev
        simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C] at hev
        rw [← mul_div_cancel₀ p.schwarzschildRadius p.delta_ne_zero,
          ← p.eventHorizon_of_coupling_mul_deficit_zero h0] at hev
        exact eq_div_of_mul_eq hs_pos.ne' (mul_left_cancel₀ (pow_ne_zero 2 hs_pos.ne')
          (by linear_combination hev))
      rw [show p.metricA s / p.lapseB s = (p.lapseB s)⁻¹ ^ 2 by
          rw [p.metricA_apply, p.invMetricA_eq_lapseB_of_coupling_mul_deficit_zero h0 hs_pos.ne']
          ring,
        Real.sqrt_sq (inv_pos.mpr hB).le, hB_eq, inv_div]
      exact (div_le_div_of_nonneg_right hs.1.le
        (mul_nonneg p.delta_pos.le (sub_pos.mpr hs.1).le)).trans_eq' (by field_simp)
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (((p.continuous_alphaStarQ (9 / 5)).mul (p.continuous_alphaStarQ 3)).continuousOn.sqrt :
          ContinuousOn (fun s ↦ Real.sqrt (p.alphaStarQ (9 / 5) s * p.alphaStarQ 3 s))
            (Set.Icc p.eventHorizon r_i))
      refine ⟨p.eventHorizon ^ 3 / max M 1, div_pos (pow_pos p.eventHorizon_pos 3)
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := p.eventHorizon_pos.trans hs.1
      obtain ⟨hPA, hPB, _⟩ := p.alphaStar_quadratic_factors hα s
      obtain ⟨hQA_pos, hQB_pos⟩ := p.alphaStar_Q_pos hα hrs (hrs ▸ hs.1.le)
      rw [show p.metricA s / p.lapseB s = s ^ 6 /
          ((s - p.eventHorizon) ^ 2 * (p.alphaStarQ (9 / 5) s * p.alphaStarQ 3 s)) by
        rw [p.metricA_div_lapseB_eq_poly_div hs_pos.ne', hPA, hPB, hrs]; ring,
        Real.sqrt_div (pow_nonneg hs_pos.le 6), show s ^ 6 = (s ^ 3) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg hs_pos.le 3), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (sub_pos.mpr hs.1).le]
      exact (div_le_div₀ (pow_nonneg hs_pos.le 3) (pow_le_pow_left₀ p.eventHorizon_pos.le hs.1.le
        3) (mul_pos (sub_pos.mpr hs.1) (Real.sqrt_pos.mpr (mul_pos hQA_pos hQB_pos)))
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hM s ⟨hs.1.le, hs.2⟩).trans
          (le_max_left M 1))) (sub_pos.mpr hs.1).le)).trans_eq' (by field_simp)
  obtain ⟨c, hc, hlow⟩ := h_lower
  have hsub_tend : Tendsto (fun r ↦ r - p.eventHorizon) (𝓝[>] p.eventHorizon) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_sub_right p.eventHorizon).continuousAt
            (x := p.eventHorizon)).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr⟩
  have htend_log : Tendsto (fun r ↦ c * (Real.log (r_i - p.eventHorizon) -
      Real.log (r - p.eventHorizon))) (𝓝[>] p.eventHorizon) atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ by
      filter_upwards [(Real.tendsto_log_nhdsGT_zero.comp hsub_tend).eventually_le_atBot
        (Real.log (r_i - p.eventHorizon) - B / c)] with r hr
      dsimp only [Function.comp_apply] at hr
      exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans_eq' (by field_simp [hc.ne'])
  refine tendsto_atTop_mono' _ ?_ htend_log
  filter_upwards [Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hri))]
    with r hr
  rw [← show (∫ s in r..r_i, c * (s - p.eventHorizon)⁻¹) =
      c * (Real.log (r_i - p.eventHorizon) - Real.log (r - p.eventHorizon)) by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (f := fun y : ℝ ↦ y⁻¹) p.eventHorizon,
      integral_inv_of_pos (sub_pos.mpr hr.1) (sub_pos.mpr hri),
      Real.log_div (sub_pos.mpr hri).ne' (sub_pos.mpr hr.1).ne'], p.radialCoordTime_apply]
  refine intervalIntegral.integral_mono_on hr.2.le
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
      (sub_pos.mpr (hr.1.trans_le (Set.uIcc_of_le hr.2.le ▸ hs).1)).ne')).intervalIntegrable
    ((p.continuousOn_sqrt_metricA_div_lapseB p.eventHorizon_pos fun _ hs ↦
      ⟨p.invMetricA_pos_of_gt_eventHorizon hs,
        p.lapseB_pos_of_gt_outerRedshiftRadius (heq ▸ hs)⟩).mono fun _ hs ↦
          hr.1.trans_le (Set.uIcc_of_le hr.2.le ▸ hs).1).intervalIntegrable
    fun s hs ↦ hlow s ⟨hr.1.trans_le hs.1, hs.2⟩

/-- Coordinate time diverges at `eventHorizon` whenever `coupling * deficit = 0`. -/
theorem radialCoordTime_tendsto_atTop_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) {r_i : ℝ} (hri : p.eventHorizon < r_i) :
    Tendsto (p.radialCoordTime r_i) (𝓝[>] p.eventHorizon) atTop :=
  p.radialCoordTime_tendsto_atTop_of_eq
    (p.eventHorizon_eq_outerRedshiftRadius_of_coupling_mul_deficit_zero h0) hri

/-- Coordinate time diverges at `eventHorizon` at critical coupling `α = α_*`
(when `discr < 0`). -/
theorem radialCoordTime_tendsto_atTop_of_eq_alphaStar (p : MonopoleBHParams)
    (hα : p.coupling = p.alphaStar) (hdiscA : p.horizonCubic.discr < 0)
    (hdiscB : p.redshiftCubic.discr < 0) {r_i : ℝ} (hri : p.eventHorizon < r_i) :
    Tendsto (p.radialCoordTime r_i) (𝓝[>] p.eventHorizon) atTop :=
  p.radialCoordTime_tendsto_atTop_of_eq
    (p.eventHorizon_eq_outerRedshiftRadius_of_eq_alphaStar hα hdiscA hdiscB) hri

private lemma intervalIntegrable_and_tendsto_radialCoordTime_of_bound (p : MonopoleBHParams)
    {r₀ r_i : ℝ} (hri : r₀ ≤ r_i)
    (hcont : ContinuousOn (fun s ↦ Real.sqrt (p.metricA s / p.lapseB s)) (Set.Ioi r₀))
    (hbound : ∀ b : ℝ, r₀ < b → ∃ C : ℝ, ∀ s ∈ Set.Ioc r₀ b,
      Real.sqrt (p.metricA s / p.lapseB s) ≤ C * (s - r₀) ^ (-(1 / 2 : ℝ))) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r)) volume r₀ r_i ∧
      Tendsto (p.radialCoordTime r_i) (𝓝[>] r₀) (𝓝 (p.radialCoordTime r_i r₀)) := by
  let f : ℝ → ℝ := fun s ↦ Real.sqrt (p.metricA s / p.lapseB s)
  set b := max r_i (r₀ + 1); have hrb : r₀ < b := (lt_add_one r₀).trans_le (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound b hrb
  have hint_b : IntervalIntegrable f volume r₀ b := intervalIntegrable_of_le_sub_rpow_neg_half
    (C := C) hrb.le (hcont.mono fun _ hs ↦ hs.1) fun s hs ↦ ⟨Real.sqrt_nonneg _, hC s hs⟩
  have hint_ri : IntervalIntegrable f volume r₀ r_i := hint_b.mono_set
    (Set.uIcc_subset_uIcc_left ((Set.uIcc_of_le hrb.le).symm ▸ ⟨hri, le_max_left _ _⟩))
  have hmem : Set.Ioo r₀ b ∈ 𝓝[>] r₀ :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hrb))
  have hcont_int : ContinuousOn (fun x ↦ ∫ s in r₀..x, f s) (Set.Icc r₀ b) := by
    simpa only [Set.uIcc_of_le hrb.le] using
      intervalIntegral.continuousOn_primitive_interval' hint_b Set.left_mem_uIcc
  have htend : Tendsto (fun x ↦ (∫ s in r₀..r_i, f s) - ∫ s in r₀..x, f s) (𝓝[>] r₀)
      (𝓝 (p.radialCoordTime r_i r₀)) := by
    rw [show p.radialCoordTime r_i r₀ = (∫ s in r₀..r_i, f s) - ∫ s in r₀..r₀, f s by
      rw [intervalIntegral.integral_same, sub_zero, p.radialCoordTime_apply] ]
    exact ((continuousOn_const.sub hcont_int).continuousWithinAt
      (Set.left_mem_Icc.mpr hrb.le)).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset hmem Set.Ioo_subset_Icc_self))
  refine ⟨hint_ri, htend.congr' ?_⟩
  filter_upwards [hmem] with x hx
  rw [intervalIntegral.integral_interval_sub_left hint_ri (hint_b.mono_set
    (Set.uIcc_subset_uIcc_left ((Set.uIcc_of_le hrb.le).symm ▸ Set.Ioo_subset_Icc_self hx))),
    p.radialCoordTime_apply]

private lemma intervalIntegrable_radialCoordTime_of_prod_bound (p : MonopoleBHParams)
    {r₀ r_i : ℝ} (hr₀ : 0 < r₀) (hri : r₀ ≤ r_i)
    (hpos : ∀ s, r₀ < s → 0 < p.invMetricA s ∧ 0 < p.lapseB s)
    (hbound : ∀ b, r₀ < b → ∃ C, 0 < C ∧
      ∀ s ∈ Set.Ioc r₀ b, C * (s - r₀) ≤ p.invMetricA s * p.lapseB s) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r)) volume r₀ r_i ∧
      Tendsto (p.radialCoordTime r_i) (𝓝[>] r₀) (𝓝 (p.radialCoordTime r_i r₀)) := by
  refine p.intervalIntegrable_and_tendsto_radialCoordTime_of_bound hri
    (p.continuousOn_sqrt_metricA_div_lapseB hr₀ hpos) fun b hb ↦ ?_
  obtain ⟨C, hC, hprod⟩ := hbound b hb; refine ⟨Real.sqrt (1 / C), fun s hs ↦ ?_⟩
  have hsub := sub_pos.mpr hs.1
  refine (Real.sqrt_le_sqrt ?_).trans_eq (sqrt_mul_inv_eq_rpow (div_pos one_pos hC).le hsub)
  rw [p.metricA_apply, div_eq_mul_inv, ← mul_inv,
    show (1 / C) * (s - r₀)⁻¹ = (C * (s - r₀))⁻¹ by field_simp [hC.ne', hsub.ne'] ]
  exact inv_anti₀ (mul_pos hC hsub) (hprod s hs)

private lemma exists_pos_minOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hpos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Set.Icc a b, m ≤ f x := by
  obtain ⟨m₀, hm₀, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hf
  exact ⟨f m₀, hpos m₀ hm₀, fun _ hx ↦ hm hx⟩

/-- Horizon asymptotic dichotomy (`outerRedshiftRadius < eventHorizon`, simple horizon root):
coordinate time stays integrable up to `eventHorizon` and converges to a limit as `r → r_+^+`. -/
theorem intervalIntegrable_radialCoordTime_of_outerRedshift_lt (p : MonopoleBHParams)
    (hlt : p.outerRedshiftRadius < p.eventHorizon)
    (hderiv : 0 < p.horizonCubic.toPoly.derivative.eval p.eventHorizon)
    {r_i : ℝ} (hri : p.eventHorizon ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r)) volume p.eventHorizon r_i ∧
      Tendsto (p.radialCoordTime r_i) (𝓝[>] p.eventHorizon)
        (𝓝 (p.radialCoordTime r_i p.eventHorizon)) := by
  refine p.intervalIntegrable_radialCoordTime_of_prod_bound p.eventHorizon_pos hri
    (fun _ hs ↦ ⟨p.invMetricA_pos_of_gt_eventHorizon hs,
      p.lapseB_pos_of_gt_outerRedshiftRadius (hlt.trans hs)⟩) fun b hb ↦ ?_
  obtain ⟨c, hc, hinv⟩ := p.exists_pos_le_invMetricA_of_deriv_pos hderiv hb.le
  obtain ⟨m, hm, hmB⟩ := exists_pos_minOn_Icc hb.le
    (p.continuousOn_lapseB_Ioi.mono fun s hs ↦ p.eventHorizon_pos.trans_le hs.1)
    fun _ hs ↦ p.lapseB_pos_of_gt_outerRedshiftRadius (hlt.trans_le hs.1)
  exact ⟨c * m, mul_pos hc hm, fun s hs ↦ by
    linarith [mul_le_mul (hinv s hs) (hmB s ⟨hs.1.le, hs.2⟩) hm.le
      (p.invMetricA_pos_of_gt_eventHorizon hs.1).le]⟩

/-- Convenience specialization of `intervalIntegrable_radialCoordTime_of_outerRedshift_lt` for
`0 < coupling < alphaStar` with `0 < deficit` and negative discriminants. -/
theorem intervalIntegrable_radialCoordTime_of_pos_lt_alphaStar (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα0 : 0 < p.coupling) (hα : p.coupling < p.alphaStar)
    (hdiscA : p.horizonCubic.discr < 0) (hdiscB : p.redshiftCubic.discr < 0)
    {r_i : ℝ} (hri : p.eventHorizon ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r)) volume p.eventHorizon r_i ∧
      Tendsto (p.radialCoordTime r_i) (𝓝[>] p.eventHorizon)
        (𝓝 (p.radialCoordTime r_i p.eventHorizon)) :=
  p.intervalIntegrable_radialCoordTime_of_outerRedshift_lt
    (p.outerRedshiftRadius_lt_eventHorizon_of_pos_lt_alphaStar hΔ hα0 hα hdiscB)
    (p.cubic_deriv_pos_of_discr_neg
      (p.horizonCubic_toPoly_complex_factorization_of_discr_neg hdiscA)) hri

/-- Horizon asymptotic dichotomy (`eventHorizon < outerRedshiftRadius`, simple redshift root):
coordinate time stays integrable up to `outerRedshiftRadius` and converges as `r → r_5^+`. -/
theorem intervalIntegrable_radialCoordTime_of_eventHorizon_lt (p : MonopoleBHParams)
    (hlt : p.eventHorizon < p.outerRedshiftRadius)
    (hderiv : 0 < p.redshiftCubic.toPoly.derivative.eval p.outerRedshiftRadius)
    {r_i : ℝ} (hri : p.outerRedshiftRadius ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r))
        volume p.outerRedshiftRadius r_i ∧
      Tendsto (p.radialCoordTime r_i) (𝓝[>] p.outerRedshiftRadius)
        (𝓝 (p.radialCoordTime r_i p.outerRedshiftRadius)) := by
  refine p.intervalIntegrable_radialCoordTime_of_prod_bound p.outerRedshiftRadius_pos hri
    (fun _ hs ↦ ⟨p.invMetricA_pos_of_gt_eventHorizon (hlt.trans hs),
      p.lapseB_pos_of_gt_outerRedshiftRadius hs⟩) fun b hb ↦ ?_
  obtain ⟨c, hc, hlap⟩ := p.exists_pos_le_lapseB_of_deriv_pos hderiv hb.le
  obtain ⟨m, hm, hmA⟩ := exists_pos_minOn_Icc hb.le
    (p.continuousOn_invMetricA_Ioi.mono fun s hs ↦ p.outerRedshiftRadius_pos.trans_le hs.1)
    fun _ hs ↦ p.invMetricA_pos_of_gt_eventHorizon (hlt.trans_le hs.1)
  exact ⟨m * c, mul_pos hm hc, fun s hs ↦ by
    linarith [mul_le_mul (hmA s ⟨hs.1.le, hs.2⟩) (hlap s hs)
      (mul_nonneg hc.le (sub_nonneg.mpr hs.1.le))
      (p.invMetricA_pos_of_gt_eventHorizon (hlt.trans hs.1)).le]⟩

/-- Convenience specialization of `intervalIntegrable_radialCoordTime_of_eventHorizon_lt` for
negative coupling (`coupling < 0`, `0 < deficit`). -/
theorem intervalIntegrable_radialCoordTime_of_coupling_neg (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.coupling < 0) {r_i : ℝ} (hri : p.outerRedshiftRadius ≤ r_i) :
    IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r))
        volume p.outerRedshiftRadius r_i ∧
      Tendsto (p.radialCoordTime r_i) (𝓝[>] p.outerRedshiftRadius)
        (𝓝 (p.radialCoordTime r_i p.outerRedshiftRadius)) :=
  p.intervalIntegrable_radialCoordTime_of_eventHorizon_lt
    (p.eventHorizon_lt_outerRedshiftRadius_of_coupling_neg hΔ hα)
    (p.redshiftCubic_deriv_pos_of_discr_pos (p.redshiftCubic_discr_pos_of_coupling_neg hΔ hα)) hri

/-! ### 4. Concrete Non-Vacuity Witness (`typicalMonopoleParams`, `r_i = 10`) -/

private lemma typicalMonopoleParams_eventHorizon_lt_four :
    typicalMonopoleParams.eventHorizon < 4 :=
  (typicalMonopoleParams.invMetricA_pos_iff_of_discr_neg
    typicalMonopoleParams_horizon_ordering.1 (by norm_num)).mp (by
      simp only [invMetricA_apply, delta_apply, schwarzschildRadius_apply,
        typicalMonopoleParams_mass, typicalMonopoleParams_deficit, typicalMonopoleParams_coupling]
      norm_num)

private lemma interval_integral_pos_of_split {f : ℝ → ℝ} {a : ℝ} (ha : a < 5)
    (hint : IntervalIntegrable f volume a 10) (hcont : ContinuousOn f (Set.Icc 5 10))
    (hnn : ∀ x ∈ Set.Icc a 10, 0 ≤ f x) (hpos6 : 0 < f 6) : 0 < ∫ x in a..10, f x := by
  have h5 : (5 : ℝ) ∈ Set.uIcc a 10 :=
    (Set.uIcc_of_le (by linarith : a ≤ 10)).symm ▸ ⟨ha.le, by norm_num⟩
  have h1 : 0 ≤ ∫ x in a..5, f x := intervalIntegral.integral_nonneg ha.le
    fun x hx ↦ hnn x ⟨hx.1, hx.2.trans (by norm_num)⟩
  have h2 : 0 < ∫ x in (5 : ℝ)..10, f x := intervalIntegral.integral_pos (by norm_num) hcont
    (fun x hx ↦ hnn x ⟨ha.le.trans hx.1.le, hx.2⟩) ⟨6, ⟨by norm_num, by norm_num⟩, hpos6⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left h5))
    (hint.mono_set (Set.uIcc_subset_uIcc_right h5))]

/-- Non-vacuity witness on `typicalMonopoleParams` (`M = 1`, `Δ = 3/10`, `α = 1/5`, `r_i = 10`):
both `radialAffineTime` and `radialCoordTime` are integrable and positive at `eventHorizon`. -/
theorem typicalMonopoleParams_radial_witness :
    typicalMonopoleParams.outerRedshiftRadius < typicalMonopoleParams.eventHorizon ∧
      typicalMonopoleParams.eventHorizon < 10 ∧
      IntervalIntegrable
        (fun r ↦ Real.sqrt (typicalMonopoleParams.metricA r * typicalMonopoleParams.lapseB r))
        volume typicalMonopoleParams.eventHorizon 10 ∧
      IntervalIntegrable
        (fun r ↦ Real.sqrt (typicalMonopoleParams.metricA r / typicalMonopoleParams.lapseB r))
        volume typicalMonopoleParams.eventHorizon 10 ∧
      0 < typicalMonopoleParams.radialAffineTime 1 10 typicalMonopoleParams.eventHorizon ∧
      0 < typicalMonopoleParams.radialCoordTime 10 typicalMonopoleParams.eventHorizon := by
  have hord := typicalMonopoleParams_horizon_ordering
  have hr5 : typicalMonopoleParams.eventHorizon < 5 :=
    typicalMonopoleParams_eventHorizon_lt_four.trans (by norm_num)
  have hr10 : typicalMonopoleParams.eventHorizon < 10 := hr5.trans (by norm_num)
  have hintA := typicalMonopoleParams.intervalIntegrable_sqrt_metricA_mul_lapseB_of_discr_neg
    hord.1 (max_eq_left hord.2.2.2.le ▸ hr10.le)
  rw [max_eq_left hord.2.2.2.le] at hintA
  have hintB := (typicalMonopoleParams.intervalIntegrable_radialCoordTime_of_pos_lt_alphaStar
    (by norm_num) (by norm_num) (by rw [alphaStar_apply]; norm_num)
    hord.1 hord.2.1 hr10.le).1
  have hsub510 : Set.Icc (5 : ℝ) 10 ⊆ Set.Ioi 4 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hpos6 := typicalMonopoleParams_exterior_pos 6 (by norm_num)
  have hA6 : 0 < typicalMonopoleParams.metricA 6 := (metricA_apply _ _).symm ▸ inv_pos.mpr hpos6.1
  refine ⟨hord.2.2.2, hr10, hintA, hintB, ?_, ?_⟩
  · rw [radialAffineTime_apply, div_one, one_mul]
    exact interval_integral_pos_of_split hr5 hintA
      ((typicalMonopoleParams.continuousOn_sqrt_metricA_mul_lapseB (by norm_num)
        typicalMonopoleParams_exterior_pos).mono hsub510)
      (fun _ _ ↦ Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (mul_pos hA6 hpos6.2))
  · rw [radialCoordTime_apply]
    exact interval_integral_pos_of_split hr5 hintB
      ((typicalMonopoleParams.continuousOn_sqrt_metricA_div_lapseB (by norm_num)
        typicalMonopoleParams_exterior_pos).mono hsub510)
      (fun _ _ ↦ Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (div_pos hA6 hpos6.2))

end MonopoleBHParams

end

end Papers.arxiv_2409_17031

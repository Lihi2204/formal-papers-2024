module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v1),
   https://arxiv.org/abs/2403.16882v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.KineticEnergyPreserving
public import Papers.arxiv_2403_16882.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform-Grid Tabulation, Pre-Computation Algorithms, and Calorically Perfect Exactness

Piecewise-linear temperature-grid interpolation, exact closed-form evaluation of the entropy
integral $\eta(T) = \int_{T_{\min}}^T (c_{v,\mathrm{lin}}(\tau) / \tau)\,\mathrm{d}\tau$,
pre-computation and tolerance-guarded flux-evaluation algorithms, diagonal consistency, and exact
reduction to Chandrashekar's calorically perfect entropy-conservative flux (`arXiv:2403.16882v1`),
proved under standard Lean axioms.

## Main declarations

- **Uniform-grid piecewise-linear interpolation**: `tempCellIndex_tempGridNode`,
  `tempCellIndex_spec`, `uniformLinearInterp_tempGridNode`, `uniformLinearInterp_eq_on_cell`,
  `uniformLinearInterp_const`, `uniformLinearInterp_affine`, `uniformLinearInterp_id`,
  `continuous_uniformLinearInterp`, `intervalIntegrable_uniformLinearInterp`,
  `strictMonoOn_uniformLinearInterp`.
- **Exact closed-form entropy integral and partial-cell denominator analysis**:
  `integral_cellLinear_div_eq_tabulatedEntropyCell`, `integral_uniformLinearInterp_div_cell`,
  `partialCellSlope_eq_div_sub_of_gt`, `tabulatedEntropy_eq_div_sub_of_gt`,
  `tabulatedEntropy_eq_entropyIntegral`, `tabulatedEntropy_const`, `tabulatedEntropyPrinted`,
  `tabulatedEntropyPrinted_const`, `tabulatedEntropyPrinted_ne_entropyIntegral`.
- **Pre-computation arrays and cumulative entropy recurrence**: `alg1GridCount`, `alg1TempArray`,
  `alg1EnergyArray`, `alg1CvArray`, `alg1EtaArray`, `alg1EtaArray_eq_entropyIntegral`,
  `tabulatedEntropy_eq_alg1EtaArray_add`, `alg1EtaArrayPrinted`, `alg1EtaArrayPrinted_lt_zero`,
  `alg1EtaArrayPrinted_ne_entropyIntegral`.
- **Tolerance-guarded flux evaluation and calorically perfect exactness**: `alg2EntropySlope`,
  `alg2EnergySlope`, `alg2FluxXCons`, `alg2FluxYCons`, `tendsto_uncurry_alg2EntropySlope_diag`,
  `tendsto_uncurry_alg2EnergySlope_diag`, `isConsistentFlux_alg2FluxXCons`,
  `isConsistentFlux_alg2FluxYCons`, `alg2MidpointPrinted`, `alg2MidpointPrinted_self_eq_zero`,
  `alg2FluxXCons_const_cv_eq_chandrashekar`, `alg2FluxYCons_const_cv_eq_chandrashekar`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v1`):
- Section 3.2 (`\label{eq:eta_compute}`, lines 379–390): piecewise-linear interpolation of
  $c_v(T)$ and exact closed-form integration of $c_v(\tau) / \tau$ over uniform cells and partial
  cells.
- Section 3.3 (Remark 1, lines 435–456) and Section 4.1.1 (lines 672–678): exact coincidence of
  the tabulated flux with Chandrashekar's calorically perfect entropy-conservative flux whenever
  $|T_+ - T_-| \ge r$ (zero discretization error for any $\Delta T > 0$).
- Section 3.4 (`\label{alg:tables}`, lines 522–548; `\label{alg:fluxes}`, lines 552–586):
  pre-computation of tabulated arrays and tolerance-guarded two-point slope and flux evaluation
  ensuring division-by-zero avoidance and Theorem 1 consistency.

## Formalization Notes

See `README.md#formalization-notes` for:
1. Partial-cell denominator $\Delta T$ vs. $T - T_N$ in printed `\label{eq:eta_compute}`
   (`tabulatedEntropyPrinted_ne_entropyIntegral`).
2. Node-index typo $T_A[i]$ vs. $T_A[i - 1]$ in `\label{alg:tables}` line 544
   (`alg1EtaArrayPrinted_lt_zero`, `alg1EtaArrayPrinted_ne_entropyIntegral`).
3. Midpoint sign typo $(T_+ - T_-) / 2$ vs. $(T_- + T_+) / 2$ in `\label{alg:fluxes}` line 572
   (`alg2MidpointPrinted_self_eq_zero`, `alg2EntropySlopePrinted_self_ne`).
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Uniform-Grid Piecewise-Linear Interpolation: Nodes, Continuity, and Monotonicity -/

theorem tempGridNode_zero (Tmin ΔT : ℝ) : tempGridNode Tmin ΔT 0 = Tmin := by
  simp [tempGridNode_apply]

theorem tempGridNode_succ (Tmin ΔT : ℝ) (i : ℕ) :
    tempGridNode Tmin ΔT (i + 1) = tempGridNode Tmin ΔT i + ΔT := by
  rw [tempGridNode_apply, tempGridNode_apply, Nat.cast_add, Nat.cast_one]; ring

theorem tempGridNode_sub_Tmin (Tmin ΔT : ℝ) (i : ℕ) :
    tempGridNode Tmin ΔT i - Tmin = (i : ℝ) * ΔT := by
  rw [tempGridNode_apply]; ring

/-- For positive step size $\Delta T > 0$, `tempGridNode Tmin ΔT` is strictly increasing. -/
theorem tempGridNode_strictMono {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) :
    StrictMono (tempGridNode Tmin ΔT) := by
  intro i j hij
  rw [tempGridNode_apply, tempGridNode_apply]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) hΔT]

/-- For nonnegative step size $\Delta T \ge 0$, every grid node is at least $T_{\min}$. -/
theorem le_tempGridNode {Tmin ΔT : ℝ} (hΔT : 0 ≤ ΔT) (i : ℕ) :
    Tmin ≤ tempGridNode Tmin ΔT i := by
  rw [tempGridNode_apply]; linarith [mul_nonneg (Nat.cast_nonneg i) hΔT]

/-- For $T_{\min} > 0$ and $\Delta T > 0$, every grid node is strictly positive. -/
theorem tempGridNode_pos {Tmin ΔT : ℝ} (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (i : ℕ) :
    0 < tempGridNode Tmin ΔT i :=
  lt_of_lt_of_le hTmin (le_tempGridNode hΔT.le i)

/-- Nodal index recovery: for $\Delta T > 0$, the cell index of the $i$-th grid node is $i$. -/
theorem tempCellIndex_tempGridNode {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) (i : ℕ) :
    tempCellIndex Tmin ΔT (tempGridNode Tmin ΔT i) = i := by
  rw [tempCellIndex_apply, tempGridNode_sub_Tmin, mul_div_cancel_right₀ _ hΔT.ne',
    Nat.floor_natCast]

/-- For $\Delta T > 0$ and $T \le T_{\min}$, the clamped cell index `tempCellIndex` equals $0$. -/
theorem tempCellIndex_of_le_Tmin {Tmin ΔT T : ℝ} (hΔT : 0 < ΔT) (hT : T ≤ Tmin) :
    tempCellIndex Tmin ΔT T = 0 := by
  rw [tempCellIndex_apply]
  exact Nat.floor_eq_zero.mpr (lt_of_le_of_lt
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hT) hΔT.le) zero_lt_one)

/-- On the half-open cell $[T_i, T_{i+1})$ with $\Delta T > 0$, `tempCellIndex` equals $i$. -/
theorem tempCellIndex_eq_of_mem_Ico {Tmin ΔT T : ℝ} {i : ℕ} (hΔT : 0 < ΔT)
    (hT : T ∈ Ico (tempGridNode Tmin ΔT i) (tempGridNode Tmin ΔT (i + 1))) :
    tempCellIndex Tmin ΔT T = i := by
  rcases hT with ⟨hlo, hhi⟩
  rw [tempCellIndex_apply, Nat.floor_eq_iff (div_nonneg (by
      have := le_trans (le_tempGridNode hΔT.le i) hlo; linarith) hΔT.le)]
  rw [tempGridNode_apply] at hlo
  rw [tempGridNode_apply, Nat.cast_add, Nat.cast_one] at hhi
  exact ⟨(le_div_iff₀ hΔT).mpr (by linarith), (div_lt_iff₀ hΔT).mpr (by linarith)⟩

/-- Cell bracket property: for $\Delta T > 0$ and $T \ge T_{\min}$, the temperature $T$ lies in
$[T_N, T_{N+1})$ where $N = \mathrm{tempCellIndex}(T_{\min}, \Delta T, T)$. -/
theorem tempCellIndex_spec {Tmin ΔT T : ℝ} (hΔT : 0 < ΔT) (hT : Tmin ≤ T) :
    tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T) ≤ T ∧
      T < tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T + 1) := by
  have hle : (tempCellIndex Tmin ΔT T : ℝ) ≤ (T - Tmin) / ΔT := by
    rw [tempCellIndex_apply]; exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hT) hΔT.le)
  have hlt : (T - Tmin) / ΔT < (tempCellIndex Tmin ΔT T : ℝ) + 1 := by
    rw [tempCellIndex_apply]; exact Nat.lt_floor_add_one _
  have hlo := (le_div_iff₀ hΔT).mp hle
  have hhi := (div_lt_iff₀ hΔT).mp hlt
  rw [tempGridNode_apply, tempGridNode_apply, Nat.cast_add, Nat.cast_one]
  exact ⟨by linarith, by linarith⟩

/-- Nodal exactness of `uniformLinearInterp` for $\Delta T > 0$. -/
theorem uniformLinearInterp_tempGridNode (f : ℝ → ℝ) {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) (i : ℕ) :
    uniformLinearInterp f Tmin ΔT (tempGridNode Tmin ΔT i) = f (tempGridNode Tmin ΔT i) := by
  rw [uniformLinearInterp_apply, tempCellIndex_tempGridNode hΔT]; simp

/-- Closed-cell linear formula for `uniformLinearInterp` on $[T_i, T_{i+1}]$, valid including at
the right endpoint $T = T_{i+1}$. -/
theorem uniformLinearInterp_eq_on_cell (f : ℝ → ℝ) {Tmin ΔT T : ℝ} {i : ℕ} (hΔT : 0 < ΔT)
    (hT : T ∈ Icc (tempGridNode Tmin ΔT i) (tempGridNode Tmin ΔT (i + 1))) :
    uniformLinearInterp f Tmin ΔT T =
      f (tempGridNode Tmin ΔT i) +
        (f (tempGridNode Tmin ΔT (i + 1)) - f (tempGridNode Tmin ΔT i)) *
          ((T - tempGridNode Tmin ΔT i) / ΔT) := by
  rcases eq_or_lt_of_le hT.2 with rfl | hlt
  · rw [uniformLinearInterp_tempGridNode f hΔT (i + 1), tempGridNode_succ, add_sub_cancel_left,
      div_self hΔT.ne']; ring
  · rw [uniformLinearInterp_apply, tempCellIndex_eq_of_mem_Ico hΔT ⟨hT.1, hlt⟩]

/-- On $(-\infty, T_1]$, `uniformLinearInterp` agrees with the affine extension of the first cell
$[T_0, T_1]$. -/
theorem uniformLinearInterp_eq_on_Iic_one (f : ℝ → ℝ) {Tmin ΔT T : ℝ} (hΔT : 0 < ΔT)
    (hT : T ≤ tempGridNode Tmin ΔT 1) :
    uniformLinearInterp f Tmin ΔT T =
      f Tmin + (f (tempGridNode Tmin ΔT 1) - f Tmin) * ((T - Tmin) / ΔT) := by
  rcases le_or_gt T Tmin with hle | hgt
  · rw [uniformLinearInterp_apply, tempCellIndex_of_le_Tmin hΔT hle]
    dsimp only
    rw [tempGridNode_zero, zero_add]
  · simpa [tempGridNode_zero] using uniformLinearInterp_eq_on_cell f hΔT (i := 0)
      ⟨by simpa [tempGridNode_zero] using hgt.le, hT⟩

/-- Constant functions are reproduced identically by `uniformLinearInterp`. -/
theorem uniformLinearInterp_const (c Tmin ΔT T : ℝ) :
    uniformLinearInterp (fun _ ↦ c) Tmin ΔT T = c := by
  simp [uniformLinearInterp_apply]

theorem uniformLinearInterp_const_fn (c Tmin ΔT : ℝ) :
    uniformLinearInterp (fun _ ↦ c) Tmin ΔT = fun _ ↦ c :=
  funext (uniformLinearInterp_const c Tmin ΔT)

/-- Affine functions $T \mapsto a T + b$ are reproduced identically by `uniformLinearInterp` for
$\Delta T > 0$. -/
theorem uniformLinearInterp_affine (a b : ℝ) {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) (T : ℝ) :
    uniformLinearInterp (fun τ ↦ a * τ + b) Tmin ΔT T = a * T + b := by
  rw [uniformLinearInterp_apply]; dsimp only
  rw [tempGridNode_succ]; field_simp [hΔT.ne']; ring

/-- Exact reproduction of affine functions on $[T_{\min}, \infty)$ for $\Delta T > 0$. -/
theorem eqOn_uniformLinearInterp_affine (a b : ℝ) {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) :
    EqOn (uniformLinearInterp (fun τ ↦ a * τ + b) Tmin ΔT) (fun τ ↦ a * τ + b) (Ici Tmin) :=
  fun T _ ↦ uniformLinearInterp_affine a b hΔT T

/-- The identity function is reproduced identically by `uniformLinearInterp` when
$\Delta T > 0$. -/
theorem uniformLinearInterp_id {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) (T : ℝ) :
    uniformLinearInterp id Tmin ΔT T = T := by
  have hid : (id : ℝ → ℝ) = fun τ ↦ 1 * τ + 0 := funext fun τ ↦ by simp
  rw [hid, uniformLinearInterp_affine 1 0 hΔT T]; ring

theorem uniformLinearInterp_id_fn {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) :
    uniformLinearInterp id Tmin ΔT = id :=
  funext (uniformLinearInterp_id hΔT)

private lemma continuous_cellAffine (f : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) :
    Continuous fun T ↦
      f (tempGridNode Tmin ΔT i) +
        (f (tempGridNode Tmin ΔT (i + 1)) - f (tempGridNode Tmin ΔT i)) *
          ((T - tempGridNode Tmin ΔT i) / ΔT) :=
  continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).div_const ΔT))

/-- For $\Delta T > 0$, the piecewise-linear interpolant `uniformLinearInterp f Tmin ΔT` is
globally continuous on $\mathbb{R}$. -/
theorem continuous_uniformLinearInterp (f : ℝ → ℝ) {Tmin ΔT : ℝ} (hΔT : 0 < ΔT) :
    Continuous (uniformLinearInterp f Tmin ΔT) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x (tempGridNode Tmin ΔT 1) with hx1 | hx1
  · have heq : uniformLinearInterp f Tmin ΔT =ᶠ[𝓝 x]
        fun T ↦ f (tempGridNode Tmin ΔT 0) +
          (f (tempGridNode Tmin ΔT 1) - f (tempGridNode Tmin ΔT 0)) *
            ((T - tempGridNode Tmin ΔT 0) / ΔT) := by
      filter_upwards [Iio_mem_nhds hx1] with T hT
      simpa [tempGridNode_zero] using uniformLinearInterp_eq_on_Iic_one f hΔT (le_of_lt hT)
    exact ((continuous_cellAffine f Tmin ΔT 0).continuousAt).congr heq.symm
  · have hx0 : Tmin ≤ x := le_trans (le_tempGridNode hΔT.le 1) hx1
    have hk_spec := tempCellIndex_spec hΔT hx0
    have hk_ne_zero : tempCellIndex Tmin ΔT x ≠ 0 := by
      intro hk0
      rw [hk0, zero_add] at hk_spec
      linarith [hk_spec.2, hx1]
    rcases lt_or_eq_of_le hk_spec.1 with hstrict | hnode
    · let k := tempCellIndex Tmin ΔT x
      have heq : uniformLinearInterp f Tmin ΔT =ᶠ[𝓝 x]
          fun T ↦ f (tempGridNode Tmin ΔT k) +
            (f (tempGridNode Tmin ΔT (k + 1)) - f (tempGridNode Tmin ΔT k)) *
              ((T - tempGridNode Tmin ΔT k) / ΔT) := by
        filter_upwards [Ioo_mem_nhds hstrict hk_spec.2] with T hT
        exact uniformLinearInterp_eq_on_cell f hΔT ⟨hT.1.le, hT.2.le⟩
      exact ((continuous_cellAffine f Tmin ΔT k).continuousAt).congr heq.symm
    · let m := tempCellIndex Tmin ΔT x - 1
      have hm : tempCellIndex Tmin ΔT x = m + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne_zero)).symm
      rw [hm] at hnode
      rw [← hnode]
      refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · have hlt_m : tempGridNode Tmin ΔT m < tempGridNode Tmin ΔT (m + 1) :=
          tempGridNode_strictMono hΔT (Nat.lt_succ_self m)
        have heqL : (fun T ↦ f (tempGridNode Tmin ΔT m) +
              (f (tempGridNode Tmin ΔT (m + 1)) - f (tempGridNode Tmin ΔT m)) *
                ((T - tempGridNode Tmin ΔT m) / ΔT)) =ᶠ[𝓝[≤] tempGridNode Tmin ΔT (m + 1)]
            uniformLinearInterp f Tmin ΔT := by
          filter_upwards [Icc_mem_nhdsLE hlt_m] with T hT
          exact (uniformLinearInterp_eq_on_cell f hΔT hT).symm
        exact ((continuous_cellAffine f Tmin ΔT m).continuousWithinAt).congr_of_eventuallyEq
          heqL.symm (uniformLinearInterp_eq_on_cell f hΔT ⟨hlt_m.le, le_rfl⟩)
      · have hlt_succ : tempGridNode Tmin ΔT (m + 1) < tempGridNode Tmin ΔT (m + 1 + 1) :=
          tempGridNode_strictMono hΔT (Nat.lt_succ_self (m + 1))
        have heqR : (fun T ↦ f (tempGridNode Tmin ΔT (m + 1)) +
              (f (tempGridNode Tmin ΔT (m + 1 + 1)) - f (tempGridNode Tmin ΔT (m + 1))) *
                ((T - tempGridNode Tmin ΔT (m + 1)) / ΔT)) =ᶠ[𝓝[≥] tempGridNode Tmin ΔT (m + 1)]
            uniformLinearInterp f Tmin ΔT := by
          filter_upwards [Icc_mem_nhdsGE hlt_succ] with T hT
          exact (uniformLinearInterp_eq_on_cell f hΔT hT).symm
        exact ((continuous_cellAffine f Tmin ΔT (m + 1)).continuousWithinAt).congr_of_eventuallyEq
          heqR.symm (uniformLinearInterp_eq_on_cell f hΔT ⟨le_rfl, hlt_succ.le⟩)

/-- Continuity of `uniformLinearInterp f Tmin ΔT` on any subset $s \subseteq \mathbb{R}$ for
$\Delta T > 0$. -/
theorem continuousOn_uniformLinearInterp (f : ℝ → ℝ) {Tmin ΔT : ℝ} (hΔT : 0 < ΔT)
    (s : Set ℝ) : ContinuousOn (uniformLinearInterp f Tmin ΔT) s :=
  (continuous_uniformLinearInterp f hΔT).continuousOn

/-- Interval integrability of `uniformLinearInterp f Tmin ΔT` on any compact interval $[a, b]$ for
$\Delta T > 0$. -/
theorem intervalIntegrable_uniformLinearInterp (f : ℝ → ℝ) {Tmin ΔT : ℝ} (hΔT : 0 < ΔT)
    (a b : ℝ) : IntervalIntegrable (uniformLinearInterp f Tmin ΔT) volume a b :=
  (continuous_uniformLinearInterp f hΔT).intervalIntegrable a b

/-- Interval integrability of $\tau \mapsto \mathrm{uniformLinearInterp}(f, T_{\min}, \Delta T,
\tau) / \tau$ between any two positive temperatures $a, b > 0$ when $\Delta T > 0$. -/
theorem intervalIntegrable_uniformLinearInterp_div (f : ℝ → ℝ) {Tmin ΔT a b : ℝ}
    (hΔT : 0 < ΔT) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun τ ↦ uniformLinearInterp f Tmin ΔT τ / τ) volume a b := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_uniformLinearInterp f hΔT
    (uIcc a b)).div continuousOn_id fun τ hτ ↦ (lt_of_lt_of_le (lt_min ha hb) hτ.1).ne')

private lemma strictMonoOn_uniformLinearInterp_single_cell {f : ℝ → ℝ} {Tmin ΔT : ℝ} {i : ℕ}
    (hΔT : 0 < ΔT) (hfi : f (tempGridNode Tmin ΔT i) < f (tempGridNode Tmin ΔT (i + 1))) :
    StrictMonoOn (uniformLinearInterp f Tmin ΔT)
      (Icc (tempGridNode Tmin ΔT i) (tempGridNode Tmin ΔT (i + 1))) := by
  intro x hx y hy hxy
  rw [uniformLinearInterp_eq_on_cell f hΔT hx, uniformLinearInterp_eq_on_cell f hΔT hy]
  linarith [mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (a := x - tempGridNode Tmin ΔT i)
    (b := y - tempGridNode Tmin ΔT i) (by linarith) hΔT) (sub_pos.mpr hfi)]

/-- Strict monotonicity preservation: if $f$ is strictly increasing on $[T_{\min}, T_M]$ and
$\Delta T > 0$, then `uniformLinearInterp f Tmin ΔT` is strictly increasing on $[T_{\min}, T_M]$.
-/
theorem strictMonoOn_uniformLinearInterp {f : ℝ → ℝ} {Tmin ΔT : ℝ} {M : ℕ} (hΔT : 0 < ΔT)
    (hf : StrictMonoOn f (Icc Tmin (tempGridNode Tmin ΔT M))) :
    StrictMonoOn (uniformLinearInterp f Tmin ΔT) (Icc Tmin (tempGridNode Tmin ΔT M)) := by
  induction M with
  | zero =>
    intro x hx y hy hxy
    rw [tempGridNode_zero] at hx hy; linarith [hx.1, hx.2, hy.1, hy.2]
  | succ M ih =>
    have hTM_lt : tempGridNode Tmin ΔT M < tempGridNode Tmin ΔT (M + 1) :=
      tempGridNode_strictMono hΔT (Nat.lt_succ_self M)
    have hIH := ih (hf.mono (Icc_subset_Icc_right hTM_lt.le))
    have hcell := strictMonoOn_uniformLinearInterp_single_cell hΔT
      (hf ⟨le_tempGridNode hΔT.le M, hTM_lt.le⟩ ⟨le_tempGridNode hΔT.le (M + 1), le_rfl⟩ hTM_lt)
    intro x hx y hy hxy
    rcases le_or_gt y (tempGridNode Tmin ΔT M) with hyM | hyM
    · exact hIH ⟨hx.1, le_trans hxy.le hyM⟩ ⟨hy.1, hyM⟩ hxy
    · rcases le_or_gt (tempGridNode Tmin ΔT M) x with hxM | hxM
      · exact hcell ⟨hxM, hx.2⟩ ⟨le_trans hxM hxy.le, hy.2⟩ hxy
      · exact lt_trans (hIH ⟨hx.1, hxM.le⟩ ⟨le_tempGridNode hΔT.le M, le_rfl⟩ hxM)
          (hcell ⟨le_rfl, hTM_lt.le⟩ ⟨hyM.le, hy.2⟩ hyM)

/-! ### 2. Exact Closed-Form Tabulated Entropy Integral and Partial-Cell Denominator Analysis -/

private lemma integral_affine_div_eq (a s : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    (∫ τ in T₁..T₂, (a + s * (τ - T₁)) / τ) =
      (a - s * T₁) * Real.log (T₂ / T₁) + s * (T₂ - T₁) := by
  let F : ℝ → ℝ := fun τ ↦ (a - s * T₁) * Real.log τ + s * τ
  have hderiv : ∀ τ ∈ uIcc T₁ T₂, HasDerivAt F ((a + s * (τ - T₁)) / τ) τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_min hT₁ hT₂) hτ.1
    refine (((Real.hasDerivAt_log hτ_pos.ne').const_mul (a - s * T₁)).add
      ((hasDerivAt_id τ).const_mul s)).congr_deriv ?_
    field_simp [hτ_pos.ne']; ring
  have hint : IntervalIntegrable (fun τ ↦ (a + s * (τ - T₁)) / τ) volume T₁ T₂ :=
    ContinuousOn.intervalIntegrable ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))).div continuousOn_id fun τ hτ ↦
      (lt_of_lt_of_le (lt_min hT₁ hT₂) hτ.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.log_div hT₂.ne' hT₁.ne']; ring

/-- Single-cell closed-form integration: for $T_i > 0$ and $\Delta T > 0$, the integral of the
linear interpolant divided by $\tau$ over $[T_i, T_i + \Delta T]$ equals
`tabulatedEntropyCell`. -/
theorem integral_cellLinear_div_eq_tabulatedEntropyCell (cv0 cv1 : ℝ) {Ti ΔT : ℝ}
    (hTi : 0 < Ti) (hΔT : 0 < ΔT) :
    (∫ τ in Ti..(Ti + ΔT), (cv0 + (cv1 - cv0) * ((τ - Ti) / ΔT)) / τ) =
      tabulatedEntropyCell cv0 cv1 Ti ΔT := by
  have hcongr : (∫ τ in Ti..(Ti + ΔT), (cv0 + (cv1 - cv0) * ((τ - Ti) / ΔT)) / τ) =
      ∫ τ in Ti..(Ti + ΔT), (cv0 + ((cv1 - cv0) / ΔT) * (τ - Ti)) / τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hcongr, integral_affine_div_eq cv0 ((cv1 - cv0) / ΔT) hTi (add_pos hTi hΔT),
    tabulatedEntropyCell_apply]
  field_simp [hΔT.ne']; ring

/-- Exact cell integral of `uniformLinearInterp cv Tmin ΔT` over $[T_i, T_{i+1}]$ for
$T_{\min} > 0$ and $\Delta T > 0$. -/
theorem integral_uniformLinearInterp_div_cell (cv : ℝ → ℝ) {Tmin ΔT : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (i : ℕ) :
    (∫ τ in tempGridNode Tmin ΔT i..tempGridNode Tmin ΔT (i + 1),
        uniformLinearInterp cv Tmin ΔT τ / τ) =
      tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
        (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT := by
  have hle : tempGridNode Tmin ΔT i ≤ tempGridNode Tmin ΔT (i + 1) :=
    (tempGridNode_strictMono hΔT (Nat.lt_succ_self i)).le
  have hcongr : (∫ τ in tempGridNode Tmin ΔT i..tempGridNode Tmin ΔT (i + 1),
        uniformLinearInterp cv Tmin ΔT τ / τ) =
      ∫ τ in tempGridNode Tmin ΔT i..(tempGridNode Tmin ΔT i + ΔT),
        (cv (tempGridNode Tmin ΔT i) +
          (cv (tempGridNode Tmin ΔT (i + 1)) - cv (tempGridNode Tmin ΔT i)) *
            ((τ - tempGridNode Tmin ΔT i) / ΔT)) / τ := by
    rw [← tempGridNode_succ]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hle] at hτ
    rw [uniformLinearInterp_eq_on_cell cv hΔT hτ]
  rw [hcongr, integral_cellLinear_div_eq_tabulatedEntropyCell _ _
    (tempGridNode_pos hTmin hΔT i) hΔT]

/-- Prefix-sum integration identity from $T_{\min}$ to the $N$-th grid node $T_N$. -/
theorem integral_uniformLinearInterp_div_tempGridNode (cv : ℝ → ℝ) {Tmin ΔT : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (N : ℕ) :
    (∫ τ in Tmin..tempGridNode Tmin ΔT N, uniformLinearInterp cv Tmin ΔT τ / τ) =
      ∑ i ∈ Finset.range N,
        tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
          (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, ← integral_uniformLinearInterp_div_cell cv hTmin hΔT N]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_uniformLinearInterp_div cv hΔT hTmin (tempGridNode_pos hTmin hΔT N))
      (intervalIntegrable_uniformLinearInterp_div cv hΔT (tempGridNode_pos hTmin hΔT N)
        (tempGridNode_pos hTmin hΔT (N + 1)))).symm

/-- Partial-cell slope equivalence: whenever $T > T_N$ and $\Delta T > 0$, the cell slope term
$(c_{v,N+1} - c_{v,N}) T_N / \Delta T$ equals $(c_v(T) - c_{v,N}) T_N / (T - T_N)$ with
denominator $T - T_N$. -/
theorem partialCellSlope_eq_div_sub_of_gt (cv : ℝ → ℝ) {Tmin ΔT T : ℝ} (hΔT : 0 < ΔT)
    (hT : tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T) < T) :
    let N := tempCellIndex Tmin ΔT T
    let TN := tempGridNode Tmin ΔT N
    (cv (tempGridNode Tmin ΔT (N + 1)) - cv TN) * TN / ΔT =
      (uniformLinearInterp cv Tmin ΔT T - cv TN) * TN / (T - TN) := by
  dsimp only
  have hsub : T - tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T) ≠ 0 := (sub_pos.mpr hT).ne'
  rw [uniformLinearInterp_apply]; dsimp only
  field_simp [hΔT.ne', hsub]; ring

/-- Repaired partial-cell denominator representation of `tabulatedEntropy`: for $T > T_N$ and
$\Delta T > 0$, replacing $(c_{v,N+1} - c_{v,N}) / \Delta T$ by
$(c_v(T) - c_{v,N}) / (T - T_N)$ yields the identical closed-form entropy value. -/
theorem tabulatedEntropy_eq_div_sub_of_gt (cv : ℝ → ℝ) {Tmin ΔT T : ℝ} (hΔT : 0 < ΔT)
    (hT : tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T) < T) :
    let N := tempCellIndex Tmin ΔT T
    let TN := tempGridNode Tmin ΔT N
    let cvN := cv TN
    let cvT := uniformLinearInterp cv Tmin ΔT T
    tabulatedEntropy cv Tmin ΔT T =
      (∑ i ∈ Finset.range N,
          tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
            (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
        (cvN - (cvT - cvN) * TN / (T - TN)) * Real.log (T / TN) + (cvT - cvN) := by
  rw [tabulatedEntropy_apply]; dsimp only
  rw [partialCellSlope_eq_div_sub_of_gt cv hΔT hT]

/-- Exactness of `tabulatedEntropy`: for $T_{\min} > 0$, $\Delta T > 0$, and $T \ge T_{\min}$,
`tabulatedEntropy cv Tmin ΔT T` equals the exact integral
$\int_{T_{\min}}^T (\mathrm{uniformLinearInterp}(c_v, T_{\min}, \Delta T, \tau) / \tau)\,
\mathrm{d}\tau$. -/
theorem tabulatedEntropy_eq_entropyIntegral (cv : ℝ → ℝ) {Tmin ΔT T : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hT : Tmin ≤ T) :
    tabulatedEntropy cv Tmin ΔT T =
      entropyIntegral (uniformLinearInterp cv Tmin ΔT) Tmin T := by
  set N := tempCellIndex Tmin ΔT T
  set TN := tempGridNode Tmin ΔT N
  have hspec := tempCellIndex_spec hΔT hT
  have hTN_pos : 0 < TN := tempGridNode_pos hTmin hΔT N
  have hT_pos : 0 < T := lt_of_lt_of_le hTmin hT
  rw [entropyIntegral_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_uniformLinearInterp_div cv hΔT hTmin hTN_pos)
    (intervalIntegrable_uniformLinearInterp_div cv hΔT hTN_pos hT_pos),
    integral_uniformLinearInterp_div_tempGridNode cv hTmin hΔT N]
  have hpart : (∫ τ in TN..T, uniformLinearInterp cv Tmin ΔT τ / τ) =
      (cv TN - (cv (tempGridNode Tmin ΔT (N + 1)) - cv TN) * TN / ΔT) * Real.log (T / TN) +
        (uniformLinearInterp cv Tmin ΔT T - cv TN) := by
    have hcongr : (∫ τ in TN..T, uniformLinearInterp cv Tmin ΔT τ / τ) =
        ∫ τ in TN..T,
          (cv TN + ((cv (tempGridNode Tmin ΔT (N + 1)) - cv TN) / ΔT) * (τ - TN)) / τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hspec.1] at hτ
      rw [uniformLinearInterp_eq_on_cell cv hΔT ⟨hτ.1, le_trans hτ.2 hspec.2.le⟩]; ring
    rw [hcongr, integral_affine_div_eq (cv TN)
      ((cv (tempGridNode Tmin ΔT (N + 1)) - cv TN) / ΔT) hTN_pos hT_pos,
      uniformLinearInterp_apply]
    dsimp only [N, TN]; field_simp [hΔT.ne']; ring
  rw [hpart, tabulatedEntropy_apply]; dsimp only [N, TN]; ring

/-- For constant specific heat $c_v(\tau) = c$, `tabulatedEntropy` recovers
$c \ln(T / T_{\min})$ identically for all $T \ge T_{\min}$ and any $\Delta T > 0$. -/
theorem tabulatedEntropy_const (c : ℝ) {Tmin ΔT T : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hT : Tmin ≤ T) :
    tabulatedEntropy (fun _ ↦ c) Tmin ΔT T = c * Real.log (T / Tmin) := by
  rw [tabulatedEntropy_eq_entropyIntegral (fun _ ↦ c) hTmin hΔT hT,
    uniformLinearInterp_const_fn, entropyIntegral_apply]
  simpa using integral_affine_div_eq c 0 hTmin (lt_of_lt_of_le hTmin hT)

/-- Unrepaired partial-cell entropy formula using denominator $\Delta T$ in
$(c_v(T) - c_{v,N}) T_N / \Delta T$ instead of $T - T_N$. -/
def tabulatedEntropyPrinted (cv : ℝ → ℝ) (Tmin ΔT T : ℝ) : ℝ :=
  let N := tempCellIndex Tmin ΔT T
  let TN := tempGridNode Tmin ΔT N
  let cvN := cv TN
  let cvT := uniformLinearInterp cv Tmin ΔT T
  (∑ i ∈ Finset.range N,
      tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
        (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
    (cvN - (cvT - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN)

theorem tabulatedEntropyPrinted_def (cv : ℝ → ℝ) (Tmin ΔT : ℝ) :
    tabulatedEntropyPrinted cv Tmin ΔT = fun T ↦
      let N := tempCellIndex Tmin ΔT T
      let TN := tempGridNode Tmin ΔT N
      let cvN := cv TN
      let cvT := uniformLinearInterp cv Tmin ΔT T
      (∑ i ∈ Finset.range N,
          tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
            (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
        (cvN - (cvT - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN) := by rfl

@[simp, grind =]
theorem tabulatedEntropyPrinted_apply (cv : ℝ → ℝ) (Tmin ΔT T : ℝ) :
    tabulatedEntropyPrinted cv Tmin ΔT T =
      let N := tempCellIndex Tmin ΔT T
      let TN := tempGridNode Tmin ΔT N
      let cvN := cv TN
      let cvT := uniformLinearInterp cv Tmin ΔT T
      (∑ i ∈ Finset.range N,
          tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
            (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
        (cvN - (cvT - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN) := by rfl

/-- For constant specific heat, the partial-cell slope vanishes and `tabulatedEntropyPrinted`
agrees with `tabulatedEntropy` everywhere. -/
theorem tabulatedEntropyPrinted_eq_tabulatedEntropy_const (c Tmin ΔT T : ℝ) :
    tabulatedEntropyPrinted (fun _ ↦ c) Tmin ΔT T =
      tabulatedEntropy (fun _ ↦ c) Tmin ΔT T := by
  simp [tabulatedEntropyPrinted_apply, tabulatedEntropy_apply]

/-- For constant specific heat $c_v(\tau) = c$, `tabulatedEntropyPrinted` equals
$c \ln(T / T_{\min})$ for $0 < T_{\min} \le T$ and $\Delta T > 0$. -/
theorem tabulatedEntropyPrinted_const (c : ℝ) {Tmin ΔT T : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hT : Tmin ≤ T) :
    tabulatedEntropyPrinted (fun _ ↦ c) Tmin ΔT T = c * Real.log (T / Tmin) := by
  rw [tabulatedEntropyPrinted_eq_tabulatedEntropy_const, tabulatedEntropy_const c hTmin hΔT hT]

/-- Exact entropy integral of the linear specific heat $c_v(\tau) = \tau$ from $T_{\min} = 1$ to
$T = 2$ with step $\Delta T = 2$. -/
theorem entropyIntegral_uniformLinearInterp_id_one_two :
    entropyIntegral (uniformLinearInterp id 1 2) 1 2 = 1 := by
  rw [← tabulatedEntropy_eq_entropyIntegral id zero_lt_one two_pos (by norm_num),
    tabulatedEntropy_apply]
  dsimp only
  have hidx : tempCellIndex 1 2 2 = 0 := by
    rw [tempCellIndex_apply]; exact Nat.floor_eq_zero.mpr (by norm_num)
  simp only [hidx, zero_add, tempGridNode_apply, Nat.cast_one, id_eq,
    uniformLinearInterp_id two_pos, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Value of `tabulatedEntropyPrinted` for linear specific heat $c_v(\tau) = \tau$ at
$T_{\min} = 1$, $\Delta T = 2$, $T = 2$. -/
theorem tabulatedEntropyPrinted_id_one_two :
    tabulatedEntropyPrinted id 1 2 2 = 1 + (1 / 2) * Real.log 2 := by
  rw [tabulatedEntropyPrinted_apply]; dsimp only
  have hidx : tempCellIndex 1 2 2 = 0 := by
    rw [tempCellIndex_apply]; exact Nat.floor_eq_zero.mpr (by norm_num)
  simp only [hidx, tempGridNode_zero, id_eq, uniformLinearInterp_id two_pos, Finset.range_zero,
    Finset.sum_empty, zero_add, div_one]
  ring

/-- Counterexample showing that the unrepaired partial-cell denominator $\Delta T$ in
`tabulatedEntropyPrinted` fails to integrate piecewise-linear specific heats exactly at interior
cell points: for $c_v(\tau) = \tau$, $T_{\min} = 1$, $\Delta T = 2$, $T = 2$,
`tabulatedEntropyPrinted id 1 2 2` differs from the exact entropy integral by
$\frac{1}{2}\ln 2 > 0$. -/
theorem tabulatedEntropyPrinted_ne_entropyIntegral :
    tabulatedEntropyPrinted id 1 2 2 ≠ entropyIntegral (uniformLinearInterp id 1 2) 1 2 := by
  rw [tabulatedEntropyPrinted_id_one_two, entropyIntegral_uniformLinearInterp_id_one_two]
  linarith [Real.log_pos one_lt_two]

/-! ### 3. Pre-Computation Table Arrays and Cumulative Entropy Recurrence -/

/-- Number of uniform temperature intervals
$N = \lfloor (T_{\max} - T_{\min}) / \Delta T \rfloor_+$ in the pre-computation table. -/
def alg1GridCount (Tmin Tmax ΔT : ℝ) : ℕ := ⌊(Tmax - Tmin) / ΔT⌋₊
theorem alg1GridCount_def : alg1GridCount = fun Tmin Tmax ΔT ↦ ⌊(Tmax - Tmin) / ΔT⌋₊ := by rfl
@[simp, grind =] theorem alg1GridCount_apply (Tmin Tmax ΔT : ℝ) :
    alg1GridCount Tmin Tmax ΔT = ⌊(Tmax - Tmin) / ΔT⌋₊ := by rfl

theorem alg1GridCount_eq_tempCellIndex (Tmin Tmax ΔT : ℝ) :
    alg1GridCount Tmin Tmax ΔT = tempCellIndex Tmin ΔT Tmax := by
  rw [alg1GridCount_apply, tempCellIndex_apply]

/-- Pre-computed uniform temperature array $T_A[i] = T_{\min} + i \Delta T$. -/
def alg1TempArray (Tmin ΔT : ℝ) (i : ℕ) : ℝ := tempGridNode Tmin ΔT i
theorem alg1TempArray_def (Tmin ΔT : ℝ) : alg1TempArray Tmin ΔT = tempGridNode Tmin ΔT := by rfl
@[simp, grind =] theorem alg1TempArray_apply (Tmin ΔT : ℝ) (i : ℕ) :
    alg1TempArray Tmin ΔT i = tempGridNode Tmin ΔT i := by rfl

/-- Pre-computed internal energy array $E_A[i] = \varepsilon_{\mathrm{int}}(T_A[i])$. -/
def alg1EnergyArray (εInt : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) : ℝ := εInt (alg1TempArray Tmin ΔT i)
theorem alg1EnergyArray_def (εInt : ℝ → ℝ) (Tmin ΔT : ℝ) :
    alg1EnergyArray εInt Tmin ΔT = fun i ↦ εInt (alg1TempArray Tmin ΔT i) := by rfl
@[simp, grind =] theorem alg1EnergyArray_apply (εInt : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) :
    alg1EnergyArray εInt Tmin ΔT i = εInt (tempGridNode Tmin ΔT i) := by rfl

/-- Pre-computed specific heat array $c_{v,A}[i] = c_v(T_A[i])$. -/
def alg1CvArray (cv : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) : ℝ := cv (alg1TempArray Tmin ΔT i)
theorem alg1CvArray_def (cv : ℝ → ℝ) (Tmin ΔT : ℝ) :
    alg1CvArray cv Tmin ΔT = fun i ↦ cv (alg1TempArray Tmin ΔT i) := by rfl
@[simp, grind =] theorem alg1CvArray_apply (cv : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) :
    alg1CvArray cv Tmin ΔT i = cv (tempGridNode Tmin ΔT i) := by rfl

/-- Recursive pre-computed cumulative entropy array $\eta_A[i]$, initialized by $\eta_A[0] = 0$
and updated by adding `tabulatedEntropyCell` on $[T_A[i], T_A[i+1]]$. -/
def alg1EtaArray (cv : ℝ → ℝ) (Tmin ΔT : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    alg1EtaArray cv Tmin ΔT i +
      tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
        (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT

@[simp, grind =] theorem alg1EtaArray_zero (cv : ℝ → ℝ) (Tmin ΔT : ℝ) :
    alg1EtaArray cv Tmin ΔT 0 = 0 := by rfl

@[simp, grind =] theorem alg1EtaArray_succ (cv : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) :
    alg1EtaArray cv Tmin ΔT (i + 1) =
      alg1EtaArray cv Tmin ΔT i +
        tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
          (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT := by rfl

/-- Equivalence between the recursive array `alg1EtaArray` and the finite sum of
`tabulatedEntropyCell` over `Finset.range i`. -/
theorem alg1EtaArray_eq_sum (cv : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) :
    alg1EtaArray cv Tmin ΔT i =
      ∑ k ∈ Finset.range i,
        tabulatedEntropyCell (cv (tempGridNode Tmin ΔT k))
          (cv (tempGridNode Tmin ΔT (k + 1))) (tempGridNode Tmin ΔT k) ΔT := by
  induction i with
  | zero => simp
  | succ i ih => rw [alg1EtaArray_succ, ih, Finset.sum_range_succ]

/-- Exactness of the pre-computed cumulative entropy array: for $T_{\min} > 0$ and $\Delta T > 0$,
`alg1EtaArray cv Tmin ΔT i` equals the exact entropy integral of the piecewise-linear interpolant
from $T_{\min}$ to $T_A[i]$. -/
theorem alg1EtaArray_eq_entropyIntegral (cv : ℝ → ℝ) {Tmin ΔT : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (i : ℕ) :
    alg1EtaArray cv Tmin ΔT i =
      entropyIntegral (uniformLinearInterp cv Tmin ΔT) Tmin (tempGridNode Tmin ΔT i) := by
  rw [alg1EtaArray_eq_sum, entropyIntegral_apply,
    integral_uniformLinearInterp_div_tempGridNode cv hTmin hΔT i]

/-- Constant-time table-lookup decomposition of `tabulatedEntropy` in terms of the pre-computed
arrays `alg1EtaArray`, `alg1TempArray`, and `alg1CvArray`. -/
theorem tabulatedEntropy_eq_alg1EtaArray_add (cv : ℝ → ℝ) (Tmin ΔT T : ℝ) :
    let N := tempCellIndex Tmin ΔT T
    let TN := alg1TempArray Tmin ΔT N
    let cvN := alg1CvArray cv Tmin ΔT N
    let cvNext := alg1CvArray cv Tmin ΔT (N + 1)
    let cvT := uniformLinearInterp cv Tmin ΔT T
    tabulatedEntropy cv Tmin ΔT T =
      alg1EtaArray cv Tmin ΔT N +
        (cvN - (cvNext - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN) := by
  dsimp only
  rw [tabulatedEntropy_apply, alg1EtaArray_eq_sum, alg1TempArray_apply, alg1CvArray_apply,
    alg1CvArray_apply]

/-- Unrepaired cumulative entropy recurrence multiplying $(c_{v,A}[i] - c_{v,A}[i-1]) / \Delta T$
by the right-endpoint temperature $T_A[i]$ instead of the left-endpoint temperature $T_A[i-1]$. -/
def alg1EtaArrayPrinted (cv : ℝ → ℝ) (Tmin ΔT : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    let Ti := tempGridNode Tmin ΔT i
    let Tnext := tempGridNode Tmin ΔT (i + 1)
    let cv0 := cv Ti
    let cv1 := cv Tnext
    alg1EtaArrayPrinted cv Tmin ΔT i +
      (cv0 - (cv1 - cv0) * Tnext / ΔT) * Real.log (Tnext / Ti) + (cv1 - cv0)

@[simp, grind =] theorem alg1EtaArrayPrinted_zero (cv : ℝ → ℝ) (Tmin ΔT : ℝ) :
    alg1EtaArrayPrinted cv Tmin ΔT 0 = 0 := by rfl

@[simp, grind =] theorem alg1EtaArrayPrinted_succ (cv : ℝ → ℝ) (Tmin ΔT : ℝ) (i : ℕ) :
    alg1EtaArrayPrinted cv Tmin ΔT (i + 1) =
      let Ti := tempGridNode Tmin ΔT i
      let Tnext := tempGridNode Tmin ΔT (i + 1)
      let cv0 := cv Ti
      let cv1 := cv Tnext
      alg1EtaArrayPrinted cv Tmin ΔT i +
        (cv0 - (cv1 - cv0) * Tnext / ΔT) * Real.log (Tnext / Ti) + (cv1 - cv0) := by rfl

/-- Explicit evaluation of `alg1EtaArrayPrinted` at $i = 1$ for $c_v(\tau) = \tau$,
$T_{\min} = 1$, $\Delta T = 2$. -/
theorem alg1EtaArrayPrinted_id_one_two_one :
    alg1EtaArrayPrinted id 1 2 1 = 2 - 2 * Real.log 3 := by
  rw [alg1EtaArrayPrinted_succ]; dsimp only
  simp only [alg1EtaArrayPrinted_zero, zero_add, tempGridNode_apply, Nat.cast_one, id_eq]
  norm_num; ring

/-- Counterexample showing that the right-endpoint factor $T_A[i]$ in `alg1EtaArrayPrinted` yields
a strictly negative cumulative entropy value ($2 - 2\ln 3 < 0$) for the strictly positive specific
heat $c_v(\tau) = \tau$ on $[1, 3]$. -/
theorem alg1EtaArrayPrinted_lt_zero : alg1EtaArrayPrinted id 1 2 1 < 0 := by
  rw [alg1EtaArrayPrinted_id_one_two_one]
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  linarith

/-- For $c_v(\tau) = \tau$, $T_{\min} = 1$, $\Delta T = 2$, $i = 1$, `alg1EtaArrayPrinted` fails
to equal the exact entropy integral $\int_1^3 (\tau / \tau)\,\mathrm{d}\tau = 2$. -/
theorem alg1EtaArrayPrinted_ne_entropyIntegral :
    alg1EtaArrayPrinted id 1 2 1 ≠
      entropyIntegral (uniformLinearInterp id 1 2) 1 (tempGridNode 1 2 1) := by
  have hexact : entropyIntegral (uniformLinearInterp id 1 2) 1 (tempGridNode 1 2 1) = 2 := by
    rw [← alg1EtaArray_eq_entropyIntegral id zero_lt_one two_pos 1, alg1EtaArray_succ,
      alg1EtaArray_zero, tabulatedEntropyCell_apply]
    simp only [zero_add, tempGridNode_apply, Nat.cast_one, id_eq]
    norm_num
  rw [hexact]
  linarith [alg1EtaArrayPrinted_lt_zero]

/-! ### 4. Tolerance-Guarded Flux Evaluation, Consistency, and Calorically Perfect Exactness -/

/-- Tolerance-guarded entropy slope approximation replacing the divided difference
$(\eta(T_+) - \eta(T_-)) / (T_+ - T_-)$ by the midpoint derivative
$c_{v,\mathrm{lin}}(\bar{T}) / \bar{T}$ at $\bar{T} = (T_- + T_+) / 2$ whenever
$|T_+ - T_-| < r$. -/
def alg2EntropySlope (cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) : ℝ :=
  if |TR - TL| < r then uniformLinearInterp cv Tmin ΔT (arithMean TL TR) / arithMean TL TR
  else (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL)

theorem alg2EntropySlope_def (cv : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    alg2EntropySlope cv Tmin ΔT r = fun TL TR ↦
      if |TR - TL| < r then uniformLinearInterp cv Tmin ΔT (arithMean TL TR) / arithMean TL TR
      else (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL) := by rfl

@[simp, grind =] theorem alg2EntropySlope_apply (cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) :
    alg2EntropySlope cv Tmin ΔT r TL TR =
      if |TR - TL| < r then uniformLinearInterp cv Tmin ΔT (arithMean TL TR) / arithMean TL TR
      else (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL) := by rfl

theorem alg2EntropySlope_of_lt (cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r TL TR : ℝ} (h : |TR - TL| < r) :
    alg2EntropySlope cv Tmin ΔT r TL TR =
      uniformLinearInterp cv Tmin ΔT (arithMean TL TR) / arithMean TL TR := by
  simp [alg2EntropySlope_apply, h]

theorem alg2EntropySlope_of_le (cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r TL TR : ℝ} (h : r ≤ |TR - TL|) :
    alg2EntropySlope cv Tmin ΔT r TL TR =
      (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL) := by
  simp [alg2EntropySlope_apply, not_lt.mpr h]

/-- Tolerance-guarded internal-energy slope approximation replacing the divided difference
$(\varepsilon_{\mathrm{int},\mathrm{lin}}(T_+) - \varepsilon_{\mathrm{int},\mathrm{lin}}(T_-)) /
(T_+ - T_-)$ by $c_{v,\mathrm{lin}}(\bar{T})$ at $\bar{T} = (T_- + T_+) / 2$ whenever
$|T_+ - T_-| < r$. -/
def alg2EnergySlope (εInt cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) : ℝ :=
  if |TR - TL| < r then uniformLinearInterp cv Tmin ΔT (arithMean TL TR)
  else (uniformLinearInterp εInt Tmin ΔT TR - uniformLinearInterp εInt Tmin ΔT TL) / (TR - TL)

theorem alg2EnergySlope_def (εInt cv : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    alg2EnergySlope εInt cv Tmin ΔT r = fun TL TR ↦
      if |TR - TL| < r then uniformLinearInterp cv Tmin ΔT (arithMean TL TR)
      else (uniformLinearInterp εInt Tmin ΔT TR - uniformLinearInterp εInt Tmin ΔT TL) /
        (TR - TL) := by rfl

@[simp, grind =] theorem alg2EnergySlope_apply (εInt cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) :
    alg2EnergySlope εInt cv Tmin ΔT r TL TR =
      if |TR - TL| < r then uniformLinearInterp cv Tmin ΔT (arithMean TL TR)
      else (uniformLinearInterp εInt Tmin ΔT TR - uniformLinearInterp εInt Tmin ΔT TL) /
        (TR - TL) := by rfl

theorem alg2EnergySlope_of_lt (εInt cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r TL TR : ℝ}
    (h : |TR - TL| < r) :
    alg2EnergySlope εInt cv Tmin ΔT r TL TR =
      uniformLinearInterp cv Tmin ΔT (arithMean TL TR) := by
  simp [alg2EnergySlope_apply, h]

theorem alg2EnergySlope_of_le (εInt cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r TL TR : ℝ}
    (h : r ≤ |TR - TL|) :
    alg2EnergySlope εInt cv Tmin ΔT r TL TR =
      (uniformLinearInterp εInt Tmin ΔT TR - uniformLinearInterp εInt Tmin ΔT TL) /
        (TR - TL) := by
  simp [alg2EnergySlope_apply, not_lt.mpr h]

/-- Two-point numerical flux in the $x$ direction in conservative variables evaluated via the
tolerance-guarded tabulated slopes `alg2EntropySlope` and `alg2EnergySlope`. -/
def alg2FluxXCons (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ) (Tmin ΔT r : ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ecFluxXCons k m tempOfEnergy
    (alg2EntropySlope cv Tmin ΔT r) (alg2EnergySlope εInt cv Tmin ΔT r) uL uR

theorem alg2FluxXCons_def (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    alg2FluxXCons k m εInt cv tempOfEnergy Tmin ΔT r =
      ecFluxXCons k m tempOfEnergy
        (alg2EntropySlope cv Tmin ΔT r) (alg2EnergySlope εInt cv Tmin ΔT r) := by rfl

@[simp, grind =] theorem alg2FluxXCons_apply (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ)
    (Tmin ΔT r : ℝ) (uL uR : Fin 4 → ℝ) :
    alg2FluxXCons k m εInt cv tempOfEnergy Tmin ΔT r uL uR =
      ecFluxXCons k m tempOfEnergy
        (alg2EntropySlope cv Tmin ΔT r) (alg2EnergySlope εInt cv Tmin ΔT r) uL uR := by rfl

/-- Two-point numerical flux in the $y$ direction in conservative variables evaluated via the
tolerance-guarded tabulated slopes `alg2EntropySlope` and `alg2EnergySlope`. -/
def alg2FluxYCons (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ) (Tmin ΔT r : ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ecFluxYCons k m tempOfEnergy
    (alg2EntropySlope cv Tmin ΔT r) (alg2EnergySlope εInt cv Tmin ΔT r) uL uR

theorem alg2FluxYCons_def (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    alg2FluxYCons k m εInt cv tempOfEnergy Tmin ΔT r =
      ecFluxYCons k m tempOfEnergy
        (alg2EntropySlope cv Tmin ΔT r) (alg2EnergySlope εInt cv Tmin ΔT r) := by rfl

@[simp, grind =] theorem alg2FluxYCons_apply (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ)
    (Tmin ΔT r : ℝ) (uL uR : Fin 4 → ℝ) :
    alg2FluxYCons k m εInt cv tempOfEnergy Tmin ΔT r uL uR =
      ecFluxYCons k m tempOfEnergy
        (alg2EntropySlope cv Tmin ΔT r) (alg2EnergySlope εInt cv Tmin ΔT r) uL uR := by rfl

/-- Strict positivity (hence nonvanishing denominator) of `arithMean TL TR` in the near-diagonal
branch $|T_+ - T_-| < r$ whenever $T_- > 0$ and $T_+ > 0$. -/
theorem arithMean_pos {TL TR : ℝ} (hTL : 0 < TL) (hTR : 0 < TR) :
    0 < arithMean TL TR := by rw [arithMean_apply]; linarith

private lemma sub_ne_zero_of_le_abs_sub {r TL TR : ℝ} (hr : 0 < r) (h : r ≤ |TR - TL|) :
    TR - TL ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le hr h)

/-- Symmetry of `alg2EntropySlope` in `(TL, TR)`. -/
theorem alg2EntropySlope_comm (cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) :
    alg2EntropySlope cv Tmin ΔT r TL TR = alg2EntropySlope cv Tmin ΔT r TR TL := by
  rw [alg2EntropySlope_apply, alg2EntropySlope_apply, abs_sub_comm TR TL, arithMean_comm TL TR]
  split_ifs
  · rfl
  · rw [← neg_sub (tabulatedEntropy cv Tmin ΔT TL), ← neg_sub TL TR, neg_div_neg_eq]

/-- Symmetry of `alg2EnergySlope` in `(TL, TR)`. -/
theorem alg2EnergySlope_comm (εInt cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) :
    alg2EnergySlope εInt cv Tmin ΔT r TL TR = alg2EnergySlope εInt cv Tmin ΔT r TR TL := by
  rw [alg2EnergySlope_apply, alg2EnergySlope_apply, abs_sub_comm TR TL, arithMean_comm TL TR]
  split_ifs
  · rfl
  · rw [← neg_sub (uniformLinearInterp εInt Tmin ΔT TL), ← neg_sub TL TR, neg_div_neg_eq]

private lemma ecFluxXCons_comm_of_symm (k m : ℝ) (tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    (hq1 : ∀ TL TR, q1 TL TR = q1 TR TL) (hq2 : ∀ TL TR, q2 TL TR = q2 TR TL)
    (uL uR : Fin 4 → ℝ) :
    ecFluxXCons k m tempOfEnergy q1 q2 uL uR = ecFluxXCons k m tempOfEnergy q1 q2 uR uL := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [ecFluxXCons_zero, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL)]
  · simp only [ecFluxXCons_one, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
      pressureAvg_comm k m (uL 0)]
  · simp only [ecFluxXCons_two, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
      arithMean_comm (consVelY uL)]
  · simp only [ecFluxXCons_three, ecEnergyFlux_apply, Real.logarithmicMean_comm (uL 0),
      arithMean_comm (consVelX uL), arithMean_comm (consVelY uL), pressureAvg_comm k m (uL 0),
      geomMean_comm (tempOfEnergy (consSpecificInternalEnergy uL)),
      arithMean_comm (1 / tempOfEnergy (consSpecificInternalEnergy uL)),
      arithMean_comm (consSpecificInternalEnergy uL), arithMean_comm (consVelX uL ^ 2),
      arithMean_comm (consVelY uL ^ 2), hq1, hq2]

private lemma ecFluxYCons_comm_of_symm (k m : ℝ) (tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    (hq1 : ∀ TL TR, q1 TL TR = q1 TR TL) (hq2 : ∀ TL TR, q2 TL TR = q2 TR TL)
    (uL uR : Fin 4 → ℝ) :
    ecFluxYCons k m tempOfEnergy q1 q2 uL uR = ecFluxYCons k m tempOfEnergy q1 q2 uR uL := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [ecFluxYCons_zero, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelY uL)]
  · simp only [ecFluxYCons_one, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
      arithMean_comm (consVelY uL)]
  · simp only [ecFluxYCons_two, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelY uL),
      pressureAvg_comm k m (uL 0)]
  · simp only [ecFluxYCons_three, ecEnergyFlux_apply, Real.logarithmicMean_comm (uL 0),
      arithMean_comm (consVelX uL), arithMean_comm (consVelY uL), pressureAvg_comm k m (uL 0),
      geomMean_comm (tempOfEnergy (consSpecificInternalEnergy uL)),
      arithMean_comm (1 / tempOfEnergy (consSpecificInternalEnergy uL)),
      arithMean_comm (consSpecificInternalEnergy uL), arithMean_comm (consVelX uL ^ 2),
      arithMean_comm (consVelY uL ^ 2), hq1, hq2]

/-- Two-point symmetry of `alg2FluxXCons` on any state set $\Omega$. -/
theorem isSymmetricFlux_alg2FluxXCons (Ω : Set (Fin 4 → ℝ)) (k m : ℝ)
    (εInt cv tempOfEnergy : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    NumericalAnalysis.SummationByParts.IsSymmetricFlux Ω
      (alg2FluxXCons k m εInt cv tempOfEnergy Tmin ΔT r) :=
  fun uL _ uR _ ↦ ecFluxXCons_comm_of_symm k m tempOfEnergy
    (alg2EntropySlope_comm cv Tmin ΔT r) (alg2EnergySlope_comm εInt cv Tmin ΔT r) uL uR

/-- Two-point symmetry of `alg2FluxYCons` on any state set $\Omega$. -/
theorem isSymmetricFlux_alg2FluxYCons (Ω : Set (Fin 4 → ℝ)) (k m : ℝ)
    (εInt cv tempOfEnergy : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    NumericalAnalysis.SummationByParts.IsSymmetricFlux Ω
      (alg2FluxYCons k m εInt cv tempOfEnergy Tmin ΔT r) :=
  fun uL _ uR _ ↦ ecFluxYCons_comm_of_symm k m tempOfEnergy
    (alg2EntropySlope_comm cv Tmin ΔT r) (alg2EnergySlope_comm εInt cv Tmin ΔT r) uL uR

/-- Diagonal evaluation of `alg2EntropySlope` for $r > 0$. -/
theorem alg2EntropySlope_self (cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r : ℝ} (hr : 0 < r)
    (T : ℝ) : alg2EntropySlope cv Tmin ΔT r T T = uniformLinearInterp cv Tmin ΔT T / T := by
  rw [alg2EntropySlope_of_lt cv Tmin ΔT (by simpa using hr), arithMean_self]

/-- Diagonal evaluation of `alg2EnergySlope` for $r > 0$. -/
theorem alg2EnergySlope_self (εInt cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r : ℝ} (hr : 0 < r)
    (T : ℝ) : alg2EnergySlope εInt cv Tmin ΔT r T T = uniformLinearInterp cv Tmin ΔT T := by
  rw [alg2EnergySlope_of_lt εInt cv Tmin ΔT (by simpa using hr), arithMean_self]

private lemma continuous_arithMean_uncurry : Continuous fun p : ℝ × ℝ ↦ arithMean p.1 p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ arithMean p.1 p.2) = fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2 from
    funext fun p ↦ arithMean_apply p.1 p.2]
  exact (continuous_fst.add continuous_snd).div_const 2

/-- Joint two-variable limit of `alg2EntropySlope` as $(T_-, T_+) \to (T, T)$ for $\Delta T > 0$,
$r > 0$, and $T > 0$. -/
theorem tendsto_uncurry_alg2EntropySlope_diag (cv : ℝ → ℝ) {Tmin ΔT r T : ℝ}
    (hΔT : 0 < ΔT) (hr : 0 < r) (hT : 0 < T) :
    Tendsto (Function.uncurry (alg2EntropySlope cv Tmin ΔT r))
      (𝓝 (T, T)) (𝓝 (uniformLinearInterp cv Tmin ΔT T / T)) := by
  have hopen : IsOpen {p : ℝ × ℝ | |p.2 - p.1| < r} :=
    isOpen_lt (continuous_snd.sub continuous_fst).abs continuous_const
  have heq : (fun p : ℝ × ℝ ↦
        uniformLinearInterp cv Tmin ΔT (arithMean p.1 p.2) / arithMean p.1 p.2) =ᶠ[𝓝 (T, T)]
      Function.uncurry (alg2EntropySlope cv Tmin ΔT r) := by
    filter_upwards [hopen.mem_nhds (by simpa using hr)] with p hp
    exact (alg2EntropySlope_of_lt cv Tmin ΔT hp).symm
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ ↦ uniformLinearInterp cv Tmin ΔT (arithMean p.1 p.2) / arithMean p.1 p.2)
      (T, T) :=
    ((continuous_uniformLinearInterp cv hΔT).comp
      continuous_arithMean_uncurry).continuousAt.div
      continuous_arithMean_uncurry.continuousAt (by simpa [arithMean_self] using hT.ne')
  simpa [arithMean_self] using hcont.tendsto.congr' heq

/-- Joint two-variable limit of `alg2EnergySlope` as $(T_-, T_+) \to (T, T)$ for $\Delta T > 0$
and $r > 0$. -/
theorem tendsto_uncurry_alg2EnergySlope_diag (εInt cv : ℝ → ℝ) {Tmin ΔT r : ℝ}
    (hΔT : 0 < ΔT) (hr : 0 < r) (T : ℝ) :
    Tendsto (Function.uncurry (alg2EnergySlope εInt cv Tmin ΔT r))
      (𝓝 (T, T)) (𝓝 (uniformLinearInterp cv Tmin ΔT T)) := by
  have hopen : IsOpen {p : ℝ × ℝ | |p.2 - p.1| < r} :=
    isOpen_lt (continuous_snd.sub continuous_fst).abs continuous_const
  have heq : (fun p : ℝ × ℝ ↦ uniformLinearInterp cv Tmin ΔT (arithMean p.1 p.2)) =ᶠ[𝓝 (T, T)]
      Function.uncurry (alg2EnergySlope εInt cv Tmin ΔT r) := by
    filter_upwards [hopen.mem_nhds (by simpa using hr)] with p hp
    exact (alg2EnergySlope_of_lt εInt cv Tmin ΔT hp).symm
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ ↦ uniformLinearInterp cv Tmin ΔT (arithMean p.1 p.2)) (T, T) :=
    ((continuous_uniformLinearInterp cv hΔT).comp continuous_arithMean_uncurry).continuousAt
  simpa [arithMean_self] using hcont.tendsto.congr' heq

/-- Consistency of `alg2FluxXCons` with the physical Euler flux `eulerFluxXCons` on all
conservative states with $\rho > 0$ and positive recovered temperature $T > 0$ when $r > 0$. -/
theorem isConsistentFlux_alg2FluxXCons (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ)
    (Tmin ΔT : ℝ) {r : ℝ} (hr : 0 < r) :
    NumericalAnalysis.SummationByParts.IsConsistentFlux
      {u : Fin 4 → ℝ | 0 < u 0 ∧ 0 < tempOfEnergy (consSpecificInternalEnergy u)}
      (eulerFluxXCons k m tempOfEnergy)
      (alg2FluxXCons k m εInt cv tempOfEnergy Tmin ΔT r) := by
  intro u ⟨hρ, hT⟩
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [alg2FluxXCons_apply, ecFluxXCons_zero, eulerFluxXCons_zero,
      Real.logarithmicMean_self hρ.le, arithMean_self]
  · simp only [alg2FluxXCons_apply, ecFluxXCons_one, eulerFluxXCons_one,
      Real.logarithmicMean_self hρ.le, arithMean_self, pressureAvg_self k m (u 0) hT.ne']
    ring
  · simp only [alg2FluxXCons_apply, ecFluxXCons_two, eulerFluxXCons_two,
      Real.logarithmicMean_self hρ.le, arithMean_self]
  · simp only [alg2FluxXCons_apply, ecFluxXCons_three, eulerFluxXCons_three, ecEnergyFlux_apply,
      Real.logarithmicMean_self hρ.le, arithMean_self, geomMean_self hT.le,
      pressureAvg_self k m (u 0) hT.ne', alg2EntropySlope_self cv Tmin ΔT hr,
      alg2EnergySlope_self εInt cv Tmin ΔT hr]
    rw [consSpecificInternalEnergy_apply, consVelX_apply, consVelY_apply]
    field_simp [hρ.ne', hT.ne']; ring

/-- Consistency of `alg2FluxYCons` with the physical Euler flux `eulerFluxYCons` on all
conservative states with $\rho > 0$ and positive recovered temperature $T > 0$ when $r > 0$. -/
theorem isConsistentFlux_alg2FluxYCons (k m : ℝ) (εInt cv tempOfEnergy : ℝ → ℝ)
    (Tmin ΔT : ℝ) {r : ℝ} (hr : 0 < r) :
    NumericalAnalysis.SummationByParts.IsConsistentFlux
      {u : Fin 4 → ℝ | 0 < u 0 ∧ 0 < tempOfEnergy (consSpecificInternalEnergy u)}
      (eulerFluxYCons k m tempOfEnergy)
      (alg2FluxYCons k m εInt cv tempOfEnergy Tmin ΔT r) := by
  intro u ⟨hρ, hT⟩
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [alg2FluxYCons_apply, ecFluxYCons_zero, eulerFluxYCons_zero,
      Real.logarithmicMean_self hρ.le, arithMean_self]
  · simp only [alg2FluxYCons_apply, ecFluxYCons_one, eulerFluxYCons_one,
      Real.logarithmicMean_self hρ.le, arithMean_self]
    ring
  · simp only [alg2FluxYCons_apply, ecFluxYCons_two, eulerFluxYCons_two,
      Real.logarithmicMean_self hρ.le, arithMean_self, pressureAvg_self k m (u 0) hT.ne']
    ring
  · simp only [alg2FluxYCons_apply, ecFluxYCons_three, eulerFluxYCons_three, ecEnergyFlux_apply,
      Real.logarithmicMean_self hρ.le, arithMean_self, geomMean_self hT.le,
      pressureAvg_self k m (u 0) hT.ne', alg2EntropySlope_self cv Tmin ΔT hr,
      alg2EnergySlope_self εInt cv Tmin ΔT hr]
    rw [consSpecificInternalEnergy_apply, consVelX_apply, consVelY_apply]
    field_simp [hρ.ne', hT.ne']; ring

/-- Unrepaired near-diagonal temperature formula
$\overline{T}_{\mathrm{printed}} = (T_+ - T_-) / 2$ using a minus sign instead of the arithmetic
mean $(T_- + T_+) / 2$. -/
def alg2MidpointPrinted (TL TR : ℝ) : ℝ := (TR - TL) / 2
theorem alg2MidpointPrinted_def : alg2MidpointPrinted = fun TL TR ↦ (TR - TL) / 2 := by rfl
@[simp, grind =] theorem alg2MidpointPrinted_apply (TL TR : ℝ) :
    alg2MidpointPrinted TL TR = (TR - TL) / 2 := by rfl

/-- Unrepaired entropy slope substituting `alg2MidpointPrinted` into the near-diagonal branch
$|T_+ - T_-| < r$. -/
def alg2EntropySlopePrinted (cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) : ℝ :=
  if |TR - TL| < r then
    uniformLinearInterp cv Tmin ΔT (alg2MidpointPrinted TL TR) / alg2MidpointPrinted TL TR
  else (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL)

theorem alg2EntropySlopePrinted_def (cv : ℝ → ℝ) (Tmin ΔT r : ℝ) :
    alg2EntropySlopePrinted cv Tmin ΔT r = fun TL TR ↦
      if |TR - TL| < r then
        uniformLinearInterp cv Tmin ΔT (alg2MidpointPrinted TL TR) / alg2MidpointPrinted TL TR
      else (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL) := by rfl

@[simp, grind =] theorem alg2EntropySlopePrinted_apply (cv : ℝ → ℝ) (Tmin ΔT r TL TR : ℝ) :
    alg2EntropySlopePrinted cv Tmin ΔT r TL TR =
      if |TR - TL| < r then
        uniformLinearInterp cv Tmin ΔT (alg2MidpointPrinted TL TR) / alg2MidpointPrinted TL TR
      else (tabulatedEntropy cv Tmin ΔT TR - tabulatedEntropy cv Tmin ΔT TL) / (TR - TL) := by rfl

/-- On any identical temperature pair $(T, T)$ with $r > 0$, the near-diagonal guard $|T - T| < r$
holds while `alg2MidpointPrinted T T = 0` vanishes. -/
theorem alg2MidpointPrinted_self_eq_zero (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |T - T| < r ∧ alg2MidpointPrinted T T = 0 := by simp [hr]

/-- Because `alg2MidpointPrinted T T = 0`, `alg2EntropySlopePrinted` evaluates to $0 \ne
c_{v,\mathrm{lin}}(T) / T$ on the diagonal whenever $r > 0$, $T > 0$, and
$c_{v,\mathrm{lin}}(T) \ne 0$, violating diagonal slope consistency. -/
theorem alg2EntropySlopePrinted_self_ne (cv : ℝ → ℝ) (Tmin ΔT : ℝ) {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hcv : uniformLinearInterp cv Tmin ΔT T ≠ 0) :
    alg2EntropySlopePrinted cv Tmin ΔT r T T ≠ uniformLinearInterp cv Tmin ΔT T / T := by
  have hzero : alg2EntropySlopePrinted cv Tmin ΔT r T T = 0 := by
    simp [alg2EntropySlopePrinted_apply, hr]
  rw [hzero]
  exact (div_ne_zero hcv hT.ne').symm

private lemma logarithmicMean_inv_eq_div_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logarithmicMean (1 / a) (1 / b) = Real.logarithmicMean a b / (a * b) := by
  by_cases hab : a = b
  · subst hab
    rw [Real.logarithmicMean_self (one_div_pos.mpr ha).le, Real.logarithmicMean_self ha.le]
    field_simp [ha.ne']
  · have hinv_ne : 1 / a ≠ 1 / b := fun h ↦ hab (by field_simp [ha.ne', hb.ne'] at h; linarith)
    have hlog_ne : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hab (Real.log_injOn_pos ha hb h)
    have hlog_eq : Real.log (1 / a) - Real.log (1 / b) = -(Real.log a - Real.log b) := by
      rw [Real.log_div one_ne_zero ha.ne', Real.log_div one_ne_zero hb.ne', Real.log_one]; ring
    rw [Real.logarithmicMean_of_pos_ne (one_div_pos.mpr ha) (one_div_pos.mpr hb) hinv_ne,
      Real.logarithmicMean_of_pos_ne ha hb hab, hlog_eq]
    field_simp [ha.ne', hb.ne', hlog_ne]; ring

private lemma chandrashekarBeta_caloricallyPerfect {k m cv : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hcv : 0 < cv) {q : Fin 4 → ℝ} (hρ : 0 < q 0) :
    NumericalAnalysis.SummationByParts.chandrashekarBeta ((cv + k / m) / cv)
        (CompressibleEuler.finToCons (d := 2) q) =
      (m / (2 * k)) * (1 / (consSpecificInternalEnergy q / cv)) := by
  rw [NumericalAnalysis.SummationByParts.chandrashekarBeta_def,
    CompressibleEuler.eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    internalEnergyOfCons_finToCons hρ.ne', finToCons_two_fst]
  by_cases he : consSpecificInternalEnergy q = 0
  · rw [he]; simp
  · field_simp [hk.ne', hm.ne', hcv.ne', hρ.ne', he]; ring

/-- Off-diagonal evaluation of `alg2EntropySlope` for constant specific heat $c_v$: whenever
$0 < T_{\min} \le T_-, T_+$, $\Delta T > 0$, $r > 0$, and $r \le |T_+ - T_-|$, `alg2EntropySlope`
equals $c_v / \mathrm{logarithmicMean}(T_-, T_+)$ with zero discretization error. -/
theorem alg2EntropySlope_const_eq_div_logarithmicMean {cv Tmin ΔT r TL TR : ℝ}
    (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hr_pos : 0 < r) (hTL : Tmin ≤ TL) (hTR : Tmin ≤ TR)
    (hr : r ≤ |TR - TL|) :
    alg2EntropySlope (fun _ ↦ cv) Tmin ΔT r TL TR = cv / Real.logarithmicMean TL TR := by
  have hTL_pos : 0 < TL := lt_of_lt_of_le hTmin hTL
  have hTR_pos : 0 < TR := lt_of_lt_of_le hTmin hTR
  have hsub_ne : TR - TL ≠ 0 := sub_ne_zero_of_le_abs_sub hr_pos hr
  have hne : TR ≠ TL := sub_ne_zero.mp hsub_ne
  have hlog_ne : Real.log TR - Real.log TL ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (Real.log_injOn_pos hTR_pos hTL_pos h)
  rw [alg2EntropySlope_of_le _ _ _ hr, tabulatedEntropy_const cv hTmin hΔT hTR,
    tabulatedEntropy_const cv hTmin hΔT hTL, Real.logarithmicMean_comm TL TR,
    Real.logarithmicMean_of_pos_ne hTR_pos hTL_pos hne, Real.log_div hTR_pos.ne' hTmin.ne',
    Real.log_div hTL_pos.ne' hTmin.ne']
  field_simp [hsub_ne, hlog_ne]; ring

/-- Off-diagonal evaluation of `alg2EnergySlope` for linear internal energy
$\varepsilon_{\mathrm{int}}(T) = c_v T$: when $\Delta T > 0$, $r > 0$, and $r \le |T_+ - T_-|$,
`alg2EnergySlope` equals $c_v$ identically. -/
theorem alg2EnergySlope_linear_eq_const {cv Tmin ΔT r TL TR : ℝ}
    (hΔT : 0 < ΔT) (hr_pos : 0 < r) (hr : r ≤ |TR - TL|) :
    alg2EnergySlope (fun T ↦ cv * T) (fun _ ↦ cv) Tmin ΔT r TL TR = cv := by
  have hsub_ne : TR - TL ≠ 0 := sub_ne_zero_of_le_abs_sub hr_pos hr
  have hlin : (fun T ↦ cv * T) = fun T ↦ cv * T + 0 := funext fun T ↦ (add_zero _).symm
  rw [alg2EnergySlope_of_le _ _ _ _ hr, hlin, uniformLinearInterp_affine cv 0 hΔT TR,
    uniformLinearInterp_affine cv 0 hΔT TL]
  field_simp [hsub_ne]; ring

private lemma ecEnergyFlux_const_cv_eq_chandrashekar {k m cv Tmin ΔT r : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hr_pos : 0 < r)
    (j : Fin 2) {qL qR : Fin 4 → ℝ} (hρL : 0 < qL 0) (hρR : 0 < qR 0)
    (hTL : Tmin ≤ consSpecificInternalEnergy qL / cv)
    (hTR : Tmin ≤ consSpecificInternalEnergy qR / cv)
    (hr : r ≤ |consSpecificInternalEnergy qR / cv - consSpecificInternalEnergy qL / cv|)
    (fRho fMx fMy : ℝ)
    (hmass : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) j
        (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).1 =
      fRho)
    (hmom0 : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) j
        (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).2.1
        0 = fMx)
    (hmom1 : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) j
        (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).2.1
        1 = fMy) :
    ecEnergyFlux fRho fMx fMy (consVelX qL) (consVelX qR) (consVelY qL) (consVelY qR)
        (consSpecificInternalEnergy qL) (consSpecificInternalEnergy qR)
        (consSpecificInternalEnergy qL / cv) (consSpecificInternalEnergy qR / cv)
        (alg2EntropySlope (fun _ ↦ cv) Tmin ΔT r
          (consSpecificInternalEnergy qL / cv) (consSpecificInternalEnergy qR / cv))
        (alg2EnergySlope (fun T ↦ cv * T) (fun _ ↦ cv) Tmin ΔT r
          (consSpecificInternalEnergy qL / cv) (consSpecificInternalEnergy qR / cv)) =
      (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) j
        (CompressibleEuler.finToCons (d := 2) qL)
        (CompressibleEuler.finToCons (d := 2) qR)).2.2 := by
  let TL := consSpecificInternalEnergy qL / cv
  let TR := consSpecificInternalEnergy qR / cv
  have hTL_pos : 0 < TL := lt_of_lt_of_le hTmin hTL
  have hTR_pos : 0 < TR := lt_of_lt_of_le hTmin hTR
  have hγ_sub : (cv + k / m) / cv - 1 = k / (m * cv) := by field_simp [hm.ne', hcv.ne']; ring
  have hm2k : 0 ≤ m / (2 * k) := div_nonneg hm.le (mul_pos two_pos hk).le
  have hln_pos : 0 < Real.logarithmicMean TL TR := Real.logarithmicMean_pos hTL_pos hTR_pos
  rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_energy, hmass, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    velocityOfCons_finToCons_zero, velocityOfCons_finToCons_one, hmom0, hmom1,
    norm_velocityOfCons_finToCons_sq, chandrashekarBeta_caloricallyPerfect hk hm hcv hρL,
    chandrashekarBeta_caloricallyPerfect hk hm hcv hρR]
  change ecEnergyFlux fRho fMx fMy (consVelX qL) (consVelX qR) (consVelY qL) (consVelY qR)
      (consSpecificInternalEnergy qL) (consSpecificInternalEnergy qR) TL TR
      (alg2EntropySlope (fun _ ↦ cv) Tmin ΔT r TL TR)
      (alg2EnergySlope (fun T ↦ cv * T) (fun _ ↦ cv) Tmin ΔT r TL TR) =
    fRho * (1 / (2 * ((cv + k / m) / cv - 1) *
        Real.logarithmicMean (m / (2 * k) * (1 / TL)) (m / (2 * k) * (1 / TR))) -
      4⁻¹ * (consVelX qL ^ 2 + consVelY qL ^ 2 + (consVelX qR ^ 2 + consVelY qR ^ 2))) +
      (fMx * (2⁻¹ * (consVelX qL + consVelX qR)) + fMy * (2⁻¹ * (consVelY qL + consVelY qR)))
  rw [Real.logarithmicMean_smul hm2k, logarithmicMean_inv_eq_div_mul hTL_pos hTR_pos, hγ_sub,
    ecEnergyFlux_apply, geomMean_sq hTL_pos.le hTR_pos.le,
    alg2EntropySlope_const_eq_div_logarithmicMean hTmin hΔT hr_pos hTL hTR hr,
    alg2EnergySlope_linear_eq_const hΔT hr_pos hr]
  have heL : consSpecificInternalEnergy qL = cv * TL := by dsimp only [TL]; field_simp [hcv.ne']
  have heR : consSpecificInternalEnergy qR = cv * TR := by dsimp only [TR]; field_simp [hcv.ne']
  rw [heL, heR]
  simp only [arithMean_apply]
  field_simp [hk.ne', hm.ne', hcv.ne', hTL_pos.ne', hTR_pos.ne', hln_pos.ne']
  ring

private lemma chandrashekarPressureAvg_caloricallyPerfect {k m cv : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) {qL qR : Fin 4 → ℝ}
    (hρL : 0 < qL 0) (hρR : 0 < qR 0) :
    NumericalAnalysis.SummationByParts.chandrashekarPressureAvg ((cv + k / m) / cv)
        (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR) =
      pressureAvg k m (qL 0) (qR 0)
        (consSpecificInternalEnergy qL / cv) (consSpecificInternalEnergy qR / cv) := by
  rw [NumericalAnalysis.SummationByParts.chandrashekarPressureAvg_def,
    chandrashekarBeta_caloricallyPerfect hk hm hcv hρL,
    chandrashekarBeta_caloricallyPerfect hk hm hcv hρR,
    finToCons_two_fst, finToCons_two_fst, pressureAvg_apply, arithMean_apply, arithMean_apply]
  field_simp [hk.ne', hm.ne']

/-- Calorically perfect exactness in the $x$ direction: for
$\varepsilon_{\mathrm{int}}(T) = c_v T$ with constant $c_v > 0$, $k > 0$, $m > 0$, $T_{\min} > 0$,
$\Delta T > 0$, and $r > 0$, on any two admissible conservative states whose temperatures
$T_-, T_+ \ge T_{\min}$ satisfy $|T_+ - T_-| \ge r$, `alg2FluxXCons` coincides identically with
`chandrashekarEulerFluxFin ((cv + k / m) / cv) 0 qL qR` for arbitrary step size $\Delta T > 0$. -/
theorem alg2FluxXCons_const_cv_eq_chandrashekar {k m cv Tmin ΔT r : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hr_pos : 0 < r)
    {qL qR : Fin 4 → ℝ}
    (hqL : qL ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hqR : qR ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hTL : Tmin ≤ consSpecificInternalEnergy qL / cv)
    (hTR : Tmin ≤ consSpecificInternalEnergy qR / cv)
    (hr : r ≤ |consSpecificInternalEnergy qR / cv - consSpecificInternalEnergy qL / cv|) :
    alg2FluxXCons k m (fun T ↦ cv * T) (fun _ ↦ cv) (fun e ↦ e / cv) Tmin ΔT r qL qR =
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin
        ((cv + k / m) / cv) 0 qL qR := by
  obtain ⟨uL', huL', rfl⟩ := hqL
  obtain ⟨uR', huR', rfl⟩ := hqR
  have hρL : 0 < CompressibleEuler.consToFin uL' 0 := by simpa using huL'.1
  have hρR : 0 < CompressibleEuler.consToFin uR' 0 := by simpa using huR'.1
  set qL := CompressibleEuler.consToFin uL'
  set qR := CompressibleEuler.consToFin uR'
  have hpAvg := chandrashekarPressureAvg_caloricallyPerfect hk hm hcv hρL hρR
  have hmass : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) 0
      (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).1 =
      Real.logarithmicMean (qL 0) (qR 0) * arithMean (consVelX qL) (consVelX qR) := by
    rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_fst, finToCons_two_fst,
      finToCons_two_fst, velocityOfCons_finToCons_zero, velocityOfCons_finToCons_zero,
      arithMean_apply]; ring
  have hmom0 : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) 0
      (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).2.1 0 =
      Real.logarithmicMean (qL 0) (qR 0) * arithMean (consVelX qL) (consVelX qR) *
        arithMean (consVelX qL) (consVelX qR) +
        pressureAvg k m (qL 0) (qR 0)
          (consSpecificInternalEnergy qL / cv) (consSpecificInternalEnergy qR / cv) := by
    rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_momentum, hmass, hpAvg]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one,
      velocityOfCons_finToCons_zero, arithMean_apply]; ring
  have hmom1 : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) 0
      (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).2.1 1 =
      Real.logarithmicMean (qL 0) (qR 0) * arithMean (consVelX qL) (consVelX qR) *
        arithMean (consVelY qL) (consVelY qR) := by
    rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_momentum, hmass]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_eq_of_ne 2 (show (1 : Fin 2) ≠ 0 by decide), mul_zero, add_zero,
      velocityOfCons_finToCons_one, arithMean_apply]; ring
  refine fin4_ext ?_ ?_ ?_ ?_
  · rw [alg2FluxXCons_apply, ecFluxXCons_zero,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      CompressibleEuler.consToFin_zero_idx, hmass]
  · rw [alg2FluxXCons_apply, ecFluxXCons_one,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      show (1 : Fin 4) = (0 : Fin 2).castSucc.succ from rfl,
      CompressibleEuler.consToFin_momentum_idx, hmom0]
  · rw [alg2FluxXCons_apply, ecFluxXCons_two,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      show (2 : Fin 4) = (1 : Fin 2).castSucc.succ from rfl,
      CompressibleEuler.consToFin_momentum_idx, hmom1]
  · rw [alg2FluxXCons_apply, ecFluxXCons_three,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      show (3 : Fin 4) = Fin.last 3 from rfl, CompressibleEuler.consToFin_last_idx]
    exact ecEnergyFlux_const_cv_eq_chandrashekar hk hm hcv hTmin hΔT hr_pos 0 hρL hρR
      hTL hTR hr _ _ _ hmass hmom0 hmom1

/-- Calorically perfect exactness in the $y$ direction: under the same hypotheses as
`alg2FluxXCons_const_cv_eq_chandrashekar`, `alg2FluxYCons` coincides identically with
`chandrashekarEulerFluxFin ((cv + k / m) / cv) 1 qL qR` for arbitrary step size $\Delta T > 0$. -/
theorem alg2FluxYCons_const_cv_eq_chandrashekar {k m cv Tmin ΔT r : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTmin : 0 < Tmin) (hΔT : 0 < ΔT) (hr_pos : 0 < r)
    {qL qR : Fin 4 → ℝ}
    (hqL : qL ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hqR : qR ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hTL : Tmin ≤ consSpecificInternalEnergy qL / cv)
    (hTR : Tmin ≤ consSpecificInternalEnergy qR / cv)
    (hr : r ≤ |consSpecificInternalEnergy qR / cv - consSpecificInternalEnergy qL / cv|) :
    alg2FluxYCons k m (fun T ↦ cv * T) (fun _ ↦ cv) (fun e ↦ e / cv) Tmin ΔT r qL qR =
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin
        ((cv + k / m) / cv) 1 qL qR := by
  obtain ⟨uL', huL', rfl⟩ := hqL
  obtain ⟨uR', huR', rfl⟩ := hqR
  have hρL : 0 < CompressibleEuler.consToFin uL' 0 := by simpa using huL'.1
  have hρR : 0 < CompressibleEuler.consToFin uR' 0 := by simpa using huR'.1
  set qL := CompressibleEuler.consToFin uL'
  set qR := CompressibleEuler.consToFin uR'
  have hpAvg := chandrashekarPressureAvg_caloricallyPerfect hk hm hcv hρL hρR
  have hmass : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) 1
      (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).1 =
      Real.logarithmicMean (qL 0) (qR 0) * arithMean (consVelY qL) (consVelY qR) := by
    rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_fst, finToCons_two_fst,
      finToCons_two_fst, velocityOfCons_finToCons_one, velocityOfCons_finToCons_one,
      arithMean_apply]; ring
  have hmom0 : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) 1
      (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).2.1 0 =
      Real.logarithmicMean (qL 0) (qR 0) * arithMean (consVelY qL) (consVelY qR) *
        arithMean (consVelX qL) (consVelX qR) := by
    rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_momentum, hmass]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_eq_of_ne 2 (show (0 : Fin 2) ≠ 1 by decide), mul_zero, add_zero,
      velocityOfCons_finToCons_zero, arithMean_apply]; ring
  have hmom1 : (NumericalAnalysis.SummationByParts.chandrashekarEulerFlux ((cv + k / m) / cv) 1
      (CompressibleEuler.finToCons (d := 2) qL) (CompressibleEuler.finToCons (d := 2) qR)).2.1 1 =
      Real.logarithmicMean (qL 0) (qR 0) * arithMean (consVelY qL) (consVelY qR) *
        arithMean (consVelY qL) (consVelY qR) +
        pressureAvg k m (qL 0) (qR 0)
          (consSpecificInternalEnergy qL / cv) (consSpecificInternalEnergy qR / cv) := by
    rw [NumericalAnalysis.SummationByParts.chandrashekarEulerFlux_momentum, hmass, hpAvg]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one,
      velocityOfCons_finToCons_one, arithMean_apply]; ring
  refine fin4_ext ?_ ?_ ?_ ?_
  · rw [alg2FluxYCons_apply, ecFluxYCons_zero,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      CompressibleEuler.consToFin_zero_idx, hmass]
  · rw [alg2FluxYCons_apply, ecFluxYCons_one,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      show (1 : Fin 4) = (0 : Fin 2).castSucc.succ from rfl,
      CompressibleEuler.consToFin_momentum_idx, hmom0]
  · rw [alg2FluxYCons_apply, ecFluxYCons_two,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      show (2 : Fin 4) = (1 : Fin 2).castSucc.succ from rfl,
      CompressibleEuler.consToFin_momentum_idx, hmom1]
  · rw [alg2FluxYCons_apply, ecFluxYCons_three,
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin_apply,
      show (3 : Fin 4) = Fin.last 3 from rfl, CompressibleEuler.consToFin_last_idx]
    exact ecEnergyFlux_const_cv_eq_chandrashekar hk hm hcv hTmin hΔT hr_pos 1 hρL hρR
      hTL hTR hr _ _ _ hmass hmom0 hmom1

end

end Papers.arxiv_2403_16882

end

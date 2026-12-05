module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.ProportionalMoments
public import Papers.arxiv_2405_06123.SpecialCasesYMitscherlich

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 7 Cases (I)–(II): Korf and Mitscherlich Models for `Y(t)` (`arXiv:2405.06123v1`)

This module formalizes Section 7 Case (I) (classical Korf growth model for `Y(t)`), publicly
re-exports Case (II) (Mitscherlich growth model from `SpecialCasesYMitscherlich`), and verifies
all Case (I) rows of Table 4 (`\label{tab:Tabella11}`) in Di Crescenzo and Paraggio
(`arXiv:2405.06123v1`) under standard Lean axioms:

1. **Inactivity Rate and Cumulative Intensity (`korfFactor`, `korfCumInact`, `korfInactRate`)**:
   Continuity on `[0, ∞)` via the right-hand limit `t^r exp(-c t^(-β)) → 0` as `t → 0⁺`,
   nonnegativity, strict positivity for `t > 0`, and exact integral evaluation `cumInact_korf`.
2. **Closed-Form Moments and Dispersion**:
   `meanY_korf`, `meanX_korf`, `varX_korf`, `fanoX_korf`, and `cvX_korf` with an explicit
   `canonicalMeasure` counterexample refuting Table 4 L1230's `1 / (j(ρ - 1) √(...))` formula.
3. **Sharp Mean-Comparison and Underdispersion Regimes**:
   `tildeTimeKorf`, `meanY_lt_meanX_korf_of_ge` (`ρ ≥ 3/2`), `meanY_lt_meanX_korf_iff`
   (`1 < ρ < 3/2`, iff `t < t̃`), `underdispTimeKorf`, `isUnderdispersed_X_korf_iff` (`t < t̃`),
   and `eventually_isUnderdispersed_X_korf_nhdsGT_zero`, together with `canonicalMeasure`
   counterexamples refuting Table 4 L1218 (`3/2 < ρ ≤ 2`, `t ≥ t̃`), L1230 (`t ≥ t̃`), and
   L1209 prose ("large `t`", "overdispersed for `t` close to `0`").
4. **Table 4 Asymptotic Limits (`t → +∞`, `α → 0⁺`, `α → +∞`, `β → 0⁺`, `β → +∞`)**:
   All six observables including finite `Var_Y`, exact `r` limits (`(1 - j + ρ + jρ - ρ log 4) /
   (j(ρ - 1))` and `(j - 1) / j`), the `0 < t < 1` divergence from Table 4 as `β → +∞`, and
   `canonicalMeasure` counterexamples refuting Table 4 L1245, L1246, and L1243/L1244/L1247 `r`.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 7 (`\label{Sec:special-cases}`),
  Cases (I)–(II) and Table 4 (`\label{tab:Tabella11}`, L1142–L1256).

## Formalization notes

* **Table 4 L1230 (`σ_X(t; j)`)**: true `σ_X` equals
  `√((ρ + 1) / (j (ρ - 1) (1 + exp((α/β) t^(-β)))))`, not
  `1 / (j (ρ - 1) √(1 + exp((α/β) t^(-β))))` (`erratum_korf_cvX_counterexample`).
* **Table 4 L1218 and L1209 prose (`m_X > m_Y`)**: `m_X > m_Y` holds for all `t ≥ 0` when
  `3/2 ≤ ρ`, and iff `t < t̃` (not `t ≥ t̃`, nor for `3/2 < ρ ≤ 2`, nor for large `t`) when
  `1 < ρ < 3/2` (`erratum_korf_mean_comparison_counterexample`).
* **Table 4 L1230 and L1209 prose (underdispersion)**: `X(t)` is underdispersed iff `t < t̃`
  (including `t = 0` and a right neighborhood of `0`, not `t ≥ t̃` nor overdispersed near `0`;
  `erratum_korf_underdispersion_counterexample`).
* **Table 4 L1243–L1247 (`r(t; j)` limits and `β → +∞`)**: true `r` limits are `(j - 1) / j`
  (`α → +∞`, `β → 0⁺`, `β → +∞` with `0 < t < 1`) and `(1 - j + ρ + jρ - ρ log 4) / (j(ρ - 1))`
  (`t → +∞`, `α → 0⁺`, `β → +∞` with `t ≥ 1`), refuting L1245, L1246, and the `j - 1` sign in
  L1243/L1244/L1247 (`erratum_korf_corrIndex_alpha_atTop_counterexample`,
  `erratum_korf_corrIndex_beta_zero_counterexample`,
  `erratum_korf_corrIndex_large_limit_counterexample`).
-/

public section

open MeasureTheory Filter Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_06123

/-! ### 1. Korf factor, inactivity rate, cumulative intensity, and continuity on `[0, ∞)` -/

section KorfRates

/-- Auxiliary Korf growth factor `exp(-(α / β) t^{-β})` for `t > 0` and `0` for `t ≤ 0`. -/
noncomputable def korfFactor (alpha beta t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(alpha / beta) * t ^ (-beta)) else 0

/-- Unapplied definitional unfolding of `korfFactor`. -/
theorem korfFactor_def (alpha beta : ℝ) :
    korfFactor alpha beta = fun t ↦
      if 0 < t then Real.exp (-(alpha / beta) * t ^ (-beta)) else 0 := by rfl

/-- Pointwise evaluation of `korfFactor`. -/
@[simp, grind =]
theorem korfFactor_apply (alpha beta t : ℝ) :
    korfFactor alpha beta t =
      if 0 < t then Real.exp (-(alpha / beta) * t ^ (-beta)) else 0 := by rfl

/-- Evaluation of `korfFactor` for `t > 0`. -/
theorem korfFactor_of_pos (alpha beta : ℝ) {t : ℝ} (ht : 0 < t) :
    korfFactor alpha beta t = Real.exp (-(alpha / beta) * t ^ (-beta)) := by
  rw [korfFactor_apply, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Initial value `korfFactor alpha beta 0 = 0`. -/
theorem korfFactor_zero (alpha beta : ℝ) : korfFactor alpha beta 0 = 0 := by
  simp [korfFactor_apply]

/-- Evaluation of `korfFactor` for `t ≤ 0`. -/
theorem korfFactor_of_nonpos (alpha beta : ℝ) {t : ℝ} (ht : t ≤ 0) :
    korfFactor alpha beta t = 0 := by
  rw [korfFactor_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim]

/-- Strict positivity of `korfFactor` for `t > 0`. -/
theorem korfFactor_pos (alpha beta : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < korfFactor alpha beta t := by
  rw [korfFactor_of_pos alpha beta ht]
  exact Real.exp_pos _

/-- Nonnegativity of `korfFactor` everywhere on `ℝ`. -/
theorem korfFactor_nonneg (alpha beta t : ℝ) : 0 ≤ korfFactor alpha beta t := by
  by_cases ht : 0 < t
  · exact (korfFactor_pos alpha beta ht).le
  · rw [korfFactor_apply, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]

/-- Upper bound `korfFactor alpha beta t < 1` when `α, β > 0`. -/
theorem korfFactor_lt_one {alpha beta : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta) (t : ℝ) :
    korfFactor alpha beta t < 1 := by
  by_cases ht : 0 < t
  · rw [korfFactor_of_pos alpha beta ht, Real.exp_lt_one_iff]
    have hp : 0 < t ^ (-beta) := Real.rpow_pos_of_pos ht (-beta)
    have hq : 0 < alpha / beta := div_pos halpha hbeta
    nlinarith
  · rw [korfFactor_of_nonpos alpha beta (not_lt.mp ht)]
    exact zero_lt_one

/-- Cumulative Korf inactivity intensity
`M(t) = (1 / (ρ - 1)) log (1 + korfFactor alpha beta t)`. -/
noncomputable def korfCumInact (rho alpha beta t : ℝ) : ℝ :=
  (1 / (rho - 1)) * Real.log (1 + korfFactor alpha beta t)

/-- Unapplied definitional unfolding of `korfCumInact`. -/
theorem korfCumInact_def (rho alpha beta : ℝ) :
    korfCumInact rho alpha beta = fun t ↦
      (1 / (rho - 1)) * Real.log (1 + korfFactor alpha beta t) := by rfl

/-- Pointwise evaluation of `korfCumInact`. -/
@[simp, grind =]
theorem korfCumInact_apply (rho alpha beta t : ℝ) :
    korfCumInact rho alpha beta t =
      (1 / (rho - 1)) * Real.log (1 + korfFactor alpha beta t) := by rfl

/-- Initial value `korfCumInact rho alpha beta 0 = 0`. -/
theorem korfCumInact_zero (rho alpha beta : ℝ) : korfCumInact rho alpha beta 0 = 0 := by
  simp [korfCumInact_apply]

/-- Strict positivity of `korfCumInact` for `t > 0` when `1 < ρ`. -/
theorem korfCumInact_pos {rho : ℝ} (hrho : 1 < rho) (alpha beta : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < korfCumInact rho alpha beta t := by
  rw [korfCumInact_apply]
  have h1 : 1 < 1 + korfFactor alpha beta t := by linarith [korfFactor_pos alpha beta ht]
  exact mul_pos (one_div_pos.mpr (sub_pos.mpr hrho)) (Real.log_pos h1)

/-- Nonnegativity of `korfCumInact` when `1 < ρ`. -/
theorem korfCumInact_nonneg {rho : ℝ} (hrho : 1 < rho) (alpha beta t : ℝ) :
    0 ≤ korfCumInact rho alpha beta t := by
  rw [korfCumInact_apply]
  have h1 : 1 ≤ 1 + korfFactor alpha beta t := by linarith [korfFactor_nonneg alpha beta t]
  exact mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hrho).le) (Real.log_nonneg h1)

/-- Per-capita Korf inactivity rate `μ(t)` yielding `m_Y(t; j) = (j / (ρ - 1)) exp(-(α/β) t^{-β})`
for `t > 0` under proportional intensities `λ(t) = ρ μ(t)`. -/
noncomputable def korfInactRate (rho alpha beta t : ℝ) : ℝ :=
  if 0 < t then alpha * t ^ (-beta - 1) * korfFactor alpha beta t /
    ((rho - 1) * (1 + korfFactor alpha beta t)) else 0

/-- Unapplied definitional unfolding of `korfInactRate`. -/
theorem korfInactRate_def (rho alpha beta : ℝ) :
    korfInactRate rho alpha beta = fun t ↦
      if 0 < t then alpha * t ^ (-beta - 1) * korfFactor alpha beta t /
        ((rho - 1) * (1 + korfFactor alpha beta t)) else 0 := by rfl

/-- Pointwise evaluation of `korfInactRate`. -/
@[simp, grind =]
theorem korfInactRate_apply (rho alpha beta t : ℝ) :
    korfInactRate rho alpha beta t =
      if 0 < t then alpha * t ^ (-beta - 1) * korfFactor alpha beta t /
        ((rho - 1) * (1 + korfFactor alpha beta t)) else 0 := by rfl

/-- Initial value `korfInactRate rho alpha beta 0 = 0`. -/
theorem korfInactRate_zero (rho alpha beta : ℝ) : korfInactRate rho alpha beta 0 = 0 := by
  simp [korfInactRate_apply]

/-- Evaluation of `korfInactRate` for `t > 0`. -/
theorem korfInactRate_of_pos (rho alpha beta : ℝ) {t : ℝ} (ht : 0 < t) :
    korfInactRate rho alpha beta t = alpha * t ^ (-beta - 1) * korfFactor alpha beta t /
      ((rho - 1) * (1 + korfFactor alpha beta t)) := by
  rw [korfInactRate_apply, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Strict positivity of `korfInactRate` for `t > 0` when `1 < ρ` and `0 < α`. -/
theorem korfInactRate_pos {rho alpha : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (beta : ℝ)
    {t : ℝ} (ht : 0 < t) :
    0 < korfInactRate rho alpha beta t := by
  rw [korfInactRate_of_pos rho alpha beta ht]
  have h1 : 0 < t ^ (-beta - 1) := Real.rpow_pos_of_pos ht _
  have h2 : 0 < korfFactor alpha beta t := korfFactor_pos alpha beta ht
  have h3 : 0 < (rho - 1) * (1 + korfFactor alpha beta t) :=
    mul_pos (sub_pos.mpr hrho) (by linarith)
  positivity

/-- Nonnegativity of `korfInactRate` everywhere on `ℝ` when `1 < ρ` and `0 < α`. -/
theorem korfInactRate_nonneg {rho alpha : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (beta t : ℝ) :
    0 ≤ korfInactRate rho alpha beta t := by
  by_cases ht : 0 < t
  · exact (korfInactRate_pos hrho halpha beta ht).le
  · rw [korfInactRate_apply, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]

private lemma tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero {c beta : ℝ} (hc : 0 < c)
    (hbeta : 0 < beta) (r : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ r * Real.exp (-c * t ^ (-beta))) (𝓝[>] 0) (𝓝 0) := by
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-beta)) (𝓝[>] 0) atTop := by
    have hcomp : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ beta) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop hbeta).comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
      fun t (ht : 0 < t) ↦ by rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]))
  have hu : Tendsto (fun t : ℝ ↦ c * t ^ (-beta)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hc hrpow
  let m : ℕ := Nat.ceil (max (-r / beta) 0)
  have hm_ge : -r / beta ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have htop : Tendsto (fun t : ℝ ↦ c⁻¹ ^ m * ((c * t ^ (-beta)) ^ m *
      Real.exp (-(c * t ^ (-beta))))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hinv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
  have hge1 : 1 ≤ t ^ (-beta) := by
    rw [Real.rpow_neg ht.1.le, ← Real.inv_rpow ht.1.le]
    exact Real.one_le_rpow hinv_gt.le hbeta.le
  have hrew : t ^ r = (t ^ (-beta)) ^ (-r / beta) := by
    rw [← Real.rpow_mul ht.1.le]
    congr 1; field_simp [hbeta.ne']
  have hpow_le : t ^ r ≤ (t ^ (-beta)) ^ m := by
    rw [hrew, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hge1 hm_ge
  have hmul_eq : (t ^ (-beta)) ^ m = c⁻¹ ^ m * (c * t ^ (-beta)) ^ m := by
    rw [← mul_pow]; congr 1; field_simp [hc.ne']
  rw [← mul_assoc, ← hmul_eq, show -c * t ^ (-beta) = -(c * t ^ (-beta)) by ring]
  exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le

private lemma tendsto_korfFactor_nhdsGT_zero {alpha beta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) :
    Tendsto (korfFactor alpha beta) (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero (div_pos halpha hbeta) hbeta 0
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
    fun t (ht : 0 < t) ↦ by rw [korfFactor_of_pos alpha beta ht, Real.rpow_zero, one_mul]))

/-- Continuity of `korfFactor` on `[0, ∞)` when `α, β > 0`. -/
theorem continuousOn_korfFactor {alpha beta : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta) :
    ContinuousOn (korfFactor alpha beta) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
  · have hIci : Set.Ici (0 : ℝ) = insert (0 : ℝ) (Set.Ioi 0) := by
      ext y; simp [le_iff_lt_or_eq, or_comm, eq_comm]
    rw [ContinuousWithinAt, hIci, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ 0,
      by rw [korfFactor_zero]; exact tendsto_korfFactor_nhdsGT_zero halpha hbeta⟩
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-(alpha / beta) * t ^ (-beta))) x :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hx_pos.ne')))
    refine (hcont.continuousWithinAt.mono (Set.subset_univ _)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos))
        fun t (ht : 0 < t) ↦ korfFactor_of_pos alpha beta ht)
      (korfFactor_of_pos alpha beta hx_pos)

/-- Continuity of `korfCumInact` on `[0, ∞)` when `α, β > 0`. -/
theorem continuousOn_korfCumInact (rho : ℝ) {alpha beta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) :
    ContinuousOn (korfCumInact rho alpha beta) (Set.Ici 0) :=
  continuousOn_const.mul ((continuousOn_const.add (continuousOn_korfFactor halpha hbeta)).log
    fun t _ ↦ by dsimp; linarith [korfFactor_nonneg alpha beta t])

/-- Continuity of `korfInactRate` on `[0, ∞)` when `1 < ρ` and `α, β > 0`. -/
theorem continuousOn_korfInactRate {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) :
    ContinuousOn (korfInactRate rho alpha beta) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
  · have hIci : Set.Ici (0 : ℝ) = insert (0 : ℝ) (Set.Ioi 0) := by
      ext y; simp [le_iff_lt_or_eq, or_comm, eq_comm]
    have hnum : Tendsto (fun t : ℝ ↦ alpha * (t ^ (-beta - 1) *
        Real.exp (-(alpha / beta) * t ^ (-beta)))) (𝓝[>] 0) (𝓝 (alpha * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero (div_pos halpha hbeta) hbeta (-beta - 1))
    rw [mul_zero] at hnum
    have hden : Tendsto (fun t : ℝ ↦ (rho - 1) * (1 + korfFactor alpha beta t)) (𝓝[>] 0)
        (𝓝 ((rho - 1) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_korfFactor_nhdsGT_zero halpha hbeta))
    have hden0 : (rho - 1) * (1 + (0 : ℝ)) ≠ 0 := by linarith
    have hlim : Tendsto (korfInactRate rho alpha beta) (𝓝[>] 0) (𝓝 0) := by
      have hdiv := hnum.div hden hden0
      rw [zero_div] at hdiv
      refine hdiv.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
        fun t (ht : 0 < t) ↦ by
          dsimp only [Pi.div_apply]
          rw [korfInactRate_of_pos rho alpha beta ht, korfFactor_of_pos alpha beta ht]
          ring))
    rw [ContinuousWithinAt, hIci, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ 0, by rw [korfInactRate_zero]; exact hlim⟩
  · have hc_num : ContinuousAt (fun t : ℝ ↦ alpha * t ^ (-beta - 1) * korfFactor alpha beta t) x :=
      ((continuousAt_const.mul (continuousAt_id.rpow continuousAt_const
        (Or.inl hx_pos.ne'))).mul
        ((continuousOn_korfFactor halpha hbeta x hx_pos.le).continuousAt
          (Ici_mem_nhds hx_pos)))
    have hc_den : ContinuousAt (fun t : ℝ ↦ (rho - 1) * (1 + korfFactor alpha beta t)) x :=
      continuousAt_const.mul (continuousAt_const.add
        ((continuousOn_korfFactor halpha hbeta x hx_pos.le).continuousAt (Ici_mem_nhds hx_pos)))
    have hden0 : (rho - 1) * (1 + korfFactor alpha beta x) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hrho).ne' (by linarith [korfFactor_nonneg alpha beta x])
    refine ((hc_num.div hc_den hden0).continuousWithinAt.mono
      (Set.subset_univ _)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos))
        fun t (ht : 0 < t) ↦ korfInactRate_of_pos rho alpha beta ht)
      (korfInactRate_of_pos rho alpha beta hx_pos)

/-- Exact cumulative inactivity intensity for the Korf model on `[0, ∞)`:
`cumInact (korfInactRate rho alpha beta) t = korfCumInact rho alpha beta t`. -/
theorem cumInact_korf {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (korfInactRate rho alpha beta) t = korfCumInact rho alpha beta t := by
  have hcont : ContinuousOn (korfCumInact rho alpha beta) (Set.Icc 0 t) :=
    (continuousOn_korfCumInact rho halpha hbeta).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (korfCumInact rho alpha beta) (korfInactRate rho alpha beta s) s :=
    fun s hs ↦ by
      have hrpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (-beta)) (-beta * s ^ (-beta - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
      have hexp_arg : HasDerivAt (fun τ : ℝ ↦ -(alpha / beta) * τ ^ (-beta))
          (alpha * s ^ (-beta - 1)) s :=
        (hrpow.const_mul (-(alpha / beta))).congr_deriv (by field_simp [hbeta.ne'])
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(alpha / beta) * τ ^ (-beta)))
          (Real.exp (-(alpha / beta) * s ^ (-beta)) * (alpha * s ^ (-beta - 1))) s :=
        hexp_arg.exp
      have harg_ne : 1 + Real.exp (-(alpha / beta) * s ^ (-beta)) ≠ 0 := by positivity
      have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
      have hg : HasDerivAt
          (fun τ : ℝ ↦ (1 / (rho - 1)) * Real.log (1 + Real.exp (-(alpha / beta) * τ ^ (-beta))))
          (korfInactRate rho alpha beta s) s := by
        refine (((hexp.const_add 1).log harg_ne).const_mul (1 / (rho - 1))).congr_deriv ?_
        rw [korfInactRate_of_pos rho alpha beta hs.1, korfFactor_of_pos alpha beta hs.1]
        field_simp
      exact hg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs.1)
        fun τ hτ ↦ by rw [korfCumInact_apply, korfFactor_of_pos alpha beta hτ])
  have hint : IntervalIntegrable (korfInactRate rho alpha beta) volume 0 t :=
    ((continuousOn_korfInactRate hrho halpha hbeta).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [cumInact_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint,
    korfCumInact_zero, sub_zero]

/-- Exponential identity `exp ((ρ - 1) M(t)) = 1 + korfFactor alpha beta t` for `t ≥ 0`. -/
theorem exp_korfCumInact {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((rho - 1) * cumInact (korfInactRate rho alpha beta) t) =
      1 + korfFactor alpha beta t := by
  rw [cumInact_korf hrho halpha hbeta ht, korfCumInact_apply]
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have harg : 0 < 1 + korfFactor alpha beta t := by linarith [korfFactor_nonneg alpha beta t]
  rw [← mul_assoc, mul_one_div_cancel hr1, one_mul, Real.exp_log harg]

end KorfRates

/-! ### 2. Closed-form Korf moments, CV, mean comparison, and underdispersion -/

section KorfMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expected number of inactives `m_Y(t; j) = (j / (ρ - 1)) * korfFactor α β t` for
`t ≥ 0`. -/
theorem meanY_korf_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) / (rho - 1) * korfFactor alpha beta t := by
  have hcont := continuousOn_korfInactRate hrho halpha hbeta
  have hnn : ∀ s ≥ 0, 0 ≤ korfInactRate rho alpha beta s := fun s _ ↦
    korfInactRate_nonneg hrho halpha beta s
  rw [meanY_prop P X Y (rho := rho) (by linarith) hcont hnn j ht,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim),
    exp_korfCumInact hrho halpha hbeta ht]
  ring

/-- Conditional expected number of inactives `m_Y(t; j) = (j / (ρ - 1)) exp(-(α/β) t^{-β})`
for `t > 0` (Table 4 Case (I), L1218). -/
theorem meanY_korf (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 < t) :
    meanY P Y t = (j : ℝ) / (rho - 1) * Real.exp (-(alpha / beta) * t ^ (-beta)) := by
  rw [meanY_korf_eq P X Y hrho halpha hbeta j ht.le, korfFactor_of_pos alpha beta ht]

/-- Initial conditional mean `m_Y(0; j) = 0` for the Korf model. -/
theorem meanY_korf_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j] :
    meanY P Y 0 = 0 := by
  rw [meanY_korf_eq P X Y hrho halpha hbeta j le_rfl, korfFactor_zero, mul_zero]

/-- Conditional expected number of spreaders `m_X(t; j) = j (1 + korfFactor α β t)` for
`t ≥ 0`. -/
theorem meanX_korf_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * (1 + korfFactor alpha beta t) := by
  have hcont := continuousOn_korfInactRate hrho halpha hbeta
  have hnn : ∀ s ≥ 0, 0 ≤ korfInactRate rho alpha beta s := fun s _ ↦
    korfInactRate_nonneg hrho halpha beta s
  rw [meanX_prop P X Y (rho := rho) (by linarith) hcont hnn j ht,
    exp_korfCumInact hrho halpha hbeta ht]

/-- Conditional expected number of spreaders `m_X(t; j) = j (1 + exp(-(α/β) t^{-β}))` for
`t > 0`. -/
theorem meanX_korf (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 < t) :
    meanX P X t = (j : ℝ) * (1 + Real.exp (-(alpha / beta) * t ^ (-beta))) := by
  rw [meanX_korf_eq P X Y hrho halpha hbeta j ht.le, korfFactor_of_pos alpha beta ht]

/-- Initial conditional mean `m_X(0; j) = j` for the Korf model. -/
theorem meanX_korf_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j] :
    meanX P X 0 = (j : ℝ) := by
  rw [meanX_korf_eq P X Y hrho halpha hbeta j le_rfl, korfFactor_zero, add_zero, mul_one]

/-- Conditional variance `Var_X(t; j)` for the Korf model (`t ≥ 0`). -/
theorem varX_korf (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (j : ℝ) * (rho + 1) / (rho - 1) * (1 + korfFactor alpha beta t) *
      korfFactor alpha beta t := by
  have hcont := continuousOn_korfInactRate hrho halpha hbeta
  have hnn : ∀ s ≥ 0, 0 ≤ korfInactRate rho alpha beta s := fun s _ ↦
    korfInactRate_nonneg hrho halpha beta s
  rw [varX_prop P X Y (rho := rho) (by linarith) hcont hnn j ht,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim),
    exp_korfCumInact hrho halpha hbeta ht]
  ring

/-- Closed-form Fano factor `D_X(t; j) = ((ρ + 1) / (ρ - 1)) * korfFactor α β t` (`t ≥ 0`). -/
theorem fanoX_korf_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (rho + 1) / (rho - 1) * korfFactor alpha beta t := by
  have hcont := continuousOn_korfInactRate hrho halpha hbeta
  have hnn : ∀ s ≥ 0, 0 ≤ korfInactRate rho alpha beta s := fun s _ ↦
    korfInactRate_nonneg hrho halpha beta s
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hcont hnn hj ht,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim),
    exp_korfCumInact hrho halpha hbeta ht]
  ring

/-- Closed-form Fano factor `D_X(t; j) = ((ρ + 1) / (ρ - 1)) exp(-(α/β) t^{-β})` for `t > 0`
(Table 4 Case (I), L1230). -/
theorem fanoX_korf (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 < t) :
    fanoX P X t = (rho + 1) / (rho - 1) * Real.exp (-(alpha / beta) * t ^ (-beta)) := by
  rw [fanoX_korf_eq P X Y hrho halpha hbeta hj ht.le, korfFactor_of_pos alpha beta ht]

/-- Sharp closed-form coefficient of variation `σ_X(t; j)` for `t > 0` (fixing Table 4 L1230):
`√((ρ + 1) / (j (ρ - 1) (1 + exp((α/β) t^{-β}))))`. -/
theorem cvX_korf (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 < t) :
    cvX P X t = Real.sqrt ((rho + 1) /
      ((j : ℝ) * (rho - 1) * (1 + Real.exp (alpha / beta * t ^ (-beta))))) := by
  have hcont := continuousOn_korfInactRate hrho halpha hbeta
  have hnn : ∀ s ≥ 0, 0 ≤ korfInactRate rho alpha beta s := fun s _ ↦
    korfInactRate_nonneg hrho halpha beta s
  rw [cvX_prop P X Y (rho := rho) (by linarith) hcont hnn hj ht.le,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim), Real.exp_neg,
    exp_korfCumInact hrho halpha hbeta ht.le, korfFactor_of_pos alpha beta ht]
  congr 1
  set F := Real.exp (-(alpha / beta) * t ^ (-beta))
  have hFinv : F⁻¹ = Real.exp (alpha / beta * t ^ (-beta)) := by
    dsimp [F]; rw [← Real.exp_neg]; congr 1; ring
  have hF0 : F ≠ 0 := Real.exp_ne_zero _
  have h1F0 : 1 + F ≠ 0 := by positivity
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
  rw [← hFinv]
  have h1F : 1 - (1 + F)⁻¹ = F / (1 + F) := by field_simp [h1F0]; ring
  have h1Feq : (1 + F) / F = 1 + F⁻¹ := by rw [add_div, div_self hF0, one_div, add_comm]
  calc (rho + 1) / ((j : ℝ) * (rho - 1)) * (1 - (1 + F)⁻¹)
      = (rho + 1) / ((j : ℝ) * (rho - 1)) * (F / (1 + F)) := by rw [h1F]
    _ = (rho + 1) / ((j : ℝ) * (rho - 1) * ((1 + F) / F)) := by
          field_simp [hF0, h1F0]
    _ = (rho + 1) / ((j : ℝ) * (rho - 1) * (1 + F⁻¹)) := by rw [h1Feq]

private lemma exists_korf_canonical_211 (j : ℕ) {Q : Measure CanonicalSpace → Prop}
    (hQ : ∀ (P : Measure CanonicalSpace) [IsProbabilityMeasure P]
      [IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun t ↦ (2 : ℝ) * korfInactRate 2 1 1 t) (korfInactRate 2 1 1) j], Q P) :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun t ↦ (2 : ℝ) * korfInactRate 2 1 1 t) (korfInactRate 2 1 1) j), Q P := by
  let mu := korfInactRate 2 1 1
  have hcont : ContinuousOn mu (Set.Ici 0) :=
    continuousOn_korfInactRate (by norm_num) zero_lt_one zero_lt_one
  have hnn : ∀ t ≥ 0, 0 ≤ mu t := fun t _ ↦ korfInactRate_nonneg (by norm_num) zero_lt_one 1 t
  let P := canonicalMeasure (fun t ↦ (2 : ℝ) * mu t) mu
    (continuousOn_const.mul hcont) hcont (fun _ ht ↦ mul_nonneg (by norm_num) (hnn _ ht)) hnn j
  exact ⟨P, inferInstance, inferInstance, hQ P⟩

/-- **Table 4 L1230 erratum counterexample (`σ_X(t; j)`)**: at `ρ = 2, α = 1, β = 1, j = 1, t = 1`,
`cvX = √(3 / (1 + e))` differs from the paper's `1 / (j (ρ - 1) √(1 + exp((α/β) t^{-β})))`. -/
theorem erratum_korf_cvX_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun t ↦ (2 : ℝ) * korfInactRate 2 1 1 t) (korfInactRate 2 1 1) 1),
      cvX P canonicalSpreaders 1 ≠ 1 / (((1 : ℕ) : ℝ) * ((2 : ℝ) - 1) *
        Real.sqrt (1 + Real.exp ((1 / 1 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ))))) := by
  refine exists_korf_canonical_211 1 fun P _ _ ↦ ?_
  rw [cvX_korf P canonicalSpreaders canonicalInactives
    (rho := 2) (alpha := 1) (beta := 1) (by norm_num) zero_lt_one zero_lt_one le_rfl zero_lt_one]
  have hpos : 0 < 1 + Real.exp (1 : ℝ) := by positivity
  rw [show ((2 : ℝ) + 1) / (((1 : ℕ) : ℝ) * ((2 : ℝ) - 1) *
      (1 + Real.exp (1 / 1 * (1 : ℝ) ^ (-(1 : ℝ))))) = 3 / (1 + Real.exp 1) by norm_num,
    show 1 / (((1 : ℕ) : ℝ) * ((2 : ℝ) - 1) *
      Real.sqrt (1 + Real.exp ((1 / 1 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ))))) =
      Real.sqrt (1 / (1 + Real.exp 1)) by norm_num]
  have hlt : 1 / (1 + Real.exp 1) < 3 / (1 + Real.exp 1) :=
    div_lt_div_of_pos_right (by norm_num) hpos
  exact (Real.sqrt_lt_sqrt (by positivity) hlt).ne'

/-- Critical time threshold `t̃` separating `m_X(t; j) > m_Y(t; j)` (`t < t̃`) and
`m_X(t; j) < m_Y(t; j)` (`t > t̃`) in the Korf model when `1 < ρ < 3 / 2`. -/
noncomputable def tildeTimeKorf (rho alpha beta : ℝ) : ℝ :=
  if (3 / 2 : ℝ) ≤ rho then 0
  else (alpha / (beta * Real.log ((2 - rho) / (rho - 1)))) ^ (1 / beta)

/-- Unapplied definitional unfolding of `tildeTimeKorf`. -/
theorem tildeTimeKorf_def (rho alpha beta : ℝ) :
    tildeTimeKorf rho alpha beta =
      if (3 / 2 : ℝ) ≤ rho then 0
      else (alpha / (beta * Real.log ((2 - rho) / (rho - 1)))) ^ (1 / beta) := by rfl

/-- Pointwise evaluation of `tildeTimeKorf`. -/
@[simp, grind =]
theorem tildeTimeKorf_apply (rho alpha beta : ℝ) :
    tildeTimeKorf rho alpha beta =
      if (3 / 2 : ℝ) ≤ rho then 0
      else (alpha / (beta * Real.log ((2 - rho) / (rho - 1)))) ^ (1 / beta) := by rfl

/-- First regime of `m_X > m_Y` for the Korf model (fixing Table 4 L1218's `3/2 < ρ ≤ 2`):
whenever `3 / 2 ≤ ρ`, `m_Y(t; j) < m_X(t; j)` for all `t ≥ 0`. -/
theorem meanY_lt_meanX_korf_of_ge (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j) (hge : (3 / 2 : ℝ) ≤ rho)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t := by
  rw [meanY_korf_eq P X Y hrho halpha hbeta j ht,
    meanX_korf_eq P X Y hrho halpha hbeta j ht]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hF_nn : 0 ≤ korfFactor alpha beta t := korfFactor_nonneg alpha beta t
  have hF_lt : korfFactor alpha beta t < 1 := korfFactor_lt_one halpha hbeta t
  have hdiff : (j : ℝ) * (1 + korfFactor alpha beta t) -
      (j : ℝ) / (rho - 1) * korfFactor alpha beta t =
      (j : ℝ) / (rho - 1) * ((rho - 1) + (rho - 2) * korfFactor alpha beta t) := by
    field_simp [hr1.ne']; ring
  rw [← sub_pos, hdiff]
  refine mul_pos (div_pos hj_pos hr1) ?_
  rcases le_or_gt 2 rho with h2 | hlt2
  · have : 0 ≤ (rho - 2) * korfFactor alpha beta t := mul_nonneg (sub_nonneg.mpr h2) hF_nn
    linarith
  · have hpos : 0 < 2 - rho := sub_pos.mpr hlt2
    have : (2 - rho) * korfFactor alpha beta t < 2 - rho := mul_lt_of_lt_one_right hpos hF_lt
    linarith

/-- Sharp second regime of `m_X > m_Y` for the Korf model (fixing Table 4 L1218 `3/2 < ρ ≤ 2` and
`t ≥ t̃`): when `1 < ρ < 3 / 2`, `m_Y(t; j) < m_X(t; j)` iff `t < tildeTimeKorf rho alpha beta`. -/
theorem meanY_lt_meanX_korf_iff (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j) (hlt : rho < 3 / 2)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t ↔ t < tildeTimeKorf rho alpha beta := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have h2r : 0 < 2 - rho := by linarith
  have hratio_gt : 1 < (2 - rho) / (rho - 1) := (one_lt_div hr1).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((2 - rho) / (rho - 1)) := Real.log_pos hratio_gt
  let c : ℝ := alpha / (beta * Real.log ((2 - rho) / (rho - 1)))
  have hc_pos : 0 < c := div_pos halpha (mul_pos hbeta hlog_pos)
  rw [tildeTimeKorf_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hlt h).elim]
  change meanY P Y t < meanX P X t ↔ t < c ^ (1 / beta)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [meanY_korf_zero P X Y hrho halpha hbeta j, meanX_korf_zero P X Y hrho halpha hbeta j]
    exact iff_of_true hj_pos (Real.rpow_pos_of_pos hc_pos _)
  · rw [meanY_korf P X Y hrho halpha hbeta j ht_pos, meanX_korf P X Y hrho halpha hbeta j ht_pos]
    let E := Real.exp (-(alpha / beta) * t ^ (-beta))
    have h1 : (j : ℝ) / (rho - 1) * E < (j : ℝ) * (1 + E) ↔ E < (rho - 1) / (2 - rho) := by
      have hdiv : (j : ℝ) / (rho - 1) * E < (j : ℝ) * (1 + E) ↔
          E / (rho - 1) < 1 + E := by
        rw [show (j : ℝ) / (rho - 1) * E = (j : ℝ) * (E / (rho - 1)) by ring,
          mul_lt_mul_iff_right₀ hj_pos]
      rw [hdiv, div_lt_iff₀ hr1, lt_div_iff₀ h2r]
      constructor <;> intro h <;> linarith
    have hlog_inv : -Real.log ((2 - rho) / (rho - 1)) = Real.log ((rho - 1) / (2 - rho)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : E < (rho - 1) / (2 - rho) ↔
        Real.log ((2 - rho) / (rho - 1)) < (alpha / beta) * t ^ (-beta) := by
      dsimp [E]
      rw [← Real.lt_log_iff_exp_lt (div_pos hr1 h2r), ← hlog_inv, neg_mul, neg_lt_neg_iff]
    have h3 : Real.log ((2 - rho) / (rho - 1)) < (alpha / beta) * t ^ (-beta) ↔
        c⁻¹ < (t ^ beta)⁻¹ := by
      rw [Real.rpow_neg ht_pos.le,
        show c⁻¹ = beta / alpha * Real.log ((2 - rho) / (rho - 1)) by
          dsimp [c]; field_simp [halpha.ne', hbeta.ne']]
      have hba : 0 < beta / alpha := div_pos hbeta halpha
      have hab : 0 < alpha / beta := div_pos halpha hbeta
      constructor <;> intro h
      · calc beta / alpha * Real.log ((2 - rho) / (rho - 1))
            < beta / alpha * (alpha / beta * (t ^ beta)⁻¹) := mul_lt_mul_of_pos_left h hba
          _ = (t ^ beta)⁻¹ := by field_simp [halpha.ne', hbeta.ne']
      · calc Real.log ((2 - rho) / (rho - 1))
            = alpha / beta * (beta / alpha * Real.log ((2 - rho) / (rho - 1))) := by
                field_simp [halpha.ne', hbeta.ne']
          _ < alpha / beta * (t ^ beta)⁻¹ := mul_lt_mul_of_pos_left h hab
    have h4 : c⁻¹ < (t ^ beta)⁻¹ ↔ t ^ beta < c :=
      inv_lt_inv₀ hc_pos (Real.rpow_pos_of_pos ht_pos beta)
    have h5 : t ^ beta < c ↔ t < c ^ (1 / beta) := by
      have hc_pow : (c ^ (1 / beta)) ^ beta = c := by
        rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hbeta.ne', Real.rpow_one]
      nth_rw 1 [← hc_pow]
      exact Real.rpow_lt_rpow_iff ht_pos.le (Real.rpow_pos_of_pos hc_pos (1 / beta)).le hbeta
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Table 4 L1218 and L1209 erratum counterexamples (`m_X > m_Y`)**:
1. At `ρ = 5/4, α = 1, β = 1, j = 1` (`1 < ρ < 3/2`), `m_Y(0; 1) < m_X(0; 1)` at `t = 0 < t̃`,
   whereas `m_X(1; 1) < m_Y(1; 1)` at `t = 1 ≥ t̃` (refuting `3/2 < ρ ≤ 2`, `t ≥ t̃`, and L1209).
2. At `ρ = 7/4, α = 1, β = 1, j = 1` (`3/2 < ρ ≤ 2`), Table 4's `(2 - ρ)/(ρ - 1) = 1/3 < 1`
   gives a negative base inside `t̃ = (α / (β log((2-ρ)/(ρ-1))))^(1/β)`, yet `m_Y < m_X` for
   all `t ≥ 0`. -/
theorem erratum_korf_mean_comparison_counterexample :
    (∃ (P₀ : Measure CanonicalSpace) (_ : IsProbabilityMeasure P₀)
        (_ : IsTwoDimBirthDeathProcess P₀ canonicalSpreaders canonicalInactives
          (fun t ↦ (5 / 4 : ℝ) * korfInactRate (5 / 4) 1 1 t) (korfInactRate (5 / 4) 1 1) 1),
      (0 : ℝ) < tildeTimeKorf (5 / 4) 1 1 ∧
      meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 ∧
      tildeTimeKorf (5 / 4) 1 1 < 1 ∧
      meanX P₀ canonicalSpreaders 1 < meanY P₀ canonicalInactives 1) ∧
    (∃ (P₁ : Measure CanonicalSpace) (_ : IsProbabilityMeasure P₁)
        (_ : IsTwoDimBirthDeathProcess P₁ canonicalSpreaders canonicalInactives
          (fun t ↦ (7 / 4 : ℝ) * korfInactRate (7 / 4) 1 1 t) (korfInactRate (7 / 4) 1 1) 1),
      (1 : ℝ) / ((1 : ℝ) * Real.log ((2 - (7 / 4 : ℝ)) / (7 / 4 - 1))) < 0 ∧
      ∀ t ≥ 0, meanY P₁ canonicalInactives t < meanX P₁ canonicalSpreaders t) := by
  refine ⟨?_, ?_⟩
  · let mu₀ := korfInactRate (5 / 4) 1 1
    have hcont₀ : ContinuousOn mu₀ (Set.Ici 0) :=
      continuousOn_korfInactRate (by norm_num) zero_lt_one zero_lt_one
    have hnn₀ : ∀ t ≥ 0, 0 ≤ mu₀ t := fun t _ ↦
      korfInactRate_nonneg (rho := 5 / 4) (alpha := 1) (by norm_num) zero_lt_one 1 t
    let P₀ := canonicalMeasure (fun t ↦ (5 / 4 : ℝ) * mu₀ t) mu₀
      (continuousOn_const.mul hcont₀) hcont₀
      (fun _ ht ↦ mul_nonneg (by norm_num) (hnn₀ _ ht)) hnn₀ 1
    have ht_eq : tildeTimeKorf (5 / 4) 1 1 = 1 / Real.log 3 := by
      rw [tildeTimeKorf_apply, ite_eq_right_iff.mpr (by norm_num)]
      norm_num
    have hlog3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have ht_pos : 0 < tildeTimeKorf (5 / 4) 1 1 := ht_eq ▸ one_div_pos.mpr (by linarith)
    have ht_lt1 : tildeTimeKorf (5 / 4) 1 1 < 1 := ht_eq ▸ div_lt_one (by linarith) |>.mpr hlog3
    have hmY0 : meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 := by
      rw [meanY_korf_zero P₀ canonicalSpreaders canonicalInactives
          (rho := 5 / 4) (alpha := 1) (beta := 1) (by norm_num) zero_lt_one zero_lt_one 1,
        meanX_korf_zero P₀ canonicalSpreaders canonicalInactives
          (rho := 5 / 4) (alpha := 1) (beta := 1) (by norm_num) zero_lt_one zero_lt_one 1]
      norm_num
    have hmX1 : meanX P₀ canonicalSpreaders 1 < meanY P₀ canonicalInactives 1 := by
      rw [meanY_korf P₀ canonicalSpreaders canonicalInactives
          (rho := 5 / 4) (alpha := 1) (beta := 1)
          (by norm_num) zero_lt_one zero_lt_one 1 zero_lt_one,
        meanX_korf P₀ canonicalSpreaders canonicalInactives
          (rho := 5 / 4) (alpha := 1) (beta := 1)
          (by norm_num) zero_lt_one zero_lt_one 1 zero_lt_one]
      have hexp : 1 < 3 * Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      norm_num; linarith
    exact ⟨P₀, inferInstance, inferInstance, ht_pos, hmY0, ht_lt1, hmX1⟩
  · let mu₁ := korfInactRate (7 / 4) 1 1
    have hcont₁ : ContinuousOn mu₁ (Set.Ici 0) :=
      continuousOn_korfInactRate (by norm_num) zero_lt_one zero_lt_one
    have hnn₁ : ∀ t ≥ 0, 0 ≤ mu₁ t := fun t _ ↦
      korfInactRate_nonneg (rho := 7 / 4) (alpha := 1) (by norm_num) zero_lt_one 1 t
    let P₁ := canonicalMeasure (fun t ↦ (7 / 4 : ℝ) * mu₁ t) mu₁
      (continuousOn_const.mul hcont₁) hcont₁
      (fun _ ht ↦ mul_nonneg (by norm_num) (hnn₁ _ ht)) hnn₁ 1
    have hneg : (1 : ℝ) / ((1 : ℝ) * Real.log ((2 - (7 / 4 : ℝ)) / (7 / 4 - 1))) < 0 := by
      have hlog : Real.log ((2 - (7 / 4 : ℝ)) / (7 / 4 - 1)) < 0 :=
        Real.log_neg (by norm_num) (by norm_num)
      rw [one_mul]; exact one_div_neg.mpr hlog
    refine ⟨P₁, inferInstance, inferInstance, hneg, fun t ht ↦ ?_⟩
    exact meanY_lt_meanX_korf_of_ge P₁ canonicalSpreaders canonicalInactives
      (rho := 7 / 4) (alpha := 1) (beta := 1) (by norm_num) zero_lt_one zero_lt_one
      le_rfl (by norm_num) ht

/-- Critical time threshold `t̃ = (-α / (β log((ρ - 1)/(ρ + 1))))^{1/β}` separating
underdispersion (`0 ≤ t < t̃`) and overdispersion (`t > t̃`) in the Korf model. -/
noncomputable def underdispTimeKorf (rho alpha beta : ℝ) : ℝ :=
  (-alpha / (beta * Real.log ((rho - 1) / (rho + 1)))) ^ (1 / beta)

/-- Unapplied definitional unfolding of `underdispTimeKorf`. -/
theorem underdispTimeKorf_def (rho alpha beta : ℝ) :
    underdispTimeKorf rho alpha beta =
      (-alpha / (beta * Real.log ((rho - 1) / (rho + 1)))) ^ (1 / beta) := by rfl

/-- Pointwise evaluation of `underdispTimeKorf`. -/
@[simp, grind =]
theorem underdispTimeKorf_apply (rho alpha beta : ℝ) :
    underdispTimeKorf rho alpha beta =
      (-alpha / (beta * Real.log ((rho - 1) / (rho + 1)))) ^ (1 / beta) := by rfl

/-- Strict positivity of `underdispTimeKorf` when `1 < ρ` and `α, β > 0`. -/
theorem underdispTimeKorf_pos {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) :
    0 < underdispTimeKorf rho alpha beta := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hrp : 0 < rho + 1 := by linarith
  have hlog : Real.log ((rho - 1) / (rho + 1)) < 0 :=
    Real.log_neg (div_pos hr1 hrp) ((div_lt_one hrp).mpr (by linarith))
  have hbase : 0 < -alpha / (beta * Real.log ((rho - 1) / (rho + 1))) :=
    div_pos_of_neg_of_neg (neg_neg_of_pos halpha) (mul_neg_of_pos_of_neg hbeta hlog)
  rw [underdispTimeKorf_apply]
  exact Real.rpow_pos_of_pos hbase _

/-- Sharp underdispersion characterization for the Korf model (fixing Table 4 L1230 `t ≥ t̃` and
L1209 prose): for `t ≥ 0`, `X(t)` is underdispersed iff `t < underdispTimeKorf rho alpha beta`. -/
theorem isUnderdispersed_X_korf_iff (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      t < underdispTimeKorf rho alpha beta := by
  rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def,
    fanoX_korf_eq P X Y hrho halpha hbeta hj ht]
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hrp : 0 < rho + 1 := by linarith
  have hlog : Real.log ((rho - 1) / (rho + 1)) < 0 :=
    Real.log_neg (div_pos hr1 hrp) ((div_lt_one hrp).mpr (by linarith))
  let c : ℝ := -alpha / (beta * Real.log ((rho - 1) / (rho + 1)))
  have hc_pos : 0 < c :=
    div_pos_of_neg_of_neg (neg_neg_of_pos halpha) (mul_neg_of_pos_of_neg hbeta hlog)
  rw [underdispTimeKorf_apply]
  change (rho + 1) / (rho - 1) * korfFactor alpha beta t < 1 ↔ t < c ^ (1 / beta)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [korfFactor_zero, mul_zero]
    exact iff_of_true zero_lt_one (Real.rpow_pos_of_pos hc_pos _)
  · rw [korfFactor_of_pos alpha beta ht_pos]
    have h1 : (rho + 1) / (rho - 1) * Real.exp (-(alpha / beta) * t ^ (-beta)) < 1 ↔
        Real.exp (-(alpha / beta) * t ^ (-beta)) < (rho - 1) / (rho + 1) := by
      rw [← lt_div_iff₀' (div_pos hrp hr1), one_div, inv_div]
    have h2 : Real.exp (-(alpha / beta) * t ^ (-beta)) < (rho - 1) / (rho + 1) ↔
        -Real.log ((rho - 1) / (rho + 1)) < (alpha / beta) * t ^ (-beta) := by
      rw [← Real.lt_log_iff_exp_lt (div_pos hr1 hrp), neg_mul, neg_lt]
    have h3 : -Real.log ((rho - 1) / (rho + 1)) < (alpha / beta) * t ^ (-beta) ↔
        c⁻¹ < (t ^ beta)⁻¹ := by
      rw [Real.rpow_neg ht_pos.le,
        show c⁻¹ = -(beta / alpha * Real.log ((rho - 1) / (rho + 1))) by
          dsimp [c]; field_simp [halpha.ne', hbeta.ne']]
      have hba : 0 < beta / alpha := div_pos hbeta halpha
      have hab : 0 < alpha / beta := div_pos halpha hbeta
      constructor <;> intro h
      · calc -(beta / alpha * Real.log ((rho - 1) / (rho + 1)))
            = beta / alpha * (-Real.log ((rho - 1) / (rho + 1))) := by ring
          _ < beta / alpha * (alpha / beta * (t ^ beta)⁻¹) := mul_lt_mul_of_pos_left h hba
          _ = (t ^ beta)⁻¹ := by field_simp [halpha.ne', hbeta.ne']
      · calc -Real.log ((rho - 1) / (rho + 1))
            = alpha / beta * (-(beta / alpha * Real.log ((rho - 1) / (rho + 1)))) := by
                field_simp [halpha.ne', hbeta.ne']
          _ < alpha / beta * (t ^ beta)⁻¹ := mul_lt_mul_of_pos_left h hab
    have h4 : c⁻¹ < (t ^ beta)⁻¹ ↔ t ^ beta < c :=
      inv_lt_inv₀ hc_pos (Real.rpow_pos_of_pos ht_pos beta)
    have h5 : t ^ beta < c ↔ t < c ^ (1 / beta) := by
      have hc_pow : (c ^ (1 / beta)) ^ beta = c := by
        rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hbeta.ne', Real.rpow_one]
      nth_rw 1 [← hc_pow]
      exact Real.rpow_lt_rpow_iff ht_pos.le (Real.rpow_pos_of_pos hc_pos (1 / beta)).le hbeta
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Underdispersion of `X(t)` near `t = 0⁺` in the Korf model (refuting L1209 prose claiming
overdispersion for `t` close to `0`). -/
theorem eventually_isUnderdispersed_X_korf_nhdsGT_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j] :
    ∀ᶠ t in 𝓝[>] 0, ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P := by
  filter_upwards [Ioo_mem_nhdsGT (underdispTimeKorf_pos hrho halpha hbeta)] with t ht
  exact (isUnderdispersed_X_korf_iff P X Y hrho halpha hbeta hj ht.1.le).mpr ht.2

/-- **Table 4 L1230 and L1209 erratum counterexample (Korf underdispersion)**: at
`ρ = 2, α = 1, β = 1, j = 1`, `0 < t̃ = 1 / log 3 < 1`, `X(t)` is underdispersed on `[0, t̃)`
(including `0` and `t → 0⁺`), equidispersed at `t = t̃`, and overdispersed at `t = 1 > t̃`. -/
theorem erratum_korf_underdispersion_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun t ↦ (2 : ℝ) * korfInactRate 2 1 1 t) (korfInactRate 2 1 1) 1),
      let t0 := underdispTimeKorf 2 1 1
      0 < t0 ∧ t0 < 1 ∧
      (∀ t ∈ Set.Ico 0 t0,
        ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders t ω : ℝ)) P) ∧
      fanoX P canonicalSpreaders t0 = 1 ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders t0 ω : ℝ)) P ∧
      ProbabilityTheory.IsOverdispersed (fun ω ↦ (canonicalSpreaders 1 ω : ℝ)) P ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 1 ω : ℝ)) P := by
  refine exists_korf_canonical_211 1 fun P _ _ ↦ ?_
  have ht0_eq : underdispTimeKorf 2 1 1 = 1 / Real.log 3 := by
    rw [underdispTimeKorf_apply, show (1 / (1 : ℝ)) = 1 by norm_num, Real.rpow_one,
      show ((2 : ℝ) - 1) / (2 + 1) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have ht0_pos : 0 < underdispTimeKorf 2 1 1 :=
    underdispTimeKorf_pos (by norm_num) zero_lt_one zero_lt_one
  have ht0_lt1 : underdispTimeKorf 2 1 1 < 1 := ht0_eq ▸ div_lt_one (by linarith) |>.mpr hlog3
  have hf_eq1 : fanoX P canonicalSpreaders (underdispTimeKorf 2 1 1) = 1 := by
    rw [fanoX_korf P canonicalSpreaders canonicalInactives
        (rho := 2) (alpha := 1) (beta := 1) (by norm_num) zero_lt_one zero_lt_one le_rfl ht0_pos,
      ht0_eq]
    have h1 : (1 / Real.log 3) ^ (-(1 : ℝ)) = Real.log 3 := by
      rw [Real.rpow_neg (one_div_nonneg.mpr (by linarith)), Real.rpow_one, one_div, inv_inv]
    rw [h1, show -(1 / 1 : ℝ) * Real.log 3 = -Real.log 3 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hf_gt1 : 1 < fanoX P canonicalSpreaders 1 := by
    rw [fanoX_korf P canonicalSpreaders canonicalInactives (rho := 2) (alpha := 1) (beta := 1)
      (by norm_num) zero_lt_one zero_lt_one le_rfl zero_lt_one]
    have hexp : 1 < 3 * Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    norm_num; linarith
  refine ⟨ht0_pos, ht0_lt1, ?_, hf_eq1, ?_, ?_, ?_⟩
  · intro t ht
    exact (isUnderdispersed_X_korf_iff P canonicalSpreaders canonicalInactives
      (rho := 2) (alpha := 1) (beta := 1) (by norm_num) zero_lt_one zero_lt_one le_rfl ht.1).mpr
      ht.2
  · rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def, hf_eq1]
    exact lt_irrefl 1
  · rw [ProbabilityTheory.isOverdispersed_iff, ← fanoX_def]
    exact hf_gt1
  · rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def]
    linarith

end KorfMoments

/-! ### 3. Table 4 Case (I) Korf asymptotic limits and `r(t; j)` errata counterexamples -/

section KorfLimits

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_korf_moments_of_korfFactor_one {ι : Type*} {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (alpha_fn beta_fn t_fn : ι → ℝ) {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    (ha_pos : ∀ᶠ i in F, 0 < alpha_fn i) (hb_pos : ∀ᶠ i in F, 0 < beta_fn i)
    (ht_nn : ∀ᶠ i in F, 0 ≤ t_fn i)
    (hproc : ∀ᶠ i in F, IsTwoDimBirthDeathProcess (P i) (X i) (Y i)
      (fun s ↦ rho * korfInactRate rho (alpha_fn i) (beta_fn i) s)
      (korfInactRate rho (alpha_fn i) (beta_fn i)) j)
    (hF1 : Tendsto (fun i ↦ korfFactor (alpha_fn i) (beta_fn i) (t_fn i)) F (𝓝 1)) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 (2 * (j : ℝ))) ∧
      Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) / (rho - 1))) ∧
      Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F
        (𝓝 (2 * (j : ℝ) * (rho + 1) / (rho - 1))) ∧
      Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F
        (𝓝 ((j : ℝ) * (rho ^ 2 + 3 * rho + 2 - 8 * rho * Real.log 2) / (rho - 1) ^ 3)) ∧
      Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F
        (𝓝 (2 * (j : ℝ) * (1 + rho - rho * Real.log 4) / (rho - 1) ^ 2)) ∧
      Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F
        (𝓝 ((1 - (j : ℝ) + rho + (j : ℝ) * rho - rho * Real.log 4) /
          ((j : ℝ) * (rho - 1)))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  let M₀ : ℝ := (1 / (rho - 1)) * Real.log 2
  have hM₀_pos : 0 < M₀ := mul_pos (one_div_pos.mpr hr1) (Real.log_pos one_lt_two)
  have hev_all := ha_pos.and (hb_pos.and ht_nn)
  have hM_lim : Tendsto
      (fun i ↦ cumInact (korfInactRate rho (alpha_fn i) (beta_fn i)) (t_fn i)) F (𝓝 M₀) := by
    have hlog : Tendsto (fun i ↦ (1 / (rho - 1)) *
        Real.log (1 + korfFactor (alpha_fn i) (beta_fn i) (t_fn i))) F (𝓝 M₀) := by
      simpa only [one_add_one_eq_two, M₀] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hF1).log (by norm_num) |>.const_mul
          (1 / (rho - 1))
    refine hlog.congr' (hev_all.mono fun i ⟨ha, hb, ht⟩ ↦ ?_)
    exact (cumInact_korf hrho ha hb ht).symm
  have hbase := tendsto_prop_moments_of_tendsto_pos P X Y
    (fun i ↦ korfInactRate rho (alpha_fn i) (beta_fn i)) t_fn hrho hM₀_pos hj
    (hev_all.mono fun i ⟨ha, hb, _⟩ ↦ continuousOn_korfInactRate hrho ha hb)
    (hev_all.mono fun i ⟨ha, hb, _⟩ _ _ ↦ korfInactRate_nonneg hrho ha (beta_fn i) _)
    ht_nn hproc hM_lim
  have hL : (rho - 1) * M₀ = Real.log 2 := by dsimp [M₀]; field_simp [hr1.ne']
  have hexp1 : Real.exp ((rho - 1) * M₀) = 2 := by rw [hL, Real.exp_log two_pos]
  have hexp2 : Real.exp (2 * ((rho - 1) * M₀)) = 4 := by
    rw [hL, show 2 * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log two_pos]; norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hr10 := hr1.ne'
  have hj0 := hj_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (show (j : ℝ) * Real.exp ((rho - 1) * M₀) = 2 * (j : ℝ) by
      rw [hexp1]; ring) ▸ hbase.1
  · refine (show (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M₀) - 1) = (j : ℝ) / (rho - 1) by
      rw [hexp1]; ring) ▸ hbase.2.1
  · refine (show (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp ((rho - 1) * M₀) *
        (Real.exp ((rho - 1) * M₀) - 1) = 2 * (j : ℝ) * (rho + 1) / (rho - 1) by
      rw [hexp1]; ring) ▸ hbase.2.2.1
  · have h4 := hbase.2.2.2.1
    dsimp only at h4
    rw [hL, show 2 * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log two_pos,
      show (j : ℝ) * ((rho + 1) * 2 ^ 2 + (rho ^ 2 - 4 * rho * Real.log 2 - 1) * 2 -
        rho * (rho + 1)) / (rho - 1) ^ 3 =
        (j : ℝ) * (rho ^ 2 + 3 * rho + 2 - 8 * rho * Real.log 2) / (rho - 1) ^ 3 by ring] at h4
    exact h4
  · have h5 := hbase.2.2.2.2.1
    dsimp only at h5
    rw [hL, Real.exp_log two_pos,
      show (j : ℝ) * 2 * ((rho + 1) * 2 - 1 - rho * (1 + 2 * Real.log 2)) / (rho - 1) ^ 2 =
        2 * (j : ℝ) * (1 + rho - rho * Real.log 4) / (rho - 1) ^ 2 by
      rw [hlog4]; ring] at h5
    exact h5
  · refine (show 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
        2 * M₀ * rho / ((j : ℝ) * (Real.exp ((rho - 1) * M₀) - 1)) =
        (1 - (j : ℝ) + rho + (j : ℝ) * rho - rho * Real.log 4) / ((j : ℝ) * (rho - 1)) by
      rw [hexp1, hlog4]; dsimp [M₀]; field_simp; ring) ▸ hbase.2.2.2.2.2

private lemma tendsto_korf_moments_of_korfFactor_zero {ι : Type*} {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (alpha_fn beta_fn t_fn : ι → ℝ) {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    (ha_pos : ∀ᶠ i in F, 0 < alpha_fn i) (hb_pos : ∀ᶠ i in F, 0 < beta_fn i)
    (ht_pos : ∀ᶠ i in F, 0 < t_fn i)
    (hproc : ∀ᶠ i in F, IsTwoDimBirthDeathProcess (P i) (X i) (Y i)
      (fun s ↦ rho * korfInactRate rho (alpha_fn i) (beta_fn i) s)
      (korfInactRate rho (alpha_fn i) (beta_fn i)) j)
    (hF0 : Tendsto (fun i ↦ korfFactor (alpha_fn i) (beta_fn i) (t_fn i)) F (𝓝 0)) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 (j : ℝ)) ∧
      Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hev_all := ha_pos.and (hb_pos.and ht_pos)
  have hM_lim : Tendsto (fun i ↦ cumInact (korfInactRate rho (alpha_fn i) (beta_fn i)) (t_fn i))
      F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_all.mono fun i ⟨ha, hb, ht⟩ ↦ ?_⟩
    · have hlog : Tendsto (fun i ↦ (1 / (rho - 1)) *
          Real.log (1 + korfFactor (alpha_fn i) (beta_fn i) (t_fn i))) F (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hF0).log (by norm_num) |>.const_mul
          (1 / (rho - 1))
      refine hlog.congr' (hev_all.mono fun i ⟨ha, hb, ht⟩ ↦ ?_)
      exact (cumInact_korf hrho ha hb ht.le).symm
    · rw [cumInact_korf hrho ha hb ht.le]
      exact korfCumInact_pos hrho (alpha_fn i) (beta_fn i) ht
  exact tendsto_prop_moments_of_tendsto_zero P X Y
    (fun i ↦ korfInactRate rho (alpha_fn i) (beta_fn i)) t_fn hrho hj
    (hev_all.mono fun i ⟨ha, hb, _⟩ ↦ continuousOn_korfInactRate hrho ha hb)
    (hev_all.mono fun i ⟨ha, hb, _⟩ _ _ ↦ korfInactRate_nonneg hrho ha (beta_fn i) _)
    (ht_pos.mono fun _ h ↦ h.le) hproc hM_lim

/-- Table 4 Case (I) time limit `t → +∞` for `m_X, m_Y, Var_X, Var_Y, Cov, r`, verifying finite
`Var_Y` and the `(1 - j + ...)` coefficient in `r`. -/
theorem tendsto_korf_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [hproc : IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * korfInactRate rho alpha beta t)
      (korfInactRate rho alpha beta) j] :
    Tendsto (meanX P X) atTop (𝓝 (2 * (j : ℝ))) ∧
      Tendsto (meanY P Y) atTop (𝓝 ((j : ℝ) / (rho - 1))) ∧
      Tendsto (varX P X) atTop (𝓝 (2 * (j : ℝ) * (rho + 1) / (rho - 1))) ∧
      Tendsto (varY P Y) atTop
        (𝓝 ((j : ℝ) * (rho ^ 2 + 3 * rho + 2 - 8 * rho * Real.log 2) / (rho - 1) ^ 3)) ∧
      Tendsto (covXY P X Y) atTop
        (𝓝 (2 * (j : ℝ) * (1 + rho - rho * Real.log 4) / (rho - 1) ^ 2)) ∧
      Tendsto (corrIndex P X Y) atTop
        (𝓝 ((1 - (j : ℝ) + rho + (j : ℝ) * rho - rho * Real.log 4) /
          ((j : ℝ) * (rho - 1)))) := by
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-beta)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ ↦ (t ^ beta)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hbeta)
    refine hcomp.congr' ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    rw [← Real.rpow_neg (by linarith)]
  have hF1 : Tendsto (korfFactor alpha beta) atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(alpha / beta) * t ^ (-beta))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hrpow)
    refine hexp.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    exact (korfFactor_of_pos alpha beta ht).symm
  exact tendsto_korf_moments_of_korfFactor_one (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y)
    (fun _ ↦ alpha) (fun _ ↦ beta) id hrho hj
    (Filter.Eventually.of_forall fun _ ↦ halpha) (Filter.Eventually.of_forall fun _ ↦ hbeta)
    (Filter.eventually_ge_atTop 0) (Filter.Eventually.of_forall fun _ ↦ hproc) hF1

/-- Table 4 Case (I) parameter limit `α → 0⁺` for fixed `t > 0`. -/
theorem tendsto_korf_nhdsGT_zero_alpha (P : ℝ → Measure Ω)
    [∀ alpha, IsProbabilityMeasure (P alpha)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho beta : ℝ} (hrho : 1 < rho) (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) (X alpha) (Y alpha)
      (fun s ↦ rho * korfInactRate rho alpha beta s) (korfInactRate rho alpha beta) j) :
    Tendsto (fun alpha ↦ meanX (P alpha) (X alpha) t) (𝓝[>] 0) (𝓝 (2 * (j : ℝ))) ∧
      Tendsto (fun alpha ↦ meanY (P alpha) (Y alpha) t) (𝓝[>] 0) (𝓝 ((j : ℝ) / (rho - 1))) ∧
      Tendsto (fun alpha ↦ varX (P alpha) (X alpha) t) (𝓝[>] 0)
        (𝓝 (2 * (j : ℝ) * (rho + 1) / (rho - 1))) ∧
      Tendsto (fun alpha ↦ varY (P alpha) (Y alpha) t) (𝓝[>] 0)
        (𝓝 ((j : ℝ) * (rho ^ 2 + 3 * rho + 2 - 8 * rho * Real.log 2) / (rho - 1) ^ 3)) ∧
      Tendsto (fun alpha ↦ covXY (P alpha) (X alpha) (Y alpha) t) (𝓝[>] 0)
        (𝓝 (2 * (j : ℝ) * (1 + rho - rho * Real.log 4) / (rho - 1) ^ 2)) ∧
      Tendsto (fun alpha ↦ corrIndex (P alpha) (X alpha) (Y alpha) t) (𝓝[>] 0)
        (𝓝 ((1 - (j : ℝ) + rho + (j : ℝ) * rho - rho * Real.log 4) /
          ((j : ℝ) * (rho - 1)))) := by
  have hF1 : Tendsto (fun alpha ↦ korfFactor alpha beta t) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun alpha : ℝ ↦ Real.exp (-(alpha / beta) * t ^ (-beta)) := by fun_prop
    have hexp : Tendsto (fun alpha : ℝ ↦ Real.exp (-(alpha / beta) * t ^ (-beta))) (𝓝[>] 0)
        (𝓝 1) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hexp.congr fun alpha ↦ (korfFactor_of_pos alpha beta ht).symm
  have hev_a : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), 0 < alpha := self_mem_nhdsWithin
  exact tendsto_korf_moments_of_korfFactor_one P X Y id (fun _ ↦ beta) (fun _ ↦ t) hrho hj
    hev_a (Filter.Eventually.of_forall fun _ ↦ hbeta)
    (Filter.Eventually.of_forall fun _ ↦ ht.le) (hev_a.mono fun alpha ha ↦ hproc alpha ha) hF1

/-- Table 4 Case (I) parameter limit `α → +∞` for fixed `t > 0`, proving `r(t; j) → (j - 1) / j`
(fixing Table 4 L1245). -/
theorem tendsto_korf_atTop_alpha (P : ℝ → Measure Ω)
    [∀ alpha, IsProbabilityMeasure (P alpha)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho beta : ℝ} (hrho : 1 < rho) (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) (X alpha) (Y alpha)
      (fun s ↦ rho * korfInactRate rho alpha beta s) (korfInactRate rho alpha beta) j) :
    Tendsto (fun alpha ↦ meanX (P alpha) (X alpha) t) atTop (𝓝 (j : ℝ)) ∧
      Tendsto (fun alpha ↦ meanY (P alpha) (Y alpha) t) atTop (𝓝 0) ∧
      Tendsto (fun alpha ↦ varX (P alpha) (X alpha) t) atTop (𝓝 0) ∧
      Tendsto (fun alpha ↦ varY (P alpha) (Y alpha) t) atTop (𝓝 0) ∧
      Tendsto (fun alpha ↦ covXY (P alpha) (X alpha) (Y alpha) t) atTop (𝓝 0) ∧
      Tendsto (fun alpha ↦ corrIndex (P alpha) (X alpha) (Y alpha) t) atTop
        (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hc : 0 < t ^ (-beta) / beta := div_pos (Real.rpow_pos_of_pos ht _) hbeta
  have htop : Tendsto (fun alpha : ℝ ↦ -(alpha / beta) * t ^ (-beta)) atTop atBot :=
    ((tendsto_id.atTop_mul_const hc).const_mul_atTop_of_neg
      (by norm_num : (-1 : ℝ) < 0)).congr fun alpha ↦ by simp only [id_eq]; ring
  have hF0 : Tendsto (fun alpha ↦ korfFactor alpha beta t) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp htop).congr fun alpha ↦ (korfFactor_of_pos alpha beta ht).symm
  have hev_a : ∀ᶠ alpha in atTop, (0 : ℝ) < alpha := eventually_gt_atTop (0 : ℝ)
  exact tendsto_korf_moments_of_korfFactor_zero P X Y id (fun _ ↦ beta) (fun _ ↦ t) hrho hj
    hev_a (Filter.Eventually.of_forall fun _ ↦ hbeta)
    (Filter.Eventually.of_forall fun _ ↦ ht) (hev_a.mono fun alpha ha ↦ hproc alpha ha) hF0

/-- Table 4 Case (I) parameter limit `β → 0⁺` for fixed `t > 0`, proving `r(t; j) → (j - 1) / j`
(fixing Table 4 L1246). -/
theorem tendsto_korf_nhdsGT_zero_beta (P : ℝ → Measure Ω)
    [∀ beta, IsProbabilityMeasure (P beta)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho alpha : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) (X beta) (Y beta)
      (fun s ↦ rho * korfInactRate rho alpha beta s) (korfInactRate rho alpha beta) j) :
    Tendsto (fun beta ↦ meanX (P beta) (X beta) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
      Tendsto (fun beta ↦ meanY (P beta) (Y beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ varX (P beta) (X beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ varY (P beta) (Y beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ covXY (P beta) (X beta) (Y beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ corrIndex (P beta) (X beta) (Y beta) t) (𝓝[>] 0)
        (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hab : Tendsto (fun beta : ℝ ↦ alpha / beta) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop halpha tendsto_inv_nhdsGT_zero).congr fun beta ↦ by ring
  have hpow : Tendsto (fun beta : ℝ ↦ t ^ (-beta)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun beta : ℝ ↦ t ^ (-beta)) 0 :=
      continuousAt_const.rpow continuousAt_neg (Or.inl ht.ne')
    simpa only [neg_zero, Real.rpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun beta : ℝ ↦ -(alpha / beta) * t ^ (-beta)) (𝓝[>] 0) atBot :=
    ((hab.atTop_mul_pos zero_lt_one hpow).const_mul_atTop_of_neg
      (by norm_num : (-1 : ℝ) < 0)).congr fun beta ↦ by ring
  have hF0 : Tendsto (fun beta ↦ korfFactor alpha beta t) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp htop).congr fun beta ↦ (korfFactor_of_pos alpha beta ht).symm
  have hev_b : ∀ᶠ beta in 𝓝[>] (0 : ℝ), 0 < beta := self_mem_nhdsWithin
  exact tendsto_korf_moments_of_korfFactor_zero P X Y (fun _ ↦ alpha) id (fun _ ↦ t) hrho hj
    (Filter.Eventually.of_forall fun _ ↦ halpha) hev_b
    (Filter.Eventually.of_forall fun _ ↦ ht) (hev_b.mono fun beta hb ↦ hproc beta hb) hF0

/-- Table 4 Case (I) parameter limit `β → +∞` when `1 ≤ t` (in particular for `t > 1`). -/
theorem tendsto_korf_atTop_beta (P : ℝ → Measure Ω)
    [∀ beta, IsProbabilityMeasure (P beta)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho alpha : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 1 ≤ t)
    (hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) (X beta) (Y beta)
      (fun s ↦ rho * korfInactRate rho alpha beta s) (korfInactRate rho alpha beta) j) :
    Tendsto (fun beta ↦ meanX (P beta) (X beta) t) atTop (𝓝 (2 * (j : ℝ))) ∧
      Tendsto (fun beta ↦ meanY (P beta) (Y beta) t) atTop (𝓝 ((j : ℝ) / (rho - 1))) ∧
      Tendsto (fun beta ↦ varX (P beta) (X beta) t) atTop
        (𝓝 (2 * (j : ℝ) * (rho + 1) / (rho - 1))) ∧
      Tendsto (fun beta ↦ varY (P beta) (Y beta) t) atTop
        (𝓝 ((j : ℝ) * (rho ^ 2 + 3 * rho + 2 - 8 * rho * Real.log 2) / (rho - 1) ^ 3)) ∧
      Tendsto (fun beta ↦ covXY (P beta) (X beta) (Y beta) t) atTop
        (𝓝 (2 * (j : ℝ) * (1 + rho - rho * Real.log 4) / (rho - 1) ^ 2)) ∧
      Tendsto (fun beta ↦ corrIndex (P beta) (X beta) (Y beta) t) atTop
        (𝓝 ((1 - (j : ℝ) + rho + (j : ℝ) * rho - rho * Real.log 4) /
          ((j : ℝ) * (rho - 1)))) := by
  have hev_b : ∀ᶠ beta in atTop, (0 : ℝ) < beta := eventually_gt_atTop (0 : ℝ)
  have hdiv0 : Tendsto (fun beta : ℝ ↦ alpha / beta) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hprod0 : Tendsto (fun beta : ℝ ↦ (alpha / beta) * t ^ (-beta)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv0 ?_ ?_
    · filter_upwards [hev_b] with beta hb
      exact mul_nonneg (div_pos halpha hb).le (Real.rpow_pos_of_pos (by linarith) _).le
    · filter_upwards [hev_b] with beta hb
      have htb : 1 ≤ t ^ beta := Real.one_le_rpow ht hb.le
      have hle1 : t ^ (-beta) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ htb
      exact mul_le_of_le_one_right (div_pos halpha hb).le hle1
  have hF1 : Tendsto (fun beta ↦ korfFactor alpha beta t) atTop (𝓝 1) := by
    have hexp : Tendsto (fun beta : ℝ ↦ Real.exp (-((alpha / beta) * t ^ (-beta)))) atTop
        (𝓝 1) := by
      simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hprod0.neg
    refine hexp.congr fun beta ↦ ?_
    rw [korfFactor_of_pos alpha beta (by linarith), neg_mul]
  exact tendsto_korf_moments_of_korfFactor_one P X Y (fun _ ↦ alpha) id (fun _ ↦ t) hrho hj
    (Filter.Eventually.of_forall fun _ ↦ halpha) hev_b
    (Filter.Eventually.of_forall fun _ ↦ by linarith) (hev_b.mono fun beta hb ↦ hproc beta hb) hF1

/-- Parameter limit `β → +∞` when `0 < t < 1` (contrasting Table 4 L1247, which omits `t ≥ 1`). -/
theorem tendsto_korf_atTop_beta_lt_one (P : ℝ → Measure Ω)
    [∀ beta, IsProbabilityMeasure (P beta)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho alpha : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) (X beta) (Y beta)
      (fun s ↦ rho * korfInactRate rho alpha beta s) (korfInactRate rho alpha beta) j) :
    Tendsto (fun beta ↦ meanX (P beta) (X beta) t) atTop (𝓝 (j : ℝ)) ∧
      Tendsto (fun beta ↦ meanY (P beta) (Y beta) t) atTop (𝓝 0) ∧
      Tendsto (fun beta ↦ varX (P beta) (X beta) t) atTop (𝓝 0) ∧
      Tendsto (fun beta ↦ varY (P beta) (Y beta) t) atTop (𝓝 0) ∧
      Tendsto (fun beta ↦ covXY (P beta) (X beta) (Y beta) t) atTop (𝓝 0) ∧
      Tendsto (fun beta ↦ corrIndex (P beta) (X beta) (Y beta) t) atTop
        (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hev_b : ∀ᶠ beta in atTop, (0 : ℝ) < beta := eventually_gt_atTop (0 : ℝ)
  have hu : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hlu : 0 < Real.log (t⁻¹) := Real.log_pos hu
  have hexp_div : Tendsto
      (fun beta : ℝ ↦ Real.exp (beta * Real.log (t⁻¹)) / (beta * Real.log (t⁻¹)))
      atTop atTop := by
    simpa only [Function.comp_def, id_eq, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.atTop_mul_const hlu)
  have htop : Tendsto (fun beta : ℝ ↦ -(alpha / beta) * t ^ (-beta)) atTop atBot := by
    have hpos : Tendsto (fun beta : ℝ ↦ (alpha * Real.log (t⁻¹)) *
        (Real.exp (beta * Real.log (t⁻¹)) / (beta * Real.log (t⁻¹)))) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos halpha hlu) hexp_div
    refine (hpos.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)).congr'
      (hev_b.mono fun beta hb ↦ ?_)
    dsimp only
    calc -1 * (alpha * Real.log (t⁻¹) * (Real.exp (beta * Real.log (t⁻¹)) /
            (beta * Real.log (t⁻¹))))
        = -(alpha / beta) * (Real.log (t⁻¹) / Real.log (t⁻¹)) *
            Real.exp (Real.log (t⁻¹) * beta) := by ring
      _ = -(alpha / beta) * t ^ (-beta) := by
            rw [div_self hlu.ne', mul_one, ← Real.rpow_def_of_pos (inv_pos.mpr ht0),
              Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
  have hF0 : Tendsto (fun beta ↦ korfFactor alpha beta t) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp htop).congr fun beta ↦ (korfFactor_of_pos alpha beta ht0).symm
  exact tendsto_korf_moments_of_korfFactor_zero P X Y (fun _ ↦ alpha) id (fun _ ↦ t) hrho hj
    (Filter.Eventually.of_forall fun _ ↦ halpha) hev_b
    (Filter.Eventually.of_forall fun _ ↦ ht0) (hev_b.mono fun beta hb ↦ hproc beta hb) hF0

/-- **Table 4 L1245 erratum counterexample (`α → +∞` limit of `r`)**: at `ρ = 2, β = 1, j = 2`,
`t = 1`, `r(1; 2) → 1 / 2` as `α → +∞`, refuting Table 4's
`(ρ + 1) (j - 1) / (j (ρ - 1)) = 3 / 2`. -/
theorem erratum_korf_corrIndex_alpha_atTop_counterexample :
    ∃ (P : ℝ → Measure CanonicalSpace) (_ : ∀ alpha, IsProbabilityMeasure (P alpha))
      (_ : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * korfInactRate 2 alpha 1 s) (korfInactRate 2 alpha 1) 2),
      Tendsto (fun alpha ↦ corrIndex (P alpha) canonicalSpreaders canonicalInactives 1)
        atTop (𝓝 (1 / 2 : ℝ)) ∧
      ¬ Tendsto (fun alpha ↦ corrIndex (P alpha) canonicalSpreaders canonicalInactives 1)
        atTop (𝓝 (((2 : ℝ) + 1) * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) * (2 - 1)))) := by
  let P : ℝ → Measure CanonicalSpace := fun alpha ↦
    if ha : 0 < alpha then
      canonicalMeasure (fun s ↦ (2 : ℝ) * korfInactRate 2 alpha 1 s) (korfInactRate 2 alpha 1)
        (continuousOn_const.mul (continuousOn_korfInactRate (by norm_num) ha zero_lt_one))
        (continuousOn_korfInactRate (by norm_num) ha zero_lt_one)
        (fun s _ ↦ mul_nonneg (by norm_num) (korfInactRate_nonneg (by norm_num) ha 1 s))
        (fun s _ ↦ korfInactRate_nonneg (by norm_num) ha 1 s) 2
    else
      canonicalMeasure (fun _ ↦ (2 : ℝ) * 1) (fun _ ↦ 1) continuousOn_const continuousOn_const
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 2
  have hprob : ∀ alpha, IsProbabilityMeasure (P alpha) := fun alpha ↦ by
    dsimp [P]; split_ifs <;> infer_instance
  have hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) canonicalSpreaders
      canonicalInactives (fun s ↦ (2 : ℝ) * korfInactRate 2 alpha 1 s)
      (korfInactRate 2 alpha 1) 2 := fun alpha ha ↦ by
    have heq : P alpha = canonicalMeasure (fun s ↦ (2 : ℝ) * korfInactRate 2 alpha 1 s)
        (korfInactRate 2 alpha 1)
        (continuousOn_const.mul (continuousOn_korfInactRate (by norm_num) ha zero_lt_one))
        (continuousOn_korfInactRate (by norm_num) ha zero_lt_one)
        (fun s _ ↦ mul_nonneg (by norm_num) (korfInactRate_nonneg (by norm_num) ha 1 s))
        (fun s _ ↦ korfInactRate_nonneg (by norm_num) ha 1 s) 2 := by
      dsimp only [P]
      split_ifs with h
      · rfl
      · exact (h ha).elim
    have hfrom : ∀ (Q : Measure CanonicalSpace) [IsProbabilityMeasure Q],
        Q = canonicalMeasure (fun s ↦ (2 : ℝ) * korfInactRate 2 alpha 1 s)
            (korfInactRate 2 alpha 1)
            (continuousOn_const.mul (continuousOn_korfInactRate (by norm_num) ha zero_lt_one))
            (continuousOn_korfInactRate (by norm_num) ha zero_lt_one)
            (fun s _ ↦ mul_nonneg (by norm_num) (korfInactRate_nonneg (by norm_num) ha 1 s))
            (fun s _ ↦ korfInactRate_nonneg (by norm_num) ha 1 s) 2 →
          IsTwoDimBirthDeathProcess Q canonicalSpreaders canonicalInactives
            (fun s ↦ (2 : ℝ) * korfInactRate 2 alpha 1 s) (korfInactRate 2 alpha 1) 2 := by
      rintro Q _ rfl; exact inferInstance
    exact hfrom (P alpha) heq
  have hlim := (tendsto_korf_atTop_alpha P (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) (rho := 2) (beta := 1) (j := 2)
    (by norm_num) zero_lt_one (by decide) zero_lt_one hproc).2.2.2.2.2
  norm_num at hlim
  refine ⟨P, hprob, hproc, hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  norm_num at heq

/-- **Table 4 L1246 erratum counterexample (`β → 0⁺` limit of `r`)**: at `ρ = 2, α = 1, j = 1,
t = 1`, `r(1; 1) → 0` as `β → 0⁺`, refuting Table 4's `(j - 1 + ρ j + ρ) / (j (ρ - 1)) = 4`. -/
theorem erratum_korf_corrIndex_beta_zero_counterexample :
    ∃ (P : ℝ → Measure CanonicalSpace) (_ : ∀ beta, IsProbabilityMeasure (P beta))
      (_ : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * korfInactRate 2 1 beta s) (korfInactRate 2 1 beta) 1),
      Tendsto (fun beta ↦ corrIndex (P beta) canonicalSpreaders canonicalInactives 1)
        (𝓝[>] 0) (𝓝 (0 : ℝ)) ∧
      ¬ Tendsto (fun beta ↦ corrIndex (P beta) canonicalSpreaders canonicalInactives 1)
        (𝓝[>] 0) (𝓝 ((((1 : ℕ) : ℝ) - 1 + (2 : ℝ) * ((1 : ℕ) : ℝ) + 2) /
          (((1 : ℕ) : ℝ) * (2 - 1)))) := by
  let P : ℝ → Measure CanonicalSpace := fun beta ↦
    if hb : 0 < beta then
      canonicalMeasure (fun s ↦ (2 : ℝ) * korfInactRate 2 1 beta s) (korfInactRate 2 1 beta)
        (continuousOn_const.mul (continuousOn_korfInactRate (by norm_num) zero_lt_one hb))
        (continuousOn_korfInactRate (by norm_num) zero_lt_one hb)
        (fun s _ ↦ mul_nonneg (by norm_num) (korfInactRate_nonneg (by norm_num) zero_lt_one beta s))
        (fun s _ ↦ korfInactRate_nonneg (by norm_num) zero_lt_one beta s) 1
    else
      canonicalMeasure (fun _ ↦ (2 : ℝ) * 1) (fun _ ↦ 1) continuousOn_const continuousOn_const
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 1
  have hprob : ∀ beta, IsProbabilityMeasure (P beta) := fun beta ↦ by
    dsimp [P]; split_ifs <;> infer_instance
  have hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) canonicalSpreaders
      canonicalInactives (fun s ↦ (2 : ℝ) * korfInactRate 2 1 beta s)
      (korfInactRate 2 1 beta) 1 := fun beta hb ↦ by
    have heq : P beta = canonicalMeasure (fun s ↦ (2 : ℝ) * korfInactRate 2 1 beta s)
        (korfInactRate 2 1 beta)
        (continuousOn_const.mul (continuousOn_korfInactRate (by norm_num) zero_lt_one hb))
        (continuousOn_korfInactRate (by norm_num) zero_lt_one hb)
        (fun s _ ↦ mul_nonneg (by norm_num)
          (korfInactRate_nonneg (by norm_num) zero_lt_one beta s))
        (fun s _ ↦ korfInactRate_nonneg (by norm_num) zero_lt_one beta s) 1 := by
      dsimp only [P]
      split_ifs with h
      · rfl
      · exact (h hb).elim
    have hfrom : ∀ (Q : Measure CanonicalSpace) [IsProbabilityMeasure Q],
        Q = canonicalMeasure (fun s ↦ (2 : ℝ) * korfInactRate 2 1 beta s)
            (korfInactRate 2 1 beta)
            (continuousOn_const.mul (continuousOn_korfInactRate (by norm_num) zero_lt_one hb))
            (continuousOn_korfInactRate (by norm_num) zero_lt_one hb)
            (fun s _ ↦ mul_nonneg (by norm_num)
              (korfInactRate_nonneg (by norm_num) zero_lt_one beta s))
            (fun s _ ↦ korfInactRate_nonneg (by norm_num) zero_lt_one beta s) 1 →
          IsTwoDimBirthDeathProcess Q canonicalSpreaders canonicalInactives
            (fun s ↦ (2 : ℝ) * korfInactRate 2 1 beta s) (korfInactRate 2 1 beta) 1 := by
      rintro Q _ rfl; exact inferInstance
    exact hfrom (P beta) heq
  have hlim := (tendsto_korf_nhdsGT_zero_beta P (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) (rho := 2) (alpha := 1) (j := 1)
    (by norm_num) zero_lt_one le_rfl zero_lt_one hproc).2.2.2.2.2
  norm_num at hlim
  refine ⟨P, hprob, hproc, hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  norm_num at heq

/-- **Table 4 L1243/L1244/L1247 erratum counterexample (`t → +∞` limit of `r`)**: at
`ρ = 2, α = 1, β = 1, j = 2`, `r(t; 2) → (5 - 2 log 4) / 2`, refuting Table 4's `j - 1`
sign `(7 - 2 log 4) / 2`. -/
theorem erratum_korf_corrIndex_large_limit_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * korfInactRate 2 1 1 s) (korfInactRate 2 1 1) 2),
      Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
        (𝓝 ((1 - ((2 : ℕ) : ℝ) + (2 : ℝ) + ((2 : ℕ) : ℝ) * 2 - 2 * Real.log 4) /
          (((2 : ℕ) : ℝ) * (2 - 1)))) ∧
      ¬ Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
        (𝓝 ((((2 : ℕ) : ℝ) - 1 + (2 : ℝ) + ((2 : ℕ) : ℝ) * 2 - 2 * Real.log 4) /
          (((2 : ℕ) : ℝ) * (2 - 1)))) := by
  refine exists_korf_canonical_211 2 fun P _ _ ↦ ?_
  have hlim := (tendsto_korf_atTop_t P canonicalSpreaders canonicalInactives
    (rho := 2) (alpha := 1) (beta := 1) (j := 2)
    (by norm_num) zero_lt_one zero_lt_one (by decide)).2.2.2.2.2
  refine ⟨hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  norm_num at heq

end KorfLimits

end Papers.arxiv_2405_06123

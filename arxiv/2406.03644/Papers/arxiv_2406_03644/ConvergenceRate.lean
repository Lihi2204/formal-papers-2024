module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "On Exponential
   Convergence of Random Variables", arXiv:2406.03644, https://arxiv.org/abs/2406.03644, DOI:
   https://doi.org/10.4064/am2540-7-2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Probability.Process.HittingTime

/-!
# Exponential Convergence Rate of Sequences and Random Variables

This module formalizes the general exponential convergence rate theory from Dawid Tarłowski,
*On Exponential Convergence of Random Variables* (`arXiv:2406.03644`), covering the deterministic
root-test rate functional $\overline{R}(x_t) = \limsup_{t \to \infty} \sqrt[t]{x_t}$ in `ℝ≥0∞`,
its six equivalent characterizations via logarithmic growth, bounded ratios, vanishing ratios,
summability, and iterated tail series, logarithmic asymptotics of deterministic hitting times,
the almost-sure bound comparing trajectory convergence rates against expectation convergence rates,
the right-hand limit bound for tail-probability convergence rates, and the essential-supremum
lower bound.

## Main declarations

- `Papers.arxiv_2406_03644.expConvRate`: exponential convergence rate
  $\limsup_{t \to \infty} x_t^{1/t}$ in `ℝ≥0∞`.
- `Papers.arxiv_2406_03644.log_expConvRate`,
  `Papers.arxiv_2406_03644.exp_limsup_inv_mul_log`: logarithm and exponential representations
  of `expConvRate` in `EReal`.
- `Papers.arxiv_2406_03644.measurable_expConvRate`,
  `Papers.arxiv_2406_03644.measurable_expConvRate_ofReal`: measurability of trajectorywise
  exponential convergence rates.
- `Papers.arxiv_2406_03644.expConvRate_le_one_of_tendsto_zero`,
  `Papers.arxiv_2406_03644.expConvRate_inv_nat_add_one`,
  `Papers.arxiv_2406_03644.tendsto_zero_of_expConvRate_lt_one`,
  `Papers.arxiv_2406_03644.exists_subseq_ge_pow_of_one_lt_expConvRate`: convergence and
  exponential divergence regimes relative to unit rate.
- `Papers.arxiv_2406_03644.expConvRate_le_tfae`: six-way equivalence characterizing
  `expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C` for nonnegative sequences.
- `Papers.arxiv_2406_03644.exists_tsum_tail_div_pow_lt_top_of_expConvRate_lt`: eventual
  double-tail series finiteness in `ℝ≥0∞` whenever `expConvRate y < ENNReal.ofReal R`.
- `Papers.arxiv_2406_03644.limsup_hittingAfter_div_abs_log_le`: upper bound on
  $\limsup_{\varepsilon \to 0^+} \tau_\varepsilon / |\log \varepsilon|$ for deterministic sequences
  with exponential rate $C \in (0, 1)$.
- `Papers.arxiv_2406_03644.expConvRate_eq_sInf`,
  `Papers.arxiv_2406_03644.bddAbove_and_le_sSup_mul_pow_of_expConvRate_lt`: infimum representation
  of `expConvRate` over geometric upper bounds $x_t \le M_R R^t$.
- `Papers.arxiv_2406_03644.prob_expConvRate_le_lintegral`,
  `Papers.arxiv_2406_03644.ae_expConvRate_le_lintegral`: almost-sure and probability-one
  trajectory rate bounds in terms of the expectation rate.
- `Papers.arxiv_2406_03644.expConvRate_meas_ge_le_lintegral`,
  `Papers.arxiv_2406_03644.exists_tendsto_expConvRate_meas_ge_le`: Chebyshev bound and
  existence of the right-hand limit
  $\lim_{\varepsilon \to 0^+} \limsup_{t \to \infty} \mathbb{P}[X_t \ge \varepsilon]^{1/t}$
  bounded by the expectation rate.
- `Papers.arxiv_2406_03644.essSup_expConvRate_le_lintegral`,
  `Papers.arxiv_2406_03644.coe_essSup_expConvRate_eq_sInf`,
  `Papers.arxiv_2406_03644.essSup_coe_expConvRate_eq_sInf`,
  `Papers.arxiv_2406_03644.sInf_prob_eq_one_le_expConvRate_lintegral`: essential-supremum lower
  bound on the expectation convergence rate.

## Source correspondence

Corresponds to `Exponential.Tar.tex` (`arXiv:2406.03644`):
- Equation (1), Definition 1, and Equation (7):
  `expConvRate`, `measurable_expConvRate`, `measurable_expConvRate_ofReal`.
- Section 2 prose after Definition 1 (line 210):
  `expConvRate_le_one_of_tendsto_zero`, `expConvRate_inv_nat_add_one`,
  `tendsto_zero_of_expConvRate_lt_one`, `exists_subseq_ge_pow_of_one_lt_expConvRate`.
- Observation 1 (`\label{O1}`, items 1–6 and hitting-time display):
  `expConvRate_le_tfae`, `expConvRate_ofReal_le_iff_limsup_log_le`,
  `expConvRate_ofReal_le_iff_forall_bddAbove`, `expConvRate_ofReal_le_iff_forall_tendsto_zero`,
  `expConvRate_ofReal_le_iff_forall_summable`, `expConvRate_ofReal_le_iff_forall_tsum_tail_lt_top`,
  `exists_tsum_tail_div_pow_lt_top_of_expConvRate_lt`, `limsup_hittingAfter_div_abs_log_le`.
- Equation (6): `expConvRate_eq_sInf`,
  `bddAbove_and_le_sSup_mul_pow_of_expConvRate_lt`.
- Theorem 2 and Equation (2):
  `ae_expConvRate_ennreal_le_lintegral`, `prob_expConvRate_ennreal_le_lintegral`,
  `ae_expConvRate_le_lintegral`, `prob_expConvRate_le_lintegral`.
- Equation (4): `expConvRate_meas_ge_le_lintegral`,
  `exists_tendsto_expConvRate_meas_ge_le`.
- Conclusion 3: `essSup_expConvRate_ennreal_le_lintegral`,
  `essSup_expConvRate_le_lintegral`, `coe_essSup_expConvRate_eq_sInf`,
  `essSup_coe_expConvRate_eq_sInf`, `sInf_prob_eq_one_le_expConvRate_lintegral`,
  `coe_essSup_expConvRate_eq_sInf_image_real`,
  `sInf_image_real_prob_eq_one_le_expConvRate_lintegral`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_03644

/-! ### Exponential convergence rate and basic API -/

/-- Exponential convergence rate `limsup_{t → ∞} (x_t)^{1/t}` in `ℝ≥0∞` for a
discrete-time sequence `x : ℕ → ℝ≥0∞` (with `∞^{1/t} = ∞` for `t ≥ 1`). -/
noncomputable def expConvRate (x : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun t : ℕ ↦ x t ^ (t : ℝ)⁻¹) atTop

/-- Unfolded formula for `expConvRate` as a `limsup` along `atTop`. -/
theorem expConvRate_def (x : ℕ → ℝ≥0∞) :
    expConvRate x = limsup (fun t : ℕ ↦ x t ^ (t : ℝ)⁻¹) atTop := by
  rfl

/-- Two sequences that agree eventually have the same exponential convergence rate. -/
theorem expConvRate_congr {x y : ℕ → ℝ≥0∞} (h : x =ᶠ[atTop] y) :
    expConvRate x = expConvRate y :=
  limsup_congr (h.mono fun t ht ↦ by rw [ht])

/-- Eventual pointwise inequality implies monotonicity of `expConvRate`. -/
theorem expConvRate_mono {x y : ℕ → ℝ≥0∞} (h : ∀ᶠ t in atTop, x t ≤ y t) :
    expConvRate x ≤ expConvRate y :=
  limsup_le_limsup (h.mono fun t ht ↦ ENNReal.rpow_le_rpow ht (inv_nonneg.mpr t.cast_nonneg))

@[simp]
theorem expConvRate_const_zero : expConvRate (fun _ ↦ 0) = 0 := by
  have h : (fun t : ℕ ↦ (0 : ℝ≥0∞) ^ (t : ℝ)⁻¹) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact ENNReal.zero_rpow_of_pos (inv_pos.mpr (Nat.cast_pos.mpr ht))
  rw [expConvRate_def, limsup_congr h, limsup_const]

@[simp]
theorem expConvRate_zero : expConvRate 0 = 0 :=
  expConvRate_const_zero

@[simp]
theorem expConvRate_geom (r : ℝ≥0∞) : expConvRate (fun t ↦ r ^ t) = r := by
  have h : (fun t : ℕ ↦ (r ^ t) ^ (t : ℝ)⁻¹) =ᶠ[atTop] fun _ ↦ r := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ ht_ne, ENNReal.rpow_one]
  rw [expConvRate_def, limsup_congr h, limsup_const]

@[simp]
theorem expConvRate_const_one : expConvRate (fun _ ↦ 1) = 1 := by
  simpa using expConvRate_geom 1

/-- Order isomorphism `y ↦ y ^ p` on `ℝ≥0∞` for positive `p : ℝ`. -/
private noncomputable def ennrealRpowOrderIso {p : ℝ} (hp : 0 < p) : ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun y := y ^ p
  invFun y := y ^ p⁻¹
  left_inv y := by dsimp; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  right_inv y := by dsimp; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  map_rel_iff' := by
    intro a b
    dsimp
    refine ⟨fun hab ↦ ?_, fun hab ↦ ENNReal.rpow_le_rpow hab hp.le⟩
    have h1 := ENNReal.rpow_le_rpow hab (inv_nonneg.mpr hp.le)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at h1

/-- Order isomorphism `y ↦ r * y` on `ℝ≥0∞` for `0 < r < ⊤`. -/
private noncomputable def ennrealMulOrderIso {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr_top : r ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun y := r * y
  invFun y := r⁻¹ * y
  left_inv y := by dsimp; rw [← mul_assoc, ENNReal.inv_mul_cancel hr₀ hr_top, one_mul]
  right_inv y := by dsimp; rw [← mul_assoc, ENNReal.mul_inv_cancel hr₀ hr_top, one_mul]
  map_rel_iff' := by
    intro a b
    dsimp
    refine ⟨fun h ↦ ?_, fun h ↦ by gcongr⟩
    have h' : r⁻¹ * (r * a) ≤ r⁻¹ * (r * b) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hr₀ hr_top, one_mul, one_mul] at h'

@[simp]
theorem expConvRate_rpow (x : ℕ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    expConvRate (fun t ↦ x t ^ p) = expConvRate x ^ p := by
  change limsup (fun t : ℕ ↦ (x t ^ p) ^ (t : ℝ)⁻¹) atTop = ennrealRpowOrderIso hp (expConvRate x)
  rw [expConvRate_def, OrderIso.limsup_apply]
  refine limsup_congr (Eventually.of_forall fun t ↦ ?_)
  change (x t ^ p) ^ (t : ℝ)⁻¹ = (x t ^ (t : ℝ)⁻¹) ^ p
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]

/-- Helper sequence `((n + 1 : ℕ) : ℝ≥0∞)⁻¹` tending to `0` as `n → ∞`. -/
private theorem tendsto_inv_nat_add_one_nhds_zero :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)

/-- Multiplying a sequence by a finite nonzero constant leaves `expConvRate` unchanged. -/
theorem expConvRate_const_mul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (x : ℕ → ℝ≥0∞) :
    expConvRate (fun t ↦ c * x t) = expConvRate x := by
  have hle : ∀ {d : ℝ≥0∞}, d ≠ 0 → d ≠ ⊤ → ∀ y : ℕ → ℝ≥0∞,
      expConvRate (fun t ↦ d * y t) ≤ expConvRate y := by
    intro d hd₀ hd_top y
    by_cases hy_top : expConvRate y = ⊤
    · simp [hy_top]
    · have hd_tendsto : Tendsto (fun t : ℕ ↦ d ^ (t : ℝ)⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hlog_real : ENNReal.log d = (Real.log d.toReal : EReal) :=
          ENNReal.log_pos_real hd₀ hd_top
        have hmul : Tendsto (fun t : ℕ ↦ ((t : ℝ)⁻¹ : ℝ) * ENNReal.log d) atTop (𝓝 0) := by
          simp_rw [hlog_real, ← EReal.coe_mul]
          have h0 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log d.toReal) atTop (𝓝 0) := by
            simpa using hinv.mul_const (Real.log d.toReal)
          exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp h0
        exact (EReal.tendsto_exp_nhds_zero_nhds_one.comp hmul).congr fun t ↦
          (ENNReal.rpow_eq_exp_mul_log d (t : ℝ)⁻¹).symm
      have hbound : ∀ n : ℕ,
          expConvRate (fun t ↦ d * y t) ≤ (1 + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * expConvRate y := by
        intro n
        set r : ℝ≥0∞ := 1 + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
        have hinv₀ : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
          ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
        have hinv_top : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ⊤ :=
          ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
        have hr1 : 1 < r := ENNReal.lt_add_right ENNReal.one_ne_top hinv₀
        have hr₀ : r ≠ 0 := (zero_lt_one.trans hr1).ne'
        have hr_top : r ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hinv_top⟩).ne
        have hev : ∀ᶠ t in atTop, (d * y t) ^ (t : ℝ)⁻¹ ≤ r * y t ^ (t : ℝ)⁻¹ := by
          filter_upwards [(tendsto_order.mp hd_tendsto).2 r hr1] with t ht
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr t.cast_nonneg)]
          gcongr
        calc
          expConvRate (fun t ↦ d * y t)
              ≤ limsup (fun t : ℕ ↦ ennrealMulOrderIso hr₀ hr_top (y t ^ (t : ℝ)⁻¹)) atTop :=
            limsup_le_limsup hev
          _ = ennrealMulOrderIso hr₀ hr_top (expConvRate y) := by
            rw [expConvRate_def, OrderIso.limsup_apply]
          _ = r * expConvRate y := rfl
      have htend_r : Tendsto (fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * expConvRate y)
          atTop (𝓝 (expConvRate y)) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one_nhds_zero
        simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hy_top)
      exact ge_of_tendsto htend_r (Eventually.of_forall hbound)
  refine le_antisymm (hle hc₀ hc_top x) ?_
  have hinv₀ : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hc_top
  have hinv_top : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc₀
  calc
    expConvRate x = expConvRate (fun t ↦ c⁻¹ * (c * x t)) := by
      refine expConvRate_congr (Eventually.of_forall fun t ↦ ?_)
      dsimp
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]
    _ ≤ expConvRate (fun t ↦ c * x t) := hle hinv₀ hinv_top _

/-- Logarithm of `expConvRate` in `EReal` equals the `limsup` of `(1 / t) * log (x_t)`. -/
theorem log_expConvRate (x : ℕ → ℝ≥0∞) :
    (expConvRate x).log =
      limsup (fun t : ℕ ↦ ((t : ℝ)⁻¹ : ℝ) * (x t).log) atTop := by
  change ENNReal.logOrderIso (expConvRate x) = _
  rw [expConvRate_def, OrderIso.limsup_apply]
  exact limsup_congr (Eventually.of_forall fun _ ↦ ENNReal.log_rpow)

/-- Exponential of `limsup_{t → ∞} (1 / t) * log (x_t)` in `EReal` recovers `expConvRate x`. -/
theorem exp_limsup_inv_mul_log (x : ℕ → ℝ≥0∞) :
    EReal.exp (limsup (fun t : ℕ ↦ ((t : ℝ)⁻¹ : ℝ) * (x t).log) atTop) = expConvRate x := by
  rw [← log_expConvRate, ENNReal.exp_log]

/-- Trajectorywise `expConvRate` of a sequence of measurable `ℝ≥0∞`-valued functions is
measurable. -/
theorem measurable_expConvRate {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ t, Measurable (X t)) :
    Measurable (fun ω ↦ expConvRate (fun t ↦ X t ω)) := by
  simp_rw [expConvRate_def]
  exact Measurable.limsup fun t ↦ (hX t).pow_const (t : ℝ)⁻¹

/-- Trajectorywise `expConvRate` of `ENNReal.ofReal (X t ω)` for measurable real-valued random
variables is measurable. -/
theorem measurable_expConvRate_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    Measurable (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) :=
  measurable_expConvRate fun t ↦ (hX t).ennreal_ofReal

/-! ### Prose characterizations around rate `1` -/

/-- Helper converting `z ^ (i : ℝ)⁻¹ ≤ r` for `1 ≤ i` into `z ≤ r ^ i`. -/
private theorem le_pow_of_rpow_inv_le {z r : ℝ≥0∞} {i : ℕ} (hi : 1 ≤ i)
    (h : z ^ (i : ℝ)⁻¹ ≤ r) : z ≤ r ^ i := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hpow := ENNReal.rpow_le_rpow h hi_pos.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hi_pos.ne', ENNReal.rpow_one,
    ENNReal.rpow_natCast] at hpow

/-- A nonnegative real sequence converging to `0` has exponential convergence rate at most `1`. -/
theorem expConvRate_le_one_of_tendsto_zero {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    (h0 : Tendsto x atTop (𝓝 0)) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ 1 := by
  have hev : ∀ᶠ t in atTop, ENNReal.ofReal (x t) ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hx t)] at ht
    simpa using ENNReal.ofReal_le_ofReal ht.le
  exact (expConvRate_mono hev).trans_eq expConvRate_const_one

/-- The harmonic sequence `(t + 1)⁻¹` converges to `0` while having exponential convergence rate
`1`, illustrating that unit exponential rate does not distinguish convergence from non-convergence
(compare `expConvRate_const_one`). -/
theorem expConvRate_inv_nat_add_one :
    expConvRate (fun t : ℕ ↦ ENNReal.ofReal ((t : ℝ) + 1)⁻¹) = 1 := by
  have htend : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine le_antisymm (expConvRate_le_one_of_tendsto_zero (fun t ↦ by positivity) htend) ?_
  have hbelow : ∀ R : ℝ, 0 < R → R < 1 →
      ENNReal.ofReal R ≤ expConvRate (fun t : ℕ ↦ ENNReal.ofReal ((t : ℝ) + 1)⁻¹) := by
    intro R hR0 hR1
    set δ : ℝ := R⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hR0).mpr hR1)
    have hRinv : 1 + δ = R⁻¹ := by dsimp [δ]; ring
    have hpow_le : ∀ t : ℕ, (δ * R) * R ^ t ≤ ((t : ℝ) + 1)⁻¹ := by
      intro t
      have hbern : 1 + ((t + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (t + 1) :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (t + 1)
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hmul : ((t : ℝ) + 1) * (δ * R) ≤ R⁻¹ ^ t := by
        calc
          ((t : ℝ) + 1) * (δ * R) = (((t + 1 : ℕ) : ℝ) * δ) * R := by push_cast; ring
          _ ≤ (1 + δ) ^ (t + 1) * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
          _ = R⁻¹ ^ t := by
            rw [hRinv, pow_succ, mul_assoc, inv_mul_cancel₀ hR0.ne', mul_one]
      rw [← one_div, le_div_iff₀ ht1_pos]
      calc
        (δ * R) * R ^ t * ((t : ℝ) + 1) = (((t : ℝ) + 1) * (δ * R)) * R ^ t := by ring
        _ ≤ R⁻¹ ^ t * R ^ t := mul_le_mul_of_nonneg_right hmul (pow_nonneg hR0.le t)
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow]
    have hev : ∀ᶠ t : ℕ in atTop,
        ENNReal.ofReal (δ * R) * ENNReal.ofReal R ^ t ≤ ENNReal.ofReal ((t : ℝ) + 1)⁻¹ :=
      Eventually.of_forall fun t ↦ by
        rw [← ENNReal.ofReal_pow hR0.le, ← ENNReal.ofReal_mul (mul_nonneg hδ.le hR0.le)]
        exact ENNReal.ofReal_le_ofReal (hpow_le t)
    have hrate := expConvRate_mono hev
    rw [expConvRate_const_mul (ENNReal.ofReal_pos.mpr (mul_pos hδ hR0)).ne' ENNReal.ofReal_ne_top,
      expConvRate_geom] at hrate
    exact hrate
  have htend_R : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub).congr fun _ ↦ rfl
  refine le_of_tendsto htend_R (Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hbelow _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hn_gt1)) (sub_lt_self 1 (inv_pos.mpr hn_pos))

/-- A nonnegative real sequence with exponential convergence rate strictly below `1` converges to
`0`. -/
theorem tendsto_zero_of_expConvRate_lt_one {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    (hlt : expConvRate (fun t ↦ ENNReal.ofReal (x t)) < 1) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
  have hr_top : r ≠ ⊤ := (hr_lt.trans ENNReal.one_lt_top).ne
  set R : ℝ := r.toReal
  have hR_nonneg : 0 ≤ R := ENNReal.toReal_nonneg
  have hR_lt_one : R < 1 := by
    have : ENNReal.ofReal R < ENNReal.ofReal 1 := by
      simpa [R, ENNReal.ofReal_toReal hr_top] using hr_lt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp this
  rw [expConvRate_def] at hr_gt
  have hev_le : ∀ᶠ t : ℕ in atTop, x t ≤ R ^ t := by
    filter_upwards [eventually_lt_of_limsup_lt hr_gt, eventually_ge_atTop 1] with t ht ht1
    have hpow := le_pow_of_rpow_inv_le ht1 ht.le
    have hpow' : ENNReal.ofReal (x t) ≤ ENNReal.ofReal (R ^ t) := by
      simpa [R, ENNReal.ofReal_pow hR_nonneg, ENNReal.ofReal_toReal hr_top] using hpow
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hR_nonneg t)).mp hpow'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hR_nonneg hR_lt_one)
    (Eventually.of_forall hx) hev_le

/-- If a nonnegative real sequence has exponential convergence rate strictly greater than `1`,
some subsequence diverges at least exponentially fast. -/
theorem exists_subseq_ge_pow_of_one_lt_expConvRate {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    (hgt : 1 < expConvRate (fun t ↦ ENNReal.ofReal (x t))) :
    ∃ (r : ℝ) (φ : ℕ → ℕ), 1 < r ∧ StrictMono φ ∧ ∀ n, r ^ φ n ≤ x (φ n) := by
  obtain ⟨c, hc1, hc_lt⟩ := exists_between hgt
  set c' : ℝ≥0∞ := min c 2
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hc'1 : 1 < c' := lt_min hc1 h12
  have hc'_lt : c' < expConvRate (fun t ↦ ENNReal.ofReal (x t)) := min_lt_of_left_lt hc_lt
  have hc'_top : c' ≠ ⊤ := ((min_le_right c 2).trans_lt ENNReal.ofNat_lt_top).ne
  set r : ℝ := c'.toReal
  have hr1 : 1 < r := by
    have : (1 : ℝ≥0∞).toReal < c'.toReal := ENNReal.toReal_strict_mono hc'_top hc'1
    simpa [r] using this
  rw [expConvRate_def] at hc'_lt
  have hfreq_lt : ∃ᶠ t : ℕ in atTop, c' < ENNReal.ofReal (x t) ^ (t : ℝ)⁻¹ :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hc'_lt
  have hfreq : ∃ᶠ t : ℕ in atTop, r ^ t ≤ x t := by
    refine (hfreq_lt.and_eventually (eventually_ge_atTop 1)).mono fun t ⟨ht, ht1⟩ ↦ ?_
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hpow := ENNReal.rpow_le_rpow ht.le ht_pos.le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ ht_pos.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast] at hpow
    have hpow' : ENNReal.ofReal (r ^ t) ≤ ENNReal.ofReal (x t) := by
      simpa [r, ENNReal.ofReal_pow (zero_le_one.trans hr1.le),
        ENNReal.ofReal_toReal hc'_top] using hpow
    exact (ENNReal.ofReal_le_ofReal_iff (hx t)).mp hpow'
  obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨r, φ, hr1, hφ_mono, hφ⟩

/-! ### Characterizations of exponential decay and hitting-time asymptotics -/

/-- Equivalence between `ℕ` and `{i : ℕ // t ≤ i}` given by `k ↦ t + k`. -/
private def natAddEquivSubtypeGe (t : ℕ) : ℕ ≃ {i : ℕ // t ≤ i} where
  toFun k := ⟨t + k, Nat.le_add_right t k⟩
  invFun i := (i : ℕ) - t
  left_inv k := Nat.add_sub_cancel_left t k
  right_inv i := Subtype.ext (Nat.add_sub_of_le i.2)

/-- Tail geometric sum identity in `ℝ≥0∞` over `{i : ℕ // t ≤ i}`. -/
private theorem tsum_subtype_ge_geom (q : ℝ≥0∞) (t : ℕ) :
    (∑' i : {i : ℕ // t ≤ i}, q ^ (i : ℕ)) = q ^ t * (1 - q)⁻¹ := by
  rw [← (natAddEquivSubtypeGe t).tsum_eq]
  simp_rw [natAddEquivSubtypeGe, Equiv.coe_fn_mk, pow_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]

/-- Power of a quotient in `ℝ≥0∞`. -/
private theorem ennreal_div_pow (a b : ℝ≥0∞) (n : ℕ) : (a / b) ^ n = a ^ n / b ^ n := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]

/-- Eventual double-tail series finiteness in `ℝ≥0∞`: if `expConvRate y < ENNReal.ofReal R`,
then from some index `T` onward the iterated tail series of `y_i / R^i` is finite, even when
finitely many initial terms of `y` are `⊤`. -/
theorem exists_tsum_tail_div_pow_lt_top_of_expConvRate_lt {y : ℕ → ℝ≥0∞} {R : ℝ}
    (hrate : expConvRate y < ENNReal.ofReal R) :
    ∃ T : ℕ,
      (∑' t : {t : ℕ // T ≤ t},
        ∑' i : {i : ℕ // (t : ℕ) ≤ i}, y i / ENNReal.ofReal R ^ (i : ℕ)) < ⊤ := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hrate
  rw [expConvRate_def] at hr_gt
  have hev : ∀ᶠ i : ℕ in atTop, y i ^ (i : ℝ)⁻¹ < r := eventually_lt_of_limsup_lt hr_gt
  rw [eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨max T₀ 1, ?_⟩
  set T := max T₀ 1
  set q : ℝ≥0∞ := r / ENNReal.ofReal R
  have hq_lt_one : q < 1 := ENNReal.div_lt_of_lt_mul (by simpa using hr_lt)
  have hinv_lt_top : (1 - q)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq_lt_one)
  have hy_le : ∀ i : ℕ, T ≤ i → y i / ENNReal.ofReal R ^ i ≤ q ^ i := by
    intro i hi
    have hpow := le_pow_of_rpow_inv_le ((le_max_right T₀ 1).trans hi)
      (hT₀ i ((le_max_left T₀ 1).trans hi)).le
    exact (ENNReal.div_le_div_right hpow _).trans_eq (ennreal_div_pow r (ENNReal.ofReal R) i).symm
  have hinner : ∀ t : {t : ℕ // T ≤ t},
      (∑' i : {i : ℕ // (t : ℕ) ≤ i}, y i / ENNReal.ofReal R ^ (i : ℕ)) ≤
        q ^ (t : ℕ) * (1 - q)⁻¹ := fun t ↦
    (tsum_le_tsum fun i : {i : ℕ // (t : ℕ) ≤ i} ↦ hy_le i (t.2.trans i.2)).trans_eq
      (tsum_subtype_ge_geom q t)
  calc
    (∑' t : {t : ℕ // T ≤ t},
        ∑' i : {i : ℕ // (t : ℕ) ≤ i}, y i / ENNReal.ofReal R ^ (i : ℕ))
        ≤ ∑' t : {t : ℕ // T ≤ t}, q ^ (t : ℕ) * (1 - q)⁻¹ := tsum_le_tsum hinner
    _ = (∑' t : {t : ℕ // T ≤ t}, q ^ (t : ℕ)) * (1 - q)⁻¹ := ENNReal.tsum_mul_right
    _ = (q ^ T * (1 - q)⁻¹) * (1 - q)⁻¹ := by rw [tsum_subtype_ge_geom]
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (hq_lt_one.trans ENNReal.one_lt_top)) hinv_lt_top)
        hinv_lt_top

/-- Six-way characterization of exponential convergence rate at most `C` for a nonnegative
real sequence `x : ℕ → ℝ`: root-test rate bound, logarithmic rate bound, bounded scaled
trajectories, vanishing scaled trajectories, summable scaled series, and finite iterated tail
series. -/
theorem expConvRate_le_tfae {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t) {C : ℝ} (hC : 0 ≤ C) :
    List.TFAE
      [expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C,
       limsup (fun t : ℕ ↦ (t : EReal)⁻¹ * (ENNReal.ofReal (x t)).log) atTop ≤
         (ENNReal.ofReal C).log,
       ∀ R > C, BddAbove (Set.range fun t : ℕ ↦ x t / R ^ t),
       ∀ R > C, Tendsto (fun t : ℕ ↦ x t / R ^ t) atTop (𝓝 0),
       ∀ R > C, Summable (fun t : ℕ ↦ x t / R ^ t),
       ∀ R > C, (∑' t : ℕ, ∑' i : {i : ℕ // t ≤ i}, ENNReal.ofReal (x i / R ^ (i : ℕ))) < ⊤] := by
  tfae_have 1 ↔ 2 := by
    rw [← ENNReal.log_le_log_iff, log_expConvRate]
    have hcongr : (fun t : ℕ ↦ ((t : ℝ)⁻¹ : ℝ) * ENNReal.log (ENNReal.ofReal (x t))) =
        (fun t : ℕ ↦ (t : EReal)⁻¹ * ENNReal.log (ENNReal.ofReal (x t))) := by
      ext t
      rw [EReal.coe_inv, EReal.coe_natCast]
    rw [hcongr]
  tfae_have 1 → 3 := by
    intro h1 R hR
    have hR_pos : 0 < R := hC.trans_lt hR
    have hlt : expConvRate (fun t ↦ ENNReal.ofReal (x t)) < ENNReal.ofReal R :=
      h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hR)
    rw [expConvRate_def] at hlt
    have hev : ∀ᶠ t : ℕ in atTop, ENNReal.ofReal (x t) ^ (t : ℝ)⁻¹ < ENNReal.ofReal R :=
      eventually_lt_of_limsup_lt hlt
    rw [eventually_atTop] at hev
    obtain ⟨T, hT⟩ := hev
    set N := max T 1
    have hN_ne : (Finset.range N).Nonempty :=
      ⟨0, Finset.mem_range.mpr (zero_lt_one.trans_le (le_max_right T 1))⟩
    refine ⟨max 1 ((Finset.range N).sup' hN_ne (fun t : ℕ ↦ x t / R ^ t)), ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : N ≤ t
    · have hpow := le_pow_of_rpow_inv_le ((le_max_right T 1).trans ht)
        (hT t ((le_max_left T 1).trans ht)).le
      rw [← ENNReal.ofReal_pow hR_pos.le] at hpow
      have hxt : x t ≤ R ^ t := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hR_pos.le t)).mp hpow
      exact ((div_le_one (pow_pos hR_pos t)).mpr hxt).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun i : ℕ ↦ x i / R ^ i)
        (Finset.mem_range.mpr (not_le.mp ht))).trans (le_max_right 1 _)
  tfae_have 3 → 6 := by
    intro h3 R hR
    obtain ⟨r, hCr, hrR⟩ := exists_between hR
    have hr_pos : 0 < r := hC.trans_lt hCr
    have hR_pos : 0 < R := hr_pos.trans hrR
    obtain ⟨M₀, hM₀⟩ := h3 r hCr
    set M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    have hx_le : ∀ i : ℕ, x i / R ^ i ≤ M * (r / R) ^ i := by
      intro i
      have hxi : x i ≤ M * r ^ i :=
        (div_le_iff₀ (pow_pos hr_pos i)).mp ((hM₀ ⟨i, rfl⟩).trans (le_max_left M₀ 0))
      exact (div_le_div_of_nonneg_right hxi (pow_nonneg hR_pos.le i)).trans_eq
        (by rw [mul_div_assoc, div_pow])
    set q : ℝ≥0∞ := ENNReal.ofReal (r / R)
    have hq_lt_one : q < 1 := by
      simpa [q] using
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one hR_pos).mpr hrR)
    have hinv_lt_top : (1 - q)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq_lt_one)
    have hterm : ∀ i : ℕ, ENNReal.ofReal (x i / R ^ i) ≤ ENNReal.ofReal M * q ^ i := fun i ↦
      (ENNReal.ofReal_le_ofReal (hx_le i)).trans_eq
        (by rw [ENNReal.ofReal_mul hM_nonneg, ENNReal.ofReal_pow (div_nonneg hr_pos.le hR_pos.le)])
    have hinner : ∀ t : ℕ,
        (∑' i : {i : ℕ // t ≤ i}, ENNReal.ofReal (x i / R ^ (i : ℕ))) ≤
          ENNReal.ofReal M * (q ^ t * (1 - q)⁻¹) := fun t ↦
      (tsum_le_tsum fun i : {i : ℕ // t ≤ i} ↦ hterm i).trans_eq
        (by rw [ENNReal.tsum_mul_left, tsum_subtype_ge_geom])
    calc
      (∑' t : ℕ, ∑' i : {i : ℕ // t ≤ i}, ENNReal.ofReal (x i / R ^ (i : ℕ)))
          ≤ ∑' t : ℕ, ENNReal.ofReal M * (q ^ t * (1 - q)⁻¹) := tsum_le_tsum hinner
      _ = ENNReal.ofReal M * ((1 - q)⁻¹ * (1 - q)⁻¹) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hinv_lt_top hinv_lt_top)
  tfae_have 6 → 5 := by
    intro h6 R hR
    have hR_pos : 0 < R := hC.trans_lt hR
    have h0_lt : (∑' i : {i : ℕ // 0 ≤ i}, ENNReal.ofReal (x i / R ^ (i : ℕ))) < ⊤ :=
      (le_tsum (fun t : ℕ ↦ ∑' i : {i : ℕ // t ≤ i}, ENNReal.ofReal (x i / R ^ (i : ℕ))) 0).trans_lt
        (h6 R hR)
    have htsum_lt : (∑' i : ℕ, ENNReal.ofReal (x i / R ^ i)) < ⊤ := by
      have heq := (natAddEquivSubtypeGe 0).tsum_eq
        (fun i : {i : ℕ // 0 ≤ i} ↦ ENNReal.ofReal (x i / R ^ (i : ℕ)))
      simpa [natAddEquivSubtypeGe] using heq.trans_lt h0_lt
    have hnonneg : ∀ t : ℕ, 0 ≤ x t / R ^ t := fun t ↦ div_nonneg (hx t) (pow_nonneg hR_pos.le t)
    by_contra hnsum
    have htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, x i / R ^ i) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hnsum
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend
      ((∑' i : ℕ, ENNReal.ofReal (x i / R ^ i)).toReal + 1)).exists
    have hsum_le : ENNReal.ofReal (∑ i ∈ Finset.range n, x i / R ^ i) ≤
        ∑' i : ℕ, ENNReal.ofReal (x i / R ^ i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i)]
      exact sum_le_tsum (Finset.range n)
    have hlt_self : (∑' i : ℕ, ENNReal.ofReal (x i / R ^ i)).toReal + 1 ≤
        (∑' i : ℕ, ENNReal.ofReal (x i / R ^ i)).toReal := by
      have hmono := ENNReal.toReal_mono htsum_lt.ne hsum_le
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hnonneg i)] at hmono
      exact hn.trans hmono
    linarith
  tfae_have 5 → 4 := fun h5 R hR ↦ (h5 R hR).tendsto_atTop_zero
  tfae_have 4 → 3 := fun h4 R hR ↦ (h4 R hR).bddAbove_range
  tfae_have 3 → 1 := by
    intro h3
    have hstep : ∀ n : ℕ,
        expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤
          ENNReal.ofReal C + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      set δ : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
      have hδ_pos : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      set R : ℝ := C + δ
      have hCR : C < R := lt_add_of_pos_right C hδ_pos
      have hR_pos : 0 < R := hC.trans_lt hCR
      obtain ⟨M₀, hM₀⟩ := h3 R hCR
      set M : ℝ := max M₀ 1
      have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
      have hev : ∀ᶠ t : ℕ in atTop,
          ENNReal.ofReal (x t) ≤ ENNReal.ofReal M * ENNReal.ofReal R ^ t :=
        Eventually.of_forall fun t ↦
          (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hR_pos t)).mp
            ((hM₀ ⟨t, rfl⟩).trans (le_max_left M₀ 1)))).trans_eq
            (by rw [ENNReal.ofReal_mul hM_pos.le, ENNReal.ofReal_pow hR_pos.le])
      have hδ_eq : ENNReal.ofReal δ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)), ENNReal.ofReal_natCast]
      refine (expConvRate_mono hev).trans_eq ?_
      rw [expConvRate_const_mul (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top,
        expConvRate_geom, ENNReal.ofReal_add hC hδ_pos.le, hδ_eq]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        atTop (𝓝 (ENNReal.ofReal C)) := by
      simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one_nhds_zero
    exact ge_of_tendsto htend (Eventually.of_forall hstep)
  tfae_finish

/-- Equivalence between `expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C` and the
logarithmic `limsup` bound in `EReal`. -/
theorem expConvRate_ofReal_le_iff_limsup_log_le {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {C : ℝ} (hC : 0 ≤ C) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C ↔
      limsup (fun t : ℕ ↦ (t : EReal)⁻¹ * (ENNReal.ofReal (x t)).log) atTop ≤
        (ENNReal.ofReal C).log :=
  (expConvRate_le_tfae hx hC).out 1 2

/-- Equivalence between `expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C` and
boundedness of `x_t / R^t` for every `R > C`. -/
theorem expConvRate_ofReal_le_iff_forall_bddAbove {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {C : ℝ} (hC : 0 ≤ C) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C ↔
      ∀ R > C, BddAbove (Set.range fun t : ℕ ↦ x t / R ^ t) :=
  (expConvRate_le_tfae hx hC).out 1 3

/-- Equivalence between `expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C` and
convergence `x_t / R^t → 0` for every `R > C`. -/
theorem expConvRate_ofReal_le_iff_forall_tendsto_zero {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {C : ℝ} (hC : 0 ≤ C) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C ↔
      ∀ R > C, Tendsto (fun t : ℕ ↦ x t / R ^ t) atTop (𝓝 0) :=
  (expConvRate_le_tfae hx hC).out 1 4

/-- Equivalence between `expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C` and
summability of `∑_t x_t / R^t` for every `R > C`. -/
theorem expConvRate_ofReal_le_iff_forall_summable {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {C : ℝ} (hC : 0 ≤ C) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C ↔
      ∀ R > C, Summable (fun t : ℕ ↦ x t / R ^ t) :=
  (expConvRate_le_tfae hx hC).out 1 5

/-- Equivalence between `expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C` and
finiteness of the iterated tail series `∑_t ∑_{i ≥ t} x_i / R^i` for every `R > C`. -/
theorem expConvRate_ofReal_le_iff_forall_tsum_tail_lt_top {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {C : ℝ} (hC : 0 ≤ C) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C ↔
      ∀ R > C, (∑' t : ℕ, ∑' i : {i : ℕ // t ≤ i}, ENNReal.ofReal (x i / R ^ (i : ℕ))) < ⊤ :=
  (expConvRate_le_tfae hx hC).out 1 6

/-- For a nonnegative sequence `x : ℕ → ℝ` with exponential convergence rate at most
`C ∈ (0, 1)`, the deterministic hitting time `τ_ε = inf {t ∈ ℕ : x_t < ε}` satisfies
`limsup_{ε → 0^+} τ_ε / |log ε| ≤ 1 / |log C|`. -/
theorem limsup_hittingAfter_div_abs_log_le {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hrate : expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≤ ENNReal.ofReal C) :
    limsup (fun ε : ℝ ↦
        ENat.toENNReal (hittingAfter (fun t () ↦ x t) (Set.Iio ε) 0 ()) /
          (ENNReal.ofReal ε).log.abs)
      (𝓝[>] 0) ≤ (ENNReal.ofReal C).log.abs⁻¹ := by
  set f : ℝ → ℝ≥0∞ := fun ε ↦
    ENat.toENNReal (hittingAfter (fun t () ↦ x t) (Set.Iio ε) 0 ()) /
      (ENNReal.log (ENNReal.ofReal ε)).abs
  have hlogC_neg : Real.log C < 0 := Real.log_neg hC0 hC1
  have hneg_logC_pos : 0 < -Real.log C := neg_pos.mpr hlogC_neg
  have hrhs : (ENNReal.log (ENNReal.ofReal C)).abs⁻¹ = ENNReal.ofReal ((-Real.log C)⁻¹) := by
    rw [ENNReal.log_ofReal_of_pos hC0, EReal.abs_def, abs_of_neg hlogC_neg,
      ENNReal.ofReal_inv_of_pos hneg_logC_pos]
  rw [hrhs]
  have hfor_R : ∀ R ∈ Set.Ioo C 1, limsup f (𝓝[>] 0) ≤ ENNReal.ofReal ((-Real.log R)⁻¹) := by
    rintro R ⟨hCR, hR1⟩
    have hR0 : 0 < R := hC0.trans hCR
    have hlogR_neg : Real.log R < 0 := Real.log_neg hR0 hR1
    have hneg_logR_pos : 0 < -Real.log R := neg_pos.mpr hlogR_neg
    have htend0 : Tendsto (fun t : ℕ ↦ x t / R ^ t) atTop (𝓝 0) :=
      (expConvRate_ofReal_le_iff_forall_tendsto_zero hx hC0.le).mp hrate R hCR
    have hev_lt : ∀ᶠ t : ℕ in atTop, x t / R ^ t < 1 :=
      (tendsto_order.mp htend0).2 1 zero_lt_one
    rw [eventually_atTop] at hev_lt
    obtain ⟨T, hT⟩ := hev_lt
    set g : ℝ → ℝ≥0∞ := fun ε ↦
      ENNReal.ofReal ((-Real.log R)⁻¹ + ((T : ℝ) + 1) / (-Real.log ε))
    have hev_fg : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε ≤ g ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
      have hneg_logε_pos : 0 < -Real.log ε := neg_pos.mpr hlogε_neg
      set u : ℝ := (-Real.log ε) / (-Real.log R)
      have hu_nonneg : 0 ≤ u := div_nonneg hneg_logε_pos.le hneg_logR_pos.le
      set k : ℕ := max T ⌈u⌉₊
      have hxk_R : x k < R ^ k := (div_lt_one (pow_pos hR0 k)).mp (hT k (le_max_left T ⌈u⌉₊))
      have hu_le_k : u ≤ k := (Nat.le_ceil u).trans (Nat.cast_le.mpr (le_max_right T ⌈u⌉₊))
      have hRk_le_ε : R ^ k ≤ ε := by
        have hmul : -Real.log ε ≤ (k : ℝ) * (-Real.log R) := (div_le_iff₀ hneg_logR_pos).mp hu_le_k
        calc
          R ^ k = Real.exp ((k : ℝ) * Real.log R) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR0, mul_comm]
          _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
          _ = ε := Real.exp_log hε0
      have hhit_le : (hittingAfter (fun t () ↦ x t) (Set.Iio ε) 0 () : ℕ∞) ≤ (k : ℕ∞) :=
        hittingAfter_le_of_mem (Nat.zero_le k) (hxk_R.trans_le hRk_le_ε)
      have hhit_ennreal :
          ENat.toENNReal (hittingAfter (fun t () ↦ x t) (Set.Iio ε) 0 ()) ≤
            ENNReal.ofReal (k : ℝ) :=
        ENNReal.ofReal_natCast (n := k) ▸ ENat.toENNReal_mono hhit_le
      have habs_ε : (ENNReal.log (ENNReal.ofReal ε)).abs = ENNReal.ofReal (-Real.log ε) := by
        rw [ENNReal.log_ofReal_of_pos hε0, EReal.abs_def, abs_of_neg hlogε_neg]
      have hk_real_le : (k : ℝ) ≤ u + ((T : ℝ) + 1) := by
        have hk_nat : k ≤ T + ⌈u⌉₊ := max_le (Nat.le_add_right T _) (Nat.le_add_left _ T)
        have hceil_lt : (⌈u⌉₊ : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu_nonneg).le
        have hk_cast : (k : ℝ) ≤ (T : ℝ) + (⌈u⌉₊ : ℝ) := by exact_mod_cast hk_nat
        linarith
      have hdiv_real : (k : ℝ) / (-Real.log ε) ≤
          (-Real.log R)⁻¹ + ((T : ℝ) + 1) / (-Real.log ε) := by
        refine (div_le_div_of_nonneg_right hk_real_le hneg_logε_pos.le).trans_eq ?_
        rw [add_div]
        congr 1
        dsimp [u]
        rw [div_right_comm, div_self hneg_logε_pos.ne', one_div]
      calc
        f ε ≤ ENNReal.ofReal (k : ℝ) / ENNReal.ofReal (-Real.log ε) := by
          dsimp [f]; rw [habs_ε]; exact ENNReal.div_le_div_right hhit_ennreal _
        _ = ENNReal.ofReal ((k : ℝ) / (-Real.log ε)) :=
          (ENNReal.ofReal_div_of_pos hneg_logε_pos).symm
        _ ≤ g ε := ENNReal.ofReal_le_ofReal hdiv_real
    have htend_g : Tendsto g (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((-Real.log R)⁻¹))) := by
      have hdiv_zero : Tendsto (fun ε : ℝ ↦ ((T : ℝ) + 1) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      have hadd : Tendsto (fun ε : ℝ ↦ (-Real.log R)⁻¹ + ((T : ℝ) + 1) / (-Real.log ε))
          (𝓝[>] 0) (𝓝 ((-Real.log R)⁻¹)) := by simpa using tendsto_const_nhds.add hdiv_zero
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
    exact (limsup_le_limsup hev_fg).trans_eq htend_g.limsup_eq
  have htend_C : Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((-Real.log R)⁻¹))
      (𝓝[>] C) (𝓝 (ENNReal.ofReal ((-Real.log C)⁻¹))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp
      (ContinuousAt.inv₀ (Real.continuousAt_log hC0.ne').neg hneg_logC_pos.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto htend_C (Filter.mem_of_superset (Ioo_mem_nhdsGT hC1) hfor_R)

/-! ### Infimum representation and geometric upper bounds -/

/-- The exponential convergence rate of a nonnegative sequence `x : ℕ → ℝ` is the infimum in
`ℝ≥0∞` of constants `C ≥ 0` such that `x_t / R^t` is bounded above for every `R > C`. -/
theorem expConvRate_eq_sInf {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t) :
    expConvRate (fun t ↦ ENNReal.ofReal (x t)) =
      sInf {c : ℝ≥0∞ | ∃ C ≥ (0 : ℝ), c = ENNReal.ofReal C ∧
        ∀ R > C, BddAbove (Set.range fun t : ℕ ↦ x t / R ^ t)} := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro c ⟨C, hC, rfl, hbdd⟩
    exact (expConvRate_ofReal_le_iff_forall_bddAbove hx hC).mpr hbdd
  · by_cases htop : expConvRate (fun t ↦ ENNReal.ofReal (x t)) = ⊤
    · exact htop ▸ le_top
    · exact sInf_le ⟨(expConvRate (fun t ↦ ENNReal.ofReal (x t))).toReal, ENNReal.toReal_nonneg,
        (ENNReal.ofReal_toReal htop).symm,
        (expConvRate_ofReal_le_iff_forall_bddAbove hx ENNReal.toReal_nonneg).mp
          (by rw [ENNReal.ofReal_toReal htop])⟩

/-- Whenever `expConvRate (fun t ↦ ENNReal.ofReal (x t)) < ENNReal.ofReal R`, the scaled
sequence `x_t / R^t` is bounded above and `x_t ≤ (sup_i x_i / R^i) * R^t` for every `t : ℕ`. -/
theorem bddAbove_and_le_sSup_mul_pow_of_expConvRate_lt {x : ℕ → ℝ} (hx : ∀ t, 0 ≤ x t)
    {R : ℝ} (hrate : expConvRate (fun t ↦ ENNReal.ofReal (x t)) < ENNReal.ofReal R) :
    BddAbove (Set.range fun t : ℕ ↦ x t / R ^ t) ∧
      ∀ t : ℕ, x t ≤ sSup (Set.range fun i : ℕ ↦ x i / R ^ i) * R ^ t := by
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (zero_le.trans_lt hrate)
  have htop : expConvRate (fun t ↦ ENNReal.ofReal (x t)) ≠ ⊤ :=
    (hrate.trans ENNReal.ofReal_lt_top).ne
  set C : ℝ := (expConvRate (fun t ↦ ENNReal.ofReal (x t))).toReal
  have hCR : C < R := by
    have : ENNReal.ofReal C < ENNReal.ofReal R := by
      simpa [C, ENNReal.ofReal_toReal htop] using hrate
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp this
  have hbdd : BddAbove (Set.range fun t : ℕ ↦ x t / R ^ t) :=
    (expConvRate_ofReal_le_iff_forall_bddAbove hx ENNReal.toReal_nonneg).mp
      (by simp [ENNReal.ofReal_toReal htop]) R hCR
  exact ⟨hbdd, fun t ↦ (div_le_iff₀ (pow_pos hR_pos t)).mp (le_csSup hbdd ⟨t, rfl⟩)⟩

/-! ### Trajectory rate vs. expectation rate and tail probabilities -/

/-- Almost-sure upper bound on trajectorywise `expConvRate` by the `expConvRate` of Lebesgue
integrals for measurable `ℝ≥0∞`-valued sequences. -/
theorem ae_expConvRate_ennreal_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ≥0∞} (hX_meas : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂μ,
      expConvRate (fun t ↦ X t ω) ≤ expConvRate (fun t ↦ ∫⁻ ω', X t ω' ∂μ) := by
  set A := expConvRate (fun t ↦ ∫⁻ ω', X t ω' ∂μ)
  by_cases hA_top : A = ⊤
  · exact ae_of_all _ fun _ ↦ hA_top.symm ▸ le_top
  · have hae_step : ∀ n : ℕ,
        ∀ᵐ ω ∂μ, expConvRate (fun t ↦ X t ω) ≤ A + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      set r : ℝ≥0∞ := A + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
      have hinv_ne_zero : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have hinv_lt_top : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ⊤ :=
        ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      have hAr : A < r := ENNReal.lt_add_right hA_top hinv_ne_zero
      have hr_lt_top : r < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hA_top, hinv_lt_top⟩
      have hr_zero : r ≠ 0 := (zero_le.trans_lt hAr).ne'
      obtain ⟨s, hAs, hsr⟩ := exists_between hAr
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt (by simpa [A, expConvRate_def] using hAs))
      set T := max T₀ 1
      set q : ℝ≥0∞ := s / r
      have hq_lt_one : q < 1 := ENNReal.div_lt_of_lt_mul (by simpa using hsr)
      have hmeas_le : ∀ k : ℕ, μ {ω | r ^ (T + k) ≤ X (T + k) ω} ≤ q ^ (T + k) := fun k ↦ by
        set i := T + k
        have hpow := le_pow_of_rpow_inv_le ((le_max_right T₀ 1).trans (Nat.le_add_right T k))
          (hT₀ i ((le_max_left T₀ 1).trans (Nat.le_add_right T k))).le
        have hmarkov := (mul_meas_ge_le_lintegral (hX_meas i) (r ^ i)).trans hpow
        exact ((ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero i hr_zero))
          (Or.inl (ENNReal.pow_ne_top hr_lt_top.ne))).mpr
          (by simpa [mul_comm] using hmarkov)).trans_eq (ennreal_div_pow s r i).symm
      have hsum_ne_top : (∑' k : ℕ, μ {ω | r ^ (T + k) ≤ X (T + k) ω}) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmeas_le)
        simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top (hq_lt_one.trans ENNReal.one_lt_top))
          (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq_lt_one))).ne
      have hae_ev : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, X (T + k) ω < r ^ (T + k) := by
        rw [ae_iff]
        have hset : {ω | ¬ ∀ᶠ k : ℕ in atTop, X (T + k) ω < r ^ (T + k)} =
            limsup (fun k : ℕ ↦ {ω | r ^ (T + k) ≤ X (T + k) ω}) atTop := by
          ext ω; simp [limsup_eq_iInf_iSup_of_nat, eventually_atTop]
        exact hset ▸ measure_limsup_atTop_eq_zero hsum_ne_top
      filter_upwards [hae_ev] with ω hω
      obtain ⟨K, hK⟩ := eventually_atTop.mp hω
      have hev_ω : ∀ᶠ t : ℕ in atTop, X t ω ≤ r ^ t :=
        eventually_atTop.mpr ⟨T + K, fun t ht ↦ by
          have heq : T + (t - T) = t := Nat.add_sub_of_le ((Nat.le_add_right T K).trans ht)
          simpa [heq] using (hK (t - T) (Nat.le_sub_of_add_le' ht)).le⟩
      exact (expConvRate_mono hev_ω).trans_eq (expConvRate_geom r)
    have htend_A : Tendsto (fun n : ℕ ↦ A + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 A) := by
      simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one_nhds_zero
    filter_upwards [ae_all_iff.mpr hae_step] with ω hω
    exact ge_of_tendsto htend_A (Eventually.of_forall hω)

/-- Probability-one upper bound on trajectorywise `expConvRate` by the `expConvRate` of Lebesgue
integrals for measurable `ℝ≥0∞`-valued sequences. -/
theorem prob_expConvRate_ennreal_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ≥0∞} (hX_meas : ∀ t, Measurable (X t)) :
    ℙ {ω | expConvRate (fun t ↦ X t ω) ≤
        expConvRate (fun t ↦ ∫⁻ ω', X t ω' ∂ℙ)} = 1 :=
  (mem_ae_iff_prob_eq_one (measurableSet_le (measurable_expConvRate hX_meas) measurable_const)).mp
    (ae_expConvRate_ennreal_le_lintegral ℙ hX_meas)

/-- Almost-sure upper bound on trajectorywise `expConvRate` of `X_t` by the `expConvRate` of
its expectations `E[X_t]` for nonnegative measurable real-valued random variables. -/
theorem ae_expConvRate_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω) :
    ∀ᵐ ω ∂μ,
      expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (X t ω') ∂μ) := by
  have hae_enn := ae_expConvRate_ennreal_le_lintegral μ (fun t ↦ (hX_meas t).ennreal_ofReal)
  set A := expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (X t ω') ∂μ)
  by_cases hA_top : A = ⊤
  · exact ae_of_all _ fun _ ↦ hA_top.symm ▸ le_top
  · set C : ℝ := A.toReal
    have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
    have hC_eq : ENNReal.ofReal C = A := ENNReal.ofReal_toReal hA_top
    filter_upwards [hae_enn] with ω hω
    change expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) ≤ A at hω
    rw [← hC_eq] at hω ⊢
    have hbdd :=
      (expConvRate_ofReal_le_iff_forall_bddAbove (fun t ↦ hX_nonneg t ω) hC_nonneg).mp hω
    exact (expConvRate_ofReal_le_iff_forall_bddAbove (fun t ↦ hX_nonneg t ω) hC_nonneg).mpr hbdd

/-- The trajectorywise exponential convergence rate of a nonnegative measurable sequence `X_t`
is bounded above by the exponential convergence rate of `E[X_t]` with probability `1`. -/
theorem prob_expConvRate_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω) :
    ℙ {ω | expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (X t ω') ∂ℙ)} = 1 :=
  (mem_ae_iff_prob_eq_one
    (measurableSet_le (measurable_expConvRate_ofReal hX_meas) measurable_const)).mp
    (ae_expConvRate_le_lintegral ℙ hX_meas hX_nonneg)

/-- For every `ε > 0`, the tail-probability exponential convergence rate
`expConvRate (fun t ↦ μ {ω | ε ≤ X t ω})` is bounded above by the expectation convergence rate
`expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ)`. -/
theorem expConvRate_meas_ge_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    {ε : ℝ} (hε : 0 < ε) :
    expConvRate (fun t ↦ μ {ω | ε ≤ X t ω}) ≤
      expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ) := by
  have hcheb : ∀ t : ℕ,
      ENNReal.ofReal ε * μ {ω | ε ≤ X t ω} ≤ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ := by
    intro t
    have hset : {ω | ε ≤ X t ω} = {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (X t ω)} := by
      ext ω
      exact (ENNReal.ofReal_le_ofReal_iff (hX_nonneg t ω)).symm
    rw [hset]
    exact mul_meas_ge_le_lintegral (hX_meas t).ennreal_ofReal (ENNReal.ofReal ε)
  exact (expConvRate_const_mul (ENNReal.ofReal_pos.mpr hε).ne'
    ENNReal.ofReal_ne_top _).symm.trans_le (expConvRate_mono (Eventually.of_forall hcheb))

/-- As `ε → 0^+`, the tail-probability exponential convergence rate
`expConvRate (fun t ↦ μ {ω | ε ≤ X t ω})` converges to a limit `L : ℝ≥0∞` bounded above by the
expectation convergence rate `expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ)`. -/
theorem exists_tendsto_expConvRate_meas_ge_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω) :
    ∃ L : ℝ≥0∞,
      Tendsto (fun ε : ℝ ↦ expConvRate (fun t ↦ μ {ω | ε ≤ X t ω})) (𝓝[>] 0) (𝓝 L) ∧
        L ≤ expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ) := by
  set g : ℝ → ℝ≥0∞ := fun ε ↦ expConvRate (fun t ↦ μ {ω | ε ≤ X t ω})
  have hg_anti : Antitone g := fun ε₁ ε₂ h12 ↦
    expConvRate_mono (Eventually.of_forall fun t ↦
      measure_mono fun _ (hω : ε₂ ≤ X t _) ↦ h12.trans hω)
  refine ⟨sSup (g '' Set.Ioi 0), hg_anti.tendsto_nhdsGT 0, sSup_le ?_⟩
  rintro _ ⟨ε, hε : 0 < ε, rfl⟩
  exact expConvRate_meas_ge_le_lintegral μ hX_meas hX_nonneg hε

/-! ### Essential-supremum lower bound on expectation convergence rate -/

/-- The essential supremum of the trajectorywise `expConvRate` for measurable `ℝ≥0∞`-valued
random variables is bounded above by the `expConvRate` of their Lebesgue integrals. -/
theorem essSup_expConvRate_ennreal_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ≥0∞} (hX_meas : ∀ t, Measurable (X t)) :
    essSup (fun ω ↦ expConvRate (fun t ↦ X t ω)) μ ≤
      expConvRate (fun t ↦ ∫⁻ ω, X t ω ∂μ) :=
  essSup_le_of_ae_le _ (ae_expConvRate_ennreal_le_lintegral μ hX_meas)

/-- The essential supremum of the trajectorywise exponential convergence rate is bounded above by
the exponential convergence rate of the expectations. -/
theorem essSup_expConvRate_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω) :
    essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) μ ≤
      expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ) :=
  essSup_le_of_ae_le _ (ae_expConvRate_le_lintegral μ hX_meas hX_nonneg)

/-- Sublevel sets `{ω | (f ω : EReal) ≤ C}` are empty whenever `C < 0`. -/
private theorem setOf_coe_ennreal_le_empty_of_lt_zero {Ω : Type*}
    {f : Ω → ℝ≥0∞} {C : EReal} (hC : C < 0) :
    {ω | (f ω : EReal) ≤ C} = ∅ := by
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  have h0 : (0 : EReal) ≤ (f ω : EReal) := by
    rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact zero_le
  exact not_le_of_gt (hC.trans_le h0)

/-- Sublevel sets `{ω | (f ω : EReal) ≤ (r : EReal)}` for `0 ≤ r` reduce to
`{ω | f ω ≤ ENNReal.ofReal r}`. -/
private theorem setOf_coe_ennreal_le_coe_of_nonneg {Ω : Type*}
    {f : Ω → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    {ω | (f ω : EReal) ≤ (r : EReal)} = {ω | f ω ≤ ENNReal.ofReal r} := by
  ext ω
  have hr_eq : (ENNReal.ofReal r : EReal) = (r : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
  rw [mem_ofPred_eq, mem_ofPred_eq, ← hr_eq, EReal.coe_ennreal_le_coe_ennreal_iff]

/-- Measurability of sublevel sets `{ω | (f ω : EReal) ≤ C}` for measurable `f : Ω → ℝ≥0∞`. -/
private theorem measurableSet_coe_ennreal_le {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (C : EReal) :
    MeasurableSet {ω | (f ω : EReal) ≤ C} := by
  cases C with
  | bot => exact setOf_coe_ennreal_le_empty_of_lt_zero EReal.bot_lt_zero ▸ MeasurableSet.empty
  | top =>
    have huniv : {ω | (f ω : EReal) ≤ ⊤} = univ := by ext ω; simp
    exact huniv ▸ MeasurableSet.univ
  | coe r =>
    by_cases hr : 0 ≤ r
    · exact setOf_coe_ennreal_le_coe_of_nonneg hr ▸ measurableSet_le hf measurable_const
    · exact setOf_coe_ennreal_le_empty_of_lt_zero (EReal.coe_neg'.mpr (not_le.mp hr)) ▸
        MeasurableSet.empty

/-- Helper equating `((essSup f ℙ : ℝ≥0∞) : EReal)` with
`sInf {C : EReal | ℙ {ω | (f ω : EReal) ≤ C} = 1}` for measurable `f : Ω → ℝ≥0∞` on a
probability space. -/
private theorem coe_essSup_eq_sInf_ereal {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ((essSup f ℙ : ℝ≥0∞) : EReal) = sInf {C : EReal | ℙ {ω | (f ω : EReal) ≤ C} = 1} := by
  refine le_antisymm (le_sInf fun C hC ↦ ?_) (sInf_le ?_)
  · rw [mem_ofPred_eq] at hC
    cases C with
    | bot =>
      rw [setOf_coe_ennreal_le_empty_of_lt_zero EReal.bot_lt_zero, measure_empty] at hC
      exact (zero_ne_one hC).elim
    | top => exact le_top
    | coe r =>
      by_cases hr : 0 ≤ r
      · rw [setOf_coe_ennreal_le_coe_of_nonneg hr,
          ← mem_ae_iff_prob_eq_one (measurableSet_le hf measurable_const)] at hC
        have hr_eq : (ENNReal.ofReal r : EReal) = (r : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
        exact hr_eq ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (essSup_le_of_ae_le _ hC)
      · rw [setOf_coe_ennreal_le_empty_of_lt_zero (EReal.coe_neg'.mpr (not_le.mp hr)),
          measure_empty] at hC
        exact (zero_ne_one hC).elim
  · rw [mem_ofPred_eq, ← mem_ae_iff_prob_eq_one (measurableSet_coe_ennreal_le hf _)]
    filter_upwards [ENNReal.ae_le_essSup f] with ω hω
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hω

/-- Helper equating `essSup (fun ω ↦ (f ω : EReal)) ℙ` with
`sInf {C : EReal | ℙ {ω | (f ω : EReal) ≤ C} = 1}` for measurable `f : Ω → ℝ≥0∞` on a
probability space. -/
private theorem essSup_coe_eq_sInf_ereal {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    essSup (fun ω ↦ (f ω : EReal)) ℙ = sInf {C : EReal | ℙ {ω | (f ω : EReal) ≤ C} = 1} := by
  rw [essSup_eq_sInf]
  congr 1
  ext C
  have hcompl : {ω | C < (f ω : EReal)} = {ω | (f ω : EReal) ≤ C}ᶜ := by ext ω; simp
  rw [mem_ofPred_eq, mem_ofPred_eq, hcompl,
    prob_compl_eq_zero_iff (measurableSet_coe_ennreal_le hf C)]

/-- Coercing the `ℝ≥0∞`-valued essential supremum of the trajectorywise exponential convergence
rate to `EReal` equals `sInf {C : EReal | ℙ {ω | (expConvRate ... : EReal) ≤ C} = 1}`. -/
theorem coe_essSup_expConvRate_eq_sInf {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) :
    ((essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) ℙ : ℝ≥0∞) : EReal) =
      sInf {C : EReal |
        ℙ {ω | (expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) : EReal) ≤ C} = 1} :=
  coe_essSup_eq_sInf_ereal ℙ (measurable_expConvRate_ofReal hX_meas)

/-- The `EReal`-valued essential supremum of the coerced trajectorywise exponential convergence
rate equals `sInf {C : EReal | ℙ {ω | (expConvRate ... : EReal) ≤ C} = 1}`. -/
theorem essSup_coe_expConvRate_eq_sInf {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) :
    (essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) ℙ : EReal) =
      sInf {C : EReal |
        ℙ {ω | (expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) : EReal) ≤ C} = 1} :=
  essSup_coe_eq_sInf_ereal ℙ (measurable_expConvRate_ofReal hX_meas)

/-- Lower bound on the expectation exponential convergence rate by
`sInf {C : EReal | ℙ {ω | (expConvRate ... : EReal) ≤ C} = 1}`. -/
theorem sInf_prob_eq_one_le_expConvRate_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω) :
    sInf {C : EReal |
        ℙ {ω | (expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) : EReal) ≤ C} = 1} ≤
      (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) : EReal) := by
  rw [← coe_essSup_expConvRate_eq_sInf ℙ hX_meas, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact essSup_expConvRate_le_lintegral ℙ hX_meas hX_nonneg

/-- Coerced to `EReal`, the essential supremum of the trajectorywise exponential convergence rate
equals the `EReal` infimum of real constants `C : ℝ` for which
`ℙ {ω | (expConvRate ... : EReal) ≤ C} = 1` (with `sInf ∅ = ⊤` when no finite bound holds almost
surely). -/
theorem coe_essSup_expConvRate_eq_sInf_image_real {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) :
    ((essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) ℙ : ℝ≥0∞) : EReal) =
      sInf ((fun C : ℝ ↦ (C : EReal)) '' {C : ℝ |
        ℙ {ω | (expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) : EReal) ≤ C} = 1}) := by
  set f : Ω → ℝ≥0∞ := fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))
  have hf : Measurable f := measurable_expConvRate_ofReal hX_meas
  refine le_antisymm ?_ ?_
  · rw [coe_essSup_eq_sInf_ereal ℙ hf]
    exact sInf_le_sInf fun x ⟨C, hC, hCx⟩ ↦ hCx ▸ hC
  · by_cases htop : essSup f ℙ = ⊤
    · exact htop ▸ EReal.coe_ennreal_top ▸ le_top
    · refine sInf_le ⟨(essSup f ℙ).toReal, ?_, EReal.coe_ennreal_toReal htop⟩
      rw [mem_ofPred_eq, EReal.coe_ennreal_toReal htop,
        ← mem_ae_iff_prob_eq_one (measurableSet_coe_ennreal_le hf _)]
      filter_upwards [ENNReal.ae_le_essSup f] with ω hω
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hω

/-- Lower bound on the expectation exponential convergence rate by the `EReal` infimum over finite
constants `C : ℝ` satisfying `ℙ {ω | (expConvRate ... : EReal) ≤ C} = 1`. -/
theorem sInf_image_real_prob_eq_one_le_expConvRate_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω) :
    sInf ((fun C : ℝ ↦ (C : EReal)) '' {C : ℝ |
        ℙ {ω | (expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) : EReal) ≤ C} = 1}) ≤
      (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) : EReal) := by
  rw [← coe_essSup_expConvRate_eq_sInf_image_real ℙ hX_meas, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact essSup_expConvRate_le_lintegral ℙ hX_meas hX_nonneg

end Papers.arxiv_2406_03644

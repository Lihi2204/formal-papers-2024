module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "An extension of Gauss's
   arithmetic-geometric mean (AGM) to three variables iteration scheme", arXiv:2406.13077,
   https://arxiv.org/abs/2406.13077v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

/-!
# Gauss's AGM Review and Sogo's Three-Variable AGM Iteration

This module formalizes the foundational definitions, parameter maps, hypergeometric integral
identities, and three-variable arithmetic-geometric mean iteration scheme of Sogo under standard
Lean axioms.

## Main definitions and results

* `gaussAgmStep`, `gaussAgmSeq`, `gaussAgm`: Gauss's two-variable AGM step, sequence starting at
  index `0`, and common limit bridged to `NNReal.agmSequences` and `NNReal.agm`, together with
  strict monotonicity/antitonicity, convergence, and the AGM functional equation.
* `gaussHypergeomIntegral`, `extendedGaussIntegral`: Gauss's one-parameter hypergeometric
  integral, its identification with `ordinaryHypergeometric (1 / 2) (1 / 2) 1 κ` and
  `a₀ / gaussAgm a₀ b₀`, the general Euler integral and power-series representation of `₂F₁`,
  Newton's binomial expansion, and the extended two-parameter integral.
* `sogoXi`, `sogoEta`, `sogoKappa`, `sogoLambda`: Sogo's auxiliary ratios and quadratic root
  parameters `(κ, λ)` with their `(ξ, η)` forms, Vieta relations, strict ordering
  `0 < λ < κ < 1`, `κ + λ < 1`, and square-root sum identity.
* `sogoNextKappa`, `sogoNextLambda`, `sogoStep`, `sogoIter`: Sogo's next-step moduli and
  three-variable iteration `(aₙ, bₙ, cₙ) ↦ (aₙ₊₁, bₙ₊₁, cₙ₊₁)`, reduction to Gauss's AGM at
  `c₀ = 0`, positive scale homogeneity, rational `1 - κ₁` and `1 - λ₁` factorizations,
  domain preservation `0 < cₙ < bₙ < aₙ` with `bₙ + cₙ < aₙ`, and next-step `(κ, λ)`
  consistency.

## Source correspondence

* `\label{GaussAGM}`: `gaussAgmStep`, `gaussAgmSeq`, `gaussAgmSeq_fst_strictAnti`,
  `gaussAgmSeq_snd_strictMono`, `gaussAgmSeq_snd_lt_gaussAgm_lt_fst`,
  `tendsto_gaussAgmSeq_fst`, `tendsto_gaussAgmSeq_snd`.
* `\label{GaussF1}`: `gaussAgm_functional_eq`.
* `\label{GaussIntegral}` and AGM integral identity: `gaussHypergeomIntegral`,
  `gaussHypergeomIntegral_eq_ordinaryHypergeometric`, `div_gaussAgm_eq_gaussHypergeomIntegral`,
  `ordinaryHypergeometric_euler_and_series`.
* `\label{Newton}`: `hasSum_newton_binomial`.
* `\label{newGaussIntegral}`: `extendedGaussIntegral`, `extendedGaussIntegral_zero_right`.
* `\label{KL1}`, `\label{KL2}`: `sogoXi`, `sogoEta`, `sogoKappa`, `sogoLambda`,
  `sogoKappa_eq_xi_eta`, `sogoLambda_eq_xi_eta`, `one_sub_sogoKappa`, `one_sub_sogoLambda`,
  `one_sub_sogoKappa_mul_one_sub_sogoLambda`, `sogoKappa_mul_sogoLambda`.
* Three-variable iteration procedure: `sogoNextKappa`, `sogoNextLambda`, `sogoStep`, `sogoIter`,
  `sogoStep_zero_right`, `sogoIter_zero_right`, `sogoStep_domain`, `sogoKappa_sogoStep`,
  `sogoLambda_sogoStep`, `sogoIter_domain`.
-/

public section

namespace Papers.arxiv_2406_13077

open Filter Real Topology
open scoped Nat NNReal

/-! ### Gauss's two-variable AGM and hypergeometric integral -/

/-- One step `(a, b) ↦ ((a + b) / 2, √(a * b))` of Gauss's two-variable AGM iteration. -/
noncomputable def gaussAgmStep (a b : ℝ) : ℝ × ℝ :=
  ((a + b) / 2, √(a * b))

/-- Unapplied function equation for `gaussAgmStep`. -/
theorem gaussAgmStep_def : gaussAgmStep = fun a b ↦ ((a + b) / 2, √(a * b)) := by
  rfl

/-- Applied evaluation formula for `gaussAgmStep`. -/
theorem gaussAgmStep_apply (a b : ℝ) : gaussAgmStep a b = ((a + b) / 2, √(a * b)) := by
  rfl

/-- Arithmetic-mean first component of `gaussAgmStep`. -/
@[simp]
theorem gaussAgmStep_fst (a b : ℝ) : (gaussAgmStep a b).1 = (a + b) / 2 := by
  rfl

/-- Geometric-mean second component of `gaussAgmStep`. -/
@[simp]
theorem gaussAgmStep_snd (a b : ℝ) : (gaussAgmStep a b).2 = √(a * b) := by
  rfl

/-- Gauss's two-variable AGM sequence `(aₙ, bₙ)` starting from `(a₀, b₀)` at `n = 0`. -/
noncomputable def gaussAgmSeq (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | n + 1 => gaussAgmStep (gaussAgmSeq a₀ b₀ n).1 (gaussAgmSeq a₀ b₀ n).2

/-- Initial value of `gaussAgmSeq` at `n = 0`. -/
@[simp]
theorem gaussAgmSeq_zero (a₀ b₀ : ℝ) : gaussAgmSeq a₀ b₀ 0 = (a₀, b₀) := by
  rfl

/-- Recurrence equation for `gaussAgmSeq` at `n + 1`. -/
@[simp]
theorem gaussAgmSeq_succ (a₀ b₀ : ℝ) (n : ℕ) :
    gaussAgmSeq a₀ b₀ (n + 1) = gaussAgmStep (gaussAgmSeq a₀ b₀ n).1 (gaussAgmSeq a₀ b₀ n).2 := by
  rfl

/-- Bridge from `gaussAgmSeq` at index `n + 1` to `NNReal.agmSequences` at index `n`. -/
theorem gaussAgmSeq_succ_eq_agmSequences {a₀ b₀ : ℝ} (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (n : ℕ) :
    gaussAgmSeq a₀ b₀ (n + 1) =
      (((NNReal.agmSequences a₀.toNNReal b₀.toNNReal n).2 : ℝ),
        ((NNReal.agmSequences a₀.toNNReal b₀.toNNReal n).1 : ℝ)) := by
  induction n with
  | zero =>
    ext <;> simp [NNReal.agmSequences_zero, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
  | succ n ih =>
    rw [gaussAgmSeq_succ, ih, NNReal.agmSequences_succ']
    ext <;> simp [add_comm, mul_comm]

/-- Gauss's arithmetic-geometric mean on `ℝ`, backed by `NNReal.agm`. -/
noncomputable def gaussAgm (a b : ℝ) : ℝ :=
  (NNReal.agm a.toNNReal b.toNNReal : ℝ)

/-- Unapplied function equation for `gaussAgm`. -/
theorem gaussAgm_def : gaussAgm = fun a b ↦ (NNReal.agm a.toNNReal b.toNNReal : ℝ) := by
  rfl

/-- Applied evaluation formula for `gaussAgm`. -/
theorem gaussAgm_apply (a b : ℝ) : gaussAgm a b = (NNReal.agm a.toNNReal b.toNNReal : ℝ) := by
  rfl

/-- Nonnegativity of `gaussAgm`. -/
theorem gaussAgm_nonneg (a b : ℝ) : 0 ≤ gaussAgm a b := by
  rw [gaussAgm_apply]
  exact NNReal.coe_nonneg _

/-- Idempotence of `gaussAgm` on nonnegative reals. -/
@[simp]
theorem gaussAgm_self {a : ℝ} (ha : 0 ≤ a) : gaussAgm a a = a := by
  rw [gaussAgm_apply, NNReal.agm_self, Real.coe_toNNReal _ ha]

/-- Symmetry of `gaussAgm`. -/
theorem gaussAgm_comm (a b : ℝ) : gaussAgm a b = gaussAgm b a := by
  rw [gaussAgm_apply, gaussAgm_apply, NNReal.agm_comm]

/-- Strict positivity of `gaussAgm` for positive arguments. -/
theorem gaussAgm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gaussAgm a b := by
  rw [gaussAgm_apply]
  exact_mod_cast NNReal.agm_pos (Real.toNNReal_pos.mpr ha) (Real.toNNReal_pos.mpr hb)

/-- Nonnegative scale homogeneity of `gaussAgm`. -/
theorem gaussAgm_mul_left {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    gaussAgm (c * a) (c * b) = c * gaussAgm a b := by
  rw [gaussAgm_apply, gaussAgm_apply, Real.toNNReal_mul hc, Real.toNNReal_mul hc,
    NNReal.agm_mul_distrib, NNReal.coe_mul, Real.coe_toNNReal _ hc]

private lemma gaussAgmStep_strict_bounds {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    0 < √(a * b) ∧ b < √(a * b) ∧ √(a * b) < (a + b) / 2 ∧ (a + b) / 2 < a := by
  have ha : 0 < a := hb.trans hba
  have hgm_pos : 0 < √(a * b) := Real.sqrt_pos_of_pos (mul_pos ha hb)
  have hb_lt_gm : b < √(a * b) := by
    calc
      b = √(b * b) := (Real.sqrt_mul_self hb.le).symm
      _ < √(a * b) := Real.sqrt_lt_sqrt (mul_nonneg hb.le hb.le) (mul_lt_mul_of_pos_right hba hb)
  have hgm_lt_am : √(a * b) < (a + b) / 2 := by
    have hsq_ne : √a ≠ √b := fun h ↦
      hba.ne' ((Real.sqrt_inj ha.le hb.le).mp h)
    have hpos : 0 < (√a - √b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsq_ne)
    have hexp : (√a - √b) ^ 2 = a + b - 2 * √(a * b) := by
      calc
        (√a - √b) ^ 2 = (√a) ^ 2 + (√b) ^ 2 - 2 * (√a * √b) := by ring
        _ = a + b - 2 * √(a * b) := by
          rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, ← Real.sqrt_mul ha.le]
    linarith
  exact ⟨hgm_pos, hb_lt_gm, hgm_lt_am, by linarith⟩

private lemma gaussAgmSeq_pos_and_lt {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) (n : ℕ) :
    0 < (gaussAgmSeq a₀ b₀ n).2 ∧ (gaussAgmSeq a₀ b₀ n).2 < (gaussAgmSeq a₀ b₀ n).1 := by
  induction n with
  | zero => exact ⟨hb, hba⟩
  | succ n ih =>
    obtain ⟨h1, _, h3, _⟩ := gaussAgmStep_strict_bounds ih.1 ih.2
    exact ⟨h1, h3⟩

/-- For `0 < b₀ < a₀`, the arithmetic-mean sequence `(gaussAgmSeq a₀ b₀ n).1` is strictly
decreasing. -/
theorem gaussAgmSeq_fst_strictAnti {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) :
    StrictAnti (fun n ↦ (gaussAgmSeq a₀ b₀ n).1) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have h := gaussAgmSeq_pos_and_lt hb hba n
    exact (gaussAgmStep_strict_bounds h.1 h.2).2.2.2

/-- For `0 < b₀ < a₀`, the geometric-mean sequence `(gaussAgmSeq a₀ b₀ n).2` is strictly
increasing. -/
theorem gaussAgmSeq_snd_strictMono {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) :
    StrictMono (fun n ↦ (gaussAgmSeq a₀ b₀ n).2) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have h := gaussAgmSeq_pos_and_lt hb hba n
    exact (gaussAgmStep_strict_bounds h.1 h.2).2.1

/-- For `0 < b₀ < a₀`, every iterate brackets `gaussAgm a₀ b₀` strictly:
`bₙ < gaussAgm a₀ b₀ < aₙ`. -/
theorem gaussAgmSeq_snd_lt_gaussAgm_lt_fst {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) (n : ℕ) :
    (gaussAgmSeq a₀ b₀ n).2 < gaussAgm a₀ b₀ ∧ gaussAgm a₀ b₀ < (gaussAgmSeq a₀ b₀ n).1 := by
  have ha : 0 < a₀ := hb.trans hba
  have hx_pos : 0 < a₀.toNNReal := Real.toNNReal_pos.mpr ha
  have hy_pos : 0 < b₀.toNNReal := Real.toNNReal_pos.mpr hb
  have hne : a₀.toNNReal ≠ b₀.toNNReal :=
    ((Real.toNNReal_lt_toNNReal_iff ha).mpr hba).ne'
  have hsucc : ∀ m : ℕ, (gaussAgmSeq a₀ b₀ (m + 1)).2 < gaussAgm a₀ b₀ ∧
      gaussAgm a₀ b₀ < (gaussAgmSeq a₀ b₀ (m + 1)).1 := fun m ↦ by
    rw [gaussAgmSeq_succ_eq_agmSequences ha.le hb.le m, gaussAgm_apply]
    exact ⟨by exact_mod_cast NNReal.agmSequences_fst_lt_agm_of_pos_of_ne hx_pos hy_pos hne m,
      by exact_mod_cast NNReal.agm_lt_agmSequences_snd_of_ne hne m⟩
  cases n with
  | zero =>
    obtain ⟨h1, h2⟩ := hsucc 0
    exact ⟨(gaussAgmSeq_snd_strictMono hb hba Nat.zero_lt_one).trans h1,
      h2.trans (gaussAgmSeq_fst_strictAnti hb hba Nat.zero_lt_one)⟩
  | succ m => exact hsucc m

/-- Convergence of the first component `(gaussAgmSeq a₀ b₀ n).1` to `gaussAgm a₀ b₀`. -/
theorem tendsto_gaussAgmSeq_fst {a₀ b₀ : ℝ} (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) :
    Tendsto (fun n ↦ (gaussAgmSeq a₀ b₀ n).1) atTop (𝓝 (gaussAgm a₀ b₀)) := by
  rw [← tendsto_add_atTop_iff_nat 1, gaussAgm_apply]
  refine (NNReal.tendsto_coe.mpr
    (NNReal.tendsto_agmSequences_snd_agm (x := a₀.toNNReal) (y := b₀.toNNReal))).congr fun n ↦ ?_
  rw [gaussAgmSeq_succ_eq_agmSequences ha hb n]

/-- Convergence of the second component `(gaussAgmSeq a₀ b₀ n).2` to `gaussAgm a₀ b₀`. -/
theorem tendsto_gaussAgmSeq_snd {a₀ b₀ : ℝ} (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) :
    Tendsto (fun n ↦ (gaussAgmSeq a₀ b₀ n).2) atTop (𝓝 (gaussAgm a₀ b₀)) := by
  rw [← tendsto_add_atTop_iff_nat 1, gaussAgm_apply]
  refine (NNReal.tendsto_coe.mpr
    (NNReal.tendsto_agmSequences_fst_agm (x := a₀.toNNReal) (y := b₀.toNNReal))).congr fun n ↦ ?_
  rw [gaussAgmSeq_succ_eq_agmSequences ha hb n]

/-- Functional equation of Gauss's AGM: `agM(a, b) = agM((a + b) / 2, √(a * b))`. -/
theorem gaussAgm_functional_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gaussAgm a b = gaussAgm ((a + b) / 2) √(a * b) := by
  rw [gaussAgm_apply, gaussAgm_apply, NNReal.agm_eq_agm_gm_am, NNReal.agm_comm]
  congr 2
  · apply NNReal.coe_inj.mp
    simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb,
      Real.coe_toNNReal _ (div_nonneg (add_nonneg ha hb) zero_le_two)]
  · apply NNReal.coe_inj.mp
    simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

/-- Gauss's hypergeometric integral `(1 / π) * ∫ u in 0..1, 1 / √(u * (1 - u) * (1 - κ * u))`. -/
noncomputable def gaussHypergeomIntegral (κ : ℝ) : ℝ :=
  π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u)))⁻¹

/-- Unapplied function equation for `gaussHypergeomIntegral`. -/
theorem gaussHypergeomIntegral_def :
    gaussHypergeomIntegral =
      fun κ ↦ π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u)))⁻¹ := by
  rfl

/-- Applied evaluation formula for `gaussHypergeomIntegral`. -/
theorem gaussHypergeomIntegral_apply (κ : ℝ) :
    gaussHypergeomIntegral κ = π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u)))⁻¹ := by
  rfl

/-- Gauss's integral equals `₂F₁(1/2, 1/2, 1; κ)` for `|κ| < 1`. -/
theorem gaussHypergeomIntegral_eq_ordinaryHypergeometric {κ : ℝ} (hκ : |κ| < 1) :
    gaussHypergeomIntegral κ = ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 κ := by
  rw [gaussHypergeomIntegral_apply,
    Real.ordinaryHypergeometric_eq_euler_integral (1 / 2) (by norm_num) (by norm_num) hκ]
  have hgamma :
      Real.Gamma 1 / (Real.Gamma (1 / 2) * Real.Gamma (1 - 1 / 2)) = π⁻¹ := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_nonneg, one_div]
  rw [hgamma]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  obtain ⟨hu0, hu1⟩ := hu
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h1ku : 0 ≤ 1 - κ * u := by
    have hku : κ * u ≤ |κ| * u := mul_le_mul_of_nonneg_right (le_abs_self κ) hu0
    have hku1 : |κ| * u ≤ |κ| := mul_le_of_le_one_right (abs_nonneg κ) hu1
    linarith
  have hrpow : ∀ x : ℝ, 0 ≤ x → x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := fun x hx ↦ by
    rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
    hrpow u hu0, hrpow (1 - u) h1u, hrpow (1 - κ * u) h1ku,
    ← mul_inv, ← mul_inv, ← Real.sqrt_mul hu0, ← Real.sqrt_mul (mul_nonneg hu0 h1u)]

/-- Gauss's AGM-integral identity: `a₀ / agM(a₀, b₀)` equals `gaussHypergeomIntegral` at
`κ = 1 - (b₀ / a₀) ^ 2` for `0 < b₀ ≤ a₀`. -/
theorem div_gaussAgm_eq_gaussHypergeomIntegral {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ ≤ a₀) :
    a₀ / gaussAgm a₀ b₀ = gaussHypergeomIntegral (1 - (b₀ / a₀) ^ 2) := by
  have ha : 0 < a₀ := hb.trans_le hba
  let q := b₀ / a₀
  have hq_pos : 0 < q := div_pos hb ha
  have hq_le : q ≤ 1 := (div_le_one ha).mpr hba
  have hq_sq_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
  have hq_sq_le : q ^ 2 ≤ 1 := sq_le_one_iff₀ hq_pos.le |>.mpr hq_le
  let κ := 1 - q ^ 2
  have hκ_nonneg : 0 ≤ κ := sub_nonneg.mpr hq_sq_le
  have hκ_lt : κ < 1 := by linarith
  have hκ_abs : |κ| < 1 := abs_lt.mpr ⟨by linarith, hκ_lt⟩
  let k := √κ
  have hk_sq : k ^ 2 = κ := Real.sq_sqrt hκ_nonneg
  have hk_lt : k ^ 2 < 1 := hk_sq.trans_lt hκ_lt
  have hsqrt_compl : √(1 - k ^ 2) = q := by
    rw [hk_sq, show 1 - κ = q ^ 2 by ring, Real.sqrt_sq hq_pos.le]
  have hK1 := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk_lt
  have hK2 := TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk_lt
  rw [hsqrt_compl] at hK1
  rw [hk_sq, ← gaussHypergeomIntegral_eq_ordinaryHypergeometric hκ_abs] at hK2
  have hagm_scale : gaussAgm a₀ b₀ = a₀ * gaussAgm 1 q := by
    conv_lhs =>
      rw [show a₀ = a₀ * 1 by ring,
        show b₀ = a₀ * q from (mul_div_cancel₀ b₀ ha.ne').symm]
    exact gaussAgm_mul_left ha.le 1 q
  have hagm1 : (NNReal.agm 1 q.toNNReal : ℝ) = gaussAgm 1 q := by
    rw [gaussAgm_apply, Real.toNNReal_one]
  rw [hagm1] at hK1
  have hagm_pos : 0 < gaussAgm 1 q := gaussAgm_pos zero_lt_one hq_pos
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [hagm_scale, div_mul_cancel_left₀ ha.ne']
  have hrel : π / (2 * gaussAgm 1 q) = π / 2 * gaussHypergeomIntegral κ := hK1.symm.trans hK2
  have hagm_ne : gaussAgm 1 q ≠ 0 := hagm_pos.ne'
  field_simp [hagm_ne, hpi_ne] at hrel
  exact inv_eq_of_mul_eq_one_right hrel.symm

/-- Euler's integral formula and power-series expansion for `₂F₁(α, β, γ; κ)` when
`0 < α < γ` and `|κ| < 1`. -/
theorem ordinaryHypergeometric_euler_and_series {α : ℝ} (β : ℝ) {γ κ : ℝ}
    (hα : 0 < α) (hαγ : α < γ) (hκ : |κ| < 1) :
    ordinaryHypergeometric α β γ κ =
        Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)) *
          ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - κ * u) ^ (-β) ∧
      HasSum
        (fun n : ℕ ↦
          ((ascPochhammer ℝ n).eval α * (ascPochhammer ℝ n).eval β /
              (ascPochhammer ℝ n).eval γ) *
            (κ ^ n / (n ! : ℝ)))
        (ordinaryHypergeometric α β γ κ) := by
  refine ⟨Real.ordinaryHypergeometric_eq_euler_integral β hα hαγ hκ, ?_⟩
  refine (hasSum_ordinaryHypergeometric α β γ (by simpa [Real.norm_eq_abs] using hκ)).congr_fun
    fun n ↦ ?_
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv]
  ring

private lemma neg_one_pow_mul_ringChoose_neg (β : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-β) n = (ascPochhammer ℝ n).eval β / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-β) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval β :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-β) (n + 1) =
        Ring.choose (-β) n * (-β - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-β) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (β + (n : ℝ)) * hprev

/-- Newton's binomial expansion for `(1 - κ * u) ^ (-β)` when `|κ * u| < 1`. -/
theorem hasSum_newton_binomial (β : ℝ) {κ u : ℝ} (hκu : |κ * u| < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval β / (n ! : ℝ) * κ ^ n) * u ^ n)
      ((1 - κ * u) ^ (-β)) := by
  have hball : -(κ * u) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hκu
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -β)).hasSum hball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul (κ * u), mul_pow, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-β) n),
    neg_one_pow_mul_ringChoose_neg]
  ring

/-- Extended two-parameter Gauss integral
`(1 / π) * ∫ u in 0..1, 1 / √(u * (1 - u) * (1 - κ * u) * (1 - lam * u))`. -/
noncomputable def extendedGaussIntegral (κ lam : ℝ) : ℝ :=
  π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u) * (1 - lam * u)))⁻¹

/-- Unapplied function equation for `extendedGaussIntegral`. -/
theorem extendedGaussIntegral_def :
    extendedGaussIntegral =
      fun κ lam ↦ π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u) * (1 - lam * u)))⁻¹ := by
  rfl

/-- Applied evaluation formula for `extendedGaussIntegral`. -/
theorem extendedGaussIntegral_apply (κ lam : ℝ) :
    extendedGaussIntegral κ lam =
      π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u) * (1 - lam * u)))⁻¹ := by
  rfl

/-- Symmetry of `extendedGaussIntegral` in `(κ, lam)`. -/
theorem extendedGaussIntegral_comm (κ lam : ℝ) :
    extendedGaussIntegral κ lam = extendedGaussIntegral lam κ := by
  rw [extendedGaussIntegral_apply, extendedGaussIntegral_apply]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 2
  ring

/-- Setting the second parameter `lam = 0` reduces `extendedGaussIntegral` to
`gaussHypergeomIntegral`. -/
@[simp]
theorem extendedGaussIntegral_zero_right (κ : ℝ) :
    extendedGaussIntegral κ 0 = gaussHypergeomIntegral κ := by
  simp [extendedGaussIntegral_apply, gaussHypergeomIntegral_apply]

/-- Setting the first parameter `κ = 0` reduces `extendedGaussIntegral` to
`gaussHypergeomIntegral`. -/
@[simp]
theorem extendedGaussIntegral_zero_left (lam : ℝ) :
    extendedGaussIntegral 0 lam = gaussHypergeomIntegral lam := by
  rw [extendedGaussIntegral_comm, extendedGaussIntegral_zero_right]

/-! ### Sogo's auxiliary parameters, moduli `(κ, λ)`, and three-variable iteration -/

/-- Auxiliary sum ratio `ξ = (b + c) / a`. -/
noncomputable def sogoXi (a b c : ℝ) : ℝ :=
  (b + c) / a

/-- Unapplied function equation for `sogoXi`. -/
theorem sogoXi_def : sogoXi = fun a b c ↦ (b + c) / a := by
  rfl

/-- Evaluation formula for `sogoXi`. -/
@[simp]
theorem sogoXi_apply (a b c : ℝ) : sogoXi a b c = (b + c) / a := by
  rfl

/-- Auxiliary difference ratio `η = (b - c) / a`. -/
noncomputable def sogoEta (a b c : ℝ) : ℝ :=
  (b - c) / a

/-- Unapplied function equation for `sogoEta`. -/
theorem sogoEta_def : sogoEta = fun a b c ↦ (b - c) / a := by
  rfl

/-- Evaluation formula for `sogoEta`. -/
@[simp]
theorem sogoEta_apply (a b c : ℝ) : sogoEta a b c = (b - c) / a := by
  rfl

/-- Larger quadratic root modulus `κ` associated to `(a, b, c)`. -/
noncomputable def sogoKappa (a b c : ℝ) : ℝ :=
  2⁻¹ * (1 - (b ^ 2 - c ^ 2) / a ^ 2 + √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2)))

/-- Unapplied function equation for `sogoKappa`. -/
theorem sogoKappa_def :
    sogoKappa = fun a b c ↦
      2⁻¹ *
        (1 - (b ^ 2 - c ^ 2) / a ^ 2 +
          √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2))) := by
  rfl

/-- Applied evaluation formula for `sogoKappa`. -/
theorem sogoKappa_apply (a b c : ℝ) :
    sogoKappa a b c =
      2⁻¹ *
        (1 - (b ^ 2 - c ^ 2) / a ^ 2 +
          √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2))) := by
  rfl

/-- Smaller quadratic root modulus `λ` associated to `(a, b, c)`. -/
noncomputable def sogoLambda (a b c : ℝ) : ℝ :=
  2⁻¹ * (1 - (b ^ 2 - c ^ 2) / a ^ 2 - √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2)))

/-- Unapplied function equation for `sogoLambda`. -/
theorem sogoLambda_def :
    sogoLambda = fun a b c ↦
      2⁻¹ *
        (1 - (b ^ 2 - c ^ 2) / a ^ 2 -
          √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2))) := by
  rfl

/-- Applied evaluation formula for `sogoLambda`. -/
theorem sogoLambda_apply (a b c : ℝ) :
    sogoLambda a b c =
      2⁻¹ *
        (1 - (b ^ 2 - c ^ 2) / a ^ 2 -
          √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2))) := by
  rfl

/-- Expression of `sogoKappa` in terms of `sogoXi` and `sogoEta`. -/
theorem sogoKappa_eq_xi_eta (a b c : ℝ) :
    sogoKappa a b c =
      2⁻¹ *
        (1 - sogoXi a b c * sogoEta a b c +
          √((1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2))) := by
  rw [sogoKappa_apply, sogoXi_apply, sogoEta_apply]
  have hmul : (b + c) / a * ((b - c) / a) = (b ^ 2 - c ^ 2) / a ^ 2 := by
    rw [div_mul_div_comm]
    ring
  rw [hmul]

/-- Expression of `sogoLambda` in terms of `sogoXi` and `sogoEta`. -/
theorem sogoLambda_eq_xi_eta (a b c : ℝ) :
    sogoLambda a b c =
      2⁻¹ *
        (1 - sogoXi a b c * sogoEta a b c -
          √((1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2))) := by
  rw [sogoLambda_apply, sogoXi_apply, sogoEta_apply]
  have hmul : (b + c) / a * ((b - c) / a) = (b ^ 2 - c ^ 2) / a ^ 2 := by
    rw [div_mul_div_comm]
    ring
  rw [hmul]

/-- Complementary modulus `1 - sogoKappa` in terms of `(a, b, c)`. -/
theorem one_sub_sogoKappa (a b c : ℝ) :
    1 - sogoKappa a b c =
      2⁻¹ *
        (1 + (b ^ 2 - c ^ 2) / a ^ 2 - √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2))) := by
  rw [sogoKappa_apply]
  ring

/-- Complementary modulus `1 - sogoLambda` in terms of `(a, b, c)`. -/
theorem one_sub_sogoLambda (a b c : ℝ) :
    1 - sogoLambda a b c =
      2⁻¹ *
        (1 + (b ^ 2 - c ^ 2) / a ^ 2 + √((1 - ((b + c) / a) ^ 2) * (1 - ((b - c) / a) ^ 2))) := by
  rw [sogoLambda_apply]
  ring

/-- Complementary modulus `1 - sogoKappa` in terms of `sogoXi` and `sogoEta`. -/
theorem one_sub_sogoKappa_eq_xi_eta (a b c : ℝ) :
    1 - sogoKappa a b c =
      2⁻¹ *
        (1 + sogoXi a b c * sogoEta a b c -
          √((1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2))) := by
  rw [sogoKappa_eq_xi_eta]
  ring

/-- Complementary modulus `1 - sogoLambda` in terms of `sogoXi` and `sogoEta`. -/
theorem one_sub_sogoLambda_eq_xi_eta (a b c : ℝ) :
    1 - sogoLambda a b c =
      2⁻¹ *
        (1 + sogoXi a b c * sogoEta a b c +
          √((1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2))) := by
  rw [sogoLambda_eq_xi_eta]
  ring

/-- Sum of `sogoKappa` and `sogoLambda` in terms of `sogoXi` and `sogoEta`. -/
theorem sogoKappa_add_sogoLambda (a b c : ℝ) :
    sogoKappa a b c + sogoLambda a b c = 1 - sogoXi a b c * sogoEta a b c := by
  rw [sogoKappa_eq_xi_eta, sogoLambda_eq_xi_eta]
  ring

/-- Difference of `sogoKappa` and `sogoLambda` in terms of `sogoXi` and `sogoEta`. -/
theorem sogoKappa_sub_sogoLambda (a b c : ℝ) :
    sogoKappa a b c - sogoLambda a b c =
      √((1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2)) := by
  rw [sogoKappa_eq_xi_eta, sogoLambda_eq_xi_eta]
  ring

/-- Polynomial discriminant identity relating `(1 - ξ * η) ^ 2 - (ξ - η) ^ 2` to
`(1 - ξ ^ 2) * (1 - η ^ 2)`. -/
theorem sogoXi_eta_discriminant (a b c : ℝ) :
    (1 - sogoXi a b c * sogoEta a b c) ^ 2 - (sogoXi a b c - sogoEta a b c) ^ 2 =
      (1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2) := by
  ring

/-- Strict positivity `0 < η` on the domain `0 < c < b` and `b + c < a`. -/
theorem sogoEta_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    0 < sogoEta a b c := by
  rw [sogoEta_apply]
  exact div_pos (by linarith) (by linarith)

/-- Strict inequality `η < ξ` on the domain `0 < c < b` and `b + c < a`. -/
theorem sogoEta_lt_sogoXi {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoEta a b c < sogoXi a b c := by
  rw [sogoEta_apply, sogoXi_apply]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Strict upper bound `ξ < 1` on the domain `0 < c < b` and `b + c < a`. -/
theorem sogoXi_lt_one {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoXi a b c < 1 := by
  rw [sogoXi_apply]
  exact (div_lt_one (by linarith)).mpr hsum

private lemma xi_eta_radicand_nonneg {a b c : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hsum : b + c ≤ a) :
    0 ≤ (1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2) := by
  have ha : 0 < a := by linarith
  have hxi0 : 0 ≤ sogoXi a b c := div_nonneg (by linarith) ha.le
  have hxi1 : sogoXi a b c ≤ 1 := (div_le_one ha).mpr hsum
  have heta_lo : -1 ≤ sogoEta a b c := by
    rw [sogoEta_apply, le_div_iff₀ ha]
    linarith
  have heta_hi : sogoEta a b c ≤ 1 := by
    rw [sogoEta_apply, div_le_one ha]
    linarith
  have h1 : 0 ≤ (1 - sogoXi a b c) * (1 + sogoXi a b c) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - sogoEta a b c) * (1 + sogoEta a b c) := mul_nonneg (by linarith) (by linarith)
  refine mul_nonneg ?_ ?_
  · linarith [show 1 - sogoXi a b c ^ 2 = (1 - sogoXi a b c) * (1 + sogoXi a b c) by ring]
  · linarith [show 1 - sogoEta a b c ^ 2 = (1 - sogoEta a b c) * (1 + sogoEta a b c) by ring]

/-- First Vieta relation `(1 - κ) * (1 - λ) = (b / a) ^ 2` for `0 ≤ c`, `0 < b`, and
`b + c ≤ a`. -/
theorem one_sub_sogoKappa_mul_one_sub_sogoLambda {a b c : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hsum : b + c ≤ a) :
    (1 - sogoKappa a b c) * (1 - sogoLambda a b c) = (b / a) ^ 2 := by
  have hrad := xi_eta_radicand_nonneg hc hb hsum
  rw [one_sub_sogoKappa_eq_xi_eta, one_sub_sogoLambda_eq_xi_eta]
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  let R := √((1 - ξ ^ 2) * (1 - η ^ 2))
  have hR : R ^ 2 = (1 - ξ ^ 2) * (1 - η ^ 2) := Real.sq_sqrt hrad
  have hsum_xi_eta : ξ + η = 2 * (b / a) := by
    simp only [ξ, η, sogoXi_apply, sogoEta_apply]
    ring
  calc
    2⁻¹ * (1 + ξ * η - R) * (2⁻¹ * (1 + ξ * η + R))
        = 4⁻¹ * ((1 + ξ * η) ^ 2 - R ^ 2) := by ring
    _ = 4⁻¹ * ((ξ + η) ^ 2) := by rw [hR]; ring
    _ = (b / a) ^ 2 := by rw [hsum_xi_eta]; ring

/-- Second Vieta relation `κ * λ = (c / a) ^ 2` for `0 ≤ c`, `0 < b`, and `b + c ≤ a`. -/
theorem sogoKappa_mul_sogoLambda {a b c : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hsum : b + c ≤ a) :
    sogoKappa a b c * sogoLambda a b c = (c / a) ^ 2 := by
  have hrad := xi_eta_radicand_nonneg hc hb hsum
  rw [sogoKappa_eq_xi_eta, sogoLambda_eq_xi_eta]
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  let R := √((1 - ξ ^ 2) * (1 - η ^ 2))
  have hR : R ^ 2 = (1 - ξ ^ 2) * (1 - η ^ 2) := Real.sq_sqrt hrad
  have hdiff_xi_eta : ξ - η = 2 * (c / a) := by
    simp only [ξ, η, sogoXi_apply, sogoEta_apply]
    ring
  calc
    2⁻¹ * (1 - ξ * η + R) * (2⁻¹ * (1 - ξ * η - R))
        = 4⁻¹ * ((1 - ξ * η) ^ 2 - R ^ 2) := by ring
    _ = 4⁻¹ * ((ξ - η) ^ 2) := by rw [hR]; ring
    _ = (c / a) ^ 2 := by rw [hdiff_xi_eta]; ring

/-- Strict inequality `λ < κ` on `0 < c < b` and `b + c < a`. -/
theorem sogoLambda_lt_sogoKappa {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoLambda a b c < sogoKappa a b c := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi1 : sogoXi a b c < 1 := sogoXi_lt_one hc hcb hsum
  have h1 : 0 < 1 - sogoXi a b c ^ 2 := by
    have hp : 0 < (1 - sogoXi a b c) * (1 + sogoXi a b c) := mul_pos (by linarith) (by linarith)
    linarith [show 1 - sogoXi a b c ^ 2 = (1 - sogoXi a b c) * (1 + sogoXi a b c) by ring]
  have h2 : 0 < 1 - sogoEta a b c ^ 2 := by
    have hp : 0 < (1 - sogoEta a b c) * (1 + sogoEta a b c) := mul_pos (by linarith) (by linarith)
    linarith [show 1 - sogoEta a b c ^ 2 = (1 - sogoEta a b c) * (1 + sogoEta a b c) by ring]
  have hpos : 0 < √((1 - sogoXi a b c ^ 2) * (1 - sogoEta a b c ^ 2)) :=
    Real.sqrt_pos_of_pos (mul_pos h1 h2)
  linarith [sogoKappa_sub_sogoLambda a b c]

/-- Strict positivity `0 < λ` on `0 < c < b` and `b + c < a`. -/
theorem sogoLambda_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    0 < sogoLambda a b c := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have hprod : 0 < sogoKappa a b c * sogoLambda a b c := by
    rw [sogoKappa_mul_sogoLambda hc.le hb hsum.le]
    exact sq_pos_of_pos (div_pos hc ha)
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi1 : sogoXi a b c < 1 := sogoXi_lt_one hc hcb hsum
  have hmul_lt : sogoXi a b c * sogoEta a b c < 1 := by
    calc
      sogoXi a b c * sogoEta a b c < 1 * sogoEta a b c :=
        mul_lt_mul_of_pos_right hxi1 heta0
      _ = sogoEta a b c := one_mul _
      _ < 1 := hetaxi.trans hxi1
  have hadd : 0 < sogoKappa a b c + sogoLambda a b c := by
    rw [sogoKappa_add_sogoLambda]
    linarith
  by_contra hle
  push Not at hle
  have hκ_pos : 0 < sogoKappa a b c := by linarith
  have hprod_nonpos : sogoKappa a b c * sogoLambda a b c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hκ_pos.le hle
  linarith

/-- Strict upper bound `κ < 1` on `0 < c < b` and `b + c < a`. -/
theorem sogoKappa_lt_one {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoKappa a b c < 1 := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have hprod : 0 < (1 - sogoKappa a b c) * (1 - sogoLambda a b c) := by
    rw [one_sub_sogoKappa_mul_one_sub_sogoLambda hc.le hb hsum.le]
    exact sq_pos_of_pos (div_pos hb ha)
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hmul_pos : 0 < sogoXi a b c * sogoEta a b c := mul_pos (heta0.trans hetaxi) heta0
  have hadd : 0 < (1 - sogoKappa a b c) + (1 - sogoLambda a b c) := by
    linarith [sogoKappa_add_sogoLambda a b c]
  by_contra hge
  push Not at hge
  have h1κ_nonpos : 1 - sogoKappa a b c ≤ 0 := by linarith
  have h1l_pos : 0 < 1 - sogoLambda a b c := by linarith
  have hprod_nonpos : (1 - sogoKappa a b c) * (1 - sogoLambda a b c) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1κ_nonpos h1l_pos.le
  linarith

/-- Strict inequality `κ + λ < 1` on `0 < c < b` and `b + c < a`. -/
theorem sogoKappa_add_sogoLambda_lt_one {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoKappa a b c + sogoLambda a b c < 1 := by
  rw [sogoKappa_add_sogoLambda]
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  linarith [mul_pos hxi0 heta0]

/-- Square-root sum identity `√(1 - λ) + √(1 - κ) = √((1 + ξ) * (1 + η))` for `0 ≤ c`,
`0 < b`, and `b + c ≤ a`. -/
theorem sqrt_one_sub_sogoLambda_add_sqrt_one_sub_sogoKappa {a b c : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hsum : b + c ≤ a) :
    √(1 - sogoLambda a b c) + √(1 - sogoKappa a b c) =
      √((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
  have ha : 0 < a := by linarith
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  have hxi0 : 0 ≤ ξ := div_nonneg (by linarith) ha.le
  have hxi1 : ξ ≤ 1 := (div_le_one ha).mpr hsum
  have heta_lo : -1 ≤ η := by
    simp only [η, sogoEta_apply]
    rw [le_div_iff₀ ha]
    linarith
  have heta_hi : η ≤ 1 := by
    simp only [η, sogoEta_apply]
    rw [div_le_one ha]
    linarith
  have h1xi2 : 0 ≤ 1 - ξ ^ 2 := by
    have hp : 0 ≤ (1 - ξ) * (1 + ξ) := mul_nonneg (by linarith) (by linarith)
    linarith [show 1 - ξ ^ 2 = (1 - ξ) * (1 + ξ) by ring]
  have h1eta2 : 0 ≤ 1 - η ^ 2 := by
    have hp : 0 ≤ (1 - η) * (1 + η) := mul_nonneg (by linarith) (by linarith)
    linarith [show 1 - η ^ 2 = (1 - η) * (1 + η) by ring]
  have h1p : 0 ≤ 1 + ξ * η := by
    have hsos : 2 * (1 + ξ * η) = (1 - ξ ^ 2) + (1 - η ^ 2) + (ξ + η) ^ 2 := by ring
    linarith [sq_nonneg (ξ + η)]
  have hR_le : √((1 - ξ ^ 2) * (1 - η ^ 2)) ≤ 1 + ξ * η := by
    rw [← Real.sqrt_sq h1p]
    refine Real.sqrt_le_sqrt ?_
    have hdiff : (1 + ξ * η) ^ 2 - (1 - ξ ^ 2) * (1 - η ^ 2) = (ξ + η) ^ 2 := by ring
    linarith [sq_nonneg (ξ + η)]
  have h1k_nonneg : 0 ≤ 1 - sogoKappa a b c := by
    rw [one_sub_sogoKappa_eq_xi_eta]
    linarith
  have h1l_nonneg : 0 ≤ 1 - sogoLambda a b c := by
    rw [one_sub_sogoLambda_eq_xi_eta]
    linarith [Real.sqrt_nonneg ((1 - ξ ^ 2) * (1 - η ^ 2))]
  have hba_pos : 0 ≤ b / a := div_nonneg hb.le ha.le
  have hsum_xi_eta : ξ + η = 2 * (b / a) := by
    simp only [ξ, η, sogoXi_apply, sogoEta_apply]
    ring
  have hprod_sqrt :
      √(1 - sogoLambda a b c) * √(1 - sogoKappa a b c) = b / a := by
    rw [← Real.sqrt_mul h1l_nonneg, mul_comm,
      one_sub_sogoKappa_mul_one_sub_sogoLambda hc hb hsum, Real.sqrt_sq hba_pos]
  have hadd_1 : (1 - sogoLambda a b c) + (1 - sogoKappa a b c) = 1 + ξ * η := by
    linarith [sogoKappa_add_sogoLambda a b c]
  have hlhs_nonneg : 0 ≤ √(1 - sogoLambda a b c) + √(1 - sogoKappa a b c) := by positivity
  rw [← Real.sqrt_sq hlhs_nonneg]
  congr 1
  calc
    (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) ^ 2
        = (1 - sogoLambda a b c) + (1 - sogoKappa a b c) +
            2 * (√(1 - sogoLambda a b c) * √(1 - sogoKappa a b c)) := by
          rw [add_sq, Real.sq_sqrt h1l_nonneg, Real.sq_sqrt h1k_nonneg]
          ring
    _ = 1 + ξ * η + 2 * (b / a) := by rw [hadd_1, hprod_sqrt]
    _ = (1 + ξ) * (1 + η) := by rw [← hsum_xi_eta]; ring

/-- Next-step modulus `κ₁ = ((1 - ξ * η) / ((1 + ξ) * (1 + η))) ^ 2`. -/
noncomputable def sogoNextKappa (a b c : ℝ) : ℝ :=
  ((1 - sogoXi a b c * sogoEta a b c) / ((1 + sogoXi a b c) * (1 + sogoEta a b c))) ^ 2

/-- Unapplied function equation for `sogoNextKappa`. -/
theorem sogoNextKappa_def :
    sogoNextKappa = fun a b c ↦
      ((1 - sogoXi a b c * sogoEta a b c) /
        ((1 + sogoXi a b c) * (1 + sogoEta a b c))) ^ 2 := by
  rfl

/-- Applied evaluation formula for `sogoNextKappa`. -/
theorem sogoNextKappa_apply (a b c : ℝ) :
    sogoNextKappa a b c =
      ((1 - sogoXi a b c * sogoEta a b c) /
        ((1 + sogoXi a b c) * (1 + sogoEta a b c))) ^ 2 := by
  rfl

/-- Next-step modulus `λ₁ = (ξ - η) ^ 2 / (2 * (1 + ξ) * (1 + η) * (ξ + η))`. -/
noncomputable def sogoNextLambda (a b c : ℝ) : ℝ :=
  (sogoXi a b c - sogoEta a b c) ^ 2 /
    (2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c))

/-- Unapplied function equation for `sogoNextLambda`. -/
theorem sogoNextLambda_def :
    sogoNextLambda = fun a b c ↦
      (sogoXi a b c - sogoEta a b c) ^ 2 /
        (2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c)) := by
  rfl

/-- Applied evaluation formula for `sogoNextLambda`. -/
theorem sogoNextLambda_apply (a b c : ℝ) :
    sogoNextLambda a b c =
      (sogoXi a b c - sogoEta a b c) ^ 2 /
        (2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c)) := by
  rfl

/-- One step `(a, b, c) ↦ (a₁, b₁, c₁)` of Sogo's three-variable AGM iteration. -/
noncomputable def sogoStep (a b c : ℝ) : ℝ × ℝ × ℝ :=
  let κ₀ := sogoKappa a b c
  let lam₀ := sogoLambda a b c
  let κ₁ := sogoNextKappa a b c
  let lam₁ := sogoNextLambda a b c
  let a₁ := a * (√(1 - lam₀) + √(1 - κ₀)) / (2 * √(1 - lam₁))
  (a₁, a₁ * √((1 - κ₁) * (1 - lam₁)), a₁ * √(κ₁ * lam₁))

/-- Unapplied function equation for `sogoStep`. -/
theorem sogoStep_def :
    sogoStep = fun a b c ↦
      let κ₀ := sogoKappa a b c
      let lam₀ := sogoLambda a b c
      let κ₁ := sogoNextKappa a b c
      let lam₁ := sogoNextLambda a b c
      let a₁ := a * (√(1 - lam₀) + √(1 - κ₀)) / (2 * √(1 - lam₁))
      (a₁, a₁ * √((1 - κ₁) * (1 - lam₁)), a₁ * √(κ₁ * lam₁)) := by
  rfl

/-- Applied evaluation formula for `sogoStep`. -/
theorem sogoStep_apply (a b c : ℝ) :
    sogoStep a b c =
      let κ₀ := sogoKappa a b c
      let lam₀ := sogoLambda a b c
      let κ₁ := sogoNextKappa a b c
      let lam₁ := sogoNextLambda a b c
      let a₁ := a * (√(1 - lam₀) + √(1 - κ₀)) / (2 * √(1 - lam₁))
      (a₁, a₁ * √((1 - κ₁) * (1 - lam₁)), a₁ * √(κ₁ * lam₁)) := by
  rfl

/-- First coordinate `a₁` of `sogoStep`. -/
@[simp]
theorem sogoStep_fst (a b c : ℝ) :
    (sogoStep a b c).1 =
      a * (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) /
        (2 * √(1 - sogoNextLambda a b c)) := by
  rfl

/-- Second coordinate `b₁` of `sogoStep`. -/
@[simp]
theorem sogoStep_snd_fst (a b c : ℝ) :
    (sogoStep a b c).2.1 =
      (a * (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) /
          (2 * √(1 - sogoNextLambda a b c))) *
        √((1 - sogoNextKappa a b c) * (1 - sogoNextLambda a b c)) := by
  rfl

/-- Third coordinate `c₁` of `sogoStep`. -/
@[simp]
theorem sogoStep_snd_snd (a b c : ℝ) :
    (sogoStep a b c).2.2 =
      (a * (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) /
          (2 * √(1 - sogoNextLambda a b c))) *
        √(sogoNextKappa a b c * sogoNextLambda a b c) := by
  rfl

/-- Factored relation `b₁ = a₁ * √((1 - κ₁) * (1 - λ₁))` for `sogoStep`. -/
theorem sogoStep_snd_fst_eq_mul_fst (a b c : ℝ) :
    (sogoStep a b c).2.1 =
      (sogoStep a b c).1 * √((1 - sogoNextKappa a b c) * (1 - sogoNextLambda a b c)) := by
  rfl

/-- Factored relation `c₁ = a₁ * √(κ₁ * λ₁)` for `sogoStep`. -/
theorem sogoStep_snd_snd_eq_mul_fst (a b c : ℝ) :
    (sogoStep a b c).2.2 =
      (sogoStep a b c).1 * √(sogoNextKappa a b c * sogoNextLambda a b c) := by
  rfl

/-- Sogo's three-variable AGM sequence `(aₙ, bₙ, cₙ)` starting from `(a₀, b₀, c₀)` at `n = 0`. -/
noncomputable def sogoIter (a₀ b₀ c₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (a₀, b₀, c₀)
  | n + 1 =>
    let p := sogoIter a₀ b₀ c₀ n
    sogoStep p.1 p.2.1 p.2.2

/-- Initial value of `sogoIter` at `n = 0`. -/
@[simp]
theorem sogoIter_zero (a₀ b₀ c₀ : ℝ) : sogoIter a₀ b₀ c₀ 0 = (a₀, b₀, c₀) := by
  rfl

/-- Recurrence equation for `sogoIter` at `n + 1`. -/
@[simp]
theorem sogoIter_succ (a₀ b₀ c₀ : ℝ) (n : ℕ) :
    sogoIter a₀ b₀ c₀ (n + 1) =
      let p := sogoIter a₀ b₀ c₀ n
      sogoStep p.1 p.2.1 p.2.2 := by
  rfl

/-- Shift identity `sogoIter a₀ b₀ c₀ (n + 1) = sogoIter a₁ b₁ c₁ n` where
`(a₁, b₁, c₁) = sogoStep a₀ b₀ c₀`. -/
theorem sogoIter_succ_eq_sogoIter_sogoStep (a₀ b₀ c₀ : ℝ) (n : ℕ) :
    sogoIter a₀ b₀ c₀ (n + 1) =
      let s := sogoStep a₀ b₀ c₀
      sogoIter s.1 s.2.1 s.2.2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sogoIter_succ, ih, ← sogoIter_succ]

/-- When `c₀ = 0` and `0 < b₀ < a₀`, one step of Sogo's iteration reduces to Gauss's AGM step. -/
theorem sogoStep_zero_right {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) :
    sogoStep a₀ b₀ 0 = ((a₀ + b₀) / 2, √(a₀ * b₀), 0) := by
  have ha : 0 < a₀ := hb.trans hba
  let x := b₀ / a₀
  have hx_pos : 0 < x := div_pos hb ha
  have hx_lt : x < 1 := (div_lt_one ha).mpr hba
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x2_nonneg : 0 ≤ 1 - x ^ 2 :=
    sub_nonneg.mpr ((sq_le_one_iff₀ hx_pos.le).mpr hx_lt.le)
  have hxi : sogoXi a₀ b₀ 0 = x := by simp [x]
  have heta : sogoEta a₀ b₀ 0 = x := by simp [x]
  have hrad : √((1 - x ^ 2) * (1 - x ^ 2)) = 1 - x ^ 2 := Real.sqrt_mul_self h1x2_nonneg
  have hκ₀ : sogoKappa a₀ b₀ 0 = 1 - x ^ 2 := by
    rw [sogoKappa_eq_xi_eta, hxi, heta, hrad]
    ring
  have hlam₀ : sogoLambda a₀ b₀ 0 = 0 := by
    rw [sogoLambda_eq_xi_eta, hxi, heta, hrad]
    ring
  have hκ₁ : sogoNextKappa a₀ b₀ 0 = ((1 - x) / (1 + x)) ^ 2 := by
    rw [sogoNextKappa_apply, hxi, heta]
    congr 1
    field_simp [h1x_pos.ne']
    ring
  have hlam₁ : sogoNextLambda a₀ b₀ 0 = 0 := by
    rw [sogoNextLambda_apply, hxi, heta, sub_self, sq, zero_mul, zero_div]
  have ha₁ : (sogoStep a₀ b₀ 0).1 = (a₀ + b₀) / 2 := by
    rw [sogoStep_fst, hlam₀, hκ₀, hlam₁]
    simp only [sub_zero, Real.sqrt_one, mul_one, show 1 - (1 - x ^ 2) = x ^ 2 by ring,
      Real.sqrt_sq hx_pos.le]
    simp only [x]
    field_simp [ha.ne']
  have hb₁ : (sogoStep a₀ b₀ 0).2.1 = √(a₀ * b₀) := by
    rw [sogoStep_snd_fst_eq_mul_fst, ha₁, hκ₁, hlam₁, sub_zero, mul_one]
    have h1κ₁ : 1 - ((1 - x) / (1 + x)) ^ 2 = (2 * √x / (1 + x)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hx_pos.le]
      field_simp [h1x_pos.ne']
      ring
    have h2x_nonneg : 0 ≤ 2 * √x / (1 + x) := by positivity
    have hab_eq : (a₀ + b₀) / 2 = a₀ * (1 + x) / 2 := by
      simp only [x]
      field_simp [ha.ne']
    rw [h1κ₁, Real.sqrt_sq h2x_nonneg, hab_eq]
    have hsimp : a₀ * (1 + x) / 2 * (2 * √x / (1 + x)) = a₀ * √x := by
      field_simp [h1x_pos.ne']
    calc
      a₀ * (1 + x) / 2 * (2 * √x / (1 + x))
          = a₀ * √x := hsimp
      _ = √(a₀ ^ 2) * √x := by rw [Real.sqrt_sq ha.le]
      _ = √(a₀ ^ 2 * x) := (Real.sqrt_mul (sq_nonneg a₀) x).symm
      _ = √(a₀ * b₀) := by
        congr 1
        simp only [x]
        field_simp [ha.ne']
  have hc₁ : (sogoStep a₀ b₀ 0).2.2 = 0 := by
    rw [sogoStep_snd_snd_eq_mul_fst, hlam₁, mul_zero, Real.sqrt_zero, mul_zero]
  exact Prod.ext ha₁ (Prod.ext hb₁ hc₁)

/-- When `c₀ = 0` and `0 < b₀ < a₀`, all iterates of `sogoIter` coincide with Gauss's AGM
sequence `(gaussAgmSeq a₀ b₀ n).1`, `(gaussAgmSeq a₀ b₀ n).2`, and `0`. -/
theorem sogoIter_zero_right {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) (n : ℕ) :
    sogoIter a₀ b₀ 0 n = ((gaussAgmSeq a₀ b₀ n).1, (gaussAgmSeq a₀ b₀ n).2, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hpos, hlt⟩ := gaussAgmSeq_pos_and_lt hb hba n
    rw [sogoIter_succ, ih, sogoStep_zero_right hpos hlt, gaussAgmSeq_succ, gaussAgmStep_fst,
      gaussAgmStep_snd]

/-- Scale invariance of `sogoXi` for `t ≠ 0`. -/
theorem sogoXi_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    sogoXi (t * a) (t * b) (t * c) = sogoXi a b c := by
  rw [sogoXi_apply, sogoXi_apply, ← mul_add, mul_div_mul_left _ _ ht]

/-- Scale invariance of `sogoEta` for `t ≠ 0`. -/
theorem sogoEta_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    sogoEta (t * a) (t * b) (t * c) = sogoEta a b c := by
  rw [sogoEta_apply, sogoEta_apply, ← mul_sub, mul_div_mul_left _ _ ht]

/-- Scale invariance of `sogoKappa` for `t ≠ 0`. -/
theorem sogoKappa_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    sogoKappa (t * a) (t * b) (t * c) = sogoKappa a b c := by
  rw [sogoKappa_eq_xi_eta, sogoKappa_eq_xi_eta, sogoXi_mul_left ht, sogoEta_mul_left ht]

/-- Scale invariance of `sogoLambda` for `t ≠ 0`. -/
theorem sogoLambda_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    sogoLambda (t * a) (t * b) (t * c) = sogoLambda a b c := by
  rw [sogoLambda_eq_xi_eta, sogoLambda_eq_xi_eta, sogoXi_mul_left ht, sogoEta_mul_left ht]

/-- Scale invariance of `sogoNextKappa` for `t ≠ 0`. -/
theorem sogoNextKappa_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    sogoNextKappa (t * a) (t * b) (t * c) = sogoNextKappa a b c := by
  rw [sogoNextKappa_apply, sogoNextKappa_apply, sogoXi_mul_left ht, sogoEta_mul_left ht]

/-- Scale invariance of `sogoNextLambda` for `t ≠ 0`. -/
theorem sogoNextLambda_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    sogoNextLambda (t * a) (t * b) (t * c) = sogoNextLambda a b c := by
  rw [sogoNextLambda_apply, sogoNextLambda_apply, sogoXi_mul_left ht, sogoEta_mul_left ht]

/-- Scale homogeneity of `sogoStep`. -/
theorem sogoStep_mul_left (t a b c : ℝ) :
    sogoStep (t * a) (t * b) (t * c) =
      let s := sogoStep a b c
      (t * s.1, t * s.2.1, t * s.2.2) := by
  by_cases ht : t = 0
  · subst ht
    ext <;> simp [sogoStep_apply]
  · ext
    · simp only [sogoStep_fst, sogoLambda_mul_left ht, sogoKappa_mul_left ht,
        sogoNextLambda_mul_left ht]
      ring
    · simp only [sogoStep_snd_fst, sogoLambda_mul_left ht, sogoKappa_mul_left ht,
        sogoNextKappa_mul_left ht, sogoNextLambda_mul_left ht]
      ring
    · simp only [sogoStep_snd_snd, sogoLambda_mul_left ht, sogoKappa_mul_left ht,
        sogoNextKappa_mul_left ht, sogoNextLambda_mul_left ht]
      ring

/-- Scale homogeneity of `sogoIter` across all `n : ℕ`. -/
theorem sogoIter_mul_left (t a₀ b₀ c₀ : ℝ) (n : ℕ) :
    sogoIter (t * a₀) (t * b₀) (t * c₀) n =
      let p := sogoIter a₀ b₀ c₀ n
      (t * p.1, t * p.2.1, t * p.2.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sogoIter_succ, ih, sogoStep_mul_left, sogoIter_succ]

/-- Rational factorization of `1 - sogoNextKappa` on `0 < c < b` and `b + c < a`. -/
theorem one_sub_sogoNextKappa {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    1 - sogoNextKappa a b c =
      (2 + sogoXi a b c + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) /
        ((1 + sogoXi a b c) ^ 2 * (1 + sogoEta a b c) ^ 2) := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  rw [sogoNextKappa_apply]
  have h1xi : 1 + sogoXi a b c ≠ 0 := by linarith
  have h1eta : 1 + sogoEta a b c ≠ 0 := by linarith
  field_simp [h1xi, h1eta]
  ring

/-- Rational factorization of `1 - sogoNextLambda` on `0 < c < b` and `b + c < a`. -/
theorem one_sub_sogoNextLambda {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    1 - sogoNextLambda a b c =
      (2 + sogoXi a b c + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) /
        (2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c)) := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  rw [sogoNextLambda_apply]
  have h1xi : 1 + sogoXi a b c ≠ 0 := by linarith
  have h1eta : 1 + sogoEta a b c ≠ 0 := by linarith
  have hxieta : sogoXi a b c + sogoEta a b c ≠ 0 := by linarith
  field_simp [h1xi, h1eta, hxieta]
  ring

/-- Strict positivity `0 < λ₁` on `0 < c < b` and `b + c < a`. -/
theorem sogoNextLambda_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    0 < sogoNextLambda a b c := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans hetaxi
  rw [sogoNextLambda_apply]
  have hdiff : 0 < sogoXi a b c - sogoEta a b c := sub_pos.mpr hetaxi
  have hnum : 0 < (sogoXi a b c - sogoEta a b c) ^ 2 := sq_pos_of_pos hdiff
  have hden : 0 < 2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) *
      (sogoXi a b c + sogoEta a b c) := by positivity
  exact div_pos hnum hden

/-- Strict upper bound `κ₁ < 1` on `0 < c < b` and `b + c < a`. -/
theorem sogoNextKappa_lt_one {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoNextKappa a b c < 1 := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  have hpos : 0 < 1 - sogoNextKappa a b c := by
    rw [one_sub_sogoNextKappa hc hcb hsum]
    positivity
  linarith

/-- Strict inequality `λ₁ < κ₁` on `0 < c < b` and `b + c < a`. -/
theorem sogoNextLambda_lt_sogoNextKappa {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoNextLambda a b c < sogoNextKappa a b c := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans hetaxi
  have hxi1 : sogoXi a b c < 1 := sogoXi_lt_one hc hcb hsum
  have hnum_pos :
      0 < (2 + sogoXi a b c + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) := by positivity
  have hden_l_pos :
      0 < 2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c) := by positivity
  have hden_lt :
      2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c) <
        (1 + sogoXi a b c) ^ 2 * (1 + sogoEta a b c) ^ 2 := by
    have hdiff :
        (1 + sogoXi a b c) ^ 2 * (1 + sogoEta a b c) ^ 2 -
          2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c) =
          (1 + sogoXi a b c) * (1 + sogoEta a b c) *
            (1 - sogoXi a b c) * (1 - sogoEta a b c) := by ring
    have hpos :
        0 < (1 + sogoXi a b c) * (1 + sogoEta a b c) *
          (1 - sogoXi a b c) * (1 - sogoEta a b c) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  have h1lt : 1 - sogoNextKappa a b c < 1 - sogoNextLambda a b c := by
    rw [one_sub_sogoNextKappa hc hcb hsum, one_sub_sogoNextLambda hc hcb hsum]
    exact div_lt_div_of_pos_left hnum_pos hden_l_pos hden_lt
  linarith

/-- Strict inequality `κ₁ + λ₁ < 1` on `0 < c < b` and `b + c < a`. -/
theorem sogoNextKappa_add_sogoNextLambda_lt_one {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoNextKappa a b c + sogoNextLambda a b c < 1 := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi1 : sogoXi a b c < 1 := sogoXi_lt_one hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans hetaxi
  have h1xi : 1 + sogoXi a b c ≠ 0 := by linarith
  have h1eta : 1 + sogoEta a b c ≠ 0 := by linarith
  have hxieta : sogoXi a b c + sogoEta a b c ≠ 0 := by linarith
  let u := (1 - sogoXi a b c) / (1 + sogoXi a b c)
  let v := (1 - sogoEta a b c) / (1 + sogoEta a b c)
  let s := (u + v) / 2
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hv0 : 0 < v := div_pos (by linarith) (by linarith)
  have hv1 : v < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have huv_lt : u * v < 1 := by
    calc
      u * v < 1 * v := mul_lt_mul_of_pos_right hu1 hv0
      _ = v := one_mul v
      _ < 1 := hv1
  have hs_eq :
      s = (1 - sogoXi a b c * sogoEta a b c) / ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
    dsimp only [s, u, v]
    field_simp [h1xi, h1eta]
    ring
  have h1uv_eq :
      1 - u * v = 2 * (sogoXi a b c + sogoEta a b c) /
        ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
    dsimp only [u, v]
    field_simp [h1xi, h1eta]
    ring
  have hvu_eq :
      (v - u) / 2 = (sogoXi a b c - sogoEta a b c) /
        ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
    dsimp only [u, v]
    field_simp [h1xi, h1eta]
    ring
  have hκ₁ : sogoNextKappa a b c = s ^ 2 := by
    rw [sogoNextKappa_apply, ← hs_eq]
  have hlam₁ : sogoNextLambda a b c = (s ^ 2 - u * v) / (1 - u * v) := by
    have hs2_uv : s ^ 2 - u * v = ((v - u) / 2) ^ 2 := by
      dsimp only [s]
      ring
    rw [hs2_uv, hvu_eq, h1uv_eq, sogoNextLambda_apply]
    field_simp [h1xi, h1eta, hxieta]
  have hrem_pos : 0 < 1 - sogoNextKappa a b c - sogoNextLambda a b c := by
    rw [hκ₁, hlam₁]
    have h1uv_pos : 0 < 1 - u * v := sub_pos.mpr huv_lt
    have hid :
        1 - s ^ 2 - (s ^ 2 - u * v) / (1 - u * v) =
          ((1 - s) ^ 2 * (1 + 2 * s) + s ^ 2 * (1 - u) * (1 - v)) / (1 - u * v) := by
      field_simp [h1uv_pos.ne']
      dsimp only [s]
      ring
    rw [hid]
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have h1v : 0 < 1 - v := sub_pos.mpr hv1
    positivity
  linarith

/-- Single-step domain preservation: if `0 < c < b` and `b + c < a`, then
`(a₁, b₁, c₁) = sogoStep a b c` satisfies `0 < c₁ < b₁ < a₁` and `b₁ + c₁ < a₁`. -/
theorem sogoStep_domain {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    0 < (sogoStep a b c).2.2 ∧
      (sogoStep a b c).2.2 < (sogoStep a b c).2.1 ∧
      (sogoStep a b c).2.1 < (sogoStep a b c).1 ∧
      (sogoStep a b c).2.1 + (sogoStep a b c).2.2 < (sogoStep a b c).1 := by
  have ha : 0 < a := by linarith
  have hlam₀_lt_κ₀ : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ₀_lt_1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hlam₀_lt_1 : sogoLambda a b c < 1 := hlam₀_lt_κ₀.trans hκ₀_lt_1
  have hlam₁_pos : 0 < sogoNextLambda a b c := sogoNextLambda_pos hc hcb hsum
  have hlam₁_lt_κ₁ : sogoNextLambda a b c < sogoNextKappa a b c :=
    sogoNextLambda_lt_sogoNextKappa hc hcb hsum
  have hκ₁_pos : 0 < sogoNextKappa a b c := hlam₁_pos.trans hlam₁_lt_κ₁
  have hκ₁_lt_1 : sogoNextKappa a b c < 1 := sogoNextKappa_lt_one hc hcb hsum
  have hlam₁_lt_1 : sogoNextLambda a b c < 1 := hlam₁_lt_κ₁.trans hκ₁_lt_1
  have hsum_κ₁_lam₁ : sogoNextKappa a b c + sogoNextLambda a b c < 1 :=
    sogoNextKappa_add_sogoNextLambda_lt_one hc hcb hsum
  let κ₁ := sogoNextKappa a b c
  let lam₁ := sogoNextLambda a b c
  let a₁ := (sogoStep a b c).1
  have ha₁_pos : 0 < a₁ := by
    dsimp only [a₁]
    rw [sogoStep_fst]
    have h1l0 : 0 < 1 - sogoLambda a b c := sub_pos.mpr hlam₀_lt_1
    have h1k0 : 0 < 1 - sogoKappa a b c := sub_pos.mpr hκ₀_lt_1
    have h1l1 : 0 < 1 - sogoNextLambda a b c := sub_pos.mpr hlam₁_lt_1
    positivity
  have hc₁_pos : 0 < (sogoStep a b c).2.2 := by
    rw [sogoStep_snd_snd_eq_mul_fst]
    exact mul_pos ha₁_pos (Real.sqrt_pos_of_pos (mul_pos hκ₁_pos hlam₁_pos))
  have hc₁_lt_b₁ : (sogoStep a b c).2.2 < (sogoStep a b c).2.1 := by
    rw [sogoStep_snd_snd_eq_mul_fst, sogoStep_snd_fst_eq_mul_fst]
    refine mul_lt_mul_of_pos_left ?_ ha₁_pos
    refine Real.sqrt_lt_sqrt (mul_nonneg hκ₁_pos.le hlam₁_pos.le) ?_
    have hdiff : (1 - κ₁) * (1 - lam₁) - κ₁ * lam₁ = 1 - κ₁ - lam₁ := by ring
    dsimp only [κ₁, lam₁] at hdiff ⊢
    linarith
  have hb₁_add_c₁_lt_a₁ : (sogoStep a b c).2.1 + (sogoStep a b c).2.2 < a₁ := by
    dsimp only [a₁]
    rw [sogoStep_snd_fst_eq_mul_fst, sogoStep_snd_snd_eq_mul_fst, ← mul_add]
    let X := √((1 - κ₁) * (1 - lam₁)) + √(κ₁ * lam₁)
    let Y := √((1 - κ₁) * lam₁) - √(κ₁ * (1 - lam₁))
    have h1κ₁ : 0 < 1 - κ₁ := sub_pos.mpr hκ₁_lt_1
    have h1lam₁ : 0 < 1 - lam₁ := sub_pos.mpr hlam₁_lt_1
    have hX_nonneg : 0 ≤ X := by dsimp only [X]; positivity
    have hXY_sq : X ^ 2 + Y ^ 2 = 1 := by
      have hsq1 : (√((1 - κ₁) * (1 - lam₁))) ^ 2 = (1 - κ₁) * (1 - lam₁) :=
        Real.sq_sqrt (mul_nonneg h1κ₁.le h1lam₁.le)
      have hsq2 : (√(κ₁ * lam₁)) ^ 2 = κ₁ * lam₁ :=
        Real.sq_sqrt (mul_nonneg hκ₁_pos.le hlam₁_pos.le)
      have hsq3 : (√((1 - κ₁) * lam₁)) ^ 2 = (1 - κ₁) * lam₁ :=
        Real.sq_sqrt (mul_nonneg h1κ₁.le hlam₁_pos.le)
      have hsq4 : (√(κ₁ * (1 - lam₁))) ^ 2 = κ₁ * (1 - lam₁) :=
        Real.sq_sqrt (mul_nonneg hκ₁_pos.le h1lam₁.le)
      have hcross :
          √((1 - κ₁) * (1 - lam₁)) * √(κ₁ * lam₁) =
            √((1 - κ₁) * lam₁) * √(κ₁ * (1 - lam₁)) := by
        rw [← Real.sqrt_mul (mul_nonneg h1κ₁.le h1lam₁.le),
          ← Real.sqrt_mul (mul_nonneg h1κ₁.le hlam₁_pos.le)]
        congr 1
        ring
      dsimp only [X, Y]
      linear_combination hsq1 + hsq2 + hsq3 + hsq4 + 2 * hcross
    have hY_ne : Y ≠ 0 := by
      intro hY
      have heq : √((1 - κ₁) * lam₁) = √(κ₁ * (1 - lam₁)) := sub_eq_zero.mp hY
      have hmul_eq : (1 - κ₁) * lam₁ = κ₁ * (1 - lam₁) :=
        (Real.sqrt_inj (mul_nonneg h1κ₁.le hlam₁_pos.le)
          (mul_nonneg hκ₁_pos.le h1lam₁.le)).mp heq
      dsimp only [κ₁, lam₁] at hmul_eq
      linarith
    have hY_pos : 0 < Y ^ 2 := sq_pos_of_ne_zero hY_ne
    have hX_sq_lt : X ^ 2 < 1 := by linarith
    have hX_lt : X < 1 := (sq_lt_one_iff₀ hX_nonneg).mp hX_sq_lt
    calc
      (sogoStep a b c).1 * X < (sogoStep a b c).1 * 1 :=
        mul_lt_mul_of_pos_left hX_lt ha₁_pos
      _ = (sogoStep a b c).1 := mul_one _
  dsimp only [a₁] at hb₁_add_c₁_lt_a₁
  exact ⟨hc₁_pos, hc₁_lt_b₁, by linarith, hb₁_add_c₁_lt_a₁⟩

private lemma sogoKappa_and_sogoLambda_sogoStep {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoKappa (sogoStep a b c).1 (sogoStep a b c).2.1 (sogoStep a b c).2.2 =
        sogoNextKappa a b c ∧
      sogoLambda (sogoStep a b c).1 (sogoStep a b c).2.1 (sogoStep a b c).2.2 =
        sogoNextLambda a b c := by
  obtain ⟨hc₁, hcb₁, hba₁, hsum₁⟩ := sogoStep_domain hc hcb hsum
  have hb₁ : 0 < (sogoStep a b c).2.1 := hc₁.trans hcb₁
  have ha₁ : 0 < (sogoStep a b c).1 := hb₁.trans hba₁
  let a₁ := (sogoStep a b c).1
  let b₁ := (sogoStep a b c).2.1
  let c₁ := (sogoStep a b c).2.2
  let κ' := sogoKappa a₁ b₁ c₁
  let lam' := sogoLambda a₁ b₁ c₁
  let κ₁ := sogoNextKappa a b c
  let lam₁ := sogoNextLambda a b c
  have hlam₁_pos : 0 < lam₁ := sogoNextLambda_pos hc hcb hsum
  have hlam₁_lt_κ₁ : lam₁ < κ₁ := sogoNextLambda_lt_sogoNextKappa hc hcb hsum
  have hκ₁_pos : 0 < κ₁ := hlam₁_pos.trans hlam₁_lt_κ₁
  have hκ₁_lt_1 : κ₁ < 1 := sogoNextKappa_lt_one hc hcb hsum
  have hlam₁_lt_1 : lam₁ < 1 := hlam₁_lt_κ₁.trans hκ₁_lt_1
  have hlam'_lt_κ' : lam' < κ' := sogoLambda_lt_sogoKappa hc₁ hcb₁ hsum₁
  have hv1 : (1 - κ') * (1 - lam') = (1 - κ₁) * (1 - lam₁) := by
    dsimp only [κ', lam', a₁, b₁, c₁, κ₁, lam₁]
    rw [one_sub_sogoKappa_mul_one_sub_sogoLambda hc₁.le hb₁ hsum₁.le]
    have hb₁_div :
        (sogoStep a b c).2.1 / (sogoStep a b c).1 =
          √((1 - sogoNextKappa a b c) * (1 - sogoNextLambda a b c)) := by
      rw [sogoStep_snd_fst_eq_mul_fst, mul_div_cancel_left₀ _ ha₁.ne']
    rw [hb₁_div, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hκ₁_lt_1.le)
      (sub_nonneg.mpr hlam₁_lt_1.le))]
  have hv2 : κ' * lam' = κ₁ * lam₁ := by
    dsimp only [κ', lam', a₁, b₁, c₁, κ₁, lam₁]
    rw [sogoKappa_mul_sogoLambda hc₁.le hb₁ hsum₁.le]
    have hc₁_div :
        (sogoStep a b c).2.2 / (sogoStep a b c).1 =
          √(sogoNextKappa a b c * sogoNextLambda a b c) := by
      rw [sogoStep_snd_snd_eq_mul_fst, mul_div_cancel_left₀ _ ha₁.ne']
    rw [hc₁_div, Real.sq_sqrt (mul_nonneg hκ₁_pos.le hlam₁_pos.le)]
  have hsum_eq : κ' + lam' = κ₁ + lam₁ := by
    have hexp :
        (1 - κ') * (1 - lam') - κ' * lam' - ((1 - κ₁) * (1 - lam₁) - κ₁ * lam₁) =
          (κ₁ + lam₁) - (κ' + lam') := by ring
    linarith
  have hdiff_sq : (κ' - lam') ^ 2 = (κ₁ - lam₁) ^ 2 := by
    calc
      (κ' - lam') ^ 2 = (κ' + lam') ^ 2 - 4 * (κ' * lam') := by ring
      _ = (κ₁ + lam₁) ^ 2 - 4 * (κ₁ * lam₁) := by rw [hsum_eq, hv2]
      _ = (κ₁ - lam₁) ^ 2 := by ring
  have hdiff_eq : κ' - lam' = κ₁ - lam₁ := by
    have h1 : 0 ≤ κ' - lam' := (sub_pos.mpr hlam'_lt_κ').le
    have h2 : 0 ≤ κ₁ - lam₁ := (sub_pos.mpr hlam₁_lt_κ₁).le
    rw [← Real.sqrt_sq h1, hdiff_sq, Real.sqrt_sq h2]
  exact ⟨by linarith, by linarith⟩

/-- Consistency of Sogo's iteration: applying `sogoKappa` to `sogoStep a b c` recovers
`sogoNextKappa a b c`. -/
theorem sogoKappa_sogoStep {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoKappa (sogoStep a b c).1 (sogoStep a b c).2.1 (sogoStep a b c).2.2 =
      sogoNextKappa a b c :=
  (sogoKappa_and_sogoLambda_sogoStep hc hcb hsum).1

/-- Consistency of Sogo's iteration: applying `sogoLambda` to `sogoStep a b c` recovers
`sogoNextLambda a b c`. -/
theorem sogoLambda_sogoStep {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoLambda (sogoStep a b c).1 (sogoStep a b c).2.1 (sogoStep a b c).2.2 =
      sogoNextLambda a b c :=
  (sogoKappa_and_sogoLambda_sogoStep hc hcb hsum).2

/-- Multi-step domain preservation: for all `n : ℕ`, the `n`-th iterate
`(aₙ, bₙ, cₙ) = sogoIter a₀ b₀ c₀ n` satisfies `0 < cₙ < bₙ < aₙ` and `bₙ + cₙ < aₙ`. -/
theorem sogoIter_domain {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) (n : ℕ) :
    0 < (sogoIter a₀ b₀ c₀ n).2.2 ∧
      (sogoIter a₀ b₀ c₀ n).2.2 < (sogoIter a₀ b₀ c₀ n).2.1 ∧
      (sogoIter a₀ b₀ c₀ n).2.1 < (sogoIter a₀ b₀ c₀ n).1 ∧
      (sogoIter a₀ b₀ c₀ n).2.1 + (sogoIter a₀ b₀ c₀ n).2.2 < (sogoIter a₀ b₀ c₀ n).1 := by
  induction n with
  | zero =>
    simp only [sogoIter_zero]
    exact ⟨hc, hcb, by linarith, hsum⟩
  | succ n ih =>
    rw [sogoIter_succ]
    exact sogoStep_domain ih.1 ih.2.1 ih.2.2.2

end Papers.arxiv_2406_13077

end

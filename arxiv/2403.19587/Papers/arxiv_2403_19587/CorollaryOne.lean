module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.ExamplesToy
public import Papers.arxiv_2403_19587.MainTheorems

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Complexity Estimates for `tIPLAu` (`Corollary 1`)

Shared `L²` triangle and complexity lemmas together with the general, pinned-stepsize, and
asymptotic complexity bounds for `tIPLAu` (`Corollary 1`) from Tim Johnston, Nikolaos Makras, and
Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The Superlinear case*
(`arXiv:2403.19587`, `tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.cor1_tIPLAu_general_complexity`,
  `Papers.arxiv_2403_19587.cor1_tIPLAu_pinned_step_complexity`,
  `Papers.arxiv_2403_19587.cor1_tIPLAu_asymptotic_complexity`,
  `Papers.arxiv_2403_19587.cor1_tIPLAu_dimension_complexity`,
  `Papers.arxiv_2403_19587.erratum_cor1_dim_log_negative_false`,
  `Papers.arxiv_2403_19587.erratum_cor1_dim_missing_dx_false`.

## Source correspondence & errata

* `tIPLA_arxiv.tex`, Section 3.4, `Corollary 1` (ll. 322–326):
  repaired target measure `Measure.dirac (marginalMaximizer U)` instead of `\pi_\beta`, squared
  constant `C_0 ^ 2` in the `\lambda` denominator, `1 / (9 N)` stationary residual inside the
  logarithm per Erratum 3, explicit `\lambda`-dependent vs pinned-stepsize iteration thresholds per
  Erratum 6, `(dθ, dx)`-uniform complexity scaling `cor1_tIPLAu_dimension_complexity` (`N = Θ(dθ)`,
  `λ = Θ((1 + dx)^(-(2ℓ+2)))`, `n = O((dθ)^(2ℓ+1) (1 + dx)^(2ℓ+2) log(2 + √dx))`), and
  counterexamples `erratum_cor1_dim_log_negative_false` and `erratum_cor1_dim_missing_dx_false`
  refuting the printed `(dθ dx)^(2ℓ+1) log((dx)^(1/2)/(dθ)^(ℓ+1/2))` dimensional claim.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Shared `L²` Triangle and Complexity Algebra Helpers -/

section ComplexityHelpers

private lemma rpow_two_mul_add_two {a ℓ : ℝ} (ha : 0 ≤ a) :
    (a ^ (ℓ + 1)) ^ 2 = a ^ (2 * ℓ + 2) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]; congr 1; push_cast; ring

/-- `L²` Minkowski triangle inequality `√(∫ ‖f + g‖^2) ≤ √(∫ ‖f‖^2) + √(∫ ‖g‖^2)`. -/
lemma integral_norm_add_sq_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E}
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P)
    (hfg : Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) P) :
    Real.sqrt (∫ ω, ‖f ω + g ω‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  let A : ℝ := Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P)
  let B : ℝ := Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hzf : ∫ ω, ‖f ω‖ ^ 2 ∂P = 0 := by rw [← hA2, ← hA_eq]; ring
    have hae : (fun ω ↦ ‖f ω‖ ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf).mp hzf
    have heq : (fun ω ↦ ‖f ω + g ω‖ ^ 2) =ᵐ[P] fun ω ↦ ‖g ω‖ ^ 2 :=
      hae.mono fun ω hω ↦ by
        have hf0 : f ω = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
        simp [hf0]
    rw [integral_congr_ae heq, show Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) = A from rfl, ← hA_eq, zero_add]
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have hzg : ∫ ω, ‖g ω‖ ^ 2 ∂P = 0 := by rw [← hB2, ← hB_eq]; ring
      have hae : (fun ω ↦ ‖g ω‖ ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg).mp hzg
      have heq : (fun ω ↦ ‖f ω + g ω‖ ^ 2) =ᵐ[P] fun ω ↦ ‖f ω‖ ^ 2 :=
        hae.mono fun ω hω ↦ by
          have hg0 : g ω = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
          simp [hg0]
      rw [integral_congr_ae heq, show Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) = B from rfl, ← hB_eq, add_zero]
    · refine Real.sqrt_le_iff.mpr ⟨add_nonneg hA0 hB0, ?_⟩
      let δ : ℝ := B / A
      have hδ : 0 < δ := div_pos hB_pos hA_pos
      have hpt (ω : Ω) : ‖f ω + g ω‖ ^ 2 ≤ (1 + δ) * ‖f ω‖ ^ 2 + (1 + δ⁻¹) * ‖g ω‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt δ * ‖f ω‖ - (Real.sqrt δ)⁻¹ * ‖g ω‖) ^ 2 := sq_nonneg _
        have h2 : 2 * ‖f ω‖ * ‖g ω‖ ≤ δ * ‖f ω‖ ^ 2 + δ⁻¹ * ‖g ω‖ ^ 2 := by
          have hid : (Real.sqrt δ * ‖f ω‖ - (Real.sqrt δ)⁻¹ * ‖g ω‖) ^ 2 =
              δ * ‖f ω‖ ^ 2 - 2 * ‖f ω‖ * ‖g ω‖ + δ⁻¹ * ‖g ω‖ ^ 2 := by
            have hs := (Real.sqrt_pos.mpr hδ).ne'
            calc _ = (Real.sqrt δ) ^ 2 * ‖f ω‖ ^ 2 -
                    2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ‖f ω‖ * ‖g ω‖ +
                    ((Real.sqrt δ) ^ 2)⁻¹ * ‖g ω‖ ^ 2 := by ring
              _ = δ * ‖f ω‖ ^ 2 - 2 * ‖f ω‖ * ‖g ω‖ + δ⁻¹ * ‖g ω‖ ^ 2 := by
                  rw [Real.sq_sqrt hδ.le, mul_inv_cancel₀ hs, mul_one]
          linarith
        have htri : ‖f ω + g ω‖ ^ 2 ≤ (‖f ω‖ + ‖g ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        linarith
      have hsum_int : Integrable (fun ω ↦ (1 + δ) * ‖f ω‖ ^ 2 + (1 + δ⁻¹) * ‖g ω‖ ^ 2) P :=
        (hf.const_mul (1 + δ)).add (hg.const_mul (1 + δ⁻¹))
      have hm := integral_mono hfg hsum_int hpt
      have heq_int : ∫ ω, (1 + δ) * ‖f ω‖ ^ 2 + (1 + δ⁻¹) * ‖g ω‖ ^ 2 ∂P =
          (1 + δ) * A ^ 2 + (1 + δ⁻¹) * B ^ 2 := by
        rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
          ← hA2, ← hB2]
      rw [heq_int] at hm
      exact hm.trans_eq (by dsimp [δ]; field_simp [hA_pos.ne', hB_pos.ne']; ring)

/-- Stationary marginal-concentration term bound `√(dθ / (μ N)) ≤ ε / 3`. -/
lemma term1_sqrt_le {dθ N : ℕ} {μ ε : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hε : 0 < ε)
    (hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ N) :
    Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) ≤ ε / 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : 9 * (dθ : ℝ) ≤ (N : ℝ) * (μ * ε ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < μ * ε ^ 2)).mp hN_bd
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Discretization error term bound `√lam * C₀ * B ≤ ε / 3`. -/
lemma term2_sqrt_le {C₀ B lam ε : ℝ} (hC : 0 < C₀) (hB : 0 < B) (hε : 0 < ε)
    (hlam0 : 0 ≤ lam) (hlam_bd : lam ≤ ε ^ 2 / (9 * C₀ ^ 2 * B ^ 2)) :
    Real.sqrt lam * C₀ * B ≤ ε / 3 := by
  have hmul : lam * (C₀ ^ 2 * B ^ 2) ≤ (ε / 3) ^ 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 9 * C₀ ^ 2 * B ^ 2)).mp hlam_bd
    rw [div_pow]; linarith
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  calc (Real.sqrt lam * C₀ * B) ^ 2
      = (Real.sqrt lam) ^ 2 * (C₀ ^ 2 * B ^ 2) := by ring
    _ = lam * (C₀ ^ 2 * B ^ 2) := by rw [Real.sq_sqrt hlam0]
    _ ≤ (ε / 3) ^ 2 := hmul

/-- Particle-dimensional residual bound `(dx * N + dθ) / (μ N) ≤ dx / μ + ε^2 / 9`. -/
lemma term3_dx_div_le {dθ dx N : ℕ} {μ ε : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hε : 0 < ε)
    (hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ N) :
    ((dx : ℝ) * N + dθ) / (μ * (N : ℝ)) ≤ (dx : ℝ) / μ + ε ^ 2 / 9 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 9 * (dθ : ℝ) ≤ (N : ℝ) * (μ * ε ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < μ * ε ^ 2)).mp hN_bd
  have hd : (dθ : ℝ) / (μ * N) ≤ ε ^ 2 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsplit : ((dx : ℝ) * N + dθ) / (μ * (N : ℝ)) = (dx : ℝ) / μ + (dθ : ℝ) / (μ * N) := by
    field_simp [hμ.ne', hN_pos.ne']
  linarith

/-- Exponential contraction term bound `exp(-n * rate) * (R₀ + √dx_term) ≤ ε / 3`. -/
lemma term3_exp_le {rate R₀ dx_term ε : ℝ} {n : ℕ} (hrate : 0 < rate) (hε : 0 < ε)
    (hR₀ : 0 ≤ R₀) (hdx : (ε / 3) ^ 2 ≤ dx_term)
    (hn : rate⁻¹ * Real.log (3 * (R₀ + Real.sqrt dx_term) / ε) ≤ (n : ℝ)) :
    Real.exp (-(n : ℝ) * rate) * (R₀ + Real.sqrt dx_term) ≤ ε / 3 := by
  set S : ℝ := R₀ + Real.sqrt dx_term
  have hS_ge : ε / 3 ≤ S := by
    have hs : ε / 3 ≤ Real.sqrt dx_term := Real.le_sqrt_of_sq_le hdx
    dsimp [S]; linarith
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
  have harg : 1 ≤ 3 * S / ε := (one_le_div hε).mpr (by linarith)
  have hlog_le : Real.log (3 * S / ε) ≤ (n : ℝ) * rate := by
    calc Real.log (3 * S / ε) = (rate⁻¹ * Real.log (3 * S / ε)) * rate := by
          field_simp [hrate.ne']
      _ ≤ (n : ℝ) * rate := mul_le_mul_of_nonneg_right hn hrate.le
  have hexp_le : Real.exp (-(n : ℝ) * rate) ≤ ε / (3 * S) := by
    have hneg : -(n : ℝ) * rate ≤ -Real.log (3 * S / ε) := by linarith
    have hexp := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    exact hexp.trans_eq (by ring)
  calc Real.exp (-(n : ℝ) * rate) * S ≤ (ε / (3 * S)) * S :=
        mul_le_mul_of_nonneg_right hexp_le hS_pos.le
    _ = ε / 3 := by field_simp [hS_pos.ne']

private lemma log_div_le_asymptotic {B ε : ℝ} (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.log (B / ε) ≤ (Real.log B / Real.log 2 + 1) * Real.log (1 / ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1e : 2 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h1e
  have hB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hdiv : Real.log B = (Real.log B / Real.log 2) * Real.log 2 := by
    field_simp [hlog2.ne']
  have hsplit : Real.log (B / ε) = Real.log B + Real.log (1 / ε) := by
    rw [show B / ε = B * (1 / ε) by ring, Real.log_mul (by positivity) (by positivity)]
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hB0 hlog2.le)]

/-- Asymptotic `⌈X⌉` iteration bound from `X ≤ C_A * ε ^ (-q) * log(B / ε)`. -/
lemma nat_ceil_asymptotic {X C_A q B ε : ℝ} (hq : 0 < q) (hCA : 0 ≤ C_A) (hB : 1 ≤ B)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hX : X ≤ C_A * ε ^ (-q) * Real.log (B / ε)) :
    ((Nat.ceil X : ℕ) : ℝ) ≤ (C_A * (Real.log B / Real.log 2 + 1) +
      (Real.log 2)⁻¹) * ε ^ (-q) * Real.log (1 / ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1e : 2 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h1e
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le hlog2 hlog_ge
  have hX_bd : X ≤ C_A * (Real.log B / Real.log 2 + 1) * ε ^ (-q) * Real.log (1 / ε) := by
    have h1 := log_div_le_asymptotic hB hε0 hε1
    calc X ≤ C_A * ε ^ (-q) * Real.log (B / ε) := hX
      _ ≤ C_A * ε ^ (-q) * ((Real.log B / Real.log 2 + 1) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_A * (Real.log B / Real.log 2 + 1) * ε ^ (-q) * Real.log (1 / ε) := by ring
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB
  have h1e_inv : 1 ≤ ε⁻¹ := by rw [← one_div]; linarith
  have hpow_ge : 1 ≤ ε ^ (-q) := by
    rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
    exact Real.one_le_rpow h1e_inv hq.le
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * ε ^ (-q) * Real.log (1 / ε) := by
    have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log (1 / ε) := by
      rw [inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
    calc (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (1 / ε) := h2
      _ = ((Real.log 2)⁻¹ * Real.log (1 / ε)) * 1 := (mul_one _).symm
      _ ≤ ((Real.log 2)⁻¹ * Real.log (1 / ε)) * ε ^ (-q) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = (Real.log 2)⁻¹ * ε ^ (-q) * Real.log (1 / ε) := by ring
  have hceil : ((Nat.ceil X : ℕ) : ℝ) ≤ max 0 X + 1 := by
    rcases le_total X 0 with hle | hle
    · rw [Nat.ceil_eq_zero.mpr hle, max_eq_left hle]; norm_num
    · rw [max_eq_right hle]; exact (Nat.ceil_lt_add_one hle).le
  have hrhs_nn : 0 ≤ C_A * (Real.log B / Real.log 2 + 1) * ε ^ (-q) * Real.log (1 / ε) := by
    positivity
  have hmax : max 0 X ≤ C_A * (Real.log B / Real.log 2 + 1) * ε ^ (-q) * Real.log (1 / ε) :=
    max_le hrhs_nn hX_bd
  linarith

/-- Monotonicity of `tIplaUDiscretizationConst` in its moment bound `M₀`. -/
lemma tIplaUDiscretizationConst_mono {M₁ M₂ μ b ℓ L : ℝ} (hμ : 0 < μ) (hM12 : M₁ ≤ M₂) :
    tIplaUDiscretizationConst M₁ μ b ℓ L ≤ tIplaUDiscretizationConst M₂ μ b ℓ L := by
  rw [tIplaUDiscretizationConst_def, tIplaUDiscretizationConst_def]
  gcongr

/-- Initial `L²` distance bound `√(E[‖z₀ - z*‖²]) ≤ √(1 + M₀) + ‖(θ*, x*)‖` from `A4`. -/
lemma r0_le_of_finiteInitialMoment {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ M₀ : ℝ} (U : tPair(dθ, dx) → ℝ)
    (hN : 0 < N) (hℓ : 0 < ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hfin : HasFiniteInitialMoment ℓ P z₀)
    (hM₀_int : ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P ≤ M₀) :
    Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) ≤
      Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ := by
  have hz_mem : MemLp z₀ 2 P := hfin.memLp_two hℓ.le
  have hz_sq_int : Integrable (fun ω ↦ ‖z₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem
  have hpt (ω : Ω) : ‖z₀ ω‖ ^ 2 ≤ 1 + ‖z₀ ω‖ ^ (4 * (ℓ + 1)) := by
    rcases le_or_gt ‖z₀ ω‖ 1 with h1 | h1
    · exact (pow_le_one₀ (norm_nonneg _) h1).trans (le_add_of_nonneg_right
        (Real.rpow_nonneg (norm_nonneg _) _))
    · have := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : (2 : ℝ) ≤ 4 * (ℓ + 1))
      rw [Real.rpow_two] at this; exact this.trans (le_add_of_nonneg_left zero_le_one)
  have hz_sq_bd : ∫ ω, ‖z₀ ω‖ ^ 2 ∂P ≤ 1 + M₀ := by
    have hsum_int : Integrable (fun ω ↦ 1 + ‖z₀ ω‖ ^ (4 * (ℓ + 1))) P :=
      (integrable_const (1 : ℝ)).add hfin.2
    have hm := integral_mono hz_sq_int hsum_int hpt
    have heq_int : ∫ ω, 1 + ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P =
        1 + ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P := by
      rw [integral_add (integrable_const 1) hfin.2, integral_const, smul_eq_mul, probReal_univ,
        one_mul]
    rw [heq_int] at hm
    linarith
  have hres_norm : ‖rescaledJointMinimizer N U‖ = ‖jointMinimizer U‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [rescaledJointMinimizer_def, norm_sq_tIplaRescale_eq_mean_pair hN]
    simp [Finset.sum_const, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hN.ne')]
  have hdiff_int : Integrable (fun ω ↦ ‖z₀ ω + (-rescaledJointMinimizer N U)‖ ^ 2) P := by
    have hm := hz_mem.add (memLp_const (-rescaledJointMinimizer N U))
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hc_int : Integrable (fun _ : Ω ↦ ‖-rescaledJointMinimizer N U‖ ^ 2) P := integrable_const _
  have htri := integral_norm_add_sq_le hz_sq_int hc_int hdiff_int
  have hc_val : Real.sqrt (∫ _ : Ω, ‖-rescaledJointMinimizer N U‖ ^ 2 ∂P) = ‖jointMinimizer U‖ := by
    simp [integral_const, probReal_univ, hres_norm, Real.sqrt_sq (norm_nonneg _)]
  simp only [sub_eq_add_neg]
  exact htri.trans (add_le_add (Real.sqrt_le_sqrt hz_sq_bd) hc_val.le)

/-- Bound `‖jointMinimizer U‖ ≤ √(2 * b / μ)` under `HasStrongConvexGrad μ U`, where
`b = tIplaDissipConst μ U`. -/
lemma norm_jointMinimizer_le_of_hasStrongConvexGrad {dθ dx : ℕ} {μ : ℝ}
    {U : tPair(dθ, dx) → ℝ} (hU_sc : HasStrongConvexGrad μ U) :
    ‖jointMinimizer U‖ ≤ Real.sqrt (2 * tIplaDissipConst μ U / μ) := by
  have hμ := hU_sc.2.1
  have hgrad : gradient U (jointMinimizer U) = 0 :=
    gradient_jointMinimizer_eq_zero hU_sc.strongConvexOn hμ (hU_sc.1.differentiable one_ne_zero)
  have hmono := hU_sc.2.2 (jointMinimizer U) 0
  rw [sub_zero, hgrad, zero_sub, inner_neg_right] at hmono
  have hcs : -⟪jointMinimizer U, gradient U 0⟫_ℝ ≤ ‖jointMinimizer U‖ * ‖gradient U 0‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hnorm : μ * ‖jointMinimizer U‖ ≤ ‖gradient U 0‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (jointMinimizer U)) with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · nlinarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [tIplaDissipConst_def]
  have hsq : μ ^ 2 * ‖jointMinimizer U‖ ^ 2 ≤ ‖gradient U 0‖ ^ 2 := by
    nlinarith [norm_nonneg (jointMinimizer U), mul_nonneg hμ.le (norm_nonneg (jointMinimizer U))]
  rw [show 2 * (‖gradient U 0‖ ^ 2 / (2 * μ)) / μ = ‖gradient U 0‖ ^ 2 / μ ^ 2 by
    field_simp [hμ.ne']]
  exact (le_div_iff₀ (sq_pos_of_pos hμ)).mpr (by linarith)

/-- `Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b` for nonnegative reals `a, b`. -/
lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Logarithmic upper bound `log(3(R₀ + √(dx/μ + ε²/9))/ε) ≤ K_log * log(2 + √dx)` uniformly in
`dx : ℕ` whenever `0 ≤ R₀ ≤ K_R`. -/
lemma log_three_add_sqrt_le {R₀ K_R μ ε : ℝ} (dx : ℕ) (hR₀ : 0 ≤ R₀) (hKR : R₀ ≤ K_R)
    (hμ : 0 < μ) (hε : 0 < ε) :
    let C_log : ℝ := max 1 (3 * (K_R + ε / 3 + 1 / Real.sqrt μ) / ε)
    Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤
      (Real.log C_log / Real.log 2 + 1) * Real.log (2 + Real.sqrt (dx : ℝ)) := by
  intro C_log
  have hKR0 : 0 ≤ K_R := hR₀.trans hKR
  have hC1 : 1 ≤ C_log := le_max_left _ _
  have hsqrt_dx : Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) ≤
      Real.sqrt (dx : ℝ) / Real.sqrt μ + ε / 3 := by
    have h1 := sqrt_add_le_sqrt_add_sqrt (div_nonneg (Nat.cast_nonneg dx) hμ.le)
      (by positivity : 0 ≤ ε ^ 2 / 9)
    have hsq : Real.sqrt (ε ^ 2 / 9) = ε / 3 := by
      rw [show ε ^ 2 / 9 = (ε / 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_div (Nat.cast_nonneg dx), hsq] at h1
    exact h1
  have hnum : 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε ≤
      C_log * (2 + Real.sqrt (dx : ℝ)) := by
    have hA : 3 * (K_R + ε / 3) / ε ≤ C_log := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [div_pos one_pos (Real.sqrt_pos.mpr hμ)])
        (by norm_num)) hε.le).trans (le_max_right _ _)
    have hB : 3 * (1 / Real.sqrt μ) / ε ≤ C_log := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hε.le).trans (le_max_right _ _)
    have hstep : 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε ≤
        3 * (K_R + ε / 3) / ε + (3 * (1 / Real.sqrt μ) / ε) * Real.sqrt (dx : ℝ) := by
      have hsub : 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) ≤
          3 * (K_R + (Real.sqrt (dx : ℝ) / Real.sqrt μ + ε / 3)) := by linarith
      exact (div_le_div_of_nonneg_right hsub hε.le).trans_eq (by ring)
    have hmul : 3 * (K_R + ε / 3) / ε + (3 * (1 / Real.sqrt μ) / ε) * Real.sqrt (dx : ℝ) ≤
        C_log * 2 + C_log * Real.sqrt (dx : ℝ) := by
      have h1 : 3 * (K_R + ε / 3) / ε ≤ C_log * 2 := by linarith [show 1 ≤ C_log from hC1]
      have h2 : (3 * (1 / Real.sqrt μ) / ε) * Real.sqrt (dx : ℝ) ≤
          C_log * Real.sqrt (dx : ℝ) := mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)
      linarith
    exact hstep.trans (hmul.trans_eq (by ring))
  have harg_pos : 0 < 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε := by
    have : 0 < Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hlog_le : Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤
      Real.log (C_log * (2 + Real.sqrt (dx : ℝ))) := Real.log_le_log harg_pos hnum
  have h2_le : 2 ≤ 2 + Real.sqrt (dx : ℝ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (2 + Real.sqrt (dx : ℝ)) :=
    Real.log_le_log (by norm_num) h2_le
  have hsplit : Real.log (C_log * (2 + Real.sqrt (dx : ℝ))) =
      Real.log C_log + Real.log (2 + Real.sqrt (dx : ℝ)) :=
    Real.log_mul (by linarith) (by linarith)
  rw [hsplit] at hlog_le
  have hC0 : 0 ≤ Real.log C_log := Real.log_nonneg hC1
  have hmul : Real.log C_log ≤
      (Real.log C_log / Real.log 2) * Real.log (2 + Real.sqrt (dx : ℝ)) := by
    calc Real.log C_log = (Real.log C_log / Real.log 2) * Real.log 2 := by
          field_simp [hlog2.ne']
      _ ≤ (Real.log C_log / Real.log 2) * Real.log (2 + Real.sqrt (dx : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hC0 hlog2.le)
  linarith

/-- Ceiling iteration bound absorbing `+ 1` into `(C_A * K_log + (log 2)⁻¹) * D_poly * log L_arg`
whenever `1 ≤ D_poly` and `2 ≤ L_arg`. -/
lemma nat_ceil_dim_asymptotic {X C_A K_log D_poly L_arg : ℝ} (hCA : 0 ≤ C_A)
    (hK : 0 ≤ K_log) (hD : 1 ≤ D_poly) (hL : 2 ≤ L_arg)
    (hX : X ≤ C_A * D_poly * (K_log * Real.log L_arg)) :
    ((Nat.ceil X : ℕ) : ℝ) ≤ (C_A * K_log + (Real.log 2)⁻¹) * D_poly * Real.log L_arg := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log L_arg := Real.log_le_log (by norm_num) hL
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * D_poly * Real.log L_arg := by
    have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log L_arg := by
      rw [inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
    calc (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log L_arg := h2
      _ = ((Real.log 2)⁻¹ * Real.log L_arg) * 1 := (mul_one _).symm
      _ ≤ ((Real.log 2)⁻¹ * Real.log L_arg) * D_poly :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (Real.log 2)⁻¹ * D_poly * Real.log L_arg := by ring
  have hceil : ((Nat.ceil X : ℕ) : ℝ) ≤ max 0 X + 1 := by
    rcases le_total X 0 with hle | hle
    · rw [Nat.ceil_eq_zero.mpr hle, max_eq_left hle]; norm_num
    · rw [max_eq_right hle]; exact (Nat.ceil_lt_add_one hle).le
  have hlogL0 : 0 ≤ Real.log L_arg := Real.log_nonneg (by linarith)
  have hrhs_nn : 0 ≤ C_A * K_log * D_poly * Real.log L_arg := by positivity
  have hmax : max 0 X ≤ C_A * K_log * D_poly * Real.log L_arg :=
    max_le hrhs_nn (hX.trans_eq (by ring))
  linarith

/-- Bernoulli inequality `1 - n * a ≤ (1 - a) ^ n` for `a ≤ 1`. -/
lemma one_sub_mul_le_pow_real {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have hmul := mul_le_mul_of_nonneg_right ih h1a
    have hquad : 1 - ((n : ℝ) + 1) * a ≤ (1 - (n : ℝ) * a) * (1 - a) := by
      nlinarith [sq_nonneg a, (Nat.cast_nonneg (α := ℝ) n)]
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    exact hquad.trans hmul

/-- First-moment `L²` lower bound `‖∫ ω, f ω ∂P‖ ≤ √(∫ ω, ‖f ω‖² ∂P)` on a probability space. -/
lemma norm_integral_le_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω → E} (hf : MemLp f 2 P) :
    ‖∫ ω, f ω ∂P‖ ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hfn_int : Integrable (fun ω ↦ ‖f ω‖) P := hf_int.norm
  have hfsq_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let c : ℝ := ∫ ω, ‖f ω‖ ∂P
  have hc0 : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar : 0 ≤ ∫ ω, (‖f ω‖ - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp (ω : Ω) : (‖f ω‖ - c) ^ 2 = ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖ + c ^ 2 := by ring
  simp_rw [hexp] at hvar
  have hsub_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) P :=
    hfsq_int.sub (hfn_int.const_mul (2 * c))
  rw [integral_add hsub_int (integrable_const _),
    integral_sub hfsq_int (hfn_int.const_mul (2 * c)), integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul] at hvar
  have hcs : c ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) :=
    Real.le_sqrt_of_sq_le (by dsimp [c] at hvar ⊢; linarith)
  exact (norm_integral_le_integral_norm f).trans hcs

/-- Isotropic quadratic benchmark potential `(1/2) ‖v‖²` on `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)`,
satisfying `A1`, `A2` (`μ = 1`), `A3-i` (`μ = 1`), `∇U(v) = v`, and `θ* = 0`. -/
def quadHalfPot (dθ dx : ℕ) (v : tPair(dθ, dx)) : ℝ := (1 / 2 : ℝ) * ‖v‖ ^ 2

/-- Definitional formula for `quadHalfPot`. -/
theorem quadHalfPot_def (dθ dx : ℕ) (v : tPair(dθ, dx)) :
    quadHalfPot dθ dx v = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  dsimp only [quadHalfPot]

/-- Smoothness and exact gradient `gradient (quadHalfPot dθ dx) v = v`. -/
lemma contDiff_and_gradient_quadHalfPot (dθ dx : ℕ) :
    ContDiff ℝ 1 (quadHalfPot dθ dx) ∧ ∀ v : tPair(dθ, dx), gradient (quadHalfPot dθ dx) v = v := by
  refine ⟨(contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq ℝ), fun v ↦ ?_⟩
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h; simp [InnerProductSpace.toDual_apply_apply]

/-- `HasPolyLipGrad 1 ℓ (quadHalfPot dθ dx)` for every `ℓ > 0`. -/
theorem hasPolyLipGrad_quadHalfPot (dθ dx : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasPolyLipGrad 1 ℓ (quadHalfPot dθ dx) := by
  obtain ⟨hUc, hg⟩ := contDiff_and_gradient_quadHalfPot dθ dx
  refine ⟨hUc, one_pos, hℓ, fun v v' ↦ ?_⟩
  rw [hg v, hg v', one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (by linarith [Real.rpow_nonneg (norm_nonneg v) ℓ, Real.rpow_nonneg (norm_nonneg v') ℓ])

/-- `HasStrongConvexGrad 1 (quadHalfPot dθ dx)`. -/
theorem hasStrongConvexGrad_quadHalfPot (dθ dx : ℕ) :
    HasStrongConvexGrad 1 (quadHalfPot dθ dx) := by
  obtain ⟨hUc, hg⟩ := contDiff_and_gradient_quadHalfPot dθ dx
  refine ⟨hUc, one_pos, fun v v' ↦ ?_⟩
  rw [hg v, hg v', one_mul, real_inner_self_eq_norm_sq]

/-- `HasCoordDissipativity 1 (quadHalfPot dθ dx)`. -/
theorem hasCoordDissipativity_quadHalfPot (dθ dx : ℕ) :
    HasCoordDissipativity 1 (quadHalfPot dθ dx) := by
  obtain ⟨_, hg⟩ := contDiff_and_gradient_quadHalfPot dθ dx
  refine ⟨one_pos, fun v i ↦ ?_⟩
  rw [hg v, hg 0, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, sub_zero]
  nlinarith [sq_nonneg (v i)]

/-- `marginalMaximizer (quadHalfPot dθ dx) = 0`. -/
theorem marginalMaximizer_quadHalfPot (dθ dx : ℕ) :
    marginalMaximizer (quadHalfPot dθ dx) = 0 := by
  have hsc := (hasStrongConvexGrad_quadHalfPot dθ dx).strongConvexOn
  refine (eq_marginalMaximizer_of_isMaxOn hsc one_pos fun θ _ ↦ ?_).symm
  change marginalLikelihood (quadHalfPot dθ dx) θ ≤ marginalLikelihood (quadHalfPot dθ dx) 0
  rw [marginalLikelihood_def, marginalLikelihood_def]
  refine integral_mono (integrable_exp_neg_tIplaPair hsc one_pos θ)
    (integrable_exp_neg_tIplaPair hsc one_pos 0) fun x ↦
    Real.exp_le_exp.mpr (neg_le_neg ?_)
  rw [quadHalfPot_def, quadHalfPot_def, norm_sq_tIplaPair, norm_sq_tIplaPair, norm_zero,
    zero_pow two_ne_zero, zero_add]
  nlinarith [sq_nonneg ‖θ‖]

/-- Exact mean of `tIPLAu` parameter iterates on `quadHalfPot dθ dx` under deterministic
initialization `s₀`: `∫ θ_n = (1 - lam / N^p)^n • θ₀` and `MemLp θ_n 2 P`. -/
lemma memLp_and_integral_tIplaUIter_quadHalfPot {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam p : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (s₀ : tState(dθ, dx, N)) (k : ℕ) :
    let θ_k : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam p N
      (quadHalfPot dθ dx) (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) s₀ k)
    MemLp θ_k 2 P ∧ ∫ ω, θ_k ω ∂P = (1 - lam / (N : ℝ) ^ p) ^ k • tIplaStateTheta s₀ := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  obtain ⟨_, hg⟩ := contDiff_and_gradient_quadHalfPot dθ dx
  have htame (v : tPair(dθ, dx)) :
      tameUniformGrad 1 lam p N (quadHalfPot dθ dx) v = v := by
    rw [tameUniformGrad_def, hg v, one_smul, sub_self, norm_zero, mul_zero, add_zero, div_one,
      smul_zero, zero_add]
  induction k with
  | zero =>
    refine ⟨(memLp_const (tIplaStateTheta s₀)).ae_eq (.of_forall fun ω ↦ by
      simp [tIplaUIter_zero]), ?_⟩
    simp [tIplaUIter_zero, integral_const, probReal_univ]
  | succ k ih =>
    obtain ⟨ih_mem, ih_int⟩ := ih
    let θk : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam p N
      (quadHalfPot dθ dx) (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) s₀ k)
    let θk1 : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam p N
      (quadHalfPot dθ dx) (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) s₀ (k + 1))
    let inc : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦
      tIplaStateTheta (tIplaBMIncrement (tIplaScaledBM lam B) k ω)
    have hstep (ω : Ω) : θk1 ω = (1 - lam / (N : ℝ) ^ p) • θk ω +
        Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • inc ω := by
      dsimp only [θk1, θk, inc]
      rw [tIplaStateTheta_tIplaUIter_succ]
      simp_rw [htame, tIplaPairTheta_tIplaStatePair, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hpow : (N : ℝ) ^ (p + 1) = (N : ℝ) ^ p * (N : ℝ) := Real.rpow_add_one hN0 p
      have hcoef : lam / (N : ℝ) ^ (p + 1) * (N : ℝ) = lam / (N : ℝ) ^ p := by
        rw [hpow]; field_simp [hN0]
      rw [hcoef, sub_smul, one_smul]
    have ih_mem' : MemLp θk 2 P := ih_mem
    have hinc_mem : MemLp inc 2 P :=
      (memLp_tIplaBMIncrement hW k 2 (by simp)).continuousLinearMap_comp (tIplaStateThetaCLM _ _ _)
    have hinc_int : Integrable inc P := hinc_mem.integrable one_le_two
    have hinc_zero : ∫ ω, inc ω ∂P = 0 :=
      integral_tIplaStateTheta_tIplaBMIncrement_eq_zero hW k
    have htot_mem : MemLp (fun ω ↦ (1 - lam / (N : ℝ) ^ p) • θk ω +
        Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • inc ω) 2 P :=
      (ih_mem'.const_smul (1 - lam / (N : ℝ) ^ p)).add
        (hinc_mem.const_smul (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1))))
    have hθk1_mem : MemLp θk1 2 P := htot_mem.ae_eq (.of_forall fun ω ↦ (hstep ω).symm)
    refine ⟨hθk1_mem, ?_⟩
    change ∫ ω, θk1 ω ∂P = _
    simp_rw [hstep]
    have h1_int : Integrable (fun ω ↦ (1 - lam / (N : ℝ) ^ p) • θk ω) P :=
      (ih_mem'.integrable one_le_two).smul (1 - lam / (N : ℝ) ^ p)
    have h2_int : Integrable (fun ω ↦ Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • inc ω) P :=
      hinc_int.smul (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)))
    rw [integral_add h1_int h2_int, integral_smul, integral_smul, ih_int, hinc_zero, smul_zero,
      add_zero, smul_smul, pow_succ']

/-- Exact mean of `tIPLAc` parameter iterates on `quadHalfPot dθ dx` under deterministic
initialization `s₀`: `∫ θ_n = (1 - lam)^n • θ₀` and `MemLp θ_n 2 P`. -/
lemma memLp_and_integral_tIplaCIter_quadHalfPot {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (s₀ : tState(dθ, dx, N)) (k : ℕ) :
    let θ_k : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam N
      (quadHalfPot dθ dx) (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) s₀ k)
    MemLp θ_k 2 P ∧ ∫ ω, θ_k ω ∂P = (1 - lam) ^ k • tIplaStateTheta s₀ := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  obtain ⟨_, hg⟩ := contDiff_and_gradient_quadHalfPot dθ dx
  have htame (v : tPair(dθ, dx)) : tameCoordGrad 1 lam (quadHalfPot dθ dx) v = v := by
    ext i; rw [tameCoordGrad_apply, hg v, one_mul, sub_self, abs_zero, mul_zero, add_zero,
      zero_div, zero_add]
  induction k with
  | zero =>
    refine ⟨(memLp_const (tIplaStateTheta s₀)).ae_eq (.of_forall fun ω ↦ by
      simp [tIplaCIter_zero]), ?_⟩
    simp [tIplaCIter_zero, integral_const, probReal_univ]
  | succ k ih =>
    obtain ⟨ih_mem, ih_int⟩ := ih
    let θk : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam N
      (quadHalfPot dθ dx) (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) s₀ k)
    let θk1 : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam N
      (quadHalfPot dθ dx) (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) s₀ (k + 1))
    let inc : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦
      tIplaStateTheta (tIplaBMIncrement (tIplaScaledBM lam B) k ω)
    have hstep (ω : Ω) : θk1 ω =
        (1 - lam) • θk ω + Real.sqrt (2 * lam / (N : ℝ)) • inc ω := by
      dsimp only [θk1, θk, inc]
      rw [tIplaStateTheta_tIplaCIter_succ]
      simp_rw [htame, tIplaPairTheta_tIplaStatePair, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [show lam / (N : ℝ) * (N : ℝ) = lam by field_simp [hN0], sub_smul, one_smul]
    have ih_mem' : MemLp θk 2 P := ih_mem
    have hinc_mem : MemLp inc 2 P :=
      (memLp_tIplaBMIncrement hW k 2 (by simp)).continuousLinearMap_comp (tIplaStateThetaCLM _ _ _)
    have hinc_int : Integrable inc P := hinc_mem.integrable one_le_two
    have hinc_zero : ∫ ω, inc ω ∂P = 0 :=
      integral_tIplaStateTheta_tIplaBMIncrement_eq_zero hW k
    have htot_mem : MemLp (fun ω ↦ (1 - lam) • θk ω +
        Real.sqrt (2 * lam / (N : ℝ)) • inc ω) 2 P :=
      (ih_mem'.const_smul (1 - lam)).add (hinc_mem.const_smul (Real.sqrt (2 * lam / (N : ℝ))))
    have hθk1_mem : MemLp θk1 2 P := htot_mem.ae_eq (.of_forall fun ω ↦ (hstep ω).symm)
    refine ⟨hθk1_mem, ?_⟩
    change ∫ ω, θk1 ω ∂P = _
    simp_rw [hstep]
    have h1_int : Integrable (fun ω ↦ (1 - lam) • θk ω) P :=
      (ih_mem'.integrable one_le_two).smul (1 - lam)
    have h2_int : Integrable (fun ω ↦ Real.sqrt (2 * lam / (N : ℝ)) • inc ω) P :=
      hinc_int.smul (Real.sqrt (2 * lam / (N : ℝ)))
    rw [integral_add h1_int h2_int, integral_smul, integral_smul, ih_int, hinc_zero, smul_zero,
      add_zero, smul_smul, pow_succ']

end ComplexityHelpers

/-! ### Part 2: `Corollary 1` (`tIPLAu` Complexity) -/

section CorollaryOne

/-- **Corollary 1 (`tIPLAu`, general `\epsilon`-complexity, repaired per Errata 3 and 6)**:
for any `N >= 9 dθ / (μ ε^2)` (`0 < N`), `lam ∈ (0, N^(2ℓ+1)/(4μ))` with
`lam ≤ ε^2 / (9 C₀^2 (1 + μ ε^2 / 9 + dx)^(2ℓ+2))`, and
`n ≥ (N^(2ℓ+1) / (μ lam)) * log(3 (R₀ + √(dx/μ + ε^2/9)) / ε)`, both `W₂(δ_{θ*}, Law(θ_n^{λ,u}))`
and the `L²` error are bounded by `ε`. -/
theorem cor1_tIPLAu_general_complexity {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L ℓ μ lam ε : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hN : 0 < N) (hε : 0 < ε) (hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)))
    (hlam_bd : lam ≤ ε ^ 2 / (9 * (tIplaUDiscretizationConst
      (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2)))
    {n : ℕ} (hn : ((N : ℝ) ^ (2 * ℓ + 1) / (μ * lam)) *
      Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ)) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)) ≤ ENNReal.ofReal ε ∧
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam
        (tIplaExponent ℓ) N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤ ε := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hμ := hU_sc.2.1
  have hℓ := hU_lip.2.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg (z₀ ω)) (4 * (ℓ + 1))
  let C₀ : ℝ := tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
    (tIplaDissipConst μ U) ℓ L
  have hC_pos : 0 < C₀ := tIplaUDiscretizationConst_pos hμ hb_nn hM_nn
  have ht1 : Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) ≤ ε / 3 := term1_sqrt_le hN hμ hε hN_bd
  have hdθ_N : (dθ : ℝ) / (N : ℝ) ≤ μ * ε ^ 2 / 9 := by
    have h1 := (div_le_iff₀ (by positivity : 0 < μ * ε ^ 2)).mp hN_bd
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num)]; linarith
  have hdim : (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) ≤
      (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (ℓ + 1) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have ht2 : Real.sqrt lam * C₀ * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) ≤ ε / 3 := by
    have hB_pos : 0 < (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (ℓ + 1) := by positivity
    have hr2 : ((1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (ℓ + 1)) ^ 2 =
        (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2) :=
      rpow_two_mul_add_two (by positivity)
    have ht2' := term2_sqrt_le hC_pos hB_pos hε hlam.1.le (hr2 ▸ hlam_bd)
    exact (mul_le_mul_of_nonneg_left hdim (mul_nonneg (Real.sqrt_nonneg _) hC_pos.le)).trans ht2'
  have hdx_le : ((dx : ℝ) * N + dθ) / (μ * (N : ℝ)) ≤ (dx : ℝ) / μ + ε ^ 2 / 9 :=
    term3_dx_div_le hN hμ hε hN_bd
  have hS_mono : Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))) ≤
      Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) :=
    add_le_add le_rfl (Real.sqrt_le_sqrt hdx_le)
  have hrate : 0 < μ * lam / (N : ℝ) ^ (2 * ℓ + 1) :=
    div_pos (mul_pos hμ hlam.1) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hrate_inv : (μ * lam / (N : ℝ) ^ (2 * ℓ + 1))⁻¹ = (N : ℝ) ^ (2 * ℓ + 1) / (μ * lam) :=
    inv_div _ _
  have hdx_ge : (ε / 3) ^ 2 ≤ (dx : ℝ) / μ + ε ^ 2 / 9 := by
    rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity]
  have ht3_base := term3_exp_le hrate hε (Real.sqrt_nonneg _) hdx_ge (hrate_inv ▸ hn)
  have hexp_eq : Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) =
      Real.exp (-(n : ℝ) * (μ * lam / (N : ℝ) ^ (2 * ℓ + 1))) := by congr 1; ring
  have ht3 : Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
      (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) ≤ ε / 3 := by
    rw [hexp_eq]
    exact (mul_le_mul_of_nonneg_left hS_mono (Real.exp_pos _).le).trans ht3_base
  have hsum : Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
        Real.sqrt lam * C₀ * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) +
        Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) ≤ ε := by linarith
  exact ⟨(thm1_tIPLAu_global_error_wasserstein hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB n).trans
      (ENNReal.ofReal_le_ofReal hsum),
    (thm1_tIPLAu_global_error_explicit hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB n).trans hsum⟩

/-- **Corollary 1 (`tIPLAu`, pinned-stepsize complexity, repaired per Errata 3 and 6)**:
at `lam = ε^2 / (9 C₀^2 (1 + μ ε^2 / 9 + dx)^(2ℓ+2))` (whenever `≤ lam₀ < N^(2ℓ+1)/(4μ)`) and
`9 dθ / (μ ε^2) ≤ N ≤ κ * (9 dθ / (μ ε^2))`, recovers the explicit
`(9 / μ)^(2ℓ+2) * (κ dθ)^(2ℓ+1) / ε^(4ℓ+4) * C₀^2 * ... * log(...)` iteration threshold. -/
theorem cor1_tIPLAu_pinned_step_complexity {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L ℓ μ lam₀ ε κ : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hN : 0 < N) (hε : 0 < ε)
    (hN_lo : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ κ * (9 * (dθ : ℝ) / (μ * ε ^ 2)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hlam₀ : lam₀ < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ))
    (hlam_min : ε ^ 2 / (9 * (tIplaUDiscretizationConst
      (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2)) ≤ lam₀)
    {n : ℕ} (hn : (9 / μ) ^ (2 * ℓ + 2) *
      ((κ * (dθ : ℝ)) ^ (2 * ℓ + 1) / ε ^ (4 * ℓ + 4)) *
      (tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ (tIplaDissipConst μ U)
        ℓ L) ^ 2 *
      (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2) *
      Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ)) :
    let lam : ℝ := min lam₀ (ε ^ 2 / (9 * (tIplaUDiscretizationConst
      (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2)))
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)) ≤ ENNReal.ofReal ε ∧
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam
        (tIplaExponent ℓ) N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤ ε := by
  intro lam
  have hμ := hU_sc.2.1
  have hℓ := hU_lip.2.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg (z₀ ω)) (4 * (ℓ + 1))
  let C₀ : ℝ := tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
    (tIplaDissipConst μ U) ℓ L
  have hC_pos : 0 < C₀ := tIplaUDiscretizationConst_pos hμ hb_nn hM_nn
  let D : ℝ := (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hlam_eq : lam = ε ^ 2 / (9 * C₀ ^ 2 * D) := min_eq_right hlam_min
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hlam_mem : lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)) :=
    ⟨hlam_pos, (min_le_left _ _).trans_lt hlam₀⟩
  have hlam_bd : lam ≤ ε ^ 2 / (9 * C₀ ^ 2 * D) := hlam_eq.le
  have hκdθ : 0 < κ * (dθ : ℝ) := by
    have hpos : (0 : ℝ) < κ * (dθ : ℝ) * (9 / (μ * ε ^ 2)) := by
      calc (0 : ℝ) < N := Nat.cast_pos.mpr hN
        _ ≤ κ * (9 * (dθ : ℝ) / (μ * ε ^ 2)) := hN_hi
        _ = κ * (dθ : ℝ) * (9 / (μ * ε ^ 2)) := by ring
    exact pos_of_mul_pos_left hpos (by positivity)
  have hN_pow : (N : ℝ) ^ (2 * ℓ + 1) ≤
      (9 / μ) ^ (2 * ℓ + 1) * (κ * (dθ : ℝ)) ^ (2 * ℓ + 1) / ε ^ (4 * ℓ + 2) := by
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_hi (by linarith : 0 ≤ 2 * ℓ + 1)
    have heq : κ * (9 * (dθ : ℝ) / (μ * ε ^ 2)) =
        (9 / μ) * (κ * (dθ : ℝ)) / ε ^ 2 := by ring
    rw [heq, Real.div_rpow (mul_nonneg (by positivity) hκdθ.le) (by positivity),
      Real.mul_rpow (by positivity) hκdθ.le,
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
      show ((2 : ℕ) : ℝ) * (2 * ℓ + 1) = 4 * ℓ + 2 by push_cast; ring] at hr
    exact hr
  have h9_mul : (9 / μ) ^ (2 * ℓ + 1) * (9 / μ) = (9 / μ) ^ (2 * ℓ + 2) := by
    rw [← Real.rpow_add_one (by positivity : (9 / μ) ≠ 0)]; congr 1; ring
  have hε_mul : ε ^ (4 * ℓ + 2) * ε ^ 2 = ε ^ (4 * ℓ + 4) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; congr 1; push_cast; ring
  have hcoef : (N : ℝ) ^ (2 * ℓ + 1) / (μ * lam) ≤ (9 / μ) ^ (2 * ℓ + 2) *
      ((κ * (dθ : ℝ)) ^ (2 * ℓ + 1) / ε ^ (4 * ℓ + 4)) * C₀ ^ 2 * D := by
    rw [hlam_eq]
    have hdiv : (N : ℝ) ^ (2 * ℓ + 1) / (μ * (ε ^ 2 / (9 * C₀ ^ 2 * D))) =
        (N : ℝ) ^ (2 * ℓ + 1) * ((9 / μ) * C₀ ^ 2 * D / ε ^ 2) := by
      field_simp [hμ.ne', hC_pos.ne', hD_pos.ne', hε.ne']
    rw [hdiv]
    refine (mul_le_mul_of_nonneg_right hN_pow (by positivity)).trans_eq ?_
    calc ((9 / μ) ^ (2 * ℓ + 1) * (κ * (dθ : ℝ)) ^ (2 * ℓ + 1) / ε ^ (4 * ℓ + 2)) *
          ((9 / μ) * C₀ ^ 2 * D / ε ^ 2)
        = ((9 / μ) ^ (2 * ℓ + 1) * (9 / μ)) *
            ((κ * (dθ : ℝ)) ^ (2 * ℓ + 1) / (ε ^ (4 * ℓ + 2) * ε ^ 2)) * C₀ ^ 2 * D := by ring
      _ = (9 / μ) ^ (2 * ℓ + 2) *
            ((κ * (dθ : ℝ)) ^ (2 * ℓ + 1) / ε ^ (4 * ℓ + 4)) * C₀ ^ 2 * D := by
          rw [h9_mul, hε_mul]
  have hlog_nn : 0 ≤ Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
      Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) := by
    refine Real.log_nonneg ((one_le_div hε).mpr ?_)
    have hsq : ε / 3 ≤ Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) :=
      Real.le_sqrt_of_sq_le (by rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity])
    linarith [Real.sqrt_nonneg (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P)]
  exact cor1_tIPLAu_general_complexity hU_lip hU_sc hN hε hN_lo hz₀_fin hz₀_meas hB hzB
    hlam_mem hlam_bd ((mul_le_mul_of_nonneg_right hcoef hlog_nn).trans hn)

/-- **Corollary 1 (`tIPLAu`, asymptotic complexity)**: for any initial family satisfying `A4`
uniformly in `N` (`∫ ‖z₀^N‖^{4(ℓ+1)} ≤ M₀`), for all `ε ∈ (0, 1 / 2]` there exist `N = Θ(ε ^ (-2))`,
`lam = Θ(ε ^ 2)`, and `n ≤ C_n * ε ^ (-4 * (ℓ + 1)) * log (1 / ε)` achieving `W₂ ≤ ε` and
`L² ≤ ε`. -/
theorem cor1_tIPLAu_asymptotic_complexity {dθ dx : ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {L ℓ μ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hM₀ : 0 ≤ M₀)
    {z₀ : ∀ N, Ω N → tState(dθ, dx, N)} {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)}
    (hz₀ : ∀ N, HasFiniteInitialMoment ℓ (P N) (z₀ N))
    (hz₀_bd : ∀ N, ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) ≤ M₀)
    (hz₀_meas : ∀ N, Measurable (z₀ N))
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N))
    (hzB : ∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-4 * (ℓ + 1)) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam
          (tIplaExponent ℓ) N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  have hμ := hU_sc.2.1
  have hℓ := hU_lip.2.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let Cmax : ℝ := tIplaUDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hCmax : 0 < Cmax := tIplaUDiscretizationConst_pos hμ hb_nn hM₀
  let Dmax : ℝ := (1 + μ / 36 + (dx : ℝ)) ^ (2 * ℓ + 2)
  have hDmax : 0 < Dmax := by dsimp [Dmax]; positivity
  let C_lam : ℝ := (9 * Cmax ^ 2 * Dmax)⁻¹
  have hClam : 0 < C_lam := by dsimp [C_lam]; positivity
  let c_lam : ℝ := min (1 / (2 * μ)) C_lam
  have hclam : 0 < c_lam := lt_min (by positivity) hClam
  let c_N : ℝ := 1
  let C_N : ℝ := 9 * (dθ : ℝ) / μ + 2
  have hcN : 0 < c_N := by norm_num
  have hCN : c_N ≤ C_N := by dsimp [c_N, C_N]; linarith [show 0 ≤ 9 * (dθ : ℝ) / μ by positivity]
  let B₀ : ℝ := max 1 (3 * (Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ +
    Real.sqrt ((dx : ℝ) / μ + 1 / 36)))
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  have hlogB₀ : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀
  let C_A : ℝ := C_N ^ (2 * ℓ + 1) / (μ * c_lam)
  have hCA : 0 ≤ C_A := by positivity
  let C_n : ℝ := C_A * (Real.log B₀ / Real.log 2 + 1) + (Real.log 2)⁻¹
  have hCn : 0 < C_n := add_pos_of_nonneg_of_pos
    (mul_nonneg hCA (by positivity)) (inv_pos.mpr (Real.log_pos one_lt_two))
  refine ⟨c_N, C_N, c_lam, C_lam, C_n, hcN, hCN, hclam, min_le_right _ _, hCn,
    fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hε_neg2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le, Real.rpow_natCast]
  have hε_sq_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h4_le_neg2 : (4 : ℝ) ≤ ε ^ (-2 : ℝ) := by
    rw [hε_neg2, le_inv_comm₀ (by norm_num) (sq_pos_of_pos hε0)]; linarith
  let N : ℕ := Nat.ceil ((9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ))
  have hX_N : (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hcN_le : c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) := by
    dsimp [c_N]
    have hmul : 1 * ε ^ (-2 : ℝ) ≤ (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 9 * (dθ : ℝ) / μ by positivity])
        (by positivity)
    exact hmul.trans hX_N
  have hN : 0 < N := by
    rw [← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (by dsimp [c_N] at hcN_le; linarith) hcN_le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ) := by
    have h1 : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) := by
      rw [hε_neg2, add_mul, one_mul, show 9 * (dθ : ℝ) / μ * (ε ^ 2)⁻¹ =
        9 * (dθ : ℝ) / (μ * ε ^ 2) by ring]
      exact le_add_of_nonneg_right (by positivity)
    exact h1.trans hX_N
  have hCN_le : (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) := by
    have hceil : (N : ℝ) ≤ (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by linarith
    dsimp [C_N]; linarith
  let lam : ℝ := min ((N : ℝ) ^ (2 * ℓ + 1) / (8 * μ)) (C_lam * ε ^ 2)
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_lt : lam < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ) :=
    (min_le_left _ _).trans_lt (by
      have : 0 < (N : ℝ) ^ (2 * ℓ + 1) / μ := by positivity
      linarith [show (N : ℝ) ^ (2 * ℓ + 1) / (8 * μ) = ((N : ℝ) ^ (2 * ℓ + 1) / μ) / 8 by ring,
        show (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ) = ((N : ℝ) ^ (2 * ℓ + 1) / μ) / 4 by ring])
  have hlam_ge : c_lam * ε ^ (2 : ℝ) ≤ lam := by
    rw [Real.rpow_two]
    refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ℓ + 1) := Real.one_le_rpow hN1 (by linarith)
    calc c_lam * ε ^ 2 ≤ (1 / (2 * μ)) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ (1 / (2 * μ)) * (1 / 4) := mul_le_mul_of_nonneg_left hε_sq_le (by positivity)
      _ = 1 / (8 * μ) := by ring
      _ ≤ (N : ℝ) ^ (2 * ℓ + 1) / (8 * μ) := by gcongr
  have hlam_le : lam ≤ C_lam * ε ^ (2 : ℝ) := by rw [Real.rpow_two]; exact min_le_right _ _
  have : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  have hfin := hz₀ N
  have hM₀_le : ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) ≤ M₀ := hz₀_bd N
  have hC₀_le : tIplaUDiscretizationConst (∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N)) μ
      (tIplaDissipConst μ U) ℓ L ≤ Cmax := tIplaUDiscretizationConst_mono hμ hM₀_le
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hC₀_pos : 0 < tIplaUDiscretizationConst (∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N)) μ
      (tIplaDissipConst μ U) ℓ L := tIplaUDiscretizationConst_pos hμ hb_nn hM_nn
  have hD_le : (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2) ≤ Dmax :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have hlam_bd : lam ≤ ε ^ 2 / (9 * (tIplaUDiscretizationConst
      (∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N)) μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2)) := by
    refine (min_le_right _ _).trans ?_
    dsimp [C_lam]; rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  let R₀ : ℝ := Real.sqrt (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))
  let X : ℝ := ((N : ℝ) ^ (2 * ℓ + 1) / (μ * lam)) *
    Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε)
  let n : ℕ := Nat.ceil X
  have hn_ge : X ≤ (n : ℝ) := Nat.le_ceil X
  have hR₀_bd : R₀ ≤ Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ :=
    r0_le_of_finiteInitialMoment U hN hℓ hfin hM₀_le
  have hdx_bd : Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) ≤ Real.sqrt ((dx : ℝ) / μ + 1 / 36) :=
    Real.sqrt_le_sqrt (by linarith)
  have harg_le : 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε ≤ B₀ / ε := by
    refine div_le_div_of_nonneg_right ?_ hε0.le
    exact (mul_le_mul_of_nonneg_left (add_le_add hR₀_bd hdx_bd) (by norm_num)).trans
      (le_max_right _ _)
  have harg_ge1 : 1 ≤ 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε := by
    refine (one_le_div hε0).mpr ?_
    have := Real.le_sqrt_of_sq_le (show (ε / 3) ^ 2 ≤ (dx : ℝ) / μ + ε ^ 2 / 9 by
      rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity])
    linarith [Real.sqrt_nonneg (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))]
  have hlog_le : Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤
      Real.log (B₀ / ε) := Real.log_le_log (by linarith) harg_le
  have hN_pow_bd : (N : ℝ) ^ (2 * ℓ + 1) ≤ C_N ^ (2 * ℓ + 1) * ε ^ (-4 * ℓ - 2) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg N) hCN_le (by linarith : 0 ≤ 2 * ℓ + 1)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε0.le,
      show (-2 : ℝ) * (2 * ℓ + 1) = -4 * ℓ - 2 by ring] at h1
    exact h1
  have hrate_bd : (N : ℝ) ^ (2 * ℓ + 1) / (μ * lam) ≤ C_A * ε ^ (-4 * (ℓ + 1)) := by
    have hden : μ * (c_lam * ε ^ 2) ≤ μ * lam := by
      have := hlam_ge; rw [Real.rpow_two] at this; gcongr
    have h1 : (N : ℝ) ^ (2 * ℓ + 1) / (μ * lam) ≤
        (C_N ^ (2 * ℓ + 1) * ε ^ (-4 * ℓ - 2)) / (μ * (c_lam * ε ^ 2)) :=
      div_le_div₀ (by positivity) hN_pow_bd (by positivity) hden
    refine h1.trans_eq ?_
    rw [show (C_N ^ (2 * ℓ + 1) * ε ^ (-4 * ℓ - 2)) / (μ * (c_lam * ε ^ 2)) =
        C_A * (ε ^ (-4 * ℓ - 2) / ε ^ (2 : ℝ)) by dsimp [C_A]; norm_cast; ring,
      ← Real.rpow_sub hε0, show (-4 * ℓ - 2) - 2 = -4 * (ℓ + 1) by ring]
  have hX_bd : X ≤ C_A * ε ^ (-4 * (ℓ + 1)) * Real.log (B₀ / ε) :=
    mul_le_mul hrate_bd hlog_le (Real.log_nonneg harg_ge1) (by positivity)
  have hn_asym : (n : ℝ) ≤ C_n * ε ^ (-4 * (ℓ + 1)) * Real.log (1 / ε) := by
    have h4 : 0 < 4 * (ℓ + 1) := by linarith
    simpa only [neg_mul] using nat_ceil_asymptotic h4 hCA hB₀ hε0 hε1
      (by simpa only [neg_mul] using hX_bd)
  have hcor := cor1_tIPLAu_general_complexity hU_lip hU_sc hN hε0 hN_bd hfin (hz₀_meas N) (hB N)
    (hzB N) ⟨hlam_pos, hlam_lt⟩ hlam_bd hn_ge
  exact ⟨N, hN, lam, n, ⟨hlam_pos, hlam_lt⟩, hcN_le, hCN_le, hlam_ge, hlam_le, hn_asym, hcor.1,
    hcor.2⟩

/-- **Corollary 1 (`tIPLAu`, `(dθ, dx)`-uniform dimensional complexity, repaired)**:
for fixed `(L, ℓ, μ, M₀, b₀, ε)` with `0 < L, 0 < ℓ, 0 < μ, 0 ≤ M₀, 0 ≤ b₀, 0 < ε`, there exist
dimension-independent constants `c_N, C_N, c_lam, C_lam, C_n > 0` such that for EVERY `dθ > 0`,
`dx : ℕ`, potential `U` with `A1(L, ℓ)`, `A2(μ)`, `tIplaDissipConst μ U ≤ b₀`, and initial data
with `∫ ‖z₀^N‖^{4(ℓ+1)} ≤ M₀`, one achieves `W₂ ≤ ε` and `L² ≤ ε` with `N = Θ(dθ)`,
`lam = Θ((1 + dx)^(-(2ℓ+2)))`, and
`n ≤ C_n * dθ^(2ℓ+1) * (1 + dx)^(2ℓ+2) * log(2 + √dx)`. -/
theorem cor1_tIPLAu_dimension_complexity {L ℓ μ M₀ b₀ ε : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hM₀ : 0 ≤ M₀) (hb₀ : 0 ≤ b₀) (hε : 0 < ε) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ {dθ dx : ℕ}, 0 < dθ → ∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
        {P : ∀ N, Measure (Ω N)} {U : tPair(dθ, dx) → ℝ},
        HasPolyLipGrad L ℓ U → HasStrongConvexGrad μ U → tIplaDissipConst μ U ≤ b₀ →
        ∀ {z₀ : ∀ N, Ω N → tState(dθ, dx, N)} {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)},
        (∀ N, HasFiniteInitialMoment ℓ (P N) (z₀ N)) →
        (∀ N, ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) ≤ M₀) →
        (∀ N, Measurable (z₀ N)) →
        (∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) →
        (∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) →
        ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
          lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)) ∧
          c_N * (dθ : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * (dθ : ℝ) ∧
          c_lam * (1 + (dx : ℝ)) ^ (-(2 * ℓ + 2)) ≤ lam ∧
          lam ≤ C_lam * (1 + (dx : ℝ)) ^ (-(2 * ℓ + 2)) ∧
          (n : ℝ) ≤ C_n * (dθ : ℝ) ^ (2 * ℓ + 1) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2) *
            Real.log (2 + Real.sqrt (dx : ℝ)) ∧
          TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
            ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
              (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
          Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam
            (tIplaExponent ℓ) N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  let c_N : ℝ := 9 / (μ * ε ^ 2)
  let C_N : ℝ := 9 / (μ * ε ^ 2) + 1
  have hcN : 0 < c_N := by dsimp [c_N]; positivity
  have hCN : c_N ≤ C_N := by dsimp [c_N, C_N]; linarith
  let m_N : ℝ := max 1 c_N
  have hmN1 : 1 ≤ m_N := le_max_left _ _
  let Cmax : ℝ := tIplaUDiscretizationConst M₀ μ b₀ ℓ L
  have hCmax : 0 < Cmax := tIplaUDiscretizationConst_pos hμ hb₀ hM₀
  let C_lam : ℝ := min (m_N ^ (2 * ℓ + 1) / (8 * μ))
    (ε ^ 2 / (9 * Cmax ^ 2 * (1 + μ * ε ^ 2 / 9) ^ (2 * ℓ + 2)))
  have hClam : 0 < C_lam := lt_min (by positivity) (by positivity)
  let c_lam : ℝ := C_lam
  let K_R : ℝ := Real.sqrt (1 + M₀) + Real.sqrt (2 * b₀ / μ)
  have hKR0 : 0 ≤ K_R := by dsimp [K_R]; positivity
  let C_log : ℝ := max 1 (3 * (K_R + ε / 3 + 1 / Real.sqrt μ) / ε)
  have hClog1 : 1 ≤ C_log := le_max_left _ _
  let K_log : ℝ := Real.log C_log / Real.log 2 + 1
  have hKlog0 : 0 ≤ K_log := add_nonneg
    (div_nonneg (Real.log_nonneg hClog1) (Real.log_pos one_lt_two).le) zero_le_one
  let C_A : ℝ := C_N ^ (2 * ℓ + 1) / (μ * c_lam)
  have hCA : 0 ≤ C_A := by positivity
  let C_n : ℝ := C_A * K_log + (Real.log 2)⁻¹
  have hCn : 0 < C_n :=
    add_pos_of_nonneg_of_pos (mul_nonneg hCA hKlog0) (inv_pos.mpr (Real.log_pos one_lt_two))
  refine ⟨c_N, C_N, c_lam, C_lam, C_n, hcN, hCN, hClam, le_rfl, hCn,
    fun {dθ dx} hdθ {Ω} _ {P} {U} hU_lip hU_sc hbU {z₀ B} hz₀ hz₀_bd hz₀_meas hB hzB ↦ ?_⟩
  have hdθ1 : (1 : ℝ) ≤ (dθ : ℝ) := Nat.one_le_cast.mpr hdθ
  let N : ℕ := Nat.ceil (c_N * (dθ : ℝ))
  have hcN_le : c_N * (dθ : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ) :=
    hcN_le.trans_eq' (by dsimp [c_N]; ring)
  have hN : 0 < N := by
    rw [← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (mul_pos hcN (by linarith)) hcN_le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hCN_le : (N : ℝ) ≤ C_N * (dθ : ℝ) := by
    have hceil : (N : ℝ) ≤ c_N * (dθ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    dsimp [C_N, c_N]; linarith
  have hmN_le : m_N ≤ (N : ℝ) := max_le hN1 ((le_mul_of_one_le_right hcN.le hdθ1).trans hcN_le)
  let Wdx : ℝ := (1 + (dx : ℝ)) ^ (-(2 * ℓ + 2))
  have hdx1 : 1 ≤ 1 + (dx : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg dx)
  have hWdx_pos : 0 < Wdx := by dsimp [Wdx]; positivity
  have hWdx_le1 : Wdx ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdx1 (by linarith)
  let lam : ℝ := C_lam * Wdx
  have hlam_pos : 0 < lam := mul_pos hClam hWdx_pos
  have hlam_lt : lam < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ) := by
    have hpow_le : m_N ^ (2 * ℓ + 1) ≤ (N : ℝ) ^ (2 * ℓ + 1) :=
      Real.rpow_le_rpow (by linarith) hmN_le (by linarith)
    calc lam = C_lam * Wdx := rfl
      _ ≤ (m_N ^ (2 * ℓ + 1) / (8 * μ)) * 1 :=
          mul_le_mul (min_le_left _ _) hWdx_le1 hWdx_pos.le (by positivity)
      _ ≤ (N : ℝ) ^ (2 * ℓ + 1) / (8 * μ) := by
          linarith [div_le_div_of_nonneg_right hpow_le (by positivity : 0 ≤ 8 * μ)]
      _ < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ) := by
          have : 0 < (N : ℝ) ^ (2 * ℓ + 1) / μ := by positivity
          linarith [show (N : ℝ) ^ (2 * ℓ + 1) / (8 * μ) = ((N : ℝ) ^ (2 * ℓ + 1) / μ) / 8 by ring,
            show (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ) = ((N : ℝ) ^ (2 * ℓ + 1) / μ) / 4 by ring]
  have : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM₀_le : ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) ≤ M₀ := hz₀_bd N
  let C₀ : ℝ := tIplaUDiscretizationConst (∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N)) μ
    (tIplaDissipConst μ U) ℓ L
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hC₀_pos : 0 < C₀ := tIplaUDiscretizationConst_pos hμ hb_nn hM_nn
  have hC₀_le : C₀ ≤ Cmax :=
    (tIplaUDiscretizationConst_mono hμ hM₀_le).trans
      (tIplaUDiscretizationConst_mono_b hμ hb_nn hbU hℓ.le hL.le hM₀)
  have hD_le : (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2) ≤
      (1 + μ * ε ^ 2 / 9) ^ (2 * ℓ + 2) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    nlinarith [show 0 ≤ (μ * ε ^ 2 / 9) * (dx : ℝ) by positivity]
  have hlam_bd : lam ≤ ε ^ 2 / (9 * C₀ ^ 2 * (1 + μ * ε ^ 2 / 9 + (dx : ℝ)) ^ (2 * ℓ + 2)) := by
    have hmul : lam ≤ (ε ^ 2 / (9 * Cmax ^ 2 * (1 + μ * ε ^ 2 / 9) ^ (2 * ℓ + 2))) * Wdx :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hWdx_pos.le
    have hWdx_inv : Wdx = ((1 + (dx : ℝ)) ^ (2 * ℓ + 2))⁻¹ := by
      dsimp [Wdx]; rw [Real.rpow_neg (by positivity)]
    have heq : (ε ^ 2 / (9 * Cmax ^ 2 * (1 + μ * ε ^ 2 / 9) ^ (2 * ℓ + 2))) * Wdx =
        ε ^ 2 / (9 * Cmax ^ 2 * ((1 + μ * ε ^ 2 / 9) ^ (2 * ℓ + 2) *
          (1 + (dx : ℝ)) ^ (2 * ℓ + 2))) := by
      rw [hWdx_inv]; ring
    rw [heq] at hmul
    exact hmul.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr))
  let R₀ : ℝ := Real.sqrt (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))
  let X : ℝ := ((N : ℝ) ^ (2 * ℓ + 1) / (μ * lam)) *
    Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε)
  let n : ℕ := Nat.ceil X
  have hn_ge : X ≤ (n : ℝ) := Nat.le_ceil X
  have hR₀_le_jm : R₀ ≤ Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ :=
    r0_le_of_finiteInitialMoment U hN hℓ (hz₀ N) hM₀_le
  have hjm_le : ‖jointMinimizer U‖ ≤ Real.sqrt (2 * b₀ / μ) :=
    (norm_jointMinimizer_le_of_hasStrongConvexGrad hU_sc).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hμ.le))
  have hR₀_KR : R₀ ≤ K_R := hR₀_le_jm.trans (add_le_add le_rfl hjm_le)
  have hlog_bd := log_three_add_sqrt_le dx (Real.sqrt_nonneg _) hR₀_KR hμ hε
  have hN_pow_bd : (N : ℝ) ^ (2 * ℓ + 1) ≤ C_N ^ (2 * ℓ + 1) * (dθ : ℝ) ^ (2 * ℓ + 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hCN_le (by linarith)
  have hWdx_pos' : (1 + (dx : ℝ)) ^ (2 * ℓ + 2) = Wdx⁻¹ := by
    dsimp [Wdx]; rw [Real.rpow_neg (by positivity), inv_inv]
  have hrate_bd : (N : ℝ) ^ (2 * ℓ + 1) / (μ * lam) ≤
      C_A * ((dθ : ℝ) ^ (2 * ℓ + 1) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2)) := by
    calc (N : ℝ) ^ (2 * ℓ + 1) / (μ * lam)
        ≤ (C_N ^ (2 * ℓ + 1) * (dθ : ℝ) ^ (2 * ℓ + 1)) / (μ * (c_lam * Wdx)) :=
          div_le_div_of_nonneg_right hN_pow_bd (by positivity)
      _ = C_A * ((dθ : ℝ) ^ (2 * ℓ + 1) * Wdx⁻¹) := by dsimp [C_A, c_lam]; ring
      _ = C_A * ((dθ : ℝ) ^ (2 * ℓ + 1) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2)) := by rw [hWdx_pos']
  have hDpoly1 : 1 ≤ (dθ : ℝ) ^ (2 * ℓ + 1) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hdθ1 (by linarith))
      (Real.one_le_rpow hdx1 (by linarith))
  have hX_bd : X ≤ C_A * ((dθ : ℝ) ^ (2 * ℓ + 1) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2)) *
      (K_log * Real.log (2 + Real.sqrt (dx : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) := by
      refine Real.log_nonneg ((one_le_div hε).mpr ?_)
      have hsq : ε / 3 ≤ Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) :=
        Real.le_sqrt_of_sq_le
          (by rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity])
      linarith [Real.sqrt_nonneg (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))]
    exact mul_le_mul hrate_bd hlog_bd hlog_nn (by positivity)
  have hn_dim : (n : ℝ) ≤ C_n * (dθ : ℝ) ^ (2 * ℓ + 1) * (1 + (dx : ℝ)) ^ (2 * ℓ + 2) *
      Real.log (2 + Real.sqrt (dx : ℝ)) := by
    have h2 : 2 ≤ 2 + Real.sqrt (dx : ℝ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact (nat_ceil_dim_asymptotic hCA hKlog0 hDpoly1 h2 hX_bd).trans_eq (by dsimp [C_n]; ring)
  have hcor := cor1_tIPLAu_general_complexity hU_lip hU_sc hN hε hN_bd (hz₀ N) (hz₀_meas N)
    (hB N) (hzB N) ⟨hlam_pos, hlam_lt⟩ hlam_bd hn_ge
  exact ⟨N, hN, lam, n, ⟨hlam_pos, hlam_lt⟩, hcN_le, hCN_le, le_rfl, le_rfl, hn_dim,
    hcor.1, hcor.2⟩

/-- **Dimensional counterexample 1 (`Corollary 1`, negative-logarithm failure)**:
for `higherOrderToyPot (dθ := 2) (dx := 1) 1` (`L = 48, ℓ = 2, μ = 2`) with deterministic
initialization `θ₀ = (1, 1)`, `x₀ = 0`, and `ε = 1 / 2`, the printed `(dθ, dx)` iteration bound
`n ≤ C_n * (dθ * dx)^(2ℓ+1) * log((dx)^(1/2) / (dθ)^(ℓ+1/2))` forces `n = 0` because
`log(1 / 2^(5/2)) < 0`, yielding `W₂(δ_{θ*}, Law(θ_n^{λ,u})) = √2 > 1 / 2`. -/
theorem erratum_cor1_dim_log_negative_false :
    let U := higherOrderToyPot (dθ := 2) (dx := 1) 1
    HasPolyLipGrad 48 2 U ∧ HasStrongConvexGrad 2 U ∧ tIplaDissipConst 2 U = 0 ∧
    ∀ {N : ℕ}, 0 < N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ → Ω → tState(2, 1, N)),
      IsStandardBrownianVec (tIplaVecToFinBM B) P →
      let z₀ : Ω → tState(2, 1, N) := fun _ ↦ tIplaRescale N
        (tIplaState (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 0)
      HasFiniteInitialMoment 2 P z₀ ∧
      ∫ ω, ‖z₀ ω‖ ^ (4 * ((2 : ℝ) + 1)) ∂P ≤ 64 ∧
      ∀ (C_n : ℝ), 0 < C_n → ∀ (lam : ℝ) (n : ℕ),
        (n : ℝ) ≤ C_n * ((2 : ℝ) * (1 : ℝ)) ^ (2 * (2 : ℝ) + 1) *
          Real.log ((1 : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1 / 2)) →
        ENNReal.ofReal (1 / 2) < TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          (P.map fun ω ↦ tIplaStateTheta (tIplaUIter 2 lam (tIplaExponent 2) N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
            (tIplaUnrescale N (z₀ ω)) n)) := by
  intro U
  have hU_lip : HasPolyLipGrad 48 2 U := by
    have h := hasPolyLipGrad_higherOrderToyPot (dθ := 2) (dx := 1) (m := 1) le_rfl
    refine ⟨h.1, by norm_num, by norm_num, fun v v' ↦ ?_⟩
    have hv := h.2.2.2 v v'
    rw [show (3 * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * 1) : ℝ) = 48 by norm_num,
      show (4 * ((1 : ℕ) : ℝ) - 2 : ℝ) = 2 by norm_num] at hv
    exact hv
  have hU_sc := hasStrongConvexGrad_higherOrderToyPot (dθ := 2) (dx := 1) 1
  have hb0 : tIplaDissipConst 2 U = 0 := by
    rw [tIplaDissipConst_def, gradient_higherOrderToyPot_zero, norm_zero]; norm_num
  refine ⟨hU_lip, hU_sc, hb0, fun {N} hN Ω _ P _ B _ ↦ ?_⟩
  intro z₀
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let s₀ : tState(2, 1, N) := tIplaState θ₀ 0
  have hθ₀_sq : ‖θ₀‖ ^ 2 = 2 := by simp [θ₀, EuclideanSpace.real_norm_sq_eq]
  have hs₀_sq : ∀ ω : Ω, ‖z₀ ω‖ ^ 2 = 2 := fun ω ↦ by
    dsimp [z₀]; rw [norm_sq_tIplaRescale_eq_mean_pair hN]
    have hp (i : Fin N) : ‖tIplaStatePair s₀ i‖ ^ 2 = 2 := by
      rw [tIplaStatePair_def, norm_sq_tIplaPair]; simp [s₀, hθ₀_sq]
    change (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStatePair s₀ i‖ ^ 2 = 2
    simp_rw [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.mpr hN).ne']
  have hz₀_pow : ∀ ω : Ω, ‖z₀ ω‖ ^ (4 * ((2 : ℝ) + 1)) = 64 := fun ω ↦ by
    have hr := congrArg (fun t : ℝ ↦ t ^ (6 : ℕ)) (hs₀_sq ω)
    have hl : (‖z₀ ω‖ ^ 2) ^ (6 : ℕ) = ‖z₀ ω‖ ^ (4 * ((2 : ℝ) + 1)) := by
      rw [← pow_mul, ← Real.rpow_natCast]; congr 1; norm_num
    rw [hl] at hr; exact hr.trans (by norm_num)
  refine ⟨⟨aestronglyMeasurable_const, by simp_rw [hz₀_pow]; exact integrable_const _⟩,
    by simp_rw [hz₀_pow]; simp [integral_const, probReal_univ], fun C_n hCn lam n hn ↦ ?_⟩
  have harg_lt : (1 : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1 / 2) < 1 := by
    rw [Real.one_rpow, div_lt_one (by positivity)]
    exact Real.one_lt_rpow one_lt_two (by norm_num)
  have hlog_neg : Real.log ((1 : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1 / 2)) < 0 :=
    Real.log_neg (by positivity) harg_lt
  have hrhs_le : C_n * ((2 : ℝ) * 1) ^ (2 * (2 : ℝ) + 1) *
      Real.log ((1 : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1 / 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCn.le (by positivity)) hlog_neg.le
  have hn0 : n = 0 := Nat.cast_nonpos.mp (hn.trans hrhs_le)
  subst hn0
  have hmap_const : (P.map fun ω ↦ tIplaStateTheta (tIplaUIter 2 lam (tIplaExponent 2) N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
      (tIplaUnrescale N (z₀ ω)) 0)) = P.map (fun _ : Ω ↦ θ₀) := by
    have hf : (fun ω ↦ tIplaStateTheta (tIplaUIter 2 lam (tIplaExponent 2) N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) 0)) = fun _ : Ω ↦ θ₀ := by
      ext ω i; simp [z₀, tIplaUIter_zero, tIplaUnrescale_tIplaRescale hN, θ₀]
    rw [hf]
  rw [hmap_const, marginalMaximizer_higherOrderToyPot (m := 1) le_rfl,
    wassersteinEDist_dirac_map_eq_sqrt_integral_sq 0 measurable_const (integrable_const _)]
  simp only [zero_sub, norm_neg, integral_const, smul_eq_mul, probReal_univ, one_mul, hθ₀_sq]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))).mpr
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

/-- **Dimensional counterexample 2 (`Corollary 1`, missing `dx` factor)**:
even after replacing the negative logarithm by `log(2 + dx)`, the printed polynomial factor
`(dθ * dx)^(2ℓ+1)` at `tIPLA_arxiv.tex:325` fails as `dx → ∞` under `lam ≤ C_lam * dx^(-(2ℓ+2))`:
on `quadHalfPot 1 dx` (`L = 1, ℓ = 2, μ = 1, b = 0, θ₀ = 4, x₀ = 0, ε = 1`), any uniform-in-`dx`
constants `(C_lam, C_n)` force `n * lam / N^5 → 0`, keeping `W₂(δ_0, Law(θ_n^{λ,u})) ≥ 2 > 1`. -/
theorem erratum_cor1_dim_missing_dx_false :
    (∀ dx : ℕ, HasPolyLipGrad 1 2 (quadHalfPot 1 dx) ∧
      HasStrongConvexGrad 1 (quadHalfPot 1 dx) ∧ tIplaDissipConst 1 (quadHalfPot 1 dx) = 0) ∧
    ¬ ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ 0 < C_N ∧ 0 < c_lam ∧ 0 < C_lam ∧ 0 < C_n ∧
      ∀ dx : ℕ, 1 ≤ dx → ∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) (B : ∀ N, ℝ → Ω N → tState(1, dx, N)),
        (∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) →
        let z₀ : ∀ N, Ω N → tState(1, dx, N) := fun N _ ↦ tIplaRescale N
          (tIplaState (WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ)) 0)
        ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
          lam ∈ Ioo 0 ((N : ℝ) ^ (2 * (2 : ℝ) + 1) / (4 * 1)) ∧
          c_N * (1 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * (1 : ℝ) ∧
          c_lam * (dx : ℝ) ^ (-(2 * (2 : ℝ) + 2)) ≤ lam ∧
          lam ≤ C_lam * (dx : ℝ) ^ (-(2 * (2 : ℝ) + 2)) ∧
          (n : ℝ) ≤ C_n * ((1 : ℝ) * (dx : ℝ)) ^ (2 * (2 : ℝ) + 1) * Real.log (2 + (dx : ℝ)) ∧
          TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer (quadHalfPot 1 dx)))
            ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam (tIplaExponent 2) N
              (quadHalfPot 1 dx) (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
              (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal 1 := by
  refine ⟨fun dx ↦ ⟨hasPolyLipGrad_quadHalfPot 1 dx (by norm_num),
    hasStrongConvexGrad_quadHalfPot 1 dx, ?_⟩, ?_⟩
  · rw [tIplaDissipConst_def, (contDiff_and_gradient_quadHalfPot 1 dx).2 0, norm_zero]; norm_num
  rintro ⟨c_N, C_N, c_lam, C_lam, C_n, _, _, _, hClam, hCn, hbound⟩
  let m : ℕ := Nat.ceil (8 * C_n * C_lam) + 2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by dsimp [m]; exact_mod_cast (by omega : 2 ≤ Nat.ceil _ + 2)
  have hm8 : 8 * C_n * C_lam ≤ (m : ℝ) := by
    have hc : 8 * C_n * C_lam ≤ (Nat.ceil (8 * C_n * C_lam) : ℝ) := Nat.le_ceil _
    have hm_ge : (Nat.ceil (8 * C_n * C_lam) : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact hc.trans hm_ge
  let dx : ℕ := m ^ 2
  have hdx1 : 1 ≤ dx := by dsimp [dx]; nlinarith [show 2 ≤ m by dsimp [m]; omega]
  let Ω (N : ℕ) : Type := Classical.choose (exists_isStandardBrownianVec (1 + N * dx))
  have hS (N : ℕ) := Classical.choose_spec (exists_isStandardBrownianVec (1 + N * dx))
  let hΩ (N : ℕ) : MeasurableSpace (Ω N) := Classical.choose (hS N)
  let P (N : ℕ) : Measure (Ω N) := Classical.choose (Classical.choose_spec (hS N))
  let W (N : ℕ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (hS N)))
  have hW (N : ℕ) : IsStandardBrownianVec (W N) (P N) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hS N)))
  let B (N : ℕ) : ℝ → Ω N → tState(1, dx, N) := tIplaFinToVecBM (W N)
  have hB (N : ℕ) : IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N) := by
    have heq : tIplaVecToFinBM (B N) = W N := funext fun t ↦ funext fun ω ↦
      tIplaVecToFinBM_tIplaFinToVecBM (W N) t ω
    exact heq ▸ hW N
  obtain ⟨N, hN, lam, n, hlam, _, _, _, hlam_ub, hn_ub, hw2⟩ := hbound dx hdx1 Ω P B hB
  have : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  have hdx_eq : (dx : ℝ) = (m : ℝ) ^ 2 := by dsimp [dx]; push_cast; ring
  have hdx_pos : (0 : ℝ) < (dx : ℝ) := Nat.cast_pos.mpr hdx1
  have h2dx : 2 + (dx : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by rw [hdx_eq]; nlinarith
  have hsqrt_le : Real.sqrt (2 + (dx : ℝ)) ≤ 2 * (m : ℝ) :=
    (Real.sqrt_le_sqrt h2dx).trans_eq (Real.sqrt_sq (by linarith))
  have hlog_le_4m : Real.log (2 + (dx : ℝ)) ≤ 4 * (m : ℝ) := by
    have hs_pos : 0 < Real.sqrt (2 + (dx : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hsq : 2 + (dx : ℝ) = (Real.sqrt (2 + (dx : ℝ))) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    calc Real.log (2 + (dx : ℝ)) = Real.log ((Real.sqrt (2 + (dx : ℝ))) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (Real.sqrt (2 + (dx : ℝ))) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt (2 + (dx : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) zero_le_two
      _ ≤ 2 * Real.sqrt (2 + (dx : ℝ)) := by linarith
      _ ≤ 4 * (m : ℝ) := by linarith
  have hn_lam_le : (n : ℝ) * lam ≤ 1 / 2 := by
    have hrpow : (dx : ℝ) ^ ((2 * (2 : ℝ) + 1) : ℝ) * (dx : ℝ) ^ (-(2 * (2 : ℝ) + 2)) =
        (dx : ℝ)⁻¹ := by
      rw [← Real.rpow_add hdx_pos, show (2 * (2 : ℝ) + 1) + -(2 * (2 : ℝ) + 2) = -1 by ring,
        Real.rpow_neg_one]
    calc (n : ℝ) * lam
        ≤ (C_n * ((1 : ℝ) * (dx : ℝ)) ^ (2 * (2 : ℝ) + 1) * Real.log (2 + (dx : ℝ))) *
            (C_lam * (dx : ℝ) ^ (-(2 * (2 : ℝ) + 2))) :=
          mul_le_mul hn_ub hlam_ub hlam.1.le
            (mul_nonneg (mul_nonneg hCn.le (by positivity)) (Real.log_nonneg (by linarith)))
      _ = C_n * C_lam * ((dx : ℝ) ^ (2 * (2 : ℝ) + 1) * (dx : ℝ) ^ (-(2 * (2 : ℝ) + 2))) *
            Real.log (2 + (dx : ℝ)) := by rw [one_mul]; ring
      _ = C_n * C_lam * ((dx : ℝ)⁻¹ * Real.log (2 + (dx : ℝ))) := by rw [hrpow]; ring
      _ ≤ C_n * C_lam * ((dx : ℝ)⁻¹ * (4 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_4m (by positivity))
            (by positivity)
      _ = 4 * C_n * C_lam / (m : ℝ) := by
          rw [hdx_eq]; field_simp [(by linarith : (m : ℝ) ≠ 0)]
      _ ≤ (m : ℝ) / 2 / (m : ℝ) := by
          refine div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = 1 / 2 := by field_simp [(by linarith : (m : ℝ) ≠ 0)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN5_ge : (1 : ℝ) ≤ (N : ℝ) ^ (5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hN5_pos : (0 : ℝ) < (N : ℝ) ^ (5 : ℝ) := by positivity
  have ha1 : lam / (N : ℝ) ^ (5 : ℝ) ≤ 1 := by
    have hlt : lam < (N : ℝ) ^ (5 : ℝ) / 4 := by
      simpa only [show (2 * (2 : ℝ) + 1 : ℝ) = 5 by norm_num, mul_one] using hlam.2
    exact (div_le_one hN5_pos).mpr (by linarith)
  have hbern : 1 / 2 ≤ (1 - lam / (N : ℝ) ^ (5 : ℝ)) ^ n := by
    have hna : (n : ℝ) * (lam / (N : ℝ) ^ (5 : ℝ)) ≤ (n : ℝ) * lam :=
      mul_le_mul_of_nonneg_left (div_le_self hlam.1.le hN5_ge) (Nat.cast_nonneg n)
    linarith [one_sub_mul_le_pow_real ha1 n]
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (4 : ℝ)
  let s₀ : tState(1, dx, N) := tIplaState θ₀ 0
  have hs₀_eq : tIplaUnrescale N (tIplaRescale N s₀) = s₀ := tIplaUnrescale_tIplaRescale hN s₀
  let θ_n : Ω N → EuclideanSpace ℝ (Fin 1) := fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam
    (tIplaExponent 2) N (quadHalfPot 1 dx)
    (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω) s₀ n)
  have hpair := memLp_and_integral_tIplaUIter_quadHalfPot (p := tIplaExponent 2) hN hlam.1 (hB N)
    s₀ n
  have hθ_mem : MemLp θ_n 2 (P N) := hpair.1
  have hθ_int : ∫ ω, θ_n ω ∂(P N) = (1 - lam / (N : ℝ) ^ (5 : ℝ)) ^ n • θ₀ := by
    simpa only [θ_n, s₀, tIplaStateTheta_tIplaState, tIplaExponent_def,
      show 2 * (2 : ℝ) + 1 = 5 by norm_num] using hpair.2
  have hθ_meas : Measurable θ_n :=
    measurable_tIplaStateTheta.comp (measurable_tIplaUIter 1 lam (tIplaExponent 2) N
      (quadHalfPot 1 dx) (measurable_tIplaBMIncrement (isStandardBrownianVec_tIplaScaledBM
      hlam.1 (hB N))) measurable_const n)
  have hθ₀_norm : ‖θ₀‖ = 4 := by
    have hsq : ‖θ₀‖ ^ 2 = 16 := by simp [θ₀, EuclideanSpace.real_norm_sq_eq]; norm_num
    nlinarith [norm_nonneg θ₀]
  have hmean_norm : 2 ≤ ‖∫ ω, θ_n ω ∂(P N)‖ := by
    rw [hθ_int, norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ha1) _), hθ₀_norm]
    linarith
  have hl2_ge : 2 ≤ Real.sqrt (∫ ω, ‖0 - θ_n ω‖ ^ 2 ∂(P N)) := by
    have heq : ∫ ω, ‖0 - θ_n ω‖ ^ 2 ∂(P N) = ∫ ω, ‖θ_n ω‖ ^ 2 ∂(P N) := by
      simp only [zero_sub, norm_neg]
    rw [heq]
    exact hmean_norm.trans (norm_integral_le_sqrt_integral_sq hθ_mem)
  have hw2_eq : TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer (quadHalfPot 1 dx)))
      ((P N).map θ_n) = ENNReal.ofReal (Real.sqrt (∫ ω, ‖0 - θ_n ω‖ ^ 2 ∂(P N))) := by
    rw [marginalMaximizer_quadHalfPot]
    exact wassersteinEDist_dirac_map_eq_sqrt_integral_sq 0 hθ_meas
      (by simp only [zero_sub, norm_neg]
          exact (memLp_two_iff_integrable_sq_norm hθ_mem.aestronglyMeasurable).mp hθ_mem)
  have hw2_ge : ENNReal.ofReal 2 ≤
      TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer (quadHalfPot 1 dx)))
        ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam (tIplaExponent 2) N
          (quadHalfPot 1 dx) (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (tIplaRescale N (tIplaState (WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ))
            0))) n)) := by
    have hmap : ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter 1 lam (tIplaExponent 2) N
        (quadHalfPot 1 dx) (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
        (tIplaUnrescale N (tIplaRescale N (tIplaState (WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ))
          0))) n)) = (P N).map θ_n := by
      congr 1; ext ω; simp only [θ_n, s₀, θ₀, hs₀_eq]
    rw [hmap, hw2_eq]
    exact ENNReal.ofReal_le_ofReal hl2_ge
  have h2le1 : ENNReal.ofReal 2 ≤ ENNReal.ofReal 1 := hw2_ge.trans hw2
  have : (2 : ℝ) ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h2le1
  linarith

end CorollaryOne

end Papers.arxiv_2403_19587

end
end

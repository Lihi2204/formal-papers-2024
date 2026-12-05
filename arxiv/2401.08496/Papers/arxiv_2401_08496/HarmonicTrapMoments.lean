module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Letian Chen, "On the
   efficiency of an autonomous dynamic Szilard engine operating on a single active particle",
   arXiv:2401.08496 (v1), https://arxiv.org/abs/2401.08496v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Steady-State Densities for a Run-and-Tumble Particle in a Harmonic Trap

This module formalizes the general Tucci et al. stationary conditional probability density
formulas and hypergeometric normalization constants in Appendix A (Eqs. (26)–(29)) of Luca Cocconi
and Letian Chen, *On the efficiency of an autonomous dynamic Szilard engine operating on a single
active particle* (`arXiv:2401.08496v1`), under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2401_08496.trapSpin`: binary sign mapping `true ↦ 1`, `false ↦ -1`.
* `Papers.arxiv_2401_08496.tucciNormConst`: normalization factor `N` for the stationary
  conditional distribution of a run-and-tumble particle in a harmonic trap (Eq. (28)).
* `Papers.arxiv_2401_08496.tucciCondDensity`: general stationary conditional probability density
  `P(x | σ)` of a run-and-tumble particle in a harmonic trap (Eq. (27)).
* `Papers.arxiv_2401_08496.tucciBetaWeight`: Beta-type weight `(1 - σ z)^(ρ - 1) (1 + σ z)^ρ` on
  `(-1, 1)`.

## Main Results

* `Papers.arxiv_2401_08496.leibniz_pi_over_four` and
  `Papers.arxiv_2401_08496.ordinaryHypergeometricPfaff_one_half_neg_one`:
  convergence of the alternating Leibniz series `∑_{n=0}^{N-1} (-1)^n / (2n + 1) → π / 4` and
  evaluation of the Pfaff-continued Gauss hypergeometric function
  `₂F₁(1, 1/2; 3/2; -1) = π / 4`.
* `Papers.arxiv_2401_08496.tucciNormConst_specialization` and
  `Papers.arxiv_2401_08496.tucciNormConst_specialization_inv`:
  specialization of `N` at `r = α`, `ν_trap = 2 α` to `1 / π` and agreement with
  `(2 ν_trap / r) ₂F₁(1, 1/2; 3/2; -1)`.
* `Papers.arxiv_2401_08496.integral_tucciCondDensity`:
  normalization `∫ x : ℝ, tucciCondDensity r ν_trap D c₀ σ x = 1 / 2`.
* `Papers.arxiv_2401_08496.fubini_gaussian_beta_moment`,
  `Papers.arxiv_2401_08496.integral_z_mul_tucciBetaWeight`, and
  `Papers.arxiv_2401_08496.integral_z_sq_mul_tucciBetaWeight`:
  Fubini interchange and exact first and second Beta-weight moments used to derive the steady-state
  moments of `Q` in `AuxQMoments`.
-/

public section

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Papers.arxiv_2401_08496

/-! ### Binary Sign Representation -/

/-- Binary sign map `true ↦ 1`, `false ↦ -1` for dichotomous states `σ, w ∈ {-1, +1}`. -/
def trapSpin (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional equation for `trapSpin`. -/
theorem trapSpin_def : trapSpin = fun b ↦ if b then 1 else -1 := by
  ext b
  simp [trapSpin]

/-- Pointwise evaluation of `trapSpin`. -/
@[simp]
theorem trapSpin_apply (b : Bool) : trapSpin b = if b then 1 else -1 := by
  simp [trapSpin]

/-- `trapSpin true = 1`. -/
theorem trapSpin_true : trapSpin true = 1 := by
  simp [trapSpin]

/-- `trapSpin false = -1`. -/
theorem trapSpin_false : trapSpin false = -1 := by
  simp [trapSpin]

/-- Negating a boolean negates its spin sign. -/
theorem trapSpin_not (b : Bool) : trapSpin (!b) = -trapSpin b := by
  cases b <;> simp

/-- Every spin sign squares to `1`. -/
theorem trapSpin_sq (b : Bool) : trapSpin b ^ 2 = 1 := by
  cases b <;> simp

/-- Multiplying a spin sign by itself yields `1`. -/
theorem trapSpin_mul_self (b : Bool) : trapSpin b * trapSpin b = 1 := by
  cases b <;> simp

/-! ### Hypergeometric Evaluation `₂F₁(1, 1/2; 3/2; -1) = π / 4` -/

private lemma ascPochhammer_one_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma ascPochhammer_one_half_mul_odd (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) =
      (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    calc
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (1 / 2 + (n : ℝ)) * (2 * ((n : ℝ) + 1) + 1)
        = ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 * (n : ℝ) + 1)) * (3 / 2 + (n : ℝ)) := by
          ring
      _ = (ascPochhammer ℝ n).eval (3 / 2 : ℝ) * (3 / 2 + (n : ℝ)) := by
          rw [ih]

private lemma ascPochhammer_three_halves_pos (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma hypergeom_one_half_term (x : ℝ) (n : ℕ) :
    ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 : ℝ) *
        (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
        ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹) • x ^ n =
      x ^ n / (2 * (n : ℝ) + 1) := by
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_three_halves_pos n).ne'
  have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [smul_eq_mul, ascPochhammer_one_eval_one, inv_mul_cancel₀ hfact, one_mul]
  have hratio : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹ = 1 / (2 * (n : ℝ) + 1) := by
    calc
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹
        = ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 * (n : ℝ) + 1)) *
            ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹ / (2 * (n : ℝ) + 1) := by
          field_simp
      _ = (ascPochhammer ℝ n).eval (3 / 2 : ℝ) *
            ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹ / (2 * (n : ℝ) + 1) := by
          rw [ascPochhammer_one_half_mul_odd n]
      _ = 1 / (2 * (n : ℝ) + 1) := by
          rw [mul_inv_cancel₀ hpoch]
  rw [hratio]
  ring

/-- Convergence of the Leibniz alternating series `∑_{n=0}^{N-1} (-1)^n / (2n + 1)` to `π / 4`. -/
theorem leibniz_pi_over_four :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) := by
  have hant : Antitone (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ) + 1)) := by
    intro m n hmn
    have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hle : (2 * (m : ℝ) + 1) ≤ 2 * (n : ℝ) + 1 := by gcongr
    exact one_div_le_one_div_of_le hm hle
  have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop hlin
  obtain ⟨l, hl⟩ := hant.tendsto_alternating_series_of_tendsto_zero ht0
  have hbound : ∀ k : ℕ,
      (∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * ((1 : ℝ) / (2 * (i : ℝ) + 1))) ≤ Real.pi / 4 ∧
      Real.pi / 4 ≤
        (∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * ((1 : ℝ) / (2 * (i : ℝ) + 1))) := by
    intro k
    let S : ℕ → ℝ → ℝ := fun N t ↦
      ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
    have hS_cont : ∀ N : ℕ, Continuous (S N) := fun N ↦ by
      dsimp only [S]
      fun_prop
    have hS_one : ∀ N : ℕ,
        S N 1 = ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * ((1 : ℝ) / (2 * (i : ℝ) + 1)) := by
      intro N
      dsimp only [S]
      simp
    have ht_bound : ∀ t ∈ Ioo (0 : ℝ) 1, S (2 * k) t ≤ Real.arctan t ∧
        Real.arctan t ≤ S (2 * k + 1) t := by
      rintro t ⟨ht0', ht1'⟩
      have hant_t : Antitone (fun n : ℕ ↦ t ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by
        intro m n hmn
        have hpow : t ^ (2 * n + 1) ≤ t ^ (2 * m + 1) :=
          pow_le_pow_of_le_one ht0'.le ht1'.le (by omega)
        have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        have hden : 2 * (m : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by gcongr
        exact div_le_div₀ (by positivity) hpow hm hden
      have ht0_t : Tendsto (fun n : ℕ ↦ t ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht0
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow1 : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht0'.le ht1'.le
        exact div_le_div_of_nonneg_right hpow1 (by positivity)
      have hhas : Tendsto (fun N ↦ S N t) atTop (𝓝 (Real.arctan t)) := by
        have hnorm : ‖t‖ < 1 := by
          rw [Real.norm_of_nonneg ht0'.le]
          exact ht1'
        have hsum := (Real.hasSum_arctan hnorm).tendsto_sum_nat
        refine hsum.congr fun N ↦ ?_
        dsimp only [S]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show 2 * i + 1 = 1 + 2 * i by ring, pow_add, pow_one]
        push_cast
        ring
      exact ⟨hant_t.alternating_series_le_tendsto hhas k,
        hant_t.tendsto_le_alternating_series hhas k⟩
    have hnhds : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
    have hev_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have hlim_art : Tendsto Real.arctan (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
      rw [← Real.arctan_one]
      exact Real.continuous_arctan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_even : Tendsto (S (2 * k)) (𝓝[<] (1 : ℝ)) (𝓝 (S (2 * k) 1)) :=
      (hS_cont (2 * k)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_odd : Tendsto (S (2 * k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (S (2 * k + 1) 1)) :=
      (hS_cont (2 * k + 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle1 : S (2 * k) 1 ≤ Real.pi / 4 :=
      le_of_tendsto_of_tendsto hlim_even hlim_art
        (Filter.eventually_of_mem hev_mem fun t ht ↦ (ht_bound t ht).1)
    have hle2 : Real.pi / 4 ≤ S (2 * k + 1) 1 :=
      le_of_tendsto_of_tendsto hlim_art hlim_odd
        (Filter.eventually_of_mem hev_mem fun t ht ↦ (ht_bound t ht).2)
    rw [← hS_one (2 * k), ← hS_one (2 * k + 1)]
    exact ⟨hle1, hle2⟩
  have hmul2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id
  have hmul2p1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id
  have hl_le : l ≤ Real.pi / 4 :=
    le_of_tendsto (hl.comp hmul2)
      (Filter.Eventually.of_forall fun k ↦ by simpa only [Function.comp_apply] using (hbound k).1)
  have hle_l : Real.pi / 4 ≤ l :=
    ge_of_tendsto (hl.comp hmul2p1)
      (Filter.Eventually.of_forall fun k ↦ by simpa only [Function.comp_apply] using (hbound k).2)
  have hl_eq : l = Real.pi / 4 := le_antisymm hl_le hle_l
  rw [← hl_eq]
  simpa only [mul_one_div] using hl

/-- Evaluation of the Pfaff-continued Gauss hypergeometric function
`₂F₁(1, 1/2; 3/2; -1) = π / 4` appearing in the steady-state normalization constant `N_Q⁻¹`
(Appendix A). -/
theorem ordinaryHypergeometricPfaff_one_half_neg_one :
    Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-1) = Real.pi / 4 := by
  have heq_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-t ^ 2) = Real.arctan t / t := by
    rintro t ⟨ht0, ht1⟩
    have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht_sq_lt : t ^ 2 < 1 := by nlinarith
    have hc : ∀ n : ℕ, (3 / 2 : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
    rw [Real.ordinaryHypergeometricPfaff_eq_of_Ioo (1 : ℝ) (1 / 2) hc (by linarith) (by linarith),
      ordinaryHypergeometric_eq_tsum]
    simp_rw [hypergeom_one_half_term (-t ^ 2)]
    have hnorm : ‖t‖ < 1 := by
      rw [Real.norm_of_nonneg ht0.le]
      exact ht1
    have hsum_eq : t * (∑' n : ℕ, (-t ^ 2) ^ n / (2 * (n : ℝ) + 1)) = Real.arctan t := by
      rw [← tsum_mul_left, ← (Real.hasSum_arctan hnorm).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have hpow : (-t ^ 2) ^ n = (-1 : ℝ) ^ n * t ^ (2 * n) := by
        rw [neg_pow, pow_mul]
      rw [hpow, show 2 * n + 1 = (2 * n) + 1 by ring, pow_succ']
      push_cast
      ring
    calc
      ∑' n : ℕ, (-t ^ 2) ^ n / (2 * (n : ℝ) + 1)
        = (t * ∑' n : ℕ, (-t ^ 2) ^ n / (2 * (n : ℝ) + 1)) / t := by
          field_simp [ht0.ne']
      _ = Real.arctan t / t := by
          rw [hsum_eq]
  have hnhds : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
  have hev_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hcont_pfaff : ContinuousOn (Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2))
      (Iio (1 / 2 : ℝ)) :=
    (Real.contDiffOn_ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (n := 0)).continuousOn
  have hcont_at_neg1 : ContinuousAt (Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2))
      (-1 : ℝ) :=
    hcont_pfaff.continuousAt (isOpen_Iio.mem_nhds (by norm_num))
  have hlim1 :
      Tendsto (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-t ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 (Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-1))) := by
    have hsq : ContinuousAt (fun t : ℝ ↦ -t ^ 2) 1 := by fun_prop
    have hcomp : ContinuousAt
        (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-t ^ 2)) 1 :=
      hcont_at_neg1.comp_of_eq hsq (by norm_num)
    convert hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))) using 2
    norm_num
  have hlim2 : Tendsto (fun t : ℝ ↦ Real.arctan t / t) (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
    have hdiv : ContinuousAt (fun t : ℝ ↦ Real.arctan t / t) 1 :=
      Real.continuous_arctan.continuousAt.div continuousAt_id one_ne_zero
    have h1 : Real.arctan 1 / (1 : ℝ) = Real.pi / 4 := by
      rw [Real.arctan_one, div_one]
    rw [← h1]
    exact hdiv.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2' :
      Tendsto (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-t ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 4)) :=
    hlim2.congr' (Filter.eventually_of_mem hev_mem fun t ht ↦ (heq_Ioo t ht).symm)
  exact tendsto_nhds_unique hlim1 hlim2'

/-! ### General Tucci Stationary Conditional Density (`Appendix A`) -/

/-- Normalization factor `N` for the stationary conditional density of a run-and-tumble
particle in a harmonic trap of stiffness-to-friction ratio `ν_trap` and switching rate `r`
(Euler-Beta form `(2^(2 r / ν_trap) B(r / ν_trap + 1, r / ν_trap))⁻¹`). -/
noncomputable def tucciNormConst (r ν_trap : ℝ) : ℝ :=
  (2 ^ (2 * r / ν_trap) * ProbabilityTheory.beta (r / ν_trap + 1) (r / ν_trap))⁻¹

/-- Definitional equation for `tucciNormConst`. -/
theorem tucciNormConst_def :
    tucciNormConst = fun r ν_trap ↦
      (2 ^ (2 * r / ν_trap) * ProbabilityTheory.beta (r / ν_trap + 1) (r / ν_trap))⁻¹ := by
  ext r ν_trap
  simp [tucciNormConst]

/-- Pointwise evaluation of `tucciNormConst`. -/
@[simp]
theorem tucciNormConst_apply (r ν_trap : ℝ) :
    tucciNormConst r ν_trap =
      (2 ^ (2 * r / ν_trap) * ProbabilityTheory.beta (r / ν_trap + 1) (r / ν_trap))⁻¹ := by
  simp [tucciNormConst]

/-- `tucciNormConst r ν_trap > 0` whenever `0 < r` and `0 < ν_trap`. -/
theorem tucciNormConst_pos {r ν_trap : ℝ} (hr : 0 < r) (hν : 0 < ν_trap) :
    0 < tucciNormConst r ν_trap := by
  rw [tucciNormConst_apply]
  have hbeta : 0 < ProbabilityTheory.beta (r / ν_trap + 1) (r / ν_trap) :=
    ProbabilityTheory.beta_pos (by positivity) (by positivity)
  have hpow : 0 < (2 : ℝ) ^ (2 * r / ν_trap) := Real.rpow_pos_of_pos zero_lt_two _
  exact inv_pos.mpr (mul_pos hpow hbeta)

/-- Evaluation of Euler's Beta function `B(3/2, 1/2) = π / 2`. -/
theorem beta_three_halves_one_half :
    ProbabilityTheory.beta (3 / 2) (1 / 2) = Real.pi / 2 := by
  have h1 : ProbabilityTheory.beta (1 / 2 + 1) (3 / 2) =
      (1 / 2 : ℝ) / (1 / 2 + 3 / 2) * ProbabilityTheory.beta (1 / 2) (3 / 2) :=
    ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32, ProbabilityTheory.beta_three_halves_three_halves,
    ProbabilityTheory.beta_comm (1 / 2) (3 / 2)] at h1
  linarith

/-- Specialization of `tucciNormConst` at `r = α`, `ν_trap = 2 * α` (`r / ν_trap = 1 / 2`),
giving `N = 1 / π` (so `N / 2 = 1 / (2 * π)`). -/
theorem tucciNormConst_specialization {α : ℝ} (hα : α ≠ 0) :
    tucciNormConst α (2 * α) = 1 / Real.pi := by
  rw [tucciNormConst_apply]
  have hr : α / (2 * α) = 1 / 2 := by field_simp
  have h2r : 2 * α / (2 * α) = 1 := by field_simp
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [hr, h2r, Real.rpow_one, h32, beta_three_halves_one_half]
  field_simp

/-- Agreement of `(tucciNormConst α (2 * α))⁻¹` with
`N⁻¹ = (2 ν_trap / r) ₂F₁(1, 1 - r / ν_trap; 1 + r / ν_trap; -1)` at `r = α`, `ν_trap = 2 * α`. -/
theorem tucciNormConst_specialization_inv {α : ℝ} (hα : α ≠ 0) :
    (tucciNormConst α (2 * α))⁻¹ =
      (2 * (2 * α) / α) * Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-1) := by
  rw [tucciNormConst_specialization hα, ordinaryHypergeometricPfaff_one_half_neg_one]
  have h4 : 2 * (2 * α) / α = 4 := by
    calc
      2 * (2 * α) / α = 4 * (α / α) := by ring
      _ = 4 * 1 := by rw [div_self hα]
      _ = 4 := mul_one 4
  rw [h4]
  field_simp

/-- General stationary conditional probability density `P(x | σ)` of a run-and-tumble particle
in a harmonic trap. -/
noncomputable def tucciCondDensity (r ν_trap D c₀ : ℝ) (σ : Bool) (x : ℝ) : ℝ :=
  (tucciNormConst r ν_trap / 2) *
    ∫ z in Ioo (-1 : ℝ) 1,
      ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
        (1 - trapSpin σ * z) ^ (r / ν_trap - 1) *
        (1 + trapSpin σ * z) ^ (r / ν_trap)

/-- Definitional equation for `tucciCondDensity`. -/
theorem tucciCondDensity_def :
    tucciCondDensity = fun r ν_trap D c₀ σ x ↦
      (tucciNormConst r ν_trap / 2) *
        ∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
            (1 - trapSpin σ * z) ^ (r / ν_trap - 1) *
            (1 + trapSpin σ * z) ^ (r / ν_trap) := by
  ext r ν_trap D c₀ σ x
  simp [tucciCondDensity]

/-- Pointwise evaluation of `tucciCondDensity`. -/
@[simp]
theorem tucciCondDensity_apply (r ν_trap D c₀ : ℝ) (σ : Bool) (x : ℝ) :
    tucciCondDensity r ν_trap D c₀ σ x =
      (tucciNormConst r ν_trap / 2) *
        ∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
            (1 - trapSpin σ * z) ^ (r / ν_trap - 1) *
            (1 + trapSpin σ * z) ^ (r / ν_trap) := by
  simp [tucciCondDensity]

/-- Beta-type kernel `(1 - σ z)^(ρ - 1) (1 + σ z)^ρ` on `z ∈ (-1, 1)`. -/
noncomputable def tucciBetaWeight (ρ : ℝ) (σ : Bool) (z : ℝ) : ℝ :=
  (1 - trapSpin σ * z) ^ (ρ - 1) * (1 + trapSpin σ * z) ^ ρ

/-- Definitional equation for `tucciBetaWeight`. -/
theorem tucciBetaWeight_def :
    tucciBetaWeight = fun ρ σ z ↦
      (1 - trapSpin σ * z) ^ (ρ - 1) * (1 + trapSpin σ * z) ^ ρ := by
  ext ρ σ z
  simp [tucciBetaWeight]

/-- Pointwise evaluation of `tucciBetaWeight`. -/
@[simp]
theorem tucciBetaWeight_apply (ρ : ℝ) (σ : Bool) (z : ℝ) :
    tucciBetaWeight ρ σ z = (1 - trapSpin σ * z) ^ (ρ - 1) * (1 + trapSpin σ * z) ^ ρ := by
  simp [tucciBetaWeight]

/-- Positivity of `tucciBetaWeight` on `(-1, 1)`. -/
theorem tucciBetaWeight_pos {ρ : ℝ} {σ : Bool} {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < tucciBetaWeight ρ σ z := by
  rcases hz with ⟨hz1, hz2⟩
  have h1 : 0 < 1 - trapSpin σ * z := by cases σ <;> simp <;> linarith
  have h2 : 0 < 1 + trapSpin σ * z := by cases σ <;> simp <;> linarith
  unfold tucciBetaWeight
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

/-- Measurability of `tucciBetaWeight`. -/
theorem measurable_tucciBetaWeight (ρ : ℝ) (σ : Bool) :
    Measurable (tucciBetaWeight ρ σ) := by
  unfold tucciBetaWeight
  exact (Measurable.pow_const (by fun_prop) _).mul (Measurable.pow_const (by fun_prop) _)

private def tucciChangeVar (σ : Bool) (t : ℝ) : ℝ :=
  trapSpin σ * (1 - 2 * t)

private lemma tucciChangeVar_hasDerivWithinAt (σ : Bool) (t : ℝ) :
    HasDerivWithinAt (tucciChangeVar σ) (-2 * trapSpin σ) (Ioo 0 1) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ trapSpin σ * (1 - 2 * s)) (-2 * trapSpin σ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    simpa [mul_comm] using h1.const_mul (trapSpin σ)
  exact hd.hasDerivWithinAt

private lemma tucciChangeVar_injOn (σ : Bool) : InjOn (tucciChangeVar σ) (Ioo 0 1) := by
  intro t₁ _ t₂ _ h
  have hspin : trapSpin σ ≠ 0 := by cases σ <;> simp
  have h1 : 1 - 2 * t₁ = 1 - 2 * t₂ := mul_left_cancel₀ hspin h
  linarith

private lemma tucciChangeVar_image (σ : Bool) :
    tucciChangeVar σ '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
  ext z
  simp only [mem_image, mem_Ioo, tucciChangeVar]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    cases σ <;> simp <;> constructor <;> linarith
  · rintro ⟨hz1, hz2⟩
    refine ⟨(1 - trapSpin σ * z) / 2, ⟨?_, ?_⟩, ?_⟩
    · cases σ <;> simp <;> linarith
    · cases σ <;> simp <;> linarith
    · cases σ <;> simp <;> ring

private lemma tucciChangeVar_abs_deriv (σ : Bool) : |-2 * trapSpin σ| = 2 := by
  cases σ <;> simp

private lemma tucciBetaWeight_comp_changeVar (ρ : ℝ) (σ : Bool) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    tucciBetaWeight ρ σ (tucciChangeVar σ t) =
      (2 : ℝ) ^ (2 * ρ - 1) * (t ^ (ρ - 1) * (1 - t) ^ ((ρ + 1) - 1)) := by
  have h1 : 1 - trapSpin σ * tucciChangeVar σ t = 2 * t := by
    unfold tucciChangeVar
    cases σ <;> simp
  have h2 : 1 + trapSpin σ * tucciChangeVar σ t = 2 * (1 - t) := by
    unfold tucciChangeVar
    cases σ <;> simp <;> ring
  unfold tucciBetaWeight
  rw [h1, h2, Real.mul_rpow (by norm_num) ht0.le,
    Real.mul_rpow (by norm_num) (sub_nonneg.mpr ht1.le)]
  have hpow : (2 : ℝ) ^ (ρ - 1) * (2 : ℝ) ^ ρ = (2 : ℝ) ^ (2 * ρ - 1) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    ring
  have hadd : (ρ + 1) - 1 = ρ := by ring
  rw [hadd]
  calc
    (2 : ℝ) ^ (ρ - 1) * t ^ (ρ - 1) * ((2 : ℝ) ^ ρ * (1 - t) ^ ρ)
      = ((2 : ℝ) ^ (ρ - 1) * (2 : ℝ) ^ ρ) * (t ^ (ρ - 1) * (1 - t) ^ ρ) := by ring
    _ = (2 : ℝ) ^ (2 * ρ - 1) * (t ^ (ρ - 1) * (1 - t) ^ ρ) := by rw [hpow]

/-- Integrability of `tucciBetaWeight` on `(-1, 1)` for `0 < ρ`. -/
theorem integrableOn_tucciBetaWeight {ρ : ℝ} (hρ : 0 < ρ) (σ : Bool) :
    IntegrableOn (tucciBetaWeight ρ σ) (Ioo (-1 : ℝ) 1) := by
  rw [← tucciChangeVar_image σ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ tucciChangeVar_hasDerivWithinAt σ t) (tucciChangeVar_injOn σ)]
  have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (ρ - 1) * (1 - t) ^ ((ρ + 1) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hρ, by positivity⟩
  have hmul : IntegrableOn
      (fun t : ℝ ↦ (2 * (2 : ℝ) ^ (2 * ρ - 1)) * (t ^ (ρ - 1) * (1 - t) ^ ((ρ + 1) - 1)))
      (Ioo 0 1) := hbase.const_mul (2 * (2 : ℝ) ^ (2 * ρ - 1))
  refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  rw [tucciChangeVar_abs_deriv, smul_eq_mul, tucciBetaWeight_comp_changeVar ρ σ ht.1 ht.2]
  ring

/-- Normalization integral `∫_{-1}^1 tucciBetaWeight ρ σ z dz = 2^(2 ρ) B(ρ + 1, ρ)`. -/
theorem integral_tucciBetaWeight {ρ : ℝ} (hρ : 0 < ρ) (σ : Bool) :
    ∫ z in Ioo (-1 : ℝ) 1, tucciBetaWeight ρ σ z =
      (2 : ℝ) ^ (2 * ρ) * ProbabilityTheory.beta (ρ + 1) ρ := by
  rw [← tucciChangeVar_image σ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ tucciChangeVar_hasDerivWithinAt σ t) (tucciChangeVar_injOn σ)]
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1, |-2 * trapSpin σ| • tucciBetaWeight ρ σ (tucciChangeVar σ t)) =
        ∫ t in Ioo (0 : ℝ) 1,
          (2 * (2 : ℝ) ^ (2 * ρ - 1)) * (t ^ (ρ - 1) * (1 - t) ^ ((ρ + 1) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [tucciChangeVar_abs_deriv, smul_eq_mul, tucciBetaWeight_comp_changeVar ρ σ ht.1 ht.2]
    ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hρ (by positivity),
    ProbabilityTheory.beta_comm ρ (ρ + 1)]
  have h2pow : 2 * (2 : ℝ) ^ (2 * ρ - 1) = (2 : ℝ) ^ (2 * ρ) := by
    rw [Real.rpow_sub_one two_ne_zero (2 * ρ)]
    ring
  rw [h2pow]

/-- Nonnegativity of `tucciCondDensity` for `0 < r` and `0 < ν_trap`. -/
theorem tucciCondDensity_nonneg {r ν_trap D c₀ : ℝ} (hr : 0 < r) (hν : 0 < ν_trap)
    (σ : Bool) (x : ℝ) : 0 ≤ tucciCondDensity r ν_trap D c₀ σ x := by
  rw [tucciCondDensity_apply]
  have hN : 0 ≤ tucciNormConst r ν_trap / 2 :=
    div_nonneg (tucciNormConst_pos hr hν).le zero_le_two
  refine mul_nonneg hN (setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_)
  have hw : 0 ≤ tucciBetaWeight (r / ν_trap) σ z := (tucciBetaWeight_pos hz).le
  unfold tucciBetaWeight at hw
  have hg : 0 ≤ ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x :=
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  calc
    0 ≤ ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
        ((1 - trapSpin σ * z) ^ (r / ν_trap - 1) * (1 + trapSpin σ * z) ^ (r / ν_trap)) :=
      mul_nonneg hg hw
    _ = ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
        (1 - trapSpin σ * z) ^ (r / ν_trap - 1) * (1 + trapSpin σ * z) ^ (r / ν_trap) := by
      ring

/-- Strict positivity of `tucciCondDensity` for `0 < r`, `0 < ν_trap`, and `0 < D`. -/
theorem tucciCondDensity_pos {r ν_trap D c₀ : ℝ} (hr : 0 < r) (hν : 0 < ν_trap) (hD : 0 < D)
    (σ : Bool) (x : ℝ) : 0 < tucciCondDensity r ν_trap D c₀ σ x := by
  rw [tucciCondDensity_apply]
  have hN : 0 < tucciNormConst r ν_trap / 2 := half_pos (tucciNormConst_pos hr hν)
  have hv : Real.toNNReal (D / ν_trap) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [div_pos hD hν]
  let g : ℝ → ℝ := fun z ↦
    ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
      tucciBetaWeight (r / ν_trap) σ z
  have hg_pos : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < g z := fun z hz ↦
    mul_pos (ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv) (tucciBetaWeight_pos hz)
  have hcont : ContinuousOn g (Ioo (-1 : ℝ) 1) := by
    have hcont1 : Continuous (fun z : ℝ ↦
        ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x) := by
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    have hcont2 : ContinuousOn (tucciBetaWeight (r / ν_trap) σ) (Ioo (-1 : ℝ) 1) := by
      unfold tucciBetaWeight
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl ?_
        rcases hz with ⟨hz1, hz2⟩
        cases σ <;> simp <;> linarith
      · refine ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl ?_
        rcases hz with ⟨hz1, hz2⟩
        cases σ <;> simp <;> linarith
    exact hcont1.continuousOn.mul hcont2
  have hint : IntegrableOn g (Ioo (-1 : ℝ) 1) := by
    have hM : ∃ M : ℝ, ∀ z ∈ Ioo (-1 : ℝ) 1,
        ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x ≤ M := by
      refine ⟨(√(2 * Real.pi * (Real.toNNReal (D / ν_trap) : ℝ)))⁻¹, fun z _ ↦ ?_⟩
      rw [ProbabilityTheory.gaussianPDFReal]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rcases hM with ⟨M, hM⟩
    have hw_int : IntegrableOn (tucciBetaWeight (r / ν_trap) σ) (Ioo (-1 : ℝ) 1) :=
      integrableOn_tucciBetaWeight (div_pos hr hν) σ
    refine (hw_int.const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_of_nonneg (hg_pos z hz).le]
    exact mul_le_mul_of_nonneg_right (hM z hz) (tucciBetaWeight_pos hz).le
  have hpos_int : 0 < ∫ z in Ioo (-1 : ℝ) 1, g z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ (hg_pos z hz).le) hint]
    have hsub : Ioo (-1 : ℝ) 1 ⊆ Function.support g ∩ Ioo (-1 : ℝ) 1 := fun z hz ↦
      ⟨Function.mem_support.mpr (hg_pos z hz).ne', hz⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hrew :
      (∫ z in Ioo (-1 : ℝ) 1,
        ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
          (1 - trapSpin σ * z) ^ (r / ν_trap - 1) *
          (1 + trapSpin σ * z) ^ (r / ν_trap)) =
        ∫ z in Ioo (-1 : ℝ) 1, g z := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    simp only [g, tucciBetaWeight]
    ring
  rw [hrew]
  exact mul_pos hN hpos_int

/-! ### Gaussian Moments, Convolution, and Fubini Helpers -/

/-- Integrability of `x * gaussianPDFReal μ v x` over `ℝ`. -/
theorem integrable_id_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x * ProbabilityTheory.gaussianPDFReal μ v x) := by
  by_cases hv : v = 0
  · simp [hv]
  have hmem : MemLp id 1 (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 1
  have hint : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal μ v) :=
    memLp_one_iff_integrable.mp hmem
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv, ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg μ v x)]

/-- Integrability of `x ^ 2 * gaussianPDFReal μ v x` over `ℝ`. -/
theorem integrable_sq_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) := by
  by_cases hv : v = 0
  · simp [hv]
  have hmem : MemLp id 2 (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal μ v) := by
    have h2 := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using h2
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv, ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg μ v x)]

/-- First moment `∫ x, x * gaussianPDFReal μ v x = μ` for `v ≠ 0`. -/
theorem integral_id_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal μ v x = μ := by
  have h1 := ProbabilityTheory.integral_id_gaussianReal (μ := μ) (v := v)
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at h1
  simpa [smul_eq_mul, mul_comm] using h1

/-- Second moment `∫ x, x ^ 2 * gaussianPDFReal μ v x = v + μ ^ 2` for `v ≠ 0`. -/
theorem integral_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x = (v : ℝ) + μ ^ 2 := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at hvar
  have h1 := integral_id_mul_gaussianPDFReal μ hv
  have h0 := ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv
  have hint2 := integrable_sq_mul_gaussianPDFReal μ v
  have hint1 := integrable_id_mul_gaussianPDFReal μ v
  have hint0 := ProbabilityTheory.integrable_gaussianPDFReal μ v
  have hsub :
      (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x -
          2 * μ * (x * ProbabilityTheory.gaussianPDFReal μ v x)) =
        (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) -
          2 * μ * (∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal μ v x) := by
    rw [integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul]
  have hint_sub :
      Integrable (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x -
        2 * μ * (x * ProbabilityTheory.gaussianPDFReal μ v x)) :=
    hint2.sub (hint1.const_mul (2 * μ))
  have hadd :
      (∫ x : ℝ, (x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x -
          2 * μ * (x * ProbabilityTheory.gaussianPDFReal μ v x)) +
          μ ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) =
        (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x -
          2 * μ * (x * ProbabilityTheory.gaussianPDFReal μ v x)) +
          μ ^ 2 * (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v x) := by
    rw [integral_add hint_sub (hint0.const_mul (μ ^ 2)), integral_const_mul]
  have hexpand :
      (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v x • (x - μ) ^ 2) =
        (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) -
          2 * μ * (∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal μ v x) +
          μ ^ 2 * (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v x) := by
    have hfun : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v x • (x - μ) ^ 2) =
        fun x : ℝ ↦ (x ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x -
          2 * μ * (x * ProbabilityTheory.gaussianPDFReal μ v x)) +
          μ ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x := by
      ext x
      simp only [smul_eq_mul]
      ring
    rw [hfun, hadd, hsub]
  rw [hexpand, h1, h0] at hvar
  linarith

private lemma integrable_prod_gaussian_beta (c₀ : ℝ) {v : ℝ≥0}
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ)
    (hψ_int : IntegrableOn ψ (Ioo (-1 : ℝ) 1))
    (hφ_int : ∀ z ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun x : ℝ ↦ φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x))
    (hφ_norm_bound : ∃ M : ℝ, ∀ z ∈ Ioo (-1 : ℝ) 1,
      (∫ x : ℝ, |φ x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) ≤ M) :
    Integrable (Function.uncurry fun z x : ℝ ↦
        (φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod volume) := by
  let F : ℝ → ℝ → ℝ := fun z x ↦
    (φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ φ p.2) := hφ_meas.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ ↦
        ProbabilityTheory.gaussianPDFReal (c₀ * p.1) v p.2) := by
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    have h3 : Measurable (fun p : ℝ × ℝ ↦ ψ p.1) := hψ_meas.comp measurable_fst
    exact (h1.mul h2).mul h3
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (hφ_int z hz).mul_const (ψ z)
  · rcases hφ_norm_bound with ⟨M, hφM⟩
    have hbound : IntegrableOn (fun z : ℝ ↦ M * ‖ψ z‖) (Ioo (-1 : ℝ) 1) :=
      hψ_int.norm.const_mul M
    refine hbound.mono' ?_ ?_
    · exact (hF_meas.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      simp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_eq : (∫ x : ℝ, ‖F z x‖) =
          (∫ x : ℝ, |φ x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * |ψ z| := by
        have hfun : (fun x : ℝ ↦ ‖F z x‖) =
            fun x : ℝ ↦ (|φ x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * |ψ z| := by
          ext x
          simp only [F, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
        rw [hfun, integral_mul_const]
      rw [hnorm_eq, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hφM z hz) (abs_nonneg _)

/-- Integrability of `φ(x) * ∫_{-1}^1 gaussianPDFReal(c₀ z, v, x) * ψ(z) dz` over `ℝ`. -/
theorem integrable_mul_tucciBeta_integral (c₀ : ℝ) {v : ℝ≥0}
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ)
    (hψ_int : IntegrableOn ψ (Ioo (-1 : ℝ) 1))
    (hφ_int : ∀ z ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun x : ℝ ↦ φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x))
    (hφ_norm_bound : ∃ M : ℝ, ∀ z ∈ Ioo (-1 : ℝ) 1,
      (∫ x : ℝ, |φ x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) ≤ M) :
    Integrable (fun x : ℝ ↦ φ x *
      (∫ z in Ioo (-1 : ℝ) 1,
        ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z)) := by
  have hint_prod :=
    integrable_prod_gaussian_beta c₀ φ hφ_meas ψ hψ_meas hψ_int hφ_int hφ_norm_bound
  have hres := hint_prod.integral_prod_right
  refine hres.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  rw [Function.uncurry_apply_pair]
  ring

/-- Fubini interchange for Gaussian-Beta mixture integrals over `ℝ × (-1, 1)`. -/
theorem fubini_gaussian_beta_moment (c₀ : ℝ) {v : ℝ≥0}
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ)
    (hψ_int : IntegrableOn ψ (Ioo (-1 : ℝ) 1))
    (hφ_int : ∀ z ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun x : ℝ ↦ φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x))
    (hφ_norm_bound : ∃ M : ℝ, ∀ z ∈ Ioo (-1 : ℝ) 1,
      (∫ x : ℝ, |φ x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) ≤ M) :
    (∫ x : ℝ, φ x *
      (∫ z in Ioo (-1 : ℝ) 1,
        ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z)) =
      ∫ z in Ioo (-1 : ℝ) 1,
        (∫ x : ℝ, φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z := by
  let F : ℝ → ℝ → ℝ := fun z x ↦
    (φ x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z
  have hint_prod :=
    integrable_prod_gaussian_beta c₀ φ hφ_meas ψ hψ_meas hψ_int hφ_int hφ_norm_bound
  have hswap := integral_integral_swap hint_prod
  have hlhs :
      (∫ x : ℝ, φ x *
        (∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z)) =
        ∫ x : ℝ, ∫ z in Ioo (-1 : ℝ) 1, F z x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    simp only [F]
    ring
  rw [hlhs, ← hswap]
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  simp only [integral_mul_const]

/-- Integrability of `tucciCondDensity` and its first two polynomial moments over `ℝ`. -/
theorem integrable_tucciCondDensity_mul_pow {r ν_trap D c₀ : ℝ}
    (hr : 0 < r) (hν : 0 < ν_trap) (hD : 0 < D) (σ : Bool) :
    Integrable (tucciCondDensity r ν_trap D c₀ σ) ∧
      Integrable (fun x : ℝ ↦ x * tucciCondDensity r ν_trap D c₀ σ x) ∧
      Integrable (fun x : ℝ ↦ x ^ 2 * tucciCondDensity r ν_trap D c₀ σ x) := by
  have hρ : 0 < r / ν_trap := div_pos hr hν
  have hv : Real.toNNReal (D / ν_trap) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [div_pos hD hν]
  let v := Real.toNNReal (D / ν_trap)
  let ψ := tucciBetaWeight (r / ν_trap) σ
  have hψ_meas : Measurable ψ := measurable_tucciBetaWeight (r / ν_trap) σ
  have hψ_int : IntegrableOn ψ (Ioo (-1 : ℝ) 1) := integrableOn_tucciBetaWeight hρ σ
  have hint0 : Integrable (fun x : ℝ ↦ 1 *
      ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z) :=
    integrable_mul_tucciBeta_integral c₀ (fun _ ↦ 1) measurable_const ψ hψ_meas hψ_int
      (fun z _ ↦ (ProbabilityTheory.integrable_gaussianPDFReal _ _).const_mul 1)
      ⟨1, fun z _ ↦ by
        simp_rw [abs_one, one_mul]
        rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv]⟩
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 *
      ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z) := by
    refine integrable_mul_tucciBeta_integral c₀ (fun x ↦ x ^ 2) (by fun_prop) ψ hψ_meas hψ_int
      (fun z _ ↦ integrable_sq_mul_gaussianPDFReal _ _)
      ⟨(v : ℝ) + c₀ ^ 2, fun z hz ↦ ?_⟩
    have hsq_eq : (∫ x : ℝ, |x ^ 2| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) =
        (v : ℝ) + (c₀ * z) ^ 2 := by
      have habs : ∀ x : ℝ, |x ^ 2| = x ^ 2 := fun x ↦ abs_of_nonneg (sq_nonneg x)
      simp_rw [habs]
      exact integral_sq_mul_gaussianPDFReal (c₀ * z) hv
    rw [hsq_eq]
    have hz_sq : z ^ 2 ≤ 1 := by
      rcases hz with ⟨hz1, hz2⟩
      nlinarith
    have hc_sq : (c₀ * z) ^ 2 ≤ c₀ ^ 2 := by
      calc (c₀ * z) ^ 2 = c₀ ^ 2 * z ^ 2 := by ring
        _ ≤ c₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hz_sq (sq_nonneg c₀)
        _ = c₀ ^ 2 := mul_one _
    linarith
  have hint1 : Integrable (fun x : ℝ ↦ x *
      ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z) := by
    refine integrable_mul_tucciBeta_integral c₀ id measurable_id ψ hψ_meas hψ_int
      (fun z _ ↦ integrable_id_mul_gaussianPDFReal _ _)
      ⟨1 + (v : ℝ) + c₀ ^ 2, fun z hz ↦ ?_⟩
    dsimp only [id_eq]
    have hle_fun : ∀ x : ℝ, |x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x ≤
        (1 + x ^ 2) * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x := fun x ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      rcases le_total |x| 1 with h | h
      · linarith [sq_nonneg x]
      · nlinarith [sq_abs x]
    have hint_abs : Integrable (fun x : ℝ ↦
        |x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) :=
      (integrable_id_mul_gaussianPDFReal (c₀ * z) v).abs.congr (ae_of_all _ fun x ↦ by
        simp [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)])
    have hint_rhs : Integrable (fun x : ℝ ↦
        (1 + x ^ 2) * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) := by
      refine ((ProbabilityTheory.integrable_gaussianPDFReal (c₀ * z) v).add
        (integrable_sq_mul_gaussianPDFReal (c₀ * z) v)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      ring
    have hint_le := integral_mono hint_abs hint_rhs hle_fun
    have hsum_int :
        (∫ x : ℝ, (1 + x ^ 2) * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) =
          1 + ((v : ℝ) + (c₀ * z) ^ 2) := by
      simp_rw [add_mul, one_mul]
      rw [integral_add (ProbabilityTheory.integrable_gaussianPDFReal _ _)
        (integrable_sq_mul_gaussianPDFReal _ _),
        ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv,
        integral_sq_mul_gaussianPDFReal _ hv]
    have hz_sq : z ^ 2 ≤ 1 := by rcases hz with ⟨hz1, hz2⟩; nlinarith
    have hc_sq : (c₀ * z) ^ 2 ≤ c₀ ^ 2 := by
      calc (c₀ * z) ^ 2 = c₀ ^ 2 * z ^ 2 := by ring
        _ ≤ c₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hz_sq (sq_nonneg c₀)
        _ = c₀ ^ 2 := mul_one _
    linarith [hint_le, hsum_int]
  have heq : ∀ x : ℝ, tucciCondDensity r ν_trap D c₀ σ x =
      (tucciNormConst r ν_trap / 2) *
        (1 * ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v x * ψ z) := by
    intro x
    rw [tucciCondDensity_apply, one_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    simp only [ψ, tucciBetaWeight]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine (hint0.const_mul (tucciNormConst r ν_trap / 2)).congr (ae_of_all _ fun x ↦ ?_)
    exact (heq x).symm
  · refine (hint1.const_mul (tucciNormConst r ν_trap / 2)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [heq x]
    ring
  · refine (hint2.const_mul (tucciNormConst r ν_trap / 2)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [heq x]
    ring

/-- Normalization of `tucciCondDensity` over `ℝ` to `1 / 2` for `0 < r`, `0 < ν_trap`, and
`0 < D` (so `P(x | +1) + P(x | -1)` is a normalized probability density on `ℝ`). -/
theorem integral_tucciCondDensity {r ν_trap D c₀ : ℝ} (hr : 0 < r) (hν : 0 < ν_trap)
    (hD : 0 < D) (σ : Bool) :
    ∫ x : ℝ, tucciCondDensity r ν_trap D c₀ σ x = 1 / 2 := by
  have hρ : 0 < r / ν_trap := div_pos hr hν
  have hv : Real.toNNReal (D / ν_trap) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [div_pos hD hν]
  have hrew : (fun x : ℝ ↦ tucciCondDensity r ν_trap D c₀ σ x) =
      fun x : ℝ ↦ (tucciNormConst r ν_trap / 2) *
        (1 * ∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (c₀ * z) (Real.toNNReal (D / ν_trap)) x *
            tucciBetaWeight (r / ν_trap) σ z) := by
    ext x
    rw [tucciCondDensity_apply, one_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    simp only [tucciBetaWeight]
    ring
  rw [hrew, integral_const_mul,
    fubini_gaussian_beta_moment c₀ (fun _ ↦ 1) measurable_const
      (tucciBetaWeight (r / ν_trap) σ) (measurable_tucciBetaWeight (r / ν_trap) σ)
      (integrableOn_tucciBetaWeight hρ σ)
      (fun z _ ↦ (ProbabilityTheory.integrable_gaussianPDFReal _ _).const_mul 1)
      ⟨1, fun z _ ↦ by simp [ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv]⟩]
  simp_rw [one_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv, one_mul]
  rw [integral_tucciBetaWeight hρ σ, tucciNormConst_apply]
  have hpos : (2 : ℝ) ^ (2 * (r / ν_trap)) *
      ProbabilityTheory.beta (r / ν_trap + 1) (r / ν_trap) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (ProbabilityTheory.beta_pos (by positivity) hρ)).ne'
  have hmul_eq : 2 * r / ν_trap = 2 * (r / ν_trap) := by ring
  rw [hmul_eq, div_mul_eq_mul_div, inv_mul_cancel₀ hpos]

private lemma beta_five_halves_three_halves :
    ProbabilityTheory.beta (5 / 2) (3 / 2) = Real.pi / 16 := by
  have h1 : ProbabilityTheory.beta (3 / 2 + 1) (3 / 2) =
      (3 / 2 : ℝ) / (3 / 2 + 3 / 2) * ProbabilityTheory.beta (3 / 2) (3 / 2) :=
    ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
  have h52 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  rw [h52, ProbabilityTheory.beta_three_halves_three_halves] at h1
  linarith

private lemma integral_one_half_three_halves :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) = Real.pi / 2 := by
  have h1 : ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1) =
      ProbabilityTheory.beta (1 / 2) (3 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)]
  have h2 : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
  have h3 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [h2, h3, ProbabilityTheory.beta_comm (1 / 2) (3 / 2), beta_three_halves_one_half] at h1
  exact h1

private lemma integral_three_halves_three_halves :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) = Real.pi / 8 := by
  have h1 : ∫ t in Ioo (0 : ℝ) 1, t ^ ((3 / 2 : ℝ) - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1) =
      ProbabilityTheory.beta (3 / 2) (3 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)]
  have h3 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [h3, ProbabilityTheory.beta_three_halves_three_halves] at h1
  exact h1

private lemma integral_five_halves_three_halves :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) = Real.pi / 16 := by
  have h1 : ∫ t in Ioo (0 : ℝ) 1, t ^ ((5 / 2 : ℝ) - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1) =
      ProbabilityTheory.beta (5 / 2) (3 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)]
  have h5 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  have h3 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [h5, h3, beta_five_halves_three_halves] at h1
  exact h1

/-- First Beta-weight moment `∫_{-1}^1 z * tucciBetaWeight (1/2) σ z dz = trapSpin σ * (π / 2)`. -/
theorem integral_z_mul_tucciBetaWeight (σ : Bool) :
    ∫ z in Ioo (-1 : ℝ) 1, z * tucciBetaWeight (1 / 2) σ z = trapSpin σ * (Real.pi / 2) := by
  rw [← tucciChangeVar_image σ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ tucciChangeVar_hasDerivWithinAt σ t) (tucciChangeVar_injOn σ)]
  let f₀ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)
  let f₁ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)
  have hf₀ : IntegrableOn f₀ (Ioo 0 1) := by
    have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 / 2) (b := 3 / 2)).mpr
      ⟨by norm_num, by norm_num⟩
    simpa only [f₀, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using h0
  have hf₁ : IntegrableOn f₁ (Ioo 0 1) := by
    have h1 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 3 / 2) (b := 3 / 2)).mpr
      ⟨by norm_num, by norm_num⟩
    simpa only [f₁, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using h1
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1,
        |-2 * trapSpin σ| • (tucciChangeVar σ t * tucciBetaWeight (1 / 2) σ (tucciChangeVar σ t))) =
        ∫ t in Ioo (0 : ℝ) 1, (2 * trapSpin σ) * (f₀ t - 2 * f₁ t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [tucciChangeVar_abs_deriv, smul_eq_mul, tucciBetaWeight_comp_changeVar (1 / 2) σ ht.1 ht.2]
    have h2zero : (2 : ℝ) ^ (2 * (1 / 2 : ℝ) - 1) = 1 := by norm_num
    have hpow_t : t * t ^ (-1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
      calc t * t ^ (-1 / 2 : ℝ) = t ^ (1 : ℝ) * t ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (1 + (-1 / 2 : ℝ)) := (Real.rpow_add ht.1 1 (-1 / 2)).symm
        _ = t ^ (1 / 2 : ℝ) := by congr 1; norm_num
    have hexp1 : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
    have hexp2 : (1 / 2 : ℝ) + 1 - 1 = 1 / 2 := by norm_num
    rw [h2zero, one_mul, hexp1, hexp2]
    dsimp only [tucciChangeVar, f₀, f₁]
    calc 2 * (trapSpin σ * (1 - 2 * t) * (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)))
        = (2 * trapSpin σ) *
            (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) -
              2 * ((t * t ^ (-1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ))) := by ring
      _ = (2 * trapSpin σ) * (f₀ t - 2 * f₁ t) := by rw [hpow_t]
  rw [hcongr, integral_const_mul, integral_sub hf₀ (hf₁.const_mul 2), integral_const_mul]
  change (2 * trapSpin σ) *
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)) -
        2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)) =
    trapSpin σ * (Real.pi / 2)
  rw [integral_one_half_three_halves, integral_three_halves_three_halves]
  ring

/-- Second Beta-weight moment `∫_{-1}^1 z^2 * tucciBetaWeight (1/2) σ z dz = π / 2`. -/
theorem integral_z_sq_mul_tucciBetaWeight (σ : Bool) :
    ∫ z in Ioo (-1 : ℝ) 1, z ^ 2 * tucciBetaWeight (1 / 2) σ z = Real.pi / 2 := by
  rw [← tucciChangeVar_image σ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ tucciChangeVar_hasDerivWithinAt σ t) (tucciChangeVar_injOn σ)]
  let f₀ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)
  let f₁ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)
  let f₂ : ℝ → ℝ := fun t ↦ t ^ (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)
  have hf₀ : IntegrableOn f₀ (Ioo 0 1) := by
    have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 / 2) (b := 3 / 2)).mpr
      ⟨by norm_num, by norm_num⟩
    simpa only [f₀, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using h0
  have hf₁ : IntegrableOn f₁ (Ioo 0 1) := by
    have h1 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 3 / 2) (b := 3 / 2)).mpr
      ⟨by norm_num, by norm_num⟩
    simpa only [f₁, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using h1
  have hf₂ : IntegrableOn f₂ (Ioo 0 1) := by
    have h2 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 5 / 2) (b := 3 / 2)).mpr
      ⟨by norm_num, by norm_num⟩
    simpa only [f₂, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using h2
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1,
        |-2 * trapSpin σ| •
          (tucciChangeVar σ t ^ 2 * tucciBetaWeight (1 / 2) σ (tucciChangeVar σ t))) =
        ∫ t in Ioo (0 : ℝ) 1, 2 * (f₀ t - 4 * f₁ t + 4 * f₂ t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [tucciChangeVar_abs_deriv, smul_eq_mul, tucciBetaWeight_comp_changeVar (1 / 2) σ ht.1 ht.2]
    have h2zero : (2 : ℝ) ^ (2 * (1 / 2 : ℝ) - 1) = 1 := by norm_num
    have hexp1 : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
    have hexp2 : (1 / 2 : ℝ) + 1 - 1 = 1 / 2 := by norm_num
    have hpow_t1 : t * t ^ (-1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
      calc t * t ^ (-1 / 2 : ℝ) = t ^ (1 : ℝ) * t ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (1 + (-1 / 2 : ℝ)) := (Real.rpow_add ht.1 1 (-1 / 2)).symm
        _ = t ^ (1 / 2 : ℝ) := by congr 1; norm_num
    have hpow_t2 : t ^ 2 * t ^ (-1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
      calc t ^ 2 * t ^ (-1 / 2 : ℝ) = t ^ (2 : ℝ) * t ^ (-1 / 2 : ℝ) := by rw [Real.rpow_two]
        _ = t ^ (2 + (-1 / 2 : ℝ)) := (Real.rpow_add ht.1 2 (-1 / 2)).symm
        _ = t ^ (3 / 2 : ℝ) := by congr 1; norm_num
    have hsq_spin : trapSpin σ ^ 2 = 1 := trapSpin_sq σ
    rw [h2zero, one_mul, hexp1, hexp2]
    dsimp only [tucciChangeVar, f₀, f₁, f₂]
    calc 2 * ((trapSpin σ * (1 - 2 * t)) ^ 2 * (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)))
        = 2 * trapSpin σ ^ 2 *
            (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) -
              4 * ((t * t ^ (-1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ)) +
              4 * ((t ^ 2 * t ^ (-1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ))) := by ring
      _ = 2 * (f₀ t - 4 * f₁ t + 4 * f₂ t) := by rw [hsq_spin, mul_one, hpow_t1, hpow_t2]
  have hint_sub : IntegrableOn (fun t : ℝ ↦ f₀ t - 4 * f₁ t) (Ioo 0 1) :=
    hf₀.sub (hf₁.const_mul 4)
  rw [hcongr, integral_const_mul, integral_add hint_sub (hf₂.const_mul 4),
    integral_sub hf₀ (hf₁.const_mul 4), integral_const_mul, integral_const_mul]
  change 2 * ((∫ t in Ioo (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)) -
      4 * (∫ t in Ioo (0 : ℝ) 1, t ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ)) +
      4 * (∫ t in Ioo (0 : ℝ) 1, t ^ (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ))) = Real.pi / 2
  rw [integral_one_half_three_halves, integral_three_halves_three_halves,
    integral_five_halves_three_halves]
  ring

end Papers.arxiv_2401_08496

end

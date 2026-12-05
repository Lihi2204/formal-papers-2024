module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.Defs

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2409_06469.BinomialProduct
import Papers.arxiv_2409_06469.DuhamelSemigroup
import Papers.arxiv_2409_06469.QuantumZeno
import Papers.arxiv_2409_06469.StrongDamping

/-!
# Quantitative Zeno and Strong Damping Limits in Uniform Topology

This module proves exponential operator-norm decay for uniformly power-convergent contractions
and uniformly mixing contraction semigroups, together with the quantitative `O(log n / n)` and
`O(log γ / γ)` operator-norm Zeno and strong damping limits on complex Banach spaces, proved
entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_06469.exists_exp_decay_of_isUniformlyPowerConvergentTo`: exponential decay
  `‖M^n - P‖ ≤ c * δ^n` (`0 < δ < 1`) for uniformly power-convergent contractions.
- `Papers.arxiv_2409_06469.norm_zenoProd_sub_effectiveZenoOp_le_log_div` and
  `Papers.arxiv_2409_06469.tendsto_zenoProd_norm`: `O(log n / n)` operator-norm Zeno rate and
  uniform convergence.
- `Papers.arxiv_2409_06469.exists_exp_decay_of_isUniformlyMixingTo`: exponential decay
  `‖S(γ) - P‖ ≤ c₁ * exp(-c₂ * γ)` for uniformly mixing contraction semigroups.
- `Papers.arxiv_2409_06469.norm_dampedEvolution_sub_effectiveZenoOp_le_log_div` and
  `Papers.arxiv_2409_06469.tendsto_dampedEvolution_norm`: `O(log γ / γ)` operator-norm strong
  damping rate and uniform convergence.

## Source correspondence

- `General_Bino_Formel_and_Application.tex`, Theorem 5.1 (,
  `\eqref{eq:SpeedZenoUniform}`): `exists_exp_decay_of_isUniformlyPowerConvergentTo`,
  `norm_zenoProd_sub_effectiveZenoOp_le_log_div`, `tendsto_zenoProd_norm`.
- `General_Bino_Formel_and_Application.tex`, Theorem 5.3 (,
  `\eqref{eq:StrongDampSpeedUniform}`): `exists_exp_decay_of_isUniformlyMixingTo`,
  `norm_dampedEvolution_sub_effectiveZenoOp_le_log_div`, `tendsto_dampedEvolution_norm`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter TauCeti.Semigroups Topology
open scoped NNReal

namespace Papers.arxiv_2409_06469

section UniformZenoAndDamping

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem norm_one_clm_le_one : ‖(1 : X →L[ℂ] X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound 1 zero_le_one fun z ↦ by simp

private theorem norm_mul_proj_pow_apply_le {P : X →L[ℂ] X} (hP : ‖P‖ ≤ 1) (A : X →L[ℂ] X)
    (l : ℕ) (x : X) : ‖((A * P) ^ l) x‖ ≤ ‖A‖ ^ l * ‖x‖ := by
  have hAP : ‖A * P‖ ≤ ‖A‖ :=
    le_trans (norm_mul_le A P)
      (le_trans (mul_le_mul_of_nonneg_left hP (norm_nonneg A)) (le_of_eq (mul_one ‖A‖)))
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · calc ‖((A * P) ^ l) x‖ ≤ ‖(A * P) ^ l‖ * ‖x‖ := ((A * P) ^ l).le_opNorm x
      _ ≤ ‖A * P‖ ^ l * ‖x‖ := mul_le_mul_of_nonneg_right (norm_pow_le' _ hl) (norm_nonneg x)
      _ ≤ ‖A‖ ^ l * ‖x‖ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hAP l) (norm_nonneg x)

private theorem sub_proj_pow_eq_pow_sub {M P : X →L[ℂ] X} (hMP : M.comp P = P)
    (hPM : P.comp M = P) (hPP : P.comp P = P) :
    ∀ k : ℕ, 1 ≤ k → (M - P) ^ k = M ^ k - P
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have hMP' : M * P = P := by rwa [ContinuousLinearMap.mul_def]
      have hPM' : P * M = P := by rwa [ContinuousLinearMap.mul_def]
      have hPP' : P * P = P := by rwa [ContinuousLinearMap.mul_def]
      have hMkP : M ^ (k + 1) * P = P := by
        clear * - hMP'
        induction k with
        | zero => simpa using hMP'
        | succ m ih => rw [pow_succ', mul_assoc, ih, hMP']
      rw [pow_succ (M - P) (k + 1), sub_proj_pow_eq_pow_sub hMP hPM hPP (k + 1) (by omega),
        sub_mul, mul_sub, mul_sub, hMkP, hPM', hPP', sub_self, sub_zero, ← pow_succ]

/-- Exponential operator-norm decay `‖M^n - P‖ ≤ c * δ^n` (`0 < δ < 1`) for any operator `M`
uniformly power-convergent to `P`. -/
theorem exists_exp_decay_of_isUniformlyPowerConvergentTo {M P : X →L[ℂ] X}
    (hP : IsUniformlyPowerConvergentTo M P) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖M ^ n - P‖ ≤ c * δ ^ n := by
  have hP_strong : IsStronglyPowerConvergentTo M P := by
    rw [isStronglyPowerConvergentTo_iff]; intro x
    exact (ContinuousLinearMap.apply ℂ X x).continuous.tendsto P |>.comp
      (isUniformlyPowerConvergentTo_iff.mp hP)
  obtain ⟨hMP, hPM, hPP⟩ := comp_eq_of_isStronglyPowerConvergentTo hP_strong
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (isUniformlyPowerConvergentTo_iff.mp hP)
    (1 / 2) (by norm_num)
  let k₀ : ℕ := max 1 N₀
  have hk₀1 : 1 ≤ k₀ := le_max_left 1 N₀
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀1
  have hnorm_k₀ : ‖(M - P) ^ k₀‖ ≤ 1 / 2 := by
    rw [sub_proj_pow_eq_pow_sub hMP hPM hPP k₀ hk₀1]
    exact le_of_lt (by simpa [dist_eq_norm] using hN₀ k₀ (le_max_right 1 N₀))
  let δ : ℝ := (1 / 2 : ℝ) ^ (1 / (k₀ : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ_lt1 : δ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hk₀_pos)
  have hδ_pow : δ ^ k₀ = 1 / 2 := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hk₀_pos),
      Real.rpow_one]
  let B : ℝ := max 1 (‖M - P‖ + 1)
  let c : ℝ := 2 * B ^ k₀ + ‖(1 : X →L[ℂ] X) - P‖
  refine ⟨c, by positivity, δ, ⟨hδ_pos, hδ_lt1⟩, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, mul_one]; dsimp [c]; linarith [show 0 ≤ 2 * B ^ k₀ by positivity]
  · rw [← sub_proj_pow_eq_pow_sub hMP hPM hPP n hn]
    let q : ℕ := n / k₀
    let r : ℕ := n % k₀
    have hdiv : q * k₀ + r = n := by rw [mul_comm]; exact Nat.div_add_mod n k₀
    have hr_lt : r < k₀ := Nat.mod_lt n hk₀1
    have hrem_le : ‖(M - P) ^ r‖ ≤ B ^ k₀ := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, pow_zero]
        exact le_trans norm_one_clm_le_one (one_le_pow₀ (le_max_left 1 _))
      · calc ‖(M - P) ^ r‖ ≤ ‖M - P‖ ^ r := norm_pow_le' _ hr_pos
          _ ≤ B ^ r := pow_le_pow_left₀ (norm_nonneg _)
              (le_trans (by linarith) (le_max_right 1 _)) r
          _ ≤ B ^ k₀ := pow_le_pow_right₀ (le_max_left 1 _) hr_lt.le
    have hquot_le : ‖((M - P) ^ k₀) ^ q‖ ≤ (1 / 2 : ℝ) ^ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
      · rw [hq0, pow_zero, pow_zero]; exact norm_one_clm_le_one
      · exact le_trans (norm_pow_le' _ hq_pos)
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_k₀ q)
    have hhalf_le : (1 / 2 : ℝ) ^ q ≤ 2 * δ ^ n := by
      have hδ_r : δ ^ k₀ ≤ δ ^ r :=
        pow_le_pow_of_le_one hδ_pos.le hδ_lt1.le hr_lt.le
      calc (1 / 2 : ℝ) ^ q = 2 * ((δ ^ k₀) ^ q * δ ^ k₀) := by rw [hδ_pow]; ring
        _ ≤ 2 * ((δ ^ k₀) ^ q * δ ^ r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_r (by positivity))
              (by positivity)
        _ = 2 * δ ^ n := by rw [← pow_mul, ← pow_add, mul_comm k₀ q, hdiv]
    calc ‖(M - P) ^ n‖ = ‖((M - P) ^ k₀) ^ q * (M - P) ^ r‖ := by
          rw [← pow_mul, mul_comm k₀ q, ← pow_add, hdiv]
      _ ≤ ‖((M - P) ^ k₀) ^ q‖ * ‖(M - P) ^ r‖ := norm_mul_le _ _
      _ ≤ ((1 / 2 : ℝ) ^ q) * B ^ k₀ :=
          mul_le_mul hquot_le hrem_le (norm_nonneg _) (by positivity)
      _ ≤ (2 * δ ^ n) * B ^ k₀ := mul_le_mul_of_nonneg_right hhalf_le (by positivity)
      _ ≤ c * δ ^ n := by
          dsimp [c]; nlinarith [norm_nonneg ((1 : X →L[ℂ] X) - P), pow_pos hδ_pos n]

/-- Exponential operator-norm decay `‖S(γ) - P‖ ≤ c₁ * exp(-c₂ * γ)` (`c₁, c₂ > 0`) for any
complex-linear contraction `C₀`-semigroup uniformly mixing towards `P`. -/
theorem exists_exp_decay_of_isUniformlyMixingTo {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsUniformlyMixingTo S hS P) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ γ : ℝ≥0,
      ‖S.complexLinearOperator hS γ - P‖ ≤ c₁ * Real.exp (-c₂ * (γ : ℝ)) := by
  have hM1_unif : IsUniformlyPowerConvergentTo (S.complexLinearOperator hS 1) P := by
    rw [isUniformlyPowerConvergentTo_iff]
    have hcomp := (isUniformlyMixingTo_iff.mp hP).comp tendsto_natCast_atTop_atTop
    refine hcomp.congr fun n ↦ ?_
    rw [Function.comp_apply, complexLinearOperator_pow_eq, mul_one]
  have hP_strong : IsStronglyMixingTo S P := by
    rw [isStronglyMixingTo_iff]; intro x
    have h1 := ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto P).comp
      (isUniformlyMixingTo_iff.mp hP)
    have h2 : Tendsto (fun γ : ℝ ↦ S.complexLinearOperator hS γ.toNNReal x) atTop (𝓝 (P x)) :=
      h1.comp (Filter.tendsto_atTop_mono' atTop
        (eventually_atTop.mpr ⟨0, fun γ _ ↦ le_rfl⟩)
        (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
          ⟨(b : ℝ), fun γ hγ ↦ by exact_mod_cast le_trans hγ (Real.le_coe_toNNReal γ)⟩))
    refine h2.congr fun γ ↦ ?_
    rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_def]
  obtain ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, hdecay⟩ := exists_exp_decay_of_isUniformlyPowerConvergentTo
    hM1_unif
  let c₂ : ℝ := Real.log (1 / δ)
  have hc₂_pos : 0 < c₂ := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let c₁ : ℝ := (c + 1) / δ
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun γ ↦ ?_⟩
  let k : ℕ := ⌊(γ : ℝ)⌋₊
  have hk_le : (k : ℝ≥0) ≤ γ := by exact_mod_cast Nat.floor_le γ.2
  let r : ℝ≥0 := γ - (k : ℝ≥0)
  have hγ_split : γ = r + (k : ℝ≥0) := by rw [add_comm, add_tsub_cancel_of_le hk_le]
  have hSrP : (S.complexLinearOperator hS r).comp P = P :=
    (comp_eq_of_isStronglyMixingTo hS hP_strong r).1
  have hrew : S.complexLinearOperator hS γ - P =
      (S.complexLinearOperator hS r).comp ((S.complexLinearOperator hS 1) ^ k - P) := by
    rw [hγ_split, S.complexLinearOperator_add hS, complexLinearOperator_pow_eq, mul_one,
      ContinuousLinearMap.comp_sub, hSrP]
  have hδ_exp : δ ^ k ≤ (1 / δ) * Real.exp (-c₂ * (γ : ℝ)) := by
    have hlt : (γ : ℝ) - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (γ : ℝ)]
    have hexp_δ : δ = Real.exp (-c₂) := by
      dsimp [c₂]; rw [← Real.log_inv, one_div, inv_inv, Real.exp_log hδ0]
    calc δ ^ k = Real.exp (-(c₂ * (k : ℝ))) := by
          rw [hexp_δ, ← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(c₂ * ((γ : ℝ) - 1))) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp c₂ * Real.exp (-c₂ * (γ : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ = (1 / δ) * Real.exp (-c₂ * (γ : ℝ)) := by
          dsimp [c₂]; rw [Real.exp_log (one_div_pos.mpr hδ0)]
  rw [hrew]
  calc ‖(S.complexLinearOperator hS r).comp ((S.complexLinearOperator hS 1) ^ k - P)‖
      ≤ 1 * (c * δ ^ k) :=
        le_trans ((S.complexLinearOperator hS r).opNorm_comp_le _)
          (mul_le_mul (isContraction_iff.mp (isContraction_complexLinearOperator S hS r))
            (hdecay k) (norm_nonneg _) zero_le_one)
    _ ≤ (c + 1) * ((1 / δ) * Real.exp (-c₂ * (γ : ℝ))) := by
        rw [one_mul]; exact mul_le_mul (by linarith) hδ_exp (by positivity) (by positivity)
    _ = c₁ * Real.exp (-c₂ * (γ : ℝ)) := by dsimp [c₁]; ring

section Complete

variable [CompleteSpace X]

/-- Quantitative `O(log n / n)` operator-norm Zeno bound `‖zenoProd M L t n - effectiveZenoOp P L t‖
≤ C * log n / n` for all `n ≥ 2` when `M` is a contraction uniformly power-convergent to `P`. -/
theorem norm_zenoProd_sub_effectiveZenoOp_le_log_div {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsUniformlyPowerConvergentTo M P) (L : X →L[ℂ] X) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ‖zenoProd M L t n - effectiveZenoOp P L t‖ ≤ C * Real.log (n : ℝ) / (n : ℝ) := by
  have hP_strong : IsStronglyPowerConvergentTo M P := by
    rw [isStronglyPowerConvergentTo_iff]; intro x
    exact (ContinuousLinearMap.apply ℂ X x).continuous.tendsto P |>.comp
      (isUniformlyPowerConvergentTo_iff.mp hP)
  obtain ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, hdecay⟩ := exists_exp_decay_of_isUniformlyPowerConvergentTo hP
  obtain ⟨C₀, hC₀1, hzeno⟩ := norm_zenoProd_sub_effectiveZenoOp_le hM hP_strong L ht
  let A : X →L[ℂ] X := t • L
  have hP_contr : ‖P‖ ≤ 1 :=
    isContraction_iff.mp (isContraction_of_isStronglyPowerConvergentTo hM hP_strong)
  let c₂ : ℝ := Real.log (1 / δ)
  have hc₂_pos : 0 < c₂ := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := C₀ * ((c + 1) / Real.log 2 + 1 / c₂)
  refine ⟨max 1 K, le_max_left 1 K, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge
  let m₀ : ℕ := ⌊Real.log (n : ℝ) / c₂⌋₊ + 1
  have hm₀1 : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hspd_m₀ : ∀ l : ℕ, ‖A‖ ^ (-(l : ℤ)) * powerSpeed M P m₀ (((A * P) ^ l) x) ≤
      c * δ ^ m₀ * ‖x‖ := fun l ↦ by
    have hspd_pt : powerSpeed M P m₀ (((A * P) ^ l) x) ≤
        c * δ ^ m₀ * (‖A‖ ^ l * ‖x‖) := by
      rw [powerSpeed_def]; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      calc ‖(M ^ k - P) (((A * P) ^ l) x)‖
          ≤ ‖M ^ k - P‖ * ‖((A * P) ^ l) x‖ := (M ^ k - P).le_opNorm _
        _ ≤ (c * δ ^ k) * (‖A‖ ^ l * ‖x‖) :=
            mul_le_mul (hdecay k) (norm_mul_proj_pow_apply_le hP_contr A l x)
              (norm_nonneg _) (by positivity)
        _ ≤ (c * δ ^ m₀) * (‖A‖ ^ l * ‖x‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1.le hk) hc0)
              (by positivity)
    calc ‖A‖ ^ (-(l : ℤ)) * powerSpeed M P m₀ (((A * P) ^ l) x)
        ≤ (c * δ ^ m₀) * ((‖A‖ ^ (-(l : ℤ)) * ‖A‖ ^ l) * ‖x‖) :=
          le_trans (mul_le_mul_of_nonneg_left hspd_pt (zpow_nonneg (norm_nonneg A) _))
            (le_of_eq (by ring))
      _ ≤ (c * δ ^ m₀) * (1 * ‖x‖) := by
          gcongr; by_cases hA : ‖A‖ = 0
          · cases l <;> simp [hA]
          · rw [zpow_neg, zpow_natCast, inv_mul_cancel₀
              (ne_of_gt (pow_pos (lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)) l))]
      _ = c * δ ^ m₀ * ‖x‖ := by ring
  have hδ_m₀ : δ ^ m₀ ≤ 1 / (n : ℝ) := by
    have hgt : Real.log (n : ℝ) < c₂ * (m₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.log (n : ℝ) / c₂)
      dsimp [m₀]; rw [div_lt_iff₀ hc₂_pos] at hlt; push_cast; linarith
    have hexp_δ : δ = Real.exp (-c₂) := by
      dsimp [c₂]; rw [← Real.log_inv, one_div, inv_inv, Real.exp_log hδ0]
    calc δ ^ m₀ = Real.exp (-(c₂ * (m₀ : ℝ))) := by rw [hexp_δ, ← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  have hm₀_le : (m₀ : ℝ) ≤ (1 / c₂ + 1 / Real.log 2) * Real.log (n : ℝ) := by
    have hfl : (⌊Real.log (n : ℝ) / c₂⌋₊ : ℝ) ≤ Real.log (n : ℝ) / c₂ :=
      Nat.floor_le (by positivity)
    have h1_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    dsimp [m₀]; push_cast
    calc (⌊Real.log (n : ℝ) / c₂⌋₊ : ℝ) + 1
        ≤ Real.log (n : ℝ) / c₂ + Real.log (n : ℝ) / Real.log 2 := add_le_add hfl h1_le
      _ = (1 / c₂ + 1 / Real.log 2) * Real.log (n : ℝ) := by ring
  have hsSup_le : sSupZeno M P A n x (fun _ ↦ m₀) ≤
      ((c + 1) / Real.log 2 + 1 / c₂) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by
    rw [sSupZeno_def]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨l, rfl⟩; dsimp only; rw [zenoRateTerm_def]
    have h1_le : 1 / (n : ℝ) ≤ (1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
      calc 1 / (n : ℝ) ≤ (Real.log (n : ℝ) / Real.log 2) / (n : ℝ) := by gcongr
        _ = (1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hp1 : c * δ ^ m₀ * ‖x‖ ≤
        (c / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by
      calc c * δ ^ m₀ * ‖x‖ ≤ c * ((1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hδ_m₀ h1_le) hc0)
              (norm_nonneg x)
        _ = (c / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by ring
    have hp2 : (m₀ : ℝ) / (n : ℝ) * ‖x‖ ≤
        (1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by
      calc (m₀ : ℝ) / (n : ℝ) * ‖x‖
          ≤ ((1 / c₂ + 1 / Real.log 2) * Real.log (n : ℝ)) / (n : ℝ) * ‖x‖ := by gcongr
        _ = (1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by ring
    exact le_trans (add_le_add (hspd_m₀ l) le_rfl)
      (le_trans (add_le_add hp1 hp2) (le_of_eq (by ring)))
  calc ‖(zenoProd M L t n - effectiveZenoOp P L t) x‖
      ≤ C₀ * sSupZeno M P A n x (fun _ ↦ m₀) :=
        hzeno n hn1 x (fun _ ↦ m₀) (fun _ ↦ hm₀1) ⟨m₀, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    _ ≤ K * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by
        dsimp [K]
        calc C₀ * sSupZeno M P A n x (fun _ ↦ m₀)
            ≤ C₀ * (((c + 1) / Real.log 2 + 1 / c₂) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖) :=
              mul_le_mul_of_nonneg_left hsSup_le (le_trans zero_le_one hC₀1)
          _ = C₀ * ((c + 1) / Real.log 2 + 1 / c₂) * (Real.log (n : ℝ) / (n : ℝ)) * ‖x‖ := by
              ring
    _ ≤ max 1 K * Real.log (n : ℝ) / (n : ℝ) * ‖x‖ := by
        rw [mul_div_assoc]; gcongr; exact le_max_right 1 K

/-- Operator-norm Zeno convergence `lim_{n → ∞} ‖(M exp(t L / n))^n - exp(t P L P) P‖ = 0` when
`M` is a contraction uniformly power-convergent to `P`. -/
theorem tendsto_zenoProd_norm {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsUniformlyPowerConvergentTo M P) (L : X →L[ℂ] X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ zenoProd M L t n) atTop (𝓝 (effectiveZenoOp P L t)) := by
  obtain ⟨C, _, hbound⟩ := norm_zenoProd_sub_effectiveZenoOp_le_log_div hM hP L ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog : Tendsto (fun x : ℝ ↦ C * (Real.log x / x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h0
    simpa using h0.const_mul C
  have hlog_nat : Tendsto (fun n : ℕ ↦ C * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_div_assoc] using hlog.comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨2, hbound⟩) hlog_nat

/-- Quantitative `O(log γ / γ)` operator-norm strong damping bound
`‖exp(t (γ K + L)) - exp(t P L P) P‖ ≤ C * log γ / γ` for all `γ ≥ 2` when `S` is uniformly
mixing towards `P` and `t > 0`. -/
theorem norm_dampedEvolution_sub_effectiveZenoOp_le_log_div {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsUniformlyMixingTo S hS P) (L : X →L[ℂ] X)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 ≤ γ →
      ‖dampedEvolution S hS L γ t - effectiveZenoOp P L t‖ ≤ C * Real.log γ / γ := by
  have hP_strong : IsStronglyMixingTo S P := by
    rw [isStronglyMixingTo_iff]; intro x
    have h1 := ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto P).comp
      (isUniformlyMixingTo_iff.mp hP)
    have h2 : Tendsto (fun γ : ℝ ↦ S.complexLinearOperator hS γ.toNNReal x) atTop (𝓝 (P x)) :=
      h1.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
        ⟨(b : ℝ), fun γ hγ ↦ by exact_mod_cast le_trans hγ (Real.le_coe_toNNReal γ)⟩)
    refine h2.congr fun γ ↦ ?_
    rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_def]
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hdecay⟩ := exists_exp_decay_of_isUniformlyMixingTo hS hP
  obtain ⟨C₀, hC₀1, hdamp⟩ := norm_dampedEvolution_sub_effectiveZenoOp_le hS hP_strong L ht
  let A : X →L[ℂ] X := t • L
  have hP_contr : ‖P‖ ≤ 1 :=
    isContraction_iff.mp (isContraction_of_isStronglyMixingTo hS hP_strong)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := C₀ * (c₁ / Real.log 2 + 2 * (1 / c₂ + 1 / Real.log 2))
  refine ⟨max 1 K, le_max_left 1 K, fun γ hγ ↦ ?_⟩
  have hγ1 : 1 ≤ γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log γ := Real.log_le_log (by norm_num) hγ
  have hlog_pos : 0 < Real.log γ := lt_of_lt_of_le hlog2_pos hlog_ge
  let m₀ : ℕ := ⌊Real.log γ / c₂⌋₊ + 1
  have hm₀1 : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hspd_m₀ : ∀ l : ℕ, ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (m₀ : ℝ) (((A * P) ^ l) x) ≤
      c₁ * Real.exp (-c₂ * (m₀ : ℝ)) * ‖x‖ := fun l ↦ by
    have hspd_pt : mixingSpeed S P (m₀ : ℝ) (((A * P) ^ l) x) ≤
        c₁ * Real.exp (-c₂ * (m₀ : ℝ)) * (‖A‖ ^ l * ‖x‖) := by
      rw [mixingSpeed_def]; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      have hτ0 : 0 ≤ τ := le_trans (Nat.cast_nonneg m₀) hτ
      have hrew : S.realOperator τ (((A * P) ^ l) x) - P (((A * P) ^ l) x) =
          (S.complexLinearOperator hS τ.toNNReal - P) (((A * P) ^ l) x) := by
        rw [_root_.sub_apply, StronglyContinuousSemigroup.complexLinearOperator_apply,
          StronglyContinuousSemigroup.realOperator_def]
      dsimp only; rw [hrew]
      calc ‖(S.complexLinearOperator hS τ.toNNReal - P) (((A * P) ^ l) x)‖
          ≤ (c₁ * Real.exp (-c₂ * (τ.toNNReal : ℝ))) * (‖A‖ ^ l * ‖x‖) :=
            le_trans ((S.complexLinearOperator hS τ.toNNReal - P).le_opNorm _)
              (mul_le_mul (hdecay τ.toNNReal) (norm_mul_proj_pow_apply_le hP_contr A l x)
                (norm_nonneg _) (by positivity))
        _ ≤ (c₁ * Real.exp (-c₂ * (m₀ : ℝ))) * (‖A‖ ^ l * ‖x‖) := by
            rw [Real.coe_toNNReal τ hτ0]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₁_pos.le)
              (by positivity)
    calc ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (m₀ : ℝ) (((A * P) ^ l) x)
        ≤ (c₁ * Real.exp (-c₂ * (m₀ : ℝ))) * ((‖A‖ ^ (-(l : ℤ)) * ‖A‖ ^ l) * ‖x‖) :=
          le_trans (mul_le_mul_of_nonneg_left hspd_pt (zpow_nonneg (norm_nonneg A) _))
            (le_of_eq (by ring))
      _ ≤ (c₁ * Real.exp (-c₂ * (m₀ : ℝ))) * (1 * ‖x‖) := by
          gcongr; by_cases hA : ‖A‖ = 0
          · cases l <;> simp [hA]
          · rw [zpow_neg, zpow_natCast, inv_mul_cancel₀
              (ne_of_gt (pow_pos (lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)) l))]
      _ = c₁ * Real.exp (-c₂ * (m₀ : ℝ)) * ‖x‖ := by ring
  have hexp_m₀ : Real.exp (-c₂ * (m₀ : ℝ)) ≤ 1 / γ := by
    have hgt : Real.log γ < c₂ * (m₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.log γ / c₂)
      dsimp [m₀]; rw [div_lt_iff₀ hc₂_pos] at hlt; push_cast; linarith
    calc Real.exp (-c₂ * (m₀ : ℝ)) ≤ Real.exp (-Real.log γ) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / γ := by rw [Real.exp_neg, Real.exp_log hγ_pos, one_div]
  have hm₀_div : (m₀ : ℝ) / (⌊γ⌋₊ : ℝ) ≤
      2 * (1 / c₂ + 1 / Real.log 2) * (Real.log γ / γ) := by
    have hfl_m₀ : (⌊Real.log γ / c₂⌋₊ : ℝ) ≤ Real.log γ / c₂ := Nat.floor_le (by positivity)
    have h1_le : 1 ≤ Real.log γ / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have hm₀_num : (m₀ : ℝ) ≤ (1 / c₂ + 1 / Real.log 2) * Real.log γ := by
      dsimp [m₀]; push_cast
      calc (⌊Real.log γ / c₂⌋₊ : ℝ) + 1
          ≤ Real.log γ / c₂ + Real.log γ / Real.log 2 := add_le_add hfl_m₀ h1_le
        _ = (1 / c₂ + 1 / Real.log 2) * Real.log γ := by ring
    have hfl_ge : γ / 2 ≤ (⌊γ⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one γ
      have hfl2 : (2 : ℝ) ≤ (⌊γ⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hγ
      linarith
    have hfl_pos : (0 : ℝ) < (⌊γ⌋₊ : ℝ) := by linarith
    calc (m₀ : ℝ) / (⌊γ⌋₊ : ℝ)
        ≤ ((1 / c₂ + 1 / Real.log 2) * Real.log γ) / (γ / 2) :=
          div_le_div₀ (by positivity) hm₀_num (by positivity) hfl_ge
      _ = 2 * (1 / c₂ + 1 / Real.log 2) * (Real.log γ / γ) := by ring
  have hvSup_le : vSupDamp S P A γ x (fun _ ↦ m₀) ≤
      (c₁ / Real.log 2 + 2 * (1 / c₂ + 1 / Real.log 2)) * (Real.log γ / γ) * ‖x‖ := by
    rw [vSupDamp_def]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨l, rfl⟩; dsimp only; rw [dampRateTerm_def]
    have h1_le : 1 / γ ≤ (1 / Real.log 2) * (Real.log γ / γ) := by
      have h1 : 1 ≤ Real.log γ / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
      calc 1 / γ ≤ (Real.log γ / Real.log 2) / γ := by gcongr
        _ = (1 / Real.log 2) * (Real.log γ / γ) := by ring
    have hp1 : c₁ * Real.exp (-c₂ * (m₀ : ℝ)) * ‖x‖ ≤
        (c₁ / Real.log 2) * (Real.log γ / γ) * ‖x‖ := by
      calc c₁ * Real.exp (-c₂ * (m₀ : ℝ)) * ‖x‖
          ≤ c₁ * ((1 / Real.log 2) * (Real.log γ / γ)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_trans hexp_m₀ h1_le) hc₁_pos.le) (norm_nonneg x)
        _ = (c₁ / Real.log 2) * (Real.log γ / γ) * ‖x‖ := by ring
    have hp2 : (m₀ : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖ ≤
        2 * (1 / c₂ + 1 / Real.log 2) * (Real.log γ / γ) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hm₀_div (norm_nonneg x)
    exact le_trans (add_le_add (hspd_m₀ l) le_rfl)
      (le_trans (add_le_add hp1 hp2) (le_of_eq (by ring)))
  calc ‖(dampedEvolution S hS L γ t - effectiveZenoOp P L t) x‖
      ≤ C₀ * vSupDamp S P A γ x (fun _ ↦ m₀) :=
        hdamp γ hγ1 x (fun _ ↦ m₀) (fun _ ↦ hm₀1) ⟨m₀, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    _ ≤ K * (Real.log γ / γ) * ‖x‖ := by
        dsimp [K]
        calc C₀ * vSupDamp S P A γ x (fun _ ↦ m₀)
            ≤ C₀ * ((c₁ / Real.log 2 + 2 * (1 / c₂ + 1 / Real.log 2)) *
                (Real.log γ / γ) * ‖x‖) :=
              mul_le_mul_of_nonneg_left hvSup_le (le_trans zero_le_one hC₀1)
          _ = C₀ * (c₁ / Real.log 2 + 2 * (1 / c₂ + 1 / Real.log 2)) *
                (Real.log γ / γ) * ‖x‖ := by ring
    _ ≤ max 1 K * Real.log γ / γ * ‖x‖ := by
        rw [mul_div_assoc]; gcongr; exact le_max_right 1 K

/-- Operator-norm strong damping convergence `lim_{γ → ∞} ‖exp(t (γ K + L)) - exp(t P L P) P‖ = 0`
for `t > 0` when `S` is uniformly mixing towards `P`. -/
theorem tendsto_dampedEvolution_norm {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsUniformlyMixingTo S hS P) (L : X →L[ℂ] X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun γ : ℝ ↦ dampedEvolution S hS L γ t) atTop (𝓝 (effectiveZenoOp P L t)) := by
  obtain ⟨C, _, hbound⟩ := norm_dampedEvolution_sub_effectiveZenoOp_le_log_div hS hP L ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog : Tendsto (fun γ : ℝ ↦ C * Real.log γ / γ) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h0
    simpa only [mul_div_assoc, mul_zero] using h0.const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨2, hbound⟩) hlog

end Complete

end UniformZenoAndDamping

end Papers.arxiv_2409_06469

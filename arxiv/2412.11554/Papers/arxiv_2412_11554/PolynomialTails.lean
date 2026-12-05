module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v1),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_11554.Defs
public import Papers.arxiv_2412_11554.SupportInequalities
public import Papers.arxiv_2412_11554.TailRecovery

import PaperLib.Statistics.SampleCovariance.EntrywiseConcentration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2412_11554.OracleControl
import Papers.arxiv_2412_11554.PopulationAndUniqueness
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Polynomial-Tail Concentration, Corollaries A.6–A.7, and Threshold Erratum for ACCORD

This module verifies the general sample-covariance tail condition for random vectors with
bounded standardized `4m`-th moments, derives closed-form threshold and sample-size bounds,
formalizes elementwise/support recovery (Corollary A.6) and repaired sign consistency
(Corollary A.7), and constructs an explicit `2 × 2` continuous (`NullSingletonClass`), zero-mean
i.i.d. product-uniform counterexample refuting the un-repaired Corollary A.7 threshold omitting
`m ^ (2 + 1 / m)` from `arXiv:2412.11554v1`, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Matrix

section PolynomialTailFunctions

/-- Polynomial-tail decay constant
`polyTailCStar m M K_m = (m ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1))⁻¹`. -/
noncomputable def polyTailCStar (m : ℕ) (M K_m : ℝ) : ℝ :=
  ((m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1))⁻¹

/-- Definitional expansion of `polyTailCStar`. -/
theorem polyTailCStar_def (m : ℕ) (M K_m : ℝ) :
    polyTailCStar m M K_m =
      ((m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1))⁻¹ := by rfl

/-- Strict positivity of `polyTailCStar` for `1 ≤ m`, `0 < M`, and `0 ≤ K_m`. -/
theorem polyTailCStar_pos {m : ℕ} (hm : 1 ≤ m) {M K_m : ℝ} (hM : 0 < M) (hKm : 0 ≤ K_m) :
    0 < polyTailCStar m M K_m := by
  rw [polyTailCStar_def]; positivity

/-- Polynomial-tail rate function `f(n, δ) = polyTailCStar m M K_m * n ^ m * δ ^ (2 * m)`. -/
noncomputable def polyTailFun (m : ℕ) (M K_m : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  polyTailCStar m M K_m * (n : ℝ) ^ m * δ ^ (2 * m)

/-- Definitional expansion of `polyTailFun`. -/
theorem polyTailFun_def (m : ℕ) (M K_m : ℝ) (n : ℕ) (δ : ℝ) :
    polyTailFun m M K_m n δ = polyTailCStar m M K_m * (n : ℝ) ^ m * δ ^ (2 * m) := by rfl

/-- Pointwise evaluation of `polyTailFun`. -/
@[simp] theorem polyTailFun_apply (m : ℕ) (M K_m : ℝ) (n : ℕ) (δ : ℝ) :
    polyTailFun m M K_m n δ = polyTailCStar m M K_m * (n : ℝ) ^ m * δ ^ (2 * m) := by rfl

/-- Verification of `TailCondition` (with `v_inv = ⊤`) for independent vectors having uniformly
bounded standardized `4m`-th moments (`1 ≤ m`). -/
theorem tailCondition_of_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar : Matrix (Fin p) (Fin p) ℝ}
    {M K_m : ℝ} (hM : 0 < M) (hKm : 0 ≤ K_m)
    (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hdiag_pos : ∀ i : Fin p, 0 < SigmaStar i i)
    (hdiag_le : ∀ i : Fin p, SigmaStar i i ≤ M)
    (hmemLp : ∀ k : Fin n, ∀ i : Fin p, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k : Fin n, ∀ i : Fin p,
      ∫ ω, (X k ω i / Real.sqrt (SigmaStar i i)) ^ (4 * m) ∂μ ≤ K_m) :
    TailCondition μ X SigmaStar (polyTailFun m M K_m) ⊤ where
  v_inv_pos := by simp
  pos n' _ δ hδ := by
    have := polyTailCStar_pos hm hM hKm; rw [polyTailFun_def]; positivity
  continuousOn_delta n' _ :=
    ((continuous_const.mul (continuous_pow (2 * m))).congr
      fun _ ↦ (polyTailFun_def _ _ _ _ _).symm).continuousOn
  mono_delta n' _ a ha b _ hab := by
    simp only [polyTailFun_def]
    have := polyTailCStar_pos hm hM hKm; have := le_of_lt (Set.mem_Ioi.mp ha); gcongr
  tendsto_delta n' hn' := by
    rw [show polyTailFun m M K_m n' = fun δ ↦ (polyTailCStar m M K_m * (n' : ℝ) ^ m) *
        δ ^ (2 * m) from funext fun _ ↦ polyTailFun_def _ _ _ _ _]
    have hc : 0 < polyTailCStar m M K_m * (n' : ℝ) ^ m :=
      mul_pos (polyTailCStar_pos hm hM hKm) (pow_pos (Nat.cast_pos.mpr (by omega)) m)
    exact (Filter.tendsto_pow_atTop (by omega : 2 * m ≠ 0)).const_mul_atTop hc
  mono_n δ hδ a _ b _ hab := by
    simp only [polyTailFun_def]
    have := polyTailCStar_pos hm hM hKm; have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; gcongr
  tendsto_n δ hδ := by
    have h1 : Filter.Tendsto (fun n' : ℕ ↦ (n' : ℝ) ^ m) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact ((h1.const_mul_atTop (polyTailCStar_pos hm hM hKm)).atTop_mul_const
      (pow_pos hδ (2 * m))).congr fun _ ↦ (polyTailFun_def _ _ _ _ _).symm
  prob_le δ hδ _ i j := by
    have hconc := measureReal_abs_sampleSecondMoment_sub_ge_le_of_moment_bound hn hm hindep hcov
      hdiag_pos hdiag_le hmemLp hmom hδ i j
    refine hconc.trans_eq ?_
    rw [polyTailFun_def, polyTailCStar_def, mul_inv, mul_inv, inv_inv, div_eq_mul_inv]; ring

/-- Closed-form evaluation of `tailThreshold (polyTailFun m M K_m) n ((p : ℝ) ^ τ)`. -/
theorem tailThreshold_polyTailFun {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    {M K_m : ℝ} (hM : 0 < M) (hKm : 0 ≤ K_m) (τ : ℝ) :
    tailThreshold (polyTailFun m M K_m) n ((p : ℝ) ^ τ) =
      (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * 2 * M * (K_m + 1) ^ (1 / (2 * (m : ℝ))) *
        (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ) := by
  let δ₀ : ℝ := (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * 2 * M *
    (K_m + 1) ^ (1 / (2 * (m : ℝ))) * (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1_pos : 0 < K_m + 1 := by linarith
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hm_pow : ((m : ℝ) ^ (1 + 1 / (2 * (m : ℝ)))) ^ (2 * m) = (m : ℝ) ^ (2 * m + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
      show (1 + 1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hm_pos.ne'], Real.rpow_natCast]
  have hK_pow : ((K_m + 1) ^ (1 / (2 * (m : ℝ)))) ^ (2 * m) = K_m + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK1_pos.le,
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp [hm_pos.ne'],
      Real.rpow_one]
  have hp_pow : ((p : ℝ) ^ (τ / (2 * (m : ℝ)))) ^ (2 * m) = (p : ℝ) ^ τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      show (τ / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = τ by push_cast; field_simp [hm_pos.ne']]
  have hδ₀_pow : δ₀ ^ (2 * m) =
      (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) * (p : ℝ) ^ τ /
        (n : ℝ) ^ m := by
    have hn_pow : (Real.sqrt (n : ℝ)) ^ (2 * m) = (n : ℝ) ^ m := by
      rw [pow_mul, Real.sq_sqrt hn_pos.le]
    dsimp [δ₀]; rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hm_pow, hK_pow, hp_pow, hn_pow]
  have hval : polyTailFun m M K_m n δ₀ = (p : ℝ) ^ τ := by
    rw [polyTailFun_def, hδ₀_pow, polyTailCStar_def]
    have hden : (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) ≠ 0 := by
      positivity
    field_simp [hden, pow_ne_zero m hn_pos.ne']
  have hle_delta : ∀ δ : ℝ, 0 < δ → polyTailFun m M K_m n δ ≤ (p : ℝ) ^ τ → δ ≤ δ₀ := by
    intro δ _ hδ; have hle := hδ.trans_eq hval.symm; rw [polyTailFun_def, polyTailFun_def] at hle
    have hc := mul_pos (polyTailCStar_pos hm hM hKm) (pow_pos hn_pos m)
    exact le_of_pow_le_pow_left₀ (by omega : 2 * m ≠ 0) hδ₀_pos.le (le_of_mul_le_mul_left hle hc)
  rw [tailThreshold_def]
  exact le_antisymm (Real.sSup_le (fun δ hδ ↦ hle_delta δ hδ.1 hδ.2) hδ₀_pos.le)
    (le_csSup ⟨δ₀, fun δ hδ ↦ hle_delta δ hδ.1 hδ.2⟩ ⟨hδ₀_pos, hval.le⟩)

/-- Sample-size threshold implication `tailSampleBound (polyTailFun m M K_m) δ ((p : ℝ) ^ τ) < n`
from the closed-form lower bound on `n`. -/
theorem tailSampleBound_polyTailFun_lt {m n p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {M K_m δ : ℝ} (hM : 0 < M) (hKm : 0 ≤ K_m) (hδ : 0 < δ) (τ : ℝ)
    (hn_gt : 4 * (m : ℝ) ^ (2 + 1 / (m : ℝ)) * (K_m + 1) ^ (1 / (m : ℝ)) *
      M ^ 2 * δ⁻¹ ^ 2 * (p : ℝ) ^ (τ / (m : ℝ)) < (n : ℝ)) :
    tailSampleBound (polyTailFun m M K_m) δ ((p : ℝ) ^ τ) < n := by
  let n₀ : ℝ := 4 * (m : ℝ) ^ (2 + 1 / (m : ℝ)) * (K_m + 1) ^ (1 / (m : ℝ)) *
    M ^ 2 * δ⁻¹ ^ 2 * (p : ℝ) ^ (τ / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1_pos : 0 < K_m + 1 := by linarith
  have hn₀_pos : 0 < n₀ := by dsimp [n₀]; positivity
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hn₀_pos.trans hn_gt))
  have hm_pow : ((m : ℝ) ^ (2 + 1 / (m : ℝ))) ^ m = (m : ℝ) ^ (2 * m + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
      show (2 + 1 / (m : ℝ)) * (m : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hm_pos.ne'], Real.rpow_natCast]
  have hK_pow : ((K_m + 1) ^ (1 / (m : ℝ))) ^ m = K_m + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK1_pos.le,
      show (1 / (m : ℝ)) * (m : ℝ) = 1 by field_simp [hm_pos.ne'], Real.rpow_one]
  have hp_pow : ((p : ℝ) ^ (τ / (m : ℝ))) ^ m = (p : ℝ) ^ τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      show (τ / (m : ℝ)) * (m : ℝ) = τ by field_simp [hm_pos.ne']]
  have hn₀_pow : n₀ ^ m = (p : ℝ) ^ τ / (polyTailCStar m M K_m * δ ^ (2 * m)) := by
    dsimp [n₀]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hm_pow, hK_pow, hp_pow,
      show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
      ← pow_mul, ← pow_mul, inv_pow, polyTailCStar_def]
    have hden : (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) ≠ 0 := by
      positivity
    field_simp [hden, pow_ne_zero (2 * m) hδ.ne']
  refine tailSampleBound_lt_of_forall_lt hn1 fun n' _ hn' ↦ ?_
  rw [polyTailFun_def] at hn'
  have hcδ := mul_pos (polyTailCStar_pos hm hM hKm) (pow_pos hδ (2 * m))
  have hpow_le : (n' : ℝ) ^ m ≤ n₀ ^ m := by
    rw [hn₀_pow, le_div_iff₀ hcδ]
    linarith [show (n' : ℝ) ^ m * (polyTailCStar m M K_m * δ ^ (2 * m)) =
      polyTailCStar m M K_m * (n' : ℝ) ^ m * δ ^ (2 * m) by ring]
  exact Nat.cast_lt.mp ((le_of_pow_le_pow_left₀ (by omega : m ≠ 0) hn₀_pos.le hpow_le).trans_lt
    hn_gt)

end PolynomialTailFunctions

section PolynomialTailConsistency

/-- **Corollary A.6**: finite-sample elementwise estimation, precision
reconstruction, and support-inclusion consistency for ACCORD under bounded standardized `4m`-th
moments. -/
theorem accord_polynomial_tail_selection
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    {α τ K_m : ℝ} (hα : 0 < α) (hKm : 0 < K_m)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hmemLp : ∀ k : Fin n, ∀ i : Fin p, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k : Fin n, ∀ i : Fin p,
      ∫ ω, (X k ω i / Real.sqrt (SigmaStar i i)) ^ (4 * m) ∂μ ≤ K_m) :
    let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let lam := 20 * (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * (K_m + 1) ^ (1 / (2 * (m : ℝ))) * M *
      kappaOmega ΘStar * α⁻¹ * (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
    let err := 6 * (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * (K_m + 1) ^ (1 / (2 * (m : ℝ))) * M *
      kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) *
      (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
    let δ := accordConsistencyDelta SigmaStar ΘStar α
    4 * (m : ℝ) ^ (2 + 1 / (m : ℝ)) * (K_m + 1) ^ (1 / (m : ℝ)) *
        M ^ 2 * δ⁻¹ ^ 2 * (p : ℝ) ^ (τ / (m : ℝ)) < (n : ℝ) →
      1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
        let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
        (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧
          ∀ ΩHat, IsAccordEstimator S lam ΩHat →
            Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ err ∧
              Matrix.entryMaxNorm (ΩHat.diagPart * ΩHat - ΘStar) ≤
                (7 / 3 : ℝ) * kappaOmega ΘStar *
                  Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ∧
              matrixSupport ΩHat ⊆ matrixSupport ΘStar ∧
              ∀ i j : Fin p, err < |trueAccordParam ΘStar i j| → ΩHat i j ≠ 0} := by
  intro M lam err δ hn_gt
  have hdiag_pos : ∀ i : Fin p, 0 < SigmaStar i i := fun _ ↦ hSigma.diag_pos
  have hdiag_le : ∀ i : Fin p, SigmaStar i i ≤ M :=
    fun i ↦ Finset.le_sup' (fun k ↦ SigmaStar k k) (Finset.mem_univ i)
  have hM_pos : 0 < M := (hdiag_pos ⟨0, hp⟩).trans_le (hdiag_le ⟨0, hp⟩)
  have hδ_pos : 0 < δ := accordConsistencyDelta_pos hp hSigma hΘ hα
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (by positivity) hn_gt))
  have hTail := tailCondition_of_moment_bound hn1 hm hM_pos hKm.le hindep hcov hdiag_pos hdiag_le
    hmemLp hmom
  have hn_sb : tailSampleBound (polyTailFun m M K_m) (capByVInv δ ⊤) ((p : ℝ) ^ τ) < n := by
    rw [capByVInv_top]; exact tailSampleBound_polyTailFun_lt hm hp hM_pos hKm.le hδ_pos τ hn_gt
  have hgen := general_tail_consistency hp hSigma hΘ hInv hTail hα hIrrep hn_sb
  have hδBar := tailThreshold_polyTailFun hm hn1 hp hM_pos hKm.le τ
  have hlam_eq : (10 * kappaOmega ΘStar / α) *
      tailThreshold (polyTailFun m M K_m) n ((p : ℝ) ^ τ) = lam := by
    rw [hδBar]; dsimp [lam]; ring
  have herr_eq : (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)) *
      tailThreshold (polyTailFun m M K_m) n ((p : ℝ) ^ τ) = err := by
    rw [hδBar]; dsimp [err]; ring
  simpa only [hlam_eq, herr_eq] using hgen

/-- **Corollary A.7 (`\label{cor:sign_consistency}`, repaired)**: finite-sample exact support and
sign consistency for ACCORD under bounded standardized `4m`-th moments, restoring the
`m ^ (2 + 1 / m)` factor omitted from `draft/A1-proofs.tex:1135`. -/
theorem accord_polynomial_tail_sign_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    {α τ K_m : ℝ} (hα : 0 < α) (hKm : 0 < K_m)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hmemLp : ∀ k : Fin n, ∀ i : Fin p, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k : Fin n, ∀ i : Fin p,
      ∫ ω, (X k ω i / Real.sqrt (SigmaStar i i)) ^ (4 * m) ∂μ ≤ K_m) :
    let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let lam := 20 * (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * (K_m + 1) ^ (1 / (2 * (m : ℝ))) * M *
      kappaOmega ΘStar * α⁻¹ * (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
    let err := 6 * (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * (K_m + 1) ^ (1 / (2 * (m : ℝ))) * M *
      kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) *
      (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
    let δ := accordConsistencyDelta SigmaStar ΘStar α
    let δ' := min
      (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))) δ
    4 * (m : ℝ) ^ (2 + 1 / (m : ℝ)) * (K_m + 1) ^ (1 / (m : ℝ)) *
        M ^ 2 * (p : ℝ) ^ (τ / (m : ℝ)) / δ' ^ 2 < (n : ℝ) →
      1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
        let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
        (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧
          ∀ ΩHat, IsAccordEstimator S lam ΩHat →
            Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ err ∧
              matrixSupport ΩHat = matrixSupport ΘStar ∧
              ∀ i j : Fin p, Real.sign (ΩHat i j) = Real.sign (trueAccordParam ΘStar i j)} := by
  intro M lam err δ δ' hn_gt
  have hdiag_pos : ∀ i : Fin p, 0 < SigmaStar i i := fun _ ↦ hSigma.diag_pos
  have hdiag_le : ∀ i : Fin p, SigmaStar i i ≤ M :=
    fun i ↦ Finset.le_sup' (fun k ↦ SigmaStar k k) (Finset.mem_univ i)
  have hM_pos : 0 < M := (hdiag_pos ⟨0, hp⟩).trans_le (hdiag_le ⟨0, hp⟩)
  have hΘ_dom : ΘStar ∈ accordDom p := PosDef.mem_accordDom hΘ
  have hsupp_ne : (matrixSupport ΘStar).Nonempty :=
    ⟨(⟨0, hp⟩, ⟨0, hp⟩), mem_matrixSupport_iff.mpr (mem_accordDom_iff.mp hΘ_dom ⟨0, hp⟩).ne'⟩
  have hω_pos : 0 < omegaMin ΘStar := omegaMin_pos hΘ_dom hsupp_ne
  have hκΓ_pos : 0 < kappaGamma SigmaStar ΘStar := kappaGamma_pos hp hSigma hΘ
  have hκΩ_pos : 0 < kappaOmega ΘStar := kappaOmega_pos_of_posDef hp hΘ
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (accordConsistencyDelta_pos hp hSigma hΘ hα)
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (by positivity) hn_gt))
  have hTail := tailCondition_of_moment_bound hn1 hm hM_pos hKm.le hindep hcov hdiag_pos hdiag_le
    hmemLp hmom
  have hreq_eq : min ((3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))⁻¹ *
      (omegaMin ΘStar / 2)) (capByVInv δ ⊤) = δ' := by
    rw [capByVInv_top]; dsimp [δ']; congr 1; field_simp [hκΓ_pos.ne', hκΩ_pos.ne', hα.ne']; ring
  have hn_gt' : 4 * (m : ℝ) ^ (2 + 1 / (m : ℝ)) * (K_m + 1) ^ (1 / (m : ℝ)) *
      M ^ 2 * δ'⁻¹ ^ 2 * (p : ℝ) ^ (τ / (m : ℝ)) < (n : ℝ) := by
    refine hn_gt.trans_eq' ?_; rw [div_eq_mul_inv, ← inv_pow]; ring
  have hn_sb : tailSampleBound (polyTailFun m M K_m)
      (min ((3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))⁻¹ *
        (omegaMin ΘStar / 2)) (capByVInv δ ⊤)) ((p : ℝ) ^ τ) < n := by
    rw [hreq_eq]; exact tailSampleBound_polyTailFun_lt hm hp hM_pos hKm.le hδ'_pos τ hn_gt'
  have hgen := general_tail_sign_consistency hp hSigma hΘ hInv hTail hα hIrrep
    (half_pos hω_pos) (half_lt_self hω_pos) hn_sb
  have hδBar := tailThreshold_polyTailFun hm hn1 hp hM_pos hKm.le τ
  have hlam_eq : (10 * kappaOmega ΘStar / α) *
      tailThreshold (polyTailFun m M K_m) n ((p : ℝ) ^ τ) = lam := by
    rw [hδBar]; dsimp [lam]; ring
  have herr_eq : (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)) *
      tailThreshold (polyTailFun m M K_m) n ((p : ℝ) ^ τ) = err := by
    rw [hδBar]; dsimp [err]; ring
  simpa only [hlam_eq, herr_eq] using hgen

end PolynomialTailConsistency

section Erratum4Counterexample

private noncomputable def cexRho : ℝ := (1 / 10000 : ℝ)

private noncomputable def cexSigma : Matrix (Fin 2) (Fin 2) ℝ := !![1, cexRho; cexRho, 1]

private noncomputable def cexTheta : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - cexRho ^ 2)⁻¹ • !![1, -cexRho; -cexRho, 1]

private lemma cexRho_bounds : (0 : ℝ) < cexRho ∧ cexRho = 1 / 10000 ∧ cexRho < 1 / 2 := by
  dsimp [cexRho]; norm_num

private lemma cexTheta_mul_cexSigma : cexTheta * cexSigma = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cexTheta, cexSigma, cexRho, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma cexSigma_posDef : cexSigma.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [cexSigma]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, cexSigma, cexRho,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma cexTheta_posDef : cexTheta.PosDef := by
  have h : cexTheta = cexSigma⁻¹ := (Matrix.inv_eq_left_inv cexTheta_mul_cexSigma).symm
  rw [h]; exact Matrix.posDef_inv_iff.mpr cexSigma_posDef

private lemma cex_sup_diag :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin 2 ↦ cexSigma i i) = 1 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [cexSigma])
    ((Finset.le_sup' (fun i : Fin 2 ↦ cexSigma i i) (Finset.mem_univ 0)).trans_eq'
      (by simp [cexSigma]))

private lemma cex_support_univ (ij : Fin 2 × Fin 2) : ij ∈ matrixSupport cexTheta := by
  rw [mem_matrixSupport_iff]; rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [cexTheta, cexRho] <;> norm_num

private lemma cex_irrep : IrrepresentabilityCondition cexSigma cexTheta (1 / 2 : ℝ) := by
  rw [irrepresentabilityCondition_iff, linftyOpNorm_le_iff (by norm_num)]
  rintro ⟨⟨a, b⟩, hab⟩; exact absurd (cex_support_univ (a, b)) hab

private lemma cex_sqrt_one_sub_bounds :
    (999 / 1000 : ℝ) ≤ Real.sqrt (1 - cexRho ^ 2) ∧ Real.sqrt (1 - cexRho ^ 2) ≤ 1 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num [cexRho]), Real.sqrt_le_one.mpr (by norm_num [cexRho])⟩

private lemma cex_trueAccordParam_entries :
    let s := Real.sqrt (1 - cexRho ^ 2)
    trueAccordParam cexTheta 0 0 = s⁻¹ ∧ trueAccordParam cexTheta 1 1 = s⁻¹ ∧
      trueAccordParam cexTheta 0 1 = -cexRho * s⁻¹ ∧
      trueAccordParam cexTheta 1 0 = -cexRho * s⁻¹ := by
  intro s
  have hs_pos : 0 < s := by linarith [cex_sqrt_one_sub_bounds.1]
  have hs2 : s ^ 2 = 1 - cexRho ^ 2 := Real.sq_sqrt (by norm_num [cexRho])
  have hsqrt_inv : ∀ i : Fin 2, (Real.sqrt (cexTheta i i))⁻¹ = s := fun i ↦ by
    have hdiag : cexTheta i i = (1 - cexRho ^ 2)⁻¹ := by fin_cases i <;> simp [cexTheta]
    rw [hdiag, Real.sqrt_inv, inv_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trueAccordParam_apply, hsqrt_inv 0, show cexTheta 0 0 = (1 - cexRho ^ 2)⁻¹ by
      simp [cexTheta], ← hs2]; field_simp [hs_pos.ne']
  · rw [trueAccordParam_apply, hsqrt_inv 1, show cexTheta 1 1 = (1 - cexRho ^ 2)⁻¹ by
      simp [cexTheta], ← hs2]; field_simp [hs_pos.ne']
  · rw [trueAccordParam_apply, hsqrt_inv 0, show cexTheta 0 1 = -cexRho * (1 - cexRho ^ 2)⁻¹ by
      simp [cexTheta]; ring, ← hs2]; field_simp [hs_pos.ne']
  · rw [trueAccordParam_apply, hsqrt_inv 1, show cexTheta 1 0 = -cexRho * (1 - cexRho ^ 2)⁻¹ by
      simp [cexTheta]; ring, ← hs2]; field_simp [hs_pos.ne']

private lemma cex_kappaOmega_bounds :
    (1 : ℝ) ≤ kappaOmega cexTheta ∧ kappaOmega cexTheta ≤ 101 / 100 := by
  let s := Real.sqrt (1 - cexRho ^ 2)
  have hs1 : (999 / 1000 : ℝ) ≤ s := cex_sqrt_one_sub_bounds.1
  have hs2 : s ≤ 1 := cex_sqrt_one_sub_bounds.2
  have hs_pos : 0 < s := by linarith
  obtain ⟨h00, h11, h01, h10⟩ := cex_trueAccordParam_entries
  have hneg : -cexRho * s⁻¹ < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr cexRho_bounds.1) (inv_pos.mpr hs_pos)
  have hrow : ∀ i : Fin 2,
      (∑ j : Fin 2, |trueAccordParam cexTheta i j|) = (1 + cexRho) * s⁻¹ := fun i ↦ by
    rw [Fin.sum_univ_two]; fin_cases i <;> dsimp
    · rw [h00, h01, abs_of_pos (inv_pos.mpr hs_pos), abs_of_neg hneg]; ring
    · rw [h10, h11, abs_of_pos (inv_pos.mpr hs_pos), abs_of_neg hneg]; ring
  have hval : kappaOmega cexTheta = (1 + cexRho) / s := by
    apply le_antisymm
    · rw [kappaOmega_def, linftyOpNorm_le_iff
        (div_nonneg (by linarith [cexRho_bounds.1]) hs_pos.le)]
      intro i; rw [hrow i, div_eq_mul_inv]
    · rw [div_eq_mul_inv, ← hrow 0, kappaOmega_def]; exact sum_abs_row_le_linftyOpNorm _ 0
  rw [hval]
  refine ⟨(one_le_div hs_pos).mpr (by linarith [cexRho_bounds.1]),
    (div_le_iff₀ hs_pos).mpr (by rw [cexRho_bounds.2.1]; linarith)⟩

private lemma cex_gammaOne_le_one : gammaOne cexTheta ≤ 1 := by
  have hsq : gammaOne cexTheta ^ 2 ≤ 1 := by
    simpa [cex_sup_diag] using gammaOne_sq_le_sup_diag_cov (by omega : 1 ≤ 2) cexTheta_posDef
      cexTheta_mul_cexSigma
  nlinarith [gammaOne_nonneg cexTheta]

private lemma cex_omegaMin_bounds :
    cexRho ≤ omegaMin cexTheta ∧ omegaMin cexTheta ≤ (101 / 100 : ℝ) * cexRho := by
  let s := Real.sqrt (1 - cexRho ^ 2)
  have hs1 : (999 / 1000 : ℝ) ≤ s := cex_sqrt_one_sub_bounds.1
  have hs2 : s ≤ 1 := cex_sqrt_one_sub_bounds.2
  have hs_pos : 0 < s := by linarith
  obtain ⟨h00, h11, h01, h10⟩ := cex_trueAccordParam_entries
  have hneg : -cexRho * s⁻¹ < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr cexRho_bounds.1) (inv_pos.mpr hs_pos)
  have habs01 : |trueAccordParam cexTheta 0 1| = cexRho * s⁻¹ := by
    rw [h01, abs_of_neg hneg]; ring
  have habs10 : |trueAccordParam cexTheta 1 0| = cexRho * s⁻¹ := by
    rw [h10, abs_of_neg hneg]; ring
  have hle_01 : omegaMin cexTheta ≤ cexRho * s⁻¹ :=
    habs01 ▸ omegaMin_le_abs_of_mem (cex_support_univ (0, 1))
  have hge_01 : cexRho * s⁻¹ ≤ omegaMin cexTheta := by
    have hne : (matrixSupport cexTheta).Nonempty := ⟨(0, 1), cex_support_univ (0, 1)⟩
    rw [omegaMin_of_nonempty hne, Finset.le_inf'_iff]
    rintro ⟨i, j⟩ _; fin_cases i <;> fin_cases j <;> dsimp
    · rw [h00, abs_of_pos (inv_pos.mpr hs_pos)]
      exact mul_le_of_le_one_left (inv_pos.mpr hs_pos).le (by rw [cexRho_bounds.2.1]; norm_num)
    · rw [habs01]
    · rw [habs10]
    · rw [h11, abs_of_pos (inv_pos.mpr hs_pos)]
      exact mul_le_of_le_one_left (inv_pos.mpr hs_pos).le (by rw [cexRho_bounds.2.1]; norm_num)
  rw [← div_eq_mul_inv] at hge_01 hle_01
  refine ⟨le_trans ((le_div_iff₀ hs_pos).mpr (by nlinarith [cexRho_bounds.1])) hge_01,
    hle_01.trans ((div_le_iff₀ hs_pos).mpr (by rw [cexRho_bounds.2.1]; linarith))⟩

private lemma cex_kappaGamma_upper : kappaGamma cexSigma cexTheta ≤ 101 / 100 := by
  let S_supp := matrixSupport cexTheta
  let ΩStar := trueAccordParam cexTheta
  let A := submatrixSS (accordPopHessian cexSigma ΩStar) S_supp
  have hDom := PosDef.mem_accordDom cexTheta_posDef
  have hΩDom := trueAccordParam_mem_accordDom hDom
  have hSymmS : cexSigma.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [cexSigma]
  have hSymmΘ : cexTheta.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [cexTheta]
  have hSupp_swap : ∀ ij : Fin 2 × Fin 2, ij.swap ∈ S_supp ↔ ij ∈ S_supp :=
    mem_matrixSupport_swap_iff_of_isSymm hSymmΘ
  have hA_unit : IsUnit A := isUnit_submatrixSS_accordPopHessian cexSigma_posDef hΩDom S_supp
  have hΩ_sq : ∀ i : Fin 2, ((ΩStar i i)⁻¹) ^ 2 = 1 - cexRho ^ 2 := fun i ↦ by
    have hdiag : cexTheta i i = (1 - cexRho ^ 2)⁻¹ := by fin_cases i <;> simp [cexTheta]
    rw [show ΩStar i i = trueAccordParam cexTheta i i from rfl, trueAccordParam_def,
      accordTransform_apply_self hDom i, inv_pow,
      Real.sq_sqrt (mem_accordDom_iff.mp hDom i).le, hdiag, inv_inv]
  rw [kappaGamma_def, linftyOpNorm_le_iff (by norm_num)]
  intro u
  let sgn : S_supp → ℝ := fun v ↦ if 0 ≤ A⁻¹ u v then 1 else -1
  let E : Matrix (Fin 2) (Fin 2) ℝ := unvecColMajorS S_supp sgn
  let Δ : Matrix (Fin 2) (Fin 2) ℝ := unvecColMajorS S_supp (A⁻¹ *ᵥ sgn)
  have hsum_eq : (∑ v : S_supp, |A⁻¹ u v|) = (A⁻¹ *ᵥ sgn) u := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [sgn]; split_ifs with hv <;>
      [rw [abs_of_nonneg hv, mul_one]; rw [abs_of_neg (lt_of_not_ge hv), mul_neg_one]]
  have hE_le : ∀ i j : Fin 2, |E i j| ≤ 1 := fun i j ↦ by
    simp only [E, unvecColMajorS_apply, sgn]; split_ifs <;> norm_num
  have hmul : A *ᵥ vecColMajorS S_supp Δ = vecColMajorS S_supp E := by
    simp only [Δ, E, vecColMajorS_unvecColMajorS, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit), Matrix.one_mulVec]
  have hzero : ∀ ij, ij ∉ S_supp → Δ ij.1 ij.2 = 0 :=
    fun ⟨i, j⟩ hij ↦ absurd (cex_support_univ (i, j)) hij
  rw [submatrixSS_mulVec_vecColMajorS _ S_supp hSupp_swap hzero,
    accordPopHessian_mulVec_vecColMajor hSymmS Δ] at hmul
  have hentry : ∀ i j : Fin 2,
      (Δ * cexSigma + ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹) i j = E i j :=
    fun i j ↦ by
      have h := congr_fun hmul ⟨(j, i), cex_support_univ (j, i)⟩
      simpa [vecColMajorS_apply, vecColMajor_apply] using h
  have hdiag_mul : ∀ i j : Fin 2,
      (ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹) i j =
        if i = j then ((ΩStar i i)⁻¹) ^ 2 * Δ i i else 0 := fun i j ↦ by
    rw [inv_diagPart_of_mem_accordDom hΩDom, Matrix.diagPart_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Matrix.diag_apply]; dsimp [ΩStar]; ring
    · simp [hij]
  have h00 := hentry 0 0; have h01 := hentry 0 1; have h10 := hentry 1 0; have h11 := hentry 1 1
  simp only [Matrix.add_apply, hdiag_mul, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
    add_zero, Matrix.mul_apply, Fin.sum_univ_two, cexSigma, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h10 h11
  rw [hΩ_sq 0] at h00; rw [hΩ_sq 1] at h11
  have hE := fun i j ↦ abs_le.mp (hE_le i j)
  have hΔ00 : |Δ 0 0| ≤ 51 / 100 := by
    have heq : (2 - 2 * cexRho ^ 2) * Δ 0 0 = E 0 0 - cexRho * E 0 1 := by rw [← h00, ← h01]; ring
    rw [cexRho_bounds.2.1] at heq; rw [abs_le]
    constructor <;> linarith [(hE 0 0).1, (hE 0 0).2, (hE 0 1).1, (hE 0 1).2]
  have hΔ01 : |Δ 0 1| ≤ 101 / 100 := by
    have h0 := abs_le.mp hΔ00; rw [cexRho_bounds.2.1] at h01; rw [abs_le]
    constructor <;> linarith [(hE 0 1).1, (hE 0 1).2]
  have hΔ11 : |Δ 1 1| ≤ 51 / 100 := by
    have heq : (2 - 2 * cexRho ^ 2) * Δ 1 1 = E 1 1 - cexRho * E 1 0 := by rw [← h11, ← h10]; ring
    rw [cexRho_bounds.2.1] at heq; rw [abs_le]
    constructor <;> linarith [(hE 1 1).1, (hE 1 1).2, (hE 1 0).1, (hE 1 0).2]
  have hΔ10 : |Δ 1 0| ≤ 101 / 100 := by
    have h1 := abs_le.mp hΔ11; rw [cexRho_bounds.2.1] at h10; rw [abs_le]
    constructor <;> linarith [(hE 1 0).1, (hE 1 0).2]
  have hΔ_entry : (A⁻¹ *ᵥ sgn) u = Δ u.1.2 u.1.1 := by simp [Δ]
  rw [hsum_eq, hΔ_entry]; rcases u with ⟨⟨a, b⟩, _⟩; fin_cases a <;> fin_cases b <;> dsimp
  · exact (le_abs_self _).trans (hΔ00.trans (by norm_num))
  · exact (le_abs_self _).trans hΔ10
  · exact (le_abs_self _).trans hΔ01
  · exact (le_abs_self _).trans (hΔ11.trans (by norm_num))

private lemma cex_rpow_2_1_20 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 11 / 10 := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma cex_entry01_eq_zero_of_good {S ΩHat : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (hS00 : 3 / 4 ≤ S 0 0) (hS11 : 3 / 4 ≤ S 1 1) (hS10 : S 1 0 = S 0 1)
    (hS01_lo : 0 < S 0 1) (hS01_hi : S 0 1 < 2 * cexRho)
    {lam : ℝ} (hlam : 4 * cexRho ≤ lam) (hEst : IsAccordEstimator S lam ΩHat) :
    ΩHat 0 1 = 0 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by have := cexRho_bounds.1; positivity) hlam
  obtain ⟨Z, hKKT⟩ := (isAccordEstimator_iff_exists_kkt hS hlam_pos.le).mp hEst
  rcases isAccordKKT_iff.mp hKKT with ⟨hDom, hSub, hEq⟩
  let a := ΩHat 0 0; let b := ΩHat 0 1; let r := S 0 1
  have ha_pos : 0 < a := mem_accordDom_iff.mp hDom 0
  have hS11_pos : 0 < S 1 1 := by linarith
  have hZ00 : Z 0 0 = 1 := by
    rw [(memEntryL1Subdiff_iff.mp hSub 0 0).1 ha_pos.ne', Real.sign_of_pos ha_pos]
  have hEq00 := congr_fun (congr_fun hEq 0) 0; have hEq01 := congr_fun (congr_fun hEq 0) 1
  simp only [Matrix.add_apply, Matrix.neg_apply, inv_diagPart_apply hDom, ↓reduceIte,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    hS10, hZ00] at hEq00 hEq01
  change -(a⁻¹) + (a * S 0 0 + b * r) + lam * 1 = 0 at hEq00
  have heq_a : -1 + a ^ 2 * S 0 0 + a * b * r + lam * a = 0 := by
    have h := congrArg (fun t ↦ a * t) hEq00
    simp only [mul_zero, mul_add, mul_neg] at h; rw [mul_inv_cancel₀ ha_pos.ne'] at h; linarith
  change (-(if (0 : Fin 2) = 1 then a⁻¹ else 0)) +
      (a * r + b * S 1 1) + lam * Z 0 1 = 0 at hEq01
  simp only [Fin.zero_ne_one, ↓reduceIte, neg_zero, zero_add] at hEq01
  by_contra hb_ne
  rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · rw [(memEntryL1Subdiff_iff.mp hSub 0 1).1 hb_ne, Real.sign_of_neg hb_neg] at hEq01
    have hb_eq : b = (lam - a * r) / S 1 1 := by
      apply eq_div_of_mul_eq hS11_pos.ne'; linarith
    have ha_eq : a ^ 2 * (S 0 0 - r ^ 2 / S 1 1) + lam * a * (1 + r / S 1 1) = 1 := by
      rw [hb_eq] at heq_a
      have hne : S 1 1 ≠ 0 := hS11_pos.ne'
      field_simp at heq_a ⊢; linarith
    have hr_le : r ≤ 1 / 4 :=
      hS01_hi.le.trans (by rw [cexRho_bounds.2.1]; norm_num : 2 * cexRho ≤ 1 / 4)
    have hr2_le : r ^ 2 / S 1 1 ≤ 1 / 4 := (div_le_iff₀ hS11_pos).mpr (by nlinarith)
    have hcoeff_ge : (1 / 2 : ℝ) ≤ S 0 0 - r ^ 2 / S 1 1 := by linarith
    have ha_sq_lt : a ^ 2 < 2 := by
      have : 0 < lam * a * (1 + r / S 1 1) := by positivity
      nlinarith
    have hlam_lt : lam < a * r := by
      have : b * S 1 1 < 0 := mul_neg_of_neg_of_pos hb_neg hS11_pos
      linarith
    nlinarith [show a < 2 by nlinarith]
  · rw [(memEntryL1Subdiff_iff.mp hSub 0 1).1 hb_ne, Real.sign_of_pos hb_pos] at hEq01
    have har : 0 < a * r := mul_pos ha_pos hS01_lo
    have hbr : 0 < b * S 1 1 := mul_pos hb_pos hS11_pos
    change a * r + b * S 1 1 + lam * 1 = 0 at hEq01; linarith

private lemma cex_pair_pmf_sum :
    (∑ b : Bool × Bool, (if b.1 == b.2 then ENNReal.ofReal ((1 + cexRho) / 4)
      else ENNReal.ofReal ((1 - cexRho) / 4))) = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [beq_self_eq_true, ↓reduceIte, Bool.true_beq, Bool.false_beq, Bool.not_true,
    Bool.false_eq_true]
  have h0 : (0 : ℝ) ≤ (1 + cexRho) / 4 := by linarith [cexRho_bounds.1]
  have h1 : (0 : ℝ) ≤ (1 - cexRho) / 4 := by linarith [cexRho_bounds.2.2]
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add h1 h0,
    ← ENNReal.ofReal_add (add_nonneg h0 h1) (add_nonneg h1 h0)]
  norm_num [cexRho]

private noncomputable def cexPairPMF : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun b : Bool × Bool ↦ if b.1 == b.2 then ENNReal.ofReal ((1 + cexRho) / 4)
      else ENNReal.ofReal ((1 - cexRho) / 4))
    cex_pair_pmf_sum

private def cexVecOfPair (b : Bool × Bool) : Fin 2 → ℝ :=
  fun j ↦ if (if j = 0 then b.1 else b.2) then 1 else -1

private lemma cexVecOfPair_sq (b : Bool × Bool) (j : Fin 2) : cexVecOfPair b j ^ 2 = 1 := by
  fin_cases j <;> cases b.1 <;> cases b.2 <;> simp [cexVecOfPair]

private lemma cex_integral_pair_eval (f : Bool × Bool → ℝ) :
    ∫ b : Bool × Bool, f b ∂cexPairPMF.toMeasure =
      ((1 + cexRho) / 4) * f (true, true) + ((1 - cexRho) / 4) * f (true, false) +
        ((1 - cexRho) / 4) * f (false, true) + ((1 + cexRho) / 4) * f (false, false) := by
  have h0 : (0 : ℝ) ≤ (1 + cexRho) / 4 := by linarith [cexRho_bounds.1]
  have h1 : (0 : ℝ) ≤ (1 - cexRho) / 4 := by linarith [cexRho_bounds.2.2]
  have hreal : ∀ b : Bool × Bool, cexPairPMF.toMeasure.real {b} =
      if b.1 == b.2 then (1 + cexRho) / 4 else (1 - cexRho) / 4 := fun b ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton cexPairPMF b (measurableSet_singleton b)]
    dsimp [cexPairPMF]
    split_ifs <;> [exact ENNReal.toReal_ofReal h0; exact ENNReal.toReal_ofReal h1]
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [hreal, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool, beq_self_eq_true,
    Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma cex_delta_ge :
    (1 / (50000 * (maxRowDegree cexTheta : ℝ)) : ℝ) ≤
      accordConsistencyDelta cexSigma cexTheta (1 / 2) := by
  have hγ := cex_gammaOne_le_one; have hκΩ := cex_kappaOmega_bounds
  have hκΓ_le := cex_kappaGamma_upper
  have hγ_pos := gammaOne_pos_of_posDef (by omega : 1 ≤ 2) cexTheta_posDef
  have hκΓ_pos := kappaGamma_pos (by omega : 1 ≤ 2) cexSigma_posDef cexTheta_posDef
  have hd_ge : (1 : ℝ) ≤ (maxRowDegree cexTheta : ℝ) := by
    exact_mod_cast maxRowDegree_pos_of_posDef (by omega : 1 ≤ 2) cexTheta_posDef
  have hκΩ_pos : 0 < kappaOmega cexTheta := by linarith [hκΩ.1]
  have hγ3 : gammaOne cexTheta ^ 3 ≤ 1 :=
    (pow_le_pow_left₀ hγ_pos.le hγ 3).trans_eq (one_pow 3)
  rw [accordConsistencyDelta_def]
  refine le_min ?_ ?_
  · let D₁ := 3 * kappaGamma cexSigma cexTheta * kappaOmega cexTheta * (1 + 10 / (1 / 2 : ℝ))
    have hden_pos : 0 < D₁ := by dsimp [D₁]; positivity
    have hden_le : D₁ ≤ 252 := by dsimp [D₁]; nlinarith
    rw [le_div_iff₀ hden_pos]
    have hprod : 1 / (50000 * (maxRowDegree cexTheta : ℝ)) * D₁ ≤
        1 / (6 * (maxRowDegree cexTheta : ℝ)) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    refine hprod.trans (le_min (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (le_min (one_div_le_one_div_of_le (by positivity) (by nlinarith)) ?_))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hκΩ.1]
  · let D₂ := 27 * gammaOne cexTheta ^ 3 * kappaGamma cexSigma cexTheta ^ 2 *
      kappaOmega cexTheta * (1 + 10 / (1 / 2 : ℝ)) ^ 2
    have hκ2 : kappaGamma cexSigma cexTheta ^ 2 ≤ 4 := by nlinarith
    have h1 : gammaOne cexTheta ^ 3 * kappaGamma cexSigma cexTheta ^ 2 ≤ 4 := by nlinarith
    have hden_pos : 0 < D₂ := by dsimp [D₂]; positivity
    have hden_le : D₂ ≤ 100000 := by dsimp [D₂]; nlinarith
    rw [le_div_iff₀ hden_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith

private noncomputable def cexUMeas : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)

private lemma cexUMeas_lt : -Real.sqrt 3 < Real.sqrt 3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma cexUMeas_isProbability : IsProbabilityMeasure cexUMeas :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure cexUMeas_lt

private lemma cexUMeas_singleton (y : ℝ) : cexUMeas {y} = 0 := by
  rw [cexUMeas, TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

private lemma cexUMeas_integral_id : ∫ u : ℝ, u ∂cexUMeas = 0 := by
  rw [cexUMeas, TauCeti.Probability.integral_id_uniformMeasure cexUMeas_lt]; ring

private lemma cexUMeas_integral_sq : ∫ u : ℝ, u ^ 2 ∂cexUMeas = 1 := by
  have := cexUMeas_isProbability
  have hvar : variance id cexUMeas = (Real.sqrt 3 - -Real.sqrt 3) ^ 2 / 12 :=
    TauCeti.Probability.variance_id_uniformMeasure cexUMeas_lt
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, cexUMeas_integral_id, sub_zero] at hvar
  rw [hvar]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 4 * Real.sqrt 3 ^ 2 by ring]

private lemma cexUMeas_ae_mem_Ioc : ∀ᵐ u ∂cexUMeas, u ∈ Set.Ioc (-Real.sqrt 3) (Real.sqrt 3) :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure

private lemma cexUMeas_ae_abs_le : ∀ᵐ u ∂cexUMeas, |u| ≤ Real.sqrt 3 :=
  cexUMeas_ae_mem_Ioc.mono fun _ hu ↦ abs_le.mpr ⟨hu.1.le, hu.2⟩

private def cexVecOfBU (p : (Bool × Bool) × ℝ) (j : Fin 2) : ℝ :=
  p.2 * cexVecOfPair p.1 j

private lemma measurable_cexVecOfBU : Measurable cexVecOfBU :=
  measurable_pi_iff.mpr fun j ↦
    measurable_snd.mul
      ((Measurable.of_discrete (f := fun b : Bool × Bool ↦ cexVecOfPair b j)).comp
        measurable_fst)

private lemma cex_nullSingletonClass :
    NullSingletonClass ((cexPairPMF.toMeasure.prod cexUMeas).map cexVecOfBU) := by
  have := cexUMeas_isProbability
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply measurable_cexVecOfBU (measurableSet_singleton y)]
  have hsub : cexVecOfBU ⁻¹' {y} ⊆
      (Set.univ : Set (Bool × Bool)) ×ˢ ({y 0, -y 0} : Set ℝ) := by
    rintro ⟨b, u⟩ hp
    have hp0 : cexVecOfBU (b, u) 0 = y 0 := congr_fun hp 0
    refine ⟨Set.mem_univ b, ?_⟩
    dsimp [cexVecOfBU, cexVecOfPair] at hp0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases hb : b.1
    · simp only [↓reduceIte, hb, Bool.false_eq_true, mul_neg, mul_one] at hp0
      right; linarith
    · simp only [↓reduceIte, hb, mul_one] at hp0
      left; linarith
  have hle := measure_mono (μ := cexPairPMF.toMeasure.prod cexUMeas) hsub
  rw [Measure.prod_prod] at hle
  have hu0 : cexUMeas ({y 0, -y 0} : Set ℝ) = 0 := by
    rw [Set.insert_eq]
    have hle_u := measure_union_le (μ := cexUMeas) {y 0} {-y 0}
    rw [cexUMeas_singleton (y 0), cexUMeas_singleton (-y 0), add_zero] at hle_u
    exact le_antisymm hle_u zero_le
  rw [hu0, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- **Erratum 4 (`Corollary A.7`, `draft/A1-proofs.tex:1135`)**: omitting `m ^ (2 + 1 / m)` from
the polynomial-tail sign-consistency sample-size threshold renders the claim false even for a
continuous (`NullSingletonClass`) zero-mean i.i.d. law. At `p = 2, τ = 4, α = 1/2, ρ = 10⁻⁴`,
choosing `d = maxRowDegree cexTheta` (`= 2`), `m = 1000 * d`, `K_m = 9 ^ m`, and
`n = 2 * 10¹⁴ * d²` with a product-uniform-and-Rademacher law, the un-repaired threshold holds yet
`λ > 10 ρ` forces `ΩHat 0 1 = 0` on an event of measure `> 3/4`, refuting sign recovery with
probability `≥ 3/4`. -/
theorem not_corollary_a7_without_m_pow :
    ∃ (p m n : ℕ) (hp : 1 ≤ p) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ν : Measure (Fin p → ℝ)) (_ : IsProbabilityMeasure ν)
      (_ : NullSingletonClass ν)
      (X : Fin n → Ω → Fin p → ℝ) (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ)
      (α τ K_m : ℝ),
      1 ≤ m ∧ 1 ≤ n ∧ SigmaStar.PosDef ∧ ΘStar.PosDef ∧ ΘStar * SigmaStar = 1 ∧
        0 < α ∧ α < 1 ∧ IrrepresentabilityCondition SigmaStar ΘStar α ∧ 0 < K_m ∧ 2 < τ ∧
        iIndepFun X μ ∧ (∀ k : Fin n, HasLaw (X k) ν μ) ∧
        (∀ k : Fin n, ∀ i : Fin p, ∫ ω, X k ω i ∂μ = 0) ∧
        (∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j) ∧
        (∀ k : Fin n, ∀ i : Fin p, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ) ∧
        (∀ k : Fin n, ∀ i : Fin p,
          ∫ ω, (X k ω i / Real.sqrt (SigmaStar i i)) ^ (4 * m) ∂μ ≤ K_m) ∧
        (let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
         let δ := accordConsistencyDelta SigmaStar ΘStar α
         let δ' := min
           (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))) δ
         let lam := 20 * (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) * (K_m + 1) ^ (1 / (2 * (m : ℝ))) *
           M * kappaOmega ΘStar * α⁻¹ * (p : ℝ) ^ (τ / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
         4 * M ^ 2 * (K_m + 1) ^ (1 / (m : ℝ)) * (p : ℝ) ^ (τ / (m : ℝ)) / δ' ^ 2 < (n : ℝ) ∧
           ¬ (1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
             let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
             ∃ ΩHat, IsAccordEstimator S lam ΩHat ∧
               ∀ i j : Fin p,
                 Real.sign (ΩHat i j) = Real.sign (trueAccordParam ΘStar i j)})) := by
  let d : ℕ := maxRowDegree cexTheta
  have hd_ge1 : 1 ≤ d := maxRowDegree_pos_of_posDef (by omega : 1 ≤ 2) cexTheta_posDef
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
  let m : ℕ := 1000 * d; let n : ℕ := 2 * 10 ^ 14 * d ^ 2
  let Ω := Fin n → (Bool × Bool) × ℝ
  have := cexUMeas_isProbability
  let νBU : Measure ((Bool × Bool) × ℝ) := cexPairPMF.toMeasure.prod cexUMeas
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ νBU
  let ν : Measure (Fin 2 → ℝ) := νBU.map cexVecOfBU
  let X : Fin n → Ω → Fin 2 → ℝ := fun k ω ↦ cexVecOfBU (ω k)
  refine ⟨2, m, n, by omega, Ω, inferInstance, μ, inferInstance, ν,
    (Measure.isProbabilityMeasure_map_iff measurable_cexVecOfBU.aemeasurable).mpr inferInstance,
    cex_nullSingletonClass, X, cexSigma, cexTheta, 1 / 2, 4, (9 : ℝ) ^ m, ?_⟩
  have hindep : iIndepFun X μ := by
    simpa [X] using iIndepFun_pi (μ := fun _ : Fin n ↦ νBU)
      (fun _ ↦ measurable_cexVecOfBU.aemeasurable)
  have hlaw_row : ∀ k : Fin n, HasLaw (fun ω : Ω ↦ ω k) νBU μ :=
    fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ νBU) k).hasLaw
  have hlaw : ∀ k : Fin n, HasLaw (X k) ν μ := fun k ↦
    ⟨(measurable_cexVecOfBU.comp (measurable_pi_apply k)).aemeasurable, by
      change Measure.map (cexVecOfBU ∘ fun ω : Ω ↦ ω k) μ = νBU.map cexVecOfBU
      rw [← Measure.map_map measurable_cexVecOfBU (measurable_pi_apply k), (hlaw_row k).map_eq]⟩
  have hmean0 : ∀ k : Fin n, ∀ i : Fin 2, ∫ ω, X k ω i ∂μ = 0 := fun k i ↦ by
    have hm_coord : Measurable fun p : (Bool × Bool) × ℝ ↦ cexVecOfBU p i :=
      (measurable_pi_apply i).comp measurable_cexVecOfBU
    have hc : ∫ ω, X k ω i ∂μ = ∫ p : (Bool × Bool) × ℝ, cexVecOfBU p i ∂νBU :=
      (hlaw_row k).integral_comp hm_coord.aestronglyMeasurable
    have hprod : ∫ p : (Bool × Bool) × ℝ, cexVecOfPair p.1 i * p.2 ∂νBU =
        (∫ b : Bool × Bool, cexVecOfPair b i ∂cexPairPMF.toMeasure) *
          (∫ u : ℝ, u ∂cexUMeas) :=
      MeasureTheory.integral_prod_mul (fun b ↦ cexVecOfPair b i) (fun u : ℝ ↦ u)
    rw [hc, show (fun p : (Bool × Bool) × ℝ ↦ cexVecOfBU p i) =
        fun p ↦ cexVecOfPair p.1 i * p.2 from funext fun _ ↦ mul_comm _ _, hprod,
      cexUMeas_integral_id, mul_zero]
  have hcov : ∀ k : Fin n, ∀ i j : Fin 2, ∫ ω, X k ω i * X k ω j ∂μ = cexSigma i j :=
    fun k i j ↦ by
      have hm_coord : Measurable fun p : (Bool × Bool) × ℝ ↦
          cexVecOfBU p i * cexVecOfBU p j :=
        ((measurable_pi_apply i).comp measurable_cexVecOfBU).mul
          ((measurable_pi_apply j).comp measurable_cexVecOfBU)
      have hc : ∫ ω, X k ω i * X k ω j ∂μ =
          ∫ p : (Bool × Bool) × ℝ, cexVecOfBU p i * cexVecOfBU p j ∂νBU :=
        (hlaw_row k).integral_comp hm_coord.aestronglyMeasurable
      have hprod : ∫ p : (Bool × Bool) × ℝ,
          (cexVecOfPair p.1 i * cexVecOfPair p.1 j) * p.2 ^ 2 ∂νBU =
          (∫ b : Bool × Bool, cexVecOfPair b i * cexVecOfPair b j ∂cexPairPMF.toMeasure) *
            (∫ u : ℝ, u ^ 2 ∂cexUMeas) :=
        MeasureTheory.integral_prod_mul
          (fun b ↦ cexVecOfPair b i * cexVecOfPair b j) (fun u : ℝ ↦ u ^ 2)
      rw [hc, show (fun p : (Bool × Bool) × ℝ ↦ cexVecOfBU p i * cexVecOfBU p j) =
          fun p ↦ (cexVecOfPair p.1 i * cexVecOfPair p.1 j) * p.2 ^ 2 from
            funext fun p ↦ by dsimp [cexVecOfBU]; ring,
        hprod, cexUMeas_integral_sq, mul_one, cex_integral_pair_eval]
      fin_cases i <;> fin_cases j <;> simp [cexVecOfPair, cexSigma] <;> ring
  have hX_meas : ∀ k : Fin n, ∀ i : Fin 2, Measurable (fun ω : Ω ↦ X k ω i) :=
    fun k i ↦ (measurable_pi_apply i).comp
      (measurable_cexVecOfBU.comp (measurable_pi_apply k))
  have hX_ae_bd : ∀ k : Fin n, ∀ i : Fin 2, ∀ᵐ ω ∂μ, |X k ω i| ≤ Real.sqrt 3 := fun k i ↦ by
    have hmp : MeasurePreserving (fun ω : Ω ↦ (ω k).2) μ cexUMeas :=
      measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin n ↦ νBU) k)
    filter_upwards [hmp.quasiMeasurePreserving.ae cexUMeas_ae_abs_le] with ω hω
    have h1 : |cexVecOfPair (ω k).1 i| = 1 := by
      fin_cases i <;> simp only [cexVecOfPair] <;> split_ifs <;> norm_num
    simpa [X, cexVecOfBU, abs_mul, h1] using hω
  have hmemLp : ∀ k : Fin n, ∀ i : Fin 2, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ :=
    fun k i ↦ MemLp.of_bound (hX_meas k i).aestronglyMeasurable (Real.sqrt 3)
      (by simpa [Real.norm_eq_abs] using hX_ae_bd k i)
  have hmom : ∀ k : Fin n, ∀ i : Fin 2,
      ∫ ω, (X k ω i / Real.sqrt (cexSigma i i)) ^ (4 * m) ∂μ ≤ (9 : ℝ) ^ m := fun k i ↦ by
    have hdiag1 : cexSigma i i = 1 := by fin_cases i <;> simp [cexSigma]
    simp_rw [hdiag1, Real.sqrt_one, div_one]
    have hsq34 : Real.sqrt 3 ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    have hle : ∀ᵐ ω ∂μ, X k ω i ^ (4 * m) ≤ (9 : ℝ) ^ m := by
      filter_upwards [hX_ae_bd k i] with ω hω
      calc X k ω i ^ (4 * m) ≤ |X k ω i| ^ (4 * m) := by
            rw [← abs_pow]; exact le_abs_self _
        _ = (|X k ω i| ^ 4) ^ m := pow_mul _ _ _
        _ ≤ (Real.sqrt 3 ^ 4) ^ m :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hω 4) m
        _ = (9 : ℝ) ^ m := by rw [hsq34]
    have hint : Integrable (fun ω ↦ X k ω i ^ (4 * m)) μ := by
      refine (integrable_const ((9 : ℝ) ^ m)).mono'
        ((hX_meas k i).pow_const (4 * m)).aestronglyMeasurable ?_
      filter_upwards [hle] with ω hω
      have hnn : 0 ≤ X k ω i ^ (4 * m) := by
        rw [show 4 * m = (2 * m) * 2 by ring, pow_mul]; exact sq_nonneg _
      rwa [Real.norm_eq_abs, abs_of_nonneg hnn]
    simpa using integral_mono_ae hint (integrable_const ((9 : ℝ) ^ m)) hle
  have hn_ge1 : 1 ≤ n := by dsimp [n]; nlinarith
  refine ⟨by dsimp [m]; omega, hn_ge1, cexSigma_posDef, cexTheta_posDef, cexTheta_mul_cexSigma,
    by norm_num, by norm_num, cex_irrep, by positivity, by norm_num,
    hindep, hlaw, hmean0, hcov, hmemLp, hmom, ?_⟩
  dsimp only; rw [cex_sup_diag]
  let δ := accordConsistencyDelta cexSigma cexTheta (1 / 2)
  let δ' := min (omegaMin cexTheta /
    (6 * kappaGamma cexSigma cexTheta * kappaOmega cexTheta * (1 + 10 / (1 / 2 : ℝ)))) δ
  let lam := 20 * (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) *
    ((9 : ℝ) ^ m + 1) ^ (1 / (2 * (m : ℝ))) * 1 * kappaOmega cexTheta * (1 / 2 : ℝ)⁻¹ *
    (2 : ℝ) ^ ((4 : ℝ) / (2 * (m : ℝ))) / Real.sqrt (n : ℝ)
  have hκΓ_pos := kappaGamma_pos (by omega : 1 ≤ 2) cexSigma_posDef cexTheta_posDef
  have hκΓ_le := cex_kappaGamma_upper; have hκΩ := cex_kappaOmega_bounds
  have hω := cex_omegaMin_bounds
  have hm_real : (1000 : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hδ'_ge : 1 / (1300000 * (d : ℝ)) ≤ δ' := by
    refine le_min ?_ (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by change 50000 * (d : ℝ) ≤ 1300000 * (d : ℝ); nlinarith)) cex_delta_ge)
    let D₁ := 6 * kappaGamma cexSigma cexTheta * kappaOmega cexTheta * (1 + 10 / (1 / 2 : ℝ))
    have hden_le : D₁ ≤ 129 := by dsimp [D₁]; nlinarith
    have hden_pos : 0 < D₁ := by have := hκΩ.1; dsimp [D₁]; positivity
    rw [le_div_iff₀ hden_pos, div_mul_eq_mul_div, one_mul]
    refine (div_le_div_of_nonneg_right hden_le (by positivity)).trans (le_trans ?_ hω.1)
    rw [div_le_iff₀ (by positivity), cexRho_bounds.2.1]; nlinarith
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
  have hthresh_lt : 4 * (1 : ℝ) ^ 2 * ((9 : ℝ) ^ m + 1) ^ (1 / (m : ℝ)) *
      (2 : ℝ) ^ ((4 : ℝ) / (m : ℝ)) / δ' ^ 2 < (n : ℝ) := by
    have h9m_ge1 : (1 : ℝ) ≤ (9 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h9m_rpow : ((9 : ℝ) ^ m + 1) ^ (1 / (m : ℝ)) ≤ (2 : ℝ) ^ (1 / (m : ℝ)) * 9 := by
      have hle : (9 : ℝ) ^ m + 1 ≤ 2 * (9 : ℝ) ^ m := by linarith
      have hr : ((9 : ℝ) ^ m + 1) ^ (1 / (m : ℝ)) ≤ (2 * (9 : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
      have hpow9 : ((2 : ℝ) * (9 : ℝ) ^ m) ^ (1 / (m : ℝ)) = (2 : ℝ) ^ (1 / (m : ℝ)) * 9 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      exact hr.trans_eq hpow9
    have hexp : (5 : ℝ) / (m : ℝ) ≤ 1 / 20 := by rw [div_le_iff₀ hm_pos]; linarith
    have h2_le := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans cex_rpow_2_1_20
    have hpow5 : (2 : ℝ) ^ (1 / (m : ℝ)) * (2 : ℝ) ^ ((4 : ℝ) / (m : ℝ)) =
        (2 : ℝ) ^ ((5 : ℝ) / (m : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hnum_le : 4 * (1 : ℝ) ^ 2 * ((9 : ℝ) ^ m + 1) ^ (1 / (m : ℝ)) *
        (2 : ℝ) ^ ((4 : ℝ) / (m : ℝ)) ≤ 36 * (11 / 10) := by
      calc 4 * (1 : ℝ) ^ 2 * ((9 : ℝ) ^ m + 1) ^ (1 / (m : ℝ)) * (2 : ℝ) ^ ((4 : ℝ) / (m : ℝ))
          ≤ 4 * (1 : ℝ) ^ 2 * ((2 : ℝ) ^ (1 / (m : ℝ)) * 9) * (2 : ℝ) ^ ((4 : ℝ) / (m : ℝ)) := by
            gcongr
        _ = 36 * ((2 : ℝ) ^ (1 / (m : ℝ)) * (2 : ℝ) ^ ((4 : ℝ) / (m : ℝ))) := by ring
        _ = 36 * (2 : ℝ) ^ ((5 : ℝ) / (m : ℝ)) := by rw [hpow5]
        _ ≤ 36 * (11 / 10) := by gcongr
    have hsq_ge : (1 / (1300000 * (d : ℝ))) ^ 2 ≤ δ' ^ 2 := by gcongr
    refine (div_le_div₀ (by norm_num) hnum_le (by positivity) hsq_ge).trans_lt ?_
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]; dsimp [n]; push_cast; nlinarith
  have hlam_gt : 10 * cexRho < lam := by
    have hm_ge : (m : ℝ) ≤ (m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) := by
      rw [Real.rpow_add hm_pos, Real.rpow_one]
      exact le_mul_of_one_le_right hm_pos.le (Real.one_le_rpow (by linarith) (by positivity))
    have h9_ge1 : (1 : ℝ) ≤ (9 : ℝ) ^ m + 1 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) m]
    have hprod_ge : 1 ≤ ((9 : ℝ) ^ m + 1) ^ (1 / (2 * (m : ℝ))) * kappaOmega cexTheta *
        (2 : ℝ) ^ ((4 : ℝ) / (2 * (m : ℝ))) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h9_ge1 (by positivity)) hκΩ.1)
        (Real.one_le_rpow (by norm_num) (by positivity))
    have hm_eq : (m : ℝ) = 1000 * (d : ℝ) := by dsimp [m]; push_cast; ring
    have h1 := mul_le_mul hm_ge hprod_ge zero_le_one (by positivity); rw [mul_one] at h1
    have hlt : 10 * cexRho * Real.sqrt (n : ℝ) < 40000 * (d : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), cexRho_bounds.2.1]
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
      dsimp [n]; push_cast; nlinarith
    have hlam_eq : lam = 40 * ((m : ℝ) ^ (1 + 1 / (2 * (m : ℝ))) *
        (((9 : ℝ) ^ m + 1) ^ (1 / (2 * (m : ℝ))) * kappaOmega cexTheta *
          (2 : ℝ) ^ ((4 : ℝ) / (2 * (m : ℝ))))) / Real.sqrt (n : ℝ) := by
      dsimp [lam]; ring
    rw [hlam_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by dsimp [n]; positivity))]; linarith
  have hprob_entry : ∀ i j : Fin 2, ∀ ε : ℝ, 0 < ε →
      μ.real {ω | ε ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - cexSigma i j|} ≤
        16 / ((n : ℝ) * ε ^ 2) := by
    intro i j ε hε
    let Y : Fin n → Ω → ℝ := fun k ω ↦ X k ω i * X k ω j - cexSigma i j
    have hY_meas : ∀ k : Fin n, Measurable (Y k) :=
      fun k ↦ ((hX_meas k i).mul (hX_meas k j)).sub measurable_const
    have hSigma_le : |cexSigma i j| ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp [cexSigma, cexRho] <;> norm_num
    have hY_bd : ∀ k : Fin n, ∀ᵐ ω ∂μ, |Y k ω| ≤ 4 := fun k ↦ by
      filter_upwards [(hX_ae_bd k i).and (hX_ae_bd k j)] with ω ⟨hi, hj⟩
      have h1 : |X k ω i * X k ω j| ≤ 3 := by
        calc |X k ω i * X k ω j| = |X k ω i| * |X k ω j| := abs_mul _ _
          _ ≤ Real.sqrt 3 * Real.sqrt 3 :=
              mul_le_mul hi hj (abs_nonneg _) (Real.sqrt_nonneg 3)
          _ = 3 := Real.mul_self_sqrt (by norm_num)
      exact (abs_sub _ _).trans (by linarith)
    have hY_int : ∀ k : Fin n, Integrable (Y k) μ := fun k ↦
      (integrable_const (4 : ℝ)).mono' (hY_meas k).aestronglyMeasurable
        (by simpa [Real.norm_eq_abs] using hY_bd k)
    have hYY_int : ∀ k l : Fin n, Integrable (fun ω ↦ Y k ω * Y l ω) μ := fun k l ↦
      (integrable_const (16 : ℝ)).mono'
        ((hY_meas k).mul (hY_meas l)).aestronglyMeasurable (by
          filter_upwards [(hY_bd k).and (hY_bd l)] with ω ⟨hk, hl⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul hk hl (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have hY_mean0 : ∀ k : Fin n, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
      have hXY_int : Integrable (fun ω ↦ X k ω i * X k ω j) μ :=
        ((hY_int k).add (integrable_const (cexSigma i j))).congr
          (Filter.Eventually.of_forall fun ω ↦ by dsimp [Y]; ring)
      rw [show Y k = fun ω ↦ X k ω i * X k ω j - cexSigma i j from rfl,
        integral_sub hXY_int (integrable_const _), hcov k i j, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
    have hY_indep : ∀ k l : Fin n, k ≠ l → IndepFun (Y k) (Y l) μ := fun k l hkl ↦ by
      let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x i * x j - cexSigma i j
      exact (hindep.indepFun hkl).comp (((measurable_pi_apply i).mul (measurable_pi_apply j)).sub
        measurable_const : Measurable g) (((measurable_pi_apply i).mul (measurable_pi_apply j)).sub
        measurable_const : Measurable g)
    have hY_diag_le : ∀ k : Fin n, ∫ ω, Y k ω * Y k ω ∂μ ≤ 16 := fun k ↦ by
      have hle : ∀ᵐ ω ∂μ, Y k ω * Y k ω ≤ 16 := by
        filter_upwards [hY_bd k] with ω hω
        have habs := abs_le.mp hω
        nlinarith
      simpa using integral_mono_ae (hYY_int k k) (integrable_const (16 : ℝ)) hle
    have hY_off_zero : ∀ k l : Fin n, k ≠ l → ∫ ω, Y k ω * Y l ω ∂μ = 0 := fun k l hkl ↦ by
      simpa [hY_mean0 k] using (hY_indep k l hkl).integral_bilin (hY_int k) (hY_int l)
        (ContinuousLinearMap.mul ℝ ℝ)
    let D : Ω → ℝ := fun ω ↦
      TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - cexSigma i j
    have hD_eq : ∀ ω : Ω, D ω = (n : ℝ)⁻¹ * ∑ k : Fin n, Y k ω := fun ω ↦ by
      have hc : TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j =
          (1 / (n : ℝ)) * ∑ k : Fin n, X k ω i * X k ω j := by
        rw [sampleSecondMoment_apply_real]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp only [D, hc, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, one_div]
      field_simp [hn0]
    have hsum_eq : (fun ω : Ω ↦ D ω ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, ∑ l : Fin n, Y k ω * Y l ω := funext fun ω ↦ by
      rw [hD_eq ω, mul_pow, sq (∑ k : Fin n, Y k ω), Finset.sum_mul_sum]
    have hD_sq_int : Integrable (fun ω ↦ D ω ^ 2) μ := by
      rw [hsum_eq]
      exact (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hYY_int k l).const_mul _
    have hD_sq_bound : ∫ ω, D ω ^ 2 ∂μ ≤ 16 / (n : ℝ) := by
      rw [hsum_eq, integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun l _ ↦ hYY_int k l]
      have hswap : (∑ k : Fin n, ∫ ω, ∑ l : Fin n, Y k ω * Y l ω ∂μ) =
          ∑ k : Fin n, ∑ l : Fin n, ∫ ω, Y k ω * Y l ω ∂μ :=
        Finset.sum_congr rfl fun k _ ↦
          MeasureTheory.integral_finsetSum _ fun l _ ↦ hYY_int k l
      rw [hswap]
      have hinner : ∀ k : Fin n, (∑ l : Fin n, ∫ ω, Y k ω * Y l ω ∂μ) ≤ 16 := fun k ↦ by
        rw [Finset.sum_eq_single k (fun l _ hlk ↦ hY_off_zero k l (Ne.symm hlk)) (by simp)]
        exact hY_diag_le k
      have houter : (∑ k : Fin n, ∑ l : Fin n, ∫ ω, Y k ω * Y l ω ∂μ) ≤ 16 * (n : ℝ) :=
        (Finset.sum_le_sum fun k _ ↦ hinner k).trans_eq (by simp [mul_comm])
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (n : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, ∑ l : Fin n, ∫ ω, Y k ω * Y l ω ∂μ
          ≤ (n : ℝ)⁻¹ ^ 2 * (16 * (n : ℝ)) := mul_le_mul_of_nonneg_left houter (sq_nonneg _)
        _ = 16 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hsub : {ω | ε ≤ |D ω|} ⊆ {ω | ε ^ 2 ≤ D ω ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs _)
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (D ω)) hD_sq_int (ε ^ 2)
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    calc μ.real {ω | ε ≤ |D ω|}
        ≤ μ.real {ω | ε ^ 2 ≤ D ω ^ 2} := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ (∫ ω, D ω ^ 2 ∂μ) / ε ^ 2 := by rwa [le_div_iff₀ hε2_pos, mul_comm]
      _ ≤ (16 / (n : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hD_sq_bound hε2_pos.le
      _ = 16 / ((n : ℝ) * ε ^ 2) := div_div _ _ _
  let bad01 : Set Ω :=
    {ω | cexRho ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 0 1 - cexRho|}
  let bad00 : Set Ω :=
    {ω | 1 / 4 ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 0 0 - 1|}
  let bad11 : Set Ω :=
    {ω | 1 / 4 ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 1 1 - 1|}
  let bad : Set Ω := {ω |
    cexRho ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 0 1 - cexRho| ∨
      1 / 4 ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 0 0 - 1| ∨
      1 / 4 ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 1 1 - 1|}
  let good_sign : Set Ω := {ω |
    let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
    ∃ ΩHat, IsAccordEstimator S lam ΩHat ∧
      ∀ i j : Fin 2, Real.sign (ΩHat i j) = Real.sign (trueAccordParam cexTheta i j)}
  have hgood_sub_bad : good_sign ⊆ bad := by
    rintro ω ⟨ΩHat, hEst, hSign⟩; by_contra hnot_bad
    have h01_lt : |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 0 1 - cexRho| < cexRho :=
      lt_of_not_ge fun h ↦ hnot_bad (Or.inl h)
    have h00_lt : |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 0 0 - 1| < 1 / 4 :=
      lt_of_not_ge fun h ↦ hnot_bad (Or.inr (Or.inl h))
    have h11_lt : |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) 1 1 - 1| < 1 / 4 :=
      lt_of_not_ge fun h ↦ hnot_bad (Or.inr (Or.inr h))
    let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
    have hS00 : 3 / 4 ≤ S 0 0 := by linarith [(abs_lt.mp h00_lt).1]
    have hS11 : 3 / 4 ≤ S 1 1 := by linarith [(abs_lt.mp h11_lt).1]
    have hS01_bounds : 0 < S 0 1 ∧ S 0 1 < 2 * cexRho := by
      have habs := abs_lt.mp h01_lt; constructor <;> linarith
    have hHat01 : ΩHat 0 1 = 0 := cex_entry01_eq_zero_of_good (sampleSecondMoment_posSemidef _)
      hS00 hS11 ((sampleSecondMoment_isSymm (fun k j ↦ X k ω j)).apply 0 1)
      hS01_bounds.1 hS01_bounds.2 (by linarith [cexRho_bounds.1]) hEst
    have hStar01 : trueAccordParam cexTheta 0 1 < 0 := by
      rw [cex_trueAccordParam_entries.2.2.1]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr cexRho_bounds.1)
        (inv_pos.mpr (by linarith [cex_sqrt_one_sub_bounds.1]))
    have h01_sign := hSign 0 1
    rw [hHat01, Real.sign_zero, Real.sign_of_neg hStar01] at h01_sign; norm_num at h01_sign
  have hbad_lt : μ.real bad < 3 / 4 := by
    have hbad_eq : bad = bad01 ∪ (bad00 ∪ bad11) := by ext ω; rfl
    have h01 := hprob_entry 0 1 cexRho cexRho_bounds.1
    have h00 := hprob_entry 0 0 (1 / 4) (by norm_num)
    have h11 := hprob_entry 1 1 (1 / 4) (by norm_num)
    have hσ01 : cexSigma 0 1 = cexRho := by simp [cexSigma]
    have hσ00 : cexSigma 0 0 = 1 := by simp [cexSigma]
    have hσ11 : cexSigma 1 1 = 1 := by simp [cexSigma]
    rw [hσ01] at h01; rw [hσ00] at h00; rw [hσ11] at h11
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_real
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    have hρ_pos : 0 < cexRho := cexRho_bounds.1
    have hb01 : 16 / ((n : ℝ) * cexRho ^ 2) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity), cexRho_bounds.2.1]; dsimp [n]; push_cast; nlinarith
    have hb00 : 16 / ((n : ℝ) * (1 / 4 : ℝ) ^ 2) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]; dsimp [n]; push_cast; nlinarith
    have hle_sum : μ.real bad ≤ μ.real bad01 + (μ.real bad00 + μ.real bad11) := by
      rw [hbad_eq]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    linarith
  refine ⟨hthresh_lt, fun hge ↦ ?_⟩
  have hgood_le := measureReal_mono hgood_sub_bad (measure_ne_top μ _)
  linarith [show (3 / 4 : ℝ) ≤ μ.real good_sign from
    (by norm_num : (1 : ℝ) - (2 : ℝ) ^ (-((4 : ℝ) - 2)) = 3 / 4) ▸ hge]

/-- Joint non-vacuity witness for the repaired `accord_polynomial_tail_selection` (`Corollary A.6`)
and `accord_polynomial_tail_sign_consistency` (`Corollary A.7`): at `p = 2, m = 1, K_m = 1, τ = 4,
α = 1 / 2`, and `n = 10 ^ 15 * (maxRowDegree cexTheta) ^ 2`, all hypotheses hold simultaneously
with strictly positive probability bound `1 - 2 ^ (-(4 - 2)) = 3 / 4 > 0`. -/
theorem accord_polynomial_tail_sign_consistency_nonvacuity :
    ∃ (p m n : ℕ) (hp : 1 ≤ p) (_ : 1 ≤ m) (Ω : Type) (_ : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin n → Ω → Fin p → ℝ) (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ)
      (α τ K_m : ℝ),
      SigmaStar.PosDef ∧ ΘStar.PosDef ∧ ΘStar * SigmaStar = 1 ∧
        0 < α ∧ 0 < K_m ∧ IrrepresentabilityCondition SigmaStar ΘStar α ∧
        iIndepFun X μ ∧
        (∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j) ∧
        (∀ k : Fin n, ∀ i : Fin p, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ) ∧
        (∀ k : Fin n, ∀ i : Fin p,
          ∫ ω, (X k ω i / Real.sqrt (SigmaStar i i)) ^ (4 * m) ∂μ ≤ K_m) ∧
        (let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
         let δ := accordConsistencyDelta SigmaStar ΘStar α
         let δ' := min
           (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))) δ
         4 * (m : ℝ) ^ (2 + 1 / (m : ℝ)) * (K_m + 1) ^ (1 / (m : ℝ)) *
             M ^ 2 * (p : ℝ) ^ (τ / (m : ℝ)) / δ' ^ 2 < (n : ℝ) ∧
           0 < 1 - (p : ℝ) ^ (-(τ - 2))) := by
  let d : ℕ := maxRowDegree cexTheta
  have hd_ge1 : 1 ≤ d := maxRowDegree_pos_of_posDef (by omega : 1 ≤ 2) cexTheta_posDef
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
  let n : ℕ := 10 ^ 15 * d ^ 2
  let Ω := Fin n → Bool × Bool
  let νPair : Measure (Bool × Bool) := cexPairPMF.toMeasure
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ νPair
  let X : Fin n → Ω → Fin 2 → ℝ := fun k ω ↦ cexVecOfPair (ω k)
  have hindep : iIndepFun X μ := by
    have hm : Measurable cexVecOfPair := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
    simpa [X] using iIndepFun_pi (μ := fun _ : Fin n ↦ νPair) (fun _ ↦ hm.aemeasurable)
  have hlaw_row : ∀ k : Fin n, HasLaw (fun ω : Ω ↦ ω k) νPair μ :=
    fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ νPair) k).hasLaw
  have hcov : ∀ k : Fin n, ∀ i j : Fin 2, ∫ ω, X k ω i * X k ω j ∂μ = cexSigma i j :=
    fun k i j ↦ by
      have hc : ∫ ω, X k ω i * X k ω j ∂μ =
          ∫ b : Bool × Bool, cexVecOfPair b i * cexVecOfPair b j ∂νPair :=
        (hlaw_row k).integral_comp (Measurable.of_discrete
          (f := fun b ↦ cexVecOfPair b i * cexVecOfPair b j)).aestronglyMeasurable
      rw [hc, cex_integral_pair_eval]
      fin_cases i <;> fin_cases j <;> simp [cexVecOfPair, cexSigma] <;> ring
  have hmemLp : ∀ k : Fin n, ∀ i : Fin 2, MemLp (fun ω ↦ X k ω i) (4 * 1 : ℕ) μ :=
    fun k i ↦ MemLp.of_bound ((Measurable.of_discrete (f := fun b ↦ cexVecOfPair b i)).comp
      (measurable_pi_apply k)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        simp only [X, cexVecOfPair, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hmom : ∀ k : Fin n, ∀ i : Fin 2,
      ∫ ω, (X k ω i / Real.sqrt (cexSigma i i)) ^ (4 * 1) ∂μ ≤ 1 := fun k i ↦ by
    have hdiag1 : cexSigma i i = 1 := by fin_cases i <;> simp [cexSigma]
    have heq : ∀ ω : Ω, (X k ω i / Real.sqrt (cexSigma i i)) ^ (4 * 1) = 1 := fun ω ↦ by
      rw [hdiag1, Real.sqrt_one, div_one, show (4 * 1 : ℕ) = 2 * 2 by norm_num, pow_mul,
        cexVecOfPair_sq, one_pow]
    simp [heq]
  refine ⟨2, 1, n, by omega, le_rfl, Ω, inferInstance, μ, inferInstance, X, cexSigma, cexTheta,
    1 / 2, 4, 1, cexSigma_posDef, cexTheta_posDef, cexTheta_mul_cexSigma, by norm_num, by norm_num,
    cex_irrep, hindep, hcov, hmemLp, hmom, ?_⟩
  dsimp only; rw [cex_sup_diag]
  let δ := accordConsistencyDelta cexSigma cexTheta (1 / 2)
  let δ' := min (omegaMin cexTheta /
    (6 * kappaGamma cexSigma cexTheta * kappaOmega cexTheta * (1 + 10 / (1 / 2 : ℝ)))) δ
  have hκΓ_pos := kappaGamma_pos (by omega : 1 ≤ 2) cexSigma_posDef cexTheta_posDef
  have hκΓ_le := cex_kappaGamma_upper; have hκΩ := cex_kappaOmega_bounds
  have hω := cex_omegaMin_bounds
  have hδ'_ge : 1 / (1300000 * (d : ℝ)) ≤ δ' := by
    refine le_min ?_ (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by change 50000 * (d : ℝ) ≤ 1300000 * (d : ℝ); nlinarith)) cex_delta_ge)
    let D₁ := 6 * kappaGamma cexSigma cexTheta * kappaOmega cexTheta * (1 + 10 / (1 / 2 : ℝ))
    have hden_le : D₁ ≤ 129 := by dsimp [D₁]; nlinarith
    have hden_pos : 0 < D₁ := by have := hκΩ.1; dsimp [D₁]; positivity
    rw [le_div_iff₀ hden_pos, div_mul_eq_mul_div, one_mul]
    refine (div_le_div_of_nonneg_right hden_le (by positivity)).trans (le_trans ?_ hω.1)
    rw [div_le_iff₀ (by positivity), cexRho_bounds.2.1]; nlinarith
  have hsq_ge : (1 / (1300000 * (d : ℝ))) ^ 2 ≤ δ' ^ 2 := by gcongr
  have hnum_eq : 4 * ((1 : ℕ) : ℝ) ^ (2 + 1 / ((1 : ℕ) : ℝ)) * ((1 : ℝ) + 1) ^
      (1 / ((1 : ℕ) : ℝ)) * (1 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((4 : ℝ) / ((1 : ℕ) : ℝ)) = 128 := by
    norm_num [Real.rpow_natCast]
  refine ⟨?_, by norm_num⟩
  rw [hnum_eq]
  refine (div_le_div₀ (by norm_num) le_rfl (by positivity) hsq_ge).trans_lt ?_
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one]; dsimp [n]; push_cast; nlinarith

end Erratum4Counterexample

end Papers.arxiv_2412_11554

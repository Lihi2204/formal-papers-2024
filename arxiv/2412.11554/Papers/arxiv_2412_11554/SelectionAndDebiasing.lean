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
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2412_11554.Defs

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Statistics.SampleCovariance.EntrywiseConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2412_11554.OracleControl
import Papers.arxiv_2412_11554.PopulationAndUniqueness
import Papers.arxiv_2412_11554.SupportInequalities
import Papers.arxiv_2412_11554.TailRecovery

/-!
# Sub-Gaussian Support Selection, Sign Consistency, and Debiasing for ACCORD

Formalization of finite-sample sub-Gaussian support selection (Theorem 4.2), sample-complexity
scaling (Remark 4.2), sign consistency (Theorem 4.3), repaired debiased ACCORD error bounds
with `κ_{Γ*}` restored (Corollary 4.4), and a counterexample without `κ_{Γ*}`, using standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Matrix

section SubgaussianAlgebraicAndGoodEvent

private theorem sup_diag_pos {p : ℕ} (hp : 1 ≤ p) {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) : 0 < Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ A i i :=
  (hA.diag_pos (i := ⟨0, hp⟩)).trans_le (Finset.le_sup' (fun i ↦ A i i) (Finset.mem_univ _))

private noncomputable def subgDelta {p : ℕ} (hp : 1 ≤ p)
    (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) (α σ : ℝ) : ℝ :=
  min (min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
      kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
      (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
    (min (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
      (1 + 10 / α) ^ 2)) (8 * (1 + 4 * σ ^ 2) *
      Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i))

private theorem subgDelta_eq_min {p : ℕ} (hp : 1 ≤ p)
    (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) (α σ : ℝ) :
    subgDelta hp SigmaStar ΘStar α σ = min (accordConsistencyDelta SigmaStar ΘStar α)
      (8 * (1 + 4 * σ ^ 2) * Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        fun i ↦ SigmaStar i i) := by rw [subgDelta, accordConsistencyDelta_def, min_assoc]

private theorem subgDelta_pos {p : ℕ} (hp : 1 ≤ p) {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    0 < subgDelta hp SigmaStar ΘStar α σ := by
  have := sup_diag_pos hp hSigma; rw [subgDelta_eq_min]
  exact lt_min (accordConsistencyDelta_pos hp hSigma hΘ hα) (by positivity)

private theorem subgTerm2_lt_eight_mul_sup_diag {p : ℕ} (hp : 1 ≤ p)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
        (1 + 10 / α) ^ 2) < (8 / 3267 : ℝ) * M := by
  intro M; have hM := sup_diag_pos hp hSigma; have hκΓ := kappaGamma_pos hp hSigma hΘ
  have hκΩ := kappaOmega_pos_of_posDef hp hΘ; have hγ := gammaOne_pos_of_posDef hp hΘ
  have hΩ_pos :=
    mem_accordDom_iff.mp (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)) ⟨0, hp⟩
  have h3 : 1 ≤ gammaOne ΘStar * kappaOmega ΘStar := (inv_mul_cancel₀ hΩ_pos.ne').symm.trans_le
    (mul_le_mul (inv_trueAccordParam_diag_le_gammaOne (PosDef.mem_accordDom hΘ) ⟨0, hp⟩)
      ((le_abs_self _).trans ((Matrix.abs_entry_le_entryMaxNorm _ _ _).trans
        ((entryMaxNorm_le_linftyOpNorm _).trans_eq (kappaOmega_def _).symm)))
      hΩ_pos.le (gammaOne_nonneg ΘStar))
  have h2 : (1 / 2 : ℝ) ≤ M * kappaGamma SigmaStar ΘStar := by
    simpa [M] using one_half_le_sup_diag_cov_mul_kappaGamma hp hSigma hΘ hInv
  have h12 : (1 / 4 : ℝ) ≤ (gammaOne ΘStar ^ 2 * kappaGamma SigmaStar ΘStar) *
      (M * kappaGamma SigmaStar ΘStar) := by
    nlinarith only [one_half_le_gammaOne_sq_mul_kappaGamma hp hSigma hΘ hInv, h2]
  have hprod : (1 / 4 : ℝ) ≤ gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
      kappaOmega ΘStar * M := by nlinarith only [h3, h12]
  have h11 : (121 : ℝ) < (1 + 10 / α) ^ 2 := by
    nlinarith only [(lt_div_iff₀ hα).mpr (by linarith only [hα1] : 10 * α < 10)]
  rw [div_lt_iff₀ (by positivity)]; nlinarith only [hprod, h11, hM]

private theorem subgDelta_lt_eight_mul_sup_diag {p : ℕ} (hp : 1 ≤ p)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (σ : ℝ) :
    subgDelta hp SigmaStar ΘStar α σ <
      8 * (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i) :=
  (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (subgTerm2_lt_eight_mul_sup_diag hp hSigma hΘ hInv hα hα1)).trans
    (by linarith only [sup_diag_pos hp hSigma])

private theorem subgaussian_threshold_step {p n : ℕ} (hp : 1 ≤ p)
    {SigmaStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) {c τ η : ℝ} (hc : 0 < c)
    (hτ : 2 < τ) (hη : 0 < η)
    (hn_gt : 128 * c ^ 2 * (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        fun i ↦ SigmaStar i i) ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) * η⁻¹ ^ 2 < (n : ℝ)) :
    let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let t := 8 * Real.sqrt 2 * c * M * Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / n)
    1 ≤ n ∧ 0 < t ∧ t < η ∧
      t ^ 2 = 128 * c ^ 2 * M ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ) := by
  intro M t; have hM := sup_diag_pos hp hSigma
  have hlog : 0 < τ * Real.log (p : ℝ) + Real.log 4 := add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith only [hτ]) (Real.log_nonneg (Nat.one_le_cast.mpr hp)))
    (Real.log_pos (by norm_num))
  have hn_pos : (0 : ℝ) < n := (by positivity : 0 < 128 * c ^ 2 * M ^ 2 *
    (τ * Real.log (p : ℝ) + Real.log 4) * η⁻¹ ^ 2).trans hn_gt
  have ht_sq : t ^ 2 = 128 * c ^ 2 * M ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) / n := by
    dsimp [t]; rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (div_nonneg hlog.le hn_pos.le)]; ring
  have h := mul_lt_mul_of_pos_right hn_gt (sq_pos_of_pos hη); field_simp [hη.ne'] at h
  exact ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos), by positivity, lt_of_pow_lt_pow_left₀ 2
    hη.le (ht_sq.trans_lt ((div_lt_iff₀ hn_pos).mpr (by linarith only [h]))), ht_sq⟩

private theorem subgaussian_good_event_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    {SigmaStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    {σ : ℝ} (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    {τ t : ℝ} (ht_nn : 0 ≤ t)
    (ht_le : t ≤ 8 * (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i))
    (ht_eq : t ^ 2 = 128 * (1 + σ ^ 2) ^ 2 * (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        fun i ↦ SigmaStar i i) ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ)) :
    1 - (p : ℝ) ^ (-(τ - 2)) ≤
      μ.real {ω | Matrix.entryMaxNorm (TauCeti.sampleSecondMoment
        (fun k j ↦ X k ω j) - SigmaStar) ≤ t} := by
  let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
  have hM := sup_diag_pos hp hSigma; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconc := measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF_small
    hn hindep hcov (fun _ ↦ hSigma.diag_pos)
    (fun i ↦ Finset.le_sup' (fun j : Fin p ↦ SigmaStar j j) (Finset.mem_univ i)) hsubG ht_nn ht_le
  have hbad : μ.real {ω | t < Matrix.entryMaxNorm (TauCeti.sampleSecondMoment
      (fun k j ↦ X k ω j) - SigmaStar)} ≤ (p : ℝ) ^ (-(τ - 2)) := by
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans (hconc.trans_eq ?_)
    · simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hle
      exact absurd ((entryMaxNorm_le_iff_of_nonneg ht_nn).mpr fun i j ↦ hle i j)
        (not_le_of_gt hω)
    · rw [Fintype.card_fin, show -(n : ℝ) * t ^ 2 / (128 * (1 + σ ^ 2) ^ 2 * M ^ 2) =
          -(τ * Real.log (p : ℝ) + Real.log 4) by
          rw [ht_eq]; dsimp only [M]; field_simp [hn0, hM.ne', (by positivity : 1 + σ ^ 2 ≠ 0)],
        neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num),
        show Real.exp (τ * Real.log (p : ℝ)) = (p : ℝ) ^ τ by
          rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring, ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_natCast (p : ℝ) 2, Nat.cast_ofNat, show 4 * (p : ℝ) ^ (2 : ℝ) *
          ((p : ℝ) ^ (-τ) * (4 : ℝ)⁻¹) = (p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ (-τ) by ring,
        ← Real.rpow_add hp_pos]; congr 1; ring
  have h1 : (1 : ℝ) ≤ μ.real {ω | Matrix.entryMaxNorm (TauCeti.sampleSecondMoment
      (fun k j ↦ X k ω j) - SigmaStar) ≤ t} + μ.real {ω | t < Matrix.entryMaxNorm
        (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar)} :=
    (by simp : (1 : ℝ) = μ.real Set.univ).trans_le ((measureReal_mono
      (fun ω _ ↦ le_or_gt (Matrix.entryMaxNorm (TauCeti.sampleSecondMoment
        (fun k j ↦ X k ω j) - SigmaStar)) t)
      (measure_ne_top μ _)).trans (measureReal_union_le _ _))
  linarith only [hbad, h1]

private theorem subgaussian_good_event_deterministic {p : ℕ} (hp : 1 ≤ p)
    {SigmaStar ΘStar S : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) (hS : S.PosSemidef) {α σ t : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α) (ht_pos : 0 < t)
    (ht_lt : t < subgDelta hp SigmaStar ΘStar α σ)
    (hW : Matrix.entryMaxNorm (S - SigmaStar) ≤ t) :
    let ρ : ℝ := (1 + 4 * σ ^ 2) / (1 + σ ^ 2)
    let lam : ℝ := (10 * kappaOmega ΘStar / α) * (ρ * t)
    let err : ℝ := 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) * (ρ * t)
    (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧
      ∀ ΩHat, IsAccordEstimator S lam ΩHat →
        Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ err ∧
          Matrix.entryMaxNorm (ΩHat.diagPart * ΩHat - ΘStar) ≤
            (7 / 3 : ℝ) * kappaOmega ΘStar *
              Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ∧
          matrixSupport ΩHat ⊆ matrixSupport ΘStar ∧
          (∀ i j : Fin p, err < |trueAccordParam ΘStar i j| → ΩHat i j ≠ 0) := by
  intro ρ lam err
  let ΩStar := trueAccordParam ΘStar; let γ := gammaOne ΘStar; let κΩ := kappaOmega ΘStar
  let κΓ := kappaGamma SigmaStar ΘStar; let d : ℝ := (maxRowDegree ΘStar : ℝ); let a := 1 + 10 / α
  let C := 3 * κΓ * κΩ * a; let u := (10 * ρ + α) / (10 + α); let W := S - SigmaStar
  let r := 3 * κΓ * (κΩ * Matrix.entryMaxNorm W + lam)
  have hγ := gammaOne_pos_of_posDef hp hΘ; have hκΓ := kappaGamma_pos hp hSigma hΘ
  have hκΩ := kappaOmega_pos_of_posDef hp hΘ; have h1σ : 0 < 1 + σ ^ 2 := by positivity
  have hd : 0 < d := Nat.cast_pos.mpr (maxRowDegree_pos_of_posDef hp hΘ)
  have h11 : 11 < a := by
    dsimp [a]; linarith only [(lt_div_iff₀ hα).mpr (by linarith only [hα1] : 10 * α < 10)]
  have hC : 0 < C := (by dsimp [C]; positivity); have hlam : 0 < lam := by dsimp [lam]; positivity
  have hρ1 : 1 ≤ ρ := (one_le_div h1σ).mpr (by nlinarith only [sq_nonneg σ])
  have hρ4 : ρ < 4 := (div_lt_iff₀ h1σ).mpr (by linarith only [h1σ])
  have hu1 : 1 ≤ u := (one_le_div (by linarith only [hα])).mpr (by linarith only [hρ1])
  have huρ : u ≤ ρ := (div_le_iff₀ (by linarith only [hα])).mpr (by nlinarith only [hα, hρ1])
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1; have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hruCt : r ≤ u * C * t := (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hW hκΩ.le) le_rfl) (by linarith only [hκΓ])).trans_eq
    (by dsimp [u, C, a, lam, κΩ]; field_simp [hα.ne', (by linarith only [hα] : 10 + α ≠ 0)]; ring)
  have hrerr : r ≤ err := hruCt.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    huρ hC.le) ht_pos.le).trans_eq (by dsimp [err, C, κΓ, κΩ, a]; ring)
  have hCt2 : C * t < 2 / (9 * γ ^ 3 * κΓ * a) := (mul_lt_mul_of_pos_left
    (ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hC).trans_eq (by
      have hne : γ ^ 3 * κΓ * κΩ * a ≠ 0 := by dsimp [γ, κΓ, κΩ, a]; positivity
      dsimp [C, γ, κΓ, κΩ, a]; field_simp [hne]; ring)
  have hγ3κ : 0 < γ ^ 3 * κΓ := mul_pos (pow_pos hγ 3) hκΓ
  have hr8 : r < 8 / (99 * γ ^ 3 * κΓ) := hruCt.trans_lt <| (mul_assoc u C t).symm ▸
    (((mul_lt_mul' (huρ.trans_lt hρ4).le hCt2 (mul_nonneg hC.le ht_pos.le)
      (by norm_num : (0 : ℝ) < 4)).trans_eq (by ring : 4 * (2 / (9 * γ ^ 3 * κΓ * a)) =
      8 / (9 * γ ^ 3 * κΓ * a))).trans (div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by nlinarith only [h11, hγ3κ])))
  have hrg3 : r ≤ 1 / (3 * γ ^ 3 * κΓ) := (hr8.trans
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hγ3κ]))).le
  have hrg1 : r ≤ 1 / (3 * γ) := by
    have hden : (99 / 2 : ℝ) * γ ≤ 99 * γ ^ 3 * κΓ := by
      rw [show 99 * γ ^ 3 * κΓ = 99 * γ * (γ ^ 2 * κΓ) by ring]
      exact (mul_le_mul_of_nonneg_left (one_half_le_gammaOne_sq_mul_kappaGamma hp hSigma hΘ hInv)
        (by linarith only [hγ])).trans_eq' (by ring)
    exact (hr8.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_lt
      ((div_lt_div_iff₀ (by linarith only [hγ]) (by linarith only [hγ])).mpr
        (by linarith only [hγ])))).le
  have hCd : d * C * t < κΩ / 3 := ((mul_lt_mul_of_pos_left ((mul_comm C t ▸ (lt_div_iff₀ hC).mp
    (ht_lt.trans_le (min_le_left _ _))).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    hd).trans_eq' (by ring)).trans_eq (by dsimp [d, κΩ] at hd ⊢; field_simp [hd.ne'])
  have hκWd : κΓ * d * Matrix.entryMaxNorm W ≤ 1 / 9 := by
    have hm : κΩ * (33 * (κΓ * d * t)) ≤ d * C * t := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [h11] : 33 ≤ 3 * a) (by positivity))
      hκΩ.le).trans_eq (by dsimp [C]; ring)
    have hlt := lt_of_mul_lt_mul_left
      (hm.trans_lt (hCd.trans_eq (by ring : κΩ / 3 = κΩ * (1 / 3)))) hκΩ.le
    exact (mul_le_mul_of_nonneg_left hW (by positivity)).trans (by linarith only [hlt])
  obtain ⟨⟨ΩTilde, hTilde, _⟩, hTb⟩ :=
    oracle_accord_error_bound_of_bdd hp hSigma hΘ hInv hS hlam.le hrg1 hrg3 hκWd
  have hΔr := hTb ΩTilde hTilde; have hΔg1 := hΔr.trans hrg1
  have hκt : κΩ * t = (1 / (10 * ρ) : ℝ) * (α * lam) := by
    dsimp [lam, κΩ]; field_simp [hα.ne', hρ_pos.ne']
  have hT1 : Matrix.entryMaxNorm (accordDiagRemainder ΩStar (ΩTilde - ΩStar)) <
      (u ^ 2 / (10 * ρ)) * (α * lam) := by
    have hne : γ ^ 3 * κΓ * a ≠ 0 := by dsimp [γ, κΓ, a]; positivity
    have hstrict := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hCt2 hC)
      (by dsimp [γ]; positivity : 0 < (3 / 2 : ℝ) * γ ^ 3 * u ^ 2 * t)
    rw [show (3 / 2 : ℝ) * γ ^ 3 * u ^ 2 * t * (C * (C * t)) = (3 / 2 : ℝ) * γ ^ 3 *
        (u * C * t) ^ 2 by ring, show (3 / 2 : ℝ) * γ ^ 3 * u ^ 2 * t *
        (C * (2 / (9 * γ ^ 3 * κΓ * a))) = u ^ 2 * (κΩ * t) by
        dsimp [C, γ, κΓ, κΩ, a]; field_simp [hne]; ring, hκt] at hstrict
    exact ((entryMaxNorm_accordDiagRemainder_le hp (PosDef.mem_accordDom hΘ) hΔg1).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Matrix.entryMaxNorm_nonneg _)
        (hΔr.trans hruCt) 2) (by positivity))).trans_lt (hstrict.trans_eq (by ring))
  have hT3 : d * Matrix.entryMaxNorm W * Matrix.entryMaxNorm (ΩTilde - ΩStar) <
      (u / (30 * ρ)) * (α * lam) := by
    have hstrict := mul_lt_mul_of_pos_left hCd (mul_pos hu_pos ht_pos)
    rw [show u * t * (d * C * t) = d * t * (u * C * t) by ring,
      show u * t * (κΩ / 3) = (u / 3) * (κΩ * t) by ring, hκt] at hstrict
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hW hd.le) (hΔr.trans hruCt)
      (Matrix.entryMaxNorm_nonneg _) (mul_nonneg hd.le ht_pos.le)).trans_lt
      (hstrict.trans_eq (by field_simp [hρ_pos.ne']; ring))
  have hPoly : 1 / (10 * ρ) + u / (30 * ρ) + u ^ 2 / (10 * ρ) ≤ 11 / 24 := by
    rw [show 1 / (10 * ρ) + u / (30 * ρ) + u ^ 2 / (10 * ρ) = (3 + u + 3 * u ^ 2) / (30 * ρ) by
      field_simp [hρ_pos.ne']; ring]
    have hq : 0 ≤ (ρ - 1 / 4) * (4 - ρ) :=
      mul_nonneg (by linarith only [hρ1]) (by linarith only [hρ4])
    exact (div_le_div_of_nonneg_right (by nlinarith only [hu1, huρ] :
      3 + u + 3 * u ^ 2 ≤ 3 + ρ + 3 * ρ ^ 2) (by linarith only [hρ1])).trans
      ((div_le_div_iff₀ (by linarith only [hρ1]) (by norm_num)).mpr (by nlinarith only [hq]))
  have hBound : Matrix.entryMaxNorm (accordDiagRemainder ΩStar (ΩTilde - ΩStar)) +
      κΩ * Matrix.entryMaxNorm W +
      d * Matrix.entryMaxNorm W * Matrix.entryMaxNorm (ΩTilde - ΩStar) <
      α * lam / (2 - α) := by
    have hαlam : 0 < α * lam := mul_pos hα hlam
    refine ((add_lt_add (add_lt_add_of_lt_of_le hT1 ((mul_le_mul_of_nonneg_left hW
      hκΩ.le).trans_eq hκt)) hT3).trans_eq (by ring)).trans ((mul_lt_mul_of_pos_right
      (hPoly.trans_lt (by norm_num : (11 / 24 : ℝ) < 1 / 2)) hαlam).trans_le ((by ring :
      (1 / 2 : ℝ) * (α * lam) = (α * lam) / 2) ▸ div_le_div_of_nonneg_left hαlam.le
      (by linarith only [hα1]) (by linarith only [hα])))
  obtain ⟨_, _, hEst, hUniq⟩ := strict_dual_feasibility_sharp hSigma hΘ hInv hS hlam hα
    hIrrep hTilde (hκWd.trans_lt (by norm_num)) hBound
  refine ⟨⟨ΩTilde, hEst, hUniq⟩, fun ΩHat hHat ↦ ?_⟩; rw [hUniq ΩHat hHat]
  have hs := support_and_sign_of_oracle_bound (PosDef.mem_accordDom hΘ)
    (isOracleAccordEstimator_iff.mp hTilde) (hΔr.trans hrerr)
  exact ⟨hΔr.trans hrerr, entryMaxNorm_accordInvTransform_sub_le (PosDef.mem_accordDom hΘ) hΔg1,
    hs.1, hs.2.1⟩

private theorem subgaussian_wide_threshold_setup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α σ τ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hτ : 2 < τ)
    (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hn_gt :
      let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
      let η := min (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar *
        (1 + 10 / α))) (subgDelta hp SigmaStar ΘStar α σ)
      128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) / η ^ 2 <
        (n : ℝ)) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let t := 8 * Real.sqrt 2 * (1 + σ ^ 2) * M *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    let t_wide := 8 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    1 ≤ n ∧ 0 ≤ t ∧ t ≤ t_wide ∧ t_wide ≤ accordConsistencyDelta SigmaStar ΘStar α ∧
      3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) * t_wide < omegaMin ΘStar ∧
      1 - (p : ℝ) ^ (-(τ - 2)) ≤
        μ.real {ω | Matrix.entryMaxNorm (TauCeti.sampleSecondMoment
          (fun k j ↦ X k ω j) - SigmaStar) ≤ t} := by
  intro M t t_wide; dsimp only at hn_gt; have hM := sup_diag_pos hp hSigma
  have hκΓ := kappaGamma_pos hp hSigma hΘ; have hκΩ := kappaOmega_pos_of_posDef hp hΘ
  have hω : 0 < omegaMin ΘStar := omegaMin_pos (PosDef.mem_accordDom hΘ)
    ⟨(⟨0, hp⟩, ⟨0, hp⟩), mem_matrixSupport_iff.mpr (hΘ.diag_pos (i := ⟨0, hp⟩)).ne'⟩
  let η : ℝ := min (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar *
    (1 + 10 / α))) (subgDelta hp SigmaStar ΘStar α σ)
  have hη : 0 < η := lt_min (by positivity) (subgDelta_pos hp hSigma hΘ hα σ)
  obtain ⟨hn, _, htw_lt_η, htw_sq⟩ := subgaussian_threshold_step hp hSigma
    (by positivity : 0 < 1 + 4 * σ ^ 2) hτ hη (by rw [inv_pow, ← div_eq_mul_inv]; exact hn_gt)
  have ht_le_tw : t ≤ t_wide := by
    have : 1 + σ ^ 2 ≤ 1 + 4 * σ ^ 2 := by nlinarith only [sq_nonneg σ]
    dsimp [t, t_wide]; gcongr
  have htw_lt_δ := htw_lt_η.trans_le (min_le_right _ _)
  have ht_sq : t ^ 2 = 128 * (1 + σ ^ 2) ^ 2 * M ^ 2 *
      (τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ) := by
    have hne : 1 + 4 * σ ^ 2 ≠ 0 := by positivity
    calc t ^ 2 = t_wide ^ 2 * ((1 + σ ^ 2) / (1 + 4 * σ ^ 2)) ^ 2 := by
          dsimp [t, t_wide]; field_simp [hne]
      _ = _ := by rw [htw_sq]; field_simp [hne]; ring
  have herr : 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) * t_wide <
      omegaMin ΘStar := by
    have hne : kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) ≠ 0 := by positivity
    have hmul := mul_lt_mul_of_pos_left (htw_lt_η.trans_le (min_le_left _ _))
      (by positivity : 0 < 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))
    rw [show 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) * (omegaMin ΘStar /
      (6 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))) = omegaMin ΘStar / 2 by
      field_simp [hne]; ring] at hmul; linarith only [hmul, hω]
  exact ⟨hn, (by dsimp [t]; positivity), ht_le_tw, (htw_lt_δ.trans_eq
    (subgDelta_eq_min hp SigmaStar ΘStar α σ)).le.trans (min_le_left _ _), herr,
    subgaussian_good_event_prob hn hp hSigma hindep hcov hsubG (by dsimp [t]; positivity)
      ((ht_le_tw.trans_lt htw_lt_δ).trans (subgDelta_lt_eight_mul_sup_diag hp hSigma hΘ hInv
        hα hα1 σ)).le ht_sq⟩

end SubgaussianAlgebraicAndGoodEvent

section MainSubgaussianTheorems

/-- Finite-sample elementwise, precision-matrix, and support-inclusion consistency of the ACCORD
estimator under coordinatewise sub-Gaussian tails (Theorem 4.2). -/
theorem accord_subgaussian_selection
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α σ τ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α) (hτ : 2 < τ)
    (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hn_gt :
      let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
      let δ : ℝ := min (min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
          kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
          (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
        (min (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
          (1 + 10 / α) ^ 2)) (8 * (1 + 4 * σ ^ 2) * M))
      128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * δ⁻¹ ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) < (n : ℝ)) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let lam : ℝ := 80 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaOmega ΘStar * α⁻¹ *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    let err : ℝ := 24 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaGamma SigmaStar ΘStar *
      kappaOmega ΘStar * (1 + 10 / α) *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
      let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
      (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧ ∀ ΩHat, IsAccordEstimator S lam ΩHat →
        Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ err ∧
          Matrix.entryMaxNorm (ΩHat.diagPart * ΩHat - ΘStar) ≤
            (7 / 3 : ℝ) * kappaOmega ΘStar *
              Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ∧
          matrixSupport ΩHat ⊆ matrixSupport ΘStar ∧
          ∀ i j : Fin p, err < |trueAccordParam ΘStar i j| → ΩHat i j ≠ 0} := by
  intro M lam err; dsimp only at hn_gt
  obtain ⟨hn, ht_pos, ht_lt_δ, ht_sq⟩ := subgaussian_threshold_step hp hSigma
    (by positivity : 0 < 1 + σ ^ 2) hτ (subgDelta_pos hp hSigma hΘ hα σ)
    (hn_gt.trans_eq' (by rw [subgDelta]; ring))
  set t : ℝ := 8 * Real.sqrt 2 * (1 + σ ^ 2) * M *
    Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
  refine (subgaussian_good_event_prob hn hp hSigma hindep hcov hsubG ht_pos.le
    (ht_lt_δ.trans (subgDelta_lt_eight_mul_sup_diag hp hSigma hΘ hInv hα hα1 σ)).le ht_sq).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  rw [show lam = (10 * kappaOmega ΘStar / α) * (((1 + 4 * σ ^ 2) / (1 + σ ^ 2)) * t) by
      dsimp [lam, t]; field_simp [hα.ne', (by positivity : 1 + σ ^ 2 ≠ 0)]; ring,
    show err = 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) *
      (((1 + 4 * σ ^ 2) / (1 + σ ^ 2)) * t) by
      dsimp [err, t]; field_simp [hα.ne', (by positivity : 1 + σ ^ 2 ≠ 0)]; ring]
  exact subgaussian_good_event_deterministic hp hSigma hΘ hInv
    (sampleSecondMoment_posSemidef fun k j ↦ X k ω j) hα hα1 hIrrep ht_pos ht_lt_δ hω

/-- Sample-complexity scaling and rate identity for sub-Gaussian ACCORD (Remark 4.2): holding
`γ₁, κ_{Γ*}, κ_{Ω*}, α⁻¹, σ, M` fixed, the Theorem 4.2 sample-size threshold scales at most as
`O(d² (τ log p + log 4))` (and `O(d² τ log p)` for `p ≥ 2`), while the reconstructed precision
error bound scales as `O(√((τ log p + log 4) / n))`. -/
theorem accord_subgaussian_min_sample_rate
    {p : ℕ} (hp : 1 ≤ p) {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    {α σ τ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hτ : 2 < τ) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let δ : ℝ := min (min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
        kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
        (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
      (min (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
        (1 + 10 / α) ^ 2)) (8 * (1 + 4 * σ ^ 2) * M))
    let C₀ : ℝ := max (9 * kappaGamma SigmaStar ΘStar * (1 + 10 / α))
      (max (9 * gammaOne ΘStar * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))
        ((27 / 2 : ℝ) * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
          kappaOmega ΘStar * (1 + 10 / α) ^ 2))
    let C : ℝ := 128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * C₀ ^ 2
    0 < δ ∧ 0 < C ∧
      128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * δ⁻¹ ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) ≤
        C * (maxRowDegree ΘStar : ℝ) ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) ∧
      (2 ≤ p → 128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * δ⁻¹ ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) ≤
        2 * C * (maxRowDegree ΘStar : ℝ) ^ 2 * (τ * Real.log (p : ℝ))) ∧
      ∀ n : ℕ, (7 / 3 : ℝ) * kappaOmega ΘStar * (24 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M *
          kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) *
          Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))) =
        56 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaGamma SigmaStar ΘStar *
          kappaOmega ΘStar ^ 2 * (1 + 10 / α) *
          Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ)) := by
  intro M δ C₀ C; change 0 < subgDelta hp SigmaStar ΘStar α σ ∧ _
  have hδ_pos := subgDelta_pos hp hSigma hΘ hα σ; have hM := sup_diag_pos hp hSigma
  let γ := gammaOne ΘStar; let κΓ := kappaGamma SigmaStar ΘStar; let κΩ := kappaOmega ΘStar
  let d : ℝ := (maxRowDegree ΘStar : ℝ); let a := 1 + 10 / α; let K : ℝ := 3 * κΓ * κΩ * a
  have hγ := gammaOne_pos_of_posDef hp hΘ; have hκΓ := kappaGamma_pos hp hSigma hΘ
  have hκΩ := kappaOmega_pos_of_posDef hp hΘ
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (maxRowDegree_pos_of_posDef hp hΘ)
  have h11 : 11 < a := by
    dsimp [a]; linarith only [(lt_div_iff₀ hα).mpr (by linarith only [hα1] : 10 * α < 10)]
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hκΓ)
    (by linarith only [h11])) (le_max_left _ _)
  have hC : 0 < C := (by dsimp [C]; positivity); have hK : 0 < K := by dsimp [K, κΓ, κΩ]; positivity
  have hC₀d : 0 < C₀ * d := mul_pos hC₀ (zero_lt_one.trans_le hd1)
  have hc4 : (27 / 2 : ℝ) * γ ^ 3 * κΓ ^ 2 * κΩ * a ^ 2 ≤ C₀ * d :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_mul_of_one_le_right hC₀.le hd1)
  have ht4 : (C₀ * d)⁻¹ ≤ 2 / (27 * γ ^ 3 * κΓ ^ 2 * κΩ * a ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hC₀d, div_mul_eq_mul_div,
      le_div_iff₀ (by dsimp [γ, κΓ, κΩ]; positivity)]; linarith only [hc4]
  have hinv_le_δ : (C₀ * d)⁻¹ ≤ subgDelta hp SigmaStar ΘStar α σ := by
    have hc2 : 9 * γ * κΓ * κΩ * a ≤ C₀ * d :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_mul_of_one_le_right hC₀.le hd1)
    have hc3 : 9 * γ ^ 3 * κΓ ^ 2 * κΩ * a ≤ C₀ * d :=
      ((mul_le_mul_of_nonneg_left (by nlinarith only [h11] : 9 * a ≤ (27 / 2 : ℝ) * a ^ 2)
        (show 0 ≤ γ ^ 3 * κΓ ^ 2 * κΩ from by dsimp [γ, κΓ, κΩ]; positivity)).trans
        (hc4.trans_eq' (by ring))).trans_eq' (by ring)
    refine le_min ((le_div_iff₀ hK).mpr (le_min ?_ (le_min ?_ ?_)))
      (le_min ht4 (ht4.trans ((subgTerm2_lt_eight_mul_sup_diag hp hSigma hΘ hInv hα hα1).le.trans
        (by nlinarith only [hM, sq_nonneg σ] : (8 / 3267 : ℝ) * M ≤ 8 * (1 + 4 * σ ^ 2) * M))))
    · rw [inv_mul_eq_div, div_le_iff₀ hC₀d, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hc2.trans_eq' (by dsimp [γ, κΓ, κΩ, a]; ring)
    · rw [inv_mul_eq_div, div_le_iff₀ hC₀d, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hc3.trans_eq' (by dsimp [γ, κΓ, κΩ, a]; ring)
    · have hd0 : (maxRowDegree ΘStar : ℝ) ≠ 0 := (zero_lt_one.trans_le hd1).ne'
      rw [inv_mul_eq_div, div_le_iff₀ hC₀d,
        show kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)) * (C₀ * d) = κΩ * C₀ / 3 by
          dsimp [d, κΩ]; field_simp [hd0], le_div_iff₀ (by norm_num)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hκΩ.le).trans_eq' (by ring)
  have hδ_inv_le : (subgDelta hp SigmaStar ΘStar α σ)⁻¹ ≤ C₀ * d :=
    (inv_anti₀ (inv_pos.mpr hC₀d) hinv_le_δ).trans_eq (inv_inv _)
  have hlog_nn : 0 ≤ τ * Real.log (p : ℝ) + Real.log 4 := add_nonneg (mul_nonneg (by
    linarith only [hτ]) (Real.log_nonneg (Nat.one_le_cast.mpr hp))) (Real.log_nonneg (by norm_num))
  have hmain : 128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * (subgDelta hp SigmaStar ΘStar α σ)⁻¹ ^ 2 *
      (τ * Real.log (p : ℝ) + Real.log 4) ≤ C * d ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) :=
    (by gcongr : 128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * (subgDelta hp SigmaStar ΘStar α σ)⁻¹ ^ 2 *
        (τ * Real.log (p : ℝ) + Real.log 4) ≤ 128 * (1 + σ ^ 2) ^ 2 * M ^ 2 * (C₀ * d) ^ 2 *
        (τ * Real.log (p : ℝ) + Real.log 4)).trans_eq (by dsimp [C]; ring)
  refine ⟨hδ_pos, hC, hmain, fun hp2 ↦ ?_, fun n ↦ by ring⟩
  have hlog4_le : Real.log 4 ≤ τ * Real.log (p : ℝ) := by
    have hlog2_le := Real.log_le_log (by norm_num) (by exact_mod_cast hp2 : (2 : ℝ) ≤ (p : ℝ))
    rw [show Real.log (4 : ℝ) = 2 * Real.log 2 by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by
      norm_num, Real.log_pow, Nat.cast_ofNat]]
    nlinarith only [hτ, hlog2_le, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact hmain.trans (((by gcongr; linarith only [hlog4_le] : C * d ^ 2 * (τ * Real.log (p : ℝ) +
    Real.log 4) ≤ C * d ^ 2 * (2 * (τ * Real.log (p : ℝ))))).trans_eq (by dsimp [d]; ring))

/-- Non-asymptotic perfect sign recovery for the ACCORD estimator under coordinatewise
sub-Gaussian tails (Theorem 4.3). -/
theorem accord_subgaussian_sign_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α σ τ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α) (hτ : 2 < τ)
    (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hn_gt :
      let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
      let δ : ℝ := min (min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
          kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
          (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
        (min (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
          (1 + 10 / α) ^ 2)) (8 * (1 + 4 * σ ^ 2) * M))
      let η_thresh : ℝ := min (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar *
        kappaOmega ΘStar * (1 + 10 / α))) δ
      128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) / η_thresh ^ 2 <
        (n : ℝ)) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let lam : ℝ := 80 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaOmega ΘStar * α⁻¹ *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
      let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
      (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧ ∀ ΩHat, IsAccordEstimator S lam ΩHat →
        ∀ i j : Fin p, Real.sign (ΩHat i j) = Real.sign (trueAccordParam ΘStar i j)} := by
  intro M lam; dsimp only at hn_gt
  obtain ⟨_, ht_pos, ht_le_tw, htw_le_acc, herr_lt_ωmin, hprob⟩ :=
    subgaussian_wide_threshold_setup hp hSigma hΘ hInv hα hα1 hτ hindep hcov hsubG hn_gt
  set t_wide : ℝ := 8 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M *
    Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hrec := support_recovery_on_good_event hp hSigma hΘ hInv
    (sampleSecondMoment_posSemidef fun k j ↦ X k ω j) hα hIrrep (ht_pos.trans ht_le_tw)
    htw_le_acc (hω.trans ht_le_tw)
  rw [show lam = (10 * kappaOmega ΘStar / α) * t_wide from by
    dsimp [lam, t_wide]; field_simp [hα.ne']; ring]
  exact ⟨hrec.1, fun ΩHat hHat ↦ ((hrec.2 ΩHat hHat).2.2.2.2 herr_lt_ωmin).2⟩

/-- Repaired Corollary 4.4: under the hypotheses of Theorem 4.3
and `0 ≤ φ ≤ 1`, the second-stage refitted (debiased) ACCORD estimator is unique, recovers all
true signs, and satisfies the `ℓ_∞` error bound with the omitted `κ_{Γ*}` factor restored. -/
theorem accord_debiased_subgaussian_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α σ τ φ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α) (hτ : 2 < τ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hindep : iIndepFun X μ)
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hn_gt :
      let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
      let δ : ℝ := min (min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
          kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
          (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
        (min (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
          (1 + 10 / α) ^ 2)) (8 * (1 + 4 * σ ^ 2) * M))
      let η_thresh : ℝ := min (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar *
        kappaOmega ΘStar * (1 + 10 / α))) δ
      128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2 * (τ * Real.log (p : ℝ) + Real.log 4) / η_thresh ^ 2 <
        (n : ℝ)) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let lam : ℝ := 80 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaOmega ΘStar * α⁻¹ *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    let err : ℝ := 24 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaGamma SigmaStar ΘStar *
      kappaOmega ΘStar * (1 + 10 / α) *
      Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
    1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
      let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
      (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧ ∀ ΩHat, IsAccordEstimator S lam ΩHat →
        (∃! ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve) ∧
          ∀ ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve →
            (∀ i j : Fin p, Real.sign (ΩBreve i j) = Real.sign (trueAccordParam ΘStar i j)) ∧
              Matrix.entryMaxNorm (ΩBreve - trueAccordParam ΘStar) ≤ err} := by
  intro M lam err; dsimp only at hn_gt
  obtain ⟨_, ht_pos, ht_le_tw, htw_le_acc, herr_lt_ωmin, hprob⟩ :=
    subgaussian_wide_threshold_setup hp hSigma hΘ hInv hα hα1 hτ hindep hcov hsubG hn_gt
  set t_wide : ℝ := 8 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M *
    Real.sqrt ((τ * Real.log (p : ℝ) + Real.log 4) / (n : ℝ))
  have hκΓ := kappaGamma_pos hp hSigma hΘ; have hκΩ := kappaOmega_pos_of_posDef hp hΘ
  have hlam_eq : lam = (10 * kappaOmega ΘStar / α) * t_wide := by
    dsimp [lam, t_wide]; field_simp [hα.ne']; ring
  have herr_eq : err = 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α) *
      t_wide := by dsimp [err, t_wide]; ring
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hrec := support_recovery_on_good_event hp hSigma hΘ hInv
    (sampleSecondMoment_posSemidef fun k j ↦ X k ω j) hα hIrrep (ht_pos.trans ht_le_tw)
    htw_le_acc (hω.trans ht_le_tw)
  set r := 3 * kappaGamma SigmaStar ΘStar * (kappaOmega ΘStar *
    Matrix.entryMaxNorm (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar) + lam)
  have hr_le_err : r ≤ err := (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (hω.trans ht_le_tw) hκΩ.le) hlam_eq.le) (by positivity)).trans_eq
    (by dsimp [err, t_wide]; field_simp [hα.ne']; ring)
  have hr_oracle : r ≤ min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
      kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) :=
    hr_le_err.trans (herr_eq ▸ mul_comm _ t_wide ▸ (le_div_iff₀ (by positivity : 0 < 3 *
      kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))).mp
      ((accordConsistencyDelta_def SigmaStar ΘStar α ▸ htw_le_acc).trans (min_le_left _ _)))
  rw [hlam_eq]; refine ⟨hrec.1, fun ΩHat hHat ↦ ?_⟩
  have hdeb := debiased_recovery_on_good_event hp hSigma hΘ hInv
    (sampleSecondMoment_posSemidef fun k j ↦ X k ω j) (hlam_eq ▸ mul_nonneg (div_nonneg
      (mul_nonneg (by norm_num) hκΩ.le) hα.le) (ht_pos.trans ht_le_tw)) hφ0 hφ1
    ((hrec.2 ΩHat hHat).2.2.2.2 herr_lt_ωmin).1 hr_oracle
  rw [← hlam_eq]; exact ⟨hdeb.1, fun ΩBreve hBreve ↦ ⟨((hdeb.2 ΩBreve hBreve).2.2.2.2
    (hr_le_err.trans_lt (herr_eq ▸ herr_lt_ωmin))).2, (hdeb.2 ΩBreve hBreve).2.1.trans hr_le_err⟩⟩

end MainSubgaussianTheorems

section CounterexampleWithoutKappaGamma

private theorem posDef_smul_one {p : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Matrix.one_apply, eq_comm]
  · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact mul_pos hc (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩)

private theorem linftyOpNorm_smul_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) : Matrix.linftyOpNorm (c • (1 : Matrix ι ι ℝ)) = c := by
  have hrow (i : ι) : ∑ j : ι, |(c • (1 : Matrix ι ι ℝ)) i j| = c := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.one_apply_ne hj.symm]) (by simp)]
    simp [abs_of_nonneg hc]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_antisymm ((linftyOpNorm_le_iff hc).mpr fun i ↦ (hrow i).le)
    ((hrow i₀).symm.trans_le (sum_abs_row_le_linftyOpNorm _ i₀))

/-- Counterexample refuting the verbatim `ℓ_∞` error bound of Corollary 4.4 when `κ_{Γ*}` is
omitted: at `p = 2, τ = 4, α = 1/2, φ = 1/2, σ = 1`, `Σ* = (1/10000) I₂`, `Θ* = 10000 I₂`, and
i.i.d. centered continuous (`NullSingletonClass`) Gaussian coordinates with variance `1/10000`,
all hypotheses of Theorem 4.3 and `0 ≤ φ < 1` hold while the un-repaired probability bound
fails. -/
theorem not_corollary_4_4_without_kappaGamma :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (_ : 1 ≤ n) (ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure ν)
      (_ : NullSingletonClass ν) (X : Fin n → Ω → Fin 2 → ℝ)
      (SigmaStar ΘStar : Matrix (Fin 2) (Fin 2) ℝ) (α σ τ φ : ℝ),
      SigmaStar.PosDef ∧ ΘStar.PosDef ∧ ΘStar * SigmaStar = 1 ∧ 0 < α ∧ α < 1 ∧
      IrrepresentabilityCondition SigmaStar ΘStar α ∧ 2 < τ ∧ 0 ≤ φ ∧ φ < 1 ∧ iIndepFun X μ ∧
      (∀ k : Fin n, HasLaw (X k) ν μ) ∧
      (∀ k : Fin n, ∀ i : Fin 2, ∫ ω, X k ω i ∂μ = 0) ∧
      (∀ k : Fin n, ∀ i j : Fin 2, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j) ∧
      (∀ k : Fin n, ∀ j : Fin 2,
        HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ) ∧
      (let M : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
       let δ : ℝ := min (min (1 / (3 * gammaOne ΘStar)) (min (1 / (3 * gammaOne ΘStar ^ 3 *
           kappaGamma SigmaStar ΘStar)) (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
           (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
         (min (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 * kappaOmega ΘStar *
           (1 + 10 / α) ^ 2)) (8 * (1 + 4 * σ ^ 2) * M))
       let η_thresh : ℝ := min (omegaMin ΘStar / (6 * kappaGamma SigmaStar ΘStar *
         kappaOmega ΘStar * (1 + 10 / α))) δ
       128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2 * (τ * Real.log (2 : ℝ) + Real.log 4) /
         η_thresh ^ 2 < (n : ℝ)) ∧
      (let M : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
       let lam : ℝ := 80 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaOmega ΘStar * α⁻¹ *
         Real.sqrt ((τ * Real.log (2 : ℝ) + Real.log 4) / (n : ℝ))
       let err_verbatim : ℝ := 24 * Real.sqrt 2 * (1 + 4 * σ ^ 2) * M * kappaOmega ΘStar *
         (1 + 10 / α) * Real.sqrt ((τ * Real.log (2 : ℝ) + Real.log 4) / (n : ℝ))
       ¬ (1 - (2 : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
         let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
         (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧ ∀ ΩHat, IsAccordEstimator S lam ΩHat →
           (∃! ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve) ∧
             ∀ ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve →
               (∀ i j : Fin 2,
                   Real.sign (ΩBreve i j) = Real.sign (trueAccordParam ΘStar i j)) ∧
                 Matrix.entryMaxNorm (ΩBreve - trueAccordParam ΘStar) ≤ err_verbatim}) ∧
       ¬ (1 - (2 : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
         let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
         ∃ ΩHat ΩBreve, IsAccordEstimator S lam ΩHat ∧ IsDebiasedAccordEstimator S ΩHat lam φ
           ΩBreve ∧ Matrix.entryMaxNorm (ΩBreve - trueAccordParam ΘStar) ≤ err_verbatim})) := by
  let n₀ : ℕ := 50000000000
  let g₀ : Measure ℝ := gaussianReal 0 1
  let ν_std : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ g₀
  let scale : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v j ↦ (1 / 100 : ℝ) * v j
  let ν : Measure (Fin 2 → ℝ) := ν_std.map scale
  let Ω₀ := Fin n₀ → Fin 2 → ℝ
  let μ₀ : Measure Ω₀ := Measure.pi fun _ : Fin n₀ ↦ ν_std
  let X₀ : Fin n₀ → Ω₀ → Fin 2 → ℝ := fun k ω ↦ scale (ω k)
  let Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10000 : ℝ) • 1
  let Θ₀ : Matrix (Fin 2) (Fin 2) ℝ := (10000 : ℝ) • 1
  have hSigmaPD : Sigma₀.PosDef := posDef_smul_one (by norm_num)
  have hΘPD : Θ₀.PosDef := posDef_smul_one (by norm_num)
  have hInv : Θ₀ * Sigma₀ = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hΩStar_eq : trueAccordParam Θ₀ = (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [trueAccordParam_def, accordTransform_apply_self (PosDef.mem_accordDom hΘPD)]
      simp [Θ₀, show Real.sqrt (10000 : ℝ) = 100 by rw [show (10000 : ℝ) = (100 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]]
    · simp [Θ₀, hij]
  have hSupp_eq : matrixSupport Θ₀ = Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦ ij.1 = ij.2 := by
    ext ⟨i, j⟩; by_cases hij : i = j <;> simp [Θ₀, hij]
  have hdiag_inv : (trueAccordParam Θ₀).diagPart⁻¹ = (1 / 100 : ℝ) • 1 := by
    rw [inv_diagPart_of_mem_accordDom (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘPD)),
      hΩStar_eq]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hγ_eq : gammaOne Θ₀ = 1 / 100 :=
    (gammaOne_def _).trans (hdiag_inv ▸ linftyOpNorm_smul_one (by norm_num))
  have hκΩ_eq : kappaOmega Θ₀ = 100 :=
    (kappaOmega_def _).trans (hΩStar_eq ▸ linftyOpNorm_smul_one (by norm_num))
  have hd_eq : maxRowDegree Θ₀ = 1 := le_antisymm ((maxRowDegree_mono_of_support_subset fun
    ⟨i, j⟩ ↦ by by_cases hij : i = j <;> simp [Θ₀, hij]).trans (maxRowDegree_one (by omega)).le)
    (maxRowDegree_pos_of_posDef (by omega) hΘPD)
  have hω_eq : omegaMin Θ₀ = 100 := by
    have hne : (matrixSupport Θ₀).Nonempty := ⟨(0, 0), by simp [hSupp_eq]⟩
    rw [omegaMin_of_nonempty hne, hΩStar_eq]; exact le_antisymm ((Finset.inf'_le _ (show (0, 0) ∈
      matrixSupport Θ₀ by simp [hSupp_eq])).trans_eq (by simp)) (Finset.le_inf' hne _ fun ij hij ↦
      by simp [show ij.1 = ij.2 by simpa [hSupp_eq] using hij])
  have hHess (u v : Fin 2 × Fin 2) (hv : v.1 = v.2) : accordPopHessian Sigma₀
      (trueAccordParam Θ₀) u v = if u.1 = v.1 ∧ u.2 = v.2 then (1 / 5000 : ℝ) else 0 := by
    rw [accordPopHessian_def, hdiag_inv, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Finset.sum_eq_single v (fun _ _ hx ↦ by simp [upsilonMatrix_apply, hx])
      (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, upsilonMatrix_apply, hv,
      ↓reduceIte, and_true, Sigma₀]
    split_ifs with huv
    · rw [huv.1, huv.2, Matrix.one_apply_eq]; norm_num
    · rcases not_and_or.mp huv with h | h <;> simp [Matrix.one_apply_ne h]
  have hA_eq : submatrixSS (accordPopHessian Sigma₀ (trueAccordParam Θ₀)) (matrixSupport Θ₀) =
      (1 / 5000 : ℝ) • (1 : Matrix (matrixSupport Θ₀) (matrixSupport Θ₀) ℝ) := by
    ext u v; rw [submatrixSS_apply, hHess u.1 v.1 (by simpa [hSupp_eq] using v.2)]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, show u.1.1 ≠ v.1.1 from fun h ↦ huv (Subtype.ext (Prod.ext h
        ((by simpa [hSupp_eq] using u.2 : u.1.1 = u.1.2).symm.trans (h.trans
          (by simpa [hSupp_eq] using v.2)))))]
  have hB_eq : submatrixScS (accordPopHessian Sigma₀ (trueAccordParam Θ₀))
      (matrixSupport Θ₀) = 0 := by
    ext u v; rw [submatrixScS_apply, hHess u.1 v.1 (by simpa [hSupp_eq] using v.2),
      Matrix.zero_apply, ite_eq_right_iff]
    have hu : u.1.1 ≠ u.1.2 := by simpa [hSupp_eq] using u.2
    have hv : v.1.1 = v.1.2 := by simpa [hSupp_eq] using v.2
    exact fun ⟨h1, h2⟩ ↦ absurd (h1.trans (hv.trans h2.symm)) hu
  have hIrrep : IrrepresentabilityCondition Sigma₀ Θ₀ (1 / 2) := by
    rw [irrepresentabilityCondition_iff, hB_eq, Matrix.zero_mul, linftyOpNorm_zero]; norm_num
  have hκΓ_eq : kappaGamma Sigma₀ Θ₀ = 5000 := by
    have hAinv : (submatrixSS (accordPopHessian Sigma₀ (trueAccordParam Θ₀))
        (matrixSupport Θ₀))⁻¹ = (5000 : ℝ) • 1 := Matrix.inv_eq_right_inv <| by
      rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    have : Nonempty (matrixSupport Θ₀) := ⟨⟨(0, 0), by simp [hSupp_eq]⟩⟩
    rw [kappaGamma_def, hAinv]; exact linftyOpNorm_smul_one (by norm_num)
  have hM_eq : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin 2 ↦
      Sigma₀ i i) = 1 / 10000 := le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [Sigma₀])
    ((Finset.le_sup' (fun i ↦ Sigma₀ i i) (Finset.mem_univ (0 : Fin 2))).trans_eq'
      (by simp [Sigma₀]))
  have hm_scale : Measurable scale :=
    measurable_pi_iff.mpr fun _ ↦ measurable_const.mul (measurable_pi_apply _)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← Set.preimage_univ (f := scale), ← Measure.map_apply hm_scale MeasurableSet.univ,
      measure_univ]⟩
  have hg₀_null : NullSingletonClass g₀ := nullSingletonClass_gaussianReal one_ne_zero
  have hν_null : NullSingletonClass ν := ⟨fun x ↦ by
    have hsub : scale ⁻¹' {x} ⊆ (fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' {100 * x 0} := by
      intro v hv; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hv ⊢
      have h0 := congr_fun hv 0; dsimp [scale] at h0; linarith
    have heval : ν_std ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' {100 * x 0}) = g₀ {100 * x 0} := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton _),
        (measurePreserving_eval (fun _ : Fin 2 ↦ g₀) 0).map_eq]
    rw [Measure.map_apply hm_scale (MeasurableSet.singleton x)]
    exact measure_mono_null hsub (heval ▸ hg₀_null.measure_singleton _)⟩
  have hlaw_row (k : Fin n₀) : HasLaw (fun ω : Ω₀ ↦ ω k) ν_std μ₀ :=
    (measurePreserving_eval (fun _ : Fin n₀ ↦ ν_std) k).hasLaw
  have hlaw_X (k : Fin n₀) : HasLaw (X₀ k) ν μ₀ :=
    (HasLaw.mk hm_scale.aemeasurable rfl).comp (hlaw_row k)
  have hlaw_coord (j : Fin 2) : HasLaw (fun v : Fin 2 → ℝ ↦ v j) g₀ ν_std :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ g₀) j).hasLaw
  have hlaw_ω (k : Fin n₀) (j : Fin 2) : HasLaw (fun ω : Ω₀ ↦ ω k j) g₀ μ₀ :=
    (hlaw_coord j).comp (hlaw_row k)
  have hindep : iIndepFun X₀ μ₀ := iIndepFun_pi
    (X := fun (_ : Fin n₀) (v : Fin 2 → ℝ) j ↦ (1 / 100 : ℝ) * v j) fun _ ↦
    hm_scale.aemeasurable
  have hmean (k : Fin n₀) (i : Fin 2) : ∫ ω, X₀ k ω i ∂μ₀ = 0 := by
    change ∫ ω, (1 / 100 : ℝ) * ω k i ∂μ₀ = 0
    rw [integral_const_mul, (hlaw_ω k i).integral_eq, integral_id_gaussianReal, mul_zero]
  have hvar_g₀ : ∫ z : ℝ, z ^ 2 ∂g₀ = 1 := by
    have h := variance_eq_integral (μ := g₀) measurable_id.aemeasurable
    dsimp [id] at h
    rw [variance_id_gaussianReal, integral_id_gaussianReal] at h
    simpa using h.symm
  have hcov (k : Fin n₀) (i j : Fin 2) : ∫ ω, X₀ k ω i * X₀ k ω j ∂μ₀ = Sigma₀ i j := by
    rw [show (fun ω : Ω₀ ↦ X₀ k ω i * X₀ k ω j) = (fun v : Fin 2 → ℝ ↦ (1 / 10000 : ℝ) *
        (v i * v j)) ∘ fun ω ↦ ω k from funext fun ω ↦ by dsimp [X₀, scale]; ring,
      (hlaw_row k).integral_comp (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_const_mul]
    by_cases hij : i = j
    · subst hij
      rw [show (fun v : Fin 2 → ℝ ↦ v i * v i) = (fun z : ℝ ↦ z ^ 2) ∘ fun v ↦ v i from
          funext fun _ ↦ (sq _).symm,
        (hlaw_coord i).integral_comp (Measurable.aestronglyMeasurable (by fun_prop)), hvar_g₀]
      simp [Sigma₀]
    · have hind_ν : iIndepFun (fun (a : Fin 2) (v : Fin 2 → ℝ) ↦ v a) ν_std :=
        iIndepFun_pi (X := fun (_ : Fin 2) x ↦ x) fun _ ↦ measurable_id.aemeasurable
      have hmean0 (a : Fin 2) : ∫ v : Fin 2 → ℝ, v a ∂ν_std = 0 :=
        (hlaw_coord a).integral_eq.trans integral_id_gaussianReal
      have hint (a : Fin 2) : Integrable (fun v : Fin 2 → ℝ ↦ v a) ν_std :=
        (hlaw_coord a).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
      have hprod := (hind_ν.indepFun hij).integral_bilin (hint i) (hint j)
        (ContinuousLinearMap.mul ℝ ℝ)
      rw [show ∫ v : Fin 2 → ℝ, v i * v j ∂ν_std = 0 by
        simpa [ContinuousLinearMap.mul_apply', hmean0 i] using hprod]
      simp [Sigma₀, hij]
  have hsubG (k : Fin n₀) (j : Fin 2) : HasSubgaussianMGF
      (fun ω ↦ X₀ k ω j / Real.sqrt (Sigma₀ j j)) ((1 : ℝ) ^ 2).toNNReal μ₀ := by
    have hsqrt : Real.sqrt (Sigma₀ j j) = 1 / 100 := by
      rw [show Sigma₀ j j = (1 / 100 : ℝ) ^ 2 by simp [Sigma₀]; norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [show (fun ω ↦ X₀ k ω j / Real.sqrt (Sigma₀ j j)) = fun ω ↦ ω k j from
      funext fun ω ↦ by simp [X₀, scale, hsqrt]; ring,
      show ((1 : ℝ) ^ 2).toNNReal = 1 by ext; simp]
    exact hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw_ω k j)
  have hlog_lt : (4 : ℝ) * Real.log 2 + Real.log 4 < 6 := by
    rw [show Real.log (4 : ℝ) = 2 * Real.log 2 by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by
      norm_num, Real.log_pow, Nat.cast_ofNat]]; linarith only [Real.log_two_lt_d9]
  have hthr_lt : 128 * (1 + 4 * (1 : ℝ) ^ 2) ^ 2 * (Finset.univ.sup' ⟨⟨0, by omega⟩,
      Finset.mem_univ _⟩ fun i ↦ Sigma₀ i i) ^ 2 * ((4 : ℝ) * Real.log (2 : ℝ) + Real.log 4) /
      (min (omegaMin Θ₀ / (6 * kappaGamma Sigma₀ Θ₀ * kappaOmega Θ₀ * (1 + 10 / (1 / 2 : ℝ))))
        (subgDelta (by omega) Sigma₀ Θ₀ (1 / 2) 1)) ^ 2 < (n₀ : ℝ) := by
    rw [hM_eq, show min (omegaMin Θ₀ / (6 * kappaGamma Sigma₀ Θ₀ * kappaOmega Θ₀ *
        (1 + 10 / (1 / 2 : ℝ)))) (subgDelta (by omega) Sigma₀ Θ₀ (1 / 2) 1) = 1 / 14883750 by
      rw [subgDelta, hM_eq, hγ_eq, hκΩ_eq, hκΓ_eq, hd_eq, hω_eq]; norm_num]
    exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog_lt (by norm_num))
      (by norm_num)).trans (by norm_num [n₀])
  refine ⟨Ω₀, inferInstance, μ₀, inferInstance, n₀, by omega, ν, hν_prob, hν_null, X₀,
    Sigma₀, Θ₀, 1 / 2, 1, 4, 1 / 2, hSigmaPD, hΘPD, hInv, by norm_num, by norm_num, hIrrep,
    by norm_num, by norm_num, by norm_num, hindep, hlaw_X, hmean, hcov, hsubG, hthr_lt, ?_⟩
  dsimp only; let s₀ := Real.sqrt (((4 : ℝ) * Real.log 2 + Real.log 4) / (n₀ : ℝ))
  set M₀ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ Sigma₀ i i
  set lam := 80 * Real.sqrt 2 * (1 + 4 * (1 : ℝ) ^ 2) * M₀ * kappaOmega Θ₀ * (1 / 2 : ℝ)⁻¹ * s₀
  set err_v := 24 * Real.sqrt 2 * (1 + 4 * (1 : ℝ) ^ 2) * M₀ * kappaOmega Θ₀ *
    (1 + 10 / (1 / 2 : ℝ)) * s₀
  set E1 : Set Ω₀ := {ω | let S := TauCeti.sampleSecondMoment (fun k j ↦ X₀ k ω j)
    (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧ ∀ ΩHat, IsAccordEstimator S lam ΩHat →
      (∃! ΩBreve, IsDebiasedAccordEstimator S ΩHat lam (1 / 2) ΩBreve) ∧ ∀ ΩBreve,
        IsDebiasedAccordEstimator S ΩHat lam (1 / 2) ΩBreve → (∀ i j : Fin 2,
          Real.sign (ΩBreve i j) = Real.sign (trueAccordParam Θ₀ i j)) ∧
          Matrix.entryMaxNorm (ΩBreve - trueAccordParam Θ₀) ≤ err_v}
  set E2 : Set Ω₀ := {ω | let S := TauCeti.sampleSecondMoment (fun k j ↦ X₀ k ω j); ∃ ΩHat ΩBreve,
    IsAccordEstimator S lam ΩHat ∧ IsDebiasedAccordEstimator S ΩHat lam (1 / 2) ΩBreve ∧
      Matrix.entryMaxNorm (ΩBreve - trueAccordParam Θ₀) ≤ err_v}
  have hlog2 : Real.log ((2 : ℕ) : ℝ) = Real.log (2 : ℝ) := by norm_num
  have hthr_lt' := hthr_lt; rw [← hlog2] at hthr_lt'
  obtain ⟨_, ht_pos, ht_le_tw, htw_le_acc, herr_lt_ωmin, hprobG⟩ :=
    subgaussian_wide_threshold_setup (by omega) hSigmaPD hΘPD hInv (by norm_num) (by norm_num)
      (by norm_num) hindep hcov hsubG hthr_lt'
  rw [hlog2] at ht_pos ht_le_tw htw_le_acc herr_lt_ωmin hprobG
  set t := 8 * Real.sqrt 2 * (1 + (1 : ℝ) ^ 2) * M₀ * s₀
  set t_wide := 8 * Real.sqrt 2 * (1 + 4 * (1 : ℝ) ^ 2) * M₀ * s₀
  let G : Set Ω₀ := {ω |
    Matrix.entryMaxNorm (TauCeti.sampleSecondMoment (fun k j ↦ X₀ k ω j) - Sigma₀) ≤ t}
  have hG_meas : MeasurableSet G := by
    rw [show G = ⋂ i : Fin 2, ⋂ j : Fin 2, {ω : Ω₀ | |TauCeti.sampleSecondMoment
        (fun k l ↦ X₀ k ω l) i j - Sigma₀ i j| ≤ t} by
      ext ω; simp only [G, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [entryMaxNorm_le_iff_of_nonneg ht_pos]; simp only [Matrix.sub_apply]]
    have hX (k : Fin n₀) (l : Fin 2) : Measurable fun ω : Ω₀ ↦ X₀ k ω l :=
      measurable_const.mul ((measurable_pi_apply l).comp (measurable_pi_apply k))
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp (.sub (by
        rw [show (fun ω : Ω₀ ↦ TauCeti.sampleSecondMoment (fun k l ↦ X₀ k ω l) i j) =
          fun ω ↦ (1 / (n₀ : ℝ)) * ∑ k : Fin n₀, X₀ k ω i * X₀ k ω j from funext fun ω ↦
          sampleSecondMoment_apply_real _ i j]; fun_prop) measurable_const)) measurable_const
  have hval_2 : (2 : ℝ) ^ (-((4 : ℝ) - 2)) = 1 / 4 := by
    rw [show -((4 : ℝ) - 2) = (-2 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
  have hGc_le : μ₀.real Gᶜ ≤ 1 / 4 := by
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num, hval_2] at hprobG
    rw [measureReal_compl hG_meas, show μ₀.real (Set.univ : Set Ω₀) = 1 by simp]
    linarith only [hprobG]
  have hlog_pos : 0 < (4 : ℝ) * Real.log 2 + Real.log 4 :=
    add_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (Real.log_pos (by norm_num))
  have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := by norm_num [n₀]
  have hs_pos : 0 < Real.sqrt 2 * s₀ :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hlog_pos hn0_pos))
  have hnot_in_G : ∀ ω ∈ G, ω ∉ E2 := by
    intro ω hω ⟨ΩHat, ΩBreve, hHat, hBreve, hnorm⟩
    let S := TauCeti.sampleSecondMoment (fun k j ↦ X₀ k ω j)
    have hrec := support_recovery_on_good_event (by omega) hSigmaPD hΘPD hInv
      (sampleSecondMoment_posSemidef fun k j ↦ X₀ k ω j) (by norm_num) hIrrep
      (ht_pos.trans ht_le_tw) htw_le_acc (hω.trans ht_le_tw)
    have hSuppHat : matrixSupport ΩHat = matrixSupport Θ₀ := by
      rw [show lam = (10 * kappaOmega Θ₀ / (1 / 2 : ℝ)) * t_wide by dsimp [lam, t_wide]; ring]
        at hHat; exact ((hrec.2 ΩHat hHat).2.2.2.2 herr_lt_ωmin).1
    have hO : IsSupportConstrainedAccordEstimator S (matrixSupport Θ₀) ((1 / 2 : ℝ) * lam)
        ΩBreve := by rwa [isDebiasedAccordEstimator_iff, hSuppHat] at hBreve
    have hlam_nn : 0 ≤ (1 / 2 : ℝ) * lam := by
      dsimp [lam]; rw [hM_eq, hκΩ_eq]; linarith only [hs_pos]
    obtain ⟨Z, hKKT⟩ := (isSupportConstrainedAccordEstimator_iff_exists_kkt
      (sampleSecondMoment_posSemidef fun k j ↦ X₀ k ω j) hlam_nn fun i ↦ by simp [hSupp_eq]).mp hO
    rcases isSupportConstrainedAccordKKT_iff.mp hKKT with ⟨hDomB, hSuppB, hSubB, hEqB⟩
    have hB00_pos : 0 < ΩBreve 0 0 := mem_accordDom_iff.mp hDomB 0
    have hB01_zero : ΩBreve 0 1 = 0 := hSuppB (0, 1) (by simp [hSupp_eq])
    have hZ00 : Z 0 0 = 1 := by
      rw [(memEntryL1Subdiff_iff.mp hSubB 0 0).1 hB00_pos.ne', Real.sign_of_pos hB00_pos]
    have hS00_diff : |S 0 0 - 1 / 10000| ≤ (16 / 10000 : ℝ) * Real.sqrt 2 * s₀ := by
      have h00 := (Matrix.abs_entry_le_entryMaxNorm (S - Sigma₀) 0 0).trans hω
      simp only [Matrix.sub_apply, Sigma₀, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00
      refine h00.trans_eq ?_; dsimp [t]; rw [hM_eq]; ring
    have hS00_scaled : |10000 * S 0 0 - 1| ≤ 16 * Real.sqrt 2 * s₀ := by
      rw [show 10000 * S 0 0 - 1 = 10000 * (S 0 0 - 1 / 10000) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000)]
      linarith only [hS00_diff]
    have hKKT00 := congr_fun (congr_fun hEqB 0) 0; rw [restrictSupport_apply,
      ite_eq_left_iff.mpr (by simp [hSupp_eq]), Matrix.zero_apply] at hKKT00
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      inv_diagPart_apply hDomB, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, hB01_zero,
      zero_mul, add_zero, hZ00, mul_one] at hKKT00
    change -(ΩBreve 0 0)⁻¹ + ΩBreve 0 0 * S 0 0 + 1 / 2 * lam = 0 at hKKT00
    have herr_eq : err_v = (126 / 5 : ℝ) * Real.sqrt 2 * s₀ := by
      dsimp [err_v]; rw [hM_eq, hκΩ_eq]; ring
    have hlam_eq2 : (1 / 2 : ℝ) * lam = 4 * Real.sqrt 2 * s₀ := by
      dsimp [lam]; rw [hM_eq, hκΩ_eq]; ring
    have hquad : (100 - ΩBreve 0 0) * (100 + ΩBreve 0 0) =
        10000 * ΩBreve 0 0 * (4 * Real.sqrt 2 * s₀) +
          ΩBreve 0 0 ^ 2 * (10000 * S 0 0 - 1) := by
      have hmul := congr_arg (fun z ↦ 10000 * ΩBreve 0 0 * z) hKKT00
      rw [hlam_eq2, mul_zero] at hmul
      have halg : 10000 * ΩBreve 0 0 * (-(ΩBreve 0 0)⁻¹ + ΩBreve 0 0 * S 0 0 +
          4 * Real.sqrt 2 * s₀) = -((100 - ΩBreve 0 0) * (100 + ΩBreve 0 0)) +
          (10000 * ΩBreve 0 0 * (4 * Real.sqrt 2 * s₀) +
            ΩBreve 0 0 ^ 2 * (10000 * S 0 0 - 1)) := by
        field_simp [hB00_pos.ne']; ring
      linarith only [hmul, halg]
    have herr_v_lt1 : err_v < 1 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
      rw [herr_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (div_nonneg hlog_pos.le hn0_pos.le)]
      exact ((mul_lt_mul_of_pos_left ((div_lt_div_of_pos_right hlog_lt hn0_pos).trans
        (by norm_num [n₀] : 6 / (n₀ : ℝ) < 1 / 2000)) (by norm_num)).trans (by norm_num)))
    have hdiff_le : |ΩBreve 0 0 - 100| ≤ err_v := by simpa [hΩStar_eq] using
      (Matrix.abs_entry_le_entryMaxNorm (ΩBreve - trueAccordParam Θ₀) 0 0).trans hnorm
    have hB00_lo : 99 < ΩBreve 0 0 := by linarith only [(abs_le.mp hdiff_le).1, herr_v_lt1]
    have hB00_hi : ΩBreve 0 0 < 101 := by linarith only [(abs_le.mp hdiff_le).2, herr_v_lt1]
    rw [herr_eq] at hdiff_le
    have h1 : (100 - ΩBreve 0 0) * (100 + ΩBreve 0 0) ≤ ((126 / 5 : ℝ) *
        (Real.sqrt 2 * s₀)) * 201 := mul_le_mul (by linarith only [(abs_le.mp hdiff_le).1])
      (by linarith only [hB00_hi]) (by linarith only [hB00_lo]) (by linarith only [hs_pos])
    have h2 : -(101 ^ 2 * (16 * (Real.sqrt 2 * s₀))) ≤
        ΩBreve 0 0 ^ 2 * (10000 * S 0 0 - 1) := by
      have hS_lo : -(16 * (Real.sqrt 2 * s₀)) ≤ 10000 * S 0 0 - 1 := by
        linarith only [(abs_le.mp hS00_scaled).1]
      have hsq_le : ΩBreve 0 0 ^ 2 ≤ 101 ^ 2 := by nlinarith only [hB00_lo, hB00_hi]
      calc -(101 ^ 2 * (16 * (Real.sqrt 2 * s₀)))
          = 101 ^ 2 * -(16 * (Real.sqrt 2 * s₀)) := by ring
        _ ≤ ΩBreve 0 0 ^ 2 * -(16 * (Real.sqrt 2 * s₀)) := by nlinarith only [hsq_le, hs_pos]
        _ ≤ ΩBreve 0 0 ^ 2 * (10000 * S 0 0 - 1) :=
            mul_le_mul_of_nonneg_left hS_lo (sq_nonneg _)
    nlinarith only [h1, h2, hquad, hB00_lo, hs_pos]
  have hbound2 : μ₀.real E2 ≤ 1 / 4 := (measureReal_mono (s₁ := E2) (s₂ := Gᶜ)
    (fun ω hω hG ↦ hnot_in_G ω hG hω) (measure_ne_top μ₀ _)).trans hGc_le
  have hbound1 : μ₀.real E1 ≤ 1 / 4 := (measureReal_mono (s₁ := E1) (s₂ := E2)
    (fun ω ⟨⟨ΩHat, hHat, _⟩, hAll⟩ ↦ let ⟨⟨ΩBreve, hBreve, _⟩, hBAll⟩ := hAll ΩHat hHat
      ⟨ΩHat, ΩBreve, hHat, hBreve, (hBAll ΩBreve hBreve).2⟩) (measure_ne_top μ₀ _)).trans hbound2
  rw [hval_2]; exact ⟨by linarith only [hbound1], by linarith only [hbound2]⟩

end CounterexampleWithoutKappaGamma

end Papers.arxiv_2412_11554

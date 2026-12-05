module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.NoiseAndMainBounds
import Mathlib.Data.Nat.Log

/-!
# Dyadic Symmetric Minmax Trend Filtering (DSMTF) and Prefix-Sum Algorithm (`arXiv:2410.03041v4`)

Formalization of Dyadic Symmetric Minmax Trend Filtering (`DSMTF`) from `arXiv:2410.03041v4`
(`mtf.tex`, `mainthmproof.tex`, and `simu.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Interval family and well-posedness (`mtf.tex`)**: `dsmtfIntervals_nonempty`,
  `isClosedIntervalAt_dsmtfIntervals`, `isClosedIntervalFamily_dsmtfIntervals`, `dsmtfLower`,
  `dsmtfUpper`, `IsDSMTF`, `dsmtfEstimator`, `dsmtfLower_le_dsmtfUpper`, `isDSMTF_midpoint`,
  `exists_isDSMTF`, `dsmtfLower_zero`, `dsmtfUpper_zero`, `isDSMTF_zero_iff`, `prop_determ_dsmtf`.
- **DSMTF noise and estimation error bounds (`mainthmproof.tex`)**: `card_dsmtfIntervals_le`,
  `prop_noise_dsmtf`, `dsmtfLocalSD`, `thm_maingeneral_dsmtf_pointwise`,
  `thm_maingeneral_dsmtf_pointwise_minmax`, `thm_maingeneral_dsmtf`,
  `thm_maingeneral_dsmtf_minmax`.
- **Gram normal equations, constructive `O(d^3)` SPD solver, and `O(n (log n)^2)` prefix-sum
  algorithm (`simu.tex`)**: `intervalGram`, `intervalMomentVec`, `intervalGram_symm`,
  `intervalGram_posDef`, `normalEq_eval_eq_localPolyProj`, `localPolyProj_eq_self_of_card_le`,
  `schurComplement`, `spdSolve`, `spdSolveOps`, `spdSolveOps_le`, `spdSolve_correct`,
  `prefixGram`, `prefixMoment`, `prefixGram_sub_eq`, `prefixMoment_sub_eq`, `dsmtfLeftEp`,
  `dsmtfRightEp`, `prefixLocalProj`, `prefixLocalProj_eq_localPolyProj`, `computeDSMTF`,
  `isDSMTF_computeDSMTF`, `dsmtfCompOps`, `simu_dsmtfCompOps_bound`.

## Source correspondence

- `mtf.tex`, `mainthmproof.tex`, and `simu.tex` of `arXiv:2410.03041v4`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal BigOperators Matrix

/-! ### 1. DSMTF Interval Family and Well-Posedness (`mtf.tex`) -/

section DSMTFWellPosedness

/-- The symmetric dyadic collection `dsmtfIntervals i` is always nonempty. -/
theorem dsmtfIntervals_nonempty {n : ℕ} (i : Fin n) : (dsmtfIntervals i).Nonempty :=
  ⟨{i}, singleton_mem_dsmtfIntervals i⟩

/-- The nested symmetric dyadic family `dsmtfIntervals i` is closed under intersection. -/
theorem isClosedIntervalAt_dsmtfIntervals {n : ℕ} (i : Fin n) :
    IsClosedIntervalAt i (dsmtfIntervals i) := by
  rw [isClosedIntervalAt_iff]
  refine ⟨dsmtfIntervals_nonempty i, fun I hI ↦ ?_, fun J₁ h₁ J₂ h₂ ↦ ?_⟩
  · rcases mem_dsmtfIntervals_iff.mp hI with rfl | ⟨j, rfl⟩
    · exact ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i⟩
    · exact ⟨symmInterval_mem_discreteIntervals i (2 ^ j), self_mem_symmInterval i (2 ^ j)⟩
  · have hi₁ : i ∈ J₁ := by
      rcases mem_dsmtfIntervals_iff.mp h₁ with rfl | ⟨j, rfl⟩
      · exact Finset.mem_singleton_self i
      · exact self_mem_symmInterval i (2 ^ j)
    have hi₂ : i ∈ J₂ := by
      rcases mem_dsmtfIntervals_iff.mp h₂ with rfl | ⟨j, rfl⟩
      · exact Finset.mem_singleton_self i
      · exact self_mem_symmInterval i (2 ^ j)
    rcases mem_dsmtfIntervals_iff.mp h₁ with rfl | ⟨j₁, rfl⟩
    · rwa [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi₂)]
    · rcases mem_dsmtfIntervals_iff.mp h₂ with rfl | ⟨j₂, rfl⟩
      · rwa [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi₁)]
      · rcases le_total j₁ j₂ with hle | hle
        · rwa [Finset.inter_eq_left.mpr
            (symmInterval_mono i (Nat.pow_le_pow_right (by decide) hle))]
        · rwa [Finset.inter_eq_right.mpr
            (symmInterval_mono i (Nat.pow_le_pow_right (by decide) hle))]

/-- The DSMTF interval assignment `i ↦ dsmtfIntervals i` is an admissible closed interval
family. -/
theorem isClosedIntervalFamily_dsmtfIntervals (n : ℕ) :
    IsClosedIntervalFamily (dsmtfIntervals (n := n)) :=
  isClosedIntervalFamily_iff.mpr fun i ↦ isClosedIntervalAt_dsmtfIntervals i

/-- Max-min lower bound for DSMTF at location `i`. -/
noncomputable def dsmtfLower {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  familyLower (dsmtfIntervals i) r lam y i

theorem dsmtfLower_def {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfLower r lam y i = familyLower (dsmtfIntervals i) r lam y i := by
  rw [dsmtfLower]

/-- Min-max upper bound for DSMTF at location `i`. -/
noncomputable def dsmtfUpper {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  familyUpper (dsmtfIntervals i) r lam y i

theorem dsmtfUpper_def {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfUpper r lam y i = familyUpper (dsmtfIntervals i) r lam y i := by
  rw [dsmtfUpper]

/-- Predicate defining an admissible DSMTF estimator (`\label{eq:dsmtfclass}`). -/
def IsDSMTF {n : ℕ} (r : ℕ) (lam : ℝ) (y θhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFamilyMinmaxTrendFilter dsmtfIntervals r lam y θhat

theorem isDSMTF_iff {n : ℕ} (r : ℕ) (lam : ℝ) (y θhat : EuclideanSpace ℝ (Fin n)) :
    IsDSMTF r lam y θhat ↔
      ∀ i : Fin n, dsmtfLower r lam y i ≤ θhat i ∧ θhat i ≤ dsmtfUpper r lam y i := by
  rw [IsDSMTF, isFamilyMinmaxTrendFilter_iff]
  simp only [dsmtfLower_def, dsmtfUpper_def]

/-- Canonical midpoint DSMTF estimator. -/
noncomputable def dsmtfEstimator {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (dsmtfLower r lam y i + dsmtfUpper r lam y i) / 2

theorem dsmtfEstimator_def {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    dsmtfEstimator r lam y =
      WithLp.toLp 2 fun i ↦ (dsmtfLower r lam y i + dsmtfUpper r lam y i) / 2 := by
  rw [dsmtfEstimator]

@[simp]
theorem dsmtfEstimator_apply {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfEstimator r lam y i = (dsmtfLower r lam y i + dsmtfUpper r lam y i) / 2 := by
  rw [dsmtfEstimator_def]

/-- Well-posedness of DSMTF: `dsmtfLower ≤ dsmtfUpper` whenever `0 ≤ lam`. -/
theorem dsmtfLower_le_dsmtfUpper {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfLower r lam y i ≤ dsmtfUpper r lam y i := by
  rw [dsmtfLower_def, dsmtfUpper_def]
  exact familyLower_le_familyUpper (isClosedIntervalAt_dsmtfIntervals i) hlam y

/-- The midpoint estimator `dsmtfEstimator r lam y` satisfies `IsDSMTF` for `0 ≤ lam`. -/
theorem isDSMTF_midpoint {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsDSMTF r lam y (dsmtfEstimator r lam y) := by
  rw [IsDSMTF, dsmtfEstimator_def]
  simp only [dsmtfLower_def, dsmtfUpper_def]
  exact isFamilyMinmaxTrendFilter_midpoint (isClosedIntervalFamily_dsmtfIntervals n) hlam y

/-- Existence of a DSMTF estimator for any `0 ≤ lam` and data `y`. -/
theorem exists_isDSMTF {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ θhat : EuclideanSpace ℝ (Fin n), IsDSMTF r lam y θhat :=
  ⟨dsmtfEstimator r lam y, isDSMTF_midpoint hlam y⟩

/-- At `lam = 0`, `dsmtfLower` reduces to `y i`. -/
@[simp]
theorem dsmtfLower_zero {n r : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfLower r 0 y i = y i := by
  rw [dsmtfLower_def]
  exact familyLower_zero (isClosedIntervalAt_dsmtfIntervals i) (singleton_mem_dsmtfIntervals i) y

/-- At `lam = 0`, `dsmtfUpper` reduces to `y i`. -/
@[simp]
theorem dsmtfUpper_zero {n r : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfUpper r 0 y i = y i := by
  rw [dsmtfUpper_def]
  exact familyUpper_zero (isClosedIntervalAt_dsmtfIntervals i) (singleton_mem_dsmtfIntervals i) y

/-- At `lam = 0`, the unique DSMTF estimator is the observation vector `y`. -/
@[simp]
theorem isDSMTF_zero_iff {n r : ℕ} (y θhat : EuclideanSpace ℝ (Fin n)) :
    IsDSMTF r 0 y θhat ↔ θhat = y := by
  rw [isDSMTF_iff]
  constructor
  · intro h
    ext i
    obtain ⟨hlo, hhi⟩ := h i
    rw [dsmtfLower_zero] at hlo
    rw [dsmtfUpper_zero] at hhi
    exact le_antisymm hhi hlo
  · rintro rfl i
    rw [dsmtfLower_zero, dsmtfUpper_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Per-interval deterministic error bound for DSMTF when `0 < lam`. -/
theorem isDSMTF_sub_le_bias_add_localSE {n r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsDSMTF r lam (θstar + eps) θhat)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ dsmtfIntervals i) :
    familyBiasNeg (dsmtfIntervals i) r i J θstar -
        localSEOfNoise (localEffNoise (dsmtfIntervals i) r i eps) i J lam ≤
        θhat i - θstar i ∧
      θhat i - θstar i ≤
        familyBiasPos (dsmtfIntervals i) r i J θstar +
          localSEOfNoise (localEffNoise (dsmtfIntervals i) r i eps) i J lam := by
  rw [IsDSMTF] at hhat
  exact isFamilyMinmaxTrendFilter_sub_le_bias_add_localSE
    (isClosedIntervalFamily_dsmtfIntervals n) hlam hhat hJ

/-- Deterministic pointwise estimation error bound for DSMTF (`\label{prop:determ}`, `0 < lam`).
-/
theorem prop_determ_dsmtf {n r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsDSMTF r lam (θstar + eps) θhat) (i : Fin n) :
    ((dsmtfIntervals i).sup' (dsmtfIntervals_nonempty i) fun J ↦
        familyBiasNeg (dsmtfIntervals i) r i J θstar -
          localSEOfNoise (localEffNoise (dsmtfIntervals i) r i eps) i J lam) ≤
        θhat i - θstar i ∧
      θhat i - θstar i ≤
        (dsmtfIntervals i).inf' (dsmtfIntervals_nonempty i) fun J ↦
          familyBiasPos (dsmtfIntervals i) r i J θstar +
            localSEOfNoise (localEffNoise (dsmtfIntervals i) r i eps) i J lam := by
  rw [IsDSMTF] at hhat
  exact prop_determ_family (isClosedIntervalFamily_dsmtfIntervals n) hlam hhat i

end DSMTFWellPosedness

/-! ### 2. DSMTF Noise Bound and Pointwise/Simultaneous Error Bounds (`mainthmproof.tex`) -/

section DSMTFNoiseAndBounds

/-- Cardinality bound `(dsmtfIntervals i).card ≤ Nat.clog 2 n + 2`. -/
theorem card_dsmtfIntervals_le {n : ℕ} (i : Fin n) :
    (dsmtfIntervals i).card ≤ Nat.clog 2 n + 2 := by
  rw [dsmtfIntervals_def]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_range _)) 1)

private lemma exp_one_div_sixteen_le : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
  rw [show (1 / 16 : ℝ) = -(-1 / 16) by ring, Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    (by linarith [Real.add_one_le_exp (-1 / 16 : ℝ)])

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    calc Real.exp (1 / 2 : ℝ)
        = (Real.exp (1 / 16 : ℝ)) ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (16 / 15 : ℝ) ^ (8 : ℕ) := by gcongr; exact exp_one_div_sixteen_le
      _ < 2 := by norm_num
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma seventeen_div_sixteen_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (17 / 16 : ℝ) < Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp (17 / 16 : ℝ) < (n : ℝ) := by
    calc Real.exp (17 / 16 : ℝ)
        = (Real.exp (1 / 16 : ℝ)) ^ (17 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (16 / 15 : ℝ) ^ (17 : ℕ) := by gcongr; exact exp_one_div_sixteen_le
      _ < 3 := by norm_num
      _ ≤ (n : ℝ) := hn3
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

private lemma one_div_seventeen_le_log_log_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (1 / 17 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
  have hexp : Real.exp (1 / 17 : ℝ) ≤ 17 / 16 := by
    rw [show (1 / 17 : ℝ) = -(-1 / 17) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (-1 / 17 : ℝ)])
  have hlog : Real.exp (1 / 17 : ℝ) < Real.log (n : ℝ) :=
    hexp.trans_lt (seventeen_div_sixteen_lt_log_of_three_le hn)
  exact ((Real.lt_log_iff_exp_lt (by linarith [seventeen_div_sixteen_lt_log_of_three_le hn])).mpr
    hlog).le

private lemma log_ten_lt_three : Real.log 10 < 3 := by
  have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp3 : (10 : ℝ) < Real.exp 3 := by
    calc (10 : ℝ) < (3 / 2 : ℝ) ^ (6 : ℕ) := by norm_num
      _ ≤ (Real.exp (1 / 2 : ℝ)) ^ (6 : ℕ) := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3

private lemma log_two_card_dsmtfIntervals_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Real.log (2 * ((dsmtfIntervals i).card : ℝ)) ≤ 52 * Real.log (Real.log (n : ℝ)) := by
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hpow : (2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ) < (n : ℝ) := by
    have hnat : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      push Not at hle
      have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    exact_mod_cast hnat
  have hlog_pow : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hpow
  have hclog_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos, Nat.cast_one]
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) :=
    lt_trans (by norm_num) (seventeen_div_sixteen_lt_log_of_three_le hn)
  have hclog_le : (Nat.clog 2 n : ℝ) + 2 ≤ 5 * Real.log (n : ℝ) := by
    have h1 : ((Nat.clog 2 n : ℝ) - 1) * (1 / 2 : ℝ) ≤
        ((Nat.clog 2 n : ℝ) - 1) * Real.log 2 := by
      refine mul_le_mul_of_nonneg_left half_lt_log_two.le ?_
      rw [← hclog_cast]
      exact Nat.cast_nonneg _
    rw [hclog_cast] at hlog_pow
    linarith
  have hcard : ((dsmtfIntervals i).card : ℝ) ≤ (Nat.clog 2 n : ℝ) + 2 := by
    exact_mod_cast card_dsmtfIntervals_le i
  have h2m : 2 * ((dsmtfIntervals i).card : ℝ) ≤ 10 * Real.log (n : ℝ) := by linarith
  have hcard_pos : 0 < ((dsmtfIntervals i).card : ℝ) :=
    Nat.cast_pos.mpr (dsmtfIntervals_nonempty i).card_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog_gt1
  have hll_ge : (1 / 17 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    one_div_seventeen_le_log_log_of_three_le hn
  have h1 := Real.log_le_log (by positivity : 0 < 2 * ((dsmtfIntervals i).card : ℝ)) h2m
  rw [Real.log_mul (by norm_num) hlog_pos.ne'] at h1
  linarith [log_ten_lt_three]

/-- Proposition `prop:noise` (DSMTF part, `mainthmproof.tex`): for any `r : ℕ`, `c > 0`, and
fixed location `i : Fin n` (`3 ≤ n`, `σ ≥ 0`), the DSMTF local effective noise satisfies
`localEffNoise (dsmtfIntervals i) r i eps ≤ C_r * σ * √(log log n)` with probability at least
`1 - (log n)^(-c)`. -/
theorem prop_noise_dsmtf (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ → ∀ (i : Fin n),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (Real.log (n : ℝ)) ^ (-c) ≤
          P.real {ω | localEffNoise (dsmtfIntervals i) r i
              (WithLp.toLp 2 fun t ↦ eps t ω) ≤
            C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ)))} := by
  obtain ⟨C₀, hC₀pos, hproj⟩ := hasSubgaussianMGF_localPolyProj_mul_sqrt r
  have hC₀_real : 0 < (C₀ : ℝ) := hC₀pos
  let C_r : ℝ := Real.sqrt (2 * (C₀ : ℝ) * (52 + c))
  refine ⟨C_r, Real.sqrt_pos.mpr (by positivity),
    fun {n} hn {σ} hσ i {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_trans (by norm_num) (seventeen_div_sixteen_lt_log_of_three_le hn)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_of_lt_of_le (by norm_num) (one_div_seventeen_le_log_log_of_three_le hn)
  let e : Fin (dsmtfIntervals i).card ≃ dsmtfIntervals i :=
    (Finset.equivFin (dsmtfIntervals i)).symm
  let X : Fin (dsmtfIntervals i).card → Ω → ℝ := fun k ω ↦
    Real.sqrt ((e k).1.card : ℝ) *
      localPolyProj r (e k).1 (WithLp.toLp 2 (fun t ↦ eps t ω)) i
  have hmem_int : ∀ I ∈ dsmtfIntervals i, I ∈ discreteIntervals n ∧ i ∈ I :=
    (isClosedIntervalAt_iff.mp (isClosedIntervalAt_dsmtfIntervals i)).2.1
  have hX : ∀ k, HasSubgaussianMGF (X k) (C₀ * NNReal.mk (σ ^ 2) (sq_nonneg σ)) P := fun k ↦
    hproj (hmem_int (e k).1 (e k).2).1 (hmem_int (e k).1 (e k).2).2 hσ hindep hsub
  have hm_pos : 0 < (dsmtfIntervals i).card := (dsmtfIntervals_nonempty i).card_pos
  have hw_pos : 0 < c * Real.log (Real.log (n : ℝ)) := mul_pos hc hll_pos
  have hmax := lem_subgmax hX hm_pos hw_pos
  have hexp_eq : Real.exp (-(c * Real.log (Real.log (n : ℝ)))) =
      (Real.log (n : ℝ)) ^ (-c) := by
    rw [show -(c * Real.log (Real.log (n : ℝ))) = Real.log (Real.log (n : ℝ)) * (-c) by ring,
      ← Real.rpow_def_of_pos hlog_pos]
  have hlog_card := log_two_card_dsmtfIntervals_le hn i
  have hbound_le :
      Real.sqrt ((C₀ * NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ≥0) : ℝ) *
        Real.sqrt (2 * Real.log (2 * ((dsmtfIntervals i).card : ℝ)) +
          2 * (c * Real.log (Real.log (n : ℝ)))) ≤
        C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) := by
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.sqrt_mul hC₀_real.le, Real.sqrt_sq hσ]
    have hinner :
        2 * Real.log (2 * ((dsmtfIntervals i).card : ℝ)) +
          2 * (c * Real.log (Real.log (n : ℝ))) ≤
          2 * (52 + c) * Real.log (Real.log (n : ℝ)) := by linarith
    calc Real.sqrt (C₀ : ℝ) * σ *
          Real.sqrt (2 * Real.log (2 * ((dsmtfIntervals i).card : ℝ)) +
            2 * (c * Real.log (Real.log (n : ℝ))))
        ≤ Real.sqrt (C₀ : ℝ) * σ *
            Real.sqrt (2 * (52 + c) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by positivity)
      _ = C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) := by
          dsimp only [C_r]
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (52 + c)),
            Real.sqrt_mul (by positivity : 0 ≤ 2 * (C₀ : ℝ)),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring
  rw [hexp_eq] at hmax
  refine hmax.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  change localEffNoise (dsmtfIntervals i) r i (WithLp.toLp 2 fun t ↦ eps t ω) ≤
    C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ)))
  rw [localEffNoise_def, dite_eq_left (dsmtfIntervals_nonempty i)]
  refine Finset.sup'_le _ _ fun I hI ↦ ?_
  have hk := hω (e.symm ⟨I, hI⟩)
  have hek : e (e.symm ⟨I, hI⟩) = ⟨I, hI⟩ := e.apply_symm_apply ⟨I, hI⟩
  dsimp only [X] at hk; rw [hek] at hk
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm] at hk
  exact hk.trans hbound_le

/-- Pointwise DSMTF local standard deviation term with `log log n` in place of `log n`
(`\label{rem:mtfvsdsmtf}`). -/
noncomputable def dsmtfLocalSD {n : ℕ} (C_r sigma : ℝ) (i : Fin n) (J : Finset (Fin n))
    (lam : ℝ) : ℝ :=
  C_r * sigma * Real.sqrt (Real.log (Real.log (n : ℝ))) *
      (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) +
        1 / Real.sqrt (J.card : ℝ)) +
    C_r * sigma ^ 2 * Real.log (Real.log (n : ℝ)) / lam + 2 * lam / (J.card : ℝ)

theorem dsmtfLocalSD_def {n : ℕ} (C_r sigma : ℝ) (i : Fin n) (J : Finset (Fin n))
    (lam : ℝ) :
    dsmtfLocalSD C_r sigma i J lam =
      C_r * sigma * Real.sqrt (Real.log (Real.log (n : ℝ))) *
          (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) +
            1 / Real.sqrt (J.card : ℝ)) +
        C_r * sigma ^ 2 * Real.log (Real.log (n : ℝ)) / lam + 2 * lam / (J.card : ℝ) := by
  rw [dsmtfLocalSD]

private theorem localSEOfNoise_le_dsmtfLocalSD_of_le {n : ℕ} (hn : 3 ≤ n)
    (i : Fin n) (J : Finset (Fin n)) {M lam σ C₀ C_r : ℝ}
    (hM : 0 ≤ M) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hC1 : C₀ ≤ C_r) (hC2 : C₀ ^ 2 / 4 ≤ C_r)
    (hM_le : M ≤ C₀ * σ * Real.sqrt (Real.log (Real.log (n : ℝ)))) :
    localSEOfNoise M i J lam ≤ dsmtfLocalSD C_r σ i J lam := by
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 17).trans (one_div_seventeen_le_log_log_of_three_le hn)
  have hM_Cr : M ≤ C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) :=
    hM_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1 hσ) (Real.sqrt_nonneg _))
  have hterm_dist : interiorIndicator i * (M / Real.sqrt (distBoundary i J : ℝ)) ≤
      C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) *
        (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hM_Cr (Real.sqrt_nonneg (distBoundary i J : ℝ)))
      (interiorIndicator_nonneg i)
    linarith [show interiorIndicator i *
        (C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) /
          Real.sqrt (distBoundary i J : ℝ)) =
        C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) *
          (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ)) by ring]
  have hterm_card : M / Real.sqrt (J.card : ℝ) ≤
      C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) * (1 / Real.sqrt (J.card : ℝ)) := by
    have h2 := div_le_div_of_nonneg_right hM_Cr (Real.sqrt_nonneg (J.card : ℝ))
    linarith [show C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) / Real.sqrt (J.card : ℝ) =
        C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) *
          (1 / Real.sqrt (J.card : ℝ)) by ring]
  have hsq : M ^ 2 ≤ C₀ ^ 2 * σ ^ 2 * Real.log (Real.log (n : ℝ)) :=
    (sq_le_sq' (by linarith) hM_le).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hll_nn])
  have hdiv : M ^ 2 / 4 ≤ C_r * σ ^ 2 * Real.log (Real.log (n : ℝ)) :=
    (by linarith : M ^ 2 / 4 ≤ (C₀ ^ 2 / 4) * σ ^ 2 * Real.log (Real.log (n : ℝ))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (sq_nonneg σ)) hll_nn)
  have hterm_sq : M ^ 2 / (4 * lam) ≤ C_r * σ ^ 2 * Real.log (Real.log (n : ℝ)) / lam := by
    rw [show M ^ 2 / (4 * lam) = (M ^ 2 / 4) / lam by ring]
    exact div_le_div_of_nonneg_right hdiv hlam.le
  rw [localSEOfNoise_def, dsmtfLocalSD_def]
  linarith [show C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) *
      (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) + 1 / Real.sqrt (J.card : ℝ)) =
      C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) *
          (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ)) +
        C_r * σ * Real.sqrt (Real.log (Real.log (n : ℝ))) *
          (1 / Real.sqrt (J.card : ℝ)) by ring]

/-- Pointwise DSMTF estimation error bound (`\label{rem:mtfvsdsmtf}`): at a fixed location
`i : Fin n` (`3 ≤ n`, `σ ≥ 0`, `lam > 0`), the `dsmtfLocalSD` (`log log n`) bound holds over all
`J ∈ dsmtfIntervals i` with probability at least `1 - (log n)^(-c)`. -/
theorem thm_maingeneral_dsmtf_pointwise (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ {σ lam : ℝ}, 0 ≤ σ → 0 < lam →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)) {Ω : Type*} [MeasurableSpace Ω]
        {P : Measure Ω} {eps : Fin n → Ω → ℝ}, iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        ∀ i : Fin n,
          1 - (Real.log (n : ℝ)) ^ (-c) ≤
            P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsDSMTF r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ J ∈ dsmtfIntervals i,
                familyBiasNeg (dsmtfIntervals i) r i J θstar - dsmtfLocalSD C_r σ i J lam ≤
                    θhat i - θstar i ∧
                  θhat i - θstar i ≤
                    familyBiasPos (dsmtfIntervals i) r i J θstar +
                      dsmtfLocalSD C_r σ i J lam} := by
  obtain ⟨C₀, hC₀, hnoise⟩ := prop_noise_dsmtf r hc
  let C_r : ℝ := max C₀ (C₀ ^ 2 / 4)
  refine ⟨C_r, lt_of_lt_of_le hC₀ (le_max_left _ _),
    fun {n} hn {σ lam} hσ hlam θstar {Ω} _ {P} {eps} hindep hsub i ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (hnoise hn hσ i hindep hsub).trans
    (measureReal_mono (fun ω heff θhat hhat J hJ ↦ ?_) (measure_ne_top P _))
  obtain ⟨hlo, hhi⟩ := isDSMTF_sub_le_bias_add_localSE hlam hhat hJ
  have hsd := localSEOfNoise_le_dsmtfLocalSD_of_le hn i J
    (localEffNoise_nonneg (dsmtfIntervals i) r i _) hlam hσ
    (le_max_left _ _) (le_max_right _ _) heff
  exact ⟨by linarith, by linarith⟩

/-- Extremal `max`/`min` form of `thm_maingeneral_dsmtf_pointwise`. -/
theorem thm_maingeneral_dsmtf_pointwise_minmax (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ {σ lam : ℝ}, 0 ≤ σ → 0 < lam →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)) {Ω : Type*} [MeasurableSpace Ω]
        {P : Measure Ω} {eps : Fin n → Ω → ℝ}, iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        ∀ i : Fin n,
          1 - (Real.log (n : ℝ)) ^ (-c) ≤
            P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsDSMTF r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ((dsmtfIntervals i).sup' (dsmtfIntervals_nonempty i) fun J ↦
                  familyBiasNeg (dsmtfIntervals i) r i J θstar -
                    dsmtfLocalSD C_r σ i J lam) ≤ θhat i - θstar i ∧
                θhat i - θstar i ≤
                  (dsmtfIntervals i).inf' (dsmtfIntervals_nonempty i) fun J ↦
                    familyBiasPos (dsmtfIntervals i) r i J θstar +
                      dsmtfLocalSD C_r σ i J lam} := by
  obtain ⟨C_r, hC, hmain⟩ := thm_maingeneral_dsmtf_pointwise r hc
  refine ⟨C_r, hC, fun {n} hn {σ lam} hσ hlam θstar {Ω} _ {P} {eps} hindep hsub i ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (hmain hn hσ hlam θstar hindep hsub i).trans (measureReal_mono (fun ω hω θhat hhat ↦
    ⟨Finset.sup'_le _ _ fun J hJ ↦ (hω θhat hhat J hJ).1,
      Finset.le_inf' _ _ fun J hJ ↦ (hω θhat hhat J hJ).2⟩) (measure_ne_top P _))

/-- Simultaneous DSMTF estimation error bound (`mtf.tex`, `\label{rem:mtfvsdsmtf}`): for any
`r : ℕ` and `c > 0`, there exists `C_r > 0` such that for all `1 ≤ n`, `σ ≥ 0`, and
independent `Subgaussian(σ)` noise, with probability at least `1 - n^(-c)` the `localSD` bound
holds simultaneously over all `θstar`, `lam > 0`, admissible DSMTF estimators `θhat`, locations
`i : Fin n`, and intervals `J ∈ dsmtfIntervals i`. -/
theorem thm_maingeneral_dsmtf (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsDSMTF r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ (i : Fin n), ∀ J ∈ dsmtfIntervals i,
                familyBiasNeg (dsmtfIntervals i) r i J θstar - localSD C_r σ i J lam ≤
                    θhat i - θstar i ∧
                  θhat i - θstar i ≤
                    familyBiasPos (dsmtfIntervals i) r i J θstar +
                      localSD C_r σ i J lam} := by
  obtain ⟨C_r, hC, hfam⟩ := thm_maingeneral_family r hc
  refine ⟨C_r, hC, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (hfam hn hσ hindep hsub).trans
    (measureReal_mono (fun ω hω θstar {lam} hlam θhat hhat i J hJ ↦ ?_) (measure_ne_top P _))
  rw [IsDSMTF] at hhat
  exact hω dsmtfIntervals (isClosedIntervalFamily_dsmtfIntervals n)
    θstar hlam θhat hhat i J hJ

/-- Extremal `max`/`min` form of simultaneous `thm_maingeneral_dsmtf`. -/
theorem thm_maingeneral_dsmtf_minmax (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsDSMTF r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ i : Fin n,
                ((dsmtfIntervals i).sup' (dsmtfIntervals_nonempty i) fun J ↦
                    familyBiasNeg (dsmtfIntervals i) r i J θstar -
                      localSD C_r σ i J lam) ≤ θhat i - θstar i ∧
                  θhat i - θstar i ≤
                    (dsmtfIntervals i).inf' (dsmtfIntervals_nonempty i) fun J ↦
                      familyBiasPos (dsmtfIntervals i) r i J θstar +
                        localSD C_r σ i J lam} := by
  obtain ⟨C_r, hC, hmain⟩ := thm_maingeneral_dsmtf r hc
  refine ⟨C_r, hC, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (hmain hn hσ hindep hsub).trans (measureReal_mono
    (fun ω hω θstar {lam} hlam θhat hhat i ↦
      ⟨Finset.sup'_le _ _ fun J hJ ↦ (hω θstar hlam θhat hhat i J hJ).1,
        Finset.le_inf' _ _ fun J hJ ↦ (hω θstar hlam θhat hhat i J hJ).2⟩)
    (measure_ne_top P _))

end DSMTFNoiseAndBounds

/-! ### 3. Gram Matrix Normal Equations and Constructive `O(d^3)` SPD Solver (`simu.tex`) -/

section NormalEquations

/-- Gram matrix `B^{(r,I)T} B^{(r,I)}` of discrete monomials on `I ⊆ Fin n`. -/
noncomputable def intervalGram (n r : ℕ) (I : Finset (Fin n)) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun j k ↦ ∑ t ∈ I, ((t.val + 1 : ℝ) ^ j.val) * ((t.val + 1 : ℝ) ^ k.val)

theorem intervalGram_def (n r : ℕ) (I : Finset (Fin n)) :
    intervalGram n r I =
      Matrix.of fun j k ↦ ∑ t ∈ I, ((t.val + 1 : ℝ) ^ j.val) * ((t.val + 1 : ℝ) ^ k.val) := by
  rw [intervalGram]

@[simp]
theorem intervalGram_apply (n r : ℕ) (I : Finset (Fin n)) (j k : Fin (r + 1)) :
    intervalGram n r I j k = ∑ t ∈ I, ((t.val + 1 : ℝ) ^ j.val) * ((t.val + 1 : ℝ) ^ k.val) := by
  rw [intervalGram_def, Matrix.of_apply]

/-- Moment vector `B^{(r,I)T} y_I` of `y` against discrete monomials on `I ⊆ Fin n`. -/
noncomputable def intervalMomentVec (n r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin (r + 1)) : ℝ :=
  ∑ t ∈ I, y t * ((t.val + 1 : ℝ) ^ j.val)

theorem intervalMomentVec_def (n r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    intervalMomentVec n r I y = fun j ↦ ∑ t ∈ I, y t * ((t.val + 1 : ℝ) ^ j.val) := by
  funext j; rw [intervalMomentVec]

@[simp]
theorem intervalMomentVec_apply (n r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin (r + 1)) :
    intervalMomentVec n r I y j = ∑ t ∈ I, y t * ((t.val + 1 : ℝ) ^ j.val) := by
  rw [intervalMomentVec]

@[simp]
theorem intervalGram_empty (n r : ℕ) : intervalGram n r ∅ = 0 := by ext j k; simp

@[simp]
theorem intervalMomentVec_empty (n r : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    intervalMomentVec n r ∅ y = 0 := by ext j; simp

theorem intervalGram_symm (n r : ℕ) (I : Finset (Fin n)) (j k : Fin (r + 1)) :
    intervalGram n r I j k = intervalGram n r I k j := by
  simp only [intervalGram_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem intervalGram_quadForm {n r : ℕ} (I : Finset (Fin n)) (x : Fin (r + 1) → ℝ) :
    ∑ j : Fin (r + 1), ∑ k : Fin (r + 1), x j * intervalGram n r I j k * x k =
      ∑ t ∈ I, (∑ j : Fin (r + 1), x j * ((t.val + 1 : ℝ) ^ j.val)) ^ 2 := by
  simp only [intervalGram_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := I)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- When `r < I.card` and `I ∈ discreteIntervals n`, `intervalGram n r I` is strictly positive
definite. -/
theorem intervalGram_posDef {n r : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hr : r < I.card) :
    ∀ x : Fin (r + 1) → ℝ, x ≠ 0 →
      0 < ∑ j : Fin (r + 1), ∑ k : Fin (r + 1), x j * intervalGram n r I j k * x k := by
  intro x hx; rw [intervalGram_quadForm]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ hx ?_
  have hterm : ∀ t ∈ I, ∑ j : Fin (r + 1), x j * ((t.val + 1 : ℝ) ^ j.val) = 0 := fun t ht ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hzero.symm t ht)
  obtain ⟨a, b, hab, rfl⟩ := mem_discreteIntervals_iff.mp hI
  rw [card_Icc_fin hab] at hr
  let m := b.val - a.val + 1
  let c : Fin (r + 1) → ℝ := fun k ↦ ∑ j : Fin (r + 1),
    if k.val ≤ j.val then x j * (j.val.choose k.val : ℝ) * (a.val : ℝ) ^ (j.val - k.val) else 0
  have hlin : ∑ k : Fin (r + 1), c k • monomialVec m k.val = 0 := by
    ext s
    have heval := hterm ⟨a.val + s.val, by omega⟩
      (Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩)
    have hshift : ∀ j : Fin (r + 1), (((a.val + s.val : ℕ) : ℝ) + 1) ^ j.val =
        ∑ k : Fin (r + 1),
          (if k.val ≤ j.val then (j.val.choose k.val : ℝ) * (a.val : ℝ) ^ (j.val - k.val)
            else 0) * ((s.val + 1 : ℕ) : ℝ) ^ k.val := fun j ↦ by
      rw [show (((a.val + s.val : ℕ) : ℝ) + 1) =
          ((s.val + 1 : ℕ) : ℝ) + (a.val : ℝ) by push_cast; ring, add_pow]
      have hsub : Finset.range (j.val + 1) =
          (Finset.univ.filter fun k : Fin (r + 1) ↦ k.val ≤ j.val).image Fin.val := by
        ext u; simp only [Finset.mem_range, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun hu ↦ ⟨⟨u, lt_of_lt_of_le hu j.isLt⟩, by change u ≤ j.val; omega, rfl⟩,
          fun ⟨k, hk, hku⟩ ↦ hku ▸ Nat.lt_succ_of_le hk⟩
      rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h), Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hsum_apply : (∑ k : Fin (r + 1), c k • monomialVec m k.val) s =
        ∑ k : Fin (r + 1), c k * ((s.val + 1 : ℕ) : ℝ) ^ k.val := by simp [monomialVec_apply]
    rw [PiLp.zero_apply, hsum_apply, ← heval]
    simp_rw [c, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∑ k : Fin (r + 1), (if k.val ≤ j.val then x j * (j.val.choose k.val : ℝ) *
        (a.val : ℝ) ^ (j.val - k.val) else 0) * ((s.val + 1 : ℕ) : ℝ) ^ k.val =
      x j * ((((a.val + s.val : ℕ) : ℝ) + 1) ^ j.val)
    rw [hshift j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hc0 := Fintype.linearIndependent_iff.mp (linearIndependent_monomialVec hr) c hlin
  have hdown : ∀ d : ℕ, ∀ j : Fin (r + 1), r + 1 ≤ j.val + d → x j = 0 := by
    intro d; induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      intro j hj
      by_cases hj' : r + 1 ≤ j.val + d
      · exact ih j hj'
      · have hdiag : c j = x j := by
          dsimp only [c]
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)]
          · simp
          · split_ifs with hle
            · have hklt : j.val < k.val := lt_of_le_of_ne hle (Fin.val_injective.ne hkj.symm)
              simp [ih k (by omega)]
            · rfl
        exact hdiag ▸ hc0 j
  ext j; exact hdown (r + 1) j (by omega)

private theorem inner_intervalMonomialVec {n : ℕ} (I : Finset (Fin n)) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (intervalMonomialVec n I k) z = ∑ t ∈ I, z t * ((t.val + 1 : ℝ) ^ k) := by
  rw [PiLp.inner_apply]
  calc ∑ t : Fin n, inner ℝ (intervalMonomialVec n I k t) (z t)
      = ∑ t : Fin n, if t ∈ I then z t * ((t.val + 1 : ℝ) ^ k) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases ht : t ∈ I <;> simp [ht, RCLike.inner_apply, mul_comm]
    _ = ∑ t ∈ I, z t * ((t.val + 1 : ℝ) ^ k) := by simp [Finset.sum_ite_mem]

/-- Any solution `c` to `(intervalGram n r I) *ᵥ c = intervalMomentVec n r I y`
recovers `localPolyProj r I y i` for `i ∈ I`. -/
theorem normalEq_eval_eq_localPolyProj {n r : ℕ} {I : Finset (Fin n)}
    (y : EuclideanSpace ℝ (Fin n)) (c : Fin (r + 1) → ℝ)
    (hc : (intervalGram n r I) *ᵥ c = intervalMomentVec n r I y) {i : Fin n} (hi : i ∈ I) :
    ∑ j : Fin (r + 1), c j * ((i.val + 1 : ℝ) ^ j.val) = localPolyProj r I y i := by
  let v : EuclideanSpace ℝ (Fin n) := ∑ j : Fin (r + 1), c j • intervalMonomialVec n I j.val
  have hv_mem : v ∈ polyOnInterval n r I := by
    rw [polyOnInterval_def]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hv_orth : y - v ∈ (polyOnInterval n r I)ᗮ := by
    rw [polyOnInterval_def, Submodule.mem_orthogonal]; intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [inner_sub_right, sub_eq_zero, inner_intervalMonomialVec, ← intervalMomentVec_apply,
        ← hc]
      simp only [v, inner_sum, inner_smul_right, inner_intervalMonomialVec, Matrix.mulVec,
        dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalGram_apply, mul_comm]
      congr 1; exact Finset.sum_congr rfl fun t ht ↦ by simp [ht, mul_comm]
    | zero => simp
    | add _ _ _ _ hx hz => simp [inner_add_left, hx, hz]
    | smul _ _ _ hx => simp [inner_smul_left, hx]
  rw [localPolyProj_def, Submodule.eq_starProjection_of_mem_orthogonal hv_mem hv_orth]
  simp [v, smul_eq_mul, hi]

/-- When `I.card ≤ r` (`I ∈ discreteIntervals n` and `i ∈ I`), `localPolyProj r I y i = y i`. -/
theorem localPolyProj_eq_self_of_card_le {n r : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hcard : I.card ≤ r)
    (y : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ I) :
    localPolyProj r I y i = y i := by
  obtain ⟨a, b, hab, rfl⟩ := mem_discreteIntervals_iff.mp hI
  rw [card_Icc_fin hab] at hcard
  have ha := (Finset.mem_Icc.mp hi).1; have hb := (Finset.mem_Icc.mp hi).2
  let s : Fin (b.val - a.val + 1) := ⟨i.val - a.val, by omega⟩
  have hieq : i = ⟨a.val + s.val, by omega⟩ := Fin.ext (by simp [s]; omega)
  rw [hieq, localPolyProj_Icc_eq_polySubspace hab, polySubspace_eq_top_of_le (by omega),
    Submodule.starProjection_eq_self_iff.mpr trivial, restrictIcc_apply]

end NormalEquations

section SpdSolver

/-- Schur complement eliminating row/column `0` of a `(d + 1) × (d + 1)` matrix. -/
noncomputable def schurComplement {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (i j : Fin d) : ℝ :=
  A i.succ j.succ - (A i.succ 0 * A 0 j.succ) / A 0 0

theorem schurComplement_def {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ) :
    schurComplement A = fun i j ↦ A i.succ j.succ - (A i.succ 0 * A 0 j.succ) / A 0 0 := by
  funext i j; rw [schurComplement]

@[simp]
theorem schurComplement_apply {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ) (i j : Fin d) :
    schurComplement A i j = A i.succ j.succ - (A i.succ 0 * A 0 j.succ) / A 0 0 := by
  rw [schurComplement]

/-- Constructive `O(d^3)` linear solver for symmetric positive-definite systems `A x = b` via
recursive Schur complements. -/
noncomputable def spdSolve : ∀ d : ℕ, (Fin d → Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _ => fun _ ↦ 0
  | d + 1, A, b =>
    let d₀ := A 0 0
    let x' := spdSolve d (schurComplement A) fun i ↦ b i.succ - (b 0 / d₀) * A i.succ 0
    Fin.cons ((b 0 - ∑ i : Fin d, A 0 i.succ * x' i) / d₀) x'

theorem spdSolve_zero (A : Fin 0 → Fin 0 → ℝ) (b : Fin 0 → ℝ) :
    spdSolve 0 A b = fun _ ↦ 0 := by rw [spdSolve]

theorem spdSolve_succ (d : ℕ) (A : Fin (d + 1) → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ℝ) :
    spdSolve (d + 1) A b =
      let x' := spdSolve d (schurComplement A) fun i ↦ b i.succ - (b 0 / A 0 0) * A i.succ 0
      Fin.cons ((b 0 - ∑ i : Fin d, A 0 i.succ * x' i) / A 0 0) x' := by rw [spdSolve]

/-- Exact scalar arithmetic operation count of `spdSolve d`. -/
def spdSolveOps : ℕ → ℕ
  | 0 => 0
  | d + 1 => spdSolveOps d + 3 * d ^ 2 + 4 * d + 3

theorem spdSolveOps_zero : spdSolveOps 0 = 0 := by rw [spdSolveOps]

theorem spdSolveOps_succ (d : ℕ) :
    spdSolveOps (d + 1) = spdSolveOps d + 3 * d ^ 2 + 4 * d + 3 := by rw [spdSolveOps]

/-- Cubic upper bound `spdSolveOps d ≤ 4 * d ^ 3`. -/
theorem spdSolveOps_le (d : ℕ) : spdSolveOps d ≤ 4 * d ^ 3 := by
  induction d with
  | zero => simp [spdSolveOps_zero]
  | succ d ih =>
    rw [spdSolveOps_succ]
    have hpow : 4 * (d + 1) ^ 3 = 4 * d ^ 3 + 12 * d ^ 2 + 12 * d + 4 := by ring
    omega

private theorem head_pos_of_posDef {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (hPos : ∀ x : Fin (d + 1) → ℝ, x ≠ 0 →
      0 < ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * A i j * x j) : 0 < A 0 0 := by
  let x : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ ↦ 0)
  have hx : x ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x] using congr_fun h 0)
  have hsum : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * A i j * x j = A 0 0 := by
    simp [Fin.sum_univ_succ, x]
  linarith [hPos x hx]

/-- Symmetry is preserved by the Schur complement. -/
theorem schurComplement_symm {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (hSym : ∀ i j, A i j = A j i) (i j : Fin d) :
    schurComplement A i j = schurComplement A j i := by
  simp only [schurComplement_apply]; rw [hSym i.succ j.succ, hSym i.succ 0, hSym 0 j.succ]; ring

/-- Strict positive definiteness is preserved by the Schur complement. -/
theorem schurComplement_posDef {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (hSym : ∀ i j, A i j = A j i)
    (hPos : ∀ x : Fin (d + 1) → ℝ, x ≠ 0 →
      0 < ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * A i j * x j) :
    ∀ u : Fin d → ℝ, u ≠ 0 →
      0 < ∑ i : Fin d, ∑ j : Fin d, u i * schurComplement A i j * u j := by
  intro u hu
  have hd0 := head_pos_of_posDef A hPos
  let w : ℝ := ∑ i : Fin d, A 0 i.succ * u i
  let x : Fin (d + 1) → ℝ := Fin.cons (-w / A 0 0) u
  have hx : x ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by simpa [x] using congr_fun h0 i.succ)
  have hw1 : ∑ i : Fin d, u i * A i.succ 0 = w :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hSym i.succ 0, mul_comm]
  have hL : ∑ i : Fin d, ∑ j : Fin d, u i * schurComplement A i j * u j =
      (∑ i : Fin d, ∑ j : Fin d, u i * A i.succ j.succ * u j) - w * w / A 0 0 := by
    simp only [schurComplement_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]; congr 1
    calc ∑ i : Fin d, ∑ j : Fin d, u i * (A i.succ 0 * A 0 j.succ / A 0 0) * u j
        = ∑ i : Fin d, (u i * A i.succ 0) * ((∑ j : Fin d, A 0 j.succ * u j) / A 0 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = w * w / A 0 0 := by rw [← Finset.sum_mul, hw1]; ring
  have hR : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * A i j * x j =
      (∑ i : Fin d, ∑ j : Fin d, u i * A i.succ j.succ * u j) +
        (-w / A 0 0) * A 0 0 * (-w / A 0 0) + 2 * (-w / A 0 0) * w := by
    rw [Fin.sum_univ_succ]; simp only [Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
    have h1 : ∑ j : Fin d, (-w / A 0 0) * A 0 j.succ * u j = (-w / A 0 0) * w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : Fin d, u i * A i.succ 0 * (-w / A 0 0) = (-w / A 0 0) * w := by
      rw [← Finset.sum_mul, hw1, mul_comm]
    simp only [Finset.sum_add_distrib, h1, h2]; ring
  have heq : ∑ i : Fin d, ∑ j : Fin d, u i * schurComplement A i j * u j =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * A i j * x j := by
    rw [hL, hR]; field_simp [hd0.ne']; ring
  exact heq ▸ hPos x hx

/-- Correctness of `spdSolve`: for any symmetric strictly positive-definite `A`, `spdSolve d A b`
solves `∑ j, A i j * x j = b i` for all `i`. -/
theorem spdSolve_correct : ∀ {d : ℕ} (A : Fin d → Fin d → ℝ) (b : Fin d → ℝ),
    (∀ i j, A i j = A j i) →
    (∀ x : Fin d → ℝ, x ≠ 0 →
      0 < ∑ i : Fin d, ∑ j : Fin d, x i * A i j * x j) →
    ∀ i : Fin d, ∑ j : Fin d, A i j * spdSolve d A b j = b i := by
  intro d; induction d with
  | zero => intro A b _ _ i; exact i.elim0
  | succ d ih =>
    intro A b hSym hPos i
    have hd0 := head_pos_of_posDef A hPos
    let S := schurComplement A
    let b' : Fin d → ℝ := fun k ↦ b k.succ - (b 0 / A 0 0) * A k.succ 0
    let x' := spdSolve d S b'
    let x₀ := (b 0 - ∑ j : Fin d, A 0 j.succ * x' j) / A 0 0
    have hih : ∀ k : Fin d, ∑ j : Fin d, S k j * x' j = b' k :=
      ih S b' (schurComplement_symm A hSym) (schurComplement_posDef A hSym hPos)
    rw [spdSolve_succ]; refine Fin.cases ?_ ?_ i
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      change A 0 0 * x₀ + ∑ j : Fin d, A 0 j.succ * x' j = b 0
      dsimp only [x₀]; field_simp [hd0.ne']; ring
    · intro k; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      have hdecomp : ∑ j : Fin d, A k.succ j.succ * x' j =
          b' k + (A k.succ 0 / A 0 0) * ∑ j : Fin d, A 0 j.succ * x' j := by
        have hS : ∀ j : Fin d, A k.succ j.succ * x' j =
            S k j * x' j + (A k.succ 0 / A 0 0) * (A 0 j.succ * x' j) := fun j ↦ by
          simp only [S, schurComplement_apply]; field_simp [hd0.ne']; ring
        simp_rw [hS, Finset.sum_add_distrib, ← Finset.mul_sum, hih k]
      change A k.succ 0 * x₀ + ∑ j : Fin d, A k.succ j.succ * x' j = b k.succ
      rw [hdecomp]; dsimp only [b', x₀]; field_simp [hd0.ne']; ring

end SpdSolver

section PrefixSums

/-- Matrix-valued prefix sums `S_b = ∑_{t=0}^{min(b, n)-1} u_t u_t^T` (`simu.tex`). -/
noncomputable def prefixGram (n r : ℕ) : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ
  | 0 => 0
  | b + 1 =>
    if b < n then
      prefixGram n r b +
        Matrix.of fun j k ↦ ((b : ℝ) + 1) ^ j.val * ((b : ℝ) + 1) ^ k.val
    else prefixGram n r b

theorem prefixGram_zero (n r : ℕ) : prefixGram n r 0 = 0 := by rw [prefixGram]

theorem prefixGram_succ (n r b : ℕ) :
    prefixGram n r (b + 1) =
      if b < n then
        prefixGram n r b +
          Matrix.of fun j k ↦ ((b : ℝ) + 1) ^ j.val * ((b : ℝ) + 1) ^ k.val
      else prefixGram n r b := by
  rw [prefixGram]

/-- Vector-valued prefix sums `S'_b = ∑_{t=0}^{min(b, n)-1} u_t y_t` (`simu.tex`). -/
noncomputable def prefixMoment (n r : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ℕ → Fin (r + 1) → ℝ
  | 0 => 0
  | b + 1 =>
    if hb : b < n then
      prefixMoment n r y b + fun j ↦ y ⟨b, hb⟩ * ((b : ℝ) + 1) ^ j.val
    else prefixMoment n r y b

theorem prefixMoment_zero (n r : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    prefixMoment n r y 0 = 0 := by rw [prefixMoment]

theorem prefixMoment_succ (n r : ℕ) (y : EuclideanSpace ℝ (Fin n)) (b : ℕ) :
    prefixMoment n r y (b + 1) =
      if hb : b < n then
        prefixMoment n r y b + fun j ↦ y ⟨b, hb⟩ * ((b : ℝ) + 1) ^ j.val
      else prefixMoment n r y b := by
  rw [prefixMoment]

private theorem Icc_succ_right {n : ℕ} (a : Fin n) {k : ℕ}
    (hk : a.val + (k + 1) < n) :
    Finset.Icc a ⟨a.val + (k + 1), hk⟩ =
      insert ⟨a.val + (k + 1), hk⟩ (Finset.Icc a ⟨a.val + k, by omega⟩) ∧
      (⟨a.val + (k + 1), hk⟩ : Fin n) ∉ Finset.Icc a ⟨a.val + k, by omega⟩ := by
  constructor
  · ext t
    simp only [Finset.mem_Icc, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
    omega
  · simp only [Finset.mem_Icc, Fin.le_def]
    omega

private theorem prefixGram_sub_eq_aux (n r : ℕ) (a : Fin n) :
    ∀ k : ℕ, ∀ (hk : a.val + k < n),
      prefixGram n r (a.val + k + 1) - prefixGram n r a.val =
        intervalGram n r (Finset.Icc a ⟨a.val + k, hk⟩)
  | 0, hk => by
    have hsub : Finset.Icc a ⟨a.val + 0, hk⟩ = {a} := by
      rw [show (⟨a.val + 0, hk⟩ : Fin n) = a from Fin.ext (Nat.add_zero _), Finset.Icc_self]
    have hadd : a.val + 0 + 1 = a.val + 1 := rfl
    rw [hsub, hadd, prefixGram_succ, ite_eq_left a.isLt, add_sub_cancel_left]
    ext j k'
    simp [intervalGram_apply]
  | k + 1, hk => by
    have hk' : a.val + k < n := by omega
    have hk1 : a.val + k + 1 < n := by omega
    have ih := prefixGram_sub_eq_aux n r a k hk'
    obtain ⟨hins, hnot⟩ := Icc_succ_right a hk
    rw [show a.val + (k + 1) + 1 = (a.val + k + 1) + 1 by omega,
      prefixGram_succ, ite_eq_left hk1, add_sub_right_comm, ih, hins]
    ext j k''
    simp only [Matrix.add_apply, Matrix.of_apply, intervalGram_apply, Finset.sum_insert hnot]
    rw [add_comm, Nat.add_assoc]

/-- Difference of matrix prefix sums `S_{b+1} - S_a` equals `intervalGram n r [a : b]`. -/
theorem prefixGram_sub_eq {n r : ℕ} {a b : Fin n} (hab : a ≤ b) :
    prefixGram n r (b.val + 1) - prefixGram n r a.val =
      intervalGram n r (Finset.Icc a b) := by
  have hk : a.val + (b.val - a.val) < n := by
    have := b.isLt
    have : a.val ≤ b.val := hab
    omega
  have hb_eq : (⟨a.val + (b.val - a.val), hk⟩ : Fin n) = b :=
    Fin.ext (by dsimp only; have : a.val ≤ b.val := hab; omega)
  have hval : b.val + 1 = a.val + (b.val - a.val) + 1 := by
    have : a.val ≤ b.val := hab
    omega
  rw [hval, prefixGram_sub_eq_aux n r a (b.val - a.val) hk, hb_eq]

private theorem prefixMoment_sub_eq_aux (n r : ℕ) (y : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    ∀ k : ℕ, ∀ (hk : a.val + k < n),
      prefixMoment n r y (a.val + k + 1) - prefixMoment n r y a.val =
        intervalMomentVec n r (Finset.Icc a ⟨a.val + k, hk⟩) y
  | 0, hk => by
    have hsub : Finset.Icc a ⟨a.val + 0, hk⟩ = {a} := by
      rw [show (⟨a.val + 0, hk⟩ : Fin n) = a from Fin.ext (Nat.add_zero _), Finset.Icc_self]
    have hadd : a.val + 0 + 1 = a.val + 1 := rfl
    rw [hsub, hadd, prefixMoment_succ, dite_eq_left a.isLt, add_sub_cancel_left]
    ext j
    simp [intervalMomentVec_apply]
  | k + 1, hk => by
    have hk' : a.val + k < n := by omega
    have hk1 : a.val + k + 1 < n := by omega
    have ih := prefixMoment_sub_eq_aux n r y a k hk'
    obtain ⟨hins, hnot⟩ := Icc_succ_right a hk
    rw [show a.val + (k + 1) + 1 = (a.val + k + 1) + 1 by omega,
      prefixMoment_succ, dite_eq_left hk1, add_sub_right_comm, ih, hins]
    ext j
    simp only [Pi.add_apply, intervalMomentVec_apply, Finset.sum_insert hnot]
    have hfin : (⟨a.val + k + 1, hk1⟩ : Fin n) = ⟨a.val + (k + 1), hk⟩ :=
      Fin.ext (Nat.add_assoc a.val k 1)
    rw [add_comm, hfin, Nat.add_assoc]

/-- Difference of vector prefix sums `S'_{b+1} - S'_a` equals `intervalMomentVec n r [a : b] y`. -/
theorem prefixMoment_sub_eq {n r : ℕ} (y : EuclideanSpace ℝ (Fin n)) {a b : Fin n} (hab : a ≤ b) :
    prefixMoment n r y (b.val + 1) - prefixMoment n r y a.val =
      intervalMomentVec n r (Finset.Icc a b) y := by
  have hk : a.val + (b.val - a.val) < n := by
    have := b.isLt
    have : a.val ≤ b.val := hab
    omega
  have hb_eq : (⟨a.val + (b.val - a.val), hk⟩ : Fin n) = b :=
    Fin.ext (by dsimp only; have : a.val ≤ b.val := hab; omega)
  have hval : b.val + 1 = a.val + (b.val - a.val) + 1 := by
    have : a.val ≤ b.val := hab
    omega
  rw [hval, prefixMoment_sub_eq_aux n r y a (b.val - a.val) hk, hb_eq]

end PrefixSums

section DSMTFAlgorithm

/-- Left endpoint of the `k`-th candidate interval in `dsmtfIntervals i` (`0 ↦ i`,
`j + 1 ↦ max(i - 2^j, 0)`). -/
def dsmtfLeftEp {n : ℕ} (i : Fin n) (k : Fin (Nat.clog 2 n + 2)) : Fin n :=
  if k.val = 0 then i else ⟨i.val - 2 ^ (k.val - 1), lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem dsmtfLeftEp_def {n : ℕ} (i : Fin n) (k : Fin (Nat.clog 2 n + 2)) :
    dsmtfLeftEp i k =
      if k.val = 0 then i
      else ⟨i.val - 2 ^ (k.val - 1), lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  rw [dsmtfLeftEp]

/-- Right endpoint of the `k`-th candidate interval in `dsmtfIntervals i` (`0 ↦ i`,
`j + 1 ↦ min(i + 2^j, n - 1)`). -/
def dsmtfRightEp {n : ℕ} (i : Fin n) (k : Fin (Nat.clog 2 n + 2)) : Fin n :=
  if k.val = 0 then i
  else ⟨min (i.val + 2 ^ (k.val - 1)) (n - 1), by have := i.isLt; omega⟩

theorem dsmtfRightEp_def {n : ℕ} (i : Fin n) (k : Fin (Nat.clog 2 n + 2)) :
    dsmtfRightEp i k =
      if k.val = 0 then i
      else ⟨min (i.val + 2 ^ (k.val - 1)) (n - 1), by have := i.isLt; omega⟩ := by
  rw [dsmtfRightEp]

theorem dsmtfLeftEp_le {n : ℕ} (i : Fin n) (k : Fin (Nat.clog 2 n + 2)) :
    dsmtfLeftEp i k ≤ i := by
  rw [dsmtfLeftEp_def]
  split_ifs
  · exact le_rfl
  · exact Fin.mk_le_mk.mpr (Nat.sub_le i.val _)

theorem le_dsmtfRightEp {n : ℕ} (i : Fin n) (k : Fin (Nat.clog 2 n + 2)) :
    i ≤ dsmtfRightEp i k := by
  rw [dsmtfRightEp_def]
  split_ifs
  · exact le_rfl
  · exact Fin.mk_le_mk.mpr (le_min (Nat.le_add_right i.val _) (Nat.le_sub_one_of_lt i.isLt))

private theorem dsmtfIntervals_eq_image {n : ℕ} (i : Fin n) :
    dsmtfIntervals i =
      (Finset.univ : Finset (Fin (Nat.clog 2 n + 2))).image
        fun k ↦ Finset.Icc (dsmtfLeftEp i k) (dsmtfRightEp i k) := by
  ext I
  rw [mem_dsmtfIntervals_iff, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, ?_⟩
      simp [dsmtfLeftEp_def, dsmtfRightEp_def, Finset.Icc_self]
    · by_cases hj : j < Nat.clog 2 n + 1
      · refine ⟨⟨j + 1, Nat.add_lt_add_right hj 1⟩, Finset.mem_univ _, ?_⟩
        simp [dsmtfLeftEp_def, dsmtfRightEp_def, symmInterval_def]
      · refine ⟨⟨Nat.clog 2 n + 1, Nat.lt_succ_self _⟩, Finset.mem_univ _, ?_⟩
        have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
        have h2 : n ≤ 2 ^ j := h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have heq : Finset.Icc (dsmtfLeftEp i ⟨Nat.clog 2 n + 1, Nat.lt_succ_self _⟩)
            (dsmtfRightEp i ⟨Nat.clog 2 n + 1, Nat.lt_succ_self _⟩) =
            symmInterval i (2 ^ Nat.clog 2 n) := by
          simp [dsmtfLeftEp_def, dsmtfRightEp_def, symmInterval_def]
        rw [heq, symmInterval_eq_univ_of_le i h1, symmInterval_eq_univ_of_le i h2]
  · rintro ⟨k, _, rfl⟩
    by_cases hk : k.val = 0
    · left; simp [dsmtfLeftEp_def, dsmtfRightEp_def, hk, Finset.Icc_self]
    · right; refine ⟨k.val - 1, ?_⟩
      simp [dsmtfLeftEp_def, dsmtfRightEp_def, hk, symmInterval_def]

/-- Local polynomial projection at `i` on `[a : b]` computed via prefix sums `(S, S')` and
`spdSolve (r + 1)` when `r < b - a + 1`, and directly as `y i` when `b - a + 1 ≤ r`. -/
noncomputable def prefixLocalProj {n : ℕ} (r : ℕ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i a b : Fin n) : ℝ :=
  if r < b.val - a.val + 1 then
    let A : Fin (r + 1) → Fin (r + 1) → ℝ := fun j k ↦ (S (b.val + 1) - S a.val) j k
    let rhs : Fin (r + 1) → ℝ := S' (b.val + 1) - S' a.val
    let c := spdSolve (r + 1) A rhs
    ∑ j : Fin (r + 1), c j * ((i.val + 1 : ℝ) ^ j.val)
  else y i

theorem prefixLocalProj_def {n : ℕ} (r : ℕ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i a b : Fin n) :
    prefixLocalProj r S S' y i a b =
      if r < b.val - a.val + 1 then
        let A : Fin (r + 1) → Fin (r + 1) → ℝ := fun j k ↦ (S (b.val + 1) - S a.val) j k
        let rhs : Fin (r + 1) → ℝ := S' (b.val + 1) - S' a.val
        let c := spdSolve (r + 1) A rhs
        ∑ j : Fin (r + 1), c j * ((i.val + 1 : ℝ) ^ j.val)
      else y i := by
  rw [prefixLocalProj]

/-- Correctness of `prefixLocalProj`: solving the prefix-difference normal equations agrees with
`localPolyProj r (Finset.Icc a b) y i` for all `a ≤ i ≤ b`. -/
theorem prefixLocalProj_eq_localPolyProj {n r : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) {i a b : Fin n} (hai : a ≤ i) (hib : i ≤ b) :
    prefixLocalProj r (prefixGram n r) (prefixMoment n r y) y i a b =
      localPolyProj r (Finset.Icc a b) y i := by
  let I := Finset.Icc a b
  have hab : a ≤ b := hai.trans hib
  have hI : I ∈ discreteIntervals n := Icc_mem_discreteIntervals hab
  have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨hai, hib⟩
  have hcard : I.card = b.val - a.val + 1 := card_Icc_fin hab
  rw [prefixLocalProj_def]
  split_ifs with hlt
  · have hG : prefixGram n r (b.val + 1) - prefixGram n r a.val = intervalGram n r I :=
      prefixGram_sub_eq hab
    have hM : prefixMoment n r y (b.val + 1) - prefixMoment n r y a.val =
        intervalMomentVec n r I y :=
      prefixMoment_sub_eq y hab
    let A : Fin (r + 1) → Fin (r + 1) → ℝ :=
      fun j k ↦ (prefixGram n r (b.val + 1) - prefixGram n r a.val) j k
    let c := spdSolve (r + 1) A (prefixMoment n r y (b.val + 1) - prefixMoment n r y a.val)
    have hA : ∀ j k, A j k = intervalGram n r I j k := fun j k ↦ by
      dsimp only [A]; rw [hG]
    have hc : (intervalGram n r I) *ᵥ c = intervalMomentVec n r I y := by
      ext j
      change ∑ k : Fin (r + 1), intervalGram n r I j k * c k = intervalMomentVec n r I y j
      have hsol := spdSolve_correct A
        (prefixMoment n r y (b.val + 1) - prefixMoment n r y a.val)
        (fun u v ↦ by rw [hA, hA]; exact intervalGram_symm n r I u v)
        (fun x hx ↦ by simp_rw [hA]; exact intervalGram_posDef hI (hcard ▸ hlt) x hx) j
      simp_rw [← hA, ← hM]
      exact hsol
    exact normalEq_eval_eq_localPolyProj y c hc hiI
  · exact (localPolyProj_eq_self_of_card_le hI (by omega) y hiI).symm

theorem dsmtfIdx_nonempty (n : ℕ) :
    (Finset.univ : Finset (Fin (Nat.clog 2 n + 2))).Nonempty :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩

/-- Candidate dyadic interval indices `p` around `i` whose intervals lie inside the `q`-th
dyadic interval `[dsmtfLeftEp i q : dsmtfRightEp i q]`. -/
def dsmtfSubIndices {n : ℕ} (i : Fin n) (q : Fin (Nat.clog 2 n + 2)) :
    Finset (Fin (Nat.clog 2 n + 2)) :=
  Finset.univ.filter fun p ↦
    dsmtfLeftEp i q ≤ dsmtfLeftEp i p ∧ dsmtfRightEp i p ≤ dsmtfRightEp i q

theorem dsmtfSubIndices_nonempty {n : ℕ} (i : Fin n)
    (q : Fin (Nat.clog 2 n + 2)) : (dsmtfSubIndices i q).Nonempty :=
  ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, le_rfl, le_rfl⟩⟩

/-- Single prefix-sum aggregation term `(P^{(|I|, r)} y_I)_i + sgn * (2 * lam) * C_{I,J} / |I|`
for candidate dyadic intervals `I = [l₁ : r₁]` (index `p`) and `J = [l₂ : r₂]` (index `q`). -/
noncomputable def dsmtfAlgTerm {n : ℕ} (r : ℕ) (lam sgn : ℝ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (p q : Fin (Nat.clog 2 n + 2)) : ℝ :=
  let l₁ := dsmtfLeftEp i p
  let r₁ := dsmtfRightEp i p
  let l₂ := dsmtfLeftEp i q
  let r₂ := dsmtfRightEp i q
  prefixLocalProj r S S' y i l₁ r₁ +
    sgn * (2 * lam) * intervalCoeff (Finset.Icc l₁ r₁) (Finset.Icc l₂ r₂) /
      ((r₁.val - l₁.val + 1 : ℕ) : ℝ)

/-- Explicit prefix-sum max-min lower bound for DSMTF at `i`. -/
noncomputable def dsmtfAlgLower {n : ℕ} (r : ℕ) (lam : ℝ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  Finset.univ.sup' (dsmtfIdx_nonempty n) fun q ↦
    (dsmtfSubIndices i q).inf' (dsmtfSubIndices_nonempty i q) fun p ↦
      dsmtfAlgTerm r lam 1 S S' y i p q

theorem dsmtfAlgLower_def {n : ℕ} (r : ℕ) (lam : ℝ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfAlgLower r lam S S' y i =
      Finset.univ.sup' (dsmtfIdx_nonempty n) fun q ↦
        (dsmtfSubIndices i q).inf' (dsmtfSubIndices_nonempty i q) fun p ↦
          dsmtfAlgTerm r lam 1 S S' y i p q := by
  rw [dsmtfAlgLower]

/-- Explicit prefix-sum min-max upper bound for DSMTF at `i`. -/
noncomputable def dsmtfAlgUpper {n : ℕ} (r : ℕ) (lam : ℝ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  Finset.univ.inf' (dsmtfIdx_nonempty n) fun q ↦
    (dsmtfSubIndices i q).sup' (dsmtfSubIndices_nonempty i q) fun p ↦
      dsmtfAlgTerm r lam (-1) S S' y i p q

theorem dsmtfAlgUpper_def {n : ℕ} (r : ℕ) (lam : ℝ)
    (S : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (S' : ℕ → Fin (r + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dsmtfAlgUpper r lam S S' y i =
      Finset.univ.inf' (dsmtfIdx_nonempty n) fun q ↦
        (dsmtfSubIndices i q).sup' (dsmtfSubIndices_nonempty i q) fun p ↦
          dsmtfAlgTerm r lam (-1) S S' y i p q := by
  rw [dsmtfAlgUpper]

/-- Explicit `O(n (log n)^2)` prefix-sum algorithm computing the midpoint DSMTF estimator
(`simu.tex`). -/
noncomputable def computeDSMTF {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let S := prefixGram n r
  let S' := prefixMoment n r y
  WithLp.toLp 2 fun i ↦ (dsmtfAlgLower r lam S S' y i + dsmtfAlgUpper r lam S S' y i) / 2

theorem computeDSMTF_def {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    computeDSMTF r lam y =
      WithLp.toLp 2 fun i ↦
        (dsmtfAlgLower r lam (prefixGram n r) (prefixMoment n r y) y i +
          dsmtfAlgUpper r lam (prefixGram n r) (prefixMoment n r y) y i) / 2 := by
  rw [computeDSMTF]

@[simp]
theorem computeDSMTF_apply {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    computeDSMTF r lam y i =
      (dsmtfAlgLower r lam (prefixGram n r) (prefixMoment n r y) y i +
        dsmtfAlgUpper r lam (prefixGram n r) (prefixMoment n r y) y i) / 2 := by
  rw [computeDSMTF_def]

private theorem dsmtfAlgTerm_eq {n r : ℕ} (lam sgn : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (p q : Fin (Nat.clog 2 n + 2)) :
    dsmtfAlgTerm r lam sgn (prefixGram n r) (prefixMoment n r y) y i p q =
      minmaxIntervalTerm r lam sgn y i
        (Finset.Icc (dsmtfLeftEp i p) (dsmtfRightEp i p))
        (Finset.Icc (dsmtfLeftEp i q) (dsmtfRightEp i q)) := by
  have hlr := (dsmtfLeftEp_le i p).trans (le_dsmtfRightEp i p)
  rw [dsmtfAlgTerm, minmaxIntervalTerm_def,
    prefixLocalProj_eq_localPolyProj y (dsmtfLeftEp_le i p) (le_dsmtfRightEp i p),
    card_Icc_fin hlr]

private theorem dsmtfAlgInner_eq {n r : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (q : Fin (Nat.clog 2 n + 2)) :
    (dsmtfSubIndices i q).inf' (dsmtfSubIndices_nonempty i q)
        (fun p ↦ dsmtfAlgTerm r lam 1 (prefixGram n r) (prefixMoment n r y) y i p q) =
        familyInnerMin (dsmtfIntervals i) r lam y i
          (Finset.Icc (dsmtfLeftEp i q) (dsmtfRightEp i q)) ∧
      (dsmtfSubIndices i q).sup' (dsmtfSubIndices_nonempty i q)
        (fun p ↦ dsmtfAlgTerm r lam (-1) (prefixGram n r) (prefixMoment n r y) y i p q) =
        familyInnerMax (dsmtfIntervals i) r lam y i
          (Finset.Icc (dsmtfLeftEp i q) (dsmtfRightEp i q)) := by
  let toI : Fin (Nat.clog 2 n + 2) → Finset (Fin n) :=
    fun p ↦ Finset.Icc (dsmtfLeftEp i p) (dsmtfRightEp i p)
  have hJq : toI q ∈ dsmtfIntervals i :=
    (dsmtfIntervals_eq_image i) ▸ Finset.mem_image_of_mem toI (Finset.mem_univ q)
  have him : (dsmtfSubIndices i q).image toI = familySubintervals (dsmtfIntervals i) (toI q) := by
    ext I
    rw [Finset.mem_image, mem_familySubintervals, dsmtfIntervals_eq_image i, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [dsmtfSubIndices, Finset.mem_filter] at hp
      exact ⟨⟨p, Finset.mem_univ p, rfl⟩, Finset.Icc_subset_Icc hp.2.1 hp.2.2⟩
    · rintro ⟨⟨p, _, rfl⟩, hIJ⟩
      have hlr := (dsmtfLeftEp_le i p).trans (le_dsmtfRightEp i p)
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        (Finset.mem_Icc.mp (hIJ (Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩))).1,
        (Finset.mem_Icc.mp (hIJ (Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩))).2⟩, rfl⟩
  constructor
  · calc (dsmtfSubIndices i q).inf' (dsmtfSubIndices_nonempty i q)
            (fun p ↦ dsmtfAlgTerm r lam 1 (prefixGram n r) (prefixMoment n r y) y i p q)
        = (dsmtfSubIndices i q).inf' (dsmtfSubIndices_nonempty i q)
            (fun p ↦ minmaxIntervalTerm r lam 1 y i (toI p) (toI q)) :=
          Finset.inf'_congr (dsmtfSubIndices_nonempty i q) rfl fun p _ ↦
            dsmtfAlgTerm_eq lam 1 y i p q
      _ = ((dsmtfSubIndices i q).image toI).inf' ((dsmtfSubIndices_nonempty i q).image toI)
            (fun I ↦ minmaxIntervalTerm r lam 1 y i I (toI q)) :=
          Finset.inf'_comp_eq_image (dsmtfSubIndices_nonempty i q)
            (fun I ↦ minmaxIntervalTerm r lam 1 y i I (toI q))
      _ = (familySubintervals (dsmtfIntervals i) (toI q)).inf'
            (familySubintervals_nonempty hJq)
            (fun I ↦ minmaxIntervalTerm r lam 1 y i I (toI q)) :=
          Finset.inf'_congr ((dsmtfSubIndices_nonempty i q).image toI) him fun _ _ ↦ rfl
      _ = familyInnerMin (dsmtfIntervals i) r lam y i (toI q) := by
          rw [familyInnerMin_def, dite_eq_left hJq]
  · calc (dsmtfSubIndices i q).sup' (dsmtfSubIndices_nonempty i q)
            (fun p ↦ dsmtfAlgTerm r lam (-1) (prefixGram n r) (prefixMoment n r y) y i p q)
        = (dsmtfSubIndices i q).sup' (dsmtfSubIndices_nonempty i q)
            (fun p ↦ minmaxIntervalTerm r lam (-1) y i (toI p) (toI q)) :=
          Finset.sup'_congr (dsmtfSubIndices_nonempty i q) rfl fun p _ ↦
            dsmtfAlgTerm_eq lam (-1) y i p q
      _ = ((dsmtfSubIndices i q).image toI).sup' ((dsmtfSubIndices_nonempty i q).image toI)
            (fun I ↦ minmaxIntervalTerm r lam (-1) y i I (toI q)) :=
          Finset.sup'_comp_eq_image (dsmtfSubIndices_nonempty i q)
            (fun I ↦ minmaxIntervalTerm r lam (-1) y i I (toI q))
      _ = (familySubintervals (dsmtfIntervals i) (toI q)).sup'
            (familySubintervals_nonempty hJq)
            (fun I ↦ minmaxIntervalTerm r lam (-1) y i I (toI q)) :=
          Finset.sup'_congr ((dsmtfSubIndices_nonempty i q).image toI) him fun _ _ ↦ rfl
      _ = familyInnerMax (dsmtfIntervals i) r lam y i (toI q) := by
          rw [familyInnerMax_def, dite_eq_left hJq]

theorem dsmtfAlgLower_eq_dsmtfLower {n r : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    dsmtfAlgLower r lam (prefixGram n r) (prefixMoment n r y) y i = dsmtfLower r lam y i := by
  let toJ : Fin (Nat.clog 2 n + 2) → Finset (Fin n) :=
    fun q ↦ Finset.Icc (dsmtfLeftEp i q) (dsmtfRightEp i q)
  rw [dsmtfAlgLower_def, dsmtfLower_def, familyLower_def, dite_eq_left (dsmtfIntervals_nonempty i)]
  exact (Finset.sup'_congr (dsmtfIdx_nonempty n) rfl fun q _ ↦
      (dsmtfAlgInner_eq lam y i q).1).trans
    ((Finset.sup'_comp_eq_image (dsmtfIdx_nonempty n)
        (fun J ↦ familyInnerMin (dsmtfIntervals i) r lam y i J)).trans
      (Finset.sup'_congr ((dsmtfIdx_nonempty n).image toJ) (dsmtfIntervals_eq_image i).symm
        fun _ _ ↦ rfl))

theorem dsmtfAlgUpper_eq_dsmtfUpper {n r : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    dsmtfAlgUpper r lam (prefixGram n r) (prefixMoment n r y) y i = dsmtfUpper r lam y i := by
  let toJ : Fin (Nat.clog 2 n + 2) → Finset (Fin n) :=
    fun q ↦ Finset.Icc (dsmtfLeftEp i q) (dsmtfRightEp i q)
  rw [dsmtfAlgUpper_def, dsmtfUpper_def, familyUpper_def, dite_eq_left (dsmtfIntervals_nonempty i)]
  exact (Finset.inf'_congr (dsmtfIdx_nonempty n) rfl fun q _ ↦
      (dsmtfAlgInner_eq lam y i q).2).trans
    ((Finset.inf'_comp_eq_image (dsmtfIdx_nonempty n)
        (fun J ↦ familyInnerMax (dsmtfIntervals i) r lam y i J)).trans
      (Finset.inf'_congr ((dsmtfIdx_nonempty n).image toJ) (dsmtfIntervals_eq_image i).symm
        fun _ _ ↦ rfl))

/-- Correctness of `computeDSMTF`: for all `0 ≤ lam`, `computeDSMTF r lam y` equals
`dsmtfEstimator r lam y` and hence satisfies `IsDSMTF r lam y`. -/
theorem isDSMTF_computeDSMTF {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsDSMTF r lam y (computeDSMTF r lam y) := by
  have heq : computeDSMTF r lam y = dsmtfEstimator r lam y := by
    ext i
    rw [computeDSMTF_apply, dsmtfEstimator_apply, dsmtfAlgLower_eq_dsmtfLower,
      dsmtfAlgUpper_eq_dsmtfUpper]
  rw [heq]
  exact isDSMTF_midpoint hlam y

/-- Exact arithmetic operation count of `computeDSMTF` on size `n` and degree `r`:
prefix-sum precomputation (`n * d^2 + n * d`), `spdSolve` across `n * (Nat.clog 2 n + 2)`
intervals, per-interval projection evaluation, and `O((log n)^2)` min-max/max-min scans. -/
def dsmtfCompOps (n r : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let m := Nat.clog 2 n + 2
    let d := r + 1
    (n * d ^ 2 + n * d) +
      n * m * spdSolveOps d +
      n * m * (d ^ 2 + 2 * d) +
      n * (m ^ 2 * 8 + 2)

theorem dsmtfCompOps_def (n r : ℕ) :
    dsmtfCompOps n r =
      if n = 0 then 0
      else
        let m := Nat.clog 2 n + 2
        let d := r + 1
        (n * d ^ 2 + n * d) +
          n * m * spdSolveOps d +
          n * m * (d ^ 2 + 2 * d) +
          n * (m ^ 2 * 8 + 2) := by
  rw [dsmtfCompOps]

/-- Computational complexity bound for `computeDSMTF` (`simu.tex`):
`O(n * (r+1)^2 + (r+1)^3 * n * (log n + 1) + n * (r+1)^2 * (log n + 1) + n * (log n + 1)^2)`
basic arithmetic operations. -/
theorem simu_dsmtfCompOps_bound :
    ∃ C > 0, ∀ n ≥ 2, ∀ r : ℕ,
      (dsmtfCompOps n r : ℝ) ≤
        C * ((n : ℝ) * (r + 1 : ℝ) ^ 2 +
          (r + 1 : ℝ) ^ 3 * (n : ℝ) * (Nat.clog 2 n + 1 : ℝ) +
          (n : ℝ) * (r + 1 : ℝ) ^ 2 * (Nat.clog 2 n + 1 : ℝ) +
          (n : ℝ) * (Nat.clog 2 n + 1 : ℝ) ^ 2) := by
  refine ⟨34, by norm_num, fun n hn r ↦ ?_⟩
  let H := Nat.clog 2 n
  let d := r + 1
  let m := H + 2
  have hn0 : n ≠ 0 := by omega
  have hd_pos : 1 ≤ d := Nat.succ_pos r
  have hd_le_sq : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
  have hnd : n * d ≤ n * d ^ 2 := Nat.mul_le_mul_left n hd_le_sq
  have hm_le : m ≤ 2 * (H + 1) := by dsimp only [m]; omega
  have hm_sq_le : m ^ 2 ≤ 4 * (H + 1) ^ 2 :=
    (Nat.pow_le_pow_left hm_le 2).trans_eq (by ring)
  have h1_le_H1_sq : 1 ≤ (H + 1) ^ 2 := Nat.one_le_pow 2 (H + 1) (Nat.succ_pos H)
  have hspd : spdSolveOps d ≤ 4 * d ^ 3 := spdSolveOps_le d
  have hpref : n * d ^ 2 + n * d ≤ 34 * (n * d ^ 2) := by omega
  have hsolve : n * m * spdSolveOps d ≤ 34 * (d ^ 3 * n * (H + 1)) :=
    ((Nat.mul_le_mul (Nat.mul_le_mul_left n hm_le) hspd).trans_eq (by ring)).trans
      (Nat.mul_le_mul_right _ (by decide : 8 ≤ 34))
  have heval : n * m * (d ^ 2 + 2 * d) ≤ 34 * (n * d ^ 2 * (H + 1)) := by
    have hd2 : d ^ 2 + 2 * d ≤ 3 * d ^ 2 := by omega
    exact ((Nat.mul_le_mul (Nat.mul_le_mul_left n hm_le) hd2).trans_eq (by ring)).trans
      (Nat.mul_le_mul_right _ (by decide : 6 ≤ 34))
  have hscan : n * (m ^ 2 * 8 + 2) ≤ 34 * (n * (H + 1) ^ 2) := by
    have hsc : m ^ 2 * 8 + 2 ≤ 34 * (H + 1) ^ 2 := by omega
    exact (Nat.mul_le_mul_left n hsc).trans_eq (by ring)
  have hnat : dsmtfCompOps n r ≤
      34 * (n * d ^ 2 + d ^ 3 * n * (H + 1) + n * d ^ 2 * (H + 1) + n * (H + 1) ^ 2) := by
    rw [dsmtfCompOps_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
    dsimp only
    change (n * d ^ 2 + n * d) + n * m * spdSolveOps d + n * m * (d ^ 2 + 2 * d) +
        n * (m ^ 2 * 8 + 2) ≤ _
    have hsum := add_le_add (add_le_add (add_le_add hpref hsolve) heval) hscan
    exact hsum.trans_eq (by ring)
  exact_mod_cast hnat

end DSMTFAlgorithm

end Papers.arxiv_2410_03041

end
